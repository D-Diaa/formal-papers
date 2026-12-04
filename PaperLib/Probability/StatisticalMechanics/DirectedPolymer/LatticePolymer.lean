module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrable Lattice Directed Polymers: Stationary Log-Gamma and Strict-Weak Models

This module formalizes finite-horizon up-right lattice directed polymers on the rectangular grid
`{0, …, m} × {0, …, n}`, together with the two classical stationary integrable models:

* the **stationary log-Gamma polymer** (Seppäläinen, 2012), whose vertex weights are independent
  inverse-Gamma random variables on the bulk and coordinate axes; and
* the **stationary strict-weak polymer** (Corwin--Seppäläinen--Shen, 2015; Chaumont--Noack, 2018),
  whose horizontal edges carry independent Gamma weights and whose left-boundary vertical edges
  carry reciprocal Beta weights.

All definitions and theorems are established under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Up-Right Lattice Paths -/

/-- An up-right lattice path from `(0, 0)` to `(m, n)` taking steps `(i, j) ↦ (i + 1, j)` or
`(i, j) ↦ (i, j + 1)`. -/
@[ext]
structure UpRightPath (m n : ℕ) where
  /-- The sequence of `m + n + 1` lattice vertices visited by the path. -/
  vertex : Fin (m + n + 1) → ℕ × ℕ
  /-- The path starts at `(0, 0)`. -/
  start_eq : vertex 0 = (0, 0)
  /-- The path ends at `(m, n)`. -/
  end_eq : vertex ⟨m + n, Nat.lt_succ_self _⟩ = (m, n)
  /-- Every step moves either one unit right or one unit up. -/
  step_valid : ∀ k : Fin (m + n),
    vertex k.succ = ((vertex k.castSucc).1 + 1, (vertex k.castSucc).2) ∨
      vertex k.succ = ((vertex k.castSucc).1, (vertex k.castSucc).2 + 1)

namespace UpRightPath

variable {m n : ℕ}

/-- Along an up-right path, the coordinate sum at step `k` equals `k`. -/
theorem vertex_sum_eq (π : UpRightPath m n) (k : Fin (m + n + 1)) :
    (π.vertex k).1 + (π.vertex k).2 = k.val := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (m + n + 1)) = 0 := rfl
    rw [h0, π.start_eq]; rfl
  | succ k ih =>
    have hk' : k < m + n := Nat.lt_of_succ_lt_succ hk
    have hstep := π.step_valid ⟨k, hk'⟩
    have hcast : (⟨k, hk'⟩ : Fin (m + n)).castSucc = ⟨k, Nat.lt_trans hk' (Nat.lt_succ_self _)⟩ :=
      rfl
    have hsucc : (⟨k, hk'⟩ : Fin (m + n)).succ = ⟨k + 1, hk⟩ := rfl
    rw [hcast, hsucc] at hstep
    have ihk := ih (Nat.lt_trans hk' (Nat.lt_succ_self _))
    rcases hstep with hr | hr <;> · rw [hr]; dsimp at ihk ⊢; omega

/-- The first coordinate along an up-right path is nondecreasing. -/
theorem vertex_fst_mono (π : UpRightPath m n) : Monotone fun k ↦ (π.vertex k).1 := by
  intro a b hab
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change a ≤ b at hab
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hb' : b < m + n := Nat.lt_of_succ_lt_succ hb
      have hle := ih (Nat.lt_trans hb' (Nat.lt_succ_self _)) (Nat.le_of_lt_succ hlt)
      have hstep := π.step_valid ⟨b, hb'⟩
      have hcast : (⟨b, hb'⟩ : Fin (m + n)).castSucc =
          ⟨b, Nat.lt_trans hb' (Nat.lt_succ_self _)⟩ := rfl
      have hsucc : (⟨b, hb'⟩ : Fin (m + n)).succ = ⟨b + 1, hb⟩ := rfl
      rw [hcast, hsucc] at hstep
      dsimp only at hle ⊢
      rcases hstep with hr | hr <;> · rw [hr]; dsimp; omega

/-- The second coordinate along an up-right path is nondecreasing. -/
theorem vertex_snd_mono (π : UpRightPath m n) : Monotone fun k ↦ (π.vertex k).2 := by
  intro a b hab
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change a ≤ b at hab
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hb' : b < m + n := Nat.lt_of_succ_lt_succ hb
      have hle := ih (Nat.lt_trans hb' (Nat.lt_succ_self _)) (Nat.le_of_lt_succ hlt)
      have hstep := π.step_valid ⟨b, hb'⟩
      have hcast : (⟨b, hb'⟩ : Fin (m + n)).castSucc =
          ⟨b, Nat.lt_trans hb' (Nat.lt_succ_self _)⟩ := rfl
      have hsucc : (⟨b, hb'⟩ : Fin (m + n)).succ = ⟨b + 1, hb⟩ := rfl
      rw [hcast, hsucc] at hstep
      dsimp only at hle ⊢
      rcases hstep with hr | hr <;> · rw [hr]; dsimp; omega

/-- Every vertex of an up-right path in `UpRightPath m n` has first coordinate at most `m`. -/
theorem vertex_fst_le (π : UpRightPath m n) (k : Fin (m + n + 1)) : (π.vertex k).1 ≤ m := by
  have hle : k ≤ ⟨m + n, Nat.lt_succ_self _⟩ := Nat.le_of_lt_succ k.isLt
  have hmono := π.vertex_fst_mono hle
  dsimp only at hmono; rw [π.end_eq] at hmono; exact hmono

/-- Every vertex of an up-right path in `UpRightPath m n` has second coordinate at most `n`. -/
theorem vertex_snd_le (π : UpRightPath m n) (k : Fin (m + n + 1)) : (π.vertex k).2 ≤ n := by
  have hle : k ≤ ⟨m + n, Nat.lt_succ_self _⟩ := Nat.le_of_lt_succ k.isLt
  have hmono := π.vertex_snd_mono hle
  dsimp only at hmono; rw [π.end_eq] at hmono; exact hmono

/-- The vertices along an up-right path are pairwise distinct. -/
theorem vertex_injective (π : UpRightPath m n) : Function.Injective π.vertex := by
  intro i j hij
  apply Fin.ext
  have hi := π.vertex_sum_eq i
  have hj := π.vertex_sum_eq j
  rw [hij] at hi; omega

/-- The canonical path moving right `m` steps along the bottom edge and then up `n` steps. -/
@[expose]
def rightThenUp (m n : ℕ) : UpRightPath m n where
  vertex k := if k.val ≤ m then (k.val, 0) else (m, k.val - m)
  start_eq := by simp
  end_eq := by
    by_cases h : m + n ≤ m
    · have hn : n = 0 := by omega
      simp [hn]
    · simp [h]
  step_valid k := by
    by_cases hk : k.val + 1 ≤ m
    · left
      have hk0 : k.val ≤ m := by omega
      simp [hk, hk0]
    · right
      by_cases hk0 : k.val ≤ m
      · have hkm : k.val = m := by omega
        simp [hkm]
      · simp only [Fin.val_succ, Fin.val_castSucc, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
        exact Prod.ext rfl (by omega)

/-- Unfolding formula for `UpRightPath.rightThenUp`. -/
theorem rightThenUp_vertex (m n : ℕ) (k : Fin (m + n + 1)) :
    (rightThenUp m n).vertex k = if k.val ≤ m then (k.val, 0) else (m, k.val - m) := by rfl

/-- The canonical path moving up `n` steps along the left edge and then right `m` steps. -/
@[expose]
def upThenRight (m n : ℕ) : UpRightPath m n where
  vertex k := if k.val ≤ n then (0, k.val) else (k.val - n, n)
  start_eq := by simp
  end_eq := by
    by_cases h : m + n ≤ n
    · have hm : m = 0 := by omega
      simp [hm]
    · simp [h]
  step_valid k := by
    by_cases hk : k.val + 1 ≤ n
    · right
      have hk0 : k.val ≤ n := by omega
      simp [hk, hk0]
    · left
      by_cases hk0 : k.val ≤ n
      · have hkn : k.val = n := by omega
        simp [hkn]
      · simp only [Fin.val_succ, Fin.val_castSucc, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
        exact Prod.ext (by omega) rfl

/-- Unfolding formula for `UpRightPath.upThenRight`. -/
theorem upThenRight_vertex (m n : ℕ) (k : Fin (m + n + 1)) :
    (upThenRight m n).vertex k = if k.val ≤ n then (0, k.val) else (k.val - n, n) := by rfl

/-- The finite set of vertices visited by an up-right path. -/
def vertexSet (π : UpRightPath m n) : Finset (ℕ × ℕ) :=
  Finset.univ.image π.vertex

/-- Definitional formula for `UpRightPath.vertexSet`. -/
theorem vertexSet_def (π : UpRightPath m n) :
    π.vertexSet = Finset.univ.image π.vertex := by rfl

/-- Membership characterization for `UpRightPath.vertexSet`. -/
theorem mem_vertexSet_iff (π : UpRightPath m n) (v : ℕ × ℕ) :
    v ∈ π.vertexSet ↔ ∃ k : Fin (m + n + 1), π.vertex k = v := by
  simp [vertexSet_def]

/-- The finite set of directed edges traversed by an up-right path. -/
def edgeSet (π : UpRightPath m n) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  Finset.univ.image fun k : Fin (m + n) ↦ (π.vertex k.castSucc, π.vertex k.succ)

/-- Definitional formula for `UpRightPath.edgeSet`. -/
theorem edgeSet_def (π : UpRightPath m n) :
    π.edgeSet = Finset.univ.image fun k : Fin (m + n) ↦ (π.vertex k.castSucc, π.vertex k.succ) := by
  rfl

/-- Membership characterization for `UpRightPath.edgeSet`. -/
theorem mem_edgeSet_iff (π : UpRightPath m n) (e : (ℕ × ℕ) × (ℕ × ℕ)) :
    e ∈ π.edgeSet ↔ ∃ k : Fin (m + n), (π.vertex k.castSucc, π.vertex k.succ) = e := by
  simp [edgeSet_def]

end UpRightPath

/-- Finite box site index `{0, …, m} × {0, …, n}`. -/
abbrev BoxSite (m n : ℕ) := Fin (m + 1) × Fin (n + 1)

/-- Finite box directed edges: horizontal edges `(i, j) → (i + 1, j)` on the left and
vertical edges `(i, j) → (i, j + 1)` on the right. -/
abbrev BoxEdge (m n : ℕ) := (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)

/-- Embed a finite-box edge into `(ℕ × ℕ) × (ℕ × ℕ)`. -/
def boxEdgeToNat {m n : ℕ} : BoxEdge m n → (ℕ × ℕ) × (ℕ × ℕ)
  | Sum.inl (i, j) => ((i.val, j.val), (i.val + 1, j.val))
  | Sum.inr (i, j) => ((i.val, j.val), (i.val, j.val + 1))

/-- Evaluation of `boxEdgeToNat` on horizontal edges. -/
@[simp]
theorem boxEdgeToNat_inl {m n : ℕ} (i : Fin m) (j : Fin (n + 1)) :
    boxEdgeToNat (Sum.inl (i, j) : BoxEdge m n) = ((i.val, j.val), (i.val + 1, j.val)) := by rfl

/-- Evaluation of `boxEdgeToNat` on vertical edges. -/
@[simp]
theorem boxEdgeToNat_inr {m n : ℕ} (i : Fin (m + 1)) (j : Fin n) :
    boxEdgeToNat (Sum.inr (i, j) : BoxEdge m n) = ((i.val, j.val), (i.val, j.val + 1)) := by rfl

/-- The `k`-th vertex of `π` viewed as an element of `BoxSite m n`. -/
def UpRightPath.boxVertex {m n : ℕ} (π : UpRightPath m n) (k : Fin (m + n + 1)) :
    BoxSite m n :=
  (⟨(π.vertex k).1, Nat.lt_succ_of_le (π.vertex_fst_le k)⟩,
   ⟨(π.vertex k).2, Nat.lt_succ_of_le (π.vertex_snd_le k)⟩)

/-- Definitional formula for `UpRightPath.boxVertex`. -/
theorem UpRightPath.boxVertex_def {m n : ℕ} (π : UpRightPath m n) (k : Fin (m + n + 1)) :
    π.boxVertex k =
      (⟨(π.vertex k).1, Nat.lt_succ_of_le (π.vertex_fst_le k)⟩,
       ⟨(π.vertex k).2, Nat.lt_succ_of_le (π.vertex_snd_le k)⟩) := by rfl

/-- The `k`-th step of `π` viewed as an element of `BoxEdge m n`. -/
@[expose]
def UpRightPath.boxEdge {m n : ℕ} (π : UpRightPath m n) (k : Fin (m + n)) :
    BoxEdge m n :=
  if h : (π.vertex k.succ).1 = (π.vertex k.castSucc).1 + 1 then
    Sum.inl (⟨(π.vertex k.castSucc).1, by
        have hle := π.vertex_fst_le k.succ; omega⟩,
      ⟨(π.vertex k.castSucc).2, Nat.lt_succ_of_le (π.vertex_snd_le k.castSucc)⟩)
  else
    Sum.inr (⟨(π.vertex k.castSucc).1, Nat.lt_succ_of_le (π.vertex_fst_le k.castSucc)⟩,
      ⟨(π.vertex k.castSucc).2, by
        have hstep := π.step_valid k
        have hle := π.vertex_snd_le k.succ
        rcases hstep with hr | hu
        · exfalso; exact h (by rw [hr])
        · rw [hu] at hle; dsimp at hle; omega⟩)

/-- `UpRightPath.boxEdge` agrees with the `(ℕ × ℕ) × (ℕ × ℕ)` step under `boxEdgeToNat`. -/
theorem UpRightPath.boxEdgeToNat_boxEdge {m n : ℕ} (π : UpRightPath m n) (k : Fin (m + n)) :
    boxEdgeToNat (π.boxEdge k) = (π.vertex k.castSucc, π.vertex k.succ) := by
  unfold UpRightPath.boxEdge
  split_ifs with h
  · rcases π.step_valid k with hr | hu
    · simp [hr]
    · rw [hu] at h; dsimp at h; omega
  · rcases π.step_valid k with hr | hu
    · exfalso; exact h (by rw [hr])
    · simp [hu]

/-- An up-right path is uniquely determined by its `BoxSite`-valued vertex sequence. -/
theorem UpRightPath.boxVertex_injective (m n : ℕ) :
    Function.Injective (fun π : UpRightPath m n ↦ π.boxVertex) := by
  intro a b hab
  ext k
  · exact congrArg (fun f ↦ (f k).1.val) hab
  · exact congrArg (fun f ↦ (f k).2.val) hab

instance instDecidableEqUpRightPath (m n : ℕ) : DecidableEq (UpRightPath m n) :=
  fun a b ↦ decidable_of_iff (a.vertex = b.vertex) UpRightPath.ext_iff.symm

noncomputable instance instFintypeUpRightPath (m n : ℕ) : Fintype (UpRightPath m n) :=
  @Fintype.ofFinite _ (Finite.of_injective _ (UpRightPath.boxVertex_injective m n))

instance instNonemptyUpRightPath (m n : ℕ) : Nonempty (UpRightPath m n) :=
  ⟨UpRightPath.rightThenUp m n⟩

instance instMeasurableSpaceUpRightPath (m n : ℕ) : MeasurableSpace (UpRightPath m n) := ⊤

instance instDiscreteMeasurableSpaceUpRightPath (m n : ℕ) :
    DiscreteMeasurableSpace (UpRightPath m n) :=
  ⟨fun _ ↦ trivial⟩

/-! ### Polymer Midpoint -/

/-- For `n ≤ m`, the `x`-coordinate at which an up-right path `π : UpRightPath m n` intersects
the anti-diagonal `x + y = n`. -/
def polymerMidpoint {m n : ℕ} (hnm : n ≤ m) (π : UpRightPath m n) : ℕ :=
  (π.vertex ⟨n, by omega⟩).1

/-- Definitional formula for `polymerMidpoint`. -/
theorem polymerMidpoint_def {m n : ℕ} (hnm : n ≤ m) (π : UpRightPath m n) :
    polymerMidpoint hnm π = (π.vertex ⟨n, by omega⟩).1 := by rfl

/-- The polymer midpoint satisfies `polymerMidpoint hnm π ≤ n`. -/
theorem polymerMidpoint_le {m n : ℕ} (hnm : n ≤ m) (π : UpRightPath m n) :
    polymerMidpoint hnm π ≤ n := by
  rw [polymerMidpoint_def]
  have hsum := π.vertex_sum_eq ⟨n, by omega⟩
  dsimp at hsum
  omega

/-- The anti-diagonal vertex `(polymerMidpoint hnm π, n - polymerMidpoint hnm π)` lies on `π`. -/
theorem polymerMidpoint_mem_vertexSet {m n : ℕ} (hnm : n ≤ m) (π : UpRightPath m n) :
    (polymerMidpoint hnm π, n - polymerMidpoint hnm π) ∈ π.vertexSet := by
  rw [UpRightPath.mem_vertexSet_iff]
  refine ⟨⟨n, by omega⟩, ?_⟩
  rw [polymerMidpoint_def]
  have hsum := π.vertex_sum_eq ⟨n, by omega⟩
  dsimp at hsum
  ext
  · rfl
  · dsimp; omega

/-- Every anti-diagonal point `(x, n - x)` with `x ≤ n` lying on `π` has
`x = polymerMidpoint hnm π`. -/
theorem polymerMidpoint_unique {m n : ℕ} (hnm : n ≤ m) (π : UpRightPath m n)
    (x : ℕ) (hx : x ≤ n) (hmem : (x, n - x) ∈ π.vertexSet) :
    x = polymerMidpoint hnm π := by
  rw [UpRightPath.mem_vertexSet_iff] at hmem
  rcases hmem with ⟨k, hk⟩
  have hsum := π.vertex_sum_eq k
  rw [hk] at hsum
  dsimp at hsum
  have hk_eq : k = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [polymerMidpoint_def, ← hk_eq, hk]

/-! ### General Vertex-Weighted and Edge-Weighted Lattice Polymers -/

/-- Product of vertex weights along an up-right path `π`. -/
def vertexPolymerWeight {m n : ℕ} (Y : ℕ × ℕ → ℝ) (π : UpRightPath m n) : ℝ :=
  ∏ k : Fin (m + n + 1), Y (π.vertex k)

theorem vertexPolymerWeight_def {m n : ℕ} (Y : ℕ × ℕ → ℝ) (π : UpRightPath m n) :
    vertexPolymerWeight Y π = ∏ k : Fin (m + n + 1), Y (π.vertex k) := by rfl

/-- Partition function of the vertex-weighted lattice polymer on `{0, …, m} × {0, …, n}`. -/
noncomputable def vertexPolymerPartitionFn (m n : ℕ) (Y : ℕ × ℕ → ℝ) : ℝ :=
  ∑ π : UpRightPath m n, vertexPolymerWeight Y π

theorem vertexPolymerPartitionFn_def (m n : ℕ) (Y : ℕ × ℕ → ℝ) :
    vertexPolymerPartitionFn m n Y = ∑ π : UpRightPath m n, vertexPolymerWeight Y π := by rfl

/-- Quenched polymer probability of a path `π` in vertex environment `Y`. -/
noncomputable def vertexPolymerQuenchedProb (m n : ℕ) (Y : ℕ × ℕ → ℝ) (π : UpRightPath m n) : ℝ :=
  vertexPolymerWeight Y π / vertexPolymerPartitionFn m n Y

theorem vertexPolymerQuenchedProb_def (m n : ℕ) (Y : ℕ × ℕ → ℝ) (π : UpRightPath m n) :
    vertexPolymerQuenchedProb m n Y π =
      vertexPolymerWeight Y π / vertexPolymerPartitionFn m n Y := by rfl

/-- Annealed polymer probability of a path `π` under a vertex-environment law `μ`. -/
noncomputable def vertexPolymerAnnealedProb (m n : ℕ) (μ : Measure (ℕ × ℕ → ℝ))
    (π : UpRightPath m n) : ℝ :=
  ∫ Y, vertexPolymerQuenchedProb m n Y π ∂μ

theorem vertexPolymerAnnealedProb_def (m n : ℕ) (μ : Measure (ℕ × ℕ → ℝ))
    (π : UpRightPath m n) :
    vertexPolymerAnnealedProb m n μ π = ∫ Y, vertexPolymerQuenchedProb m n Y π ∂μ := by rfl

/-- Product of edge weights along an up-right path `π`. -/
def edgePolymerWeight {m n : ℕ} (w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ) (π : UpRightPath m n) : ℝ :=
  ∏ k : Fin (m + n), w (π.vertex k.castSucc, π.vertex k.succ)

theorem edgePolymerWeight_def {m n : ℕ} (w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ) (π : UpRightPath m n) :
    edgePolymerWeight w π = ∏ k : Fin (m + n), w (π.vertex k.castSucc, π.vertex k.succ) := by rfl

/-- Partition function of the edge-weighted lattice polymer on `{0, …, m} × {0, …, n}`. -/
noncomputable def edgePolymerPartitionFn (m n : ℕ) (w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ) : ℝ :=
  ∑ π : UpRightPath m n, edgePolymerWeight w π

theorem edgePolymerPartitionFn_def (m n : ℕ) (w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ) :
    edgePolymerPartitionFn m n w = ∑ π : UpRightPath m n, edgePolymerWeight w π := by rfl

/-- Quenched polymer probability of a path `π` in edge environment `w`. -/
noncomputable def edgePolymerQuenchedProb (m n : ℕ) (w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ)
    (π : UpRightPath m n) : ℝ :=
  edgePolymerWeight w π / edgePolymerPartitionFn m n w

theorem edgePolymerQuenchedProb_def (m n : ℕ) (w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ)
    (π : UpRightPath m n) :
    edgePolymerQuenchedProb m n w π = edgePolymerWeight w π / edgePolymerPartitionFn m n w := by rfl

/-- Annealed polymer probability of a path `π` under an edge-environment law `μ`. -/
noncomputable def edgePolymerAnnealedProb (m n : ℕ) (μ : Measure ((ℕ × ℕ) × (ℕ × ℕ) → ℝ))
    (π : UpRightPath m n) : ℝ :=
  ∫ w, edgePolymerQuenchedProb m n w π ∂μ

theorem edgePolymerAnnealedProb_def (m n : ℕ) (μ : Measure ((ℕ × ℕ) × (ℕ × ℕ) → ℝ))
    (π : UpRightPath m n) :
    edgePolymerAnnealedProb m n μ π = ∫ w, edgePolymerQuenchedProb m n w π ∂μ := by rfl

/-! ### Finite-Box Vertex and Edge Polymers -/

/-- Vertex-weighted path weight for a finite-box environment `Y : BoxSite m n → ℝ`. -/
def boxVertexPolymerWeight {m n : ℕ} (Y : BoxSite m n → ℝ) (π : UpRightPath m n) : ℝ :=
  ∏ k : Fin (m + n + 1), Y (π.boxVertex k)

theorem boxVertexPolymerWeight_def {m n : ℕ} (Y : BoxSite m n → ℝ) (π : UpRightPath m n) :
    boxVertexPolymerWeight Y π = ∏ k : Fin (m + n + 1), Y (π.boxVertex k) := by rfl

/-- Partition function for a finite-box vertex environment `Y : BoxSite m n → ℝ`. -/
noncomputable def boxVertexPolymerPartitionFn (m n : ℕ) (Y : BoxSite m n → ℝ) : ℝ :=
  ∑ π : UpRightPath m n, boxVertexPolymerWeight Y π

theorem boxVertexPolymerPartitionFn_def (m n : ℕ) (Y : BoxSite m n → ℝ) :
    boxVertexPolymerPartitionFn m n Y = ∑ π : UpRightPath m n, boxVertexPolymerWeight Y π := by rfl

/-- Quenched path probability in a finite-box vertex environment `Y : BoxSite m n → ℝ`. -/
noncomputable def boxVertexPolymerQuenchedProb (m n : ℕ) (Y : BoxSite m n → ℝ)
    (π : UpRightPath m n) : ℝ :=
  boxVertexPolymerWeight Y π / boxVertexPolymerPartitionFn m n Y

theorem boxVertexPolymerQuenchedProb_def (m n : ℕ) (Y : BoxSite m n → ℝ)
    (π : UpRightPath m n) :
    boxVertexPolymerQuenchedProb m n Y π =
      boxVertexPolymerWeight Y π / boxVertexPolymerPartitionFn m n Y := by rfl

/-- Annealed path probability under a finite-box vertex-environment measure `μ`. -/
noncomputable def boxVertexPolymerAnnealedProb (m n : ℕ) (μ : Measure (BoxSite m n → ℝ))
    (π : UpRightPath m n) : ℝ :=
  ∫ Y, boxVertexPolymerQuenchedProb m n Y π ∂μ

theorem boxVertexPolymerAnnealedProb_def (m n : ℕ) (μ : Measure (BoxSite m n → ℝ))
    (π : UpRightPath m n) :
    boxVertexPolymerAnnealedProb m n μ π =
      ∫ Y, boxVertexPolymerQuenchedProb m n Y π ∂μ := by rfl

/-- Annealed path measure on `UpRightPath m n` induced by a finite-box vertex law `μ`. -/
noncomputable def boxVertexPolymerAnnealedMeasure (m n : ℕ) (μ : Measure (BoxSite m n → ℝ)) :
    Measure (UpRightPath m n) :=
  Measure.sum fun π ↦ ENNReal.ofReal (boxVertexPolymerAnnealedProb m n μ π) • Measure.dirac π

theorem boxVertexPolymerAnnealedMeasure_def (m n : ℕ) (μ : Measure (BoxSite m n → ℝ)) :
    boxVertexPolymerAnnealedMeasure m n μ =
      Measure.sum fun π ↦
        ENNReal.ofReal (boxVertexPolymerAnnealedProb m n μ π) • Measure.dirac π := by rfl

/-- Edge-weighted path weight for a finite-box edge environment `w : BoxEdge m n → ℝ`. -/
def boxEdgePolymerWeight {m n : ℕ} (w : BoxEdge m n → ℝ) (π : UpRightPath m n) : ℝ :=
  ∏ k : Fin (m + n), w (π.boxEdge k)

theorem boxEdgePolymerWeight_def {m n : ℕ} (w : BoxEdge m n → ℝ) (π : UpRightPath m n) :
    boxEdgePolymerWeight w π = ∏ k : Fin (m + n), w (π.boxEdge k) := by rfl

/-- Partition function for a finite-box edge environment `w : BoxEdge m n → ℝ`. -/
noncomputable def boxEdgePolymerPartitionFn (m n : ℕ) (w : BoxEdge m n → ℝ) : ℝ :=
  ∑ π : UpRightPath m n, boxEdgePolymerWeight w π

theorem boxEdgePolymerPartitionFn_def (m n : ℕ) (w : BoxEdge m n → ℝ) :
    boxEdgePolymerPartitionFn m n w = ∑ π : UpRightPath m n, boxEdgePolymerWeight w π := by rfl

/-- Quenched path probability in a finite-box edge environment `w : BoxEdge m n → ℝ`. -/
noncomputable def boxEdgePolymerQuenchedProb (m n : ℕ) (w : BoxEdge m n → ℝ)
    (π : UpRightPath m n) : ℝ :=
  boxEdgePolymerWeight w π / boxEdgePolymerPartitionFn m n w

theorem boxEdgePolymerQuenchedProb_def (m n : ℕ) (w : BoxEdge m n → ℝ)
    (π : UpRightPath m n) :
    boxEdgePolymerQuenchedProb m n w π =
      boxEdgePolymerWeight w π / boxEdgePolymerPartitionFn m n w := by rfl

/-- Annealed path probability under a finite-box edge-environment measure `μ`. -/
noncomputable def boxEdgePolymerAnnealedProb (m n : ℕ) (μ : Measure (BoxEdge m n → ℝ))
    (π : UpRightPath m n) : ℝ :=
  ∫ w, boxEdgePolymerQuenchedProb m n w π ∂μ

theorem boxEdgePolymerAnnealedProb_def (m n : ℕ) (μ : Measure (BoxEdge m n → ℝ))
    (π : UpRightPath m n) :
    boxEdgePolymerAnnealedProb m n μ π =
      ∫ w, boxEdgePolymerQuenchedProb m n w π ∂μ := by rfl

/-- Annealed path measure on `UpRightPath m n` induced by a finite-box edge law `μ`. -/
noncomputable def boxEdgePolymerAnnealedMeasure (m n : ℕ) (μ : Measure (BoxEdge m n → ℝ)) :
    Measure (UpRightPath m n) :=
  Measure.sum fun π ↦ ENNReal.ofReal (boxEdgePolymerAnnealedProb m n μ π) • Measure.dirac π

theorem boxEdgePolymerAnnealedMeasure_def (m n : ℕ) (μ : Measure (BoxEdge m n → ℝ)) :
    boxEdgePolymerAnnealedMeasure m n μ =
      Measure.sum fun π ↦
        ENNReal.ofReal (boxEdgePolymerAnnealedProb m n μ π) • Measure.dirac π := by rfl

/-! ### Positivity, Measurability, Normalization, and Probability Measure Theorems -/

private theorem measure_sum_dirac_isProbability {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : α → ℝ) (hnn : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    IsProbabilityMeasure (Measure.sum fun a ↦ ENNReal.ofReal (p a) • Measure.dirac a) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnn a), hsum, ENNReal.ofReal_one]

private theorem ae_all_pi {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {P : ι → ℝ → Prop}
    (hP : ∀ i, ∀ᵐ x ∂ν i, P i x) :
    ∀ᵐ ω ∂Measure.pi ν, ∀ i, P i (ω i) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hP i)

theorem vertexPolymerWeight_pos {m n : ℕ} {Y : ℕ × ℕ → ℝ} (hY : ∀ p, 0 < Y p)
    (π : UpRightPath m n) : 0 < vertexPolymerWeight Y π :=
  Finset.prod_pos fun k _ ↦ hY (π.vertex k)

theorem vertexPolymerPartitionFn_pos {m n : ℕ} {Y : ℕ × ℕ → ℝ} (hY : ∀ p, 0 < Y p) :
    0 < vertexPolymerPartitionFn m n Y :=
  Finset.sum_pos (fun π _ ↦ vertexPolymerWeight_pos hY π) Finset.univ_nonempty

theorem vertexPolymerQuenchedProb_nonneg {m n : ℕ} {Y : ℕ × ℕ → ℝ} (hY : ∀ p, 0 < Y p)
    (π : UpRightPath m n) : 0 ≤ vertexPolymerQuenchedProb m n Y π :=
  div_nonneg (vertexPolymerWeight_pos hY π).le (vertexPolymerPartitionFn_pos hY).le

theorem vertexPolymerQuenchedProb_le_one {m n : ℕ} {Y : ℕ × ℕ → ℝ} (hY : ∀ p, 0 < Y p)
    (π : UpRightPath m n) : vertexPolymerQuenchedProb m n Y π ≤ 1 := by
  rw [vertexPolymerQuenchedProb_def, div_le_one (vertexPolymerPartitionFn_pos hY),
    vertexPolymerPartitionFn_def]
  exact Finset.single_le_sum (fun π' _ ↦ (vertexPolymerWeight_pos hY π').le) (Finset.mem_univ π)

theorem sum_vertexPolymerQuenchedProb {m n : ℕ} {Y : ℕ × ℕ → ℝ} (hY : ∀ p, 0 < Y p) :
    ∑ π : UpRightPath m n, vertexPolymerQuenchedProb m n Y π = 1 := by
  simp only [vertexPolymerQuenchedProb_def, ← Finset.sum_div, ← vertexPolymerPartitionFn_def]
  exact div_self (vertexPolymerPartitionFn_pos hY).ne'

theorem edgePolymerWeight_pos {m n : ℕ} {w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ} (hw : ∀ e, 0 < w e)
    (π : UpRightPath m n) : 0 < edgePolymerWeight w π :=
  Finset.prod_pos fun _ _ ↦ hw _

theorem edgePolymerPartitionFn_pos {m n : ℕ} {w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ} (hw : ∀ e, 0 < w e) :
    0 < edgePolymerPartitionFn m n w :=
  Finset.sum_pos (fun π _ ↦ edgePolymerWeight_pos hw π) Finset.univ_nonempty

theorem edgePolymerQuenchedProb_nonneg {m n : ℕ} {w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ} (hw : ∀ e, 0 < w e)
    (π : UpRightPath m n) : 0 ≤ edgePolymerQuenchedProb m n w π :=
  div_nonneg (edgePolymerWeight_pos hw π).le (edgePolymerPartitionFn_pos hw).le

theorem edgePolymerQuenchedProb_le_one {m n : ℕ} {w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ} (hw : ∀ e, 0 < w e)
    (π : UpRightPath m n) : edgePolymerQuenchedProb m n w π ≤ 1 := by
  rw [edgePolymerQuenchedProb_def, div_le_one (edgePolymerPartitionFn_pos hw),
    edgePolymerPartitionFn_def]
  exact Finset.single_le_sum (fun π' _ ↦ (edgePolymerWeight_pos hw π').le) (Finset.mem_univ π)

theorem sum_edgePolymerQuenchedProb {m n : ℕ} {w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ} (hw : ∀ e, 0 < w e) :
    ∑ π : UpRightPath m n, edgePolymerQuenchedProb m n w π = 1 := by
  simp only [edgePolymerQuenchedProb_def, ← Finset.sum_div, ← edgePolymerPartitionFn_def]
  exact div_self (edgePolymerPartitionFn_pos hw).ne'

theorem boxVertexPolymerWeight_pos {m n : ℕ} {Y : BoxSite m n → ℝ} (hY : ∀ p, 0 < Y p)
    (π : UpRightPath m n) : 0 < boxVertexPolymerWeight Y π :=
  Finset.prod_pos fun k _ ↦ hY (π.boxVertex k)

theorem boxVertexPolymerPartitionFn_pos {m n : ℕ} {Y : BoxSite m n → ℝ} (hY : ∀ p, 0 < Y p) :
    0 < boxVertexPolymerPartitionFn m n Y :=
  Finset.sum_pos (fun π _ ↦ boxVertexPolymerWeight_pos hY π) Finset.univ_nonempty

theorem boxVertexPolymerQuenchedProb_nonneg {m n : ℕ} {Y : BoxSite m n → ℝ} (hY : ∀ p, 0 < Y p)
    (π : UpRightPath m n) : 0 ≤ boxVertexPolymerQuenchedProb m n Y π :=
  div_nonneg (boxVertexPolymerWeight_pos hY π).le (boxVertexPolymerPartitionFn_pos hY).le

theorem boxVertexPolymerQuenchedProb_le_one {m n : ℕ} {Y : BoxSite m n → ℝ} (hY : ∀ p, 0 < Y p)
    (π : UpRightPath m n) : boxVertexPolymerQuenchedProb m n Y π ≤ 1 := by
  rw [boxVertexPolymerQuenchedProb_def, div_le_one (boxVertexPolymerPartitionFn_pos hY),
    boxVertexPolymerPartitionFn_def]
  exact Finset.single_le_sum (fun π' _ ↦ (boxVertexPolymerWeight_pos hY π').le)
    (Finset.mem_univ π)

theorem sum_boxVertexPolymerQuenchedProb {m n : ℕ} {Y : BoxSite m n → ℝ} (hY : ∀ p, 0 < Y p) :
    ∑ π : UpRightPath m n, boxVertexPolymerQuenchedProb m n Y π = 1 := by
  simp only [boxVertexPolymerQuenchedProb_def, ← Finset.sum_div,
    ← boxVertexPolymerPartitionFn_def]
  exact div_self (boxVertexPolymerPartitionFn_pos hY).ne'

theorem measurable_boxVertexPolymerWeight {m n : ℕ} (π : UpRightPath m n) :
    Measurable fun Y : BoxSite m n → ℝ ↦ boxVertexPolymerWeight Y π := by
  simp only [boxVertexPolymerWeight_def]
  exact Finset.measurable_prod _ fun k _ ↦ measurable_pi_apply (π.boxVertex k)

theorem measurable_boxVertexPolymerPartitionFn (m n : ℕ) :
    Measurable fun Y : BoxSite m n → ℝ ↦ boxVertexPolymerPartitionFn m n Y := by
  simp only [boxVertexPolymerPartitionFn_def]
  exact Finset.measurable_sum _ fun π _ ↦ measurable_boxVertexPolymerWeight π

theorem measurable_boxVertexPolymerQuenchedProb (m n : ℕ) (π : UpRightPath m n) :
    Measurable fun Y : BoxSite m n → ℝ ↦ boxVertexPolymerQuenchedProb m n Y π :=
  (measurable_boxVertexPolymerWeight π).div (measurable_boxVertexPolymerPartitionFn m n)

theorem integrable_boxVertexPolymerQuenchedProb {m n : ℕ} {μ : Measure (BoxSite m n → ℝ)}
    [IsFiniteMeasure μ] (hpos : ∀ᵐ Y ∂μ, ∀ p, 0 < Y p) (π : UpRightPath m n) :
    Integrable (fun Y ↦ boxVertexPolymerQuenchedProb m n Y π) μ := by
  refine Integrable.of_bound (measurable_boxVertexPolymerQuenchedProb m n π).aestronglyMeasurable
    1 ?_
  filter_upwards [hpos] with Y hY
  rw [Real.norm_eq_abs, abs_of_nonneg (boxVertexPolymerQuenchedProb_nonneg hY π)]
  exact boxVertexPolymerQuenchedProb_le_one hY π

theorem boxVertexPolymerAnnealedProb_nonneg {m n : ℕ} {μ : Measure (BoxSite m n → ℝ)}
    (hpos : ∀ᵐ Y ∂μ, ∀ p, 0 < Y p) (π : UpRightPath m n) :
    0 ≤ boxVertexPolymerAnnealedProb m n μ π := by
  rw [boxVertexPolymerAnnealedProb_def]
  exact integral_nonneg_of_ae (hpos.mono fun Y hY ↦ boxVertexPolymerQuenchedProb_nonneg hY π)

theorem sum_boxVertexPolymerAnnealedProb {m n : ℕ} {μ : Measure (BoxSite m n → ℝ)}
    [IsProbabilityMeasure μ] (hpos : ∀ᵐ Y ∂μ, ∀ p, 0 < Y p) :
    ∑ π : UpRightPath m n, boxVertexPolymerAnnealedProb m n μ π = 1 := by
  simp only [boxVertexPolymerAnnealedProb_def]
  rw [← integral_finsetSum _ fun π _ ↦ integrable_boxVertexPolymerQuenchedProb hpos π]
  have hae : (fun Y ↦ ∑ π : UpRightPath m n, boxVertexPolymerQuenchedProb m n Y π) =ᵐ[μ]
      fun _ ↦ (1 : ℝ) :=
    hpos.mono fun Y hY ↦ sum_boxVertexPolymerQuenchedProb hY
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem isProbabilityMeasure_boxVertexPolymerAnnealedMeasure {m n : ℕ}
    {μ : Measure (BoxSite m n → ℝ)} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ Y ∂μ, ∀ p, 0 < Y p) :
    IsProbabilityMeasure (boxVertexPolymerAnnealedMeasure m n μ) :=
  measure_sum_dirac_isProbability _
    (fun π ↦ boxVertexPolymerAnnealedProb_nonneg hpos π)
    (sum_boxVertexPolymerAnnealedProb hpos)

theorem boxEdgePolymerWeight_pos {m n : ℕ} {w : BoxEdge m n → ℝ} (hw : ∀ e, 0 < w e)
    (π : UpRightPath m n) : 0 < boxEdgePolymerWeight w π :=
  Finset.prod_pos fun k _ ↦ hw (π.boxEdge k)

theorem boxEdgePolymerPartitionFn_pos {m n : ℕ} {w : BoxEdge m n → ℝ} (hw : ∀ e, 0 < w e) :
    0 < boxEdgePolymerPartitionFn m n w :=
  Finset.sum_pos (fun π _ ↦ boxEdgePolymerWeight_pos hw π) Finset.univ_nonempty

theorem boxEdgePolymerQuenchedProb_nonneg {m n : ℕ} {w : BoxEdge m n → ℝ} (hw : ∀ e, 0 < w e)
    (π : UpRightPath m n) : 0 ≤ boxEdgePolymerQuenchedProb m n w π :=
  div_nonneg (boxEdgePolymerWeight_pos hw π).le (boxEdgePolymerPartitionFn_pos hw).le

theorem boxEdgePolymerQuenchedProb_le_one {m n : ℕ} {w : BoxEdge m n → ℝ} (hw : ∀ e, 0 < w e)
    (π : UpRightPath m n) : boxEdgePolymerQuenchedProb m n w π ≤ 1 := by
  rw [boxEdgePolymerQuenchedProb_def, div_le_one (boxEdgePolymerPartitionFn_pos hw),
    boxEdgePolymerPartitionFn_def]
  exact Finset.single_le_sum (fun π' _ ↦ (boxEdgePolymerWeight_pos hw π').le)
    (Finset.mem_univ π)

theorem sum_boxEdgePolymerQuenchedProb {m n : ℕ} {w : BoxEdge m n → ℝ} (hw : ∀ e, 0 < w e) :
    ∑ π : UpRightPath m n, boxEdgePolymerQuenchedProb m n w π = 1 := by
  simp only [boxEdgePolymerQuenchedProb_def, ← Finset.sum_div, ← boxEdgePolymerPartitionFn_def]
  exact div_self (boxEdgePolymerPartitionFn_pos hw).ne'

theorem measurable_boxEdgePolymerWeight {m n : ℕ} (π : UpRightPath m n) :
    Measurable fun w : BoxEdge m n → ℝ ↦ boxEdgePolymerWeight w π := by
  simp only [boxEdgePolymerWeight_def]
  exact Finset.measurable_prod _ fun k _ ↦ measurable_pi_apply (π.boxEdge k)

theorem measurable_boxEdgePolymerPartitionFn (m n : ℕ) :
    Measurable fun w : BoxEdge m n → ℝ ↦ boxEdgePolymerPartitionFn m n w := by
  simp only [boxEdgePolymerPartitionFn_def]
  exact Finset.measurable_sum _ fun π _ ↦ measurable_boxEdgePolymerWeight π

theorem measurable_boxEdgePolymerQuenchedProb (m n : ℕ) (π : UpRightPath m n) :
    Measurable fun w : BoxEdge m n → ℝ ↦ boxEdgePolymerQuenchedProb m n w π :=
  (measurable_boxEdgePolymerWeight π).div (measurable_boxEdgePolymerPartitionFn m n)

theorem integrable_boxEdgePolymerQuenchedProb {m n : ℕ} {μ : Measure (BoxEdge m n → ℝ)}
    [IsFiniteMeasure μ] (hpos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) (π : UpRightPath m n) :
    Integrable (fun w ↦ boxEdgePolymerQuenchedProb m n w π) μ := by
  refine Integrable.of_bound (measurable_boxEdgePolymerQuenchedProb m n π).aestronglyMeasurable
    1 ?_
  filter_upwards [hpos] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (boxEdgePolymerQuenchedProb_nonneg hw π)]
  exact boxEdgePolymerQuenchedProb_le_one hw π

theorem boxEdgePolymerAnnealedProb_nonneg {m n : ℕ} {μ : Measure (BoxEdge m n → ℝ)}
    (hpos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) (π : UpRightPath m n) :
    0 ≤ boxEdgePolymerAnnealedProb m n μ π := by
  rw [boxEdgePolymerAnnealedProb_def]
  exact integral_nonneg_of_ae (hpos.mono fun w hw ↦ boxEdgePolymerQuenchedProb_nonneg hw π)

theorem sum_boxEdgePolymerAnnealedProb {m n : ℕ} {μ : Measure (BoxEdge m n → ℝ)}
    [IsProbabilityMeasure μ] (hpos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) :
    ∑ π : UpRightPath m n, boxEdgePolymerAnnealedProb m n μ π = 1 := by
  simp only [boxEdgePolymerAnnealedProb_def]
  rw [← integral_finsetSum _ fun π _ ↦ integrable_boxEdgePolymerQuenchedProb hpos π]
  have hae : (fun w ↦ ∑ π : UpRightPath m n, boxEdgePolymerQuenchedProb m n w π) =ᵐ[μ]
      fun _ ↦ (1 : ℝ) :=
    hpos.mono fun w hw ↦ sum_boxEdgePolymerQuenchedProb hw
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem isProbabilityMeasure_boxEdgePolymerAnnealedMeasure {m n : ℕ}
    {μ : Measure (BoxEdge m n → ℝ)} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) :
    IsProbabilityMeasure (boxEdgePolymerAnnealedMeasure m n μ) :=
  measure_sum_dirac_isProbability _
    (fun π ↦ boxEdgePolymerAnnealedProb_nonneg hpos π)
    (sum_boxEdgePolymerAnnealedProb hpos)

/-! ### Stationary Log-Gamma Polymer -/

/-- Single-site weight distribution of the stationary log-Gamma polymer with parameters
`α, β > 0`: deterministic `1` at `(0, 0)`, `InvGamma(β, 1)` on the positive `x`-axis,
`InvGamma(α, 1)` on the positive `y`-axis, and `InvGamma(α + β, 1)` in the bulk. -/
noncomputable def statLogGammaSiteLaw (α β : ℝ) (p : ℕ × ℕ) : Measure ℝ :=
  if p = (0, 0) then Measure.dirac 1
  else if p.2 = 0 then TauCeti.Probability.inverseGammaMeasure β 1
  else if p.1 = 0 then TauCeti.Probability.inverseGammaMeasure α 1
  else TauCeti.Probability.inverseGammaMeasure (α + β) 1

theorem statLogGammaSiteLaw_def (α β : ℝ) (p : ℕ × ℕ) :
    statLogGammaSiteLaw α β p =
      if p = (0, 0) then Measure.dirac 1
      else if p.2 = 0 then TauCeti.Probability.inverseGammaMeasure β 1
      else if p.1 = 0 then TauCeti.Probability.inverseGammaMeasure α 1
      else TauCeti.Probability.inverseGammaMeasure (α + β) 1 := by rfl

theorem isProbabilityMeasure_statLogGammaSiteLaw {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p : ℕ × ℕ) : IsProbabilityMeasure (statLogGammaSiteLaw α β p) := by
  rw [statLogGammaSiteLaw_def]
  split_ifs
  · infer_instance
  · exact TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hβ zero_lt_one
  · exact TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hα zero_lt_one
  · exact TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure (add_pos hα hβ) zero_lt_one

theorem ae_pos_statLogGammaSiteLaw (α β : ℝ) (p : ℕ × ℕ) :
    ∀ᵐ x ∂statLogGammaSiteLaw α β p, 0 < x := by
  rw [statLogGammaSiteLaw_def]
  split_ifs
  · simp
  · exact TauCeti.Probability.ae_pos_inverseGammaMeasure β 1
  · exact TauCeti.Probability.ae_pos_inverseGammaMeasure α 1
  · exact TauCeti.Probability.ae_pos_inverseGammaMeasure (α + β) 1

/-- Product environment measure of the stationary log-Gamma polymer on `{0, …, m} × {0, …, n}`. -/
noncomputable def statLogGammaEnvMeasure (α β : ℝ) (m n : ℕ) : Measure (BoxSite m n → ℝ) :=
  Measure.pi fun p : BoxSite m n ↦ statLogGammaSiteLaw α β (p.1.val, p.2.val)

theorem statLogGammaEnvMeasure_def (α β : ℝ) (m n : ℕ) :
    statLogGammaEnvMeasure α β m n =
      Measure.pi fun p : BoxSite m n ↦ statLogGammaSiteLaw α β (p.1.val, p.2.val) := by rfl

theorem isProbabilityMeasure_statLogGammaEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m n : ℕ) : IsProbabilityMeasure (statLogGammaEnvMeasure α β m n) := by
  rw [statLogGammaEnvMeasure_def]
  have : ∀ p : BoxSite m n, IsProbabilityMeasure (statLogGammaSiteLaw α β (p.1.val, p.2.val)) :=
    fun p ↦ isProbabilityMeasure_statLogGammaSiteLaw hα hβ (p.1.val, p.2.val)
  infer_instance

theorem ae_pos_statLogGammaEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    ∀ᵐ Y ∂statLogGammaEnvMeasure α β m n, ∀ p : BoxSite m n, 0 < Y p := by
  rw [statLogGammaEnvMeasure_def]
  have : ∀ p : BoxSite m n, IsProbabilityMeasure (statLogGammaSiteLaw α β (p.1.val, p.2.val)) :=
    fun p ↦ isProbabilityMeasure_statLogGammaSiteLaw hα hβ (p.1.val, p.2.val)
  exact ae_all_pi fun p ↦ ae_pos_statLogGammaSiteLaw α β (p.1.val, p.2.val)

/-- Partition function of the stationary log-Gamma polymer on `{0, …, m} × {0, …, n}`. -/
noncomputable def statLogGammaPartitionFn (m n : ℕ) (Y : BoxSite m n → ℝ) : ℝ :=
  boxVertexPolymerPartitionFn m n Y

theorem statLogGammaPartitionFn_def (m n : ℕ) (Y : BoxSite m n → ℝ) :
    statLogGammaPartitionFn m n Y = boxVertexPolymerPartitionFn m n Y := by rfl

/-- Quenched path probability of the stationary log-Gamma polymer. -/
noncomputable def statLogGammaQuenchedProb (m n : ℕ) (Y : BoxSite m n → ℝ)
    (π : UpRightPath m n) : ℝ :=
  boxVertexPolymerQuenchedProb m n Y π

theorem statLogGammaQuenchedProb_def (m n : ℕ) (Y : BoxSite m n → ℝ) (π : UpRightPath m n) :
    statLogGammaQuenchedProb m n Y π = boxVertexPolymerQuenchedProb m n Y π := by rfl

/-- Annealed path probability of the stationary log-Gamma polymer. -/
noncomputable def statLogGammaAnnealedProb (α β : ℝ) (m n : ℕ) (π : UpRightPath m n) : ℝ :=
  boxVertexPolymerAnnealedProb m n (statLogGammaEnvMeasure α β m n) π

theorem statLogGammaAnnealedProb_def (α β : ℝ) (m n : ℕ) (π : UpRightPath m n) :
    statLogGammaAnnealedProb α β m n π =
      boxVertexPolymerAnnealedProb m n (statLogGammaEnvMeasure α β m n) π := by rfl

/-- Annealed path measure of the stationary log-Gamma polymer on `UpRightPath m n`. -/
noncomputable def statLogGammaAnnealedMeasure (α β : ℝ) (m n : ℕ) : Measure (UpRightPath m n) :=
  boxVertexPolymerAnnealedMeasure m n (statLogGammaEnvMeasure α β m n)

theorem statLogGammaAnnealedMeasure_def (α β : ℝ) (m n : ℕ) :
    statLogGammaAnnealedMeasure α β m n =
      boxVertexPolymerAnnealedMeasure m n (statLogGammaEnvMeasure α β m n) := by rfl

theorem isProbabilityMeasure_statLogGammaAnnealedMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m n : ℕ) : IsProbabilityMeasure (statLogGammaAnnealedMeasure α β m n) := by
  rw [statLogGammaAnnealedMeasure_def]
  have := isProbabilityMeasure_statLogGammaEnvMeasure hα hβ m n
  exact isProbabilityMeasure_boxVertexPolymerAnnealedMeasure
    (ae_pos_statLogGammaEnvMeasure hα hβ m n)

/-! ### Stationary Strict-Weak Polymer -/

/-- Single-edge weight distribution of the stationary strict-weak polymer with parameters
`α, β > 0`: horizontal edges carry `Gamma(α + β, 1)` on the bottom boundary `j = 0` and
`Gamma(α, 1)` above; vertical edges carry reciprocal `Beta(β, α)` on the left boundary `i = 0`
and deterministic `1` in the interior. -/
noncomputable def statStrictWeakEdgeLaw (α β : ℝ) {m n : ℕ} (e : BoxEdge m n) : Measure ℝ :=
  match e with
  | Sum.inl (_, j) => if j.val = 0 then gammaMeasure (α + β) 1 else gammaMeasure α 1
  | Sum.inr (i, _) => if i.val = 0 then (betaMeasure β α).map Inv.inv else Measure.dirac 1

@[simp]
theorem statStrictWeakEdgeLaw_inl (α β : ℝ) {m n : ℕ} (i : Fin m) (j : Fin (n + 1)) :
    statStrictWeakEdgeLaw α β (Sum.inl (i, j) : BoxEdge m n) =
      if j.val = 0 then gammaMeasure (α + β) 1 else gammaMeasure α 1 := by rfl

@[simp]
theorem statStrictWeakEdgeLaw_inr (α β : ℝ) {m n : ℕ} (i : Fin (m + 1)) (j : Fin n) :
    statStrictWeakEdgeLaw α β (Sum.inr (i, j) : BoxEdge m n) =
      if i.val = 0 then (betaMeasure β α).map Inv.inv else Measure.dirac 1 := by rfl

theorem isProbabilityMeasure_statStrictWeakEdgeLaw {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (e : BoxEdge m n) : IsProbabilityMeasure (statStrictWeakEdgeLaw α β e) := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · simp only [statStrictWeakEdgeLaw_inl]
    split_ifs
    · exact isProbabilityMeasure_gammaMeasure (add_pos hα hβ) zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure hα zero_lt_one
  · simp only [statStrictWeakEdgeLaw_inr]
    split_ifs
    · have := isProbabilityMeasureBeta hβ hα
      exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr this
    · infer_instance

theorem ae_pos_statStrictWeakEdgeLaw (α β : ℝ) {m n : ℕ} (e : BoxEdge m n) :
    ∀ᵐ x ∂statStrictWeakEdgeLaw α β e, 0 < x := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · simp only [statStrictWeakEdgeLaw_inl]
    split_ifs
    · exact TauCeti.Probability.ae_pos_gammaMeasure (α + β) 1
    · exact TauCeti.Probability.ae_pos_gammaMeasure α 1
  · simp only [statStrictWeakEdgeLaw_inr]
    split_ifs
    · rw [ae_map_iff measurable_inv.aemeasurable measurableSet_Ioi]
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure β α] with x hx
      exact inv_pos.mpr hx.1
    · simp

/-- Product edge-environment measure of the stationary strict-weak polymer on
`{0, …, m} × {0, …, n}`. -/
noncomputable def statStrictWeakEnvMeasure (α β : ℝ) (m n : ℕ) : Measure (BoxEdge m n → ℝ) :=
  Measure.pi (statStrictWeakEdgeLaw α β)

theorem statStrictWeakEnvMeasure_def (α β : ℝ) (m n : ℕ) :
    statStrictWeakEnvMeasure α β m n = Measure.pi (statStrictWeakEdgeLaw α β) := by rfl

theorem isProbabilityMeasure_statStrictWeakEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m n : ℕ) : IsProbabilityMeasure (statStrictWeakEnvMeasure α β m n) := by
  rw [statStrictWeakEnvMeasure_def]
  have : ∀ e : BoxEdge m n, IsProbabilityMeasure (statStrictWeakEdgeLaw α β e) :=
    fun e ↦ isProbabilityMeasure_statStrictWeakEdgeLaw hα hβ e
  infer_instance

theorem ae_pos_statStrictWeakEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    ∀ᵐ w ∂statStrictWeakEnvMeasure α β m n, ∀ e : BoxEdge m n, 0 < w e := by
  rw [statStrictWeakEnvMeasure_def]
  have : ∀ e : BoxEdge m n, IsProbabilityMeasure (statStrictWeakEdgeLaw α β e) :=
    fun e ↦ isProbabilityMeasure_statStrictWeakEdgeLaw hα hβ e
  exact ae_all_pi fun e ↦ ae_pos_statStrictWeakEdgeLaw α β e

/-- Partition function of the stationary strict-weak polymer on `{0, …, m} × {0, …, n}`. -/
noncomputable def statStrictWeakPartitionFn (m n : ℕ) (w : BoxEdge m n → ℝ) : ℝ :=
  boxEdgePolymerPartitionFn m n w

theorem statStrictWeakPartitionFn_def (m n : ℕ) (w : BoxEdge m n → ℝ) :
    statStrictWeakPartitionFn m n w = boxEdgePolymerPartitionFn m n w := by rfl

/-- Quenched path probability of the stationary strict-weak polymer. -/
noncomputable def statStrictWeakQuenchedProb (m n : ℕ) (w : BoxEdge m n → ℝ)
    (π : UpRightPath m n) : ℝ :=
  boxEdgePolymerQuenchedProb m n w π

theorem statStrictWeakQuenchedProb_def (m n : ℕ) (w : BoxEdge m n → ℝ) (π : UpRightPath m n) :
    statStrictWeakQuenchedProb m n w π = boxEdgePolymerQuenchedProb m n w π := by rfl

/-- Annealed path probability of the stationary strict-weak polymer. -/
noncomputable def statStrictWeakAnnealedProb (α β : ℝ) (m n : ℕ) (π : UpRightPath m n) : ℝ :=
  boxEdgePolymerAnnealedProb m n (statStrictWeakEnvMeasure α β m n) π

theorem statStrictWeakAnnealedProb_def (α β : ℝ) (m n : ℕ) (π : UpRightPath m n) :
    statStrictWeakAnnealedProb α β m n π =
      boxEdgePolymerAnnealedProb m n (statStrictWeakEnvMeasure α β m n) π := by rfl

/-- Annealed path measure of the stationary strict-weak polymer on `UpRightPath m n`. -/
noncomputable def statStrictWeakAnnealedMeasure (α β : ℝ) (m n : ℕ) : Measure (UpRightPath m n) :=
  boxEdgePolymerAnnealedMeasure m n (statStrictWeakEnvMeasure α β m n)

theorem statStrictWeakAnnealedMeasure_def (α β : ℝ) (m n : ℕ) :
    statStrictWeakAnnealedMeasure α β m n =
      boxEdgePolymerAnnealedMeasure m n (statStrictWeakEnvMeasure α β m n) := by rfl

theorem isProbabilityMeasure_statStrictWeakAnnealedMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m n : ℕ) : IsProbabilityMeasure (statStrictWeakAnnealedMeasure α β m n) := by
  rw [statStrictWeakAnnealedMeasure_def]
  have := isProbabilityMeasure_statStrictWeakEnvMeasure hα hβ m n
  exact isProbabilityMeasure_boxEdgePolymerAnnealedMeasure
    (ae_pos_statStrictWeakEnvMeasure hα hβ m n)

/-! ### Concrete Witnesses for `m = 1, n = 1` -/

/-- Every up-right path from `(0, 0)` to `(1, 1)` is either `rightThenUp 1 1` or
`upThenRight 1 1`. -/
theorem upRightPath_one_one_eq (π : UpRightPath 1 1) :
    π = UpRightPath.rightThenUp 1 1 ∨ π = UpRightPath.upThenRight 1 1 := by
  have h0 : π.vertex 0 = (0, 0) := π.start_eq
  have h2 : π.vertex 2 = (1, 1) := π.end_eq
  have hstep := π.step_valid 0
  have hcast : (0 : Fin 2).castSucc = 0 := rfl
  have hsucc : (0 : Fin 2).succ = 1 := rfl
  rw [hcast, hsucc, h0] at hstep
  rcases hstep with hr | hu
  · left
    ext k
    · fin_cases k <;> simp [h0, hr, h2, UpRightPath.rightThenUp_vertex]
    · fin_cases k <;> simp [h0, hr, h2, UpRightPath.rightThenUp_vertex]
  · right
    ext k
    · fin_cases k <;> simp [h0, hu, h2, UpRightPath.upThenRight_vertex]
    · fin_cases k <;> simp [h0, hu, h2, UpRightPath.upThenRight_vertex]

/-- There are exactly two up-right lattice paths from `(0, 0)` to `(1, 1)`. -/
theorem card_upRightPath_one_one : Fintype.card (UpRightPath 1 1) = 2 := by
  have hne : UpRightPath.rightThenUp 1 1 ≠ UpRightPath.upThenRight 1 1 := by
    intro h
    have hv := congrArg (fun π : UpRightPath 1 1 ↦ (π.vertex 1).1) h
    simp [UpRightPath.rightThenUp_vertex, UpRightPath.upThenRight_vertex] at hv
  have huniv : (Finset.univ : Finset (UpRightPath 1 1)) =
      {UpRightPath.rightThenUp 1 1, UpRightPath.upThenRight 1 1} := by
    ext π
    simp [upRightPath_one_one_eq π]
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- The polymer midpoint of `rightThenUp 1 1` is `1`. -/
theorem polymerMidpoint_rightThenUp_one_one :
    polymerMidpoint (le_refl 1) (UpRightPath.rightThenUp 1 1) = 1 := by
  simp [polymerMidpoint_def, UpRightPath.rightThenUp_vertex]

/-- The polymer midpoint of `upThenRight 1 1` is `0`. -/
theorem polymerMidpoint_upThenRight_one_one :
    polymerMidpoint (le_refl 1) (UpRightPath.upThenRight 1 1) = 0 := by
  simp [polymerMidpoint_def, UpRightPath.upThenRight_vertex]

end PaperLib.ProbabilityTheory
