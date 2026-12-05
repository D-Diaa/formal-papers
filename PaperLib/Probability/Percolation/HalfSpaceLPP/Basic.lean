module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Half-Space Directed Last-Passage Percolation: Combinatorics and Comparison Inequalities

Under standard Lean axioms, deterministic foundations for point-to-point directed last-passage
percolation (LPP) on
the full lattice $\mathbb{N}^2$ and the half-quadrant $\{(i, j) \in \mathbb{N}^2 \mid j \le i\}$,
with path weights excluding the starting vertex.

## Main declarations

- Half-quadrant geometry & lattice orders: `halfQuadrant`, `halfSpaceBulk`, `halfSpaceDiag`,
  `halfSpaceHorizBdry`, `halfSpaceVertBdry`, `seLe`, `coordLe`.
- Directed & half-space lattice paths: `IsDirectedPath`, `IsHalfSpacePath`, `pathWeight`,
  `IsDirectedPath.length_eq`, `IsDirectedPath.sum_coords_getElem`, `IsDirectedPath.mem_bounds`,
  `IsDirectedPath.append`, `IsHalfSpacePath.append`, `IsDirectedPath.split_at_mem`,
  `IsHalfSpacePath.split_at_mem`.
- Full-space & half-space LPP times: `restrictedLPP`, `fullSpaceLPP`, `halfSpaceLPP`,
  `pathWeight_le_fullSpaceLPP`, `exists_fullSpaceGeodesic`, `fullSpaceLPP_eq_sSup`,
  `pathWeight_le_halfSpaceLPP`, `exists_halfSpaceGeodesic`, `halfSpaceLPP_eq_sSup`,
  `halfSpaceLPP_le_fullSpaceLPP`, `fullSpaceLPP_mono_weights`, `halfSpaceLPP_mono_weights`,
  `halfSpaceLPP_mono_end`, `halfSpaceLPP_superadd`, `fullSpaceLPP_congr`, `halfSpaceLPP_congr`,
  `measurable_fullSpaceLPP`, `measurable_halfSpaceLPP`.
- Variational formula & anti-diagonal reflection symmetry: `halfSpaceLPP_firstRow_variational`,
  `reflectAntiDiag`, `halfSpaceLPP_add_start_reflect`, `halfSpaceLPP_reflect_zeroRow0_box`,
  `halfSpaceLPP_zero_start_eq_one_start`.
- Discrete IVT & finite-scale comparison inequalities: `discrete_ivt_int`,
  `halfSpaceLPP_sub_le_of_geodesic_inter_bulk`, `halfSpaceLPP_sub_le_of_diag_le`,
  `fullSpaceLPP_sub_le_halfSpaceLPP`, `exists_geodesic_inter_diag_of_seLe`,
  `exists_geodesic_inter_diag_of_start_le`, `exists_geodesic_inter_bulk_of_zero_row0`.
-/

public section

open Finset Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Half-Quadrant Geometry and Lattice Orders -/

section HalfSpaceGeometry

/-- The closed discrete half-quadrant $\{(i, j) \in \mathbb{N}^2 \mid j \le i\}$. -/
def halfQuadrant : Set (ℕ × ℕ) := {p | p.2 ≤ p.1}

lemma halfQuadrant_def : halfQuadrant = {p : ℕ × ℕ | p.2 ≤ p.1} := by rfl

@[simp] lemma mem_halfQuadrant {p : ℕ × ℕ} : p ∈ halfQuadrant ↔ p.2 ≤ p.1 := Iff.rfl

lemma zero_mem_halfQuadrant : (0, 0) ∈ halfQuadrant := by simp

lemma not_mem_halfQuadrant_zero_one : (0, 1) ∉ halfQuadrant := by simp

/-- Strict bulk $\mathcal{B}_k = \{(i, j) \in \mathbb{N}^2 \mid k < i,\ 1 \le j < i\}$. -/
def halfSpaceBulk (k : ℕ) : Set (ℕ × ℕ) := {p | k < p.1 ∧ 1 ≤ p.2 ∧ p.2 < p.1}

lemma halfSpaceBulk_def (k : ℕ) :
    halfSpaceBulk k = {p : ℕ × ℕ | k < p.1 ∧ 1 ≤ p.2 ∧ p.2 < p.1} := by rfl

@[simp] lemma mem_halfSpaceBulk {k : ℕ} {p : ℕ × ℕ} :
    p ∈ halfSpaceBulk k ↔ k < p.1 ∧ 1 ≤ p.2 ∧ p.2 < p.1 := Iff.rfl

lemma halfSpaceBulk_subset_halfQuadrant (k : ℕ) : halfSpaceBulk k ⊆ halfQuadrant :=
  fun _ hp ↦ le_of_lt hp.2.2

private lemma mem_halfSpaceBulk_witness (k : ℕ) : (k + 2, 1) ∈ halfSpaceBulk k := by simp

lemma not_mem_halfSpaceBulk_diag (k : ℕ) : (k + 1, k + 1) ∉ halfSpaceBulk k := by simp

/-- Diagonal $\mathcal{D}_k = \{(i, i) \mid i \ge \max(1, k)\}$ associated with $(k, 0)$. -/
def halfSpaceDiag (k : ℕ) : Set (ℕ × ℕ) := {p | max 1 k ≤ p.1 ∧ p.1 = p.2}

lemma halfSpaceDiag_def (k : ℕ) :
    halfSpaceDiag k = {p : ℕ × ℕ | max 1 k ≤ p.1 ∧ p.1 = p.2} := by rfl

@[simp] lemma mem_halfSpaceDiag {k : ℕ} {p : ℕ × ℕ} :
    p ∈ halfSpaceDiag k ↔ max 1 k ≤ p.1 ∧ p.1 = p.2 := Iff.rfl

lemma halfSpaceDiag_subset_halfQuadrant (k : ℕ) : halfSpaceDiag k ⊆ halfQuadrant :=
  fun _ hp ↦ hp.2.symm.le

private lemma mem_halfSpaceDiag_witness (k : ℕ) : (k + 1, k + 1) ∈ halfSpaceDiag k := by simp

lemma not_mem_halfSpaceDiag_zero (k : ℕ) : (0, 0) ∉ halfSpaceDiag k := by simp

/-- Horizontal boundary $\mathcal{R}_x^E = \{(i, 0) \mid i > k\}$ to the right of $(k, 0)$. -/
def halfSpaceHorizBdry (k : ℕ) : Set (ℕ × ℕ) := {p | k < p.1 ∧ p.2 = 0}

lemma halfSpaceHorizBdry_def (k : ℕ) :
    halfSpaceHorizBdry k = {p : ℕ × ℕ | k < p.1 ∧ p.2 = 0} := by rfl

@[simp] lemma mem_halfSpaceHorizBdry {k : ℕ} {p : ℕ × ℕ} :
    p ∈ halfSpaceHorizBdry k ↔ k < p.1 ∧ p.2 = 0 := Iff.rfl

private lemma mem_halfSpaceHorizBdry_witness (k : ℕ) : (k + 1, 0) ∈ halfSpaceHorizBdry k := by simp

lemma not_mem_halfSpaceHorizBdry_start (k : ℕ) : (k, 0) ∉ halfSpaceHorizBdry k := by simp

/-- Vertical-and-diagonal boundary
$\mathcal{R}_y^E = \{(k, j) \mid 0 \le j < k\} \cup \{(i, i) \mid i \ge k\}$ from $(k, 0)$. -/
def halfSpaceVertBdry (k : ℕ) : Set (ℕ × ℕ) :=
  {p | (p.1 = k ∧ p.2 < k) ∨ (k ≤ p.1 ∧ p.1 = p.2)}

lemma halfSpaceVertBdry_def (k : ℕ) :
    halfSpaceVertBdry k = {p : ℕ × ℕ | (p.1 = k ∧ p.2 < k) ∨ (k ≤ p.1 ∧ p.1 = p.2)} := by rfl

@[simp] lemma mem_halfSpaceVertBdry {k : ℕ} {p : ℕ × ℕ} :
    p ∈ halfSpaceVertBdry k ↔ (p.1 = k ∧ p.2 < k) ∨ (k ≤ p.1 ∧ p.1 = p.2) := Iff.rfl

private lemma mem_halfSpaceVertBdry_witness (k : ℕ) : (k, k) ∈ halfSpaceVertBdry k :=
  Or.inr ⟨le_rfl, rfl⟩

lemma not_mem_halfSpaceVertBdry_bulk (k : ℕ) : (k + 2, 1) ∉ halfSpaceVertBdry k := by simp

/-- South-east (anti-diagonal) partial order $p \preceq q$: $p_1 \le q_1$ and $q_2 \le p_2$. -/
def seLe (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2

@[simp] lemma seLe_iff {p q : ℕ × ℕ} : seLe p q ↔ p.1 ≤ q.1 ∧ q.2 ≤ p.2 := Iff.rfl

lemma seLe_refl (p : ℕ × ℕ) : seLe p p := ⟨le_rfl, le_rfl⟩

lemma seLe_trans {p q r : ℕ × ℕ} (hpq : seLe p q) (hqr : seLe q r) : seLe p r :=
  ⟨hpq.1.trans hqr.1, hqr.2.trans hpq.2⟩

lemma seLe_antisymm {p q : ℕ × ℕ} (hpq : seLe p q) (hqp : seLe q p) : p = q :=
  Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hqp.2 hpq.2)

lemma seLe_zero_one_one_zero : seLe (0, 1) (1, 0) := by simp

lemma not_seLe_one_zero_zero_one : ¬ seLe (1, 0) (0, 1) := by simp

/-- Coordinatewise partial order on $\mathbb{N}^2$: $p_1 \le q_1$ and $p_2 \le q_2$. -/
def coordLe (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

@[simp] lemma coordLe_iff {p q : ℕ × ℕ} : coordLe p q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := Iff.rfl

lemma coordLe_refl (p : ℕ × ℕ) : coordLe p p := ⟨le_rfl, le_rfl⟩

lemma coordLe_trans {p q r : ℕ × ℕ} (hpq : coordLe p q) (hqr : coordLe q r) : coordLe p r :=
  ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩

lemma coordLe_antisymm {p q : ℕ × ℕ} (hpq : coordLe p q) (hqp : coordLe q p) : p = q :=
  Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hpq.2 hqp.2)

lemma coordLe_zero_left (p : ℕ × ℕ) : coordLe (0, 0) p := ⟨Nat.zero_le _, Nat.zero_le _⟩

lemma not_coordLe_one_zero_zero_one : ¬ coordLe (1, 0) (0, 1) := by simp

lemma mem_halfSpaceBulk_union_diag_props {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ halfSpaceBulk k ∪ halfSpaceDiag k) :
    coordLe (k, 0) p ∧ p.2 ≤ p.1 ∧ 1 ≤ p.2 := by
  rcases hp with h | h
  · simp only [mem_halfSpaceBulk] at h; exact ⟨⟨by omega, Nat.zero_le _⟩, by omega, h.2.1⟩
  · simp only [mem_halfSpaceDiag] at h; exact ⟨⟨by omega, Nat.zero_le _⟩, by omega, by omega⟩

end HalfSpaceGeometry

/-! ### 2. Directed and Half-Space Lattice Paths -/

section LatticePaths

/-- Predicate asserting that `π` is an up-right directed lattice path from `a` to `b`. -/
def IsDirectedPath (a b : ℕ × ℕ) (π : List (ℕ × ℕ)) : Prop :=
  π.head? = some a ∧ π.getLast? = some b ∧
    π.IsChain (fun p q ↦ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1))

lemma isDirectedPath_iff {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} :
    IsDirectedPath a b π ↔
      π.head? = some a ∧ π.getLast? = some b ∧
        π.IsChain (fun p q ↦ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)) := Iff.rfl

/-- Predicate asserting that `π` is a directed path from `a` to `b` inside `halfQuadrant`. -/
def IsHalfSpacePath (a b : ℕ × ℕ) (π : List (ℕ × ℕ)) : Prop :=
  IsDirectedPath a b π ∧ ∀ p ∈ π, p.2 ≤ p.1

lemma isHalfSpacePath_iff {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} :
    IsHalfSpacePath a b π ↔ IsDirectedPath a b π ∧ ∀ p ∈ π, p.2 ≤ p.1 := Iff.rfl

/-- Passage weight $\sum_{p \in \pi \setminus \{\mathrm{head}(\pi)\}} W(p)$ excluding the start. -/
def pathWeight (W : ℕ → ℕ → ℝ) (π : List (ℕ × ℕ)) : ℝ :=
  (π.tail.map fun p ↦ W p.1 p.2).sum

lemma pathWeight_def (W : ℕ → ℕ → ℝ) (π : List (ℕ × ℕ)) :
    pathWeight W π = (π.tail.map fun p ↦ W p.1 p.2).sum := by rfl

@[simp] lemma pathWeight_nil (W : ℕ → ℕ → ℝ) : pathWeight W [] = 0 := by rfl

@[simp] lemma pathWeight_singleton (W : ℕ → ℕ → ℝ) (a : ℕ × ℕ) : pathWeight W [a] = 0 := by rfl

@[simp] lemma pathWeight_cons_cons (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    pathWeight W (a :: b :: l) = W b.1 b.2 + pathWeight W (b :: l) := by simp [pathWeight_def]

lemma isDirectedPath_singleton (a : ℕ × ℕ) : IsDirectedPath a a [a] := by
  simp [isDirectedPath_iff]

lemma not_isDirectedPath_nil (a b : ℕ × ℕ) : ¬ IsDirectedPath a b [] := by
  simp [isDirectedPath_iff]

lemma isHalfSpacePath_singleton {a : ℕ × ℕ} (ha : a.2 ≤ a.1) : IsHalfSpacePath a a [a] :=
  ⟨isDirectedPath_singleton a, by simpa using ha⟩

lemma not_isHalfSpacePath_nil (a b : ℕ × ℕ) : ¬ IsHalfSpacePath a b [] := by
  simp [isHalfSpacePath_iff, isDirectedPath_iff]

lemma not_isHalfSpacePath_above_diag : ¬ IsHalfSpacePath (0, 0) (0, 1) [(0, 0), (0, 1)] := by
  rintro ⟨_, h⟩; have := h (0, 1) (by simp); omega

lemma IsDirectedPath.ne_nil {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π) :
    π ≠ [] := by rintro rfl; exact not_isDirectedPath_nil a b h

lemma IsDirectedPath.getElem_zero {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π) :
    π[0]'(List.length_pos_of_ne_nil h.ne_nil) = a := by
  have h0 := h.1; rw [List.head?_eq_getElem?] at h0
  simpa [List.getElem?_eq_getElem (List.length_pos_of_ne_nil h.ne_nil)] using h0

lemma IsDirectedPath.getElem_length_sub_one {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (h : IsDirectedPath a b π) :
    π[π.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos) = b := by
  have hl := h.2.1; rw [List.getLast?_eq_getElem?] at hl
  simpa [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos)]
    using hl

lemma IsDirectedPath.head_mem {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π) :
    a ∈ π := by rw [← h.getElem_zero]; exact List.getElem_mem _

lemma IsDirectedPath.getLast_mem {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π) :
    b ∈ π := by rw [← h.getElem_length_sub_one]; exact List.getElem_mem _

lemma IsDirectedPath.step_getElem {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π)
    {r : ℕ} (hr : r + 1 < π.length) :
    π[r + 1] = ((π[r]'(by omega)).1 + 1, (π[r]'(by omega)).2) ∨
      π[r + 1] = ((π[r]'(by omega)).1, (π[r]'(by omega)).2 + 1) :=
  (List.isChain_iff_getElem).mp h.2.2 r hr

/-- Anti-diagonal indexing: $\pi[r]_1 + \pi[r]_2 = a_1 + a_2 + r$. -/
lemma IsDirectedPath.sum_coords_getElem {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (h : IsDirectedPath a b π) {r : ℕ} (hr : r < π.length) :
    (π[r]).1 + (π[r]).2 = a.1 + a.2 + r := by
  induction r with
  | zero => simp [h.getElem_zero]
  | succ r ih =>
    have ih' := ih (by omega)
    rcases h.step_getElem hr with hs | hs <;> rw [hs] <;> omega

/-- Coordinates along a directed path are weakly increasing in the step index. -/
lemma IsDirectedPath.mono_getElem {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π)
    {i j : ℕ} (hij : i ≤ j) (hj : j < π.length) :
    coordLe (π[i]'(by omega)) (π[j]) := by
  induction j with
  | zero => have hi : i = 0 := by omega
            subst hi; exact coordLe_refl _
  | succ j ih =>
    by_cases hij' : i ≤ j
    · rcases h.step_getElem hj with hs | hs <;>
        exact coordLe_trans (ih hij' (by omega)) (by rw [hs]; simp)
    · have hi : i = j + 1 := by omega
      subst hi; exact coordLe_refl _

lemma IsDirectedPath.coordLe {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π) :
    coordLe a b := by
  have hm := h.mono_getElem (Nat.zero_le _)
    (Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos)
  rwa [h.getElem_zero, h.getElem_length_sub_one] at hm

/-- Every directed path from `a` to `b` has length $(b_1 - a_1) + (b_2 - a_2) + 1$. -/
lemma IsDirectedPath.length_eq {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π) :
    π.length = (b.1 - a.1) + (b.2 - a.2) + 1 := by
  have hpos := List.length_pos_of_ne_nil h.ne_nil
  have hsum := h.sum_coords_getElem (Nat.sub_lt hpos Nat.one_pos)
  rw [h.getElem_length_sub_one] at hsum; have ⟨h1, h2⟩ := h.coordLe; omega

/-- Every vertex on a directed path from `a` to `b` lies in the coordinate box $[a, b]$. -/
lemma IsDirectedPath.mem_bounds {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π)
    {p : ℕ × ℕ} (hp : p ∈ π) :
    a.1 ≤ p.1 ∧ p.1 ≤ b.1 ∧ a.2 ≤ p.2 ∧ p.2 ≤ b.2 := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  have h1 := h.mono_getElem (Nat.zero_le r) hr
  have h2 := h.mono_getElem (show r ≤ π.length - 1 by omega)
    (Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos)
  rw [h.getElem_zero] at h1; rw [h.getElem_length_sub_one] at h2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

lemma IsHalfSpacePath.start_mem_halfQuadrant {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (h : IsHalfSpacePath a b π) : a ∈ halfQuadrant := h.2 a h.1.head_mem

lemma IsHalfSpacePath.end_mem_halfQuadrant {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (h : IsHalfSpacePath a b π) : b ∈ halfQuadrant := h.2 b h.1.getLast_mem

lemma IsDirectedPath.cons {a a' b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (hstep : a' = (a.1 + 1, a.2) ∨ a' = (a.1, a.2 + 1)) (hπ : IsDirectedPath a' b π) :
    IsDirectedPath a b (a :: π) := by
  cases π with
  | nil => exact (hπ.ne_nil rfl).elim
  | cons x xs =>
    have hx : x = a' := by simpa using hπ.1
    subst hx; exact ⟨rfl, by simpa using hπ.2.1, List.IsChain.cons_cons hstep hπ.2.2⟩

lemma IsDirectedPath.snoc {a b' b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsDirectedPath a b' π) (hstep : b = (b'.1 + 1, b'.2) ∨ b = (b'.1, b'.2 + 1)) :
    IsDirectedPath a b (π ++ [b]) := by
  refine ⟨by cases π with | nil => exact (hπ.ne_nil rfl).elim | cons _ _ => simpa using hπ.1,
    by simp, (List.isChain_iff_getElem).mpr fun i hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hi' : i + 1 < π.length
  · simpa [List.getElem_append_left (by omega : i < π.length), List.getElem_append_left hi']
      using hπ.step_getElem hi'
  · have hlen := List.length_pos_of_ne_nil hπ.ne_nil
    have hlt : i < π.length := by omega
    have hle : π.length ≤ i + 1 := by omega
    rw [List.getElem_append_left hlt, List.getElem_append_right hle]
    simpa [show i = π.length - 1 by omega, show i + 1 - π.length = 0 by omega,
      hπ.getElem_length_sub_one] using hstep

lemma pathWeight_snoc (W : ℕ → ℕ → ℝ) {π : List (ℕ × ℕ)} (hπ : π ≠ []) (b : ℕ × ℕ) :
    pathWeight W (π ++ [b]) = pathWeight W π + W b.1 b.2 := by
  cases π with | nil => exact (hπ rfl).elim | cons _ _ => simp [pathWeight_def]

/-- Concatenating two directed paths via `π₁ ++ π₂.tail` yields a directed path. -/
lemma IsDirectedPath.append {a z b : ℕ × ℕ} {π₁ π₂ : List (ℕ × ℕ)}
    (h₁ : IsDirectedPath a z π₁) (h₂ : IsDirectedPath z b π₂) :
    IsDirectedPath a b (π₁ ++ π₂.tail) := by
  cases π₂ with
  | nil => exact (h₂.ne_nil rfl).elim
  | cons y ys =>
    have hy : y = z := by simpa using h₂.1
    subst hy
    induction ys generalizing y π₁ with
    | nil => have hzb : y = b := by simpa using h₂.2.1
             subst hzb; simpa using h₁
    | cons w ws ih =>
      have hstep : w = (y.1 + 1, y.2) ∨ w = (y.1, y.2 + 1) := by
        cases h₂.2.2 with | cons_cons h _ => exact h
      have h₂' : IsDirectedPath w b (w :: ws) :=
        ⟨rfl, by simpa using h₂.2.1, by cases h₂.2.2 with | cons_cons _ h => exact h⟩
      simpa [List.append_assoc] using ih w (h₁.snoc hstep) h₂'

/-- Concatenating two half-space paths yields a half-space path. -/
lemma IsHalfSpacePath.append {a z b : ℕ × ℕ} {π₁ π₂ : List (ℕ × ℕ)}
    (h₁ : IsHalfSpacePath a z π₁) (h₂ : IsHalfSpacePath z b π₂) :
    IsHalfSpacePath a b (π₁ ++ π₂.tail) :=
  ⟨h₁.1.append h₂.1, fun p hp ↦ (List.mem_append.mp hp).elim (h₁.2 p) fun hp' ↦
    h₂.2 p (List.mem_of_mem_tail hp')⟩

lemma pathWeight_append_tail (W : ℕ → ℕ → ℝ) {π₁ : List (ℕ × ℕ)} (h₁ : π₁ ≠ [])
    (π₂ : List (ℕ × ℕ)) :
    pathWeight W (π₁ ++ π₂.tail) = pathWeight W π₁ + pathWeight W π₂ := by
  cases π₁ with | nil => exact (h₁ rfl).elim | cons _ _ => simp [pathWeight_def]

lemma IsDirectedPath.split_at_index {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π)
    {r : ℕ} (hr : r < π.length) :
    IsDirectedPath a (π[r]) (π.take (r + 1)) ∧ IsDirectedPath (π[r]) b (π.drop r) ∧
      π.take (r + 1) ++ (π.drop r).tail = π := by
  have hchain := (List.isChain_iff_getElem).mp h.2.2
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by rw [List.tail_drop]; exact List.take_append_drop _ π⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]; simp [h.getElem_zero]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    simp [List.length_take_of_le (show r + 1 ≤ π.length by omega)]
  · rw [List.isChain_iff_getElem]; intro i hi
    simp only [List.length_take, Nat.min_eq_left (show r + 1 ≤ π.length by omega)] at hi
    simpa using hchain i (by omega)
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]; simp
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    simp [show r + (π.length - r - 1) = π.length - 1 by omega, h.getElem_length_sub_one]
  · rw [List.isChain_iff_getElem]; intro i hi; simp only [List.length_drop] at hi
    simpa [show r + (i + 1) = r + i + 1 by omega] using hchain (r + i) (by omega)

lemma pathWeight_split_at_index (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (h : IsDirectedPath a b π) {r : ℕ} (hr : r < π.length) :
    pathWeight W π = pathWeight W (π.take (r + 1)) + pathWeight W (π.drop r) := by
  obtain ⟨hpre, _, happ⟩ := h.split_at_index hr
  conv_lhs => rw [← happ]
  exact pathWeight_append_tail W hpre.ne_nil _

lemma IsHalfSpacePath.split_at_index {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsHalfSpacePath a b π)
    {r : ℕ} (hr : r < π.length) :
    IsHalfSpacePath a (π[r]) (π.take (r + 1)) ∧ IsHalfSpacePath (π[r]) b (π.drop r) ∧
      π.take (r + 1) ++ (π.drop r).tail = π := by
  obtain ⟨h₁, h₂, happ⟩ := h.1.split_at_index hr
  exact ⟨⟨h₁, fun _ hv ↦ h.2 _ (List.mem_of_mem_take hv)⟩,
    ⟨h₂, fun _ hv ↦ h.2 _ (List.mem_of_mem_drop hv)⟩, happ⟩

/-- Splitting a directed path at any vertex `z ∈ π` into prefix and suffix paths. -/
lemma IsDirectedPath.split_at_mem {a b z : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsDirectedPath a b π)
    (hz : z ∈ π) (W : ℕ → ℕ → ℝ) :
    ∃ π₁ π₂, IsDirectedPath a z π₁ ∧ IsDirectedPath z b π₂ ∧
      π₁ ++ π₂.tail = π ∧ (∀ p ∈ π₁, p ∈ π) ∧ (∀ p ∈ π₂, p ∈ π) ∧
      pathWeight W π = pathWeight W π₁ + pathWeight W π₂ := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz; obtain ⟨h₁, h₂, happ⟩ := h.split_at_index hr
  exact ⟨_, _, h₁, h₂, happ, fun _ ↦ List.mem_of_mem_take, fun _ ↦ List.mem_of_mem_drop,
    pathWeight_split_at_index W h hr⟩

/-- Splitting a half-space path at any vertex `z ∈ π` into half-space prefix and suffix paths. -/
lemma IsHalfSpacePath.split_at_mem {a b z : ℕ × ℕ} {π : List (ℕ × ℕ)} (h : IsHalfSpacePath a b π)
    (hz : z ∈ π) (W : ℕ → ℕ → ℝ) :
    ∃ π₁ π₂, IsHalfSpacePath a z π₁ ∧ IsHalfSpacePath z b π₂ ∧
      π₁ ++ π₂.tail = π ∧ (∀ p ∈ π₁, p ∈ π) ∧ (∀ p ∈ π₂, p ∈ π) ∧
      pathWeight W π = pathWeight W π₁ + pathWeight W π₂ := by
  obtain ⟨π₁, π₂, h₁, h₂, happ, hsub₁, hsub₂, hw⟩ := h.1.split_at_mem hz W
  exact ⟨π₁, π₂, ⟨h₁, fun p hp ↦ h.2 p (hsub₁ p hp)⟩, ⟨h₂, fun p hp ↦ h.2 p (hsub₂ p hp)⟩,
    happ, hsub₁, hsub₂, hw⟩

/-- Horizontal lattice path `[(k, j), (k + 1, j), ..., (n, j)]` for $k \le n$. -/
def horizPath (k n j : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - k + 1)).map fun t ↦ (k + t, j)

lemma horizPath_def (k n j : ℕ) :
    horizPath k n j = (List.range (n - k + 1)).map fun t ↦ (k + t, j) := by rfl

lemma isDirectedPath_horizPath {k n : ℕ} (hkn : k ≤ n) (j : ℕ) :
    IsDirectedPath (k, j) (n, j) (horizPath k n j) := by
  refine ⟨by rw [horizPath_def, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp)]; simp,
    by
      rw [horizPath_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]
      simp; omega,
    (List.isChain_iff_getElem).mpr fun i hi ↦ ?_⟩
  simp only [horizPath_def, List.length_map, List.length_range] at hi
  simp only [horizPath_def, List.getElem_map, List.getElem_range]
  left; exact Prod.ext (by omega) rfl

lemma isHalfSpacePath_horizPath {k n j : ℕ} (hkn : k ≤ n) (hjk : j ≤ k) :
    IsHalfSpacePath (k, j) (n, j) (horizPath k n j) :=
  ⟨isDirectedPath_horizPath hkn j, fun p hp ↦ by
    simp only [horizPath_def, List.mem_map, List.mem_range] at hp
    obtain ⟨t, _, rfl⟩ := hp; omega⟩

lemma pathWeight_horizPath (W : ℕ → ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) (j : ℕ) :
    pathWeight W (horizPath k n j) = ∑ i ∈ Finset.Icc (k + 1) n, W i j := by
  induction n with
  | zero => have hk : k = 0 := by omega
            subst hk; simp [horizPath_def]
  | succ n ih =>
    by_cases hkn' : k ≤ n
    · have hsnoc : horizPath k (n + 1) j = horizPath k n j ++ [(n + 1, j)] := by
        simp only [horizPath_def, show n + 1 - k + 1 = (n - k + 1) + 1 by omega,
          List.range_succ, List.map_append, List.map_singleton]
        congr 2; exact Prod.ext (by omega) rfl
      rw [hsnoc, pathWeight_snoc W (isDirectedPath_horizPath hkn' j).ne_nil, ih hkn',
        show Finset.Icc (k + 1) (n + 1) = insert (n + 1) (Finset.Icc (k + 1) n) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm]
    · have hk : k = n + 1 := by omega
      subst hk; simp [horizPath_def]

end LatticePaths

/-! ### 3. Full-Space and Half-Space Last Passage Times -/

section LastPassageTimes

/-- Dynamic-programming last-passage time restricted to vertices satisfying a decidable predicate
`P : ℕ × ℕ → Prop`, returning $0$ outside the valid domain. -/
def restrictedLPP (P : ℕ × ℕ → Prop) [DecidablePred P]
    (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) : ℝ :=
  if a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ P a ∧ P b then
    if a = b then 0
    else if a.1 < b.1 ∧ P (b.1 - 1, b.2) ∧ a.2 < b.2 ∧ P (b.1, b.2 - 1) then
      max (restrictedLPP P W a (b.1 - 1, b.2)) (restrictedLPP P W a (b.1, b.2 - 1)) + W b.1 b.2
    else if a.1 < b.1 ∧ P (b.1 - 1, b.2) then
      restrictedLPP P W a (b.1 - 1, b.2) + W b.1 b.2
    else if a.2 < b.2 ∧ P (b.1, b.2 - 1) then
      restrictedLPP P W a (b.1, b.2 - 1) + W b.1 b.2
    else 0
  else 0
termination_by (b.1 - a.1) + (b.2 - a.2)
decreasing_by all_goals omega

/-- Point-to-point full-space directed last-passage percolation time $L^\square(a, b)$. -/
def fullSpaceLPP (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) : ℝ := restrictedLPP (fun _ ↦ True) W a b

/-- Point-to-point half-space directed last-passage percolation time $L(a, b)$ on `halfQuadrant`. -/
def halfSpaceLPP (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) : ℝ := restrictedLPP (fun p ↦ p.2 ≤ p.1) W a b

lemma fullSpaceLPP_def (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) :
    fullSpaceLPP W a b = restrictedLPP (fun _ ↦ True) W a b := by rfl

lemma halfSpaceLPP_def (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) :
    halfSpaceLPP W a b = restrictedLPP (fun p ↦ p.2 ≤ p.1) W a b := by rfl

@[simp] lemma restrictedLPP_self (P : ℕ × ℕ → Prop) [DecidablePred P]
    (W : ℕ → ℕ → ℝ) (a : ℕ × ℕ) : restrictedLPP P W a a = 0 := by
  rw [restrictedLPP]; by_cases h : P a <;> simp [h]

lemma restrictedLPP_of_not_valid (P : ℕ × ℕ → Prop) [DecidablePred P]
    (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} (h : ¬ (a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ P a ∧ P b)) :
    restrictedLPP P W a b = 0 := by rw [restrictedLPP, ite_eq_right h]

lemma fullSpaceLPP_of_not_coordLe (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} (h : ¬ coordLe a b) :
    fullSpaceLPP W a b = 0 := restrictedLPP_of_not_valid _ W fun ⟨h1, h2, _, _⟩ ↦ h ⟨h1, h2⟩

@[simp] lemma fullSpaceLPP_self (W : ℕ → ℕ → ℝ) (a : ℕ × ℕ) : fullSpaceLPP W a a = 0 :=
  restrictedLPP_self _ W a

lemma halfSpaceLPP_of_not_valid (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ}
    (h : ¬ (a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a.2 ≤ a.1 ∧ b.2 ≤ b.1)) :
    halfSpaceLPP W a b = 0 := restrictedLPP_of_not_valid _ W h

@[simp] lemma halfSpaceLPP_self (W : ℕ → ℕ → ℝ) (a : ℕ × ℕ) : halfSpaceLPP W a a = 0 :=
  restrictedLPP_self _ W a

private lemma restrictedLPP_add_step_right {P : ℕ × ℕ → Prop} [DecidablePred P]
    (W : ℕ → ℕ → ℝ) {a p : ℕ × ℕ} (h : coordLe a p) (ha : P a) (hp : P p)
    (hp1 : P (p.1 + 1, p.2)) :
    restrictedLPP P W a p + W (p.1 + 1) p.2 ≤ restrictedLPP P W a (p.1 + 1, p.2) := by
  obtain ⟨h1, h2⟩ := h; conv_rhs => rw [restrictedLPP]
  have hdom : a.1 ≤ p.1 + 1 ∧ a.2 ≤ p.2 ∧ P a ∧ P (p.1 + 1, p.2) := ⟨by omega, h2, ha, hp1⟩
  have hne : a ≠ (p.1 + 1, p.2) := fun heq ↦ by have := congrArg Prod.fst heq; dsimp at this; omega
  rw [ite_eq_left hdom, ite_eq_right hne]
  have hL : a.1 < p.1 + 1 ∧ P ((p.1 + 1, p.2).1 - 1, (p.1 + 1, p.2).2) := by
    simpa [Nat.add_sub_cancel] using ⟨by omega, hp⟩
  split_ifs with c1
  · rw [Nat.add_sub_cancel]
    linarith [le_max_left (restrictedLPP P W a p) (restrictedLPP P W a (p.1 + 1, p.2 - 1))]
  · rw [Nat.add_sub_cancel]

private lemma restrictedLPP_add_step_up {P : ℕ × ℕ → Prop} [DecidablePred P]
    (W : ℕ → ℕ → ℝ) {a p : ℕ × ℕ} (h : coordLe a p) (ha : P a) (hp : P p)
    (hp1 : P (p.1, p.2 + 1)) :
    restrictedLPP P W a p + W p.1 (p.2 + 1) ≤ restrictedLPP P W a (p.1, p.2 + 1) := by
  obtain ⟨h1, h2⟩ := h; conv_rhs => rw [restrictedLPP]
  have hdom : a.1 ≤ p.1 ∧ a.2 ≤ p.2 + 1 ∧ P a ∧ P (p.1, p.2 + 1) := ⟨h1, by omega, ha, hp1⟩
  have hne : a ≠ (p.1, p.2 + 1) := fun heq ↦ by have := congrArg Prod.snd heq; dsimp at this; omega
  rw [ite_eq_left hdom, ite_eq_right hne]
  have hU : a.2 < p.2 + 1 ∧ P ((p.1, p.2 + 1).1, (p.1, p.2 + 1).2 - 1) := by
    simpa [Nat.add_sub_cancel] using ⟨by omega, hp⟩
  split_ifs with c1 c2
  · rw [Nat.add_sub_cancel]
    linarith [le_max_right (restrictedLPP P W a (p.1 - 1, p.2 + 1)) (restrictedLPP P W a p)]
  · exact (c1 ⟨c2.1, c2.2, hU.1, hU.2⟩).elim
  · rw [Nat.add_sub_cancel]

private lemma pathWeight_le_restrictedLPP {P : ℕ × ℕ → Prop} [DecidablePred P]
    (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} {π : List (ℕ × ℕ)} (hπ : IsDirectedPath a b π)
    (hP : ∀ p ∈ π, P p) : pathWeight W π ≤ restrictedLPP P W a b := by
  have hprefix : ∀ r (hr : r < π.length),
      pathWeight W (π.take (r + 1)) ≤ restrictedLPP P W a (π[r]) := fun r ↦ by
    induction r with
    | zero =>
      intro hr
      have htake : π.take 1 = [a] := by
        cases π with | nil => exact (hπ.ne_nil rfl).elim | cons x xs =>
          have hx : x = a := by simpa using hπ.1
          subst hx; rfl
      rw [htake, pathWeight_singleton, hπ.getElem_zero, restrictedLPP_self]
    | succ r ih =>
      intro hr
      rw [List.take_succ_eq_append_getElem hr, pathWeight_snoc W (by simp [hπ.ne_nil])]
      have ih' := ih (by omega)
      have hcoord : coordLe a (π[r]'(by omega)) := by
        simpa [hπ.getElem_zero] using hπ.mono_getElem (Nat.zero_le r) (by omega)
      have hpr := hP _ (List.getElem_mem (by omega : r < π.length))
      have hpr1 := hP _ (List.getElem_mem hr)
      rcases hπ.step_getElem hr with hs | hs
      · rw [hs] at hpr1 ⊢
        linarith [restrictedLPP_add_step_right W hcoord (hP a hπ.head_mem) hpr hpr1]
      · rw [hs] at hpr1 ⊢
        linarith [restrictedLPP_add_step_up W hcoord (hP a hπ.head_mem) hpr hpr1]
  have htop := hprefix (π.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hπ.ne_nil) Nat.one_pos)
  rwa [hπ.getElem_length_sub_one, show π.length - 1 + 1 = π.length by
    have := List.length_pos_of_ne_nil hπ.ne_nil; omega, List.take_length] at htop

private lemma exists_geodesic_restrictedLPP {P : ℕ × ℕ → Prop} [DecidablePred P]
    (hstep : ∀ a b : ℕ × ℕ, a.1 ≤ b.1 → a.2 ≤ b.2 → P a → P b → a ≠ b →
      (a.1 < b.1 ∧ P (b.1 - 1, b.2)) ∨ (a.2 < b.2 ∧ P (b.1, b.2 - 1)))
    (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) (h : coordLe a b) (ha : P a) (hb : P b) :
    ∃ π, IsDirectedPath a b π ∧ (∀ p ∈ π, P p) ∧ pathWeight W π = restrictedLPP P W a b := by
  suffices ∀ d (b : ℕ × ℕ), coordLe a b → P b → (b.1 - a.1) + (b.2 - a.2) = d →
      ∃ π, IsDirectedPath a b π ∧ (∀ p ∈ π, P p) ∧ pathWeight W π = restrictedLPP P W a b from
    this ((b.1 - a.1) + (b.2 - a.2)) b h hb rfl
  intro d; induction d with
  | zero =>
    intro b ⟨hb1, hb2⟩ _ hd; have heq : a = b := Prod.ext (by omega) (by omega)
    subst heq; exact ⟨[a], isDirectedPath_singleton a, by simpa using ha, by simp⟩
  | succ d ih =>
    intro b ⟨hb1, hb2⟩ hPb hd; have hne : a ≠ b := by rintro rfl; omega
    rw [restrictedLPP, ite_eq_left ⟨hb1, hb2, ha, hPb⟩, ite_eq_right hne]
    have snoc_P : ∀ {π : List (ℕ × ℕ)}, (∀ p ∈ π, P p) → ∀ p ∈ π ++ [b], P p := fun hP p hp ↦
      (List.mem_append.mp hp).elim (hP p) fun hp' ↦ by
        simp only [List.mem_singleton] at hp'; rwa [hp']
    split_ifs with c1 c2 c3
    · rcases le_total (restrictedLPP P W a (b.1 - 1, b.2))
        (restrictedLPP P W a (b.1, b.2 - 1)) with hle | hle
      · obtain ⟨π, hπ, hPπ, hw⟩ := ih (b.1, b.2 - 1) ⟨hb1, by omega⟩ c1.2.2.2 (by omega)
        exact ⟨π ++ [b], hπ.snoc (Or.inr (Prod.ext rfl (by omega))), snoc_P hPπ,
          by rw [pathWeight_snoc W hπ.ne_nil, hw, max_eq_right hle]⟩
      · obtain ⟨π, hπ, hPπ, hw⟩ := ih (b.1 - 1, b.2) ⟨by omega, hb2⟩ c1.2.1 (by omega)
        exact ⟨π ++ [b], hπ.snoc (Or.inl (Prod.ext (by omega) rfl)), snoc_P hPπ,
          by rw [pathWeight_snoc W hπ.ne_nil, hw, max_eq_left hle]⟩
    · obtain ⟨π, hπ, hPπ, hw⟩ := ih (b.1 - 1, b.2) ⟨by omega, hb2⟩ c2.2 (by omega)
      exact ⟨π ++ [b], hπ.snoc (Or.inl (Prod.ext (by omega) rfl)), snoc_P hPπ,
        by rw [pathWeight_snoc W hπ.ne_nil, hw]⟩
    · obtain ⟨π, hπ, hPπ, hw⟩ := ih (b.1, b.2 - 1) ⟨hb1, by omega⟩ c3.2 (by omega)
      exact ⟨π ++ [b], hπ.snoc (Or.inr (Prod.ext rfl (by omega))), snoc_P hPπ,
        by rw [pathWeight_snoc W hπ.ne_nil, hw]⟩
    · rcases hstep a b hb1 hb2 ha hPb hne with h | h
      · exact (c2 h).elim
      · exact (c3 h).elim

private lemma measurable_restrictedLPP {P : ℕ × ℕ → Prop} [DecidablePred P]
    {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℕ → ℕ → ℝ}
    (hW : ∀ i j, Measurable fun ω ↦ W ω i j) (a b : ℕ × ℕ) :
    Measurable fun ω ↦ restrictedLPP P (W ω) a b := by
  suffices ∀ d (b : ℕ × ℕ), (b.1 - a.1) + (b.2 - a.2) = d →
      Measurable fun ω ↦ restrictedLPP P (W ω) a b from
    this ((b.1 - a.1) + (b.2 - a.2)) b rfl
  intro d; induction d with
  | zero =>
    intro b hd; by_cases hdom : a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ P a ∧ P b
    · have heq : a = b := Prod.ext (by omega) (by omega)
      subst heq; simp only [restrictedLPP_self]; exact measurable_const
    · simp only [restrictedLPP_of_not_valid P _ hdom]; exact measurable_const
  | succ d ih =>
    intro b hd; by_cases hdom : a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ P a ∧ P b
    · have hne : a ≠ b := by rintro rfl; omega
      have hfun : (fun ω ↦ restrictedLPP P (W ω) a b) =
          if a.1 < b.1 ∧ P (b.1 - 1, b.2) ∧ a.2 < b.2 ∧ P (b.1, b.2 - 1) then
            fun ω ↦ max (restrictedLPP P (W ω) a (b.1 - 1, b.2))
              (restrictedLPP P (W ω) a (b.1, b.2 - 1)) + W ω b.1 b.2
          else if a.1 < b.1 ∧ P (b.1 - 1, b.2) then
            fun ω ↦ restrictedLPP P (W ω) a (b.1 - 1, b.2) + W ω b.1 b.2
          else if a.2 < b.2 ∧ P (b.1, b.2 - 1) then
            fun ω ↦ restrictedLPP P (W ω) a (b.1, b.2 - 1) + W ω b.1 b.2
          else fun _ ↦ 0 := by
        funext ω; rw [restrictedLPP, ite_eq_left hdom, ite_eq_right hne]; split_ifs <;> rfl
      rw [hfun]; split_ifs
      · exact ((ih (b.1 - 1, b.2) (by omega)).max (ih (b.1, b.2 - 1) (by omega))).add (hW b.1 b.2)
      · exact (ih (b.1 - 1, b.2) (by omega)).add (hW b.1 b.2)
      · exact (ih (b.1, b.2 - 1) (by omega)).add (hW b.1 b.2)
      · exact measurable_const
    · simp only [restrictedLPP_of_not_valid P _ hdom]; exact measurable_const

/-- Every directed path from `a` to `b` has weight at most `fullSpaceLPP W a b`. -/
theorem pathWeight_le_fullSpaceLPP (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsDirectedPath a b π) : pathWeight W π ≤ fullSpaceLPP W a b :=
  pathWeight_le_restrictedLPP W hπ fun _ _ ↦ trivial

/-- Every half-space path from `a` to `b` has weight at most `halfSpaceLPP W a b`. -/
theorem pathWeight_le_halfSpaceLPP (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsHalfSpacePath a b π) : pathWeight W π ≤ halfSpaceLPP W a b :=
  pathWeight_le_restrictedLPP W hπ.1 hπ.2

/-- Existence of an attaining full-space geodesic whenever `coordLe a b`. -/
theorem exists_fullSpaceGeodesic (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ) (h : coordLe a b) :
    ∃ π, IsDirectedPath a b π ∧ pathWeight W π = fullSpaceLPP W a b := by
  obtain ⟨π, hπ, _, hw⟩ := exists_geodesic_restrictedLPP (P := fun _ ↦ True)
    (fun ⟨x1, x2⟩ ⟨y1, y2⟩ h1 h2 _ _ hne ↦ by
      dsimp at h1 h2; by_cases hlt : x1 < y1
      · exact Or.inl ⟨hlt, trivial⟩
      · exact Or.inr ⟨by simp only [ne_eq, Prod.mk.injEq] at hne; omega, trivial⟩)
    W a b h trivial trivial
  exact ⟨π, hπ, hw⟩

/-- Existence of an attaining half-space geodesic whenever `coordLe a b` and
$a, b \in \mathrm{halfQuadrant}$. -/
theorem exists_halfSpaceGeodesic (W : ℕ → ℕ → ℝ) (a b : ℕ × ℕ)
    (h : coordLe a b) (ha : a.2 ≤ a.1) (hb : b.2 ≤ b.1) :
    ∃ π, IsHalfSpacePath a b π ∧ pathWeight W π = halfSpaceLPP W a b := by
  obtain ⟨π, hπ, hP, hw⟩ := exists_geodesic_restrictedLPP (P := fun p ↦ p.2 ≤ p.1)
    (fun ⟨x1, x2⟩ ⟨y1, y2⟩ h1 h2 hx hy hne ↦ by
      dsimp at h1 h2 hx hy; by_cases hlt : x2 < y2
      · exact Or.inr ⟨hlt, by dsimp; omega⟩
      · have hlt1 : x1 < y1 := by simp only [ne_eq, Prod.mk.injEq] at hne; omega
        exact Or.inl ⟨hlt1, by dsimp; omega⟩)
    W a b h ha hb
  exact ⟨π, ⟨hπ, hP⟩, hw⟩

/-- Variational supremum characterization of `fullSpaceLPP`. -/
theorem fullSpaceLPP_eq_sSup (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} (h : coordLe a b) :
    fullSpaceLPP W a b = sSup {x : ℝ | ∃ π, IsDirectedPath a b π ∧ pathWeight W π = x} := by
  obtain ⟨π₀, hπ₀, hw₀⟩ := exists_fullSpaceGeodesic W a b h
  refine le_antisymm (hw₀ ▸ le_csSup ⟨_, fun _ ⟨_, hπ, hx⟩ ↦ hx ▸ pathWeight_le_fullSpaceLPP W hπ⟩
    ⟨π₀, hπ₀, rfl⟩) (csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨_, hπ, hx⟩ ↦
    hx ▸ pathWeight_le_fullSpaceLPP W hπ)

/-- Variational supremum characterization of `halfSpaceLPP`. -/
theorem halfSpaceLPP_eq_sSup (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ}
    (h : coordLe a b) (ha : a.2 ≤ a.1) (hb : b.2 ≤ b.1) :
    halfSpaceLPP W a b = sSup {x : ℝ | ∃ π, IsHalfSpacePath a b π ∧ pathWeight W π = x} := by
  obtain ⟨π₀, hπ₀, hw₀⟩ := exists_halfSpaceGeodesic W a b h ha hb
  refine le_antisymm (hw₀ ▸ le_csSup ⟨_, fun _ ⟨_, hπ, hx⟩ ↦ hx ▸ pathWeight_le_halfSpaceLPP W hπ⟩
    ⟨π₀, hπ₀, rfl⟩) (csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨_, hπ, hx⟩ ↦
    hx ▸ pathWeight_le_halfSpaceLPP W hπ)

/-- Half-space LPP is bounded above by full-space LPP on the valid half-quadrant domain. -/
theorem halfSpaceLPP_le_fullSpaceLPP (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ}
    (h : coordLe a b) (ha : a.2 ≤ a.1) (hb : b.2 ≤ b.1) :
    halfSpaceLPP W a b ≤ fullSpaceLPP W a b := by
  obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W a b h ha hb
  rw [← hw]; exact pathWeight_le_fullSpaceLPP W hπ.1

private lemma list_sum_map_le {W₁ W₂ : ℕ → ℕ → ℝ} :
    ∀ {l : List (ℕ × ℕ)}, (∀ p ∈ l, W₁ p.1 p.2 ≤ W₂ p.1 p.2) →
      (l.map fun p ↦ W₁ p.1 p.2).sum ≤ (l.map fun p ↦ W₂ p.1 p.2).sum
  | [], _ => le_rfl
  | x :: xs, h => add_le_add (h x (by simp)) (list_sum_map_le fun p hp ↦ h p (by simp [hp]))

private lemma pathWeight_mono {W₁ W₂ : ℕ → ℕ → ℝ} {π : List (ℕ × ℕ)}
    (h : ∀ p ∈ π.tail, W₁ p.1 p.2 ≤ W₂ p.1 p.2) : pathWeight W₁ π ≤ pathWeight W₂ π :=
  list_sum_map_le h

private lemma pathWeight_congr {W₁ W₂ : ℕ → ℕ → ℝ} {π : List (ℕ × ℕ)}
    (h : ∀ p ∈ π.tail, W₁ p.1 p.2 = W₂ p.1 p.2) : pathWeight W₁ π = pathWeight W₂ π :=
  le_antisymm (pathWeight_mono fun p hp ↦ (h p hp).le) (pathWeight_mono fun p hp ↦ (h p hp).ge)

/-- Pointwise weight monotonicity of `fullSpaceLPP`. -/
theorem fullSpaceLPP_mono_weights {W₁ W₂ : ℕ → ℕ → ℝ} {a b : ℕ × ℕ}
    (hW : ∀ p : ℕ × ℕ, a.1 ≤ p.1 → p.1 ≤ b.1 → a.2 ≤ p.2 → p.2 ≤ b.2 → W₁ p.1 p.2 ≤ W₂ p.1 p.2) :
    fullSpaceLPP W₁ a b ≤ fullSpaceLPP W₂ a b := by
  by_cases h : coordLe a b
  · obtain ⟨π, hπ, hw⟩ := exists_fullSpaceGeodesic W₁ a b h
    refine hw ▸ le_trans (pathWeight_mono fun p hp ↦ ?_) (pathWeight_le_fullSpaceLPP W₂ hπ)
    have hb := hπ.mem_bounds (List.mem_of_mem_tail hp); exact hW p hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  · rw [fullSpaceLPP_of_not_coordLe W₁ h, fullSpaceLPP_of_not_coordLe W₂ h]

/-- Pointwise weight monotonicity of `halfSpaceLPP`. -/
theorem halfSpaceLPP_mono_weights {W₁ W₂ : ℕ → ℕ → ℝ} {a b : ℕ × ℕ}
    (hW : ∀ p : ℕ × ℕ, a.1 ≤ p.1 → p.1 ≤ b.1 → a.2 ≤ p.2 → p.2 ≤ b.2 → p.2 ≤ p.1 →
      W₁ p.1 p.2 ≤ W₂ p.1 p.2) :
    halfSpaceLPP W₁ a b ≤ halfSpaceLPP W₂ a b := by
  by_cases h : a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a.2 ≤ a.1 ∧ b.2 ≤ b.1
  · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W₁ a b ⟨h.1, h.2.1⟩ h.2.2.1 h.2.2.2
    refine hw ▸ le_trans (pathWeight_mono fun p hp ↦ ?_) (pathWeight_le_halfSpaceLPP W₂ hπ)
    have hmem := List.mem_of_mem_tail hp; have hb := hπ.1.mem_bounds hmem
    exact hW p hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (hπ.2 p hmem)
  · rw [halfSpaceLPP_of_not_valid W₁ h, halfSpaceLPP_of_not_valid W₂ h]

/-- Congruence of `fullSpaceLPP` under weight agreement on $[a, b]$. -/
theorem fullSpaceLPP_congr {W₁ W₂ : ℕ → ℕ → ℝ} {a b : ℕ × ℕ}
    (hW : ∀ p : ℕ × ℕ, a.1 ≤ p.1 → p.1 ≤ b.1 → a.2 ≤ p.2 → p.2 ≤ b.2 → W₁ p.1 p.2 = W₂ p.1 p.2) :
    fullSpaceLPP W₁ a b = fullSpaceLPP W₂ a b :=
  le_antisymm (fullSpaceLPP_mono_weights fun p h1 h2 h3 h4 ↦ (hW p h1 h2 h3 h4).le)
    (fullSpaceLPP_mono_weights fun p h1 h2 h3 h4 ↦ (hW p h1 h2 h3 h4).ge)

/-- Congruence of `halfSpaceLPP` under weight agreement on $[a, b] \cap \mathrm{halfQuadrant}$. -/
theorem halfSpaceLPP_congr {W₁ W₂ : ℕ → ℕ → ℝ} {a b : ℕ × ℕ}
    (hW : ∀ p : ℕ × ℕ, a.1 ≤ p.1 → p.1 ≤ b.1 → a.2 ≤ p.2 → p.2 ≤ b.2 → p.2 ≤ p.1 →
      W₁ p.1 p.2 = W₂ p.1 p.2) :
    halfSpaceLPP W₁ a b = halfSpaceLPP W₂ a b :=
  le_antisymm (halfSpaceLPP_mono_weights fun p h1 h2 h3 h4 h5 ↦ (hW p h1 h2 h3 h4 h5).le)
    (halfSpaceLPP_mono_weights fun p h1 h2 h3 h4 h5 ↦ (hW p h1 h2 h3 h4 h5).ge)

/-- Superadditivity of `halfSpaceLPP`: $L(a, b) + L(b, c) \le L(a, c)$. -/
theorem halfSpaceLPP_superadd (W : ℕ → ℕ → ℝ) {a b c : ℕ × ℕ}
    (hab : coordLe a b) (hbc : coordLe b c)
    (ha : a.2 ≤ a.1) (hb : b.2 ≤ b.1) (hc : c.2 ≤ c.1) :
    halfSpaceLPP W a b + halfSpaceLPP W b c ≤ halfSpaceLPP W a c := by
  obtain ⟨π₁, hπ₁, hw₁⟩ := exists_halfSpaceGeodesic W a b hab ha hb
  obtain ⟨π₂, hπ₂, hw₂⟩ := exists_halfSpaceGeodesic W b c hbc hb hc
  rw [← hw₁, ← hw₂, ← pathWeight_append_tail W hπ₁.1.ne_nil π₂]
  exact pathWeight_le_halfSpaceLPP W (hπ₁.append hπ₂)

/-- Endpoint monotonicity of `halfSpaceLPP` under nonnegative weights. -/
theorem halfSpaceLPP_mono_end {W : ℕ → ℕ → ℝ} (hW : ∀ i j, j ≤ i → 0 ≤ W i j)
    {a b c : ℕ × ℕ} (hab : coordLe a b) (hbc : coordLe b c)
    (ha : a.2 ≤ a.1) (hb : b.2 ≤ b.1) (hc : c.2 ≤ c.1) :
    halfSpaceLPP W a b ≤ halfSpaceLPP W a c := by
  obtain ⟨π₂, hπ₂, hw₂⟩ := exists_halfSpaceGeodesic W b c hbc hb hc
  have hnonneg : 0 ≤ halfSpaceLPP W b c := by
    rw [← hw₂, ← show pathWeight (fun _ _ ↦ 0) π₂ = 0 by simp [pathWeight_def]]
    exact pathWeight_mono fun p hp ↦ hW p.1 p.2 (hπ₂.2 p (List.mem_of_mem_tail hp))
  linarith [halfSpaceLPP_superadd W hab hbc ha hb hc]

/-- Measurability of `fullSpaceLPP` in a measurable weight field. -/
theorem measurable_fullSpaceLPP {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℕ → ℕ → ℝ}
    (hW : ∀ i j, Measurable fun ω ↦ W ω i j) (a b : ℕ × ℕ) :
    Measurable fun ω ↦ fullSpaceLPP (W ω) a b := measurable_restrictedLPP hW a b

/-- Measurability of `halfSpaceLPP` in a measurable weight field. -/
theorem measurable_halfSpaceLPP {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℕ → ℕ → ℝ}
    (hW : ∀ i j, Measurable fun ω ↦ W ω i j) (a b : ℕ × ℕ) :
    Measurable fun ω ↦ halfSpaceLPP (W ω) a b := measurable_restrictedLPP hW a b

end LastPassageTimes

/-! ### 4. First-Row Variational Formula and Anti-Diagonal Reflection Symmetry -/

section VariationalAndReflection

private lemma directedPath_row_eq_horizPath {k n j : ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsDirectedPath (k, j) (n, j) π) : π = horizPath k n j := by
  have hkn := hπ.coordLe.1
  refine List.ext_getElem
    (by rw [hπ.length_eq, horizPath_def, List.length_map, List.length_range]; omega)
    fun r hr _ ↦ ?_
  have hb := hπ.mem_bounds (List.getElem_mem hr); have hsum := hπ.sum_coords_getElem hr
  simp only [horizPath_def, List.getElem_map, List.getElem_range]
  exact Prod.ext (by omega) (by omega)

private lemma exists_last_row0_index {k N M : ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsDirectedPath (k, 0) (N, M) π) :
    ∃ (r : ℕ) (hr : r < π.length), (π[r]).2 = 0 ∧
      (∀ (s : ℕ) (hs : s < π.length), r < s → 1 ≤ (π[s]).2) ∧
      π.take (r + 1) = horizPath k (π[r]).1 0 := by
  let S : Finset ℕ := (Finset.range π.length).filter fun r ↦ (π[r]?.getD (0, 1)).2 = 0
  have h0S : 0 ∈ S := by simp [S, List.length_pos_of_ne_nil hπ.ne_nil, hπ.getElem_zero]
  set r := S.max' ⟨0, h0S⟩
  have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hrlt : r < π.length := by simpa using (Finset.mem_filter.mp hrS).1
  have hry : (π[r]).2 = 0 := by
    have h := (Finset.mem_filter.mp hrS).2; simpa [List.getElem?_eq_getElem hrlt] using h
  have hpre := (hπ.split_at_index hrlt).1
  rw [show π[r] = ((π[r]).1, 0) from Prod.ext rfl hry] at hpre
  refine ⟨r, hrlt, hry, fun s hs hrs ↦ ?_, directedPath_row_eq_horizPath hpre⟩
  by_contra hlt
  have := Finset.le_max' S s (by simp [S, hs, show (π[s]).2 = 0 by omega]); omega

private lemma last_row0_step_up {k N M : ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsDirectedPath (k, 0) (N, M) π) (hM1 : 1 ≤ M) {r : ℕ} (hr : r < π.length)
    (hry : (π[r]).2 = 0) (hgt : ∀ (s : ℕ) (hs : s < π.length), r < s → 1 ≤ (π[s]).2) :
    ∃ hr1 : r + 1 < π.length, π[r + 1] = ((π[r]).1, 1) := by
  have hr1 : r + 1 < π.length := by
    by_contra hge
    have hlast : π[r] = (N, M) := by convert hπ.getElem_length_sub_one using 2; omega
    rw [hlast] at hry; dsimp at hry; omega
  refine ⟨hr1, ?_⟩
  have h1 := hgt (r + 1) hr1 (Nat.lt_succ_self r)
  rcases hπ.step_getElem hr1 with hs | hs
  · rw [hs] at h1; dsimp at h1; omega
  · rw [hs, hry]

/-- First-row variational formula for half-space LPP with nonnegative inhomogeneous first row. -/
theorem halfSpaceLPP_firstRow_variational {W Wpp : ℕ → ℕ → ℝ} {N M : ℕ} (hMN : M ≤ N)
    (hagree : ∀ i j, 1 ≤ j → W i j = Wpp i j) (hWpp0 : ∀ i, Wpp i 0 = 0)
    (hW0 : ∀ i, 0 ≤ W i 0) :
    halfSpaceLPP W (0, 0) (N, M) =
      Finset.sup' (Finset.range (N + 1)) (by simp)
        (fun k ↦ (∑ i ∈ Finset.Icc 1 k, W i 0) + halfSpaceLPP Wpp (k, 0) (N, M)) := by
  apply le_antisymm
  · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (0, 0) (N, M)
      ⟨Nat.zero_le N, Nat.zero_le M⟩ le_rfl hMN
    obtain ⟨r, hr, hry, hgt, hpre_eq⟩ := exists_last_row0_index hπ.1
    set k := (π[r]).1
    have hkN : k ≤ N := (hπ.1.mem_bounds (List.getElem_mem hr)).2.1
    have hsuf_hs : IsHalfSpacePath (k, 0) (N, M) (π.drop r) := by
      have := (hπ.split_at_index hr).2.1; rwa [show π[r] = (k, 0) from Prod.ext rfl hry] at this
    have hw_suf : pathWeight W (π.drop r) = pathWeight Wpp (π.drop r) :=
      pathWeight_congr fun p hp ↦ by
        rw [List.tail_drop] at hp; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        have hjlt : r + 1 + j < π.length := by simp only [List.length_drop] at hj; omega
        simpa using hagree _ _ (hgt (r + 1 + j) hjlt (by omega))
    have htot :
        pathWeight W π ≤ (∑ i ∈ Finset.Icc 1 k, W i 0) + halfSpaceLPP Wpp (k, 0) (N, M) := by
      rw [pathWeight_split_at_index W hπ.1 hr, hpre_eq, pathWeight_horizPath W (Nat.zero_le k) 0,
        hw_suf]
      linarith [pathWeight_le_halfSpaceLPP Wpp hsuf_hs]
    rw [← hw]
    exact le_trans htot (Finset.le_sup'
      (f := fun k ↦ (∑ i ∈ Finset.Icc 1 k, W i 0) + halfSpaceLPP Wpp (k, 0) (N, M))
      (Finset.mem_range.mpr (by omega)))
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hkN : k ≤ N := by simp only [Finset.mem_range] at hk; omega
    obtain ⟨π₂, hπ₂, hw₂⟩ := exists_halfSpaceGeodesic Wpp (k, 0) (N, M) ⟨hkN, Nat.zero_le M⟩
      (Nat.zero_le k) hMN
    have hπ₁ := isHalfSpacePath_horizPath (Nat.zero_le k) le_rfl
    have hw_le : pathWeight Wpp π₂ ≤ pathWeight W π₂ := pathWeight_mono fun p _ ↦ by
      by_cases hp : p.2 = 0
      · rw [hp, hWpp0]; exact hW0 p.1
      · exact (hagree p.1 p.2 (by omega)).ge
    have hle := pathWeight_le_halfSpaceLPP W (hπ₁.append hπ₂)
    rw [pathWeight_append_tail W hπ₁.1.ne_nil π₂, pathWeight_horizPath W (Nat.zero_le k) 0] at hle
    linarith

/-- Anti-diagonal reflection $(i, j) \mapsto (N - j, N - i)$ on $\{0, \dots, N\}^2$. -/
def reflectAntiDiag (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - p.2, N - p.1)

lemma reflectAntiDiag_def (N : ℕ) (p : ℕ × ℕ) :
    reflectAntiDiag N p = (N - p.2, N - p.1) := by rfl

@[simp] lemma reflectAntiDiag_fst (N : ℕ) (p : ℕ × ℕ) :
    (reflectAntiDiag N p).1 = N - p.2 := by rfl

@[simp] lemma reflectAntiDiag_snd (N : ℕ) (p : ℕ × ℕ) :
    (reflectAntiDiag N p).2 = N - p.1 := by rfl

lemma reflectAntiDiag_involutive {N : ℕ} {p : ℕ × ℕ} (h1 : p.1 ≤ N) (h2 : p.2 ≤ N) :
    reflectAntiDiag N (reflectAntiDiag N p) = p := Prod.ext (by simp; omega) (by simp; omega)

private lemma pathWeight_add_head (W : ℕ → ℕ → ℝ) {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsDirectedPath a b π) :
    pathWeight W π + W a.1 a.2 = (π.map fun p ↦ W p.1 p.2).sum := by
  cases π with
  | nil => exact (hπ.ne_nil rfl).elim
  | cons x xs => have hx : x = a := by simpa using hπ.1
                 subst hx; simp [pathWeight_def, add_comm]

private lemma isHalfSpacePath_reflectAntiDiag {N : ℕ} {a b : ℕ × ℕ} {π : List (ℕ × ℕ)}
    (hπ : IsHalfSpacePath a b π) (hbN : b.1 ≤ N) :
    IsHalfSpacePath (reflectAntiDiag N b) (reflectAntiDiag N a)
      ((π.map (reflectAntiDiag N)).reverse) := by
  have hpos := List.length_pos_of_ne_nil hπ.1.ne_nil
  refine ⟨⟨by rw [List.head?_reverse, List.getLast?_map, hπ.1.2.1]; rfl,
    by rw [List.getLast?_reverse, List.head?_map, hπ.1.1]; rfl,
    (List.isChain_iff_getElem).mpr fun r hr ↦ ?_⟩, fun p hp ↦ ?_⟩
  · simp only [List.length_reverse, List.length_map] at hr
    have hidx1 : π.length - 1 - r < π.length := by omega
    have hstep := hπ.1.step_getElem (r := π.length - 1 - (r + 1)) (by omega)
    simp only [show π.length - 1 - (r + 1) + 1 = π.length - 1 - r by omega] at hstep
    have hq_bd := hπ.1.mem_bounds (List.getElem_mem hidx1)
    have hq_hs := hπ.2 _ (List.getElem_mem hidx1)
    simp only [List.getElem_reverse, List.length_map, List.getElem_map]
    rcases hstep with hs | hs <;> rw [hs] at hq_bd hq_hs ⊢
    · right; exact Prod.ext (by simp) (by simp; omega)
    · left; exact Prod.ext (by simp; omega) (by simp)
  · simp only [List.mem_reverse, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp; have := hπ.2 q hq; simp; omega

private lemma pathWeight_reflectAntiDiag (W : ℕ → ℕ → ℝ) {N : ℕ} {a b : ℕ × ℕ}
    {π : List (ℕ × ℕ)} (hπ : IsHalfSpacePath a b π) (hbN : b.1 ≤ N) :
    pathWeight W π + W a.1 a.2 =
      pathWeight (fun i j ↦ W (N - j) (N - i)) ((π.map (reflectAntiDiag N)).reverse) +
        W b.1 b.2 := by
  let W' : ℕ → ℕ → ℝ := fun i j ↦ W (N - j) (N - i)
  have hπ' := isHalfSpacePath_reflectAntiDiag hπ hbN
  have hsum_eq : (((π.map (reflectAntiDiag N)).reverse).map fun p ↦ W' p.1 p.2).sum =
      (π.map fun p ↦ W p.1 p.2).sum := by
    simp only [List.map_reverse, List.sum_reverse, List.map_map]; congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hbd := hπ.1.mem_bounds hp; have hhs := hπ.2 p hp
    simp only [Function.comp_apply, W', reflectAntiDiag_fst, reflectAntiDiag_snd]; congr 1 <;> omega
  have hW'b : W' (reflectAntiDiag N b).1 (reflectAntiDiag N b).2 = W b.1 b.2 := by
    have hb : b.2 ≤ b.1 := hπ.end_mem_halfQuadrant
    simp only [W', reflectAntiDiag_fst, reflectAntiDiag_snd]; congr 1 <;> omega
  rw [pathWeight_add_head W hπ.1, ← hsum_eq, ← pathWeight_add_head W' hπ'.1, hW'b]

private lemma halfSpaceLPP_add_start_reflect_le (W : ℕ → ℕ → ℝ) {N : ℕ} {a b : ℕ × ℕ}
    (hab : coordLe a b) (ha : a.2 ≤ a.1) (hb : b.2 ≤ b.1) (hbN : b.1 ≤ N) :
    halfSpaceLPP W a b + W a.1 a.2 ≤
      halfSpaceLPP (fun i j ↦ W (N - j) (N - i)) (reflectAntiDiag N b) (reflectAntiDiag N a) +
        W b.1 b.2 := by
  obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W a b hab ha hb
  rw [← hw, pathWeight_reflectAntiDiag W hπ hbN]
  linarith [pathWeight_le_halfSpaceLPP (fun i j ↦ W (N - j) (N - i))
    (isHalfSpacePath_reflectAntiDiag hπ hbN)]

/-- Anti-diagonal reflection symmetry of half-space LPP including endpoint weights. -/
theorem halfSpaceLPP_add_start_reflect (W : ℕ → ℕ → ℝ) {N : ℕ} {a b : ℕ × ℕ}
    (hab : coordLe a b) (ha : a.2 ≤ a.1) (hb : b.2 ≤ b.1) (hbN : b.1 ≤ N) :
    halfSpaceLPP W a b + W a.1 a.2 =
      halfSpaceLPP (fun i j ↦ W (N - j) (N - i)) (reflectAntiDiag N b) (reflectAntiDiag N a) +
        W b.1 b.2 := by
  obtain ⟨hab1, hab2⟩ := hab
  let W' : ℕ → ℕ → ℝ := fun i j ↦ W (N - j) (N - i)
  apply le_antisymm (halfSpaceLPP_add_start_reflect_le W ⟨hab1, hab2⟩ ha hb hbN)
  have h1 := halfSpaceLPP_add_start_reflect_le W' (N := N)
    (a := reflectAntiDiag N b) (b := reflectAntiDiag N a)
    ⟨by simp; omega, by simp; omega⟩ (by simp; omega) (by simp; omega) (by simp)
  rw [reflectAntiDiag_involutive (by omega) (by omega),
    reflectAntiDiag_involutive hbN (by omega)] at h1
  have hW'b : W' (reflectAntiDiag N b).1 (reflectAntiDiag N b).2 = W b.1 b.2 := by
    simp only [W', reflectAntiDiag_fst, reflectAntiDiag_snd]; congr 1 <;> omega
  have hW'a : W' (reflectAntiDiag N a).1 (reflectAntiDiag N a).2 = W a.1 a.2 := by
    simp only [W', reflectAntiDiag_fst, reflectAntiDiag_snd]; congr 1 <;> omega
  have hcongr : halfSpaceLPP (fun i j ↦ W' (N - j) (N - i)) a b = halfSpaceLPP W a b :=
    halfSpaceLPP_congr fun p _ hp2 _ _ hp5 ↦ by simp only [W']; congr 1 <;> omega
  rwa [hW'b, hW'a, hcongr] at h1

/-- When row $0$ has weight $0$ and row $1$ is nonnegative, starting at $(k, 0)$ with
$1 \le k \le N$ and $1 \le M \le N$ steps immediately up to $(k, 1)$. -/
lemma halfSpaceLPP_step_up_row0 {W : ℕ → ℕ → ℝ} (hW0 : ∀ i, W i 0 = 0)
    (hW1 : ∀ i, 1 ≤ i → 0 ≤ W i 1) {k N M : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    halfSpaceLPP W (k, 0) (N, M) = W k 1 + halfSpaceLPP W (k, 1) (N, M) := by
  apply le_antisymm
  · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (k, 0) (N, M) ⟨hkN, Nat.zero_le M⟩
      (Nat.zero_le k) hMN
    obtain ⟨r, hr, hry, hgt, hpre0_eq⟩ := exists_last_row0_index hπ.1
    obtain ⟨hr1, hpr1⟩ := last_row0_step_up hπ.1 hM1 hr hry hgt
    set x := (π[r]).1; have hkx : k ≤ x := (hπ.1.mem_bounds (List.getElem_mem hr)).1
    have hw_pre : pathWeight W (π.take (r + 2)) = W x 1 := by
      rw [List.take_succ_eq_append_getElem hr1, pathWeight_snoc W (by simp [hπ.1.ne_nil]),
        hpre0_eq, pathWeight_horizPath W hkx 0, hpr1]; simp [hW0]
    have hhor := isHalfSpacePath_horizPath hkx hk1
    have hsuf_hs : IsHalfSpacePath (x, 1) (N, M) (π.drop (r + 1)) := by
      have := (hπ.split_at_index hr1).2.1; rwa [hpr1] at this
    have hW_pre_le : W x 1 ≤ W k 1 + ∑ i ∈ Finset.Icc (k + 1) x, W i 1 := by
      by_cases hkx' : k = x
      · subst hkx'; simp
      · linarith [hW1 k hk1, Finset.single_le_sum
          (fun i hi ↦ hW1 i (by simp only [Finset.mem_Icc] at hi; omega))
          (show x ∈ Finset.Icc (k + 1) x by simp; omega)]
    have hcomb := pathWeight_le_halfSpaceLPP W (hhor.append hsuf_hs)
    rw [pathWeight_append_tail W hhor.1.ne_nil, pathWeight_horizPath W hkx 1] at hcomb
    rw [← hw, pathWeight_split_at_index W hπ.1 hr1, hw_pre]; linarith
  · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (k, 1) (N, M) ⟨hkN, hM1⟩ hk1 hMN
    have hπ' : IsHalfSpacePath (k, 0) (N, M) ((k, 0) :: π) :=
      ⟨hπ.1.cons (Or.inr rfl), fun p hp ↦ (List.mem_cons.mp hp).elim
        (fun h ↦ h ▸ Nat.zero_le k) (hπ.2 p)⟩
    have hw' : pathWeight W ((k, 0) :: π) = W k 1 + pathWeight W π := by
      cases π with | nil => exact (hπ.1.ne_nil rfl).elim | cons x xs =>
        have hx : x = (k, 1) := by simpa using hπ.1.1
        subst hx; simp
    rw [← hw, ← hw']; exact pathWeight_le_halfSpaceLPP W hπ'

/-- Reflection identity for point-to-point half-space LPP with zero first row and nonnegative
weights above row $0$. -/
theorem halfSpaceLPP_reflect_zeroRow0_box {W : ℕ → ℕ → ℝ} (hW0 : ∀ i, W i 0 = 0)
    (hW_nonneg : ∀ i j, 1 ≤ j → j ≤ i → 0 ≤ W i j) {k N M : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    halfSpaceLPP W (k, 0) (N, M) =
      halfSpaceLPP (fun i j ↦ if j = 0 then 0 else W (N + 1 - j) (N + 1 - i))
        (N + 1 - M, 0) (N, N + 1 - k) := by
  let W' : ℕ → ℕ → ℝ := fun i j ↦ if j = 0 then 0 else W (N + 1 - j) (N + 1 - i)
  have hW'1 : ∀ i, 1 ≤ i → 0 ≤ W' i 1 := fun i hi ↦ by
    simp only [W', one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hiN : i ≤ N
    · exact hW_nonneg N (N + 1 - i) (by omega) (by omega)
    · rw [show N + 1 - i = 0 by omega, hW0]
  rw [halfSpaceLPP_step_up_row0 hW0 (fun i hi ↦ hW_nonneg i 1 le_rfl hi) hk1 hkN hM1 hMN,
    halfSpaceLPP_step_up_row0 (fun i ↦ by simp [W']) hW'1 (by omega) (by omega) (by omega)
      (by omega)]
  have href := halfSpaceLPP_add_start_reflect W (N := N + 1) (a := (k, 1)) (b := (N, M))
    ⟨hkN, hM1⟩ hk1 hMN (by omega)
  simp only [reflectAntiDiag_def, Nat.add_sub_cancel, Nat.add_sub_cancel_left] at href
  have hcongr :
      halfSpaceLPP (fun i j ↦ W (N + 1 - j) (N + 1 - i)) (N + 1 - M, 1) (N, N + 1 - k) =
        halfSpaceLPP W' (N + 1 - M, 1) (N, N + 1 - k) :=
    halfSpaceLPP_congr fun p _ _ hp3 _ _ ↦ by simp [W', show p.2 ≠ 0 by omega]
  have hW'start : W' (N + 1 - M) 1 = W N M := by
    simp only [W', one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; congr 1; omega
  rw [hcongr] at href; linarith

/-- Starting at $(0, 0)$ equals starting at $(1, 0)$ whenever row $0$ has weight $0$ and
$1 \le N$. -/
theorem halfSpaceLPP_zero_start_eq_one_start {W : ℕ → ℕ → ℝ} (hW0 : ∀ i, W i 0 = 0)
    {N M : ℕ} (hN : 1 ≤ N) :
    halfSpaceLPP W (0, 0) (N, M) = halfSpaceLPP W (1, 0) (N, M) := by
  by_cases hMN : M ≤ N
  · apply le_antisymm
    · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (0, 0) (N, M)
        ⟨Nat.zero_le N, Nat.zero_le M⟩ le_rfl hMN
      have h1lt : 1 < π.length := by have := hπ.1.length_eq; omega
      have h1 : π[1]'h1lt = (1, 0) := by
        have hs := hπ.1.step_getElem (r := 0) h1lt; rw [hπ.1.getElem_zero] at hs
        rcases hs with hs | hs
        · exact hs
        · exfalso; have hmem := hπ.2 _ (List.getElem_mem h1lt)
          rw [hs] at hmem; dsimp at hmem; omega
      have hsuf : IsHalfSpacePath (1, 0) (N, M) (π.drop 1) := by
        have := (hπ.split_at_index h1lt).2.1; rwa [h1] at this
      have hpre : pathWeight W (π.take 2) = 0 := by
        rw [List.take_succ_eq_append_getElem h1lt, pathWeight_snoc W (by simp [hπ.1.ne_nil]), h1,
          hW0 1, show π.take 1 = [(0, 0)] by
            cases π with | nil => exact (hπ.1.ne_nil rfl).elim | cons x _ =>
              have hx : x = (0, 0) := by simpa using hπ.1.1
              subst hx; rfl]
        simp
      rw [← hw, pathWeight_split_at_index W hπ.1 h1lt, hpre, zero_add]
      exact pathWeight_le_halfSpaceLPP W hsuf
    · obtain ⟨π, hπ, hw⟩ := exists_halfSpaceGeodesic W (1, 0) (N, M) ⟨hN, Nat.zero_le M⟩
        (Nat.zero_le 1) hMN
      have hπ' : IsHalfSpacePath (0, 0) (N, M) ((0, 0) :: π) :=
        ⟨hπ.1.cons (Or.inl rfl), fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ h ▸ le_rfl) (hπ.2 p)⟩
      have hw' : pathWeight W ((0, 0) :: π) = pathWeight W π := by
        cases π with | nil => exact (hπ.1.ne_nil rfl).elim | cons x _ =>
          have hx : x = (1, 0) := by simpa using hπ.1.1
          subst hx; simp [hW0 1]
      rw [← hw, ← hw']; exact pathWeight_le_halfSpaceLPP W hπ'
  · rw [halfSpaceLPP_of_not_valid W (by omega), halfSpaceLPP_of_not_valid W (by omega)]

end VariationalAndReflection

/-! ### 5. Discrete IVT and Finite-Scale Comparison Inequalities -/

section ComparisonInequalities

/-- Discrete intermediate value theorem on $\mathbb{N}$: an integer sequence with upward jumps at
most $1$ that is nonpositive at $m$ and nonnegative at $n \ge m$ hits $0$ in $[m, n]$. -/
theorem discrete_ivt_int {f : ℕ → ℤ} {m n : ℕ} (hmn : m ≤ n) (hm : f m ≤ 0) (hn : 0 ≤ f n)
    (hstep : ∀ s, m ≤ s → s < n → f (s + 1) ≤ f s + 1) :
    ∃ s, m ≤ s ∧ s ≤ n ∧ f s = 0 := by
  induction n with
  | zero => have hm0 : m = 0 := by omega
            subst hm0; exact ⟨0, le_rfl, le_rfl, le_antisymm hm hn⟩
  | succ n ih =>
    by_cases hmn' : m ≤ n
    · by_cases hfn : 0 ≤ f n
      · obtain ⟨s, hs1, hs2, hs0⟩ := ih hmn' hfn fun s h1 h2 ↦ hstep s h1 (by omega)
        exact ⟨s, hs1, by omega, hs0⟩
      · have := hstep n hmn' (Nat.lt_succ_self n); exact ⟨n + 1, by omega, le_rfl, by omega⟩
    · have hm1 : m = n + 1 := by omega
      subst hm1; exact ⟨n + 1, le_rfl, le_rfl, le_antisymm hm hn⟩

private lemma directed_paths_end_x_le {a p q : ℕ × ℕ} {π π' : List (ℕ × ℕ)}
    (hπ : IsDirectedPath a q π) (hπ' : IsDirectedPath a p π') (hpq : seLe p q) :
    (π'[min (π.length - 1) (π'.length - 1)]'(by
      have := List.length_pos_of_ne_nil hπ'.ne_nil; omega)).1 ≤
    (π[min (π.length - 1) (π'.length - 1)]'(by
      have := List.length_pos_of_ne_nil hπ.ne_nil; omega)).1 := by
  have hpos := List.length_pos_of_ne_nil hπ.ne_nil
  have hpos' := List.length_pos_of_ne_nil hπ'.ne_nil
  have hrlt : min (π.length - 1) (π'.length - 1) < π.length := by omega
  have hrlt' : min (π.length - 1) (π'.length - 1) < π'.length := by omega
  by_cases hlen : π.length ≤ π'.length
  · have h1 : π[min (π.length - 1) (π'.length - 1)]'hrlt = q := by
      convert hπ.getElem_length_sub_one using 2; omega
    rw [h1]; exact (hπ'.mem_bounds (List.getElem_mem hrlt')).2.1.trans hpq.1
  · have h1 : π'[min (π.length - 1) (π'.length - 1)]'hrlt' = p := by
      convert hπ'.getElem_length_sub_one using 2; omega
    have h2 := (hπ.mem_bounds (List.getElem_mem hrlt)).2.2.2
    have hs1 := hπ.sum_coords_getElem hrlt; have hs2 := hπ'.sum_coords_getElem hrlt'
    rw [h1] at hs2 ⊢; have := hpq.2; omega

private lemma exists_inter_between {a p q : ℕ × ℕ} {π π' : List (ℕ × ℕ)}
    (hπ : IsDirectedPath a q π) (hπ' : IsDirectedPath a p π') (hpq : seLe p q)
    {r₀ : ℕ} (hr₀ : r₀ ≤ min (π.length - 1) (π'.length - 1))
    (hle₀ : (π[r₀]'(by have := List.length_pos_of_ne_nil hπ.ne_nil; omega)).1 ≤
      (π'[r₀]'(by have := List.length_pos_of_ne_nil hπ'.ne_nil; omega)).1) :
    ∃ (r₁ : ℕ) (h1 : r₁ < π.length) (h2 : r₁ < π'.length), r₀ ≤ r₁ ∧ π[r₁] = π'[r₁] := by
  have hpos := List.length_pos_of_ne_nil hπ.ne_nil
  have hpos' := List.length_pos_of_ne_nil hπ'.ne_nil
  let f : ℕ → ℤ := fun s ↦ if hs : s < min π.length π'.length then
    ((π[s]'(by omega)).1 : ℤ) - ((π'[s]'(by omega)).1 : ℤ) else 0
  have hf_r₀ : f r₀ ≤ 0 := by
    simp only [f, show r₀ < min π.length π'.length by omega, ↓reduceDIte]; omega
  have hf_end : 0 ≤ f (min (π.length - 1) (π'.length - 1)) := by
    simp only [f, show min (π.length - 1) (π'.length - 1) < min π.length π'.length by omega,
      ↓reduceDIte]
    have := directed_paths_end_x_le hπ hπ' hpq; omega
  have hf_step : ∀ s, r₀ ≤ s → s < min (π.length - 1) (π'.length - 1) → f (s + 1) ≤ f s + 1 :=
    fun s _ hs ↦ by
      simp only [f, show s < min π.length π'.length by omega,
        show s + 1 < min π.length π'.length by omega, ↓reduceDIte]
      rcases hπ.step_getElem (r := s) (by omega) with ha | ha <;>
        rcases hπ'.step_getElem (r := s) (by omega) with hb | hb <;> rw [ha, hb] <;> dsimp <;> omega
  obtain ⟨r₁, hr₁a, hr₁b, hf0⟩ := discrete_ivt_int hr₀ hf_r₀ hf_end hf_step
  have hr₁1 : r₁ < π.length := by omega
  have hr₁2 : r₁ < π'.length := by omega
  simp only [f, show r₁ < min π.length π'.length by omega, ↓reduceDIte] at hf0
  have hs1 := hπ.sum_coords_getElem hr₁1; have hs2 := hπ'.sum_coords_getElem hr₁2
  exact ⟨r₁, hr₁1, hr₁2, hr₁a, Prod.ext (by omega) (by omega)⟩

/-- Crossing lemma: if a directed path `π` from `a` to `q` hits $\{v \mid v_1 \le v_2\}$ at step
`r`, and `π'` is a half-space path from `a` to `p` with $p \preceq q$, then `π` and `π'` intersect
at some step $r_1 \ge r$. -/
lemma exists_inter_after_aboveDiag {a p q : ℕ × ℕ} {π π' : List (ℕ × ℕ)}
    (hπ : IsDirectedPath a q π) (hπ' : IsHalfSpacePath a p π') (hpq : seLe p q)
    {r : ℕ} (hr : r < π.length) (hdiag : (π[r]).1 ≤ (π[r]).2) :
    ∃ (r₁ : ℕ) (h1 : r₁ < π.length) (h2 : r₁ < π'.length), r ≤ r₁ ∧ π[r₁] = π'[r₁] := by
  have hp_hs : p.2 ≤ p.1 := hπ'.end_mem_halfQuadrant
  have hvy := (hπ.mem_bounds (List.getElem_mem hr)).2.2.2
  have hsum := hπ.sum_coords_getElem hr; have hlen' := hπ'.1.length_eq
  have ⟨ha1, ha2⟩ := hπ'.1.coordLe; have hr' : r < π'.length := by have := hpq.2; omega
  have hsum' := hπ'.1.sum_coords_getElem hr'; have hhs' := hπ'.2 _ (List.getElem_mem hr')
  exact exists_inter_between hπ hπ'.1 hpq (by omega) (by omega)

private lemma last_inter_strict_below {a p q : ℕ × ℕ} {π π' : List (ℕ × ℕ)}
    (hπ : IsDirectedPath a q π) (hπ' : IsHalfSpacePath a p π') (hpq : seLe p q)
    {r₀ : ℕ} (hr₀ : r₀ < π.length) (hr₀' : r₀ < π'.length) (heq₀ : π[r₀] = π'[r₀]) :
    ∃ (r : ℕ) (h1 : r < π.length) (h2 : r < π'.length), r₀ ≤ r ∧ π[r] = π'[r] ∧
      ∀ (s : ℕ) (hs : s < π.length), r < s → (π[s]).2 < (π[s]).1 := by
  let I : Finset ℕ := (Finset.range (min π.length π'.length)).filter fun r ↦ π[r]? = π'[r]?
  have hr₀I : r₀ ∈ I := by simp [I, hr₀, hr₀', heq₀]
  set r := I.max' ⟨r₀, hr₀I⟩; have hrI : r ∈ I := Finset.max'_mem I ⟨r₀, hr₀I⟩
  have hrlt : r < min π.length π'.length := by simpa using (Finset.mem_filter.mp hrI).1
  have h1 : r < π.length := by omega
  have h2 : r < π'.length := by omega
  have hreq : π[r] = π'[r] := by
    have h := (Finset.mem_filter.mp hrI).2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h; exact Option.some.inj h
  refine ⟨r, h1, h2, Finset.le_max' I r₀ hr₀I, hreq, fun s hs hrs ↦ ?_⟩
  by_contra hnot
  obtain ⟨r₁, hr₁1, hr₁2, _, hr₁eq⟩ := exists_inter_after_aboveDiag hπ hπ' hpq hs (by omega)
  have := Finset.le_max' I r₁ (by simp [I, hr₁1, hr₁2, hr₁eq]); omega

private lemma halfSpaceLPP_sub_le_of_inter {W W' : ℕ → ℕ → ℝ} {a p q z : ℕ × ℕ}
    {π π' : List (ℕ × ℕ)}
    (hπ : IsHalfSpacePath a q π) (hπ_opt : pathWeight W π = halfSpaceLPP W a q)
    (hπ' : IsHalfSpacePath a p π') (hπ'_opt : pathWeight W' π' = halfSpaceLPP W' a p)
    (hpq : seLe p q) (hz : z ∈ π) (hz' : z ∈ π')
    (hW_eq : ∀ v, coordLe z v → v.2 < v.1 → W v.1 v.2 = W' v.1 v.2)
    (hW_diag : ∀ i, z.1 ≤ i → z.2 ≤ i → z ≠ (i, i) → W' i i ≤ W i i) :
    halfSpaceLPP W a q - halfSpaceLPP W a p ≤ halfSpaceLPP W' a q - halfSpaceLPP W' a p := by
  obtain ⟨r₀, hr₀, hzr₀⟩ := List.getElem_of_mem hz
  obtain ⟨r₀', hr₀', hzr₀'⟩ := List.getElem_of_mem hz'
  have hr₀_eq : r₀ = r₀' := by
    have h1 := hπ.1.sum_coords_getElem hr₀; have h2 := hπ'.1.sum_coords_getElem hr₀'
    rw [hzr₀] at h1; rw [hzr₀'] at h2; omega
  subst hr₀_eq
  obtain ⟨r, hrlt, hrlt', hr_ge, hreq, hstrict⟩ :=
    last_inter_strict_below hπ.1 hπ' hpq hr₀ hr₀' (by rw [hzr₀, hzr₀'])
  obtain ⟨hpre_hs, hsuf_hs, _⟩ := hπ.split_at_index hrlt
  obtain ⟨hpre'_hs, hsuf'_hs, _⟩ := hπ'.split_at_index hrlt'
  rw [← hreq] at hpre'_hs hsuf'_hs
  have hw_suf_eq : pathWeight W (π.drop r) = pathWeight W' (π.drop r) :=
    pathWeight_congr fun v hv ↦ by
      rw [List.tail_drop] at hv; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hjlt : r + 1 + j < π.length := by simp only [List.length_drop] at hj; omega
      have hzv : coordLe z (π[r + 1 + j]) := by
        simpa [hzr₀] using hπ.1.mono_getElem (show r₀ ≤ r + 1 + j by omega) hjlt
      simpa using hW_eq _ hzv (hstrict (r + 1 + j) hjlt (by omega))
  have hw_suf'_le : pathWeight W' (π'.drop r) ≤ pathWeight W (π'.drop r) :=
    pathWeight_mono fun v hv ↦ by
      rw [List.tail_drop] at hv; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hjlt : r + 1 + j < π'.length := by simp only [List.length_drop] at hj; omega
      have ⟨hzv1, hzv2⟩ : coordLe z (π'[r + 1 + j]) := by
        simpa [hzr₀'] using hπ'.1.mono_getElem (show r₀ ≤ r + 1 + j by omega) hjlt
      have hhs := hπ'.2 _ (List.getElem_mem hjlt)
      by_cases hlt : (π'[r + 1 + j]).2 < (π'[r + 1 + j]).1
      · simpa using (hW_eq _ ⟨hzv1, hzv2⟩ hlt).ge
      · have heq : (π'[r + 1 + j]).1 = (π'[r + 1 + j]).2 := by omega
        have hne : z ≠ ((π'[r + 1 + j]).1, (π'[r + 1 + j]).1) := fun hzeq ↦ by
          have h1 := hπ'.1.sum_coords_getElem hr₀'; have h2 := hπ'.1.sum_coords_getElem hjlt
          rw [hzr₀', hzeq] at h1; dsimp at h1; omega
        simpa [← heq] using hW_diag (π'[r + 1 + j]).1 hzv1 (by omega) hne
  have h1 := pathWeight_le_halfSpaceLPP W (hpre_hs.append hsuf'_hs)
  have h2 := pathWeight_le_halfSpaceLPP W' (hpre'_hs.append hsuf_hs)
  rw [pathWeight_append_tail W hpre_hs.1.ne_nil] at h1
  rw [pathWeight_append_tail W' hpre'_hs.1.ne_nil] at h2
  have hq_eq := pathWeight_split_at_index W hπ.1 hrlt
  have hp_eq := pathWeight_split_at_index W' hπ'.1 hrlt'
  linarith

/-- Finite-scale geodesic crossing comparison inequality on $\mathcal{B}_k$. -/
theorem halfSpaceLPP_sub_le_of_geodesic_inter_bulk {W W' : ℕ → ℕ → ℝ} {k : ℕ}
    {p q : ℕ × ℕ} {π π' : List (ℕ × ℕ)}
    (hW_bulk : ∀ v ∈ halfSpaceBulk k, W v.1 v.2 = W' v.1 v.2)
    (hW_diag : ∀ i, max 1 k ≤ i → W' i i ≤ W i i) (hpq : seLe p q)
    (hπ : IsHalfSpacePath (k, 0) q π) (hπ_opt : pathWeight W π = halfSpaceLPP W (k, 0) q)
    (hπ' : IsHalfSpacePath (k, 0) p π') (hπ'_opt : pathWeight W' π' = halfSpaceLPP W' (k, 0) p)
    (hz : ∃ z ∈ halfSpaceBulk k, z ∈ π ∧ z ∈ π') :
    halfSpaceLPP W (k, 0) q - halfSpaceLPP W (k, 0) p ≤
      halfSpaceLPP W' (k, 0) q - halfSpaceLPP W' (k, 0) p := by
  obtain ⟨z, hz_bulk, hzπ, hzπ'⟩ := hz; simp only [mem_halfSpaceBulk] at hz_bulk
  exact halfSpaceLPP_sub_le_of_inter hπ hπ_opt hπ' hπ'_opt hpq hzπ hzπ'
    (fun v ⟨h1, h2⟩ hvlt ↦ hW_bulk v ⟨by omega, by omega, hvlt⟩)
    (fun i hi1 _ _ ↦ hW_diag i (by omega))

/-- Monotonicity of half-space LPP increments in the diagonal weights for all real weights
agreeing strictly below the diagonal for $i \ge k$. -/
theorem halfSpaceLPP_sub_le_of_diag_le {W W' : ℕ → ℕ → ℝ} {k : ℕ} {p q : ℕ × ℕ}
    (hW_off : ∀ i j, k ≤ i → j < i → W i j = W' i j)
    (hW_diag : ∀ i, max 1 k ≤ i → W' i i ≤ W i i)
    (hp : p ∈ halfSpaceBulk k ∪ halfSpaceDiag k)
    (hq : q ∈ halfSpaceBulk k ∪ halfSpaceDiag k) (hpq : seLe p q) :
    halfSpaceLPP W (k, 0) q - halfSpaceLPP W (k, 0) p ≤
      halfSpaceLPP W' (k, 0) q - halfSpaceLPP W' (k, 0) p := by
  obtain ⟨hp_le, hp_hs, _⟩ := mem_halfSpaceBulk_union_diag_props hp
  obtain ⟨hq_le, hq_hs, _⟩ := mem_halfSpaceBulk_union_diag_props hq
  obtain ⟨π, hπ, hπ_opt⟩ := exists_halfSpaceGeodesic W (k, 0) q hq_le (Nat.zero_le k) hq_hs
  obtain ⟨π', hπ', hπ'_opt⟩ := exists_halfSpaceGeodesic W' (k, 0) p hp_le (Nat.zero_le k) hp_hs
  exact halfSpaceLPP_sub_le_of_inter hπ hπ_opt hπ' hπ'_opt hpq hπ.1.head_mem hπ'.1.head_mem
    (fun v hzv hvlt ↦ hW_off v.1 v.2 hzv.1 hvlt)
    (fun i hi1 _ hne ↦ hW_diag i (by
      by_cases hk0 : k = 0
      · subst hk0; by_contra hlt; exact hne (by simp [show i = 0 by omega])
      · omega))

/-- Comparison between full-space and half-space LPP increments for general ordered points in
`halfQuadrant`: $L^\square(a, q) - L^\square(a, p) \le L(a, q) - L(a, p)$. -/
theorem fullSpaceLPP_sub_le_halfSpaceLPP_of_seLe (W : ℕ → ℕ → ℝ) {a p q : ℕ × ℕ}
    (hap : coordLe a p) (haq : coordLe a q)
    (ha : a.2 ≤ a.1) (hp : p.2 ≤ p.1) (hpq : seLe p q) :
    fullSpaceLPP W a q - fullSpaceLPP W a p ≤ halfSpaceLPP W a q - halfSpaceLPP W a p := by
  obtain ⟨π, hπ, hπ_opt⟩ := exists_fullSpaceGeodesic W a q haq
  obtain ⟨π', hπ', hπ'_opt⟩ := exists_halfSpaceGeodesic W a p hap ha hp
  obtain ⟨r, hrlt, hrlt', _, hreq, hstrict⟩ := last_inter_strict_below hπ hπ' hpq
    (List.length_pos_of_ne_nil hπ.ne_nil) (List.length_pos_of_ne_nil hπ'.1.ne_nil)
    (by rw [hπ.getElem_zero, hπ'.1.getElem_zero])
  obtain ⟨hpre, hsuf, _⟩ := hπ.split_at_index hrlt
  obtain ⟨hpre'_hs, hsuf'_hs, _⟩ := hπ'.split_at_index hrlt'
  rw [← hreq] at hpre'_hs hsuf'_hs
  have hsuf_hs : IsHalfSpacePath (π[r]) q (π.drop r) :=
    ⟨hsuf, fun v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hjlt : r + j < π.length := by simp only [List.length_drop] at hj; omega
      by_cases hj0 : j = 0
      · subst hj0; rw [show (π.drop r)[0]'hj = π'[r] by simpa using hreq]
        exact hπ'.2 _ (List.getElem_mem hrlt')
      · simpa using le_of_lt (hstrict (r + j) hjlt (by omega))⟩
  have h1 := pathWeight_le_fullSpaceLPP W (hpre.append hsuf'_hs.1)
  have h2 := pathWeight_le_halfSpaceLPP W (hpre'_hs.append hsuf_hs)
  rw [pathWeight_append_tail W hpre.ne_nil] at h1
  rw [pathWeight_append_tail W hpre'_hs.1.ne_nil] at h2
  have hq_eq := pathWeight_split_at_index W hπ hrlt
  have hp_eq := pathWeight_split_at_index W hπ'.1 hrlt'
  linarith

/-- Comparison between full-space and half-space LPP increments from $(k, 0)$ for all real weight
arrays $W$ and $p, q \in \mathcal{B}_k \cup \mathcal{D}_k$ with $p \preceq q$. -/
theorem fullSpaceLPP_sub_le_halfSpaceLPP (W : ℕ → ℕ → ℝ) {k : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ halfSpaceBulk k ∪ halfSpaceDiag k)
    (hq : q ∈ halfSpaceBulk k ∪ halfSpaceDiag k) (hpq : seLe p q) :
    fullSpaceLPP W (k, 0) q - fullSpaceLPP W (k, 0) p ≤
      halfSpaceLPP W (k, 0) q - halfSpaceLPP W (k, 0) p := by
  obtain ⟨hp_le, hp_hs, _⟩ := mem_halfSpaceBulk_union_diag_props hp
  obtain ⟨hq_le, _, _⟩ := mem_halfSpaceBulk_union_diag_props hq
  exact fullSpaceLPP_sub_le_halfSpaceLPP_of_seLe W hp_le hq_le (Nat.zero_le k) hp_hs hpq

/-- Monotonicity of geodesic diagonal hitting in `seLe`: if a half-space geodesic from `a` to `q`
visits a diagonal vertex `v` ($v_1 = v_2$), then there exists a half-space geodesic from `a` to
$p \preceq q$ visiting `v`. -/
theorem exists_geodesic_inter_diag_of_seLe (W : ℕ → ℕ → ℝ) {a p q v : ℕ × ℕ}
    {π : List (ℕ × ℕ)} (hap : coordLe a p) (hp : p.2 ≤ p.1) (hpq : seLe p q)
    (hπ : IsHalfSpacePath a q π) (hπ_opt : pathWeight W π = halfSpaceLPP W a q)
    (hv_mem : v ∈ π) (hv_diag : v.1 = v.2) :
    ∃ π', IsHalfSpacePath a p π' ∧ pathWeight W π' = halfSpaceLPP W a p ∧ v ∈ π' := by
  obtain ⟨π', hπ', hπ'_opt⟩ := exists_halfSpaceGeodesic W a p hap hπ.start_mem_halfQuadrant hp
  obtain ⟨r, hr, hvr⟩ := List.getElem_of_mem hv_mem
  obtain ⟨r₁, hr₁lt, hr₁lt', hr₁_ge, hreq⟩ :=
    exists_inter_after_aboveDiag hπ.1 hπ' hpq hr (by rw [hvr, hv_diag])
  obtain ⟨hpre_hs, hsuf_hs, _⟩ := hπ.split_at_index hr₁lt
  obtain ⟨hpre'_hs, hsuf'_hs, _⟩ := hπ'.split_at_index hr₁lt'
  rw [← hreq] at hpre'_hs hsuf'_hs
  have h1 := pathWeight_le_halfSpaceLPP W (hpre_hs.append hsuf'_hs)
  have h2 := pathWeight_le_halfSpaceLPP W (hpre'_hs.append hsuf_hs)
  rw [pathWeight_append_tail W hpre_hs.1.ne_nil] at h1
  rw [pathWeight_append_tail W hpre'_hs.1.ne_nil] at h2
  have hq_eq := pathWeight_split_at_index W hπ.1 hr₁lt
  have hp_eq := pathWeight_split_at_index W hπ'.1 hr₁lt'
  have hv_pre : v ∈ π.take (r₁ + 1) := by
    rw [← hvr]
    have hidx : r < (π.take (r₁ + 1)).length := by rw [List.length_take_of_le (by omega)]; omega
    rw [← show (π.take (r₁ + 1))[r]'hidx = π[r] by simp]; exact List.getElem_mem hidx
  refine ⟨π.take (r₁ + 1) ++ (π'.drop r₁).tail, hpre_hs.append hsuf'_hs, ?_,
    List.mem_append_left _ hv_pre⟩
  rw [pathWeight_append_tail W hpre_hs.1.ne_nil]; linarith

/-- Monotonicity of geodesic diagonal hitting in the starting point along row $0$: if $k_1 \le k_2$
and a half-space geodesic from $(k_2, 0)$ to $p$ visits a diagonal vertex $v$, then there exists
a half-space geodesic from $(k_1, 0)$ to $p$ visiting $v$. -/
theorem exists_geodesic_inter_diag_of_start_le (W : ℕ → ℕ → ℝ) {k₁ k₂ : ℕ} {p v : ℕ × ℕ}
    {π : List (ℕ × ℕ)} (hk : k₁ ≤ k₂) (hπ : IsHalfSpacePath (k₂, 0) p π)
    (hπ_opt : pathWeight W π = halfSpaceLPP W (k₂, 0) p) (hv_mem : v ∈ π) (hv_diag : v.1 = v.2) :
    ∃ π', IsHalfSpacePath (k₁, 0) p π' ∧ pathWeight W π' = halfSpaceLPP W (k₁, 0) p ∧ v ∈ π' := by
  let N := p.1; let W' : ℕ → ℕ → ℝ := fun i j ↦ W (N - j) (N - i)
  have hk₂N : k₂ ≤ N := hπ.1.coordLe.1; have hp_hs : p.2 ≤ N := hπ.end_mem_halfQuadrant
  have hπ_ref := isHalfSpacePath_reflectAntiDiag (N := N) hπ le_rfl
  have hπ_ref_opt : pathWeight W' ((π.map (reflectAntiDiag N)).reverse) =
      halfSpaceLPP W' (reflectAntiDiag N p) (reflectAntiDiag N (k₂, 0)) := by
    have h1 := pathWeight_reflectAntiDiag W (N := N) hπ le_rfl
    have h2 := halfSpaceLPP_add_start_reflect W (N := N) hπ.1.coordLe (Nat.zero_le k₂) hp_hs le_rfl
    linarith
  obtain ⟨γ, hγ, hγ_opt, hv_γ⟩ := exists_geodesic_inter_diag_of_seLe W'
    (a := reflectAntiDiag N p) (p := reflectAntiDiag N (k₁, 0)) (q := reflectAntiDiag N (k₂, 0))
    (v := reflectAntiDiag N v) ⟨by simp, by simp; omega⟩ (by simp)
    ⟨by simp, by simp; omega⟩ hπ_ref hπ_ref_opt
    (by simp only [List.mem_reverse, List.mem_map]; exact ⟨v, hv_mem, rfl⟩) (by simp [hv_diag])
  let π' := (γ.map (reflectAntiDiag N)).reverse
  have hπ'_hs : IsHalfSpacePath (k₁, 0) p π' := by
    have htmp := isHalfSpacePath_reflectAntiDiag (N := N) hγ (by simp)
    rwa [reflectAntiDiag_involutive (by omega) (Nat.zero_le N),
      reflectAntiDiag_involutive le_rfl hp_hs] at htmp
  have hπ'_back : (π'.map (reflectAntiDiag N)).reverse = γ := by
    simp only [π', List.map_reverse, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id γ]
    refine List.map_congr_left fun u hu ↦ ?_
    have hbd := hγ.1.mem_bounds hu
    exact reflectAntiDiag_involutive (by simpa using hbd.2.1)
      (by have := hbd.2.2.2; simp only [reflectAntiDiag_snd] at this; omega)
  have hπ'_opt : pathWeight W π' = halfSpaceLPP W (k₁, 0) p := by
    have h1 := pathWeight_reflectAntiDiag W (N := N) hπ'_hs le_rfl; rw [hπ'_back] at h1
    have h2 := halfSpaceLPP_add_start_reflect W (N := N) hπ'_hs.1.coordLe (Nat.zero_le k₁) hp_hs
      le_rfl
    linarith
  refine ⟨π', hπ'_hs, hπ'_opt, ?_⟩
  have hv_bd := hπ.1.mem_bounds hv_mem; have hv_hs := hπ.2 v hv_mem
  simp only [π', List.mem_reverse, List.mem_map]
  exact ⟨reflectAntiDiag N v, hv_γ, reflectAntiDiag_involutive hv_bd.2.1 (by omega)⟩

private lemma geodesic_from_origin_steps {W : ℕ → ℕ → ℝ} (hW0 : ∀ i, W i 0 = 0)
    (hWpos : ∀ i j, 1 ≤ j → j ≤ i → 0 < W i j) {q : ℕ × ℕ}
    (hq : q ∈ halfSpaceBulk 0 ∪ halfSpaceDiag 0) (hq2 : 2 ≤ q.1)
    {π : List (ℕ × ℕ)} (hπ : IsHalfSpacePath (0, 0) q π)
    (hπ_opt : pathWeight W π = halfSpaceLPP W (0, 0) q) :
    ∃ h3lt : 3 < π.length, π[2]'(by omega) = (1, 1) ∧ π[3]'h3lt = (2, 1) := by
  obtain ⟨_, hq_hs, hq_y⟩ := mem_halfSpaceBulk_union_diag_props hq
  have hlen : π.length = q.1 + q.2 + 1 := by simpa using hπ.1.length_eq
  have h3lt : 3 < π.length := by omega
  have h1 : π[1]'(by omega) = (1, 0) := by
    have hs := hπ.1.step_getElem (r := 0) (by omega); rw [hπ.1.getElem_zero] at hs
    rcases hs with hs | hs
    · exact hs
    · exfalso; have hmem := hπ.2 _ (List.getElem_mem (by omega : 1 < π.length))
      rw [hs] at hmem; dsimp at hmem; omega
  have h2 : π[2]'(by omega) = (1, 1) := by
    by_contra hne
    have h2_eq : π[2]'(by omega) = (2, 0) := by
      have hs := hπ.1.step_getElem (r := 1) (by omega); rw [h1] at hs
      rcases hs with hs | hs; exacts [hs, (hne hs).elim]
    obtain ⟨r, hr, hry, hgt, hpre0_eq⟩ := exists_last_row0_index hπ.1
    have hr_ge : 2 ≤ r := by
      by_contra hlt; have := hgt 2 (by omega) (by omega); rw [h2_eq] at this; dsimp at this; omega
    obtain ⟨hr1, hpr1⟩ := last_row0_step_up hπ.1 hq_y hr hry hgt
    have hrx : (π[r]).1 = r := by have := hπ.1.sum_coords_getElem hr; omega
    rw [hrx] at hpre0_eq hpr1
    have hw_pre : pathWeight W (π.take (r + 2)) = W r 1 := by
      rw [List.take_succ_eq_append_getElem hr1, pathWeight_snoc W (by simp [hπ.1.ne_nil]),
        hpre0_eq, pathWeight_horizPath W (Nat.zero_le r) 0, hpr1]; simp [hW0]
    have hhor := isHalfSpacePath_horizPath (show 1 ≤ r by omega) le_rfl
    let altPre := (0, 0) :: (1, 0) :: horizPath 1 r 1
    have haltPre_hs : IsHalfSpacePath (0, 0) (r, 1) altPre := by
      have h10 : IsHalfSpacePath (1, 0) (r, 1) ((1, 0) :: horizPath 1 r 1) :=
        ⟨hhor.1.cons (Or.inr rfl), fun u hu ↦ (List.mem_cons.mp hu).elim
          (fun h ↦ h ▸ Nat.zero_le 1) (hhor.2 u)⟩
      exact ⟨h10.1.cons (Or.inl rfl), fun u hu ↦ (List.mem_cons.mp hu).elim
        (fun h ↦ h ▸ le_rfl) (h10.2 u)⟩
    have hw_altPre : pathWeight W altPre = W 1 1 + ∑ i ∈ Finset.Icc 2 r, W i 1 := by
      have hhead := hhor.1.1
      cases hhl : horizPath 1 r 1 with
      | nil => exact (hhor.1.ne_nil hhl).elim
      | cons x xs =>
        have hx : x = (1, 1) := by rw [hhl] at hhead; simpa using hhead
        subst hx
        have hpw : pathWeight W ((1, 1) :: xs) = ∑ i ∈ Finset.Icc 2 r, W i 1 := by
          rw [← hhl, pathWeight_horizPath W (show 1 ≤ r by omega) 1]
        simp only [altPre, hhl, pathWeight_cons_cons, hW0 1, zero_add, hpw]
    have hlt_pre : W r 1 < pathWeight W altPre := by
      rw [hw_altPre]
      linarith [hWpos 1 1 le_rfl le_rfl, Finset.single_le_sum
        (fun i hi ↦ (hWpos i 1 le_rfl (by simp only [Finset.mem_Icc] at hi; omega)).le)
        (show r ∈ Finset.Icc 2 r by simp; omega)]
    have hsuf_hs : IsHalfSpacePath (r, 1) q (π.drop (r + 1)) := by
      have := (hπ.split_at_index hr1).2.1; rwa [hpr1] at this
    have hle_opt := pathWeight_le_halfSpaceLPP W (haltPre_hs.append hsuf_hs)
    rw [pathWeight_append_tail W haltPre_hs.1.ne_nil] at hle_opt
    have hopt_eq := pathWeight_split_at_index W hπ.1 hr1; rw [hw_pre] at hopt_eq; linarith
  have h3 : π[3]'h3lt = (2, 1) := by
    have hs := hπ.1.step_getElem (r := 2) h3lt; rw [h2] at hs
    rcases hs with hs | hs
    · exact hs
    · exfalso; have hmem := hπ.2 _ (List.getElem_mem h3lt); rw [hs] at hmem; dsimp at hmem; omega
  exact ⟨h3lt, h2, h3⟩

/-- Bulk intersection criterion at the origin $E = (0, 0)$: if row $0$ has weight $0$ and all
weights on $1 \le j \le i$ are strictly positive, then for any $p, q \in \mathcal{B}_0 \cup
\mathcal{D}_0$ with $p \preceq q$ and $2 \le p_1$, every half-space geodesic from $(0, 0)$ to $q$
intersects every half-space path from $(0, 0)$ to $p$ at a vertex in $\mathcal{B}_0$. -/
theorem exists_geodesic_inter_bulk_of_zero_row0 {W : ℕ → ℕ → ℝ} (hW0 : ∀ i, W i 0 = 0)
    (hWpos : ∀ i j, 1 ≤ j → j ≤ i → 0 < W i j) {p q : ℕ × ℕ}
    (hp : p ∈ halfSpaceBulk 0 ∪ halfSpaceDiag 0)
    (hq : q ∈ halfSpaceBulk 0 ∪ halfSpaceDiag 0) (hpq : seLe p q) (hp2 : 2 ≤ p.1)
    {π π' : List (ℕ × ℕ)} (hπ : IsHalfSpacePath (0, 0) q π)
    (hπ_opt : pathWeight W π = halfSpaceLPP W (0, 0) q) (hπ' : IsHalfSpacePath (0, 0) p π') :
    ∃ z ∈ halfSpaceBulk 0, z ∈ π ∧ z ∈ π' := by
  obtain ⟨_, hp_hs, hp_y⟩ := mem_halfSpaceBulk_union_diag_props hp
  obtain ⟨h3lt, h2, h3⟩ := geodesic_from_origin_steps hW0 hWpos hq (hp2.trans hpq.1) hπ hπ_opt
  have hlen' : π'.length = p.1 + p.2 + 1 := by simpa using hπ'.1.length_eq
  have h3lt' : 3 < π'.length := by omega
  have hle3 : (π[3]'h3lt).1 ≤ (π'[3]'h3lt').1 := by
    have hs' := hπ'.1.sum_coords_getElem h3lt'; have hhs' := hπ'.2 _ (List.getElem_mem h3lt')
    rw [h3]; dsimp at hs' ⊢; omega
  obtain ⟨r₁, hr₁lt, hr₁lt', hr₁_ge, hreq⟩ :=
    exists_inter_between hπ.1 hπ'.1 hpq (by omega : 3 ≤ min (π.length - 1) (π'.length - 1)) hle3
  have hy_ge1 : 1 ≤ (π[r₁]).2 := by
    have hm := hπ.1.mono_getElem (show 2 ≤ r₁ by omega) hr₁lt; rw [h2] at hm; exact hm.2
  have hhs1 := hπ.2 _ (List.getElem_mem hr₁lt)
  by_cases hlt : (π[r₁]).2 < (π[r₁]).1
  · refine ⟨π[r₁], ⟨by omega, hy_ge1, hlt⟩, List.getElem_mem hr₁lt, ?_⟩
    rw [hreq]; exact List.getElem_mem hr₁lt'
  · have hdiag : (π[r₁]).1 = (π[r₁]).2 := by omega
    have hsum1 := hπ.1.sum_coords_getElem hr₁lt
    have hprev : ∀ (γ : List (ℕ × ℕ)) {b : ℕ × ℕ} (hγ : IsHalfSpacePath (0, 0) b γ)
        (hγlt : r₁ < γ.length), γ[r₁] = π[r₁] →
        γ[r₁ - 1]'(by omega) = ((π[r₁]).1, (π[r₁]).1 - 1) := fun γ _ hγ hγlt hγeq ↦ by
      have hs := hγ.1.step_getElem (r := r₁ - 1) (by omega)
      simp only [show r₁ - 1 + 1 = r₁ by omega, hγeq] at hs
      have hhs_prev := hγ.2 _ (List.getElem_mem (by omega : r₁ - 1 < γ.length))
      rcases hs with hs | hs
      · have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs; dsimp at h1 h2; omega
      · have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
        dsimp at h1 h2; exact Prod.ext (by omega) (by omega)
    refine ⟨((π[r₁]).1, (π[r₁]).1 - 1), ⟨by omega, by omega, by omega⟩, ?_, ?_⟩
    · rw [← hprev π hπ hr₁lt rfl]; exact List.getElem_mem _
    · rw [← hprev π' hπ' hr₁lt' hreq.symm]; exact List.getElem_mem _

end ComparisonInequalities

end PaperLib.ProbabilityTheory
