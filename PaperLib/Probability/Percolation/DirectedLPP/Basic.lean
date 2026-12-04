module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import PaperLib.Probability.Percolation.HalfSpaceLPP.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Full-Space Directed Last-Passage Percolation on $\mathbb{Z}^2$: Combinatorics

Deterministic foundations under standard Lean axioms for point-to-point directed last-passage
percolation (LPP) on $\mathbb{Z} \times \mathbb{Z}$, with path weights excluding the starting
vertex:

$$G_{\mathbf{u}, \mathbf{v}}(\omega)
  = \max_{\gamma : \mathbf{u} \to \mathbf{v}} \sum_{\mathbf{z} \in \gamma \setminus \{\mathbf{u}\}}
    \omega_{\mathbf{z}}.$$

## Main declarations

- Lattice orders and regions on $\mathbb{Z}^2$: `gridLe`, `gridSeLe`, `lppBox`, `lppBoxTail`,
  `antiDiagSeg`, `lppLinePoints`, `lppBoxTail_disjoint_of_sum_le`.
- Directed up-right lattice paths: `IsUpRightPath`, `horizGridPath`, `vertGridPath`, `gridPaths`,
  `mem_gridPaths`, `card_gridPaths`.
- Path weights and point-to-point last-passage values: `gridPathWeight`, `gridLPP`,
  `gridLPPEreal`, `pathWeight_le_gridLPP`, `exists_geodesic_gridLPP`, `gridLPP_eq_sSup`,
  `gridLPP_superadd`, `gridLPP_add_cut`, `gridLPP_dp`, `gridLPP_translate`, `gridLPP_transpose`,
  `gridLPP_subadd_weights`, `continuous_gridLPP`, `measurable_gridLPP`, `monotone_gridLPP`,
  `isUpperSet_gridLPP_ge`, `isClosed_gridLPP_ge`.
- Crossing and discrete intermediate value properties:
  `IsUpRightPath.exists_inter_between_of_sum_eq`, `gridPathWeight_add_le_switch_of_inter`.
-/

public section

open Finset Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lattice Orders, Boxes, and Anti-Diagonal Segments on $\mathbb{Z}^2$ -/

section LatticeGeometry

/-- Coordinatewise partial order on $\mathbb{Z} \times \mathbb{Z}$: $u \le v$ iff
$u_1 \le v_1$ and $u_2 \le v_2$. -/
def gridLe (u v : ℤ × ℤ) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

@[grind =] lemma gridLe_iff {u v : ℤ × ℤ} : gridLe u v ↔ u.1 ≤ v.1 ∧ u.2 ≤ v.2 := Iff.rfl

instance : DecidableRel gridLe := fun u v ↦ inferInstanceAs (Decidable (u.1 ≤ v.1 ∧ u.2 ≤ v.2))

lemma gridLe_refl (u : ℤ × ℤ) : gridLe u u := ⟨le_rfl, le_rfl⟩

lemma gridLe_trans {u v w : ℤ × ℤ} (huv : gridLe u v) (hvw : gridLe v w) : gridLe u w :=
  ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩

lemma gridLe_antisymm {u v : ℤ × ℤ} (huv : gridLe u v) (hvu : gridLe v u) : u = v :=
  Prod.ext (le_antisymm huv.1 hvu.1) (le_antisymm huv.2 hvu.2)

lemma gridLe_add_left {u v : ℤ × ℤ} (huv : gridLe u v) (s : ℤ × ℤ) :
    gridLe (u + s) (v + s) := ⟨Int.add_le_add_right huv.1 s.1, Int.add_le_add_right huv.2 s.2⟩

/-- South-east (anti-diagonal) partial order on $\mathbb{Z} \times \mathbb{Z}$: $u \preceq v$
iff $u_1 \le v_1$ and $v_2 \le u_2$. -/
def gridSeLe (u v : ℤ × ℤ) : Prop := u.1 ≤ v.1 ∧ v.2 ≤ u.2

@[grind =] lemma gridSeLe_iff {u v : ℤ × ℤ} :
    gridSeLe u v ↔ u.1 ≤ v.1 ∧ v.2 ≤ u.2 := Iff.rfl

instance : DecidableRel gridSeLe := fun u v ↦ inferInstanceAs (Decidable (u.1 ≤ v.1 ∧ v.2 ≤ u.2))

lemma gridSeLe_refl (u : ℤ × ℤ) : gridSeLe u u := ⟨le_rfl, le_rfl⟩

lemma gridSeLe_trans {u v w : ℤ × ℤ} (huv : gridSeLe u v) (hvw : gridSeLe v w) : gridSeLe u w :=
  ⟨huv.1.trans hvw.1, hvw.2.trans huv.2⟩

lemma gridSeLe_antisymm {u v : ℤ × ℤ} (huv : gridSeLe u v) (hvu : gridSeLe v u) : u = v :=
  Prod.ext (le_antisymm huv.1 hvu.1) (le_antisymm hvu.2 huv.2)

lemma gridSeLe_iff_fst_le_of_sum_eq {u v : ℤ × ℤ} (hsum : u.1 + u.2 = v.1 + v.2) :
    gridSeLe u v ↔ u.1 ≤ v.1 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩

/-- Closed coordinate rectangle
$\{p \in \mathbb{Z}^2 \mid u_1 \le p_1 \le v_1,\ u_2 \le p_2 \le v_2\}$. -/
def lppBox (u v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc u.1 v.1 ×ˢ Finset.Icc u.2 v.2

lemma lppBox_def (u v : ℤ × ℤ) :
    lppBox u v = Finset.Icc u.1 v.1 ×ˢ Finset.Icc u.2 v.2 := by rfl

@[simp, grind =] lemma mem_lppBox {u v p : ℤ × ℤ} :
    p ∈ lppBox u v ↔ gridLe u p ∧ gridLe p v := by
  simp only [lppBox, Finset.mem_product, Finset.mem_Icc, gridLe_iff]
  tauto

/-- Coordinate rectangle excluding the starting corner $u$. -/
def lppBoxTail (u v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (lppBox u v).erase u

lemma lppBoxTail_def (u v : ℤ × ℤ) :
    lppBoxTail u v = (lppBox u v).erase u := by rfl

@[simp, grind =] lemma mem_lppBoxTail {u v p : ℤ × ℤ} :
    p ∈ lppBoxTail u v ↔ p ≠ u ∧ gridLe u p ∧ gridLe p v := by
  simp only [lppBoxTail, Finset.mem_erase, mem_lppBox]

lemma lppBoxTail_subset_lppBox (u v : ℤ × ℤ) : lppBoxTail u v ⊆ lppBox u v :=
  Finset.erase_subset u (lppBox u v)

lemma sum_coords_lt_of_mem_lppBoxTail {u v p : ℤ × ℤ} (hp : p ∈ lppBoxTail u v) :
    u.1 + u.2 < p.1 + p.2 := by
  obtain ⟨hne, ⟨h1, h2⟩, _⟩ := mem_lppBoxTail.mp hp
  by_contra hle
  exact hne (Prod.ext (by omega) (by omega))

lemma sum_coords_le_of_mem_lppBoxTail {u v p : ℤ × ℤ} (hp : p ∈ lppBoxTail u v) :
    p.1 + p.2 ≤ v.1 + v.2 := by
  obtain ⟨_, _, h1, h2⟩ := mem_lppBoxTail.mp hp
  omega

lemma lppBoxTail_subset_of_gridLe {u₁ u₂ v₁ v₂ : ℤ × ℤ} (hu : gridLe u₂ u₁)
    (hv : gridLe v₁ v₂) (hneq : u₁ = u₂ → False) :
    lppBoxTail u₁ v₁ ⊆ lppBoxTail u₂ v₂ := by
  intro p hp
  obtain ⟨_, hpu, hpv⟩ := mem_lppBoxTail.mp hp
  refine mem_lppBoxTail.mpr ⟨fun heq ↦ ?_, gridLe_trans hu hpu, gridLe_trans hpv hv⟩
  subst heq
  exact hneq (gridLe_antisymm hpu hu)

lemma lppBoxTail_subset_of_gridLe_self {u v₁ v₂ : ℤ × ℤ} (hv : gridLe v₁ v₂) :
    lppBoxTail u v₁ ⊆ lppBoxTail u v₂ := by
  intro p hp
  obtain ⟨hpne, hpu, hpv⟩ := mem_lppBoxTail.mp hp
  exact mem_lppBoxTail.mpr ⟨hpne, hpu, gridLe_trans hpv hv⟩

lemma lppBoxTail_disjoint_of_sum_le {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (hsum : v₁.1 + v₁.2 ≤ u₂.1 + u₂.2) :
    Disjoint (lppBoxTail u₁ v₁) (lppBoxTail u₂ v₂) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  have h1 := sum_coords_le_of_mem_lppBoxTail hp₁
  have h2 := sum_coords_lt_of_mem_lppBoxTail hp₂
  omega

lemma lppBox_disjoint_of_fst_lt {u₁ v₁ u₂ v₂ : ℤ × ℤ} (h : v₁.1 < u₂.1) :
    Disjoint (lppBox u₁ v₁) (lppBox u₂ v₂) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rw [mem_lppBox] at hp₁ hp₂
  have := hp₁.2.1; have := hp₂.1.1; omega

lemma lppBox_disjoint_of_snd_lt {u₁ v₁ u₂ v₂ : ℤ × ℤ} (h : v₁.2 < u₂.2) :
    Disjoint (lppBox u₁ v₁) (lppBox u₂ v₂) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rw [mem_lppBox] at hp₁ hp₂
  have := hp₁.2.2; have := hp₂.1.2; omega

/-- Segment along the anti-diagonal through `a` with horizontal deviation $|k| \le r$. -/
def antiDiagSeg (a : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) r).image fun k ↦ (a.1 + k, a.2 - k)

lemma antiDiagSeg_def (a : ℤ × ℤ) (r : ℕ) :
    antiDiagSeg a r = (Finset.Icc (-(r : ℤ)) r).image fun k ↦ (a.1 + k, a.2 - k) := by rfl

lemma mem_antiDiagSeg {a : ℤ × ℤ} {r : ℕ} {p : ℤ × ℤ} :
    p ∈ antiDiagSeg a r ↔ p.1 + p.2 = a.1 + a.2 ∧ a.1 - r ≤ p.1 ∧ p.1 ≤ a.1 + r := by
  simp only [antiDiagSeg, Finset.mem_image, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨hsum, hlo, hhi⟩; refine ⟨p.1 - a.1, ⟨by omega, by omega⟩, ?_⟩
    exact Prod.ext (by omega) (by omega)

lemma card_antiDiagSeg_le (a : ℤ × ℤ) (r : ℕ) :
    (antiDiagSeg a r).card ≤ 2 * r + 1 := by
  refine (Finset.card_image_le).trans ?_
  rw [Int.card_Icc]
  omega

/-- Finite anti-diagonal slice $\{(x, m - x) \mid a \le x \le b\}$ on $\{x + y = m\}$. -/
def lppLinePoints (m a b : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc a b).image fun x ↦ (x, m - x)

lemma lppLinePoints_def (m a b : ℤ) :
    lppLinePoints m a b = (Finset.Icc a b).image fun x ↦ (x, m - x) := by rfl

@[simp] lemma mem_lppLinePoints {m a b : ℤ} {p : ℤ × ℤ} :
    p ∈ lppLinePoints m a b ↔ p.1 + p.2 = m ∧ a ≤ p.1 ∧ p.1 ≤ b := by
  simp only [lppLinePoints, Finset.mem_image, Finset.mem_Icc]
  refine ⟨?_, fun ⟨_, ha, hb⟩ ↦ ⟨p.1, ⟨ha, hb⟩, Prod.ext rfl (by omega)⟩⟩
  rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨by omega, hx1, hx2⟩

end LatticeGeometry

/-! ### 2. Up-Right Lattice Paths and Binomial Enumeration -/

section LatticePaths

/-- Predicate asserting that `γ` is a nearest-neighbor up-right lattice path on $\mathbb{Z}^2$ from
`u` to `v`. -/
def IsUpRightPath (u v : ℤ × ℤ) (γ : List (ℤ × ℤ)) : Prop :=
  γ.head? = some u ∧ γ.getLast? = some v ∧
    γ.IsChain (fun p q ↦ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1))

lemma isUpRightPath_iff {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} :
    IsUpRightPath u v γ ↔ γ.head? = some u ∧ γ.getLast? = some v ∧
      γ.IsChain (fun p q ↦ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)) := Iff.rfl

@[simp] lemma isUpRightPath_singleton (u : ℤ × ℤ) : IsUpRightPath u u [u] :=
  ⟨rfl, rfl, List.isChain_singleton u⟩

@[simp] lemma not_isUpRightPath_nil (u v : ℤ × ℤ) : ¬ IsUpRightPath u v [] :=
  fun h ↦ by cases h.1

lemma IsUpRightPath.ne_nil {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    γ ≠ [] := by rintro rfl; exact not_isUpRightPath_nil u v h

lemma IsUpRightPath.getElem_zero {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    γ[0]'(List.length_pos_of_ne_nil h.ne_nil) = u := by
  have h0 := h.1; rw [List.head?_eq_getElem?] at h0
  simpa [List.getElem?_eq_getElem (List.length_pos_of_ne_nil h.ne_nil)] using h0

lemma IsUpRightPath.getElem_length_sub_one {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) :
    γ[γ.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos) = v := by
  have hl := h.2.1; rw [List.getLast?_eq_getElem?] at hl
  simpa [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos)]
    using hl

lemma IsUpRightPath.head_mem {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    u ∈ γ := by rw [← h.getElem_zero]; exact List.getElem_mem _

lemma IsUpRightPath.getLast_mem {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    v ∈ γ := by rw [← h.getElem_length_sub_one]; exact List.getElem_mem _

lemma IsUpRightPath.step_getElem {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ)
    {r : ℕ} (hr : r + 1 < γ.length) :
    γ[r + 1] = ((γ[r]'(by omega)).1 + 1, (γ[r]'(by omega)).2) ∨
      γ[r + 1] = ((γ[r]'(by omega)).1, (γ[r]'(by omega)).2 + 1) :=
  (List.isChain_iff_getElem).mp h.2.2 r hr

/-- Anti-diagonal level along a directed path: $\gamma[r]_1 + \gamma[r]_2 = u_1 + u_2 + r$. -/
lemma IsUpRightPath.sum_coords_getElem {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) {r : ℕ} (hr : r < γ.length) :
    (γ[r]).1 + (γ[r]).2 = u.1 + u.2 + r := by
  induction r with
  | zero => simp [h.getElem_zero]
  | succ r ih =>
    have ih' := ih (by omega)
    rcases h.step_getElem hr with hs | hs <;> rw [hs] <;> omega

/-- Coordinates along an up-right path are weakly increasing in step index. -/
lemma IsUpRightPath.mono_getElem {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < γ.length) :
    gridLe (γ[i]'(by omega)) (γ[j]) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact gridLe_refl _
  | succ j ih =>
    by_cases hij' : i ≤ j
    · rcases h.step_getElem hj with hs | hs
      · exact gridLe_trans (ih hij' (by omega)) (by rw [hs]; exact ⟨by omega, le_rfl⟩)
      · exact gridLe_trans (ih hij' (by omega)) (by rw [hs]; exact ⟨le_rfl, by omega⟩)
    · have hi : i = j + 1 := by omega
      subst hi; exact gridLe_refl _

lemma IsUpRightPath.gridLe {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    gridLe u v := by
  have hm := h.mono_getElem (Nat.zero_le _)
    (Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos)
  rwa [h.getElem_zero, h.getElem_length_sub_one] at hm

/-- Exact path length $(v_1 - u_1) + (v_2 - u_2) + 1$ in terms of $\ell_1$-distance. -/
lemma IsUpRightPath.length_eq {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    γ.length = (v.1 - u.1).toNat + (v.2 - u.2).toNat + 1 := by
  have hpos := List.length_pos_of_ne_nil h.ne_nil
  have hsum := h.sum_coords_getElem (Nat.sub_lt hpos Nat.one_pos)
  rw [h.getElem_length_sub_one] at hsum
  have ⟨h1, h2⟩ := h.gridLe
  omega

/-- Every vertex of an up-right path from `u` to `v` lies in `lppBox u v`. -/
lemma IsUpRightPath.mem_lppBox {u v p : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) (hp : p ∈ γ) : p ∈ lppBox u v := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  have h1 := h.mono_getElem (Nat.zero_le r) hr
  have h2 := h.mono_getElem (show r ≤ γ.length - 1 by omega)
    (Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos)
  rw [h.getElem_zero] at h1; rw [h.getElem_length_sub_one] at h2
  exact PaperLib.ProbabilityTheory.mem_lppBox.mpr ⟨h1, h2⟩

/-- Every vertex in `γ.tail` lies in `lppBoxTail u v`. -/
lemma IsUpRightPath.mem_tail_lppBoxTail {u v p : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) (hp : p ∈ γ.tail) : p ∈ lppBoxTail u v := by
  have ⟨j, hj, hjp, hj0⟩ : ∃ (j : ℕ) (hj : j < γ.length), γ[j] = p ∧ 0 < j := by
    cases γ with
    | nil => exact (h.ne_nil rfl).elim
    | cons x xs =>
      simp only [List.tail_cons] at hp
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp
      exact ⟨j + 1, by simp only [List.length_cons]; omega, hjp, Nat.succ_pos j⟩
  have hmem := h.mem_lppBox (hjp ▸ List.getElem_mem hj)
  have hsum := h.sum_coords_getElem hj
  rw [hjp] at hsum
  refine PaperLib.ProbabilityTheory.mem_lppBoxTail.mpr
    ⟨fun heq ↦ ?_, (PaperLib.ProbabilityTheory.mem_lppBox.mp hmem).1,
      (PaperLib.ProbabilityTheory.mem_lppBox.mp hmem).2⟩
  rw [heq] at hsum; omega

lemma IsUpRightPath.cons {u u' v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (hstep : u' = (u.1 + 1, u.2) ∨ u' = (u.1, u.2 + 1)) (hγ : IsUpRightPath u' v γ) :
    IsUpRightPath u v (u :: γ) := by
  cases γ with
  | nil => exact (hγ.ne_nil rfl).elim
  | cons x xs =>
    have hx : x = u' := by simpa using hγ.1
    subst hx; exact ⟨rfl, by simpa using hγ.2.1, List.IsChain.cons_cons hstep hγ.2.2⟩

lemma IsUpRightPath.snoc {u v' v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (hγ : IsUpRightPath u v' γ) (hstep : v = (v'.1 + 1, v'.2) ∨ v = (v'.1, v'.2 + 1)) :
    IsUpRightPath u v (γ ++ [v]) := by
  refine ⟨by cases γ with | nil => exact (hγ.ne_nil rfl).elim | cons _ _ => simpa using hγ.1,
    by simp, (List.isChain_iff_getElem).mpr fun i hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hi' : i + 1 < γ.length
  · simpa [List.getElem_append_left (by omega : i < γ.length), List.getElem_append_left hi']
      using hγ.step_getElem hi'
  · have hlt : i < γ.length := by omega
    have hle : γ.length ≤ i + 1 := by omega
    rw [List.getElem_append_left hlt, List.getElem_append_right hle]
    simpa [show i = γ.length - 1 by omega, show i + 1 - γ.length = 0 by omega,
      hγ.getElem_length_sub_one] using hstep

/-- Concatenation of two directed paths along a shared intermediate vertex. -/
lemma IsUpRightPath.append {u w v : ℤ × ℤ} {γ₁ γ₂ : List (ℤ × ℤ)}
    (h₁ : IsUpRightPath u w γ₁) (h₂ : IsUpRightPath w v γ₂) :
    IsUpRightPath u v (γ₁ ++ γ₂.tail) := by
  cases γ₂ with
  | nil => exact (h₂.ne_nil rfl).elim
  | cons y ys =>
    have hy : y = w := by simpa using h₂.1
    subst hy
    induction ys generalizing y γ₁ with
    | nil =>
      have hwv : y = v := by simpa using h₂.2.1
      subst hwv; simpa using h₁
    | cons z zs ih =>
      have hstep : z = (y.1 + 1, y.2) ∨ z = (y.1, y.2 + 1) := by
        cases h₂.2.2 with | cons_cons h _ => exact h
      have h₂' : IsUpRightPath z v (z :: zs) :=
        ⟨rfl, by simpa using h₂.2.1, by cases h₂.2.2 with | cons_cons _ h => exact h⟩
      simpa [List.append_assoc] using ih z (h₁.snoc hstep) h₂'

lemma IsUpRightPath.split_at_index {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ)
    {r : ℕ} (hr : r < γ.length) :
    IsUpRightPath u (γ[r]) (γ.take (r + 1)) ∧ IsUpRightPath (γ[r]) v (γ.drop r) ∧
      γ.take (r + 1) ++ (γ.drop r).tail = γ := by
  have hchain := (List.isChain_iff_getElem).mp h.2.2
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by rw [List.tail_drop]; exact List.take_append_drop _ γ⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]; simp [h.getElem_zero]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    simp [List.length_take_of_le (show r + 1 ≤ γ.length by omega)]
  · rw [List.isChain_iff_getElem]; intro i hi
    simp only [List.length_take, Nat.min_eq_left (show r + 1 ≤ γ.length by omega)] at hi
    simpa using hchain i (by omega)
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]; simp
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    simp [show r + (γ.length - r - 1) = γ.length - 1 by omega, h.getElem_length_sub_one]
  · rw [List.isChain_iff_getElem]; intro i hi; simp only [List.length_drop] at hi
    simpa [show r + (i + 1) = r + i + 1 by omega] using hchain (r + i) (by omega)

lemma IsUpRightPath.exists_mem_of_sum_coords {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) {m : ℤ} (hlo : u.1 + u.2 ≤ m) (hhi : m ≤ v.1 + v.2) :
    ∃ (r : ℕ) (hr : r < γ.length), (γ[r]).1 + (γ[r]).2 = m := by
  have hlen := h.length_eq
  have ⟨h1, h2⟩ := h.gridLe
  have hr : (m - (u.1 + u.2)).toNat < γ.length := by omega
  refine ⟨(m - (u.1 + u.2)).toNat, hr, ?_⟩
  rw [h.sum_coords_getElem hr]
  omega

lemma IsUpRightPath.eq_getElem_of_mem_sum_coords {u v z : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) (hz : z ∈ γ) {r : ℕ} (hr : r < γ.length)
    (hsum : (γ[r]).1 + (γ[r]).2 = z.1 + z.2) : γ[r] = z := by
  obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hz
  have h1 := h.sum_coords_getElem hr
  have h2 := h.sum_coords_getElem hr'
  have heq : r = r' := by omega
  subst heq; rfl

lemma IsUpRightPath.map_add {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) (s : ℤ × ℤ) :
    IsUpRightPath (u + s) (v + s) (γ.map (· + s)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases γ with | nil => exact (h.ne_nil rfl).elim | cons x xs =>
      have hx : x = u := by simpa using h.1
      subst hx; simp
  · rw [List.getLast?_map, h.2.1]; rfl
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    rcases h.step_getElem hi with hs | hs <;> rw [hs]
    · left; exact Prod.ext (by simp [add_right_comm]) rfl
    · right; exact Prod.ext rfl (by simp [add_right_comm])

lemma IsUpRightPath.map_swap {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) :
    IsUpRightPath u.swap v.swap (γ.map Prod.swap) := by
  refine ⟨?_, ?_, ?_⟩
  · cases γ with | nil => exact (h.ne_nil rfl).elim | cons x xs =>
      have hx : x = u := by simpa using h.1
      subst hx; simp
  · rw [List.getLast?_map, h.2.1]; rfl
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    rcases h.step_getElem hi with hs | hs <;> rw [hs]
    · right; rfl
    · left; rfl

/-- Horizontal up-right path `[(u₁, u₂), ..., (u₁ + dx, u₂)]`. -/
def horizGridPath (u : ℤ × ℤ) (dx : ℕ) : List (ℤ × ℤ) :=
  (List.range (dx + 1)).map fun k : ℕ ↦ (u.1 + (k : ℤ), u.2)

lemma horizGridPath_def (u : ℤ × ℤ) (dx : ℕ) :
    horizGridPath u dx = (List.range (dx + 1)).map fun k : ℕ ↦ (u.1 + (k : ℤ), u.2) := by rfl

lemma isUpRightPath_horizGridPath (u : ℤ × ℤ) (dx : ℕ) :
    IsUpRightPath u (u.1 + dx, u.2) (horizGridPath u dx) := by
  refine ⟨?_, ?_, (List.isChain_iff_getElem).mpr fun i hi ↦ ?_⟩
  · rw [horizGridPath_def, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp),
      List.getElem_map, List.getElem_range]
    simp
  · rw [horizGridPath_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem_map,
      List.getElem_range]
  · simp only [horizGridPath_def, List.length_map, List.length_range] at hi
    simp only [horizGridPath_def, List.getElem_map, List.getElem_range]
    left; exact Prod.ext (by omega) rfl

/-- Vertical up-right path `[(u₁, u₂), ..., (u₁, u₂ + dy)]`. -/
def vertGridPath (u : ℤ × ℤ) (dy : ℕ) : List (ℤ × ℤ) :=
  (List.range (dy + 1)).map fun k : ℕ ↦ (u.1, u.2 + (k : ℤ))

lemma vertGridPath_def (u : ℤ × ℤ) (dy : ℕ) :
    vertGridPath u dy = (List.range (dy + 1)).map fun k : ℕ ↦ (u.1, u.2 + (k : ℤ)) := by rfl

lemma isUpRightPath_vertGridPath (u : ℤ × ℤ) (dy : ℕ) :
    IsUpRightPath u (u.1, u.2 + dy) (vertGridPath u dy) := by
  refine ⟨?_, ?_, (List.isChain_iff_getElem).mpr fun i hi ↦ ?_⟩
  · rw [vertGridPath_def, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp),
      List.getElem_map, List.getElem_range]
    simp
  · rw [vertGridPath_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem_map,
      List.getElem_range]
  · simp only [vertGridPath_def, List.length_map, List.length_range] at hi
    simp only [vertGridPath_def, List.getElem_map, List.getElem_range]
    right; exact Prod.ext rfl (by omega)

/-- Recursive enumeration of all up-right lattice paths starting at `u` with `dx` horizontal
and `dy` vertical steps. -/
def gridPathsFromDelta (u : ℤ × ℤ) : ℕ → ℕ → Finset (List (ℤ × ℤ))
  | 0, 0 => {[u]}
  | dx + 1, 0 => (gridPathsFromDelta (u.1 + 1, u.2) dx 0).image (u :: ·)
  | 0, dy + 1 => (gridPathsFromDelta (u.1, u.2 + 1) 0 dy).image (u :: ·)
  | dx + 1, dy + 1 =>
    (gridPathsFromDelta (u.1 + 1, u.2) dx (dy + 1)).image (u :: ·) ∪
      (gridPathsFromDelta (u.1, u.2 + 1) (dx + 1) dy).image (u :: ·)

private lemma mem_gridPathsFromDelta :
    ∀ (dx dy : ℕ) (u : ℤ × ℤ) (γ : List (ℤ × ℤ)),
      γ ∈ gridPathsFromDelta u dx dy ↔ IsUpRightPath u (u.1 + dx, u.2 + dy) γ
  | 0, 0, u, γ => by
    simp only [gridPathsFromDelta, Finset.mem_singleton, Nat.cast_zero, add_zero]
    refine ⟨fun h ↦ h ▸ isUpRightPath_singleton u, fun h ↦ ?_⟩
    have hlen : γ.length = 1 := by simpa using h.length_eq
    cases γ with
    | nil => exact (h.ne_nil rfl).elim
    | cons x xs =>
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
      subst hlen
      have hx : x = u := by simpa using h.1
      rw [hx]
  | dx + 1, 0, u, γ => by
    simp only [gridPathsFromDelta, Finset.mem_image, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      add_zero]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨γ', hγ', rfl⟩
      rw [mem_gridPathsFromDelta dx 0] at hγ'; dsimp at hγ'
      convert hγ'.cons (Or.inl rfl) using 2 <;> omega
    · cases γ with
      | nil => exact (h.ne_nil rfl).elim
      | cons x xs =>
        have hx : x = u := by simpa using h.1
        subst hx
        have hlen := h.length_eq
        cases xs with
        | nil => simp at hlen
        | cons y ys =>
          have hstep : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) := by
            cases h.2.2 with | cons_cons hs _ => exact hs
          have hys : IsUpRightPath y (x.1 + ((dx : ℤ) + 1), x.2) (y :: ys) :=
            ⟨rfl, by simpa using h.2.1, by cases h.2.2 with | cons_cons _ hc => exact hc⟩
          rcases hstep with hy | hy
          · rw [hy] at hys ⊢
            refine ⟨(x.1 + 1, x.2) :: ys, ?_, rfl⟩
            rw [mem_gridPathsFromDelta dx 0]
            convert hys using 2 <;> dsimp only <;> push_cast <;> omega
          · have hgl := hys.gridLe
            rw [hy] at hgl
            have hgl2 : x.2 + 1 ≤ x.2 := hgl.2
            omega
  | 0, dy + 1, u, γ => by
    simp only [gridPathsFromDelta, Finset.mem_image, Nat.cast_zero, add_zero, Nat.cast_add,
      Nat.cast_one]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨γ', hγ', rfl⟩
      rw [mem_gridPathsFromDelta 0 dy] at hγ'; dsimp at hγ'
      convert hγ'.cons (Or.inr rfl) using 2 <;> omega
    · cases γ with
      | nil => exact (h.ne_nil rfl).elim
      | cons x xs =>
        have hx : x = u := by simpa using h.1
        subst hx
        have hlen := h.length_eq
        cases xs with
        | nil => simp at hlen
        | cons y ys =>
          have hstep : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) := by
            cases h.2.2 with | cons_cons hs _ => exact hs
          have hys : IsUpRightPath y (x.1, x.2 + ((dy : ℤ) + 1)) (y :: ys) :=
            ⟨rfl, by simpa using h.2.1, by cases h.2.2 with | cons_cons _ hc => exact hc⟩
          rcases hstep with hy | hy
          · have hgl := hys.gridLe
            rw [hy] at hgl
            have hgl1 : x.1 + 1 ≤ x.1 := hgl.1
            omega
          · rw [hy] at hys ⊢
            refine ⟨(x.1, x.2 + 1) :: ys, ?_, rfl⟩
            rw [mem_gridPathsFromDelta 0 dy]
            convert hys using 2 <;> dsimp only <;> push_cast <;> omega
  | dx + 1, dy + 1, u, γ => by
    simp only [gridPathsFromDelta, Finset.mem_union, Finset.mem_image, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨γ', hγ', rfl⟩ | ⟨γ', hγ', rfl⟩)
      · rw [mem_gridPathsFromDelta dx (dy + 1)] at hγ'; dsimp at hγ'
        convert hγ'.cons (Or.inl rfl) using 2; omega
      · rw [mem_gridPathsFromDelta (dx + 1) dy] at hγ'; dsimp at hγ'
        convert hγ'.cons (Or.inr rfl) using 2; omega
    · cases γ with
      | nil => exact (h.ne_nil rfl).elim
      | cons x xs =>
        have hx : x = u := by simpa using h.1
        subst hx
        have hlen := h.length_eq
        cases xs with
        | nil => simp at hlen
        | cons y ys =>
          have hstep : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) := by
            cases h.2.2 with | cons_cons hs _ => exact hs
          have hys : IsUpRightPath y (x.1 + ((dx : ℤ) + 1), x.2 + ((dy : ℤ) + 1)) (y :: ys) :=
            ⟨rfl, by simpa using h.2.1, by cases h.2.2 with | cons_cons _ hc => exact hc⟩
          rcases hstep with hy | hy
          · left; rw [hy] at hys ⊢
            refine ⟨(x.1 + 1, x.2) :: ys, ?_, rfl⟩
            rw [mem_gridPathsFromDelta dx (dy + 1)]
            convert hys using 2 <;> dsimp only <;> push_cast <;> omega
          · right; rw [hy] at hys ⊢
            refine ⟨(x.1, x.2 + 1) :: ys, ?_, rfl⟩
            rw [mem_gridPathsFromDelta (dx + 1) dy]
            convert hys using 2 <;> dsimp only <;> push_cast <;> omega
termination_by dx dy => dx + dy

private lemma card_gridPathsFromDelta :
    ∀ (dx dy : ℕ) (u : ℤ × ℤ), (gridPathsFromDelta u dx dy).card = (dx + dy).choose dx
  | 0, 0, u => by simp [gridPathsFromDelta]
  | dx + 1, 0, u => by
    rw [gridPathsFromDelta, Finset.card_image_of_injective _ (List.cons_injective),
      card_gridPathsFromDelta dx 0 _]
    simp
  | 0, dy + 1, u => by
    rw [gridPathsFromDelta, Finset.card_image_of_injective _ (List.cons_injective),
      card_gridPathsFromDelta 0 dy _]
    simp
  | dx + 1, dy + 1, u => by
    rw [gridPathsFromDelta, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective),
      card_gridPathsFromDelta dx (dy + 1) _, card_gridPathsFromDelta (dx + 1) dy _]
    · rw [show (dx + 1) + (dy + 1) = (dx + (dy + 1)) + 1 by omega, Nat.choose_succ_succ,
        show dx + 1 + dy = dx + (dy + 1) by omega, add_comm]
    · refine Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ ?_
      simp only [Finset.mem_image, mem_gridPathsFromDelta] at h₁ h₂
      rcases h₁ with ⟨γ₁, hγ₁, rfl⟩; rcases h₂ with ⟨γ₂, hγ₂, heq⟩
      have hhead : γ₁.head? = γ₂.head? := (congrArg List.head? (List.cons.inj heq).2).symm
      rw [hγ₁.1, hγ₂.1] at hhead
      simp at hhead

/-- Finite set of all up-right directed lattice paths from `u` to `v`
(empty unless `gridLe u v`). -/
def gridPaths (u v : ℤ × ℤ) : Finset (List (ℤ × ℤ)) :=
  if gridLe u v then gridPathsFromDelta u (v.1 - u.1).toNat (v.2 - u.2).toNat else ∅

lemma gridPaths_def (u v : ℤ × ℤ) :
    gridPaths u v =
      if gridLe u v then gridPathsFromDelta u (v.1 - u.1).toNat (v.2 - u.2).toNat else ∅ := by
  rfl

@[simp, grind =] lemma mem_gridPaths {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} :
    γ ∈ gridPaths u v ↔ IsUpRightPath u v γ := by
  by_cases h : gridLe u v
  · rw [gridPaths_def, ite_eq_left h, mem_gridPathsFromDelta]
    rw [show (u.1 + ((v.1 - u.1).toNat : ℤ), u.2 + ((v.2 - u.2).toNat : ℤ)) = v from
      Prod.ext (by have := h.1; omega) (by have := h.2; omega)]
  · rw [gridPaths_def, ite_eq_right h]
    simp only [Finset.notMem_empty, false_iff]
    exact fun hγ ↦ h hγ.gridLe

lemma gridPaths_of_not_gridLe {u v : ℤ × ℤ} (h : ¬ gridLe u v) : gridPaths u v = ∅ := by
  rw [gridPaths_def, ite_eq_right h]

lemma gridPaths_nonempty_iff {u v : ℤ × ℤ} : (gridPaths u v).Nonempty ↔ gridLe u v := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ (mem_gridPaths.mp hγ).gridLe, fun h ↦ ?_⟩
  have h1 := isUpRightPath_horizGridPath u (v.1 - u.1).toNat
  have h2 := isUpRightPath_vertGridPath (v.1, u.2) (v.2 - u.2).toNat
  rw [show u.1 + ((v.1 - u.1).toNat : ℤ) = v.1 by have := h.1; omega] at h1
  rw [show u.2 + ((v.2 - u.2).toNat : ℤ) = v.2 by have := h.2; omega] at h2
  exact ⟨_, mem_gridPaths.mpr (h1.append h2)⟩

/-- Number of up-right lattice paths from `u` to `v` is $\binom{dx + dy}{dx}$. -/
theorem card_gridPaths {u v : ℤ × ℤ} (h : gridLe u v) :
    (gridPaths u v).card =
      ((v.1 - u.1).toNat + (v.2 - u.2).toNat).choose (v.1 - u.1).toNat := by
  rw [gridPaths_def, ite_eq_left h, card_gridPathsFromDelta]

end LatticePaths

/-! ### 3. Path Weights and Point-to-Point Last-Passage Values -/

section LastPassageValues

/-- Passage weight $\sum_{p \in \gamma \setminus \{\gamma_0\}} \omega(p)$ excluding the start. -/
def gridPathWeight (ω : ℤ × ℤ → ℝ) (γ : List (ℤ × ℤ)) : ℝ :=
  (γ.tail.map ω).sum

lemma gridPathWeight_def (ω : ℤ × ℤ → ℝ) (γ : List (ℤ × ℤ)) :
    gridPathWeight ω γ = (γ.tail.map ω).sum := by rfl

@[simp] lemma gridPathWeight_nil (ω : ℤ × ℤ → ℝ) : gridPathWeight ω [] = 0 := by rfl

@[simp] lemma gridPathWeight_singleton (ω : ℤ × ℤ → ℝ) (u : ℤ × ℤ) :
    gridPathWeight ω [u] = 0 := by rfl

@[simp] lemma gridPathWeight_cons_cons (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    gridPathWeight ω (u :: v :: l) = ω v + gridPathWeight ω (v :: l) := by
  simp [gridPathWeight_def]

lemma gridPathWeight_snoc (ω : ℤ × ℤ → ℝ) {γ : List (ℤ × ℤ)} (hγ : γ ≠ []) (v : ℤ × ℤ) :
    gridPathWeight ω (γ ++ [v]) = gridPathWeight ω γ + ω v := by
  cases γ with | nil => exact (hγ rfl).elim | cons _ _ => simp [gridPathWeight_def]

lemma gridPathWeight_append_tail (ω : ℤ × ℤ → ℝ) {γ₁ : List (ℤ × ℤ)} (h₁ : γ₁ ≠ [])
    (γ₂ : List (ℤ × ℤ)) :
    gridPathWeight ω (γ₁ ++ γ₂.tail) = gridPathWeight ω γ₁ + gridPathWeight ω γ₂ := by
  cases γ₁ with | nil => exact (h₁ rfl).elim | cons _ _ => simp [gridPathWeight_def]

lemma gridPathWeight_split_at_index (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (h : IsUpRightPath u v γ) {r : ℕ} (hr : r < γ.length) :
    gridPathWeight ω γ = gridPathWeight ω (γ.take (r + 1)) + gridPathWeight ω (γ.drop r) := by
  obtain ⟨hpre, _, happ⟩ := h.split_at_index hr
  conv_lhs => rw [← happ]
  exact gridPathWeight_append_tail ω hpre.ne_nil _

private lemma list_sum_map_le {ω₁ ω₂ : ℤ × ℤ → ℝ} :
    ∀ {l : List (ℤ × ℤ)}, (∀ p ∈ l, ω₁ p ≤ ω₂ p) → (l.map ω₁).sum ≤ (l.map ω₂).sum
  | [], _ => le_rfl
  | x :: xs, h => add_le_add (h x (by simp)) (list_sum_map_le fun p hp ↦ h p (by simp [hp]))

lemma gridPathWeight_mono {ω₁ ω₂ : ℤ × ℤ → ℝ} {γ : List (ℤ × ℤ)}
    (h : ∀ p ∈ γ.tail, ω₁ p ≤ ω₂ p) :
    gridPathWeight ω₁ γ ≤ gridPathWeight ω₂ γ := by
  simp only [gridPathWeight_def]
  exact list_sum_map_le h

lemma gridPathWeight_congr {ω₁ ω₂ : ℤ × ℤ → ℝ} {γ : List (ℤ × ℤ)}
    (h : ∀ p ∈ γ.tail, ω₁ p = ω₂ p) :
    gridPathWeight ω₁ γ = gridPathWeight ω₂ γ := by
  simp only [gridPathWeight_def, List.map_congr_left h]

private lemma list_sum_map_add (ω₁ ω₂ : ℤ × ℤ → ℝ) :
    ∀ l : List (ℤ × ℤ), (l.map (ω₁ + ω₂)).sum = (l.map ω₁).sum + (l.map ω₂).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, list_sum_map_add ω₁ ω₂ xs]
    ring

lemma gridPathWeight_add_weights (ω₁ ω₂ : ℤ × ℤ → ℝ) (γ : List (ℤ × ℤ)) :
    gridPathWeight (ω₁ + ω₂) γ = gridPathWeight ω₁ γ + gridPathWeight ω₂ γ := by
  simp only [gridPathWeight_def, list_sum_map_add]

lemma gridPathWeight_map_add (ω : ℤ × ℤ → ℝ) (γ : List (ℤ × ℤ)) (s : ℤ × ℤ) :
    gridPathWeight ω (γ.map (· + s)) = gridPathWeight (fun p ↦ ω (p + s)) γ := by
  cases γ with
  | nil => simp
  | cons x xs => simp [gridPathWeight_def, List.map_map, Function.comp_def]

lemma gridPathWeight_map_swap (ω : ℤ × ℤ → ℝ) (γ : List (ℤ × ℤ)) :
    gridPathWeight ω (γ.map Prod.swap) = gridPathWeight (fun p ↦ ω p.swap) γ := by
  cases γ with
  | nil => simp
  | cons x xs => simp [gridPathWeight_def, List.map_map, Function.comp_def]

lemma continuous_gridPathWeight (γ : List (ℤ × ℤ)) :
    Continuous fun ω : ℤ × ℤ → ℝ ↦ gridPathWeight ω γ := by
  change Continuous fun ω : ℤ × ℤ → ℝ ↦ (γ.tail.map ω).sum
  induction γ.tail with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons p ps ih =>
    have heq : (fun ω : ℤ × ℤ → ℝ ↦ (List.map ω (p :: ps)).sum) =
        (fun ω ↦ ω p) + fun ω ↦ (ps.map ω).sum := rfl
    rw [heq]
    exact (continuous_apply p).add ih

/-- Point-to-point full-space directed last-passage percolation value
$G_{\mathbf{u}, \mathbf{v}}(\omega)$, returning $0$ when `¬ gridLe u v`. -/
noncomputable def gridLPP (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) : ℝ :=
  if h : (gridPaths u v).Nonempty then (gridPaths u v).sup' h (gridPathWeight ω) else 0

lemma gridLPP_def (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) :
    gridLPP ω u v =
      if h : (gridPaths u v).Nonempty then (gridPaths u v).sup' h (gridPathWeight ω) else 0 :=
  by rfl

/-- Extended-real point-to-point directed last-passage value returning $\bot$ ($-\infty$) when
no up-right path connects `u` to `v`. -/
noncomputable def gridLPPEreal (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) : EReal :=
  if gridLe u v then (gridLPP ω u v : EReal) else ⊥

lemma gridLPPEreal_def (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) :
    gridLPPEreal ω u v = if gridLe u v then (gridLPP ω u v : EReal) else ⊥ := by rfl

lemma gridLPP_of_not_gridLe (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (h : ¬ gridLe u v) :
    gridLPP ω u v = 0 := by
  simp [gridLPP, show ¬ (gridPaths u v).Nonempty from mt gridPaths_nonempty_iff.mp h]

@[simp] lemma gridLPP_self (ω : ℤ × ℤ → ℝ) (u : ℤ × ℤ) : gridLPP ω u u = 0 := by
  have hne : (gridPaths u u).Nonempty := gridPaths_nonempty_iff.mpr (gridLe_refl u)
  rw [gridLPP_def, dite_eq_left hne]
  have hsing : gridPaths u u = {[u]} := by
    ext γ; simp only [mem_gridPaths, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isUpRightPath_singleton u⟩
    have hlen : γ.length = 1 := by simpa using h.length_eq
    cases γ with
    | nil => exact (h.ne_nil rfl).elim
    | cons x xs =>
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
      subst hlen
      have hx : x = u := by simpa using h.1
      rw [hx]
  simp [hsing]

/-- Every up-right path from `u` to `v` has passage weight at most `gridLPP ω u v`. -/
theorem pathWeight_le_gridLPP (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (hγ : IsUpRightPath u v γ) :
    gridPathWeight ω γ ≤ gridLPP ω u v := by
  have hne : (gridPaths u v).Nonempty := ⟨γ, mem_gridPaths.mpr hγ⟩
  rw [gridLPP_def, dite_eq_left hne]
  exact Finset.le_sup' (gridPathWeight ω) (mem_gridPaths.mpr hγ)

/-- Attainment of an up-right geodesic whenever `gridLe u v`. -/
theorem exists_geodesic_gridLPP (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (h : gridLe u v) :
    ∃ γ, IsUpRightPath u v γ ∧ gridPathWeight ω γ = gridLPP ω u v := by
  have hne : (gridPaths u v).Nonempty := gridPaths_nonempty_iff.mpr h
  obtain ⟨γ, hγ, hmax⟩ := Finset.exists_mem_eq_sup' hne (gridPathWeight ω)
  exact ⟨γ, mem_gridPaths.mp hγ, by rw [gridLPP_def, dite_eq_left hne, ← hmax]⟩

/-- Variational supremum characterization of `gridLPP`. -/
theorem gridLPP_eq_sSup (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (h : gridLe u v) :
    gridLPP ω u v = sSup {x : ℝ | ∃ γ, IsUpRightPath u v γ ∧ gridPathWeight ω γ = x} := by
  obtain ⟨γ₀, hγ₀, hw₀⟩ := exists_geodesic_gridLPP ω h
  refine le_antisymm
    (hw₀ ▸ le_csSup ⟨_, fun _ ⟨_, hγ, hx⟩ ↦ hx ▸ pathWeight_le_gridLPP ω hγ⟩ ⟨γ₀, hγ₀, rfl⟩)
    (csSup_le ⟨_, γ₀, hγ₀, rfl⟩ fun _ ⟨_, hγ, hx⟩ ↦ hx ▸ pathWeight_le_gridLPP ω hγ)

/-- Superadditivity of `gridLPP` along an intermediate lattice point `w`. -/
theorem gridLPP_superadd (ω : ℤ × ℤ → ℝ) {u w v : ℤ × ℤ}
    (huw : gridLe u w) (hwv : gridLe w v) :
    gridLPP ω u w + gridLPP ω w v ≤ gridLPP ω u v := by
  obtain ⟨γ₁, hγ₁, hw₁⟩ := exists_geodesic_gridLPP ω huw
  obtain ⟨γ₂, hγ₂, hw₂⟩ := exists_geodesic_gridLPP ω hwv
  rw [← hw₁, ← hw₂, ← gridPathWeight_append_tail ω hγ₁.ne_nil γ₂]
  exact pathWeight_le_gridLPP ω (hγ₁.append hγ₂)

/-- Locality of `gridLPP` under weight agreement on `lppBoxTail u v`. -/
theorem gridLPP_congr {ω₁ ω₂ : ℤ × ℤ → ℝ} {u v : ℤ × ℤ}
    (hω : ∀ p ∈ lppBoxTail u v, ω₁ p = ω₂ p) :
    gridLPP ω₁ u v = gridLPP ω₂ u v := by
  by_cases h : gridLe u v
  · have hne : (gridPaths u v).Nonempty := gridPaths_nonempty_iff.mpr h
    simp only [gridLPP_def, dite_eq_left hne]
    refine le_antisymm ?_ ?_ <;> refine Finset.sup'_le _ _ fun γ hγ ↦ ?_
    · rw [gridPathWeight_congr fun p hp ↦ hω p ((mem_gridPaths.mp hγ).mem_tail_lppBoxTail hp)]
      exact Finset.le_sup' (gridPathWeight ω₂) hγ
    · rw [← gridPathWeight_congr fun p hp ↦ hω p ((mem_gridPaths.mp hγ).mem_tail_lppBoxTail hp)]
      exact Finset.le_sup' (gridPathWeight ω₁) hγ
  · rw [gridLPP_of_not_gridLe _ h, gridLPP_of_not_gridLe _ h]

/-- Weight monotonicity of `gridLPP`. -/
theorem gridLPP_mono_weights {ω₁ ω₂ : ℤ × ℤ → ℝ} {u v : ℤ × ℤ}
    (hω : ∀ p ∈ lppBoxTail u v, ω₁ p ≤ ω₂ p) :
    gridLPP ω₁ u v ≤ gridLPP ω₂ u v := by
  by_cases h : gridLe u v
  · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω₁ h
    rw [← hw]
    exact (gridPathWeight_mono fun p hp ↦ hω p (hγ.mem_tail_lppBoxTail hp)).trans
      (pathWeight_le_gridLPP ω₂ hγ)
  · rw [gridLPP_of_not_gridLe _ h, gridLPP_of_not_gridLe _ h]

/-- Endpoint monotonicity under nonnegative weights on the larger tail box. -/
theorem gridLPP_mono_end {ω : ℤ × ℤ → ℝ} {u v w : ℤ × ℤ}
    (hω : ∀ p ∈ lppBoxTail v w, 0 ≤ ω p) (huv : gridLe u v) (hvw : gridLe v w) :
    gridLPP ω u v ≤ gridLPP ω u w := by
  obtain ⟨γ₂, hγ₂, hw₂⟩ := exists_geodesic_gridLPP ω hvw
  have hnonneg : 0 ≤ gridLPP ω v w := by
    rw [← hw₂]
    rw [← show gridPathWeight (fun _ ↦ 0) γ₂ = 0 by simp [gridPathWeight_def]]
    exact gridPathWeight_mono fun p hp ↦ hω p (hγ₂.mem_tail_lppBoxTail hp)
  linarith [gridLPP_superadd ω huv hvw]

lemma gridLPP_nonneg {ω : ℤ × ℤ → ℝ} {u v : ℤ × ℤ}
    (hω : ∀ p ∈ lppBoxTail u v, 0 ≤ ω p) : 0 ≤ gridLPP ω u v := by
  by_cases h : gridLe u v
  · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω h
    rw [← hw, ← show gridPathWeight (fun _ ↦ 0) γ = 0 by simp [gridPathWeight_def]]
    exact gridPathWeight_mono fun p hp ↦ hω p (hγ.mem_tail_lppBoxTail hp)
  · rw [gridLPP_of_not_gridLe _ h]

/-- Subadditivity of `gridLPP` in the weight configuration:
$G(\omega_1 + \omega_2) \le G(\omega_1) + G(\omega_2)$. -/
theorem gridLPP_subadd_weights (ω₁ ω₂ : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) :
    gridLPP (ω₁ + ω₂) u v ≤ gridLPP ω₁ u v + gridLPP ω₂ u v := by
  by_cases h : gridLe u v
  · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP (ω₁ + ω₂) h
    rw [← hw, gridPathWeight_add_weights]
    exact add_le_add (pathWeight_le_gridLPP ω₁ hγ) (pathWeight_le_gridLPP ω₂ hγ)
  · rw [gridLPP_of_not_gridLe _ h, gridLPP_of_not_gridLe _ h, gridLPP_of_not_gridLe _ h, add_zero]

/-- Anti-diagonal slice decomposition: for any $m$ between $u_1 + u_2$ and $v_1 + v_2$,
$G_{u,v} = \max_{z \in \mathcal{L}_m \cap [u,v]} (G_{u,z} + G_{z,v})$. -/
theorem gridLPP_add_cut (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (h : gridLe u v) {m : ℤ}
    (hlo : u.1 + u.2 ≤ m) (hhi : m ≤ v.1 + v.2) :
    ∃ z, z ∈ lppLinePoints m u.1 v.1 ∧ gridLe u z ∧ gridLe z v ∧
      gridLPP ω u v = gridLPP ω u z + gridLPP ω z v := by
  obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω h
  obtain ⟨r, hr, hsum⟩ := hγ.exists_mem_of_sum_coords hlo hhi
  obtain ⟨hpre, hsuf, _⟩ := hγ.split_at_index hr
  refine ⟨γ[r], mem_lppLinePoints.mpr ⟨hsum, ?_, ?_⟩, hpre.gridLe, hsuf.gridLe, ?_⟩
  · exact (mem_lppBox.mp (hγ.mem_lppBox (List.getElem_mem hr))).1.1
  · exact (mem_lppBox.mp (hγ.mem_lppBox (List.getElem_mem hr))).2.1
  · have hup : gridLPP ω u v ≤ gridLPP ω u (γ[r]) + gridLPP ω (γ[r]) v := by
      rw [← hw, gridPathWeight_split_at_index ω hγ hr]
      exact add_le_add (pathWeight_le_gridLPP ω hpre) (pathWeight_le_gridLPP ω hsuf)
    exact le_antisymm hup (gridLPP_superadd ω hpre.gridLe hsuf.gridLe)

/-- Dynamic programming identity for `gridLPP` when $u_1 < v_1$ and $u_2 < v_2$. -/
theorem gridLPP_dp (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (h1 : u.1 < v.1) (h2 : u.2 < v.2) :
    gridLPP ω u v =
      max (gridLPP ω u (v.1 - 1, v.2)) (gridLPP ω u (v.1, v.2 - 1)) + ω v := by
  apply le_antisymm
  · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω ⟨h1.le, h2.le⟩
    have hlen := hγ.length_eq
    have hr : γ.length - 2 + 1 < γ.length := by omega
    have hstep := hγ.step_getElem hr
    have hlast : γ[γ.length - 2 + 1]'hr = v := by
      convert hγ.getElem_length_sub_one using 2; omega
    rw [hlast] at hstep
    obtain ⟨hpre, _, _⟩ := hγ.split_at_index (r := γ.length - 2) (by omega)
    have hsnoc : γ = γ.take (γ.length - 1) ++ [v] := by
      conv_lhs =>
        rw [← List.dropLast_append_getLast hγ.ne_nil, List.dropLast_eq_take,
          List.getLast_eq_getElem, hγ.getElem_length_sub_one]
    rw [← hw]
    conv_lhs =>
      rw [hsnoc, show γ.length - 1 = γ.length - 2 + 1 by omega, gridPathWeight_snoc ω hpre.ne_nil v]
    rcases hstep with hs | hs
    · have hs1 := congrArg Prod.fst hs
      have hs2 := congrArg Prod.snd hs
      have hp : γ[γ.length - 2] = (v.1 - 1, v.2) := Prod.ext (by omega) (by omega)
      rw [hp] at hpre
      linarith [pathWeight_le_gridLPP ω hpre,
        le_max_left (gridLPP ω u (v.1 - 1, v.2)) (gridLPP ω u (v.1, v.2 - 1))]
    · have hs1 := congrArg Prod.fst hs
      have hs2 := congrArg Prod.snd hs
      have hp : γ[γ.length - 2] = (v.1, v.2 - 1) := Prod.ext (by omega) (by omega)
      rw [hp] at hpre
      linarith [pathWeight_le_gridLPP ω hpre,
        le_max_right (gridLPP ω u (v.1 - 1, v.2)) (gridLPP ω u (v.1, v.2 - 1))]
  · have hs1 := gridLPP_superadd ω (show gridLe u (v.1 - 1, v.2) from ⟨by omega, h2.le⟩)
      (show gridLe (v.1 - 1, v.2) v from ⟨by omega, le_rfl⟩)
    have hs2 := gridLPP_superadd ω (show gridLe u (v.1, v.2 - 1) from ⟨h1.le, by omega⟩)
      (show gridLe (v.1, v.2 - 1) v from ⟨le_rfl, by omega⟩)
    have hw1 : ω v ≤ gridLPP ω (v.1 - 1, v.2) v := by
      have hp : IsUpRightPath (v.1 - 1, v.2) v [(v.1 - 1, v.2), v] :=
        ⟨rfl, rfl,
          List.IsChain.cons_cons (Or.inl (Prod.ext (by omega) rfl)) (List.isChain_singleton _)⟩
      simpa using pathWeight_le_gridLPP ω hp
    have hw2 : ω v ≤ gridLPP ω (v.1, v.2 - 1) v := by
      have hp : IsUpRightPath (v.1, v.2 - 1) v [(v.1, v.2 - 1), v] :=
        ⟨rfl, rfl,
          List.IsChain.cons_cons (Or.inr (Prod.ext rfl (by omega))) (List.isChain_singleton _)⟩
      simpa using pathWeight_le_gridLPP ω hp
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)

private lemma gridPathWeight_horizGridPath (ω : ℤ × ℤ → ℝ) (u : ℤ × ℤ) (dx : ℕ) :
    gridPathWeight ω (horizGridPath u dx) = ∑ k ∈ Finset.range dx, ω (u.1 + (k : ℤ) + 1, u.2) := by
  induction dx with
  | zero => simp [horizGridPath_def]
  | succ dx ih =>
    have hsnoc : horizGridPath u (dx + 1) =
        horizGridPath u dx ++ [(u.1 + ((dx + 1 : ℕ) : ℤ), u.2)] := by
      simp only [horizGridPath_def, List.range_succ, List.map_append, List.map_singleton]
    rw [hsnoc, gridPathWeight_snoc ω (isUpRightPath_horizGridPath u dx).ne_nil, ih,
      Finset.sum_range_succ, show u.1 + ((dx + 1 : ℕ) : ℤ) = u.1 + (dx : ℤ) + 1 by
        push_cast; ring]

/-- Horizontal slice formula for `gridLPP`:
$G_{(x,y), (x+dx,y)} = \sum_{k=1}^{dx} \omega(x+k, y)$. -/
lemma gridLPP_horiz (ω : ℤ × ℤ → ℝ) (u : ℤ × ℤ) (dx : ℕ) :
    gridLPP ω u (u.1 + dx, u.2) = ∑ k ∈ Finset.range dx, ω (u.1 + k + 1, u.2) := by
  induction dx with
  | zero => simp
  | succ dx ih =>
    apply le_antisymm
    · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω
        (show gridLe u (u.1 + (dx + 1 : ℕ), u.2) from ⟨by omega, le_rfl⟩)
      have hlen := hγ.length_eq
      have hr : γ.length - 2 + 1 < γ.length := by omega
      have hstep := hγ.step_getElem hr
      have hlast : γ[γ.length - 2 + 1]'hr = (u.1 + (dx + 1 : ℕ), u.2) := by
        convert hγ.getElem_length_sub_one using 2; omega
      rw [hlast] at hstep
      have hmem := mem_lppBox.mp
        (hγ.mem_lppBox (List.getElem_mem (show γ.length - 2 < γ.length by omega)))
      rcases hstep with hs | hs
      · have hs1 := congrArg Prod.fst hs
        have hs2 := congrArg Prod.snd hs
        have hp : γ[γ.length - 2] = (u.1 + dx, u.2) := Prod.ext (by omega) (by omega)
        obtain ⟨hpre, _, _⟩ := hγ.split_at_index (r := γ.length - 2) (by omega)
        rw [hp] at hpre
        have hsnoc : γ = γ.take (γ.length - 1) ++ [(u.1 + (dx + 1 : ℕ), u.2)] := by
          conv_lhs =>
            rw [← List.dropLast_append_getLast hγ.ne_nil, List.dropLast_eq_take,
              List.getLast_eq_getElem, hγ.getElem_length_sub_one]
        rw [← hw, hsnoc, show γ.length - 1 = γ.length - 2 + 1 by omega,
          gridPathWeight_snoc ω hpre.ne_nil, Finset.sum_range_succ, ← ih]
        have h1 := pathWeight_le_gridLPP ω hpre
        rw [congrArg (·, u.2)
          (show u.1 + ((dx + 1 : ℕ) : ℤ) = u.1 + (dx : ℤ) + 1 by push_cast; ring)]
        linarith
      · have hs2 := congrArg Prod.snd hs
        have h12 : u.2 ≤ γ[γ.length - 2].2 := hmem.1.2
        omega
    · have hpw := pathWeight_le_gridLPP ω (isUpRightPath_horizGridPath u (dx + 1))
      rwa [gridPathWeight_horizGridPath] at hpw

/-- Translation invariance of `gridLPP`: $G_{\mathbf{u}+\mathbf{s}, \mathbf{v}+\mathbf{s}}(\omega)
= G_{\mathbf{u},\mathbf{v}}(\tau_{\mathbf{s}} \omega)$. -/
theorem gridLPP_translate (ω : ℤ × ℤ → ℝ) (u v s : ℤ × ℤ) :
    gridLPP (fun p ↦ ω (p + s)) u v = gridLPP ω (u + s) (v + s) := by
  by_cases h : gridLe u v
  · apply le_antisymm
    · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP (fun p ↦ ω (p + s)) h
      rw [← hw, ← gridPathWeight_map_add]
      exact pathWeight_le_gridLPP ω (hγ.map_add s)
    · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω (gridLe_add_left h s)
      rw [← hw]
      have hγ' : IsUpRightPath u v (γ.map (· + (-s))) := by
        simpa [add_assoc] using hγ.map_add (-s)
      have hpw := pathWeight_le_gridLPP (fun p ↦ ω (p + s)) hγ'
      rwa [gridPathWeight_map_add, show (fun p : ℤ × ℤ ↦ ω (p + (-s) + s)) = ω by
        ext p; simp [add_assoc]] at hpw
  · have h' : ¬ gridLe (u + s) (v + s) := fun hadd ↦ h (by simpa [gridLe_iff] using hadd)
    rw [gridLPP_of_not_gridLe _ h, gridLPP_of_not_gridLe _ h']

/-- Transpose invariance of `gridLPP`: $G_{\mathrm{swap}(u), \mathrm{swap}(v)}(\omega)
= G_{u, v}(\omega \circ \mathrm{swap})$. -/
theorem gridLPP_transpose (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) :
    gridLPP (fun p ↦ ω p.swap) u.swap v.swap = gridLPP ω u v := by
  by_cases h : gridLe u v
  · apply le_antisymm
    · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP (fun p ↦ ω p.swap)
        (show gridLe u.swap v.swap from ⟨h.2, h.1⟩)
      rw [← hw, ← gridPathWeight_map_swap]
      simpa using pathWeight_le_gridLPP ω hγ.map_swap
    · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω h
      rw [← hw]
      have hpw := pathWeight_le_gridLPP (fun p ↦ ω p.swap) hγ.map_swap
      rwa [gridPathWeight_map_swap, show (fun p : ℤ × ℤ ↦ ω p.swap.swap) = ω by
        ext p; simp] at hpw
  · have h' : ¬ gridLe u.swap v.swap := fun hs ↦ h ⟨hs.2, hs.1⟩
    rw [gridLPP_of_not_gridLe _ h, gridLPP_of_not_gridLe _ h']

/-- Vertical slice formula for `gridLPP`: $G_{(x,y), (x,y+dy)} = \sum_{k=1}^{dy} \omega(x, y+k)$. -/
lemma gridLPP_vert (ω : ℤ × ℤ → ℝ) (u : ℤ × ℤ) (dy : ℕ) :
    gridLPP ω u (u.1, u.2 + dy) = ∑ k ∈ Finset.range dy, ω (u.1, u.2 + k + 1) := by
  rw [← gridLPP_transpose ω u (u.1, u.2 + dy)]
  simpa using gridLPP_horiz (fun p ↦ ω p.swap) u.swap dy

private lemma continuous_finset_sup' (s : Finset (List (ℤ × ℤ))) (hs : s.Nonempty) :
    Continuous fun ω : ℤ × ℤ → ℝ ↦ s.sup' hs (gridPathWeight ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp at hs
  | insert γ s hγ ih =>
    by_cases hne : s.Nonempty
    · have heq : (fun ω : ℤ × ℤ → ℝ ↦ (insert γ s).sup' hs (gridPathWeight ω)) =
          fun ω ↦ max (gridPathWeight ω γ) (s.sup' hne (gridPathWeight ω)) := by
        ext ω
        exact le_antisymm
          (Finset.sup'_le _ _ fun p hp ↦ (Finset.mem_insert.mp hp).elim
            (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ (Finset.le_sup' _ h).trans (le_max_right _ _)))
          (max_le (Finset.le_sup' _ (Finset.mem_insert_self _ _))
            (Finset.sup'_le _ _ fun p hp ↦ Finset.le_sup' _ (Finset.mem_insert_of_mem hp)))
      rw [heq]
      exact (continuous_gridPathWeight γ).max (ih hne)
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hs0
      simpa using continuous_gridPathWeight γ

lemma continuous_gridLPP (u v : ℤ × ℤ) :
    Continuous fun ω : ℤ × ℤ → ℝ ↦ gridLPP ω u v := by
  by_cases h : gridLe u v
  · have hne : (gridPaths u v).Nonempty := gridPaths_nonempty_iff.mpr h
    have heq : (fun ω : ℤ × ℤ → ℝ ↦ gridLPP ω u v) =
        fun ω ↦ (gridPaths u v).sup' hne (gridPathWeight ω) := by
      ext ω; rw [gridLPP_def, dite_eq_left hne]
    rw [heq]
    exact continuous_finset_sup' (gridPaths u v) hne
  · simp only [gridLPP_of_not_gridLe _ h]; exact continuous_const

lemma measurable_gridLPP {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℤ × ℤ → ℝ}
    (hW : ∀ p, Measurable fun ω ↦ W ω p) (u v : ℤ × ℤ) :
    Measurable fun ω ↦ gridLPP (W ω) u v := by
  have hmeasW : Measurable W := Measurable.of_eval hW
  exact (continuous_gridLPP u v).measurable.comp hmeasW

lemma monotone_gridLPP (u v : ℤ × ℤ) : Monotone fun ω : ℤ × ℤ → ℝ ↦ gridLPP ω u v :=
  fun _ _ hle ↦ gridLPP_mono_weights fun p _ ↦ hle p

lemma isUpperSet_gridLPP_ge (u v : ℤ × ℤ) (r : ℝ) :
    IsUpperSet {ω : ℤ × ℤ → ℝ | r ≤ gridLPP ω u v} :=
  fun _ _ hle h ↦ h.trans (monotone_gridLPP u v hle)

lemma isClosed_gridLPP_ge (u v : ℤ × ℤ) (r : ℝ) :
    IsClosed {ω : ℤ × ℤ → ℝ | r ≤ gridLPP ω u v} :=
  isClosed_Ici.preimage (continuous_gridLPP u v)

end LastPassageValues

/-! ### 4. Crossing and Discrete IVT Properties -/

section CrossingProperties

/-- Discrete intermediate-value crossing lemma on equal-antidiagonal up-right paths: if
`γ₁ : u₁ → v₁` and `γ₂ : u₂ → v₂` start on the same anti-diagonal
($u_{1,1} + u_{1,2} = u_{2,1} + u_{2,2}$) with $u_{1,1} \le u_{2,1}$, $v_{1,1} \le v_{2,1}$,
and at index $r$ we have $(\gamma_2[r])_1 < (\gamma_1[r])_1$, then `γ₁` and `γ₂` intersect at some
index $a < r$ before $r$ and some index $b > r$ after $r$. -/
theorem IsUpRightPath.exists_inter_between_of_sum_eq {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    {γ₁ γ₂ : List (ℤ × ℤ)} (h₁ : IsUpRightPath u₁ v₁ γ₁) (h₂ : IsUpRightPath u₂ v₂ γ₂)
    (hsum_u : u₁.1 + u₁.2 = u₂.1 + u₂.2) (hsum_v : v₁.1 + v₁.2 = v₂.1 + v₂.2)
    (hu : u₁.1 ≤ u₂.1) (hv : v₁.1 ≤ v₂.1)
    {r : ℕ} (hr₁ : r < γ₁.length) (hr₂ : r < γ₂.length)
    (hcross : (γ₂[r]).1 < (γ₁[r]).1) :
    (∃ (a : ℕ) (ha₁ : a < γ₁.length) (ha₂ : a < γ₂.length), a < r ∧ γ₁[a] = γ₂[a]) ∧
      (∃ (b : ℕ) (hb₁ : b < γ₁.length) (hb₂ : b < γ₂.length), r < b ∧ γ₁[b] = γ₂[b]) := by
  have hlen : γ₁.length = γ₂.length := by
    have := h₁.length_eq; have := h₂.length_eq
    have ⟨_, _⟩ := h₁.gridLe; have ⟨_, _⟩ := h₂.gridLe; omega
  let f : ℕ → ℤ := fun s ↦
    if hs : s < γ₁.length ∧ s < γ₂.length then (γ₁[s]'hs.1).1 - (γ₂[s]'hs.2).1 else 0
  have hf_val : ∀ (s : ℕ) (hs1 : s < γ₁.length) (hs2 : s < γ₂.length),
      f s = (γ₁[s]'hs1).1 - (γ₂[s]'hs2).1 := fun s hs1 hs2 ↦
    dite_eq_left ⟨hs1, hs2⟩
  have step_fst {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ)
      {s : ℕ} (hs : s < γ.length) (hs' : s + 1 < γ.length) :
      (γ[s + 1]'hs').1 = (γ[s]'hs).1 ∨
        (γ[s + 1]'hs').1 = (γ[s]'hs).1 + 1 := by
    rcases h.step_getElem hs' with hk | hk
    · right; rw [hk]
    · left; rw [hk]
  have hf_step : ∀ s, 0 ≤ s → s < γ₁.length - 1 → |f (s + 1) - f s| ≤ 1 := fun s _ hs ↦ by
    have hs1 : s < γ₁.length := by omega
    have hs2 : s < γ₂.length := by omega
    have hs1' : s + 1 < γ₁.length := by omega
    have hs2' : s + 1 < γ₂.length := by omega
    rw [hf_val (s + 1) hs1' hs2', hf_val s hs1 hs2]
    rcases step_fst h₁ hs1 hs1' with ha | ha <;> rcases step_fst h₂ hs2 hs2' with hb | hb <;>
      (rw [ha, hb]; exact abs_le.mpr ⟨by omega, by omega⟩)
  have hf0 : f 0 ≤ 0 := by
    have h01 : 0 < γ₁.length := List.length_pos_of_ne_nil h₁.ne_nil
    have h02 : 0 < γ₂.length := List.length_pos_of_ne_nil h₂.ne_nil
    rw [hf_val 0 h01 h02, h₁.getElem_zero, h₂.getElem_zero]
    omega
  have hfr : 0 ≤ f r := by
    rw [hf_val r hr₁ hr₂]; omega
  obtain ⟨a, _, har, ha0⟩ :=
    PaperLib.ProbabilityTheory.discrete_ivt_int (Nat.zero_le r) hf0 hfr fun s _ hs2 ↦ by
      have := abs_le.mp (hf_step s (Nat.zero_le s) (by omega)); omega
  have ha₁ : a < γ₁.length := by omega
  have ha₂ : a < γ₂.length := by omega
  have ha_lt : a < r := by
    by_contra hge
    have har' : a = r := by omega
    rw [har'] at ha0
    rw [hf_val r hr₁ hr₂] at ha0; omega
  have ha_eq : γ₁[a] = γ₂[a] := by
    rw [hf_val a ha₁ ha₂] at ha0
    have s1 := h₁.sum_coords_getElem ha₁
    have s2 := h₂.sum_coords_getElem ha₂
    exact Prod.ext (by omega) (by omega)
  let g : ℕ → ℤ := fun s ↦ -f s
  have hgr : g r ≤ 0 := by
    simp only [g]; rw [hf_val r hr₁ hr₂]; omega
  have hgend : 0 ≤ g (γ₁.length - 1) := by
    have he1 : γ₁.length - 1 < γ₁.length := by omega
    have he2 : γ₁.length - 1 < γ₂.length := by omega
    simp only [g]; rw [hf_val (γ₁.length - 1) he1 he2]
    have hl1 : γ₁[γ₁.length - 1]'he1 = v₁ := h₁.getElem_length_sub_one
    have hl2 : γ₂[γ₁.length - 1]'he2 = v₂ := by
      convert h₂.getElem_length_sub_one using 2; omega
    rw [hl1, hl2]; omega
  obtain ⟨b, hrb, hbend, hb0⟩ :=
    PaperLib.ProbabilityTheory.discrete_ivt_int (show r ≤ γ₁.length - 1 by omega) hgr hgend
      fun s _ hs2 ↦ by
        have := abs_le.mp (hf_step s (Nat.zero_le s) hs2); simp only [g]; omega
  have hb₁ : b < γ₁.length := by omega
  have hb₂ : b < γ₂.length := by omega
  have hb_gt : r < b := by
    by_contra hle
    have hbr : b = r := by omega
    rw [hbr] at hb0
    simp only [g] at hb0; rw [hf_val r hr₁ hr₂] at hb0; omega
  have hb_eq : γ₁[b] = γ₂[b] := by
    simp only [g] at hb0; rw [hf_val b hb₁ hb₂] at hb0
    have s1 := h₁.sum_coords_getElem hb₁
    have s2 := h₂.sum_coords_getElem hb₂
    exact Prod.ext (by omega) (by omega)
  exact ⟨⟨a, ha₁, ha₂, ha_lt, ha_eq⟩, ⟨b, hb₁, hb₂, hb_gt, hb_eq⟩⟩

/-- Switching inequality for two intersecting up-right paths. -/
theorem gridPathWeight_add_le_switch_of_inter (ω : ℤ × ℤ → ℝ) {u₁ v₁ u₂ v₂ z : ℤ × ℤ}
    {γ₁ γ₂ : List (ℤ × ℤ)} (h₁ : IsUpRightPath u₁ v₁ γ₁) (h₂ : IsUpRightPath u₂ v₂ γ₂)
    (hz₁ : z ∈ γ₁) (hz₂ : z ∈ γ₂) :
    gridPathWeight ω γ₁ + gridPathWeight ω γ₂ ≤ gridLPP ω u₁ v₂ + gridLPP ω u₂ v₁ := by
  obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem hz₁
  obtain ⟨r₂, hr₂, hzeq⟩ := List.getElem_of_mem hz₂
  obtain ⟨hpre₁, hsuf₁, _⟩ := h₁.split_at_index hr₁
  obtain ⟨hpre₂, hsuf₂, _⟩ := h₂.split_at_index hr₂
  rw [hzeq] at hpre₂ hsuf₂
  have h12 := pathWeight_le_gridLPP ω (hpre₁.append hsuf₂)
  have h21 := pathWeight_le_gridLPP ω (hpre₂.append hsuf₁)
  rw [gridPathWeight_append_tail ω hpre₁.ne_nil] at h12
  rw [gridPathWeight_append_tail ω hpre₂.ne_nil] at h21
  rw [gridPathWeight_split_at_index ω h₁ hr₁, gridPathWeight_split_at_index ω h₂ hr₂]
  linarith

end CrossingProperties

end PaperLib.ProbabilityTheory
