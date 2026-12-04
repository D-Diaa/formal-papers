module

public import PaperLib.Combinatorics.SimpleGraph.S123FreeTww
public import PaperLib.Combinatorics.SimpleGraph.S123FreeModule
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Induced Cycles and Paths in $S_{1,2,3}$-Free Colored Bipartite Graphs

This module proves the twin-splitting lemmas on induced $P_7$ subgraphs, the outside-vertex
classifications on induced even cycles $C_{2k}$ ($k \ge 4$) and induced paths $P_m$ ($m \ge 7$),
the structural characterization that every finite bipartite-prime $S_{1,2,3}$-free colored
bipartite graph containing an induced even cycle $C_{2k}$ ($k \ge 4$) is isomorphic to $C_{2k}$,
and the resulting pure bipartite twin-width bound `HasBipTwwLe G 3`.

## Main definitions

* `PaperLib.SimpleGraph.IsInducedP7`: induced colored bipartite $P_7$ (`Fin 4`, `Fin 3`).
* `PaperLib.SimpleGraph.IsInducedEvenCycle`: induced colored bipartite even cycle $C_{2k}$
  (`2 ≤ k`).
* `PaperLib.SimpleGraph.IsInducedBipPath`: induced colored bipartite path $P_{a+b}$
  (`a = b ∨ a = b + 1`).

## Main results

* `PaperLib.SimpleGraph.p7_twin_adj_iff`, `PaperLib.SimpleGraph.p7_ec_Y_twin_X`,
  `PaperLib.SimpleGraph.p7_ec_X_twin_Y`: universal twin-splitting lemmas on induced $P_7$.
* `PaperLib.SimpleGraph.evenCycle_outside_X`, `PaperLib.SimpleGraph.evenCycle_outside_Y`:
  outside-vertex neighborhood classifications on induced even cycles $C_{2k}$ ($k \ge 4$).
* `PaperLib.SimpleGraph.bijective_of_isBipPrime_isInducedEvenCycle`,
  `PaperLib.SimpleGraph.hasBipTwwLe_three_of_isInducedEvenCycle`: every finite bipartite-prime
  $S_{1,2,3}$-free colored bipartite graph containing an induced even cycle $C_{2k}$ ($k \ge 4$)
  is isomorphic to $C_{2k}$ and has pure bipartite twin-width at most `3`.
* `PaperLib.SimpleGraph.p7_outside_X`, `PaperLib.SimpleGraph.p7_outside_Y`,
  `PaperLib.SimpleGraph.path_ge8_outside`: outside-vertex neighborhood classifications on induced
  paths $P_m$ ($m \ge 7$).

## References

* V. V. Lozin, "Bipartite Graphs without a Skew Star", *Discrete Math.* **257**:1 (2002), 83–100,
  `doi:10.1016/S0012-365X(01)00471-X`.
* V. V. Lozin and J. Volz, "The Clique-Width of Bipartite Graphs in Monogenic Classes",
  *Int. J. Found. Comput. Sci.* **19**:2 (2008), 477–494, Theorem 3,
  `doi:10.1142/S0129054108005772`.
-/

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Induced $P_7$, Even Cycles, and Paths -/

/-- `IsInducedP7 G x y` means `x 0 - y 0 - x 1 - y 1 - x 2 - y 2 - x 3` is an induced $P_7$. -/
@[expose]
def IsInducedP7 {X Y : Type*} (G : ColoredBipartiteGraph X Y)
    (x : Fin 4 → X) (y : Fin 3 → Y) : Prop :=
  ∀ (i : Fin 4) (j : Fin 3), G.Adj (x i) (y j) ↔ i.1 = j.1 ∨ i.1 = j.1 + 1

/-- `IsInducedEvenCycle G k x y` means `(x, y)` spans an induced even cycle $C_{2k}$ (`2 ≤ k`). -/
@[expose]
def IsInducedEvenCycle {X Y : Type*} (G : ColoredBipartiteGraph X Y) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) : Prop :=
  2 ≤ k ∧ Function.Injective x ∧ Function.Injective y ∧
    ∀ (i j : Fin k), G.Adj (x i) (y j) ↔ i.1 = j.1 ∨ i.1 = (j.1 + 1) % k

/-- `IsInducedBipPath G a b x y` means `(x, y)` spans an induced path of length `a + b` starting on
side `X`, with `a = b ∨ a = b + 1`. -/
@[expose]
def IsInducedBipPath {X Y : Type*} (G : ColoredBipartiteGraph X Y) (a b : ℕ)
    (x : Fin a → X) (y : Fin b → Y) : Prop :=
  (a = b ∨ a = b + 1) ∧ Function.Injective x ∧ Function.Injective y ∧
    ∀ (i : Fin a) (j : Fin b), G.Adj (x i) (y j) ↔ i.1 = j.1 ∨ i.1 = j.1 + 1

/-- No bipartite graph contains an induced even cycle of length `0`. -/
@[simp]
theorem not_isInducedEvenCycle_zero {X Y : Type*} (G : ColoredBipartiteGraph X Y)
    (x : Fin 0 → X) (y : Fin 0 → Y) : ¬IsInducedEvenCycle G 0 x y :=
  fun h ↦ by have := h.1; omega

/-- No bipartite graph contains an induced even cycle on `1 + 1` vertices (`k = 1`). -/
@[simp]
theorem not_isInducedEvenCycle_one {X Y : Type*} (G : ColoredBipartiteGraph X Y)
    (x : Fin 1 → X) (y : Fin 1 → Y) : ¬IsInducedEvenCycle G 1 x y :=
  fun h ↦ by have := h.1; omega

/-- Every colored bipartite graph trivially contains the empty `(0, 0)`-path. -/
@[simp]
theorem isInducedBipPath_zero_zero {X Y : Type*} (G : ColoredBipartiteGraph X Y)
    (x : Fin 0 → X) (y : Fin 0 → Y) : IsInducedBipPath G 0 0 x y :=
  ⟨Or.inl rfl, Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
    fun i ↦ i.elim0⟩

/-- For `k ≥ 3`, the cyclic bipartite adjacency relation forces `x` and `y` to be injective. -/
theorem IsInducedEvenCycle.of_three_le {X Y : Type*} {G : ColoredBipartiteGraph X Y} {k : ℕ}
    (hk : 3 ≤ k) {x : Fin k → X} {y : Fin k → Y}
    (hadj : ∀ (i j : Fin k), G.Adj (x i) (y j) ↔ i.1 = j.1 ∨ i.1 = (j.1 + 1) % k) :
    IsInducedEvenCycle G k x y := by
  refine ⟨by omega, ?_, ?_, hadj⟩
  · intro i₁ i₂ h
    have h1 := (hadj i₁ i₁).mpr (Or.inl rfl)
    rw [h, hadj] at h1
    have hprev_add : ((i₁.1 + k - 1) % k + 1) % k = i₁.1 := by
      have hi1 := i₁.2
      by_cases h0 : i₁.1 = 0
      · rw [h0]; simp [Nat.mod_eq_of_lt (show k - 1 < k by omega),
          show k - 1 + 1 = k by omega, Nat.mod_self]
      · have hsub : (i₁.1 + k - 1) % k = i₁.1 - 1 := by
          rw [show i₁.1 + k - 1 = k + (i₁.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hsub, show i₁.1 - 1 + 1 = i₁.1 by omega, Nat.mod_eq_of_lt hi1]
    have h2 := (hadj i₁ ⟨(i₁.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩).mpr (Or.inr hprev_add.symm)
    rw [h, hadj] at h2
    dsimp at h2; rw [hprev_add] at h2
    rcases h1 with h1 | h1
    · exact Fin.ext h1.symm
    · rcases h2 with h2 | h2
      · exfalso
        have hstep : ((i₁.1 + 1) % k + 1) % k = i₁.1 := by
          have : (i₁.1 + k - 1) % k = (i₁.1 + 1) % k := h2.symm.trans h1
          rw [← this]; exact hprev_add
        rw [Nat.mod_add_mod] at hstep
        have hi1 := i₁.2
        by_cases hlt : i₁.1 + 2 < k
        · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hstep; omega
      · exact Fin.ext h2.symm
  · intro j₁ j₂ h
    have h1 := (hadj j₁ j₁).mpr (Or.inl rfl)
    rw [h, hadj] at h1
    have h2 := (hadj ⟨(j₁.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ j₁).mpr (Or.inr rfl)
    rw [h, hadj] at h2; dsimp at h2
    rcases h1 with h1 | h1
    · exact Fin.ext h1
    · rcases h2 with h2 | h2
      · exfalso
        have hstep : ((j₂.1 + 1) % k + 1) % k = j₂.1 := by rw [← h1]; exact h2
        rw [Nat.mod_add_mod] at hstep
        have hj2 := j₂.2
        by_cases hlt : j₂.1 + 2 < k
        · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hstep; omega
      · have hmod : (1 + j₁.1) % k = (1 + j₂.1) % k := by simpa [Nat.add_comm] using h2
        have hj1 := j₁.2; have hj2 := j₂.2
        have hval : ∀ z, z < k → (1 + z) % k = if 1 + z < k then 1 + z else 0 := by
          intro z hz; split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [show 1 + z = k by omega, Nat.mod_self]
        rw [hval j₁.1 hj1, hval j₂.1 hj2] at hmod
        split_ifs at hmod <;> exact Fin.ext (by omega)

/-- For `a + b ≥ 4`, the path bipartite adjacency relation forces `x` and `y` to be injective. -/
theorem IsInducedBipPath.of_four_le {X Y : Type*} {G : ColoredBipartiteGraph X Y} {a b : ℕ}
    (hab : a = b ∨ a = b + 1) (h4 : 4 ≤ a + b) {x : Fin a → X} {y : Fin b → Y}
    (hadj : ∀ (i : Fin a) (j : Fin b), G.Adj (x i) (y j) ↔ i.1 = j.1 ∨ i.1 = j.1 + 1) :
    IsInducedBipPath G a b x y := by
  have ha2 : 2 ≤ a := by rcases hab with h | h <;> omega
  have hb2 : 2 ≤ b := by rcases hab with h | h <;> omega
  refine ⟨hab, ?_, ?_, hadj⟩
  · intro i₁ i₂ h
    have hsame : ∀ j : Fin b, (i₁.1 = j.1 ∨ i₁.1 = j.1 + 1) ↔ (i₂.1 = j.1 ∨ i₂.1 = j.1 + 1) :=
      fun j ↦ (hadj i₁ j).symm.trans (h ▸ hadj i₂ j)
    by_cases h1 : i₁.1 < b
    · have h1a := (hsame ⟨i₁.1, h1⟩).mp (Or.inl rfl); dsimp at h1a
      by_cases h0 : i₁.1 = 0
      · by_cases hi2 : i₂.1 = 0
        · exact Fin.ext (by omega)
        · have hi2_1 : i₂.1 = 1 := by omega
          have := (hsame ⟨1, by omega⟩).mpr (by dsimp; omega); dsimp at this; omega
      · have h1b := (hsame ⟨i₁.1 - 1, by omega⟩).mp (by dsimp; omega); dsimp at h1b; omega
    · have hi1_end : i₁.1 = b := by rcases hab with h' | h' <;> omega
      have h1b := (hsame ⟨b - 1, by omega⟩).mp (by dsimp; omega); dsimp at h1b
      by_cases hi2 : i₂.1 = b
      · exact Fin.ext (by omega)
      · have hi2_m : i₂.1 = b - 1 := by omega
        have := (hsame ⟨b - 2, by omega⟩).mpr (by dsimp; omega); dsimp at this; omega
  · intro j₁ j₂ h
    have hsame : ∀ i : Fin a, (i.1 = j₁.1 ∨ i.1 = j₁.1 + 1) ↔ (i.1 = j₂.1 ∨ i.1 = j₂.1 + 1) :=
      fun i ↦ (hadj i j₁).symm.trans (h ▸ hadj i j₂)
    have h1 := (hsame ⟨j₁.1, by omega⟩).mp (Or.inl rfl); dsimp at h1
    by_cases hlast : j₁.1 + 1 < a
    · have h2 := (hsame ⟨j₁.1 + 1, hlast⟩).mp (Or.inr rfl); dsimp at h2; exact Fin.ext (by omega)
    · have hj1_end : j₁.1 + 1 = a := by rcases hab with h' | h' <;> omega
      by_cases hj2 : j₂.1 = j₁.1
      · exact Fin.ext hj2.symm
      · have hj2_m : j₂.1 + 1 = j₁.1 := by omega
        have := (hsame ⟨j₁.1 - 1, by omega⟩).mpr (by dsimp; omega); dsimp at this; omega

example :
    let C4 : ColoredBipartiteGraph (Fin 2) (Fin 2) := ⟨Set.univ⟩
    IsInducedEvenCycle C4 2 id id := by
  refine ⟨le_rfl, Function.injective_id, Function.injective_id, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp

example :
    let K2 : ColoredBipartiteGraph Unit Unit := ⟨Set.univ⟩
    ¬IsInducedBipPath K2 2 1 (fun _ ↦ ()) (fun _ ↦ ()) := by
  intro K2 hP
  have := hP.2.1 (a₁ := 0) (a₂ := 1) rfl
  simp at this

private lemma isInducedP7_rev {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y) :
    IsInducedP7 G (fun i : Fin 4 ↦ x ⟨3 - i.1, by omega⟩)
      (fun j : Fin 3 ↦ y ⟨2 - j.1, by omega⟩) := by
  intro i j; rw [hP]; dsimp; omega

/-! ### 2. Universal $P_7$ Twin-Splitting Lemmas -/

private lemma p7_twin_adj_iff_half {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y)
    {i : Fin 4} (hi : i.1 ≤ 1) (j : Fin 3) {x' : X} {y' : Y}
    (hx' : ∀ j' : Fin 3, G.Adj x' (y j') ↔ G.Adj (x i) (y j'))
    (hy' : ∀ i' : Fin 4, G.Adj (x i') y' ↔ G.Adj (x i') (y j)) :
    G.Adj x' y' ↔ G.Adj (x i) (y j) := by
  have ha (a : Fin 4) (b : Fin 3) : G.Adj (x a) (y b) ↔ a.1 = b.1 ∨ a.1 = b.1 + 1 := hP a b
  have hx'a (b : Fin 3) : G.Adj x' (y b) ↔ i.1 = b.1 ∨ i.1 = b.1 + 1 := (hx' b).trans (ha i b)
  have hy'a (a : Fin 4) : G.Adj (x a) y' ↔ a.1 = j.1 ∨ a.1 = j.1 + 1 := (hy' a).trans (ha a j)
  fin_cases i
  · fin_cases j
    · refine iff_of_true ?_ ((ha 0 0).mpr (by decide))
      by_contra h
      exact hfree (hasS123_left (x0 := x 1) (x1 := x') (x2 := x 2)
        (y0 := y') (y1 := y 0) (y2 := y 1) (y3 := y 2)
        ((hy'a 1).mpr (by decide)) ((ha 1 0).mpr (by decide)) ((ha 1 1).mpr (by decide))
          (mt (ha 1 2).mp (by decide))
        h ((hx'a 0).mpr (by decide)) (mt (hx'a 1).mp (by decide)) (mt (hx'a 2).mp (by decide))
        (mt (hy'a 2).mp (by decide)) (mt (ha 2 0).mp (by decide)) ((ha 2 1).mpr (by decide))
          ((ha 2 2).mpr (by decide)))
    · refine iff_of_false ?_ (mt (ha 0 1).mp (by decide))
      intro h
      exact hfree (hasS123_left (x0 := x 2) (x1 := x 3) (x2 := x')
        (y0 := y 1) (y1 := y 2) (y2 := y') (y3 := y 0)
        ((ha 2 1).mpr (by decide)) ((ha 2 2).mpr (by decide)) ((hy'a 2).mpr (by decide))
          (mt (ha 2 0).mp (by decide))
        (mt (ha 3 1).mp (by decide)) ((ha 3 2).mpr (by decide)) (mt (hy'a 3).mp (by decide))
          (mt (ha 3 0).mp (by decide))
        (mt (hx'a 1).mp (by decide)) (mt (hx'a 2).mp (by decide)) h ((hx'a 0).mpr (by decide)))
    · refine iff_of_false ?_ (mt (ha 0 2).mp (by decide))
      intro h
      exact hfree (hasS123_right (y0 := y 0) (y1 := y 1) (y2 := y')
        (x0 := x 0) (x1 := x 1) (x2 := x') (x3 := x 3)
        ((ha 0 0).mpr (by decide)) ((ha 1 0).mpr (by decide)) ((hx'a 0).mpr (by decide))
          (mt (ha 3 0).mp (by decide))
        (mt (ha 0 1).mp (by decide)) ((ha 1 1).mpr (by decide)) (mt (hx'a 1).mp (by decide))
          (mt (ha 3 1).mp (by decide))
        (mt (hy'a 0).mp (by decide)) (mt (hy'a 1).mp (by decide)) h ((hy'a 3).mpr (by decide)))
  · fin_cases j
    · refine iff_of_true ?_ ((ha 1 0).mpr (by decide))
      by_contra h
      exact hfree (hasS123_right (y0 := y 1) (y1 := y 2) (y2 := y')
        (x0 := x') (x1 := x 2) (x2 := x 1) (x3 := x 0)
        ((hx'a 1).mpr (by decide)) ((ha 2 1).mpr (by decide)) ((ha 1 1).mpr (by decide))
          (mt (ha 0 1).mp (by decide))
        (mt (hx'a 2).mp (by decide)) ((ha 2 2).mpr (by decide)) (mt (ha 1 2).mp (by decide))
          (mt (ha 0 2).mp (by decide))
        h (mt (hy'a 2).mp (by decide)) ((hy'a 1).mpr (by decide)) ((hy'a 0).mpr (by decide)))
    · refine iff_of_true ?_ ((ha 1 1).mpr (by decide))
      by_contra h
      exact hfree (hasS123_left (x0 := x 2) (x1 := x 3) (x2 := x')
        (y0 := y') (y1 := y 2) (y2 := y 1) (y3 := y 0)
        ((hy'a 2).mpr (by decide)) ((ha 2 2).mpr (by decide)) ((ha 2 1).mpr (by decide))
          (mt (ha 2 0).mp (by decide))
        (mt (hy'a 3).mp (by decide)) ((ha 3 2).mpr (by decide)) (mt (ha 3 1).mp (by decide))
          (mt (ha 3 0).mp (by decide))
        h (mt (hx'a 2).mp (by decide)) ((hx'a 1).mpr (by decide)) ((hx'a 0).mpr (by decide)))
    · refine iff_of_false ?_ (mt (ha 1 2).mp (by decide))
      intro h
      exact hfree (hasS123_left (x0 := x') (x1 := x 0) (x2 := x 3)
        (y0 := y 1) (y1 := y 0) (y2 := y') (y3 := y 2)
        ((hx'a 1).mpr (by decide)) ((hx'a 0).mpr (by decide)) h (mt (hx'a 2).mp (by decide))
        (mt (ha 0 1).mp (by decide)) ((ha 0 0).mpr (by decide)) (mt (hy'a 0).mp (by decide))
          (mt (ha 0 2).mp (by decide))
        (mt (ha 3 1).mp (by decide)) (mt (ha 3 0).mp (by decide)) ((hy'a 3).mpr (by decide))
          ((ha 3 2).mpr (by decide)))
  · dsimp at hi; omega
  · dsimp at hi; omega

/-- In an $S_{1,2,3}$-free graph, twins on an induced $P_7$ preserve mutual adjacency. -/
theorem p7_twin_adj_iff {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y)
    (i : Fin 4) (j : Fin 3) {x' : X} {y' : Y}
    (hx' : ∀ j' : Fin 3, G.Adj x' (y j') ↔ G.Adj (x i) (y j'))
    (hy' : ∀ i' : Fin 4, G.Adj (x i') y' ↔ G.Adj (x i') (y j)) :
    G.Adj x' y' ↔ G.Adj (x i) (y j) := by
  by_cases hi : i.1 ≤ 1
  · exact p7_twin_adj_iff_half hfree hP hi j hx' hy'
  · let i' : Fin 4 := ⟨3 - i.1, by omega⟩
    let j' : Fin 3 := ⟨2 - j.1, by omega⟩
    have hrev := p7_twin_adj_iff_half hfree (isInducedP7_rev hP) (i := i') (by dsimp [i']; omega) j'
      (x' := x') (y' := y')
      (fun b ↦ by
        have hi0 : (⟨3 - i'.1, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp [i']; omega)
        simpa [hi0] using hx' ⟨2 - b.1, by omega⟩)
      (fun a ↦ by
        have hj0 : (⟨2 - j'.1, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp [j']; omega)
        simpa [hj0] using hy' ⟨3 - a.1, by omega⟩)
    have hi0 : (⟨3 - i'.1, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp [i']; omega)
    have hj0 : (⟨2 - j'.1, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp [j']; omega)
    simpa [hi0, hj0] using hrev

private lemma p7_ec_Y_twin_X_half {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y)
    {i : Fin 4} (hi : i.1 ≤ 1) {x' : X} {w : Y}
    (hx' : ∀ j' : Fin 3, G.Adj x' (y j') ↔ G.Adj (x i) (y j'))
    (hw : (∀ i' : Fin 4, ¬G.Adj (x i') w) ∨ (∀ i' : Fin 4, G.Adj (x i') w)) :
    G.Adj x' w ↔ G.Adj (x i) w := by
  have ha (a : Fin 4) (b : Fin 3) : G.Adj (x a) (y b) ↔ a.1 = b.1 ∨ a.1 = b.1 + 1 := hP a b
  have hx'a (b : Fin 3) : G.Adj x' (y b) ↔ i.1 = b.1 ∨ i.1 = b.1 + 1 := (hx' b).trans (ha i b)
  fin_cases i
  · rcases hw with hemp | hcomp
    · refine iff_of_false ?_ (hemp 0)
      intro h
      exact hfree (hasS123_right (y0 := y 0) (y1 := w) (y2 := y 1)
        (x0 := x 0) (x1 := x') (x2 := x 1) (x3 := x 2)
        ((ha 0 0).mpr (by decide)) ((hx'a 0).mpr (by decide)) ((ha 1 0).mpr (by decide))
          (mt (ha 2 0).mp (by decide))
        (hemp 0) h (hemp 1) (hemp 2)
        (mt (ha 0 1).mp (by decide)) (mt (hx'a 1).mp (by decide)) ((ha 1 1).mpr (by decide))
          ((ha 2 1).mpr (by decide)))
    · refine iff_of_true ?_ (hcomp 0)
      by_contra h
      exact hfree (hasS123_left (x0 := x 1) (x1 := x') (x2 := x 3)
        (y0 := y 1) (y1 := y 0) (y2 := w) (y3 := y 2)
        ((ha 1 1).mpr (by decide)) ((ha 1 0).mpr (by decide)) (hcomp 1)
          (mt (ha 1 2).mp (by decide))
        (mt (hx'a 1).mp (by decide)) ((hx'a 0).mpr (by decide)) h (mt (hx'a 2).mp (by decide))
        (mt (ha 3 1).mp (by decide)) (mt (ha 3 0).mp (by decide)) (hcomp 3)
          ((ha 3 2).mpr (by decide)))
  · rcases hw with hemp | hcomp
    · refine iff_of_false ?_ (hemp 1)
      intro h
      exact hfree (hasS123_left (x0 := x') (x1 := x 0) (x2 := x 2)
        (y0 := w) (y1 := y 0) (y2 := y 1) (y3 := y 2)
        h ((hx'a 0).mpr (by decide)) ((hx'a 1).mpr (by decide)) (mt (hx'a 2).mp (by decide))
        (hemp 0) ((ha 0 0).mpr (by decide)) (mt (ha 0 1).mp (by decide))
          (mt (ha 0 2).mp (by decide))
        (hemp 2) (mt (ha 2 0).mp (by decide)) ((ha 2 1).mpr (by decide))
          ((ha 2 2).mpr (by decide)))
    · refine iff_of_true ?_ (hcomp 1)
      by_contra h
      exact hfree (hasS123_right (y0 := w) (y1 := y 2) (y2 := y 1)
        (x0 := x 0) (x1 := x 3) (x2 := x 1) (x3 := x')
        (hcomp 0) (hcomp 3) (hcomp 1) h
        (mt (ha 0 2).mp (by decide)) ((ha 3 2).mpr (by decide)) (mt (ha 1 2).mp (by decide))
          (mt (hx'a 2).mp (by decide))
        (mt (ha 0 1).mp (by decide)) (mt (ha 3 1).mp (by decide)) ((ha 1 1).mpr (by decide))
          ((hx'a 1).mpr (by decide)))
  · dsimp at hi; omega
  · dsimp at hi; omega

/-- A vertex `w : Y` empty or complete to `x` agrees on `x i` and any twin `x'` of `x i`. -/
theorem p7_ec_Y_twin_X {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y)
    (i : Fin 4) {x' : X} {w : Y}
    (hx' : ∀ j' : Fin 3, G.Adj x' (y j') ↔ G.Adj (x i) (y j'))
    (hw : (∀ i' : Fin 4, ¬G.Adj (x i') w) ∨ (∀ i' : Fin 4, G.Adj (x i') w)) :
    G.Adj x' w ↔ G.Adj (x i) w := by
  by_cases hi : i.1 ≤ 1
  · exact p7_ec_Y_twin_X_half hfree hP hi hx' hw
  · let i' : Fin 4 := ⟨3 - i.1, by omega⟩
    have hi0 : (⟨3 - i'.1, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp [i']; omega)
    have hrev := p7_ec_Y_twin_X_half hfree (isInducedP7_rev hP) (i := i') (by dsimp [i']; omega)
      (x' := x') (w := w)
      (fun b ↦ by simpa [hi0] using hx' ⟨2 - b.1, by omega⟩)
      (hw.imp (fun h a ↦ h _) (fun h a ↦ h _))
    simpa [hi0] using hrev

/-- A vertex `w : X` empty or complete to `y` agrees on `y j` and any twin `y'` of `y j`. -/
theorem p7_ec_X_twin_Y {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y)
    (j : Fin 3) {y' : Y} {w : X}
    (hy' : ∀ i' : Fin 4, G.Adj (x i') y' ↔ G.Adj (x i') (y j))
    (hw : (∀ j' : Fin 3, ¬G.Adj w (y j')) ∨ (∀ j' : Fin 3, G.Adj w (y j'))) :
    G.Adj w y' ↔ G.Adj w (y j) := by
  have ha (a : Fin 4) (b : Fin 3) : G.Adj (x a) (y b) ↔ a.1 = b.1 ∨ a.1 = b.1 + 1 := hP a b
  have hy'a (a : Fin 4) : G.Adj (x a) y' ↔ a.1 = j.1 ∨ a.1 = j.1 + 1 := (hy' a).trans (ha a j)
  fin_cases j
  · rcases hw with hemp | hcomp
    · refine iff_of_false ?_ (hemp 0)
      intro h
      exact hfree (hasS123_left (x0 := x 1) (x1 := w) (x2 := x 2)
        (y0 := y 0) (y1 := y') (y2 := y 1) (y3 := y 2)
        ((ha 1 0).mpr (by decide)) ((hy'a 1).mpr (by decide)) ((ha 1 1).mpr (by decide))
          (mt (ha 1 2).mp (by decide))
        (hemp 0) h (hemp 1) (hemp 2)
        (mt (ha 2 0).mp (by decide)) (mt (hy'a 2).mp (by decide)) ((ha 2 1).mpr (by decide))
          ((ha 2 2).mpr (by decide)))
    · refine iff_of_true ?_ (hcomp 0)
      by_contra h
      exact hfree (hasS123_left (x0 := w) (x1 := x 3) (x2 := x 0)
        (y0 := y 1) (y1 := y 2) (y2 := y 0) (y3 := y')
        (hcomp 1) (hcomp 2) (hcomp 0) h
        (mt (ha 3 1).mp (by decide)) ((ha 3 2).mpr (by decide)) (mt (ha 3 0).mp (by decide))
          (mt (hy'a 3).mp (by decide))
        (mt (ha 0 1).mp (by decide)) (mt (ha 0 2).mp (by decide)) ((ha 0 0).mpr (by decide))
          ((hy'a 0).mpr (by decide)))
  · rcases hw with hemp | hcomp
    · refine iff_of_false ?_ (hemp 1)
      intro h
      exact hfree (hasS123_right (y0 := y') (y1 := y 0) (y2 := y 2)
        (x0 := w) (x1 := x 1) (x2 := x 2) (x3 := x 3)
        h ((hy'a 1).mpr (by decide)) ((hy'a 2).mpr (by decide)) (mt (hy'a 3).mp (by decide))
        (hemp 0) ((ha 1 0).mpr (by decide)) (mt (ha 2 0).mp (by decide))
          (mt (ha 3 0).mp (by decide))
        (hemp 2) (mt (ha 1 2).mp (by decide)) ((ha 2 2).mpr (by decide))
          ((ha 3 2).mpr (by decide)))
    · refine iff_of_true ?_ (hcomp 1)
      by_contra h
      exact hfree (hasS123_right (y0 := y 0) (y1 := y') (y2 := y 2)
        (x0 := x 0) (x1 := x 1) (x2 := w) (x3 := x 3)
        ((ha 0 0).mpr (by decide)) ((ha 1 0).mpr (by decide)) (hcomp 0)
          (mt (ha 3 0).mp (by decide))
        (mt (hy'a 0).mp (by decide)) ((hy'a 1).mpr (by decide)) h (mt (hy'a 3).mp (by decide))
        (mt (ha 0 2).mp (by decide)) (mt (ha 1 2).mp (by decide)) (hcomp 2)
          ((ha 3 2).mpr (by decide)))
  · rcases hw with hemp | hcomp
    · refine iff_of_false ?_ (hemp 2)
      intro h
      exact hfree (hasS123_left (x0 := x 2) (x1 := w) (x2 := x 1)
        (y0 := y 2) (y1 := y') (y2 := y 1) (y3 := y 0)
        ((ha 2 2).mpr (by decide)) ((hy'a 2).mpr (by decide)) ((ha 2 1).mpr (by decide))
          (mt (ha 2 0).mp (by decide))
        (hemp 2) h (hemp 1) (hemp 0)
        (mt (ha 1 2).mp (by decide)) (mt (hy'a 1).mp (by decide)) ((ha 1 1).mpr (by decide))
          ((ha 1 0).mpr (by decide)))
    · refine iff_of_true ?_ (hcomp 2)
      by_contra h
      exact hfree (hasS123_left (x0 := w) (x1 := x 0) (x2 := x 3)
        (y0 := y 1) (y1 := y 0) (y2 := y 2) (y3 := y')
        (hcomp 1) (hcomp 0) (hcomp 2) h
        (mt (ha 0 1).mp (by decide)) ((ha 0 0).mpr (by decide)) (mt (ha 0 2).mp (by decide))
          (mt (hy'a 0).mp (by decide))
        (mt (ha 3 1).mp (by decide)) (mt (ha 3 0).mp (by decide)) ((ha 3 2).mpr (by decide))
          ((hy'a 3).mpr (by decide)))

/-! ### 3. Prime Graphs Containing an Induced Even Cycle $C_{2k}$ ($k \ge 4$) -/

/-- Cyclic shift of `Fin k`: `cycAdd k s i = (s + i) % k`. -/
private def cycAdd (k : ℕ) (hk : 0 < k) (s i : ℕ) : Fin k :=
  ⟨(s + i) % k, Nat.mod_lt _ hk⟩

private lemma mod_add_cancel {k s a b : ℕ} (ha : a < k) (hb : b < k)
    (h : (s + a) % k = (s + b) % k) : a = b := by
  have hk : 0 < k := by omega
  have h1 : (s % k + a) % k = (s % k + b) % k := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact h
  have hs : s % k < k := Nat.mod_lt _ hk
  have hval : ∀ x, x < k →
      (s % k + x) % k = if s % k + x < k then s % k + x else s % k + x - k := by
    intro x hx; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show s % k + x = (s % k + x - k) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hval a ha, hval b hb] at h1
  split_ifs at h1 <;> omega

private lemma mod_add_one_cancel {k s a b : ℕ} (ha : a < k) (hb : b < k) :
    (s + a) % k = ((s + b) % k + 1) % k ↔ a = (b + 1) % k := by
  have hk : 0 < k := by omega
  have hr : ((s + b) % k + 1) % k = (s + (b + 1) % k) % k := by
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod]
  rw [hr]
  exact ⟨mod_add_cancel ha (Nat.mod_lt _ hk), fun h ↦ h ▸ rfl⟩

private lemma mod_sub_add_cancel {k s j : ℕ} (hs : s < k) (hj : j < k) :
    (s + (j + k - s) % k) % k = j := by
  by_cases h : s ≤ j
  · have hsub : (j + k - s) % k = j - s := by
      rw [show j + k - s = k + (j - s) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, show s + (j - s) = j by omega, Nat.mod_eq_of_lt hj]
  · have hsub : (j + k - s) % k = j + k - s := Nat.mod_eq_of_lt (by omega)
    rw [hsub, show s + (j + k - s) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma mod_succ_prev {k a : ℕ} (hk : 0 < k) :
    ((a + 1) % k + k - 1) % k = a % k := by
  have h1 : (a + 1) % k = (a % k + 1) % k := by rw [Nat.mod_add_mod]
  rw [h1]
  have ha : a % k < k := Nat.mod_lt _ hk
  by_cases hlt : a % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, show a % k + 1 + k - 1 = a % k + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have heq : a % k + 1 = k := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private lemma isInducedEvenCycle_shift {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {k : ℕ} {x : Fin k → X} {y : Fin k → Y} (hC : IsInducedEvenCycle G k x y) (s : ℕ) :
    IsInducedEvenCycle G k (fun i ↦ x (cycAdd k (by have := hC.1; omega) s i.1))
      (fun j ↦ y (cycAdd k (by have := hC.1; omega) s j.1)) := by
  have hcyc_inj : Function.Injective (cycAdd k (by have := hC.1; omega) s ∘ Fin.val) :=
    fun i₁ i₂ h ↦ Fin.ext (mod_add_cancel i₁.2 i₂.2 (Fin.mk.inj h))
  refine ⟨hC.1, hC.2.1.comp hcyc_inj, hC.2.2.1.comp hcyc_inj, fun i j ↦ ?_⟩
  rw [hC.2.2.2]; dsimp [cycAdd]
  exact or_congr ⟨mod_add_cancel i.2 j.2, fun h ↦ h ▸ rfl⟩ (mod_add_one_cancel i.2 j.2)

/-- Every vertex `w : X` outside an induced even cycle $C_{2k}$ ($k \ge 4$) in an $S_{1,2,3}$-free
graph is empty, complete, or an exact twin of some `x i` on `y`. -/
theorem evenCycle_outside_X {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {k : ℕ} (hk4 : 4 ≤ k) {x : Fin k → X} {y : Fin k → Y} (hC : IsInducedEvenCycle G k x y)
    (w : X) :
    (∀ j, ¬G.Adj w (y j)) ∨ (∀ j, G.Adj w (y j)) ∨
      ∃ i : Fin k, ∀ j : Fin k, G.Adj w (y j) ↔ G.Adj (x i) (y j) := by
  classical
  by_cases hemp : ∀ j, ¬G.Adj w (y j)
  · exact Or.inl hemp
  · by_cases hcomp : ∀ j, G.Adj w (y j)
    · exact Or.inr (Or.inl hcomp)
    · right; right
      push Not at hemp hcomp
      obtain ⟨j1, hj1⟩ := hemp
      obtain ⟨j0, hj0⟩ := hcomp
      have hk : 0 < k := by omega
      -- Find a transition `s` where `w` hits `y s` and misses `y ((s + k - 1) % k)`
      have hex_trans : ∃ s : ℕ, ∃ hs : s < k, G.Adj w (y ⟨s, hs⟩) ∧
          ¬G.Adj w (y ⟨(s + k - 1) % k, Nat.mod_lt _ hk⟩) := by
        by_contra hnone; push Not at hnone
        have hall : ∀ d : ℕ, ¬G.Adj w (y ⟨(j0.1 + d) % k, Nat.mod_lt _ hk⟩) := by
          intro d; induction d with
          | zero => simpa [Nat.mod_eq_of_lt j0.2] using hj0
          | succ d ih =>
            by_contra hhit
            let s := (j0.1 + (d + 1)) % k
            have hprev : (s + k - 1) % k = (j0.1 + d) % k := by
              dsimp [s]; rw [← Nat.add_assoc]; exact mod_succ_prev hk
            have := hnone s (Nat.mod_lt _ hk) hhit
            rw [show (⟨(s + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
              ⟨(j0.1 + d) % k, Nat.mod_lt _ hk⟩ from Fin.ext hprev] at this
            exact ih this
        have := hall ((j1.1 + k - j0.1) % k)
        have heq : (j0.1 + (j1.1 + k - j0.1) % k) % k = j1.1 := mod_sub_add_cancel j0.2 j1.2
        rw [show (⟨(j0.1 + (j1.1 + k - j0.1) % k) % k, Nat.mod_lt _ hk⟩ : Fin k) = j1 from
          Fin.ext heq] at this
        exact this hj1
      obtain ⟨s, hs, hhit0, hmiss_prev⟩ := hex_trans
      let xs : Fin k → X := fun i ↦ x (cycAdd k hk s i.1)
      let ys : Fin k → Y := fun j ↦ y (cycAdd k hk s j.1)
      have hCs : IsInducedEvenCycle G k xs ys := isInducedEvenCycle_shift hC s
      let f0 : Fin k := ⟨0, by omega⟩
      let f1 : Fin k := ⟨1, by omega⟩
      let f2 : Fin k := ⟨2, by omega⟩
      let fl : Fin k := ⟨k - 1, by omega⟩
      have hw0 : G.Adj w (ys f0) := by
        simpa [ys, cycAdd, f0, Nat.mod_eq_of_lt hs] using hhit0
      have hwl : ¬G.Adj w (ys fl) := by
        have : cycAdd k hk s fl.1 = ⟨(s + k - 1) % k, Nat.mod_lt _ hk⟩ :=
          Fin.ext (by dsimp [cycAdd, fl]; congr 1; omega)
        simpa [ys, this] using hmiss_prev
      have hadj (a b : Fin k) : G.Adj (xs a) (ys b) ↔ a.1 = b.1 ∨ a.1 = (b.1 + 1) % k :=
        hCs.2.2.2 a b
      have hm1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : 2 % k = 2 := Nat.mod_eq_of_lt (by omega)
      have hm3 : 3 % k = 3 := Nat.mod_eq_of_lt (by omega)
      have hml : (k - 1 + 1) % k = 0 := by rw [show k - 1 + 1 = k by omega, Nat.mod_self]
      -- `w` must hit `ys f1`
      have hw1 : G.Adj w (ys f1) := by
        by_contra hnw1
        exact hfree (hasS123_right (y0 := ys f0) (y1 := ys fl) (y2 := ys f1)
          (x0 := w) (x1 := xs f0) (x2 := xs f1) (x3 := xs f2)
          hw0 ((hadj f0 f0).mpr (Or.inl rfl))
            ((hadj f1 f0).mpr (by dsimp [f0, f1]; right; omega))
            (mt (hadj f2 f0).mp (by dsimp [f0, f2]; rw [hm1]; omega))
          hwl ((hadj f0 fl).mpr (by dsimp [f0, fl]; right; exact hml.symm))
            (mt (hadj f1 fl).mp (by dsimp [f1, fl]; rw [hml]; omega))
            (mt (hadj f2 fl).mp (by dsimp [f2, fl]; rw [hml]; omega))
          hnw1 (mt (hadj f0 f1).mp (by dsimp [f0, f1]; rw [hm2]; omega))
            ((hadj f1 f1).mpr (Or.inl rfl))
            ((hadj f2 f1).mpr (by dsimp [f1, f2]; right; exact hm2.symm)))
      -- `w` must miss `ys f2`
      have hnw2 : ¬G.Adj w (ys f2) := by
        intro hw2
        exact hfree (hasS123_right (y0 := ys f0) (y1 := ys fl) (y2 := ys f2)
          (x0 := xs f1) (x1 := xs f0) (x2 := w) (x3 := xs f2)
          ((hadj f1 f0).mpr (by dsimp [f0, f1]; right; exact hm1.symm))
            ((hadj f0 f0).mpr (Or.inl rfl))
            hw0 (mt (hadj f2 f0).mp (by dsimp [f0, f2]; rw [hm1]; omega))
          (mt (hadj f1 fl).mp (by dsimp [f1, fl]; rw [hml]; omega))
            ((hadj f0 fl).mpr (by dsimp [f0, fl]; right; exact hml.symm))
            hwl (mt (hadj f2 fl).mp (by dsimp [f2, fl]; rw [hml]; omega))
          (mt (hadj f1 f2).mp (by dsimp [f1, f2]; rw [hm3]; omega))
            (mt (hadj f0 f2).mp (by dsimp [f0, f2]; rw [hm3]; omega))
            hw2 ((hadj f2 f2).mpr (Or.inl rfl)))
      -- `w` misses every `ys j` with `3 ≤ j ≤ k - 2`
      have hnw_rest : ∀ j : Fin k, 2 ≤ j.1 → ¬G.Adj w (ys j) := by
        by_contra hex; push Not at hex
        let hitSet : Finset (Fin k) := Finset.univ.filter fun j ↦ 2 ≤ j.1 ∧ G.Adj w (ys j)
        have hne_hit : hitSet.Nonempty := by
          obtain ⟨j, hj2, hwj⟩ := hex
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hwj⟩⟩
        obtain ⟨jm, hjm_f, hjm_max⟩ := hitSet.exists_max_image (fun j : Fin k ↦ j.1) hne_hit
        obtain ⟨hjm2, hwjm⟩ := (Finset.mem_filter.mp hjm_f).2
        have hjm3 : 3 ≤ jm.1 := by
          by_contra hlt; have : jm = f2 := Fin.ext (by dsimp [f2]; omega)
          exact hnw2 (this ▸ hwjm)
        have hjm_lt : jm.1 + 1 < k := by
          by_contra hge; have : jm = fl := Fin.ext (by dsimp [fl]; omega)
          exact hwl (this ▸ hwjm)
        let jm1 : Fin k := ⟨jm.1 + 1, hjm_lt⟩
        have hnw_jm1 : ¬G.Adj w (ys jm1) := by
          intro hhit
          have hmem : jm1 ∈ hitSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [jm1]; omega, hhit⟩
          have := hjm_max jm1 hmem
          dsimp [jm1] at this; omega
        have hm_jm : (jm.1 + 1) % k = jm.1 + 1 := Nat.mod_eq_of_lt hjm_lt
        have hm_jm1 : (jm1.1 + 1) % k ≠ 2 := by
          dsimp [jm1]
          by_cases hlast : jm.1 + 2 < k
          · rw [Nat.mod_eq_of_lt hlast]; omega
          · rw [show jm.1 + 1 + 1 = k by omega, Nat.mod_self]; omega
        exact hfree (hasS123_left (x0 := w) (x1 := xs f2) (x2 := xs jm1)
          (y0 := ys f0) (y1 := ys f1) (y2 := ys jm) (y3 := ys jm1)
          hw0 hw1 hwjm hnw_jm1
          (mt (hadj f2 f0).mp (by dsimp [f0, f2]; rw [hm1]; omega))
            ((hadj f2 f1).mpr (by dsimp [f1, f2]; right; exact hm2.symm))
            (mt (hadj f2 jm).mp (by dsimp [f2]; rw [hm_jm]; omega))
            (mt (hadj f2 jm1).mp (by
              dsimp [f2]; rintro (h | h)
              · dsimp [jm1] at h; omega
              · exact hm_jm1 h.symm))
          (mt (hadj jm1 f0).mp (by dsimp [f0, jm1]; rw [hm1]; omega))
            (mt (hadj jm1 f1).mp (by dsimp [f1, jm1]; rw [hm2]; omega))
            ((hadj jm1 jm).mpr (by dsimp [jm1]; right; exact hm_jm.symm))
            ((hadj jm1 jm1).mpr (Or.inl rfl)))
      -- Therefore `w` is an exact twin of `xs f1 = x (cycAdd k hk s 1)`!
      refine ⟨cycAdd k hk s 1, fun j ↦ ?_⟩
      let j' : Fin k := ⟨(j.1 + k - s) % k, Nat.mod_lt _ hk⟩
      have hj_eq : cycAdd k hk s j'.1 = j := Fin.ext (mod_sub_add_cancel hs j.2)
      rw [← hj_eq]
      change G.Adj w (ys j') ↔ G.Adj (xs f1) (ys j')
      rw [hadj f1 j']
      by_cases h0' : j'.1 = 0
      · rw [show j' = f0 from Fin.ext h0']
        exact iff_of_true hw0 (by dsimp [f0, f1]; right; exact hm1.symm)
      · by_cases h1' : j'.1 = 1
        · rw [show j' = f1 from Fin.ext h1']
          exact iff_of_true hw1 (Or.inl rfl)
        · refine iff_of_false (hnw_rest j' (by omega)) (by
            dsimp [f1]; intro h; rcases h with h | h
            · omega
            · by_cases hlt : j'.1 + 1 < k
              · rw [Nat.mod_eq_of_lt hlt] at h; omega
              · rw [show j'.1 + 1 = k by have := j'.2; omega, Nat.mod_self] at h; omega)

/-- Every vertex `w : Y` outside an induced even cycle $C_{2k}$ ($k \ge 4$) in an $S_{1,2,3}$-free
graph is empty, complete, or an exact twin of some `y j` on `x`. -/
theorem evenCycle_outside_Y {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {k : ℕ} (hk4 : 4 ≤ k) {x : Fin k → X} {y : Fin k → Y} (hC : IsInducedEvenCycle G k x y)
    (w : Y) :
    (∀ i, ¬G.Adj (x i) w) ∨ (∀ i, G.Adj (x i) w) ∨
      ∃ j : Fin k, ∀ i : Fin k, G.Adj (x i) w ↔ G.Adj (x i) (y j) := by
  let xr : Fin k → Y := fun i ↦ y ⟨k - 1 - i.1, by omega⟩
  let yr : Fin k → X := fun j ↦ x ⟨k - 1 - j.1, by omega⟩
  have hrev_inj : Function.Injective (fun i : Fin k ↦ (⟨k - 1 - i.1, by omega⟩ : Fin k)) :=
    fun i₁ i₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  have hCr : IsInducedEvenCycle G.swap k xr yr := by
    refine ⟨hC.1, hC.2.2.1.comp hrev_inj, hC.2.1.comp hrev_inj, fun i j ↦ ?_⟩
    change G.Adj (x ⟨k - 1 - j.1, by omega⟩) (y ⟨k - 1 - i.1, by omega⟩) ↔ _
    rw [hC.2.2.2]; dsimp
    have hi := i.2; have hj := j.2
    have h1 : (k - 1 - i.1 + 1) % k = if i.1 = 0 then 0 else k - i.1 := by
      split_ifs with h
      · rw [h, show k - 1 - 0 + 1 = k by omega, Nat.mod_self]
      · rw [show k - 1 - i.1 + 1 = k - i.1 by omega, Nat.mod_eq_of_lt (by omega)]
    have h2 : (j.1 + 1) % k = if j.1 + 1 = k then 0 else j.1 + 1 := by
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; split_ifs <;> omega
  rcases evenCycle_outside_X (not_hasS123_swap hfree) hk4 hCr w with hemp | hcomp | ⟨i0, hi0⟩
  · exact Or.inl fun i ↦ hemp ⟨k - 1 - i.1, by omega⟩ |> fun h ↦ by
      simpa [yr, show k - 1 - (k - 1 - i.1) = i.1 by omega] using h
  · exact Or.inr (Or.inl fun i ↦ hcomp ⟨k - 1 - i.1, by omega⟩ |> fun h ↦ by
      simpa [yr, show k - 1 - (k - 1 - i.1) = i.1 by omega] using h)
  · refine Or.inr (Or.inr ⟨⟨k - 1 - i0.1, by omega⟩, fun i ↦ ?_⟩)
    simpa [xr, yr, show k - 1 - (k - 1 - i.1) = i.1 by omega] using hi0 ⟨k - 1 - i.1, by omega⟩

/-- Every finite bipartite-prime $S_{1,2,3}$-free colored bipartite graph containing an induced
even cycle $C_{2k}$ ($k \ge 4$) is isomorphic to $C_{2k}$ (`x` and `y` are bijective). -/
theorem bijective_of_isBipPrime_isInducedEvenCycle {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) (hprime : G.IsBipPrime)
    {k : ℕ} (hk4 : 4 ≤ k) {x : Fin k → X} {y : Fin k → Y} (hC : IsInducedEvenCycle G k x y) :
    Function.Bijective x ∧ Function.Bijective y := by
  have hk : 0 < k := by omega
  -- Helper: 7-vertex sub-path starting at `s`
  have hP7_at : ∀ s : ℕ, IsInducedP7 G (fun a : Fin 4 ↦ x (cycAdd k hk s a.1))
      (fun b : Fin 3 ↦ y (cycAdd k hk s b.1)) := by
    intro s a b
    have hCs := isInducedEvenCycle_shift hC s
    have h1 := hCs.2.2.2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
    simpa [cycAdd, Nat.mod_eq_of_lt (show b.1 + 1 < k by omega)] using h1
  -- Every twin of `x i` on `y` is a global twin of `x i`, hence equals `x i`!
  have htwinX_eq : ∀ (i : Fin k) (x' : X),
      (∀ j : Fin k, G.Adj x' (y j) ↔ G.Adj (x i) (y j)) → x' = x i := by
    intro i x' hx'
    refine hprime.2.2.1.1 x' (x i) fun w ↦ ?_
    rcases evenCycle_outside_Y hfree hk4 hC w with hemp | hcomp | ⟨j, hj⟩
    · have hQ := hP7_at i.1
      have hi0 : cycAdd k hk i.1 0 = i := Fin.ext (by dsimp [cycAdd]; simp [Nat.mod_eq_of_lt i.2])
      simpa [hi0] using p7_ec_Y_twin_X hfree hQ 0
        (fun b ↦ by simpa [hi0] using hx' (cycAdd k hk i.1 b.1))
        (Or.inl fun a ↦ hemp _)
    · have hQ := hP7_at i.1
      have hi0 : cycAdd k hk i.1 0 = i := Fin.ext (by dsimp [cycAdd]; simp [Nat.mod_eq_of_lt i.2])
      simpa [hi0] using p7_ec_Y_twin_X hfree hQ 0
        (fun b ↦ by simpa [hi0] using hx' (cycAdd k hk i.1 b.1))
        (Or.inr fun a ↦ hcomp _)
    · -- `w` is a twin of `y j` on `x`
      let d := (j.1 + k - i.1) % k
      have hd_lt : d < k := Nat.mod_lt _ hk
      have hid_eq : (i.1 + d) % k = j.1 := mod_sub_add_cancel i.2 j.2
      by_cases hd2 : d ≤ 2
      · have hQ := hP7_at i.1
        have hi0 : cycAdd k hk i.1 0 = i := Fin.ext (by dsimp [cycAdd]; simp [Nat.mod_eq_of_lt i.2])
        have hjd : cycAdd k hk i.1 d = j := Fin.ext hid_eq
        have hres := p7_twin_adj_iff hfree hQ 0 ⟨d, by omega⟩ (x' := x') (y' := w)
          (fun b ↦ by simpa [hi0] using hx' (cycAdd k hk i.1 b.1))
          (fun a ↦ by simpa [hjd] using hj (cycAdd k hk i.1 a.1))
        dsimp at hres
        rw [hi0, hjd] at hres
        exact hres.trans (hj i).symm
      · by_cases hdhi : k - 3 ≤ d
        · let s := (i.1 + k - 3) % k
          have hQ := hP7_at s
          have hi3 : cycAdd k hk s 3 = i := Fin.ext (by
            dsimp [cycAdd, s]
            rw [Nat.mod_add_mod, show i.1 + k - 3 + 3 = i.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
          have hjd : cycAdd k hk s (d + 3 - k) = j := Fin.ext (by
            dsimp [cycAdd, s]
            rw [Nat.mod_add_mod, show i.1 + k - 3 + (d + 3 - k) = i.1 + d by omega]
            exact hid_eq)
          have hres := p7_twin_adj_iff hfree hQ 3 ⟨d + 3 - k, by omega⟩ (x' := x') (y' := w)
            (fun b ↦ by simpa [hi3] using hx' (cycAdd k hk s b.1))
            (fun a ↦ by simpa [hjd] using hj (cycAdd k hk s a.1))
          dsimp at hres
          rw [hi3, hjd] at hres
          exact hres.trans (hj i).symm
        · by_cases hd3 : d = 3
          · -- Distance 7 on `C_{2k}` (`k ≥ 7`): `x_i - y_i - ... - x_{i+3} - y_{i+3}`
            have hk7 : 7 ≤ k := by omega
            have hCs := isInducedEvenCycle_shift hC i.1
            let xs : Fin k → X := fun a ↦ x (cycAdd k hk i.1 a.1)
            let ys : Fin k → Y := fun b ↦ y (cycAdd k hk i.1 b.1)
            have hi0 : xs ⟨0, by omega⟩ = x i :=
              congrArg x (Fin.ext (by dsimp [cycAdd]; simp [Nat.mod_eq_of_lt i.2]))
            have hj3 : ys ⟨3, by omega⟩ = y j :=
              congrArg y (Fin.ext (by dsimp [cycAdd]; rw [← hd3]; exact hid_eq))
            have hn_xi_w : ¬G.Adj (x i) w := by
              rw [hj i, ← hi0, ← hj3, hCs.2.2.2]; dsimp
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            refine iff_of_false ?_ hn_xi_w
            intro hx'w
            have ha (a b : Fin k) : G.Adj (xs a) (ys b) ↔ a.1 = b.1 ∨ a.1 = (b.1 + 1) % k :=
              hCs.2.2.2 a b
            have hx'a (b : Fin k) : G.Adj x' (ys b) ↔ 0 = b.1 ∨ 0 = (b.1 + 1) % k := by
              rw [hx' _, ← hi0]; exact ha ⟨0, by omega⟩ b
            have hwa (a : Fin k) : G.Adj (xs a) w ↔ a.1 = 3 ∨ a.1 = 4 := by
              rw [hj _, ← hj3, ha]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
            have hm1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : 2 % k = 2 := Nat.mod_eq_of_lt (by omega)
            exact hfree (hasS123_right (y0 := ys ⟨0, by omega⟩) (y1 := ys ⟨1, by omega⟩) (y2 := w)
              (x0 := xs ⟨0, by omega⟩) (x1 := xs ⟨1, by omega⟩) (x2 := x') (x3 := xs ⟨3, by omega⟩)
              ((ha _ _).mpr (Or.inl rfl)) ((ha _ _).mpr (by dsimp; right; exact hm1.symm))
                ((hx'a _).mpr (Or.inl rfl)) (mt (ha _ _).mp (by dsimp; rw [hm1]; omega))
              (mt (ha _ _).mp (by dsimp; rw [hm2]; omega)) ((ha _ _).mpr (Or.inl rfl))
                (mt (hx'a _).mp (by dsimp; rw [hm2]; omega))
                (mt (ha _ _).mp (by dsimp; rw [hm2]; omega))
              (mt (hwa _).mp (by dsimp; omega)) (mt (hwa _).mp (by dsimp; omega))
                hx'w ((hwa _).mpr (Or.inl rfl)))
          · -- `4 ≤ d ≤ k - 4`: `w` is empty to `{x_i, x_{i+1}, x_{i+2}, x_{i+3}}`!
            have hQ := hP7_at i.1
            have hi0 : cycAdd k hk i.1 0 = i :=
              Fin.ext (by dsimp [cycAdd]; simp [Nat.mod_eq_of_lt i.2])
            have hw_emp : ∀ a : Fin 4, ¬G.Adj (x (cycAdd k hk i.1 a.1)) w := by
              intro a; rw [hj, hC.2.2.2]
              dsimp [cycAdd]; intro h
              have ha4 : a.1 < k := by omega
              rcases h with h | h
              · have h1 : (i.1 + a.1) % k = (i.1 + d) % k := h.trans hid_eq.symm
                have := mod_add_cancel ha4 hd_lt h1; omega
              · have h1 : (i.1 + a.1) % k = ((i.1 + d) % k + 1) % k := by rw [hid_eq]; exact h
                have := (mod_add_one_cancel ha4 hd_lt).mp h1
                rw [Nat.mod_eq_of_lt (by omega)] at this; omega
            simpa [hi0] using p7_ec_Y_twin_X hfree hQ 0
              (fun b ↦ by simpa [hi0] using hx' (cycAdd k hk i.1 b.1))
              (Or.inl hw_emp)
  have htwinY_eq : ∀ (j : Fin k) (y' : Y),
      (∀ i : Fin k, G.Adj (x i) y' ↔ G.Adj (x i) (y j)) → y' = y j := by
    intro j y' hy'
    refine hprime.2.2.1.2 y' (y j) fun w ↦ ?_
    rcases evenCycle_outside_X hfree hk4 hC w with hemp | hcomp | ⟨i, hi⟩
    · have hQ := hP7_at j.1
      have hj0 : cycAdd k hk j.1 0 = j := Fin.ext (by dsimp [cycAdd]; simp [Nat.mod_eq_of_lt j.2])
      simpa [hj0] using p7_ec_X_twin_Y hfree hQ 0
        (fun a ↦ by simpa [hj0] using hy' (cycAdd k hk j.1 a.1))
        (Or.inl fun b ↦ hemp _)
    · have hQ := hP7_at j.1
      have hj0 : cycAdd k hk j.1 0 = j := Fin.ext (by dsimp [cycAdd]; simp [Nat.mod_eq_of_lt j.2])
      simpa [hj0] using p7_ec_X_twin_Y hfree hQ 0
        (fun a ↦ by simpa [hj0] using hy' (cycAdd k hk j.1 a.1))
        (Or.inr fun b ↦ hcomp _)
    · rw [htwinX_eq i w hi]; exact hy' i
  -- `(Set.range x, Set.range y)` is a bipartite module containing `2K_2` → equals `(univ, univ)`!
  have hmod : G.IsBipartiteModule (Set.range x) (Set.range y) := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rcases evenCycle_outside_X hfree hk4 hC w with hemp | hcomp | ⟨i, hi⟩
      · exact Or.inr (by rintro _ ⟨j, rfl⟩; exact hemp j)
      · exact Or.inl (by rintro _ ⟨j, rfl⟩; exact hcomp j)
      · exact (hw ⟨i, (htwinX_eq i w hi).symm⟩).elim
    · rcases evenCycle_outside_Y hfree hk4 hC w with hemp | hcomp | ⟨j, hj⟩
      · exact Or.inr (by rintro _ ⟨i, rfl⟩; exact hemp i)
      · exact Or.inl (by rintro _ ⟨i, rfl⟩; exact hcomp i)
      · exact (hw ⟨j, (htwinY_eq j w hj).symm⟩).elim
  have huniv := eq_univ_of_isBipartiteModule_has2K2 hfree hprime hmod
    (x0 := x ⟨0, by omega⟩) (x1 := x ⟨2, by omega⟩)
    (y0 := y ⟨0, by omega⟩) (y1 := y ⟨2, by omega⟩)
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    ((hC.2.2.2 _ _).mpr (Or.inl rfl))
    (mt (hC.2.2.2 _ _).mp (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    (mt (hC.2.2.2 _ _).mp (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    ((hC.2.2.2 _ _).mpr (Or.inl rfl))
  have hx_surj : Function.Surjective x := fun u ↦ Set.mem_range.mp (huniv.1 ▸ Set.mem_univ u)
  have hy_surj : Function.Surjective y := fun v ↦ Set.mem_range.mp (huniv.2 ▸ Set.mem_univ v)
  exact ⟨⟨hC.2.1, hx_surj⟩, ⟨hC.2.2.1, hy_surj⟩⟩

/-- Any bipartite-prime $S_{1,2,3}$-free graph containing an induced even cycle $C_{2k}$ ($k \ge 4$)
has pure bipartite twin-width at most `3`. -/
theorem hasBipTwwLe_three_of_isInducedEvenCycle {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) (hprime : G.IsBipPrime)
    {k : ℕ} (hk4 : 4 ≤ k) {x : Fin k → X} {y : Fin k → Y} (hC : IsInducedEvenCycle G k x y) :
    HasBipTwwLe G 3 :=
  have ⟨hx, hy⟩ := bijective_of_isBipPrime_isInducedEvenCycle hfree hprime hk4 hC
  hasBipTwwLe_evenCycle_three (Equiv.ofBijective x hx) (Equiv.ofBijective y hy) hC.2.2.2

/-! ### 4. Outside-Vertex Classification on Induced Paths $P_m$ ($m \ge 7$) -/

/-- Every vertex `w : X` outside an induced $P_7$ in an $S_{1,2,3}$-free colored bipartite graph
is empty to `y`, complete to `y`, or an exact twin on `y` of some `x i`. -/
theorem p7_outside_X {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y) (w : X) :
    (∀ j, ¬G.Adj w (y j)) ∨ (∀ j, G.Adj w (y j)) ∨
      ∃ i : Fin 4, ∀ j : Fin 3, G.Adj w (y j) ↔ G.Adj (x i) (y j) := by
  have ha (a : Fin 4) (b : Fin 3) : G.Adj (x a) (y b) ↔ a.1 = b.1 ∨ a.1 = b.1 + 1 := hP a b
  by_cases h0 : G.Adj w (y 0) <;> by_cases h1 : G.Adj w (y 1) <;> by_cases h2 : G.Adj w (y 2)
  · exact Or.inr (Or.inl fun j ↦ by fin_cases j <;> assumption)
  · exact Or.inr (Or.inr ⟨1, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2]⟩)
  · exfalso
    exact hfree (hasS123_right (y0 := y 0) (y1 := y 1) (y2 := y 2)
      (x0 := x 0) (x1 := x 1) (x2 := w) (x3 := x 3)
      ((ha 0 0).mpr (by decide)) ((ha 1 0).mpr (by decide)) h0 (mt (ha 3 0).mp (by decide))
      (mt (ha 0 1).mp (by decide)) ((ha 1 1).mpr (by decide)) h1 (mt (ha 3 1).mp (by decide))
      (mt (ha 0 2).mp (by decide)) (mt (ha 1 2).mp (by decide)) h2 ((ha 3 2).mpr (by decide)))
  · exact Or.inr (Or.inr ⟨0, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2]⟩)
  · exact Or.inr (Or.inr ⟨2, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2]⟩)
  · exfalso
    exact hfree (hasS123_right (y0 := y 1) (y1 := y 0) (y2 := y 2)
      (x0 := w) (x1 := x 1) (x2 := x 2) (x3 := x 3)
      h1 ((ha 1 1).mpr (by decide)) ((ha 2 1).mpr (by decide)) (mt (ha 3 1).mp (by decide))
      h0 ((ha 1 0).mpr (by decide)) (mt (ha 2 0).mp (by decide)) (mt (ha 3 0).mp (by decide))
      h2 (mt (ha 1 2).mp (by decide)) ((ha 2 2).mpr (by decide)) ((ha 3 2).mpr (by decide)))
  · exact Or.inr (Or.inr ⟨3, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2]⟩)
  · exact Or.inl fun j ↦ by fin_cases j <;> assumption

/-- Every vertex `w : Y` outside an induced $P_7$ in an $S_{1,2,3}$-free graph without an induced
$C_8$ in `G` or an induced $P_8$ in `G`, `G.swap`, or `G.bipCompl.swap` is empty to `x`, complete
to `x`, or an exact twin on `x` of some `y j`. -/
theorem p7_outside_Y {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    (hnoC8 : ¬∃ (x : Fin 4 → X) (y : Fin 4 → Y), IsInducedEvenCycle G 4 x y)
    (hnoP8 : ¬∃ (x : Fin 4 → X) (y : Fin 4 → Y), IsInducedBipPath G 4 4 x y)
    (hnoP8s : ¬∃ (x : Fin 4 → Y) (y : Fin 4 → X), IsInducedBipPath G.swap 4 4 x y)
    (hnoP8c : ¬∃ (x : Fin 4 → Y) (y : Fin 4 → X), IsInducedBipPath G.bipCompl.swap 4 4 x y)
    {x : Fin 4 → X} {y : Fin 3 → Y} (hP : IsInducedP7 G x y) (w : Y) :
    (∀ i, ¬G.Adj (x i) w) ∨ (∀ i, G.Adj (x i) w) ∨
      ∃ j : Fin 3, ∀ i : Fin 4, G.Adj (x i) w ↔ G.Adj (x i) (y j) := by
  have ha (a : Fin 4) (b : Fin 3) : G.Adj (x a) (y b) ↔ a.1 = b.1 ∨ a.1 = b.1 + 1 := hP a b
  by_cases h0 : G.Adj (x 0) w <;> by_cases h1 : G.Adj (x 1) w <;>
    by_cases h2 : G.Adj (x 2) w <;> by_cases h3 : G.Adj (x 3) w
  · exact Or.inr (Or.inl fun i ↦ by fin_cases i <;> assumption)
  · exfalso -- `[0, 1, 2]`
    exact hfree (hasS123_left (x0 := x 2) (x1 := x 3) (x2 := x 0)
      (y0 := y 1) (y1 := y 2) (y2 := w) (y3 := y 0)
      ((ha 2 1).mpr (by decide)) ((ha 2 2).mpr (by decide)) h2 (mt (ha 2 0).mp (by decide))
      (mt (ha 3 1).mp (by decide)) ((ha 3 2).mpr (by decide)) h3 (mt (ha 3 0).mp (by decide))
      (mt (ha 0 1).mp (by decide)) (mt (ha 0 2).mp (by decide)) h0 ((ha 0 0).mpr (by decide)))
  · exfalso -- `[0, 1, 3]` → `P_8` in `G.bipCompl.swap`
    refine hnoP8c ⟨![w, y 0, y 1, y 2], ![x 2, x 3, x 0, x 1],
      IsInducedBipPath.of_four_le (Or.inl rfl) (by omega) fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ha, h0, h1, h2, h3]
  · exact Or.inr (Or.inr ⟨0, fun i ↦ by fin_cases i <;> simp [ha, h0, h1, h2, h3]⟩)
  · exfalso -- `[0, 2, 3]` → `P_8` in `G.bipCompl.swap`
    refine hnoP8c ⟨![w, y 2, y 1, y 0], ![x 1, x 0, x 3, x 2],
      IsInducedBipPath.of_four_le (Or.inl rfl) (by omega) fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ha, h0, h1, h2, h3]
  · exfalso -- `[0, 2]`
    exact hfree (hasS123_left (x0 := x 2) (x1 := x 3) (x2 := x 0)
      (y0 := y 1) (y1 := y 2) (y2 := w) (y3 := y 0)
      ((ha 2 1).mpr (by decide)) ((ha 2 2).mpr (by decide)) h2 (mt (ha 2 0).mp (by decide))
      (mt (ha 3 1).mp (by decide)) ((ha 3 2).mpr (by decide)) h3 (mt (ha 3 0).mp (by decide))
      (mt (ha 0 1).mp (by decide)) (mt (ha 0 2).mp (by decide)) h0 ((ha 0 0).mpr (by decide)))
  · exfalso -- `[0, 3]` → `C_8`!
    refine hnoC8 ⟨x, ![y 0, y 1, y 2, w],
      IsInducedEvenCycle.of_three_le (by omega) fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ha, h0, h1, h2, h3]
  · exfalso -- `[0]` → `P_8` in `G.swap`: `w - x 0 - y 0 - x 1 - y 1 - x 2 - y 2 - x 3`
    refine hnoP8s ⟨![w, y 0, y 1, y 2], x,
      IsInducedBipPath.of_four_le (Or.inl rfl) (by omega) fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ha, h0, h1, h2, h3]
  · exfalso -- `[1, 2, 3]`
    exact hfree (hasS123_left (x0 := x 1) (x1 := x 0) (x2 := x 3)
      (y0 := y 1) (y1 := y 0) (y2 := w) (y3 := y 2)
      ((ha 1 1).mpr (by decide)) ((ha 1 0).mpr (by decide)) h1 (mt (ha 1 2).mp (by decide))
      (mt (ha 0 1).mp (by decide)) ((ha 0 0).mpr (by decide)) h0 (mt (ha 0 2).mp (by decide))
      (mt (ha 3 1).mp (by decide)) (mt (ha 3 0).mp (by decide)) h3 ((ha 3 2).mpr (by decide)))
  · exact Or.inr (Or.inr ⟨1, fun i ↦ by fin_cases i <;> simp [ha, h0, h1, h2, h3]⟩)
  · exfalso -- `[1, 3]`
    exact hfree (hasS123_left (x0 := x 1) (x1 := x 0) (x2 := x 2)
      (y0 := w) (y1 := y 0) (y2 := y 1) (y3 := y 2)
      h1 ((ha 1 0).mpr (by decide)) ((ha 1 1).mpr (by decide)) (mt (ha 1 2).mp (by decide))
      h0 ((ha 0 0).mpr (by decide)) (mt (ha 0 1).mp (by decide)) (mt (ha 0 2).mp (by decide))
      h2 (mt (ha 2 0).mp (by decide)) ((ha 2 1).mpr (by decide)) ((ha 2 2).mpr (by decide)))
  · exfalso -- `[1]`
    exact hfree (hasS123_left (x0 := x 1) (x1 := x 0) (x2 := x 2)
      (y0 := w) (y1 := y 0) (y2 := y 1) (y3 := y 2)
      h1 ((ha 1 0).mpr (by decide)) ((ha 1 1).mpr (by decide)) (mt (ha 1 2).mp (by decide))
      h0 ((ha 0 0).mpr (by decide)) (mt (ha 0 1).mp (by decide)) (mt (ha 0 2).mp (by decide))
      h2 (mt (ha 2 0).mp (by decide)) ((ha 2 1).mpr (by decide)) ((ha 2 2).mpr (by decide)))
  · exact Or.inr (Or.inr ⟨2, fun i ↦ by fin_cases i <;> simp [ha, h0, h1, h2, h3]⟩)
  · exfalso -- `[2]`
    exact hfree (hasS123_left (x0 := x 2) (x1 := x 3) (x2 := x 1)
      (y0 := w) (y1 := y 2) (y2 := y 1) (y3 := y 0)
      h2 ((ha 2 2).mpr (by decide)) ((ha 2 1).mpr (by decide)) (mt (ha 2 0).mp (by decide))
      h3 ((ha 3 2).mpr (by decide)) (mt (ha 3 1).mp (by decide)) (mt (ha 3 0).mp (by decide))
      h1 (mt (ha 1 2).mp (by decide)) ((ha 1 1).mpr (by decide)) ((ha 1 0).mpr (by decide)))
  · exfalso -- `[3]` → `P_8` in `G`: `x 0 - y 0 - x 1 - y 1 - x 2 - y 2 - x 3 - w`
    refine hnoP8 ⟨x, ![y 0, y 1, y 2, w],
      IsInducedBipPath.of_four_le (Or.inl rfl) (by omega) fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ha, h0, h1, h2, h3]
  · exact Or.inl fun i ↦ by fin_cases i <;> assumption

/-- Base case `m = 8` (`a = 4, b = 4`) outside-vertex classification on `X`. -/
private lemma p8_outside_X {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G)
    {x : Fin 4 → X} {y : Fin 4 → Y} (hP : IsInducedBipPath G 4 4 x y) (w : X) :
    (∀ j, ¬G.Adj w (y j)) ∨ (∀ j, G.Adj w (y j)) ∨
      (∃ i : Fin 4, ∀ j : Fin 4, G.Adj w (y j) ↔ G.Adj (x i) (y j)) ∨
      (∀ j : Fin 4, G.Adj w (y j) ↔ j.1 = 3) := by
  have ha (a b : Fin 4) : G.Adj (x a) (y b) ↔ a.1 = b.1 ∨ a.1 = b.1 + 1 := hP.2.2.2 a b
  by_cases h0 : G.Adj w (y 0) <;> by_cases h1 : G.Adj w (y 1) <;>
    by_cases h2 : G.Adj w (y 2) <;> by_cases h3 : G.Adj w (y 3)
  · exact Or.inr (Or.inl fun j ↦ by fin_cases j <;> assumption)
  · exfalso -- `[0, 1, 2]`
    exact hfree (hasS123_left (x0 := w) (x1 := x 0) (x2 := x 3)
      (y0 := y 1) (y1 := y 0) (y2 := y 2) (y3 := y 3)
      h1 h0 h2 h3
      (mt (ha 0 1).mp (by decide)) ((ha 0 0).mpr (by decide)) (mt (ha 0 2).mp (by decide))
        (mt (ha 0 3).mp (by decide))
      (mt (ha 3 1).mp (by decide)) (mt (ha 3 0).mp (by decide)) ((ha 3 2).mpr (by decide))
        ((ha 3 3).mpr (by decide)))
  · exfalso -- `[0, 1, 3]`
    exact hfree (hasS123_left (x0 := w) (x1 := x 0) (x2 := x 2)
      (y0 := y 3) (y1 := y 0) (y2 := y 1) (y3 := y 2)
      h3 h0 h1 h2
      (mt (ha 0 3).mp (by decide)) ((ha 0 0).mpr (by decide)) (mt (ha 0 1).mp (by decide))
        (mt (ha 0 2).mp (by decide))
      (mt (ha 2 3).mp (by decide)) (mt (ha 2 0).mp (by decide)) ((ha 2 1).mpr (by decide))
        ((ha 2 2).mpr (by decide)))
  · exact Or.inr (Or.inr (Or.inl ⟨1, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2, h3]⟩))
  · exfalso -- `[0, 2, 3]`
    exact hfree (hasS123_left (x0 := w) (x1 := x 0) (x2 := x 2)
      (y0 := y 3) (y1 := y 0) (y2 := y 2) (y3 := y 1)
      h3 h0 h2 h1
      (mt (ha 0 3).mp (by decide)) ((ha 0 0).mpr (by decide)) (mt (ha 0 2).mp (by decide))
        (mt (ha 0 1).mp (by decide))
      (mt (ha 2 3).mp (by decide)) (mt (ha 2 0).mp (by decide)) ((ha 2 2).mpr (by decide))
        ((ha 2 1).mpr (by decide)))
  · exfalso -- `[0, 2]`
    exact hfree (hasS123_right (y0 := y 0) (y1 := y 1) (y2 := y 2)
      (x0 := x 0) (x1 := x 1) (x2 := w) (x3 := x 3)
      ((ha 0 0).mpr (by decide)) ((ha 1 0).mpr (by decide)) h0 (mt (ha 3 0).mp (by decide))
      (mt (ha 0 1).mp (by decide)) ((ha 1 1).mpr (by decide)) h1 (mt (ha 3 1).mp (by decide))
      (mt (ha 0 2).mp (by decide)) (mt (ha 1 2).mp (by decide)) h2 ((ha 3 2).mpr (by decide)))
  · exfalso -- `[0, 3]`
    exact hfree (hasS123_right (y0 := y 0) (y1 := y 1) (y2 := y 3)
      (x0 := x 0) (x1 := x 1) (x2 := w) (x3 := x 3)
      ((ha 0 0).mpr (by decide)) ((ha 1 0).mpr (by decide)) h0 (mt (ha 3 0).mp (by decide))
      (mt (ha 0 1).mp (by decide)) ((ha 1 1).mpr (by decide)) h1 (mt (ha 3 1).mp (by decide))
      (mt (ha 0 3).mp (by decide)) (mt (ha 1 3).mp (by decide)) h3 ((ha 3 3).mpr (by decide)))
  · exact Or.inr (Or.inr (Or.inl ⟨0, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2, h3]⟩))
  · exfalso -- `[1, 2, 3]`
    exact hfree (hasS123_right (y0 := y 1) (y1 := y 0) (y2 := y 3)
      (x0 := x 2) (x1 := x 1) (x2 := w) (x3 := x 3)
      ((ha 2 1).mpr (by decide)) ((ha 1 1).mpr (by decide)) h1 (mt (ha 3 1).mp (by decide))
      (mt (ha 2 0).mp (by decide)) ((ha 1 0).mpr (by decide)) h0 (mt (ha 3 0).mp (by decide))
      (mt (ha 2 3).mp (by decide)) (mt (ha 1 3).mp (by decide)) h3 ((ha 3 3).mpr (by decide)))
  · exact Or.inr (Or.inr (Or.inl ⟨2, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2, h3]⟩))
  · exfalso -- `[1, 3]`
    exact hfree (hasS123_right (y0 := y 1) (y1 := y 0) (y2 := y 2)
      (x0 := w) (x1 := x 1) (x2 := x 2) (x3 := x 3)
      h1 ((ha 1 1).mpr (by decide)) ((ha 2 1).mpr (by decide)) (mt (ha 3 1).mp (by decide))
      h0 ((ha 1 0).mpr (by decide)) (mt (ha 2 0).mp (by decide)) (mt (ha 3 0).mp (by decide))
      h2 (mt (ha 1 2).mp (by decide)) ((ha 2 2).mpr (by decide)) ((ha 3 2).mpr (by decide)))
  · exfalso -- `[1]`
    exact hfree (hasS123_right (y0 := y 1) (y1 := y 0) (y2 := y 2)
      (x0 := w) (x1 := x 1) (x2 := x 2) (x3 := x 3)
      h1 ((ha 1 1).mpr (by decide)) ((ha 2 1).mpr (by decide)) (mt (ha 3 1).mp (by decide))
      h0 ((ha 1 0).mpr (by decide)) (mt (ha 2 0).mp (by decide)) (mt (ha 3 0).mp (by decide))
      h2 (mt (ha 1 2).mp (by decide)) ((ha 2 2).mpr (by decide)) ((ha 3 2).mpr (by decide)))
  · exact Or.inr (Or.inr (Or.inl ⟨3, fun j ↦ by fin_cases j <;> simp [ha, h0, h1, h2, h3]⟩))
  · exfalso -- `[2]`
    exact hfree (hasS123_right (y0 := y 2) (y1 := y 3) (y2 := y 1)
      (x0 := w) (x1 := x 3) (x2 := x 2) (x3 := x 1)
      h2 ((ha 3 2).mpr (by decide)) ((ha 2 2).mpr (by decide)) (mt (ha 1 2).mp (by decide))
      h3 ((ha 3 3).mpr (by decide)) (mt (ha 2 3).mp (by decide)) (mt (ha 1 3).mp (by decide))
      h1 (mt (ha 3 1).mp (by decide)) ((ha 2 1).mpr (by decide)) ((ha 1 1).mpr (by decide)))
  · exact Or.inr (Or.inr (Or.inr fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]))
  · exact Or.inl fun j ↦ by fin_cases j <;> assumption

/-- Reversing an even-length path `IsInducedBipPath G b b x y` gives an induced path in `G.swap`. -/
private lemma isInducedBipPath_swap_rev {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {b : ℕ} {x : Fin b → X} {y : Fin b → Y} (hP : IsInducedBipPath G b b x y) :
    IsInducedBipPath G.swap b b (fun i : Fin b ↦ y ⟨b - 1 - i.1, by omega⟩)
      (fun j : Fin b ↦ x ⟨b - 1 - j.1, by omega⟩) := by
  have hrev_inj : Function.Injective (fun i : Fin b ↦ (⟨b - 1 - i.1, by omega⟩ : Fin b)) :=
    fun i₁ i₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  refine ⟨Or.inl rfl, hP.2.2.1.comp hrev_inj, hP.2.1.comp hrev_inj, fun i j ↦ ?_⟩
  change G.Adj (x ⟨b - 1 - j.1, by omega⟩) (y ⟨b - 1 - i.1, by omega⟩) ↔ _
  rw [hP.2.2.2]; dsimp; omega

/-- Same-universe inductive helper for `path_ge8_outside`, allowing `G.swap` calls on `ih`. -/
private theorem path_ge8_outside_sameUniv.{u} :
    ∀ (m : ℕ), 8 ≤ m →
      ∀ {X Y : Type u} {G : ColoredBipartiteGraph X Y},
        ¬HasInducedBipartiteSubgraph subdividedClawS123 G →
        ∀ {a b : ℕ} {x : Fin a → X} {y : Fin b → Y},
          a + b = m → IsInducedBipPath G a b x y →
          (∀ w : X,
            (∀ j, ¬G.Adj w (y j)) ∨ (∀ j, G.Adj w (y j)) ∨
              (∃ i : Fin a, ∀ j : Fin b, G.Adj w (y j) ↔ G.Adj (x i) (y j)) ∨
              (a = b ∧ ∀ j : Fin b, G.Adj w (y j) ↔ j.1 + 1 = b)) ∧
          (∀ w : Y,
            (∀ i, ¬G.Adj (x i) w) ∨ (∀ i, G.Adj (x i) w) ∨
              (∃ j : Fin b, ∀ i : Fin a, G.Adj (x i) w ↔ G.Adj (x i) (y j)) ∨
              (∀ i : Fin a, G.Adj (x i) w ↔ i.1 = 0) ∨
              (a = b + 1 ∧ ∀ i : Fin a, G.Adj (x i) w ↔ i.1 + 1 = a) ∨
              (a = b + 1 ∧ ∀ i : Fin a, G.Adj (x i) w ↔ i.1 = 0 ∨ i.1 + 1 = a)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm8 X Y G hfree a b x y hab hP
    by_cases hm_eq : m = 8
    · have ha4 : a = 4 := by rcases hP.1 with h | h <;> omega
      have hb4 : b = 4 := by omega
      subst ha4; subst hb4
      refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
      · rcases p8_outside_X hfree hP w with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, fun j ↦ (h j).trans (by omega)⟩))
      · rcases p8_outside_X (not_hasS123_swap hfree) (isInducedBipPath_swap_rev hP) w with
          h | h | ⟨i0, hi0⟩ | h
        · exact Or.inl fun i ↦ by
            simpa [show 4 - 1 - (4 - 1 - i.1) = i.1 by omega] using h ⟨4 - 1 - i.1, by omega⟩
        · exact Or.inr (Or.inl fun i ↦ by
            simpa [show 4 - 1 - (4 - 1 - i.1) = i.1 by omega] using h ⟨4 - 1 - i.1, by omega⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨⟨3 - i0.1, by omega⟩, fun i ↦ ?_⟩))
          simpa [show 4 - 1 - (4 - 1 - i.1) = i.1 by omega] using hi0 ⟨3 - i.1, by omega⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inl fun i ↦ ?_)))
          have := h ⟨3 - i.1, by omega⟩
          simpa [show 4 - 1 - (3 - i.1) = i.1 by omega] using this.trans (by dsimp; omega)
    · have hm9 : 9 ≤ m := by omega
      rcases hP.1 with hab_eq | hab_succ
      · -- Even `m = 2b`, `b ≥ 5`: prefix `(a, b - 1)` has length `m - 1 ≥ 8`!
        have hb5 : 5 ≤ b := by omega
        have hY_case : ∀ {X' Y' : Type u} {G' : ColoredBipartiteGraph X' Y'}
            (_hfr : ¬HasInducedBipartiteSubgraph subdividedClawS123 G')
            {x' : Fin b → X'} {y' : Fin b → Y'}
            (_hPb : IsInducedBipPath G' b b x' y') (w : Y'),
            (∀ i, ¬G'.Adj (x' i) w) ∨ (∀ i, G'.Adj (x' i) w) ∨
              (∃ j : Fin b, ∀ i : Fin b, G'.Adj (x' i) w ↔ G'.Adj (x' i) (y' j)) ∨
              (∀ i : Fin b, G'.Adj (x' i) w ↔ i.1 = 0) := by
          intro X' Y' G' hfr x' y' hPb w
          have hPre' : IsInducedBipPath G' b (b - 1) x' (fun j ↦ y' ⟨j.1, by omega⟩) :=
            ⟨Or.inr (by omega), hPb.2.1,
              hPb.2.2.1.comp (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
              fun i j ↦ hPb.2.2.2 i ⟨j.1, by omega⟩⟩
          have hI' := ih (m - 1) (by omega) (by omega) hfr (a := b) (b := b - 1) (by omega) hPre'
          rcases hI'.2 w with h | h | ⟨j, hj⟩ | h | ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl ⟨⟨j.1, by omega⟩, hj⟩))
          · exact Or.inr (Or.inr (Or.inr h))
          · -- `{x' (b - 1)}` IS the twin of `y' (b - 1)`!
            refine Or.inr (Or.inr (Or.inl ⟨⟨b - 1, by omega⟩, fun i ↦ ?_⟩))
            rw [h i, hPb.2.2.2]; dsimp; omega
          · -- `{x' 0, x' (b - 1)}` is killed by a 3-line `S_{1,2,3}`!
            exfalso
            have ha' (i j : Fin b) : G'.Adj (x' i) (y' j) ↔ i.1 = j.1 ∨ i.1 = j.1 + 1 :=
              hPb.2.2.2 i j
            let i0 : Fin b := ⟨0, by omega⟩
            let im1 : Fin b := ⟨b - 1, by omega⟩
            let im2 : Fin b := ⟨b - 2, by omega⟩
            let im3 : Fin b := ⟨b - 3, by omega⟩
            exact hfr (hasS123_left (x0 := x' im1) (x1 := x' i0) (x2 := x' im2)
              (y0 := y' im1) (y1 := w) (y2 := y' im2) (y3 := y' im3)
              ((ha' im1 im1).mpr (Or.inl rfl)) ((h im1).mpr (Or.inr (by dsimp [im1]; omega)))
                ((ha' im1 im2).mpr (by dsimp [im1, im2]; right; omega))
                (mt (ha' im1 im3).mp (by dsimp [im1, im3]; omega))
              (mt (ha' i0 im1).mp (by dsimp [i0, im1]; omega)) ((h i0).mpr (Or.inl rfl))
                (mt (ha' i0 im2).mp (by dsimp [i0, im2]; omega))
                (mt (ha' i0 im3).mp (by dsimp [i0, im3]; omega))
              (mt (ha' im2 im1).mp (by dsimp [im2, im1]; omega))
                (mt (h im2).mp (by dsimp [im2]; omega))
                ((ha' im2 im2).mpr (Or.inl rfl))
                ((ha' im2 im3).mpr (by dsimp [im2, im3]; right; omega)))
        subst hab_eq
        refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
        · rcases hY_case (not_hasS123_swap hfree) (isInducedBipPath_swap_rev hP) w with
            h | h | ⟨i0, hi0⟩ | h
          · exact Or.inl fun j ↦ by
              simpa [show a - 1 - (a - 1 - j.1) = j.1 by omega] using h ⟨a - 1 - j.1, by omega⟩
          · exact Or.inr (Or.inl fun j ↦ by
              simpa [show a - 1 - (a - 1 - j.1) = j.1 by omega] using h ⟨a - 1 - j.1, by omega⟩)
          · refine Or.inr (Or.inr (Or.inl ⟨⟨a - 1 - i0.1, by omega⟩, fun j ↦ ?_⟩))
            simpa [show a - 1 - (a - 1 - j.1) = j.1 by omega] using hi0 ⟨a - 1 - j.1, by omega⟩
          · refine Or.inr (Or.inr (Or.inr ⟨rfl, fun j ↦ ?_⟩))
            have := h ⟨a - 1 - j.1, by omega⟩
            simpa [show a - 1 - (a - 1 - j.1) = j.1 by omega] using this.trans (by dsimp; omega)
        · rcases hY_case hfree hP w with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · -- Odd `m = 2b + 1`, `b ≥ 4`: prefix and suffix `(b, b)` have length `m - 1 ≥ 8`!
        have hb4 : 4 ≤ b := by omega
        have hPre : IsInducedBipPath G b b (fun i ↦ x ⟨i.1, by omega⟩) y :=
          ⟨Or.inl rfl, hP.2.1.comp (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)), hP.2.2.1,
            fun i j ↦ hP.2.2.2 ⟨i.1, by omega⟩ j⟩
        have hSuf : IsInducedBipPath G b b (fun i ↦ x ⟨b - i.1, by omega⟩)
            (fun j ↦ y ⟨b - 1 - j.1, by omega⟩) := by
          refine ⟨Or.inl rfl,
            hP.2.1.comp (fun i₁ i₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
            hP.2.2.1.comp (fun j₁ j₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
            fun i j ↦ ?_⟩
          rw [hP.2.2.2]; dsimp; omega
        have hIH_pre := ih (m - 1) (by omega) (by omega) hfree (a := b) (b := b) (by omega) hPre
        have hIH_suf := ih (m - 1) (by omega) (by omega) hfree (a := b) (b := b) (by omega) hSuf
        refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
        · -- `w : X`: `hIH_pre.1 w` already sees ALL `b` vertices of `y`!
          rcases hIH_pre.1 w with h | h | ⟨i, hi⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl ⟨⟨i.1, by omega⟩, hi⟩))
          · refine Or.inr (Or.inr (Or.inl ⟨⟨b, by omega⟩, fun j ↦ ?_⟩))
            rw [h j, hP.2.2.2]; dsimp; omega
        · -- `w : Y`: combine `hIH_pre.2 w` (on `x_0..x_{b-1}`) and `hIH_suf.2 w` (on `x_b..x_1`)!
          rcases hIH_pre.2 w with hempL | hcompL | ⟨jL, hjL⟩ | hendL | ⟨hbad, _⟩ | ⟨hbad, _⟩
          · -- Empty on `x_0..x_{b-1}`
            by_cases hxb : G.Adj (x ⟨b, by omega⟩) w
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hab_succ, fun i ↦ ?_⟩))))
              by_cases hi : i.1 < b
              · exact iff_of_false (hempL ⟨i.1, hi⟩) (by omega)
              · rw [show i = ⟨b, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)]
                exact iff_of_true hxb (by dsimp; omega)
            · refine Or.inl fun i ↦ ?_
              by_cases hi : i.1 < b
              · exact hempL ⟨i.1, hi⟩
              · rw [show i = ⟨b, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)]; exact hxb
          · -- Complete on `x_0..x_{b-1}` (`b - 1 ≥ 3` hits in overlap `x_1..x_{b-1}`) → complete!
            have hxb : G.Adj (x ⟨b, by omega⟩) w := by
              rcases hIH_suf.2 w with hempR | hcompR | ⟨jR, hjR⟩ | hendR | ⟨hbad, _⟩ | ⟨hbad, _⟩
              · exact (hempR ⟨1, by omega⟩ (hcompL ⟨b - 1, by omega⟩)).elim
              · exact hcompR ⟨0, by omega⟩
              · exfalso
                have h1 := (hjR ⟨1, by omega⟩).mp (hcompL ⟨b - 1, by omega⟩)
                have h2 := (hjR ⟨2, by omega⟩).mp (hcompL ⟨b - 2, by omega⟩)
                have h3 := (hjR ⟨3, by omega⟩).mp (hcompL ⟨b - 3, by omega⟩)
                rw [hP.2.2.2] at h1 h2 h3; dsimp at h1 h2 h3; omega
              · exfalso
                have := (hendR ⟨1, by omega⟩).mp (hcompL ⟨b - 1, by omega⟩); dsimp at this; omega
              · omega
              · omega
            refine Or.inr (Or.inl fun i ↦ ?_)
            by_cases hi : i.1 < b
            · exact hcompL ⟨i.1, hi⟩
            · rw [show i = ⟨b, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)]; exact hxb
          · -- Twin of `y jL` on `x_0..x_{b-1}`: check `jL = b - 1` vs `jL < b - 1`
            by_cases hjL_last : jL.1 + 1 = b
            · -- On `x_0..x_{b-1}`, `w` hits ONLY `x_{b-1}`!
              by_cases hxb : G.Adj (x ⟨b, by omega⟩) w
              · refine Or.inr (Or.inr (Or.inl ⟨jL, fun i ↦ ?_⟩))
                by_cases hi : i.1 < b
                · exact hjL ⟨i.1, hi⟩
                · rw [show i = ⟨b, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)]
                  exact iff_of_true hxb ((hP.2.2.2 _ _).mpr (by dsimp; omega))
              · exfalso -- On `x_b..x_1`, `w` hits ONLY `x_{b-1}` (index 1 in `hSuf`)!
                have h1 : G.Adj (x ⟨b - 1, by omega⟩) w :=
                  (hjL ⟨b - 1, by omega⟩).mpr ((hPre.2.2.2 _ _).mpr (by dsimp; omega))
                have h2 : ¬G.Adj (x ⟨b - 2, by omega⟩) w := fun h ↦ by
                  have := (hPre.2.2.2 _ _).mp ((hjL ⟨b - 2, by omega⟩).mp h); dsimp at this; omega
                rcases hIH_suf.2 w with hempR | hcompR | ⟨jR, hjR⟩ | hendR | ⟨hbad, _⟩ | ⟨hbad, _⟩
                · exact hempR ⟨1, by omega⟩ h1
                · exact hxb (hcompR ⟨0, by omega⟩)
                · have hr0 : ¬G.Adj (x ⟨b - 0, by omega⟩) (y ⟨b - 1 - jR.1, by omega⟩) :=
                    mt (hjR ⟨0, by omega⟩).mpr hxb
                  have hr1 : G.Adj (x ⟨b - 1, by omega⟩) (y ⟨b - 1 - jR.1, by omega⟩) :=
                    (hjR ⟨1, by omega⟩).mp h1
                  have hr2 : ¬G.Adj (x ⟨b - 2, by omega⟩) (y ⟨b - 1 - jR.1, by omega⟩) :=
                    mt (hjR ⟨2, by omega⟩).mpr h2
                  rw [hP.2.2.2] at hr0 hr1 hr2; dsimp at hr0 hr1 hr2; omega
                · have := (hendR ⟨1, by omega⟩).mp h1; dsimp at this; omega
                · omega
                · omega
            · -- `jL < b - 1`: `w` misses `x_b`, so `w` is a twin of `y jL` on ALL of `x`!
              have hnxb : ¬G.Adj (x ⟨b, by omega⟩) w := by
                intro hxb
                have hhit_j : G.Adj (x ⟨jL.1 + 1, by omega⟩) w :=
                  (hjL ⟨jL.1 + 1, by omega⟩).mpr ((hPre.2.2.2 _ _).mpr (Or.inr rfl))
                have hmiss_prev : ∀ t : Fin b, t.1 ≠ jL.1 → t.1 ≠ jL.1 + 1 →
                    ¬G.Adj (x ⟨t.1, by omega⟩) w :=
                  fun t ht1 ht2 h ↦ by
                    have := (hPre.2.2.2 _ _).mp ((hjL t).mp h); omega
                rcases hIH_suf.2 w with hempR | hcompR | ⟨jR, hjR⟩ | hendR | ⟨hbad, _⟩ | ⟨hbad, _⟩
                · exact hempR ⟨0, by omega⟩ hxb
                · by_cases hj1 : jL.1 = 1
                  · have hm3 : ¬G.Adj (x ⟨3, by omega⟩) w :=
                      hmiss_prev ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                    have hc3 := hcompR ⟨b - 3, by omega⟩
                    exact hm3 (by simpa [show b - (b - 3) = 3 by omega] using hc3)
                  · by_cases hj0 : jL.1 = 0
                    · have hm2 : ¬G.Adj (x ⟨2, by omega⟩) w :=
                        hmiss_prev ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                      have hc2 := hcompR ⟨b - 2, by omega⟩
                      exact hm2 (by simpa [show b - (b - 2) = 2 by omega] using hc2)
                    · have hm1 : ¬G.Adj (x ⟨1, by omega⟩) w :=
                        hmiss_prev ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                      have hc1 := hcompR ⟨b - 1, by omega⟩
                      exact hm1 (by simpa [show b - (b - 1) = 1 by omega] using hc1)
                · have hr0 : G.Adj (x ⟨b - 0, by omega⟩) (y ⟨b - 1 - jR.1, by omega⟩) :=
                    (hjR ⟨0, by omega⟩).mp hxb
                  rw [hP.2.2.2] at hr0; dsimp at hr0
                  have hjR0 : jR.1 = 0 := by omega
                  have hr1 : G.Adj (x ⟨b - 1, by omega⟩) w :=
                    (hjR ⟨1, by omega⟩).mpr ((hP.2.2.2 _ _).mpr (by dsimp; omega))
                  have hne_end : jL.1 + 1 = b - 1 := by
                    have := (hPre.2.2.2 _ _).mp ((hjL ⟨b - 1, by omega⟩).mp hr1)
                    dsimp at this; omega
                  have hr2 : G.Adj (x ⟨b - 2, by omega⟩) w :=
                    (hjL ⟨b - 2, by omega⟩).mpr ((hPre.2.2.2 _ _).mpr (by dsimp; omega))
                  have hbad2 := (hP.2.2.2 _ _).mp ((hjR ⟨2, by omega⟩).mp hr2)
                  dsimp at hbad2; omega
                · have := (hendR ⟨b - (jL.1 + 1), by omega⟩).mp
                    (by simpa [show b - (b - (jL.1 + 1)) = jL.1 + 1 by omega] using hhit_j)
                  dsimp at this; omega
                · omega
                · omega
              refine Or.inr (Or.inr (Or.inl ⟨jL, fun i ↦ ?_⟩))
              by_cases hi : i.1 < b
              · exact hjL ⟨i.1, hi⟩
              · rw [show i = ⟨b, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)]
                exact iff_of_false hnxb (mt (hP.2.2.2 _ _).mp (by dsimp; omega))
          · -- `{x_0}` on `x_0..x_{b-1}`
            by_cases hxb : G.Adj (x ⟨b, by omega⟩) w
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hab_succ, fun i ↦ ?_⟩))))
              by_cases hi : i.1 < b
              · exact (hendL ⟨i.1, hi⟩).trans (by dsimp; omega)
              · rw [show i = ⟨b, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)]
                exact iff_of_true hxb (Or.inr (by dsimp; omega))
            · refine Or.inr (Or.inr (Or.inr (Or.inl fun i ↦ ?_)))
              by_cases hi : i.1 < b
              · exact hendL ⟨i.1, hi⟩
              · rw [show i = ⟨b, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)]
                exact iff_of_false hxb (by dsimp; omega)
          · omega
          · omega

/-- Inductive outside-vertex classification for ALL induced bipartite paths of length `m ≥ 8` in an
$S_{1,2,3}$-free colored bipartite graph. -/
theorem path_ge8_outside.{u, v} :
    ∀ (m : ℕ), 8 ≤ m →
      ∀ {X : Type u} {Y : Type v} {G : ColoredBipartiteGraph X Y},
        ¬HasInducedBipartiteSubgraph subdividedClawS123 G →
        ∀ {a b : ℕ} {x : Fin a → X} {y : Fin b → Y},
          a + b = m → IsInducedBipPath G a b x y →
          (∀ w : X,
            (∀ j, ¬G.Adj w (y j)) ∨ (∀ j, G.Adj w (y j)) ∨
              (∃ i : Fin a, ∀ j : Fin b, G.Adj w (y j) ↔ G.Adj (x i) (y j)) ∨
              (a = b ∧ ∀ j : Fin b, G.Adj w (y j) ↔ j.1 + 1 = b)) ∧
          (∀ w : Y,
            (∀ i, ¬G.Adj (x i) w) ∨ (∀ i, G.Adj (x i) w) ∨
              (∃ j : Fin b, ∀ i : Fin a, G.Adj (x i) w ↔ G.Adj (x i) (y j)) ∨
              (∀ i : Fin a, G.Adj (x i) w ↔ i.1 = 0) ∨
              (a = b + 1 ∧ ∀ i : Fin a, G.Adj (x i) w ↔ i.1 + 1 = a) ∨
              (a = b + 1 ∧ ∀ i : Fin a, G.Adj (x i) w ↔ i.1 = 0 ∨ i.1 + 1 = a)) := by
  intro m hm8 X Y G hfree a b x y hab hP
  let G' : ColoredBipartiteGraph (ULift.{v} X) (ULift.{u} Y) :=
    ⟨{p | G.Adj p.1.down p.2.down}⟩
  have hfree' : ¬HasInducedBipartiteSubgraph subdividedClawS123 G' := by
    rintro (⟨fL, fR, hf⟩ | ⟨fL, fR, hf⟩)
    · exact hfree (Or.inl ⟨⟨fun i ↦ (fL i).down, fun _ _ h ↦ fL.injective (ULift.ext h)⟩,
        ⟨fun j ↦ (fR j).down, fun _ _ h ↦ fR.injective (ULift.ext h)⟩, hf⟩)
    · exact hfree (Or.inr ⟨⟨fun i ↦ (fL i).down, fun _ _ h ↦ fL.injective (ULift.ext h)⟩,
        ⟨fun j ↦ (fR j).down, fun _ _ h ↦ fR.injective (ULift.ext h)⟩, hf⟩)
  have hP' : IsInducedBipPath G' a b (fun i ↦ ULift.up (x i)) (fun j ↦ ULift.up (y j)) :=
    ⟨hP.1, ULift.up_injective.comp hP.2.1, ULift.up_injective.comp hP.2.2.1, hP.2.2.2⟩
  have hres := path_ge8_outside_sameUniv.{max u v} m hm8 hfree' hab hP'
  exact ⟨fun w ↦ hres.1 (ULift.up w), fun w ↦ hres.2 (ULift.up w)⟩


end PaperLib.SimpleGraph
