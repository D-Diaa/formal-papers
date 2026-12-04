module

public import PaperLib.Combinatorics.GraphMinor.HalinSFunction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Antiprism-Bipyramid Graphs, Structural `5`-Connectivity, and Apex-Join Rigidity

This module constructs the parametric family of antiprism-bipyramid simple graphs together with
concrete `20`-vertex planar triangulations and chord-augmented summands, proving their structural
`5`-connectivity and equal-order apex-join non-minor obstructions under standard Lean axioms:

1. **Antiprism-bipyramid family and `20`-vertex summands (`SimpleGraph.antiprismBipyramid`,
   `SimpleGraph.antiprismJ1`, `SimpleGraph.antiprismH1`, `SimpleGraph.antiprismM1`,
   `SimpleGraph.antiprismJ2`, `SimpleGraph.antiprismH2`, `SimpleGraph.antiprismM2`,
   `SimpleGraph.hasCliqueMinor_five_antiprismM1`)**: computable adjacency relations on
   `Fin (m * r + 2)` for `r` concentric `m`-cycles capped by north and south poles, the edge-deleted
   subgraphs `H₁, H₂` and chord-augmented supergraphs `M₁, M₂` on `Fin 20`, and an explicit $K_5$
   minor model in `antiprismM1`.
2. **Structural `5`-connectivity (`SimpleGraph.antiprismBipyramid_unbreakable_four`,
   `SimpleGraph.isVertexConnected_five_antiprismBipyramid`,
   `SimpleGraph.antiprismM1_unbreakable_four`, `SimpleGraph.antiprismM2_unbreakable_four`)**:
   parametric proof that every `antiprismBipyramid m r` with `5 ≤ m` and `2 ≤ r` remains connected
   after deleting at most `4` vertices, deduced via intact meridians and antiprism ring transitions.
3. **Equal-order apex-join rigidity (`SimpleGraph.exists_injective_of_isMinor_join_completeGraph`,
   `SimpleGraph.not_isMinor_antiprismJ1_join_antiprismM2`,
   `SimpleGraph.not_isMinor_antiprismJ2_join_antiprismM1`)**: bijection reduction for apex-join
   minors `A ⋆ K_t ≼ B ⋆ K_t` on universal-vertex-free graphs of equal order and resulting degree
   distribution obstructions between `(J₁, M₂)` and `(J₂, M₁)`.

## Main declarations

* `SimpleGraph.antiprismBipyramid`, `SimpleGraph.antiprismJ1`, `SimpleGraph.antiprismH1`,
  `SimpleGraph.antiprismM1`, `SimpleGraph.antiprismJ2`, `SimpleGraph.antiprismH2`,
  `SimpleGraph.antiprismM2`, `SimpleGraph.hasCliqueMinor_five_antiprismM1`.
* `SimpleGraph.antiprismBipyramid_unbreakable_four`,
  `SimpleGraph.isVertexConnected_five_antiprismBipyramid`,
  `SimpleGraph.antiprismM1_unbreakable_four`, `SimpleGraph.antiprismM2_unbreakable_four`.
* `SimpleGraph.exists_injective_of_isMinor_join_completeGraph`,
  `SimpleGraph.not_isMinor_antiprismJ1_join_antiprismM2`,
  `SimpleGraph.not_isMinor_antiprismJ2_join_antiprismM1`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Parametric antiprism-bipyramid graphs and `20`-vertex summands -/

section ConcreteGraphs

/-- The **antiprism-bipyramid graph** on `m * r + 2` vertices, consisting of `r` concentric
`m`-cycles (`1 + m * k + i` for `k < r`, `i < m`) linked by antiprism triangles between adjacent
rings, capped by a north pole `0` adjacent to ring `0` and a south pole `m * r + 1` adjacent to
ring `r - 1`. -/
def antiprismBipyramid (m r : ℕ) : SimpleGraph (Fin (m * r + 2)) where
  Adj u v :=
    let dir (a b : ℕ) : Prop :=
      (1 ≤ r ∧ a = 0 ∧ 1 ≤ b ∧ b ≤ m) ∨
        (1 ≤ r ∧ a = m * r + 1 ∧ 1 + m * (r - 1) ≤ b ∧ b ≤ m * r) ∨
        (1 ≤ a ∧ a ≤ m * r ∧
          (b = 1 + m * ((a - 1) / m) + ((a - 1) % m + 1) % m ∨
            ((a - 1) / m + 1 < r ∧
              (b = 1 + m * ((a - 1) / m + 1) + (a - 1) % m ∨
                b = 1 + m * ((a - 1) / m + 1) + ((a - 1) % m + m - 1) % m))))
    u ≠ v ∧ (dir u.1 v.1 ∨ dir v.1 u.1)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidability of adjacency in `SimpleGraph.antiprismBipyramid`. -/
instance instDecidableRelAntiprismBipyramidAdj (m r : ℕ) :
    DecidableRel (antiprismBipyramid m r).Adj := fun u v ↦
  let dir (a b : ℕ) : Prop :=
    (1 ≤ r ∧ a = 0 ∧ 1 ≤ b ∧ b ≤ m) ∨
      (1 ≤ r ∧ a = m * r + 1 ∧ 1 + m * (r - 1) ≤ b ∧ b ≤ m * r) ∨
      (1 ≤ a ∧ a ≤ m * r ∧
        (b = 1 + m * ((a - 1) / m) + ((a - 1) % m + 1) % m ∨
          ((a - 1) / m + 1 < r ∧
            (b = 1 + m * ((a - 1) / m + 1) + (a - 1) % m ∨
              b = 1 + m * ((a - 1) / m + 1) + ((a - 1) % m + m - 1) % m))))
  inferInstanceAs (Decidable (u ≠ v ∧ (dir u.1 v.1 ∨ dir v.1 u.1)))

/-- The `20`-vertex, `54`-edge antiprism-bipyramid triangulation `J₁ = antiprismBipyramid 9 2`. -/
abbrev antiprismJ1 : SimpleGraph (Fin 20) := antiprismBipyramid 9 2

/-- The `20`-vertex graph `H₁` obtained from `antiprismJ1` by deleting the edge `{1, 10}`, creating
the facial `4`-cycle `(1, 2, 10, 18)`. -/
def antiprismH1 : SimpleGraph (Fin 20) where
  Adj u v := antiprismJ1.Adj u v ∧ ¬ ((u = 1 ∧ v = 10) ∨ (u = 10 ∧ v = 1))
  symm.symm _ _ h :=
    ⟨h.1.symm, fun hc ↦ h.2 (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
      fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless.irrefl u h := antiprismJ1.loopless.irrefl u h.1

/-- Decidability of adjacency in `SimpleGraph.antiprismH1`. -/
instance instDecidableRelAntiprismH1Adj : DecidableRel antiprismH1.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (antiprismJ1.Adj u v ∧ ¬ ((u = 1 ∧ v = 10) ∨ (u = 10 ∧ v = 1))))

/-- Adjacency characterization for `SimpleGraph.antiprismH1`. -/
@[simp]
theorem antiprismH1_adj (u v : Fin 20) :
    antiprismH1.Adj u v ↔ antiprismJ1.Adj u v ∧ s(u, v) ≠ s(1, 10) := by
  change (antiprismJ1.Adj u v ∧ ¬ ((u = 1 ∧ v = 10) ∨ (u = 10 ∧ v = 1))) ↔ _
  rw [ne_eq, Sym2.eq_iff]

/-- `antiprismH1` is a spanning subgraph of `antiprismJ1`. -/
theorem antiprismH1_le_antiprismJ1 : antiprismH1 ≤ antiprismJ1 :=
  fun _ _ h ↦ h.1

/-- The `20`-vertex graph `M₁` obtained from `antiprismJ1` by adjoining the chord `{2, 18}` so that
`{1, 2, 10, 18}` forms a `4`-clique. -/
def antiprismM1 : SimpleGraph (Fin 20) where
  Adj u v := antiprismJ1.Adj u v ∨ (u = 2 ∧ v = 18) ∨ (u = 18 ∧ v = 2)
  symm.symm _ _ h :=
    h.elim (fun h1 ↦ Or.inl h1.symm) fun hc ↦
      Or.inr (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
  loopless.irrefl u h := by
    rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact antiprismJ1.loopless.irrefl u h1
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)

/-- Decidability of adjacency in `SimpleGraph.antiprismM1`. -/
instance instDecidableRelAntiprismM1Adj : DecidableRel antiprismM1.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (antiprismJ1.Adj u v ∨ (u = 2 ∧ v = 18) ∨ (u = 18 ∧ v = 2)))

/-- Adjacency characterization for `SimpleGraph.antiprismM1`. -/
@[simp]
theorem antiprismM1_adj (u v : Fin 20) :
    antiprismM1.Adj u v ↔ antiprismJ1.Adj u v ∨ s(u, v) = s(2, 18) := by
  change (antiprismJ1.Adj u v ∨ (u = 2 ∧ v = 18) ∨ (u = 18 ∧ v = 2)) ↔ _
  rw [Sym2.eq_iff]

/-- `antiprismJ1` is a spanning subgraph of `antiprismM1`. -/
theorem antiprismJ1_le_antiprismM1 : antiprismJ1 ≤ antiprismM1 :=
  fun _ _ h ↦ Or.inl h

/-- `antiprismH1` is a spanning subgraph of `antiprismM1`. -/
theorem antiprismH1_le_antiprismM1 : antiprismH1 ≤ antiprismM1 :=
  antiprismH1_le_antiprismJ1.trans antiprismJ1_le_antiprismM1

/-- The `20`-vertex, `54`-edge antiprism-bipyramid triangulation `J₂ = antiprismBipyramid 6 3`. -/
abbrev antiprismJ2 : SimpleGraph (Fin 20) := antiprismBipyramid 6 3

/-- The `20`-vertex graph `H₂` obtained from `antiprismJ2` by deleting the edge `{1, 7}`, creating
the facial `4`-cycle `(1, 2, 7, 12)`. -/
def antiprismH2 : SimpleGraph (Fin 20) where
  Adj u v := antiprismJ2.Adj u v ∧ ¬ ((u = 1 ∧ v = 7) ∨ (u = 7 ∧ v = 1))
  symm.symm _ _ h :=
    ⟨h.1.symm, fun hc ↦ h.2 (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
      fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless.irrefl u h := antiprismJ2.loopless.irrefl u h.1

/-- Decidability of adjacency in `SimpleGraph.antiprismH2`. -/
instance instDecidableRelAntiprismH2Adj : DecidableRel antiprismH2.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (antiprismJ2.Adj u v ∧ ¬ ((u = 1 ∧ v = 7) ∨ (u = 7 ∧ v = 1))))

/-- Adjacency characterization for `SimpleGraph.antiprismH2`. -/
@[simp]
theorem antiprismH2_adj (u v : Fin 20) :
    antiprismH2.Adj u v ↔ antiprismJ2.Adj u v ∧ s(u, v) ≠ s(1, 7) := by
  change (antiprismJ2.Adj u v ∧ ¬ ((u = 1 ∧ v = 7) ∨ (u = 7 ∧ v = 1))) ↔ _
  rw [ne_eq, Sym2.eq_iff]

/-- `antiprismH2` is a spanning subgraph of `antiprismJ2`. -/
theorem antiprismH2_le_antiprismJ2 : antiprismH2 ≤ antiprismJ2 :=
  fun _ _ h ↦ h.1

/-- The `20`-vertex graph `M₂` obtained from `antiprismJ2` by adjoining the chord `{2, 12}` so that
`{1, 2, 7, 12}` forms a `4`-clique. -/
def antiprismM2 : SimpleGraph (Fin 20) where
  Adj u v := antiprismJ2.Adj u v ∨ (u = 2 ∧ v = 12) ∨ (u = 12 ∧ v = 2)
  symm.symm _ _ h :=
    h.elim (fun h1 ↦ Or.inl h1.symm) fun hc ↦
      Or.inr (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
  loopless.irrefl u h := by
    rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact antiprismJ2.loopless.irrefl u h1
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)

/-- Decidability of adjacency in `SimpleGraph.antiprismM2`. -/
instance instDecidableRelAntiprismM2Adj : DecidableRel antiprismM2.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (antiprismJ2.Adj u v ∨ (u = 2 ∧ v = 12) ∨ (u = 12 ∧ v = 2)))

/-- Adjacency characterization for `SimpleGraph.antiprismM2`. -/
@[simp]
theorem antiprismM2_adj (u v : Fin 20) :
    antiprismM2.Adj u v ↔ antiprismJ2.Adj u v ∨ s(u, v) = s(2, 12) := by
  change (antiprismJ2.Adj u v ∨ (u = 2 ∧ v = 12) ∨ (u = 12 ∧ v = 2)) ↔ _
  rw [Sym2.eq_iff]

/-- `antiprismJ2` is a spanning subgraph of `antiprismM2`. -/
theorem antiprismJ2_le_antiprismM2 : antiprismJ2 ≤ antiprismM2 :=
  fun _ _ h ↦ Or.inl h

/-- `antiprismH2` is a spanning subgraph of `antiprismM2`. -/
theorem antiprismH2_le_antiprismM2 : antiprismH2 ≤ antiprismM2 :=
  antiprismH2_le_antiprismJ2.trans antiprismJ2_le_antiprismM2

private lemma connected_singleton_set {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected :=
  { preconnected := fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a
    nonempty := ⟨⟨x, rfl⟩⟩ }

private lemma connected_induce_of_lt_adj {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    (r : Fin n) (hr : r ∈ S)
    (hstep : ∀ u : Fin n, u ∈ S → u ≠ r → ∃ w : Fin n, w ∈ S ∧ w < u ∧ G.Adj u w) :
    (G.induce S).Connected := by
  have hreach : ∀ (k : ℕ) (u : Fin n) (hu : u ∈ S),
      u.1 = k → (G.induce S).Reachable ⟨r, hr⟩ ⟨u, hu⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu hk
      by_cases hur : u = r
      · subst hur
        exact .refl _
      · obtain ⟨w, hw, hwlt, hadj⟩ := hstep u hu hur
        have hlt_k : w.1 < k := hk ▸ hwlt
        have hrw := ih w.1 hlt_k w hw rfl
        have hadjS : (G.induce S).Adj ⟨w, hw⟩ ⟨u, hu⟩ := hadj.symm
        exact hrw.trans hadjS.reachable
  exact
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
        (hreach a.1 a ha rfl).symm.trans (hreach b.1 b hb rfl)
      nonempty := ⟨⟨r, hr⟩⟩ }

/-- `antiprismM1` contains $K_5$ as a minor, witnessed by `{1}`, `{2}`, `{10}`, `{18}`, and
`{1, 2, 10, 18}ᶜ`. -/
theorem hasCliqueMinor_five_antiprismM1 : antiprismM1.HasCliqueMinor 5 := by
  let S4 : Finset (Fin 20) := {1, 2, 10, 18}
  let Bfin : Fin 5 → Finset (Fin 20)
    | 0 => {1}
    | 1 => {2}
    | 2 => {10}
    | 3 => {18}
    | 4 => Finset.univ.filter fun v ↦ v ∉ S4
  let B : Fin 5 → Set (Fin 20) := fun i ↦ (Bfin i : Set (Fin 20))
  have hB4_eq : B 4 = {v : Fin 20 | v ∉ S4} := by
    ext v
    simp [B, Bfin]
  have hB4_conn : (antiprismM1.induce (B 4)).Connected := by
    rw [hB4_eq]
    have hstep : ∀ u : Fin 20, u ∉ S4 → u ≠ 0 →
        ∃ w : Fin 20, w ∉ S4 ∧ w < u ∧ antiprismM1.Adj u w := by
      decide
    exact connected_induce_of_lt_adj 0 (by decide : (0 : Fin 20) ∉ S4) hstep
  have hne : ∀ i : Fin 5, ∃ x : Fin 20, x ∈ Bfin i := by
    decide
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (Bfin i) (Bfin j) := by
    decide
  have hadj : ∀ i j : Fin 5, i ≠ j →
      ∃ x ∈ Bfin i, ∃ y ∈ Bfin j, antiprismM1.Adj x y := by
    decide
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨x, hx⟩ := hne i
    exact ⟨x, hx⟩
  · intro i
    fin_cases i
    · dsimp only [B, Bfin]
      rw [Finset.coe_singleton]
      exact connected_singleton_set antiprismM1 1
    · dsimp only [B, Bfin]
      rw [Finset.coe_singleton]
      exact connected_singleton_set antiprismM1 2
    · dsimp only [B, Bfin]
      rw [Finset.coe_singleton]
      exact connected_singleton_set antiprismM1 10
    · dsimp only [B, Bfin]
      rw [Finset.coe_singleton]
      exact connected_singleton_set antiprismM1 18
    · exact hB4_conn
  · intro i j hij
    exact Finset.disjoint_coe.mpr (hdisj i j hij)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
    exact ⟨x, hx, y, hy, hxy⟩

end ConcreteGraphs

/-! ### 2. Structural `5`-connectivity and `4`-cutset unbreakability -/

section UnbreakableFour

private def northPole (m r : ℕ) : Fin (m * r + 2) := ⟨0, by omega⟩

private def southPole (m r : ℕ) : Fin (m * r + 2) := ⟨m * r + 1, by omega⟩

private lemma ringVert_bound {m r : ℕ} (k : Fin r) (i : Fin m) :
    1 + m * k.1 + i.1 < m * r + 2 := by
  have hk : m * (k.1 + 1) ≤ m * r := Nat.mul_le_mul_left m k.2
  have hmul : m * (k.1 + 1) = m * k.1 + m := Nat.mul_succ m k.1
  have hi : i.1 < m := i.2
  omega

private def ringVert {m r : ℕ} (k : Fin r) (i : Fin m) : Fin (m * r + 2) :=
  ⟨1 + m * k.1 + i.1, ringVert_bound k i⟩

private lemma ringVert_le_mul {m r : ℕ} (k : Fin r) (i : Fin m) :
    1 ≤ (ringVert k i).1 ∧ (ringVert k i).1 ≤ m * r := by
  have hk : m * (k.1 + 1) ≤ m * r := Nat.mul_le_mul_left m k.2
  have hmul : m * (k.1 + 1) = m * k.1 + m := Nat.mul_succ m k.1
  have hi : i.1 < m := i.2
  change 1 ≤ 1 + m * k.1 + i.1 ∧ 1 + m * k.1 + i.1 ≤ m * r
  omega

private lemma ringVert_div_mod {m r : ℕ} (k : Fin r) (i : Fin m) :
    ((ringVert k i).1 - 1) / m = k.1 ∧ ((ringVert k i).1 - 1) % m = i.1 := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.2
  have hsub : (ringVert k i).1 - 1 = m * k.1 + i.1 := by
    change (1 + m * k.1 + i.1) - 1 = m * k.1 + i.1
    omega
  rw [hsub, Nat.mul_add_div hm, Nat.div_eq_of_lt i.2, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  exact ⟨rfl, rfl⟩

private lemma ringVert_injective {m r : ℕ} :
    Function.Injective (fun p : Fin r × Fin m ↦ ringVert p.1 p.2) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
  have hval : (ringVert k₁ i₁).1 = (ringVert k₂ i₂).1 := congrArg Fin.val heq
  have hd₁ := ringVert_div_mod k₁ i₁
  have hd₂ := ringVert_div_mod k₂ i₂
  rw [hval] at hd₁
  exact Prod.ext (Fin.ext (hd₁.1.symm.trans hd₂.1)) (Fin.ext (hd₁.2.symm.trans hd₂.2))

private lemma ringVert_ne_north {m r : ℕ} (k : Fin r) (i : Fin m) :
    ringVert k i ≠ northPole m r := by
  intro h
  have h1 := (ringVert_le_mul k i).1
  rw [h] at h1
  change 1 ≤ 0 at h1
  omega

private lemma ringVert_ne_south {m r : ℕ} (k : Fin r) (i : Fin m) :
    ringVert k i ≠ southPole m r := by
  intro h
  have h2 := (ringVert_le_mul k i).2
  rw [h] at h2
  change m * r + 1 ≤ m * r at h2
  omega

private lemma eq_poles_or_ringVert {m r : ℕ} (hm : 0 < m) (u : Fin (m * r + 2)) :
    u = northPole m r ∨ u = southPole m r ∨ ∃ (k : Fin r) (i : Fin m), u = ringVert k i := by
  by_cases h0 : u.1 = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hs : u.1 = m * r + 1
    · exact Or.inr (Or.inl (Fin.ext hs))
    · right
      right
      have hmid : 1 ≤ u.1 ∧ u.1 ≤ m * r := by
        have hlt := u.2
        omega
      have hlt_mr : u.1 - 1 < m * r := by
        omega
      let k : Fin r := ⟨(u.1 - 1) / m, Nat.div_lt_of_lt_mul hlt_mr⟩
      let i : Fin m := ⟨(u.1 - 1) % m, Nat.mod_lt _ hm⟩
      refine ⟨k, i, Fin.ext ?_⟩
      change u.1 = 1 + m * ((u.1 - 1) / m) + (u.1 - 1) % m
      have hdm := Nat.div_add_mod (u.1 - 1) m
      omega

private lemma mod_lt_two_mul {m x : ℕ} (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hge : m ≤ x := by omega
    rw [Nat.mod_eq_sub_mod hge]
    exact Nat.mod_eq_of_lt (by omega)

private def cycNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

private def cycPrev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma cycPrev_cycNext {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cycPrev (by omega) (cycNext (by omega) i) = i := by
  apply Fin.ext
  change ((i.1 + 1) % m + m - 1) % m = i.1
  have hi := i.2
  rw [mod_lt_two_mul (x := i.1 + 1) (by omega)]
  split_ifs with h1
  · rw [mod_lt_two_mul (by omega)]
    split_ifs
    · omega
    · omega
  · rw [mod_lt_two_mul (by omega)]
    split_ifs
    · omega
    · omega

private lemma cycNext_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cycNext (by omega) i ≠ i := by
  intro h
  have hv : (i.1 + 1) % m = i.1 := congrArg Fin.val h
  have hi := i.2
  rw [mod_lt_two_mul (by omega)] at hv
  split_ifs at hv
  · omega
  · omega

private lemma cycPrev_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cycPrev (by omega) i ≠ i := by
  intro h
  have hv : (i.1 + m - 1) % m = i.1 := congrArg Fin.val h
  have hi := i.2
  rw [mod_lt_two_mul (by omega)] at hv
  split_ifs at hv
  · omega
  · omega

private lemma adj_north_ringVert {m r : ℕ} (hr : 1 ≤ r) (i : Fin m) :
    (antiprismBipyramid m r).Adj (northPole m r) (ringVert ⟨0, by omega⟩ i) := by
  refine ⟨(ringVert_ne_north _ i).symm,
    Or.inl (Or.inl ⟨hr, rfl, (ringVert_le_mul _ _).1, ?_⟩)⟩
  change 1 + m * 0 + i.1 ≤ m
  have hi := i.2
  omega

private lemma adj_south_ringVert {m r : ℕ} (hr : 1 ≤ r) (i : Fin m) :
    (antiprismBipyramid m r).Adj (southPole m r) (ringVert ⟨r - 1, by omega⟩ i) := by
  refine ⟨(ringVert_ne_south _ i).symm,
    Or.inl (Or.inr (Or.inl ⟨hr, rfl, ?_, (ringVert_le_mul _ _).2⟩))⟩
  change 1 + m * (r - 1) ≤ 1 + m * (r - 1) + i.1
  omega

private lemma adj_ringVert_cycNext {m r : ℕ} (hm : 2 ≤ m) (k : Fin r) (i : Fin m) :
    (antiprismBipyramid m r).Adj (ringVert k i) (ringVert k (cycNext (by omega) i)) := by
  have hne : ringVert k i ≠ ringVert k (cycNext (by omega) i) := fun h ↦
    cycNext_ne_self hm i (Prod.mk.inj (ringVert_injective h)).2.symm
  have hlu := ringVert_le_mul k i
  have hdm := ringVert_div_mod k i
  refine ⟨hne, Or.inl (Or.inr (Or.inr ⟨hlu.1, hlu.2, Or.inl ?_⟩))⟩
  rw [hdm.1, hdm.2]
  rfl

private lemma adj_ringVert_succ_same {m r : ℕ} (k k' : Fin r) (hkk : k'.1 = k.1 + 1)
    (i : Fin m) :
    (antiprismBipyramid m r).Adj (ringVert k i) (ringVert k' i) := by
  have hne : ringVert k i ≠ ringVert k' i := fun h ↦ by
    have hk_eq : k = k' := (Prod.mk.inj (ringVert_injective h)).1
    have hkv : k.1 = k'.1 := congrArg Fin.val hk_eq
    omega
  have hlu := ringVert_le_mul k i
  have hdm := ringVert_div_mod k i
  refine ⟨hne, Or.inl (Or.inr (Or.inr ⟨hlu.1, hlu.2, Or.inr ⟨?_, Or.inl ?_⟩⟩))⟩
  · rw [hdm.1, ← hkk]
    exact k'.2
  · rw [hdm.1, hdm.2]
    change 1 + m * k'.1 + i.1 = 1 + m * (k.1 + 1) + i.1
    rw [hkk]

private lemma adj_ringVert_succ_cycPrev {m r : ℕ} (hm : 1 ≤ m) (k k' : Fin r)
    (hkk : k'.1 = k.1 + 1) (i : Fin m) :
    (antiprismBipyramid m r).Adj (ringVert k i) (ringVert k' (cycPrev (by omega) i)) := by
  have hne : ringVert k i ≠ ringVert k' (cycPrev (by omega) i) := fun h ↦ by
    have hk_eq : k = k' := (Prod.mk.inj (ringVert_injective h)).1
    have hkv : k.1 = k'.1 := congrArg Fin.val hk_eq
    omega
  have hlu := ringVert_le_mul k i
  have hdm := ringVert_div_mod k i
  refine ⟨hne, Or.inl (Or.inr (Or.inr ⟨hlu.1, hlu.2, Or.inr ⟨?_, Or.inr ?_⟩⟩))⟩
  · rw [hdm.1, ← hkk]
    exact k'.2
  · rw [hdm.1, hdm.2]
    change 1 + m * k'.1 + (i.1 + m - 1) % m = 1 + m * (k.1 + 1) + (i.1 + m - 1) % m
    rw [hkk]

private lemma reachable_induce_congr {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a a' b b' : S} (ha : a.1 = a'.1) (hb : b.1 = b'.1)
    (h : (G.induce S).Reachable a b) : (G.induce S).Reachable a' b' := by
  have ha' : a = a' := Subtype.ext ha
  have hb' : b = b' := Subtype.ext hb
  rw [← ha', ← hb']
  exact h

private lemma reachable_seq_induce_compl {V : Type*} {G : SimpleGraph V} {A : Set V}
    (w : ℕ → V) {a b : ℕ} (hab : a ≤ b)
    (hadj : ∀ s, a ≤ s → s < b → G.Adj (w s) (w (s + 1)))
    (hmem : ∀ s, a ≤ s → s ≤ b → w s ∈ Aᶜ) :
    (G.induce Aᶜ).Reachable ⟨w a, hmem a (le_refl a) hab⟩ ⟨w b, hmem b hab (le_refl b)⟩ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact .refl _
  | succ b ih =>
    by_cases hab' : a ≤ b
    · have h1 := ih hab' (fun s hs1 hs2 ↦ hadj s hs1 (Nat.lt_succ_of_lt hs2))
        (fun s hs1 hs2 ↦ hmem s hs1 (Nat.le_succ_of_le hs2))
      have he : (G.induce Aᶜ).Adj ⟨w b, hmem b hab' (Nat.le_succ b)⟩
          ⟨w (b + 1), hmem (b + 1) hab (le_refl _)⟩ := hadj b hab' (Nat.lt_succ_self b)
      exact h1.trans he.reachable
    · have ha_eq : a = b + 1 := by omega
      subst ha_eq
      exact .refl _

private def cycShift {m : ℕ} (hm : 0 < m) (i₀ : Fin m) (s : ℕ) : Fin m :=
  ⟨(i₀.1 + s) % m, Nat.mod_lt _ hm⟩

private lemma cycShift_zero {m : ℕ} (hm : 0 < m) (i₀ : Fin m) :
    cycShift hm i₀ 0 = i₀ := by
  apply Fin.ext
  change (i₀.1 + 0) % m = i₀.1
  rw [Nat.add_zero, Nat.mod_eq_of_lt i₀.2]

private lemma cycShift_self {m : ℕ} (hm : 0 < m) (i₀ : Fin m) :
    cycShift hm i₀ m = i₀ := by
  apply Fin.ext
  change (i₀.1 + m) % m = i₀.1
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]

private lemma cycShift_succ {m : ℕ} (hm : 0 < m) (i₀ : Fin m) (s : ℕ) :
    cycShift hm i₀ (s + 1) = cycNext hm (cycShift hm i₀ s) := by
  apply Fin.ext
  change (i₀.1 + (s + 1)) % m = ((i₀.1 + s) % m + 1) % m
  rw [← Nat.add_assoc, Nat.add_mod (i₀.1 + s) 1 m, Nat.add_mod ((i₀.1 + s) % m) 1 m, Nat.mod_mod]

private lemma cycShift_inj_on_lt {m : ℕ} (hm : 0 < m) (i₀ : Fin m) {s₁ s₂ : ℕ}
    (hs₁ : s₁ < m) (hs₂ : s₂ < m) (heq : cycShift hm i₀ s₁ = cycShift hm i₀ s₂) :
    s₁ = s₂ := by
  have hv : (i₀.1 + s₁) % m = (i₀.1 + s₂) % m := congrArg Fin.val heq
  have hi₀ := i₀.2
  rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
  split_ifs at hv
  · omega
  · omega
  · omega
  · omega

private lemma exists_cycShift_eq {m : ℕ} (hm : 0 < m) (i₀ j : Fin m) :
    ∃ t < m, cycShift hm i₀ t = j := by
  let t : ℕ := if i₀.1 ≤ j.1 then j.1 - i₀.1 else j.1 + m - i₀.1
  have hi₀ := i₀.2
  have hj := j.2
  have hlt : t < m := by
    dsimp only [t]
    split_ifs
    · omega
    · omega
  refine ⟨t, hlt, Fin.ext ?_⟩
  change (i₀.1 + t) % m = j.1
  rw [mod_lt_two_mul (by omega)]
  dsimp only [t]
  split_ifs
  · omega
  · omega
  · omega
  · omega

private def ringSet (m r : ℕ) (k : Fin r) : Set (Fin (m * r + 2)) :=
  Set.range (ringVert k)

private lemma disjoint_ringSet {m r : ℕ} {k₁ k₂ : Fin r} (hne : k₁ ≠ k₂) :
    Disjoint (ringSet m r k₁) (ringSet m r k₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i₁, rfl⟩ ⟨i₂, heq⟩
  exact hne (Prod.mk.inj (ringVert_injective heq.symm)).1

private lemma reachable_ring_of_ncard_le_one {m r : ℕ} (hm : 2 ≤ m) {A : Set (Fin (m * r + 2))}
    (k : Fin r) (hc : (A ∩ ringSet m r k).ncard ≤ 1)
    {i₀ j : Fin m} (hi₀ : ringVert k i₀ ∈ Aᶜ) (hj : ringVert k j ∈ Aᶜ) :
    ((antiprismBipyramid m r).induce Aᶜ).Reachable ⟨ringVert k i₀, hi₀⟩ ⟨ringVert k j, hj⟩ := by
  have hm0 : 0 < m := by omega
  obtain ⟨t, ht_lt, htj⟩ := exists_cycShift_eq hm0 i₀ j
  let w : ℕ → Fin (m * r + 2) := fun s ↦ ringVert k (cycShift hm0 i₀ s)
  have hw0 : w 0 = ringVert k i₀ := congrArg (ringVert k) (cycShift_zero hm0 i₀)
  have hwm : w m = ringVert k i₀ := congrArg (ringVert k) (cycShift_self hm0 i₀)
  have hwt : w t = ringVert k j := congrArg (ringVert k) htj
  have hstep : ∀ s, (antiprismBipyramid m r).Adj (w s) (w (s + 1)) := fun s ↦ by
    dsimp only [w]
    rw [cycShift_succ]
    exact adj_ringVert_cycNext hm k (cycShift hm0 i₀ s)
  by_cases hleft : ∀ s, 0 ≤ s → s ≤ t → w s ∈ Aᶜ
  · have hr1 := reachable_seq_induce_compl w (Nat.zero_le t)
      (fun s _ _ ↦ hstep s) hleft
    exact reachable_induce_congr hw0 hwt hr1
  · by_cases hright : ∀ s, t ≤ s → s ≤ m → w s ∈ Aᶜ
    · have hr2 := reachable_seq_induce_compl w (Nat.le_of_lt ht_lt)
        (fun s _ _ ↦ hstep s) hright
      exact (reachable_induce_congr hwt hwm hr2).symm
    · push Not at hleft hright
      obtain ⟨s₁, _, hs₁_le, hs₁A⟩ := hleft
      obtain ⟨s₂, hs₂_ge, hs₂_le, hs₂A⟩ := hright
      have hs₁_mem : w s₁ ∈ A := Classical.not_not.mp hs₁A
      have hs₂_mem : w s₂ ∈ A := Classical.not_not.mp hs₂A
      have hs₁_ne0 : s₁ ≠ 0 := fun h ↦ hi₀ (hw0 ▸ h ▸ hs₁_mem)
      have hs₁_net : s₁ ≠ t := fun h ↦ hj (hwt ▸ h ▸ hs₁_mem)
      have hs₂_net : s₂ ≠ t := fun h ↦ hj (hwt ▸ h ▸ hs₂_mem)
      have hs₂_nem : s₂ ≠ m := fun h ↦ hi₀ (hwm ▸ h ▸ hs₂_mem)
      have hs₁_lt_m : s₁ < m := by omega
      have hs₂_lt_m : s₂ < m := by omega
      have hs_ne : s₁ ≠ s₂ := by omega
      have hw_ne : w s₁ ≠ w s₂ := fun heq ↦
        hs_ne (cycShift_inj_on_lt hm0 i₀ hs₁_lt_m hs₂_lt_m
          (Prod.mk.inj (ringVert_injective heq)).2)
      have hsub : ({w s₁, w s₂} : Set (Fin (m * r + 2))) ⊆ A ∩ ringSet m r k := by
        rintro x (rfl | rfl)
        · exact ⟨hs₁_mem, ⟨cycShift hm0 i₀ s₁, rfl⟩⟩
        · exact ⟨hs₂_mem, ⟨cycShift hm0 i₀ s₂, rfl⟩⟩
      have hcard2 : ({w s₁, w s₂} : Set (Fin (m * r + 2))).ncard = 2 := Set.ncard_pair hw_ne
      have hle := Set.ncard_le_ncard hsub
      omega

/-- Every `antiprismBipyramid m r` with `5 ≤ m` and `2 ≤ r` remains connected on `Aᶜ` after
deleting any vertex subset `A` of cardinality at most `4`. -/
theorem antiprismBipyramid_unbreakable_four {m r : ℕ} (hm : 5 ≤ m) (hr : 2 ≤ r)
    {A : Set (Fin (m * r + 2))} (hA : A.ncard ≤ 4)
    (u : Fin (m * r + 2)) (hu : u ∈ Aᶜ) (v : Fin (m * r + 2)) (hv : v ∈ Aᶜ) :
    ((antiprismBipyramid m r).induce Aᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, ∀ k : Fin r, ringVert k i₀ ∈ Aᶜ := by
    by_contra! hall
    let f : Fin m → Fin (m * r + 2) := fun i ↦ ringVert (hall i).choose i
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      (Prod.mk.inj (ringVert_injective h)).2
    have hsub : Set.range f ⊆ A := by
      rintro _ ⟨i, rfl⟩
      exact Classical.not_not.mp (hall i).choose_spec
    have hcard : (Set.range f).ncard = m := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    have hle := Set.ncard_le_ncard hsub
    omega
  let k0 : Fin r := ⟨0, by omega⟩
  let hub : (Aᶜ : Set (Fin (m * r + 2))) := ⟨ringVert k0 i₀, hi₀ k0⟩
  have hmeridian : ∀ k : Fin r,
      ((antiprismBipyramid m r).induce Aᶜ).Reachable hub ⟨ringVert k i₀, hi₀ k⟩ := by
    intro ⟨kv, hkv⟩
    induction kv with
    | zero => exact .refl _
    | succ kv ih =>
      have hkv' : kv < r := Nat.lt_of_succ_lt hkv
      have hprev := ih hkv'
      have hadj : ((antiprismBipyramid m r).induce Aᶜ).Adj
          ⟨ringVert ⟨kv, hkv'⟩ i₀, hi₀ ⟨kv, hkv'⟩⟩
          ⟨ringVert ⟨kv + 1, hkv⟩ i₀, hi₀ ⟨kv + 1, hkv⟩⟩ :=
        adj_ringVert_succ_same ⟨kv, hkv'⟩ ⟨kv + 1, hkv⟩ rfl i₀
      exact hprev.trans hadj.reachable
  have hnorth : ∀ hn : northPole m r ∈ Aᶜ,
      ((antiprismBipyramid m r).induce Aᶜ).Reachable hub ⟨northPole m r, hn⟩ := fun hn ↦ by
    have he : ((antiprismBipyramid m r).induce Aᶜ).Adj hub ⟨northPole m r, hn⟩ :=
      (adj_north_ringVert (by omega) i₀).symm
    exact he.reachable
  have hsouth : ∀ hs : southPole m r ∈ Aᶜ,
      ((antiprismBipyramid m r).induce Aᶜ).Reachable hub ⟨southPole m r, hs⟩ := fun hs ↦ by
    let kr : Fin r := ⟨r - 1, by omega⟩
    have he : ((antiprismBipyramid m r).induce Aᶜ).Adj
        ⟨ringVert kr i₀, hi₀ kr⟩ ⟨southPole m r, hs⟩ :=
      (adj_south_ringVert (by omega) i₀).symm
    exact (hmeridian kr).trans he.reachable
  have hstep_adj_ring : ∀ {k k' : Fin r} {j : Fin m} (hj : ringVert k j ∈ Aᶜ)
      (hc' : (A ∩ ringSet m r k').ncard ≤ 1)
      {i₁ i₂ : Fin m} (hi_ne : i₁ ≠ i₂)
      (ha₁ : (antiprismBipyramid m r).Adj (ringVert k j) (ringVert k' i₁))
      (ha₂ : (antiprismBipyramid m r).Adj (ringVert k j) (ringVert k' i₂)),
      ((antiprismBipyramid m r).induce Aᶜ).Reachable hub ⟨ringVert k j, hj⟩ := by
    intro k k' j hj hc' i₁ i₂ hi_ne ha₁ ha₂
    have hor : ringVert k' i₁ ∈ Aᶜ ∨ ringVert k' i₂ ∈ Aᶜ := by
      by_contra! hboth
      have hv_ne : ringVert k' i₁ ≠ ringVert k' i₂ := fun h ↦
        hi_ne (Prod.mk.inj (ringVert_injective h)).2
      have hsub : ({ringVert k' i₁, ringVert k' i₂} : Set (Fin (m * r + 2))) ⊆
          A ∩ ringSet m r k' := by
        rintro x (rfl | rfl)
        · exact ⟨Classical.not_not.mp hboth.1, ⟨i₁, rfl⟩⟩
        · exact ⟨Classical.not_not.mp hboth.2, ⟨i₂, rfl⟩⟩
      have h2 : ({ringVert k' i₁, ringVert k' i₂} : Set (Fin (m * r + 2))).ncard = 2 :=
        Set.ncard_pair hv_ne
      have hle := Set.ncard_le_ncard hsub
      omega
    rcases hor with h₁ | h₂
    · have hr' := reachable_ring_of_ncard_le_one (by omega) k' hc' (hi₀ k') h₁
      have he : ((antiprismBipyramid m r).induce Aᶜ).Adj
          ⟨ringVert k' i₁, h₁⟩ ⟨ringVert k j, hj⟩ := ha₁.symm
      exact (hmeridian k').trans (hr'.trans he.reachable)
    · have hr' := reachable_ring_of_ncard_le_one (by omega) k' hc' (hi₀ k') h₂
      have he : ((antiprismBipyramid m r).induce Aᶜ).Adj
          ⟨ringVert k' i₂, h₂⟩ ⟨ringVert k j, hj⟩ := ha₂.symm
      exact (hmeridian k').trans (hr'.trans he.reachable)
  have hto_hub : ∀ (w : Fin (m * r + 2)) (hw : w ∈ Aᶜ),
      ((antiprismBipyramid m r).induce Aᶜ).Reachable hub ⟨w, hw⟩ := by
    intro w hw
    rcases eq_poles_or_ringVert (by omega) w with rfl | rfl | ⟨k, j, rfl⟩
    · exact hnorth hw
    · exact hsouth hw
    · by_cases hck : (A ∩ ringSet m r k).ncard ≤ 1
      · exact (hmeridian k).trans (reachable_ring_of_ncard_le_one (by omega) k hck (hi₀ k) hw)
      · have hck2 : 2 ≤ (A ∩ ringSet m r k).ncard := by omega
        by_cases hk0 : k.1 = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          let k1 : Fin r := ⟨1, by omega⟩
          have hk1_eq : k1.1 = k.1 + 1 := by
            change 1 = k.1 + 1
            omega
          by_cases hck1 : (A ∩ ringSet m r k1).ncard ≤ 1
          · exact hstep_adj_ring hw hck1 (cycPrev_ne_self (by omega) j).symm
              (adj_ringVert_succ_same k k1 hk1_eq j)
              (adj_ringVert_succ_cycPrev (by omega) k k1 hk1_eq j)
          · have hck1_2 : 2 ≤ (A ∩ ringSet m r k1).ncard := by omega
            have hnA : northPole m r ∈ Aᶜ := by
              intro hn_mem
              have hd12 : Disjoint (A ∩ ringSet m r k) (A ∩ ringSet m r k1) :=
                (disjoint_ringSet (fun h ↦ by
                  have hv : k.1 = 1 := congrArg Fin.val h
                  omega)).mono Set.inter_subset_right Set.inter_subset_right
              have hdn : Disjoint ((A ∩ ringSet m r k) ∪ (A ∩ ringSet m r k1))
                  ({northPole m r} : Set (Fin (m * r + 2))) := by
                rw [Set.disjoint_singleton_right, Set.mem_union, not_or]
                exact ⟨fun ⟨_, i, hi⟩ ↦ ringVert_ne_north k i hi,
                  fun ⟨_, i, hi⟩ ↦ ringVert_ne_north k1 i hi⟩
              have hsub : (A ∩ ringSet m r k) ∪ (A ∩ ringSet m r k1) ∪ {northPole m r} ⊆ A := by
                rintro x ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl)
                · exact hx
                · exact hx
                · exact hn_mem
              have hle := Set.ncard_le_ncard hsub
              rw [Set.ncard_union_eq hdn, Set.ncard_union_eq hd12, Set.ncard_singleton] at hle
              omega
            have hadj_n : (antiprismBipyramid m r).Adj (northPole m r) (ringVert k j) :=
              hk_eq ▸ adj_north_ringVert (by omega) j
            have he : ((antiprismBipyramid m r).induce Aᶜ).Adj
                ⟨northPole m r, hnA⟩ ⟨ringVert k j, hw⟩ := hadj_n
            exact (hnorth hnA).trans he.reachable
        · by_cases hkr : k.1 = r - 1
          · have hk_eq : k = ⟨r - 1, by omega⟩ := Fin.ext hkr
            let km1 : Fin r := ⟨r - 2, by omega⟩
            have hkm1_eq : k.1 = km1.1 + 1 := by
              change k.1 = (r - 2) + 1
              omega
            by_cases hckm1 : (A ∩ ringSet m r km1).ncard ≤ 1
            · have ha1 : (antiprismBipyramid m r).Adj (ringVert k j) (ringVert km1 j) :=
                (adj_ringVert_succ_same km1 k hkm1_eq j).symm
              have ha2 : (antiprismBipyramid m r).Adj (ringVert k j)
                  (ringVert km1 (cycNext (by omega) j)) := by
                have hprev := adj_ringVert_succ_cycPrev (by omega) km1 k hkm1_eq
                  (cycNext (by omega) j)
                rw [cycPrev_cycNext (by omega) j] at hprev
                exact hprev.symm
              exact hstep_adj_ring hw hckm1 (cycNext_ne_self (by omega) j).symm ha1 ha2
            · have hckm1_2 : 2 ≤ (A ∩ ringSet m r km1).ncard := by omega
              have hsA : southPole m r ∈ Aᶜ := by
                intro hs_mem
                have hd12 : Disjoint (A ∩ ringSet m r k) (A ∩ ringSet m r km1) :=
                  (disjoint_ringSet (fun h ↦ by
                    have hv : k.1 = r - 2 := congrArg Fin.val h
                    omega)).mono Set.inter_subset_right Set.inter_subset_right
                have hds : Disjoint ((A ∩ ringSet m r k) ∪ (A ∩ ringSet m r km1))
                    ({southPole m r} : Set (Fin (m * r + 2))) := by
                  rw [Set.disjoint_singleton_right, Set.mem_union, not_or]
                  exact ⟨fun ⟨_, i, hi⟩ ↦ ringVert_ne_south k i hi,
                    fun ⟨_, i, hi⟩ ↦ ringVert_ne_south km1 i hi⟩
                have hsub : (A ∩ ringSet m r k) ∪ (A ∩ ringSet m r km1) ∪
                    {southPole m r} ⊆ A := by
                  rintro x ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl)
                  · exact hx
                  · exact hx
                  · exact hs_mem
                have hle := Set.ncard_le_ncard hsub
                rw [Set.ncard_union_eq hds, Set.ncard_union_eq hd12, Set.ncard_singleton] at hle
                omega
              have hadj_s : (antiprismBipyramid m r).Adj (southPole m r) (ringVert k j) :=
                hk_eq ▸ adj_south_ringVert (by omega) j
              have he : ((antiprismBipyramid m r).induce Aᶜ).Adj
                  ⟨southPole m r, hsA⟩ ⟨ringVert k j, hw⟩ := hadj_s
              exact (hsouth hsA).trans he.reachable
          · have hk_lt := k.2
            let k_prev : Fin r := ⟨k.1 - 1, by omega⟩
            let k_next : Fin r := ⟨k.1 + 1, by omega⟩
            have hkp_eq : k.1 = k_prev.1 + 1 := by
              change k.1 = (k.1 - 1) + 1
              omega
            have hor_c : (A ∩ ringSet m r k_prev).ncard ≤ 1 ∨
                (A ∩ ringSet m r k_next).ncard ≤ 1 := by
              by_contra! hboth
              have hd01 : Disjoint (A ∩ ringSet m r k) (A ∩ ringSet m r k_prev) :=
                (disjoint_ringSet (fun h ↦ by
                  have hv : k.1 = k.1 - 1 := congrArg Fin.val h
                  omega)).mono Set.inter_subset_right Set.inter_subset_right
              have hd2 : Disjoint ((A ∩ ringSet m r k) ∪ (A ∩ ringSet m r k_prev))
                  (A ∩ ringSet m r k_next) := by
                rw [Set.disjoint_union_left]
                exact ⟨(disjoint_ringSet (fun h ↦ by
                    have hv : k.1 = k.1 + 1 := congrArg Fin.val h
                    omega)).mono Set.inter_subset_right Set.inter_subset_right,
                  (disjoint_ringSet (fun h ↦ by
                    have hv : k.1 - 1 = k.1 + 1 := congrArg Fin.val h
                    omega)).mono Set.inter_subset_right Set.inter_subset_right⟩
              have hsub : (A ∩ ringSet m r k) ∪ (A ∩ ringSet m r k_prev) ∪
                  (A ∩ ringSet m r k_next) ⊆ A := by
                rintro x ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩)
                · exact hx
                · exact hx
                · exact hx
              have hle := Set.ncard_le_ncard hsub
              rw [Set.ncard_union_eq hd2, Set.ncard_union_eq hd01] at hle
              omega
            rcases hor_c with hcp | hcn
            · have ha1 : (antiprismBipyramid m r).Adj (ringVert k j) (ringVert k_prev j) :=
                (adj_ringVert_succ_same k_prev k hkp_eq j).symm
              have ha2 : (antiprismBipyramid m r).Adj (ringVert k j)
                  (ringVert k_prev (cycNext (by omega) j)) := by
                have hprev := adj_ringVert_succ_cycPrev (by omega) k_prev k hkp_eq
                  (cycNext (by omega) j)
                rw [cycPrev_cycNext (by omega) j] at hprev
                exact hprev.symm
              exact hstep_adj_ring hw hcp (cycNext_ne_self (by omega) j).symm ha1 ha2
            · exact hstep_adj_ring hw hcn (cycPrev_ne_self (by omega) j).symm
                (adj_ringVert_succ_same k k_next rfl j)
                (adj_ringVert_succ_cycPrev (by omega) k k_next rfl j)
  exact (hto_hub u hu).symm.trans (hto_hub v hv)

/-- Every `antiprismBipyramid m r` with `5 ≤ m` and `2 ≤ r` is `5`-vertex-connected. -/
theorem isVertexConnected_five_antiprismBipyramid {m r : ℕ} (hm : 5 ≤ m) (hr : 2 ≤ r) :
    (antiprismBipyramid m r).IsVertexConnected 5 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun A hA ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have h12 : 12 ≤ m * r + 2 := by
      have h10 : 5 * 2 ≤ m * r := Nat.mul_le_mul hm hr
      omega
    exact_mod_cast (by omega : 6 ≤ m * r + 2)
  · have hle : A.ncard ≤ 4 := by
      rw [← (Set.toFinite A).cast_ncard_eq] at hA
      have hlt : A.ncard < 5 := by exact_mod_cast hA
      omega
    exact antiprismBipyramid_unbreakable_four hm hr hle u hu v hv

/-- `antiprismM1` remains connected on `Aᶜ` after deleting at most `4` vertices. -/
theorem antiprismM1_unbreakable_four {A : Set (Fin 20)} (hA : A.ncard ≤ 4)
    (u : Fin 20) (hu : u ∈ Aᶜ) (v : Fin 20) (hv : v ∈ Aᶜ) :
    (antiprismM1.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  (antiprismBipyramid_unbreakable_four (m := 9) (r := 2) (by decide) (by decide) hA u hu v hv).mono
    (comap_monotone _ antiprismJ1_le_antiprismM1)

/-- `antiprismM2` remains connected on `Aᶜ` after deleting at most `4` vertices. -/
theorem antiprismM2_unbreakable_four {A : Set (Fin 20)} (hA : A.ncard ≤ 4)
    (u : Fin 20) (hu : u ∈ Aᶜ) (v : Fin 20) (hv : v ∈ Aᶜ) :
    (antiprismM2.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  (antiprismBipyramid_unbreakable_four (m := 6) (r := 3) (by decide) (by decide) hA u hu v hv).mono
    (comap_monotone _ antiprismJ2_le_antiprismM2)

end UnbreakableFour

/-! ### 3. Equal-order apex-join rigidity and degree-count obstructions -/

section ApexJoinNonMinor

/-- If `A, B : SimpleGraph (Fin N)` have equal order, `B` has no universal vertex, and
`A ⋆ K_t ≼ B ⋆ K_t`, then `A` embeds into `B` via an injective (hence bijective) adjacency
homomorphism `ψ : Fin N → Fin N`. -/
theorem exists_injective_of_isMinor_join_completeGraph {N t : ℕ}
    {A B : SimpleGraph (Fin N)}
    (hno : ∀ x : Fin N, ∃ y : Fin N, x ≠ y ∧ ¬ B.Adj x y)
    (hmin : IsMinor (A.join (completeGraph (Fin t))) (B.join (completeGraph (Fin t)))) :
    ∃ ψ : Fin N → Fin N, Function.Injective ψ ∧ ∀ x y : Fin N, A.Adj x y → B.Adj (ψ x) (ψ y) := by
  classical
  let GA := A.join (completeGraph (Fin t))
  let GB := B.join (completeGraph (Fin t))
  obtain ⟨M, hM⟩ := (isMinor_iff _ _).mp hmin
  let φ : Fin N ⊕ Fin t → Fin N ⊕ Fin t := fun z ↦ (hM.nonempty z).some
  have hφ_mem : ∀ z, φ z ∈ M z := fun z ↦ (hM.nonempty z).some_mem
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hM.disjoint hne) (hφ_mem z₁) (heq ▸ hφ_mem z₂)
  have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
  have hM_eq : ∀ z w, w ∈ M z → w = φ z := by
    intro z w hw
    obtain ⟨z', rfl⟩ := hφ_bij.2 w
    by_cases hz : z' = z
    · rw [hz]
    · exact (Set.disjoint_left.mp (hM.disjoint hz) (hφ_mem z') hw).elim
  have hφ_adj : ∀ z₁ z₂, GA.Adj z₁ z₂ → GB.Adj (φ z₁) (φ z₂) := by
    intro z₁ z₂ hadj
    obtain ⟨x, hx, y, hy, hxy⟩ := hM.exists_adj hadj
    rwa [hM_eq z₁ x hx, hM_eq z₂ y hy] at hxy
  have hinr_img : ∀ k : Fin t, ∃ k' : Fin t, φ (Sum.inr k) = Sum.inr k' := by
    intro k
    cases hfk : φ (Sum.inr k) with
    | inr k' => exact ⟨k', rfl⟩
    | inl x =>
      obtain ⟨y, hxy, hnadj⟩ := hno x
      obtain ⟨z, hz⟩ := hφ_bij.2 (Sum.inl y)
      have hzk : z ≠ Sum.inr k := fun h ↦ by
        rw [h, hfk] at hz
        exact hxy (Sum.inl.inj hz)
      have hGA : GA.Adj (Sum.inr k) z := by
        cases z with
        | inl u => exact join_adj_inr_inl k u
        | inr k' => exact fun h ↦ hzk (congrArg Sum.inr h.symm)
      have hGB := hφ_adj (Sum.inr k) z hGA
      rw [hfk, hz] at hGB
      exact (hnadj hGB).elim
  let α : Fin t → Fin t := fun k ↦ (hinr_img k).choose
  have hα_eq : ∀ k : Fin t, φ (Sum.inr k) = Sum.inr (α k) := fun k ↦ (hinr_img k).choose_spec
  have hα_inj : Function.Injective α := fun k₁ k₂ h ↦
    Sum.inr.inj (hφ_inj ((hα_eq k₁).trans ((congrArg Sum.inr h).trans (hα_eq k₂).symm)))
  have hα_surj : Function.Surjective α := (Finite.injective_iff_bijective.mp hα_inj).2
  have hinl_img : ∀ x : Fin N, ∃ x' : Fin N, φ (Sum.inl x) = Sum.inl x' := by
    intro x
    cases hfx : φ (Sum.inl x) with
    | inl x' => exact ⟨x', rfl⟩
    | inr k' =>
      obtain ⟨k, rfl⟩ := hα_surj k'
      have heq : φ (Sum.inl x) = φ (Sum.inr k) := hfx.trans (hα_eq k).symm
      cases hφ_inj heq
  let ψ : Fin N → Fin N := fun x ↦ (hinl_img x).choose
  have hψ_eq : ∀ x : Fin N, φ (Sum.inl x) = Sum.inl (ψ x) := fun x ↦ (hinl_img x).choose_spec
  have hψ_inj : Function.Injective ψ := fun x₁ x₂ h ↦
    Sum.inl.inj (hφ_inj ((hψ_eq x₁).trans ((congrArg Sum.inl h).trans (hψ_eq x₂).symm)))
  refine ⟨ψ, hψ_inj, fun x y hadj ↦ ?_⟩
  have hGB := hφ_adj (Sum.inl x) (Sum.inl y) hadj
  rwa [hψ_eq x, hψ_eq y] at hGB

private lemma degree_le_of_injective_hom {N : ℕ} {A B : SimpleGraph (Fin N)}
    [DecidableRel A.Adj] [DecidableRel B.Adj] {ψ : Fin N → Fin N} (hψ : Function.Injective ψ)
    (hadj : ∀ x y : Fin N, A.Adj x y → B.Adj (ψ x) (ψ y)) (x : Fin N) :
    A.degree x ≤ B.degree (ψ x) := by
  rw [← A.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have hsub : (A.neighborFinset x).map ⟨ψ, hψ⟩ ⊆ B.neighborFinset (ψ x) := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact (B.mem_neighborFinset _ _).mpr (hadj x y ((A.mem_neighborFinset x y).mp hy))
  simpa using Finset.card_le_card hsub

/-- For every `t : ℕ`, `antiprismJ1 ⋆ K_t` is not a minor of `antiprismM2 ⋆ K_t` (`J₁` has maximum
degree `9` at vertex `0`, whereas every vertex of `M₂` has degree at most `7`). -/
theorem not_isMinor_antiprismJ1_join_antiprismM2 (t : ℕ) :
    ¬ IsMinor (antiprismJ1.join (completeGraph (Fin t)))
        (antiprismM2.join (completeGraph (Fin t))) := by
  intro hmin
  have hno : ∀ x : Fin 20, ∃ y : Fin 20, x ≠ y ∧ ¬ antiprismM2.Adj x y := by
    decide
  obtain ⟨ψ, hψ, hadj⟩ := exists_injective_of_isMinor_join_completeGraph hno hmin
  have hdeg0 : antiprismJ1.degree 0 = 9 := by
    decide
  have hdeg_le : ∀ z : Fin 20, antiprismM2.degree z ≤ 7 := by
    decide
  have h1 := degree_le_of_injective_hom hψ hadj 0
  have h2 := hdeg_le (ψ 0)
  omega

/-- For every `t : ℕ`, `antiprismJ2 ⋆ K_t` is not a minor of `antiprismM1 ⋆ K_t` (`J₂` has `8`
vertices of degree at least `6`, whereas `M₁` has only `4`). -/
theorem not_isMinor_antiprismJ2_join_antiprismM1 (t : ℕ) :
    ¬ IsMinor (antiprismJ2.join (completeGraph (Fin t)))
        (antiprismM1.join (completeGraph (Fin t))) := by
  intro hmin
  have hno : ∀ x : Fin 20, ∃ y : Fin 20, x ≠ y ∧ ¬ antiprismM1.Adj x y := by
    decide
  obtain ⟨ψ, hψ, hadj⟩ := exists_injective_of_isMinor_join_completeGraph hno hmin
  let S : Finset (Fin 20) := Finset.univ.filter fun x ↦ 6 ≤ antiprismJ2.degree x
  let T : Finset (Fin 20) := Finset.univ.filter fun z ↦ 6 ≤ antiprismM1.degree z
  have hsub : S.map ⟨ψ, hψ⟩ ⊆ T := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hx6 : 6 ≤ antiprismJ2.degree x := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hx6.trans (degree_le_of_injective_hom hψ hadj x)⟩
  have hcardS : S.card = 8 := by
    decide
  have hcardT : T.card = 4 := by
    decide
  have hle : S.card ≤ T.card := by
    simpa using Finset.card_le_card hsub
  omega

end ApexJoinNonMinor

end SimpleGraph
