module

public import PaperLib.Combinatorics.SimpleGraph.MetricDistance.IntLattice
public import PaperLib.NumberTheory.SumTwoSquares.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Connected-Component Decomposition of Planar Integer-Lattice Distance Graphs

This module establishes the connected-component structure and exact component counts of planar
integer-lattice distance graphs `PaperLib.SimpleGraph.intSqDistGraphTwo r` and
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)`,
under standard Lean axioms:

1. **Connectivity of the `1 mod 4` core**: when `0 < s` and every prime factor of `s` is
   congruent to `1` modulo `4`, `PaperLib.SimpleGraph.intSqDistGraphTwo s` and
   `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt s)`
   are connected (hence have `1` connected component).
2. **General connected-component decomposition and component count**: for every positive integer
   `r = a ^ 2 + b ^ 2` (`a, b : ℤ`), every connected component of
   `PaperLib.SimpleGraph.intSqDistGraphTwo r` and
   `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)`
   is isomorphic as an induced subgraph to the corresponding graph at `r.splitTwoSqPart`, and the
   number of connected components equals `r / r.splitTwoSqPart`.
3. **Concrete specializations**: explicit component count `2` for the planar distance-`√2` lattice
   graph
   `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt 2)`.

## Main definitions

No new definitions are introduced in this module; all results are theorems about existing planar
integer-lattice distance graphs and two-square decompositions.

## Main results

- `PaperLib.Nat.div_splitTwoSqPart_pos`
- `PaperLib.SimpleGraph.intSqDistGraphTwo.connected_of_mod_four_eq_one`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.card_connectedComponent_of_mod_four_eq_one`
- `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.connected_of_mod_four_eq_one`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.card_connectedComponent_of_mod_four_eq_one`
- `PaperLib.SimpleGraph.intSqDistGraphTwo.card_connectedComponent_eq`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.card_connectedComponent_pos`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.connectedComponentSubgraphIso_splitTwoSqPart`,
  `PaperLib.SimpleGraph.intSqDistGraphTwo.card_connectedComponent_two`
- `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.card_connectedComponent_eq`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.card_connectedComponent_pos`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.connectedComponentSubgraphIso_splitTwoSqPart`,
  `PaperLib.SimpleGraph.metricDistGraphIntLatticeTwo.card_connectedComponent_two`

## References

- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  DOI: `10.1007/978-1-4613-0039-7`.
- P. Brass, W. O. J. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  DOI: `10.1007/0-387-29929-7`.
- P. Erdős, *On Sets of Distances of n Points*, Amer. Math. Monthly **53**(5) (1946), 248–250,
  DOI: `10.2307/2305092`.
- S. Klavžar and G. Rus, *The general position number of integer lattices*, Appl. Math. Comput.
  **390** (2021), 125664, DOI: `10.1016/j.amc.2020.125664`.
-/

public section

namespace PaperLib

namespace Nat

/-- For any positive natural number `r`, `r / r.splitTwoSqPart` is positive. -/
theorem div_splitTwoSqPart_pos {r : ℕ} (hr : 0 < r) : 0 < r / r.splitTwoSqPart := by
  have hdiv : r / r.splitTwoSqPart = r.inertTwoSqPart :=
    _root_.Nat.div_eq_of_eq_mul_left (_root_.Nat.splitTwoSqPart_pos hr)
      (_root_.Nat.inertTwoSqPart_mul_splitTwoSqPart hr).symm
  rw [hdiv]
  exact _root_.Nat.inertTwoSqPart_pos hr

end Nat

namespace SimpleGraph

open _root_.SimpleGraph

namespace intSqDistGraphTwo

/-! ### Connectivity of the `1 mod 4` core -/

private lemma connected_of_reachable {V : Type*} {G : SimpleGraph V} (v₀ : V)
    (h : ∀ v, G.Reachable v₀ v) : G.Connected :=
  { preconnected := fun u v ↦ (h u).symm.trans (h v)
    nonempty := ⟨v₀⟩ }

private lemma reachable_add_step {s : ℕ} (hs : 0 < s) (v : ℤ × ℤ) (dx dy : ℤ)
    (hstep : dx ^ 2 + dy ^ 2 = (s : ℤ)) :
    (intSqDistGraphTwo s).Reachable v (v.1 + dx, v.2 + dy) := by
  refine Adj.reachable ((intSqDistGraphTwo_adj_of_pos hs).mpr ?_)
  linear_combination hstep

private lemma reachable_add_nat_smul {s : ℕ} (hs : 0 < s) (v : ℤ × ℤ) (dx dy : ℤ)
    (hstep : dx ^ 2 + dy ^ 2 = (s : ℤ)) (n : ℕ) :
    (intSqDistGraphTwo s).Reachable v (v.1 + n * dx, v.2 + n * dy) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hnext := reachable_add_step hs (v.1 + n * dx, v.2 + n * dy) dx dy hstep
    have heq :
        ((v.1 + (n : ℤ) * dx) + dx, (v.2 + (n : ℤ) * dy) + dy) =
          (v.1 + ((n + 1 : ℕ) : ℤ) * dx, v.2 + ((n + 1 : ℕ) : ℤ) * dy) := by
      ext <;> push_cast <;> ring
    exact ih.trans (heq ▸ hnext)

private lemma reachable_add_int_smul {s : ℕ} (hs : 0 < s) (v : ℤ × ℤ) (dx dy : ℤ)
    (hstep : dx ^ 2 + dy ^ 2 = (s : ℤ)) (m : ℤ) :
    (intSqDistGraphTwo s).Reachable v (v.1 + m * dx, v.2 + m * dy) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact reachable_add_nat_smul hs v dx dy hstep n
  · have hneg : (-dx) ^ 2 + (-dy) ^ 2 = (s : ℤ) := by linear_combination hstep
    have hreach := reachable_add_nat_smul hs v (-dx) (-dy) hneg n
    have heq :
        (v.1 + (n : ℤ) * (-dx), v.2 + (n : ℤ) * (-dy)) =
          (v.1 + (-(n : ℤ)) * dx, v.2 + (-(n : ℤ)) * dy) := by
      ext <;> ring
    exact heq ▸ hreach

private lemma reachable_shift_two_fst {s : ℕ} (hs : 0 < s) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (s : ℤ)) (hcop : Int.gcd a b = 1) (v : ℤ × ℤ) (k : ℤ) :
    (intSqDistGraphTwo s).Reachable v (v.1 + 2 * k, v.2) := by
  let u : ℤ := Int.gcdA a b
  let w : ℤ := Int.gcdB a b
  have hbez : a * u + b * w = 1 := by
    have hg := Int.gcd_eq_gcd_ab a b
    rw [hcop] at hg
    exact hg.symm
  have hab2 : a ^ 2 + (-b) ^ 2 = (s : ℤ) := by linear_combination hab
  have hba1 : b ^ 2 + a ^ 2 = (s : ℤ) := by linear_combination hab
  have hba2 : b ^ 2 + (-a) ^ 2 = (s : ℤ) := by linear_combination hab
  have r1 := reachable_add_int_smul hs v a b hab (k * u)
  have r2 := reachable_add_int_smul hs (v.1 + (k * u) * a, v.2 + (k * u) * b) a (-b) hab2 (k * u)
  have r3 := reachable_add_int_smul hs
    ((v.1 + (k * u) * a) + (k * u) * a, (v.2 + (k * u) * b) + (k * u) * (-b)) b a hba1 (k * w)
  have r4 := reachable_add_int_smul hs
    (((v.1 + (k * u) * a) + (k * u) * a) + (k * w) * b,
      ((v.2 + (k * u) * b) + (k * u) * (-b)) + (k * w) * a)
    b (-a) hba2 (k * w)
  have heq :
      ((((v.1 + (k * u) * a) + (k * u) * a) + (k * w) * b) + (k * w) * b,
        (((v.2 + (k * u) * b) + (k * u) * (-b)) + (k * w) * a) + (k * w) * (-a)) =
        (v.1 + 2 * k, v.2) := by
    ext
    · calc
        (((v.1 + (k * u) * a) + (k * u) * a) + (k * w) * b) + (k * w) * b
            = v.1 + 2 * k * (a * u + b * w) := by ring
        _ = v.1 + 2 * k * 1 := by rw [hbez]
        _ = v.1 + 2 * k := by ring
    · ring
  exact heq ▸ (((r1.trans r2).trans r3).trans r4)

private lemma reachable_shift_two_snd {s : ℕ} (hs : 0 < s) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (s : ℤ)) (hcop : Int.gcd a b = 1) (v : ℤ × ℤ) (k : ℤ) :
    (intSqDistGraphTwo s).Reachable v (v.1, v.2 + 2 * k) := by
  let u : ℤ := Int.gcdA a b
  let w : ℤ := Int.gcdB a b
  have hbez : a * u + b * w = 1 := by
    have hg := Int.gcd_eq_gcd_ab a b
    rw [hcop] at hg
    exact hg.symm
  have hab2 : a ^ 2 + (-b) ^ 2 = (s : ℤ) := by linear_combination hab
  have hba1 : b ^ 2 + a ^ 2 = (s : ℤ) := by linear_combination hab
  have hba2 : b ^ 2 + (-a) ^ 2 = (s : ℤ) := by linear_combination hab
  have r1 := reachable_add_int_smul hs v a b hab (k * w)
  have r2 := reachable_add_int_smul hs
    (v.1 + (k * w) * a, v.2 + (k * w) * b) a (-b) hab2 (-(k * w))
  have r3 := reachable_add_int_smul hs
    ((v.1 + (k * w) * a) + (-(k * w)) * a, (v.2 + (k * w) * b) + (-(k * w)) * (-b))
    b a hba1 (k * u)
  have r4 := reachable_add_int_smul hs
    (((v.1 + (k * w) * a) + (-(k * w)) * a) + (k * u) * b,
      ((v.2 + (k * w) * b) + (-(k * w)) * (-b)) + (k * u) * a)
    b (-a) hba2 (-(k * u))
  have heq :
      ((((v.1 + (k * w) * a) + (-(k * w)) * a) + (k * u) * b) + (-(k * u)) * b,
        (((v.2 + (k * w) * b) + (-(k * w)) * (-b)) + (k * u) * a) + (-(k * u)) * (-a)) =
        (v.1, v.2 + 2 * k) := by
    ext
    · ring
    · calc
        (((v.2 + (k * w) * b) + (-(k * w)) * (-b)) + (k * u) * a) + (-(k * u)) * (-a)
            = v.2 + 2 * k * (a * u + b * w) := by ring
        _ = v.2 + 2 * k * 1 := by rw [hbez]
        _ = v.2 + 2 * k := by ring
  exact heq ▸ (((r1.trans r2).trans r3).trans r4)

private lemma reachable_shift_two {s : ℕ} (hs : 0 < s) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (s : ℤ)) (hcop : Int.gcd a b = 1) (v : ℤ × ℤ) (k₁ k₂ : ℤ) :
    (intSqDistGraphTwo s).Reachable v (v.1 + 2 * k₁, v.2 + 2 * k₂) :=
  (reachable_shift_two_fst hs hab hcop v k₁).trans
    (reachable_shift_two_snd hs hab hcop (v.1 + 2 * k₁, v.2) k₂)

/-- If `0 < s` and every prime factor of `s` is congruent to `1` modulo `4`, then
`PaperLib.SimpleGraph.intSqDistGraphTwo s` is connected. -/
theorem connected_of_mod_four_eq_one {s : ℕ} (hs : 0 < s)
    (hmod : ∀ p ∈ s.primeFactors, p % 4 = 1) :
    (intSqDistGraphTwo s).Connected := by
  have h2ndvd : ¬ 2 ∣ s := by
    intro hdvd
    have hmem : 2 ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hs.ne'⟩
    have h1 := hmod 2 hmem
    omega
  have hv2 : padicValNat 2 s ≤ 1 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd h2ndvd]
    exact zero_le_one
  have h3 : ∀ q ∈ s.primeFactors, q % 4 ≠ 3 := fun q hq ↦ by
    rw [hmod q hq]
    decide
  obtain ⟨a₀, b₀, hab₀, hcop₀⟩ := Nat.exists_sq_add_sq_coprime_of_padicValNat_le_one hs hv2 h3
  obtain ⟨a, b, hab, hcop, ha1, hb0⟩ :
      ∃ a b : ℤ, a ^ 2 + b ^ 2 = (s : ℤ) ∧ Int.gcd a b = 1 ∧ a % 2 = 1 ∧ b % 2 = 0 := by
    have hab₀' : (a₀ : ℤ) ^ 2 + (b₀ : ℤ) ^ 2 = (s : ℤ) := by
      exact_mod_cast hab₀.symm
    have hcop₀' : Int.gcd (a₀ : ℤ) (b₀ : ℤ) = 1 := by
      simpa [Int.gcd_def] using hcop₀.gcd_eq_one
    have hs_odd : (s : ℤ) % 2 = 1 := by omega
    have hsq_mod : ∀ z : ℤ, z ^ 2 % 2 = z % 2 := fun z ↦ by
      rcases Int.even_or_odd' z with ⟨k, rfl | rfl⟩
      · have h2k : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
        omega
      · have h2k : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
        omega
    have hab_par :
        ((a₀ : ℤ) % 2 = 1 ∧ (b₀ : ℤ) % 2 = 0) ∨ ((a₀ : ℤ) % 2 = 0 ∧ (b₀ : ℤ) % 2 = 1) := by
      have ha2 := hsq_mod (a₀ : ℤ)
      have hb2 := hsq_mod (b₀ : ℤ)
      omega
    rcases hab_par with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
    · exact ⟨(a₀ : ℤ), (b₀ : ℤ), hab₀', hcop₀', ha1, hb0⟩
    · refine ⟨(b₀ : ℤ), (a₀ : ℤ), by linear_combination hab₀', ?_, hb1, ha0⟩
      simpa [Int.gcd_def] using (Nat.gcd_comm b₀ a₀).trans hcop₀.gcd_eq_one
  have h10 : (intSqDistGraphTwo s).Reachable (0, 0) (a, b) := by
    simpa using reachable_add_step hs (0, 0) a b hab
  have h01 : (intSqDistGraphTwo s).Reachable (0, 0) (b, a) := by
    simpa using reachable_add_step hs (0, 0) b a (by linear_combination hab)
  have h11 : (intSqDistGraphTwo s).Reachable (0, 0) (a + b, b + a) :=
    h10.trans (reachable_add_step hs (a, b) b a (by linear_combination hab))
  refine connected_of_reachable (0, 0) fun ⟨x, y⟩ ↦ ?_
  have hx01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy01 : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx01 with hx | hx <;> rcases hy01 with hy | hy
  · have hxy : (x, y) = ((0 : ℤ) + 2 * (x / 2), (0 : ℤ) + 2 * (y / 2)) := by
      ext <;> omega
    exact hxy ▸ reachable_shift_two hs hab hcop (0, 0) (x / 2) (y / 2)
  · have hxy : (x, y) = (b + 2 * ((x - b) / 2), a + 2 * ((y - a) / 2)) := by
      ext <;> omega
    exact h01.trans (hxy ▸ reachable_shift_two hs hab hcop (b, a) ((x - b) / 2) ((y - a) / 2))
  · have hxy : (x, y) = (a + 2 * ((x - a) / 2), b + 2 * ((y - b) / 2)) := by
      ext <;> omega
    exact h10.trans (hxy ▸ reachable_shift_two hs hab hcop (a, b) ((x - a) / 2) ((y - b) / 2))
  · have hxy :
        (x, y) = ((a + b) + 2 * ((x - (a + b)) / 2), (b + a) + 2 * ((y - (b + a)) / 2)) := by
      ext <;> omega
    exact h11.trans
      (hxy ▸ reachable_shift_two hs hab hcop (a + b, b + a)
        ((x - (a + b)) / 2) ((y - (b + a)) / 2))

/-- If `0 < s` and every prime factor of `s` is congruent to `1` modulo `4`, then
`PaperLib.SimpleGraph.intSqDistGraphTwo s` has `1` connected component. -/
theorem card_connectedComponent_of_mod_four_eq_one {s : ℕ} (hs : 0 < s)
    (hmod : ∀ p ∈ s.primeFactors, p % 4 = 1) :
    Nat.card (intSqDistGraphTwo s).ConnectedComponent = 1 := by
  have hconn := connected_of_mod_four_eq_one hs hmod
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c₁ c₂ ↦ ?_⟩,
    ⟨(intSqDistGraphTwo s).connectedComponentMk (0, 0)⟩⟩
  induction c₁ using Quot.inductionOn
  induction c₂ using Quot.inductionOn
  exact Quot.sound (hconn.preconnected _ _)

/-! ### General connected-component decomposition and component count -/

private lemma card_connectedComponent_of_surj {r : ℕ} {Q : Type*} [Fintype Q]
    (q : ℤ × ℤ → Q) (hq_surj : Function.Surjective q)
    (hq_iff : ∀ x y : ℤ × ℤ, (intSqDistGraphTwo r).Reachable x y ↔ q x = q y) :
    Nat.card (intSqDistGraphTwo r).ConnectedComponent = Fintype.card Q := by
  let e : (intSqDistGraphTwo r).ConnectedComponent ≃ Q :=
    { toFun := Quot.lift q (fun x y h ↦ (hq_iff x y).mp h)
      invFun := fun b ↦ (intSqDistGraphTwo r).connectedComponentMk (Function.surjInv hq_surj b)
      left_inv := fun c ↦ by
        induction c using Quot.inductionOn with
        | h x =>
          exact Quot.sound ((hq_iff _ x).mpr (Function.surjInv_eq hq_surj (q x)))
      right_inv := fun b ↦ Function.surjInv_eq hq_surj b }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

private lemma component_iso_of_affine {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (c : (intSqDistGraphTwo r).ConnectedComponent)
    (f : ℤ × ℤ → ℤ × ℤ) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v : ℤ × ℤ,
      ((f u).1 - (f v).1) ^ 2 + ((f u).2 - (f v).2) ^ 2 = (r : ℤ) ↔
        (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = (s : ℤ))
    (hf_reach : ∀ w : ℤ × ℤ,
      (intSqDistGraphTwo r).Reachable (f (0, 0)) w ↔ ∃ u : ℤ × ℤ, w = f u)
    (hc : (intSqDistGraphTwo r).connectedComponentMk (f (0, 0)) = c) :
    Nonempty
      ((intSqDistGraphTwo r).induce {w | (intSqDistGraphTwo r).connectedComponentMk w = c} ≃g
        intSqDistGraphTwo s) := by
  classical
  have hmem_fu : ∀ u : ℤ × ℤ, (intSqDistGraphTwo r).connectedComponentMk (f u) = c := by
    intro u
    exact (Quot.sound ((hf_reach (f u)).mpr ⟨u, rfl⟩)).symm.trans hc
  have hex_w :
      ∀ w : {w | (intSqDistGraphTwo r).connectedComponentMk w = c}, ∃ u : ℤ × ℤ, w.1 = f u := by
    intro w
    have hreach : (intSqDistGraphTwo r).Reachable (f (0, 0)) w.1 :=
      (ConnectedComponent.eq.mp (w.2.trans hc.symm)).symm
    exact (hf_reach w.1).mp hreach
  let φ : intSqDistGraphTwo s ≃g
      (intSqDistGraphTwo r).induce {w | (intSqDistGraphTwo r).connectedComponentMk w = c} :=
    { toFun := fun u ↦ ⟨f u, hmem_fu u⟩
      invFun := fun w ↦ Classical.choose (hex_w w)
      left_inv := fun u ↦ hf_inj (Classical.choose_spec (hex_w ⟨f u, hmem_fu u⟩)).symm
      right_inv := fun w ↦ Subtype.ext (Classical.choose_spec (hex_w w)).symm
      map_rel_iff' := by
        intro u v
        simp only [induce_adj, intSqDistGraphTwo_adj_of_pos hr, intSqDistGraphTwo_adj_of_pos hs]
        exact hf_adj u v }
  exact ⟨φ.symm⟩

private lemma reachable_of_hom_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hG : G.Connected) (u v : V) : H.Reachable (φ u) (φ v) :=
  (hG.preconnected u v).map φ

private lemma reach_iff_even_case {r : ℕ} (hr : 0 < r)
    (h2 : Even (padicValNat 2 r))
    (h3 : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r))
    (x y : ℤ × ℤ) :
    (intSqDistGraphTwo r).Reachable x y ↔
      (r.halfInertTwoSqPart : ℤ) ∣ (y.1 - x.1) ∧
        (r.halfInertTwoSqPart : ℤ) ∣ (y.2 - x.2) := by
  set h : ℕ := r.halfInertTwoSqPart
  set s : ℕ := r.splitTwoSqPart
  have hh_pos : 0 < h := Nat.halfInertTwoSqPart_pos hr
  have hs_pos : 0 < s := Nat.splitTwoSqPart_pos hr
  have hr_eq : (r : ℤ) = (h : ℤ) ^ 2 * (s : ℤ) := by
    have hnat : r = h ^ 2 * s := by
      rw [← Nat.inertTwoSqPart_eq_sq_of_even h2 h3]
      exact (Nat.inertTwoSqPart_mul_splitTwoSqPart hr).symm
    exact_mod_cast hnat
  constructor
  · intro hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil =>
      simp
    | @cons a b c hadj w' ih =>
      have hadj' : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = (r : ℤ) := by
        rw [sub_sq_comm b.1 a.1, sub_sq_comm b.2 a.2]
        exact (intSqDistGraphTwo_adj_of_pos hr).mp hadj
      have hgcd : h ∣ Int.gcd (b.1 - a.1) (b.2 - a.2) :=
        Int.halfInertTwoSqPart_dvd_gcd hr hadj'.symm
      have ha1 : (h : ℤ) ∣ (b.1 - a.1) :=
        dvd_trans (Int.ofNat_dvd.mpr hgcd) (Int.gcd_dvd_left _ _)
      have ha2 : (h : ℤ) ∣ (b.2 - a.2) :=
        dvd_trans (Int.ofNat_dvd.mpr hgcd) (Int.gcd_dvd_right _ _)
      have heq1 : c.1 - a.1 = (b.1 - a.1) + (c.1 - b.1) := by ring
      have heq2 : c.2 - a.2 = (b.2 - a.2) + (c.2 - b.2) := by ring
      exact ⟨heq1 ▸ dvd_add ha1 ih.1, heq2 ▸ dvd_add ha2 ih.2⟩
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    have hs_conn : (intSqDistGraphTwo s).Connected :=
      connected_of_mod_four_eq_one hs_pos
        (fun p hp ↦ Nat.mod_four_eq_one_of_mem_primeFactors_splitTwoSqPart hp)
    let φ : intSqDistGraphTwo s →g intSqDistGraphTwo r :=
      { toFun := fun u ↦ (x.1 + (h : ℤ) * u.1, x.2 + (h : ℤ) * u.2)
        map_rel' := by
          intro u v huv
          rw [intSqDistGraphTwo_adj_of_pos hr]
          have huv' := (intSqDistGraphTwo_adj_of_pos hs_pos).mp huv
          calc
            ((x.1 + (h : ℤ) * u.1) - (x.1 + (h : ℤ) * v.1)) ^ 2 +
                ((x.2 + (h : ℤ) * u.2) - (x.2 + (h : ℤ) * v.2)) ^ 2
                = (h : ℤ) ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by ring
            _ = (h : ℤ) ^ 2 * (s : ℤ) := by rw [huv']
            _ = (r : ℤ) := hr_eq.symm }
    have hreach := reachable_of_hom_connected φ hs_conn (0, 0) (u₁, u₂)
    have h0 : φ (0, 0) = x := by ext <;> simp [φ]
    have h1 : φ (u₁, u₂) = y := by
      change (x.1 + (h : ℤ) * u₁, x.2 + (h : ℤ) * u₂) = y
      ext
      · linear_combination -hu₁
      · linear_combination -hu₂
    exact h0 ▸ h1 ▸ hreach

private lemma reach_iff_odd_case {r : ℕ} (hr : 0 < r)
    (h2 : Odd (padicValNat 2 r))
    (h3 : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r))
    (x y : ℤ × ℤ) :
    (intSqDistGraphTwo r).Reachable x y ↔
      (r.halfInertTwoSqPart : ℤ) ∣ (y.1 - x.1) ∧
        (2 * (r.halfInertTwoSqPart : ℤ)) ∣ ((y.1 + y.2) - (x.1 + x.2)) := by
  set h : ℕ := r.halfInertTwoSqPart
  set s : ℕ := r.splitTwoSqPart
  have hh_pos : 0 < h := Nat.halfInertTwoSqPart_pos hr
  have hs_pos : 0 < s := Nat.splitTwoSqPart_pos hr
  have hh_ne : (h : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
  have hr_eq : (r : ℤ) = 2 * (h : ℤ) ^ 2 * (s : ℤ) := by
    have hnat : r = 2 * h ^ 2 * s := by
      rw [← Nat.inertTwoSqPart_eq_two_mul_sq_of_odd h2 h3]
      exact (Nat.inertTwoSqPart_mul_splitTwoSqPart hr).symm
    exact_mod_cast hnat
  constructor
  · intro hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil =>
      simp
    | @cons p q z hadj w' ih =>
      have hadj' : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = (r : ℤ) := by
        rw [sub_sq_comm q.1 p.1, sub_sq_comm q.2 p.2]
        exact (intSqDistGraphTwo_adj_of_pos hr).mp hadj
      have hgcd : h ∣ Int.gcd (q.1 - p.1) (q.2 - p.2) :=
        Int.halfInertTwoSqPart_dvd_gcd hr hadj'.symm
      obtain ⟨a, ha⟩ : (h : ℤ) ∣ (q.1 - p.1) :=
        dvd_trans (Int.ofNat_dvd.mpr hgcd) (Int.gcd_dvd_left _ _)
      obtain ⟨b, hb⟩ : (h : ℤ) ∣ (q.2 - p.2) :=
        dvd_trans (Int.ofNat_dvd.mpr hgcd) (Int.gcd_dvd_right _ _)
      have hab_sq : a ^ 2 + b ^ 2 = 2 * (s : ℤ) := by
        have hmul : (h : ℤ) ^ 2 * (a ^ 2 + b ^ 2) = (h : ℤ) ^ 2 * (2 * (s : ℤ)) := by
          calc
            (h : ℤ) ^ 2 * (a ^ 2 + b ^ 2)
                = ((h : ℤ) * a) ^ 2 + ((h : ℤ) * b) ^ 2 := by ring
            _ = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by rw [← ha, ← hb]
            _ = (r : ℤ) := hadj'
            _ = (h : ℤ) ^ 2 * (2 * (s : ℤ)) := by linear_combination hr_eq
        exact mul_left_cancel₀ (pow_ne_zero 2 hh_ne) hmul
      have h2ab : (2 : ℤ) ∣ a + b := by
        rcases Int.even_or_odd' (a + b) with ⟨k, hk | hk⟩
        · exact ⟨k, hk⟩
        · exfalso
          have hsq2 : 2 * (2 * k ^ 2 + 2 * k) + 1 = 2 * ((s : ℤ) + a * b) := by
            linear_combination hab_sq - (a + b + 2 * k + 1) * hk
          omega
      obtain ⟨k, hk⟩ := h2ab
      have hpq_sum : (2 * (h : ℤ)) ∣ ((q.1 + q.2) - (p.1 + p.2)) := by
        refine ⟨k, ?_⟩
        calc
          (q.1 + q.2) - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) := by ring
          _ = (h : ℤ) * (a + b) := by rw [ha, hb]; ring
          _ = (h : ℤ) * (2 * k) := by rw [hk]
          _ = 2 * (h : ℤ) * k := by ring
      have heq1 : z.1 - p.1 = (q.1 - p.1) + (z.1 - q.1) := by ring
      have heq2 : (z.1 + z.2) - (p.1 + p.2) =
          ((q.1 + q.2) - (p.1 + p.2)) + ((z.1 + z.2) - (q.1 + q.2)) := by ring
      exact ⟨heq1 ▸ dvd_add ⟨a, ha⟩ ih.1, heq2 ▸ dvd_add hpq_sum ih.2⟩
  · rintro ⟨⟨a, ha⟩, ⟨k, hk⟩⟩
    have hs_conn : (intSqDistGraphTwo s).Connected :=
      connected_of_mod_four_eq_one hs_pos
        (fun p hp ↦ Nat.mod_four_eq_one_of_mem_primeFactors_splitTwoSqPart hp)
    let φ : intSqDistGraphTwo s →g intSqDistGraphTwo r :=
      { toFun := fun u ↦ (x.1 + (h : ℤ) * (u.1 - u.2), x.2 + (h : ℤ) * (u.1 + u.2))
        map_rel' := by
          intro u v huv
          rw [intSqDistGraphTwo_adj_of_pos hr]
          have huv' := (intSqDistGraphTwo_adj_of_pos hs_pos).mp huv
          calc
            ((x.1 + (h : ℤ) * (u.1 - u.2)) - (x.1 + (h : ℤ) * (v.1 - v.2))) ^ 2 +
                ((x.2 + (h : ℤ) * (u.1 + u.2)) - (x.2 + (h : ℤ) * (v.1 + v.2))) ^ 2
                = 2 * (h : ℤ) ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by ring
            _ = 2 * (h : ℤ) ^ 2 * (s : ℤ) := by rw [huv']
            _ = (r : ℤ) := hr_eq.symm }
    have hreach := reachable_of_hom_connected φ hs_conn (0, 0) (k, k - a)
    have h0 : φ (0, 0) = x := by ext <;> simp [φ]
    have h1 : φ (k, k - a) = y := by
      change (x.1 + (h : ℤ) * (k - (k - a)), x.2 + (h : ℤ) * (k + (k - a))) = y
      ext
      · linear_combination -ha
      · linear_combination ha - hk
    exact h0 ▸ h1 ▸ hreach

/-- For any positive integer `r` representable as a sum of two integer squares, the number of
connected components of `PaperLib.SimpleGraph.intSqDistGraphTwo r` equals
`r / r.splitTwoSqPart`. -/
theorem card_connectedComponent_eq {r : ℕ} (hr : 0 < r)
    (hsq : ∃ a b : ℤ, (r : ℤ) = a ^ 2 + b ^ 2) :
    Nat.card (intSqDistGraphTwo r).ConnectedComponent = r / r.splitTwoSqPart := by
  have h3 : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r) := by
    have h := (Int.eq_sq_add_sq_iff.mp hsq).2
    simpa using h
  set h : ℕ := r.halfInertTwoSqPart
  set s : ℕ := r.splitTwoSqPart
  have hh_pos : 0 < h := Nat.halfInertTwoSqPart_pos hr
  have hs_pos : 0 < s := Nat.splitTwoSqPart_pos hr
  have hr_div : r / s = r.inertTwoSqPart :=
    Nat.div_eq_of_eq_mul_left hs_pos (Nat.inertTwoSqPart_mul_splitTwoSqPart hr).symm
  rw [hr_div]
  have hne_h : NeZero h := ⟨hh_pos.ne'⟩
  rcases Nat.even_or_odd (padicValNat 2 r) with h2 | h2
  · rw [Nat.inertTwoSqPart_eq_sq_of_even h2 h3]
    let q : ℤ × ℤ → ZMod h × ZMod h := fun x ↦ ((x.1 : ZMod h), (x.2 : ZMod h))
    have hq_surj : Function.Surjective q := by
      rintro ⟨a, b⟩
      refine ⟨((a.val : ℤ), (b.val : ℤ)), ?_⟩
      ext <;> simp [q]
    have hq_iff : ∀ x y : ℤ × ℤ, (intSqDistGraphTwo r).Reachable x y ↔ q x = q y := by
      intro x y
      rw [reach_iff_even_case hr h2 h3 x y]
      simp only [q, Prod.ext_iff, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      rfl
    rw [card_connectedComponent_of_surj q hq_surj hq_iff, Fintype.card_prod, ZMod.card, sq]
  · rw [Nat.inertTwoSqPart_eq_two_mul_sq_of_odd h2 h3]
    have hne_2h : NeZero (2 * h) := ⟨Nat.mul_ne_zero two_ne_zero hh_pos.ne'⟩
    let q : ℤ × ℤ → ZMod h × ZMod (2 * h) :=
      fun x ↦ ((x.1 : ZMod h), ((x.1 + x.2 : ℤ) : ZMod (2 * h)))
    have hq_surj : Function.Surjective q := by
      rintro ⟨a, b⟩
      refine ⟨((a.val : ℤ), (b.val : ℤ) - (a.val : ℤ)), ?_⟩
      ext
      · simp [q]
      · simp only [q, add_sub_cancel]
        simp
    have hq_iff : ∀ x y : ℤ × ℤ, (intSqDistGraphTwo r).Reachable x y ↔ q x = q y := by
      intro x y
      rw [reach_iff_odd_case hr h2 h3 x y]
      simp only [q, Prod.ext_iff, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      push_cast
      rfl
    rw [card_connectedComponent_of_surj q hq_surj hq_iff, Fintype.card_prod, ZMod.card, ZMod.card]
    ring

/-- For any positive integer `r` representable as a sum of two integer squares, the number of
connected components of `PaperLib.SimpleGraph.intSqDistGraphTwo r` is positive. -/
theorem card_connectedComponent_pos {r : ℕ} (hr : 0 < r)
    (hsq : ∃ a b : ℤ, (r : ℤ) = a ^ 2 + b ^ 2) :
    0 < Nat.card (intSqDistGraphTwo r).ConnectedComponent := by
  rw [card_connectedComponent_eq hr hsq]
  exact Nat.div_splitTwoSqPart_pos hr

/-- For any positive integer `r` representable as a sum of two integer squares, every connected
component of `PaperLib.SimpleGraph.intSqDistGraphTwo r` induces a subgraph isomorphic to
`PaperLib.SimpleGraph.intSqDistGraphTwo r.splitTwoSqPart`. -/
theorem connectedComponentSubgraphIso_splitTwoSqPart {r : ℕ} (hr : 0 < r)
    (hsq : ∃ a b : ℤ, (r : ℤ) = a ^ 2 + b ^ 2)
    (c : (intSqDistGraphTwo r).ConnectedComponent) :
    Nonempty
      ((intSqDistGraphTwo r).induce {v | (intSqDistGraphTwo r).connectedComponentMk v = c} ≃g
        intSqDistGraphTwo r.splitTwoSqPart) := by
  obtain ⟨x, hx⟩ := Quot.exists_rep c
  have h3 : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r) := by
    have h := (Int.eq_sq_add_sq_iff.mp hsq).2
    simpa using h
  set h : ℕ := r.halfInertTwoSqPart
  set s : ℕ := r.splitTwoSqPart
  have hh_pos : 0 < h := Nat.halfInertTwoSqPart_pos hr
  have hs_pos : 0 < s := Nat.splitTwoSqPart_pos hr
  have hh_ne : (h : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
  rcases Nat.even_or_odd (padicValNat 2 r) with h2 | h2
  · have hr_eq : (r : ℤ) = (h : ℤ) ^ 2 * (s : ℤ) := by
      have hnat : r = h ^ 2 * s := by
        rw [← Nat.inertTwoSqPart_eq_sq_of_even h2 h3]
        exact (Nat.inertTwoSqPart_mul_splitTwoSqPart hr).symm
      exact_mod_cast hnat
    let f : ℤ × ℤ → ℤ × ℤ := fun u ↦ (x.1 + (h : ℤ) * u.1, x.2 + (h : ℤ) * u.2)
    have hf_inj : Function.Injective f := by
      intro u v huv
      simp only [f, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hh_ne, or_false] at huv
      exact Prod.ext huv.1 huv.2
    have hf_adj : ∀ u v : ℤ × ℤ,
        ((f u).1 - (f v).1) ^ 2 + ((f u).2 - (f v).2) ^ 2 = (r : ℤ) ↔
          (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = (s : ℤ) := by
      intro u v
      have hmul :
          ((f u).1 - (f v).1) ^ 2 + ((f u).2 - (f v).2) ^ 2 =
            (h : ℤ) ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
        simp only [f]
        ring
      rw [hmul, hr_eq]
      exact mul_right_inj' (pow_ne_zero 2 hh_ne)
    have hf_reach : ∀ w : ℤ × ℤ,
        (intSqDistGraphTwo r).Reachable (f (0, 0)) w ↔ ∃ u : ℤ × ℤ, w = f u := by
      intro w
      have hf0 : f (0, 0) = x := by ext <;> simp [f]
      rw [hf0, reach_iff_even_case hr h2 h3 x w]
      constructor
      · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
        refine ⟨(u₁, u₂), ?_⟩
        ext
        · simp only [f]
          linear_combination hu₁
        · simp only [f]
          linear_combination hu₂
      · rintro ⟨⟨u₁, u₂⟩, rfl⟩
        refine ⟨⟨u₁, ?_⟩, ⟨u₂, ?_⟩⟩ <;> dsimp only [f] <;> ring
    have hc : (intSqDistGraphTwo r).connectedComponentMk (f (0, 0)) = c := by
      have hf0 : f (0, 0) = x := by ext <;> simp [f]
      exact hf0 ▸ hx
    exact component_iso_of_affine hr hs_pos c f hf_inj hf_adj hf_reach hc
  · have hr_eq : (r : ℤ) = 2 * (h : ℤ) ^ 2 * (s : ℤ) := by
      have hnat : r = 2 * h ^ 2 * s := by
        rw [← Nat.inertTwoSqPart_eq_two_mul_sq_of_odd h2 h3]
        exact (Nat.inertTwoSqPart_mul_splitTwoSqPart hr).symm
      exact_mod_cast hnat
    let f : ℤ × ℤ → ℤ × ℤ := fun u ↦ (x.1 + (h : ℤ) * (u.1 - u.2), x.2 + (h : ℤ) * (u.1 + u.2))
    have hf_inj : Function.Injective f := by
      intro u v huv
      simp only [f, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hh_ne, or_false] at huv
      ext <;> omega
    have hf_adj : ∀ u v : ℤ × ℤ,
        ((f u).1 - (f v).1) ^ 2 + ((f u).2 - (f v).2) ^ 2 = (r : ℤ) ↔
          (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = (s : ℤ) := by
      intro u v
      have hmul :
          ((f u).1 - (f v).1) ^ 2 + ((f u).2 - (f v).2) ^ 2 =
            2 * (h : ℤ) ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
        simp only [f]
        ring
      rw [hmul, hr_eq]
      exact mul_right_inj' (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh_ne))
    have hf_reach : ∀ w : ℤ × ℤ,
        (intSqDistGraphTwo r).Reachable (f (0, 0)) w ↔ ∃ u : ℤ × ℤ, w = f u := by
      intro w
      have hf0 : f (0, 0) = x := by ext <;> simp [f]
      rw [hf0, reach_iff_odd_case hr h2 h3 x w]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨k, hk⟩⟩
        refine ⟨(k, k - a), ?_⟩
        ext
        · simp only [f]
          linear_combination ha
        · simp only [f]
          linear_combination hk - ha
      · rintro ⟨⟨u₁, u₂⟩, rfl⟩
        refine ⟨⟨u₁ - u₂, ?_⟩, ⟨u₁, ?_⟩⟩ <;> dsimp only [f] <;> ring
    have hc : (intSqDistGraphTwo r).connectedComponentMk (f (0, 0)) = c := by
      have hf0 : f (0, 0) = x := by ext <;> simp [f]
      exact hf0 ▸ hx
    exact component_iso_of_affine hr hs_pos c f hf_inj hf_adj hf_reach hc

/-- `PaperLib.SimpleGraph.intSqDistGraphTwo 2` has exactly `2` connected components. -/
theorem card_connectedComponent_two :
    Nat.card (intSqDistGraphTwo 2).ConnectedComponent = 2 := by
  have hsq : ∃ a b : ℤ, ((2 : ℕ) : ℤ) = a ^ 2 + b ^ 2 := ⟨1, 1, by norm_num⟩
  rw [card_connectedComponent_eq (by decide) hsq]
  have hsplit : (2 : ℕ).splitTwoSqPart = 1 := by
    simp [Nat.splitTwoSqPart_def, Nat.Prime.primeFactors Nat.prime_two]
  rw [hsplit]

end intSqDistGraphTwo

namespace metricDistGraphIntLatticeTwo

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hH : H.Connected) : G.Connected := by
  obtain ⟨w₀⟩ := hH.nonempty
  refine intSqDistGraphTwo.connected_of_reachable (φ.symm w₀) fun v ↦ ?_
  have hreach : H.Reachable (φ (φ.symm w₀)) (φ v) := hH.preconnected _ _
  obtain ⟨walk⟩ := hreach
  exact ⟨(walk.map φ.symm.toHom).copy (φ.symm_apply_apply (φ.symm w₀)) (φ.symm_apply_apply v)⟩

/-- If `0 < s` and every prime factor of `s` is congruent to `1` modulo `4`, then
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt s)` is
connected. -/
theorem connected_of_mod_four_eq_one {s : ℕ} (hs : 0 < s)
    (hmod : ∀ p ∈ s.primeFactors, p % 4 = 1) :
    (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt s)).Connected :=
  connected_of_iso (metricDistGraphIntLatticeTwoIso s)
    (intSqDistGraphTwo.connected_of_mod_four_eq_one hs hmod)

/-- If `0 < s` and every prime factor of `s` is congruent to `1` modulo `4`, then
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt s)` has
`1` connected component. -/
theorem card_connectedComponent_of_mod_four_eq_one {s : ℕ} (hs : 0 < s)
    (hmod : ∀ p ∈ s.primeFactors, p % 4 = 1) :
    Nat.card (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2)
      (Real.sqrt s)).ConnectedComponent =
      1 := by
  rw [Nat.card_congr (metricDistGraphIntLatticeTwoIso s).connectedComponentEquiv]
  exact intSqDistGraphTwo.card_connectedComponent_of_mod_four_eq_one hs hmod

/-- For any positive integer `r` representable as a sum of two integer squares, the number of
connected components of
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)`
equals `r / r.splitTwoSqPart`. -/
theorem card_connectedComponent_eq {r : ℕ} (hr : 0 < r)
    (hsq : ∃ a b : ℤ, (r : ℤ) = a ^ 2 + b ^ 2) :
    Nat.card (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2)
      (Real.sqrt r)).ConnectedComponent =
      r / r.splitTwoSqPart := by
  rw [Nat.card_congr (metricDistGraphIntLatticeTwoIso r).connectedComponentEquiv]
  exact intSqDistGraphTwo.card_connectedComponent_eq hr hsq

/-- For any positive integer `r` representable as a sum of two integer squares, the number of
connected components of
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)` is
positive. -/
theorem card_connectedComponent_pos {r : ℕ} (hr : 0 < r)
    (hsq : ∃ a b : ℤ, (r : ℤ) = a ^ 2 + b ^ 2) :
    0 < Nat.card
      (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2)
        (Real.sqrt r)).ConnectedComponent := by
  rw [Nat.card_congr (metricDistGraphIntLatticeTwoIso r).connectedComponentEquiv]
  exact intSqDistGraphTwo.card_connectedComponent_pos hr hsq

/-- For any positive integer `r` representable as a sum of two integer squares, every connected
component of
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)`
induces a subgraph isomorphic to
`PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2)
  (Real.sqrt r.splitTwoSqPart)`. -/
theorem connectedComponentSubgraphIso_splitTwoSqPart {r : ℕ} (hr : 0 < r)
    (hsq : ∃ a b : ℤ, (r : ℤ) = a ^ 2 + b ^ 2)
    (c :
      (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)).ConnectedComponent) :
    Nonempty
      ((metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r)).induce
        {v |
          (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2)
            (Real.sqrt r)).connectedComponentMk v =
            c} ≃g
        metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt r.splitTwoSqPart)) := by
  let φ := metricDistGraphIntLatticeTwoIso r
  obtain ⟨ψ⟩ := intSqDistGraphTwo.connectedComponentSubgraphIso_splitTwoSqPart hr hsq
    (φ.connectedComponentEquiv c)
  exact ⟨(Iso.connectedComponentSubgraphIso φ c).trans
    (ψ.trans (metricDistGraphIntLatticeTwoIso r.splitTwoSqPart).symm)⟩

/-- `PaperLib.SimpleGraph.metricDistGraph (PaperLib.EuclideanSpace.intLattice 2) (Real.sqrt 2)` has
exactly `2` connected components. -/
theorem card_connectedComponent_two :
    Nat.card (metricDistGraph (PaperLib.EuclideanSpace.intLattice 2)
      (Real.sqrt 2)).ConnectedComponent =
      2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
    Nat.card_congr (metricDistGraphIntLatticeTwoIso 2).connectedComponentEquiv]
  exact intSqDistGraphTwo.card_connectedComponent_two

end metricDistGraphIntLatticeTwo

end SimpleGraph

end PaperLib
