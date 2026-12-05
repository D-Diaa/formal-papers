/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CircleVietorisRips.ConeRetract

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.SimplicialComplex.Domination
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NonEvasive
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-!
# Edge-Addition Stability for Cyclic Power Graphs

This module proves the combinatorial gap-domination rules, contractibility of common
neighborhoods `N_G(0) ∩ N_G(d)` in intermediate cyclic power graphs `C_n^{d - 1} ≤ G ≤ C_n^d`,
and homotopy invariance of cyclic power graph clique complex inclusions
`Cl(C_n^{d₁}) ↪ Cl(C_n^{d₂})`
throughout the `(2k + 1)`-sphere regime `k / (2k + 1) < d₁ / n ≤ d₂ / n < (k + 1) / (2k + 3)`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.CircleVietorisRips.regime_step_arith`: step-regime arithmetic inequalities for
  `k / (2k + 1) < (d - 1) / n < d / n < (k + 1) / (2k + 3)`.
- `PaperLib.CircleVietorisRips.four_gap_domination_rules`: decomposition `N_G(0) ∩ N_G(d) = A₀ ⊔ B₀`
  and the four closed-neighborhood interval-gap domination rules `(A-Left)`, `(A-Right)`,
  `(B-Left)`, `(B-Right)`.
- `PaperLib.CircleVietorisRips.contractibleSpace_commonNeighborhood`: contractibility of
  `|Cl(G|_{N_G(0) ∩ N_G(d)})|` via iterated batch vertex-domination reductions to a cone.
- `PaperLib.CircleVietorisRips.homotopyEquiv_inclusion_cyclicPowerGraph`: the canonical inclusion
  `Cl(C_n^{d₁}) ↪ Cl(C_n^{d₂})` induces a homotopy equivalence on geometric realizations.

## References

* M. Adamaszek, H. Adams, *The Vietoris–Rips complexes of a circle*, Pacific Journal of
  Mathematics **290** (2017), 1–40, `doi:10.2140/pjm.2017.290.1`.
-/

public section

noncomputable section

open Set Topology TauCeti TauCeti.SetLike
open PreAbstractSimplicialComplex (SimplicialMap)
open AbstractSimplicialComplex (Realization)
open scoped ContinuousMap

namespace PaperLib.CircleVietorisRips

/-! ### 1. Step-Regime Arithmetic and Four Gap-Domination Rules -/

section GapDomination

/-- Arithmetic inequalities for a single edge-addition step
`k / (2k + 1) < (d - 1) / n < d / n < (k + 1) / (2k + 3)` (`k ≥ 1`, `n ≥ 1`, `d ≥ 1`). -/
theorem regime_step_arith {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hlo : (k : ℝ) / (2 * k + 1) < ((d - 1 : ℕ) : ℝ) / n)
    (hhi : (d : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3)) :
    2 * k + 3 ≤ n - 2 * d ∧ 2 * d < n ∧ k * (n - 2 * d) + 2 * k + 2 ≤ d ∧
      d + 1 ≤ (k + 1) * (n - 2 * d) ∧ 2 * k ^ 2 + 5 * k + 2 ≤ d := by
  have hk0 : (0 : ℝ) < 2 * k + 1 := by positivity
  have hk3 : (0 : ℝ) < 2 * k + 3 := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  rw [div_lt_div_iff₀ hk0 hn0] at hlo
  rw [div_lt_div_iff₀ hn0 hk3] at hhi
  have hlo_nat : k * n < (d - 1) * (2 * k + 1) := by exact_mod_cast hlo
  have hhi_nat : d * (2 * k + 3) < (k + 1) * n := by exact_mod_cast hhi
  have h2d : 2 * d < n := by
    have : 2 * k * d + 3 * d < k * n + n := by nlinarith
    nlinarith
  set δ := n - 2 * d with hδ_def
  have hδn : n = 2 * d + δ := by omega
  have h1 : k * δ + 2 * k + 2 ≤ d := by
    have hlo' : k * (2 * d + δ) + 1 ≤ (d - 1) * (2 * k + 1) := by
      rw [← hδn]; omega
    zify [hd] at hlo' ⊢
    nlinarith
  have h2 : d + 1 ≤ (k + 1) * δ := by
    have hhi' : d * (2 * k + 3) + 1 ≤ (k + 1) * (2 * d + δ) := by
      rw [← hδn]; omega
    nlinarith
  have h3 : 2 * k + 3 ≤ δ := by
    have hsum : (k + 1) * δ = k * δ + δ := by ring
    omega
  have h4 : 2 * k ^ 2 + 5 * k + 2 ≤ d := by
    have hkδ : k * (2 * k + 3) ≤ k * δ := Nat.mul_le_mul_left k h3
    calc 2 * k ^ 2 + 5 * k + 2 = k * (2 * k + 3) + 2 * k + 2 := by ring
      _ ≤ k * δ + 2 * k + 2 := by omega
      _ ≤ d := h1
  exact ⟨h3, h2d, h1, h2, h4⟩

private lemma cyclicDist_eq_min_int {n : ℕ} (x y : Fin n) :
    (cyclicDist n x y : ℤ) =
      min |(x.val : ℤ) - y.val| (n - |(x.val : ℤ) - y.val|) := by
  rw [cyclicDist_def]
  by_cases hxy : x.val ≤ y.val
  · have hsub : (y.val - x.val : ℕ) ≤ n := by omega
    simp only [hxy, ↓reduceIte]
    have habs : |(x.val : ℤ) - y.val| = (y.val : ℤ) - x.val := by
      rw [abs_of_nonpos (by omega)]; omega
    rw [habs]
    simp only [Nat.cast_min]
    rw [Nat.cast_sub hsub]
    omega
  · have hyx : y.val ≤ x.val := by omega
    have hsub : (x.val - y.val : ℕ) ≤ n := by omega
    simp only [hxy, ↓reduceIte]
    have habs : |(x.val : ℤ) - y.val| = (x.val : ℤ) - y.val := by
      rw [abs_of_nonneg (by omega)]
    rw [habs]
    simp only [Nat.cast_min]
    rw [Nat.cast_sub hsub]
    omega

private lemma cyclicPowerGraph_adj_of_int {n d : ℕ} {x y : Fin n} (hne : x ≠ y)
    (h : |(x.val : ℤ) - y.val| ≤ d ∨ (n : ℤ) - |(x.val : ℤ) - y.val| ≤ d) :
    (cyclicPowerGraph n d).Adj x y := by
  refine ⟨hne, ?_⟩
  rw [← Int.ofNat_le, cyclicDist_eq_min_int]
  rcases h with h1 | h2
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans h2

private lemma int_bounds_of_cyclicPowerGraph_adj {n d : ℕ} {x y : Fin n}
    (hadj : (cyclicPowerGraph n d).Adj x y) :
    |(x.val : ℤ) - y.val| ≤ d ∨ (n : ℤ) - |(x.val : ℤ) - y.val| ≤ d := by
  have hc : (cyclicDist n x y : ℤ) ≤ d := Int.ofNat_le.mpr hadj.2
  rw [cyclicDist_eq_min_int] at hc
  exact min_le_iff.mp hc

/-- **Common neighborhood split and four gap-domination rules** on `V := N_G(0) ∩ N_G(d)`
for any intermediate graph `C_n^{d - 1} ≤ G ≤ C_n^d` satisfying the step hypothesis
`k / (2k + 1) < (d - 1) / n < d / n < (k + 1) / (2k + 3)`. -/
theorem four_gap_domination_rules {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hlo : (k : ℝ) / (2 * k + 1) < ((d - 1 : ℕ) : ℝ) / n)
    (hhi : (d : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3))
    {G : SimpleGraph (Fin n)} (hGlo : cyclicPowerGraph n (d - 1) ≤ G)
    (hGhi : G ≤ cyclicPowerGraph n d) :
    let hdn : d < n := by
      have h2d := (regime_step_arith hk hn hd hlo hhi).2.1
      omega
    let v0 : Fin n := ⟨0, hn⟩
    let vd : Fin n := ⟨d, hdn⟩
    let V : Set (Fin n) := G.neighborSet v0 ∩ G.neighborSet vd
    let A₀ : Set (Fin n) := {x | 1 ≤ x.val ∧ x.val ≤ d - 1}
    let B₀ : Set (Fin n) := {x | x ∈ V ∧ n - d ≤ x.val ∧ x.val ≤ 2 * d}
    (A₀ ∪ B₀ = V ∧ Disjoint A₀ B₀ ∧
      {x : Fin n | n - d + 1 ≤ x.val ∧ x.val ≤ 2 * d - 1} ⊆ B₀ ∧
      (cyclicPowerGraph n (d - 1)).IsClique A₀ ∧ (cyclicPowerGraph n (d - 1)).IsClique B₀) ∧
    (∀ A' B' : Set (Fin n), A' ⊆ A₀ → B' ⊆ B₀ →
      (∀ u ∈ A', ∀ v : ℤ, (u.val : ℤ) < v →
        (∀ b ∈ B', ¬ ((u.val : ℤ) + d ≤ b.val ∧ (b.val : ℤ) ≤ v + d)) →
        ∀ a ∈ A', (u.val : ℤ) < a.val → (a.val : ℤ) ≤ v →
          ∀ z ∈ A' ∪ B', (z = a ∨ G.Adj a z) → (z = u ∨ G.Adj u z)) ∧
      (∀ v ∈ A', ∀ u : ℤ, u < v.val →
        (∀ b ∈ B', ¬ (u + n - d ≤ b.val ∧ (b.val : ℤ) ≤ v.val + n - d)) →
        ∀ a ∈ A', u ≤ a.val → (a.val : ℤ) < v.val →
          ∀ z ∈ A' ∪ B', (z = a ∨ G.Adj a z) → (z = v ∨ G.Adj v z)) ∧
      (∀ u ∈ B', ∀ v : ℤ, (u.val : ℤ) < v →
        (∀ a ∈ A', ¬ ((u.val : ℤ) + d - n ≤ a.val ∧ (a.val : ℤ) ≤ v + d - n)) →
        ∀ b ∈ B', (u.val : ℤ) < b.val → (b.val : ℤ) ≤ v →
          ∀ z ∈ A' ∪ B', (z = b ∨ G.Adj b z) → (z = u ∨ G.Adj u z)) ∧
      (∀ v ∈ B', ∀ u : ℤ, u < v.val →
        (∀ a ∈ A', ¬ (u - d ≤ a.val ∧ (a.val : ℤ) ≤ v.val - d)) →
        ∀ b ∈ B', u ≤ b.val → (b.val : ℤ) < v.val →
          ∀ z ∈ A' ∪ B', (z = b ∨ G.Adj b z) → (z = v ∨ G.Adj v z))) := by
  have harith := regime_step_arith hk hn hd hlo hhi
  obtain ⟨hδ, h2d, hkδ, hk1δ, hd_big⟩ := harith
  have hdn : d < n := by omega
  have hd2 : 2 ≤ d := by omega
  have hδ_le : n - 2 * d ≤ k * (n - 2 * d) := Nat.le_mul_of_pos_left _ hk
  have hnd2d : n - d < 2 * d := by omega
  let v0 : Fin n := ⟨0, hn⟩
  let vd : Fin n := ⟨d, hdn⟩
  have hv0_val : v0.val = 0 := rfl
  have hvd_val : vd.val = d := rfl
  let V : Set (Fin n) := G.neighborSet v0 ∩ G.neighborSet vd
  let A₀ : Set (Fin n) := {x | 1 ≤ x.val ∧ x.val ≤ d - 1}
  let B₀ : Set (Fin n) := {x | x ∈ V ∧ n - d ≤ x.val ∧ x.val ≤ 2 * d}
  have hA₀_sub : A₀ ⊆ V := by
    intro a ⟨ha1, had⟩
    have hv0a : (cyclicPowerGraph n (d - 1)).Adj v0 a := cyclicPowerGraph_adj_of_int
      (by intro h; have := congrArg Fin.val h; rw [hv0_val] at this; omega)
      (Or.inl (by rw [abs_of_nonpos (by rw [hv0_val]; omega), hv0_val]; omega))
    have hvda : (cyclicPowerGraph n (d - 1)).Adj vd a := cyclicPowerGraph_adj_of_int
      (by intro h; have := congrArg Fin.val h; rw [hvd_val] at this; omega)
      (Or.inl (by rw [abs_of_nonneg (by rw [hvd_val]; omega), hvd_val]; omega))
    exact ⟨hGlo hv0a, hGlo hvda⟩
  have hB₀_sub : B₀ ⊆ V := fun _ hx ↦ hx.1
  have hV_sub : V ⊆ A₀ ∪ B₀ := by
    intro x ⟨hx0, hxd⟩
    have hx0' := int_bounds_of_cyclicPowerGraph_adj (hGhi hx0)
    have hxd' := int_bounds_of_cyclicPowerGraph_adj (hGhi hxd)
    have hne0 : x.val ≠ 0 := fun h ↦ G.loopless.irrefl v0 (Fin.ext (h.trans hv0_val.symm) ▸ hx0)
    have hned : x.val ≠ d := fun h ↦ G.loopless.irrefl vd (Fin.ext (h.trans hvd_val.symm) ▸ hxd)
    have hv0Z : (v0.val : ℤ) = 0 := rfl
    have hvdZ : (vd.val : ℤ) = d := rfl
    rw [hv0Z, abs_of_nonpos (by omega)] at hx0'
    have hx_le : x.val ≤ d ∨ n - d ≤ x.val := by omega
    have hxd_le : x.val ≤ 2 * d := by
      rw [hvdZ] at hxd'
      by_cases hdx : d ≤ x.val
      · rw [abs_of_nonpos (by omega)] at hxd'; omega
      · rw [abs_of_nonneg (by omega)] at hxd'; omega
    by_cases hxA : x.val ≤ d - 1
    · exact Or.inl ⟨by omega, hxA⟩
    · exact Or.inr ⟨⟨hx0, hxd⟩, by omega, hxd_le⟩
  have hAB_disj : Disjoint A₀ B₀ := Set.disjoint_left.mpr fun x ⟨_, ha⟩ ⟨_, hb, _⟩ ↦ by omega
  have hB_mid : {x : Fin n | n - d + 1 ≤ x.val ∧ x.val ≤ 2 * d - 1} ⊆ B₀ := by
    intro b ⟨hb1, hb2⟩
    have hv0Z : (v0.val : ℤ) = 0 := rfl
    have hvdZ : (vd.val : ℤ) = d := rfl
    refine ⟨⟨hGlo ?_, hGlo ?_⟩, by omega, by omega⟩
    · exact cyclicPowerGraph_adj_of_int
        (by intro h; have := congrArg Fin.val h; rw [hv0_val] at this; omega)
        (Or.inr (by rw [hv0Z, abs_of_nonpos (by omega)]; omega))
    · exact cyclicPowerGraph_adj_of_int
        (by intro h; have := congrArg Fin.val h; rw [hvd_val] at this; omega)
        (Or.inl (by rw [hvdZ, abs_of_nonpos (by omega)]; omega))
  have hA_clique : (cyclicPowerGraph n (d - 1)).IsClique A₀ := fun x hx y hy hxy ↦
    cyclicPowerGraph_adj_of_int hxy (Or.inl (by
      rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
      rw [abs_le]; constructor <;> omega))
  have hB_clique : (cyclicPowerGraph n (d - 1)).IsClique B₀ := fun x hx y hy hxy ↦
    cyclicPowerGraph_adj_of_int hxy (Or.inl (by
      rcases hx with ⟨_, hx1, hx2⟩; rcases hy with ⟨_, hy1, hy2⟩
      rw [abs_le]; constructor <;> omega))
  refine ⟨⟨Set.Subset.antisymm (Set.union_subset hA₀_sub hB₀_sub) hV_sub,
    hAB_disj, hB_mid, hA_clique, hB_clique⟩, ?_⟩
  intro A' B' hAA hBB
  have hab_dist : ∀ a ∈ A', ∀ b ∈ B', G.Adj a b →
      (b.val : ℤ) - a.val ≤ d ∨ (n : ℤ) - b.val + a.val ≤ d := by
    intro a ha b hb hadj
    obtain ⟨ha1, ha2⟩ := hAA ha
    obtain ⟨_, hb1, hb2⟩ := hBB hb
    have hbd := int_bounds_of_cyclicPowerGraph_adj (hGhi hadj)
    rw [abs_of_nonpos (by omega)] at hbd
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (A-Left)
    intro u hu v huv hgap a ha hua hav z hz hza
    rcases hza with rfl | haz
    · by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr (hGlo (hA_clique (hAA hu) (hAA ha) (Ne.symm hzu)))
    · by_cases hzu : z = u
      · exact Or.inl hzu
      · rcases hz with hzA | hzB
        · exact Or.inr (hGlo (hA_clique (hAA hu) (hAA hzA) (Ne.symm hzu)))
        · obtain ⟨hzu1, hzu2⟩ := hAA hu
          obtain ⟨_, hzb1, hzb2⟩ := hBB hzB
          have hno : ¬ (u.val : ℤ) + d ≤ z.val ∨ ¬ (z.val : ℤ) ≤ v + d :=
            not_and_or.mp (hgap z hzB)
          have hzd := hab_dist a ha z hzB haz
          have had : (z.val : ℤ) - u.val ≤ d - 1 ∨ (n : ℤ) - z.val + u.val ≤ d - 1 := by
            rcases hno with hno | hno <;> rcases hzd with hzd | hzd <;> omega
          refine Or.inr (hGlo (cyclicPowerGraph_adj_of_int (Ne.symm hzu) ?_))
          rw [abs_of_nonpos (by omega)]
          omega
  · -- (A-Right)
    intro v hv u huv hgap a ha hua hav z hz hza
    rcases hza with rfl | haz
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · exact Or.inr (hGlo (hA_clique (hAA hv) (hAA ha) (Ne.symm hzv)))
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · rcases hz with hzA | hzB
        · exact Or.inr (hGlo (hA_clique (hAA hv) (hAA hzA) (Ne.symm hzv)))
        · obtain ⟨hzv1, hzv2⟩ := hAA hv
          obtain ⟨_, hzb1, hzb2⟩ := hBB hzB
          have hno : ¬ u + n - d ≤ z.val ∨ ¬ (z.val : ℤ) ≤ v.val + n - d :=
            not_and_or.mp (hgap z hzB)
          have hzd := hab_dist a ha z hzB haz
          have had : (z.val : ℤ) - v.val ≤ d - 1 ∨ (n : ℤ) - z.val + v.val ≤ d - 1 := by
            rcases hno with hno | hno <;> rcases hzd with hzd | hzd <;> omega
          refine Or.inr (hGlo (cyclicPowerGraph_adj_of_int (Ne.symm hzv) ?_))
          rw [abs_of_nonpos (by omega)]
          omega
  · -- (B-Left)
    intro u hu v huv hgap b hb hub hbv z hz hzb
    rcases hzb with rfl | hbz
    · by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr (hGlo (hB_clique (hBB hu) (hBB hb) (Ne.symm hzu)))
    · by_cases hzu : z = u
      · exact Or.inl hzu
      · rcases hz with hzA | hzB
        · obtain ⟨_, hzu1, hzu2⟩ := hBB hu
          obtain ⟨hza1, hza2⟩ := hAA hzA
          have hno : ¬ (u.val : ℤ) + d - n ≤ z.val ∨ ¬ (z.val : ℤ) ≤ v + d - n :=
            not_and_or.mp (hgap z hzA)
          have hzd := hab_dist z hzA b hb hbz.symm
          have had : (u.val : ℤ) - z.val ≤ d - 1 ∨ (n : ℤ) - u.val + z.val ≤ d - 1 := by
            rcases hno with hno | hno <;> rcases hzd with hzd | hzd <;> omega
          refine Or.inr (hGlo (cyclicPowerGraph_adj_of_int (Ne.symm hzu) ?_))
          rw [abs_of_nonneg (by omega)]
          omega
        · exact Or.inr (hGlo (hB_clique (hBB hu) (hBB hzB) (Ne.symm hzu)))
  · -- (B-Right)
    intro v hv u huv hgap b hb hub hbv z hz hzb
    rcases hzb with rfl | hbz
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · exact Or.inr (hGlo (hB_clique (hBB hv) (hBB hb) (Ne.symm hzv)))
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · rcases hz with hzA | hzB
        · obtain ⟨_, hzv1, hzv2⟩ := hBB hv
          obtain ⟨hza1, hza2⟩ := hAA hzA
          have hno : ¬ u - d ≤ z.val ∨ ¬ (z.val : ℤ) ≤ v.val - d :=
            not_and_or.mp (hgap z hzA)
          have hzd := hab_dist z hzA b hb hbz.symm
          have had : (v.val : ℤ) - z.val ≤ d - 1 ∨ (n : ℤ) - v.val + z.val ≤ d - 1 := by
            rcases hno with hno | hno <;> rcases hzd with hzd | hzd <;> omega
          refine Or.inr (hGlo (cyclicPowerGraph_adj_of_int (Ne.symm hzv) ?_))
          rw [abs_of_nonneg (by omega)]
          omega
        · exact Or.inr (hGlo (hB_clique (hBB hv) (hBB hzB) (Ne.symm hzv)))

end GapDomination

/-! ### 2. Contractibility of Common Neighborhoods -/

section CommonNeighborhoodContractible

private def L_lo (δ j : ℤ) : ℤ := 1 + j * (δ + 2)
private def L_hi (δ j : ℤ) : ℤ := (j + 1) * δ - 1
private def R_lo (d δ j : ℤ) : ℤ := d - (j + 1) * δ + 1
private def R_hi (d δ j : ℤ) : ℤ := (d - 1) - j * (δ + 2)
private def bL_lo (n d δ j : ℤ) : ℤ := (n - d + 2) + j * (δ + 2)
private def bL_hi (n d δ j : ℤ) : ℤ := (n - d) + (j + 1) * δ - 1
private def bR_lo (d δ j : ℤ) : ℤ := 2 * d - (j + 1) * δ + 1
private def bR_hi (d δ j : ℤ) : ℤ := (2 * d - 2) - j * (δ + 2)

private lemma hequiv_restrict_of_ALeft {n d : ℕ} {G : SimpleGraph (Fin n)}
    {A' B' : Set (Fin n)}
    (hALeft : ∀ u ∈ A', ∀ v : ℤ, (u.val : ℤ) < v →
      (∀ b ∈ B', ¬ ((u.val : ℤ) + d ≤ b.val ∧ (b.val : ℤ) ≤ v + d)) →
      ∀ a ∈ A', (u.val : ℤ) < a.val → (a.val : ℤ) ≤ v →
        ∀ z ∈ A' ∪ B', (z = a ∨ G.Adj a z) → (z = u ∨ G.Adj u z))
    {u : Fin n} (hu : u ∈ A') (v : ℤ) (huv : (u.val : ℤ) < v)
    (hgap : ∀ b ∈ B', ¬ ((u.val : ℤ) + d ≤ b.val ∧ (b.val : ℤ) ≤ v + d)) :
    let A'' := {a ∈ A' | ¬ ((u.val : ℤ) < a.val ∧ (a.val : ℤ) ≤ v)}
    Nonempty ((G.cliqueComplex.restrict (A' ∪ B')).Realization ≃ₕ
      (G.cliqueComplex.restrict (A'' ∪ B')).Realization) := by
  intro A''
  refine G.isFlag_cliqueComplex.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    (Set.union_subset_union_left B' (fun _ hx ↦ hx.1)) (Set.toFinite _) ?_
  intro x hxS hxB
  have hxA : x ∈ A' := by
    rcases hxS with hxA | hxB'
    · exact hxA
    · exact absurd (Or.inr hxB') hxB
  have hx_int : (u.val : ℤ) < x.val ∧ (x.val : ℤ) ≤ v := by
    by_contra hnot
    exact hxB (Or.inl ⟨hxA, hnot⟩)
  refine ⟨u, Or.inl ⟨hu, fun h ↦ by omega⟩, fun z hzS hxz ↦ ?_⟩
  rw [SimpleGraph.oneSkeleton_cliqueComplex] at hxz ⊢
  exact hALeft u hu v huv hgap x hxA hx_int.1 hx_int.2 z hzS hxz

private lemma hequiv_restrict_of_ARight {n d : ℕ} {G : SimpleGraph (Fin n)}
    {A' B' : Set (Fin n)}
    (hARight : ∀ v ∈ A', ∀ u : ℤ, u < v.val →
      (∀ b ∈ B', ¬ (u + n - d ≤ b.val ∧ (b.val : ℤ) ≤ v.val + n - d)) →
      ∀ a ∈ A', u ≤ a.val → (a.val : ℤ) < v.val →
        ∀ z ∈ A' ∪ B', (z = a ∨ G.Adj a z) → (z = v ∨ G.Adj v z))
    {v : Fin n} (hv : v ∈ A') (u : ℤ) (huv : u < v.val)
    (hgap : ∀ b ∈ B', ¬ (u + n - d ≤ b.val ∧ (b.val : ℤ) ≤ v.val + n - d)) :
    let A'' := {a ∈ A' | ¬ (u ≤ a.val ∧ (a.val : ℤ) < v.val)}
    Nonempty ((G.cliqueComplex.restrict (A' ∪ B')).Realization ≃ₕ
      (G.cliqueComplex.restrict (A'' ∪ B')).Realization) := by
  intro A''
  refine G.isFlag_cliqueComplex.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    (Set.union_subset_union_left B' (fun _ hx ↦ hx.1)) (Set.toFinite _) ?_
  intro x hxS hxB
  have hxA : x ∈ A' := by
    rcases hxS with hxA | hxB'
    · exact hxA
    · exact absurd (Or.inr hxB') hxB
  have hx_int : u ≤ x.val ∧ (x.val : ℤ) < v.val := by
    by_contra hnot
    exact hxB (Or.inl ⟨hxA, hnot⟩)
  refine ⟨v, Or.inl ⟨hv, fun h ↦ by omega⟩, fun z hzS hxz ↦ ?_⟩
  rw [SimpleGraph.oneSkeleton_cliqueComplex] at hxz ⊢
  exact hARight v hv u huv hgap x hxA hx_int.1 hx_int.2 z hzS hxz

private lemma hequiv_restrict_of_BLeft {n d : ℕ} {G : SimpleGraph (Fin n)}
    {A' B' : Set (Fin n)}
    (hBLeft : ∀ u ∈ B', ∀ v : ℤ, (u.val : ℤ) < v →
      (∀ a ∈ A', ¬ ((u.val : ℤ) + d - n ≤ a.val ∧ (a.val : ℤ) ≤ v + d - n)) →
      ∀ b ∈ B', (u.val : ℤ) < b.val → (b.val : ℤ) ≤ v →
        ∀ z ∈ A' ∪ B', (z = b ∨ G.Adj b z) → (z = u ∨ G.Adj u z))
    {u : Fin n} (hu : u ∈ B') (v : ℤ) (huv : (u.val : ℤ) < v)
    (hgap : ∀ a ∈ A', ¬ ((u.val : ℤ) + d - n ≤ a.val ∧ (a.val : ℤ) ≤ v + d - n)) :
    let B'' := {b ∈ B' | ¬ ((u.val : ℤ) < b.val ∧ (b.val : ℤ) ≤ v)}
    Nonempty ((G.cliqueComplex.restrict (A' ∪ B')).Realization ≃ₕ
      (G.cliqueComplex.restrict (A' ∪ B'')).Realization) := by
  intro B''
  refine G.isFlag_cliqueComplex.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    (Set.union_subset_union_right A' (fun _ hx ↦ hx.1)) (Set.toFinite _) ?_
  intro x hxS hxB
  have hxB' : x ∈ B' := by
    rcases hxS with hxA | hxB'
    · exact absurd (Or.inl hxA) hxB
    · exact hxB'
  have hx_int : (u.val : ℤ) < x.val ∧ (x.val : ℤ) ≤ v := by
    by_contra hnot
    exact hxB (Or.inr ⟨hxB', hnot⟩)
  refine ⟨u, Or.inr ⟨hu, fun h ↦ by omega⟩, fun z hzS hxz ↦ ?_⟩
  rw [SimpleGraph.oneSkeleton_cliqueComplex] at hxz ⊢
  exact hBLeft u hu v huv hgap x hxB' hx_int.1 hx_int.2 z hzS hxz

private lemma hequiv_restrict_of_BRight {n d : ℕ} {G : SimpleGraph (Fin n)}
    {A' B' : Set (Fin n)}
    (hBRight : ∀ v ∈ B', ∀ u : ℤ, u < v.val →
      (∀ a ∈ A', ¬ (u - d ≤ a.val ∧ (a.val : ℤ) ≤ v.val - d)) →
      ∀ b ∈ B', u ≤ b.val → (b.val : ℤ) < v.val →
        ∀ z ∈ A' ∪ B', (z = b ∨ G.Adj b z) → (z = v ∨ G.Adj v z))
    {v : Fin n} (hv : v ∈ B') (u : ℤ) (huv : u < v.val)
    (hgap : ∀ a ∈ A', ¬ (u - d ≤ a.val ∧ (a.val : ℤ) ≤ v.val - d)) :
    let B'' := {b ∈ B' | ¬ (u ≤ b.val ∧ (b.val : ℤ) < v.val)}
    Nonempty ((G.cliqueComplex.restrict (A' ∪ B')).Realization ≃ₕ
      (G.cliqueComplex.restrict (A' ∪ B'')).Realization) := by
  intro B''
  refine G.isFlag_cliqueComplex.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    (Set.union_subset_union_right A' (fun _ hx ↦ hx.1)) (Set.toFinite _) ?_
  intro x hxS hxB
  have hxB' : x ∈ B' := by
    rcases hxS with hxA | hxB'
    · exact absurd (Or.inl hxA) hxB
    · exact hxB'
  have hx_int : u ≤ x.val ∧ (x.val : ℤ) < v.val := by
    by_contra hnot
    exact hxB (Or.inr ⟨hxB', hnot⟩)
  refine ⟨v, Or.inr ⟨hv, fun h ↦ by omega⟩, fun z hzS hxz ↦ ?_⟩
  rw [SimpleGraph.oneSkeleton_cliqueComplex] at hxz ⊢
  exact hBRight v hv u huv hgap x hxB' hx_int.1 hx_int.2 z hzS hxz

private lemma contractible_restrict_of_apex {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Set (Fin n)} {apex : Fin n} (hapex : apex ∈ S)
    (hadj : ∀ z ∈ S, z ≠ apex → G.Adj apex z) :
    ContractibleSpace (G.cliqueComplex.restrict S).Realization := by
  classical
  let v : S := ⟨apex, hapex⟩
  apply AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := v)
  rw [PreAbstractSimplicialComplex.isCone_iff_of_notMem]
  refine ⟨(G.cliqueComplex.restrict S).singleton_mem v, fun σ hσ hvσ ↦ ?_⟩
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_restrict_iff] at hσ ⊢
  rw [SimpleGraph.mem_cliqueComplex_iff] at hσ ⊢
  refine ⟨⟨v.1, by
      rw [@Finset.mem_image _ _ (Classical.decEq _)]
      exact ⟨v, by rw [Finset.mem_insert]; exact Or.inl rfl, rfl⟩⟩,
    fun a ha b hb hab ↦ ?_⟩
  rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hab
  · exact hadj y.1 y.2 (fun h ↦ hab h.symm)
  · exact (hadj x.1 x.2 (fun h ↦ hab h)).symm
  · exact hσ.2
      (by rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)]; exact ⟨x, hx, rfl⟩)
      (by rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)]; exact ⟨y, hy, rfl⟩)
      hab

private def cnInv (n d : ℕ) (δ : ℤ) (A' B' : Set (Fin n)) (j : ℕ) : Prop :=
  (∀ x : Fin n, L_lo δ j ≤ x.val → (x.val : ℤ) ≤ R_hi d δ j → x ∈ A') ∧
  (bL_lo n d δ j ≤ bR_hi d δ j →
    ∀ x : Fin n, bL_lo n d δ j ≤ x.val → (x.val : ℤ) ≤ bR_hi d δ j → x ∈ B') ∧
  (∀ x ∈ B', ¬ (L_lo δ j + d ≤ x.val ∧ (x.val : ℤ) ≤ L_hi δ j + d)) ∧
  (∀ x ∈ B', ¬ (R_lo d δ j + n - d ≤ x.val ∧ (x.val : ℤ) ≤ R_hi d δ j + n - d))

private lemma commonNeighborhood_inv {k n d : ℕ} (_hk : 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (_hlo : (k : ℝ) / (2 * k + 1) < ((d - 1 : ℕ) : ℝ) / n)
    (_hhi : (d : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3))
    {G : SimpleGraph (Fin n)} (_hGlo : cyclicPowerGraph n (d - 1) ≤ G)
    (_hGhi : G ≤ cyclicPowerGraph n d)
    (h2d : 2 * d < n) (hdn : d < n)
    (δ : ℤ) (hδZ : 2 * (k : ℤ) + 3 ≤ δ) (hδ_def : δ = (n : ℤ) - 2 * d)
    (V A₀ B₀ : Set (Fin n))
    (hA₀_def : A₀ = {x | 1 ≤ x.val ∧ x.val ≤ d - 1})
    (hB₀_def : B₀ = {x | x ∈ V ∧ n - d ≤ x.val ∧ x.val ≤ 2 * d})
    (hB_mid : {x : Fin n | n - d + 1 ≤ x.val ∧ x.val ≤ 2 * d - 1} ⊆ B₀)
    (hAB_eq : A₀ ∪ B₀ = V)
    (hrules_sub : ∀ A' B' : Set (Fin n), A' ⊆ A₀ → B' ⊆ B₀ →
      (∀ u ∈ A', ∀ v : ℤ, (u.val : ℤ) < v →
        (∀ b ∈ B', ¬ ((u.val : ℤ) + d ≤ b.val ∧ (b.val : ℤ) ≤ v + d)) →
        ∀ a ∈ A', (u.val : ℤ) < a.val → (a.val : ℤ) ≤ v →
          ∀ z ∈ A' ∪ B', (z = a ∨ G.Adj a z) → (z = u ∨ G.Adj u z)) ∧
      (∀ v ∈ A', ∀ u : ℤ, u < v.val →
        (∀ b ∈ B', ¬ (u + n - d ≤ b.val ∧ (b.val : ℤ) ≤ v.val + n - d)) →
        ∀ a ∈ A', u ≤ a.val → (a.val : ℤ) < v.val →
          ∀ z ∈ A' ∪ B', (z = a ∨ G.Adj a z) → (z = v ∨ G.Adj v z)) ∧
      (∀ u ∈ B', ∀ v : ℤ, (u.val : ℤ) < v →
        (∀ a ∈ A', ¬ ((u.val : ℤ) + d - n ≤ a.val ∧ (a.val : ℤ) ≤ v + d - n)) →
        ∀ b ∈ B', (u.val : ℤ) < b.val → (b.val : ℤ) ≤ v →
          ∀ z ∈ A' ∪ B', (z = b ∨ G.Adj b z) → (z = u ∨ G.Adj u z)) ∧
      (∀ v ∈ B', ∀ u : ℤ, u < v.val →
        (∀ a ∈ A', ¬ (u - d ≤ a.val ∧ (a.val : ℤ) ≤ v.val - d)) →
        ∀ b ∈ B', u ≤ b.val → (b.val : ℤ) < v.val →
          ∀ z ∈ A' ∪ B', (z = b ∨ G.Adj b z) → (z = v ∨ G.Adj v z)))
    {j_star : ℕ} (hj_star_le : j_star ≤ k)
    (hno_cross : ∀ j : ℕ, j < j_star →
      ¬ (R_lo d δ j ≤ L_hi δ j + 1) ∧ ¬ (bR_lo d δ j ≤ bL_hi n d δ j + 1)) :
    ∀ j : ℕ, j ≤ j_star →
      ∃ A' B' : Set (Fin n), A' ⊆ A₀ ∧ B' ⊆ B₀ ∧ cnInv n d δ A' B' j ∧
        Nonempty ((G.cliqueComplex.restrict V).Realization ≃ₕ
          (G.cliqueComplex.restrict (A' ∪ B')).Realization) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨A₀, B₀, Subset.rfl, Subset.rfl, ?_,
      ⟨by rw [hAB_eq]; exact ContinuousMap.HomotopyEquiv.refl _⟩⟩
    refine ⟨fun x hx1 hx2 ↦ ?_, fun _ x hx1 hx2 ↦ hB_mid ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hA₀_def]; simp only [L_lo] at hx1; simp only [R_hi] at hx2; exact ⟨by omega, by omega⟩
    · simp only [bL_lo] at hx1; omega
    · simp only [bR_hi] at hx2; omega
    · intro x hxB ⟨hx1, hx2⟩
      rw [hB₀_def] at hxB
      simp only [L_lo, L_hi, hδ_def] at hx1 hx2
      rcases hxB with ⟨_, hxb1, _⟩
      omega
    · intro x hxB ⟨hx1, hx2⟩
      rw [hB₀_def] at hxB
      simp only [R_lo, R_hi, hδ_def] at hx1 hx2
      rcases hxB with ⟨_, _, hxb2⟩
      omega
  | succ j ih =>
    intro hj1
    have hj : j < j_star := Nat.lt_of_succ_le hj1
    obtain ⟨A', B', hAA, hBB, hinv, ⟨e_prev⟩⟩ := ih (Nat.le_of_lt hj)
    obtain ⟨hncA, hncB⟩ := hno_cross j hj
    have hA_gap_lt : L_hi δ j + 1 < R_lo d δ j := lt_of_not_ge hncA
    have hB_gap_lt : bL_hi n d δ j + 1 < bR_lo d δ j := lt_of_not_ge hncB
    have hjk : (j : ℤ) + 1 ≤ k := by exact_mod_cast (hj.trans_le hj_star_le)
    have hLj_width : L_lo δ j < L_hi δ j := by
      simp only [L_lo, L_hi]; nlinarith [hδZ]
    have hRj_width : R_lo d δ j < R_hi d δ j := by
      simp only [R_lo, R_hi]; nlinarith [hδZ]
    have hjδ_nn : (0 : ℤ) ≤ (j : ℤ) * (δ + 2) :=
      mul_nonneg (Nat.cast_nonneg j) (by linarith only [hδZ])
    have hL_in_range : 1 ≤ L_lo δ j ∧ L_lo δ j ≤ R_hi d δ j := by
      refine ⟨?_, by linarith only [hLj_width, hA_gap_lt, hRj_width]⟩
      simp only [L_lo]; linarith only [hjδ_nn]
    have hR_in_range : L_lo δ j ≤ R_hi d δ j ∧ R_hi d δ j ≤ (d : ℤ) - 1 := by
      refine ⟨hL_in_range.2, ?_⟩
      simp only [R_hi]; linarith only [hjδ_nn]
    have hL_fin_lt : (L_lo δ j).toNat < n := by
      have := hL_in_range.1; have := hR_in_range.2; omega
    have hR_fin_lt : (R_hi d δ j).toNat < n := by
      have := hL_in_range.1; have := hR_in_range.2; omega
    let uA : Fin n := ⟨(L_lo δ j).toNat, hL_fin_lt⟩
    let vA : Fin n := ⟨(R_hi d δ j).toNat, hR_fin_lt⟩
    have huA_val : (uA.val : ℤ) = L_lo δ j :=
      Int.toNat_of_nonneg (by linarith only [hL_in_range.1])
    have hvA_val : (vA.val : ℤ) = R_hi d δ j :=
      Int.toNat_of_nonneg (by linarith only [hL_in_range.1, hL_in_range.2])
    have huA_mem : uA ∈ A' := hinv.1 uA
      (by linarith only [huA_val]) (by linarith only [huA_val, hL_in_range.2])
    have hvA_mem : vA ∈ A' := hinv.1 vA
      (by linarith only [hvA_val, hL_in_range.2]) (by linarith only [hvA_val])
    obtain ⟨hAL, _, _, _⟩ := hrules_sub A' B' hAA hBB
    let A₁ : Set (Fin n) := {a ∈ A' | ¬ ((uA.val : ℤ) < a.val ∧ (a.val : ℤ) ≤ L_hi δ j)}
    obtain ⟨eA1⟩ := hequiv_restrict_of_ALeft hAL huA_mem (L_hi δ j)
      (by rw [huA_val]; exact hLj_width) (fun b hb ↦ by rw [huA_val]; exact hinv.2.2.1 b hb)
    have hA₁_sub : A₁ ⊆ A₀ := fun _ hx ↦ hAA hx.1
    have hvA_mem1 : vA ∈ A₁ := ⟨hvA_mem, fun h ↦ by
      linarith only [hvA_val, h.2, hA_gap_lt, hRj_width]⟩
    obtain ⟨_, hAR1, _, _⟩ := hrules_sub A₁ B' hA₁_sub hBB
    let A'' : Set (Fin n) := {a ∈ A₁ | ¬ (R_lo d δ j ≤ a.val ∧ (a.val : ℤ) < vA.val)}
    obtain ⟨eA2⟩ := hequiv_restrict_of_ARight hAR1 hvA_mem1 (R_lo d δ j)
      (by rw [hvA_val]; exact hRj_width) (fun b hb ↦ by rw [hvA_val]; exact hinv.2.2.2 b hb)
    have hA''_sub : A'' ⊆ A₀ := fun _ hx ↦ hA₁_sub hx.1
    have hbL_width : bL_lo n d δ j < bL_hi n d δ j := by
      simp only [bL_lo, bL_hi]; nlinarith [hδZ, hjk]
    have hbR_width : bR_lo d δ j < bR_hi d δ j := by
      simp only [bR_lo, bR_hi]; nlinarith [hδZ, hjk]
    have hb_ord : bL_lo n d δ j ≤ bR_hi d δ j := by
      linarith only [hbL_width, hB_gap_lt, hbR_width]
    have hbR_ub : bR_hi d δ j ≤ 2 * (d : ℤ) - 2 := by
      simp only [bR_hi]; linarith only [hjδ_nn]
    have hbL_lb : (n : ℤ) - d + 2 ≤ bL_lo n d δ j := by
      simp only [bL_lo]; linarith only [hjδ_nn]
    have hbR_range : 0 ≤ bR_hi d δ j ∧ bR_hi d δ j ≤ 2 * (d : ℤ) - 2 ∧ bR_hi d δ j < n :=
      ⟨by linarith only [hbL_lb, hb_ord, hdn], hbR_ub, by linarith only [hbR_ub, h2d]⟩
    have hbL_range : (n : ℤ) - d + 2 ≤ bL_lo n d δ j ∧ 0 ≤ bL_lo n d δ j ∧
        bL_lo n d δ j < n :=
      ⟨hbL_lb, by linarith only [hbL_lb, hdn], by linarith only [hb_ord, hbR_range.2.2]⟩
    let uB : Fin n := ⟨(bL_lo n d δ j).toNat, by omega⟩
    let vB : Fin n := ⟨(bR_hi d δ j).toNat, by omega⟩
    have huB_val : (uB.val : ℤ) = bL_lo n d δ j := Int.toNat_of_nonneg hbL_range.2.1
    have hvB_val : (vB.val : ℤ) = bR_hi d δ j := Int.toNat_of_nonneg hbR_range.1
    have huB_mem : uB ∈ B' := hinv.2.1 hb_ord uB
      (by linarith only [huB_val]) (by linarith only [huB_val, hb_ord])
    have hvB_mem : vB ∈ B' := hinv.2.1 hb_ord vB
      (by linarith only [hvB_val, hb_ord]) (by linarith only [hvB_val])
    have hA''_disj_L : ∀ a ∈ A'',
        ¬ ((uB.val : ℤ) + d - n ≤ a.val ∧ (a.val : ℤ) ≤ bL_hi n d δ j + d - n) := by
      intro a ha ⟨ha1, ha2⟩
      simp only [A'', A₁, Set.mem_sep_iff] at ha
      rw [huB_val] at ha1
      rw [huA_val] at ha
      simp only [bL_lo, bL_hi, L_lo, L_hi] at ha1 ha2 ha
      exact ha.1.2 ⟨by linarith only [ha1], by linarith only [ha2]⟩
    have hA''_disj_R : ∀ a ∈ A'',
        ¬ (bR_lo d δ j - d ≤ a.val ∧ (a.val : ℤ) ≤ vB.val - d) := by
      intro a ha ⟨ha1, ha2⟩
      simp only [A'', A₁, Set.mem_sep_iff] at ha
      rw [hvB_val] at ha2
      rw [hvA_val] at ha
      simp only [bR_lo, bR_hi, R_lo, R_hi] at ha1 ha2 ha
      exact ha.2 ⟨by linarith only [ha1], by linarith only [ha2]⟩
    obtain ⟨_, _, hBL1, _⟩ := hrules_sub A'' B' hA''_sub hBB
    let B₁ : Set (Fin n) := {b ∈ B' | ¬ ((uB.val : ℤ) < b.val ∧ (b.val : ℤ) ≤ bL_hi n d δ j)}
    obtain ⟨eB1⟩ := hequiv_restrict_of_BLeft hBL1 huB_mem
      (bL_hi n d δ j) (by rw [huB_val]; exact hbL_width) hA''_disj_L
    have hB₁_sub : B₁ ⊆ B₀ := fun _ hx ↦ hBB hx.1
    have hvB_mem1 : vB ∈ B₁ := ⟨hvB_mem, fun h ↦ by
      linarith only [hvB_val, h.2, hB_gap_lt, hbR_width]⟩
    obtain ⟨_, _, _, hBR1⟩ := hrules_sub A'' B₁ hA''_sub hB₁_sub
    let B'' : Set (Fin n) := {b ∈ B₁ | ¬ (bR_lo d δ j ≤ b.val ∧ (b.val : ℤ) < vB.val)}
    obtain ⟨eB2⟩ := hequiv_restrict_of_BRight hBR1 hvB_mem1
      (bR_lo d δ j) (by rw [hvB_val]; exact hbR_width) hA''_disj_R
    have hB''_sub : B'' ⊆ B₀ := fun _ hx ↦ hB₁_sub hx.1
    refine ⟨A'', B'', hA''_sub, hB''_sub, ?_,
      ⟨((e_prev.trans eA1).trans eA2).trans (eB1.trans eB2)⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx1 hx2
      have hstep1 : L_hi δ j + 1 ≤ L_lo δ ↑(j + 1) := by
        simp only [L_hi, L_lo]; push_cast; linarith only []
      have hstep2 : R_hi d δ ↑(j + 1) ≤ R_lo d δ j - 1 := by
        simp only [R_hi, R_lo]; push_cast; linarith only []
      have hxA' : x ∈ A' := hinv.1 x
        (by linarith only [hx1, hLj_width, hstep1])
        (by linarith only [hx2, hRj_width, hstep2])
      exact ⟨⟨hxA', fun h ↦ by linarith only [h.2, hstep1, hx1]⟩,
        fun h ↦ by linarith only [h.1, hstep2, hx2]⟩
    · intro _ x hx1 hx2
      have hstep1 : bL_hi n d δ j + 1 ≤ bL_lo n d δ ↑(j + 1) := by
        simp only [bL_hi, bL_lo]; push_cast; linarith only []
      have hstep2 : bR_hi d δ ↑(j + 1) ≤ bR_lo d δ j - 1 := by
        simp only [bR_hi, bR_lo]; push_cast; linarith only []
      have hxB' : x ∈ B' := hinv.2.1 hb_ord x
        (by linarith only [hx1, hbL_width, hstep1])
        (by linarith only [hx2, hbR_width, hstep2])
      exact ⟨⟨hxB', fun h ↦ by linarith only [h.2, hstep1, hx1]⟩,
        fun h ↦ by linarith only [h.1, hstep2, hx2]⟩
    · intro x hxB ⟨hx1, hx2⟩
      simp only [L_lo, L_hi] at hx1 hx2
      push_cast at hx1 hx2
      have he1 : ((j : ℤ) + 1) * (δ + 2) = (j : ℤ) * (δ + 2) + δ + 2 := by ring
      have he2 : ((j : ℤ) + 1 + 1) * δ = ((j : ℤ) + 1) * δ + δ := by ring
      have h1 : (uB.val : ℤ) < x.val := by
        rw [huB_val]; simp only [bL_lo]; linarith only [hx1, hδ_def, he1]
      have h2 : (x.val : ℤ) ≤ bL_hi n d δ j := by
        simp only [bL_hi]; linarith only [hx2, hδ_def, he2]
      exact hxB.1.2 ⟨h1, h2⟩
    · intro x hxB ⟨hx1, hx2⟩
      simp only [R_lo, R_hi] at hx1 hx2
      push_cast at hx1 hx2
      have he1 : ((j : ℤ) + 1 + 1) * δ = ((j : ℤ) + 1) * δ + δ := by ring
      have he2 : ((j : ℤ) + 1) * (δ + 2) = (j : ℤ) * (δ + 2) + δ + 2 := by ring
      have h1 : bR_lo d δ j ≤ x.val := by
        simp only [bR_lo]; linarith only [hx1, hδ_def, he1]
      have h2 : (x.val : ℤ) < vB.val := by
        rw [hvB_val]; simp only [bR_hi]; linarith only [hx2, hδ_def, he2]
      exact hxB.2 ⟨h1, h2⟩

/-- **Contractibility of common neighborhoods**: under the step-regime hypotheses
`k / (2k + 1) < (d - 1) / n < d / n < (k + 1) / (2k + 3)`, for every intermediate graph
`C_n^{d - 1} ≤ G ≤ C_n^d`, the realization `|Cl(G|_{N_G(0) ∩ N_G(d)})|` is contractible. -/
theorem contractibleSpace_commonNeighborhood {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hlo : (k : ℝ) / (2 * k + 1) < ((d - 1 : ℕ) : ℝ) / n)
    (hhi : (d : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3))
    {G : SimpleGraph (Fin n)} (hGlo : cyclicPowerGraph n (d - 1) ≤ G)
    (hGhi : G ≤ cyclicPowerGraph n d) :
    let hdn : d < n := by have h2d := (regime_step_arith hk hn hd hlo hhi).2.1; omega
    ContractibleSpace
      (G.cliqueComplex.restrict (G.neighborSet ⟨0, hn⟩ ∩ G.neighborSet ⟨d, hdn⟩)).Realization := by
  have harith := regime_step_arith hk hn hd hlo hhi
  obtain ⟨hδ_nat, h2d, hkδ_nat, hk1δ_nat, hd_big⟩ := harith
  have hdn : d < n := by omega
  set δ : ℤ := (n : ℤ) - 2 * d
  have hδZ : 2 * (k : ℤ) + 3 ≤ δ := by omega
  have h5δ : (5 : ℤ) ≤ δ := by omega
  have hδ_eq : ((n - 2 * d : ℕ) : ℤ) = δ := by dsimp [δ]; omega
  have hkδZ : (k : ℤ) * δ + 2 * k + 2 ≤ d := by
    have h := Int.ofNat_le.mpr hkδ_nat
    push_cast at h
    rwa [hδ_eq] at h
  have hk1δZ : (d : ℤ) + 1 ≤ ((k : ℤ) + 1) * δ := by
    have h := Int.ofNat_le.mpr hk1δ_nat
    push_cast at h
    rwa [hδ_eq] at h
  have hrules := four_gap_domination_rules hk hn hd hlo hhi hGlo hGhi
  dsimp only at hrules
  obtain ⟨⟨hAB_eq, hAB_disj, hB_mid, hA_clq, hB_clq⟩, hrules_sub⟩ := hrules
  set V : Set (Fin n) := G.neighborSet ⟨0, hn⟩ ∩ G.neighborSet ⟨d, hdn⟩
  set A₀ : Set (Fin n) := {x | 1 ≤ x.val ∧ x.val ≤ d - 1}
  set B₀ : Set (Fin n) := {x | x ∈ V ∧ n - d ≤ x.val ∧ x.val ≤ 2 * d}
  let crossA (j : ℕ) : Prop := R_lo d δ j ≤ L_hi δ j + 1
  let crossB (j : ℕ) : Prop := bR_lo d δ j ≤ bL_hi n d δ j + 1
  have hex_cross : ∃ j : ℕ, crossA j ∨ crossB j := by
    refine ⟨k, Or.inl ?_⟩
    simp only [crossA, R_lo, L_hi]
    linarith [hk1δZ]
  classical
  let j_star : ℕ := Nat.find hex_cross
  have hj_star_spec : crossA j_star ∨ crossB j_star := Nat.find_spec hex_cross
  have hj_star_le : j_star ≤ k := Nat.find_min' hex_cross (Or.inl <| by
    simp only [crossA, R_lo, L_hi]; linarith [hk1δZ])
  have hno_cross : ∀ j : ℕ, j < j_star → ¬ crossA j ∧ ¬ crossB j := fun j hj ↦ by
    have hnot := Nat.find_min hex_cross hj
    tauto
  obtain ⟨A', B', hAA, hBB, hinv, ⟨e_star⟩⟩ := commonNeighborhood_inv hk hn hd hlo hhi hGlo hGhi
    h2d hdn δ hδZ rfl V A₀ B₀ rfl rfl hB_mid hAB_eq hrules_sub hj_star_le hno_cross j_star le_rfl
  obtain ⟨hAL, hAR, _, _⟩ := hrules_sub A' B' hAA hBB
  by_cases hcase1 : crossA j_star
  · -- Case 1: A-crossing at j_star
    let y_lo : ℤ := bL_lo n d δ j_star
    let y_hi : ℤ := bR_hi d δ j_star
    have hy_ord : y_lo ≤ y_hi := by
      rcases Nat.eq_zero_or_pos j_star with hj0 | hjpos
      · simp only [y_lo, y_hi, bL_lo, bR_hi, hj0, Nat.cast_zero, zero_mul, add_zero, sub_zero]
        have hkd : δ ≤ (k : ℤ) * δ := le_mul_of_one_le_left (by omega) (by exact_mod_cast hk)
        omega
      · obtain ⟨_, hncB⟩ := hno_cross (j_star - 1) (Nat.pred_lt hjpos.ne')
        dsimp only [crossB] at hncB
        rw [Int.natCast_sub hjpos, Nat.cast_one] at hncB
        have hncB' : bL_hi n d δ (j_star - 1) + 1 < bR_lo d δ (j_star - 1) := lt_of_not_ge hncB
        simp only [bL_hi, bR_lo] at hncB'
        have h2j1δ : (2 * (j_star : ℤ) + 1) * δ ≤ d := by linarith only [hncB']
        have h2j1_le_k : 2 * (j_star : ℤ) + 1 ≤ k := by
          by_contra hgt
          have hge : (k : ℤ) + 1 ≤ 2 * j_star + 1 := by omega
          have hmul := mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ δ)
          linarith only [h2j1δ, hk1δZ, hmul]
        simp only [y_lo, y_hi, bL_lo, bR_hi]
        have hmul : (2 * (j_star : ℤ) + 1) * δ ≤ (k : ℤ) * δ :=
          mul_le_mul_of_nonneg_right h2j1_le_k (by omega)
        nlinarith only [hkδZ, hδZ, h2j1_le_k, hmul]
    have hL_lt_R : L_lo δ j_star < R_hi d δ j_star := by
      simp only [y_lo, y_hi, bL_lo, bR_hi] at hy_ord
      simp only [L_lo, R_hi]
      linarith only [hy_ord, hδZ]
    have hjδ_nn : (0 : ℤ) ≤ (j_star : ℤ) * (δ + 2) := by positivity
    have hy_lo_range : (n : ℤ) - d + 2 ≤ y_lo ∧ y_lo < n := by
      have h1 : (n : ℤ) - d + 2 ≤ y_lo := by simp only [y_lo, bL_lo]; linarith only [hjδ_nn]
      have h2 : y_lo ≤ 2 * (d : ℤ) - 2 := by
        simp only [y_hi, bR_hi] at hy_ord
        linarith only [hy_ord, hjδ_nn]
      omega
    let yFin : Fin n := ⟨y_lo.toNat, by omega⟩
    have hyFin_val : (yFin.val : ℤ) = y_lo := Int.toNat_of_nonneg (by omega)
    have hyFin_mem : yFin ∈ B' := hinv.2.1 hy_ord yFin (by omega) (by omega)
    have hL_range : 1 ≤ L_lo δ j_star ∧ R_hi d δ j_star ≤ (d : ℤ) - 1 := by
      simp only [L_lo, R_hi]; constructor <;> linarith only [hjδ_nn]
    let uFin : Fin n := ⟨(L_lo δ j_star).toNat, by omega⟩
    let vFin : Fin n := ⟨(R_hi d δ j_star).toNat, by omega⟩
    have huFin_val : (uFin.val : ℤ) = L_lo δ j_star := Int.toNat_of_nonneg (by omega)
    have hvFin_val : (vFin.val : ℤ) = R_hi d δ j_star := Int.toNat_of_nonneg (by omega)
    have huFin_mem : uFin ∈ A' := hinv.1 uFin (by omega) (by omega)
    have hvFin_mem : vFin ∈ A' := hinv.1 vFin (by omega) (by omega)
    let v1 : ℤ := min (L_hi δ j_star) (R_hi d δ j_star - 1)
    have hR_width : R_lo d δ j_star + 1 ≤ R_hi d δ j_star := by
      simp only [R_lo, R_hi]; have hjk : (j_star : ℤ) ≤ k := by exact_mod_cast hj_star_le
      linarith only [hδZ, hjk]
    have hv1_gt : L_lo δ j_star < v1 := by
      dsimp only [crossA] at hcase1
      have h1 : R_lo d δ j_star - 1 ≤ v1 := le_min (by omega) (by omega)
      simp only [y_lo, y_hi, bL_lo, bR_hi] at hy_ord
      simp only [R_lo, L_lo] at h1 ⊢
      linarith only [hy_ord, h1]
    let A₁ : Set (Fin n) := {a ∈ A' | ¬ ((uFin.val : ℤ) < a.val ∧ (a.val : ℤ) ≤ v1)}
    obtain ⟨e1⟩ := hequiv_restrict_of_ALeft hAL huFin_mem v1
      (by rw [huFin_val]; exact hv1_gt) (fun b hb ⟨hb1, hb2⟩ ↦ hinv.2.2.1 b hb
        ⟨by linarith only [huFin_val, hb1],
         by linarith only [hb2, min_le_left (L_hi δ j_star) (R_hi d δ j_star - 1)]⟩)
    have hA₁_sub : A₁ ⊆ A₀ := fun _ hx ↦ hAA hx.1
    have hvFin_mem1 : vFin ∈ A₁ := ⟨hvFin_mem, fun h ↦ by
      linarith only [hvFin_val, h.2, min_le_right (L_hi δ j_star) (R_hi d δ j_star - 1)]⟩
    obtain ⟨_, hAR1, _, _⟩ := hrules_sub A₁ B' hA₁_sub hBB
    let u2 : ℤ := max (R_lo d δ j_star) (L_lo δ j_star + 1)
    have hu2_lt : u2 < vFin.val := by
      rw [hvFin_val]; exact max_lt (by omega) (by omega)
    let A₂ : Set (Fin n) := {a ∈ A₁ | ¬ (u2 ≤ a.val ∧ (a.val : ℤ) < vFin.val)}
    obtain ⟨e2⟩ := hequiv_restrict_of_ARight hAR1 hvFin_mem1 u2 hu2_lt
      (fun b hb ⟨hb1, hb2⟩ ↦ hinv.2.2.2 b hb
        ⟨by linarith only [hb1, le_max_left (R_lo d δ j_star) (L_lo δ j_star + 1)],
         by linarith only [hb2, hvFin_val]⟩)
    have hA₂_sub : A₂ ⊆ A₀ := fun _ hx ↦ hA₁_sub hx.1
    have hcontr : ContractibleSpace (G.cliqueComplex.restrict (A₂ ∪ B')).Realization := by
      refine contractible_restrict_of_apex (Or.inr hyFin_mem) (fun z hz hzne ↦ ?_)
      rcases hz with hzA | hzB
      · obtain ⟨hza1, hza2⟩ := hA₂_sub hzA
        have hgap : (z.val : ℤ) ≤ L_lo δ j_star ∨ R_hi d δ j_star ≤ z.val := by
          rcases hzA with ⟨⟨_, hz1⟩, hz2⟩
          by_contra hmid
          have hz_gt : L_lo δ j_star < z.val := by omega
          have hz_lt : (z.val : ℤ) < R_hi d δ j_star := by omega
          by_cases hzv1 : (z.val : ℤ) ≤ v1
          · exact hz1 ⟨by rw [huFin_val]; exact hz_gt, hzv1⟩
          · apply hz2; refine ⟨max_le ?_ (by omega), by rw [hvFin_val]; exact hz_lt⟩
            simp only [v1] at hzv1
            have : L_hi δ j_star < z.val := by omega
            dsimp only [crossA] at hcase1
            omega
        refine hGlo (cyclicPowerGraph_adj_of_int hzne.symm ?_)
        rw [abs_of_nonneg (by omega)]
        rcases hgap with hzL | hzR
        · right; simp only [y_lo, bL_lo, L_lo] at hyFin_val hzL; omega
        · left; simp only [y_lo, y_hi, bL_lo, bR_hi, R_hi] at hyFin_val hy_ord hzR; omega
      · exact hGlo (hB_clq (hBB hyFin_mem) (hBB hzB) hzne.symm)
    exact ((e_star.trans e1).trans e2).contractibleSpace
  · -- Case 2: B-crossing at j_star
    have hcrossB : crossB j_star := hj_star_spec.resolve_left hcase1
    dsimp only [crossA] at hcase1
    dsimp only [crossB] at hcrossB
    have hncA : R_lo d δ j_star > L_hi δ j_star + 1 := lt_of_not_ge hcase1
    have hj_lt_k : j_star < k := by
      rcases Nat.eq_or_lt_of_le hj_star_le with rfl | hlt
      · exfalso; apply hcase1
        simp only [R_lo, L_hi]; linarith only [hk1δZ]
      · exact hlt
    have hjk1 : (j_star : ℤ) + 1 ≤ k := by exact_mod_cast hj_lt_k
    have hLj_width : L_lo δ j_star < L_hi δ j_star := by
      simp only [L_lo, L_hi]; nlinarith only [hδZ, hjk1]
    have hRj_width : R_lo d δ j_star < R_hi d δ j_star := by
      simp only [R_lo, R_hi]; nlinarith only [hδZ, hjk1]
    have hjδ_nn : (0 : ℤ) ≤ (j_star : ℤ) * (δ + 2) := by positivity
    have hL_lt_R : L_lo δ j_star < R_hi d δ j_star := by
      linarith only [hLj_width, hncA, hRj_width]
    have hL_range : 1 ≤ L_lo δ j_star ∧ R_hi d δ j_star ≤ (d : ℤ) - 1 := by
      simp only [L_lo, R_hi]; constructor <;> linarith only [hjδ_nn]
    let uFin : Fin n := ⟨(L_lo δ j_star).toNat, by omega⟩
    let vFin : Fin n := ⟨(R_hi d δ j_star).toNat, by omega⟩
    have huFin_val : (uFin.val : ℤ) = L_lo δ j_star := Int.toNat_of_nonneg (by omega)
    have hvFin_val : (vFin.val : ℤ) = R_hi d δ j_star := Int.toNat_of_nonneg (by omega)
    have huFin_mem : uFin ∈ A' := hinv.1 uFin (by omega) (by omega)
    have hvFin_mem : vFin ∈ A' := hinv.1 vFin (by omega) (by omega)
    let A₁ : Set (Fin n) := {a ∈ A' | ¬ ((uFin.val : ℤ) < a.val ∧ (a.val : ℤ) ≤ L_hi δ j_star)}
    obtain ⟨eA1⟩ := hequiv_restrict_of_ALeft hAL huFin_mem (L_hi δ j_star)
      (by rw [huFin_val]; exact hLj_width) (fun b hb ↦ by rw [huFin_val]; exact hinv.2.2.1 b hb)
    have hA₁_sub : A₁ ⊆ A₀ := fun _ hx ↦ hAA hx.1
    have hvFin_mem1 : vFin ∈ A₁ := ⟨hvFin_mem, fun h ↦ by
      linarith only [hvFin_val, h.2, hncA, hRj_width]⟩
    obtain ⟨_, hAR1, _, _⟩ := hrules_sub A₁ B' hA₁_sub hBB
    let A₂ : Set (Fin n) := {a ∈ A₁ | ¬ (R_lo d δ j_star ≤ a.val ∧ (a.val : ℤ) < vFin.val)}
    obtain ⟨eA2⟩ := hequiv_restrict_of_ARight hAR1 hvFin_mem1
      (R_lo d δ j_star) (by rw [hvFin_val]; exact hRj_width)
      (fun b hb ↦ by rw [hvFin_val]; exact hinv.2.2.2 b hb)
    have hA₂_sub : A₂ ⊆ A₀ := fun _ hx ↦ hA₁_sub hx.1
    let x_lo : ℤ := bL_lo n d δ j_star + 1 - d
    let x_hi : ℤ := bR_hi d δ j_star - 1 - (n - d)
    have h2j1δ : 2 * ((j_star : ℤ) + 1) * δ ≤ d := by
      simp only [R_lo, L_hi] at hncA; linarith only [hncA]
    have h2j2_le_k : 2 * ((j_star : ℤ) + 1) ≤ k := by
      by_contra hgt
      have hge : (k : ℤ) + 1 ≤ 2 * (j_star + 1) := by omega
      have hmul := mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ δ)
      linarith only [h2j1δ, hk1δZ, hmul]
    have hx_ord : x_lo ≤ x_hi := by
      simp only [x_lo, x_hi, bL_lo, bR_hi]
      have hmul : 2 * ((j_star : ℤ) + 1) * δ ≤ (k : ℤ) * δ :=
        mul_le_mul_of_nonneg_right h2j2_le_k (by omega)
      nlinarith only [hkδZ, hδZ, h2j2_le_k, hmul]
    have hx_hi_ub : x_hi ≤ 2 * (d : ℤ) - 2 - (n - d) := by
      simp only [x_hi, bR_hi]; linarith only [hjδ_nn]
    have h5δ' : (5 : ℤ) ≤ ↑n - 2 * ↑d := h5δ
    have hx_in_A0 : 1 ≤ x_lo ∧ x_lo ≤ (d : ℤ) - 1 := by
      simp only [x_lo, bL_lo] at hx_ord ⊢
      constructor
      · linarith only [hjδ_nn, h5δ']
      · linarith only [hx_ord, hx_hi_ub, h5δ']
    have hx_gt_Lhi : L_hi δ j_star < x_lo := by
      simp only [x_lo, bL_lo, L_hi]; linarith only [hjδ_nn]
    have hx_lt_Rlo : x_hi < R_lo d δ j_star := by
      simp only [x_hi, bR_hi, R_lo]; linarith only [hjδ_nn]
    let xFin : Fin n := ⟨x_lo.toNat, by omega⟩
    have hxFin_val : (xFin.val : ℤ) = x_lo := Int.toNat_of_nonneg (by omega)
    have hxFin_mem : xFin ∈ A₂ := by
      have hxA' : xFin ∈ A' := hinv.1 xFin (by omega) (by omega)
      refine ⟨⟨hxA', fun h ↦ by omega⟩, fun h ↦ by omega⟩
    have hb_ord : bL_lo n d δ j_star ≤ bR_hi d δ j_star := by
      simp only [x_lo, x_hi] at hx_ord; omega
    have hbR_ub : bR_hi d δ j_star ≤ 2 * (d : ℤ) - 2 := by
      simp only [bR_hi]; linarith only [hjδ_nn]
    have hbL_lb : (n : ℤ) - d + 2 ≤ bL_lo n d δ j_star := by
      simp only [bL_lo]; linarith only [hjδ_nn]
    have hbR_range : 0 ≤ bR_hi d δ j_star ∧ bR_hi d δ j_star ≤ 2 * (d : ℤ) - 2 ∧
        bR_hi d δ j_star < n :=
      ⟨by linarith only [hbL_lb, hb_ord, hdn], hbR_ub, by linarith only [hbR_ub, h2d]⟩
    have hbL_range : (n : ℤ) - d + 2 ≤ bL_lo n d δ j_star ∧ 0 ≤ bL_lo n d δ j_star ∧
        bL_lo n d δ j_star < n :=
      ⟨hbL_lb, by linarith only [hbL_lb, hdn], by linarith only [hb_ord, hbR_range.2.2]⟩
    let ubFin : Fin n := ⟨(bL_lo n d δ j_star).toNat, by omega⟩
    let vbFin : Fin n := ⟨(bR_hi d δ j_star).toNat, by omega⟩
    have hub_val : (ubFin.val : ℤ) = bL_lo n d δ j_star := Int.toNat_of_nonneg hbL_range.2.1
    have hvb_val : (vbFin.val : ℤ) = bR_hi d δ j_star := Int.toNat_of_nonneg hbR_range.1
    have hub_mem : ubFin ∈ B' := hinv.2.1 hb_ord ubFin
      (by linarith only [hub_val]) (by linarith only [hub_val, hb_ord])
    have hvb_mem : vbFin ∈ B' := hinv.2.1 hb_ord vbFin
      (by linarith only [hvb_val, hb_ord]) (by linarith only [hvb_val])
    let w1 : ℤ := min (bL_hi n d δ j_star) (bR_hi d δ j_star - 1)
    have hbR_width : bR_lo d δ j_star + 2 ≤ bR_hi d δ j_star := by
      simp only [bR_lo, bR_hi]; nlinarith only [hδZ, hjk1]
    have hw1_gt : bL_lo n d δ j_star < w1 := by
      have hw1_1 : bL_lo n d δ j_star < bL_hi n d δ j_star := by
        simp only [bL_lo, bL_hi]; nlinarith only [hδZ, hjk1]
      have hw1_2 : bL_lo n d δ j_star < bR_hi d δ j_star - 1 := by
        simp only [x_lo, x_hi] at hx_ord; linarith only [hx_ord, h5δ']
      exact lt_min hw1_1 hw1_2
    have hA2_gap_L : ∀ a ∈ A₂,
        ¬ ((ubFin.val : ℤ) + d - n ≤ a.val ∧ (a.val : ℤ) ≤ w1 + d - n) := by
      intro a ha ⟨ha1, ha2⟩
      simp only [A₂, A₁, Set.mem_sep_iff] at ha
      have hw1_le : w1 ≤ bL_hi n d δ j_star := min_le_left _ _
      rw [hub_val] at ha1
      rw [huFin_val] at ha
      simp only [bL_lo, bL_hi, L_lo, L_hi] at ha1 ha2 hw1_le ha
      exact ha.1.2 ⟨by linarith only [ha1], by linarith only [ha2, hw1_le]⟩
    obtain ⟨_, _, hBL2, _⟩ := hrules_sub A₂ B' hA₂_sub hBB
    let B₁ : Set (Fin n) := {b ∈ B' | ¬ ((ubFin.val : ℤ) < b.val ∧ (b.val : ℤ) ≤ w1)}
    obtain ⟨eB1⟩ := hequiv_restrict_of_BLeft hBL2 hub_mem w1
      (by rw [hub_val]; exact hw1_gt) hA2_gap_L
    have hB₁_sub : B₁ ⊆ B₀ := fun _ hx ↦ hBB hx.1
    have hvb_mem1 : vbFin ∈ B₁ := ⟨hvb_mem, fun h ↦ by
      linarith only [hvb_val, h.2, min_le_right (bL_hi n d δ j_star) (bR_hi d δ j_star - 1)]⟩
    let w2 : ℤ := max (bR_lo d δ j_star) (bL_lo n d δ j_star + 1)
    have hw2_lt : w2 < vbFin.val := by
      rw [hvb_val]; exact max_lt (by omega) (by omega)
    have hA2_gap_R : ∀ a ∈ A₂,
        ¬ (w2 - d ≤ a.val ∧ (a.val : ℤ) ≤ vbFin.val - d) := by
      intro a ha ⟨ha1, ha2⟩
      simp only [A₂, A₁, Set.mem_sep_iff] at ha
      have hw2_ge : bR_lo d δ j_star ≤ w2 := le_max_left _ _
      rw [hvb_val] at ha2
      rw [hvFin_val] at ha
      simp only [bR_lo, bR_hi, R_lo, R_hi] at ha1 ha2 hw2_ge ha
      exact ha.2 ⟨by linarith only [ha1, hw2_ge], by linarith only [ha2]⟩
    obtain ⟨_, _, _, hBR2⟩ := hrules_sub A₂ B₁ hA₂_sub hB₁_sub
    let B₂ : Set (Fin n) := {b ∈ B₁ | ¬ (w2 ≤ b.val ∧ (b.val : ℤ) < vbFin.val)}
    obtain ⟨eB2⟩ := hequiv_restrict_of_BRight hBR2 hvb_mem1 w2
      hw2_lt hA2_gap_R
    have hB₂_sub : B₂ ⊆ B₀ := fun _ hx ↦ hB₁_sub hx.1
    have hcontr : ContractibleSpace (G.cliqueComplex.restrict (A₂ ∪ B₂)).Realization := by
      refine contractible_restrict_of_apex (Or.inl hxFin_mem) (fun z hz hzne ↦ ?_)
      rcases hz with hzA | hzB
      · exact hGlo (hA_clq (hA₂_sub hxFin_mem) (hA₂_sub hzA) hzne.symm)
      · obtain ⟨_, hzb1, hzb2⟩ := hB₂_sub hzB
        have hgap : (z.val : ℤ) ≤ bL_lo n d δ j_star ∨ bR_hi d δ j_star ≤ z.val := by
          rcases hzB with ⟨⟨_, hz1⟩, hz2⟩
          by_contra hmid
          have hz_gt : bL_lo n d δ j_star < z.val := by omega
          have hz_lt : (z.val : ℤ) < bR_hi d δ j_star := by omega
          by_cases hzw1 : (z.val : ℤ) ≤ w1
          · exact hz1 ⟨by rw [hub_val]; exact hz_gt, hzw1⟩
          · apply hz2; refine ⟨max_le ?_ (by omega), by rw [hvb_val]; exact hz_lt⟩
            simp only [w1] at hzw1
            have : bL_hi n d δ j_star < z.val := by omega
            omega
        refine hGlo (cyclicPowerGraph_adj_of_int hzne.symm ?_)
        rw [abs_of_nonpos (by rw [hxFin_val]; omega)]
        have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        rcases hgap with hzL | hzR
        · left; rw [hxFin_val, hd1]; simp only [x_lo]; linarith only [hzL]
        · right; rw [hxFin_val, hd1]
          simp only [x_lo, x_hi] at hx_ord ⊢; linarith only [hx_ord, hzR]
    exact (((e_star.trans eA1).trans eA2).trans (eB1.trans eB2)).contractibleSpace

end CommonNeighborhoodContractible

/-! ### 3. Homotopy Invariance of Cyclic Power Graph Inclusions -/

section CyclicPowerInclusion

private lemma mod_eq_sub_of_lt_two {a n : ℕ} (ha1 : n ≤ a) (ha2 : a < 2 * n) :
    a % n = a - n := by
  rw [Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt (by omega)]

private def realizationHomeomorphOfGraphEq {ι : Type*}
    {G₁ G₂ : SimpleGraph ι} (h : G₁ = G₂) :
    G₁.cliqueComplex.Realization ≃ₜ G₂.cliqueComplex.Realization := by
  subst h; exact Homeomorph.refl _

private lemma cyclicPowerGraph_step_homotopyEquiv {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hlo : (k : ℝ) / (2 * k + 1) < ((d - 1 : ℕ) : ℝ) / n)
    (hhi : (d : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3)) :
    ∃ e : (cyclicPowerGraph n (d - 1)).cliqueComplex.Realization ≃ₕ
        (cyclicPowerGraph n d).cliqueComplex.Realization,
      e.toFun = (SimplicialMap.inclusion (SimpleGraph.cliqueComplex_mono
        (cyclicPowerGraph_mono (Nat.sub_le d 1)))).realizationMap := by
  have harith := regime_step_arith hk hn hd hlo hhi
  have h2d : 2 * d < n := harith.2.1
  have hdn : d < n := by omega
  let stepGraph (m : ℕ) : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ (cyclicPowerGraph n (d - 1)).Adj x y ∨
        ∃ i : ℕ, i < min m n ∧
          ((x.val = i ∧ y.val = (i + d) % n) ∨ (y.val = i ∧ x.val = (i + d) % n))
      symm := ⟨@fun x y h ↦ by
        rcases h with h0 | ⟨i, hi, h1 | h1⟩
        · exact Or.inl h0.symm
        · exact Or.inr ⟨i, hi, Or.inr h1⟩
        · exact Or.inr ⟨i, hi, Or.inl h1⟩⟩
      loopless := ⟨fun x h ↦ by
        rcases h with h0 | ⟨i, hi, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩
        · exact (cyclicPowerGraph n (d - 1)).loopless.irrefl x h0
        · rw [hx1] at hx2
          by_cases hlt : i + d < n
          · rw [Nat.mod_eq_of_lt hlt] at hx2; omega
          · rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at hx2; omega
        · rw [hx1] at hx2
          by_cases hlt : i + d < n
          · rw [Nat.mod_eq_of_lt hlt] at hx2; omega
          · rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at hx2; omega⟩ }
  have hstep_0 : stepGraph 0 = cyclicPowerGraph n (d - 1) := by
    ext x y; simp [stepGraph]
  have hstep_n : stepGraph n = cyclicPowerGraph n d := by
    ext x y
    constructor
    · intro h
      rcases h with h0 | ⟨i, _, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
      · exact cyclicPowerGraph_mono (Nat.sub_le d 1) h0
      · refine cyclicPowerGraph_adj_of_int
          (by intro h; have h1 := congrArg Fin.val h; rw [hy] at h1
              by_cases hsum : x.val + d < n
              · rw [Nat.mod_eq_of_lt hsum] at h1; omega
              · rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at h1; omega) ?_
        by_cases hsum : x.val + d < n
        · rw [Nat.mod_eq_of_lt hsum] at hy; left; rw [abs_of_nonpos (by omega)]; omega
        · have hmod : (x.val + d) % n = x.val + d - n :=
            mod_eq_sub_of_lt_two (by omega) (by omega)
          rw [hmod] at hy; right; rw [abs_of_nonneg (by omega)]; omega
      · refine cyclicPowerGraph_adj_of_int
          (by intro h; have h1 := congrArg Fin.val h; rw [hx] at h1
              by_cases hsum : y.val + d < n
              · rw [Nat.mod_eq_of_lt hsum] at h1; omega
              · rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at h1; omega) ?_
        by_cases hsum : y.val + d < n
        · rw [Nat.mod_eq_of_lt hsum] at hx; left; rw [abs_of_nonneg (by omega)]; omega
        · have hmod : (y.val + d) % n = y.val + d - n :=
            mod_eq_sub_of_lt_two (by omega) (by omega)
          rw [hmod] at hx; right; rw [abs_of_nonpos (by omega)]; omega
    · intro hadj
      by_cases h0 : (cyclicPowerGraph n (d - 1)).Adj x y
      · exact Or.inl h0
      · right
        have hne := hadj.1
        have hc := int_bounds_of_cyclicPowerGraph_adj hadj
        have hc_eq : (cyclicDist n x y : ℕ) = d := by
          have := hadj.2
          have hnot : ¬ cyclicDist n x y ≤ d - 1 := fun hc1 ↦ h0 ⟨hne, hc1⟩
          omega
        rw [← Int.ofNat_inj, cyclicDist_eq_min_int] at hc_eq
        rcases le_total x.val y.val with hxy | hyx
        · have hd_or : (y.val : ℤ) - x.val = d ∨ (n : ℤ) - (y.val - x.val) = d := by
            rw [abs_of_nonpos (by omega)] at hc_eq; omega
          rcases hd_or with h1 | h2
          · refine ⟨x.val, by simp [x.isLt], Or.inl ⟨rfl, ?_⟩⟩
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · refine ⟨y.val, by simp [y.isLt], Or.inr ⟨rfl, ?_⟩⟩
            have hmod : (y.val + d) % n = y.val + d - n :=
              mod_eq_sub_of_lt_two (by omega) (by omega)
            rw [hmod]; omega
        · have hd_or : (x.val : ℤ) - y.val = d ∨ (n : ℤ) - (x.val - y.val) = d := by
            rw [abs_of_nonneg (by omega)] at hc_eq; omega
          rcases hd_or with h1 | h2
          · refine ⟨y.val, by simp [y.isLt], Or.inr ⟨rfl, ?_⟩⟩
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · refine ⟨x.val, by simp [x.isLt], Or.inl ⟨rfl, ?_⟩⟩
            have hmod : (x.val + d) % n = x.val + d - n :=
              mod_eq_sub_of_lt_two (by omega) (by omega)
            rw [hmod]; omega
  have hstep_mono : ∀ m, stepGraph m ≤ stepGraph (m + 1) := fun m x y h ↦ by
    rcases h with h0 | ⟨i, hi, hxy⟩
    · exact Or.inl h0
    · exact Or.inr ⟨i, lt_of_lt_of_le hi (min_le_min_right n (Nat.le_succ m)), hxy⟩
  have hstep_bounds : ∀ m, cyclicPowerGraph n (d - 1) ≤ stepGraph m ∧
      stepGraph m ≤ cyclicPowerGraph n d := fun m ↦ by
    constructor
    · exact fun x y h ↦ Or.inl h
    · intro x y h
      rw [← hstep_n]
      rcases h with h0 | ⟨i, hi, hxy⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, lt_of_lt_of_le hi (le_min (Nat.min_le_right m n) (Nat.min_le_right m n)),
          hxy⟩
  have hchain : ∀ m : ℕ, m ≤ n →
      ∃ e : (stepGraph 0).cliqueComplex.Realization ≃ₕ (stepGraph m).cliqueComplex.Realization,
        e.toFun = (SimplicialMap.inclusion (SimpleGraph.cliqueComplex_mono (by
          have h0m : ∀ t, stepGraph 0 ≤ stepGraph t := fun t ↦ by
            induction t with
            | zero => exact le_rfl
            | succ t ih => exact le_trans ih (hstep_mono t)
          exact h0m m))).realizationMap := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨ContinuousMap.HomotopyEquiv.refl _, ?_⟩
      ext x v; simp
    | succ m ih =>
      intro hm1
      have hmn : m < n := hm1
      obtain ⟨e_prev, he_prev⟩ := ih (Nat.le_of_lt hmn)
      let um : Fin n := ⟨m, hmn⟩
      let vm : Fin n := ⟨(m + d) % n, Nat.mod_lt _ hn⟩
      have huvm_ne : um ≠ vm := fun h ↦ by
        have h1 := congrArg Fin.val h
        change m = (m + d) % n at h1
        by_cases hmd : m + d < n
        · rw [Nat.mod_eq_of_lt hmd] at h1; omega
        · rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at h1; omega
      have hnuv : ¬ (stepGraph m).Adj um vm := by
        rintro (h0 | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have h0' := int_bounds_of_cyclicPowerGraph_adj h0
          have hum : (um.val : ℤ) = m := rfl
          have hmv : vm.val = (m + d) % n := rfl
          by_cases hsum : m + d < n
          · rw [Nat.mod_eq_of_lt hsum] at hmv
            rw [hum, show (vm.val : ℤ) = m + d by omega, abs_of_nonpos (by omega)] at h0'
            omega
          · have hmod : (m + d) % n = m + d - n :=
              mod_eq_sub_of_lt_two (by omega) (by omega)
            rw [hmod] at hmv
            rw [hum, show (vm.val : ℤ) = (m : ℤ) + d - n by omega,
              abs_of_nonneg (by omega)] at h0'
            omega
        · simp only [um, lt_min_iff] at h1 hi; omega
        · have hi_lt : i < m := (lt_min_iff.mp hi).1
          have hmod1 : (i + d) % n = m := h2.symm
          have hmod2 : (m + d) % n = i := h1
          by_cases hid : i + d < n <;> by_cases hmd : m + d < n
          · rw [Nat.mod_eq_of_lt hid] at hmod1
            rw [Nat.mod_eq_of_lt hmd] at hmod2
            omega
          · rw [Nat.mod_eq_of_lt hid] at hmod1
            rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at hmod2
            omega
          · rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at hmod1
            rw [Nat.mod_eq_of_lt hmd] at hmod2
            omega
          · rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at hmod1
            rw [mod_eq_sub_of_lt_two (by omega) (by omega)] at hmod2
            omega
      have hdiff : ∀ a b : Fin n, (stepGraph (m + 1)).Adj a b ↔
          (stepGraph m).Adj a b ∨ (a = um ∧ b = vm) ∨ (a = vm ∧ b = um) := by
        intro a b
        constructor
        · rintro (h0 | ⟨i, hi, h1 | h1⟩)
          · exact Or.inl (Or.inl h0)
          · by_cases him : i = m
            · subst him; exact Or.inr (Or.inl ⟨Fin.ext h1.1, Fin.ext h1.2⟩)
            · exact Or.inl (Or.inr ⟨i, by omega, Or.inl h1⟩)
          · by_cases him : i = m
            · subst him; exact Or.inr (Or.inr ⟨Fin.ext h1.2, Fin.ext h1.1⟩)
            · exact Or.inl (Or.inr ⟨i, by omega, Or.inr h1⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hstep_mono m h
          · exact Or.inr ⟨m, by omega, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨m, by omega, Or.inr ⟨rfl, rfl⟩⟩
      let ρ : Fin n ≃ Fin n :=
        { toFun := fun x ↦ ⟨(x.val + n - m) % n, Nat.mod_lt _ hn⟩
          invFun := fun y ↦ ⟨(y.val + m) % n, Nat.mod_lt _ hn⟩
          left_inv := fun x ↦ Fin.ext (by
            have hxlt := x.isLt
            dsimp only
            by_cases hxm : m ≤ x.val
            · have h1 : (x.val + n - m) % n = x.val - m := by
                rw [mod_eq_sub_of_lt_two (by omega) (by omega)]; omega
              rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
            · have h1 : (x.val + n - m) % n = x.val + n - m := Nat.mod_eq_of_lt (by omega)
              rw [h1, mod_eq_sub_of_lt_two (by omega) (by omega)]; omega)
          right_inv := fun y ↦ Fin.ext (by
            have hylt := y.isLt
            dsimp only
            by_cases hym : y.val + m < n
            · have h1 : (y.val + m) % n = y.val + m := Nat.mod_eq_of_lt hym
              rw [h1, mod_eq_sub_of_lt_two (by omega) (by omega)]; omega
            · have h1 : (y.val + m) % n = y.val + m - n :=
                mod_eq_sub_of_lt_two (by omega) (by omega)
              rw [h1, Nat.mod_eq_of_lt (by omega)]; omega) }
      have hρ_dist : ∀ x y : Fin n, cyclicDist n (ρ x) (ρ y) = cyclicDist n x y := by
        intro x y
        rw [← Int.ofNat_inj, cyclicDist_eq_min_int, cyclicDist_eq_min_int]
        have hx : (ρ x).val = (x.val + n - m) % n := rfl
        have hy : (ρ y).val = (y.val + n - m) % n := rfl
        by_cases hxm : m ≤ x.val <;> by_cases hym : m ≤ y.val
        · rw [hx, hy, mod_eq_sub_of_lt_two (by omega) (by omega),
            mod_eq_sub_of_lt_two (by omega) (by omega)]
          have : ((x.val + n - m - n : ℕ) : ℤ) - ((y.val + n - m - n : ℕ) : ℤ) =
              (x.val : ℤ) - y.val := by omega
          rw [this]
        · rw [hx, hy, mod_eq_sub_of_lt_two (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
          have h1 : ((x.val + n - m - n : ℕ) : ℤ) - ((y.val + n - m : ℕ) : ℤ) =
              (x.val : ℤ) - y.val - n := by omega
          rw [h1, abs_of_nonpos (by omega), abs_of_nonneg (by omega)]; omega
        · rw [hx, hy, Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_lt_two (by omega) (by omega)]
          have h1 : ((x.val + n - m : ℕ) : ℤ) - ((y.val + n - m - n : ℕ) : ℤ) =
              (x.val : ℤ) - y.val + n := by omega
          rw [h1, abs_of_nonneg (by omega), abs_of_nonpos (by omega)]; omega
        · rw [hx, hy, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have h1 : ((x.val + n - m : ℕ) : ℤ) - ((y.val + n - m : ℕ) : ℤ) =
              (x.val : ℤ) - y.val := by omega
          rw [h1]
      let G' : SimpleGraph (Fin n) := (stepGraph m).map ρ.toEmbedding
      have hG'_lo : cyclicPowerGraph n (d - 1) ≤ G' := fun a b hab ↦ by
        refine ⟨hab.1, ρ.symm a, ρ.symm b, (hstep_bounds m).1 ?_, ρ.apply_symm_apply a,
          ρ.apply_symm_apply b⟩
        refine ⟨fun h ↦ hab.1 (by rw [← ρ.apply_symm_apply a, ← ρ.apply_symm_apply b, h]), ?_⟩
        rw [← hρ_dist, ρ.apply_symm_apply, ρ.apply_symm_apply]
        exact hab.2
      have hG'_hi : G' ≤ cyclicPowerGraph n d := fun a b ⟨_, x, y, hxy, ha, hb⟩ ↦ by
        have hxa : ρ x = a := ha
        have hyb : ρ y = b := hb
        subst hxa hyb
        have hxy' := (hstep_bounds m).2 hxy
        refine ⟨fun h ↦ hxy'.1 (ρ.injective h), ?_⟩
        rw [hρ_dist]; exact hxy'.2
      have hρ_um : ρ um = ⟨0, hn⟩ := Fin.ext (by simp [ρ, um])
      have hρ_vm : ρ vm = ⟨d, hdn⟩ := Fin.ext (by
        change ((m + d) % n + n - m) % n = d
        by_cases hmd : m + d < n
        · have h1 : (m + d) % n = m + d := Nat.mod_eq_of_lt hmd
          rw [h1, mod_eq_sub_of_lt_two (by omega) (by omega)]; omega
        · have h1 : (m + d) % n = m + d - n := mod_eq_sub_of_lt_two (by omega) (by omega)
          rw [h1, Nat.mod_eq_of_lt (by omega)]; omega)
      let Nm := (stepGraph m).neighborSet um ∩ (stepGraph m).neighborSet vm
      let N' := G'.neighborSet ⟨0, hn⟩ ∩ G'.neighborSet ⟨d, hdn⟩
      have hρ_mem : ∀ x : Fin n, x ∈ Nm ↔ ρ x ∈ N' := fun x ↦ by
        simp only [Nm, N', Set.mem_inter_iff, SimpleGraph.mem_neighborSet, G',
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨fun h ↦ h1.ne (ρ.injective (hρ_um.trans h)), um, x, h1, hρ_um, rfl⟩,
            ⟨fun h ↦ h2.ne (ρ.injective (hρ_vm.trans h)), vm, x, h2, hρ_vm, rfl⟩⟩
        · rintro ⟨⟨_, a, b, hab, ha, hb⟩, ⟨_, c, e, hce, hc, he⟩⟩
          have ha' : a = um := ρ.injective (ha.trans hρ_um.symm)
          have hb' : b = x := ρ.injective hb
          have hc' : c = vm := ρ.injective (hc.trans hρ_vm.symm)
          have he' : e = x := ρ.injective he
          exact ⟨ha' ▸ hb' ▸ hab, hc' ▸ he' ▸ hce⟩
      let isoF : SimplicialMap
          ((stepGraph m).cliqueComplex.restrict Nm).toPreAbstractSimplicialComplex
          (G'.cliqueComplex.restrict N').toPreAbstractSimplicialComplex :=
        { toFun := fun x ↦ ⟨ρ x.1, (hρ_mem x.1).mp x.2⟩
          map_face' := fun σ hσ ↦ by
            rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
              AbstractSimplicialComplex.mem_restrict_iff] at hσ ⊢
            rw [SimpleGraph.mem_cliqueComplex_iff] at hσ ⊢
            obtain ⟨w, hw⟩ := hσ.1
            rw [@Finset.mem_image _ _ (Classical.decEq _)] at hw
            obtain ⟨x₀, hx₀, _⟩ := hw
            refine ⟨⟨ρ x₀.1, by
              rw [@Finset.mem_image _ _ (Classical.decEq _)]
              exact ⟨⟨ρ x₀.1, (hρ_mem x₀.1).mp x₀.2⟩,
                by rw [Finset.mem_image]; exact ⟨x₀, hx₀, rfl⟩, rfl⟩⟩,
              fun a ha b hb hab ↦ ?_⟩
            rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)] at ha hb
            obtain ⟨_, ha1, rfl⟩ := ha
            obtain ⟨_, hb1, rfl⟩ := hb
            rw [Finset.mem_image] at ha1 hb1
            obtain ⟨x, hx, rfl⟩ := ha1
            obtain ⟨y, hy, rfl⟩ := hb1
            exact ⟨fun h ↦ hab h, x.1, y.1,
              hσ.2 (by rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)]
                       exact ⟨x, hx, rfl⟩)
                   (by rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)]
                       exact ⟨y, hy, rfl⟩)
                   (fun h ↦ hab (congrArg ρ h)),
              rfl, rfl⟩ }
      let isoB : SimplicialMap (G'.cliqueComplex.restrict N').toPreAbstractSimplicialComplex
          ((stepGraph m).cliqueComplex.restrict Nm).toPreAbstractSimplicialComplex :=
        { toFun := fun y ↦ ⟨ρ.symm y.1, (hρ_mem _).mpr (by rw [ρ.apply_symm_apply]; exact y.2)⟩
          map_face' := fun σ hσ ↦ by
            rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
              AbstractSimplicialComplex.mem_restrict_iff] at hσ ⊢
            rw [SimpleGraph.mem_cliqueComplex_iff] at hσ ⊢
            obtain ⟨w, hw⟩ := hσ.1
            rw [@Finset.mem_image _ _ (Classical.decEq _)] at hw
            obtain ⟨x₀, hx₀, _⟩ := hw
            refine ⟨⟨ρ.symm x₀.1, by
              rw [@Finset.mem_image _ _ (Classical.decEq _)]
              exact ⟨⟨ρ.symm x₀.1, (hρ_mem _).mpr (by rw [ρ.apply_symm_apply]; exact x₀.2)⟩,
                by rw [Finset.mem_image]; exact ⟨x₀, hx₀, rfl⟩, rfl⟩⟩,
              fun a ha b hb hab ↦ ?_⟩
            rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)] at ha hb
            obtain ⟨_, ha1, rfl⟩ := ha
            obtain ⟨_, hb1, rfl⟩ := hb
            rw [Finset.mem_image] at ha1 hb1
            obtain ⟨x, hx, rfl⟩ := ha1
            obtain ⟨y, hy, rfl⟩ := hb1
            have hxy : x.1 ≠ y.1 := fun h ↦ hab (congrArg ρ.symm h)
            obtain ⟨_, u0, v0, huv0, hu0, hv0⟩ :=
              hσ.2 (by rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)]
                       exact ⟨x, hx, rfl⟩)
                   (by rw [Finset.mem_coe, @Finset.mem_image _ _ (Classical.decEq _)]
                       exact ⟨y, hy, rfl⟩) hxy
            have h1 : ρ.symm x.1 = u0 := ρ.symm_apply_eq.mpr hu0.symm
            have h2 : ρ.symm y.1 = v0 := ρ.symm_apply_eq.mpr hv0.symm
            change (stepGraph m).Adj (ρ.symm x.1) (ρ.symm y.1)
            rwa [h1, h2] }
      have hiso_lr : isoB.comp isoF = SimplicialMap.id _ :=
        DFunLike.ext _ _ fun x ↦ by
          rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
          exact Subtype.ext (ρ.symm_apply_apply x.1)
      have hiso_rl : isoF.comp isoB = SimplicialMap.id _ :=
        DFunLike.ext _ _ fun y ↦ by
          rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
          exact Subtype.ext (ρ.apply_symm_apply y.1)
      have he_iso := isoF.realizationHomeomorph isoB hiso_lr hiso_rl
      have hcN' : ContractibleSpace (G'.cliqueComplex.restrict N').Realization :=
        contractibleSpace_commonNeighborhood hk hn hd hlo hhi hG'_lo hG'_hi
      have hcNm : ContractibleSpace ((stepGraph m).cliqueComplex.restrict Nm).Realization :=
        he_iso.contractibleSpace
      obtain ⟨e_step, he_step⟩ := homotopyEquiv_inclusion_of_contractible_commonNeighborhood
        (hstep_mono m) huvm_ne hnuv hdiff hcNm
      refine ⟨e_prev.trans e_step, ?_⟩
      change e_step.toFun.comp e_prev.toFun = _
      rw [he_step, he_prev, ← SimplicialMap.realizationMap_comp]
      ext x v
      simp
  obtain ⟨e0, he0⟩ := hchain n le_rfl
  let e_left : (cyclicPowerGraph n (d - 1)).cliqueComplex.Realization ≃ₜ
      (stepGraph 0).cliqueComplex.Realization :=
    realizationHomeomorphOfGraphEq hstep_0.symm
  let e_right : (stepGraph n).cliqueComplex.Realization ≃ₜ
      (cyclicPowerGraph n d).cliqueComplex.Realization :=
    realizationHomeomorphOfGraphEq hstep_n
  refine ⟨(e_left.toHomotopyEquiv.trans e0).trans e_right.toHomotopyEquiv, ?_⟩
  ext x v
  have hx : ∀ (g₁ g₂ : SimpleGraph (Fin n)) (h : g₁ = g₂) (z : g₁.cliqueComplex.Realization)
      (u : Fin n), ((realizationHomeomorphOfGraphEq h z).1 : Fin n → ℝ) u = z.1 u := by
    intro g₁ g₂ h z u; subst h; rfl
  change ((e_right (e0 (e_left x))).1 : Fin n → ℝ) v = _
  rw [hx _ _ hstep_n _ v, show e0 (e_left x) = e0.toFun (e_left x) from rfl, he0,
    SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
    SimplicialMap.coe_inclusion, SimplicialMap.coe_inclusion, Finsupp.mapDomain_id,
    Finsupp.mapDomain_id]
  congr 1; ext w
  exact hx _ _ hstep_0.symm x w

/-- **Homotopy invariance of cyclic power graph inclusions**: for `k ≥ 1`, `n ≥ 1`, `d₁ ≤ d₂`,
and `k / (2k + 1) < d₁ / n ≤ d₂ / n < (k + 1) / (2k + 3)`, the canonical simplicial inclusion
`Cl(C_n^{d₁}) ↪ Cl(C_n^{d₂})` induces a homotopy equivalence on geometric realizations. -/
theorem homotopyEquiv_inclusion_cyclicPowerGraph {k n d₁ d₂ : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hd : d₁ ≤ d₂) (hlo : (k : ℝ) / (2 * k + 1) < (d₁ : ℝ) / n)
    (hhi : (d₂ : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3)) :
    ∃ e : (cyclicPowerGraph n d₁).cliqueComplex.Realization ≃ₕ
        (cyclicPowerGraph n d₂).cliqueComplex.Realization,
      e.toFun = (SimplicialMap.inclusion
        (SimpleGraph.cliqueComplex_mono (cyclicPowerGraph_mono hd))).realizationMap := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m with
  | zero =>
    refine ⟨ContinuousMap.HomotopyEquiv.refl _, ?_⟩
    ext x v
    simp
  | succ m ih =>
    have hhi_m : ((d₁ + m : ℕ) : ℝ) / n < (k + 1 : ℝ) / (2 * k + 3) := by
      have hm_le : ((d₁ + m : ℕ) : ℝ) ≤ (d₁ + (m + 1) : ℕ) := by exact_mod_cast Nat.le_succ _
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hm_le (Nat.cast_nonneg n)) hhi
    have hlo_m : (k : ℝ) / (2 * k + 1) < (((d₁ + (m + 1) - 1 : ℕ)) : ℝ) / n := by
      simpa [Nat.add_assoc] using hlo.trans_le
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right d₁ m) (Nat.cast_nonneg n))
    obtain ⟨e1, he1⟩ := ih (Nat.le_add_right d₁ m) hhi_m
    obtain ⟨e2, he2⟩ := cyclicPowerGraph_step_homotopyEquiv hk hn (by omega) hlo_m hhi
    refine ⟨e1.trans e2, ?_⟩
    change e2.toFun.comp e1.toFun = _
    rw [he2, he1, ← SimplicialMap.realizationMap_comp]
    ext x v
    simp

end CyclicPowerInclusion

end PaperLib.CircleVietorisRips
