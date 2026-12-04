/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Algebra.Order.Group.Action.End

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Cubic Edge-Transitive Graphs and Stabilizer Prime Bounds

This module establishes vertex-stabilizer prime restrictions and the order-$8$ base case for
finite connected $3$-regular edge-transitive simple graphs under standard Lean axioms, together
with an irregular order-$8$ sharpness witness.

## Main definitions

None (all results operate directly on `SimpleGraph`, `SimpleGraph.IsEdgeTransitive`, and
`SimpleGraph.IsVertexTransitive`).

## Main results

- `PaperLib.SimpleGraph.prime_le_three_of_dvd_natCard_stabilizer_of_cubic`: in any finite
  connected $3$-regular simple graph, every prime dividing $|\mathrm{Stab}_{\mathrm{Aut}(G)}(u)|$
  is $\le 3$.
- `PaperLib.SimpleGraph.isVertexTransitive_of_cubic_isEdgeTransitive_card_eight`: every finite
  connected $3$-regular edge-transitive simple graph on $8 = 4 \cdot 2$ vertices is
  vertex-transitive.
- `PaperLib.SimpleGraph.completeBipartiteGraph_two_six_not_isVertexTransitive`: order-$8$ sharpness
  witness showing $3$-regularity cannot be dropped.

## References

- J. Folkman, *Regular line-symmetric graphs*, J. Combin. Theory **3** (1967), 215–232,
  doi:10.1016/S0021-9800(67)80069-3.
- D. M. Goldschmidt, *Automorphisms of trivalent graphs*, Ann. of Math. (2) **111** (1980),
  377–406, doi:10.2307/1971203.
- Z. P. Lu, C. Q. Wang, and M. Y. Xu, *On semisymmetric cubic graphs of order $6p^2$*,
  Sci. China Ser. A **47** (2004), 1–17, doi:10.1360/02ys0241.
- M. Conder, A. Malnič, D. Marušič, and P. Potočnik, *A census of semisymmetric cubic graphs on
  up to 768 vertices*, J. Algebraic Combin. **23** (2006), 255–294,
  doi:10.1007/s10801-006-7397-3.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Cubic Stabilizer Prime Bound and Order-$8$ Base Case Under Standard Lean Axioms -/

section CubicBaseCases

/-- **Prime Divisors of Cubic Vertex Stabilizers**: in any finite connected $3$-regular simple graph
$G$, every prime $q$ dividing `Nat.card (MulAction.stabilizer (G ≃g G) u)` satisfies $q \le 3$. -/
theorem prime_le_three_of_dvd_natCard_stabilizer_of_cubic
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3) (u : V) {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ Nat.card (MulAction.stabilizer (G ≃g G) u)) :
    q ≤ 3 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Finite (G ≃g G) :=
    Finite.of_injective (fun φ : G ≃g G ↦ (φ : V → V)) DFunLike.coe_injective
  let S := MulAction.stabilizer (G ≃g G) u
  let _ : Fintype S := Fintype.ofFinite S
  by_contra hgt3
  have _ : Fact q.Prime := ⟨hq⟩
  have hdvd' : q ∣ Fintype.card S := Nat.card_eq_fintype_card (α := S) ▸ hdvd
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card q hdvd'
  let g₀ : G ≃g G := g.1
  have hg₀_ord : orderOf g₀ = q := (Subgroup.orderOf_coe g).trans hg_ord
  have hstep : ∀ {x y : V}, g₀ x = x → G.Adj x y → g₀ y = y := by
    intro x y hgx hxy
    have hfix_pow : ∀ n : ℕ, (g₀ ^ n) x = x := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ]
        change (g₀ ^ k) (g₀ x) = x
        rw [hgx, ih]
    -- Pigeonhole: `Fin q → G.neighborFinset x` (`3 < q`) cannot be injective!
    let fOrb : Fin q → ↥(G.neighborFinset x) := fun i ↦
      ⟨(g₀ ^ i.1) y, (mem_neighborFinset G x _).mpr (by
        have hadj_i : G.Adj ((g₀ ^ i.1) x) ((g₀ ^ i.1) y) := (g₀ ^ i.1).map_adj_iff.mpr hxy
        rwa [hfix_pow i.1] at hadj_i)⟩
    have hlt_card : Fintype.card ↥(G.neighborFinset x) < Fintype.card (Fin q) := by
      rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg x, Fintype.card_fin]
      omega
    obtain ⟨i₁, i₂, hne_i, heq_i⟩ := Fintype.exists_ne_map_eq_of_card_lt fOrb hlt_card
    have hpow_eq : (g₀ ^ i₁.1) y = (g₀ ^ i₂.1) y := congrArg Subtype.val heq_i
    obtain ⟨a, b, hab_lt, hblt_q, hpow_ab⟩ :
        ∃ a b : ℕ, a < b ∧ b < q ∧ (g₀ ^ a) y = (g₀ ^ b) y := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
      · exact ⟨i₁.1, i₂.1, hlt, i₂.2, hpow_eq⟩
      · exact ⟨i₂.1, i₁.1, hgt, i₁.2, hpow_eq.symm⟩
    let d : ℕ := b - a
    have hd_pos : 0 < d := by omega
    have hd_lt : d < q := by omega
    have hfix_d : (g₀ ^ d) y = y := by
      apply (g₀ ^ a).injective
      have hmul : (g₀ ^ a) ((g₀ ^ d) y) = (g₀ ^ (a + d)) y := by rw [pow_add]; rfl
      rw [hmul, show a + d = b by omega, ← hpow_ab]
    -- Stabilizer subgroup `{φ : G ≃g G | φ y = y}` contains both `g₀ ^ d` and `g₀ ^ q = 1`;
    -- since `Nat.gcd d q = 1`, it contains `g₀`!
    let StabY : Subgroup (G ≃g G) :=
      { carrier := {φ : G ≃g G | φ y = y}
        one_mem' := rfl
        mul_mem' := fun {φ₁ φ₂} h₁ h₂ ↦ by change φ₁ (φ₂ y) = y; rw [h₂, h₁]
        inv_mem' := fun {φ} (h : φ y = y) ↦ φ.injective (by
          change φ (φ.symm y) = φ y
          rw [φ.apply_symm_apply, h]) }
    have hd_mem : g₀ ^ d ∈ StabY := hfix_d
    have hq_mem : g₀ ^ q ∈ StabY := by
      rw [← hg₀_ord, pow_orderOf_eq_one]
      exact StabY.one_mem
    have hcop : d.gcd q = 1 := (hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
    have hbez : (1 : ℤ) = d * d.gcdA q + q * d.gcdB q := by
      simpa [hcop] using Nat.gcd_eq_gcd_ab d q
    have hg₀_mem : g₀ ∈ StabY := by
      have hz1 : g₀ ^ (1 : ℤ) ∈ StabY := by
        rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        exact StabY.mul_mem (StabY.zpow_mem hd_mem _) (StabY.zpow_mem hq_mem _)
      simpa using hz1
    exact hg₀_mem
  have hall_fix : ∀ v : V, g₀ v = v := by
    intro v
    obtain ⟨p⟩ := hconn u v
    have hwalk : ∀ {a b : V}, G.Walk a b → g₀ a = a → g₀ b = b := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons x y _z hxy _rest ih => exact fun hx ↦ ih (hstep hx hxy)
    exact hwalk p g.2
  have hg1 : g = 1 := Subtype.ext (DFunLike.ext _ _ hall_fix)
  rw [hg1, orderOf_one] at hg_ord
  omega

/-- **Order-$8$ Base Case ($p = 2$)**: every finite connected $3$-regular edge-transitive simple
graph $G$ on $8$ vertices is vertex-transitive. -/
theorem isVertexTransitive_of_cubic_isEdgeTransitive_card_eight
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hcard : Nat.card V = 8) (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (het : G.IsEdgeTransitive) :
    G.IsVertexTransitive := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = 8 := Nat.card_eq_fintype_card.symm.trans hcard
  by_contra hnvt
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨v₀, huv₀⟩ := (G.degree_pos_iff_exists_adj u₀).mp (by rw [hreg u₀]; decide)
  let A : Finset V := (MulAction.orbit (G ≃g G) u₀).toFinset
  let B : Finset V := (MulAction.orbit (G ≃g G) v₀).toFinset
  have hmemA : ∀ x : V, x ∈ A ↔ ∃ φ : G ≃g G, φ u₀ = x := fun x ↦ Set.mem_toFinset
  have hmemB : ∀ x : V, x ∈ B ↔ ∃ φ : G ≃g G, φ v₀ = x := fun x ↦ Set.mem_toFinset
  have hedge_AB : ∀ {x y : V}, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
    intro x y hxy
    obtain ⟨φ, hφ⟩ := het huv₀ hxy
    rcases Sym2.eq_iff.mp hφ with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨(hmemA x).mpr ⟨φ, hx⟩, (hmemB y).mpr ⟨φ, hy⟩⟩
    · exact Or.inr ⟨(hmemB x).mpr ⟨φ, hy⟩, (hmemA y).mpr ⟨φ, hx⟩⟩
  have hcov : ∀ x : V, x ∈ A ∨ x ∈ B := by
    intro x
    obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hreg x]; decide)
    rcases hedge_AB hxy with ⟨hxA, _⟩ | ⟨hxB, _⟩
    · exact Or.inl hxA
    · exact Or.inr hxB
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨φ₁, rfl⟩ := (hmemA z).mp hzA
    obtain ⟨φ₂, hφ₂⟩ := (hmemB (φ₁ u₀)).mp hzB
    have hB_sub_A : ∀ w ∈ B, w ∈ A := by
      intro w hw
      obtain ⟨ψ, rfl⟩ := (hmemB _).mp hw
      refine (hmemA _).mpr ⟨(φ₁.trans φ₂.symm).trans ψ, ?_⟩
      simp [← hφ₂]
    apply hnvt
    intro x y
    have hxA : x ∈ A := (hcov x).elim id (hB_sub_A x)
    have hyA : y ∈ A := (hcov y).elim id (hB_sub_A y)
    obtain ⟨α, rfl⟩ := (hmemA x).mp hxA
    obtain ⟨β, rfl⟩ := (hmemA y).mp hyA
    exact ⟨α.symm.trans β, by simp⟩
  have hno_AA : ∀ {x y : V}, x ∈ A → y ∈ A → ¬ G.Adj x y := fun hxA hyA hxy ↦ by
    rcases hedge_AB hxy with ⟨_, hyB⟩ | ⟨hxB, _⟩
    · exact Finset.disjoint_left.mp hdisjAB hyA hyB
    · exact Finset.disjoint_left.mp hdisjAB hxA hxB
  have hno_BB : ∀ {x y : V}, x ∈ B → y ∈ B → ¬ G.Adj x y := fun hxB hyB hxy ↦ by
    rcases hedge_AB hxy with ⟨hxA, _⟩ | ⟨_, hyA⟩
    · exact Finset.disjoint_left.mp hdisjAB hxA hxB
    · exact Finset.disjoint_left.mp hdisjAB hyA hyB
  have hsumAB : A.card + B.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisjAB]
    have huniv : A ∪ B = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; exact hcov x
    rw [huniv, Finset.card_univ, hcardV]
  have hsubA : ∀ a ∈ A, G.neighborFinset a ⊆ B := fun a ha z hz ↦
    (hcov z).resolve_left fun hzA ↦ hno_AA ha hzA ((mem_neighborFinset G a z).mp hz)
  have hsubB : ∀ b ∈ B, G.neighborFinset b ⊆ A := fun b hb z hz ↦
    (hcov z).resolve_right fun hzB ↦ hno_BB hb hzB ((mem_neighborFinset G b z).mp hz)
  have hcount_eq : 3 * A.card = 3 * B.card := by
    have h1 : (∑ a ∈ A, (B.filter (G.Adj a)).card) = 3 * A.card := by
      have hflt : ∀ a ∈ A, B.filter (G.Adj a) = G.neighborFinset a := fun a ha ↦ by
        ext z; simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨And.right, fun hz ↦ ⟨hsubA a ha ((mem_neighborFinset G a z).mpr hz), hz⟩⟩
      rw [Finset.sum_congr rfl fun a ha ↦ by
        rw [hflt a ha, G.card_neighborFinset_eq_degree, hreg a]]
      simp [mul_comm]
    have h2 : (∑ b ∈ B, (A.filter (fun a ↦ G.Adj a b)).card) = 3 * B.card := by
      have hflt : ∀ b ∈ B, A.filter (fun a ↦ G.Adj a b) = G.neighborFinset b := fun b hb ↦ by
        ext z; simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h ↦ h.2.symm,
          fun hz ↦ ⟨hsubB b hb ((mem_neighborFinset G b z).mpr hz), hz.symm⟩⟩
      rw [Finset.sum_congr rfl fun b hb ↦ by
        rw [hflt b hb, G.card_neighborFinset_eq_degree, hreg b]]
      simp [mul_comm]
    have hswap : (∑ a ∈ A, (B.filter (G.Adj a)).card) =
        ∑ b ∈ B, (A.filter (fun a ↦ G.Adj a b)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have hA4 : A.card = 4 := by omega
  have hB4 : B.card = 4 := by omega
  have hmissA : ∀ a : A, ∃! b : B, ¬ G.Adj a.1 b.1 := by
    intro a
    have hcard1 : (B \ G.neighborFinset a.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hsubA a.1 a.2), hB4, G.card_neighborFinset_eq_degree,
        hreg a.1]
    obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hcard1
    have hb₀_mem : b₀ ∈ B \ G.neighborFinset a.1 := hb₀ ▸ Finset.mem_singleton_self b₀
    obtain ⟨hbB, hbN⟩ := Finset.mem_sdiff.mp hb₀_mem
    refine ⟨⟨b₀, hbB⟩, fun hadj ↦ hbN ((mem_neighborFinset G a.1 b₀).mpr hadj), ?_⟩
    rintro ⟨b', hb'B⟩ hnot'
    have hb'_mem : b' ∈ B \ G.neighborFinset a.1 :=
      Finset.mem_sdiff.mpr ⟨hb'B, fun h ↦ hnot' ((mem_neighborFinset G a.1 b').mp h)⟩
    exact Subtype.ext (Finset.mem_singleton.mp (hb₀ ▸ hb'_mem))
  have hmissB : ∀ b : B, ∃! a : A, ¬ G.Adj a.1 b.1 := by
    intro b
    have hcard1 : (A \ G.neighborFinset b.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hsubB b.1 b.2), hA4, G.card_neighborFinset_eq_degree,
        hreg b.1]
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcard1
    have ha₀_mem : a₀ ∈ A \ G.neighborFinset b.1 := ha₀ ▸ Finset.mem_singleton_self a₀
    obtain ⟨haA, haN⟩ := Finset.mem_sdiff.mp ha₀_mem
    refine ⟨⟨a₀, haA⟩, fun hadj ↦ haN ((mem_neighborFinset G b.1 a₀).mpr hadj.symm), ?_⟩
    rintro ⟨a', ha'A⟩ hnot'
    have ha'_mem : a' ∈ A \ G.neighborFinset b.1 :=
      Finset.mem_sdiff.mpr ⟨ha'A, fun h ↦ hnot' ((mem_neighborFinset G b.1 a').mp h).symm⟩
    exact Subtype.ext (Finset.mem_singleton.mp (ha₀ ▸ ha'_mem))
  let π : A → B := fun a ↦ (hmissA a).choose
  have hπ_not : ∀ a : A, ¬ G.Adj a.1 (π a).1 := fun a ↦ (hmissA a).choose_spec.1
  have hπ_iff : ∀ (a : A) (b : B), G.Adj a.1 b.1 ↔ b ≠ π a := fun a b ↦
    ⟨fun hadj heq ↦ hπ_not a (heq ▸ hadj),
      fun hne ↦ Classical.byContradiction fun hnadj ↦ hne ((hmissA a).choose_spec.2 b hnadj)⟩
  have hπ_inj : Function.Injective π := fun a₁ a₂ heq ↦
    ((hmissB (π a₁)).choose_spec.2 a₁ (hπ_not a₁)).trans
      ((hmissB (π a₁)).choose_spec.2 a₂ (heq ▸ hπ_not a₂)).symm
  let πEquiv : A ≃ B :=
    Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).mpr
      ⟨hπ_inj, by simp [hA4, hB4]⟩)
  have hnotB_iff_A : ∀ x : V, x ∉ A → x ∈ B := fun x hx ↦ (hcov x).resolve_left hx
  let τFun : V → V := fun x ↦
    if hxA : x ∈ A then (πEquiv ⟨x, hxA⟩).1 else (πEquiv.symm ⟨x, hnotB_iff_A x hxA⟩).1
  have hτ_inv : Function.Involutive τFun := by
    intro x
    by_cases hxA : x ∈ A
    · have hnot : (πEquiv ⟨x, hxA⟩).1 ∉ A :=
        Finset.disjoint_right.mp hdisjAB (πEquiv ⟨x, hxA⟩).2
      dsimp only [τFun]
      rw [dite_eq_left hxA, dite_eq_right hnot]
      exact congrArg Subtype.val (πEquiv.symm_apply_apply ⟨x, hxA⟩)
    · have hxB : x ∈ B := hnotB_iff_A x hxA
      have hinA : (πEquiv.symm ⟨x, hxB⟩).1 ∈ A := (πEquiv.symm ⟨x, hxB⟩).2
      dsimp only [τFun]
      rw [dite_eq_right hxA, dite_eq_left hinA]
      exact congrArg Subtype.val (πEquiv.apply_symm_apply ⟨x, hxB⟩)
  let τEquiv : V ≃ V :=
    { toFun := τFun
      invFun := τFun
      left_inv := fun x ↦ hτ_inv x
      right_inv := fun x ↦ hτ_inv x }
  let τIso : G ≃g G :=
    { toEquiv := τEquiv
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (τFun x) (τFun y) ↔ G.Adj x y
        by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
        · have hxB : τFun x ∈ B := by dsimp [τFun]; rw [dite_eq_left hxA]; exact (πEquiv _).2
          have hyB : τFun y ∈ B := by dsimp [τFun]; rw [dite_eq_left hyA]; exact (πEquiv _).2
          exact ⟨fun h ↦ False.elim (hno_BB hxB hyB h), fun h ↦ False.elim (hno_AA hxA hyA h)⟩
        · have hyB : y ∈ B := hnotB_iff_A y hyA
          have hτx : τFun x = (πEquiv ⟨x, hxA⟩).1 := dite_eq_left hxA
          have hτy : τFun y = (πEquiv.symm ⟨y, hyB⟩).1 := dite_eq_right hyA
          rw [hτx, hτy, adj_comm, hπ_iff (πEquiv.symm ⟨y, hyB⟩) (πEquiv ⟨x, hxA⟩),
            hπ_iff ⟨x, hxA⟩ ⟨y, hyB⟩]
          change πEquiv ⟨x, hxA⟩ ≠ πEquiv (πEquiv.symm ⟨y, hyB⟩) ↔ ⟨y, hyB⟩ ≠ πEquiv ⟨x, hxA⟩
          rw [πEquiv.apply_symm_apply, ne_comm]
        · have hxB : x ∈ B := hnotB_iff_A x hxA
          have hτx : τFun x = (πEquiv.symm ⟨x, hxB⟩).1 := dite_eq_right hxA
          have hτy : τFun y = (πEquiv ⟨y, hyA⟩).1 := dite_eq_left hyA
          rw [hτx, hτy, hπ_iff (πEquiv.symm ⟨x, hxB⟩) (πEquiv ⟨y, hyA⟩),
            adj_comm, hπ_iff ⟨y, hyA⟩ ⟨x, hxB⟩]
          change πEquiv ⟨y, hyA⟩ ≠ πEquiv (πEquiv.symm ⟨x, hxB⟩) ↔ ⟨x, hxB⟩ ≠ πEquiv ⟨y, hyA⟩
          rw [πEquiv.apply_symm_apply, ne_comm]
        · have hxB : x ∈ B := hnotB_iff_A x hxA
          have hyB : y ∈ B := hnotB_iff_A y hyA
          have hxA' : τFun x ∈ A := by
            dsimp [τFun]; rw [dite_eq_right hxA]; exact (πEquiv.symm _).2
          have hyA' : τFun y ∈ A := by
            dsimp [τFun]; rw [dite_eq_right hyA]; exact (πEquiv.symm _).2
          exact ⟨fun h ↦ False.elim (hno_AA hxA' hyA' h),
            fun h ↦ False.elim (hno_BB hxB hyB h)⟩ }
  have huA : u₀ ∈ A := (hmemA u₀).mpr ⟨Iso.refl, rfl⟩
  have hτu_A : τIso u₀ ∈ A := (hmemA _).mpr ⟨τIso, rfl⟩
  have hτu_B : τIso u₀ ∈ B := by
    change τFun u₀ ∈ B
    dsimp [τFun]; rw [dite_eq_left huA]; exact (πEquiv _).2
  exact Finset.disjoint_left.mp hdisjAB hτu_A hτu_B

/-- **Irregular Bipartite Sharpness at Order $8 = 4 \cdot 2$**: `completeBipartiteGraph (Fin 2)
(Fin 6)` has order $8$, is connected and edge-transitive, yet is not vertex-transitive, showing
regularity cannot be dropped. -/
theorem completeBipartiteGraph_two_six_not_isVertexTransitive :
    Nat.card (Fin 2 ⊕ Fin 6) = 4 * 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin 6)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 6)).IsEdgeTransitive ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 6)).IsVertexTransitive := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · refine Connected.mk fun x y ↦ ?_
    have hl : ∀ a : Fin 2,
        (completeBipartiteGraph (Fin 2) (Fin 6)).Reachable (Sum.inl a) (Sum.inr 0) :=
      fun a ↦ Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    have hr : ∀ b : Fin 6,
        (completeBipartiteGraph (Fin 2) (Fin 6)).Reachable (Sum.inr 0) (Sum.inr b) :=
      fun b ↦ (hl 0).symm.trans (Adj.reachable (Or.inl ⟨rfl, rfl⟩))
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · exact (hl a₁).trans (hl a₂).symm
    · exact (hl a₁).trans (hr b₂)
    · exact (hr b₁).symm.trans (hl a₂).symm
    · exact (hr b₁).symm.trans (hr b₂)
  · intro x₁ y₁ x₂ y₂ h1 h2
    have normEdge : ∀ {u v : Fin 2 ⊕ Fin 6},
        (completeBipartiteGraph (Fin 2) (Fin 6)).Adj u v →
        ∃ (a : Fin 2) (b : Fin 6), s(u, v) = s(Sum.inl a, Sum.inr b) := by
      rintro (a | b) (a' | b') hadj
      · simp at hadj
      · exact ⟨a, b', rfl⟩
      · exact ⟨a', b, Sym2.eq_swap⟩
      · simp at hadj
    obtain ⟨a₁, b₁, hs₁⟩ := normEdge h1
    obtain ⟨a₂, b₂, hs₂⟩ := normEdge h2
    let σL := Equiv.swap a₁ a₂
    let σR := Equiv.swap b₁ b₂
    let φ : completeBipartiteGraph (Fin 2) (Fin 6) ≃g
        completeBipartiteGraph (Fin 2) (Fin 6) :=
      { toEquiv := Equiv.sumCongr σL σR
        map_rel_iff' := fun {p q} ↦ by rcases p <;> rcases q <;> simp }
    refine ⟨φ, ?_⟩
    change Sym2.map φ s(x₁, y₁) = s(x₂, y₂)
    rw [hs₁, hs₂]
    simp [φ, σL, σR]
  · intro hvt
    obtain ⟨φ, hφ⟩ := hvt (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 6))
    -- Every `Sum.inr b` (`b : Fin 6`) is adjacent to `Sum.inl 0`, so `φ (Sum.inr b)` is adjacent
    -- to `Sum.inr 0`, hence lies in `Sum.inl '' univ` (size `2`), contradicting `6 ≤ 2`!
    let f : Fin 6 → Fin 2 := fun b ↦
      match h : φ (Sum.inr b) with
      | Sum.inl a => a
      | Sum.inr b' =>
        False.elim (by
          have hadj : (completeBipartiteGraph (Fin 2) (Fin 6)).Adj (Sum.inl 0) (Sum.inr b) :=
            Or.inl ⟨rfl, rfl⟩
          have hmap : (completeBipartiteGraph (Fin 2) (Fin 6)).Adj
              (φ (Sum.inl 0)) (φ (Sum.inr b)) := φ.map_adj_iff.mpr hadj
          rw [hφ, h] at hmap
          simp at hmap)
    have hf_inj : Function.Injective f := by
      intro b₁ b₂ heq
      have h1 : ∀ b : Fin 6, φ (Sum.inr b) = Sum.inl (f b) := by
        intro b
        dsimp only [f]
        split
        · rename_i a h; exact h
        · rename_i b' h
          have hadj : (completeBipartiteGraph (Fin 2) (Fin 6)).Adj (Sum.inl 0) (Sum.inr b) :=
            Or.inl ⟨rfl, rfl⟩
          have hmap := φ.map_adj_iff.mpr hadj
          rw [hφ, h] at hmap
          simp at hmap
      exact Sum.inr_injective (φ.injective ((h1 b₁).trans (heq ▸ (h1 b₂).symm)))
    have hle := Fintype.card_le_of_injective f hf_inj
    revert hle
    decide

end CubicBaseCases

end PaperLib.SimpleGraph
