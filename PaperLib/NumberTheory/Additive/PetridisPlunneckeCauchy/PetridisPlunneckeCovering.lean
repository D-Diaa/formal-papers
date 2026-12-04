/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.NormNum.Prime

/-!
# Cauchy–Davenport Corollaries, Petridis Minimal Doubling, Ruzsa Covering, and Torsion Freiman

This module develops additive combinatorics results complementing Mathlib's
`Mathlib.Combinatorics.Additive` library, proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.Additive.cauchyDavenport_zmodPrime_sub_card`: difference-set
  Cauchy–Davenport bound `min p (#A + #B - 1) ≤ #(A - B)` in `ZMod p`.
* `PaperLib.NumberTheory.Additive.cauchyDavenport_zmodPrime_eq_univ`: saturation criterion
  `p < #A + #B → A + B = Finset.univ` in `ZMod p`.
* `PaperLib.NumberTheory.Additive.petridis_minimalDoubling_subset`: existence of a nonempty
  minimal-doubling subset `A' ⊆ A` satisfying `#(A' + B) * #S ≤ #(S + B) * #A'` for all
  `S ⊆ A'`.
* `PaperLib.NumberTheory.Additive.petridis_plunneckeRuzsa_iteratedSumset`,
  `PaperLib.NumberTheory.Additive.petridis_plunneckeRuzsa_sumset_le`,
  `PaperLib.NumberTheory.Additive.petridis_plunneckeRuzsa_diffSelf_le`: real-doubling-constant
  Plünnecke–Ruzsa inequalities `#(m • B - n • B) ≤ K ^ (m + n) * #A` from `#(A + B) ≤ K * #A`.
* `PaperLib.NumberTheory.Additive.ruzsaCovering_lemma`: Ruzsa's covering lemma producing a
  subset `X ⊆ B` with `#X ≤ K`, pairwise disjoint translates `{x} + A` (`x ∈ X`), and
  `B ⊆ X + (A - A)`.
* `PaperLib.NumberTheory.Additive.freimanRuzsa_boundedExponent_cosetCover`,
  `PaperLib.NumberTheory.Additive.freimanRuzsa_boundedExponent_closure_card_le`: Ruzsa's
  bounded-exponent torsion Freiman theorem bounding `Nat.card (AddSubgroup.closure A)` by
  `K ^ 2 * (r : ℝ) ^ (K ^ 4) * #A`.

## References

* [T. Tao and V. H. Vu, *Additive Combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Ch. 2 & Ch. 5, Sections 2.4, 5.3, ISBN 0-521-85386-9, Zbl 1127.11002.
* [G. Petridis, *The Plünnecke-Ruzsa inequality: an overview*][petridis2014] (2014), Combinatorial
  and Additive Number Theory, 229--241, Section 2, doi:10.1007/978-1-4939-1601-6_16, ISBN
  978-1-4939-1600-9, Zbl 1371.11029.

## Tags

additive combinatorics, cauchy-davenport, plunnecke-ruzsa, ruzsa covering, torsion freiman
-/

public section

open Finset
open scoped Pointwise

namespace PaperLib.NumberTheory.Additive

/-! ### 1. Cauchy–Davenport Corollaries in Prime Fields -/

section CauchyDavenportCorollaries

/-- Difference-set version of the **Cauchy–Davenport theorem** in `ZMod p`: for prime `p` and
nonempty `A, B : Finset (ZMod p)`, `min p (#A + #B - 1) ≤ #(A - B)`. -/
theorem cauchyDavenport_zmodPrime_sub_card {p : ℕ} (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (#A + #B - 1) ≤ #(A - B) := by
  rw [sub_eq_add_neg]
  simpa [Finset.card_neg] using ZMod.cauchy_davenport hp hA hB.neg

/-- Saturation criterion from Cauchy–Davenport in `ZMod p`: if `p` is prime,
`A, B : Finset (ZMod p)` are nonempty, and `p < #A + #B`, then `A + B = Finset.univ`. -/
theorem cauchyDavenport_zmodPrime_eq_univ {p : ℕ} (hp : p.Prime) [Fintype (ZMod p)]
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) (hcard : p < #A + #B) :
    A + B = Finset.univ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcd := ZMod.cauchy_davenport hp hA hB
  rw [min_eq_left (Nat.le_sub_one_of_lt hcard)] at hcd
  have hle : Fintype.card (ZMod p) ≤ #(A + B) := by simpa [ZMod.card] using hcd
  exact Finset.eq_univ_of_card (A + B) (le_antisymm (Finset.card_le_univ _) hle)

end CauchyDavenportCorollaries

/-! ### 2. Petridis Minimal Doubling and Plünnecke–Ruzsa Bounds -/

section PetridisPlunneckeRuzsa

/-- Existence of a **Petridis minimal-doubling subset**: for any nonempty `A : Finset G` and
`B : Finset G` in an additive abelian group `G`, there exists a nonempty `A' ⊆ A` minimizing
`#(A' + B) / #A'`, satisfying `#(A' + B) * #S ≤ #(S + B) * #A'` for all `S ⊆ A'` and
`#(A' + B) / #A' ≤ #(A + B) / #A`. -/
theorem petridis_minimalDoubling_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) :
    ∃ A' ⊆ A, A'.Nonempty ∧
      (∀ S ⊆ A', #(A' + B) * #S ≤ #(S + B) * #A') ∧
      (#(A' + B) : ℝ) / (#A' : ℝ) ≤ (#(A + B) : ℝ) / (#A : ℝ) := by
  have hAmem : A ∈ A.powerset.erase ∅ :=
    Finset.mem_erase_of_ne_of_mem hA.ne_empty (Finset.mem_powerset_self _)
  obtain ⟨A', hA'mem, hA'min⟩ :=
    Finset.exists_min_image (A.powerset.erase ∅)
      (fun S ↦ (#(S + B) : ℝ) / (#S : ℝ)) ⟨A, hAmem⟩
  rw [Finset.mem_erase, Finset.mem_powerset, ← Finset.nonempty_iff_ne_empty] at hA'mem
  obtain ⟨hA'ne, hA'sub⟩ := hA'mem
  refine ⟨A', hA'sub, hA'ne, fun S hSA' ↦ ?_, hA'min A hAmem⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hSmem : S ∈ A.powerset.erase ∅ :=
      Finset.mem_erase_of_ne_of_mem hSne.ne_empty (Finset.mem_powerset.mpr (hSA'.trans hA'sub))
    have hA'pos : (0 : ℝ) < #A' := by exact_mod_cast hA'ne.card_pos
    have hSpos : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
    have hreal : (#(A' + B) : ℝ) * (#S : ℝ) ≤ (#(S + B) : ℝ) * (#A' : ℝ) :=
      (div_le_div_iff₀ hA'pos hSpos).mp (hA'min S hSmem)
    exact_mod_cast hreal

/-- Real-constant **Plünnecke–Ruzsa inequality**: if `A` is nonempty and `#(A + B) ≤ K * #A`, then
`#(m • B - n • B) ≤ K ^ (m + n) * #A` for all `m, n : ℕ`. -/
theorem petridis_plunneckeRuzsa_iteratedSumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : (#(A + B) : ℝ) ≤ K * (#A : ℝ))
    (m n : ℕ) :
    (#(m • B - n • B) : ℝ) ≤ K ^ (m + n) * (#A : ℝ) := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hq : (#(m • B - n • B) : ℚ≥0) ≤
      ((#(A + B) : ℚ≥0) / (#A : ℚ≥0)) ^ (m + n) * (#A : ℚ≥0) :=
    Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m n
  have hpr : (#(m • B - n • B) : ℝ) ≤ ((#(A + B) : ℝ) / (#A : ℝ)) ^ (m + n) * (#A : ℝ) := by
    simpa using (NNRat.cast_le (K := ℝ)).2 hq
  have hratio : (#(A + B) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hK
  exact hpr.trans (by gcongr)

/-- Unsigned real-constant **Plünnecke–Ruzsa inequality**: if `A` is nonempty and
`#(A + B) ≤ K * #A`, then `#(m • B) ≤ K ^ m * #A` for all `m : ℕ`. -/
theorem petridis_plunneckeRuzsa_sumset_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : (#(A + B) : ℝ) ≤ K * (#A : ℝ))
    (m : ℕ) :
    (#(m • B) : ℝ) ≤ K ^ m * (#A : ℝ) := by
  simpa using petridis_plunneckeRuzsa_iteratedSumset hA hK m 0

/-- Difference-set doubling specialization of **Plünnecke–Ruzsa**: if `A` is nonempty and
`#(A + A) ≤ K * #A`, then `#(A - A) ≤ K ^ 2 * #A`. -/
theorem petridis_plunneckeRuzsa_diffSelf_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    (#(A - A) : ℝ) ≤ K ^ 2 * (#A : ℝ) := by
  simpa using petridis_plunneckeRuzsa_iteratedSumset hA hK 1 1

end PetridisPlunneckeRuzsa

/-! ### 3. Ruzsa's Covering Lemma with Pairwise Disjoint Translates -/

section RuzsaCovering

/-- **Ruzsa's covering lemma**: if `A` is nonempty and `#(A + B) ≤ K * #A`, then there exists a
subset `X ⊆ B` with `#X ≤ K` such that the translates `{x} + A` (`x ∈ X`) are pairwise disjoint
and `B ⊆ X + (A - A)`. -/
theorem ruzsaCovering_lemma {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : (#(A + B) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ X ⊆ B, (#X : ℝ) ≤ K ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint ({x} + A) ({y} + A)) ∧
      B ⊆ X + (A - A) := by
  classical
  -- Step 1: pick a maximal `X ⊆ B` whose `A`-translates are pairwise disjoint
  let C : Finset (Finset G) :=
    B.powerset.filter (fun X ↦ (X : Set G).PairwiseDisjoint (fun x ↦ {x} + A))
  have hCne : C.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset B, by simp⟩⟩
  obtain ⟨X, hXmax⟩ := C.exists_maximal hCne
  have hXmem := Finset.mem_filter.mp hXmax.1
  have hXB : X ⊆ B := Finset.mem_powerset.mp hXmem.1
  have hXdisj : (X : Set G).PairwiseDisjoint (fun x ↦ {x} + A) := hXmem.2
  -- Step 2: bound `#X ≤ K` via `#(X + A) = #X * #A ≤ #(A + B)`
  have hX_le_K : (#X : ℝ) ≤ K := by
    have hdisj_vadd : (X : Set G).PairwiseDisjoint (· +ᵥ A) := by
      simpa only [← Finset.singleton_add] using hXdisj
    have hcard_XA : #(X + A) = #X * #A :=
      Finset.card_add_iff.mpr (Finset.pairwiseDisjoint_vadd_iff.mp hdisj_vadd)
    have hle_AB : #(X + A) ≤ #(A + B) := by
      rw [add_comm A B]
      exact Finset.card_le_card (Finset.add_subset_add_right hXB)
    have hreal : (#X : ℝ) * (#A : ℝ) ≤ K * (#A : ℝ) := by
      calc
        (#X : ℝ) * (#A : ℝ) = (#(X + A) : ℝ) := by exact_mod_cast hcard_XA.symm
        _ ≤ (#(A + B) : ℝ) := by exact_mod_cast hle_AB
        _ ≤ K * (#A : ℝ) := hK
    have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
    exact le_of_mul_le_mul_right hreal hApos
  -- Step 3: show every `b ∈ B` lies in `X + (A - A)` by maximality of `X`
  refine ⟨X, hXB, hX_le_K, fun x hx y hy hne ↦ hXdisj hx hy hne, fun b hb ↦ ?_⟩
  by_cases hbX : b ∈ X
  · obtain ⟨a, ha⟩ := hA
    exact Finset.mem_add.mpr ⟨b, hbX, a - a, Finset.mem_sub.mpr ⟨a, ha, a, ha, rfl⟩, by simp⟩
  · have hnotDisj : ¬ ∀ x ∈ X, Disjoint ({b} + A) ({x} + A) := by
      intro hall
      have hins : insert b X ∈ C := by
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff, Finset.coe_insert]
        exact ⟨⟨hb, hXB⟩, hXdisj.insert fun x hx _ ↦ hall x hx⟩
      exact hXmax.not_gt hins (Finset.ssubset_insert hbX)
    push Not at hnotDisj
    obtain ⟨x, hx, hnot⟩ := hnotDisj
    obtain ⟨z, hzb, hzx⟩ := Finset.not_disjoint_iff.mp hnot
    obtain ⟨w₁, hw₁, a₁, ha₁, hza₁⟩ := Finset.mem_add.mp hzb
    rw [Finset.mem_singleton.mp hw₁] at hza₁
    obtain ⟨w₂, hw₂, a₂, ha₂, hza₂⟩ := Finset.mem_add.mp hzx
    rw [Finset.mem_singleton.mp hw₂] at hza₂
    have hbeq : x + (a₂ - a₁) = b := by
      have hba : b + a₁ = x + a₂ := hza₁.trans hza₂.symm
      calc
        x + (a₂ - a₁) = (x + a₂) - a₁ := by abel
        _ = (b + a₁) - a₁ := by rw [hba]
        _ = b := add_sub_cancel_right b a₁
    exact Finset.mem_add.mpr ⟨x, hx, a₂ - a₁, Finset.mem_sub.mpr ⟨a₂, ha₂, a₁, ha₁, rfl⟩, hbeq⟩

end RuzsaCovering

/-! ### 4. Ruzsa's Bounded-Exponent Torsion Freiman Theorem -/

section TorsionFreiman

private theorem mod_nsmul_eq_nsmul {G : Type*} [AddGroup G] {r : ℕ}
    (hexp : ∀ g : G, r • g = 0) (k : ℕ) (g : G) :
    (k % r) • g = k • g := by
  have hdecomp : r * (k / r) + k % r = k := Nat.div_add_mod k r
  conv_rhs =>
    rw [← hdecomp, add_nsmul, mul_nsmul, hexp g, smul_zero, zero_add]

private theorem mem_closure_exists_finCoeff {G : Type*} [AddCommGroup G]
    {r : ℕ} (hr : 1 ≤ r) (hexp : ∀ g : G, r • g = 0) (X : Finset G)
    {h : G} (hh : h ∈ AddSubgroup.closure (X : Set G)) :
    ∃ c : X → Fin r, ∑ x : X, (c x : ℕ) • (x : G) = h := by
  classical
  have hrpos : 0 < r := hr
  induction hh using AddSubgroup.closure_induction with
  | mem x hx =>
    let x' : X := ⟨x, hx⟩
    let c : X → Fin r := fun y ↦
      if y = x' then (⟨1 % r, Nat.mod_lt 1 hrpos⟩ : Fin r) else (⟨0, hrpos⟩ : Fin r)
    refine ⟨c, ?_⟩
    have hsum : ∑ y : X, (c y : ℕ) • (y : G) = (1 % r) • x := by
      calc
        ∑ y : X, (c y : ℕ) • (y : G) = (c x' : ℕ) • (x' : G) := by
          refine Finset.sum_eq_single x' ?_ (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)
          intro y _ hy
          simp [c, hy]
        _ = (1 % r) • x := by simp [c, x']
    rw [hsum, mod_nsmul_eq_nsmul hexp 1 x, one_nsmul]
  | zero =>
    exact ⟨fun _ ↦ ⟨0, hrpos⟩, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, hc₁⟩ := hx
    obtain ⟨c₂, hc₂⟩ := hy
    refine ⟨fun z ↦ ⟨((c₁ z : ℕ) + (c₂ z : ℕ)) % r, Nat.mod_lt _ hrpos⟩, ?_⟩
    have hterm : ∀ z : X,
        (((⟨((c₁ z : ℕ) + (c₂ z : ℕ)) % r, Nat.mod_lt _ hrpos⟩ : Fin r) : ℕ) • (z : G)) =
          (c₁ z : ℕ) • (z : G) + (c₂ z : ℕ) • (z : G) := by
      intro z
      change (((c₁ z : ℕ) + (c₂ z : ℕ)) % r) • (z : G) = _
      rw [mod_nsmul_eq_nsmul hexp, add_nsmul]
    simp_rw [hterm, Finset.sum_add_distrib, hc₁, hc₂]
  | neg x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨fun z ↦ ⟨(r - (c z : ℕ)) % r, Nat.mod_lt _ hrpos⟩, ?_⟩
    have hterm : ∀ z : X,
        (((⟨(r - (c z : ℕ)) % r, Nat.mod_lt _ hrpos⟩ : Fin r) : ℕ) • (z : G)) =
          -((c z : ℕ) • (z : G)) := by
      intro z
      change ((r - (c z : ℕ)) % r) • (z : G) = -((c z : ℕ) • (z : G))
      rw [mod_nsmul_eq_nsmul hexp]
      have hadd : (c z : ℕ) • (z : G) + (r - (c z : ℕ)) • (z : G) = 0 := by
        rw [← add_nsmul, Nat.add_sub_of_le (c z).isLt.le, hexp]
      exact eq_neg_of_add_eq_zero_right hadd
    simp_rw [hterm, Finset.sum_neg_distrib, hc]

private def cosetCoverSubgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A X : Finset G) (hA : A.Nonempty)
    (hcov : 2 • A - A ⊆ X + (A - A)) : AddSubgroup G :=
  let K₀ : AddSubgroup G := AddSubgroup.closure (X : Set G)
  have h2A_cover : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A,
      ∃ x ∈ X, ∃ d ∈ A - A, a₁ + a₂ - a₃ = x + d := by
    intro a₁ ha₁ a₂ ha₂ a₃ ha₃
    have hmem : a₁ + a₂ - a₃ ∈ 2 • A - A := by
      rw [two_nsmul]
      exact Finset.mem_sub.mpr ⟨a₁ + a₂, Finset.mem_add.mpr ⟨a₁, ha₁, a₂, ha₂, rfl⟩, a₃, ha₃, rfl⟩
    obtain ⟨x, hx, d, hd, hxd⟩ := Finset.mem_add.mp (hcov hmem)
    exact ⟨x, hx, d, hd, hxd.symm⟩
  { carrier := {g : G | ∃ h ∈ K₀, ∃ d ∈ A - A, g = h + d}
    zero_mem' := by
      obtain ⟨a₀, ha₀⟩ := hA
      exact ⟨0, K₀.zero_mem, a₀ - a₀, Finset.mem_sub.mpr ⟨a₀, ha₀, a₀, ha₀, rfl⟩, by simp⟩
    add_mem' := by
      rintro _ _ ⟨h₁, hh₁, d₁, hd₁, rfl⟩ ⟨h₂, hh₂, d₂, hd₂, rfl⟩
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_sub.mp hd₁
      obtain ⟨a₃, ha₃, a₄, ha₄, rfl⟩ := Finset.mem_sub.mp hd₂
      obtain ⟨x₁, hx₁, d', hd', hd1⟩ := h2A_cover a₁ ha₁ a₃ ha₃ a₂ ha₂
      obtain ⟨a₅, ha₅, a₆, ha₆, rfl⟩ := Finset.mem_sub.mp hd'
      obtain ⟨x₂, hx₂, d'', hd'', hd2⟩ := h2A_cover a₄ ha₄ a₆ ha₆ a₅ ha₅
      refine ⟨h₁ + h₂ + x₁ - x₂, ?_, -d'', ?_, ?_⟩
      · exact K₀.sub_mem (K₀.add_mem (K₀.add_mem hh₁ hh₂) (AddSubgroup.subset_closure hx₁))
          (AddSubgroup.subset_closure hx₂)
      · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hd''
        exact Finset.mem_sub.mpr ⟨v, hv, u, hu, by abel⟩
      · have hsub1 : (a₁ - a₂) + (a₃ - a₄) = (a₁ + a₃ - a₂) - a₄ := by abel
        have hsub2 : x₁ + (a₅ - a₆) - a₄ = x₁ - (a₄ + a₆ - a₅) := by abel
        rw [add_add_add_comm, hsub1, hd1, hsub2, hd2]
        abel
    neg_mem' := by
      rintro _ ⟨h, hh, d, hd, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hd
      exact ⟨-h, K₀.neg_mem hh, v - u, Finset.mem_sub.mpr ⟨v, hv, u, hu, rfl⟩, by abel⟩ }

/-- **Ruzsa's bounded-exponent torsion Freiman theorem**: if `G` is an additive commutative
group of exponent dividing `r ≥ 1` (`∀ g : G, r • g = 0`), and `A : Finset G` is nonempty with
`#(A + A) ≤ K * #A`, then `A` is contained in a finite subgroup `H : AddSubgroup G` of cardinality
at most `K ^ 2 * (r : ℝ) ^ (K ^ 4) * #A`. -/
theorem freimanRuzsa_boundedExponent_cosetCover {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} (hr : 1 ≤ r) (hexp : ∀ g : G, r • g = 0) {A : Finset G} (hA : A.Nonempty)
    {K : ℝ} (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ H : AddSubgroup G,
      (A : Set G) ⊆ (H : Set G) ∧
      (H : Set G).Finite ∧
      (Nat.card H : ℝ) ≤ K ^ 2 * (r : ℝ) ^ (K ^ 4) * (#A : ℝ) := by
  classical
  -- Step 1: apply Ruzsa's covering lemma to `B = 2 • A - A` using Plünnecke–Ruzsa
  have h21_eq : A + (2 • A - A) = 3 • A - 1 • A := by
    have h3 : 3 • A = A + 2 • A := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, add_comm]
    rw [one_nsmul, h3]
    ext z
    simp only [Finset.mem_add, Finset.mem_sub]
    constructor
    · rintro ⟨a, ha, _, ⟨u, hu, b, hb, rfl⟩, rfl⟩
      exact ⟨a + u, ⟨a, ha, u, hu, rfl⟩, b, hb, by abel⟩
    · rintro ⟨_, ⟨a, ha, u, hu, rfl⟩, b, hb, rfl⟩
      exact ⟨a, ha, u - b, ⟨u, hu, b, hb, rfl⟩, by abel⟩
  have hcov_hyp : (#(A + (2 • A - A)) : ℝ) ≤ K ^ 4 * (#A : ℝ) := by
    rw [h21_eq]
    simpa using petridis_plunneckeRuzsa_iteratedSumset hA hK 3 1
  obtain ⟨X, _, hXcard, _, hcov⟩ := ruzsaCovering_lemma hA hcov_hyp
  -- Step 2: form the subgroup `H = ⟨X⟩ + (A - A)` and check `A ⊆ H`
  let K₀ : AddSubgroup G := AddSubgroup.closure (X : Set G)
  let H : AddSubgroup G := cosetCoverSubgroup A X hA hcov
  have hAH : (A : Set G) ⊆ (H : Set G) := by
    intro a ha
    have hmem : a + a - a ∈ 2 • A - A := by
      rw [two_nsmul]
      exact Finset.mem_sub.mpr ⟨a + a, Finset.mem_add.mpr ⟨a, ha, a, ha, rfl⟩, a, ha, rfl⟩
    obtain ⟨x, hx, d, hd, hxd⟩ := Finset.mem_add.mp (hcov hmem)
    exact ⟨x, AddSubgroup.subset_closure hx, d, hd, by rw [hxd, add_sub_cancel_right]⟩
  -- Step 3: bound `Nat.card K₀ ≤ r ^ #X` and `Nat.card H ≤ r ^ #X * #(A - A)`
  let φ : (X → Fin r) → K₀ := fun c ↦
    ⟨∑ x : X, (c x : ℕ) • (x : G),
      K₀.sum_mem fun x _ ↦ K₀.nsmul_mem (AddSubgroup.subset_closure x.2) _⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨h, hh⟩
    obtain ⟨c, hc⟩ := mem_closure_exists_finCoeff hr hexp X hh
    exact ⟨c, Subtype.ext hc⟩
  have hK₀_fin : Finite K₀ := Finite.of_surjective φ hφ_surj
  have hK₀_card : Nat.card K₀ ≤ r ^ #X := by
    calc
      Nat.card K₀ ≤ Nat.card (X → Fin r) := Nat.card_le_card_of_surjective φ hφ_surj
      _ = r ^ #X := by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard]
  let ψ : K₀ × (A - A : Finset G) → H := fun p ↦
    ⟨p.1.1 + p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨g, h, hh, d, hd, rfl⟩
    exact ⟨⟨⟨h, hh⟩, ⟨d, hd⟩⟩, rfl⟩
  have hH_fin_ty : Finite H := Finite.of_surjective ψ hψ_surj
  have hHfin : (H : Set G).Finite := Set.finite_coe_iff.mp hH_fin_ty
  have hH_card_nat : Nat.card H ≤ r ^ #X * #(A - A) := by
    calc
      Nat.card H ≤ Nat.card (K₀ × (A - A : Finset G)) := Nat.card_le_card_of_surjective ψ hψ_surj
      _ = Nat.card K₀ * #(A - A) := by rw [Nat.card_prod, Nat.card_eq_finsetCard]
      _ ≤ r ^ #X * #(A - A) := Nat.mul_le_mul_right _ hK₀_card
  -- Step 4: combine with `#(A - A) ≤ K ^ 2 * #A` and `(#X : ℝ) ≤ K ^ 4`
  have hAA_card : (#(A - A) : ℝ) ≤ K ^ 2 * (#A : ℝ) :=
    petridis_plunneckeRuzsa_diffSelf_le hA hK
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pow_le : (r : ℝ) ^ #X ≤ (r : ℝ) ^ (K ^ 4) := by
    rw [← Real.rpow_natCast (r : ℝ) #X]
    exact Real.rpow_le_rpow_of_exponent_le hr_ge_one hXcard
  have hH_card_real : (Nat.card H : ℝ) ≤ K ^ 2 * (r : ℝ) ^ (K ^ 4) * (#A : ℝ) := by
    calc
      (Nat.card H : ℝ) ≤ ((r ^ #X * #(A - A) : ℕ) : ℝ) := by exact_mod_cast hH_card_nat
      _ = (r : ℝ) ^ #X * (#(A - A) : ℝ) := by push_cast; rfl
      _ ≤ (r : ℝ) ^ (K ^ 4) * (K ^ 2 * (#A : ℝ)) := by gcongr
      _ = K ^ 2 * (r : ℝ) ^ (K ^ 4) * (#A : ℝ) := by ring
  exact ⟨H, hAH, hHfin, hH_card_real⟩

/-- Subgroup-closure formulation of **Ruzsa's bounded-exponent torsion Freiman theorem**:
the subgroup `AddSubgroup.closure (A : Set G)` generated by `A` is finite and has cardinality at
most `K ^ 2 * (r : ℝ) ^ (K ^ 4) * #A`. -/
theorem freimanRuzsa_boundedExponent_closure_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} (hr : 1 ≤ r) (hexp : ∀ g : G, r • g = 0) {A : Finset G} (hA : A.Nonempty)
    {K : ℝ} (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    ((AddSubgroup.closure (A : Set G) : AddSubgroup G) : Set G).Finite ∧
      (Nat.card (AddSubgroup.closure (A : Set G)) : ℝ) ≤
        K ^ 2 * (r : ℝ) ^ (K ^ 4) * (#A : ℝ) := by
  obtain ⟨H, hAH, hHfin, hHcard⟩ := freimanRuzsa_boundedExponent_cosetCover hr hexp hA hK
  have hle : AddSubgroup.closure (A : Set G) ≤ H := (AddSubgroup.closure_le H).2 hAH
  have hfin_cl : ((AddSubgroup.closure (A : Set G) : AddSubgroup G) : Set G).Finite :=
    hHfin.subset hle
  have hcard_real : (Nat.card (AddSubgroup.closure (A : Set G)) : ℝ) ≤ (Nat.card H : ℝ) := by
    exact_mod_cast Nat.card_mono hHfin hle
  exact ⟨hfin_cl, hcard_real.trans hHcard⟩

end TorsionFreiman

/-! ### 5. Tightness and Non-Coset Examples -/

section Examples

example :
    let A : Finset (ZMod 7) := {0, 1, 2}
    let B : Finset (ZMod 7) := {0, 1}
    Nat.Prime 7 ∧ A.Nonempty ∧ B.Nonempty ∧
      #(A + B) = min 7 (#A + #B - 1) ∧ #(A + B) = 4 ∧ #(A + B) < 7 := by
  refine ⟨by norm_num, ?_⟩
  decide

example :
    let A : Finset ℤ := {0, 1, 2}
    A.Nonempty ∧ #A = 3 ∧ #(A + A) = 5 ∧ #(2 • A - 1 • A) = 7 ∧
      (#(2 • A - 1 • A) : ℝ) ≤ (5 / 3 : ℝ) ^ (2 + 1) * (#A : ℝ) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hcard : #(2 • ({0, 1, 2} : Finset ℤ) - 1 • ({0, 1, 2} : Finset ℤ)) = 7 := by decide
  have hA : #({0, 1, 2} : Finset ℤ) = 3 := by decide
  rw [hcard, hA]
  norm_num

example :
    let A : Finset (ZMod 3 × ZMod 3) := {(0, 1), (1, 1), (2, 1)}
    (∀ g : ZMod 3 × ZMod 3, (3 : ℕ) • g = 0) ∧ A.Nonempty ∧ #A = 3 ∧ #(A + A) = 3 ∧
      (#(A + A) : ℝ) ≤ (1 : ℝ) * (#A : ℝ) ∧
      AddSubgroup.closure (A : Set (ZMod 3 × ZMod 3)) = ⊤ ∧
      (Nat.card (AddSubgroup.closure (A : Set (ZMod 3 × ZMod 3))) : ℝ) =
        (1 : ℝ) ^ 2 * (3 : ℝ) ^ ((1 : ℝ) ^ 4) * (#A : ℝ) := by
  dsimp only
  set A : Finset (ZMod 3 × ZMod 3) := {(0, 1), (1, 1), (2, 1)}
  have hexp : ∀ g : ZMod 3 × ZMod 3, (3 : ℕ) • g = 0 := by decide
  have hcl : AddSubgroup.closure (A : Set (ZMod 3 × ZMod 3)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have h01 : ((0 : ZMod 3), (1 : ZMod 3)) ∈ AddSubgroup.closure (A : Set (ZMod 3 × ZMod 3)) :=
      AddSubgroup.subset_closure (by simp [A])
    have h11 : ((1 : ZMod 3), (1 : ZMod 3)) ∈ AddSubgroup.closure (A : Set (ZMod 3 × ZMod 3)) :=
      AddSubgroup.subset_closure (by simp [A])
    have h10 : ((1 : ZMod 3), (0 : ZMod 3)) ∈ AddSubgroup.closure (A : Set (ZMod 3 × ZMod 3)) := by
      simpa using AddSubgroup.sub_mem _ h11 h01
    have hxy : (x, y) = x.val • ((1 : ZMod 3), (0 : ZMod 3)) +
        y.val • ((0 : ZMod 3), (1 : ZMod 3)) := by
      ext <;> simp
    rw [hxy]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h10 x.val)
      (AddSubgroup.nsmul_mem _ h01 y.val)
  have hA : #A = 3 := by decide
  have hAA : #(A + A) = 3 := by decide
  refine ⟨hexp, by decide, hA, hAA, ?_, hcl, ?_⟩
  · rw [hA, hAA]
    norm_num
  · have hcard : Nat.card (AddSubgroup.closure (A : Set (ZMod 3 × ZMod 3))) = 9 := by
      rw [hcl]
      change Nat.card (Set.univ : Set (ZMod 3 × ZMod 3)) = 9
      rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_prod, Nat.card_zmod]
    rw [hcard, hA]
    norm_num

example :
    let A : Finset (ZMod 2 × ZMod 2 × ZMod 2) :=
      {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)}
    (∀ g : ZMod 2 × ZMod 2 × ZMod 2, (2 : ℕ) • g = 0) ∧ A.Nonempty ∧
      #A = 5 ∧ #(A + A) = 8 ∧ (#(A + A) : ℝ) ≤ (8 / 5 : ℝ) * (#A : ℝ) ∧
      AddSubgroup.closure (A : Set (ZMod 2 × ZMod 2 × ZMod 2)) = ⊤ ∧
      (Nat.card (AddSubgroup.closure (A : Set (ZMod 2 × ZMod 2 × ZMod 2))) : ℝ) ≤
        (8 / 5 : ℝ) ^ 2 * (2 : ℝ) ^ ((8 / 5 : ℝ) ^ 4) * (#A : ℝ) := by
  dsimp only
  set A : Finset (ZMod 2 × ZMod 2 × ZMod 2) :=
    {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)}
  have hexp : ∀ g : ZMod 2 × ZMod 2 × ZMod 2, (2 : ℕ) • g = 0 := by decide
  have hcl : AddSubgroup.closure (A : Set (ZMod 2 × ZMod 2 × ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y, z⟩ _
    have h100 : ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ∈
        AddSubgroup.closure (A : Set (ZMod 2 × ZMod 2 × ZMod 2)) :=
      AddSubgroup.subset_closure (by simp [A])
    have h010 : ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) ∈
        AddSubgroup.closure (A : Set (ZMod 2 × ZMod 2 × ZMod 2)) :=
      AddSubgroup.subset_closure (by simp [A])
    have h001 : ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) ∈
        AddSubgroup.closure (A : Set (ZMod 2 × ZMod 2 × ZMod 2)) :=
      AddSubgroup.subset_closure (by simp [A])
    have hxyz : (x, y, z) = x.val • ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) +
        y.val • ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) +
        z.val • ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) := by
      ext <;> simp
    rw [hxyz]
    exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h100 x.val)
        (AddSubgroup.nsmul_mem _ h010 y.val))
      (AddSubgroup.nsmul_mem _ h001 z.val)
  have hA : #A = 5 := by decide
  have hAA : #(A + A) = 8 := by decide
  refine ⟨hexp, by decide, hA, hAA, ?_, hcl, ?_⟩
  · rw [hA, hAA]
    norm_num
  · have hcard : Nat.card (AddSubgroup.closure (A : Set (ZMod 2 × ZMod 2 × ZMod 2))) = 8 := by
      rw [hcl]
      change Nat.card (Set.univ : Set (ZMod 2 × ZMod 2 × ZMod 2)) = 8
      rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) ^ 4) := by
      have hexp_ge : (1 : ℝ) ≤ (8 / 5 : ℝ) ^ 4 := by norm_num
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    rw [hcard, hA]
    nlinarith

end Examples

end PaperLib.NumberTheory.Additive
