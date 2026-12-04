/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.IntegralLattice.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Norm
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GolayUniqueness
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.VenkovDesign
import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.CoordinateDiscriminant
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionB.Basic
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionB.Golay
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Index
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Finite
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber

/-!
# Conway's uniqueness theorem for the Leech lattice

This module proves Conway's 1969 characterization of the Leech lattice under standard Lean axioms:
every positive-definite, even, unimodular integral lattice of rank `24` with no vectors of norm `2`
is isometric to `TauCeti.leechLattice`.

## Proof outline

1. **Coordinate frame in `L / 2L`**: Using the exact shell counts `r_L(4) = 196560`,
   `r_L(6) = 16773120`, and `r_L(8) = 398034000`, the parallelogram law shows that the zero coset,
   norm-`4` cosets, norm-`6` cosets, and norm-`8` cosets in `L / 2L ≅ (ZMod 2)²⁴` are pairwise
   disjoint, that each norm-`4` or norm-`6` coset contains only one antipodal pair, and that each
   norm-`8` coset contains at most `24` mutually orthogonal antipodal pairs. By pigeonhole
   (`8292375 * 48 = 398034000`), there exists a coset containing `24` mutually orthogonal norm-`8`
   vectors `v : Fin 24 → L` with `v i - v j ∈ 2L`.
2. **Golay code and `leechShift` identification**: Rescaling the frame by `1 / 4` yields an
   isometric lattice `M` on `Fin 24 → ℚ` with bilinear form `ConstructionA.form 2` containing
   `2 D₂₄ = ConstructionB.lattice ⊥`. Its integer sublattice `M₀` has index `2` in `M`, and its
   mod-`2` reduction `C` is a doubly-even binary linear code of cardinality `4096` and minimum
   weight at least `8`. Permuting coordinates identifies `C` with `TauCeti.BinaryGolay.code`;
   reducing an odd vector modulo `2 D₂₄` and applying coordinate sign flips places
   `TauCeti.leechShift` in the lattice, forcing equality with `TauCeti.leechLattice`.

## Main results

* `PaperLib.IntegralLattice.nonempty_isometry_leechLattice_of_rootless`: every positive-definite
  even unimodular integral lattice of rank `24` with `L.vectorsOfNorm 2 = ∅` is isometric to
  `TauCeti.leechLattice`.
-/

public section

universe u

namespace PaperLib.IntegralLattice

open PaperLib TauCeti TauCeti.IntegralLattice

/-! ### Part 1: Existence of a coordinate frame of 24 mutually orthogonal norm-8 vectors -/

section Frame

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

private lemma four_le_integralNorm_of_ne_zero {L : IntegralLattice V}
    (hPos : L.IsPosDef) (hEven : L.IsEven) (hRootless : L.vectorsOfNorm 2 = ∅)
    {x : L} (hx : x ≠ 0) : 4 ≤ L.integralNorm x := by
  have hpos : 0 < L.integralNorm x := by
    have hxV : (x : V) ≠ 0 := by exact_mod_cast hx
    have hq : (0 : ℚ) < L.form x x := (isPosDef_iff L).mp hPos x hxV
    rw [← norm_apply, ← integralNorm_cast] at hq
    exact_mod_cast hq
  have heven : Even (L.integralNorm x) := by
    rw [even_integralNorm_iff]
    exact hEven.exists_norm_eq_two_mul x
  have hne2 : L.integralNorm x ≠ 2 := by
    intro h2
    have hmem : x ∈ L.vectorsOfNorm (2 : ℚ) := by
      rw [mem_vectorsOfNorm, ← integralNorm_cast, h2]
      norm_num
    rw [hRootless] at hmem
    exact hmem
  rcases heven with ⟨k, hk⟩
  omega

private lemma parallelogram_integralNorm (L : IntegralLattice V) (x y : L) :
    L.integralNorm (x + y) + L.integralNorm (x - y) =
      2 * (L.integralNorm x + L.integralNorm y) := by
  rw [integralNorm_add, integralNorm_sub]
  ring

private lemma linearIndependent_of_orthogonal {ι : Type*} (L : IntegralLattice V)
    {w : ι → V} (hnorm : ∀ i, L.form (w i) (w i) ≠ 0)
    (horth : ∀ i j, i ≠ j → L.form (w i) (w j) = 0) :
    LinearIndependent ℚ w := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 : L.form (w i) (∑ j ∈ s, g j • w j) = 0 := by
    rw [hg, map_zero]
  rw [map_sum] at h0
  have hsum : ∑ j ∈ s, L.form (w i) (g j • w j) = g i * L.form (w i) (w i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [horth i j hji.symm]
    · intro hni
      exact absurd hi hni
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_right (hnorm i)

private lemma exists_modTwo_hom {L : IntegralLattice V} (hRank : Module.finrank ℤ L = 24) :
    ∃ π : L →+ (Fin 24 → ZMod 2),
      ∀ x : L, π x = 0 ↔ ∃ u : L, (2 : ℤ) • u = x := by
  let b₀ := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 24 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hRank]
  let b : Module.Basis (Fin 24) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let π : L →+ (Fin 24 → ZMod 2) :=
    { toFun := fun x i ↦ (b.equivFun x i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  refine ⟨π, fun x ↦ ?_⟩
  constructor
  · intro hx
    have hdvd : ∀ i, (2 : ℤ) ∣ b.equivFun x i := fun i ↦ by
      have hi : ((b.equivFun x i : ℤ) : ZMod 2) = 0 := congr_fun hx i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (b.equivFun x i) 2).mp hi
    let u : L := b.equivFun.symm (fun i ↦ b.equivFun x i / 2)
    refine ⟨u, b.equivFun.injective ?_⟩
    ext i
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, u, LinearEquiv.apply_symm_apply]
    exact Int.mul_ediv_cancel' (hdvd i)
  · rintro ⟨u, rfl⟩
    ext i
    change ((b.equivFun ((2 : ℤ) • u) i : ℤ) : ZMod 2) = 0
    rw [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]

private lemma exists_conway_frame {L : IntegralLattice V}
    (hPos : L.IsPosDef) (hEven : L.IsEven) (hUnim : L.IsUnimodular)
    (hRank : Module.finrank ℤ L = 24) (hRootless : L.vectorsOfNorm 2 = ∅) :
    ∃ v : Fin 24 → L,
      (∀ i, L.integralNorm (v i) = 8) ∧
      (∀ i j, i ≠ j → L.integralForm (v i) (v j) = 0) ∧
      (∀ i j, ∃ u : L, (2 : ℤ) • u = v i - v j) := by
  classical
  obtain ⟨π, hπ⟩ := exists_modTwo_hom hRank
  have hπ_neg : ∀ x : L, π (-x) = π x := fun x ↦ by
    ext i
    rw [map_neg, Pi.neg_apply]
    exact CharTwo.neg_eq _
  have hπ_add_eq_zero : ∀ {x y : L}, π x = π y → π (x + y) = 0 := fun {x y} hxy ↦ by
    ext i
    rw [map_add, Pi.add_apply, hxy, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hπ_sub_eq_zero : ∀ {x y : L}, π x = π y → π (x - y) = 0 := fun {x y} hxy ↦ by
    rw [map_sub, hxy, sub_self]
  have h16_of_zero : ∀ {z : L}, z ≠ 0 → π z = 0 → 16 ≤ L.integralNorm z := by
    intro z hz h0
    obtain ⟨u, hu⟩ := (hπ z).mp h0
    have hu0 : u ≠ 0 := by
      intro h; subst h; simp at hu; exact hz hu.symm
    have h4 := four_le_integralNorm_of_ne_zero hPos hEven hRootless hu0
    rw [← hu, integralNorm_zsmul]
    linarith
  have hsum16 : ∀ {x y : L}, π x = π y → x ≠ y → x ≠ -y →
      16 ≤ L.integralNorm x + L.integralNorm y := by
    intro x y hxy hne hneg
    have hsub0 : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hadd0 : x + y ≠ 0 := by
      intro h; exact hneg (eq_neg_of_add_eq_zero_left h)
    have h1 := h16_of_zero hadd0 (hπ_add_eq_zero hxy)
    have h2 := h16_of_zero hsub0 (hπ_sub_eq_zero hxy)
    have hpar := parallelogram_integralNorm L x y
    linarith
  have h_orth : ∀ {x y : L}, L.integralNorm x = 8 → L.integralNorm y = 8 →
      π x = π y → x ≠ y → x ≠ -y → L.integralForm x y = 0 := by
    intro x y hx hy hxy hne hneg
    have hsub0 : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hadd0 : x + y ≠ 0 := by
      intro h; exact hneg (eq_neg_of_add_eq_zero_left h)
    have h1 := h16_of_zero hadd0 (hπ_add_eq_zero hxy)
    have h2 := h16_of_zero hsub0 (hπ_sub_eq_zero hxy)
    have hadd := integralNorm_add L x y
    have hsub := integralNorm_sub L x y
    linarith
  have h_ne_zero : ∀ {x : L}, 0 < L.integralNorm x → L.integralNorm x < 16 → π x ≠ 0 := by
    intro x hpos hlt h0
    have hx0 : x ≠ 0 := by
      intro h; subst h; rw [integralNorm_zero] at hpos; omega
    have := h16_of_zero hx0 h0
    omega
  -- Finite norm shells S4, S6, S8
  let S4 : Finset L := (hPos.finite_vectorsOfNorm 4).toFinset
  let S6 : Finset L := (hPos.finite_vectorsOfNorm 6).toFinset
  let S8 : Finset L := (hPos.finite_vectorsOfNorm 8).toFinset
  have hcard_shell : ∀ (n : ℕ),
      (hPos.finite_vectorsOfNorm (n : ℚ)).toFinset.card = L.representationNumber (n : ℚ) := by
    intro n
    rw [representationNumber_def, Set.ncard_eq_toFinset_card _ (hPos.finite_vectorsOfNorm _)]
  have hS4_card : S4.card = 196560 := by
    simpa [S4] using (hcard_shell 4).trans
      (representationNumber_four_of_rootless_rank24 L hPos hEven hUnim hRank hRootless)
  have hS6_card : S6.card = 16773120 := by
    simpa [S6] using (hcard_shell 6).trans
      (representationNumber_six_of_rootless_rank24 L hPos hEven hUnim hRank hRootless)
  have hS8_card : S8.card = 398034000 := by
    simpa [S8] using (hcard_shell 8).trans
      (representationNumber_eight_of_rootless_rank24 L hPos hEven hUnim hRank hRootless)
  have hmem_shell : ∀ (n : ℕ) (x : L),
      x ∈ (hPos.finite_vectorsOfNorm (n : ℚ)).toFinset ↔ L.integralNorm x = (n : ℤ) := by
    intro n x
    rw [Set.Finite.mem_toFinset, mem_vectorsOfNorm_natCast]
  -- Helper: fibers of π on a shell of norm n with 0 < n and 2*n < 16 all have card 2
  have h_img_card : ∀ (n : ℕ) (hn0 : 0 < n) (hn8 : 2 * n < 16),
      2 * (((hPos.finite_vectorsOfNorm (n : ℚ)).toFinset).image π).card =
        ((hPos.finite_vectorsOfNorm (n : ℚ)).toFinset).card := by
    intro n hn0 hn8
    let S := (hPos.finite_vectorsOfNorm (n : ℚ)).toFinset
    have hfib : ∀ q ∈ S.image π, (S.filter (fun x ↦ π x = q)).card = 2 := by
      intro q hq
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hq
      have hxn : L.integralNorm x = n := (hmem_shell n x).mp hxS
      have hnxS : -x ∈ S := (hmem_shell n (-x)).mpr (by rw [integralNorm_neg, hxn])
      have hne : x ≠ -x := by
        intro h
        have h2x : (2 : ℤ) • x = 0 := by
          rw [two_zsmul]
          calc x + x = x + -x := by nth_rw 2 [h]
            _ = 0 := add_neg_cancel x
        have hx0 : x = 0 := by
          have := congr_arg (L.integralNorm) h2x
          rw [integralNorm_zsmul, integralNorm_zero, hxn] at this
          omega
        rw [hx0, integralNorm_zero] at hxn
        omega
      have heq : S.filter (fun y ↦ π y = π x) = {x, -x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hyS, hpy⟩
          have hyn : L.integralNorm y = n := (hmem_shell n y).mp hyS
          by_contra hnot
          push Not at hnot
          have := hsum16 hpy hnot.1 hnot.2
          omega
        · rintro (rfl | rfl)
          · exact ⟨hxS, rfl⟩
          · exact ⟨hnxS, hπ_neg x⟩
      rw [heq, Finset.card_pair hne]
    have hsum := Finset.card_eq_sum_card_image π S
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  have hI4_card : (S4.image π).card = 98280 := by
    have := h_img_card 4 (by omega) (by omega)
    change 2 * (S4.image π).card = S4.card at this
    omega
  have hI6_card : (S6.image π).card = 8386560 := by
    have := h_img_card 6 (by omega) (by omega)
    change 2 * (S6.image π).card = S6.card at this
    omega
  -- Pairwise disjointness of {0}, S4.image π, S6.image π, S8.image π
  have h0_not_I4 : (0 : Fin 24 → ZMod 2) ∉ S4.image π := by
    rintro h
    obtain ⟨x, hx, h0⟩ := Finset.mem_image.mp h
    have hxn : L.integralNorm x = 4 := (hmem_shell 4 x).mp hx
    exact h_ne_zero (by omega) (by omega) h0
  have h0_not_I6 : (0 : Fin 24 → ZMod 2) ∉ S6.image π := by
    rintro h
    obtain ⟨x, hx, h0⟩ := Finset.mem_image.mp h
    have hxn : L.integralNorm x = 6 := (hmem_shell 6 x).mp hx
    exact h_ne_zero (by omega) (by omega) h0
  have h0_not_I8 : (0 : Fin 24 → ZMod 2) ∉ S8.image π := by
    rintro h
    obtain ⟨x, hx, h0⟩ := Finset.mem_image.mp h
    have hxn : L.integralNorm x = 8 := (hmem_shell 8 x).mp hx
    exact h_ne_zero (by omega) (by omega) h0
  have hdisj_shells : ∀ (m n : ℕ) (_hmn : m ≠ n) (_hsum : m + n < 16),
      Disjoint (((hPos.finite_vectorsOfNorm (m : ℚ)).toFinset).image π)
        (((hPos.finite_vectorsOfNorm (n : ℚ)).toFinset).image π) := by
    intro m n hmn hsum
    rw [Finset.disjoint_left]
    intro q hqm hqn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqm
    obtain ⟨y, hy, hpy⟩ := Finset.mem_image.mp hqn
    have hxm : L.integralNorm x = m := (hmem_shell m x).mp hx
    have hyn : L.integralNorm y = n := (hmem_shell n y).mp hy
    have hne : x ≠ y := fun h ↦ by subst h; omega
    have hneg : x ≠ -y := fun h ↦ by
      rw [h, integralNorm_neg] at hxm; omega
    have := hsum16 hpy.symm hne hneg
    omega
  have hdisj46 : Disjoint (S4.image π) (S6.image π) := hdisj_shells 4 6 (by omega) (by omega)
  have hdisj48 : Disjoint (S4.image π) (S8.image π) := hdisj_shells 4 8 (by omega) (by omega)
  have hdisj68 : Disjoint (S6.image π) (S8.image π) := hdisj_shells 6 8 (by omega) (by omega)
  have hI8_le : (S8.image π).card ≤ 8292375 := by
    have hunion : (({0} : Finset (Fin 24 → ZMod 2)) ∪ S4.image π ∪ S6.image π ∪ S8.image π).card ≤
        Fintype.card (Fin 24 → ZMod 2) := Finset.card_le_univ _
    have hcard_univ : Fintype.card (Fin 24 → ZMod 2) = 16777216 := by
      simp [Fintype.card_pi, ZMod.card]
    have hd1 : Disjoint ({0} : Finset (Fin 24 → ZMod 2)) (S4.image π) :=
      Finset.disjoint_singleton_left.mpr h0_not_I4
    have hd2 : Disjoint (({0} : Finset (Fin 24 → ZMod 2)) ∪ S4.image π) (S6.image π) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr h0_not_I6, hdisj46⟩
    have hd3 : Disjoint (({0} : Finset (Fin 24 → ZMod 2)) ∪ S4.image π ∪ S6.image π)
        (S8.image π) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr h0_not_I8, hdisj48⟩,
          hdisj68⟩
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_singleton, hI4_card, hI6_card,
      hcard_univ] at hunion
    omega
  -- Every norm-8 fiber has size ≤ 48 and yields mutually orthogonal vectors
  have hfib_pairs : ∀ q : Fin 24 → ZMod 2,
      let F := S8.filter (fun x ↦ π x = q)
      let P := F.image (fun x ↦ ({x, -x} : Finset L))
      F.card = 2 * P.card ∧ P.card ≤ 24 ∧
        ∃ f : P → L,
          (∀ p, f p ∈ F) ∧
          (∀ p₁ p₂, p₁ ≠ p₂ → L.integralForm (f p₁) (f p₂) = 0) := by
    intro q F P
    have hneg_mem : ∀ {x : L}, x ∈ F → -x ∈ F := by
      intro x hx
      simp only [F, Finset.mem_filter] at hx ⊢
      exact ⟨(hmem_shell 8 (-x)).mpr (by rw [integralNorm_neg, (hmem_shell 8 x).mp hx.1]),
        (hπ_neg x).trans hx.2⟩
    have hne_neg : ∀ {x : L}, x ∈ F → x ≠ -x := by
      intro x hx h
      have h8 : L.integralNorm x = 8 := (hmem_shell 8 x).mp (Finset.mem_filter.mp hx).1
      have h2x : (2 : ℤ) • x = 0 := by
        rw [two_zsmul]
        calc x + x = x + -x := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel x
      have := congr_arg L.integralNorm h2x
      rw [integralNorm_zsmul, integralNorm_zero, h8] at this
      omega
    have hFcard : F.card = 2 * P.card := by
      have hsum := Finset.card_eq_sum_card_image (fun x : L ↦ ({x, -x} : Finset L)) F
      have h2 : ∀ p ∈ P, (F.filter (fun y ↦ ({y, -y} : Finset L) = p)).card = 2 := by
        intro p hp
        obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hp
        have heq : F.filter (fun y ↦ ({y, -y} : Finset L) = {x, -x}) = {x, -x} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hpair⟩
            have hy : y ∈ ({x, -x} : Finset L) := by
              rw [← hpair]; exact Finset.mem_insert_self y {-y}
            simpa using hy
          · rintro (rfl | rfl)
            · exact ⟨hxF, rfl⟩
            · refine ⟨hneg_mem hxF, ?_⟩
              rw [neg_neg, Finset.pair_comm]
        rw [heq, Finset.card_pair (hne_neg hxF)]
      rw [hsum, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    -- Choose one representative per antipodal pair
    have hP_nonempty : ∀ p : P, (p : Finset L).Nonempty := by
      intro ⟨p, hp⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨x, Finset.mem_insert_self x {-x}⟩
    let f : P → L := fun p ↦ (hP_nonempty p).choose
    have hf_mem_p : ∀ p : P, f p ∈ (p : Finset L) := fun p ↦ (hP_nonempty p).choose_spec
    have hf_pair : ∀ p : P, ({f p, -f p} : Finset L) = (p : Finset L) := by
      intro ⟨p, hp⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      have hmem := hf_mem_p ⟨{x, -x}, hp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · simp [h]
      · rw [h, neg_neg, Finset.pair_comm]
    have hf_F : ∀ p : P, f p ∈ F := by
      intro ⟨p, hp⟩
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hp
      have hmem := hf_mem_p ⟨{x, -x}, hp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · rw [h]; exact hxF
      · rw [h]; exact hneg_mem hxF
    have hf_orth : ∀ p₁ p₂ : P, p₁ ≠ p₂ → L.integralForm (f p₁) (f p₂) = 0 := by
      intro p₁ p₂ hne
      have h1 := Finset.mem_filter.mp (hf_F p₁)
      have h2 := Finset.mem_filter.mp (hf_F p₂)
      have hne1 : f p₁ ≠ f p₂ := by
        intro h
        apply hne
        apply Subtype.ext
        rw [← hf_pair p₁, ← hf_pair p₂, h]
      have hne2 : f p₁ ≠ -f p₂ := by
        intro h
        apply hne
        apply Subtype.ext
        rw [← hf_pair p₁, ← hf_pair p₂, h, neg_neg, Finset.pair_comm]
      exact h_orth ((hmem_shell 8 _).mp h1.1) ((hmem_shell 8 _).mp h2.1)
        (h1.2.trans h2.2.symm) hne1 hne2
    have hlin : LinearIndependent ℚ (fun p : P ↦ (f p : V)) := by
      refine linearIndependent_of_orthogonal L (fun p ↦ ?_) (fun p₁ p₂ hne ↦ ?_)
      · rw [← norm_apply, ← integralNorm_cast,
          (hmem_shell 8 _).mp (Finset.mem_filter.mp (hf_F p)).1]
        norm_num
      · rw [← integralForm_cast, hf_orth p₁ p₂ hne, Int.cast_zero]
    have hP_le : P.card ≤ 24 := by
      have : FiniteDimensional ℚ V := L.finiteDimensional
      have hcard_le := hlin.fintype_card_le_finrank
      rw [Fintype.card_coe, ← finrank_carrier, hRank] at hcard_le
      exact hcard_le
    exact ⟨hFcard, hP_le, f, hf_F, hf_orth⟩
  -- Pigeonhole on S8.image π
  have hfib_le48 : ∀ q ∈ S8.image π, (S8.filter (fun x ↦ π x = q)).card ≤ 48 := by
    intro q _
    obtain ⟨hFcard, hP_le, _⟩ := hfib_pairs q
    omega
  have hsum_eq : ∑ q ∈ S8.image π, (S8.filter (fun x ↦ π x = q)).card =
      ∑ _q ∈ S8.image π, (48 : ℕ) := by
    have h1 : ∑ q ∈ S8.image π, (S8.filter (fun x ↦ π x = q)).card = 398034000 := by
      rw [← Finset.card_eq_sum_card_image π S8, hS8_card]
    have h2 : ∑ q ∈ S8.image π, (S8.filter (fun x ↦ π x = q)).card ≤
        ∑ _q ∈ S8.image π, (48 : ℕ) := Finset.sum_le_sum hfib_le48
    have h3 : ∑ _q ∈ S8.image π, (48 : ℕ) ≤ 398034000 := by
      rw [Finset.sum_const, smul_eq_mul]
      omega
    omega
  have hI8_nonempty : (S8.image π).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum_eq
    have h1 : ∑ q ∈ S8.image π, (S8.filter (fun x ↦ π x = q)).card = 398034000 := by
      rw [← Finset.card_eq_sum_card_image π S8, hS8_card]
    rw [h, Finset.sum_empty] at h1
    omega
  obtain ⟨q₀, hq₀⟩ := hI8_nonempty
  have hq₀_card : (S8.filter (fun x ↦ π x = q₀)).card = 48 :=
    (Finset.sum_eq_sum_iff_of_le hfib_le48).mp hsum_eq q₀ hq₀
  obtain ⟨hFcard, _, f, hf_F, hf_orth⟩ := hfib_pairs q₀
  let F₀ := S8.filter (fun x ↦ π x = q₀)
  let P₀ := F₀.image (fun x ↦ ({x, -x} : Finset L))
  have hP₀_card : Fintype.card P₀ = 24 := by
    rw [Fintype.card_coe]
    have h48 : F₀.card = 48 := hq₀_card
    change F₀.card = 2 * P₀.card at hFcard
    omega
  let eP : Fin 24 ≃ P₀ := (Fintype.equivFinOfCardEq hP₀_card).symm
  refine ⟨fun i ↦ f (eP i), fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · exact (hmem_shell 8 _).mp (Finset.mem_filter.mp (hf_F (eP i))).1
  · exact hf_orth (eP i) (eP j) (fun h ↦ hij (eP.injective h))
  · apply (hπ _).mp
    exact hπ_sub_eq_zero ((Finset.mem_filter.mp (hf_F (eP i))).2.trans
      (Finset.mem_filter.mp (hf_F (eP j))).2.symm)

end Frame

/-! ### Part 2: Coordinate lattice, doubly-even Golay code, and Leech shift -/

section CoordinateModel

private noncomputable abbrev L2D : IntegralLattice (Fin 24 → ℚ) :=
  ConstructionB.integralLattice (⊥ : LinearCode (ZMod 2) (Fin 24)) Submodule.isSelfOrthogonal_bot

private lemma mem_L2D_carrier_iff (x : Fin 24 → ℚ) :
    x ∈ L2D.carrier ↔ ∃ a : Fin 24 → ℤ, Even (∑ i, a i) ∧ (fun i ↦ (2 * a i : ℚ)) = x := by
  rw [ConstructionB.integralLattice_carrier, ConstructionB.mem_lattice, ConstructionA.mem_lattice]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, ⟨k, hk⟩⟩
    have hdvd : ∀ i, (2 : ℤ) ∣ z i := fun i ↦ by
      have hi : (z i : ZMod 2) = 0 := congr_fun hz i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) 2).mp hi
    refine ⟨fun i ↦ z i / 2, ?_, ?_⟩
    · refine ⟨k, ?_⟩
      have hsum : (∑ i : Fin 24, z i) = 4 * k := by
        have hk' : ((∑ i : Fin 24, z i : ℤ) : ℚ) = ((4 * k : ℤ) : ℚ) := by
          simpa using hk
        exact_mod_cast hk'
      have h2sum : 2 * ∑ i : Fin 24, z i / 2 = ∑ i : Fin 24, z i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Int.mul_ediv_cancel' (hdvd i)
      dsimp only
      omega
    · ext i
      have hmul := Int.mul_ediv_cancel' (hdvd i)
      have : ((2 * (z i / 2) : ℤ) : ℚ) = (z i : ℚ) := by exact_mod_cast hmul
      simpa using this
  · rintro ⟨a, ⟨k, hk⟩, rfl⟩
    refine ⟨⟨fun i ↦ 2 * a i, ?_, ?_⟩, ⟨k, ?_⟩⟩
    · ext i
      change ((2 * a i : ℤ) : ZMod 2) = 0
      rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
    · ext i; push_cast; rfl
    · have hsum : ∑ i : Fin 24, (2 * (a i : ℚ)) = 2 * ((∑ i : Fin 24, a i : ℤ) : ℚ) := by
        rw [← Finset.mul_sum]; push_cast; rfl
      rw [hsum, hk]
      push_cast
      ring

private lemma L2D_discriminant : L2D.discriminant = 2 ^ 26 := by
  have h1 := ConstructionB.discriminant_integralLattice
    (⊥ : LinearCode (ZMod 2) (Fin 24)) Submodule.isSelfOrthogonal_bot
  have hzero : ConstructionA.integralLattice 2
      (⊥ : Submodule (ZMod 2) (Fin 24 → ZMod 2)).toAddSubgroup
      ((ConstructionA.toZModSubmodule_toAddSubgroup_le_euclideanDual_iff 2
        (⊥ : Submodule (ZMod 2) (Fin 24 → ZMod 2))).mpr Submodule.isSelfOrthogonal_bot) =
      ConstructionA.zeroLattice 2 (Fin 24) := by
    apply IntegralLattice.ext
    · rw [ConstructionA.integralLattice_carrier, ConstructionA.zeroLattice_carrier]
      rfl
    · rw [ConstructionA.integralLattice_form, ConstructionA.zeroLattice_form]
  rw [hzero] at h1
  have hcard : (ConstructionA.zeroLattice 2 (Fin 24)).discriminant = 2 ^ 24 := by
    rw [← natCard_discriminantGroup,
      Nat.card_congr (ConstructionA.discriminantEquiv 2 (Fin 24)).toEquiv]
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card]
  change L2D.discriminant = 2 ^ 26
  rw [h1, hcard]
  norm_num

private lemma single_four_mem_L2D (i : Fin 24) :
    Pi.single i (4 : ℚ) ∈ L2D.carrier := by
  rw [mem_L2D_carrier_iff]
  refine ⟨Pi.single i (2 : ℤ), ?_, ?_⟩
  · simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    exact ⟨1, rfl⟩
  · ext j
    by_cases h : j = i
    · subst h; simp; norm_num
    · simp [Pi.single_eq_of_ne h]

private lemma single_two_sub_mem_L2D (i j : Fin 24) :
    Pi.single i (2 : ℚ) - Pi.single j (2 : ℚ) ∈ L2D.carrier := by
  rw [mem_L2D_carrier_iff]
  refine ⟨Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ), ?_, ?_⟩
  · simp [Finset.sum_sub_distrib, Finset.sum_pi_single']
  · ext k
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp
    · subst hki; simp [Pi.single_eq_of_ne hkj]
    · subst hkj; simp [Pi.single_eq_of_ne hki]
    · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

private lemma L2D_carrier_le_of_generators {S : Submodule ℤ (Fin 24 → ℚ)}
    (h4 : ∀ i, Pi.single i (4 : ℚ) ∈ S)
    (h2 : ∀ i j, Pi.single i (2 : ℚ) - Pi.single j (2 : ℚ) ∈ S) :
    L2D.carrier ≤ S := by
  intro x hx
  obtain ⟨a, ⟨k, hk⟩, rfl⟩ := (mem_L2D_carrier_iff x).mp hx
  have heq : (fun i ↦ (2 * a i : ℚ)) =
      (∑ i : Fin 24, a i • (Pi.single i (2 : ℚ) - Pi.single (0 : Fin 24) (2 : ℚ))) +
        k • Pi.single (0 : Fin 24) (4 : ℚ) := by
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [Pi.sub_apply, zsmul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib]
    have hsum1 :
        ∑ i : Fin 24, (a i : ℚ) * (Pi.single i (2 : ℚ) : Fin 24 → ℚ) j = (2 * a j : ℚ) := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum1, ← Finset.sum_mul]
    by_cases hj : j = 0
    · subst hj
      simp only [Pi.single_eq_same]
      have hk' : (∑ i : Fin 24, (a i : ℚ)) = 2 * (k : ℚ) := by
        have : ((∑ i : Fin 24, a i : ℤ) : ℚ) = ((k + k : ℤ) : ℚ) := by exact_mod_cast hk
        push_cast at this
        linarith
      rw [hk']
      ring
    · simp [Pi.single_eq_of_ne hj]
  rw [heq]
  exact S.add_mem (S.sum_mem fun i _ ↦ S.smul_mem (a i) (h2 i 0)) (S.smul_mem k (h4 0))

private lemma two_mul_coord_int_and_diff_int {M : IntegralLattice (Fin 24 → ℚ)}
    (hform : M.form = ConstructionA.form 2) (hL2D : L2D.carrier ≤ M.carrier)
    {x : Fin 24 → ℚ} (hx : x ∈ M.carrier) :
    (∀ i, ∃ a : ℤ, (a : ℚ) = 2 * x i) ∧ (∀ i j, ∃ d : ℤ, (d : ℚ) = x i - x j) := by
  constructor
  · intro i
    have hmem := M.form_mem_one ⟨x, hx⟩ ⟨Pi.single i 4, hL2D (single_four_mem_L2D i)⟩
    rw [hform, ConstructionA.form_apply] at hmem
    have hval : (x ⬝ᵥ Pi.single i (4 : ℚ)) / (2 : ℕ) = 2 * x i := by
      rw [dotProduct_single]
      norm_num
      ring
    rw [hval, Submodule.mem_one] at hmem
    exact hmem
  · intro i j
    have hmem := M.form_mem_one ⟨x, hx⟩
      ⟨Pi.single i 2 - Pi.single j 2, hL2D (single_two_sub_mem_L2D i j)⟩
    rw [hform, ConstructionA.form_apply, dotProduct_sub, dotProduct_single, dotProduct_single]
      at hmem
    have hval : (x i * 2 - x j * 2) / (2 : ℕ) = x i - x j := by norm_num; ring
    rw [hval, Submodule.mem_one] at hmem
    exact hmem

private lemma rat_floor_int_eq {q : ℚ} {z : ℤ} (h : (z : ℚ) = q) : q.floor = z := by
  rw [← h, Rat.floor_intCast]

private def permEquiv (σ : Equiv.Perm (Fin 24)) : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ σ

private lemma form_permEquiv (σ : Equiv.Perm (Fin 24)) (x y : Fin 24 → ℚ) :
    ConstructionA.form 2 (permEquiv σ x) (permEquiv σ y) = ConstructionA.form 2 x y := by
  simp only [ConstructionA.form_apply, dotProduct, permEquiv, LinearEquiv.funCongrLeft_apply]
  congr 1
  exact Equiv.sum_comp σ (fun i ↦ x i * y i)

private lemma transport_form_permEquiv {M : IntegralLattice (Fin 24 → ℚ)}
    (hform : M.form = ConstructionA.form 2) (σ : Equiv.Perm (Fin 24)) :
    (M.transport (permEquiv σ)).form = ConstructionA.form 2 := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  rw [transport_form, LinearMap.BilinForm.comp_apply, hform]
  have hsymm : (permEquiv σ).symm = permEquiv σ.symm := rfl
  change ConstructionA.form 2 ((permEquiv σ).symm x) ((permEquiv σ).symm y) =
    ConstructionA.form 2 x y
  rw [hsymm]
  exact form_permEquiv σ.symm x y

private def signEquiv (r : Fin 24 → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1) :
    (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ) where
  toFun x i := (r i : ℚ) * x i
  invFun x i := (r i : ℚ) * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv x := by
    ext i
    rcases hr i with h | h <;> simp [h]
  right_inv x := by
    ext i
    rcases hr i with h | h <;> simp [h]

private lemma form_signEquiv (r : Fin 24 → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (x y : Fin 24 → ℚ) :
    ConstructionA.form 2 (signEquiv r hr x) (signEquiv r hr y) = ConstructionA.form 2 x y := by
  simp only [ConstructionA.form_apply, dotProduct, signEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hr i with h | h <;> simp [h]

private lemma transport_form_signEquiv {M : IntegralLattice (Fin 24 → ℚ)}
    (hform : M.form = ConstructionA.form 2) (r : Fin 24 → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1) :
    (M.transport (signEquiv r hr)).form = ConstructionA.form 2 := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  rw [transport_form, LinearMap.BilinForm.comp_apply, hform]
  exact form_signEquiv r hr x y

private lemma L2D_le_transport_permEquiv {M : IntegralLattice (Fin 24 → ℚ)}
    (hL2D : L2D.carrier ≤ M.carrier) (σ : Equiv.Perm (Fin 24)) :
    L2D.carrier ≤ (M.transport (permEquiv σ)).carrier := by
  intro x hx
  rw [transport_carrier, Submodule.mem_map]
  refine ⟨(permEquiv σ).symm x, hL2D ?_, by simp⟩
  obtain ⟨a, ha, rfl⟩ := (mem_L2D_carrier_iff x).mp hx
  rw [mem_L2D_carrier_iff]
  refine ⟨fun i ↦ a (σ.symm i), ?_, ?_⟩
  · simpa [Equiv.sum_comp σ.symm a] using ha
  · ext i
    rfl

private lemma L2D_le_transport_signEquiv {M : IntegralLattice (Fin 24 → ℚ)}
    (hL2D : L2D.carrier ≤ M.carrier) (r : Fin 24 → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1) :
    L2D.carrier ≤ (M.transport (signEquiv r hr)).carrier := by
  intro x hx
  rw [transport_carrier, Submodule.mem_map]
  refine ⟨(signEquiv r hr).symm x, hL2D ?_, by simp⟩
  obtain ⟨a, ⟨k, hk⟩, rfl⟩ := (mem_L2D_carrier_iff x).mp hx
  rw [mem_L2D_carrier_iff]
  refine ⟨fun i ↦ r i * a i, ?_, ?_⟩
  · have hmod : (∑ i : Fin 24, r i * a i : ℤ) ≡ ∑ i : Fin 24, a i [ZMOD 2] := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hr i with h | h <;> simp [h]
    have hdvd : (2 : ℤ) ∣ ∑ i : Fin 24, a i := ⟨k, by omega⟩
    have hdvd' : (2 : ℤ) ∣ ∑ i : Fin 24, r i * a i :=
      (Int.modEq_zero_iff_dvd).mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr hdvd))
    rcases hdvd' with ⟨m, hm⟩
    exact ⟨m, by dsimp only; omega⟩
  · ext i
    simp only [signEquiv, LinearEquiv.coe_symm_mk]
    push_cast
    ring

private lemma exists_isometry_leechLattice_of_coordinate_model
    (M : IntegralLattice (Fin 24 → ℚ))
    (hEven : M.IsEven) (hUnim : M.IsUnimodular) (hRootless : M.vectorsOfNorm 2 = ∅)
    (hform : M.form = ConstructionA.form 2) (hL2D : L2D.carrier ≤ M.carrier) :
    Nonempty (Isometry M TauCeti.leechLattice) := by
  -- Step A: Integer sublattice M₀ and parity homomorphism
  let Z24 : Submodule ℤ (Fin 24 → ℚ) := (ConstructionA.zeroLattice 2 (Fin 24)).dualCarrier
  let M₀ : Submodule ℤ (Fin 24 → ℚ) := M.carrier ⊓ Z24
  have hmem_Z24 : ∀ x : Fin 24 → ℚ, x ∈ Z24 ↔ ∃ z : Fin 24 → ℤ, (fun i ↦ (z i : ℚ)) = x :=
    fun x ↦ ConstructionA.mem_zeroLattice_dualCarrier_iff 2 (Fin 24)
  have hL2D_le_Z24 : L2D.carrier ≤ Z24 := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := (mem_L2D_carrier_iff x).mp hx
    exact (hmem_Z24 _).mpr ⟨fun i ↦ 2 * a i, by ext i; push_cast; rfl⟩
  have hL2D_le_M₀ : L2D.carrier ≤ M₀ := le_inf hL2D hL2D_le_Z24
  have hM₀_le_M : M₀ ≤ M.carrier := inf_le_left
  let parity : M.carrier →+ ZMod 2 :=
    { toFun := fun x ↦ ((2 * (x : Fin 24 → ℚ) 0).floor : ZMod 2)
      map_zero' := by
        change ((2 * (0 : ℚ)).floor : ZMod 2) = 0
        rw [mul_zero, rat_floor_int_eq (Int.cast_zero (R := ℚ)), Int.cast_zero]
      map_add' := fun x y ↦ by
        obtain ⟨a, ha⟩ := (two_mul_coord_int_and_diff_int hform hL2D x.2).1 0
        obtain ⟨b, hb⟩ := (two_mul_coord_int_and_diff_int hform hL2D y.2).1 0
        have hab : ((a + b : ℤ) : ℚ) = 2 * ((x + y : M.carrier) : Fin 24 → ℚ) 0 := by
          push_cast; simp [ha, hb, mul_add]
        rw [rat_floor_int_eq hab, rat_floor_int_eq ha, rat_floor_int_eq hb, Int.cast_add] }
  have hker_parity : parity.ker = M₀.toAddSubgroup.addSubgroupOf M.carrier.toAddSubgroup := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker]
    obtain ⟨h2x, hdiff⟩ := two_mul_coord_int_and_diff_int hform hL2D hx
    obtain ⟨a0, ha0⟩ := h2x 0
    change ((2 * x 0).floor : ZMod 2) = 0 ↔ x ∈ M₀
    rw [rat_floor_int_eq ha0, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨z0, hz0⟩
      refine ⟨hx, (hmem_Z24 x).mpr ?_⟩
      have hx0 : (z0 : ℚ) = x 0 := by
        have : ((2 * z0 : ℤ) : ℚ) = 2 * x 0 := by rw [← ha0, hz0]; norm_num
        push_cast at this; linarith
      refine ⟨fun i ↦ z0 + (hdiff i 0).choose, ?_⟩
      ext i
      have hi := (hdiff i 0).choose_spec
      push_cast
      linarith
    · intro hxM₀
      obtain ⟨z, hz⟩ := (hmem_Z24 x).mp hxM₀.2
      refine ⟨z 0, ?_⟩
      have h0 : (z 0 : ℚ) = x 0 := congr_fun hz 0
      have : (a0 : ℚ) = ((2 * z 0 : ℤ) : ℚ) := by push_cast; linarith
      have : a0 = 2 * z 0 := by exact_mod_cast this
      simpa using this
  have hM₀_index_le : M₀.toAddSubgroup.relIndex M.carrier.toAddSubgroup ≤ 2 := by
    rw [AddSubgroup.relIndex, ← hker_parity, AddSubgroup.index_ker]
    calc Nat.card parity.range ≤ Nat.card (ZMod 2) := Nat.card_le_card_of_injective _
            Subtype.val_injective
      _ = 2 := by simp [Nat.card_eq_fintype_card, ZMod.card]
  -- Step B: Mod-2 code C = image of M₀ → (Fin 24 → ZMod 2)
  let φ : M₀ →+ (Fin 24 → ZMod 2) :=
    { toFun := fun x i ↦ (((x : Fin 24 → ℚ) i).floor : ZMod 2)
      map_zero' := by
        ext i
        change (((0 : ℚ).floor : ℤ) : ZMod 2) = 0
        rw [rat_floor_int_eq (Int.cast_zero (R := ℚ)), Int.cast_zero]
      map_add' := fun x y ↦ by
        obtain ⟨zx, hzx⟩ := (hmem_Z24 x.1).mp x.2.2
        obtain ⟨zy, hzy⟩ := (hmem_Z24 y.1).mp y.2.2
        ext i
        have hxi : (zx i : ℚ) = x.1 i := congr_fun hzx i
        have hyi : (zy i : ℚ) = y.1 i := congr_fun hzy i
        have hxyi : ((zx i + zy i : ℤ) : ℚ) = ((x + y : M₀) : Fin 24 → ℚ) i := by
          push_cast; simp [hxi, hyi]
        change (((x + y : M₀) : Fin 24 → ℚ) i).floor =
          (((x : Fin 24 → ℚ) i).floor : ZMod 2) + (((y : Fin 24 → ℚ) i).floor : ZMod 2)
        rw [rat_floor_int_eq hxyi, rat_floor_int_eq hxi, rat_floor_int_eq hyi, Int.cast_add] }
  let C : Submodule (ZMod 2) (Fin 24 → ZMod 2) := AddSubgroup.toZModSubmodule 2 φ.range
  have hmem_C : ∀ c : Fin 24 → ZMod 2,
      c ∈ C ↔ ∃ z : Fin 24 → ℤ, (fun i ↦ (z i : ℚ)) ∈ M.carrier ∧ (fun i ↦ (z i : ZMod 2)) = c := by
    intro c
    change c ∈ φ.range ↔ _
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨z, hz⟩ := (hmem_Z24 x).mp hx.2
      refine ⟨z, hz.symm ▸ hx.1, ?_⟩
      ext i
      exact (congr_arg (Int.cast : ℤ → ZMod 2) (rat_floor_int_eq (congr_fun hz i))).symm
    · rintro ⟨z, hzM, rfl⟩
      refine ⟨⟨fun i ↦ (z i : ℚ), hzM, (hmem_Z24 _).mpr ⟨z, rfl⟩⟩, ?_⟩
      ext i
      change (((z i : ℚ).floor : ℤ) : ZMod 2) = (z i : ZMod 2)
      rw [Rat.floor_intCast]
  have hker_φ : φ.ker = L2D.carrier.toAddSubgroup.addSubgroupOf M₀.toAddSubgroup := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker]
    obtain ⟨z, hz⟩ := (hmem_Z24 x).mp hx.2
    constructor
    · intro h0
      have hdvd : ∀ i, (2 : ℤ) ∣ z i := fun i ↦ by
        have hi : ((x i).floor : ZMod 2) = 0 := congr_fun h0 i
        rw [rat_floor_int_eq (congr_fun hz i)] at hi
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) 2).mp hi
      let a : Fin 24 → ℤ := fun i ↦ z i / 2
      have h2a : (fun i ↦ (2 * a i : ℚ)) = x := by
        rw [← hz]
        ext i
        have := Int.mul_ediv_cancel' (hdvd i)
        have : ((2 * a i : ℤ) : ℚ) = (z i : ℚ) := by exact_mod_cast this
        simpa using this
      by_cases heven : Even (∑ i, a i)
      · exact (mem_L2D_carrier_iff x).mpr ⟨a, heven, h2a⟩
      · exfalso
        let b : Fin 24 → ℤ := Function.update a 0 (a 0 - 1)
        have hb_even : Even (∑ i, b i) := by
          have hsum : ∑ i, b i = (∑ i, a i) - 1 := by
            simp only [b, Finset.sum_update_of_mem (Finset.mem_univ (0 : Fin 24)),
              Finset.sdiff_singleton_eq_erase]
            have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ (0 : Fin 24))
            omega
          rw [hsum]
          rcases Int.even_or_odd (∑ i, a i) with h | ⟨k, hk⟩
          · exact absurd h heven
          · exact ⟨k, by omega⟩
        have hyM : (fun i ↦ (2 * b i : ℚ)) ∈ M.carrier :=
          hL2D ((mem_L2D_carrier_iff _).mpr ⟨b, hb_even, rfl⟩)
        have hdiff : x - (fun i ↦ (2 * b i : ℚ)) = Pi.single (0 : Fin 24) (2 : ℚ) := by
          rw [← h2a]
          ext i
          by_cases hi : i = 0
          · subst hi; simp [b]; ring
          · simp [b, hi]
        have hsingle : Pi.single (0 : Fin 24) (2 : ℚ) ∈ M.carrier := by
          rw [← hdiff]
          exact M.carrier.sub_mem hx.1 hyM
        have hnorm2 : ⟨Pi.single (0 : Fin 24) (2 : ℚ), hsingle⟩ ∈ M.vectorsOfNorm 2 := by
          rw [mem_vectorsOfNorm, norm_apply, hform, ConstructionA.form_apply, dotProduct_single]
          norm_num
        rw [hRootless] at hnorm2
        exact hnorm2
    · intro hxL2D
      obtain ⟨a, _, ha⟩ := (mem_L2D_carrier_iff x).mp hxL2D
      ext i
      have hi : ((2 * a i : ℤ) : ℚ) = x i := by
        have := congr_fun ha i
        push_cast
        exact this
      change ((x i).floor : ZMod 2) = 0
      rw [rat_floor_int_eq hi, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
  -- Step C: C is doubly even, has card 4096, [M : M₀] = 2, and min weight ≥ 8
  have hC_de : BinaryCode.IsDoublyEven C := by
    rw [BinaryCode.isDoublyEven_iff]
    intro c hc
    obtain ⟨z, hzM, rfl⟩ := (hmem_C c).mp hc
    obtain ⟨k, hk⟩ := hEven.exists_norm_eq_two_mul ⟨fun i ↦ (z i : ℚ), hzM⟩
    have hnorm : M.norm (fun i ↦ (z i : ℚ)) = ((∑ i : Fin 24, z i ^ 2 : ℤ) : ℚ) / 2 := by
      rw [norm_apply, hform, ConstructionA.form_apply, dotProduct]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h4sum : (4 : ℤ) ∣ ∑ i : Fin 24, z i ^ 2 := by
      rw [hnorm] at hk
      refine ⟨k, ?_⟩
      have : ((∑ i : Fin 24, z i ^ 2 : ℤ) : ℚ) = ((4 * k : ℤ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_ofNat]; linarith
      exact_mod_cast this
    have hmod4 : ((∑ i : Fin 24, z i ^ 2 : ℤ) : ZMod 4) =
        ((∑ i : Fin 24, (((z i : ZMod 2).val : ℤ)) : ℤ) : ZMod 4) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.even_or_odd (z i) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h0 : (z i : ZMod 2) = 0 := by
          rw [ht, Int.cast_add, CharTwo.add_self_eq_zero]
        rw [h0, ZMod.val_zero, Nat.cast_zero, ht]
        have : (t + t) ^ 2 = 4 * t ^ 2 := by ring
        rw [← Int.cast_pow, this, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 from rfl, zero_mul]
      · have h1 : (z i : ZMod 2) = 1 := by
          rw [ht, Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul,
            zero_add, Int.cast_one]
        rw [h1, ZMod.val_one, Nat.cast_one, ht]
        have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
        rw [← Int.cast_pow, this, Int.cast_add, Int.cast_mul,
          show ((4 : ℤ) : ZMod 4) = 0 from rfl, zero_mul, zero_add, Int.cast_one]
    have hsum_val : (∑ i : Fin 24, (((z i : ZMod 2).val : ℤ))) =
        (hammingNorm (fun i ↦ (z i : ZMod 2)) : ℤ) := by
      rw [← TauCeti.sum_val_eq_hammingNorm]
      push_cast
      rfl
    have h4zmod : ((hammingNorm (fun i ↦ (z i : ZMod 2)) : ℤ) : ZMod 4) = 0 := by
      rw [← hsum_val, ← hmod4]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4sum
    have h4z : (4 : ℤ) ∣ (hammingNorm (fun i ↦ (z i : ZMod 2)) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h4zmod
    exact_mod_cast h4z
  have hC_card_le : Nat.card C ≤ 4096 := by
    have hso : C.IsSelfOrthogonal := hC_de.isSelfOrthogonal
    have hprod := Submodule.natCard_mul_natCard_euclideanDual C
    have hle : Nat.card C ≤ Nat.card C.euclideanDual :=
      Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hso.le_euclideanDual)
    have hsq : Nat.card C * Nat.card C ≤ 4096 * 4096 := by
      calc Nat.card C * Nat.card C ≤ Nat.card C * Nat.card C.euclideanDual :=
            Nat.mul_le_mul_left _ hle
        _ = Nat.card (ZMod 2) ^ Fintype.card (Fin 24) := hprod
        _ = 4096 * 4096 := by simp [Nat.card_eq_fintype_card, ZMod.card]
    nlinarith
  have hL2D_relIndex_M : L2D.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup = 8192 := by
    have hdisc := discriminant_eq_mul_relIndex_sq L2D M
      (by rw [hform, ConstructionB.integralLattice_form]) hL2D
    have hMdisc : M.discriminant = 1 := (isUnimodular_iff_discriminant_eq_one M).mp hUnim
    rw [L2D_discriminant, hMdisc, one_mul] at hdisc
    nlinarith
  have hL2D_relIndex_M₀ : L2D.carrier.toAddSubgroup.relIndex M₀.toAddSubgroup = Nat.card C := by
    rw [AddSubgroup.relIndex, ← hker_φ, AddSubgroup.index_ker]
    rfl
  have hmul : Nat.card C * M₀.toAddSubgroup.relIndex M.carrier.toAddSubgroup = 8192 := by
    rw [← hL2D_relIndex_M₀, ← hL2D_relIndex_M]
    exact AddSubgroup.relIndex_mul_relIndex L2D.carrier.toAddSubgroup M₀.toAddSubgroup
      M.carrier.toAddSubgroup hL2D_le_M₀ hM₀_le_M
  have hC_card : Nat.card C = 4096 := by nlinarith
  have hM₀_index : M₀.toAddSubgroup.relIndex M.carrier.toAddSubgroup = 2 := by nlinarith
  have hC_min : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c := by
    intro c hc hne
    have h4 : 4 ∣ hammingNorm c := (BinaryCode.isDoublyEven_iff.mp hC_de) c hc
    have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hne
    rcases h4 with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    by_contra hlt
    have hm_eq : m = 1 := by omega
    have hwt4 : hammingNorm c = 4 := by omega
    obtain ⟨z, hzM, hzc⟩ := (hmem_C c).mp hc
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 24, c i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    let y₀ : Fin 24 → ℤ := fun i ↦ ((c i).val : ℤ)
    have h2dvd : ∀ i, (2 : ℤ) ∣ z i - y₀ i := fun i ↦ by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [y₀, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [← hzc]
      exact sub_self _
    let a : Fin 24 → ℤ := fun i ↦ (z i - y₀ i) / 2
    have hza : ∀ i, z i - y₀ i = 2 * a i := fun i ↦ (Int.mul_ediv_cancel' (h2dvd i)).symm
    obtain ⟨y, hyM, hysq⟩ : ∃ y : Fin 24 → ℤ, (fun i ↦ (y i : ℚ)) ∈ M.carrier ∧
        ∀ i, y i ^ 2 = ((c i).val : ℤ) := by
      by_cases heven : Even (∑ i, a i)
      · refine ⟨y₀, ?_, fun i ↦ ?_⟩
        · have huM : (fun i ↦ (2 * a i : ℚ)) ∈ M.carrier :=
            hL2D ((mem_L2D_carrier_iff _).mpr ⟨a, heven, rfl⟩)
          have hsub : (fun i ↦ (z i : ℚ)) - (fun i ↦ (2 * a i : ℚ)) = (fun i ↦ (y₀ i : ℚ)) := by
            ext i
            simp only [Pi.sub_apply]
            have := hza i
            have : (z i : ℚ) - (y₀ i : ℚ) = (2 * a i : ℚ) := by exact_mod_cast this
            linarith
          rw [← hsub]
          exact M.carrier.sub_mem hzM huM
        · have hv := (c i).val_lt
          dsimp only [y₀]
          interval_cases hval : (c i).val <;> norm_num
      · let y : Fin 24 → ℤ := Function.update y₀ i₀ (-1)
        let a' : Fin 24 → ℤ := Function.update a i₀ (a i₀ + 1)
        have ha'_even : Even (∑ i, a' i) := by
          have hsum : ∑ i, a' i = (∑ i, a i) + 1 := by
            simp only [a', Finset.sum_update_of_mem (Finset.mem_univ i₀),
              Finset.sdiff_singleton_eq_erase]
            have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
            omega
          rw [hsum]
          rcases Int.even_or_odd (∑ i, a i) with h | ⟨k, hk⟩
          · exact absurd h heven
          · exact ⟨k + 1, by omega⟩
        have hci₀ : (c i₀).val = 1 := by
          have hv := (c i₀).val_lt
          have hne0 : (c i₀).val ≠ 0 := fun h ↦ hi₀ ((ZMod.val_eq_zero _).mp h)
          omega
        refine ⟨y, ?_, fun i ↦ ?_⟩
        · have huM : (fun i ↦ (2 * a' i : ℚ)) ∈ M.carrier :=
            hL2D ((mem_L2D_carrier_iff _).mpr ⟨a', ha'_even, rfl⟩)
          have hsub : (fun i ↦ (z i : ℚ)) - (fun i ↦ (2 * a' i : ℚ)) = (fun i ↦ (y i : ℚ)) := by
            ext i
            by_cases hi : i = i₀
            · subst hi
              have h1 := hza i
              have hy0i : y₀ i = 1 := by dsimp only [y₀]; rw [hci₀]; norm_num
              simp only [y, a', Function.update_self, Pi.sub_apply]
              have : (z i : ℚ) - 1 = 2 * (a i : ℚ) := by
                have : z i - 1 = 2 * a i := by rwa [hy0i] at h1
                exact_mod_cast this
              push_cast
              linarith
            · have h1 := hza i
              simp only [y, a', Function.update_of_ne hi, Pi.sub_apply]
              have : (z i : ℚ) - (y₀ i : ℚ) = 2 * (a i : ℚ) := by exact_mod_cast h1
              linarith
          rw [← hsub]
          exact M.carrier.sub_mem hzM huM
        · by_cases hi : i = i₀
          · subst hi; simp only [y, Function.update_self, hci₀]; norm_num
          · have hv := (c i).val_lt
            simp only [y, Function.update_of_ne hi, y₀]
            interval_cases hval : (c i).val <;> norm_num
    have hnorm2 : ⟨fun i ↦ (y i : ℚ), hyM⟩ ∈ M.vectorsOfNorm 2 := by
      rw [mem_vectorsOfNorm, norm_apply, hform, ConstructionA.form_apply, dotProduct]
      have hsq : ∑ i : Fin 24, (y i : ℚ) * (y i : ℚ) = (hammingNorm c : ℚ) := by
        rw [← TauCeti.sum_val_eq_hammingNorm]
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := hysq i
        have : ((y i ^ 2 : ℤ) : ℚ) = (((c i).val : ℤ) : ℚ) := by exact_mod_cast this
        simpa [sq] using this
      rw [hsq, hwt4]
      norm_num
    rw [hRootless] at hnorm2
    exact hnorm2
  -- Step D: Permute coordinates so C = BinaryGolay.code
  obtain ⟨σ, hσ⟩ :=
    CodingTheory.exists_perm_eq_binaryGolay_of_doublyEven_minDist_eight C hC_card hC_de hC_min
  let e₁ : Isometry M (M.transport (permEquiv σ)) := M.transportIsometry (permEquiv σ)
  let M₁ : IntegralLattice (Fin 24 → ℚ) := M.transport (permEquiv σ)
  have hM₁_form : M₁.form = ConstructionA.form 2 := transport_form_permEquiv hform σ
  have hM₁_even : M₁.IsEven := e₁.isEven_iff.mp hEven
  have hM₁_unim : M₁.IsUnimodular := e₁.isUnimodular_iff.mp hUnim
  have hM₁_L2D : L2D.carrier ≤ M₁.carrier := L2D_le_transport_permEquiv hL2D σ
  have hM₁_golay : ∀ z : Fin 24 → ℤ, (fun i ↦ (z i : ℚ)) ∈ M₁.carrier →
      (fun i ↦ (z i : ZMod 2)) ∈ TauCeti.BinaryGolay.code := by
    intro z hz
    rw [← hσ, Submodule.mem_map]
    rw [transport_carrier, Submodule.mem_map] at hz
    obtain ⟨x, hxM, hx_eq⟩ := hz
    have hx_val : x = fun i ↦ (z (σ.symm i) : ℚ) := by
      ext i
      have h := congr_fun hx_eq (σ.symm i)
      simpa [permEquiv, LinearEquiv.funCongrLeft_apply] using h
    refine ⟨fun i ↦ (z (σ.symm i) : ZMod 2), (hmem_C _).mpr ⟨fun i ↦ z (σ.symm i), ?_, rfl⟩, ?_⟩
    · exact hx_val ▸ hxM
    · ext i
      simp [LinearEquiv.funCongrLeft_apply]
  -- Step E: Extract an odd vector w ∈ M₁ \ Z24 and reduce modulo L2D
  have hex_odd : ∃ w ∈ M₁.carrier, w ∉ Z24 := by
    have hne : M₀ ≠ M.carrier := by
      intro h
      rw [h, AddSubgroup.relIndex_self] at hM₀_index
      omega
    have hnotle : ¬ M.carrier ≤ Z24 := fun h ↦ hne (inf_eq_left.mpr h)
    obtain ⟨w₀, hw₀M, hw₀Z⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    refine ⟨permEquiv σ w₀, ?_, ?_⟩
    · rw [transport_carrier, Submodule.mem_map]
      exact ⟨w₀, hw₀M, rfl⟩
    · intro hmem
      obtain ⟨z, hz⟩ := (hmem_Z24 _).mp hmem
      apply hw₀Z
      rw [hmem_Z24]
      refine ⟨fun i ↦ z (σ.symm i), ?_⟩
      ext i
      have := congr_fun hz (σ.symm i)
      simpa [permEquiv, LinearEquiv.funCongrLeft_apply] using this
  obtain ⟨w, hwM₁, hwZ⟩ := hex_odd
  obtain ⟨h2w, hdw⟩ := two_mul_coord_int_and_diff_int hM₁_form hM₁_L2D hwM₁
  let a : Fin 24 → ℤ := fun i ↦ (h2w i).choose
  have ha_eq : ∀ i, (a i : ℚ) = 2 * w i := fun i ↦ (h2w i).choose_spec
  have ha_odd : ∀ i, Odd (a i) := by
    intro i
    rcases Int.even_or_odd (a i) with ⟨t, ht⟩ | hodd
    · exfalso
      apply hwZ
      rw [hmem_Z24]
      have hwi : (t : ℚ) = w i := by
        have : ((t + t : ℤ) : ℚ) = 2 * w i := by rw [← ht, ha_eq i]
        push_cast at this; linarith
      refine ⟨fun j ↦ t + (hdw j i).choose, ?_⟩
      ext j
      have hj := (hdw j i).choose_spec
      push_cast; linarith
    · exact hodd
  let r : Fin 24 → ℤ := fun i ↦ if a i % 4 = 1 then 1 else -1
  have hr : ∀ i, r i = 1 ∨ r i = -1 := fun i ↦ by
    dsimp [r]; split_ifs <;> simp
  let b : Fin 24 → ℤ := fun i ↦ (a i - r i) / 4
  have habr : ∀ i, 4 * b i + r i = a i := fun i ↦ by
    rcases ha_odd i with ⟨t, ht⟩
    dsimp [b, r]
    split_ifs <;> omega
  have hb_odd : Odd (∑ i : Fin 24, b i) := by
    rcases Int.even_or_odd (∑ i : Fin 24, b i) with heven | hodd
    · exfalso
      have huM₁ : (fun i ↦ (2 * b i : ℚ)) ∈ M₁.carrier :=
        hM₁_L2D ((mem_L2D_carrier_iff _).mpr ⟨b, heven, rfl⟩)
      let w₀ : Fin 24 → ℚ := w - fun i ↦ (2 * b i : ℚ)
      have hw₀M₁ : w₀ ∈ M₁.carrier := M₁.carrier.sub_mem hwM₁ huM₁
      have hw₀_val : ∀ i, w₀ i = (r i : ℚ) / 2 := fun i ↦ by
        simp only [w₀, Pi.sub_apply]
        have h1 : (4 * (b i : ℚ) + (r i : ℚ)) = 2 * w i := by
          rw [← ha_eq i]; exact_mod_cast habr i
        linarith
      have hnorm3 : M₁.norm w₀ = 3 := by
        rw [norm_apply, hM₁_form, ConstructionA.form_apply, dotProduct]
        have hsum : ∑ i : Fin 24, w₀ i * w₀ i = 6 := by
          have : ∀ i : Fin 24, w₀ i * w₀ i = 1 / 4 := fun i ↦ by
            rw [hw₀_val i]
            rcases hr i with h | h <;> simp [h] <;> norm_num
          simp [this]
          norm_num
        rw [hsum]
        norm_num
      obtain ⟨k, hk⟩ := hM₁_even.exists_norm_eq_two_mul ⟨w₀, hw₀M₁⟩
      rw [hnorm3] at hk
      have : (3 : ℤ) = 2 * k := by exact_mod_cast hk
      omega
    · exact hodd
  let b' : Fin 24 → ℤ := Function.update b 0 (b 0 + r 0)
  have hb'_even : Even (∑ i : Fin 24, b' i) := by
    have hsum : ∑ i, b' i = (∑ i, b i) + r 0 := by
      simp only [b', Finset.sum_update_of_mem (Finset.mem_univ (0 : Fin 24)),
        Finset.sdiff_singleton_eq_erase]
      have hadd := Finset.add_sum_erase Finset.univ b (Finset.mem_univ (0 : Fin 24))
      omega
    rw [hsum]
    rcases hb_odd with ⟨k, hk⟩
    rcases hr 0 with h | h
    · exact ⟨k + 1, by omega⟩
    · exact ⟨k, by omega⟩
  have hu'M₁ : (fun i ↦ (2 * b' i : ℚ)) ∈ M₁.carrier :=
    hM₁_L2D ((mem_L2D_carrier_iff _).mpr ⟨b', hb'_even, rfl⟩)
  let w' : Fin 24 → ℚ := w - fun i ↦ (2 * b' i : ℚ)
  have hw'M₁ : w' ∈ M₁.carrier := M₁.carrier.sub_mem hwM₁ hu'M₁
  -- Step F: Apply sign flip to place TauCeti.leechShift in M₂
  let e₂ : Isometry M₁ (M₁.transport (signEquiv r hr)) := M₁.transportIsometry (signEquiv r hr)
  let M₂ : IntegralLattice (Fin 24 → ℚ) := M₁.transport (signEquiv r hr)
  have hM₂_form : M₂.form = ConstructionA.form 2 := transport_form_signEquiv hM₁_form r hr
  have hM₂_unim : M₂.IsUnimodular := e₂.isUnimodular_iff.mp hM₁_unim
  have hM₂_L2D : L2D.carrier ≤ M₂.carrier := L2D_le_transport_signEquiv hM₁_L2D r hr
  have hsign_w' : signEquiv r hr w' = TauCeti.leechShift := by
    ext i
    simp only [signEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, w', Pi.sub_apply]
    have h1 : (4 * (b i : ℚ) + (r i : ℚ)) = 2 * w i := by
      rw [← ha_eq i]; exact_mod_cast habr i
    by_cases hi : i = 0
    · subst hi
      rw [TauCeti.leechShift_zero]
      simp only [b', Function.update_self, Int.cast_add]
      rcases hr 0 with h | h <;> simp [h] at h1 ⊢ <;> linarith
    · rw [TauCeti.leechShift_of_ne_zero hi]
      simp only [b', Function.update_of_ne hi]
      rcases hr i with h | h <;> simp [h] at h1 ⊢ <;> linarith
  have hshift_mem : TauCeti.leechShift ∈ M₂.carrier := by
    rw [← hsign_w', transport_carrier, Submodule.mem_map]
    exact ⟨w', hw'M₁, rfl⟩
  -- Step G: Prove M₂.carrier ≤ TauCeti.leechLattice.carrier, hence M₂ = TauCeti.leechLattice
  have hM₂_int_le : ∀ x ∈ M₂.carrier, x ∈ Z24 →
      x ∈ TauCeti.BinaryGolay.constructionBLattice.carrier := by
    intro x hxM₂ hxZ
    obtain ⟨z, rfl⟩ := (hmem_Z24 x).mp hxZ
    rw [TauCeti.BinaryGolay.constructionBLattice_carrier, ConstructionB.intCast_mem_lattice]
    constructor
    · -- Mod 2 lies in BinaryGolay.code
      rw [transport_carrier, Submodule.mem_map] at hxM₂
      obtain ⟨y, hyM₁, hy_eq⟩ := hxM₂
      have hy_val : y = fun i ↦ ((r i * z i : ℤ) : ℚ) := by
        ext i
        have hi := congr_fun hy_eq i
        change (r i : ℚ) * y i = (z i : ℚ) at hi
        push_cast
        rcases hr i with h | h <;> simp [h] at hi ⊢ <;> linarith
      have hcode := hM₁_golay (fun i ↦ r i * z i) (hy_val ▸ hyM₁)
      have hsame : (fun i ↦ ((r i * z i : ℤ) : ZMod 2)) = fun i ↦ (z i : ZMod 2) := by
        ext i
        rcases hr i with h | h <;> simp [h]
      exact hsame ▸ hcode
    · -- Sum divisible by 4 from pairing with leechShift
      have hpair := M₂.form_mem_one ⟨TauCeti.leechShift, hshift_mem⟩ ⟨fun i ↦ (z i : ℚ), hxM₂⟩
      rw [hM₂_form, ← TauCeti.BinaryGolay.constructionBLattice_form,
        TauCeti.constructionBLattice_form_leechShift_left, Submodule.mem_one] at hpair
      obtain ⟨k, hk⟩ := hpair
      refine ⟨k + z 0, ?_⟩
      simp only [eq_intCast] at hk
      have hsum : ((∑ i : Fin 24, z i : ℤ) : ℚ) = ((4 * (k + z 0) : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hsum
  have hM₂_le_leech : M₂.carrier ≤ TauCeti.leechLattice.carrier := by
    intro x hxM₂
    rw [TauCeti.mem_leechLattice_carrier_iff]
    by_cases hxZ : x ∈ Z24
    · exact Or.inl (hM₂_int_le x hxM₂ hxZ)
    · right
      refine hM₂_int_le (x - TauCeti.leechShift) (M₂.carrier.sub_mem hxM₂ hshift_mem) ?_
      obtain ⟨h2x, hdx⟩ := two_mul_coord_int_and_diff_int hM₂_form hM₂_L2D hxM₂
      rw [hmem_Z24]
      have hodd : ∀ i, Odd (h2x i).choose := fun i ↦ by
        rcases Int.even_or_odd (h2x i).choose with ⟨t, ht⟩ | ho
        · exfalso
          apply hxZ
          rw [hmem_Z24]
          have hxi : (t : ℚ) = x i := by
            have : ((t + t : ℤ) : ℚ) = 2 * x i := by rw [← ht, (h2x i).choose_spec]
            push_cast at this; linarith
          refine ⟨fun j ↦ t + (hdx j i).choose, ?_⟩
          ext j
          have hj := (hdx j i).choose_spec
          push_cast; linarith
        · exact ho
      have hshift2 : ∀ i : Fin 24, ∃ s : ℤ, Odd s ∧ (s : ℚ) = 2 * TauCeti.leechShift i := by
        intro i
        by_cases hi : i = 0
        · subst hi
          refine ⟨-3, ⟨-2, by omega⟩, ?_⟩
          rw [TauCeti.leechShift_zero]; norm_num
        · refine ⟨1, ⟨0, by omega⟩, ?_⟩
          rw [TauCeti.leechShift_of_ne_zero hi]; norm_num
      refine ⟨fun i ↦ ((h2x i).choose - (hshift2 i).choose) / 2, ?_⟩
      ext i
      rcases hodd i with ⟨u, hu⟩
      rcases (hshift2 i).choose_spec with ⟨⟨v, hv⟩, hsv⟩
      have hdiv : ((h2x i).choose - (hshift2 i).choose) / 2 = u - v := by omega
      dsimp only
      rw [hdiv]
      have hx2 := (h2x i).choose_spec
      have hq1 : ((2 * u + 1 : ℤ) : ℚ) = 2 * x i := by rw [← hu, hx2]
      have hq2 : ((2 * v + 1 : ℤ) : ℚ) = 2 * TauCeti.leechShift i := by rw [← hv, hsv]
      simp only [Pi.sub_apply]
      push_cast at hq1 hq2 ⊢
      linarith
  have hM₂_eq_leech : M₂ = TauCeti.leechLattice := by
    have hform_eq : M₂.form = TauCeti.leechLattice.form :=
      hM₂_form.trans TauCeti.leechLattice_form.symm
    have hdisc := discriminant_eq_mul_relIndex_sq M₂ TauCeti.leechLattice hform_eq hM₂_le_leech
    have hM₂_disc : M₂.discriminant = 1 := (isUnimodular_iff_discriminant_eq_one M₂).mp hM₂_unim
    rw [hM₂_disc, TauCeti.discriminant_leechLattice, one_mul] at hdisc
    have hidx : M₂.carrier.toAddSubgroup.relIndex TauCeti.leechLattice.carrier.toAddSubgroup = 1 :=
      by nlinarith
    have hleech_le : TauCeti.leechLattice.carrier ≤ M₂.carrier :=
      (AddSubgroup.relIndex_eq_one).mp hidx
    exact IntegralLattice.ext (le_antisymm hM₂_le_leech hleech_le) hform_eq
  exact ⟨(e₁.trans e₂).trans (Isometry.ofEq hM₂_eq_leech)⟩

end CoordinateModel

/-! ### Main Theorem -/

/-- **Conway's uniqueness theorem for the Leech lattice**: every positive-definite, even,
unimodular integral lattice of rank `24` with no vectors of norm `2` is isometric to
`TauCeti.leechLattice`. -/
theorem nonempty_isometry_leechLattice_of_rootless
    {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V)
    (hPos : L.IsPosDef) (hEven : L.IsEven) (hUnim : L.IsUnimodular)
    (hRank : Module.finrank ℤ L = 24)
    (hRootless : L.vectorsOfNorm 2 = ∅) :
    Nonempty (Isometry L TauCeti.leechLattice) := by
  obtain ⟨v, hv_norm, hv_orth, hv_diff⟩ := exists_conway_frame hPos hEven hUnim hRank hRootless
  let f : Fin 24 → V := fun i ↦ (1 / 4 : ℚ) • (v i : V)
  have hf_form : ∀ i j, L.form (f i) (f j) = if i = j then 1 / 2 else 0 := by
    intro i j
    simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), ← norm_apply, ← integralNorm_cast,
        hv_norm i]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), ← integralForm_cast, hv_orth i j h]
      simp
  have hf_lin : LinearIndependent ℚ f :=
    linearIndependent_of_orthogonal L
      (fun i ↦ by rw [hf_form i i]; norm_num)
      (fun i j hij ↦ by rw [hf_form i j, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)])
  have : FiniteDimensional ℚ V := L.finiteDimensional
  have hfinrankV : Fintype.card (Fin 24) = Module.finrank ℚ V := by
    rw [Fintype.card_fin, ← finrank_carrier, hRank]
  let bQ : Module.Basis (Fin 24) ℚ V := basisOfLinearIndependentOfCardEqFinrank hf_lin hfinrankV
  let e₀ : V ≃ₗ[ℚ] (Fin 24 → ℚ) := bQ.equivFun
  let M : IntegralLattice (Fin 24 → ℚ) := L.transport e₀
  let eLM : Isometry L M := L.transportIsometry e₀
  have he₀_f : ∀ i, e₀ (f i) = Pi.single i (1 : ℚ) := fun i ↦ by
    have hbi : bQ i = f i := by simp [bQ, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [← hbi]
    ext j
    change bQ.equivFun (bQ i) j = (Pi.single i (1 : ℚ) : Fin 24 → ℚ) j
    rw [bQ.equivFun_self i j]
    by_cases h : j = i
    · subst h; simp
    · simp [Ne.symm h]
  have he₀_symm : ∀ i, e₀.symm (Pi.single i (1 : ℚ)) = f i := fun i ↦ by
    rw [← he₀_f i, LinearEquiv.symm_apply_apply]
  have hM_form : M.form = ConstructionA.form 2 := by
    have hb : ∀ i j : Fin 24,
        M.form (Pi.basisFun ℚ (Fin 24) i) (Pi.basisFun ℚ (Fin 24) j) =
          ConstructionA.form 2 (Pi.basisFun ℚ (Fin 24) i) (Pi.basisFun ℚ (Fin 24) j) := by
      intro i j
      simp only [Pi.basisFun_apply]
      rw [transport_form, LinearMap.BilinForm.comp_apply]
      change L.form (e₀.symm (Pi.single i 1)) (e₀.symm (Pi.single j 1)) =
        ConstructionA.form 2 (Pi.single i 1) (Pi.single j 1)
      rw [he₀_symm i, he₀_symm j, hf_form i j, ConstructionA.form_apply, dotProduct_single]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    exact LinearMap.BilinForm.ext_basis (Pi.basisFun ℚ (Fin 24)) hb
  have h4 : ∀ i, Pi.single i (4 : ℚ) ∈ M.carrier := by
    intro i
    rw [transport_carrier, Submodule.mem_map]
    refine ⟨(v i : V), (v i).2, ?_⟩
    have hv_eq : (v i : V) = (4 : ℚ) • f i := by simp [f, smul_smul]
    rw [hv_eq]
    change e₀ ((4 : ℚ) • f i) = Pi.single i (4 : ℚ)
    rw [map_smul, he₀_f i]
    ext j
    by_cases hj : j = i <;> simp [hj]
  have h2 : ∀ i j, Pi.single i (2 : ℚ) - Pi.single j (2 : ℚ) ∈ M.carrier := by
    intro i j
    obtain ⟨u, hu⟩ := hv_diff i j
    rw [transport_carrier, Submodule.mem_map]
    refine ⟨(u : V), u.2, ?_⟩
    have hu_eq : (u : V) = (2 : ℚ) • f i - (2 : ℚ) • f j := by
      have h2u : (2 : ℚ) • (u : V) = (v i : V) - (v j : V) := by
        have := congr_arg (Subtype.val : L → V) hu
        simpa [two_zsmul, two_smul] using this
      have hvi : (v i : V) = (2 : ℚ) • (2 : ℚ) • f i := by
        simp only [f, smul_smul]; norm_num
      have hvj : (v j : V) = (2 : ℚ) • (2 : ℚ) • f j := by
        simp only [f, smul_smul]; norm_num
      have h4sub : (2 : ℚ) • (u : V) = (2 : ℚ) • ((2 : ℚ) • f i - (2 : ℚ) • f j) := by
        rw [h2u, hvi, hvj, smul_sub]
      exact smul_right_injective V (by norm_num : (2 : ℚ) ≠ 0) h4sub
    rw [hu_eq]
    change e₀ ((2 : ℚ) • f i - (2 : ℚ) • f j) = Pi.single i (2 : ℚ) - Pi.single j (2 : ℚ)
    rw [map_sub, map_smul e₀ (2 : ℚ) (f i), map_smul e₀ (2 : ℚ) (f j), he₀_f i, he₀_f j]
    ext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, Pi.single_apply]
  have hM_rootless : M.vectorsOfNorm 2 = ∅ := by
    rw [← eLM.carrierEquiv_image_vectorsOfNorm 2, hRootless, Set.image_empty]
  obtain ⟨eML⟩ := exists_isometry_leechLattice_of_coordinate_model M
    (eLM.isEven_iff.mp hEven) (eLM.isUnimodular_iff.mp hUnim) hM_rootless hM_form
    (L2D_carrier_le_of_generators h4 h2)
  exact ⟨eLM.trans eML⟩

end PaperLib.IntegralLattice
