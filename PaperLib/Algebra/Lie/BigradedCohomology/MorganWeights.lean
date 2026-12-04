/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.BigradedCohomology.Bigrading
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Tactic.FinCases

/-!
# Morgan Weight Conditions, Bounded-Weight Indecomposables, and Heisenberg Witness

This module defines Morgan's cohomology weight sets `morganH1Weights` and `morganH2Weights`,
strictly negative bigradings `HasNegativeBidegrees`, and Morgan's cohomology weight condition
`HasMorganCohomologyWeights`. It proves the (under standard Lean axioms) bounded-weight
indecomposable criteria
(`mem_morganH2Weights_of_ceWedge_ceDiff_eq_zero` and `mem_morganH2Weights_of_ceDiff_eq_ceWedge`)
and exhibits a concrete nontrivial real bigraded witness on the complex `3`-dimensional Heisenberg
Lie algebra `TauCeti.heisenberg ℂ`.

## Main declarations

* `LieAlgebra.TrivialCohomology.morganH1Weights`, `LieAlgebra.TrivialCohomology.morganH2Weights`,
  `LieAlgebra.TrivialCohomology.le_two_of_mem_morganH2Weights`: allowed `H¹` and `H²` bidegrees
  under Morgan's weight condition.
* `LieAlgebra.TrivialCohomology.HasNegativeBidegrees`,
  `LieAlgebra.TrivialCohomology.HasMorganCohomologyWeights`,
  `LieAlgebra.TrivialCohomology.bidegree_bounds_of_ne_zero`,
  `LieAlgebra.TrivialCohomology.cochainBidegree_eq_bot_of_not_bounds`,
  `LieAlgebra.TrivialCohomology.ceDiff_one_eq_zero_iff_of_not_mem_morganH1Weights`:
  weight-positivity bounds and degree-`1` differential injectivity outside `morganH1Weights`.
* `LieAlgebra.TrivialCohomology.mem_morganH2Weights_of_ceWedge_ceDiff_eq_zero`,
  `LieAlgebra.TrivialCohomology.mem_morganH2Weights_of_ceDiff_eq_ceWedge`: proved in Lean with
  standard axioms, finite-dimensionality criteria bounding the bidegrees of indecomposable
  generators.
* `LieAlgebra.TrivialCohomology.heisenbergBigrading`,
  `LieAlgebra.TrivialCohomology.heisenbergConj`,
  `LieAlgebra.TrivialCohomology.isRealBigradedLieAlgebra_heisenberg`,
  `LieAlgebra.TrivialCohomology.hasNegativeBidegrees_heisenberg`,
  `LieAlgebra.TrivialCohomology.hasMorganCohomologyWeights_heisenberg`: concrete nontrivial
  witness on `TauCeti.heisenberg ℂ`.
-/

public section

open AlternatingMap Fin

namespace LieAlgebra.TrivialCohomology

/-! ### Morgan weight condition and bounded-weight indecomposable criterion -/

section MorganWeights

/-- The allowed `H¹` bidegrees in Morgan's weight condition: `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
def morganH1Weights : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (1, 1)}

/-- Membership characterization for `morganH1Weights`. -/
@[simp]
theorem mem_morganH1Weights_iff {pq : ℤ × ℤ} :
    pq ∈ morganH1Weights ↔ pq = (1, 0) ∨ pq = (0, 1) ∨ pq = (1, 1) := by
  simp [morganH1Weights]

/-- The allowed `H²` bidegrees in Morgan's weight condition:
`(2, 0)`, `(1, 1)`, `(0, 2)`, `(2, 1)`, `(1, 2)`, `(2, 2)`. -/
def morganH2Weights : Finset (ℤ × ℤ) :=
  {(2, 0), (1, 1), (0, 2), (2, 1), (1, 2), (2, 2)}

/-- Membership characterization for `morganH2Weights`. -/
@[simp]
theorem mem_morganH2Weights_iff {pq : ℤ × ℤ} :
    pq ∈ morganH2Weights ↔
      pq = (2, 0) ∨ pq = (1, 1) ∨ pq = (0, 2) ∨ pq = (2, 1) ∨ pq = (1, 2) ∨ pq = (2, 2) := by
  simp [morganH2Weights]

/-- Every element `(a, b) ∈ morganH2Weights` satisfies `a ≤ 2` and `b ≤ 2`. -/
theorem le_two_of_mem_morganH2Weights {ab : ℤ × ℤ} (h : ab ∈ morganH2Weights) :
    ab.1 ≤ 2 ∧ ab.2 ≤ 2 := by
  rw [mem_morganH2Weights_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- A bigrading `𝔤` on `L` has strictly negative bidegrees if `𝔤^{p,q} = 0` unless
`p ≤ 0`, `q ≤ 0`, and `p + q ≤ -1`. -/
def HasNegativeBidegrees (𝔤 : ℤ × ℤ → Submodule K L) : Prop :=
  ∀ pq : ℤ × ℤ, ¬(pq.1 ≤ 0 ∧ pq.2 ≤ 0 ∧ pq.1 + pq.2 ≤ -1) → 𝔤 pq = ⊥

/-- Characterization of `HasNegativeBidegrees`. -/
theorem hasNegativeBidegrees_iff {𝔤 : ℤ × ℤ → Submodule K L} :
    HasNegativeBidegrees 𝔤 ↔
      ∀ pq : ℤ × ℤ, ¬(pq.1 ≤ 0 ∧ pq.2 ≤ 0 ∧ pq.1 + pq.2 ≤ -1) → 𝔤 pq = ⊥ :=
  Iff.rfl

/-- Morgan's cohomology weight condition `(W)`: `H¹_{p,q}(L) = 0` outside `morganH1Weights` and
`H²_{p,q}(L) = 0` outside `morganH2Weights`. -/
def HasMorganCohomologyWeights (𝔤 : ℤ × ℤ → Submodule K L) : Prop :=
  (∀ pq ∉ morganH1Weights, cohomologySubspace 𝔤 1 pq = ⊥) ∧
    (∀ pq ∉ morganH2Weights, cohomologySubspace 𝔤 2 pq = ⊥)

/-- Characterization of `HasMorganCohomologyWeights`. -/
theorem hasMorganCohomologyWeights_iff {𝔤 : ℤ × ℤ → Submodule K L} :
    HasMorganCohomologyWeights 𝔤 ↔
      (∀ pq ∉ morganH1Weights, cohomologySubspace 𝔤 1 pq = ⊥) ∧
        (∀ pq ∉ morganH2Weights, cohomologySubspace 𝔤 2 pq = ⊥) :=
  Iff.rfl

/-- Under `HasNegativeBidegrees`, every nonzero `n`-cochain (`n ≥ 1`) of bidegree `(p, q)` satisfies
`0 ≤ p`, `0 ≤ q`, and `n ≤ p + q`. -/
theorem bidegree_bounds_of_ne_zero [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (hneg : HasNegativeBidegrees 𝔤)
    {n : ℕ} {pq : ℤ × ℤ} {φ : Cochain K L n}
    (hφ : φ ∈ cochainBidegree 𝔤 n pq) (hne : φ ≠ 0) :
    0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ (n : ℤ) ≤ pq.1 + pq.2 := by
  classical
  have hex : ∃ d : Fin n → ℤ × ℤ,
      (∀ i, d i ∈ bigradingSupport h𝔤) ∧ ∑ i, d i = -pq := by
    by_contra hall
    push Not at hall
    apply hne
    ext v
    have hdecomp : ∀ i, v i = ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) := fun i ↦
      (sum_bigradingProj_eq_self h𝔤 (fun c hc ↦ (mem_bigradingSupport_iff h𝔤).mpr hc) (v i)).symm
    change φ.toMultilinearMap v = 0
    conv_lhs => rw [show v = fun i ↦ ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) from
      funext hdecomp]
    rw [φ.toMultilinearMap.map_sum_finset (fun i c ↦ bigradingProj h𝔤 c (v i))
      (fun _ ↦ bigradingSupport h𝔤)]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_mem : ∀ i, d i ∈ bigradingSupport h𝔤 := Fintype.mem_piFinset.mp hd
    exact (mem_cochainBidegree_iff.mp hφ) d _ (fun i ↦ bigradingProj_mem h𝔤 (d i) (v i))
      (hall d hd_mem)
  obtain ⟨d, hd_mem, hsum⟩ := hex
  have hd_neg : ∀ i, (d i).1 ≤ 0 ∧ (d i).2 ≤ 0 ∧ (d i).1 + (d i).2 ≤ -1 := by
    intro i
    have hnb : 𝔤 (d i) ≠ ⊥ := (mem_bigradingSupport_iff h𝔤).mp (hd_mem i)
    by_contra hnot
    exact hnb (hneg (d i) hnot)
  have h1 : ∑ i : Fin n, (d i).1 ≤ 0 := Finset.sum_nonpos fun i _ ↦ (hd_neg i).1
  have h2 : ∑ i : Fin n, (d i).2 ≤ 0 := Finset.sum_nonpos fun i _ ↦ (hd_neg i).2.1
  have h3 : ∑ i : Fin n, ((d i).1 + (d i).2) ≤ ∑ _i : Fin n, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ ↦ (hd_neg i).2.2
  have hfst : ∑ i : Fin n, (d i).1 = -pq.1 := by
    have := congrArg Prod.fst hsum
    simpa [Prod.fst_sum] using this
  have hsnd : ∑ i : Fin n, (d i).2 = -pq.2 := by
    have := congrArg Prod.snd hsum
    simpa [Prod.snd_sum] using this
  rw [Finset.sum_add_distrib, hfst, hsnd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h3
  omega

/-- Under `HasNegativeBidegrees`, `cochainBidegree 𝔤 n pq = ⊥` unless `0 ≤ p`, `0 ≤ q`, and
`n ≤ p + q`. -/
theorem cochainBidegree_eq_bot_of_not_bounds [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : DirectSum.IsInternal 𝔤)
    (hneg : HasNegativeBidegrees 𝔤) {n : ℕ} {pq : ℤ × ℤ}
    (h : ¬(0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ (n : ℤ) ≤ pq.1 + pq.2)) :
    cochainBidegree 𝔤 n pq = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  by_contra hne
  exact h (bidegree_bounds_of_ne_zero h𝔤 hneg hφ hne)

/-- Under `HasMorganCohomologyWeights`, the degree-`1` differential `ceDiff K L 1` is injective on
`cochainBidegree 𝔤 1 pq` for every `pq ∉ morganH1Weights`. -/
theorem ceDiff_one_eq_zero_iff_of_not_mem_morganH1Weights {𝔤 : ℤ × ℤ → Submodule K L}
    (hmorgan : HasMorganCohomologyWeights 𝔤) {pq : ℤ × ℤ} (hpq : pq ∉ morganH1Weights)
    {z : Cochain K L 1} (hz : z ∈ cochainBidegree 𝔤 1 pq) :
    ceDiff K L 1 z = 0 ↔ z = 0 := by
  constructor
  · intro hdz
    have hbot : cocycleBidegree 𝔤 1 pq = ⊥ :=
      (cohomologySubspace_one_eq_bot_iff 𝔤 pq).mp (hmorgan.1 pq hpq)
    have hmem : z ∈ cocycleBidegree 𝔤 1 pq := mem_cocycleBidegree_iff.mpr ⟨hz, hdz⟩
    rw [hbot] at hmem
    exact (Submodule.mem_bot K).mp hmem
  · rintro rfl
    exact _root_.map_zero _

/-- **General bounded-weight indecomposable criterion (kernel-wedge form)**:
on a finite-dimensional bigraded Lie algebra with strictly negative bidegrees and `H²` supported in
`morganH2Weights`, if `x` is a nonzero `1`-cocycle of bidegree `(p, q)` and `z₁` is a `1`-cochain
of bidegree `(s, t)` satisfying `d₁ z₁ ≠ 0`, `x ∧ d₁ z₁ = 0`, `1 ≤ p → 1 ≤ s`, and
`1 ≤ q → 1 ≤ t`, then `(p + s, q + t) ∈ morganH2Weights`. -/
theorem mem_morganH2Weights_of_ceWedge_ceDiff_eq_zero [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : IsBigradedLieAlgebra K 𝔤)
    (hneg : HasNegativeBidegrees 𝔤)
    (hH2 : ∀ pq ∉ morganH2Weights, cohomologySubspace 𝔤 2 pq = ⊥)
    {p q s t : ℤ} {x z₁ : Cochain K L 1}
    (hx_mem : x ∈ cocycleBidegree 𝔤 1 (p, q)) (hx_ne : x ≠ 0)
    (hz₁_mem : z₁ ∈ cochainBidegree 𝔤 1 (s, t))
    (hdz₁_ne : ceDiff K L 1 z₁ ≠ 0)
    (hwedge : ceWedge₁₂ x (ceDiff K L 1 z₁) = 0)
    (hps : 1 ≤ p → 1 ≤ s) (hqt : 1 ≤ q → 1 ≤ t) :
    (p + s, q + t) ∈ morganH2Weights := by
  obtain ⟨hx_bd, hx_closed⟩ := mem_cocycleBidegree_iff.mp hx_mem
  have hx_bounds := bidegree_bounds_of_ne_zero h𝔤.isInternal hneg hx_bd hx_ne
  have hp0 : 0 ≤ p := hx_bounds.1
  have hq0 : 0 ≤ q := hx_bounds.2.1
  have hpq1 : 1 ≤ p + q := hx_bounds.2.2
  by_contra hnot
  have hnot_step : ∀ m : ℕ, 1 ≤ m →
      ((m : ℤ) * p + s, (m : ℤ) * q + t) ∉ morganH2Weights := by
    intro m hm hmem
    have hle := le_two_of_mem_morganH2Weights hmem
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact hnot (by simpa using hmem)
    · have hm_ge : (2 : ℤ) ≤ m := by omega
      by_cases hp1 : 1 ≤ p
      · have hs1 : 1 ≤ s := hps hp1
        nlinarith [hle.1]
      · have hq1 : 1 ≤ q := by omega
        have ht1 : 1 ≤ t := hqt hq1
        nlinarith [hle.2]
  have hchain : ∀ m : ℕ,
      ∃ z ∈ cochainBidegree 𝔤 1 ((m : ℤ) * p + s, (m : ℤ) * q + t),
        ceDiff K L 1 z ≠ 0 ∧ ceWedge₁₂ x (ceDiff K L 1 z) = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨z₁, ?_, hdz₁_ne, hwedge⟩
      simpa using hz₁_mem
    | succ m ih =>
      obtain ⟨z, hz_mem, hdz_ne, hxz⟩ := ih
      set ω : Cochain K L 2 := ceWedge₁₁ x z
      have hω_mem : ω ∈ cochainBidegree 𝔤 2 (((m + 1 : ℕ) : ℤ) * p + s,
          ((m + 1 : ℕ) : ℤ) * q + t) := by
        have heq : (p, q) + ((m : ℤ) * p + s, (m : ℤ) * q + t) =
            (((m + 1 : ℕ) : ℤ) * p + s, ((m + 1 : ℕ) : ℤ) * q + t) := by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one] <;> ring
        rw [← heq]
        exact ceWedge₁₁_mem_cochainBidegree hx_bd hz_mem
      have hω_closed : ceDiff K L 2 ω = 0 := by
        rw [ceDiff_two_ceWedge₁₁, hx_closed, _root_.map_zero, LinearMap.zero_apply, hxz, sub_self]
      have hω_ne : ω ≠ 0 := by
        intro h0
        obtain ⟨c, rfl⟩ := (ceWedge₁₁_eq_zero_iff hx_ne).mp h0
        exact hdz_ne (by rw [map_smul, hx_closed, smul_zero])
      have hbot := hH2 _ (hnot_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m)))
      obtain ⟨z', hz'_mem, hdz'⟩ :=
        (cohomologySubspace_succ_eq_bot_iff h𝔤 1 _).mp hbot ω
          (mem_cocycleBidegree_iff.mpr ⟨hω_mem, hω_closed⟩)
      refine ⟨z', hz'_mem, ?_, ?_⟩
      · rw [hdz']
        exact hω_ne
      · rw [hdz']
        exact ceWedge₁₂_ceWedge₁₁_self x z
  have hfin := finite_support_cochainBidegree h𝔤.isInternal 1
  have hinj : Function.Injective (fun m : ℕ ↦ ((m : ℤ) * p + s, (m : ℤ) * q + t)) := by
    intro m₁ m₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hsum : ((m₁ : ℤ) - (m₂ : ℤ)) * (p + q) = 0 := by linarith
    have hdiff : (m₁ : ℤ) - (m₂ : ℤ) = 0 := (mul_eq_zero.mp hsum).resolve_right (by omega)
    omega
  have hrange : Set.range (fun m : ℕ ↦ ((m : ℤ) * p + s, (m : ℤ) * q + t)) ⊆
      {pq : ℤ × ℤ | cochainBidegree 𝔤 1 pq ≠ ⊥} := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨z, hz_mem, hdz_ne, _⟩ := hchain m
    intro hbot
    have hz0 : z = 0 := (Submodule.mem_bot K).mp (hbot ▸ hz_mem)
    exact hdz_ne (by rw [hz0, _root_.map_zero])
  exact Set.infinite_range_of_injective hinj (hfin.subset hrange)

/-- **Bounded-weight indecomposable criterion (`d₁ z₁ = x ∧ y` form)**:
on a finite-dimensional bigraded Lie algebra with strictly negative bidegrees and `H²` supported in
`morganH2Weights`, if `x` is a nonzero `1`-cocycle of bidegree `(p, q)`, `z₁` is a `1`-cochain of
bidegree `(s, t)`, and `d₁ z₁ = x ∧ y ≠ 0` for some `1`-cochain `y`, then
`(p + s, q + t) ∈ morganH2Weights`. -/
theorem mem_morganH2Weights_of_ceDiff_eq_ceWedge [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : IsBigradedLieAlgebra K 𝔤)
    (hneg : HasNegativeBidegrees 𝔤)
    (hH2 : ∀ pq ∉ morganH2Weights, cohomologySubspace 𝔤 2 pq = ⊥)
    {p q s t : ℤ} {x z₁ y : Cochain K L 1}
    (hx_mem : x ∈ cocycleBidegree 𝔤 1 (p, q)) (hx_ne : x ≠ 0)
    (hz₁_mem : z₁ ∈ cochainBidegree 𝔤 1 (s, t))
    (hdz₁ : ceDiff K L 1 z₁ = ceWedge₁₁ x y)
    (hdz₁_ne : ceDiff K L 1 z₁ ≠ 0) :
    (p + s, q + t) ∈ morganH2Weights := by
  have hx_bd : x ∈ cochainBidegree 𝔤 1 (p, q) := (mem_cocycleBidegree_iff.mp hx_mem).1
  have hproj_eq : ceDiff K L 1 z₁ =
      ceWedge₁₁ x (cochainProj h𝔤.isInternal 1 ((s, t) - (p, q)) y) := by
    have h1 := cochainProj_of_mem h𝔤.isInternal (ceDiff_mem_cochainBidegree h𝔤 hz₁_mem)
    rw [← h1, hdz₁]
    exact cochainProj_ceWedge₁₁_of_mem_left h𝔤.isInternal hx_bd
  have hy_ne : cochainProj h𝔤.isInternal 1 ((s, t) - (p, q)) y ≠ 0 := by
    intro h0
    apply hdz₁_ne
    rw [hproj_eq, h0, _root_.map_zero]
  have hy_bounds := bidegree_bounds_of_ne_zero h𝔤.isInternal hneg
    (cochainProj_mem h𝔤.isInternal 1 ((s, t) - (p, q)) y) hy_ne
  have hps : p ≤ s := by simpa using hy_bounds.1
  have hqt : q ≤ t := by simpa using hy_bounds.2.1
  have hwedge : ceWedge₁₂ x (ceDiff K L 1 z₁) = 0 := by
    rw [hdz₁]
    exact ceWedge₁₂_ceWedge₁₁_self x y
  exact mem_morganH2Weights_of_ceWedge_ceDiff_eq_zero h𝔤 hneg hH2 hx_mem hx_ne hz₁_mem
    hdz₁_ne hwedge (fun hp ↦ by omega) (fun hq ↦ by omega)

/-- **Sharp bounded-weight indecomposable criterion under full Morgan weights `(W)`**:
on a finite-dimensional bigraded Lie algebra with strictly negative bidegrees and full Morgan
cohomology weights `HasMorganCohomologyWeights 𝔤`, if `x` is a nonzero `1`-cocycle of bidegree
`(p, q)`, `z₁` is a nonzero `1`-cochain of bidegree `(s, t)`, and `d₁ z₁ = x ∧ y` for some
`1`-cochain `y`, then `(p + s, q + t) ∈ morganH2Weights`.

Note that `z₁ ≠ 0` is strictly weaker than `d₁ z₁ ≠ 0` (when `d₁ z₁ = 0`, `z₁` is a nonzero
`1`-cocycle, so `H¹` weight bounds place both `(p, q)` and `(s, t)` in `morganH1Weights`). -/
theorem mem_morganH2Weights_of_ceDiff_eq_ceWedge_of_ne_zero [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : IsBigradedLieAlgebra K 𝔤)
    (hneg : HasNegativeBidegrees 𝔤)
    (hmorgan : HasMorganCohomologyWeights 𝔤)
    {p q s t : ℤ} {x z₁ y : Cochain K L 1}
    (hx_mem : x ∈ cocycleBidegree 𝔤 1 (p, q)) (hx_ne : x ≠ 0)
    (hz₁_mem : z₁ ∈ cochainBidegree 𝔤 1 (s, t)) (hz₁_ne : z₁ ≠ 0)
    (hdz₁ : ceDiff K L 1 z₁ = ceWedge₁₁ x y) :
    (p + s, q + t) ∈ morganH2Weights := by
  by_cases hdz₁_ne : ceDiff K L 1 z₁ = 0
  · have hpq : (p, q) ∈ morganH1Weights := by
      by_contra hnot
      have hbot := (cohomologySubspace_one_eq_bot_iff 𝔤 (p, q)).mp (hmorgan.1 (p, q) hnot)
      exact hx_ne ((Submodule.mem_bot K).mp (hbot ▸ hx_mem))
    have hst : (s, t) ∈ morganH1Weights := by
      by_contra hnot
      have hbot := (cohomologySubspace_one_eq_bot_iff 𝔤 (s, t)).mp (hmorgan.1 (s, t) hnot)
      have hz₁_coc : z₁ ∈ cocycleBidegree 𝔤 1 (s, t) :=
        mem_cocycleBidegree_iff.mpr ⟨hz₁_mem, hdz₁_ne⟩
      exact hz₁_ne ((Submodule.mem_bot K).mp (hbot ▸ hz₁_coc))
    rw [mem_morganH1Weights_iff] at hpq hst
    rcases hpq with h1 | h1 | h1 <;> rcases hst with h2 | h2 | h2 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2 <;> simp
  · exact mem_morganH2Weights_of_ceDiff_eq_ceWedge h𝔤 hneg hmorgan.2
      hx_mem hx_ne hz₁_mem hdz₁ hdz₁_ne

end MorganWeights

/-! ### Concrete nontrivial witness: the complex 3-dimensional Heisenberg Lie algebra -/

section HeisenbergWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical real bigrading on the complex `3`-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg ℂ`: `X = E₀₁` has bidegree `(-1, 0)`, `Y = E₁₂` has bidegree `(0, -1)`, and
`Z = E₀₂ = [X, Y]` has bidegree `(-1, -1)`. -/
def heisenbergBigrading (pq : ℤ × ℤ) : Submodule ℂ (TauCeti.heisenberg ℂ) :=
  if pq = (-1, 0) then ℂ ∙ TauCeti.heisenbergX ℂ
  else if pq = (0, -1) then ℂ ∙ TauCeti.heisenbergY ℂ
  else if pq = (-1, -1) then ℂ ∙ TauCeti.heisenbergZ ℂ
  else ⊥

/-- The `(-1, 0)`-summand of `heisenbergBigrading` is `ℂ ∙ X`. -/
@[simp]
theorem heisenbergBigrading_neg_one_zero :
    heisenbergBigrading (-1, 0) = ℂ ∙ TauCeti.heisenbergX ℂ := by
  simp [heisenbergBigrading]

/-- The `(0, -1)`-summand of `heisenbergBigrading` is `ℂ ∙ Y`. -/
@[simp]
theorem heisenbergBigrading_zero_neg_one :
    heisenbergBigrading (0, -1) = ℂ ∙ TauCeti.heisenbergY ℂ := by
  simp [heisenbergBigrading]

/-- The `(-1, -1)`-summand of `heisenbergBigrading` is `ℂ ∙ Z`. -/
@[simp]
theorem heisenbergBigrading_neg_one_neg_one :
    heisenbergBigrading (-1, -1) = ℂ ∙ TauCeti.heisenbergZ ℂ := by
  simp [heisenbergBigrading]

/-- `heisenbergBigrading pq` vanishes outside `{(-1, 0), (0, -1), (-1, -1)}`. -/
theorem heisenbergBigrading_eq_bot {pq : ℤ × ℤ} (h1 : pq ≠ (-1, 0)) (h2 : pq ≠ (0, -1))
    (h3 : pq ≠ (-1, -1)) : heisenbergBigrading pq = ⊥ := by
  simp [heisenbergBigrading, h1, h2, h3]

/-- The real conjugation on `TauCeti.heisenberg ℂ` swapping `X ↔ Y` and negating `Z`:
`ω(a X + b Y + c Z) = conj(b) X + conj(a) Y - conj(c) Z`. -/
def heisenbergConjFun (A : TauCeti.heisenberg ℂ) : TauCeti.heisenberg ℂ :=
  starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 1 2) • TauCeti.heisenbergX ℂ +
    starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 1) • TauCeti.heisenbergY ℂ -
    starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 2) • TauCeti.heisenbergZ ℂ

private theorem heisenbergConjFun_involutive (A : TauCeti.heisenberg ℂ) :
    heisenbergConjFun (heisenbergConjFun A) = A := by
  have h01 : ((heisenbergConjFun A : Matrix (Fin 3) (Fin 3) ℂ)) 0 1 =
      starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 1 2) := by
    simp [heisenbergConjFun]
  have h12 : ((heisenbergConjFun A : Matrix (Fin 3) (Fin 3) ℂ)) 1 2 =
      starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 1) := by
    simp [heisenbergConjFun]
  have h02 : ((heisenbergConjFun A : Matrix (Fin 3) (Fin 3) ℂ)) 0 2 =
      -starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 2) := by
    simp [heisenbergConjFun]
  change starRingEnd ℂ ((heisenbergConjFun A : Matrix (Fin 3) (Fin 3) ℂ) 1 2) •
        TauCeti.heisenbergX ℂ +
      starRingEnd ℂ ((heisenbergConjFun A : Matrix (Fin 3) (Fin 3) ℂ) 0 1) •
        TauCeti.heisenbergY ℂ -
      starRingEnd ℂ ((heisenbergConjFun A : Matrix (Fin 3) (Fin 3) ℂ) 0 2) •
        TauCeti.heisenbergZ ℂ = A
  rw [h01, h12, h02, map_neg]
  conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
  simp [neg_smul, sub_neg_eq_add]

/-- The conjugate-linear involution on `TauCeti.heisenberg ℂ` compatible with
`heisenbergBigrading`. -/
def heisenbergConj : TauCeti.Hodge.Conjugation (TauCeti.heisenberg ℂ) where
  toEquiv :=
    { toFun := heisenbergConjFun
      invFun := heisenbergConjFun
      map_add' := fun A B ↦ by
        simp [heisenbergConjFun, add_smul]
        abel
      map_smul' := fun c A ↦ by
        simp only [heisenbergConjFun, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, map_mul,
          mul_smul, smul_sub, smul_add]
      left_inv := heisenbergConjFun_involutive
      right_inv := heisenbergConjFun_involutive }
  involutive := heisenbergConjFun_involutive

/-- `heisenbergConj` sends `X ↦ Y`. -/
@[simp]
theorem heisenbergConj_X :
    heisenbergConj.toEquiv (TauCeti.heisenbergX ℂ) = TauCeti.heisenbergY ℂ := by
  simp [heisenbergConj, heisenbergConjFun]

/-- `heisenbergConj` sends `Y ↦ X`. -/
@[simp]
theorem heisenbergConj_Y :
    heisenbergConj.toEquiv (TauCeti.heisenbergY ℂ) = TauCeti.heisenbergX ℂ := by
  simp [heisenbergConj, heisenbergConjFun]

/-- `heisenbergConj` sends `Z ↦ -Z`. -/
@[simp]
theorem heisenbergConj_Z :
    heisenbergConj.toEquiv (TauCeti.heisenbergZ ℂ) = -TauCeti.heisenbergZ ℂ := by
  simp [heisenbergConj, heisenbergConjFun]

/-- Coordinatewise projection onto the `pq`-summand of `heisenbergBigrading`. -/
private def heisenbergProj (pq : ℤ × ℤ) : TauCeti.heisenberg ℂ →ₗ[ℂ] TauCeti.heisenberg ℂ :=
  if pq = (-1, 0) then
    { toFun := fun A ↦ (A : Matrix (Fin 3) (Fin 3) ℂ) 0 1 • TauCeti.heisenbergX ℂ
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  else if pq = (0, -1) then
    { toFun := fun A ↦ (A : Matrix (Fin 3) (Fin 3) ℂ) 1 2 • TauCeti.heisenbergY ℂ
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  else if pq = (-1, -1) then
    { toFun := fun A ↦ (A : Matrix (Fin 3) (Fin 3) ℂ) 0 2 • TauCeti.heisenbergZ ℂ
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  else 0

private theorem isInternal_heisenbergBigrading : DirectSum.IsInternal heisenbergBigrading := by
  refine isInternal_of_proj heisenbergProj {(-1, 0), (0, -1), (-1, -1)} ?_ ?_ ?_ ?_
  · intro pq A
    by_cases h1 : pq = (-1, 0)
    · subst h1; simp [heisenbergProj, heisenbergBigrading, Submodule.mem_span_singleton]
    · by_cases h2 : pq = (0, -1)
      · subst h2; simp [heisenbergProj, heisenbergBigrading, Submodule.mem_span_singleton]
      · by_cases h3 : pq = (-1, -1)
        · subst h3; simp [heisenbergProj, heisenbergBigrading, Submodule.mem_span_singleton]
        · simp [heisenbergProj, heisenbergBigrading, h1, h2, h3]
  · intro pq A hA
    by_cases h1 : pq = (-1, 0)
    · subst h1
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [heisenbergBigrading] using hA)
      simp [heisenbergProj]
    · by_cases h2 : pq = (0, -1)
      · subst h2
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [heisenbergBigrading] using hA)
        simp [heisenbergProj]
      · by_cases h3 : pq = (-1, -1)
        · subst h3
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
            (by simpa [heisenbergBigrading] using hA)
          simp [heisenbergProj]
        · simp only [heisenbergBigrading, h1, h2, h3, ↓reduceIte, Submodule.mem_bot] at hA
          simp [heisenbergProj, h1, h2, h3, hA]
  · intro pq rs hne A hA
    by_cases h1 : pq = (-1, 0)
    · subst h1
      by_cases r1 : rs = (0, -1)
      · subst r1
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [heisenbergBigrading] using hA)
        simp [heisenbergProj]
      · by_cases r2 : rs = (-1, -1)
        · subst r2
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
            (by simpa [heisenbergBigrading] using hA)
          simp [heisenbergProj]
        · simp only [heisenbergBigrading, hne, r1, r2, ↓reduceIte, Submodule.mem_bot] at hA
          rw [hA, _root_.map_zero]
    · by_cases h2 : pq = (0, -1)
      · subst h2
        by_cases r1 : rs = (-1, 0)
        · subst r1
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
            (by simpa [heisenbergBigrading] using hA)
          simp [heisenbergProj]
        · by_cases r2 : rs = (-1, -1)
          · subst r2
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
              (by simpa [heisenbergBigrading] using hA)
            simp [heisenbergProj]
          · simp only [heisenbergBigrading, r1, hne, r2, ↓reduceIte, Submodule.mem_bot] at hA
            rw [hA, _root_.map_zero]
      · by_cases h3 : pq = (-1, -1)
        · subst h3
          by_cases r1 : rs = (-1, 0)
          · subst r1
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
              (by simpa [heisenbergBigrading] using hA)
            simp [heisenbergProj]
          · by_cases r2 : rs = (0, -1)
            · subst r2
              obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
                (by simpa [heisenbergBigrading] using hA)
              simp [heisenbergProj]
            · simp only [heisenbergBigrading, r1, r2, hne, ↓reduceIte, Submodule.mem_bot] at hA
              rw [hA, _root_.map_zero]
        · simp [heisenbergProj, h1, h2, h3]
  · intro A
    have h12 : ((-1, 0) : ℤ × ℤ) ∉ ({(0, -1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h23 : ((0, -1) : ℤ × ℤ) ≠ (-1, -1) := by decide
    rw [Finset.sum_insert h12, Finset.sum_pair h23]
    conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    simp [heisenbergProj, add_assoc]

/-- `heisenbergBigrading` makes `TauCeti.heisenberg ℂ` a real bigraded complex Lie algebra. -/
theorem isRealBigradedLieAlgebra_heisenberg :
    IsRealBigradedLieAlgebra heisenbergConj heisenbergBigrading := by
  refine ⟨⟨isInternal_heisenbergBigrading, ?_⟩, ?_, ?_⟩
  · intro pq rs x y hx hy
    by_cases h1 : pq = (-1, 0)
    · subst h1
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [heisenbergBigrading] using hx)
      by_cases h2 : rs = (0, -1)
      · subst h2
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [heisenbergBigrading] using hy)
        have hadd : ((-1, 0) : ℤ × ℤ) + (0, -1) = (-1, -1) := by ext <;> norm_num
        rw [hadd, smul_lie, lie_smul, TauCeti.lie_heisenbergX_heisenbergY, smul_smul]
        simp [heisenbergBigrading, Submodule.mem_span_singleton]
      · by_cases h2' : rs = (-1, 0)
        · subst h2'
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
            (by simpa [heisenbergBigrading] using hy)
          rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact zero_mem _
        · by_cases h2'' : rs = (-1, -1)
          · subst h2''
            obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
              (by simpa [heisenbergBigrading] using hy)
            rw [smul_lie, lie_smul, TauCeti.lie_heisenbergZ, smul_zero, smul_zero]; exact zero_mem _
          · simp only [heisenbergBigrading, h2', h2, h2'', ↓reduceIte, Submodule.mem_bot] at hy
            rw [hy, lie_zero]; exact zero_mem _
    · by_cases h1' : pq = (0, -1)
      · subst h1'
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [heisenbergBigrading] using hx)
        by_cases h2 : rs = (-1, 0)
        · subst h2
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
            (by simpa [heisenbergBigrading] using hy)
          have hadd : ((0, -1) : ℤ × ℤ) + (-1, 0) = (-1, -1) := by ext <;> norm_num
          rw [hadd, smul_lie, lie_smul, TauCeti.lie_heisenbergY_heisenbergX, smul_neg, smul_neg,
            smul_smul, ← neg_smul]
          simp [heisenbergBigrading, Submodule.mem_span_singleton]
        · by_cases h2' : rs = (0, -1)
          · subst h2'
            obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
              (by simpa [heisenbergBigrading] using hy)
            rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact zero_mem _
          · by_cases h2'' : rs = (-1, -1)
            · subst h2''
              obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
                (by simpa [heisenbergBigrading] using hy)
              rw [smul_lie, lie_smul, TauCeti.lie_heisenbergZ, smul_zero, smul_zero]
              exact zero_mem _
            · simp only [heisenbergBigrading, h2, h2', h2'', ↓reduceIte, Submodule.mem_bot] at hy
              rw [hy, lie_zero]; exact zero_mem _
      · by_cases h1'' : pq = (-1, -1)
        · subst h1''
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
            (by simpa [heisenbergBigrading] using hx)
          rw [smul_lie, TauCeti.heisenbergZ_lie, smul_zero]; exact zero_mem _
        · simp only [heisenbergBigrading, h1, h1', h1'', ↓reduceIte, Submodule.mem_bot] at hx
          rw [hx, zero_lie]; exact zero_mem _
  · intro A B
    rw [TauCeti.lie_eq_smul_heisenbergZ A B, TauCeti.lie_eq_smul_heisenbergZ]
    have hA01 : ((heisenbergConj.toEquiv A : Matrix (Fin 3) (Fin 3) ℂ)) 0 1 =
        starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 1 2) := by
      simp [heisenbergConj, heisenbergConjFun]
    have hA12 : ((heisenbergConj.toEquiv A : Matrix (Fin 3) (Fin 3) ℂ)) 1 2 =
        starRingEnd ℂ ((A : Matrix (Fin 3) (Fin 3) ℂ) 0 1) := by
      simp [heisenbergConj, heisenbergConjFun]
    have hB01 : ((heisenbergConj.toEquiv B : Matrix (Fin 3) (Fin 3) ℂ)) 0 1 =
        starRingEnd ℂ ((B : Matrix (Fin 3) (Fin 3) ℂ) 1 2) := by
      simp [heisenbergConj, heisenbergConjFun]
    have hB12 : ((heisenbergConj.toEquiv B : Matrix (Fin 3) (Fin 3) ℂ)) 1 2 =
        starRingEnd ℂ ((B : Matrix (Fin 3) (Fin 3) ℂ) 0 1) := by
      simp [heisenbergConj, heisenbergConjFun]
    rw [map_smulₛₗ, heisenbergConj_Z, smul_neg, ← neg_smul, hA01, hA12, hB01, hB12]
    congr 1
    simp only [map_sub, map_mul]
    ring
  · intro pq
    ext A
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    by_cases h1 : pq = (-1, 0)
    · subst h1
      simp only [heisenbergBigrading, Prod.swap_prod_mk, Prod.mk.injEq, neg_eq_zero, one_ne_zero,
        and_false, ↓reduceIte, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨starRingEnd ℂ a, by rw [map_smulₛₗ, heisenbergConj_X]⟩
      · rintro ⟨a, rfl⟩
        exact ⟨starRingEnd ℂ a • TauCeti.heisenbergX ℂ, ⟨starRingEnd ℂ a, rfl⟩, by
          rw [map_smulₛₗ, heisenbergConj_X]; simp⟩
    · by_cases h2 : pq = (0, -1)
      · subst h2
        simp only [heisenbergBigrading, Prod.swap_prod_mk, Prod.mk.injEq, neg_eq_zero, one_ne_zero,
          and_false, ↓reduceIte, Submodule.mem_span_singleton]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨starRingEnd ℂ a, by rw [map_smulₛₗ, heisenbergConj_Y]⟩
        · rintro ⟨a, rfl⟩
          exact ⟨starRingEnd ℂ a • TauCeti.heisenbergY ℂ, ⟨starRingEnd ℂ a, rfl⟩, by
            rw [map_smulₛₗ, heisenbergConj_Y]; simp⟩
      · by_cases h3 : pq = (-1, -1)
        · subst h3
          simp only [heisenbergBigrading, Prod.swap_prod_mk, Prod.mk.injEq, neg_eq_zero,
            one_ne_zero, and_false, and_true, ↓reduceIte, Submodule.mem_span_singleton]
          constructor
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
            exact ⟨-(starRingEnd ℂ a), by rw [map_smulₛₗ, heisenbergConj_Z, smul_neg, neg_smul]⟩
          · rintro ⟨a, rfl⟩
            exact ⟨-(starRingEnd ℂ a) • TauCeti.heisenbergZ ℂ, ⟨-(starRingEnd ℂ a), rfl⟩, by
              rw [map_smulₛₗ, heisenbergConj_Z, map_neg, smul_neg, neg_smul, neg_neg]; simp⟩
        · have hs1 : pq.swap ≠ (-1, 0) := fun h ↦ h2 (by rw [← Prod.swap_swap pq, h]; rfl)
          have hs2 : pq.swap ≠ (0, -1) := fun h ↦ h1 (by rw [← Prod.swap_swap pq, h]; rfl)
          have hs3 : pq.swap ≠ (-1, -1) := fun h ↦ h3 (by rw [← Prod.swap_swap pq, h]; rfl)
          simp only [heisenbergBigrading, h1, h2, h3, hs1, hs2, hs3, ↓reduceIte, Submodule.mem_bot]
          exact ⟨fun ⟨_, hx, hA⟩ ↦ by rw [hx, _root_.map_zero] at hA; exact hA.symm,
            fun hA ↦ ⟨0, rfl, by rw [_root_.map_zero, hA]⟩⟩

/-- `heisenbergBigrading` has strictly negative bidegrees. -/
theorem hasNegativeBidegrees_heisenberg :
    HasNegativeBidegrees heisenbergBigrading := by
  intro pq hnot
  have h1 : pq ≠ (-1, 0) := by rintro rfl; exact hnot (by omega)
  have h2 : pq ≠ (0, -1) := by rintro rfl; exact hnot (by omega)
  have h3 : pq ≠ (-1, -1) := by rintro rfl; exact hnot (by omega)
  simp [heisenbergBigrading, h1, h2, h3]

/-- `heisenbergBigrading` satisfies Morgan's cohomology weight condition `(W)`. -/
theorem hasMorganCohomologyWeights_heisenberg :
    HasMorganCohomologyWeights heisenbergBigrading := by
  have hreal := isRealBigradedLieAlgebra_heisenberg
  have hX : TauCeti.heisenbergX ℂ ∈ heisenbergBigrading (-1, 0) := by
    simp [heisenbergBigrading]
  have hY : TauCeti.heisenbergY ℂ ∈ heisenbergBigrading (0, -1) := by
    simp [heisenbergBigrading]
  have hZ : TauCeti.heisenbergZ ℂ ∈ heisenbergBigrading (-1, -1) := by
    simp [heisenbergBigrading]
  refine ⟨?_, ?_⟩
  · intro pq hpq
    rw [cohomologySubspace_one_eq_bot_iff, Submodule.eq_bot_iff]
    intro φ hφ
    have hφ_bd := mem_cochainBidegree_iff.mp (mem_cocycleBidegree_iff.mp hφ).1
    have h10 : pq ≠ (1, 0) := fun h ↦ hpq (h ▸ by simp [morganH1Weights])
    have h01 : pq ≠ (0, 1) := fun h ↦ hpq (h ▸ by simp [morganH1Weights])
    have h11 : pq ≠ (1, 1) := fun h ↦ hpq (h ▸ by simp [morganH1Weights])
    have hφX : φ ![TauCeti.heisenbergX ℂ] = 0 :=
      hφ_bd ![(-1, 0)] ![TauCeti.heisenbergX ℂ] (fun i ↦ by fin_cases i; exact hX) (by
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
        intro heq
        exact h10 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
          simp at this <;> omega))
    have hφY : φ ![TauCeti.heisenbergY ℂ] = 0 :=
      hφ_bd ![(0, -1)] ![TauCeti.heisenbergY ℂ] (fun i ↦ by fin_cases i; exact hY) (by
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
        intro heq
        exact h01 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
          simp at this <;> omega))
    have hφZ : φ ![TauCeti.heisenbergZ ℂ] = 0 :=
      hφ_bd ![(-1, -1)] ![TauCeti.heisenbergZ ℂ] (fun i ↦ by fin_cases i; exact hZ) (by
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
        intro heq
        exact h11 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
          simp at this <;> omega))
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ (v 0)]
    simp [cochain_one_add, cochain_one_smul, hφX, hφY, hφZ]
  · intro pq hpq
    rw [cohomologySubspace_succ_eq_bot_iff hreal.toIsBigradedLieAlgebra 1 pq]
    intro ω hω
    have hω_bd := mem_cochainBidegree_iff.mp (mem_cocycleBidegree_iff.mp hω).1
    refine ⟨0, zero_mem _, ?_⟩
    rw [_root_.map_zero]
    symm
    have h11 : pq ≠ (1, 1) := fun h ↦ hpq (h ▸ by simp [morganH2Weights])
    have h21 : pq ≠ (2, 1) := fun h ↦ hpq (h ▸ by simp [morganH2Weights])
    have h12 : pq ≠ (1, 2) := fun h ↦ hpq (h ▸ by simp [morganH2Weights])
    have hXY : ω ![TauCeti.heisenbergX ℂ, TauCeti.heisenbergY ℂ] = 0 :=
      hω_bd ![(-1, 0), (0, -1)] ![TauCeti.heisenbergX ℂ, TauCeti.heisenbergY ℂ]
        (fun i ↦ by fin_cases i <;> [exact hX; exact hY]) (by
          simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          intro heq
          exact h11 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
            simp at this <;> omega))
    have hXZ : ω ![TauCeti.heisenbergX ℂ, TauCeti.heisenbergZ ℂ] = 0 :=
      hω_bd ![(-1, 0), (-1, -1)] ![TauCeti.heisenbergX ℂ, TauCeti.heisenbergZ ℂ]
        (fun i ↦ by fin_cases i <;> [exact hX; exact hZ]) (by
          simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          intro heq
          exact h21 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
            simp at this <;> omega))
    have hYZ : ω ![TauCeti.heisenbergY ℂ, TauCeti.heisenbergZ ℂ] = 0 :=
      hω_bd ![(0, -1), (-1, -1)] ![TauCeti.heisenbergY ℂ, TauCeti.heisenbergZ ℂ]
        (fun i ↦ by fin_cases i <;> [exact hY; exact hZ]) (by
          simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          intro heq
          exact h12 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
            simp at this <;> omega))
    have hYX : ω ![TauCeti.heisenbergY ℂ, TauCeti.heisenbergX ℂ] = 0 := by
      rw [cochain_two_skew, hXY, neg_zero]
    have hZX : ω ![TauCeti.heisenbergZ ℂ, TauCeti.heisenbergX ℂ] = 0 := by
      rw [cochain_two_skew, hXZ, neg_zero]
    have hZY : ω ![TauCeti.heisenbergZ ℂ, TauCeti.heisenbergY ℂ] = 0 := by
      rw [cochain_two_skew, hYZ, neg_zero]
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ (v 0),
      TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ (v 1)]
    have hexpand : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℂ,
        ω ![a₁ • TauCeti.heisenbergX ℂ + b₁ • TauCeti.heisenbergY ℂ + c₁ • TauCeti.heisenbergZ ℂ,
            a₂ • TauCeti.heisenbergX ℂ + b₂ • TauCeti.heisenbergY ℂ + c₂ • TauCeti.heisenbergZ ℂ] =
          0 := fun a₁ b₁ c₁ a₂ b₂ c₂ ↦ by
      simp only [cochain_two_add_left (ω := ω), cochain_two_add_right (ω := ω),
        cochain_two_smul_left (ω := ω), cochain_two_smul_right (ω := ω),
        cochain_two_diag (ω := ω), hXY, hXZ, hYZ, hYX, hZX, hZY, mul_zero, add_zero]
    exact hexpand _ _ _ _ _ _

end HeisenbergWitness

end LieAlgebra.TrivialCohomology
