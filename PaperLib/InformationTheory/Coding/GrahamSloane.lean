/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.InformationTheory.Coding.JohnsonElias

/-!
# The Graham–Sloane Constant-Weight Coding Lower Bound and Johnson-Graph Independence

This module establishes the Graham–Sloane modular-sum coloring lower bound for binary
constant-weight codes of minimum Hamming distance `4` and connects it to independent sets of
Johnson graphs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.binaryConstWeightCodeOfSumMod`: the binary constant-weight code of length `n`
  and weight `k` consisting of codewords whose support-index sum modulo `n` equals `r : ZMod n`.
* `InformationTheory.binarySupportEquiv`: the canonical equivalence between weight-`k` binary words
  on `V` and `k`-element subsets of `V`.

## Main results

* `InformationTheory.four_le_hammingDist_of_mem_binaryConstWeightCodeOfSumMod`,
  `InformationTheory.sum_card_binaryConstWeightCodeOfSumMod`,
  `InformationTheory.exists_le_mul_card_binaryConstWeightCodeOfSumMod`: distance-`4` separation of
  modular-sum fibers and pigeonhole selection over `ZMod n`.
* `InformationTheory.exists_binaryConstWeightCode_dist_four`,
  `InformationTheory.choose_le_mul_maxHammingConstWeightCodeCard`,
  `InformationTheory.grahamSloane_lower_bound`,
  `InformationTheory.grahamSloane_lower_bound_div`: Graham–Sloane existence theorem over arbitrary
  nonempty finite coordinate types `V` and division-free and real lower bounds on
  `TauCeti.maxHammingConstWeightCodeCard 2 n 4 k`.
* `InformationTheory.hammingDist_eq_two_mul_sub_card_inter`,
  `InformationTheory.hammingDist_eq_two_iff_johnsonGraph_adj`,
  `InformationTheory.four_le_hammingDist_iff_not_johnsonGraph_adj`,
  `InformationTheory.maxHammingConstWeightCodeCard_two_eq_indepNum_johnsonGraph`,
  `InformationTheory.choose_le_mul_indepNum_johnsonGraph`,
  `InformationTheory.card_johnsonGraph_indepSets_ge_two_pow`: bridge between binary
  constant-weight-`k` distance-`4` codes and independent sets in `SimpleGraph.johnsonGraph V k`,
  the identity `A_2(n, 4, k) = α(J(n, k))`, and the exponential lower bound on independent sets.
* `InformationTheory.maxHammingConstWeightCodeCard_two_four_one`,
  `InformationTheory.maxHammingConstWeightCodeCard_two_four_four_one`: exact boundary evaluations
  `A_2(n, 4, 1) = 1` for `1 ≤ n`.

## References

* R. L. Graham and N. J. A. Sloane (1980), *Lower bounds for constant weight codes*, IEEE
  Transactions on Information Theory, 26(1):37–43, doi:10.1109/TIT.1980.1056141.
* F. J. MacWilliams and N. J. A. Sloane (1977), *The Theory of Error-Correcting Codes*,
  North-Holland Mathematical Library, vol. 16, North-Holland, doi:10.1016/S0924-6509(08)X7030-8,
  ISBN 0-444-85193-3.
* J. H. Conway and N. J. A. Sloane (1999), *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Springer-Verlag, doi:10.1007/978-1-4757-6568-7, ISBN 978-0-387-98585-5.

## Tags

coding theory, constant-weight codes, Graham-Sloane bound, Johnson graph, independent sets
-/

public section

namespace InformationTheory

open Finset TauCeti

/-! ### 1. Modular-sum constant-weight binary codes -/

section ModularSumCode

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

private lemma hammingDist_binary_eq_two_mul_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V → ZMod 2} (hnorm : hammingNorm x = hammingNorm y) :
    hammingDist x y =
        2 * ((Finset.univ.filter fun i ↦ x i ≠ 0) \
          (Finset.univ.filter fun i ↦ y i ≠ 0)).card ∧
      ((Finset.univ.filter fun i ↦ x i ≠ 0) \
        (Finset.univ.filter fun i ↦ y i ≠ 0)).card =
      ((Finset.univ.filter fun i ↦ y i ≠ 0) \
        (Finset.univ.filter fun i ↦ x i ≠ 0)).card := by
  let sx := Finset.univ.filter fun i ↦ x i ≠ 0
  let sy := Finset.univ.filter fun i ↦ y i ≠ 0
  have hsx : sx.card = (sx ∩ sy).card + (sx \ sy).card :=
    (Finset.card_inter_add_card_sdiff sx sy).symm
  have hsy : sy.card = (sx ∩ sy).card + (sy \ sx).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_inter_add_card_sdiff sy sx).symm
  have hsx_norm : sx.card = hammingNorm x := rfl
  have hsy_norm : sy.card = hammingNorm y := rfl
  have hsdiff : (sx \ sy).card = (sy \ sx).card := by omega
  have hfilt : Finset.univ.filter (fun i ↦ x i ≠ y i) = (sx \ sy) ∪ (sy \ sx) := by
    ext i
    rcases zmod_two_eq_zero_or_one (x i) with hxi | hxi <;>
      rcases zmod_two_eq_zero_or_one (y i) with hyi | hyi <;>
      simp [sx, sy, hxi, hyi]
  have hdisj : Disjoint (sx \ sy) (sy \ sx) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdist : hammingDist x y = 2 * (sx \ sy).card := by
    rw [hammingDist, hfilt, Finset.card_union_of_disjoint hdisj, ← hsdiff, two_mul]
  exact ⟨hdist, hsdiff⟩

/-- The binary constant-weight code of length `n` and weight `k` consisting of all words whose
support-index sum modulo `n` equals `r : ZMod n`. -/
def binaryConstWeightCodeOfSumMod (n k : ℕ) (r : ZMod n) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun c ↦
    hammingNorm c = k ∧ ∑ j : Fin n, (if c j = 1 then (j.1 : ZMod n) else 0) = r

/-- Definitional expansion of `InformationTheory.binaryConstWeightCodeOfSumMod`. -/
theorem binaryConstWeightCodeOfSumMod_def (n k : ℕ) (r : ZMod n) :
    binaryConstWeightCodeOfSumMod n k r =
      Finset.univ.filter fun c ↦
        hammingNorm c = k ∧ ∑ j : Fin n, (if c j = 1 then (j.1 : ZMod n) else 0) = r := by
  rfl

/-- Membership characterization for `InformationTheory.binaryConstWeightCodeOfSumMod`. -/
@[simp, grind =]
theorem mem_binaryConstWeightCodeOfSumMod {n k : ℕ} {r : ZMod n} {c : Fin n → ZMod 2} :
    c ∈ binaryConstWeightCodeOfSumMod n k r ↔
      hammingNorm c = k ∧ ∑ j : Fin n, (if c j = 1 then (j.1 : ZMod n) else 0) = r := by
  simp [binaryConstWeightCodeOfSumMod_def]

private lemma sum_zmod_eq_sum_inter_add_singleton {n : ℕ} {s t : Finset (Fin n)} {a : Fin n}
    (ha : s \ t = {a}) :
    ∑ j ∈ s, (j.1 : ZMod n) = (∑ j ∈ s ∩ t, (j.1 : ZMod n)) + (a.1 : ZMod n) := by
  have hunion : (s ∩ t) ∪ (s \ t) = s := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (s ∩ t) (s \ t) := Finset.disjoint_left.mpr fun j h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  calc
    ∑ j ∈ s, (j.1 : ZMod n)
        = ∑ j ∈ (s ∩ t) ∪ (s \ t), (j.1 : ZMod n) := by rw [hunion]
    _ = (∑ j ∈ s ∩ t, (j.1 : ZMod n)) + ∑ j ∈ s \ t, (j.1 : ZMod n) :=
      Finset.sum_union hdisj
    _ = (∑ j ∈ s ∩ t, (j.1 : ZMod n)) + (a.1 : ZMod n) := by simp [ha]

/-- Any two distinct codewords in `binaryConstWeightCodeOfSumMod n k r` have Hamming distance at
least `4`. -/
theorem four_le_hammingDist_of_mem_binaryConstWeightCodeOfSumMod {n k : ℕ} {r : ZMod n}
    {x y : Fin n → ZMod 2} (hx : x ∈ binaryConstWeightCodeOfSumMod n k r)
    (hy : y ∈ binaryConstWeightCodeOfSumMod n k r) (hne : x ≠ y) :
    4 ≤ hammingDist x y := by
  obtain ⟨hxw, hxs⟩ := mem_binaryConstWeightCodeOfSumMod.mp hx
  obtain ⟨hyw, hys⟩ := mem_binaryConstWeightCodeOfSumMod.mp hy
  obtain ⟨hdist, hsdiff⟩ := hammingDist_binary_eq_two_mul_card_sdiff (hxw.trans hyw.symm)
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
  by_contra hlt
  have hsx_one :
      ((Finset.univ.filter fun i ↦ x i ≠ 0) \
        (Finset.univ.filter fun i ↦ y i ≠ 0)).card = 1 := by omega
  have hsy_one :
      ((Finset.univ.filter fun i ↦ y i ≠ 0) \
        (Finset.univ.filter fun i ↦ x i ≠ 0)).card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsx_one
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsy_one
  let sx := Finset.univ.filter fun i ↦ x i ≠ 0
  let sy := Finset.univ.filter fun i ↦ y i ≠ 0
  have ha_mem : a ∈ sx \ sy := ha ▸ Finset.mem_singleton_self a
  have hb_mem : b ∈ sy \ sx := hb ▸ Finset.mem_singleton_self b
  have hab_ne : a ≠ b := fun heq ↦
    (Finset.mem_sdiff.mp ha_mem).2 (heq ▸ (Finset.mem_sdiff.mp hb_mem).1)
  have hsum_eq (z : Fin n → ZMod 2) :
      ∑ j : Fin n, (if z j = 1 then (j.1 : ZMod n) else 0) =
        ∑ j ∈ Finset.univ.filter (fun i ↦ z i ≠ 0), (j.1 : ZMod n) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [zmod_two_ne_zero_iff (z j)]
  have hsum_sx :
      ∑ j ∈ sx, (j.1 : ZMod n) = (∑ j ∈ sx ∩ sy, (j.1 : ZMod n)) + (a.1 : ZMod n) :=
    sum_zmod_eq_sum_inter_add_singleton ha
  have hsum_sy :
      ∑ j ∈ sy, (j.1 : ZMod n) = (∑ j ∈ sx ∩ sy, (j.1 : ZMod n)) + (b.1 : ZMod n) := by
    rw [Finset.inter_comm]
    exact sum_zmod_eq_sum_inter_add_singleton hb
  have hmod_eq : (a.1 : ZMod n) = (b.1 : ZMod n) := by
    apply add_left_cancel (a := ∑ j ∈ sx ∩ sy, (j.1 : ZMod n))
    rw [← hsum_sx, ← hsum_sy, ← hsum_eq x, ← hsum_eq y, hxs, hys]
  have hval_eq : a.1 = b.1 := by
    have hval := congrArg ZMod.val hmod_eq
    rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hval
  exact hab_ne (Fin.ext hval_eq)

/-- Summing the modular-sum fiber cardinalities over `ZMod n` recovers `n.choose k`. -/
theorem sum_card_binaryConstWeightCodeOfSumMod (n : ℕ) [NeZero n] (k : ℕ) :
    ∑ r : ZMod n, (binaryConstWeightCodeOfSumMod n k r).card = n.choose k := by
  let S : Finset (Fin n → ZMod 2) := hammingSphere (0 : Fin n → ZMod 2) k
  let φ : (Fin n → ZMod 2) → ZMod n :=
    fun c ↦ ∑ j : Fin n, (if c j = 1 then (j.1 : ZMod n) else 0)
  have hfiber (r : ZMod n) :
      binaryConstWeightCodeOfSumMod n k r = S.filter (fun c ↦ φ c = r) := by
    ext c
    simp [S, φ, mem_hammingSphere, hammingDist_zero_left]
  have hsum :
      S.card = ∑ r : ZMod n, (S.filter (fun c ↦ φ c = r)).card :=
    Finset.card_eq_sum_card_fiberwise fun c _ ↦ Finset.mem_univ (φ c)
  have hS : S.card = n.choose k := by
    rw [card_hammingSphere, hammingSphereVolume_def, ZMod.card, Fintype.card_fin]
    simp
  rw [← hS, hsum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hfiber r]

/-- Pigeonhole selection of a residue `r : ZMod n` with `n.choose k ≤ n * |C_r|`. -/
theorem exists_le_mul_card_binaryConstWeightCodeOfSumMod (n : ℕ) [NeZero n] (k : ℕ) :
    ∃ r : ZMod n, n.choose k ≤ n * (binaryConstWeightCodeOfSumMod n k r).card := by
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun r ↦ (binaryConstWeightCodeOfSumMod n k r).card) Finset.univ_nonempty
  refine ⟨r₀, ?_⟩
  calc
    n.choose k = ∑ r : ZMod n, (binaryConstWeightCodeOfSumMod n k r).card :=
      (sum_card_binaryConstWeightCodeOfSumMod n k).symm
    _ ≤ ∑ _r : ZMod n, (binaryConstWeightCodeOfSumMod n k r₀).card :=
      Finset.sum_le_sum fun r _ ↦ hr₀ r (Finset.mem_univ r)
    _ = n * (binaryConstWeightCodeOfSumMod n k r₀).card := by
      simp [Finset.card_univ, ZMod.card]

end ModularSumCode

/-! ### 2. Main Graham–Sloane lower bounds -/

section MainBounds

/-- **Graham–Sloane existence theorem**: for every nonempty finite coordinate type `V` and
weight `k`, there exists a binary constant-weight-`k` code `C` of minimum distance at least `4`
satisfying `(Fintype.card V).choose k ≤ Fintype.card V * C.card`. -/
theorem exists_binaryConstWeightCode_dist_four {V : Type*} [Fintype V] [Nonempty V] (k : ℕ) :
    ∃ C : Finset (V → ZMod 2),
      (∀ c ∈ C, hammingNorm c = k) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ hammingDist x y) ∧
        (Fintype.card V).choose k ≤ Fintype.card V * C.card := by
  classical
  set n := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  obtain ⟨r, hr⟩ := exists_le_mul_card_binaryConstWeightCodeOfSumMod n k
  let C₀ := binaryConstWeightCodeOfSumMod n k r
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let Φ : (Fin n → ZMod 2) → (V → ZMod 2) := fun c ↦ c ∘ e.symm
  have hΦ_inj : Function.Injective Φ := fun c₁ c₂ h ↦ by
    ext j
    have hj := congrFun h (e j)
    simpa [Φ] using hj
  refine ⟨C₀.image Φ, fun c hc ↦ ?_, fun x hx y hy hne ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
    rw [Equiv.hammingNorm_comp]
    exact (mem_binaryConstWeightCodeOfSumMod.mp hc₀).1
  · rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    rw [Equiv.hammingDist_comp]
    exact four_le_hammingDist_of_mem_binaryConstWeightCodeOfSumMod hx₀ hy₀
      (fun heq ↦ hne (congrArg Φ heq))
  · rwa [Finset.card_image_of_injective C₀ hΦ_inj]

/-- Division-free natural-number **Graham–Sloane Lower Bound**: for `1 ≤ n` and `k : ℕ`,
`n.choose k ≤ n * A_2(n, 4, k)`. -/
theorem choose_le_mul_maxHammingConstWeightCodeCard {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    n.choose k ≤ n * TauCeti.maxHammingConstWeightCodeCard 2 n 4 k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, hw, hd, hcard⟩ := exists_binaryConstWeightCode_dist_four (V := Fin n) k
  rw [Fintype.card_fin] at hcard
  have hle : C.card ≤ maxHammingConstWeightCodeCard 2 n 4 k :=
    card_le_maxHammingConstWeightCodeCard hw hd (Fintype.card_fin n) (ZMod.card 2)
  exact hcard.trans (Nat.mul_le_mul_left n hle)

/-- **Graham–Sloane Lower Bound** (inverse-factor form): for `1 ≤ n` and `k : ℕ`,
`n⁻¹ * n.choose k ≤ A_2(n, 4, k)`. -/
theorem grahamSloane_lower_bound {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ)⁻¹ * (n.choose k : ℝ) ≤ (TauCeti.maxHammingConstWeightCodeCard 2 n 4 k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hreal : (n.choose k : ℝ) ≤ (n : ℝ) * (maxHammingConstWeightCodeCard 2 n 4 k : ℝ) := by
    exact_mod_cast choose_le_mul_maxHammingConstWeightCodeCard hn k
  have hmul := mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hn_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul

/-- **Graham–Sloane Lower Bound** (division form): for `1 ≤ n` and `k : ℕ`,
`n.choose k / n ≤ A_2(n, 4, k)`. -/
theorem grahamSloane_lower_bound_div {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n.choose k : ℝ) / n ≤ (TauCeti.maxHammingConstWeightCodeCard 2 n 4 k : ℝ) := by
  rw [div_eq_inv_mul]
  exact grahamSloane_lower_bound hn k

end MainBounds

/-! ### 3. Johnson-graph bridge and exponential independent-set lower bound -/

section JohnsonGraphBridge

/-- Canonical equivalence between weight-`k` binary words on `V` and `k`-element subsets of `V`,
sending a word to its support and a subset to its binary indicator vector. -/
def binarySupportEquiv {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    {c : V → ZMod 2 // hammingNorm c = k} ≃ {s : Finset V // s.card = k} where
  toFun c := ⟨Finset.univ.filter (fun i ↦ c.1 i ≠ 0), c.2⟩
  invFun s := ⟨fun i ↦ if i ∈ s.1 then 1 else 0, by
    have hfilt : (Finset.univ.filter fun i : V ↦
        (if i ∈ s.1 then (1 : ZMod 2) else 0) ≠ 0) = s.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      split_ifs with hi <;> simp [hi]
    change (Finset.univ.filter fun i : V ↦
      (if i ∈ s.1 then (1 : ZMod 2) else 0) ≠ 0).card = k
    rw [hfilt, s.2]⟩
  left_inv c := Subtype.ext <| funext fun i ↦ by
    rcases zmod_two_eq_zero_or_one (c.1 i) with h | h <;> simp [h]
  right_inv s := Subtype.ext <| by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    split_ifs with hi <;> simp [hi]

/-- Underlying finset of `binarySupportEquiv k c`. -/
@[simp, grind =]
theorem binarySupportEquiv_apply_val {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (c : {c : V → ZMod 2 // hammingNorm c = k}) :
    (binarySupportEquiv k c).1 = Finset.univ.filter (fun i ↦ c.1 i ≠ 0) := by
  rfl

/-- Coordinatewise formula for `(binarySupportEquiv k).symm s`. -/
@[simp, grind =]
theorem binarySupportEquiv_symm_apply_val {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (s : {s : Finset V // s.card = k}) (i : V) :
    ((binarySupportEquiv k).symm s).1 i = if i ∈ s.1 then 1 else 0 := by
  rfl

/-- Membership in the support finset `(binarySupportEquiv k c).1`. -/
theorem mem_binarySupportEquiv_iff {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (c : {c : V → ZMod 2 // hammingNorm c = k}) (i : V) :
    i ∈ (binarySupportEquiv k c).1 ↔ c.1 i ≠ 0 := by
  simp

/-- Hamming distance between two weight-`k` binary words expressed in terms of the intersection
cardinality of their supports. -/
theorem hammingDist_eq_two_mul_sub_card_inter {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {x y : V → ZMod 2} (hx : hammingNorm x = k) (hy : hammingNorm y = k) :
    hammingDist x y =
      2 * (k - ((binarySupportEquiv k ⟨x, hx⟩).1 ∩ (binarySupportEquiv k ⟨y, hy⟩).1).card) := by
  obtain ⟨hdist, _⟩ := hammingDist_binary_eq_two_mul_card_sdiff (hx.trans hy.symm)
  let sx := Finset.univ.filter fun i ↦ x i ≠ 0
  let sy := Finset.univ.filter fun i ↦ y i ≠ 0
  have hsx : sx.card = k := hx
  have hsdiff : (sx \ sy).card = k - (sx ∩ sy).card := by
    have hpart := Finset.card_inter_add_card_sdiff sx sy
    omega
  rw [hdist]
  change 2 * (sx \ sy).card = 2 * (k - (sx ∩ sy).card)
  rw [hsdiff]

/-- Two weight-`k` binary words have Hamming distance `2` if and only if their supports are
adjacent in `SimpleGraph.johnsonGraph V k`. -/
theorem hammingDist_eq_two_iff_johnsonGraph_adj {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {x y : V → ZMod 2} (hx : hammingNorm x = k) (hy : hammingNorm y = k) :
    hammingDist x y = 2 ↔
      (SimpleGraph.johnsonGraph V k).Adj
        (binarySupportEquiv k ⟨x, hx⟩) (binarySupportEquiv k ⟨y, hy⟩) := by
  let s := binarySupportEquiv k ⟨x, hx⟩
  let t := binarySupportEquiv k ⟨y, hy⟩
  have hle : (s.1 ∩ t.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
  rw [hammingDist_eq_two_mul_sub_card_inter hx hy, SimpleGraph.johnsonGraph_adj]
  change 2 * (k - (s.1 ∩ t.1).card) = 2 ↔ (s.1 ∩ t.1).card + 1 = k
  omega

/-- For distinct weight-`k` binary words `x ≠ y`, `4 ≤ hammingDist x y` holds if and only if their
supports are non-adjacent in `SimpleGraph.johnsonGraph V k`. -/
theorem four_le_hammingDist_iff_not_johnsonGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {x y : V → ZMod 2} (hx : hammingNorm x = k) (hy : hammingNorm y = k)
    (hne : x ≠ y) :
    4 ≤ hammingDist x y ↔
      ¬ (SimpleGraph.johnsonGraph V k).Adj
        (binarySupportEquiv k ⟨x, hx⟩) (binarySupportEquiv k ⟨y, hy⟩) := by
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
  obtain ⟨hdist, _⟩ := hammingDist_binary_eq_two_mul_card_sdiff (hx.trans hy.symm)
  rw [← hammingDist_eq_two_iff_johnsonGraph_adj hx hy]
  omega

private lemma exists_isIndepSet_johnsonGraph_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {C : Finset (V → ZMod 2)} (hw : ∀ c ∈ C, hammingNorm c = k)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ hammingDist x y) :
    ∃ I : Finset {s : Finset V // s.card = k},
      (SimpleGraph.johnsonGraph V k).IsIndepSet (I : Set {s : Finset V // s.card = k}) ∧
        I.card = C.card := by
  let f : {c // c ∈ C} ↪ {s : Finset V // s.card = k} :=
    ⟨fun c ↦ binarySupportEquiv k ⟨c.1, hw c.1 c.2⟩, fun a b h ↦ by
      have h' := (binarySupportEquiv k).injective h
      exact Subtype.ext (congrArg (fun x : {c : V → ZMod 2 // hammingNorm c = k} ↦ x.1) h')⟩
  refine ⟨C.attach.map f, fun s hs t ht hst ↦ ?_, by rw [Finset.card_map, Finset.card_attach]⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hs)
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ht)
  have hne_ab : a.1 ≠ b.1 := fun h ↦ hst (congrArg f (Subtype.ext h))
  exact (four_le_hammingDist_iff_not_johnsonGraph_adj
    (hw a.1 a.2) (hw b.1 b.2) hne_ab).mp (hd a.1 a.2 b.1 b.2 hne_ab)

/-- Exact identity `A_2(n, 4, k) = α(J(n, k))` identifying binary constant-weight-`k` codes of
minimum distance `4` with independent sets of the Johnson graph `J(Fin n, k)`. -/
theorem maxHammingConstWeightCodeCard_two_eq_indepNum_johnsonGraph (n k : ℕ) :
    TauCeti.maxHammingConstWeightCodeCard 2 n 4 k =
      (SimpleGraph.johnsonGraph (Fin n) k).indepNum := by
  classical
  let e : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).toEquiv.symm
  have he0 : e 0 = 0 := map_zero (ZMod.finEquiv 2).symm
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hw, hd, hcard⟩ := exists_hammingConstWeightCode_card_eq (q := 2) n 4 k
    let Φ := hammingIsometry (Equiv.refl (Fin n)) (fun _ ↦ e)
    let C' := C.image Φ
    have hw' : ∀ c ∈ C', hammingNorm c = k := by
      rintro c hc
      rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
      rw [hammingNorm_hammingIsometry _ _ (fun _ ↦ he0), hw c₀ hc₀]
    have hd' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → 4 ≤ hammingDist x y := by
      rintro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
      rw [hammingDist_hammingIsometry]
      exact hd x₀ hx₀ y₀ hy₀ (fun h ↦ hxy (congrArg Φ h))
    obtain ⟨I, hind, hI_card⟩ := exists_isIndepSet_johnsonGraph_card_eq hw' hd'
    rw [← hcard, ← card_image_hammingIsometry C (Equiv.refl (Fin n)) (fun _ ↦ e), ← hI_card]
    exact hind.card_le_indepNum
  · obtain ⟨I, hI⟩ := (SimpleGraph.johnsonGraph (Fin n) k).exists_isNIndepSet_indepNum
    let g : {s : Finset (Fin n) // s.card = k} ↪ (Fin n → ZMod 2) :=
      ⟨fun s ↦ ((binarySupportEquiv k).symm s).1, fun a b h ↦
        (binarySupportEquiv k).symm.injective (Subtype.ext h)⟩
    let C := I.map g
    have hw : ∀ c ∈ C, hammingNorm c = k := by
      rintro c hc
      rcases Finset.mem_map.mp hc with ⟨s, _, rfl⟩
      exact ((binarySupportEquiv k).symm s).2
    have hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ hammingDist x y := by
      rintro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨s, hs, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨t, ht, rfl⟩
      have hst : s ≠ t := fun h ↦ hxy (congrArg g h)
      have hnadj := hI.isIndepSet hs ht hst
      rw [← (binarySupportEquiv k).apply_symm_apply s,
        ← (binarySupportEquiv k).apply_symm_apply t] at hnadj
      exact (four_le_hammingDist_iff_not_johnsonGraph_adj
        ((binarySupportEquiv k).symm s).2 ((binarySupportEquiv k).symm t).2 hxy).mpr hnadj
    have hle := card_le_maxHammingConstWeightCodeCard hw hd (Fintype.card_fin n) (ZMod.card 2)
    simpa [C, Finset.card_map, hI.card_eq] using hle

/-- Graham–Sloane lower bound on the independence number of the Johnson graph `J(V, k)`. -/
theorem choose_le_mul_indepNum_johnsonGraph {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (k : ℕ) :
    (Fintype.card V).choose k ≤ Fintype.card V * (SimpleGraph.johnsonGraph V k).indepNum := by
  obtain ⟨C, hw, hd, hcard⟩ := exists_binaryConstWeightCode_dist_four (V := V) k
  obtain ⟨I, hind, hI_card⟩ := exists_isIndepSet_johnsonGraph_card_eq hw hd
  have hI_le : C.card ≤ (SimpleGraph.johnsonGraph V k).indepNum :=
    hI_card ▸ hind.card_le_indepNum
  exact hcard.trans (Nat.mul_le_mul_left _ hI_le)

/-- **Exponential independent-set lower bound for Johnson graphs**: every Johnson graph
`J(V, k)` on a nonempty finite set `V` has at least `2 ^ (binom(|V|, k) / |V|)` independent
sets. -/
theorem card_johnsonGraph_indepSets_ge_two_pow {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (k : ℕ) :
    (2 : ℝ) ^ (((Fintype.card V).choose k : ℝ) / (Fintype.card V : ℝ)) ≤
      ((SimpleGraph.johnsonGraph V k).indepSets.card : ℝ) := by
  obtain ⟨C, hw, hd, hcard⟩ := exists_binaryConstWeightCode_dist_four (V := V) k
  obtain ⟨I, hind, hI_card⟩ := exists_isIndepSet_johnsonGraph_card_eq hw hd
  have hpow_sub : I.powerset ⊆ (SimpleGraph.johnsonGraph V k).indepSets := fun J hJ ↦
    SimpleGraph.mem_indepSets_iff.mpr
      (hind.mono (Finset.coe_subset.mpr (Finset.mem_powerset.mp hJ)))
  have hpow_nat : 2 ^ C.card ≤ (SimpleGraph.johnsonGraph V k).indepSets.card := by
    calc
      2 ^ C.card = I.powerset.card := by rw [Finset.card_powerset, hI_card]
      _ ≤ (SimpleGraph.johnsonGraph V k).indepSets.card := Finset.card_le_card hpow_sub
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hexp_le : ((Fintype.card V).choose k : ℝ) / (Fintype.card V : ℝ) ≤ (C.card : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    exact_mod_cast (by simpa [mul_comm] using hcard :
      (Fintype.card V).choose k ≤ C.card * Fintype.card V)
  calc
    (2 : ℝ) ^ (((Fintype.card V).choose k : ℝ) / (Fintype.card V : ℝ))
        ≤ (2 : ℝ) ^ (C.card : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = ((2 ^ C.card : ℕ) : ℝ) := by norm_cast
    _ ≤ ((SimpleGraph.johnsonGraph V k).indepSets.card : ℝ) := by exact_mod_cast hpow_nat

end JohnsonGraphBridge

/-! ### 4. Boundary evaluations -/

section BoundaryEvaluations

/-- Exact evaluation `A_2(n, 4, 1) = 1` for every `1 ≤ n`: any two distinct weight-`1` words have
Hamming distance at most `2 < 4`, while the Graham–Sloane bound forces `A_2(n, 4, 1) ≥ 1`. -/
theorem maxHammingConstWeightCodeCard_two_four_one {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.maxHammingConstWeightCodeCard 2 n 4 1 = 1 := by
  obtain ⟨C, hw, hd, hcard⟩ := exists_hammingConstWeightCode_card_eq (q := 2) n 4 1
  have hsub : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    by_contra hne
    have h4 := hd x hx y hy hne
    have htri := hammingDist_triangle x 0 y
    rw [hammingDist_zero_right, hammingDist_zero_left, hw x hx, hw y hy] at htri
    omega
  have hgs := choose_le_mul_maxHammingConstWeightCodeCard hn 1
  rw [Nat.choose_one_right] at hgs
  have h1 : 1 ≤ TauCeti.maxHammingConstWeightCodeCard 2 n 4 1 := by
    rcases Nat.eq_zero_or_pos (TauCeti.maxHammingConstWeightCodeCard 2 n 4 1) with h0 | hpos
    · rw [h0, Nat.mul_zero] at hgs
      omega
    · exact hpos
  omega

/-- Exact evaluation `A_2(4, 4, 1) = 1`. -/
theorem maxHammingConstWeightCodeCard_two_four_four_one :
    TauCeti.maxHammingConstWeightCodeCard 2 4 4 1 = 1 :=
  maxHammingConstWeightCodeCard_two_four_one (by norm_num)

end BoundaryEvaluations

end InformationTheory
