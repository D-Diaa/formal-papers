/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.Defs

import Mathlib.Tactic.Positivity

/-!
# Hyperplane-Crossing Bounds, Cofactor Alternation, and Central Projection in $\mathbb{R}^d$

This module develops the hyperplane-crossing machinery (under standard Lean axioms) on
`EuclideanSpace ℝ (Fin d)` used in the discrete Bárány–Matoušek–Pór subdivision theorem:

1. **Bounded hyperplane crossings and coordinate-prefix projections**:
   `PaperLib.EuclideanSpace.HasBoundedHyperplaneCrossings` (`(≤ m)`-crossing point sequences),
   subsequence and affine-map heredity, `PaperLib.EuclideanSpace.coordPrefixProj`, and the
   $(d + 2) \times (d + 2)$ cofactor theorem
   `PaperLib.EuclideanSpace.IsOrderTypeHomogeneous.hasBoundedHyperplaneCrossings` showing that
   every order-type homogeneous sequence in $\mathbb{R}^d$ is `(≤ d)`-crossing.
2. **Dimension-$1$ bounded-alternation extraction**:
   `PaperLib.EuclideanSpace.exists_orderTypeHomogeneous_fin_one`, proving that any
   `(≤ 2)`-crossing general-position sequence of length $n \ge 1$ in $\mathbb{R}^1$ has at most two
   turning points and hence contains an order-type homogeneous subsequence of length
   $\ge \lceil n / 3 \rceil$.
3. **Row-insertion determinant identities and central projection**:
   `PaperLib.EuclideanSpace.det_insertNth_row`, `PaperLib.EuclideanSpace.orientationDet_insertNth`,
   `PaperLib.EuclideanSpace.orientationDet_snoc`,
   `PaperLib.EuclideanSpace.orientationDet_affine_slot_zero`,
   `PaperLib.EuclideanSpace.centralProj_orientationDet`, and
   `PaperLib.EuclideanSpace.centralProj_hasBoundedHyperplaneCrossings`.

## Main declarations

* `PaperLib.EuclideanSpace.HasBoundedHyperplaneCrossings`,
  `PaperLib.EuclideanSpace.HasBoundedHyperplaneCrossings.comp_orderEmb`,
  `PaperLib.EuclideanSpace.hasBoundedHyperplaneCrossings_comp_affineMap`
* `PaperLib.EuclideanSpace.coordPrefixProj`, `PaperLib.EuclideanSpace.continuous_coordPrefixProj`,
  `PaperLib.EuclideanSpace.HasBoundedHyperplaneCrossings.coordPrefixProj`,
  `PaperLib.EuclideanSpace.IsOrderTypeHomogeneous.hasBoundedHyperplaneCrossings`
* `PaperLib.EuclideanSpace.exists_orderTypeHomogeneous_fin_one`
* `PaperLib.EuclideanSpace.det_insertNth_row`, `PaperLib.EuclideanSpace.orientationDet_insertNth`,
  `PaperLib.EuclideanSpace.orientationDet_snoc`,
  `PaperLib.EuclideanSpace.orientationDet_affine_slot_zero`,
  `PaperLib.EuclideanSpace.centralProj_orientationDet`,
  `PaperLib.EuclideanSpace.centralProj_hasBoundedHyperplaneCrossings`
-/

public section

namespace PaperLib.EuclideanSpace

open Finset Matrix

section CrossingAndProjection

/-- A point sequence `q : Fin n → EuclideanSpace ℝ (Fin d)` has hyperplane crossings bounded by `m`
(`(≤ m)`-crossing) if for every affine functional `x ↦ b + ∑ j : Fin d, a j * x j`, no strictly
increasing `(m + 2)`-tuple of indices strictly alternates in sign. -/
@[expose] def HasBoundedHyperplaneCrossings (m : ℕ) {d n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (a : Fin d → ℝ) (b : ℝ) (f : Fin (m + 2) ↪o Fin n),
    ¬ ∀ r : Fin (m + 2), 0 < (-1 : ℝ) ^ r.val * (b + ∑ j : Fin d, a j * q (f r) j)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.HasBoundedHyperplaneCrossings`. -/
lemma hasBoundedHyperplaneCrossings_def (m : ℕ) {d n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasBoundedHyperplaneCrossings m q =
      (∀ (a : Fin d → ℝ) (b : ℝ) (f : Fin (m + 2) ↪o Fin n),
        ¬ ∀ r : Fin (m + 2), 0 < (-1 : ℝ) ^ r.val * (b + ∑ j : Fin d, a j * q (f r) j)) :=
  rfl

/-- Characterization of `PaperLib.EuclideanSpace.HasBoundedHyperplaneCrossings`. -/
@[grind =]
lemma hasBoundedHyperplaneCrossings_iff {m d n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} :
    HasBoundedHyperplaneCrossings m q ↔
      ∀ (a : Fin d → ℝ) (b : ℝ) (f : Fin (m + 2) ↪o Fin n),
        ¬ ∀ r : Fin (m + 2), 0 < (-1 : ℝ) ^ r.val * (b + ∑ j : Fin d, a j * q (f r) j) :=
  Iff.rfl

/-- `HasBoundedHyperplaneCrossings` is preserved under precomposition by an order embedding. -/
theorem HasBoundedHyperplaneCrossings.comp_orderEmb {m d n n' : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : HasBoundedHyperplaneCrossings m q)
    (g : Fin n' ↪o Fin n) :
    HasBoundedHyperplaneCrossings m (q ∘ g) :=
  fun a b f h ↦ hq a b (f.trans g) h

/-- `HasBoundedHyperplaneCrossings` is preserved under any affine map `x ↦ v₀ + L x` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasBoundedHyperplaneCrossings_comp_affineMap {m d n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : HasBoundedHyperplaneCrossings m q)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasBoundedHyperplaneCrossings m (fun i ↦ v₀ + L (q i)) := by
  intro a b f halt
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ j : Fin d, a j * x j
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_left_comm] }
  let ψ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := φ.comp L
  let eBasis (j : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let a' : Fin d → ℝ := fun j ↦ ψ (eBasis j)
  let b' : ℝ := b + φ v₀
  have hψ : ∀ x : EuclideanSpace ℝ (Fin d), ψ x = ∑ j : Fin d, a' j * x j := by
    intro x
    have hx : x = ∑ j : Fin d, x j • eBasis j := by
      ext k
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        eBasis]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne' hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine hq a' b' f fun r ↦ ?_
  have heq : b' + ∑ j : Fin d, a' j * q (f r) j =
      b + ∑ j : Fin d, a j * (v₀ + L (q (f r))) j := by
    rw [← hψ (q (f r))]
    change b + φ v₀ + φ (L (q (f r))) = b + φ (v₀ + L (q (f r)))
    rw [add_assoc, ← map_add]
  rw [heq]
  exact halt r

/-- Orthogonal coordinate projection from `EuclideanSpace ℝ (Fin d)` onto the first `k` coordinates
(`k ≤ d`). -/
@[expose] def coordPrefixProj {d k : ℕ} (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j : Fin k ↦ x (Fin.castLE hk j)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.coordPrefixProj`. -/
lemma coordPrefixProj_def {d k : ℕ} (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPrefixProj hk x = WithLp.toLp 2 fun j : Fin k ↦ x (Fin.castLE hk j) :=
  rfl

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.coordPrefixProj`. -/
@[simp, grind =]
lemma coordPrefixProj_apply {d k : ℕ} (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    coordPrefixProj hk x j = x (Fin.castLE hk j) :=
  rfl

/-- Continuity of `PaperLib.EuclideanSpace.coordPrefixProj`. -/
@[continuity, fun_prop]
theorem continuous_coordPrefixProj {d k : ℕ} (hk : k ≤ d) :
    Continuous (coordPrefixProj hk) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (Fin.castLE hk j)).continuous)

/-- `HasBoundedHyperplaneCrossings m` is preserved under `PaperLib.EuclideanSpace.coordPrefixProj`.
-/
theorem HasBoundedHyperplaneCrossings.coordPrefixProj {m d k n : ℕ} (hk : k ≤ d)
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : HasBoundedHyperplaneCrossings m q) :
    HasBoundedHyperplaneCrossings m (coordPrefixProj hk ∘ q) := by
  intro a b f halt
  let a' : Fin d → ℝ := fun i ↦ if h : i.val < k then a ⟨i.val, h⟩ else 0
  refine hq a' b f fun r ↦ ?_
  have hsum : ∑ i : Fin d, a' i * q (f r) i =
      ∑ j : Fin k, a j * (PaperLib.EuclideanSpace.coordPrefixProj hk (q (f r))) j := by
    let s : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb hk)
    have hsub : ∑ i : Fin d, a' i * q (f r) i = ∑ i ∈ s, a' i * q (f r) i := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_).symm
      have hi : ¬ i.val < k := fun hlt ↦
        his (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [a', hi]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a', j.isLt]
  rw [hsum]
  exact halt r

/-- Every order-type homogeneous sequence in `EuclideanSpace ℝ (Fin d)` is `(≤ d)`-crossing: no
affine hyperplane strictly alternates in sign along `d + 2` points of the sequence. -/
theorem IsOrderTypeHomogeneous.hasBoundedHyperplaneCrossings {d n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsOrderTypeHomogeneous q) :
    HasBoundedHyperplaneCrossings d q := by
  intro a b f halt
  let l (x : EuclideanSpace ℝ (Fin d)) : ℝ := b + ∑ j : Fin d, a j * x j
  let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    Matrix.of fun r c ↦
      Fin.cases (l (q (f r))) (fun c' ↦ Fin.cases 1 (fun j ↦ q (f r) j) c') c
  let w : Fin (d + 2) → ℝ := Fin.cases (-1) (Fin.cases b a)
  have hmul : M.mulVec w = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M, w, l, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, Pi.zero_apply]
    have hcomm : ∑ j : Fin d, q (f r) j * a j = ∑ j : Fin d, a j * q (f r) j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  have hdet0 : M.det = 0 := by
    by_contra hne
    have hw := congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hne hmul) 0
    norm_num [w] at hw
  have hexp := Matrix.det_succ_column_zero M
  rw [hdet0] at hexp
  have hsub (r : Fin (d + 2)) :
      (M.submatrix r.succAbove Fin.succ).det =
        orientationDet (q ∘ ((Fin.succAboveOrderEmb r).trans f)) := by
    rw [orientationDet_def]
    congr 1
  rcases hq with hpos | hneg
  · have hsum_pos : 0 < ∑ r : Fin (d + 2),
        (-1 : ℝ) ^ (r : ℕ) * M r 0 * (M.submatrix r.succAbove Fin.succ).det := by
      refine Finset.sum_pos (fun r _ ↦ ?_) Finset.univ_nonempty
      rw [hsub r]
      exact mul_pos (halt r) (hpos ((Fin.succAboveOrderEmb r).trans f))
    linarith
  · have hsum_neg : (∑ r : Fin (d + 2),
        (-1 : ℝ) ^ (r : ℕ) * M r 0 * (M.submatrix r.succAbove Fin.succ).det) < 0 := by
      refine Finset.sum_neg (fun r _ ↦ ?_) Finset.univ_nonempty
      rw [hsub r]
      exact mul_neg_of_pos_of_neg (halt r) (hneg ((Fin.succAboveOrderEmb r).trans f))
    linarith

end CrossingAndProjection


section FinOneExtraction

private lemma not_alt_five_fin_one {n : ℕ} {q : Fin n → EuclideanSpace ℝ (Fin 1)}
    (hq_gp : EuclideanSpace.InGeneralPosition q) (hq_cross : HasBoundedHyperplaneCrossings 2 q)
    (p : Fin 5 ↪o Fin n) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (h01 : 0 < s * (q (p 1) 0 - q (p 0) 0))
    (h12 : 0 < s * (q (p 1) 0 - q (p 2) 0))
    (h23 : 0 < s * (q (p 3) 0 - q (p 2) 0))
    (h34 : 0 < s * (q (p 3) 0 - q (p 4) 0)) : False := by
  let v (i : Fin 5) : ℝ := s * q (p i) 0
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hq_eq : q (p i) = q (p j) := by
      ext k
      rw [Fin.eq_zero k]
      exact mul_left_cancel₀ hs_ne hij
    exact p.injective ((hq_gp.injective Nat.one_pos) hq_eq)
  have hv21 : v 2 < v 1 := by dsimp [v]; linarith
  have hv23 : v 2 < v 3 := by dsimp [v]; linarith
  by_cases hc1 : max (v 0) (v 2) < min (v 1) (v 3)
  · set u : ℝ := (max (v 0) (v 2) + min (v 1) (v 3)) / 2 with hu_def
    have hu0 : v 0 < u := by have := le_max_left (v 0) (v 2); linarith
    have hu2 : v 2 < u := by have := le_max_right (v 0) (v 2); linarith
    have hu1 : u < v 1 := by have := min_le_left (v 1) (v 3); linarith
    have hu3 : u < v 3 := by have := min_le_right (v 1) (v 3); linarith
    let emb4 : Fin 4 ↪o Fin 5 :=
      OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ h ↦ h)
    refine hq_cross (fun _ ↦ -s) u (emb4.trans p) fun r ↦ ?_
    fin_cases r
    · change 0 < (-1 : ℝ) ^ 0 * (u + ∑ j : Fin 1, (-s) * q (p 0) j)
      rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu0; linarith
    · change 0 < (-1 : ℝ) ^ 1 * (u + ∑ j : Fin 1, (-s) * q (p 1) j)
      rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu1; linarith
    · change 0 < (-1 : ℝ) ^ 2 * (u + ∑ j : Fin 1, (-s) * q (p 2) j)
      rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu2; linarith
    · change 0 < (-1 : ℝ) ^ 3 * (u + ∑ j : Fin 1, (-s) * q (p 3) j)
      rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu3; linarith
  · by_cases hc2 : max (v 2) (v 4) < min (v 1) (v 3)
    · set u : ℝ := (max (v 2) (v 4) + min (v 1) (v 3)) / 2 with hu_def
      have hu2 : v 2 < u := by have := le_max_left (v 2) (v 4); linarith
      have hu4 : v 4 < u := by have := le_max_right (v 2) (v 4); linarith
      have hu1 : u < v 1 := by have := min_le_left (v 1) (v 3); linarith
      have hu3 : u < v 3 := by have := min_le_right (v 1) (v 3); linarith
      let emb4 : Fin 4 ↪o Fin 5 :=
        OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
      refine hq_cross (fun _ ↦ s) (-u) (emb4.trans p) fun r ↦ ?_
      fin_cases r
      · change 0 < (-1 : ℝ) ^ 0 * (-u + ∑ j : Fin 1, s * q (p 1) j)
        rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu1; linarith
      · change 0 < (-1 : ℝ) ^ 1 * (-u + ∑ j : Fin 1, s * q (p 2) j)
        rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu2; linarith
      · change 0 < (-1 : ℝ) ^ 2 * (-u + ∑ j : Fin 1, s * q (p 3) j)
        rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu3; linarith
      · change 0 < (-1 : ℝ) ^ 3 * (-u + ∑ j : Fin 1, s * q (p 4) j)
        rw [Fin.sum_univ_one]; norm_num; dsimp [v] at hu4; linarith
    · have hmin : v 2 < min (v 1) (v 3) := lt_min hv21 hv23
      have h0_ge : min (v 1) (v 3) ≤ v 0 := by
        by_contra hlt
        exact hc1 (max_lt (lt_of_not_ge hlt) hmin)
      have h4_ge : min (v 1) (v 3) ≤ v 4 := by
        by_contra hlt
        exact hc2 (max_lt hmin (lt_of_not_ge hlt))
      have hv3_lt_v0 : v 3 < v 0 := by
        have hle : v 3 ≤ v 0 := by
          rcases min_cases (v 1) (v 3) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        exact lt_of_le_of_ne hle (hv_inj.ne (by decide)).symm
      have hv1_lt_v4 : v 1 < v 4 := by
        have hle : v 1 ≤ v 4 := by
          rcases min_cases (v 1) (v 3) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        exact lt_of_le_of_ne hle (hv_inj.ne (by decide))
      linarith

private noncomputable def sgnStepFinOne {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 1))
    (k : ℕ) : Bool :=
  if hk : k + 1 < n then decide (q ⟨k, by omega⟩ 0 < q ⟨k + 1, hk⟩ 0) else false

private lemma sgnStepFinOne_eq {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 1))
    {k : ℕ} (hk : k + 1 < n) :
    sgnStepFinOne q k = decide (q ⟨k, by omega⟩ 0 < q ⟨k + 1, hk⟩ 0) := by
  simp [sgnStepFinOne, hk]

private lemma interval_isOrderTypeHomogeneous_fin_one {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 1)} (hq_gp : EuclideanSpace.InGeneralPosition q)
    {a b : ℕ} (hab : a ≤ b) (hbn : b < n)
    (hconst : ∀ i j : ℕ, a ≤ i → i < b → a ≤ j → j < b →
      sgnStepFinOne q i = sgnStepFinOne q j) :
    ∃ g : Fin (b - a + 1) ↪o Fin n,
      (∀ r, (g r).val = a + r.val) ∧ IsOrderTypeHomogeneous (q ∘ g) := by
  let g : Fin (b - a + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun r ↦ ⟨a + r.val, by omega⟩)
      (fun r₁ r₂ h ↦ by simp only [Fin.mk_lt_mk]; omega)
  refine ⟨g, fun _ ↦ rfl, ?_⟩
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt_ab
  · exact isOrderTypeHomogeneous_of_le (by omega) _
  · have hq_inj : ∀ (k : ℕ) (hk : k + 1 < n), q ⟨k, by omega⟩ 0 ≠ q ⟨k + 1, hk⟩ 0 := by
      intro k hk heq
      have hpt : q ⟨k, by omega⟩ = q ⟨k + 1, hk⟩ := by
        ext c; rw [Fin.eq_zero c]; exact heq
      have hidx := Fin.mk.inj ((hq_gp.injective Nat.one_pos) hpt)
      omega
    have ha_lt : a + 1 < n := by omega
    by_cases hdir : q ⟨a, by omega⟩ 0 < q ⟨a + 1, ha_lt⟩ 0
    · have hmono : StrictMono (fun r : Fin (b - a + 1) ↦ q (g r) 0) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
        have hk_lt : a + r.val + 1 < n := by omega
        have hd := hconst (a + r.val) a (by omega) (by omega) le_rfl hlt_ab
        rw [sgnStepFinOne_eq q hk_lt, sgnStepFinOne_eq q ha_lt] at hd
        have hlt : q ⟨a + r.val, by omega⟩ 0 < q ⟨a + r.val + 1, hk_lt⟩ 0 := by
          simpa [hdir] using hd
        exact hlt
      refine Or.inl fun f ↦ ?_
      rw [orientationDet_fin_one]
      simp only [Function.comp_apply]
      exact sub_pos.mpr (hmono (f.strictMono (by decide : (0 : Fin 2) < 1)))
    · have hmono_neg : StrictMono (fun r : Fin (b - a + 1) ↦ -q (g r) 0) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
        have hk_lt : a + r.val + 1 < n := by omega
        have hd := hconst (a + r.val) a (by omega) (by omega) le_rfl hlt_ab
        rw [sgnStepFinOne_eq q hk_lt, sgnStepFinOne_eq q ha_lt] at hd
        have hnot : ¬ q ⟨a + r.val, by omega⟩ 0 < q ⟨a + r.val + 1, hk_lt⟩ 0 := by
          simpa [hdir] using hd
        exact neg_lt_neg (lt_of_le_of_ne (not_lt.mp hnot) (hq_inj (a + r.val) hk_lt).symm)
      refine Or.inr fun f ↦ ?_
      rw [orientationDet_fin_one]
      simp only [Function.comp_apply]
      have hlt := hmono_neg (f.strictMono (by decide : (0 : Fin 2) < 1))
      linarith

private lemma step_monotone_between_turns {n : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin 1)} (hq_gp : EuclideanSpace.InGeneralPosition q)
    {a b : ℕ} (hab : a < b) (hbn : b < n)
    (hconst : ∀ k : ℕ, a ≤ k → k < b → sgnStepFinOne q k = sgnStepFinOne q a) :
    0 < (if sgnStepFinOne q a then (1 : ℝ) else -1) * (q ⟨b, hbn⟩ 0 - q ⟨a, by omega⟩ 0) := by
  have hq_inj : ∀ (k : ℕ) (hk : k + 1 < n), q ⟨k, by omega⟩ 0 ≠ q ⟨k + 1, hk⟩ 0 := by
    intro k hk heq
    have hpt : q ⟨k, by omega⟩ = q ⟨k + 1, hk⟩ := by ext c; rw [Fin.eq_zero c]; exact heq
    have hidx := Fin.mk.inj ((hq_gp.injective Nat.one_pos) hpt)
    omega
  let g (r : Fin (b - a + 1)) : Fin n := ⟨a + r.val, by omega⟩
  have h0 : g ⟨0, by omega⟩ = ⟨a, by omega⟩ := Fin.ext (by simp [g])
  have hlast : g ⟨b - a, by omega⟩ = ⟨b, hbn⟩ := Fin.ext (by simp [g]; omega)
  have hidx_lt : (⟨0, by omega⟩ : Fin (b - a + 1)) < ⟨b - a, by omega⟩ := by
    simp only [Fin.mk_lt_mk]; omega
  split_ifs with hdir
  · have hmono : StrictMono (fun r : Fin (b - a + 1) ↦ q (g r) 0) := by
      refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
      have hk_lt : a + r.val + 1 < n := by omega
      have hd := hconst (a + r.val) (by omega) (by omega)
      rw [hdir, sgnStepFinOne_eq q hk_lt] at hd
      exact of_decide_eq_true hd
    have hlt := hmono hidx_lt
    dsimp only at hlt
    rw [h0, hlast] at hlt
    linarith
  · have hmono_neg : StrictMono (fun r : Fin (b - a + 1) ↦ -q (g r) 0) := by
      refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
      have hk_lt : a + r.val + 1 < n := by omega
      have hd := hconst (a + r.val) (by omega) (by omega)
      have hfalse : sgnStepFinOne q (a + r.val) = false := by
        cases hba : sgnStepFinOne q a <;> simp_all
      rw [sgnStepFinOne_eq q hk_lt] at hfalse
      have hnot : ¬ q ⟨a + r.val, by omega⟩ 0 < q ⟨a + r.val + 1, hk_lt⟩ 0 :=
        of_decide_eq_false hfalse
      exact neg_lt_neg (lt_of_le_of_ne (not_lt.mp hnot) (hq_inj (a + r.val) hk_lt).symm)
    have hlt := hmono_neg hidx_lt
    dsimp only at hlt
    rw [h0, hlast] at hlt
    linarith

/-- Every `(≤ 2)`-crossing general-position sequence of length `n ≥ 1` in
`EuclideanSpace ℝ (Fin 1)` has at most two turning points and hence contains an order-type
homogeneous subsequence of length `m ≥ 1` with `n ≤ 3 * m`. -/
theorem exists_orderTypeHomogeneous_fin_one {n : ℕ} (hn : 1 ≤ n)
    {q : Fin n → EuclideanSpace ℝ (Fin 1)} (hq_gp : EuclideanSpace.InGeneralPosition q)
    (hq_cross : HasBoundedHyperplaneCrossings 2 q) :
    ∃ (m : ℕ) (g : Fin m ↪o Fin n), 1 ≤ m ∧ n ≤ 3 * m ∧ IsOrderTypeHomogeneous (q ∘ g) := by
  by_cases hn3 : n ≤ 3
  · let g : Fin 1 ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, by omega⟩) (fun a b h ↦ absurd h (by omega))
    exact ⟨1, g, le_rfl, by omega, isOrderTypeHomogeneous_of_le le_rfl _⟩
  · push Not at hn3
    classical
    let T : Finset ℕ :=
      (Finset.range (n - 2)).filter (fun t ↦ sgnStepFinOne q t ≠ sgnStepFinOne q (t + 1))
    have hno_turn : ∀ (a b : ℕ), a ≤ b → b < n → (∀ t ∈ T, ¬ (a ≤ t ∧ t + 2 ≤ b)) →
        ∀ i j : ℕ, a ≤ i → i < b → a ≤ j → j < b →
          sgnStepFinOne q i = sgnStepFinOne q j := by
      intro a b _hab hbn hT i j hia hib hja hjb
      have hstep_const : ∀ d : ℕ, a + d < b → sgnStepFinOne q (a + d) = sgnStepFinOne q a := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          intro hlt
          have hmem_not : a + d ∉ T := fun hm ↦ hT (a + d) hm ⟨by omega, by omega⟩
          have heq : sgnStepFinOne q (a + d) = sgnStepFinOne q (a + d + 1) := by
            by_contra hne
            exact hmem_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
          exact heq.symm.trans (ih (by omega))
      rw [show i = a + (i - a) by omega, show j = a + (j - a) by omega]
      exact (hstep_const (i - a) (by omega)).trans (hstep_const (j - a) (by omega)).symm
    have hT_card : T.card ≤ 2 := by
      by_contra! hgt2
      have hne0 : T.Nonempty := Finset.card_pos.mp (by omega)
      let t₁ : ℕ := T.min' hne0
      have ht₁_mem : t₁ ∈ T := Finset.min'_mem T hne0
      let T₁ : Finset ℕ := T.erase t₁
      have hne1 : T₁.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ht₁_mem]; omega)
      let t₂ : ℕ := T₁.min' hne1
      have ht₂_mem1 : t₂ ∈ T₁ := Finset.min'_mem T₁ hne1
      have ht₂_mem : t₂ ∈ T := Finset.mem_of_mem_erase ht₂_mem1
      let T₂ : Finset ℕ := T₁.erase t₂
      have hne2 : T₂.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ht₂_mem1,
          Finset.card_erase_of_mem ht₁_mem]; omega)
      let t₃ : ℕ := T₂.min' hne2
      have ht₃_mem2 : t₃ ∈ T₂ := Finset.min'_mem T₂ hne2
      have ht₃_mem1 : t₃ ∈ T₁ := Finset.mem_of_mem_erase ht₃_mem2
      have ht₃_mem : t₃ ∈ T := Finset.mem_of_mem_erase ht₃_mem1
      have ht₁_lt_t₂ : t₁ < t₂ :=
        lt_of_le_of_ne (Finset.min'_le T t₂ ht₂_mem) (Finset.ne_of_mem_erase ht₂_mem1).symm
      have ht₂_lt_t₃ : t₂ < t₃ :=
        lt_of_le_of_ne (Finset.min'_le T₁ t₃ ht₃_mem1) (Finset.ne_of_mem_erase ht₃_mem2).symm
      have ht₃_lt : t₃ < n - 2 := Finset.mem_range.mp (Finset.mem_filter.mp ht₃_mem).1
      have hflip1 : sgnStepFinOne q t₁ ≠ sgnStepFinOne q (t₁ + 1) :=
        (Finset.mem_filter.mp ht₁_mem).2
      have hflip2 : sgnStepFinOne q t₂ ≠ sgnStepFinOne q (t₂ + 1) :=
        (Finset.mem_filter.mp ht₂_mem).2
      have hflip3 : sgnStepFinOne q t₃ ≠ sgnStepFinOne q (t₃ + 1) :=
        (Finset.mem_filter.mp ht₃_mem).2
      have h0_c : ∀ k : ℕ, 0 ≤ k → k < t₁ + 1 → sgnStepFinOne q k = sgnStepFinOne q 0 :=
        fun k hk1 hk2 ↦ hno_turn 0 (t₁ + 1) (by omega) (by omega)
          (fun t ht ⟨_, _htb⟩ ↦ by have := Finset.min'_le T t ht; omega)
          k 0 hk1 hk2 le_rfl (by omega)
      have h1_c : ∀ k : ℕ, t₁ + 1 ≤ k → k < t₂ + 1 →
          sgnStepFinOne q k = sgnStepFinOne q (t₁ + 1) :=
        fun k hk1 hk2 ↦ hno_turn (t₁ + 1) (t₂ + 1) (by omega) (by omega)
          (fun t ht ⟨_hta, _htb⟩ ↦ by
            have ht_ne1 : t ≠ t₁ := by omega
            have := Finset.min'_le T₁ t (Finset.mem_erase.mpr ⟨ht_ne1, ht⟩)
            omega) k (t₁ + 1) hk1 hk2 le_rfl (by omega)
      have h2_c : ∀ k : ℕ, t₂ + 1 ≤ k → k < t₃ + 1 →
          sgnStepFinOne q k = sgnStepFinOne q (t₂ + 1) :=
        fun k hk1 hk2 ↦ hno_turn (t₂ + 1) (t₃ + 1) (by omega) (by omega)
          (fun t ht ⟨_hta, _htb⟩ ↦ by
            have ht_ne1 : t ≠ t₁ := by omega
            have ht_ne2 : t ≠ t₂ := by omega
            have := Finset.min'_le T₂ t
              (Finset.mem_erase.mpr ⟨ht_ne2, Finset.mem_erase.mpr ⟨ht_ne1, ht⟩⟩)
            omega) k (t₂ + 1) hk1 hk2 le_rfl (by omega)
      have hs0 :=
        step_monotone_between_turns hq_gp (a := 0) (b := t₁ + 1) (by omega) (by omega) h0_c
      have hs1 :=
        step_monotone_between_turns hq_gp (a := t₁ + 1) (b := t₂ + 1) (by omega) (by omega) h1_c
      have hs2 :=
        step_monotone_between_turns hq_gp (a := t₂ + 1) (b := t₃ + 1) (by omega) (by omega) h2_c
      have hs3 :=
        step_monotone_between_turns hq_gp (a := t₃ + 1) (b := t₃ + 2) (by omega) (by omega)
          (fun k hk1 hk2 ↦ congr_arg (sgnStepFinOne q) (by omega))
      have hb01 : sgnStepFinOne q (t₁ + 1) = !sgnStepFinOne q 0 := by
        have ht1_0 := h0_c t₁ (by omega) (by omega)
        rw [ht1_0] at hflip1
        cases hs0b : sgnStepFinOne q 0 <;> cases hs1b : sgnStepFinOne q (t₁ + 1) <;> simp_all
      have hb12 : sgnStepFinOne q (t₂ + 1) = sgnStepFinOne q 0 := by
        have ht2_1 := h1_c t₂ (by omega) (by omega)
        rw [ht2_1, hb01] at hflip2
        cases hs0b : sgnStepFinOne q 0 <;> cases hs2b : sgnStepFinOne q (t₂ + 1) <;> simp_all
      have hb23 : sgnStepFinOne q (t₃ + 1) = !sgnStepFinOne q 0 := by
        have ht3_2 := h2_c t₃ (by omega) (by omega)
        rw [ht3_2, hb12] at hflip3
        cases hs0b : sgnStepFinOne q 0 <;> cases hs3b : sgnStepFinOne q (t₃ + 1) <;> simp_all
      let s : ℝ := if sgnStepFinOne q 0 then 1 else -1
      have hs_cases : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
      let p_arr : Fin 5 → Fin n :=
        ![⟨0, by omega⟩, ⟨t₁ + 1, by omega⟩, ⟨t₂ + 1, by omega⟩,
          ⟨t₃ + 1, by omega⟩, ⟨t₃ + 2, by omega⟩]
      have hp_mono : StrictMono p_arr := by
        refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
        fin_cases r <;> dsimp [p_arr] <;> simp only [Fin.mk_lt_mk] <;> omega
      let p : Fin 5 ↪o Fin n := OrderEmbedding.ofStrictMono p_arr hp_mono
      refine not_alt_five_fin_one hq_gp hq_cross p s hs_cases ?_ ?_ ?_ ?_
      · change 0 < s * (q ⟨t₁ + 1, by omega⟩ 0 - q ⟨0, by omega⟩ 0)
        exact hs0
      · change 0 < s * (q ⟨t₁ + 1, by omega⟩ 0 - q ⟨t₂ + 1, by omega⟩ 0)
        rw [hb01] at hs1
        cases hs0b : sgnStepFinOne q 0 <;>
          · simp only [hs0b, s, Bool.not_true, Bool.not_false, ↓reduceIte,
              Bool.false_eq_true] at hs1 ⊢
            linarith
      · change 0 < s * (q ⟨t₃ + 1, by omega⟩ 0 - q ⟨t₂ + 1, by omega⟩ 0)
        rwa [hb12] at hs2
      · change 0 < s * (q ⟨t₃ + 1, by omega⟩ 0 - q ⟨t₃ + 2, by omega⟩ 0)
        rw [hb23] at hs3
        cases hs0b : sgnStepFinOne q 0 <;>
          · simp only [hs0b, s, Bool.not_true, Bool.not_false, ↓reduceIte,
              Bool.false_eq_true] at hs3 ⊢
            linarith
    have hcase012 : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases hcase012 with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero] at hc0
      obtain ⟨g, -, hg⟩ := interval_isOrderTypeHomogeneous_fin_one hq_gp (a := 0) (b := n - 1)
        (by omega) (by omega) (hno_turn 0 (n - 1) (by omega) (by omega) (by simp [hc0]))
      exact ⟨n - 1 - 0 + 1, g, by omega, by omega, hg⟩
    · obtain ⟨t₁, ht₁_eq⟩ := Finset.card_eq_one.mp hc1
      have ht₁_lt : t₁ < n - 2 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (ht₁_eq ▸ Finset.mem_singleton_self t₁)).1
      obtain ⟨g₁, -, hg₁⟩ := interval_isOrderTypeHomogeneous_fin_one hq_gp (a := 0) (b := t₁ + 1)
        (by omega) (by omega) (hno_turn 0 (t₁ + 1) (by omega) (by omega)
          (fun t ht ⟨_, htb⟩ ↦ by rw [ht₁_eq, Finset.mem_singleton] at ht; omega))
      obtain ⟨g₂, -, hg₂⟩ := interval_isOrderTypeHomogeneous_fin_one hq_gp
        (a := t₁ + 1) (b := n - 1) (by omega) (by omega)
        (hno_turn (t₁ + 1) (n - 1) (by omega) (by omega)
          (fun t ht ⟨hta, _⟩ ↦ by rw [ht₁_eq, Finset.mem_singleton] at ht; omega))
      by_cases hcmp : n - 1 - (t₁ + 1) + 1 ≤ t₁ + 1 - 0 + 1
      · exact ⟨t₁ + 1 - 0 + 1, g₁, by omega, by omega, hg₁⟩
      · exact ⟨n - 1 - (t₁ + 1) + 1, g₂, by omega, by omega, hg₂⟩
    · obtain ⟨x, y, hxy, hT_pair⟩ := Finset.card_eq_two.mp hc2
      set t₁ := min x y
      set t₂ := max x y
      have ht₁_lt_t₂ : t₁ < t₂ := by omega
      have ht_mem : ∀ t ∈ T, t = t₁ ∨ t = t₂ := by
        intro t ht
        rw [hT_pair, Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      have ht₂_in : t₂ ∈ T := by
        rw [hT_pair, Finset.mem_insert, Finset.mem_singleton]
        omega
      have ht₂_lt : t₂ < n - 2 := Finset.mem_range.mp (Finset.mem_filter.mp ht₂_in).1
      obtain ⟨g₁, -, hg₁⟩ := interval_isOrderTypeHomogeneous_fin_one hq_gp (a := 0) (b := t₁ + 1)
        (by omega) (by omega) (hno_turn 0 (t₁ + 1) (by omega) (by omega)
          (fun t ht ⟨_, htb⟩ ↦ by rcases ht_mem t ht with rfl | rfl <;> omega))
      obtain ⟨g₂, -, hg₂⟩ := interval_isOrderTypeHomogeneous_fin_one hq_gp
        (a := t₁ + 1) (b := t₂ + 1) (by omega) (by omega)
        (hno_turn (t₁ + 1) (t₂ + 1) (by omega) (by omega)
          (fun t ht ⟨hta, htb⟩ ↦ by rcases ht_mem t ht with rfl | rfl <;> omega))
      obtain ⟨g₃, -, hg₃⟩ := interval_isOrderTypeHomogeneous_fin_one hq_gp
        (a := t₂ + 1) (b := n - 1) (by omega) (by omega)
        (hno_turn (t₂ + 1) (n - 1) (by omega) (by omega)
          (fun t ht ⟨hta, _⟩ ↦ by rcases ht_mem t ht with rfl | rfl <;> omega))
      let m₁ := t₁ + 1 - 0 + 1
      let m₂ := t₂ + 1 - (t₁ + 1) + 1
      let m₃ := n - 1 - (t₂ + 1) + 1
      by_cases h12 : m₂ ≤ m₁ ∧ m₃ ≤ m₁
      · exact ⟨m₁, g₁, by omega, by omega, hg₁⟩
      · by_cases h23 : m₁ ≤ m₂ ∧ m₃ ≤ m₂
        · exact ⟨m₂, g₂, by omega, by omega, hg₂⟩
        · exact ⟨m₃, g₃, by omega, by omega, hg₃⟩

end FinOneExtraction


section RowInsertionAndCentralProjection

/-- Inserting row `u` at position `i` of `G` multiplies the determinant by `(-1) ^ i.val` relative
to inserting `u` at row `0`. -/
theorem det_insertNth_row {m : ℕ} (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ)
    (G : Fin m → Fin (m + 1) → ℝ) :
    (Matrix.of (i.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G)).det =
      (-1 : ℝ) ^ i.val * (Matrix.of (Fin.cases u G)).det := by
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    ext r c
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;> rfl
  | succ r ih =>
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap r.castSucc r.succ
    have hr_ne : r.castSucc ≠ r.succ := (Fin.castSucc_lt_succ (i := r)).ne
    have hcomp : r.succ.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G =
        (r.castSucc.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) ∘ σ := by
      funext j
      by_cases hj0 : j = r.castSucc
      · subst hj0
        have h1 : σ r.castSucc = r.succ := Equiv.swap_apply_left r.castSucc r.succ
        have h2 : r.succ.succAbove r = r.castSucc :=
          Fin.succAbove_of_castSucc_lt r.succ r (Fin.castSucc_lt_succ (i := r))
        have h3 : r.castSucc.succAbove r = r.succ :=
          Fin.succAbove_of_le_castSucc r.castSucc r le_rfl
        change (r.succ.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) r.castSucc =
          (r.castSucc.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) (σ r.castSucc)
        conv_lhs => rw [← h2, Fin.insertNth_apply_succAbove]
        conv_rhs => rw [h1, ← h3, Fin.insertNth_apply_succAbove]
      · by_cases hj1 : j = r.succ
        · subst hj1
          have h1 : σ r.succ = r.castSucc := Equiv.swap_apply_right r.castSucc r.succ
          change (r.succ.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) r.succ =
            (r.castSucc.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) (σ r.succ)
          rw [h1, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        · have hσ : σ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj1
          change (r.succ.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) j =
            (r.castSucc.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) (σ j)
          rw [hσ]
          rcases lt_trichotomy j.val r.val with hlt | heq | hgt
          · let k : Fin m := ⟨j.val, lt_trans hlt r.isLt⟩
            have hs1 : r.succ.succAbove k = j := by
              rw [Fin.succAbove_of_castSucc_lt r.succ k]
              · exact Fin.ext rfl
              · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, k]; omega
            have hs2 : r.castSucc.succAbove k = j := by
              rw [Fin.succAbove_of_castSucc_lt r.castSucc k]
              · exact Fin.ext rfl
              · simp only [Fin.lt_def, Fin.val_castSucc, k]; exact hlt
            conv_lhs => rw [← hs1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [← hs2, Fin.insertNth_apply_succAbove]
          · exact absurd (Fin.ext heq) hj0
          · have hgt1 : r.val + 1 < j.val := by
              by_contra hle
              exact hj1 (Fin.ext (by simp only [Fin.val_succ]; omega))
            let k : Fin m := ⟨j.val - 1, by omega⟩
            have hs1 : r.succ.succAbove k = j := by
              rw [Fin.succAbove_of_le_castSucc r.succ k]
              · exact Fin.ext (by simp [k]; omega)
              · simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, k]; omega
            have hs2 : r.castSucc.succAbove k = j := by
              rw [Fin.succAbove_of_le_castSucc r.castSucc k]
              · exact Fin.ext (by simp [k]; omega)
              · simp only [Fin.le_def, Fin.val_castSucc, k]; omega
            conv_lhs => rw [← hs1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [← hs2, Fin.insertNth_apply_succAbove]
    have hsub : Matrix.of (r.succ.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G) =
        (Matrix.of (r.castSucc.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) u G)).submatrix σ id := by
      ext a b
      simp [hcomp]
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hr_ne, ih]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Fin.val_succ,
      Fin.val_castSucc, pow_succ]
    ring

/-- Inserting a point `x` at index `i` of a `k`-tuple `P` multiplies `orientationDet` by
`(-1) ^ i.val` relative to prepending `x` at index `0`. -/
theorem orientationDet_insertNth {k : ℕ} (i : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin k)) (P : Fin k → EuclideanSpace ℝ (Fin k)) :
    orientationDet (i.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin k)) x P) =
      (-1 : ℝ) ^ i.val * orientationDet (Fin.cases x P) := by
  let u : Fin (k + 1) → ℝ := Fin.cases 1 (fun j ↦ x j)
  let G : Fin k → Fin (k + 1) → ℝ := fun r c ↦ Fin.cases 1 (fun j ↦ P r j) c
  have h1 : orientationMatrix (i.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin k)) x P) =
      Matrix.of (i.insertNth (α := fun _ ↦ Fin (k + 1) → ℝ) u G) := by
    ext r c
    by_cases hri : r = i
    · subst hri
      rw [orientationMatrix_def, Matrix.of_apply, Matrix.of_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_same]
    · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hri
      rw [orientationMatrix_def, Matrix.of_apply, Matrix.of_apply, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_succAbove]
  have h2 : orientationMatrix (Fin.cases x P) = Matrix.of (Fin.cases u G) := by
    ext r c
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;> rfl
  rw [orientationDet_def, orientationDet_def, h1, h2, det_insertNth_row]

/-- Appending `x` at the end of `P : Fin k → EuclideanSpace ℝ (Fin k)` multiplies `orientationDet`
by `(-1) ^ k` relative to prepending `x` at index `0`. -/
theorem orientationDet_snoc {k : ℕ} (P : Fin k → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    orientationDet (Fin.snoc P x) = (-1 : ℝ) ^ k * orientationDet (Fin.cases x P) := by
  have hsnoc : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin k)) P x =
      (Fin.last k).insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin k)) x P := by
    funext r
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, ← congr_fun Fin.succAbove_last r', Fin.insertNth_apply_succAbove]
    · simp
  rw [hsnoc, orientationDet_insertNth, Fin.val_last]

/-- Cofactor expansion of `x ↦ orientationDet (Fin.cases x P)` along row `0` expresses it as an
affine functional `b + ∑ j, a j * x j`. -/
theorem orientationDet_affine_slot_zero {k : ℕ}
    (P : Fin k → EuclideanSpace ℝ (Fin k)) :
    ∃ (a : Fin k → ℝ) (b : ℝ), ∀ x : EuclideanSpace ℝ (Fin k),
      orientationDet (Fin.cases x P) = b + ∑ j : Fin k, a j * x j := by
  let M₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := orientationMatrix (Fin.cases 0 P)
  let b : ℝ := (M₀.submatrix Fin.succ (Fin.succAbove 0)).det
  let a (j : Fin k) : ℝ := (-1 : ℝ) ^ (j.val + 1) * (M₀.submatrix Fin.succ j.succ.succAbove).det
  refine ⟨a, b, fun x ↦ ?_⟩
  rw [orientationDet_def, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub_eq (c : Fin (k + 1)) :
      (orientationMatrix (Fin.cases x P)).submatrix Fin.succ c.succAbove =
        M₀.submatrix Fin.succ c.succAbove := by
    ext r s
    rfl
  rw [hsub_eq 0, orientationMatrix_apply_zero]
  have h0 : (-1 : ℝ) ^ ((0 : Fin (k + 1)) : ℕ) * 1 *
      (M₀.submatrix Fin.succ (Fin.succAbove 0)).det = b := by
    simp [b]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsub_eq j.succ, orientationMatrix_apply_succ]
  simp only [Fin.cases_zero, Fin.val_succ, a]
  ring

/-- Central projection from `0` onto the hyperplane `{x | x 0 = 1}` scales orientation determinants
by the product of positive initial coordinates. -/
theorem centralProj_orientationDet {d' n₁ : ℕ}
    {p : Fin (n₁ + 1) → EuclideanSpace ℝ (Fin (d' + 1))}
    (hp_pos : ∀ i : Fin n₁, 0 < p i.succ 0)
    (f : Fin (d' + 1) → Fin n₁) :
    let ψ : Fin n₁ → EuclideanSpace ℝ (Fin d') :=
      fun i ↦ WithLp.toLp 2 fun j : Fin d' ↦ p i.succ j.succ / p i.succ 0
    orientationDet (Fin.cases 0 (fun r ↦ p (f r).succ)) =
      (∏ r : Fin (d' + 1), p (f r).succ 0) * orientationDet (ψ ∘ f) := by
  intro ψ
  rw [orientationDet_eq_det_sub, orientationDet_def]
  have hmat : (Matrix.of fun r c : Fin (d' + 1) ↦
      (Fin.cases 0 (fun r' ↦ p (f r').succ) : Fin (d' + 2) → _) r.succ c -
        (Fin.cases 0 (fun r' ↦ p (f r').succ) : Fin (d' + 2) → _) 0 c) =
      Matrix.diagonal (fun r : Fin (d' + 1) ↦ p (f r).succ 0) * orientationMatrix (ψ ∘ f) := by
    ext r c
    rw [Matrix.of_apply, Matrix.diagonal_mul]
    simp only [Fin.cases_succ, Fin.cases_zero, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · simp
    · simp only [orientationMatrix_apply_succ, Function.comp_apply, ψ]
      exact (mul_div_cancel₀ _ (hp_pos (f r)).ne').symm
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

/-- Central projection from `p 0 = 0` onto `{x | x 0 = 1}` lowers the hyperplane-crossing bound by
`1`: if `p` is `(≤ d' + 2)`-crossing with `p 0 = 0` and `p i.succ 0 > 0`, then its central
projection `ψ` in `EuclideanSpace ℝ (Fin d')` is `(≤ d' + 1)`-crossing. -/
theorem centralProj_hasBoundedHyperplaneCrossings {d' n₁ : ℕ}
    {p : Fin (n₁ + 1) → EuclideanSpace ℝ (Fin (d' + 1))} (hp0 : p 0 = 0)
    (hp_pos : ∀ i : Fin n₁, 0 < p i.succ 0)
    (hcross : HasBoundedHyperplaneCrossings (d' + 2) p) :
    HasBoundedHyperplaneCrossings (d' + 1)
      (fun i : Fin n₁ ↦ WithLp.toLp 2 fun j : Fin d' ↦ p i.succ j.succ / p i.succ 0) := by
  intro a b f halt
  let a_lift : Fin (d' + 1) → ℝ := Fin.cases b a
  let L (x : EuclideanSpace ℝ (Fin (d' + 1))) : ℝ := ∑ c : Fin (d' + 1), a_lift c * x c
  have hLf : ∀ r : Fin (d' + 3), 0 < (-1 : ℝ) ^ r.val * L (p (f r).succ) := by
    intro r
    have hpos_r : 0 < p (f r).succ 0 := hp_pos (f r)
    have hLr : L (p (f r).succ) = p (f r).succ 0 *
        (b + ∑ j : Fin d', a j * (p (f r).succ j.succ / p (f r).succ 0)) := by
      simp only [L, Fin.sum_univ_succ, a_lift, Fin.cases_zero, Fin.cases_succ, mul_add,
        Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : p (f r).succ 0 ≠ 0 := hpos_r.ne'
        field_simp
    have hr := halt r
    calc (0 : ℝ) < p (f r).succ 0 *
          ((-1 : ℝ) ^ r.val *
            (b + ∑ j : Fin d', a j * (p (f r).succ j.succ / p (f r).succ 0))) :=
          mul_pos hpos_r hr
      _ = (-1 : ℝ) ^ r.val * L (p (f r).succ) := by rw [hLr]; ring
  let vals : Finset ℝ :=
    Finset.univ.image (fun r : Fin (d' + 3) ↦ (-1 : ℝ) ^ r.val * L (p (f r).succ))
  have hvals_ne : vals.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let m_min : ℝ := vals.min' hvals_ne
  have hm_pos : 0 < m_min := by
    obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    change 0 < vals.min' hvals_ne
    rw [← hy_eq]
    exact hLf y
  let ε : ℝ := m_min / 2
  let f_lift : Fin (d' + 4) ↪o Fin (n₁ + 1) :=
    OrderEmbedding.ofStrictMono (Fin.cases 0 (fun r ↦ (f r).succ)) (fun x y h ↦ by
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
      · exact absurd h (lt_irrefl _)
      · exact Fin.succ_pos _
      · exact absurd h (not_lt_of_gt (Fin.succ_pos _))
      · exact Fin.succ_lt_succ_iff.mpr (f.strictMono (Fin.succ_lt_succ_iff.mp h)))
  refine hcross (fun c ↦ -a_lift c) ε f_lift fun r ↦ ?_
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
  · have hf0 : p (f_lift 0) = p 0 := rfl
    have hsum0 : ∑ c : Fin (d' + 1), -a_lift c * p 0 c = 0 := by simp [hp0]
    rw [Fin.val_zero, pow_zero, one_mul, hf0, hsum0, add_zero]
    dsimp [ε]; linarith
  · have hfr : p (f_lift r'.succ) = p (f r').succ := rfl
    have hsumr : ∑ c : Fin (d' + 1), -a_lift c * p (f r').succ c = -L (p (f r').succ) := by
      simp [L, Finset.sum_neg_distrib]
    rw [Fin.val_succ, pow_succ, hfr, hsumr]
    have hle : m_min ≤ (-1 : ℝ) ^ r'.val * L (p (f r').succ) :=
      Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ r'))
    have hpm : |(-1 : ℝ) ^ r'.val * (-1 : ℝ) * ε| = ε := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul,
        abs_of_pos (by dsimp [ε]; linarith)]
    have habs := neg_abs_le ((-1 : ℝ) ^ r'.val * (-1 : ℝ) * ε)
    rw [hpm] at habs
    have hexpand : (-1 : ℝ) ^ r'.val * (-1 : ℝ) * (ε + -L (p (f r').succ)) =
        (-1 : ℝ) ^ r'.val * L (p (f r').succ) + (-1 : ℝ) ^ r'.val * (-1 : ℝ) * ε := by ring
    rw [hexpand]
    dsimp [ε] at habs ⊢
    linarith

end RowInsertionAndCentralProjection

end PaperLib.EuclideanSpace
