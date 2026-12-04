/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.Basic
public import PaperLib.Geometry.Euclidean.OrderType.CrossingSubdivision

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix

/-!
# Super-Order-Type Reduction and Multi-Scale Lexicographic Stepping-Up in $\mathbb{R}^d$

This module develops the super-order-type reduction and multi-scale lexicographic stepping-up
construction (under standard Lean axioms) on `EuclideanSpace ℝ (Fin d)`:

1. **Super-general-position and super-order-type-homogeneous sequences**:
   `PaperLib.EuclideanSpace.IsSuperInGeneralPosition` (general position under `coordPrefixProj` for
   all $1 \le j \le d$) and `PaperLib.EuclideanSpace.IsSuperOrderTypeHomogeneous` (order-type
   homogeneity under `coordPrefixProj` for all $1 \le j \le d$), together with order-embedding
   heredity and order-reversal invariance
   (`PaperLib.EuclideanSpace.isSuperOrderTypeHomogeneous_comp_rev_iff`).
2. **Iterated Bárány–Matoušek–Pór super-reduction**:
   `PaperLib.EuclideanSpace.superReductionFactor` ($B_d = \prod_{k = 1}^{d - 1} M_k$) and
   `PaperLib.EuclideanSpace.exists_isSuperOrderTypeHomogeneous_of_isOrderTypeHomogeneous`, proving
   by induction on $d \ge 1$ using
   `PaperLib.EuclideanSpace.exists_orderTypeHomogeneous_of_hasBoundedHyperplaneCrossings` that
   every order-type homogeneous sequence of length $n \ge 1$ in `IsSuperInGeneralPosition` contains
   a super-order-type-homogeneous subsequence of length $m \ge 1$ with $n \le B_d \cdot m$.
3. **Multi-scale lexicographic stepping-up point configurations**:
   `PaperLib.EuclideanSpace.natExpTower`, `PaperLib.EuclideanSpace.cast_natExpTower`, and
   `PaperLib.EuclideanSpace.exists_isSuperInGeneralPosition_not_superOrderTypeHomogeneous`,
   constructing for every $d \ge 1$ and $m \ge d + 2$ a sequence
   `P : Fin (natExpTower d (m - d)) → ℝ^d` in `IsSuperInGeneralPosition` with strictly increasing
   coordinate `0` and no order-embedded $m$-point subsequence satisfying
   `IsSuperOrderTypeHomogeneous`.

## Main declarations

* `PaperLib.EuclideanSpace.IsSuperInGeneralPosition`,
  `PaperLib.EuclideanSpace.IsSuperOrderTypeHomogeneous`,
  `PaperLib.EuclideanSpace.IsSuperOrderTypeHomogeneous.comp_orderEmb`,
  `PaperLib.EuclideanSpace.isSuperOrderTypeHomogeneous_comp_rev_iff`
* `PaperLib.EuclideanSpace.superReductionFactor`,
  `PaperLib.EuclideanSpace.superReductionFactor_pos`,
  `PaperLib.EuclideanSpace.exists_isSuperOrderTypeHomogeneous_of_isOrderTypeHomogeneous`
* `PaperLib.EuclideanSpace.natExpTower`, `PaperLib.EuclideanSpace.cast_natExpTower`,
  `PaperLib.EuclideanSpace.exists_isSuperInGeneralPosition_not_superOrderTypeHomogeneous`
-/

public section

namespace PaperLib.EuclideanSpace

open Finset Matrix

section SuperDefinitionsAndReduction

@[simp]
private lemma coordPrefixProj_rfl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordPrefixProj (le_rfl : d ≤ d) x = x := by
  ext j
  rfl

private lemma coordPrefixProj_comp_coordPrefixProj {d k j : ℕ} (hjk : j ≤ k) (hkd : k ≤ d) :
    coordPrefixProj hjk ∘ coordPrefixProj hkd = coordPrefixProj (hjk.trans hkd) := by
  funext x
  ext c
  rfl

/-- A point sequence `q : Fin n → EuclideanSpace ℝ (Fin d)` is in *super general position* if for
every `1 ≤ j ≤ d`, its orthogonal projection onto the first `j` coordinates is in general position
in `EuclideanSpace ℝ (Fin j)`. -/
@[expose] def IsSuperInGeneralPosition {d n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (j : ℕ) (_ : 1 ≤ j) (hjd : j ≤ d),
    EuclideanSpace.InGeneralPosition (coordPrefixProj hjd ∘ q)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.IsSuperInGeneralPosition`. -/
lemma isSuperInGeneralPosition_def {d n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSuperInGeneralPosition q =
      (∀ (j : ℕ) (_ : 1 ≤ j) (hjd : j ≤ d),
        EuclideanSpace.InGeneralPosition (coordPrefixProj hjd ∘ q)) :=
  rfl

/-- `IsSuperInGeneralPosition` implies `EuclideanSpace.InGeneralPosition` when `1 ≤ d`. -/
theorem IsSuperInGeneralPosition.inGeneralPosition {d n : ℕ} (hd : 1 ≤ d)
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsSuperInGeneralPosition q) :
    EuclideanSpace.InGeneralPosition q := by
  have h := hq d hd le_rfl
  have heq : coordPrefixProj (le_rfl : d ≤ d) ∘ q = q := by
    funext i; exact coordPrefixProj_rfl (q i)
  rwa [heq] at h

/-- `IsSuperInGeneralPosition` is preserved under precomposition by an injective index map. -/
theorem IsSuperInGeneralPosition.comp_injective {d n n' : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsSuperInGeneralPosition q)
    {g : Fin n' → Fin n} (hg : Function.Injective g) :
    IsSuperInGeneralPosition (q ∘ g) :=
  fun j hj1 hjd ↦ (hq j hj1 hjd).comp_injective hg

private lemma IsSuperInGeneralPosition.coordPrefixProj {d k n : ℕ} (hkd : k ≤ d)
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsSuperInGeneralPosition q) :
    IsSuperInGeneralPosition (PaperLib.EuclideanSpace.coordPrefixProj hkd ∘ q) := by
  intro j hj1 hjk
  have hcomp : PaperLib.EuclideanSpace.coordPrefixProj hjk ∘
        (PaperLib.EuclideanSpace.coordPrefixProj hkd ∘ q) =
      PaperLib.EuclideanSpace.coordPrefixProj (hjk.trans hkd) ∘ q := by
    rw [← Function.comp_assoc, coordPrefixProj_comp_coordPrefixProj]
  rw [hcomp]
  exact hq j hj1 (hjk.trans hkd)

/-- A point sequence `q : Fin n → EuclideanSpace ℝ (Fin d)` is *super-order-type homogeneous* if for
every `1 ≤ j ≤ d`, its orthogonal projection onto the first `j` coordinates is order-type
homogeneous in `EuclideanSpace ℝ (Fin j)`. -/
@[expose] def IsSuperOrderTypeHomogeneous {d n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (j : ℕ) (_ : 1 ≤ j) (hjd : j ≤ d),
    IsOrderTypeHomogeneous (coordPrefixProj hjd ∘ q)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.IsSuperOrderTypeHomogeneous`. -/
lemma isSuperOrderTypeHomogeneous_def {d n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSuperOrderTypeHomogeneous q =
      (∀ (j : ℕ) (_ : 1 ≤ j) (hjd : j ≤ d),
        IsOrderTypeHomogeneous (coordPrefixProj hjd ∘ q)) :=
  rfl

/-- `IsSuperOrderTypeHomogeneous` is preserved under precomposition by an order embedding. -/
theorem IsSuperOrderTypeHomogeneous.comp_orderEmb {d n n' : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsSuperOrderTypeHomogeneous q)
    (g : Fin n' ↪o Fin n) :
    IsSuperOrderTypeHomogeneous (q ∘ g) :=
  fun j hj1 hjd ↦ (hq j hj1 hjd).comp_orderEmb g

private lemma isOrderTypeHomogeneous_comp_rev {k n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin k)} (hp : IsOrderTypeHomogeneous p) :
    IsOrderTypeHomogeneous (p ∘ Fin.rev) := by
  let σ : Equiv.Perm (Fin (k + 1)) :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  have hrel : ∀ f : Fin (k + 1) ↪o Fin n,
      ∃ f' : Fin (k + 1) ↪o Fin n,
        orientationDet ((p ∘ Fin.rev) ∘ f) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * orientationDet (p ∘ f') := by
    intro f
    let f' : Fin (k + 1) ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun r ↦ Fin.rev (f (Fin.rev r)))
        (fun a b h ↦ Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr h)))
    refine ⟨f', ?_⟩
    have hcomp : (p ∘ Fin.rev) ∘ f = (p ∘ f') ∘ σ := by
      funext r
      change p (Fin.rev (f r)) = p (Fin.rev (f (Fin.rev (Fin.rev r))))
      rw [Fin.rev_rev]
    rw [hcomp, orientationDet_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rcases hp with hpos | hneg
  · refine Or.inl fun f ↦ ?_
    obtain ⟨f', hf'⟩ := hrel f
    rw [hf', hs]; simpa using hpos f'
  · refine Or.inr fun f ↦ ?_
    obtain ⟨f', hf'⟩ := hrel f
    rw [hf', hs]; simpa using hneg f'
  · refine Or.inr fun f ↦ ?_
    obtain ⟨f', hf'⟩ := hrel f
    rw [hf', hs]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      neg_neg_iff_pos]
    exact hpos f'
  · refine Or.inl fun f ↦ ?_
    obtain ⟨f', hf'⟩ := hrel f
    rw [hf', hs]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      Left.neg_pos_iff]
    exact hneg f'

/-- `IsSuperOrderTypeHomogeneous` is invariant under reversing the index order via `Fin.rev`. -/
theorem isSuperOrderTypeHomogeneous_comp_rev_iff {d n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSuperOrderTypeHomogeneous (q ∘ Fin.rev) ↔ IsSuperOrderTypeHomogeneous q := by
  refine ⟨fun h j hj1 hjd ↦ ?_, fun h j hj1 hjd ↦ isOrderTypeHomogeneous_comp_rev (h j hj1 hjd)⟩
  have hrev := isOrderTypeHomogeneous_comp_rev (h j hj1 hjd)
  have heq : ((coordPrefixProj hjd ∘ (q ∘ Fin.rev)) ∘ Fin.rev) = coordPrefixProj hjd ∘ q := by
    funext i
    change coordPrefixProj hjd (q (Fin.rev (Fin.rev i))) = coordPrefixProj hjd (q i)
    rw [Fin.rev_rev]
  rwa [heq] at hrev

/-- Quantitative super-reduction factor $B_d = \prod_{k = 1}^{d - 1} M_k$:
`B_0 = 1`, `B_1 = 1`, and `B_{k + 2} = crossingSubdivisionBound (k + 1) * B_{k + 1}`. -/
@[expose] def superReductionFactor : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => crossingSubdivisionBound (k + 1) * superReductionFactor (k + 1)

/-- Positivity of `PaperLib.EuclideanSpace.superReductionFactor`. -/
@[simp]
lemma superReductionFactor_pos (d : ℕ) : 0 < superReductionFactor d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rcases d with _ | k
    · decide
    · rw [superReductionFactor]
      exact Nat.mul_pos (crossingSubdivisionBound_pos (k + 1)) ih

/-- **Iterated Bárány–Matoušek–Pór Super-Reduction Theorem**: for every `d ≥ 1` and `n ≥ 1`, any
order-type homogeneous sequence `q : Fin n → EuclideanSpace ℝ (Fin d)` in `IsSuperInGeneralPosition`
contains a super-order-type-homogeneous subsequence of length `m ≥ 1` with
`n ≤ superReductionFactor d * m`. -/
theorem exists_isSuperOrderTypeHomogeneous_of_isOrderTypeHomogeneous {d : ℕ} (hd : 1 ≤ d) :
    ∀ {n : ℕ} (_ : 1 ≤ n) {q : Fin n → EuclideanSpace ℝ (Fin d)},
      IsSuperInGeneralPosition q → IsOrderTypeHomogeneous q →
      ∃ (m : ℕ) (g : Fin m ↪o Fin n),
        1 ≤ m ∧ n ≤ superReductionFactor d * m ∧ IsSuperOrderTypeHomogeneous (q ∘ g) := by
  rcases d with _ | k
  · omega
  clear hd
  induction k with
  | zero =>
    intro n hn q _ hq_oth
    refine ⟨n, (OrderIso.refl _).toOrderEmbedding, hn, by simp [superReductionFactor],
      fun j hj1 hjd ↦ ?_⟩
    rcases j with _ | _ | _
    · omega
    · have heq : coordPrefixProj hjd ∘ (q ∘ (OrderIso.refl _).toOrderEmbedding) = q := by
        funext i; exact coordPrefixProj_rfl (q i)
      rwa [heq]
    · omega
  | succ k ih =>
    let k' : ℕ := k + 1
    change ∀ {n : ℕ}, 1 ≤ n → ∀ {q : Fin n → EuclideanSpace ℝ (Fin (k' + 1))},
      IsSuperInGeneralPosition q → IsOrderTypeHomogeneous q →
      ∃ (m : ℕ) (g : Fin m ↪o Fin n),
        1 ≤ m ∧ n ≤ (crossingSubdivisionBound k' * superReductionFactor k') * m ∧
          IsSuperOrderTypeHomogeneous (q ∘ g)
    intro n hn q hq_sgp hq_oth
    have hk'_le : k' ≤ k' + 1 := Nat.le_succ k'
    let q' : Fin n → EuclideanSpace ℝ (Fin k') := coordPrefixProj hk'_le ∘ q
    have hq'_gp : EuclideanSpace.InGeneralPosition q' := hq_sgp k' (by omega) hk'_le
    have hq'_cross : HasBoundedHyperplaneCrossings (k' + 1) q' :=
      hq_oth.hasBoundedHyperplaneCrossings.coordPrefixProj hk'_le
    obtain ⟨n₁, g₁, hn₁_pos, hn₁_bound, hq'₁_oth⟩ :=
      exists_orderTypeHomogeneous_of_hasBoundedHyperplaneCrossings (by omega : 1 ≤ k')
        hn hq'_gp hq'_cross
    have hq'₁_sgp : IsSuperInGeneralPosition (q' ∘ g₁) :=
      (hq_sgp.coordPrefixProj hk'_le).comp_injective g₁.injective
    obtain ⟨m, g₂, hm_pos, hm_bound, h_super⟩ := ih hn₁_pos hq'₁_sgp hq'₁_oth
    change n₁ ≤ superReductionFactor k' * m at hm_bound
    let g : Fin m ↪o Fin n := g₂.trans g₁
    have h_total : n ≤ (crossingSubdivisionBound k' * superReductionFactor k') * m := by
      calc n ≤ crossingSubdivisionBound k' * n₁ := hn₁_bound
        _ ≤ crossingSubdivisionBound k' * (superReductionFactor k' * m) :=
            Nat.mul_le_mul_left _ hm_bound
        _ = (crossingSubdivisionBound k' * superReductionFactor k') * m :=
            (Nat.mul_assoc _ _ _).symm
    refine ⟨m, g, hm_pos, h_total, fun j hj1 hjd ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hjd with rfl | hj_lt
    · have heq : coordPrefixProj hjd ∘ (q ∘ g) = q ∘ g := by
        funext i; exact coordPrefixProj_rfl (q (g i))
      rw [heq]
      exact hq_oth.comp_orderEmb g
    · have hjk' : j ≤ k' := by omega
      have heq : coordPrefixProj hjd ∘ (q ∘ g) = coordPrefixProj hjk' ∘ ((q' ∘ g₁) ∘ g₂) := by
        funext i
        change coordPrefixProj hjd (q (g₁ (g₂ i))) =
          coordPrefixProj hjk' (coordPrefixProj hk'_le (q (g₁ (g₂ i))))
        have hc := congr_fun (coordPrefixProj_comp_coordPrefixProj hjk' hk'_le) (q (g₁ (g₂ i)))
        exact hc.symm
      rw [heq]
      exact h_super j hj1 hjk'

end SuperDefinitionsAndReduction


section MultiScaleSteppingUp

/-- Natural-number base-$2$ exponential tower $\mathrm{twr}_d(k)$ matching
`PaperLib.EuclideanSpace.expTower` at integer arguments: `natExpTower 0 k = k`,
`natExpTower 1 k = k`, and `natExpTower (d + 2) k = 2 ^ natExpTower (d + 1) k`. -/
@[expose] def natExpTower : ℕ → ℕ → ℕ
  | 0, k => k
  | 1, k => k
  | d + 2, k => 2 ^ natExpTower (d + 1) k

/-- Casting `PaperLib.EuclideanSpace.natExpTower d k` to `ℝ` agrees with
`PaperLib.EuclideanSpace.expTower d k`. -/
@[simp]
theorem cast_natExpTower (d k : ℕ) :
    (natExpTower d k : ℝ) = expTower d (k : ℝ) := by
  induction d with
  | zero => simp [natExpTower]
  | succ d ih =>
    rcases d with _ | d'
    · simp [natExpTower]
    · simp only [natExpTower, expTower_add_two, Nat.cast_pow, Nat.cast_ofNat]
      rw [← ih, Real.rpow_natCast]

private lemma add_one_le_natExpTower {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    d + 1 ≤ natExpTower d k := by
  rcases d with _ | d'
  · omega
  clear hd
  induction d' with
  | zero => simpa [natExpTower] using hk
  | succ d' ih =>
    rw [natExpTower]
    have hpow : natExpTower (d' + 1) k + 1 ≤ 2 ^ natExpTower (d' + 1) k := Nat.lt_two_pow_self
    omega

/-! ### Adjacent-Difference Orientation Determinant and Finite Continuity Helper -/

private lemma orientationDet_eq_det_adj_sub {j : ℕ}
    (u : Fin (j + 1) → EuclideanSpace ℝ (Fin j)) :
    orientationDet u = (Matrix.of fun r c : Fin j ↦ u r.succ c - u r.castSucc c).det := by
  rcases j with _ | j'
  · rw [orientationDet_def, Matrix.det_fin_one, Matrix.det_isEmpty]
    rfl
  · let L : Matrix (Fin (j' + 1)) (Fin (j' + 1)) ℝ :=
      Matrix.of fun r p ↦ if p ≤ r then 1 else 0
    let D : Matrix (Fin (j' + 1)) (Fin (j' + 1)) ℝ :=
      Matrix.of fun p c ↦ u p.succ c - u p.castSucc c
    have hL_low : L.IsLowerTriangular := fun r p hlt ↦ by
      have hrp : r < p := hlt
      simp [L, not_le_of_gt hrp]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_low]
      exact Finset.prod_eq_one fun i _ ↦ by simp [L]
    have htel : ∀ (g : Fin (j' + 2) → ℝ) (r : Fin (j' + 1)),
        ∑ p : Fin (j' + 1), (if p ≤ r then (1 : ℝ) else 0) * (g p.succ - g p.castSucc) =
          g r.succ - g 0 := by
      intro g r
      induction r using Fin.induction with
      | zero =>
        rw [Finset.sum_eq_single 0]
        · simp
        · intro p _ hp0
          have hnot : ¬ p ≤ 0 := fun hle ↦ hp0 (le_antisymm hle (Fin.zero_le p))
          simp [hnot]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      | succ r' ih =>
        have hsplit : ∀ p : Fin (j' + 1),
            (if p ≤ r'.succ then (1 : ℝ) else 0) =
              (if p ≤ r'.castSucc then 1 else 0) + (if p = r'.succ then 1 else 0) := by
          intro p
          split_ifs with h1 h2 h3 h3 h2 h3 h3
          · exfalso
            have := Fin.le_def.mp h2
            have := Fin.ext_iff.mp h3
            simp only [Fin.val_castSucc, Fin.val_succ] at *
            omega
          · ring
          · ring
          · exfalso
            have := Fin.le_def.mp h1
            have hne : p.val ≠ r'.val + 1 := fun he ↦ h3 (Fin.ext he)
            exact h2 (Fin.le_def.mpr
              (by simp only [Fin.val_castSucc]; simp [Fin.val_succ] at this; omega))
          · exact absurd (h2.trans (Fin.castSucc_lt_succ (i := r')).le) h1
          · exact absurd (h2.trans (Fin.castSucc_lt_succ (i := r')).le) h1
          · exact absurd h3.le h1
          · ring
        simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
        rw [ih, Finset.sum_eq_single r'.succ]
        · have hcs : r'.succ.castSucc = r'.castSucc.succ := Fin.ext (by simp)
          simp only [↓reduceIte, one_mul, hcs]
          ring
        · intro p _ hpr
          simp [hpr]
        · intro hr; exact absurd (Finset.mem_univ r'.succ) hr
    have hmul : L * D = Matrix.of fun r c : Fin (j' + 1) ↦ u r.succ c - u 0 c := by
      ext r c
      rw [Matrix.mul_apply, Matrix.of_apply]
      simpa [L, D] using htel (fun i ↦ u i c) r
    rw [orientationDet_eq_det_sub, ← hmul, Matrix.det_mul, hL_det, one_mul]

private lemma exists_radius_forall_pos_of_continuous {ι : Type*} [Finite ι]
    (P : ι → Prop) (F : ι → ℝ → ℝ)
    (hcont : ∀ i, P i → Continuous (F i))
    (h0 : ∀ i, P i → 0 < F i 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → ∀ i, P i → 0 < F i t := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ (P i → ∀ t : ℝ, 0 ≤ t → t < δ → 0 < F i t) := by
    intro i
    by_cases hPi : P i
    · have hpos := h0 i hPi
      have hc := (hcont i hPi).continuousAt (x := 0)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ, hδ_pos, hδ⟩ := hc (F i 0 / 2) (half_pos hpos)
      refine ⟨δ, hδ_pos, fun _ t ht0 htδ ↦ ?_⟩
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact htδ
      have hlt := hδ hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    · exact ⟨1, one_pos, fun hp ↦ absurd hp hPi⟩
  choose rad hrad_pos hrad_spec using hex
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  have hS_ne : S.Nonempty := Finset.insert_nonempty 1 _
  let δ : ℝ := S.min' hS_ne
  have hδ_pos : 0 < δ := by
    have hy_mem := Finset.min'_mem S hS_ne
    change 0 < S.min' hS_ne
    rcases Finset.mem_insert.mp hy_mem with h1 | himg
    · rw [h1]; exact one_pos
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp himg
      rw [← hi]; exact hrad_pos i
  refine ⟨δ, hδ_pos, fun t ht0 htδ i hPi ↦ ?_⟩
  have hle : δ ≤ rad i :=
    Finset.min'_le S (rad i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (mem_univ i)))
  exact hrad_spec i hPi t ht0 (lt_of_lt_of_le htδ hle)

/-! ### Lexicographic Binary Expansion and First-Difference Function `firstDiff` -/

private def bitAt {N : ℕ} (x : Fin (2 ^ N)) (r : Fin N) : ℕ :=
  (x.val / 2 ^ (N - 1 - r.val)) % 2

private def prefixVal {N : ℕ} (x : Fin (2 ^ N)) (k : ℕ) : ℕ :=
  x.val / 2 ^ (N - k)

private lemma prefixVal_zero {N : ℕ} (x : Fin (2 ^ N)) : prefixVal x 0 = 0 := by
  simp [prefixVal, Nat.div_eq_of_lt x.isLt]

private lemma prefixVal_self {N : ℕ} (x : Fin (2 ^ N)) : prefixVal x N = x.val := by
  simp [prefixVal]

private lemma prefixVal_succ {N : ℕ} (x : Fin (2 ^ N)) {k : ℕ} (hk : k < N) :
    prefixVal x (k + 1) = 2 * prefixVal x k + bitAt x ⟨k, hk⟩ := by
  dsimp [prefixVal, bitAt]
  set m : ℕ := N - 1 - k
  have hm1 : N - (k + 1) = m := by omega
  have hm0 : N - k = m + 1 := by omega
  rw [hm1, hm0, pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod (x.val / 2 ^ m) 2).symm

private lemma bitAt_le_one {N : ℕ} (x : Fin (2 ^ N)) (r : Fin N) : bitAt x r ≤ 1 := by
  have h := Nat.mod_lt (x.val / 2 ^ (N - 1 - r.val)) (by decide : 0 < 2)
  dsimp [bitAt]
  omega

private lemma prefixVal_eq_of_forall_lt {N : ℕ} {x y : Fin (2 ^ N)} {k : ℕ} (hk : k ≤ N)
    (heq : ∀ (j : ℕ) (hj : j < k), bitAt x ⟨j, lt_of_lt_of_le hj hk⟩ =
      bitAt y ⟨j, lt_of_lt_of_le hj hk⟩) :
    prefixVal x k = prefixVal y k := by
  induction k with
  | zero => rw [prefixVal_zero, prefixVal_zero]
  | succ k ih =>
    have hk_lt : k < N := hk
    rw [prefixVal_succ x hk_lt, prefixVal_succ y hk_lt,
      ih (by omega) (fun j hj ↦ heq j (by omega)), heq k (Nat.lt_succ_self k)]

private lemma exists_bitAt_ne_of_ne {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) :
    ∃ r : Fin N, bitAt x r ≠ bitAt y r := by
  by_contra! hall
  have hN := prefixVal_eq_of_forall_lt (x := x) (y := y) le_rfl (fun j hj ↦ hall ⟨j, hj⟩)
  rw [prefixVal_self, prefixVal_self] at hN
  exact hxy (Fin.ext hN)

private noncomputable def firstDiff {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) : Fin N :=
  have hne : (Finset.univ.filter (fun r : Fin N ↦ bitAt x r ≠ bitAt y r)).Nonempty := by
    obtain ⟨r, hr⟩ := exists_bitAt_ne_of_ne hxy.ne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  (Finset.univ.filter (fun r : Fin N ↦ bitAt x r ≠ bitAt y r)).min' hne

private lemma bitAt_ne_at_firstDiff {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) :
    bitAt x (firstDiff hxy) ≠ bitAt y (firstDiff hxy) := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun r : Fin N ↦ bitAt x r ≠ bitAt y r))
    (by
      obtain ⟨r, hr⟩ := exists_bitAt_ne_of_ne hxy.ne
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
  change bitAt x _ ≠ bitAt y _
  exact (Finset.mem_filter.mp hmem).2

private lemma bitAt_eq_of_lt_firstDiff {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y)
    {r : Fin N} (hr : r < firstDiff hxy) :
    bitAt x r = bitAt y r := by
  by_contra hne
  classical
  have hle : firstDiff hxy ≤ r :=
    Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
  exact not_lt_of_ge hle hr

private lemma firstDiff_eq_of_lt_eq {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) (d : Fin N)
    (hne : bitAt x d ≠ bitAt y d) (hlt : ∀ r : Fin N, r < d → bitAt x r = bitAt y r) :
    firstDiff hxy = d := by
  apply le_antisymm
  · classical
    exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hne⟩)
  · by_contra! hlt_d
    exact bitAt_ne_at_firstDiff hxy (hlt (firstDiff hxy) hlt_d)

private lemma bitAt_firstDiff_zero_and_one {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) :
    bitAt x (firstDiff hxy) = 0 ∧ bitAt y (firstDiff hxy) = 1 := by
  set δ := firstDiff hxy
  have hne : bitAt x δ ≠ bitAt y δ := bitAt_ne_at_firstDiff hxy
  have hx1 := bitAt_le_one x δ
  have hy1 := bitAt_le_one y δ
  have hpref_eq : prefixVal x δ.val = prefixVal y δ.val :=
    prefixVal_eq_of_forall_lt δ.isLt.le (fun j hj ↦
      bitAt_eq_of_lt_firstDiff hxy (Fin.lt_def.mpr hj))
  by_cases hx0 : bitAt x δ = 0
  · exact ⟨hx0, by omega⟩
  · exfalso
    have hx_eq1 : bitAt x δ = 1 := by omega
    have hy_eq0 : bitAt y δ = 0 := by omega
    have hstep0 : prefixVal y (δ.val + 1) + 1 ≤ prefixVal x (δ.val + 1) := by
      rw [prefixVal_succ x δ.isLt, prefixVal_succ y δ.isLt, hpref_eq]
      change 2 * prefixVal y δ.val + bitAt y δ + 1 ≤ 2 * prefixVal y δ.val + bitAt x δ
      omega
    have hprop : ∀ t : ℕ, δ.val + 1 + t ≤ N →
        prefixVal y (δ.val + 1 + t) + 1 ≤ prefixVal x (δ.val + 1 + t) := by
      intro t
      induction t with
      | zero => intro _; simpa using hstep0
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hk_lt : δ.val + 1 + t < N := by omega
        have h1 : δ.val + 1 + (t + 1) = (δ.val + 1 + t) + 1 := by omega
        rw [h1, prefixVal_succ y hk_lt, prefixVal_succ x hk_lt]
        have hb_y := bitAt_le_one y ⟨δ.val + 1 + t, hk_lt⟩
        omega
    have hfinal := hprop (N - (δ.val + 1)) (by have := δ.isLt; omega)
    rw [show δ.val + 1 + (N - (δ.val + 1)) = N by have := δ.isLt; omega,
      prefixVal_self, prefixVal_self] at hfinal
    have := Fin.lt_def.mp hxy
    omega

private lemma firstDiff_ne_adj {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x < y) (hyz : y < z) :
    firstDiff hxy ≠ firstDiff hyz := by
  intro heq
  have h1 := (bitAt_firstDiff_zero_and_one hxy).2
  have h0 := (bitAt_firstDiff_zero_and_one hyz).1
  rw [heq] at h1
  omega

private lemma firstDiff_trans_eq_min {N : ℕ} {x y z : Fin (2 ^ N)}
    (hxy : x < y) (hyz : y < z) :
    firstDiff (hxy.trans hyz) = min (firstDiff hxy) (firstDiff hyz) := by
  set δ₁ := firstDiff hxy
  set δ₂ := firstDiff hyz
  have hne12 : δ₁ ≠ δ₂ := firstDiff_ne_adj hxy hyz
  apply firstDiff_eq_of_lt_eq (hxy.trans hyz) (min δ₁ δ₂)
  · rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · rw [min_eq_left hlt.le]
      have hx0 : bitAt x δ₁ = 0 := (bitAt_firstDiff_zero_and_one hxy).1
      have hy1 : bitAt y δ₁ = 1 := (bitAt_firstDiff_zero_and_one hxy).2
      have hyz_eq : bitAt y δ₁ = bitAt z δ₁ := bitAt_eq_of_lt_firstDiff hyz hlt
      omega
    · rw [min_eq_right hgt.le]
      have hxy_eq : bitAt x δ₂ = bitAt y δ₂ := bitAt_eq_of_lt_firstDiff hxy hgt
      have hy0 : bitAt y δ₂ = 0 := (bitAt_firstDiff_zero_and_one hyz).1
      have hz1 : bitAt z δ₂ = 1 := (bitAt_firstDiff_zero_and_one hyz).2
      omega
  · intro r hr
    have hr1 : r < δ₁ := lt_of_lt_of_le hr (min_le_left _ _)
    have hr2 : r < δ₂ := lt_of_lt_of_le hr (min_le_right _ _)
    exact (bitAt_eq_of_lt_firstDiff hxy hr1).trans (bitAt_eq_of_lt_firstDiff hyz hr2)

private lemma firstDiff_congr {N : ℕ} {x y x' y' : Fin (2 ^ N)}
    (hx : x = x') (hy : y = y') (h : x < y) (h' : x' < y') :
    firstDiff h = firstDiff h' := by
  subst hx
  subst hy
  rfl

private lemma firstDiff_chain_of_strictMono {N m : ℕ} (g : Fin (m + 1) ↪o Fin (2 ^ N))
    (hmono : StrictMono (fun i : Fin m ↦ firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := i)))))
    {a b : Fin (m + 1)} (hab : a < b) :
    firstDiff (g.strictMono hab) =
      firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨a.val, by
        have := Fin.lt_def.mp hab; have := b.isLt; omega⟩))) := by
  suffices ∀ (s : ℕ) (a b : Fin (m + 1)) (hab : a < b),
      b.val - a.val = s →
      firstDiff (g.strictMono hab) =
        firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨a.val, by
          have := Fin.lt_def.mp hab; have := b.isLt; omega⟩))) from
    this (b.val - a.val) a b hab rfl
  intro s
  induction s with
  | zero =>
    intro a b hab hs
    have := Fin.lt_def.mp hab; omega
  | succ s ih =>
    intro a b hab hs
    have ha_lt_m : a.val < m := by have := Fin.lt_def.mp hab; have := b.isLt; omega
    rcases s with _ | s'
    · have ha_eq : a = (⟨a.val, ha_lt_m⟩ : Fin m).castSucc := Fin.ext rfl
      have hb_eq : b = (⟨a.val, ha_lt_m⟩ : Fin m).succ :=
        Fin.ext (by simp only [Fin.val_succ]; have := Fin.lt_def.mp hab; omega)
      exact firstDiff_congr (congr_arg g ha_eq) (congr_arg g hb_eq) _ _
    · let mid : Fin (m + 1) := ⟨a.val + 1, by omega⟩
      have ham : a < mid := Fin.lt_def.mpr (by dsimp [mid]; omega)
      have hmb : mid < b := Fin.lt_def.mpr (by dsimp [mid]; omega)
      have ha_eq : a = (⟨a.val, ha_lt_m⟩ : Fin m).castSucc := Fin.ext rfl
      have hmid_eq : mid = (⟨a.val, ha_lt_m⟩ : Fin m).succ := Fin.ext rfl
      have heq1 : firstDiff (g.strictMono ham) =
          firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨a.val, ha_lt_m⟩))) :=
        firstDiff_congr (congr_arg g ha_eq) (congr_arg g hmid_eq) _ _
      have heq2 := ih mid b hmb (by change b.val - (a.val + 1) = s' + 1; omega)
      have htr := firstDiff_trans_eq_min (g.strictMono ham) (g.strictMono hmb)
      have hirr : firstDiff (g.strictMono hab) =
          firstDiff ((g.strictMono ham).trans (g.strictMono hmb)) := rfl
      rw [hirr, htr, heq1, heq2]
      have hlt_α : firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨a.val, ha_lt_m⟩))) <
          firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨mid.val, by
            have := Fin.lt_def.mp hmb; have := b.isLt; omega⟩))) :=
        hmono (Fin.lt_def.mpr (by dsimp [mid]; omega))
      exact min_eq_left hlt_α.le

private lemma firstDiff_chain_of_strictAnti {N m : ℕ} (g : Fin (m + 1) ↪o Fin (2 ^ N))
    (hanti : StrictAnti (fun i : Fin m ↦ firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := i)))))
    {a b : Fin (m + 1)} (hab : a < b) :
    firstDiff (g.strictMono hab) =
      firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨b.val - 1, by
        have := Fin.lt_def.mp hab; have := b.isLt; omega⟩))) := by
  suffices ∀ (s : ℕ) (a b : Fin (m + 1)) (hab : a < b),
      b.val - a.val = s →
      firstDiff (g.strictMono hab) =
        firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨b.val - 1, by
          have := Fin.lt_def.mp hab; have := b.isLt; omega⟩))) from
    this (b.val - a.val) a b hab rfl
  intro s
  induction s with
  | zero =>
    intro a b hab hs
    have := Fin.lt_def.mp hab; omega
  | succ s ih =>
    intro a b hab hs
    have hb_pos : 1 ≤ b.val := by have := Fin.lt_def.mp hab; omega
    have hb_pred_lt : b.val - 1 < m := by have := b.isLt; omega
    rcases s with _ | s'
    · have ha_eq : a = (⟨b.val - 1, hb_pred_lt⟩ : Fin m).castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; have := Fin.lt_def.mp hab; omega)
      have hb_eq : b = (⟨b.val - 1, hb_pred_lt⟩ : Fin m).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      exact firstDiff_congr (congr_arg g ha_eq) (congr_arg g hb_eq) _ _
    · let mid : Fin (m + 1) := ⟨b.val - 1, by omega⟩
      have ham : a < mid := Fin.lt_def.mpr (by dsimp [mid]; have := Fin.lt_def.mp hab; omega)
      have hmb : mid < b := Fin.lt_def.mpr (by dsimp [mid]; omega)
      have heq1 := ih a mid ham (by change (b.val - 1) - a.val = s' + 1; omega)
      have hmid_eq : mid = (⟨b.val - 1, hb_pred_lt⟩ : Fin m).castSucc := Fin.ext rfl
      have hb_eq : b = (⟨b.val - 1, hb_pred_lt⟩ : Fin m).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      have heq2 : firstDiff (g.strictMono hmb) =
          firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨b.val - 1, hb_pred_lt⟩))) :=
        firstDiff_congr (congr_arg g hmid_eq) (congr_arg g hb_eq) _ _
      have htr := firstDiff_trans_eq_min (g.strictMono ham) (g.strictMono hmb)
      have hirr : firstDiff (g.strictMono hab) =
          firstDiff ((g.strictMono ham).trans (g.strictMono hmb)) := rfl
      rw [hirr, htr, heq1, heq2]
      have hlt_α : firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨b.val - 1, hb_pred_lt⟩))) <
          firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := ⟨mid.val - 1, by
            have := Fin.lt_def.mp ham; omega⟩))) :=
        hanti (Fin.lt_def.mpr (by dsimp [mid]; have := Fin.lt_def.mp ham; omega))
      exact min_eq_right hlt_α.le

/-! ### Multi-Scale Stepping-Up Point Sequence and Moment-Curve Perturbation -/

private noncomputable def liftOneVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cases 1 (fun k : Fin d ↦ w k))

private noncomputable def stepPoint {d N : ℕ} (Q : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : Fin (2 ^ N)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ r : Fin N, ((bitAt x r : ℝ) * t ^ (r.val + 1)) • liftOneVec (Q r)

private noncomputable def scaledStepMat {d N j : ℕ} (Q : Fin N → EuclideanSpace ℝ (Fin d))
    (hjd : j ≤ d + 1) (x : Fin (j + 1) → Fin (2 ^ N)) (hx : StrictMono x) (t : ℝ) :
    Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun p c : Fin j ↦
    let δp := firstDiff (hx (Fin.castSucc_lt_succ (i := p)))
    coordPrefixProj hjd (liftOneVec (Q δp)) c +
      ∑ r ∈ Finset.univ.filter (δp < ·),
        ((bitAt (x p.succ) r : ℝ) - (bitAt (x p.castSucc) r : ℝ)) *
          t ^ (r.val - δp.val) * coordPrefixProj hjd (liftOneVec (Q r)) c

private lemma continuous_scaledStepMat_det {d N j : ℕ} (Q : Fin N → EuclideanSpace ℝ (Fin d))
    (hjd : j ≤ d + 1) (x : Fin (j + 1) → Fin (2 ^ N)) (hx : StrictMono x) :
    Continuous (fun t : ℝ ↦ (scaledStepMat Q hjd x hx t).det) := by
  refine Continuous.matrix_det (continuous_matrix fun p c ↦ ?_)
  dsimp [scaledStepMat]
  fun_prop

private lemma orientationDet_stepPoint_eq {d N j : ℕ} (Q : Fin N → EuclideanSpace ℝ (Fin d))
    (hjd : j ≤ d + 1) (x : Fin (j + 1) → Fin (2 ^ N)) (hx : StrictMono x) (t : ℝ) :
    orientationDet (fun i : Fin (j + 1) ↦ coordPrefixProj hjd (stepPoint Q t (x i))) =
      (∏ p : Fin j, t ^ ((firstDiff (hx (Fin.castSucc_lt_succ (i := p)))).val + 1)) *
        (scaledStepMat Q hjd x hx t).det := by
  rw [orientationDet_eq_det_adj_sub]
  have hmat : (Matrix.of fun p c : Fin j ↦
      coordPrefixProj hjd (stepPoint Q t (x p.succ)) c -
        coordPrefixProj hjd (stepPoint Q t (x p.castSucc)) c) =
      Matrix.diagonal
        (fun p : Fin j ↦ t ^ ((firstDiff (hx (Fin.castSucc_lt_succ (i := p)))).val + 1)) *
        scaledStepMat Q hjd x hx t := by
    ext p c
    rw [Matrix.of_apply, Matrix.diagonal_mul]
    set δp := firstDiff (hx (Fin.castSucc_lt_succ (i := p)))
    have hcoord : ∀ y : Fin (2 ^ N),
        coordPrefixProj hjd (stepPoint Q t y) c =
          ∑ r : Fin N, (bitAt y r : ℝ) * t ^ (r.val + 1) *
            coordPrefixProj hjd (liftOneVec (Q r)) c := by
      intro y
      simp only [coordPrefixProj_apply, stepPoint, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hcoord, hcoord, ← Finset.sum_sub_distrib]
    dsimp [scaledStepMat]
    change ∑ r : Fin N,
        ((bitAt (x p.succ) r : ℝ) * t ^ (r.val + 1) * coordPrefixProj hjd (liftOneVec (Q r)) c -
          (bitAt (x p.castSucc) r : ℝ) * t ^ (r.val + 1) *
            coordPrefixProj hjd (liftOneVec (Q r)) c) =
      t ^ (δp.val + 1) *
        (coordPrefixProj hjd (liftOneVec (Q δp)) c +
          ∑ r ∈ Finset.univ.filter (δp < ·),
            ((bitAt (x p.succ) r : ℝ) - (bitAt (x p.castSucc) r : ℝ)) *
              t ^ (r.val - δp.val) * coordPrefixProj hjd (liftOneVec (Q r)) c)
    rw [mul_add, Finset.mul_sum]
    have hpart : (Finset.univ : Finset (Fin N)) =
        insert δp (Finset.univ.filter (δp < ·) ∪ Finset.univ.filter (· < δp)) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy r δp with hlt | rfl | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hgt)
    have hnot_mem : δp ∉ Finset.univ.filter (δp < ·) ∪ Finset.univ.filter (· < δp) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter (δp < ·)) (Finset.univ.filter (· < δp)) :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦
        lt_asymm (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr2).2
    conv_lhs => rw [hpart, Finset.sum_insert hnot_mem, Finset.sum_union hdisj]
    have hlt_zero : ∑ r ∈ Finset.univ.filter (· < δp),
        ((bitAt (x p.succ) r : ℝ) * t ^ (r.val + 1) * coordPrefixProj hjd (liftOneVec (Q r)) c -
          (bitAt (x p.castSucc) r : ℝ) * t ^ (r.val + 1) *
            coordPrefixProj hjd (liftOneVec (Q r)) c) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have heq := bitAt_eq_of_lt_firstDiff (hx (Fin.castSucc_lt_succ (i := p)))
        (Finset.mem_filter.mp hr).2
      rw [heq, sub_self]
    rw [hlt_zero, add_zero]
    congr 1
    · have hb := bitAt_firstDiff_zero_and_one (hx (Fin.castSucc_lt_succ (i := p)))
      change (bitAt (x p.succ) δp : ℝ) * _ * _ - (bitAt (x p.castSucc) δp : ℝ) * _ * _ = _
      rw [hb.1, hb.2]
      simp
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hgt : δp.val < r.val := Fin.lt_def.mp (Finset.mem_filter.mp hr).2
      have hpow : t ^ (δp.val + 1) * t ^ (r.val - δp.val) = t ^ (r.val + 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc ((bitAt (x p.succ) r : ℝ) * t ^ (r.val + 1) *
              coordPrefixProj hjd (liftOneVec (Q r)) c -
            (bitAt (x p.castSucc) r : ℝ) * t ^ (r.val + 1) *
              coordPrefixProj hjd (liftOneVec (Q r)) c)
          = ((bitAt (x p.succ) r : ℝ) - (bitAt (x p.castSucc) r : ℝ)) * t ^ (r.val + 1) *
              coordPrefixProj hjd (liftOneVec (Q r)) c := by ring
        _ = ((bitAt (x p.succ) r : ℝ) - (bitAt (x p.castSucc) r : ℝ)) *
              (t ^ (δp.val + 1) * t ^ (r.val - δp.val)) *
              coordPrefixProj hjd (liftOneVec (Q r)) c := by rw [hpow]
        _ = t ^ (δp.val + 1) * (((bitAt (x p.succ) r : ℝ) - (bitAt (x p.castSucc) r : ℝ)) *
              t ^ (r.val - δp.val) * coordPrefixProj hjd (liftOneVec (Q r)) c) := by ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

private lemma scaledStepMat_zero_fin_one {d N : ℕ} (Q : Fin N → EuclideanSpace ℝ (Fin d))
    (h1 : 1 ≤ d + 1) (x : Fin 2 → Fin (2 ^ N)) (hx : StrictMono x) :
    (scaledStepMat Q h1 x hx 0).det = 1 := by
  rw [Matrix.det_fin_one, scaledStepMat, Matrix.of_apply]
  have hsum : ∑ r ∈ Finset.univ.filter
      (firstDiff (hx (Fin.castSucc_lt_succ (i := (0 : Fin 1)))) < ·),
      ((bitAt (x ((0 : Fin 1).succ)) r : ℝ) - (bitAt (x ((0 : Fin 1).castSucc)) r : ℝ)) *
        (0 : ℝ) ^ (r.val - (firstDiff (hx (Fin.castSucc_lt_succ (i := (0 : Fin 1))))).val) *
        coordPrefixProj h1 (liftOneVec (Q r)) 0 = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hgt : (firstDiff (hx (Fin.castSucc_lt_succ (i := (0 : Fin 1))))).val < r.val :=
      Fin.lt_def.mp (Finset.mem_filter.mp hr).2
    rw [zero_pow (by omega)]
    ring
  dsimp only
  rw [hsum, add_zero]
  rfl

private lemma scaledStepMat_zero_succ {d N j' : ℕ} (Q : Fin N → EuclideanSpace ℝ (Fin d))
    (hj'd : j' ≤ d) (hjd : j' + 1 ≤ d + 1)
    (x : Fin (j' + 2) → Fin (2 ^ N)) (hx : StrictMono x) :
    (scaledStepMat Q hjd x hx 0).det =
      orientationDet (fun p : Fin (j' + 1) ↦
        coordPrefixProj hj'd (Q (firstDiff (hx (Fin.castSucc_lt_succ (i := p)))))) := by
  rw [orientationDet_def]
  congr 1
  ext p c
  rw [scaledStepMat, Matrix.of_apply]
  have hsum : ∑ r ∈ Finset.univ.filter (firstDiff (hx (Fin.castSucc_lt_succ (i := p))) < ·),
      ((bitAt (x p.succ) r : ℝ) - (bitAt (x p.castSucc) r : ℝ)) *
        (0 : ℝ) ^ (r.val - (firstDiff (hx (Fin.castSucc_lt_succ (i := p)))).val) *
        coordPrefixProj hjd (liftOneVec (Q r)) c = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hgt : (firstDiff (hx (Fin.castSucc_lt_succ (i := p)))).val < r.val :=
      Fin.lt_def.mp (Finset.mem_filter.mp hr).2
    rw [zero_pow (by omega)]
    ring
  dsimp only
  rw [hsum, add_zero]
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨k, rfl⟩ <;> rfl

/-! ### Algebraic Moment-Curve Perturbation Preserving Nonzero Prefix Orientations -/

private lemma exists_superInGeneralPosition_preserving_signs {d M : ℕ}
    (hM : d + 1 ≤ M)
    (P₀ : Fin M → EuclideanSpace ℝ (Fin d)) :
    ∃ P : Fin M → EuclideanSpace ℝ (Fin d),
      IsSuperInGeneralPosition P ∧
      ∀ (j : ℕ) (_ : 1 ≤ j) (hjd : j ≤ d) (f : Fin (j + 1) ↪o Fin M),
        orientationDet ((coordPrefixProj hjd ∘ P₀) ∘ f) ≠ 0 →
        0 < orientationDet ((coordPrefixProj hjd ∘ P) ∘ f) *
          orientationDet ((coordPrefixProj hjd ∘ P₀) ∘ f) := by
  let P_fam (s : ℝ) (i : Fin M) : EuclideanSpace ℝ (Fin d) :=
    P₀ i + s • EuclideanSpace.momentCurve d (i.val : ℝ)
  let Idx := Σ j : Fin (d + 1), Fin (j.val + 1) → Fin M
  let Good (idx : Idx) : Prop :=
    1 ≤ idx.1.val ∧ StrictMono idx.2 ∧
      orientationDet (fun r ↦ coordPrefixProj (Nat.le_of_lt_succ idx.1.isLt) (P₀ (idx.2 r))) ≠ 0
  let F_sign (idx : Idx) (s : ℝ) : ℝ :=
    orientationDet (fun r ↦ coordPrefixProj (Nat.le_of_lt_succ idx.1.isLt) (P_fam s (idx.2 r))) *
      orientationDet (fun r ↦ coordPrefixProj (Nat.le_of_lt_succ idx.1.isLt) (P₀ (idx.2 r)))
  have hF_cont : ∀ idx, Good idx → Continuous (F_sign idx) := by
    intro idx _
    dsimp [F_sign]
    refine Continuous.mul ?_ continuous_const
    simp_rw [orientationDet_def]
    refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨k, rfl⟩
    · exact continuous_const
    · change Continuous (fun s : ℝ ↦
        (P₀ (idx.2 r) + s • EuclideanSpace.momentCurve d ((idx.2 r).val : ℝ))
          (Fin.castLE (Nat.le_of_lt_succ idx.1.isLt) k))
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
  have hF_zero : ∀ idx, Good idx → 0 < F_sign idx 0 := by
    intro idx ⟨_, _, hne⟩
    have hp0 : P_fam 0 = P₀ := by funext i; simp [P_fam]
    dsimp [F_sign]
    rw [hp0]
    exact mul_self_pos.mpr hne
  obtain ⟨δ_s, hδ_pos, hδ_spec⟩ :=
    exists_radius_forall_pos_of_continuous Good F_sign hF_cont hF_zero
  let N_mat (idx : Idx) : Matrix (Fin idx.1.val) (Fin idx.1.val) (Polynomial ℝ) :=
    Matrix.of fun r c : Fin idx.1.val ↦
      Polynomial.C (EuclideanSpace.momentCurve idx.1.val ((idx.2 r.succ).val : ℝ) c -
          EuclideanSpace.momentCurve idx.1.val ((idx.2 0).val : ℝ) c) +
        Polynomial.X *
          Polynomial.C
            (coordPrefixProj (Nat.le_of_lt_succ idx.1.isLt) (P₀ (idx.2 r.succ)) c -
              coordPrefixProj (Nat.le_of_lt_succ idx.1.isLt) (P₀ (idx.2 0)) c)
  let N_poly (idx : Idx) : Polynomial ℝ := (N_mat idx).det
  have hN_poly_ne : ∀ idx : Idx, StrictMono idx.2 → N_poly idx ≠ 0 := by
    intro idx hmono hzero
    have hmc_mono : StrictMono (fun r : Fin (idx.1.val + 1) ↦ ((idx.2 r).val : ℝ)) :=
      fun a b hab ↦ Nat.cast_lt.mpr (hmono hab)
    have hmc_pos : 0 < orientationDet
        (EuclideanSpace.momentCurve idx.1.val ∘
          fun r : Fin (idx.1.val + 1) ↦ ((idx.2 r).val : ℝ)) :=
      momentCurve_isPositivelyOriented hmc_mono (OrderIso.refl _).toOrderEmbedding
    have heval0 : (N_poly idx).eval 0 =
        orientationDet
          (EuclideanSpace.momentCurve idx.1.val ∘
            fun r : Fin (idx.1.val + 1) ↦ ((idx.2 r).val : ℝ)) := by
      change (Polynomial.evalRingHom (0 : ℝ)) (N_mat idx).det = _
      rw [(Polynomial.evalRingHom (0 : ℝ)).map_det, orientationDet_eq_det_sub]
      congr 1
      ext r c
      simp [N_mat, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hzero, Polynomial.eval_zero] at heval0
    linarith
  classical
  let BadW : Finset ℝ :=
    Finset.univ.biUnion fun idx : Idx ↦
      if StrictMono idx.2 then (N_poly idx).roots.toFinset else ∅
  let W_bound : ℝ := 1 + ∑ w ∈ BadW, |w|
  have hW_pos : 0 < W_bound := by
    have : 0 ≤ ∑ w ∈ BadW, |w| := Finset.sum_nonneg fun w _ ↦ abs_nonneg w
    dsimp [W_bound]; linarith
  let s : ℝ := min (δ_s / 2) (1 / (W_bound + 1))
  have hs_pos : 0 < s := by positivity
  have hs_lt_δ : s < δ_s := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hsinv_not_mem : s⁻¹ ∉ BadW := by
    intro hmem
    have hs_le : s ≤ 1 / (W_bound + 1) := min_le_right _ _
    have hW1_pos : 0 < W_bound + 1 := by linarith
    have hW_le_sinv : W_bound + 1 ≤ s⁻¹ := by
      rw [le_inv_comm₀ hW1_pos hs_pos]
      simpa [one_div] using hs_le
    have hw_le_sum : |s⁻¹| ≤ ∑ w ∈ BadW, |w| :=
      Finset.single_le_sum (fun w _ ↦ abs_nonneg w) hmem
    have hle_abs := le_abs_self s⁻¹
    dsimp [W_bound] at hW_le_sinv
    linarith
  refine ⟨P_fam s, ?_, ?_⟩
  · intro j _hj1 hjd
    rw [inGeneralPosition_iff_orientationDet_ne_zero ((Nat.add_le_add_right hjd 1).trans hM)]
    intro f hf_zero
    let idx : Idx := ⟨⟨j, Nat.lt_succ_of_le hjd⟩, f⟩
    have hpoly_eval : s ^ j * (N_poly idx).eval s⁻¹ =
        orientationDet ((coordPrefixProj hjd ∘ P_fam s) ∘ f) := by
      change s ^ j * (Polynomial.evalRingHom s⁻¹) (N_mat idx).det = _
      rw [(Polynomial.evalRingHom s⁻¹).map_det, orientationDet_eq_det_sub]
      have hsmul_det : (s • (Polynomial.evalRingHom s⁻¹).mapMatrix (N_mat idx)).det =
          s ^ j * ((Polynomial.evalRingHom s⁻¹).mapMatrix (N_mat idx)).det := by
        rw [Matrix.det_smul, Fintype.card_fin]
      rw [← hsmul_det]
      congr 1
      ext r c
      simp only [N_mat, idx, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul, Function.comp_apply,
        coordPrefixProj_apply, P_fam, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, EuclideanSpace.momentCurve_apply, Fin.val_castLE]
      have hs_ne : s ≠ 0 := hs_pos.ne'
      field_simp
      ring
    rw [hf_zero] at hpoly_eval
    have heval_zero : (N_poly idx).eval s⁻¹ = 0 :=
      (mul_eq_zero.mp hpoly_eval).resolve_left (pow_ne_zero _ hs_pos.ne')
    have hmem_bad : s⁻¹ ∈ BadW := by
      rw [Finset.mem_biUnion]
      refine ⟨idx, Finset.mem_univ idx, ?_⟩
      simp only [idx, f.strictMono, ↓reduceIte, Multiset.mem_toFinset,
        Polynomial.mem_roots (hN_poly_ne idx f.strictMono), Polynomial.IsRoot.def]
      exact heval_zero
    exact hsinv_not_mem hmem_bad
  · intro j hj1 hjd f hne
    let idx : Idx := ⟨⟨j, Nat.lt_succ_of_le hjd⟩, f⟩
    exact hδ_spec s hs_pos.le hs_lt_δ idx ⟨hj1, f.strictMono, hne⟩

/-! ### Main Stepping-Up Construction Theorem -/

private lemma strictMono_fin_of_lt_succ {m : ℕ} {β : Type*} [Preorder β] {f : Fin m → β}
    (h : ∀ (k : ℕ) (hk : k + 1 < m), f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩) :
    StrictMono f := by
  intro a b hab
  obtain ⟨t, ht⟩ : ∃ t : ℕ, b.val = a.val + t + 1 := ⟨b.val - a.val - 1, by omega⟩
  have hgen : ∀ (t : ℕ) (ht_lt : a.val + t + 1 < m), f a < f ⟨a.val + t + 1, ht_lt⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht_lt
      simpa only [Nat.add_zero] using h a.val ht_lt
    | succ t ih =>
      intro ht_lt
      exact (ih (by omega)).trans (h (a.val + t + 1) ht_lt)
  have hb_eq : (⟨a.val + t + 1, ht ▸ b.isLt⟩ : Fin m) = b := Fin.ext ht.symm
  exact hb_eq ▸ hgen t (ht ▸ b.isLt)

private theorem exists_steppingUp_point_config {d N : ℕ} (hN_ge : d + 1 ≤ N)
    (Q : Fin N → EuclideanSpace ℝ (Fin d)) (hQ_sgp : IsSuperInGeneralPosition Q) :
    ∃ P : Fin (2 ^ N) → EuclideanSpace ℝ (Fin (d + 1)),
      IsSuperInGeneralPosition P ∧
      StrictMono (fun i : Fin (2 ^ N) ↦ P i 0) ∧
      ∀ {j' : ℕ}, 1 ≤ j' → ∀ (hj'd : j' ≤ d) (hjd : j' + 1 ≤ d + 1)
        (f : Fin (j' + 2) ↪o Fin (2 ^ N)),
        Function.Injective (fun p : Fin (j' + 1) ↦
          firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))) →
        0 < orientationDet ((coordPrefixProj hjd ∘ P) ∘ f) *
          orientationDet (fun p : Fin (j' + 1) ↦ coordPrefixProj hj'd
            (Q (firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))))) := by
  have h2N_ge : (d + 1) + 1 ≤ 2 ^ N := by
    have := Nat.lt_two_pow_self (n := N)
    omega
  -- Step 1: Choose t0 > 0 preserving all nonzero t = 0 rescaled determinants
  let StepIdx := Σ j' : Fin (d + 1), { x : Fin (j'.val + 2) → Fin (2 ^ N) // StrictMono x }
  let StepGood (sidx : StepIdx) : Prop :=
    (scaledStepMat Q (Nat.succ_le_of_lt sidx.1.isLt) sidx.2.1 sidx.2.2 0).det ≠ 0
  let StepF (sidx : StepIdx) (t : ℝ) : ℝ :=
    (scaledStepMat Q (Nat.succ_le_of_lt sidx.1.isLt) sidx.2.1 sidx.2.2 t).det *
      (scaledStepMat Q (Nat.succ_le_of_lt sidx.1.isLt) sidx.2.1 sidx.2.2 0).det
  have hStep_cont : ∀ sidx, StepGood sidx → Continuous (StepF sidx) := fun sidx _ ↦
    (continuous_scaledStepMat_det Q _ sidx.2.1 sidx.2.2).mul continuous_const
  have hStep_zero : ∀ sidx, StepGood sidx → 0 < StepF sidx 0 := fun sidx hne ↦
    mul_self_pos.mpr hne
  obtain ⟨δ_t, hδt_pos, hδt_spec⟩ :=
    exists_radius_forall_pos_of_continuous StepGood StepF hStep_cont hStep_zero
  let t0 : ℝ := δ_t / 2
  have ht0_pos : 0 < t0 := half_pos hδt_pos
  have ht0_lt : t0 < δ_t := half_lt_self hδt_pos
  -- Step 2: Perturb stepPoint Q t0 along momentCurve to IsSuperInGeneralPosition
  obtain ⟨P, hP_sgp, hP_signs⟩ :=
    exists_superInGeneralPosition_preserving_signs h2N_ge (stepPoint Q t0)
  -- Helper 1: P i 0 is strictly increasing (from j = 1)
  have hP_mono : StrictMono (fun i : Fin (2 ^ N) ↦ P i 0) := by
    intro a b hab
    let f : Fin 2 ↪o Fin (2 ^ N) :=
      OrderEmbedding.ofStrictMono ![a, b] (by
        refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
        fin_cases r
        exact hab)
    have h0_lt : 0 < d + 1 := Nat.succ_pos d
    have h1_le : 1 ≤ d + 1 := Nat.succ_le_of_lt h0_lt
    have h0_one : (scaledStepMat Q h1_le f f.strictMono 0).det = 1 :=
      scaledStepMat_zero_fin_one Q h1_le f f.strictMono
    have hgood0 : StepGood ⟨⟨0, h0_lt⟩, ⟨f, f.strictMono⟩⟩ := by
      dsimp only [StepGood]
      rw [h0_one]
      exact one_ne_zero
    have hStep_pos := hδt_spec t0 ht0_pos.le ht0_lt ⟨⟨0, h0_lt⟩, ⟨f, f.strictMono⟩⟩ hgood0
    dsimp only [StepF] at hStep_pos
    rw [h0_one, mul_one] at hStep_pos
    have hprod_pos : 0 < ∏ p : Fin 1,
        t0 ^ ((firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))).val + 1) :=
      Finset.prod_pos fun p _ ↦ pow_pos ht0_pos _
    have hP0_pos : 0 < orientationDet ((coordPrefixProj h1_le ∘ stepPoint Q t0) ∘ f) := by
      change 0 < orientationDet (fun i ↦ coordPrefixProj h1_le (stepPoint Q t0 (f i)))
      rw [orientationDet_stepPoint_eq Q h1_le f f.strictMono t0]
      exact mul_pos hprod_pos hStep_pos
    have hP_mul := hP_signs 1 le_rfl h1_le f hP0_pos.ne'
    have hP_det_pos : 0 < orientationDet ((coordPrefixProj h1_le ∘ P) ∘ f) :=
      pos_of_mul_pos_left hP_mul hP0_pos.le
    rw [orientationDet_fin_one] at hP_det_pos
    have hf0 : ((coordPrefixProj h1_le ∘ P) ∘ f) 0 0 = P a 0 := rfl
    have hf1 : ((coordPrefixProj h1_le ∘ P) ∘ f) 1 0 = P b 0 := rfl
    rw [hf0, hf1] at hP_det_pos
    linarith
  -- Helper 2: Sign transfer for j' + 1 ≥ 2 when firstDiff tuple is injective
  refine ⟨P, hP_sgp, hP_mono, fun {j'} hj'1 hj'd hjd f hδ_inj ↦ ?_⟩
  have hgp : EuclideanSpace.InGeneralPosition (fun p : Fin (j' + 1) ↦ coordPrefixProj hj'd
      (Q (firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))))) :=
    (hQ_sgp j' hj'1 hj'd).comp_injective hδ_inj
  have hQ_det_ne : orientationDet (fun p : Fin (j' + 1) ↦ coordPrefixProj hj'd
      (Q (firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))))) ≠ 0 :=
    InGeneralPosition.orientationDet_ne_zero hgp (OrderIso.refl (Fin (j' + 1))).toOrderEmbedding
  have hlt : j' < d + 1 := Nat.lt_succ_of_le hj'd
  have hjd' : j' + 1 ≤ d + 1 := Nat.succ_le_of_lt hlt
  have h0_eq : (scaledStepMat Q hjd' f f.strictMono 0).det =
      orientationDet (fun p : Fin (j' + 1) ↦ coordPrefixProj hj'd
        (Q (firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))))) :=
    scaledStepMat_zero_succ Q hj'd hjd' f f.strictMono
  have hgood : StepGood ⟨⟨j', hlt⟩, ⟨f, f.strictMono⟩⟩ := by
    dsimp only [StepGood]
    rw [h0_eq]
    exact hQ_det_ne
  have hStep_pos := hδt_spec t0 ht0_pos.le ht0_lt ⟨⟨j', hlt⟩, ⟨f, f.strictMono⟩⟩ hgood
  dsimp only [StepF] at hStep_pos
  rw [h0_eq] at hStep_pos
  have hprod_pos : 0 < ∏ p : Fin (j' + 1),
      t0 ^ ((firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))).val + 1) :=
    Finset.prod_pos fun p _ ↦ pow_pos ht0_pos _
  have hP0_eq : orientationDet ((coordPrefixProj hjd ∘ stepPoint Q t0) ∘ f) =
      (∏ p : Fin (j' + 1),
        t0 ^ ((firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))).val + 1)) *
          (scaledStepMat Q hjd f f.strictMono t0).det :=
    orientationDet_stepPoint_eq Q hjd f f.strictMono t0
  have hP0_Q_pos : 0 < orientationDet ((coordPrefixProj hjd ∘ stepPoint Q t0) ∘ f) *
      orientationDet (fun p : Fin (j' + 1) ↦ coordPrefixProj hj'd
        (Q (firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p)))))) := by
    rw [hP0_eq, mul_assoc]
    exact mul_pos hprod_pos hStep_pos
  have hP0_ne : orientationDet ((coordPrefixProj hjd ∘ stepPoint Q t0) ∘ f) ≠ 0 :=
    fun h0 ↦ (by rw [h0, zero_mul] at hP0_Q_pos; exact lt_irrefl 0 hP0_Q_pos)
  have hP_P0_pos := hP_signs (j' + 1) (by omega) hjd f hP0_ne
  have hprod2 := mul_pos hP_P0_pos hP0_Q_pos
  have hsq_pos : 0 < orientationDet ((coordPrefixProj hjd ∘ stepPoint Q t0) ∘ f) ^ 2 :=
    sq_pos_of_ne_zero hP0_ne
  have hident :
      (orientationDet ((coordPrefixProj hjd ∘ P) ∘ f) *
          orientationDet ((coordPrefixProj hjd ∘ stepPoint Q t0) ∘ f)) *
        (orientationDet ((coordPrefixProj hjd ∘ stepPoint Q t0) ∘ f) *
          orientationDet (fun p : Fin (j' + 1) ↦ coordPrefixProj hj'd
            (Q (firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p))))))) =
      orientationDet ((coordPrefixProj hjd ∘ stepPoint Q t0) ∘ f) ^ 2 *
        (orientationDet ((coordPrefixProj hjd ∘ P) ∘ f) *
          orientationDet (fun p : Fin (j' + 1) ↦ coordPrefixProj hj'd
            (Q (firstDiff (f.strictMono (Fin.castSucc_lt_succ (i := p))))))) := by
    ring
  rw [hident] at hprod2
  exact pos_of_mul_pos_right hprod2 hsq_pos.le

/-- **Multi-Scale Lexicographic Stepping-Up Theorem**: for every dimension `d ≥ 1` and target size
`m ≥ d + 2`, there exists a sequence `P : Fin (natExpTower d (m - d)) → EuclideanSpace ℝ (Fin d)`
in `IsSuperInGeneralPosition` whose coordinate `0` is strictly increasing and which admits no
order-embedded `m`-element subsequence satisfying `IsSuperOrderTypeHomogeneous`. -/
theorem exists_isSuperInGeneralPosition_not_superOrderTypeHomogeneous {d : ℕ} (hd : 1 ≤ d) :
    ∀ {m : ℕ}, d + 2 ≤ m →
      ∃ P : Fin (natExpTower d (m - d)) → EuclideanSpace ℝ (Fin d),
        IsSuperInGeneralPosition P ∧
        StrictMono (fun i ↦ P i ⟨0, hd⟩) ∧
        ∀ g : Fin m ↪o Fin (natExpTower d (m - d)), ¬ IsSuperOrderTypeHomogeneous (P ∘ g) := by
  rcases d with _ | k
  · omega
  revert hd
  induction k with
  | zero =>
    intro _ m hm
    rw [natExpTower]
    let M : ℕ := m - 1
    change ∃ P : Fin M → EuclideanSpace ℝ (Fin 1),
      IsSuperInGeneralPosition P ∧ StrictMono (fun i ↦ P i 0) ∧
      ∀ g : Fin m ↪o Fin M, ¬ IsSuperOrderTypeHomogeneous (P ∘ g)
    let P : Fin M → EuclideanSpace ℝ (Fin 1) := fun i ↦ EuclideanSpace.momentCurve 1 (i.val : ℝ)
    have hP_pos : IsPositivelyOriented P :=
      momentCurve_isPositivelyOriented (fun a b h ↦ Nat.cast_lt.mpr h)
    have hP_sgp : IsSuperInGeneralPosition P := by
      intro j hj1 hjd
      rcases j with _ | _ | _
      · omega
      · have heq : coordPrefixProj hjd ∘ P = P := by funext i; exact coordPrefixProj_rfl (P i)
        rw [heq]
        exact hP_pos.isOrderTypeHomogeneous.inGeneralPosition (by omega : 1 + 1 ≤ M)
      · omega
    have hP_mono : StrictMono (fun i : Fin M ↦ P i 0) := by
      intro a b h
      simp only [P, EuclideanSpace.momentCurve_apply, Fin.val_zero, zero_add, pow_one]
      exact Nat.cast_lt.mpr h
    refine ⟨P, hP_sgp, hP_mono, fun g _ ↦ ?_⟩
    have hcard := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_fin, M] at hcard
    omega
  | succ k ih =>
    intro _
    let d : ℕ := k + 1
    intro m hm
    rcases m with _ | m'
    · omega
    rw [natExpTower]
    change ∃ P : Fin (2 ^ natExpTower d ((m' + 1) - (d + 1))) → EuclideanSpace ℝ (Fin (d + 1)),
      IsSuperInGeneralPosition P ∧
      StrictMono (fun i ↦ P i 0) ∧
      ∀ g : Fin (m' + 1) ↪o Fin (2 ^ natExpTower d ((m' + 1) - (d + 1))),
        ¬ IsSuperOrderTypeHomogeneous (P ∘ g)
    have hm'_ge : d + 2 ≤ m' := by omega
    have hsub_eq : (m' + 1) - (d + 1) = m' - d := Nat.succ_sub_succ m' d
    rw [hsub_eq]
    have h_ih := ih (Nat.succ_pos k) hm'_ge
    have hN_ge_raw : d + 1 ≤ natExpTower d (m' - d) :=
      add_one_le_natExpTower (by omega : 1 ≤ d) (by omega)
    generalize natExpTower d (m' - d) = N at h_ih hN_ge_raw ⊢
    obtain ⟨Q, hQ_sgp, hQ_mono, hQ_no⟩ := h_ih
    obtain ⟨P, hP_sgp, hP_mono, hsign_transfer⟩ :=
      exists_steppingUp_point_config hN_ge_raw Q hQ_sgp
    -- Prove no (m' + 1)-subsequence of P is IsSuperOrderTypeHomogeneous
    refine ⟨P, hP_sgp, hP_mono, fun g hg_super ↦ ?_⟩
    let α (i : Fin m') : Fin N := firstDiff (g.strictMono (Fin.castSucc_lt_succ (i := i)))
    have h2_le : 2 ≤ d + 1 := by omega
    have h1_le_d : 1 ≤ d := by omega
    have hg_j2 : IsOrderTypeHomogeneous (coordPrefixProj h2_le ∘ (P ∘ g)) :=
      hg_super 2 (by decide) h2_le
    -- Examine consecutive triples at j = 2 to deduce StrictMono α or StrictAnti α
    have htriple_sign : ∀ (k : ℕ) (hk : k + 1 < m'),
        ∃ e3 : Fin 3 ↪o Fin (m' + 1),
          0 < orientationDet ((coordPrefixProj h2_le ∘ (P ∘ g)) ∘ e3) *
            (Q (α ⟨k + 1, hk⟩) 0 - Q (α ⟨k, Nat.lt_of_succ_lt hk⟩) 0) := by
      intro k hk
      let i0 : Fin m' := ⟨k, Nat.lt_of_succ_lt hk⟩
      let i1 : Fin m' := ⟨k + 1, hk⟩
      let e3 : Fin 3 ↪o Fin (m' + 1) :=
        OrderEmbedding.ofStrictMono
          ![⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩]
          (by
            refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
            fin_cases r <;> (dsimp; simp only [Fin.mk_lt_mk]; omega))
      let f3 : Fin 3 ↪o Fin (2 ^ N) := e3.trans g
      let δ3 : Fin 2 → Fin N := fun p ↦ firstDiff (f3.strictMono (Fin.castSucc_lt_succ (i := p)))
      have hδ0 : δ3 0 = α i0 := rfl
      have hδ1 : δ3 1 = α i1 := rfl
      have hne01 : δ3 0 ≠ δ3 1 :=
        firstDiff_ne_adj (f3.strictMono (by decide : (0 : Fin 3) < 1))
          (f3.strictMono (by decide : (1 : Fin 3) < 2))
      have hδ3_inj : Function.Injective δ3 := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hne01
        · exact absurd hab.symm hne01
        · rfl
      have htr := hsign_transfer le_rfl h1_le_d h2_le f3 hδ3_inj
      have hQ1 : orientationDet (fun p : Fin 2 ↦ coordPrefixProj h1_le_d (Q (δ3 p))) =
          Q (α i1) 0 - Q (α i0) 0 := by
        rw [orientationDet_fin_one, hδ0, hδ1]
        rfl
      rw [hQ1] at htr
      exact ⟨e3, htr⟩
    rcases hg_j2 with hj2_pos | hj2_neg
    · -- Case 1: α is Strictly Increasing
      have hα_mono : StrictMono α := by
        refine strictMono_fin_of_lt_succ fun k hk ↦ ?_
        obtain ⟨e3, htr⟩ := htriple_sign k hk
        have hpos_e3 := hj2_pos e3
        have hQ_sub : 0 < Q (α ⟨k + 1, hk⟩) 0 - Q (α ⟨k, Nat.lt_of_succ_lt hk⟩) 0 :=
          pos_of_mul_pos_right htr hpos_e3.le
        by_contra hnot_lt
        have hle := le_of_not_gt hnot_lt
        have hQ_le : Q (α ⟨k + 1, hk⟩) 0 ≤ Q (α ⟨k, Nat.lt_of_succ_lt hk⟩) 0 :=
          hQ_mono.monotone hle
        linarith
      let hα : Fin m' ↪o Fin N := OrderEmbedding.ofStrictMono α hα_mono
      refine hQ_no hα fun j' hj'1 hj'd ↦ ?_
      have hjd : j' + 1 ≤ d + 1 := Nat.add_le_add_right hj'd 1
      have h_lift : ∀ f : Fin (j' + 1) ↪o Fin m',
          ∃ e : Fin (j' + 2) ↪o Fin (m' + 1),
            0 < orientationDet ((coordPrefixProj hjd ∘ (P ∘ g)) ∘ e) *
              orientationDet ((coordPrefixProj hj'd ∘ (Q ∘ hα)) ∘ f) := by
        intro f
        let e_fn : Fin (j' + 2) → Fin (m' + 1) :=
          Fin.snoc (fun r : Fin (j' + 1) ↦ (f r).castSucc) (Fin.last m')
        have he_mono : StrictMono e_fn := by
          intro a b hab
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
            rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
          · simp only [e_fn, Fin.snoc_castSucc]
            exact Fin.castSucc_lt_castSucc_iff.mpr
              (f.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab))
          · simp only [e_fn, Fin.snoc_castSucc, Fin.snoc_last]
            exact Fin.castSucc_lt_last (f a')
          · exact absurd hab (not_lt_of_gt (Fin.castSucc_lt_last b'))
          · exact absurd hab (lt_irrefl _)
        let e : Fin (j' + 2) ↪o Fin (m' + 1) := OrderEmbedding.ofStrictMono e_fn he_mono
        let f_full : Fin (j' + 2) ↪o Fin (2 ^ N) := e.trans g
        have hδ_eq : ∀ p : Fin (j' + 1),
            firstDiff (f_full.strictMono (Fin.castSucc_lt_succ (i := p))) = α (f p) := by
          intro p
          have hep_lt : e p.castSucc < e p.succ := e.strictMono (Fin.castSucc_lt_succ (i := p))
          have hch := firstDiff_chain_of_strictMono g hα_mono hep_lt
          have hep_cs : (e p.castSucc).val = (f p).val := by
            change (e_fn p.castSucc).val = (f p).val
            simp [e_fn]
          have hfin_eq : (⟨(e p.castSucc).val, by
              have := Fin.lt_def.mp hep_lt; have := (e p.succ).isLt; omega⟩ : Fin m') = f p :=
            Fin.ext hep_cs
          exact hch.trans (by rw [hfin_eq])
        have hδ_inj : Function.Injective
            (fun p : Fin (j' + 1) ↦
              firstDiff (f_full.strictMono (Fin.castSucc_lt_succ (i := p)))) := by
          intro p₁ p₂ hp
          dsimp only at hp
          rw [hδ_eq p₁, hδ_eq p₂] at hp
          exact f.injective (hα_mono.injective hp)
        have htr := hsign_transfer hj'1 hj'd hjd f_full hδ_inj
        have hfun_eq : (fun p : Fin (j' + 1) ↦
            coordPrefixProj hj'd
              (Q (firstDiff (f_full.strictMono (Fin.castSucc_lt_succ (i := p)))))) =
            (coordPrefixProj hj'd ∘ (Q ∘ hα)) ∘ f := by
          funext p
          rw [hδ_eq p]
          rfl
        rw [hfun_eq] at htr
        exact ⟨e, htr⟩
      rcases hg_super (j' + 1) (by omega) hjd with hpos_P | hneg_P
      · refine Or.inl fun f ↦ ?_
        obtain ⟨e, he⟩ := h_lift f
        exact pos_of_mul_pos_right he (hpos_P e).le
      · refine Or.inr fun f ↦ ?_
        obtain ⟨e, he⟩ := h_lift f
        exact neg_of_mul_pos_right he (hneg_P e).le
    · -- Case 2: α is Strictly Decreasing
      have hα_anti : StrictAnti α := by
        refine strictMono_fin_of_lt_succ (f := fun r ↦ OrderDual.toDual (α r)) fun k hk ↦ ?_
        change α ⟨k + 1, hk⟩ < α ⟨k, Nat.lt_of_succ_lt hk⟩
        obtain ⟨e3, htr⟩ := htriple_sign k hk
        have hneg_e3 := hj2_neg e3
        have hQ_sub : Q (α ⟨k + 1, hk⟩) 0 - Q (α ⟨k, Nat.lt_of_succ_lt hk⟩) 0 < 0 :=
          neg_of_mul_pos_right htr hneg_e3.le
        by_contra hnot_lt
        have hle := le_of_not_gt hnot_lt
        have hQ_le : Q (α ⟨k, Nat.lt_of_succ_lt hk⟩) 0 ≤ Q (α ⟨k + 1, hk⟩) 0 :=
          hQ_mono.monotone hle
        linarith
      let β (i : Fin m') : Fin N := α (Fin.rev i)
      have hβ_mono : StrictMono β := fun a b hab ↦ hα_anti (Fin.rev_lt_rev.mpr hab)
      let hβ : Fin m' ↪o Fin N := OrderEmbedding.ofStrictMono β hβ_mono
      refine hQ_no hβ fun j' hj'1 hj'd ↦ ?_
      have hjd : j' + 1 ≤ d + 1 := Nat.add_le_add_right hj'd 1
      let σ : Equiv.Perm (Fin (j' + 1)) :=
        { toFun := Fin.rev
          invFun := Fin.rev
          left_inv := Fin.rev_rev
          right_inv := Fin.rev_rev }
      have h_lift_anti : ∀ f : Fin (j' + 1) ↪o Fin m',
          ∃ e : Fin (j' + 2) ↪o Fin (m' + 1),
            0 < orientationDet ((coordPrefixProj hjd ∘ (P ∘ g)) ∘ e) *
              (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                orientationDet ((coordPrefixProj hj'd ∘ (Q ∘ hβ)) ∘ f)) := by
        intro f
        let f_rev (r : Fin (j' + 1)) : Fin m' := Fin.rev (f (Fin.rev r))
        have hf_rev_mono : StrictMono f_rev :=
          fun a b hab ↦ Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hab))
        let e_fn : Fin (j' + 2) → Fin (m' + 1) :=
          Fin.cases 0 (fun r : Fin (j' + 1) ↦ (f_rev r).succ)
        have he_mono : StrictMono e_fn := by
          intro a b hab
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact absurd hab (lt_irrefl _)
          · exact Fin.succ_pos _
          · exact absurd hab (not_lt_of_gt (Fin.succ_pos _))
          · exact Fin.succ_lt_succ_iff.mpr (hf_rev_mono (Fin.succ_lt_succ_iff.mp hab))
        let e : Fin (j' + 2) ↪o Fin (m' + 1) := OrderEmbedding.ofStrictMono e_fn he_mono
        let f_full : Fin (j' + 2) ↪o Fin (2 ^ N) := e.trans g
        have hδ_eq : ∀ p : Fin (j' + 1),
            firstDiff (f_full.strictMono (Fin.castSucc_lt_succ (i := p))) =
              β (f (Fin.rev p)) := by
          intro p
          have hep_lt : e p.castSucc < e p.succ := e.strictMono (Fin.castSucc_lt_succ (i := p))
          have hch := firstDiff_chain_of_strictAnti g hα_anti hep_lt
          have hep_s : (e p.succ).val - 1 = (f_rev p).val := by
            change (f_rev p).val + 1 - 1 = (f_rev p).val
            omega
          have hfin_eq : (⟨(e p.succ).val - 1, by
              have := Fin.lt_def.mp hep_lt; have := (e p.succ).isLt; omega⟩ : Fin m') = f_rev p :=
            Fin.ext hep_s
          exact hch.trans (by rw [hfin_eq])
        have hδ_inj : Function.Injective
            (fun p : Fin (j' + 1) ↦
              firstDiff (f_full.strictMono (Fin.castSucc_lt_succ (i := p)))) := by
          intro p₁ p₂ hp
          dsimp only at hp
          rw [hδ_eq p₁, hδ_eq p₂] at hp
          exact Fin.rev_injective (f.injective (hβ_mono.injective hp))
        have htr := hsign_transfer hj'1 hj'd hjd f_full hδ_inj
        have hfun_eq : (fun p : Fin (j' + 1) ↦
            coordPrefixProj hj'd
              (Q (firstDiff (f_full.strictMono (Fin.castSucc_lt_succ (i := p)))))) =
            ((coordPrefixProj hj'd ∘ (Q ∘ hβ)) ∘ f) ∘ σ := by
          funext p
          rw [hδ_eq p]
          rfl
        rw [hfun_eq, orientationDet_comp_perm] at htr
        exact ⟨e, htr⟩
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        rcases hg_super (j' + 1) (by omega) hjd with hpos_P | hneg_P
      · refine Or.inl fun f ↦ ?_
        obtain ⟨e, he⟩ := h_lift_anti f
        rw [hs, Units.val_one, Int.cast_one, one_mul] at he
        exact pos_of_mul_pos_right he (hpos_P e).le
      · refine Or.inr fun f ↦ ?_
        obtain ⟨e, he⟩ := h_lift_anti f
        rw [hs, Units.val_one, Int.cast_one, one_mul] at he
        exact neg_of_mul_pos_right he (hneg_P e).le
      · refine Or.inr fun f ↦ ?_
        obtain ⟨e, he⟩ := h_lift_anti f
        rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at he
        have hneg_neg := pos_of_mul_pos_right he (hpos_P e).le
        linarith
      · refine Or.inl fun f ↦ ?_
        obtain ⟨e, he⟩ := h_lift_anti f
        rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at he
        have hneg_pos := neg_of_mul_pos_right he (hneg_P e).le
        linarith

end MultiScaleSteppingUp

end PaperLib.EuclideanSpace
