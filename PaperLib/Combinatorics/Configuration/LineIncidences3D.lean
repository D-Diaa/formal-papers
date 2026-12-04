module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import PaperLib.Combinatorics.Configuration.BezoutLines
public import PaperLib.Combinatorics.Configuration.ElekesSharir
public import PaperLib.Combinatorics.Configuration.QuadricRulings

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Configuration.FlecnodeJets
import PaperLib.Combinatorics.Configuration.PolynomialPartitioning
import PaperLib.Combinatorics.Configuration.SurfaceDecomposition
import PaperLib.Combinatorics.Configuration.SurfaceLines
import PaperLib.Combinatorics.Configuration.SzemerediTrotter

/-!
# Guth–Katz 3D Line-Incidence Bound (`k`-Rich Points Theorem)

Proves the Guth–Katz 3D `k`-rich points theorem for finite families of affine lines in `ℝ³` with at
most `B` lines in any affine plane or doubly-ruled quadric surface:
`|richPoints3D L k| ≤ 10^16 * (|L| * √|L| / k² + |L| * B / k³ + |L| / k)` for all `k ≥ 2`.

The proof proceeds by strong induction on `|L|`, combining:
1. 3D polynomial partitioning (`PaperLib.Combinatorics.Configuration.PolynomialPartitioning`) with a
   Markov light/heavy cell split and 3D Szemerédi–Trotter (`SzemerediTrotter`) on light cells;
2. Square-free irreducible surface decomposition (`SurfaceDecomposition`) into degree-1 planes,
   degree-2 doubly-ruled quadrics (`QuadricRulings`), and degree `≥ 3` surfaces (`SurfaceLines`);
3. A single inductive call on `L_bad ⊆ L` (critical and flecnode lines, with `|L_bad| < |L|`).

## Main definitions

No new public definitions are introduced; the theorem is stated in terms of `richPoints3D`,
`IsAffineLine`, and `IsDoublyRuledQuadric`.

## Main results

- `PaperLib.Configuration.card_richPoints3D_le_of_plane_quadric_bound`: for any finite family `L` of
  affine lines in `ℝ³` with at most `B` lines in any plane or doubly-ruled quadric, and any `k ≥ 2`,
  `|(richPoints3D L k)| ≤ 10^16 * (|L| * √|L| / k² + |L| * B / k³ + |L| / k)`.

## References

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. (2) **181** (2015), no. 1, 155–190, Thm. 2.10, doi:10.4007/annals.2015.181.1.2.
- L. Guth, *Polynomial Methods in Combinatorics*, Univ. Lecture Ser. **64**, AMS, 2016.
-/

public section

namespace PaperLib.Configuration

open Finset

/-! ### Part 1: Elementary Algebraic and Combinatorial Helpers -/

/-- Two distinct affine lines in `ℝ³` intersect in at most one point. -/
private lemma eq_of_mem_affineLine3_ne {ℓ₁ ℓ₂ : Set (Fin 3 → ℝ)}
    (h₁ : IsAffineLine ℓ₁) (h₂ : IsAffineLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂)
    {x y : Fin 3 → ℝ} (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) (hy₁ : y ∈ ℓ₁) (hy₂ : y ∈ ℓ₂) :
    x = y := by
  by_contra hxy
  have hline : ∀ {ℓ : Set (Fin 3 → ℝ)}, IsAffineLine ℓ → x ∈ ℓ → y ∈ ℓ →
      ℓ = {z | ∃ s : ℝ, z = x + s • (y - x)} := by
    rintro ℓ ⟨p, v, hv, rfl⟩ ⟨tx, rfl⟩ ⟨ty, rfl⟩
    have htxy : ty - tx ≠ 0 := by
      intro h0; apply hxy; rw [sub_eq_zero.mp h0]
    have hdiff : p + ty • v - (p + tx • v) = (ty - tx) • v := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t - tx) / (ty - tx), ?_⟩
      rw [hdiff, smul_smul, div_mul_cancel₀ _ htxy]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rintro ⟨s, rfl⟩
      refine ⟨tx + s * (ty - tx), ?_⟩
      rw [hdiff, smul_smul]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact hne ((hline h₁ hx₁ hy₁).trans (hline h₂ hx₂ hy₂).symm)

/-- Total degree of a `Finset` product of nonzero trivariate polynomials equals the sum of their
total degrees, and the product is nonzero. -/
private lemma totalDegree_finset_prod_ne_zero_3d {ι : Type*}
    (s : Finset ι) (F : ι → MvPolynomial (Fin 3) ℝ) (hne : ∀ i ∈ s, F i ≠ 0) :
    (∏ i ∈ s, F i).totalDegree = ∑ i ∈ s, (F i).totalDegree ∧ (∏ i ∈ s, F i) ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.totalDegree_one]
  | insert a t ha ih =>
      have ha_ne : F a ≠ 0 := hne a (Finset.mem_insert_self a t)
      have ht_ne : ∀ i ∈ t, F i ≠ 0 := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
      rcases ih ht_ne with ⟨hdeg, hprod⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.prod_insert ha, Finset.sum_insert ha,
          MvPolynomial.totalDegree_mul_of_isDomain ha_ne hprod, hdeg]
      · rw [Finset.prod_insert ha]
        exact mul_ne_zero ha_ne hprod

/-- Monotonicity of the real cube root: `M ≤ x ^ 3 → M ^ (1 / 3) ≤ x` for `0 ≤ M, x`. -/
private lemma rpow_one_third_le_of_le_cube {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x)
    (h : M ≤ x ^ 3) : M ^ ((1 : ℝ) / 3) ≤ x := by
  have h1 : M ^ ((1 : ℝ) / 3) ≤ (x ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hM h (by norm_num)
  have h2 : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
    norm_num
  linarith

/-- Generic incidence double-counting bound: if every point of `S` lies on at least `t` lines of
`L` and every line of `L` contains at most `M` points of `S`, then `t * |S| ≤ M * |L|`. -/
private lemma double_count_incidence_bound {α : Type*}
    (S : Finset α) (L : Finset (Set α)) (t M : ℕ)
    [∀ ℓ : Set α, DecidablePred fun p : α ↦ p ∈ ℓ]
    (hlo : ∀ p ∈ S, t ≤ (L.filter fun ℓ ↦ p ∈ ℓ).card)
    (hhi : ∀ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card ≤ M) :
    t * S.card ≤ M * L.card := by
  have h1 : t * S.card ≤ ∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card := by
    calc t * S.card = ∑ _p ∈ S, t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card := Finset.sum_le_sum hlo
  have hswap : ∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card =
      ∑ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  have h2 : ∑ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card ≤ M * L.card := by
    calc ∑ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card
        ≤ ∑ _ℓ ∈ L, M := Finset.sum_le_sum hhi
      _ = M * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact h1.trans (hswap ▸ h2)

/-- An irreducible polynomial `F` and a polynomial `G` not divisible by `F` share no irreducible
common factor. -/
private lemma coprime_of_irreducible_not_dvd_3d {F G : MvPolynomial (Fin 3) ℝ}
    (hF : Irreducible F) (hndvd : ¬(F ∣ G)) :
    ∀ h : MvPolynomial (Fin 3) ℝ, Irreducible h → ¬(h ∣ F ∧ h ∣ G) := by
  rintro h hh ⟨hF_dvd, hG_dvd⟩
  have hassoc : Associated h F := hh.associated_of_dvd hF hF_dvd
  exact hndvd (hassoc.symm.dvd.trans hG_dvd)

/-- Sum of squares is at most square of sum for natural numbers. -/
private lemma sum_sq_le_sq_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      omega

/-- Every point `p ∈ richPoints3D L k` lies on at least `k` lines of `L`. -/
private lemma rich_of_mem_richPoints3D {L : Finset (Set (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ) {k : ℕ} (hk : 2 ≤ k) {p : Fin 3 → ℝ}
    (hp : p ∈ richPoints3D L k)
    [DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦ p ∈ ℓ] :
    k ≤ (L.filter fun ℓ ↦ p ∈ ℓ).card := by
  have hinter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∀ x y,
      x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y :=
    fun ℓ₁ h₁ ℓ₂ h₂ hne _ _ hx₁ hx₂ hy₁ hy₂ ↦
      eq_of_mem_affineLine3_ne (hL ℓ₁ h₁) (hL ℓ₂ h₂) hne hx₁ hx₂ hy₁ hy₂
  rw [← lineMultiplicity_eq_card_filter L p]
  exact (mem_richPoints3D_iff hinter hk).mp hp

/-! ### Part 2: Off-Surface Bound via Markov Light/Heavy Cell Split -/

/-- Bounds the off-surface `k`-rich points in a 3D polynomial partition using a Markov split into
heavy cells (at most `2^r / 2` cells, contributing `≤ |P| / 2` points) and light cells (bounded by
3D Szemerédi–Trotter). -/
private lemma off_surface_bound_3d
    (P : Finset (Fin 3 → ℝ)) (L : Finset (Set (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ) {k : ℕ} (hk : 2 ≤ k)
    [∀ p : Fin 3 → ℝ, DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦ p ∈ ℓ]
    (hrich : ∀ p ∈ P, k ≤ (L.filter fun ℓ ↦ p ∈ ℓ).card)
    (hLpos : 1 ≤ L.card)
    {r : ℕ} (F : Fin r → MvPolynomial (Fin 3) ℝ)
    (hD1 : ((∑ i : Fin r, (F i).totalDegree : ℕ) : ℝ) + 1 ≤
      (3 / 1000 : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ))
    (hM_lo : (1 / 16000 : ℝ) ^ 3 * ((L.card : ℝ) * Real.sqrt (L.card : ℝ)) / (k : ℝ) ^ 3 ≤
      ((2 ^ r : ℕ) : ℝ))
    (hFcell : ∀ ε : Fin r → Bool,
      (P.filter fun x ↦ ∀ i : Fin r,
        if ε i then 0 < MvPolynomial.eval x (F i)
        else MvPolynomial.eval x (F i) < 0).card ≤ P.card / 2 ^ r)
    [DecidablePred fun x : Fin 3 → ℝ ↦ ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0] :
    ((P.filter fun x ↦ ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0).card : ℝ) ≤
      (P.card : ℝ) / 2 +
      2 * (10 : ℝ) ^ 14 * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by
  classical
  let m : ℝ := (P.card : ℝ)
  let N : ℝ := (L.card : ℝ)
  let kr : ℝ := (k : ℝ)
  let M : ℝ := ((2 ^ r : ℕ) : ℝ)
  let D : ℕ := ∑ i : Fin r, (F i).totalDegree
  have hN_pos : 0 < N := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hLpos
    linarith
  have hkr_pos : 0 < kr := by
    have : (2 : ℝ) ≤ kr := Nat.ofNat_le_cast.mpr hk
    linarith
  have hM_pos : 0 < M := by positivity
  have hD1_pos : 0 < (D : ℝ) + 1 := by positivity
  let cellPt : (Fin r → Bool) → Finset (Fin 3 → ℝ) := fun ε ↦
    P.filter fun x ↦ ∀ i : Fin r,
      if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0
  let L_cell : (Fin r → Bool) → Finset (Set (Fin 3 → ℝ)) := fun ε ↦
    L.filter fun ℓ ↦ ∃ x ∈ ℓ, ∀ i : Fin r,
      if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0
  -- Off-surface points partition into the `2^r` sign cells.
  have hcell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r → Bool)) cellPt := by
    intro ε₁ _ ε₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h1 := (Finset.mem_filter.mp hx₁).2 i
    have h2 := (Finset.mem_filter.mp hx₂).2 i
    cases hε1 : ε₁ i <;> cases hε2 : ε₂ i <;> simp [hε1] at h1 <;> simp [hε2] at h2 <;>
      try rfl
    · linarith
    · linarith
  have hPoff_eq :
      (P.filter fun x ↦ ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0).card =
      ∑ ε : Fin r → Bool, (cellPt ε).card := by
    rw [← Finset.card_biUnion hcell_disj]
    congr 1
    ext x
    simp only [cellPt, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hall⟩
      refine ⟨fun i ↦ decide (0 < MvPolynomial.eval x (F i)), hx, fun i ↦ ?_⟩
      by_cases hpos : 0 < MvPolynomial.eval x (F i)
      · simp [hpos]
      · have hlt : MvPolynomial.eval x (F i) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hall i)
        simp [hpos, hlt]
    · rintro ⟨ε, hx, hε⟩
      refine ⟨hx, fun i ↦ ?_⟩
      have hi := hε i
      cases h : ε i <;> simp [h] at hi <;> linarith
  -- Sum of `|L_cell ε|` is at most `(D + 1) * |L|`.
  have hsum_Lcell : ∑ ε : Fin r → Bool, ((L_cell ε).card : ℝ) ≤ ((D : ℝ) + 1) * N := by
    have hnat : (∑ ε : Fin r → Bool, (L_cell ε).card : ℕ) ≤ (D + 1) * L.card := by
      have hswap : ∑ ε : Fin r → Bool, (L_cell ε).card =
          ∑ ℓ ∈ L, (Finset.univ.filter fun ε : Fin r → Bool ↦
            ∃ x ∈ ℓ, ∀ i : Fin r,
              if ε i then 0 < MvPolynomial.eval x (F i)
              else MvPolynomial.eval x (F i) < 0).card := by
        simp only [L_cell, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ ℓ ∈ L, (Finset.univ.filter fun ε : Fin r → Bool ↦
              ∃ x ∈ ℓ, ∀ i : Fin r,
                if ε i then 0 < MvPolynomial.eval x (F i)
                else MvPolynomial.eval x (F i) < 0).card
          ≤ ∑ _ℓ ∈ L, (D + 1) := by
            refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
            by_cases hex : ∃ ε : Fin r → Bool, ∃ x ∈ ℓ, ∀ i : Fin r,
                if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0
            · rcases hL ℓ hℓ with ⟨p, v, _, rfl⟩
              have hnot : ∀ i : Fin r, ∃ t : ℝ,
                  MvPolynomial.eval (fun j ↦ p j + t * v j) (F i) ≠ 0 := by
                rcases hex with ⟨ε, _, ⟨t, rfl⟩, hε⟩
                intro i
                refine ⟨t, ?_⟩
                have hi := hε i
                have heq : (fun j ↦ p j + t * v j) = p + t • v := by
                  ext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [heq]
                cases h : ε i <;> simp [h] at hi <;> linarith
              refine card_signCells_met_by_line_le F p v hnot _ fun ε hε ↦ ?_
              rcases (Finset.mem_filter.mp hε).2 with ⟨_, ⟨t, rfl⟩, ht⟩
              refine ⟨t, fun i ↦ ?_⟩
              have heq : (fun j ↦ p j + t * v j) = p + t • v := by
                ext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [heq]; exact ht i
            · push Not at hex
              have hempty : (Finset.univ.filter fun ε : Fin r → Bool ↦
                  ∃ x ∈ ℓ, ∀ i : Fin r,
                    if ε i then 0 < MvPolynomial.eval x (F i)
                    else MvPolynomial.eval x (F i) < 0) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro ε _ h
                rcases h with ⟨x, hx, hε⟩
                obtain ⟨i, hi⟩ := hex ε x hx
                exact hi (hε i)
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
        _ = (D + 1) * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcast : ((∑ ε : Fin r → Bool, (L_cell ε).card : ℕ) : ℝ) ≤
        (((D + 1) * L.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
  -- Markov split into heavy and light cells with threshold `τ = 2 * (D + 1) * N / M`.
  let τ : ℝ := 2 * ((D : ℝ) + 1) * N / M
  have hτ_pos : 0 < τ := by positivity
  let heavy : Finset (Fin r → Bool) := Finset.univ.filter fun ε ↦ τ < ((L_cell ε).card : ℝ)
  let light : Finset (Fin r → Bool) := Finset.univ.filter fun ε ↦ ((L_cell ε).card : ℝ) ≤ τ
  have hsplit_sum : ∑ ε : Fin r → Bool, ((cellPt ε).card : ℝ) =
      (∑ ε ∈ heavy, ((cellPt ε).card : ℝ)) + ∑ ε ∈ light, ((cellPt ε).card : ℝ) := by
    have hunion : heavy ∪ light = Finset.univ := by
      ext ε
      simp only [heavy, light, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge τ ((L_cell ε).card : ℝ))
    have hdisj_hl : Disjoint heavy light := by
      rw [Finset.disjoint_left]
      intro ε h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    rw [← Finset.sum_union hdisj_hl, hunion]
  -- Heavy cells: by Markov, `heavy.card ≤ M / 2`, so they contribute `≤ m / 2` points.
  have hheavy_le : ∑ ε ∈ heavy, ((cellPt ε).card : ℝ) ≤ m / 2 := by
    have hheavy_card : (heavy.card : ℝ) ≤ M / 2 := by
      have hmarkov : (heavy.card : ℝ) * τ ≤ ((D : ℝ) + 1) * N := by
        calc (heavy.card : ℝ) * τ
            = ∑ _ε ∈ heavy, τ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ ε ∈ heavy, ((L_cell ε).card : ℝ) :=
              Finset.sum_le_sum fun ε hε ↦ (Finset.mem_filter.mp hε).2.le
          _ ≤ ∑ ε : Fin r → Bool, ((L_cell ε).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
          _ ≤ ((D : ℝ) + 1) * N := hsum_Lcell
      have h1 : (heavy.card : ℝ) ≤ (((D : ℝ) + 1) * N) / τ := (le_div_iff₀ hτ_pos).mpr hmarkov
      have h2 : (((D : ℝ) + 1) * N) / τ = M / 2 := by
        dsimp only [τ]; field_simp
      linarith
    have hcell_cap : ∀ ε : Fin r → Bool, ((cellPt ε).card : ℝ) ≤ m / M := by
      intro ε
      rw [le_div_iff₀ hM_pos]
      have hnat : (cellPt ε).card * 2 ^ r ≤ P.card := by
        calc (cellPt ε).card * 2 ^ r ≤ (P.card / 2 ^ r) * 2 ^ r :=
              Nat.mul_le_mul_right _ (hFcell ε)
          _ ≤ P.card := Nat.div_mul_le_self _ _
      have hcast : (((cellPt ε).card * 2 ^ r : ℕ) : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr hnat
      simpa [m, M, Nat.cast_mul] using hcast
    calc ∑ ε ∈ heavy, ((cellPt ε).card : ℝ)
        ≤ ∑ _ε ∈ heavy, (m / M) := Finset.sum_le_sum fun ε _ ↦ hcell_cap ε
      _ = (heavy.card : ℝ) * (m / M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M / 2) * (m / M) := mul_le_mul_of_nonneg_right hheavy_card (by positivity)
      _ = m / 2 := by field_simp
  -- Light cells: apply 3D Szemerédi–Trotter per light cell and sum.
  have hlight_le : ∑ ε ∈ light, ((cellPt ε).card : ℝ) ≤
      2 * (10 : ℝ) ^ 14 * (N * Real.sqrt N / kr ^ 2) := by
    have hper : ∀ ε ∈ light, ((cellPt ε).card : ℝ) ≤
        2000000 * ((τ / kr ^ 3 + 1 / kr) * ((L_cell ε).card : ℝ)) := by
      intro ε hε
      have hLε_aff : ∀ ℓ ∈ L_cell ε, IsAffineLine ℓ :=
        fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp hℓ).1
      have hrich_ε : ∀ p ∈ cellPt ε, k ≤ ((L_cell ε).filter fun ℓ ↦ p ∈ ℓ).card := by
        intro p hp
        have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
        have hpε := (Finset.mem_filter.mp hp).2
        have hsub : L.filter (fun ℓ ↦ p ∈ ℓ) ⊆ (L_cell ε).filter (fun ℓ ↦ p ∈ ℓ) := by
          intro ℓ hℓ
          rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hpℓ⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓL, p, hpℓ, hpε⟩, hpℓ⟩
        exact (hrich p hpP).trans (Finset.card_le_card hsub)
      have hst := card_richPoints3D_st (cellPt ε) (L_cell ε) hLε_aff hk hrich_ε
      have hle_τ : ((L_cell ε).card : ℝ) ≤ τ := (Finset.mem_filter.mp hε).2
      have hsq : ((L_cell ε).card : ℝ) ^ 2 / kr ^ 3 ≤
          (τ / kr ^ 3) * ((L_cell ε).card : ℝ) := by
        have hmul : ((L_cell ε).card : ℝ) ^ 2 ≤ τ * ((L_cell ε).card : ℝ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hle_τ (Nat.cast_nonneg _)
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ kr ^ 3)
        have hrew : τ * ((L_cell ε).card : ℝ) / kr ^ 3 = (τ / kr ^ 3) * ((L_cell ε).card : ℝ) := by
          ring
        linarith
      have hlin : ((L_cell ε).card : ℝ) / kr = (1 / kr) * ((L_cell ε).card : ℝ) := by ring
      have hcomb : ((L_cell ε).card : ℝ) ^ 2 / kr ^ 3 + ((L_cell ε).card : ℝ) / kr ≤
          (τ / kr ^ 3 + 1 / kr) * ((L_cell ε).card : ℝ) := by linarith
      exact hst.trans (mul_le_mul_of_nonneg_left hcomb (by norm_num))
    have hsum_light : ∑ ε ∈ light, ((cellPt ε).card : ℝ) ≤
        2000000 * ((τ / kr ^ 3 + 1 / kr) * (((D : ℝ) + 1) * N)) := by
      calc ∑ ε ∈ light, ((cellPt ε).card : ℝ)
          ≤ ∑ ε ∈ light, 2000000 * ((τ / kr ^ 3 + 1 / kr) * ((L_cell ε).card : ℝ)) :=
            Finset.sum_le_sum hper
        _ = 2000000 * ((τ / kr ^ 3 + 1 / kr) * ∑ ε ∈ light, ((L_cell ε).card : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2000000 * ((τ / kr ^ 3 + 1 / kr) * (((D : ℝ) + 1) * N)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by norm_num)
            exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans hsum_Lcell
    -- Bound each of the two terms in `(τ / kr ^ 3 + 1 / kr) * ((D + 1) * N)`.
    have hterm1 : (τ / kr ^ 3) * (((D : ℝ) + 1) * N) ≤
        73728000 * (N * Real.sqrt N / kr ^ 2) := by
      have hrew : (τ / kr ^ 3) * (((D : ℝ) + 1) * N) =
          2 * ((D : ℝ) + 1) ^ 2 * N ^ 2 / (M * kr ^ 3) := by
        dsimp only [τ]; ring
      rw [hrew]
      have hnum : 2 * ((D : ℝ) + 1) ^ 2 * N ^ 2 ≤
          2 * ((3 / 1000 : ℝ) * Real.sqrt N / kr) ^ 2 * N ^ 2 := by
        have hsq := pow_le_pow_left₀ hD1_pos.le hD1 2
        nlinarith [sq_nonneg N]
      have hnum_simp : 2 * ((3 / 1000 : ℝ) * Real.sqrt N / kr) ^ 2 * N ^ 2 =
          (18 / 1000000 : ℝ) * N ^ 3 / kr ^ 2 := by
        have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN_pos.le
        calc 2 * ((3 / 1000 : ℝ) * Real.sqrt N / kr) ^ 2 * N ^ 2
            = (18 / 1000000 : ℝ) * (Real.sqrt N) ^ 2 * N ^ 2 / kr ^ 2 := by ring
          _ = (18 / 1000000 : ℝ) * N * N ^ 2 / kr ^ 2 := by rw [hsqN]
          _ = (18 / 1000000 : ℝ) * N ^ 3 / kr ^ 2 := by ring
      have hden_pos : 0 < (1 / 16000 : ℝ) ^ 3 * (N * Real.sqrt N) := by positivity
      have hden_le : (1 / 16000 : ℝ) ^ 3 * (N * Real.sqrt N) ≤ M * kr ^ 3 := by
        have hkr3 : 0 < kr ^ 3 := by positivity
        exact (div_le_iff₀ hkr3).mp hM_lo
      have hdiv_le : 2 * ((D : ℝ) + 1) ^ 2 * N ^ 2 / (M * kr ^ 3) ≤
          ((18 / 1000000 : ℝ) * N ^ 3 / kr ^ 2) / ((1 / 16000 : ℝ) ^ 3 * (N * Real.sqrt N)) := by
        calc 2 * ((D : ℝ) + 1) ^ 2 * N ^ 2 / (M * kr ^ 3)
            ≤ ((18 / 1000000 : ℝ) * N ^ 3 / kr ^ 2) / (M * kr ^ 3) :=
              div_le_div_of_nonneg_right (hnum_simp ▸ hnum) (by positivity)
          _ ≤ ((18 / 1000000 : ℝ) * N ^ 3 / kr ^ 2) /
                ((1 / 16000 : ℝ) ^ 3 * (N * Real.sqrt N)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hfrac_eq :
          ((18 / 1000000 : ℝ) * N ^ 3 / kr ^ 2) / ((1 / 16000 : ℝ) ^ 3 * (N * Real.sqrt N)) =
          73728000 * (N * Real.sqrt N / kr ^ 2) := by
        have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
        have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        have hN_ne : N ≠ 0 := hN_pos.ne'
        have hkr_ne : kr ≠ 0 := hkr_pos.ne'
        field_simp
        rw [Real.sq_sqrt hN_pos.le]
        ring
      linarith
    have hterm2 : (1 / kr) * (((D : ℝ) + 1) * N) ≤
        (3 / 1000 : ℝ) * (N * Real.sqrt N / kr ^ 2) := by
      have h1 : (1 / kr) * (((D : ℝ) + 1) * N) ≤
          (1 / kr) * (((3 / 1000 : ℝ) * Real.sqrt N / kr) * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD1 hN_pos.le) (by positivity)
      have h2 : (1 / kr) * (((3 / 1000 : ℝ) * Real.sqrt N / kr) * N) =
          (3 / 1000 : ℝ) * (N * Real.sqrt N / kr ^ 2) := by ring
      linarith
    have hcomb : (τ / kr ^ 3 + 1 / kr) * (((D : ℝ) + 1) * N) ≤
        73728001 * (N * Real.sqrt N / kr ^ 2) := by
      have hnn : 0 ≤ N * Real.sqrt N / kr ^ 2 := by positivity
      linarith only [hterm1, hterm2, hnn]
    have hnn : 0 ≤ N * Real.sqrt N / kr ^ 2 := by positivity
    linarith only [hsum_light, hcomb, hnn]
  have hPoff_cast :
      ((P.filter fun x ↦ ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0).card : ℝ) =
      ∑ ε : Fin r → Bool, ((cellPt ε).card : ℝ) := by
    rw [hPoff_eq]; push_cast; rfl
  rw [hPoff_cast, hsplit_sum]
  linarith only [hheavy_le, hlight_le]

/-! ### Part 3: Low-Degree Component Bound (`deg ≤ 2`) and High-Degree / Singular Bound -/

/-- Bounds the regular on-surface points lying on irreducible factors of degree `1` (planes) or
`2` (doubly-ruled quadrics) via 3D Szemerédi–Trotter and `sum_card_factor_lines_le`. -/
private lemma reg_lo_bound_3d
    {fs : List (MvPolynomial (Fin 3) ℝ)}
    (hirr : ∀ g ∈ fs, Irreducible g ∧ 1 ≤ g.totalDegree)
    (hpw : fs.Pairwise (fun g h ↦ ¬(g ∣ h) ∧ ¬(h ∣ g)))
    (hsum : (fs.map MvPolynomial.totalDegree).sum = fs.prod.totalDegree)
    (L L_on : Finset (Set (Fin 3 → ℝ)))
    (hLon_sub : L_on ⊆ L)
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ)
    (hLon_van : ∀ ℓ ∈ L_on, ∀ x ∈ ℓ, MvPolynomial.eval x fs.prod = 0)
    (B : ℕ)
    (hplane : ∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
        (∀ ℓ ∈ S, ∀ x ∈ ℓ, a * x 0 + b * x 1 + c * x 2 + d = 0) → S.card ≤ B)
    (hquad : ∀ f : MvPolynomial (Fin 3) ℝ, IsDoublyRuledQuadric f →
      ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
        (∀ ℓ ∈ S, ∀ x ∈ ℓ, MvPolynomial.eval x f = 0) → S.card ≤ B)
    (P_surf : Finset (Fin 3 → ℝ))
    {k_on : ℕ} (hk_on : 2 ≤ k_on)
    (hP_van : ∀ p ∈ P_surf, MvPolynomial.eval p fs.prod = 0)
    [∀ p : Fin 3 → ℝ, DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦ p ∈ ℓ]
    (hP_rich : ∀ p ∈ P_surf, k_on ≤ (L_on.filter fun ℓ ↦ p ∈ ℓ).card)
    (hD2_le : fs.prod.totalDegree ^ 2 ≤ L.card)
    [DecidablePred fun p : Fin 3 → ℝ ↦
      (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
      ∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧ (fs.get i).totalDegree ≤ 2] :
    ((P_surf.filter fun p ↦
      (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
      ∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧
        (fs.get i).totalDegree ≤ 2).card : ℝ) ≤
      2000000 * (2 * (L.card : ℝ) * (B : ℝ) / (k_on : ℝ) ^ 3 +
        2 * (L.card : ℝ) / (k_on : ℝ)) := by
  classical
  let P_i : Fin fs.length → Finset (Fin 3 → ℝ) := fun i ↦
    if (fs.get i).totalDegree ≤ 2 then
      P_surf.filter fun p ↦
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        MvPolynomial.eval p (fs.get i) = 0
    else ∅
  let L_i : Fin fs.length → Finset (Set (Fin 3 → ℝ)) := fun i ↦
    L_on.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0
  have hcov :
      (P_surf.filter fun p ↦
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        ∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧
          (fs.get i).totalDegree ≤ 2) ⊆
      Finset.univ.biUnion P_i := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hreg, i, hpi, hdeg⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [P_i, hdeg, ↓reduceIte, Finset.mem_filter]
    exact ⟨hpS, hreg, hpi⟩
  have hper : ∀ i : Fin fs.length,
      ((P_i i).card : ℝ) ≤
        2000000 * (((L_i i).card : ℝ) * (B : ℝ) / (k_on : ℝ) ^ 3 +
          ((L_i i).card : ℝ) / (k_on : ℝ)) := by
    intro i
    by_cases hdeg : (fs.get i).totalDegree ≤ 2
    · simp only [P_i, hdeg, ↓reduceIte]
      set Pi' := P_surf.filter fun p ↦
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        MvPolynomial.eval p (fs.get i) = 0
      by_cases hne : Pi'.Nonempty
      · -- Every `p ∈ Pi'` is `k_on`-rich for `L_i i`, and `|L_i i| ≤ B`.
        have hrich_i : ∀ p ∈ Pi', k_on ≤ ((L_i i).filter fun ℓ ↦ p ∈ ℓ).card := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hreg, hpi⟩
          obtain ⟨j, _, hj_uniq, _, hj_lines⟩ :=
            unique_factor_of_regular_prod (hP_van p hpS) hreg
          have hij : i = j := hj_uniq i hpi
          subst hij
          have hsub : L_on.filter (fun ℓ ↦ p ∈ ℓ) ⊆ (L_i i).filter (fun ℓ ↦ p ∈ ℓ) := by
            intro ℓ hℓ
            rcases Finset.mem_filter.mp hℓ with ⟨hℓon, hpℓ⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hℓon,
                hj_lines ℓ (hL ℓ (hLon_sub hℓon)) hpℓ (hLon_van ℓ hℓon)⟩, hpℓ⟩
          exact (hP_rich p hpS).trans (Finset.card_le_card hsub)
        have hLi_le_B : (L_i i).card ≤ B := by
          have hi_props := hirr (fs.get i) (List.get_mem fs i)
          have hdeg_cases : (fs.get i).totalDegree = 1 ∨ (fs.get i).totalDegree = 2 := by
            have := hi_props.2; omega
          rcases hdeg_cases with hdeg1 | hdeg2
          · obtain ⟨a, b, c, d, habc, heq⟩ :=
              exists_plane_coeffs_of_totalDegree_eq_one hdeg1
            refine hplane a b c d habc (L_i i)
              ((Finset.filter_subset _ _).trans hLon_sub) fun ℓ hℓ x hx ↦ ?_
            rw [← heq x]
            exact (Finset.mem_filter.mp hℓ).2 x hx
          · obtain ⟨x₀, hx₀⟩ := hne
            rcases Finset.mem_filter.mp hx₀ with ⟨hx₀S, hx₀reg, hx₀i⟩
            obtain ⟨j, _, hj_uniq, hj_reg, _⟩ :=
              unique_factor_of_regular_prod (hP_van x₀ hx₀S) hx₀reg
            have hij : i = j := hj_uniq i hx₀i
            subst hij
            have h2 : 2 ≤ ((L_i i).filter fun ℓ ↦ x₀ ∈ ℓ).card :=
              hk_on.trans (hrich_i x₀ hx₀)
            obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne12⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < ((L_i i).filter fun ℓ ↦ x₀ ∈ ℓ).card)
            rcases Finset.mem_filter.mp hℓ₁ with ⟨hℓ₁i, hx₁⟩
            rcases Finset.mem_filter.mp hℓ₂ with ⟨hℓ₂i, hx₂⟩
            have hq : IsDoublyRuledQuadric (fs.get i) :=
              isDoublyRuledQuadric_of_regular_twoRich hi_props.1 hdeg2 hx₀i hj_reg
                (hL ℓ₁ (hLon_sub (Finset.mem_filter.mp hℓ₁i).1))
                (hL ℓ₂ (hLon_sub (Finset.mem_filter.mp hℓ₂i).1))
                hne12 hx₁ hx₂
                (Finset.mem_filter.mp hℓ₁i).2 (Finset.mem_filter.mp hℓ₂i).2
            exact hquad (fs.get i) hq (L_i i)
              ((Finset.filter_subset _ _).trans hLon_sub)
              fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
        have hst := card_richPoints3D_st Pi' (L_i i)
          (fun ℓ hℓ ↦ hL ℓ (hLon_sub (Finset.mem_filter.mp hℓ).1)) hk_on hrich_i
        have hsq : ((L_i i).card : ℝ) ^ 2 / (k_on : ℝ) ^ 3 ≤
            ((L_i i).card : ℝ) * (B : ℝ) / (k_on : ℝ) ^ 3 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [sq]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLi_le_B) (Nat.cast_nonneg _)
        have hcomb :
            ((L_i i).card : ℝ) ^ 2 / (k_on : ℝ) ^ 3 + ((L_i i).card : ℝ) / (k_on : ℝ) ≤
            ((L_i i).card : ℝ) * (B : ℝ) / (k_on : ℝ) ^ 3 + ((L_i i).card : ℝ) / (k_on : ℝ) :=
          add_le_add hsq le_rfl
        exact hst.trans (mul_le_mul_of_nonneg_left hcomb (by norm_num))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    · simp only [P_i, hdeg, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_Li : ∑ i : Fin fs.length, ((L_i i).card : ℝ) ≤ 2 * (L.card : ℝ) := by
    have hnat : ∑ i : Fin fs.length, (L_i i).card ≤ 2 * L.card := by
      calc ∑ i : Fin fs.length, (L_i i).card
          ≤ L_on.card + fs.prod.totalDegree ^ 2 :=
            sum_card_factor_lines_le hirr hpw hsum L_on (fun ℓ hℓ ↦ hL ℓ (hLon_sub hℓ))
        _ ≤ L.card + L.card := add_le_add (Finset.card_le_card hLon_sub) hD2_le
        _ = 2 * L.card := by ring
    have hcast : ((∑ i : Fin fs.length, (L_i i).card : ℕ) : ℝ) ≤ ((2 * L.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_sum, Nat.cast_mul] using hcast
  have hcard_nat :
      (P_surf.filter fun p ↦
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        ∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧
          (fs.get i).totalDegree ≤ 2).card ≤
      ∑ i : Fin fs.length, (P_i i).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcard_real :
      ((P_surf.filter fun p ↦
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        ∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧
          (fs.get i).totalDegree ≤ 2).card : ℝ) ≤
      ∑ i : Fin fs.length, ((P_i i).card : ℝ) := by
    have hcast := Nat.cast_le (α := ℝ).mpr hcard_nat
    simpa [Nat.cast_sum] using hcast
  calc ((P_surf.filter _).card : ℝ)
      ≤ ∑ i : Fin fs.length, ((P_i i).card : ℝ) := hcard_real
    _ ≤ ∑ i : Fin fs.length,
          2000000 * (((L_i i).card : ℝ) * (B : ℝ) / (k_on : ℝ) ^ 3 +
            ((L_i i).card : ℝ) / (k_on : ℝ)) := Finset.sum_le_sum fun i _ ↦ hper i
    _ = 2000000 * ((∑ i : Fin fs.length, ((L_i i).card : ℝ)) * ((B : ℝ) / (k_on : ℝ) ^ 3) +
          (∑ i : Fin fs.length, ((L_i i).card : ℝ)) * (1 / (k_on : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 2000000 * ((2 * (L.card : ℝ)) * ((B : ℝ) / (k_on : ℝ) ^ 3) +
          (2 * (L.card : ℝ)) * (1 / (k_on : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hsum_Li (by positivity))
          (mul_le_mul_of_nonneg_right hsum_Li (by positivity))) (by norm_num)
    _ = 2000000 * (2 * (L.card : ℝ) * (B : ℝ) / (k_on : ℝ) ^ 3 +
          2 * (L.card : ℝ) / (k_on : ℝ)) := by ring

/-- Constructs the bad line subset `L_bad ⊆ L_on` (critical lines plus flecnode lines on degree
`≥ 3` components), proves `|L_bad| ≤ 41 * D'²`, and bounds the remaining singular points and
regular degree `≥ 3` points outside `richPoints3D L_bad k₁`. -/
private lemma reg_hi_and_sing_bound_3d
    {fs : List (MvPolynomial (Fin 3) ℝ)}
    (hirr : ∀ g ∈ fs, Irreducible g ∧ 1 ≤ g.totalDegree)
    (hpw : fs.Pairwise (fun g h ↦ ¬(g ∣ h) ∧ ¬(h ∣ g)))
    (hsum : (fs.map MvPolynomial.totalDegree).sum = fs.prod.totalDegree)
    (L_on : Finset (Set (Fin 3 → ℝ)))
    (hLon : ∀ ℓ ∈ L_on, IsAffineLine ℓ ∧ ∀ x ∈ ℓ, MvPolynomial.eval x fs.prod = 0)
    (P_surf : Finset (Fin 3 → ℝ))
    {k_on k₁ k₂ : ℕ} (hk_on : 2 ≤ k_on) (hk1 : 2 ≤ k₁) (hk_sum : k₁ + k₂ = k_on + 1)
    (hP_van : ∀ p ∈ P_surf, MvPolynomial.eval p fs.prod = 0)
    [∀ p : Fin 3 → ℝ, DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦ p ∈ ℓ]
    (hP_rich : ∀ p ∈ P_surf, k_on ≤ (L_on.filter fun ℓ ↦ p ∈ ℓ).card) :
    ∃ (L_bad : Finset (Set (Fin 3 → ℝ))) (P_sing P_hi : Finset (Fin 3 → ℝ)),
      L_bad ⊆ L_on ∧
      L_bad.card ≤ 41 * fs.prod.totalDegree ^ 2 ∧
      (∀ p ∈ P_surf, p ∉ richPoints3D L_bad k₁ →
        (∀ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) = 0) → p ∈ P_sing) ∧
      (∀ p ∈ P_surf, p ∉ richPoints3D L_bad k₁ →
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) →
        (∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧
          3 ≤ (fs.get i).totalDegree) → p ∈ P_hi) ∧
      k₂ * P_sing.card ≤ fs.prod.totalDegree * L_on.card ∧
      k₂ * P_hi.card ≤ 40 * fs.prod.totalDegree * (L_on.card + fs.prod.totalDegree ^ 2) := by
  classical
  let D' : ℕ := fs.prod.totalDegree
  let L_crit : Finset (Set (Fin 3 → ℝ)) :=
    L_on.filter fun ℓ ↦ ∀ x ∈ ℓ, ∀ m : Fin 3,
      MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) = 0
  have hLcrit_le : L_crit.card ≤ D' ^ 2 :=
    card_crit_lines_prod_le hirr hpw hsum L_on hLon
  -- For each factor `i` of degree `≥ 3`, choose the flecnode polynomial `K i` from `SurfaceLines`.
  have hexK : ∀ i : Fin fs.length, ∃ K : MvPolynomial (Fin 3) ℝ,
      3 ≤ (fs.get i).totalDegree →
      ¬(fs.get i ∣ K) ∧ K.totalDegree ≤ 40 * (fs.get i).totalDegree ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x (fs.get i) = 0 →
        (∃ m : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv m (fs.get i)) ≠ 0) →
        (∃ ℓ₁ ℓ₂ : Set (Fin 3 → ℝ), IsAffineLine ℓ₁ ∧ IsAffineLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
          x ∈ ℓ₁ ∧ x ∈ ℓ₂ ∧
          (∀ y ∈ ℓ₁, MvPolynomial.eval y (fs.get i) = 0) ∧
          (∀ y ∈ ℓ₂, MvPolynomial.eval y (fs.get i) = 0)) →
        MvPolynomial.eval x K = 0 := by
    intro i
    by_cases h3 : 3 ≤ (fs.get i).totalDegree
    · obtain ⟨K, hndvd, hdeg, hvan⟩ :=
        exists_poly_vanishing_on_regular_twoRich_of_irred_three_le
          (hirr (fs.get i) (List.get_mem fs i)).1 h3
      exact ⟨K, fun _ ↦ ⟨hndvd, hdeg, hvan⟩⟩
    · exact ⟨0, fun h ↦ absurd h h3⟩
  choose K hK using hexK
  let L_fl : Fin fs.length → Finset (Set (Fin 3 → ℝ)) := fun i ↦
    if 3 ≤ (fs.get i).totalDegree then
      L_on.filter fun ℓ ↦
        (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
        (∀ x ∈ ℓ, MvPolynomial.eval x (K i) = 0)
    else ∅
  have hLfl_le : ∀ i : Fin fs.length, (L_fl i).card ≤ 40 * (fs.get i).totalDegree ^ 2 := by
    intro i
    by_cases h3 : 3 ≤ (fs.get i).totalDegree
    · simp only [L_fl, h3, ↓reduceIte]
      have hKi := hK i h3
      have hi_irr := (hirr (fs.get i) (List.get_mem fs i)).1
      have hKne : K i ≠ 0 := fun h0 ↦ hKi.1 (h0 ▸ dvd_zero _)
      have hcommon := card_common_lines_le_mul_totalDegree
        (L := L_on.filter fun ℓ ↦
          (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
          (∀ x ∈ ℓ, MvPolynomial.eval x (K i) = 0))
        hi_irr.ne_zero hKne
        (coprime_of_irreducible_not_dvd_3d hi_irr hKi.1)
        (fun ℓ hℓ ↦ (hLon ℓ (Finset.mem_filter.mp hℓ).1).1)
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1)
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.2)
      calc (L_on.filter _).card ≤ (fs.get i).totalDegree * (K i).totalDegree := hcommon
        _ ≤ (fs.get i).totalDegree * (40 * (fs.get i).totalDegree) :=
            Nat.mul_le_mul_left _ hKi.2.1
        _ = 40 * (fs.get i).totalDegree ^ 2 := by ring
    · simp only [L_fl, h3, ↓reduceIte, Finset.card_empty]
      exact Nat.zero_le _
  let L_bad : Finset (Set (Fin 3 → ℝ)) := L_crit ∪ Finset.univ.biUnion L_fl
  have hLbad_sub : L_bad ⊆ L_on := by
    intro ℓ hℓ
    rcases Finset.mem_union.mp hℓ with hc | hf
    · exact (Finset.mem_filter.mp hc).1
    · rcases Finset.mem_biUnion.mp hf with ⟨i, _, hi⟩
      by_cases h3 : 3 ≤ (fs.get i).totalDegree
      · simp only [L_fl, h3, ↓reduceIte] at hi
        exact (Finset.mem_filter.mp hi).1
      · simp only [L_fl, h3, ↓reduceIte] at hi
        exact absurd hi (Finset.notMem_empty _)
  have hsum_fin : ∑ i : Fin fs.length, (fs.get i).totalDegree = D' := by
    dsimp only [D']
    rw [← hsum, ← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by intro n h1 h2; simp)
  have hLbad_card : L_bad.card ≤ 41 * D' ^ 2 := by
    have hfl_sum : (Finset.univ.biUnion L_fl).card ≤ 40 * D' ^ 2 := by
      calc (Finset.univ.biUnion L_fl).card
          ≤ ∑ i : Fin fs.length, (L_fl i).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin fs.length, 40 * (fs.get i).totalDegree ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hLfl_le i
        _ = 40 * ∑ i : Fin fs.length, (fs.get i).totalDegree ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ 40 * (∑ i : Fin fs.length, (fs.get i).totalDegree) ^ 2 :=
            Nat.mul_le_mul_left 40 (sum_sq_le_sq_sum_nat Finset.univ fun i ↦ (fs.get i).totalDegree)
        _ = 40 * D' ^ 2 := by rw [hsum_fin]
    calc L_bad.card ≤ L_crit.card + (Finset.univ.biUnion L_fl).card := Finset.card_union_le _ _
      _ ≤ D' ^ 2 + 40 * D' ^ 2 := add_le_add hLcrit_le hfl_sum
      _ = 41 * D' ^ 2 := by ring
  have hinter_bad : ∀ ℓ₁ ∈ L_bad, ∀ ℓ₂ ∈ L_bad, ℓ₁ ≠ ℓ₂ → ∀ x y,
      x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y :=
    fun ℓ₁ h₁ ℓ₂ h₂ hne _ _ hx₁ hx₂ hy₁ hy₂ ↦
      eq_of_mem_affineLine3_ne (hLon ℓ₁ (hLbad_sub h₁)).1 (hLon ℓ₂ (hLbad_sub h₂)).1 hne
        hx₁ hx₂ hy₁ hy₂
  have hlt_k1_of_notMem : ∀ p : Fin 3 → ℝ, p ∉ richPoints3D L_bad k₁ →
      (L_bad.filter fun ℓ ↦ p ∈ ℓ).card < k₁ := by
    intro p hp
    have hnot : ¬(k₁ ≤ lineMultiplicity L_bad p) := by
      rwa [← mem_richPoints3D_iff hinter_bad hk1]
    rw [lineMultiplicity_eq_card_filter L_bad p] at hnot
    omega
  -- Bound 1: singular points not in `richPoints3D L_bad k₁`.
  let P_sing := P_surf.filter fun p ↦ p ∉ richPoints3D L_bad k₁ ∧
    ∀ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) = 0
  let L_nc := L_on \ L_bad
  have hsing_bound : k₂ * P_sing.card ≤ D' * L_on.card := by
    have hlo : ∀ p ∈ P_sing, k₂ ≤ (L_nc.filter fun ℓ ↦ p ∈ ℓ).card := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp_nb, _⟩
      have hbad_lt := hlt_k1_of_notMem p hp_nb
      have hcov : L_on.filter (fun ℓ ↦ p ∈ ℓ) ⊆
          (L_bad.filter fun ℓ ↦ p ∈ ℓ) ∪ (L_nc.filter fun ℓ ↦ p ∈ ℓ) := by
        intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓon, hpℓ⟩
        rw [Finset.mem_union]
        by_cases hb : ℓ ∈ L_bad
        · exact Or.inl (Finset.mem_filter.mpr ⟨hb, hpℓ⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hℓon, hb⟩, hpℓ⟩)
      have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hkp := hP_rich p hpS
      omega
    have hhi : ∀ ℓ ∈ L_nc, (P_sing.filter fun p ↦ p ∈ ℓ).card ≤ D' := by
      intro ℓ hℓ
      rcases Finset.mem_sdiff.mp hℓ with ⟨hℓon, hℓnb⟩
      have hnc : ℓ ∉ L_crit := fun hc ↦ hℓnb (Finset.mem_union_left _ hc)
      have hex_m : ∃ m : Fin 3, ¬(∀ x ∈ ℓ,
          MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) = 0) := by
        by_contra hall
        push Not at hall
        exact hnc (Finset.mem_filter.mpr ⟨hℓon, fun x hx m ↦ hall m x hx⟩)
      rcases hex_m with ⟨m, hm⟩
      have hsub : P_sing.filter (fun p ↦ p ∈ ℓ) ⊆
          P_sing.filter (fun p ↦ p ∈ ℓ ∧
            MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) = 0) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_s, hpℓ⟩
        exact Finset.mem_filter.mpr ⟨hp_s, hpℓ, (Finset.mem_filter.mp hp_s).2.2 m⟩
      exact ((Finset.card_le_card hsub).trans
        (IsAffineLine.card_filter_zeroSet_le_totalDegree (hLon ℓ hℓon).1 hm P_sing)).trans
        (totalDegree_pderiv_le m fs.prod)
    exact (double_count_incidence_bound P_sing L_nc k₂ D' hlo hhi).trans
      (Nat.mul_le_mul_left D' (Finset.card_le_card Finset.sdiff_subset))
  -- Bound 2: regular points on degree `≥ 3` components not in `richPoints3D L_bad k₁`.
  let P_hi := P_surf.filter fun p ↦ p ∉ richPoints3D L_bad k₁ ∧
    (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
    ∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧ 3 ≤ (fs.get i).totalDegree
  let L_i : Fin fs.length → Finset (Set (Fin 3 → ℝ)) := fun i ↦
    L_on.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0
  let P_hi_i : Fin fs.length → Finset (Fin 3 → ℝ) := fun i ↦
    if 3 ≤ (fs.get i).totalDegree then
      P_surf.filter fun p ↦ p ∉ richPoints3D L_bad k₁ ∧
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        MvPolynomial.eval p (fs.get i) = 0
    else ∅
  have hPhi_cov : P_hi ⊆ Finset.univ.biUnion P_hi_i := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hnb, hreg, i, hpi, h3⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [P_hi_i, h3, ↓reduceIte, Finset.mem_filter]
    exact ⟨hpS, hnb, hreg, hpi⟩
  have hPhi_per : ∀ i : Fin fs.length, k₂ * (P_hi_i i).card ≤ 40 * D' * (L_i i).card := by
    intro i
    by_cases h3 : 3 ≤ (fs.get i).totalDegree
    · simp only [P_hi_i, h3, ↓reduceIte]
      set Pi' := P_surf.filter fun p ↦ p ∉ richPoints3D L_bad k₁ ∧
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        MvPolynomial.eval p (fs.get i) = 0
      let L_i_good := L_i i \ L_fl i
      have hKi := hK i h3
      have hlo : ∀ p ∈ Pi', k₂ ≤ (L_i_good.filter fun ℓ ↦ p ∈ ℓ).card := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hnb, hreg, hpi⟩
        obtain ⟨j, _, hj_uniq, _, hj_lines⟩ :=
          unique_factor_of_regular_prod (hP_van p hpS) hreg
        have hij : i = j := hj_uniq i hpi
        subst hij
        have hbad_lt := hlt_k1_of_notMem p hnb
        have hfl_sub_bad : L_fl i ⊆ L_bad := fun ℓ hℓ ↦
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hℓ⟩)
        have hfl_lt : ((L_fl i).filter fun ℓ ↦ p ∈ ℓ).card < k₁ :=
          lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hfl_sub_bad)) hbad_lt
        have hcov : L_on.filter (fun ℓ ↦ p ∈ ℓ) ⊆
            ((L_fl i).filter fun ℓ ↦ p ∈ ℓ) ∪ (L_i_good.filter fun ℓ ↦ p ∈ ℓ) := by
          intro ℓ hℓ
          rcases Finset.mem_filter.mp hℓ with ⟨hℓon, hpℓ⟩
          have hℓi : ℓ ∈ L_i i := Finset.mem_filter.mpr
            ⟨hℓon, hj_lines ℓ (hLon ℓ hℓon).1 hpℓ (hLon ℓ hℓon).2⟩
          rw [Finset.mem_union]
          by_cases hf : ℓ ∈ L_fl i
          · exact Or.inl (Finset.mem_filter.mpr ⟨hf, hpℓ⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hℓi, hf⟩, hpℓ⟩)
        have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hkp := hP_rich p hpS
        omega
      have hhi : ∀ ℓ ∈ L_i_good, (Pi'.filter fun p ↦ p ∈ ℓ).card ≤ 40 * D' := by
        intro ℓ hℓ
        rcases Finset.mem_sdiff.mp hℓ with ⟨hℓi, hℓnf⟩
        rcases Finset.mem_filter.mp hℓi with ⟨hℓon, hℓvan⟩
        have hnotK : ¬(∀ x ∈ ℓ, MvPolynomial.eval x (K i) = 0) := by
          intro hall
          apply hℓnf
          simp only [L_fl, h3, ↓reduceIte, Finset.mem_filter]
          exact ⟨hℓon, hℓvan, hall⟩
        have hsub : Pi'.filter (fun p ↦ p ∈ ℓ) ⊆
            Pi'.filter (fun p ↦ p ∈ ℓ ∧ MvPolynomial.eval p (K i) = 0) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hpℓ⟩
          rcases Finset.mem_filter.mp hpP with ⟨hpS, _, hreg, hpi⟩
          obtain ⟨j, _, hj_uniq, hj_reg, hj_lines⟩ :=
            unique_factor_of_regular_prod (hP_van p hpS) hreg
          have hij : i = j := hj_uniq i hpi
          subst hij
          have h2 : 2 ≤ (L_on.filter fun ℓ' ↦ p ∈ ℓ').card := hk_on.trans (hP_rich p hpS)
          obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne12⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < (L_on.filter fun ℓ' ↦ p ∈ ℓ').card)
          rcases Finset.mem_filter.mp hℓ₁ with ⟨hℓ₁on, hp₁⟩
          rcases Finset.mem_filter.mp hℓ₂ with ⟨hℓ₂on, hp₂⟩
          have hpK : MvPolynomial.eval p (K i) = 0 :=
            hKi.2.2 p hpi hj_reg ⟨ℓ₁, ℓ₂, (hLon ℓ₁ hℓ₁on).1, (hLon ℓ₂ hℓ₂on).1, hne12, hp₁, hp₂,
              hj_lines ℓ₁ (hLon ℓ₁ hℓ₁on).1 hp₁ (hLon ℓ₁ hℓ₁on).2,
              hj_lines ℓ₂ (hLon ℓ₂ hℓ₂on).1 hp₂ (hLon ℓ₂ hℓ₂on).2⟩
          exact Finset.mem_filter.mpr ⟨hpP, hpℓ, hpK⟩
        have hdi_le_D' : (fs.get i).totalDegree ≤ D' := by
          rw [← hsum_fin]
          exact Finset.single_le_sum (f := fun j : Fin fs.length ↦ (fs.get j).totalDegree)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        calc (Pi'.filter fun p ↦ p ∈ ℓ).card
            ≤ (Pi'.filter fun p ↦ p ∈ ℓ ∧ MvPolynomial.eval p (K i) = 0).card :=
              Finset.card_le_card hsub
          _ ≤ (K i).totalDegree :=
              IsAffineLine.card_filter_zeroSet_le_totalDegree (hLon ℓ hℓon).1 hnotK Pi'
          _ ≤ 40 * (fs.get i).totalDegree := hKi.2.1
          _ ≤ 40 * D' := Nat.mul_le_mul_left 40 hdi_le_D'
      exact (double_count_incidence_bound Pi' L_i_good k₂ (40 * D') hlo hhi).trans
        (Nat.mul_le_mul_left (40 * D') (Finset.card_le_card Finset.sdiff_subset))
    · simp only [P_hi_i, h3, ↓reduceIte, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  have hhi_bound : k₂ * P_hi.card ≤ 40 * D' * (L_on.card + D' ^ 2) := by
    calc k₂ * P_hi.card
        ≤ k₂ * (Finset.univ.biUnion P_hi_i).card :=
          Nat.mul_le_mul_left k₂ (Finset.card_le_card hPhi_cov)
      _ ≤ k₂ * ∑ i : Fin fs.length, (P_hi_i i).card :=
          Nat.mul_le_mul_left k₂ Finset.card_biUnion_le
      _ = ∑ i : Fin fs.length, k₂ * (P_hi_i i).card := Finset.mul_sum ..
      _ ≤ ∑ i : Fin fs.length, 40 * D' * (L_i i).card := Finset.sum_le_sum fun i _ ↦ hPhi_per i
      _ = 40 * D' * ∑ i : Fin fs.length, (L_i i).card := (Finset.mul_sum ..).symm
      _ ≤ 40 * D' * (L_on.card + D' ^ 2) :=
          Nat.mul_le_mul_left (40 * D')
            (sum_card_factor_lines_le hirr hpw hsum L_on (fun ℓ hℓ ↦ (hLon ℓ hℓ).1))
  exact ⟨L_bad, P_sing, P_hi, hLbad_sub, hLbad_card,
    fun p hp hnb hsing ↦ Finset.mem_filter.mpr ⟨hp, hnb, hsing⟩,
    fun p hp hnb hreg hhi ↦ Finset.mem_filter.mpr ⟨hp, hnb, hreg, hhi⟩,
    hsing_bound, hhi_bound⟩

/-! ### Part 4: Main Guth–Katz 3D `k`-Rich Points Theorem -/

/-- **Guth–Katz 3D `k`-Rich Points Theorem**: let `L` be a finite set of affine lines in `ℝ³` such
that every affine plane and every doubly-ruled quadric surface contains at most `B` lines of `L`.
Then for every integer `k ≥ 2`,
`|richPoints3D L k| ≤ 10^16 * (|L| * √|L| / k² + |L| * B / k³ + |L| / k)`. -/
theorem card_richPoints3D_le_of_plane_quadric_bound
    (L : Finset (Set (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ)
    (B : ℕ)
    (hplane : ∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
        (∀ ℓ ∈ S, ∀ x ∈ ℓ, a * x 0 + b * x 1 + c * x 2 + d = 0) → S.card ≤ B)
    (hquad : ∀ f : MvPolynomial (Fin 3) ℝ, IsDoublyRuledQuadric f →
      ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
        (∀ ℓ ∈ S, ∀ x ∈ ℓ, MvPolynomial.eval x f = 0) → S.card ≤ B)
    {k : ℕ} (hk : 2 ≤ k) :
    ((richPoints3D L k).card : ℝ) ≤
      (10 : ℝ) ^ 16 *
        ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
          (L.card : ℝ) * (B : ℝ) / (k : ℝ) ^ 3 +
          (L.card : ℝ) / (k : ℝ)) := by
  -- Strong induction on `n = L.card`.
  suffices hstrong : ∀ n : ℕ, ∀ L : Finset (Set (Fin 3 → ℝ)), L.card = n →
      (∀ ℓ ∈ L, IsAffineLine ℓ) →
      (∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
        ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
          (∀ ℓ ∈ S, ∀ x ∈ ℓ, a * x 0 + b * x 1 + c * x 2 + d = 0) → S.card ≤ B) →
      (∀ f : MvPolynomial (Fin 3) ℝ, IsDoublyRuledQuadric f →
        ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
          (∀ ℓ ∈ S, ∀ x ∈ ℓ, MvPolynomial.eval x f = 0) → S.card ≤ B) →
      ∀ k : ℕ, 2 ≤ k →
      ((richPoints3D L k).card : ℝ) ≤
        (10 : ℝ) ^ 16 *
          ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
            (L.card : ℝ) * (B : ℝ) / (k : ℝ) ^ 3 +
            (L.card : ℝ) / (k : ℝ)) by
    exact hstrong L.card L rfl hL hplane hquad k hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hLcard hL hplane hquad k hk
    classical
    let P : Finset (Fin 3 → ℝ) := richPoints3D L k
    let m : ℝ := (P.card : ℝ)
    let N : ℝ := (L.card : ℝ)
    let kr : ℝ := (k : ℝ)
    let Br : ℝ := (B : ℝ)
    let E : ℝ := N * Real.sqrt N / kr ^ 2 + N * Br / kr ^ 3 + N / kr
    have hkr2 : (2 : ℝ) ≤ kr := Nat.ofNat_le_cast.mpr hk
    have hkr_pos : 0 < kr := by linarith
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hE1 : 0 ≤ N * Real.sqrt N / kr ^ 2 := by positivity
    have hE2 : 0 ≤ N * Br / kr ^ 3 := by positivity
    have hE3 : 0 ≤ N / kr := by positivity
    have hP_rich : ∀ p ∈ P, k ≤ (L.filter fun ℓ ↦ p ∈ ℓ).card :=
      fun p hp ↦ rich_of_mem_richPoints3D hL hk hp
    by_cases heasy : Real.sqrt N / kr < 32000
    · -- Easy regime: `√N / k < 32000`, so `N / k² < 32000²`, handled directly by 3D ST.
      have hst := card_richPoints3D_st P L hL hk hP_rich
      have hN_k2 : N / kr ^ 2 ≤ 32000 ^ 2 := by
        have hsq : (Real.sqrt N / kr) ^ 2 ≤ 32000 ^ 2 :=
          pow_le_pow_left₀ (by positivity) heasy.le 2
        have hlhs : (Real.sqrt N / kr) ^ 2 = N / kr ^ 2 := by
          rw [div_pow, Real.sq_sqrt hN0]
        linarith
      have hN2_k3 : N ^ 2 / kr ^ 3 ≤ 32000 ^ 2 * (N / kr) := by
        have hrew : N ^ 2 / kr ^ 3 = (N / kr ^ 2) * (N / kr) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hN_k2 hE3
      change m ≤ (10 : ℝ) ^ 16 * E
      have hst' : m ≤ 2000000 * (N ^ 2 / kr ^ 3 + N / kr) := hst
      dsimp only [E]
      linarith only [hst', hN2_k3, hE1, hE2, hE3]
    · -- Main regime: `32000 ≤ √N / k`.
      push Not at heasy
      have hsqrtN_ge : 64000 ≤ Real.sqrt N := by
        have h1 : 32000 * kr ≤ Real.sqrt N := (le_div_iff₀ hkr_pos).mp heasy
        nlinarith
      have hN_ge1 : 1 ≤ N := by
        have hsq : (64000 : ℝ) ^ 2 ≤ (Real.sqrt N) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hsqrtN_ge 2
        rw [Real.sq_sqrt hN0] at hsq
        linarith
      have hLpos : 1 ≤ L.card := by
        have hcast : (1 : ℝ) ≤ (L.card : ℝ) := hN_ge1
        exact Nat.one_le_cast.mp hcast
      -- Pick minimal `r ≥ 1` with `T = (1 / 16000) ^ 3 * (N * √N) / kr ^ 3 ≤ 2 ^ r`.
      let T : ℝ := (1 / 16000 : ℝ) ^ 3 * (N * Real.sqrt N) / kr ^ 3
      have hT_ge8 : 8 ≤ T := by
        have h1 : (2 : ℝ) ≤ (1 / 16000 : ℝ) * (Real.sqrt N / kr) := by linarith
        have hcube : (2 : ℝ) ^ 3 ≤ ((1 / 16000 : ℝ) * (Real.sqrt N / kr)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) h1 3
        have hrhs : ((1 / 16000 : ℝ) * (Real.sqrt N / kr)) ^ 3 = T := by
          have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN0
          calc ((1 / 16000 : ℝ) * (Real.sqrt N / kr)) ^ 3
              = (1 / 16000 : ℝ) ^ 3 * ((Real.sqrt N) ^ 2 * Real.sqrt N) / kr ^ 3 := by ring
            _ = (1 / 16000 : ℝ) ^ 3 * (N * Real.sqrt N) / kr ^ 3 := by rw [hsq]
        linarith
      have hex_r : ∃ r : ℕ, T ≤ ((2 ^ r : ℕ) : ℝ) := by
        obtain ⟨R, hR⟩ := exists_nat_gt T
        refine ⟨R, le_trans hR.le ?_⟩
        exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
      let r : ℕ := Nat.find hex_r
      have hr_ge : T ≤ ((2 ^ r : ℕ) : ℝ) := Nat.find_spec hex_r
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero, Nat.cast_one] at hr_ge
        linarith
      have hr_min : ((2 ^ (r - 1) : ℕ) : ℝ) < T := by
        by_contra hle
        push Not at hle
        exact Nat.find_min hex_r (show r - 1 < r by omega) hle
      let M : ℝ := ((2 ^ r : ℕ) : ℝ)
      have hM_le_2T : M ≤ 2 * T := by
        have hpow : (2 ^ r : ℕ) = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ, mul_comm]
        have hM_eq : M = 2 * ((2 ^ (r - 1) : ℕ) : ℝ) := by
          dsimp only [M]; rw [hpow]; push_cast; ring
        linarith
      -- Apply 3D polynomial partitioning to `P`.
      obtain ⟨F, hFne, hFdeg_rpow, hFcell⟩ := polynomial_partitioning_3d r P
      let D : ℕ := ∑ i : Fin r, (F i).totalDegree
      have hD_le : (D : ℝ) ≤ (2 / 1000 : ℝ) * Real.sqrt N / kr := by
        have hM_cube : M ≤ ((1 / 8000 : ℝ) * Real.sqrt N / kr) ^ 3 := by
          have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN0
          have h8T : ((1 / 8000 : ℝ) * Real.sqrt N / kr) ^ 3 = 8 * T := by
            calc ((1 / 8000 : ℝ) * Real.sqrt N / kr) ^ 3
                = 8 * ((1 / 16000 : ℝ) ^ 3 * ((Real.sqrt N) ^ 2 * Real.sqrt N) / kr ^ 3) := by ring
              _ = 8 * T := by rw [hsq]
          linarith
        have hcbrt : M ^ ((1 : ℝ) / 3) ≤ (1 / 8000 : ℝ) * Real.sqrt N / kr :=
          rpow_one_third_le_of_le_cube (by positivity) (by positivity) hM_cube
        have h16 : (D : ℝ) ≤ 16 * M ^ ((1 : ℝ) / 3) := hFdeg_rpow
        have h16eq : 16 * ((1 / 8000 : ℝ) * Real.sqrt N / kr) =
            (2 / 1000 : ℝ) * Real.sqrt N / kr := by ring
        linarith only [h16, hcbrt, h16eq]
      have hD1_le : (D : ℝ) + 1 ≤ (3 / 1000 : ℝ) * Real.sqrt N / kr := by
        have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (Real.sqrt N / kr) := by linarith only [heasy]
        have hsum_eq : (2 / 1000 : ℝ) * Real.sqrt N / kr +
            (1 / 1000 : ℝ) * (Real.sqrt N / kr) = (3 / 1000 : ℝ) * Real.sqrt N / kr := by ring
        linarith only [hD_le, h1, hsum_eq]
      -- Off-surface bound.
      let P_off := P.filter fun x ↦ ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0
      let P_on := P.filter fun x ↦ ∃ i : Fin r, MvPolynomial.eval x (F i) = 0
      have hPoff_le : (P_off.card : ℝ) ≤ m / 2 + 2 * (10 : ℝ) ^ 14 * E := by
        have h0 := off_surface_bound_3d P L hL hk hP_rich hLpos F hD1_le hr_ge hFcell
        have hnn : 0 ≤ N * Br / kr ^ 3 + N / kr := add_nonneg hE2 hE3
        change (P_off.card : ℝ) ≤ m / 2 + 2 * (10 : ℝ) ^ 14 * E
        have h0' : (P_off.card : ℝ) ≤ m / 2 + 2 * (10 : ℝ) ^ 14 * (N * Real.sqrt N / kr ^ 2) := h0
        dsimp only [E]
        linarith only [h0', hnn]
      -- Product polynomial `f = ∏ i, F i` and its square-free irreducible decomposition `fs`.
      let f : MvPolynomial (Fin 3) ℝ := ∏ i : Fin r, F i
      have hf_props := totalDegree_finset_prod_ne_zero_3d Finset.univ F (fun i _ ↦ hFne i)
      have hf_deg : f.totalDegree = D := hf_props.1
      have hf_ne : f ≠ 0 := hf_props.2
      have heval_f : ∀ x : Fin 3 → ℝ,
          MvPolynomial.eval x f = 0 ↔ ∃ i : Fin r, MvPolynomial.eval x (F i) = 0 := by
        intro x
        simp only [f, map_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
      obtain ⟨fs, hfs_irr, hfs_pw, hfs_sum, hfs_deg_le, _, hfs_zero⟩ :=
        exists_squareFree_factors hf_ne
      let D' : ℕ := fs.prod.totalDegree
      have hD'_le_D : D' ≤ D := hf_deg ▸ hfs_deg_le
      have hD'_real : (D' : ℝ) ≤ (2 / 1000 : ℝ) * Real.sqrt N / kr :=
        (Nat.cast_le.mpr hD'_le_D).trans hD_le
      have hD'_sq_le_N : (D' : ℝ) ^ 2 ≤ (1 / 1000000 : ℝ) * N := by
        have hD'_sqrt : (D' : ℝ) ≤ (1 / 1000 : ℝ) * Real.sqrt N := by
          have hdiv : (2 / 1000 : ℝ) * Real.sqrt N / kr ≤ (1 / 1000 : ℝ) * Real.sqrt N := by
            rw [div_le_iff₀ hkr_pos]
            nlinarith [Real.sqrt_nonneg N]
          exact hD'_real.trans hdiv
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg D') hD'_sqrt 2
        have hrhs : ((1 / 1000 : ℝ) * Real.sqrt N) ^ 2 = (1 / 1000000 : ℝ) * N := by
          rw [mul_pow, Real.sq_sqrt hN0]; ring
        linarith
      have hD'_sq_nat : D' ^ 2 ≤ L.card := by
        have h1 : ((D' ^ 2 : ℕ) : ℝ) ≤ (L.card : ℝ) := by
          have : (D' : ℝ) ^ 2 ≤ N := by linarith only [hD'_sq_le_N, hN0]
          simpa [N, Nat.cast_pow] using this
        exact Nat.cast_le.mp h1
      -- Split `L = L_on ∪ L_tr` and `P_on` into `P_tr` and `P_surf`.
      let L_on := L.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x fs.prod = 0
      let L_tr := L.filter fun ℓ ↦ ¬(∀ x ∈ ℓ, MvPolynomial.eval x fs.prod = 0)
      let k_on : ℕ := max 2 (k / 2)
      let k_tr : ℕ := k + 1 - k_on
      have hk_on2 : 2 ≤ k_on := le_max_left 2 (k / 2)
      have hk_tr1 : 1 ≤ k_tr := by omega
      have hk_le_3kon : k ≤ 3 * k_on := by omega
      have hk_le_2ktr : k ≤ 2 * k_tr := by omega
      have hk_ontr : k_on + k_tr = k + 1 := by omega
      let P_tr := P_on.filter fun p ↦ k_tr ≤ (L_tr.filter fun ℓ ↦ p ∈ ℓ).card
      let P_surf := P_on.filter fun p ↦ k_on ≤ (L_on.filter fun ℓ ↦ p ∈ ℓ).card
      have hPon_cov : P_on ⊆ P_tr ∪ P_surf := by
        intro p hp
        rw [Finset.mem_union]
        have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
        have hcovL : L.filter (fun ℓ ↦ p ∈ ℓ) ⊆
            (L_tr.filter fun ℓ ↦ p ∈ ℓ) ∪ (L_on.filter fun ℓ ↦ p ∈ ℓ) := by
          intro ℓ hℓ
          rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hpℓ⟩
          rw [Finset.mem_union]
          by_cases hsub : ∀ x ∈ ℓ, MvPolynomial.eval x fs.prod = 0
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓL, hsub⟩, hpℓ⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓL, hsub⟩, hpℓ⟩)
        have hsum_L := (Finset.card_le_card hcovL).trans (Finset.card_union_le _ _)
        have hkp := hP_rich p hpP
        by_cases htr : k_tr ≤ (L_tr.filter fun ℓ ↦ p ∈ ℓ).card
        · exact Or.inl (Finset.mem_filter.mpr ⟨hp, htr⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by omega⟩)
      -- Transversal points `P_tr`: bounded by `D' * N / k_tr ≤ E`.
      have hPtr_le : (P_tr.card : ℝ) ≤ E := by
        have hnat : k_tr * P_tr.card ≤ D' * L_tr.card :=
          double_count_incidence_bound P_tr L_tr k_tr D'
            (fun p hp ↦ (Finset.mem_filter.mp hp).2)
            (fun ℓ hℓ ↦ by
              rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hnot⟩
              have hsub : P_tr.filter (fun p ↦ p ∈ ℓ) ⊆
                  P_tr.filter (fun p ↦ p ∈ ℓ ∧ MvPolynomial.eval p fs.prod = 0) := by
                intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hp_tr, hpℓ⟩
                have hp_on := (Finset.mem_filter.mp hp_tr).1
                have hf0 := (heval_f p).mpr (Finset.mem_filter.mp hp_on).2
                exact Finset.mem_filter.mpr ⟨hp_tr, hpℓ, (hfs_zero p).mpr hf0⟩
              exact (Finset.card_le_card hsub).trans
                (IsAffineLine.card_filter_zeroSet_le_totalDegree (hL ℓ hℓL) hnot P_tr))
        have hnat2 : k * P_tr.card ≤ 2 * D' * L.card := by
          have hLtr_le : L_tr.card ≤ L.card := Finset.card_filter_le _ _
          have h1 : k * P_tr.card ≤ 2 * (k_tr * P_tr.card) := by
            calc k * P_tr.card ≤ (2 * k_tr) * P_tr.card := Nat.mul_le_mul_right _ hk_le_2ktr
              _ = 2 * (k_tr * P_tr.card) := by ring
          calc k * P_tr.card ≤ 2 * (D' * L_tr.card) :=
                h1.trans (Nat.mul_le_mul_left 2 hnat)
            _ ≤ 2 * (D' * L.card) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D' hLtr_le)
            _ = 2 * D' * L.card := by ring
        have hreal : kr * (P_tr.card : ℝ) ≤ 2 * (D' : ℝ) * N := by
          have hcast := Nat.cast_le (α := ℝ).mpr hnat2
          simpa [kr, N, Nat.cast_mul] using hcast
        have hDN : 2 * (D' : ℝ) * N ≤ (4 / 1000 : ℝ) * (N * Real.sqrt N / kr) := by
          have h1 := mul_le_mul_of_nonneg_right hD'_real hN0
          have h2 : 2 * ((2 / 1000 : ℝ) * Real.sqrt N / kr * N) =
              (4 / 1000 : ℝ) * (N * Real.sqrt N / kr) := by ring
          linarith only [h1, h2]
        have hdiv : (P_tr.card : ℝ) ≤ ((4 / 1000 : ℝ) * (N * Real.sqrt N / kr)) / kr :=
          (le_div_iff₀' hkr_pos).mpr (hreal.trans hDN)
        have hsimp : ((4 / 1000 : ℝ) * (N * Real.sqrt N / kr)) / kr =
            (4 / 1000 : ℝ) * (N * Real.sqrt N / kr ^ 2) := by ring
        dsimp only [E]
        linarith only [hdiv, hsimp, hE1, hE2, hE3]
      -- On-surface points `P_surf`: split into `P_bad`, `P_sing`, `P_reg_lo`, `P_reg_hi`.
      have hPsurf_van : ∀ p ∈ P_surf, MvPolynomial.eval p fs.prod = 0 := by
        intro p hp
        have hp_on := (Finset.mem_filter.mp hp).1
        exact (hfs_zero p).mpr ((heval_f p).mpr (Finset.mem_filter.mp hp_on).2)
      have hPsurf_rich : ∀ p ∈ P_surf, k_on ≤ (L_on.filter fun ℓ ↦ p ∈ ℓ).card :=
        fun p hp ↦ (Finset.mem_filter.mp hp).2
      let k₁ : ℕ := max 2 (k_on / 2)
      let k₂ : ℕ := k_on + 1 - k₁
      have hk1_ge2 : 2 ≤ k₁ := le_max_left 2 (k_on / 2)
      have hk1_k2 : k₁ + k₂ = k_on + 1 := by omega
      have hk_le_6k1 : k ≤ 6 * k₁ := by omega
      have hk_le_6k2 : k ≤ 6 * k₂ := by omega
      obtain ⟨L_bad, P_sing, P_reg_hi, hLbad_sub_on, hLbad_card, hPsing_mem, hPhi_mem,
          hsing_nat, hhi_nat⟩ :=
        reg_hi_and_sing_bound_3d hfs_irr hfs_pw hfs_sum L_on
          (fun ℓ hℓ ↦ ⟨hL ℓ (Finset.mem_filter.mp hℓ).1, (Finset.mem_filter.mp hℓ).2⟩)
          P_surf hk_on2 hk1_ge2 hk1_k2 hPsurf_van hPsurf_rich
      have hLbad_sub_L : L_bad ⊆ L := hLbad_sub_on.trans (Finset.filter_subset _ _)
      -- Apply strong IH ONCE to `(L_bad, k₁)`.
      have hLbad_real : (L_bad.card : ℝ) ≤ (41 / 1000000 : ℝ) * N := by
        have h1 : (L_bad.card : ℝ) ≤ 41 * (D' : ℝ) ^ 2 := by
          have hcast := Nat.cast_le (α := ℝ).mpr hLbad_card
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        linarith only [h1, hD'_sq_le_N]
      have hLbad_lt_n : L_bad.card < n := by
        rw [← hLcard]
        have hlt_r : (L_bad.card : ℝ) < N := by linarith only [hLbad_real, hN_ge1]
        exact Nat.cast_lt.mp hlt_r
      have hIH_bad : ((richPoints3D L_bad k₁).card : ℝ) ≤ ((10 : ℝ) ^ 16 / 100) * E := by
        have hih := ih L_bad.card hLbad_lt_n L_bad rfl
          (fun ℓ hℓ ↦ hL ℓ (hLbad_sub_L hℓ))
          (fun a b c d habc S hS hvan ↦ hplane a b c d habc S (hS.trans hLbad_sub_L) hvan)
          (fun f hf S hS hvan ↦ hquad f hf S (hS.trans hLbad_sub_L) hvan)
          k₁ hk1_ge2
        have hk1_ge : kr / 6 ≤ (k₁ : ℝ) := by
          have h6 : kr ≤ 6 * (k₁ : ℝ) := by
            have hcast := Nat.cast_le (α := ℝ).mpr hk_le_6k1
            simpa [kr, Nat.cast_mul] using hcast
          linarith only [h6]
        have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by linarith only [hk1_ge, hkr_pos]
        have hsqrt_bad : Real.sqrt (L_bad.card : ℝ) ≤ Real.sqrt N :=
          Real.sqrt_le_sqrt (by linarith only [hLbad_real, hN0])
        have ht1 : (L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 ≤
            (1 / 100 : ℝ) * (N * Real.sqrt N / kr ^ 2) := by
          have hnum : (L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) ≤
              ((41 / 1000000 : ℝ) * N) * Real.sqrt N :=
            mul_le_mul hLbad_real hsqrt_bad (Real.sqrt_nonneg _)
              (mul_nonneg (by norm_num) hN0)
          have hden : (kr / 6) ^ 2 ≤ (k₁ : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hkr_pos]) hk1_ge 2
          have hdiv := div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hN0) (Real.sqrt_nonneg N))
            hnum (sq_pos_of_pos (by linarith only [hkr_pos])) hden
          have hrew : ((41 / 1000000 : ℝ) * N) * Real.sqrt N / (kr / 6) ^ 2 =
              (1476 / 1000000 : ℝ) * (N * Real.sqrt N / kr ^ 2) := by ring
          linarith only [hdiv, hrew, hE1]
        have ht2 : (L_bad.card : ℝ) * Br / (k₁ : ℝ) ^ 3 ≤ (1 / 100 : ℝ) * (N * Br / kr ^ 3) := by
          have hnum : (L_bad.card : ℝ) * Br ≤ ((41 / 1000000 : ℝ) * N) * Br :=
            mul_le_mul_of_nonneg_right hLbad_real (Nat.cast_nonneg _)
          have hden : (kr / 6) ^ 3 ≤ (k₁ : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by linarith only [hkr_pos]) hk1_ge 3
          have hdiv := div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hN0) (Nat.cast_nonneg B))
            hnum (pow_pos (by linarith only [hkr_pos]) 3) hden
          have hrew : ((41 / 1000000 : ℝ) * N) * Br / (kr / 6) ^ 3 =
              (8856 / 1000000 : ℝ) * (N * Br / kr ^ 3) := by ring
          linarith only [hdiv, hrew, hE2]
        have ht3 : (L_bad.card : ℝ) / (k₁ : ℝ) ≤ (1 / 100 : ℝ) * (N / kr) := by
          have hdiv := div_le_div₀ (mul_nonneg (by norm_num) hN0) hLbad_real
            (by linarith only [hkr_pos]) hk1_ge
          have hrew : ((41 / 1000000 : ℝ) * N) / (kr / 6) = (246 / 1000000 : ℝ) * (N / kr) := by
            ring
          linarith only [hdiv, hrew, hE3]
        have hsum_t : (L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 +
            (L_bad.card : ℝ) * Br / (k₁ : ℝ) ^ 3 + (L_bad.card : ℝ) / (k₁ : ℝ) ≤
            (1 / 100 : ℝ) * E := by
          dsimp only [E]; linarith only [ht1, ht2, ht3]
        have hmul := mul_le_mul_of_nonneg_left hsum_t (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 16)
        linarith only [hih, hmul]
      -- Bound singular good points `P_sing`.
      have hPsing_le : (P_sing.card : ℝ) ≤ E := by
        have hnat2 : k * P_sing.card ≤ 6 * D' * L.card := by
          have h1 : k * P_sing.card ≤ 6 * (k₂ * P_sing.card) := by
            calc k * P_sing.card ≤ (6 * k₂) * P_sing.card := Nat.mul_le_mul_right _ hk_le_6k2
              _ = 6 * (k₂ * P_sing.card) := by ring
          calc k * P_sing.card ≤ 6 * (D' * L_on.card) := h1.trans (Nat.mul_le_mul_left 6 hsing_nat)
            _ ≤ 6 * (D' * L.card) :=
                Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left D' (Finset.card_filter_le _ _))
            _ = 6 * D' * L.card := by ring
        have hreal : kr * (P_sing.card : ℝ) ≤ 6 * (D' : ℝ) * N := by
          have hcast := Nat.cast_le (α := ℝ).mpr hnat2
          simpa [kr, N, Nat.cast_mul] using hcast
        have hDN : 6 * (D' : ℝ) * N ≤ (12 / 1000 : ℝ) * (N * Real.sqrt N / kr) := by
          have h1 := mul_le_mul_of_nonneg_right hD'_real hN0
          have h2 : 6 * ((2 / 1000 : ℝ) * Real.sqrt N / kr * N) =
              (12 / 1000 : ℝ) * (N * Real.sqrt N / kr) := by ring
          linarith only [h1, h2]
        have hdiv : (P_sing.card : ℝ) ≤ ((12 / 1000 : ℝ) * (N * Real.sqrt N / kr)) / kr :=
          (le_div_iff₀' hkr_pos).mpr (hreal.trans hDN)
        have hsimp : ((12 / 1000 : ℝ) * (N * Real.sqrt N / kr)) / kr =
            (12 / 1000 : ℝ) * (N * Real.sqrt N / kr ^ 2) := by ring
        dsimp only [E]
        linarith only [hdiv, hsimp, hE1, hE2, hE3]
      -- Bound regular degree `≤ 2` points `P_reg_lo`.
      let P_reg_lo := P_surf.filter fun p ↦
        (∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0) ∧
        ∃ i : Fin fs.length, MvPolynomial.eval p (fs.get i) = 0 ∧ (fs.get i).totalDegree ≤ 2
      have hPreg_lo_le : (P_reg_lo.card : ℝ) ≤ 2 * (10 : ℝ) ^ 8 * E := by
        have h0 := reg_lo_bound_3d hfs_irr hfs_pw hfs_sum L L_on (Finset.filter_subset _ _) hL
          (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2) B hplane hquad P_surf hk_on2 hPsurf_van
          hPsurf_rich hD'_sq_nat
        have hkon_ge : kr / 3 ≤ (k_on : ℝ) := by
          have h3 : kr ≤ 3 * (k_on : ℝ) := by
            have hcast := Nat.cast_le (α := ℝ).mpr hk_le_3kon
            simpa [kr, Nat.cast_mul] using hcast
          linarith only [h3]
        have ht1 : 2 * N * Br / (k_on : ℝ) ^ 3 ≤ 54 * (N * Br / kr ^ 3) := by
          have hden : (kr / 3) ^ 3 ≤ (k_on : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by linarith only [hkr_pos]) hkon_ge 3
          have hdiv := div_le_div_of_nonneg_left
            (show 0 ≤ 2 * N * Br from
              mul_nonneg (mul_nonneg (by norm_num) hN0) (Nat.cast_nonneg B))
            (pow_pos (by linarith only [hkr_pos]) 3) hden
          have hrew : 2 * N * Br / (kr / 3) ^ 3 = 54 * (N * Br / kr ^ 3) := by ring
          linarith only [hdiv, hrew]
        have ht2 : 2 * N / (k_on : ℝ) ≤ 6 * (N / kr) := by
          have hdiv := div_le_div_of_nonneg_left
            (show 0 ≤ 2 * N from mul_nonneg (by norm_num) hN0)
            (by linarith only [hkr_pos]) hkon_ge
          have hrew : 2 * N / (kr / 3) = 6 * (N / kr) := by ring
          linarith only [hdiv, hrew]
        change (P_reg_lo.card : ℝ) ≤ 2 * (10 : ℝ) ^ 8 * E
        have h0' : (P_reg_lo.card : ℝ) ≤
            2000000 * (2 * N * Br / (k_on : ℝ) ^ 3 + 2 * N / (k_on : ℝ)) := h0
        dsimp only [E]
        linarith only [h0', ht1, ht2, hE1, hE2, hE3]
      -- Bound regular degree `≥ 3` good points `P_reg_hi`.
      have hPreg_hi_le : (P_reg_hi.card : ℝ) ≤ E := by
        have hnat2 : k * P_reg_hi.card ≤ 480 * D' * L.card := by
          have h1 : k * P_reg_hi.card ≤ 6 * (k₂ * P_reg_hi.card) := by
            calc k * P_reg_hi.card ≤ (6 * k₂) * P_reg_hi.card := Nat.mul_le_mul_right _ hk_le_6k2
              _ = 6 * (k₂ * P_reg_hi.card) := by ring
          have h2 : L_on.card + D' ^ 2 ≤ 2 * L.card := by
            have hLon_le : L_on.card ≤ L.card := Finset.card_filter_le _ _
            omega
          calc k * P_reg_hi.card ≤ 6 * (40 * D' * (L_on.card + D' ^ 2)) :=
                h1.trans (Nat.mul_le_mul_left 6 hhi_nat)
            _ ≤ 6 * (40 * D' * (2 * L.card)) :=
                Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (40 * D') h2)
            _ = 480 * D' * L.card := by ring
        have hreal : kr * (P_reg_hi.card : ℝ) ≤ 480 * (D' : ℝ) * N := by
          have hcast := Nat.cast_le (α := ℝ).mpr hnat2
          simpa [kr, N, Nat.cast_mul] using hcast
        have hDN : 480 * (D' : ℝ) * N ≤ (960 / 1000 : ℝ) * (N * Real.sqrt N / kr) := by
          have h1 := mul_le_mul_of_nonneg_right hD'_real hN0
          have h2 : 480 * ((2 / 1000 : ℝ) * Real.sqrt N / kr * N) =
              (960 / 1000 : ℝ) * (N * Real.sqrt N / kr) := by ring
          linarith only [h1, h2]
        have hdiv : (P_reg_hi.card : ℝ) ≤ ((960 / 1000 : ℝ) * (N * Real.sqrt N / kr)) / kr :=
          (le_div_iff₀' hkr_pos).mpr (hreal.trans hDN)
        have hsimp : ((960 / 1000 : ℝ) * (N * Real.sqrt N / kr)) / kr =
            (960 / 1000 : ℝ) * (N * Real.sqrt N / kr ^ 2) := by ring
        dsimp only [E]
        linarith only [hdiv, hsimp, hE1, hE2, hE3]
      -- Cover `P_surf` by `richPoints3D L_bad k₁ ∪ P_sing ∪ P_reg_lo ∪ P_reg_hi`.
      have hPsurf_cov : P_surf ⊆
          richPoints3D L_bad k₁ ∪ P_sing ∪ P_reg_lo ∪ P_reg_hi := by
        intro p hp
        by_cases hb : p ∈ richPoints3D L_bad k₁
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hb))
        · by_cases hreg : ∃ m : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv m fs.prod) ≠ 0
          · obtain ⟨i, hpi, _, _, _⟩ := unique_factor_of_regular_prod (hPsurf_van p hp) hreg
            by_cases h2 : (fs.get i).totalDegree ≤ 2
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              exact Finset.mem_filter.mpr ⟨hp, hreg, i, hpi, h2⟩
            · exact Finset.mem_union_right _
                (hPhi_mem p hp hb hreg ⟨i, hpi, by omega⟩)
          · push Not at hreg
            exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (hPsing_mem p hp hb hreg)))
      -- Final union bound and absorption of `m / 2` and `(10^16 / 100) * E`.
      have hP_tot_nat : P.card ≤ P_off.card + P_tr.card +
          (richPoints3D L_bad k₁).card + P_sing.card + P_reg_lo.card + P_reg_hi.card := by
        have h1 : P.card ≤ P_off.card + P_on.card := by
          calc P.card ≤ (P_off ∪ P_on).card := by
                refine Finset.card_le_card fun x hx ↦ ?_
                rw [Finset.mem_union]
                by_cases hall : ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0
                · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hall⟩)
                · push Not at hall
                  exact Or.inr (Finset.mem_filter.mpr ⟨hx, hall⟩)
            _ ≤ P_off.card + P_on.card := Finset.card_union_le _ _
        have h2 : P_on.card ≤ P_tr.card + P_surf.card :=
          (Finset.card_le_card hPon_cov).trans (Finset.card_union_le _ _)
        have h3 : P_surf.card ≤ (richPoints3D L_bad k₁).card + P_sing.card +
            P_reg_lo.card + P_reg_hi.card := by
          calc P_surf.card
              ≤ (richPoints3D L_bad k₁ ∪ P_sing ∪ P_reg_lo ∪ P_reg_hi).card :=
                Finset.card_le_card hPsurf_cov
            _ ≤ (richPoints3D L_bad k₁ ∪ P_sing ∪ P_reg_lo).card + P_reg_hi.card :=
                Finset.card_union_le _ _
            _ ≤ (richPoints3D L_bad k₁ ∪ P_sing).card + P_reg_lo.card + P_reg_hi.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ (richPoints3D L_bad k₁).card + P_sing.card + P_reg_lo.card + P_reg_hi.card :=
                Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        omega
      have hP_tot_real : m ≤ (P_off.card : ℝ) + (P_tr.card : ℝ) +
          ((richPoints3D L_bad k₁).card : ℝ) + (P_sing.card : ℝ) +
          (P_reg_lo.card : ℝ) + (P_reg_hi.card : ℝ) := by
        have hcast := Nat.cast_le (α := ℝ).mpr hP_tot_nat
        simpa [m, Nat.cast_add] using hcast
      have hE_nonneg : 0 ≤ E := add_nonneg (add_nonneg hE1 hE2) hE3
      change m ≤ (10 : ℝ) ^ 16 * E
      linarith only [hP_tot_real, hPoff_le, hPtr_le, hIH_bad, hPsing_le, hPreg_lo_le,
        hPreg_hi_le, hE_nonneg]

end PaperLib.Configuration
