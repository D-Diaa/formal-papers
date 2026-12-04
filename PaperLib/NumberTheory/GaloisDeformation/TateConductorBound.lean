module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal

import PaperLib.NumberTheory.GaloisDeformation.TateDiscriminantBound
import Mathlib.Tactic

/-!
# Silverman–Ogg Discriminant Bounds for Type I*ₙ Reduction in Residue Characteristic Two

This module establishes the sharp upper bound on the discriminant valuation of a Tate-terminal
Weierstrass model over a discrete valuation ring of residue characteristic two when the reduction
symbol is of type `I^*_n`.

## Main results

- `PaperLib.NumberTheory.TateConductor.addVal_Δ_le_of_isTateTerminal_IStar`

## References

- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer
  (1994), Theorems IV.10.4 and IV.11.1.
- P. Lockhart, M. Rosen, and J. H. Silverman, *An upper bound for the conductor of an elliptic
  curve*, J. Algebraic Geom. 2 (1993), 569–601.
-/

public section

namespace PaperLib.NumberTheory.TateConductor

open TateDiscriminant

/-- An odd natural number cast to `ℕ∞` cannot equal `2 • x`. -/
lemma ne_two_nsmul_of_odd {a : ℕ} (ha : a % 2 = 1) (x : ℕ∞) :
    ((a : ℕ) : ℕ∞) ≠ 2 • x := by
  by_cases hx : x < ⊤
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hx)
    rw [← hn]; simp only [nsmul_eq_mul]; norm_cast; omega
  · rw [not_lt, top_le_iff] at hx; rw [hx]; simp

/-- Cancel a positive scalar factor `k` in `k * m ≤ k • v x`. -/
lemma le_addVal_of_mul_le_nsmul {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {k m : ℕ} {x : R} (hk : 0 < k)
    (h : ((k * m : ℕ) : ℕ∞) ≤ k • v x) : (m : ℕ∞) ≤ v x := by
  by_cases hx : v x < ⊤
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hx)
    rw [← hn] at h ⊢; simp only [nsmul_eq_mul] at h; norm_cast at h ⊢
    exact Nat.le_of_mul_le_mul_left h hk
  · rw [not_lt, top_le_iff] at hx; rw [hx]; exact le_top

/-- Deduce `m ≤ v x` from `2 * m - 1 ≤ v (x ^ 2)`. -/
lemma le_addVal_of_two_mul_sub_one_le_sq {R : Type*} [CommRing R]
    (v : AddValuation R ℕ∞) {m : ℕ} {x : R}
    (h : ((2 * m - 1 : ℕ) : ℕ∞) ≤ v (x ^ 2)) : (m : ℕ∞) ≤ v x := by
  by_cases hx : v x < ⊤
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hx)
    rw [AddValuation.map_pow, ← hn] at h; simp only [nsmul_eq_mul] at h
    norm_cast at h; rw [← hn]; norm_cast; omega
  · rw [not_lt, top_le_iff] at hx; rw [hx]; exact le_top

/-- Ultrametric equality `v (x + y) = min (v x) (v y)` when `v x ≠ v y`. -/
lemma addVal_add_of_distinct_val {R : Type*} [Ring R] (v : AddValuation R ℕ∞)
    {x y : R} (h : v x ≠ v y) : v (x + y) = min (v x) (v y) := by
  rcases lt_trichotomy (v x) (v y) with hlt | heq | hgt
  · rw [v.map_add_eq_of_lt_left hlt, min_eq_left hlt.le]
  · exact absurd heq h
  · rw [v.map_add_eq_of_lt_right hgt, min_eq_right hgt.le]

/-- Ultrametric equality `v (x - y) = min (v x) (v y)` when `v x ≠ v y`. -/
lemma addVal_sub_of_distinct_val {R : Type*} [Ring R] (v : AddValuation R ℕ∞)
    {x y : R} (h : v x ≠ v y) : v (x - y) = min (v x) (v y) := by
  rw [sub_eq_add_neg, addVal_add_of_distinct_val v (by rwa [AddValuation.map_neg]),
    AddValuation.map_neg]

/-- Upper bound on `v Δ` from `1728 * Δ = c₄ ^ 3 - c₆ ^ 2` when `v (c₄ ^ 3) ≠ v (c₆ ^ 2)`. -/
lemma addVal_Δ_le_of_c₄_c₆_distinct {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ k : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (hmin : min (IsDiscreteValuationRing.addVal R (W.c₄ ^ 3))
      (IsDiscreteValuationRing.addVal R (W.c₆ ^ 2)) ≤ ((6 * e₂ + k : ℕ) : ℕ∞))
    (hne : IsDiscreteValuationRing.addVal R (W.c₄ ^ 3) ≠
      IsDiscreteValuationRing.addVal R (W.c₆ ^ 2)) :
    IsDiscreteValuationRing.addVal R W.Δ ≤ ((k : ℕ) : ℕ∞) := by
  set v := IsDiscreteValuationRing.addVal R
  have hv1728 : v 1728 = ((6 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 6) (b := 3) (by norm_num)
  have hsum : ((6 * e₂ : ℕ) : ℕ∞) + v W.Δ ≤ ((6 * e₂ + k : ℕ) : ℕ∞) := by
    calc ((6 * e₂ : ℕ) : ℕ∞) + v W.Δ = v 1728 + v W.Δ := by rw [hv1728]
      _ = v (1728 * W.Δ) := (AddValuation.map_mul _ _ _).symm
      _ = v (W.c₄ ^ 3 - W.c₆ ^ 2) := by rw [mul_1728_Δ_eq]
      _ = min (v (W.c₄ ^ 3)) (v (W.c₆ ^ 2)) := addVal_sub_of_distinct_val v hne
      _ ≤ ((6 * e₂ + k : ℕ) : ℕ∞) := hmin
  by_cases hΔ : v W.Δ < ⊤
  · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top v hΔ
    rw [hd] at hsum ⊢; norm_cast at hsum ⊢; omega
  · rw [not_lt, top_le_iff] at hΔ; rw [hΔ] at hsum
    exfalso
    exact ENat.top_ne_natCast (6 * e₂ + k) (top_le_iff.mp (by
      have htop : ((6 * e₂ : ℕ) : ℕ∞) + ⊤ = ⊤ := add_top _
      rwa [htop] at hsum)).symm

/-- Determine `v c₆ = 3 * m` from `v c₄ = 2 * m` when `v Δ ≥ 6 * e₂ + k + 1` and
`6 * m ≤ 12 * e₂ + k`. -/
lemma addVal_c₆_of_c₄_eq_two_mul_of_le_Δ {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ m k : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (hc₄ : IsDiscreteValuationRing.addVal R W.c₄ = ((2 * m : ℕ) : ℕ∞))
    (hm : 6 * m ≤ 12 * e₂ + k)
    (hΔ : ((6 * e₂ + k + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ) :
    IsDiscreteValuationRing.addVal R W.c₆ = ((3 * m : ℕ) : ℕ∞) := by
  set v := IsDiscreteValuationRing.addVal R
  have hc4_pow : v (W.c₄ ^ 3) = ((6 * m : ℕ) : ℕ∞) := by
    rw [AddValuation.map_pow, hc₄]; simp only [nsmul_eq_mul]; push_cast; ring
  have hm' : ((6 * m : ℕ) : ℕ∞) ≤ ((6 * e₂ + (6 * e₂ + k) : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  have hlt : ¬ v (W.c₆ ^ 2) < ((6 * m : ℕ) : ℕ∞) := by
    intro hlt
    have hne : v (W.c₄ ^ 3) ≠ v (W.c₆ ^ 2) := by rw [hc4_pow]; exact ne_of_gt hlt
    have hle := addVal_Δ_le_of_c₄_c₆_distinct W h2 h3 (k := 6 * e₂ + k)
      (le_trans (min_le_right _ _) (le_trans hlt.le hm')) hne
    have hltΔ : ((6 * e₂ + k + 1 : ℕ) : ℕ∞) ≤ ((6 * e₂ + k : ℕ) : ℕ∞) := le_trans hΔ hle
    norm_cast at hltΔ; omega
  have hgt : ¬ ((6 * m : ℕ) : ℕ∞) < v (W.c₆ ^ 2) := by
    intro hgt
    have hne : v (W.c₄ ^ 3) ≠ v (W.c₆ ^ 2) := by rw [hc4_pow]; exact ne_of_lt hgt
    have hle := addVal_Δ_le_of_c₄_c₆_distinct W h2 h3 (k := 6 * e₂ + k)
      (le_trans (min_le_left _ _) (by rw [hc4_pow]; exact hm')) hne
    have hltΔ : ((6 * e₂ + k + 1 : ℕ) : ℕ∞) ≤ ((6 * e₂ + k : ℕ) : ℕ∞) := le_trans hΔ hle
    norm_cast at hltΔ; omega
  have hsq : v (W.c₆ ^ 2) = ((6 * m : ℕ) : ℕ∞) :=
    le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
  have hc6_lt : v W.c₆ < ⊤ := by
    by_contra h; rw [not_lt, top_le_iff] at h
    rw [AddValuation.map_pow, h] at hsq
    have h2top : (2 • (⊤ : ℕ∞)) = ⊤ := by simp
    rw [h2top] at hsq
    exact ENat.top_ne_natCast (6 * m) hsq
  obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v hc6_lt
  rw [AddValuation.map_pow, hn] at hsq; simp only [nsmul_eq_mul] at hsq; norm_cast at hsq
  rw [hn]; congr 1; omega

/-- Show `1 ≤ v x₀` for an approximate singular point `(x₀, y₀)` when `v(2) > 0` and `v(3) = 0`. -/
lemma one_le_addVal_x₀_of_approx {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (ha₁ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₁)
    (ha₄ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₄)
    {x₀ y₀ : R}
    (ha4' : ((1 : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal R (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)) :
    ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x₀ := by
  set v := IsDiscreteValuationRing.addVal R
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : v x₀ = 0 := by
    obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hlt le_top)
    rw [hn] at hlt ⊢; norm_cast at hlt ⊢; omega
  have hv_lead : v (3 * x₀ ^ 2) = 0 := by
    rw [AddValuation.map_mul, h3, AddValuation.map_pow, hx0, smul_zero, add_zero]
  have hv_rest : ((1 : ℕ) : ℕ∞) ≤ v (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by
    refine addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ha₄) ?_
    · rw [AddValuation.map_mul, AddValuation.map_mul, h2]
      exact le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) bot_le) bot_le
    · rw [AddValuation.map_mul]; exact le_trans ha₁ le_self_add
  have hv_tot : v (3 * x₀ ^ 2 + (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)) = 0 := by
    have hlt : v (3 * x₀ ^ 2) < v (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by
      rw [hv_lead]; exact lt_of_lt_of_le (by decide) hv_rest
    exact (addVal_add_of_lt_left v hlt).trans hv_lead
  have heq : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ =
      3 * x₀ ^ 2 + (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by ring
  rw [heq, hv_tot] at ha4'
  exact absurd ha4' (by decide)

private lemma not_gt_Δ_IStar_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (hterm : W.IsTateTerminal ϖ (.IStar 0))
    (hΔ : ((6 * e₂ + 7 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ) :
    False := by
  set v := IsDiscreteValuationRing.addVal R
  rw [WeierstrassCurve.isTateTerminal_IStar_zero] at hterm
  rcases hterm with ⟨ha₁_d, ha₂_d, ha₃_d, ha₄_d, ha₆_d, hdiscr⟩
  have ha₁ : ((1 : ℕ) : ℕ∞) ≤ v W.a₁ := coe_le_addVal_of_dvd hϖ ha₁_d
  have ha₂ : ((1 : ℕ) : ℕ∞) ≤ v W.a₂ := coe_le_addVal_of_dvd hϖ ha₂_d
  have ha₃ : ((2 : ℕ) : ℕ∞) ≤ v W.a₃ := (pow_dvd_iff_le_addVal hϖ 2 W.a₃).mp ha₃_d
  have ha₄ : ((2 : ℕ) : ℕ∞) ≤ v W.a₄ := (pow_dvd_iff_le_addVal hϖ 2 W.a₄).mp ha₄_d
  have ha₆ : ((3 : ℕ) : ℕ∞) ≤ v W.a₆ := (pow_dvd_iff_le_addVal hϖ 3 W.a₆).mp ha₆_d
  have hdiscr_lt : v ({ a := (1 : R), b := W.a₂, c := W.a₄, d := W.a₆ } : Cubic R).discr < 7 :=
    (not_pow_dvd_iff_addVal_lt hϖ 7 _).mp hdiscr
  have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
  have hΔ' : ((6 * e₂ + 6 + 1 : ℕ) : ℕ∞) ≤ v W.Δ := hΔ
  rcases addVal_c₄_c₆_of_gt_Δ W h2 h3 hΔ' with ⟨hc₄, hc₆⟩ | ⟨m, hm, hc₄, hc₆⟩
  · have hc4_ge : ((4 * e₂ + 3 : ℕ) : ℕ∞) ≤ v W.c₄ := by
      by_cases htop : v W.c₄ < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        rw [hn] at hc₄ ⊢; simp only [nsmul_eq_mul] at hc₄; norm_cast at hc₄ ⊢; omega
      · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
    have hc6_ge : ((6 * e₂ + 4 : ℕ) : ℕ∞) ≤ v W.c₆ := by
      by_cases htop : v W.c₆ < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        rw [hn] at hc₆ ⊢; simp only [nsmul_eq_mul] at hc₆; norm_cast at hc₆ ⊢; omega
      · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
    have hb₂_1 := two_mul_add_one_le_addVal_b₂ W h2 h3 ha₁
      (le_trans (by decide) ha₄) (le_trans (by decide) ha₆)
      (le_trans (Nat.cast_le.mpr (by omega : 4 * e₂ + 1 ≤ 4 * e₂ + 3)) hc4_ge)
      (le_trans (Nat.cast_le.mpr (by omega : 6 * e₂ + 1 ≤ 6 * e₂ + 4)) hc6_ge)
    have ha₁_e : ((e₂ + 1 : ℕ) : ℕ∞) ≤ v W.a₁ := by
      have hsq : ((2 * (e₂ + 1) - 1 : ℕ) : ℕ∞) ≤ v (W.a₁ ^ 2) := by
        have heq : W.a₁ ^ 2 = W.b₂ - 4 * W.a₂ := by simp only [WeierstrassCurve.b₂]; ring
        rw [heq]
        refine addVal_sub_le_of_le v hb₂_1 ?_
        rw [AddValuation.map_mul, hv4]; exact coe_add_le_add (a := 2 * e₂) le_rfl ha₂
      exact le_addVal_of_two_mul_sub_one_le_sq v hsq
    have hv_a₃ : ((e₂ + 2 : ℕ) : ℕ∞) ≤ v W.a₃ := by
      have hb₂_2 : ((2 * e₂ + 1 : ℕ) : ℕ∞) ≤ v W.b₂ := hb₂_1
      have hb₄_2 : ((e₂ + 2 : ℕ) : ℕ∞) ≤ v W.b₄ := by
        rw [WeierstrassCurve.b₄]
        refine addVal_add_le_of_le v ?_ ?_
        · rw [AddValuation.map_mul, h2]; exact coe_add_le_add (a := e₂) le_rfl ha₄
        · rw [AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : e₂ + 2 ≤ e₂ + 1 + 2))
            (coe_add_le_add ha₁_e ha₃)
      have h216a3 : ((5 * e₂ + 3 : ℕ) : ℕ∞) ≤ v (216 * W.a₃ ^ 2) := by
        have heq : 216 * W.a₃ ^ 2 =
            -W.c₆ - W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 864 * W.a₆ := by
          simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₆]; ring
        rw [heq]
        refine addVal_sub_le_of_le v (addVal_add_le_of_le v (addVal_sub_le_of_le v ?_ ?_) ?_) ?_
        · rw [AddValuation.map_neg]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 3 ≤ 6 * e₂ + 4)) hc6_ge
        · rw [AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 3 ≤ 3 * (2 * e₂ + 1)))
            (coe_mul_le_nsmul 3 hb₂_2)
        · rw [AddValuation.map_mul, AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 2) (by norm_num)]
          exact le_trans
            (Nat.cast_le.mpr (by omega : 5 * e₂ + 3 ≤ 2 * e₂ + (2 * e₂ + 1) + (e₂ + 2)))
            (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl hb₂_2) hb₄_2)
        · rw [AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 5) (b := 3) (by norm_num)]
          exact coe_add_le_add (a := 5 * e₂) le_rfl ha₆
      rw [AddValuation.map_mul,
        addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 3) (by norm_num)] at h216a3
      have hsq : ((2 * (e₂ + 2) - 1 : ℕ) : ℕ∞) ≤ v (W.a₃ ^ 2) := by
        by_cases htop : v (W.a₃ ^ 2) < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at h216a3 ⊢; norm_cast at h216a3 ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact le_addVal_of_two_mul_sub_one_le_sq v hsq
    have hv288 : v 288 = ((5 * e₂ : ℕ) : ℕ∞) :=
      addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 5) (b := 2) (by norm_num)
    have hr6 : ((4 : ℕ) : ℕ∞) ≤ v (W.a₂ * W.a₄ - 3 * W.a₆) := by
      have hmul : ((5 * e₂ + 4 : ℕ) : ℕ∞) ≤ v (288 * (W.a₂ * W.a₄ - 3 * W.a₆)) := by
        have heq : 288 * (W.a₂ * W.a₄ - 3 * W.a₆) =
            W.c₆ + W.a₁ ^ 6 + 12 * W.a₁ ^ 4 * W.a₂ + 48 * W.a₁ ^ 2 * W.a₂ ^ 2 +
              64 * W.a₂ ^ 3 - 72 * W.a₁ ^ 2 * W.a₄ - 144 * W.a₂ * W.a₁ * W.a₃ -
              36 * W.a₁ ^ 3 * W.a₃ + 216 * W.a₃ ^ 2 := by
          simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆]; ring
        rw [heq]
        refine addVal_add_le_of_le v (addVal_sub_le_of_le v (addVal_sub_le_of_le v
          (addVal_sub_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v
            (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
        · exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 6 * e₂ + 4)) hc6_ge
        · rw [AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 6 * (e₂ + 1)))
            (coe_mul_le_nsmul 6 ha₁_e)
        · rw [AddValuation.map_mul, AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 1) (by norm_num),
            AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 2 * e₂ + 4 * (e₂ + 1) + 1))
            (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 4 ha₁_e)) ha₂)
        · rw [AddValuation.map_mul, AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 4) (b := 1) (by norm_num),
            AddValuation.map_pow, AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 4 * e₂ + 2 * (e₂ + 1) + 2 * 1))
            (coe_add_le_add (coe_add_le_add (a := 4 * e₂) le_rfl (coe_mul_le_nsmul 2 ha₁_e))
              (coe_mul_le_nsmul 2 ha₂))
        · rw [AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 6) (b := 0) (by norm_num),
            AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 6 * e₂ + 3 * 1))
            (coe_add_le_add (a := 6 * e₂) le_rfl (coe_mul_le_nsmul 3 ha₂))
        · rw [AddValuation.map_mul, AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 2) (by norm_num),
            AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 3 * e₂ + 2 * (e₂ + 1) + 2))
            (coe_add_le_add (coe_add_le_add (a := 3 * e₂) le_rfl (coe_mul_le_nsmul 2 ha₁_e)) ha₄)
        · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 4) (b := 2) (by norm_num)]
          exact le_trans
            (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 4 * e₂ + 1 + (e₂ + 1) + (e₂ + 2)))
            (coe_add_le_add (coe_add_le_add (coe_add_le_add (a := 4 * e₂) le_rfl ha₂) ha₁_e) hv_a₃)
        · rw [AddValuation.map_mul, AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 2) (by norm_num),
            AddValuation.map_pow]
          exact le_trans
            (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 2 * e₂ + 3 * (e₂ + 1) + (e₂ + 2)))
            (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 ha₁_e)) hv_a₃)
        · rw [AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 3) (by norm_num),
            AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 4 ≤ 3 * e₂ + 2 * (e₂ + 2)))
            (coe_add_le_add (a := 3 * e₂) le_rfl (coe_mul_le_nsmul 2 hv_a₃))
      rw [AddValuation.map_mul, hv288] at hmul
      by_cases htop : v (W.a₂ * W.a₄ - 3 * W.a₆) < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        rw [hn] at hmul ⊢; norm_cast at hmul ⊢; omega
      · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
    have hr6' : ((4 : ℕ) : ℕ∞) ≤ v (W.a₂ * W.a₄ + W.a₆) := by
      have heq : W.a₂ * W.a₄ + W.a₆ = (W.a₂ * W.a₄ - 3 * W.a₆) + 4 * W.a₆ := by ring
      rw [heq]; refine addVal_add_le_of_le v hr6 ?_
      rw [AddValuation.map_mul, hv4]
      exact le_trans (Nat.cast_le.mpr (by omega : 4 ≤ 2 * e₂ + 3))
        (coe_add_le_add (a := 2 * e₂) le_rfl ha₆)
    set r₆ := W.a₂ * W.a₄ + W.a₆
    have hdiscr_7 : ((7 : ℕ) : ℕ∞) ≤
        v ({ a := (1 : R), b := W.a₂, c := W.a₄, d := W.a₆ } : Cubic R).discr := by
      have heq : ({ a := (1 : R), b := W.a₂, c := W.a₄, d := W.a₆ } : Cubic R).discr =
          -26 * (W.a₂ * W.a₄) ^ 2 + 54 * W.a₂ * W.a₄ * r₆ - 27 * r₆ ^ 2 -
            4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ := by
        simp only [Cubic.discr, r₆]; ring
      rw [heq]
      have hv18 : ((1 : ℕ) : ℕ∞) ≤ v 18 := by
        rw [show (18 : R) = 2 * 9 by norm_num, AddValuation.map_mul, h2]
        exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) le_self_add
      have hv26 : ((1 : ℕ) : ℕ∞) ≤ v (-26 : R) := by
        rw [AddValuation.map_neg, show (26 : R) = 2 * 13 by norm_num, AddValuation.map_mul, h2]
        exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) le_self_add
      have hv54 : ((1 : ℕ) : ℕ∞) ≤ v 54 := by
        rw [show (54 : R) = 2 * 27 by norm_num, AddValuation.map_mul, h2]
        exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) le_self_add
      refine addVal_add_le_of_le v (addVal_sub_le_of_le v (addVal_sub_le_of_le v
        (addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_) ?_) ?_) ?_
      · rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_mul]
        exact coe_add_le_add hv26 (coe_mul_le_nsmul 2 (coe_add_le_add ha₂ ha₄))
      · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul]
        exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 1 + 1 + 2 + 4))
          (coe_add_le_add (coe_add_le_add (coe_add_le_add hv54 ha₂) ha₄) hr6')
      · rw [AddValuation.map_mul, AddValuation.map_pow]
        exact le_add_of_nonneg_of_le bot_le
          (le_trans (by decide) (coe_mul_le_nsmul 2 hr6'))
      · rw [AddValuation.map_mul, hv4, AddValuation.map_pow]
        exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 * e₂ + 3 * 2))
          (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 ha₄))
      · rw [AddValuation.map_mul, AddValuation.map_mul, hv4, AddValuation.map_pow]
        exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 * e₂ + 3 * 1 + 3))
          (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 ha₂)) ha₆)
      · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul]
        exact coe_add_le_add (coe_add_le_add (coe_add_le_add hv18 ha₂) ha₄) ha₆
    exact absurd (lt_of_le_of_lt hdiscr_7 hdiscr_lt) (lt_irrefl _)
  · obtain ⟨x₀, y₀, _, ha4', ha6'⟩ :=
      exists_approx_singular_point W h2 h3 ha₁ hc₄ hc₆ hΔ (a4Min := 3) (a6Min := 4)
        (by omega) (by omega) (by decide) (by decide)
    have hx₀ := one_le_addVal_x₀_of_approx W he₂ h2 h3 ha₁ (le_trans (by decide) ha₄)
      (le_trans (by decide) ha4')
    by_cases hx1 : v x₀ = 1
    · have hx1_pow2 : ((2 : ℕ) : ℕ∞) ≤ v (x₀ ^ 2) := by rw [AddValuation.map_pow, hx1]; simp
      have hx1_pow3 : ((3 : ℕ) : ℕ∞) ≤ v (x₀ ^ 3) := by rw [AddValuation.map_pow, hx1]; simp
      have hx1_pow4 : ((4 : ℕ) : ℕ∞) ≤ v (x₀ ^ 4) := by rw [AddValuation.map_pow, hx1]; simp
      have hx1_pow5 : ((5 : ℕ) : ℕ∞) ≤ v (x₀ ^ 5) := by rw [AddValuation.map_pow, hx1]; simp
      have hx1_pow6 : ((6 : ℕ) : ℕ∞) ≤ v (x₀ ^ 6) := by rw [AddValuation.map_pow, hx1]; simp
      have hy_2 : ((2 : ℕ) : ℕ∞) ≤ v y₀ := by
        have hy_sq : ((3 : ℕ) : ℕ∞) ≤ v (y₀ ^ 2) := by
          have heq : y₀ ^ 2 = (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) -
              (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by ring
          rw [heq]
          refine addVal_sub_le_of_le v (le_trans (by decide) ha6')
            (addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_) ha₆)
          · exact hx1_pow3
          · rw [AddValuation.map_mul]; exact coe_add_le_add ha₂ hx1_pow2
          · rw [AddValuation.map_mul]; exact coe_add_le_add ha₄ (b := 1) (by rw [hx1]; rfl)
        exact le_addVal_of_two_mul_sub_one_le_sq v (m := 2) hy_sq
      set r₄ := W.a₄ + 3 * x₀ ^ 2
      set r₆ := W.a₆ + W.a₂ * x₀ ^ 2 - 2 * x₀ ^ 3
      have hr4 : ((3 : ℕ) : ℕ∞) ≤ v r₄ := by
        have heq : r₄ = (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) -
            2 * W.a₂ * x₀ + W.a₁ * y₀ := by dsimp [r₄]; ring
        rw [heq]
        refine addVal_add_le_of_le v (addVal_sub_le_of_le v ha4' ?_) ?_
        · rw [AddValuation.map_mul, AddValuation.map_mul, h2, hx1]
          exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ e₂ + 1 + 1))
            (coe_add_le_add (coe_add_le_add (a := e₂) le_rfl ha₂) (b := 1) le_rfl)
        · rw [AddValuation.map_mul]; exact coe_add_le_add ha₁ hy_2
      have hr6 : ((4 : ℕ) : ℕ∞) ≤ v r₆ := by
        have heq : r₆ = (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) - y₀ ^ 2 -
            x₀ * (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
            2 * W.a₂ * x₀ ^ 2 - W.a₁ * x₀ * y₀ := by dsimp [r₆]; ring
        rw [heq]
        refine addVal_sub_le_of_le v (addVal_add_le_of_le v (addVal_sub_le_of_le v
          (addVal_sub_le_of_le v ha6' ?_) ?_) ?_) ?_
        · rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 2 hy_2
        · rw [AddValuation.map_mul, hx1]; exact coe_add_le_add (a := 1) le_rfl ha4'
        · rw [AddValuation.map_mul, AddValuation.map_mul, h2]
          exact le_trans (Nat.cast_le.mpr (by omega : 4 ≤ e₂ + 1 + 2))
            (coe_add_le_add (coe_add_le_add (a := e₂) le_rfl ha₂) hx1_pow2)
        · rw [AddValuation.map_mul, AddValuation.map_mul, hx1]
          exact coe_add_le_add (coe_add_le_add ha₁ (b := 1) le_rfl) hy_2
      have hdiscr_7 : ((7 : ℕ) : ℕ∞) ≤
          v ({ a := (1 : R), b := W.a₂, c := W.a₄, d := W.a₆ } : Cubic R).discr := by
        have hwa4 : W.a₄ = -3 * x₀ ^ 2 + r₄ := by dsimp [r₄]; ring
        have hwa6 : W.a₆ = -W.a₂ * x₀ ^ 2 + 2 * x₀ ^ 3 + r₆ := by dsimp [r₆]; ring
        have heq : ({ a := (1 : R), b := W.a₂, c := W.a₄, d := W.a₆ } : Cubic R).discr =
            -18 * W.a₂ ^ 2 * x₀ ^ 4 - 6 * W.a₂ ^ 2 * x₀ ^ 2 * r₄ + W.a₂ ^ 2 * r₄ ^ 2 -
              4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 108 * W.a₂ * x₀ ^ 5 +
              54 * W.a₂ * x₀ ^ 2 * r₆ - 108 * x₀ ^ 6 - 108 * x₀ ^ 3 * r₆ - 27 * r₆ ^ 2 +
              18 * W.a₂ * W.a₄ * W.a₆ := by
          simp only [Cubic.discr]; rw [hwa4, hwa6]; ring
        rw [heq]
        have hv6 : ((1 : ℕ) : ℕ∞) ≤ v 6 := by
          rw [show (6 : R) = 2 * 3 by norm_num, AddValuation.map_mul, h2, h3]
          simpa using Nat.cast_le (α := ℕ∞).mpr (by omega : 1 ≤ e₂)
        have hv18 : ((1 : ℕ) : ℕ∞) ≤ v (-18 : R) := by
          rw [AddValuation.map_neg, show (18 : R) = 2 * 9 by norm_num, AddValuation.map_mul, h2]
          exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) le_self_add
        have hv18' : ((1 : ℕ) : ℕ∞) ≤ v 18 := by
          rw [show (18 : R) = 2 * 9 by norm_num, AddValuation.map_mul, h2]
          exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) le_self_add
        have hv54 : ((1 : ℕ) : ℕ∞) ≤ v 54 := by
          rw [show (54 : R) = 2 * 27 by norm_num, AddValuation.map_mul, h2]
          exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) le_self_add
        have hv108 : ((2 : ℕ) : ℕ∞) ≤ v 108 := by
          rw [show (108 : R) = 4 * 27 by norm_num, AddValuation.map_mul, hv4]
          exact le_trans (Nat.cast_le.mpr (by omega : 2 ≤ 2 * e₂)) le_self_add
        refine addVal_add_le_of_le v (addVal_sub_le_of_le v (addVal_sub_le_of_le v
          (addVal_sub_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v
          (addVal_sub_le_of_le v (addVal_sub_le_of_le v (addVal_add_le_of_le v
          (addVal_sub_le_of_le v ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
        · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow]
          exact coe_add_le_add (coe_add_le_add hv18 (coe_mul_le_nsmul 2 ha₂)) hx1_pow4
        · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul,
            AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 1 + 2 * 1 + 2 + 3))
            (coe_add_le_add (coe_add_le_add
              (coe_add_le_add hv6 (coe_mul_le_nsmul 2 ha₂)) hx1_pow2) hr4)
        · rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 * 1 + 2 * 3))
            (coe_add_le_add (coe_mul_le_nsmul 2 ha₂) (coe_mul_le_nsmul 2 hr4))
        · rw [AddValuation.map_mul, hv4, AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 * e₂ + 3 * 2))
            (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 ha₄))
        · rw [AddValuation.map_mul, AddValuation.map_mul, hv4, AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 * e₂ + 3 * 1 + 3))
            (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 ha₂)) ha₆)
        · rw [AddValuation.map_mul, AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 + 1 + 5))
            (coe_add_le_add (coe_add_le_add hv108 ha₂) hx1_pow5)
        · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 1 + 1 + 2 + 4))
            (coe_add_le_add (coe_add_le_add (coe_add_le_add hv54 ha₂) hx1_pow2) hr6)
        · rw [AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 + 6)) (coe_add_le_add hv108 hx1_pow6)
        · rw [AddValuation.map_mul, AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 + 3 + 4))
            (coe_add_le_add (coe_add_le_add hv108 hx1_pow3) hr6)
        · rw [AddValuation.map_mul, AddValuation.map_pow]
          exact le_add_of_nonneg_of_le bot_le
            (le_trans (by decide) (coe_mul_le_nsmul 2 hr6))
        · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 1 + 1 + 2 + 3))
            (coe_add_le_add (coe_add_le_add (coe_add_le_add hv18' ha₂) ha₄) ha₆)
      exact absurd (lt_of_le_of_lt hdiscr_7 hdiscr_lt) (lt_irrefl _)
    · have hx2 : ((2 : ℕ) : ℕ∞) ≤ v x₀ := by
        by_cases htop : v x₀ < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at hx₀ hx1 ⊢; norm_cast at hx₀ hx1 ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      have ha4_3 : ((3 : ℕ) : ℕ∞) ≤ v W.a₄ := by
        by_contra hlt; rw [not_le] at hlt
        have ha4_eq : v W.a₄ = 2 := by
          obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hlt le_top)
          rw [hn] at ha₄ hlt ⊢; norm_cast at ha₄ hlt ⊢; omega
        have hy_le : v (W.a₁ * y₀) ≤ 2 := by
          by_contra hlt2; rw [not_le] at hlt2
          have hge3 : ((3 : ℕ) : ℕ∞) ≤ v (W.a₁ * y₀) := by
            by_cases htop : v (W.a₁ * y₀) < ⊤
            · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
              rw [hn] at hlt2 ⊢; norm_cast at hlt2 ⊢
            · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
          have hv_other : ((3 : ℕ) : ℕ∞) ≤ v (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀) := by
            refine addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) hge3
            · rw [AddValuation.map_mul, h3, zero_add, AddValuation.map_pow]
              exact le_trans (by decide) (coe_mul_le_nsmul 2 hx2)
            · rw [AddValuation.map_mul, AddValuation.map_mul, h2]
              exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ e₂ + 1 + 2))
                (coe_add_le_add (coe_add_le_add (a := e₂) le_rfl ha₂) hx2)
          have heq : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ =
              W.a₄ + (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀) := by ring
          have hv2 : v (W.a₄ + (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀)) = 2 := by
            rw [addVal_add_of_lt_left v
              (by rw [ha4_eq]; exact lt_of_lt_of_le (by decide) hv_other), ha4_eq]
          rw [heq, hv2] at ha4'; exact absurd ha4' (by decide)
        have hy_1 : v y₀ ≤ 1 := by
          by_cases htop : v y₀ < ⊤
          · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
            by_cases h1t : v W.a₁ < ⊤
            · obtain ⟨m₁, hm₁⟩ := addVal_eq_nat_of_lt_top v h1t
              rw [AddValuation.map_mul, hm₁, hn] at hy_le; rw [hm₁] at ha₁
              norm_cast at hy_le ha₁; rw [hn]; norm_cast; omega
            · rw [not_lt, top_le_iff] at h1t
              rw [AddValuation.map_mul, h1t, top_add] at hy_le; simp at hy_le
          · rw [not_lt, top_le_iff] at htop
            rw [AddValuation.map_mul, htop, add_top] at hy_le; simp at hy_le
        have hy_sq : v (y₀ ^ 2) ≤ 2 := by
          rw [AddValuation.map_pow]; exact le_trans (nsmul_le_nsmul_right hy_1 2) (by decide)
        have hrest : ((3 : ℕ) : ℕ∞) ≤ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by
          refine addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_)
            ha₆
          · rw [AddValuation.map_pow]; exact le_trans (by decide) (coe_mul_le_nsmul 3 hx2)
          · rw [AddValuation.map_mul, AddValuation.map_pow]
            exact le_trans (by decide) (coe_add_le_add ha₂ (coe_mul_le_nsmul 2 hx2))
          · rw [AddValuation.map_mul]; exact le_trans (by decide) (coe_add_le_add ha₄ hx2)
        have hne : v (y₀ ^ 2) ≠ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) :=
          ne_of_lt (lt_of_le_of_lt hy_sq (lt_of_lt_of_le (by decide) hrest))
        have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2 =
            y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by ring
        have hle : v (y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)) ≤ 2 := by
          rw [addVal_add_of_distinct_val v hne]; exact le_trans (min_le_left _ _) hy_sq
        rw [heq] at ha6'; exact absurd (le_trans ha6' hle) (by decide)
      have ha6_4 : ((4 : ℕ) : ℕ∞) ≤ v W.a₆ := by
        by_contra hlt; rw [not_le] at hlt
        have ha6_eq : v W.a₆ = 3 := by
          obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hlt le_top)
          rw [hn] at ha₆ hlt ⊢; norm_cast at ha₆ hlt ⊢; omega
        have ht_sum : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = 3 := by
          have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ =
              W.a₆ + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀) := by ring
          rw [heq, addVal_add_of_lt_left v]
          · exact ha6_eq
          · rw [ha6_eq]
            refine lt_of_lt_of_le (by decide : (3 : ℕ∞) < 4)
              (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_)
            · rw [AddValuation.map_pow]; exact le_trans (by decide) (coe_mul_le_nsmul 3 hx2)
            · rw [AddValuation.map_mul, AddValuation.map_pow]
              exact le_trans (by decide) (coe_add_le_add ha₂ (coe_mul_le_nsmul 2 hx2))
            · rw [AddValuation.map_mul]; exact le_trans (by decide) (coe_add_le_add ha4_3 hx2)
        have hne : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) ≠ v (y₀ ^ 2) := by
          rw [ht_sum, AddValuation.map_pow]; exact ne_two_nsmul_of_odd (by decide) (v y₀)
        have hle : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) ≤ 3 := by
          rw [addVal_add_of_distinct_val v hne, ht_sum]; exact min_le_left _ _
        exact absurd (le_trans ha6' hle) (by decide)
      have hdiscr_7 : ((7 : ℕ) : ℕ∞) ≤
          v ({ a := (1 : R), b := W.a₂, c := W.a₄, d := W.a₆ } : Cubic R).discr := by
        dsimp only [Cubic.discr]
        simp only [one_pow, mul_one]
        have hv18 : ((1 : ℕ) : ℕ∞) ≤ v 18 := by
          rw [show (18 : R) = 2 * 9 by norm_num, AddValuation.map_mul, h2]
          exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ e₂)) le_self_add
        refine addVal_add_le_of_le v (addVal_sub_le_of_le v (addVal_sub_le_of_le v
          (addVal_sub_le_of_le v ?_ ?_) ?_) ?_) ?_
        · rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow]
          exact le_trans (by decide)
            (coe_add_le_add (coe_mul_le_nsmul 2 ha₂) (coe_mul_le_nsmul 2 ha4_3))
        · rw [AddValuation.map_mul, hv4, AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 * e₂ + 3 * 3))
            (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 ha4_3))
        · rw [AddValuation.map_mul, AddValuation.map_mul, hv4, AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 2 * e₂ + 3 * 1 + 4))
            (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl (coe_mul_le_nsmul 3 ha₂)) ha6_4)
        · rw [AddValuation.map_mul, AddValuation.map_pow]
          exact le_add_of_nonneg_of_le bot_le
            (le_trans (by decide) (coe_mul_le_nsmul 2 ha6_4))
        · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : 7 ≤ 1 + 1 + 3 + 4))
            (coe_add_le_add (coe_add_le_add (coe_add_le_add hv18 ha₂) ha4_3) ha6_4)
      exact absurd (lt_of_le_of_lt hdiscr_7 hdiscr_lt) (lt_irrefl _)

private lemma not_gt_Δ_IStar_odd {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0) {k : ℕ}
    (hterm : W.IsTateTerminal ϖ (.IStar (2 * k + 1)))
    (hΔ : ((6 * e₂ + 2 * k + 8 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ) :
    False := by
  set v := IsDiscreteValuationRing.addVal R
  obtain ⟨hodd, hb₆_not⟩ := hterm.isTateOddStage_of_IStar_two_mul_add_one
  rw [WeierstrassCurve.isTateOddStage_iff] at hodd
  rcases hodd with ⟨ha₁_d, ha₂_d, ha₂_not, ha₃_d, ha₄_d, ha₆_d⟩
  have ha₁ : ((1 : ℕ) : ℕ∞) ≤ v W.a₁ := coe_le_addVal_of_dvd hϖ ha₁_d
  have ha₂ : v W.a₂ = 1 := addVal_eq_of_le_of_lt v (coe_le_addVal_of_dvd hϖ ha₂_d)
    ((not_pow_dvd_iff_addVal_lt hϖ 2 W.a₂).mp ha₂_not)
  have ha₃_ge : ((k + 2 : ℕ) : ℕ∞) ≤ v W.a₃ := (pow_dvd_iff_le_addVal hϖ (k + 2) W.a₃).mp ha₃_d
  have ha₄ : ((k + 3 : ℕ) : ℕ∞) ≤ v W.a₄ := (pow_dvd_iff_le_addVal hϖ (k + 3) W.a₄).mp ha₄_d
  have ha₆ : ((2 * k + 4 : ℕ) : ℕ∞) ≤ v W.a₆ :=
    (pow_dvd_iff_le_addVal hϖ (2 * k + 4) W.a₆).mp ha₆_d
  have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
  have hv8 : v 8 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 0) (by norm_num)
  have hb₆_eq : v W.b₆ = ((2 * k + 4 : ℕ) : ℕ∞) := by
    refine addVal_eq_of_le_of_lt v ?_ ((not_pow_dvd_iff_addVal_lt hϖ (2 * k + 5) W.b₆).mp hb₆_not)
    rw [WeierstrassCurve.b₆]
    refine addVal_add_le_of_le v ?_ ?_
    · rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 2 ha₃_ge
    · rw [AddValuation.map_mul, hv4]
      exact le_trans (Nat.cast_le.mpr (by omega : 2 * k + 4 ≤ 2 * e₂ + (2 * k + 4)))
        (coe_add_le_add (a := 2 * e₂) le_rfl ha₆)
  have ha₃_eq : v W.a₃ = ((k + 2 : ℕ) : ℕ∞) := by
    have hsq : v (W.a₃ ^ 2) = ((2 * k + 4 : ℕ) : ℕ∞) := by
      have heq : W.a₃ ^ 2 = W.b₆ - 4 * W.a₆ := by simp only [WeierstrassCurve.b₆]; ring
      rw [heq, addVal_sub_of_lt_left v]
      · exact hb₆_eq
      · rw [hb₆_eq, AddValuation.map_mul, hv4]
        exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * k + 4 < 2 * e₂ + (2 * k + 4)))
          (coe_add_le_add (a := 2 * e₂) le_rfl ha₆)
    have ha3_lt : v W.a₃ < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h; rw [AddValuation.map_pow, h] at hsq
      have h2top : (2 • (⊤ : ℕ∞)) = ⊤ := by simp
      rw [h2top] at hsq
      exact ENat.top_ne_natCast (2 * k + 4) hsq
    obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v ha3_lt
    rw [AddValuation.map_pow, hn] at hsq; simp only [nsmul_eq_mul] at hsq
    rw [hn]; norm_cast at hsq ⊢; omega
  have hb₈_eq : v W.b₈ = ((2 * k + 5 : ℕ) : ℕ∞) := by
    have heq : W.b₈ = (W.a₂ * W.a₃ ^ 2) + (W.a₁ ^ 2 * W.a₆) +
        (-(W.a₁ * W.a₃ * W.a₄)) + (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) := by
      simp only [WeierstrassCurve.b₈]; ring
    have ht1 : v (W.a₂ * W.a₃ ^ 2) = ((2 * k + 5 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_mul, ha₂, AddValuation.map_pow, ha₃_eq, nsmul_eq_mul]
      norm_cast; omega
    rw [heq, addVal_four_terms_eq v, ht1]
    · rw [ht1, AddValuation.map_mul, AddValuation.map_pow]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * k + 5 < 2 * 1 + (2 * k + 4)))
        (coe_add_le_add (coe_mul_le_nsmul 2 ha₁) ha₆)
    · rw [ht1, AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_mul, ha₃_eq]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * k + 5 < 1 + (k + 2) + (k + 3)))
        (coe_add_le_add (coe_add_le_add ha₁ (b := k + 2) le_rfl) ha₄)
    · rw [ht1]
      refine lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * k + 5 < 2 * k + 6))
        (addVal_sub_le_of_le v ?_ ?_)
      · rw [AddValuation.map_mul, AddValuation.map_mul, hv4, ha₂]
        exact le_trans (Nat.cast_le.mpr (by omega : 2 * k + 6 ≤ 2 * e₂ + 1 + (2 * k + 4)))
          (coe_add_le_add (a := 2 * e₂ + 1) (by push_cast; rfl) ha₆)
      · rw [AddValuation.map_pow]
        exact le_trans (Nat.cast_le.mpr (by omega : 2 * k + 6 ≤ 2 * (k + 3)))
          (coe_mul_le_nsmul 2 ha₄)
  have hΔ_eq : W.Δ = -(W.b₂ ^ 2 * W.b₈) + -(8 * W.b₄ ^ 3) + -(27 * W.b₆ ^ 2) +
      9 * W.b₂ * W.b₄ * W.b₆ := by
    simp only [WeierstrassCurve.Δ]; ring
  by_cases ha1_le : v W.a₁ ≤ e₂
  · obtain ⟨x, hx⟩ := addVal_eq_nat_of_lt_top v (lt_of_le_of_lt ha1_le (WithTop.coe_lt_top _))
    have hx_le : x ≤ e₂ := by rw [hx] at ha1_le; norm_cast at ha1_le
    have hx_ge : 1 ≤ x := by rw [hx] at ha₁; norm_cast at ha₁
    have hb₂_eq : v W.b₂ = ((2 * x : ℕ) : ℕ∞) := by
      rw [WeierstrassCurve.b₂, addVal_add_of_lt_left v]
      · rw [AddValuation.map_pow, hx]; simp [nsmul_eq_mul]
      · rw [AddValuation.map_pow, hx, AddValuation.map_mul, hv4, ha₂]
        simp only [nsmul_eq_mul]; norm_cast; omega
    have hb₄_eq : v W.b₄ = ((x + k + 2 : ℕ) : ℕ∞) := by
      rw [WeierstrassCurve.b₄, addVal_add_of_lt_right v]
      · rw [AddValuation.map_mul, hx, ha₃_eq]; norm_cast
      · rw [AddValuation.map_mul, hx, ha₃_eq, AddValuation.map_mul, h2]
        exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : x + (k + 2) < e₂ + (k + 3)))
          (coe_add_le_add (a := e₂) le_rfl ha₄)
    have ht1 : v (-(W.b₂ ^ 2 * W.b₈)) = ((4 * x + 2 * k + 5 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hb₂_eq, hb₈_eq,
        nsmul_eq_mul]
      norm_cast; omega
    have ht2 : v (-(8 * W.b₄ ^ 3)) = ((3 * e₂ + 3 * x + 3 * k + 6 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hv8, hb₄_eq,
        nsmul_eq_mul]
      norm_cast; omega
    have hv27 : v 27 = 0 := by
      simpa using addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 0) (b := 3) (by norm_num)
    have hv9 : v 9 = 0 := by
      simpa using addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 0) (b := 2) (by norm_num)
    have ht3 : v (-(27 * W.b₆ ^ 2)) = ((4 * k + 8 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_neg, AddValuation.map_mul, hv27, zero_add,
        AddValuation.map_pow, hb₆_eq, nsmul_eq_mul]
      norm_cast; omega
    have ht4 : v (9 * W.b₂ * W.b₄ * W.b₆) = ((3 * x + 3 * k + 6 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hv9, zero_add,
        hb₂_eq, hb₄_eq, hb₆_eq]
      norm_cast; omega
    have hΔ_le : v W.Δ ≤ ((6 * e₂ + 2 * k + 7 : ℕ) : ℕ∞) := by
      by_cases hxk : 4 * x + 2 * k + 5 < 4 * k + 8
      · have heq : v W.Δ = ((4 * x + 2 * k + 5 : ℕ) : ℕ∞) := by
          rw [hΔ_eq, addVal_four_terms_eq v, ht1]
          · rw [ht1, ht2]; norm_cast; omega
          · rw [ht1, ht3]; norm_cast
          · rw [ht1, ht4]; norm_cast; omega
        rw [heq]; norm_cast; omega
      · have hlt' : 4 * k + 8 < 4 * x + 2 * k + 5 := by omega
        have heq : v W.Δ = ((4 * k + 8 : ℕ) : ℕ∞) := by
          have hΔ_eq' : W.Δ = -(27 * W.b₆ ^ 2) + -(W.b₂ ^ 2 * W.b₈) + -(8 * W.b₄ ^ 3) +
              9 * W.b₂ * W.b₄ * W.b₆ := by simp only [WeierstrassCurve.Δ]; ring
          rw [hΔ_eq', addVal_four_terms_eq v, ht3]
          · rw [ht3, ht1]; norm_cast
          · rw [ht3, ht2]; norm_cast; omega
          · rw [ht3, ht4]; norm_cast; omega
        rw [heq]; norm_cast; omega
    have hbad := le_trans hΔ hΔ_le; norm_cast at hbad; omega
  · rw [not_le] at ha1_le
    have ha1_e : ((e₂ + 1 : ℕ) : ℕ∞) ≤ v W.a₁ := by
      by_cases htop : v W.a₁ < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        rw [hn] at ha1_le ⊢; norm_cast at ha1_le ⊢
      · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
    have hb₂_eq : v W.b₂ = ((2 * e₂ + 1 : ℕ) : ℕ∞) := by
      rw [WeierstrassCurve.b₂, addVal_add_of_lt_right v]
      · rw [AddValuation.map_mul, hv4, ha₂]; norm_cast
      · rw [AddValuation.map_mul, hv4, ha₂, AddValuation.map_pow]
        exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * e₂ + 1 < 2 * (e₂ + 1)))
          (coe_mul_le_nsmul 2 ha1_e)
    have hb₄_ge : ((e₂ + k + 3 : ℕ) : ℕ∞) ≤ v W.b₄ := by
      rw [WeierstrassCurve.b₄]
      refine addVal_add_le_of_le v ?_ ?_
      · rw [AddValuation.map_mul, h2]; exact coe_add_le_add (a := e₂) le_rfl ha₄
      · rw [AddValuation.map_mul, ha₃_eq]
        exact le_trans (Nat.cast_le.mpr (by omega : e₂ + k + 3 ≤ e₂ + 1 + (k + 2)))
          (coe_add_le_add ha1_e (b := k + 2) le_rfl)
    have hv27 : v 27 = 0 := by
      simpa using addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 0) (b := 3) (by norm_num)
    have hv9 : v 9 = 0 := by
      simpa using addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 0) (b := 2) (by norm_num)
    have ht1 : v (-(W.b₂ ^ 2 * W.b₈)) = ((4 * e₂ + 2 * k + 7 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow, hb₂_eq, hb₈_eq,
        nsmul_eq_mul]
      norm_cast; omega
    have ht2 : ((6 * e₂ + 3 * k + 9 : ℕ) : ℕ∞) ≤ v (-(8 * W.b₄ ^ 3)) := by
      rw [AddValuation.map_neg, AddValuation.map_mul, hv8, AddValuation.map_pow]
      exact le_trans (Nat.cast_le.mpr (by omega : 6 * e₂ + 3 * k + 9 ≤ 3 * e₂ + 3 * (e₂ + k + 3)))
        (coe_add_le_add (a := 3 * e₂) le_rfl (coe_mul_le_nsmul 3 hb₄_ge))
    have ht3 : v (-(27 * W.b₆ ^ 2)) = ((4 * k + 8 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_neg, AddValuation.map_mul, hv27, zero_add,
        AddValuation.map_pow, hb₆_eq, nsmul_eq_mul]
      norm_cast; omega
    have ht4 : ((3 * e₂ + 3 * k + 8 : ℕ) : ℕ∞) ≤ v (9 * W.b₂ * W.b₄ * W.b₆) := by
      rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hv9, zero_add,
        hb₂_eq, hb₆_eq]
      exact le_trans (Nat.cast_le.mpr (by omega : 3 * e₂ + 3 * k + 8 ≤
          2 * e₂ + 1 + (e₂ + k + 3) + (2 * k + 4)))
        (coe_add_le_add (coe_add_le_add (a := 2 * e₂ + 1) le_rfl hb₄_ge) (b := 2 * k + 4) le_rfl)
    have hΔ_le : v W.Δ ≤ ((6 * e₂ + 2 * k + 7 : ℕ) : ℕ∞) := by
      by_cases hk : k < 2 * e₂
      · have hΔ_eq' : W.Δ = -(27 * W.b₆ ^ 2) + -(W.b₂ ^ 2 * W.b₈) + -(8 * W.b₄ ^ 3) +
            9 * W.b₂ * W.b₄ * W.b₆ := by simp only [WeierstrassCurve.Δ]; ring
        have heq : v W.Δ = ((4 * k + 8 : ℕ) : ℕ∞) := by
          rw [hΔ_eq', addVal_four_terms_eq v, ht3]
          · rw [ht3, ht1]; norm_cast; omega
          · rw [ht3]; exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) ht2
          · rw [ht3]; exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) ht4
        rw [heq]; norm_cast; omega
      · have heq : v W.Δ = ((4 * e₂ + 2 * k + 7 : ℕ) : ℕ∞) := by
          rw [hΔ_eq, addVal_four_terms_eq v, ht1]
          · rw [ht1]; exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) ht2
          · rw [ht1, ht3]; norm_cast; omega
          · rw [ht1]; exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) ht4
        rw [heq]; norm_cast; omega
    have hbad := le_trans hΔ hΔ_le; norm_cast at hbad; omega

private lemma not_gt_Δ_IStar_even {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0) {k : ℕ}
    (hterm : W.IsTateTerminal ϖ (.IStar (2 * k + 2)))
    (hΔ : ((6 * e₂ + 2 * k + 9 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ) :
    False := by
  set v := IsDiscreteValuationRing.addVal R
  obtain ⟨heven, hdisc_not⟩ := hterm.isTateEvenStage_of_IStar_two_mul_add_two
  rw [WeierstrassCurve.isTateEvenStage_iff] at heven
  rcases heven with ⟨ha₁_d, ha₂_d, ha₂_not, ha₃_d, ha₄_d, ha₆_d⟩
  have ha₁ : ((1 : ℕ) : ℕ∞) ≤ v W.a₁ := coe_le_addVal_of_dvd hϖ ha₁_d
  have ha₂ : v W.a₂ = 1 := addVal_eq_of_le_of_lt v (coe_le_addVal_of_dvd hϖ ha₂_d)
    ((not_pow_dvd_iff_addVal_lt hϖ 2 W.a₂).mp ha₂_not)
  have ha₃ : ((k + 3 : ℕ) : ℕ∞) ≤ v W.a₃ := (pow_dvd_iff_le_addVal hϖ (k + 3) W.a₃).mp ha₃_d
  have ha₄_ge : ((k + 3 : ℕ) : ℕ∞) ≤ v W.a₄ := (pow_dvd_iff_le_addVal hϖ (k + 3) W.a₄).mp ha₄_d
  have ha₆ : ((2 * k + 5 : ℕ) : ℕ∞) ≤ v W.a₆ :=
    (pow_dvd_iff_le_addVal hϖ (2 * k + 5) W.a₆).mp ha₆_d
  have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
  have hv24 : v 24 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 1) (by norm_num)
  have hdisc_eq : v (discrim W.a₂ W.a₄ W.a₆) = ((2 * k + 6 : ℕ) : ℕ∞) := by
    refine addVal_eq_of_le_of_lt v ?_ ((not_pow_dvd_iff_addVal_lt hϖ (2 * k + 7) _).mp hdisc_not)
    rw [discrim]
    refine addVal_sub_le_of_le v ?_ ?_
    · rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 2 ha₄_ge
    · rw [AddValuation.map_mul, AddValuation.map_mul, hv4, ha₂]
      exact le_trans (Nat.cast_le.mpr (by omega : 2 * k + 6 ≤ 2 * e₂ + 1 + (2 * k + 5)))
        (coe_add_le_add (a := 2 * e₂ + 1) (by push_cast; rfl) ha₆)
  have ha₄ : v W.a₄ = ((k + 3 : ℕ) : ℕ∞) := by
    have hsq : v (W.a₄ ^ 2) = ((2 * k + 6 : ℕ) : ℕ∞) := by
      have heq : W.a₄ ^ 2 = discrim W.a₂ W.a₄ W.a₆ + 4 * W.a₂ * W.a₆ := by
        simp only [discrim]; ring
      rw [heq, addVal_add_of_lt_left v]
      · exact hdisc_eq
      · rw [hdisc_eq, AddValuation.map_mul, AddValuation.map_mul, hv4, ha₂]
        exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * k + 6 < 2 * e₂ + 1 + (2 * k + 5)))
          (coe_add_le_add (a := 2 * e₂ + 1) (by push_cast; rfl) ha₆)
    have ha4_lt : v W.a₄ < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h; rw [AddValuation.map_pow, h] at hsq
      have h2top : (2 • (⊤ : ℕ∞)) = ⊤ := by simp
      rw [h2top] at hsq
      exact ENat.top_ne_natCast (2 * k + 6) hsq
    obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v ha4_lt
    rw [AddValuation.map_pow, hn] at hsq; simp only [nsmul_eq_mul] at hsq
    rw [hn]; norm_cast at hsq ⊢; omega
  obtain ⟨m, hm_le, hc₄, hc₆⟩ : ∃ m : ℕ, m ≤ 2 * e₂ + 1 ∧
      v W.c₄ = ((2 * m : ℕ) : ℕ∞) ∧ v W.c₆ = ((3 * m : ℕ) : ℕ∞) := by
    by_cases ha1_le : v W.a₁ ≤ e₂
    · obtain ⟨x, hx⟩ := addVal_eq_nat_of_lt_top v (lt_of_le_of_lt ha1_le (WithTop.coe_lt_top _))
      have hx_le : x ≤ e₂ := by rw [hx] at ha1_le; norm_cast at ha1_le
      have hb₂_eq : v W.b₂ = ((2 * x : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.b₂, addVal_add_of_lt_left v]
        · rw [AddValuation.map_pow, hx]; simp [nsmul_eq_mul]
        · rw [AddValuation.map_pow, hx, AddValuation.map_mul, hv4, ha₂]
          simp only [nsmul_eq_mul]; norm_cast; omega
      have hb₄_ge : ((x + k + 3 : ℕ) : ℕ∞) ≤ v W.b₄ := by
        rw [WeierstrassCurve.b₄]
        refine addVal_add_le_of_le v ?_ ?_
        · rw [AddValuation.map_mul, h2, ha₄]
          exact le_trans (Nat.cast_le.mpr (by omega : x + k + 3 ≤ e₂ + (k + 3)))
            (le_of_eq (by push_cast; ring))
        · rw [AddValuation.map_mul, hx]
          exact le_trans (Nat.cast_le.mpr (by omega : x + k + 3 ≤ x + (k + 3)))
            (coe_add_le_add (a := x) le_rfl ha₃)
      have hc4_eq : v W.c₄ = ((2 * (2 * x) : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.c₄, addVal_sub_of_lt_left v]
        · rw [AddValuation.map_pow, hb₂_eq, nsmul_eq_mul]; norm_cast
        · rw [AddValuation.map_pow, hb₂_eq, nsmul_eq_mul, AddValuation.map_mul, hv24]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * (2 * x) < 3 * e₂ + (x + k + 3)))
            (coe_add_le_add (a := 3 * e₂) le_rfl hb₄_ge)
      have hc6_eq := addVal_c₆_of_c₄_eq_two_mul_of_le_Δ W h2 h3 hc4_eq (k := 2 * k + 8)
        (by omega) hΔ
      exact ⟨2 * x, by omega, hc4_eq, hc6_eq⟩
    · rw [not_le] at ha1_le
      have ha1_e : ((e₂ + 1 : ℕ) : ℕ∞) ≤ v W.a₁ := by
        by_cases htop : v W.a₁ < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at ha1_le ⊢; norm_cast at ha1_le ⊢
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      have hb₂_eq : v W.b₂ = ((2 * e₂ + 1 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.b₂, addVal_add_of_lt_right v]
        · rw [AddValuation.map_mul, hv4, ha₂]; norm_cast
        · rw [AddValuation.map_mul, hv4, ha₂, AddValuation.map_pow]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 2 * e₂ + 1 < 2 * (e₂ + 1)))
            (coe_mul_le_nsmul 2 ha1_e)
      have hb₄_eq : v W.b₄ = ((e₂ + k + 3 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.b₄, addVal_add_of_lt_left v]
        · rw [AddValuation.map_mul, h2, ha₄]; norm_cast
        · rw [AddValuation.map_mul, h2, ha₄, AddValuation.map_mul]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : e₂ + (k + 3) < e₂ + 1 + (k + 3)))
            (coe_add_le_add ha1_e ha₃)
      have hc4_eq : v W.c₄ = ((2 * (2 * e₂ + 1) : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.c₄, addVal_sub_of_lt_left v]
        · rw [AddValuation.map_pow, hb₂_eq, nsmul_eq_mul]; norm_cast
        · rw [AddValuation.map_pow, hb₂_eq, nsmul_eq_mul, AddValuation.map_mul, hv24, hb₄_eq]
          norm_cast; omega
      have hc6_eq := addVal_c₆_of_c₄_eq_two_mul_of_le_Δ W h2 h3 hc4_eq (k := 2 * k + 8)
        (by omega) hΔ
      exact ⟨2 * e₂ + 1, by omega, hc4_eq, hc6_eq⟩
  have ha4Min_ge : 4 * m + (2 * k + 5) ≤ 2 * e₂ + (6 * e₂ + 2 * k + 9) := by omega
  have ha6Min_ge : 3 * m + (2 * k + 6) ≤ 6 * e₂ + 2 * k + 9 := by omega
  obtain ⟨x₀, y₀, _, ha4', ha6'⟩ :=
    exists_approx_singular_point W h2 h3 ha₁ hc₄ hc₆ hΔ
      (a4Min := 2 * k + 5) (a6Min := 2 * k + 6) ha4Min_ge ha6Min_ge (by omega) (by omega)
  by_cases hxk : v x₀ ≤ k + 1
  · obtain ⟨u, hu⟩ := addVal_eq_nat_of_lt_top v (lt_of_le_of_lt hxk (WithTop.coe_lt_top _))
    have hu_le : u ≤ k + 1 := by rw [hu] at hxk; norm_cast at hxk
    rcases Nat.lt_trichotomy u 1 with hu0 | hu1 | hu2
    · have hu_eq : u = 0 := by omega
      rw [hu_eq, Nat.cast_zero] at hu
      have hv_lead : v (3 * x₀ ^ 2) = 0 := by
        rw [AddValuation.map_mul, h3, AddValuation.map_pow, hu, smul_zero, add_zero]
      have hv_rest : ((1 : ℕ) : ℕ∞) ≤ v (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by
        refine addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_
        · rw [AddValuation.map_mul, AddValuation.map_mul, h2, ha₂, hu]
          exact Nat.cast_le.mpr (by omega : 1 ≤ e₂ + 1 + 0)
        · rw [ha₄]; norm_cast; omega
        · rw [AddValuation.map_mul]; exact le_trans ha₁ le_self_add
      have heq : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ =
          3 * x₀ ^ 2 + (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by ring
      have hv0 : v (3 * x₀ ^ 2 + (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)) = 0 := by
        have hlt : v (3 * x₀ ^ 2) < v (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by
          rw [hv_lead]; exact lt_of_lt_of_le (by decide) hv_rest
        exact (addVal_add_of_lt_left v hlt).trans hv_lead
      rw [heq, hv0] at ha4'; norm_cast at ha4'
    · rw [hu1, Nat.cast_one] at hu
      have hy_2 : ((2 : ℕ) : ℕ∞) ≤ v y₀ := by
        have hy_sq : ((3 : ℕ) : ℕ∞) ≤ v (y₀ ^ 2) := by
          have heq : y₀ ^ 2 = (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) -
              (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by ring
          rw [heq]
          refine addVal_sub_le_of_le v (le_trans (Nat.cast_le.mpr (by omega : 3 ≤ 2 * k + 6)) ha6')
            (addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_) ?_)
          · rw [AddValuation.map_pow, hu]; simp
          · rw [AddValuation.map_mul, AddValuation.map_pow, ha₂, hu]; norm_num
          · rw [AddValuation.map_mul, ha₄, hu]; norm_cast; omega
          · exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ 2 * k + 5)) ha₆
        exact le_addVal_of_two_mul_sub_one_le_sq v (m := 2) hy_sq
      have hv_lead : v (3 * x₀ ^ 2) = 2 := by
        rw [AddValuation.map_mul, h3, AddValuation.map_pow, hu]; simp
      have hv_rest : ((3 : ℕ) : ℕ∞) ≤ v (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by
        refine addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_
        · rw [AddValuation.map_mul, AddValuation.map_mul, h2, ha₂, hu]
          norm_cast; omega
        · rw [ha₄]; norm_cast; omega
        · rw [AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ 1 + 2)) (coe_add_le_add ha₁ hy_2)
      have heq : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ =
          3 * x₀ ^ 2 + (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by ring
      have hv2 : v (3 * x₀ ^ 2 + (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)) = 2 := by
        have hlt : v (3 * x₀ ^ 2) < v (2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) := by
          rw [hv_lead]; exact lt_of_lt_of_le (by decide) hv_rest
        exact (addVal_add_of_lt_left v hlt).trans hv_lead
      rw [heq, hv2] at ha4'; norm_cast at ha4'
    · have ht_sum : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = ((2 * u + 1 : ℕ) : ℕ∞) := by
        have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ =
            W.a₂ * x₀ ^ 2 + x₀ ^ 3 + W.a₄ * x₀ + W.a₆ := by ring
        have hlead : v (W.a₂ * x₀ ^ 2) = ((2 * u + 1 : ℕ) : ℕ∞) := by
          rw [AddValuation.map_mul, ha₂, AddValuation.map_pow, hu, nsmul_eq_mul]
          norm_cast; omega
        rw [heq, addVal_four_terms_eq v, hlead]
        · rw [hlead, AddValuation.map_pow, hu, nsmul_eq_mul]; norm_cast; omega
        · rw [hlead, AddValuation.map_mul, ha₄, hu]; norm_cast; omega
        · rw [hlead]; exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) ha₆
      have hne : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) ≠ v (y₀ ^ 2) := by
        rw [ht_sum, AddValuation.map_pow]; exact ne_two_nsmul_of_odd (by omega) (v y₀)
      have hle : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) ≤
          ((2 * u + 1 : ℕ) : ℕ∞) := by
        rw [addVal_add_of_distinct_val v hne, ht_sum]; exact min_le_left _ _
      have hbad := le_trans ha6' hle; norm_cast at hbad; omega
  · rw [not_le] at hxk
    have hx_ge : ((k + 2 : ℕ) : ℕ∞) ≤ v x₀ := by
      by_cases htop : v x₀ < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        rw [hn] at hxk ⊢; norm_cast at hxk ⊢
      · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
    have hy_le : v (W.a₁ * y₀) ≤ ((k + 3 : ℕ) : ℕ∞) := by
      by_contra hlt; rw [not_le] at hlt
      have hge1 : ((k + 4 : ℕ) : ℕ∞) ≤ v (W.a₁ * y₀) := by
        by_cases htop : v (W.a₁ * y₀) < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at hlt ⊢; norm_cast at hlt ⊢
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      have hv_other : ((k + 4 : ℕ) : ℕ∞) ≤ v (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀) := by
        refine addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) hge1
        · rw [AddValuation.map_mul, h3, zero_add, AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : k + 4 ≤ 2 * (k + 2)))
            (coe_mul_le_nsmul 2 hx_ge)
        · rw [AddValuation.map_mul, AddValuation.map_mul, h2, ha₂]
          exact le_trans (Nat.cast_le.mpr (by omega : k + 4 ≤ e₂ + 1 + (k + 2)))
            (coe_add_le_add (a := e₂ + 1) (by push_cast; rfl) hx_ge)
      have heq : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ =
          W.a₄ + (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀) := by ring
      have hvk : v (W.a₄ + (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀)) = ((k + 3 : ℕ) : ℕ∞) := by
        rw [addVal_add_of_lt_left v
          (by rw [ha₄]; exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hv_other), ha₄]
      rw [heq, hvk] at ha4'; norm_cast at ha4'; omega
    have hy_le' : v y₀ ≤ ((k + 2 : ℕ) : ℕ∞) := by
      by_cases htop : v y₀ < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        by_cases h1t : v W.a₁ < ⊤
        · obtain ⟨m₁, hm₁⟩ := addVal_eq_nat_of_lt_top v h1t
          rw [AddValuation.map_mul, hm₁, hn] at hy_le; rw [hm₁] at ha₁
          norm_cast at hy_le ha₁; rw [hn]; norm_cast; omega
        · rw [not_lt, top_le_iff] at h1t
          rw [AddValuation.map_mul, h1t, top_add] at hy_le; simp at hy_le
      · rw [not_lt, top_le_iff] at htop
        rw [AddValuation.map_mul, htop, add_top] at hy_le; simp at hy_le
    have hy_sq : v (y₀ ^ 2) ≤ ((2 * k + 4 : ℕ) : ℕ∞) := by
      rw [AddValuation.map_pow]
      exact le_trans (nsmul_le_nsmul_right hy_le' 2) (by
        simp only [nsmul_eq_mul]; norm_cast)
    have hrest : ((2 * k + 5 : ℕ) : ℕ∞) ≤ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by
      refine addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_) ha₆
      · rw [AddValuation.map_pow]
        exact le_trans (Nat.cast_le.mpr (by omega : 2 * k + 5 ≤ 3 * (k + 2)))
          (coe_mul_le_nsmul 3 hx_ge)
      · rw [AddValuation.map_mul, AddValuation.map_pow, ha₂]
        exact le_trans (Nat.cast_le.mpr (by omega : 2 * k + 5 ≤ 1 + 2 * (k + 2)))
          (coe_add_le_add (a := 1) le_rfl (coe_mul_le_nsmul 2 hx_ge))
      · rw [AddValuation.map_mul, ha₄]
        exact le_trans (Nat.cast_le.mpr (by omega : 2 * k + 5 ≤ k + 3 + (k + 2)))
          (coe_add_le_add (a := k + 3) le_rfl hx_ge)
    have hne : v (y₀ ^ 2) ≠ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) :=
      ne_of_lt (lt_of_le_of_lt hy_sq (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hrest))
    have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2 =
        y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by ring
    have hle : v (y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)) ≤
        ((2 * k + 4 : ℕ) : ℕ∞) := by
      rw [addVal_add_of_distinct_val v hne]; exact le_trans (min_le_left _ _) hy_sq
    rw [heq] at ha6'; have hbad := le_trans ha6' hle; norm_cast at hbad; omega

/-- Sharp discriminant valuation bound for Tate-terminal Type `I^*_n` models over a DVR of
residue characteristic two (`v(3) = 0`, `v(2) = e₂ > 0`). -/
theorem addVal_Δ_le_of_isTateTerminal_IStar {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0) {n : ℕ}
    (hterm : W.IsTateTerminal ϖ (.IStar n)) :
    IsDiscreteValuationRing.addVal R W.Δ ≤
      (((TauCeti.ReductionSymbol.IStar n).componentCount + 1 + 6 * e₂ : ℕ) : ℕ∞) := by
  by_contra hlt
  rw [not_le] at hlt
  have hΔ : ((6 * e₂ + (TauCeti.ReductionSymbol.IStar n).componentCount + 2 : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal R W.Δ := by
    by_cases htop : IsDiscreteValuationRing.addVal R W.Δ < ⊤
    · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top _ htop
      rw [hd] at hlt ⊢; norm_cast at hlt ⊢; omega
    · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
  rw [TauCeti.ReductionSymbol.componentCount_IStar] at hΔ
  cases n with
  | zero =>
      exact not_gt_Δ_IStar_zero W hϖ he₂ h2 h3 hterm
        (le_trans (Nat.cast_le.mpr (by omega)) hΔ)
  | succ m =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hm : k + k + 1 = 2 * k + 1 := by omega
        rw [hm] at hterm
        exact not_gt_Δ_IStar_odd W hϖ he₂ h2 h3 hterm
          (le_trans (Nat.cast_le.mpr (by omega)) hΔ)
      · have hm : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [hm] at hterm
        exact not_gt_Δ_IStar_even W hϖ he₂ h2 h3 hterm
          (le_trans (Nat.cast_le.mpr (by omega)) hΔ)

end PaperLib.NumberTheory.TateConductor
