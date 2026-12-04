module

public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve

import PaperLib.NumberTheory.GaloisDeformation.TateDiscriminantBound
import PaperLib.NumberTheory.GaloisDeformation.TateConductorBound
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal

/-!
# Silverman–Ogg Conductor Exponent Bound

This module proves the uniform upper bound of Silverman and Ogg on the local conductor
exponent `W.algorithmicOggExponent (Localization.AtPrime v.asIdeal)` of an elliptic curve `W`
over a number field `K` at a height-one prime `v` of `𝓞 K`:
`f_v(W) ≤ 2 + 3 * idealVal v 3 + 6 * idealVal v 2`.

## Main results

- `PaperLib.NumberTheory.algorithmicOggExponent_le`

## References

- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer
  (1994), Theorems IV.10.4 and IV.11.1.
- P. Lockhart, M. Rosen, and J. H. Silverman, *An upper bound for the conductor of an elliptic
  curve*, J. Algebraic Geom. 2 (1993), 569–601.
-/

public section

universe u

open scoped NumberField

namespace PaperLib.NumberTheory

open TateDiscriminant TateConductor

section Helpers

private lemma addVal_a₁_ge_one_of_dvd_b₂ {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (hb₂ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.b₂) :
    ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₁ := by
  set v := IsDiscreteValuationRing.addVal R
  have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
  have heq : W.a₁ ^ 2 = W.b₂ - 4 * W.a₂ := by simp only [WeierstrassCurve.b₂]; ring
  have hsq : ((1 : ℕ) : ℕ∞) ≤ v (W.a₁ ^ 2) := by
    rw [heq]
    refine addVal_sub_le_of_le v hb₂ ?_
    rw [AddValuation.map_mul, hv4]
    exact le_trans (Nat.cast_le.mpr (by omega : 1 ≤ 2 * e₂)) le_self_add
  exact le_addVal_of_two_mul_sub_one_le_sq v (m := 1) hsq

private lemma addVal_b_lower_of_branch1 {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ : ℕ}
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    (ha₁ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₁)
    (ha₄ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₄)
    (ha₆ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₆)
    (hc₄ : ((4 * e₂ + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.c₄)
    (hc₆ : ((6 * e₂ + 2 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.c₆) :
    ((2 * e₂ + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.b₂ ∧
    ((e₂ + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.b₄ ∧
    ((2 * e₂ + 2 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.b₆ := by
  set v := IsDiscreteValuationRing.addVal R
  have hb₂ := two_mul_add_one_le_addVal_b₂ W h2 h3 ha₁ ha₄ ha₆ hc₄
    (le_trans (Nat.cast_le.mpr (by omega : 6 * e₂ + 1 ≤ 6 * e₂ + 2)) hc₆)
  have hv24 : v 24 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 1) (by norm_num)
  have hv36 : v 36 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 2) (by norm_num)
  have hv216 : v 216 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 3) (by norm_num)
  have hb₄ : ((e₂ + 1 : ℕ) : ℕ∞) ≤ v W.b₄ := by
    have h24b4 : ((4 * e₂ + 1 : ℕ) : ℕ∞) ≤ v (24 * W.b₄) := by
      have heq : 24 * W.b₄ = W.b₂ ^ 2 - W.c₄ := by simp only [WeierstrassCurve.c₄]; ring
      rw [heq]
      refine addVal_sub_le_of_le v ?_ hc₄
      rw [AddValuation.map_pow]
      exact le_trans (Nat.cast_le.mpr (by omega : 4 * e₂ + 1 ≤ 2 * (2 * e₂ + 1)))
        (coe_mul_le_nsmul 2 hb₂)
    rw [AddValuation.map_mul, hv24] at h24b4
    by_cases htop : v W.b₄ < ⊤
    · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
      rw [hn] at h24b4 ⊢; norm_cast at h24b4 ⊢; omega
    · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
  have hb₆ : ((2 * e₂ + 2 : ℕ) : ℕ∞) ≤ v W.b₆ := by
    have h216b6 : ((5 * e₂ + 2 : ℕ) : ℕ∞) ≤ v (216 * W.b₆) := by
      have heq : 216 * W.b₆ = -W.c₆ - W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ := by
        simp only [WeierstrassCurve.c₆]; ring
      rw [heq]
      refine addVal_add_le_of_le v (addVal_sub_le_of_le v ?_ ?_) ?_
      · rw [AddValuation.map_neg]
        exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 2 ≤ 6 * e₂ + 2)) hc₆
      · rw [AddValuation.map_pow]
        exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 2 ≤ 3 * (2 * e₂ + 1)))
          (coe_mul_le_nsmul 3 hb₂)
      · rw [AddValuation.map_mul, AddValuation.map_mul, hv36]
        exact le_trans
          (Nat.cast_le.mpr (by omega : 5 * e₂ + 2 ≤ 2 * e₂ + (2 * e₂ + 1) + (e₂ + 1)))
          (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl hb₂) hb₄)
    rw [AddValuation.map_mul, hv216] at h216b6
    by_cases htop : v W.b₆ < ⊤
    · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
      rw [hn] at h216b6 ⊢; norm_cast at h216b6 ⊢; omega
    · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
  exact ⟨hb₂, hb₄, hb₆⟩

private lemma one_le_addVal_y₀_of_approx {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R)
    (ha₆ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₆)
    {x₀ y₀ : R} (hx₀ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x₀)
    (ha6' : ((1 : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal R (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2)) :
    ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R y₀ := by
  set v := IsDiscreteValuationRing.addVal R
  have hy_sq : ((1 : ℕ) : ℕ∞) ≤ v (y₀ ^ 2) := by
    have heq : y₀ ^ 2 = (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) -
        (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by ring
    rw [heq]
    refine addVal_sub_le_of_le v ha6' (addVal_add_le_of_le v (addVal_add_le_of_le v
      (addVal_add_le_of_le v ?_ ?_) ?_) ha₆)
    · rw [AddValuation.map_pow]; exact le_trans (by decide) (coe_mul_le_nsmul 3 hx₀)
    · rw [AddValuation.map_mul, AddValuation.map_pow]
      exact le_add_of_nonneg_of_le bot_le (le_trans (by decide) (coe_mul_le_nsmul 2 hx₀))
    · rw [AddValuation.map_mul]; exact le_add_of_nonneg_of_le bot_le hx₀
  exact le_addVal_of_two_mul_sub_one_le_sq v (m := 1) hy_sq

private lemma two_le_addVal_a₃_of_approx {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (ha₁ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₁)
    {x₀ y₀ : R} (hx₀ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x₀)
    (hy₀ : ((1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R y₀)
    (hxy : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0) :
    ((2 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.a₃ := by
  set v := IsDiscreteValuationRing.addVal R
  have ha3_eq : W.a₃ = -(2 * y₀ + W.a₁ * x₀) := by linear_combination hxy
  rw [ha3_eq, AddValuation.map_neg]
  refine addVal_add_le_of_le v ?_ ?_
  · rw [AddValuation.map_mul, h2]
    exact le_trans (Nat.cast_le.mpr (by omega : 2 ≤ e₂ + 1)) (coe_add_le_add (a := e₂) le_rfl hy₀)
  · rw [AddValuation.map_mul]
    exact coe_add_le_add ha₁ hx₀

end Helpers

section ResidueCharTwoBounds

private lemma not_gt_Δ_II_III_IV {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    {s : TauCeti.ReductionSymbol} (hs : s = .II ∨ s = .III ∨ s = .IV)
    (hterm : W.IsTateTerminal ϖ s)
    (hΔ : ((6 * e₂ + s.componentCount + 2 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ) :
    False := by
  set v := IsDiscreteValuationRing.addVal R
  have hsI : ∀ n, s ≠ .I n := by rcases hs with rfl | rfl | rfl <;> intro n h <;> cases h
  obtain ⟨hb₂_dvd, _, ha₄_dvd, ha₆_dvd⟩ :=
    hterm.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ hsI
  have hb₂_ge : ((1 : ℕ) : ℕ∞) ≤ v W.b₂ := coe_le_addVal_of_dvd hϖ hb₂_dvd
  have ha₁_ge : ((1 : ℕ) : ℕ∞) ≤ v W.a₁ := addVal_a₁_ge_one_of_dvd_b₂ W he₂ h2 h3 hb₂_ge
  have ha₄_ge : ((1 : ℕ) : ℕ∞) ≤ v W.a₄ := coe_le_addVal_of_dvd hϖ ha₄_dvd
  have ha₆_ge : ((1 : ℕ) : ℕ∞) ≤ v W.a₆ := coe_le_addVal_of_dvd hϖ ha₆_dvd
  have hΔ' : ((6 * e₂ + (s.componentCount + 1) + 1 : ℕ) : ℕ∞) ≤ v W.Δ := by
    convert hΔ using 2
  rcases addVal_c₄_c₆_of_gt_Δ W h2 h3 hΔ' with ⟨hc₄, hc₆⟩ | ⟨m, hm, hc₄, hc₆⟩
  · have hcc_ge : 1 ≤ s.componentCount := by
      rcases hs with rfl | rfl | rfl
      · rw [TauCeti.ReductionSymbol.componentCount_II]
      · rw [TauCeti.ReductionSymbol.componentCount_III]; omega
      · rw [TauCeti.ReductionSymbol.componentCount_IV]; omega
    have hc4_ge : ((4 * e₂ + 1 : ℕ) : ℕ∞) ≤ v W.c₄ :=
      le_addVal_of_mul_le_nsmul v (k := 3) (by decide)
        (le_trans (Nat.cast_le.mpr
          (by omega : 3 * (4 * e₂ + 1) ≤ 12 * e₂ + (s.componentCount + 1) + 1)) hc₄)
    have hc6_ge : ((6 * e₂ + 2 : ℕ) : ℕ∞) ≤ v W.c₆ := by
      by_cases htop : v W.c₆ < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        rw [hn] at hc₆ ⊢; simp only [nsmul_eq_mul] at hc₆; norm_cast at hc₆ ⊢; omega
      · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
    obtain ⟨hb₂_2, _, hb₆_2⟩ :=
      addVal_b_lower_of_branch1 W h2 h3 ha₁_ge ha₄_ge ha₆_ge hc4_ge hc6_ge
    rcases hs with rfl | rfl | rfl
    · rw [WeierstrassCurve.isTateTerminal_II] at hterm
      have ha₆_eq : v W.a₆ = 1 :=
        addVal_eq_of_le_of_lt v ha₆_ge ((not_pow_dvd_iff_addVal_lt hϖ 2 W.a₆).mp hterm.2.2.2.2)
      have h4a₆ : v (4 * W.a₆) = ((2 * e₂ + 1 : ℕ) : ℕ∞) := by
        rw [AddValuation.map_mul,
          addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num), ha₆_eq]
        norm_cast
      have hne : v (W.a₃ ^ 2) ≠ v (4 * W.a₆) := by
        rw [h4a₆, AddValuation.map_pow]
        exact (ne_two_nsmul_of_odd (by omega) (v W.a₃)).symm
      have hb₆_le : v W.b₆ ≤ ((2 * e₂ + 1 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.b₆, addVal_add_of_distinct_val v hne, h4a₆]
        exact min_le_right _ _
      have hbad := le_trans hb₆_2 hb₆_le; norm_cast at hbad; omega
    · rw [WeierstrassCurve.isTateTerminal_III] at hterm
      rw [TauCeti.ReductionSymbol.componentCount_III] at hΔ
      have ha₆_2 : ((2 : ℕ) : ℕ∞) ≤ v W.a₆ := (pow_dvd_iff_le_addVal hϖ 2 W.a₆).mp hterm.2.2.2.1
      have hb₈_lt : v W.b₈ < 3 := (not_pow_dvd_iff_addVal_lt hϖ 3 W.b₈).mp hterm.2.2.2.2
      have ha₁_e2 : ((e₂ : ℕ) : ℕ∞) ≤ v W.a₁ := by
        have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
          addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
        have hsq : ((2 * e₂ : ℕ) : ℕ∞) ≤ v (W.a₁ ^ 2) := by
          have heq : W.a₁ ^ 2 = W.b₂ - 4 * W.a₂ := by simp only [WeierstrassCurve.b₂]; ring
          rw [heq]
          refine addVal_sub_le_of_le v (le_trans (Nat.cast_le.mpr (by omega)) hb₂_2) ?_
          rw [AddValuation.map_mul, hv4]; exact le_add_of_nonneg_right bot_le
        rw [AddValuation.map_pow] at hsq
        exact le_addVal_of_mul_le_nsmul v (k := 2) (by decide) hsq
      have ha₃_e2 : ((e₂ + 1 : ℕ) : ℕ∞) ≤ v W.a₃ := by
        have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
          addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
        have hsq : ((2 * (e₂ + 1) : ℕ) : ℕ∞) ≤ v (W.a₃ ^ 2) := by
          have heq : W.a₃ ^ 2 = W.b₆ - 4 * W.a₆ := by simp only [WeierstrassCurve.b₆]; ring
          rw [heq]
          refine addVal_sub_le_of_le v hb₆_2 ?_
          rw [AddValuation.map_mul, hv4]
          exact coe_add_le_add (a := 2 * e₂) le_rfl ha₆_2
        rw [AddValuation.map_pow] at hsq
        exact le_addVal_of_mul_le_nsmul v (k := 2) (by decide) hsq
      have ha₄_eq : v W.a₄ = 1 := by
        have ha4_sq_lt : v (W.a₄ ^ 2) < 3 := by
          by_contra hge; rw [not_lt] at hge
          have hb8_ge : ((3 : ℕ) : ℕ∞) ≤ v W.b₈ := by
            rw [WeierstrassCurve.b₈]
            refine addVal_sub_le_of_le v (addVal_add_le_of_le v (addVal_sub_le_of_le v
              (addVal_add_le_of_le v ?_ ?_) ?_) ?_) hge
            · rw [AddValuation.map_mul, AddValuation.map_pow]
              exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ 2 * e₂ + 2))
                (coe_add_le_add (coe_mul_le_nsmul 2 ha₁_e2) ha₆_2)
            · rw [AddValuation.map_mul, AddValuation.map_mul,
                addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)]
              exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ 2 * e₂ + 2))
                (coe_add_le_add (a := 2 * e₂) (le_add_of_le_of_nonneg le_rfl bot_le) ha₆_2)
            · rw [AddValuation.map_mul, AddValuation.map_mul]
              exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ e₂ + (e₂ + 1) + 1))
                (coe_add_le_add (coe_add_le_add ha₁_e2 ha₃_e2) ha₄_ge)
            · rw [AddValuation.map_mul, AddValuation.map_pow]
              exact le_add_of_nonneg_of_le bot_le
                (le_trans (Nat.cast_le.mpr (by omega : 3 ≤ 2 * (e₂ + 1)))
                  (coe_mul_le_nsmul 2 ha₃_e2))
          exact absurd (lt_of_le_of_lt hb8_ge hb₈_lt) (lt_irrefl _)
        have ha4_lt : v W.a₄ < ⊤ := by
          by_contra h; rw [not_lt, top_le_iff] at h
          rw [AddValuation.map_pow, h] at ha4_sq_lt; simp at ha4_sq_lt
        obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v ha4_lt
        rw [AddValuation.map_pow, hn] at ha4_sq_lt; simp only [nsmul_eq_mul] at ha4_sq_lt
        rw [hn] at ha₄_ge ⊢; norm_cast at ha4_sq_lt ha₄_ge; congr 1; omega
      have hb₄_eq : v W.b₄ = ((e₂ + 1 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.b₄, addVal_add_of_lt_left v]
        · rw [AddValuation.map_mul, h2, ha₄_eq]; norm_cast
        · rw [AddValuation.map_mul, h2, ha₄_eq, AddValuation.map_mul]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : e₂ + 1 < e₂ + (e₂ + 1)))
            (coe_add_le_add ha₁_e2 ha₃_e2)
      have hc₄_eq : v W.c₄ = ((4 * e₂ + 1 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.c₄, addVal_sub_of_lt_right v]
        · rw [AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 1) (by norm_num), hb₄_eq]
          norm_cast; omega
        · rw [AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 1) (by norm_num), hb₄_eq,
            AddValuation.map_pow]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 3 * e₂ + (e₂ + 1) < 2 * (2 * e₂ + 1)))
            (coe_mul_le_nsmul 2 hb₂_2)
      have hc4_pow : v (W.c₄ ^ 3) = ((12 * e₂ + 3 : ℕ) : ℕ∞) := by
        rw [AddValuation.map_pow, hc₄_eq]; simp only [nsmul_eq_mul]; push_cast; ring
      have hne : v (W.c₄ ^ 3) ≠ v (W.c₆ ^ 2) := by
        rw [hc4_pow, AddValuation.map_pow]
        exact ne_two_nsmul_of_odd (by omega) (v W.c₆)
      have hleΔ := addVal_Δ_le_of_c₄_c₆_distinct W h2 h3 (k := 6 * e₂ + 3)
        (le_trans (min_le_left _ _) (by rw [hc4_pow]; exact le_of_eq (by congr 1; omega))) hne
      have hbad := le_trans hΔ hleΔ; norm_cast at hbad; omega
    · rw [WeierstrassCurve.isTateTerminal_IV] at hterm
      have hb₆_lt : v W.b₆ < 3 := (not_pow_dvd_iff_addVal_lt hϖ 3 W.b₆).mp hterm.2.2.2.2.2
      have hbad := lt_of_le_of_lt hb₆_2 hb₆_lt; norm_cast at hbad; omega
  · rcases hs with rfl | rfl | rfl
    · rw [TauCeti.ReductionSymbol.componentCount_II] at hΔ hm
      rw [WeierstrassCurve.isTateTerminal_II] at hterm
      have ha₆_eq : v W.a₆ = 1 :=
        addVal_eq_of_le_of_lt v ha₆_ge ((not_pow_dvd_iff_addVal_lt hϖ 2 W.a₆).mp hterm.2.2.2.2)
      obtain ⟨x₀, y₀, _, ha4', ha6'⟩ :=
        exists_approx_singular_point W h2 h3 ha₁_ge hc₄ hc₆ hΔ (a4Min := 3) (a6Min := 3)
          (by omega) (by omega) (by decide) (by decide)
      have hx₀ := one_le_addVal_x₀_of_approx W he₂ h2 h3 ha₁_ge ha₄_ge
        (le_trans (by decide) ha4')
      have hy₀ := one_le_addVal_y₀_of_approx W ha₆_ge hx₀ (le_trans (by decide) ha6')
      have hrest : ((2 : ℕ) : ℕ∞) ≤ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + y₀ ^ 2) := by
        refine addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_) ?_
        · rw [AddValuation.map_pow]; exact le_trans (by decide) (coe_mul_le_nsmul 3 hx₀)
        · rw [AddValuation.map_mul, AddValuation.map_pow]
          exact le_add_of_nonneg_of_le bot_le (coe_mul_le_nsmul 2 hx₀)
        · rw [AddValuation.map_mul]; exact coe_add_le_add ha₄_ge hx₀
        · rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 2 hy₀
      have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2 =
          W.a₆ + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + y₀ ^ 2) := by ring
      have hv_eq : v (W.a₆ + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + y₀ ^ 2)) = 1 := by
        rw [addVal_add_of_lt_left v
          (by rw [ha₆_eq]; exact lt_of_lt_of_le (by decide) hrest), ha₆_eq]
      rw [heq, hv_eq] at ha6'; exact absurd ha6' (by decide)
    · rw [TauCeti.ReductionSymbol.componentCount_III] at hΔ hm
      rw [WeierstrassCurve.isTateTerminal_III] at hterm
      have hb₈_lt : v W.b₈ < 3 := (not_pow_dvd_iff_addVal_lt hϖ 3 W.b₈).mp hterm.2.2.2.2
      have ha₆_2 : ((2 : ℕ) : ℕ∞) ≤ v W.a₆ := (pow_dvd_iff_le_addVal hϖ 2 W.a₆).mp hterm.2.2.2.1
      obtain ⟨x₀, y₀, hxy, ha4', ha6'⟩ :=
        exists_approx_singular_point W h2 h3 ha₁_ge hc₄ hc₆ hΔ (a4Min := 4) (a6Min := 4)
          (by omega) (by omega) (by decide) (by decide)
      have hx₀ := one_le_addVal_x₀_of_approx W he₂ h2 h3 ha₁_ge ha₄_ge
        (le_trans (by decide) ha4')
      have hy₀ := one_le_addVal_y₀_of_approx W ha₆_ge hx₀ (le_trans (by decide) ha6')
      have ha₃_2 := two_le_addVal_a₃_of_approx W he₂ h2 ha₁_ge hx₀ hy₀ hxy
      have ha₄_2 : ((2 : ℕ) : ℕ∞) ≤ v W.a₄ := by
        have heq : W.a₄ = (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) -
            (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀) := by ring
        rw [heq]
        refine addVal_sub_le_of_le v (le_trans (by decide) ha4')
          (addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_)
        · rw [AddValuation.map_mul, h3, zero_add, AddValuation.map_pow]
          exact coe_mul_le_nsmul 2 hx₀
        · rw [AddValuation.map_mul, AddValuation.map_mul, h2]
          exact le_trans (Nat.cast_le.mpr (by omega : 2 ≤ e₂ + 1))
            (coe_add_le_add (a := e₂) (le_add_of_le_of_nonneg le_rfl bot_le) hx₀)
        · rw [AddValuation.map_mul]; exact coe_add_le_add ha₁_ge hy₀
      have hb₈_3 : ((3 : ℕ) : ℕ∞) ≤ v W.b₈ := by
        rw [WeierstrassCurve.b₈]
        refine addVal_sub_le_of_le v (addVal_add_le_of_le v (addVal_sub_le_of_le v
          (addVal_add_le_of_le v ?_ ?_) ?_) ?_) ?_
        · rw [AddValuation.map_mul, AddValuation.map_pow]
          exact le_trans (by decide) (coe_add_le_add (coe_mul_le_nsmul 2 ha₁_ge) ha₆_2)
        · rw [AddValuation.map_mul, AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)]
          exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ 2 * e₂ + 2))
            (coe_add_le_add (a := 2 * e₂) (le_add_of_le_of_nonneg le_rfl bot_le) ha₆_2)
        · rw [AddValuation.map_mul, AddValuation.map_mul]
          exact le_trans (by decide)
            (coe_add_le_add (coe_add_le_add ha₁_ge ha₃_2) ha₄_2)
        · rw [AddValuation.map_mul, AddValuation.map_pow]
          exact le_add_of_nonneg_of_le bot_le
            (le_trans (by decide) (coe_mul_le_nsmul 2 ha₃_2))
        · rw [AddValuation.map_pow]
          exact le_trans (by decide) (coe_mul_le_nsmul 2 ha₄_2)
      exact absurd (lt_of_le_of_lt hb₈_3 hb₈_lt) (lt_irrefl _)
    · rw [TauCeti.ReductionSymbol.componentCount_IV] at hΔ hm
      rw [WeierstrassCurve.isTateTerminal_IV] at hterm
      have hb₆_lt : v W.b₆ < 3 := (not_pow_dvd_iff_addVal_lt hϖ 3 W.b₆).mp hterm.2.2.2.2.2
      obtain ⟨x₀, y₀, hxy, ha4', ha6'⟩ :=
        exists_approx_singular_point W h2 h3 ha₁_ge hc₄ hc₆ hΔ (a4Min := 5) (a6Min := 5)
          (by omega) (by omega) (by decide) (by decide)
      have hx₀ := one_le_addVal_x₀_of_approx W he₂ h2 h3 ha₁_ge ha₄_ge
        (le_trans (by decide) ha4')
      have hy₀ := one_le_addVal_y₀_of_approx W ha₆_ge hx₀ (le_trans (by decide) ha6')
      have ha₃_2 := two_le_addVal_a₃_of_approx W he₂ h2 ha₁_ge hx₀ hy₀ hxy
      have ha₆_2 : ((2 : ℕ) : ℕ∞) ≤ v W.a₆ := (pow_dvd_iff_le_addVal hϖ 2 W.a₆).mp hterm.2.2.2.1
      have hb₆_4 : ((4 : ℕ) : ℕ∞) ≤ v W.b₆ := by
        rw [WeierstrassCurve.b₆]
        refine addVal_add_le_of_le v ?_ ?_
        · rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 2 ha₃_2
        · rw [AddValuation.map_mul,
            addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)]
          exact le_trans (Nat.cast_le.mpr (by omega : 4 ≤ 2 * e₂ + 2))
            (coe_add_le_add (a := 2 * e₂) le_rfl ha₆_2)
      exact absurd (lt_of_le_of_lt hb₆_4 hb₆_lt) (by decide)

private lemma not_gt_Δ_IVStar_IIIStar_IIStar {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    {s : TauCeti.ReductionSymbol} (hs : s = .IVStar ∨ s = .IIIStar ∨ s = .IIStar)
    (hterm : W.IsTateTerminal ϖ s)
    (hΔ : ((6 * e₂ + s.componentCount + 2 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal R W.Δ) :
    False := by
  set v := IsDiscreteValuationRing.addVal R
  have hv4 : v 4 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 0) (by norm_num)
  have hv24 : v 24 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 1) (by norm_num)
  have hv36 : v 36 = ((2 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 2) (b := 2) (by norm_num)
  have hv216 : v 216 = ((3 * e₂ : ℕ) : ℕ∞) :=
    addVal_nat_eq_mul_of_three_eq_zero h2 h3 (a := 3) (b := 3) (by norm_num)
  have hΔ' : ((6 * e₂ + (s.componentCount + 1) + 1 : ℕ) : ℕ∞) ≤ v W.Δ := by
    convert hΔ using 2
  have hcoeff : ((1 : ℕ) : ℕ∞) ≤ v W.a₁ ∧ ((2 : ℕ) : ℕ∞) ≤ v W.a₂ ∧
      ((2 : ℕ) : ℕ∞) ≤ v W.a₃ ∧ ((3 : ℕ) : ℕ∞) ≤ v W.a₄ ∧ ((4 : ℕ) : ℕ∞) ≤ v W.a₆ := by
    rcases hs with rfl | rfl | rfl
    · rw [WeierstrassCurve.isTateTerminal_IVStar] at hterm
      exact ⟨coe_le_addVal_of_dvd hϖ hterm.1,
        (pow_dvd_iff_le_addVal hϖ 2 W.a₂).mp hterm.2.1,
        (pow_dvd_iff_le_addVal hϖ 2 W.a₃).mp hterm.2.2.1,
        (pow_dvd_iff_le_addVal hϖ 3 W.a₄).mp hterm.2.2.2.1,
        (pow_dvd_iff_le_addVal hϖ 4 W.a₆).mp hterm.2.2.2.2.1⟩
    · rw [WeierstrassCurve.isTateTerminal_IIIStar] at hterm
      exact ⟨coe_le_addVal_of_dvd hϖ hterm.1,
        (pow_dvd_iff_le_addVal hϖ 2 W.a₂).mp hterm.2.1,
        le_trans (by decide) ((pow_dvd_iff_le_addVal hϖ 3 W.a₃).mp hterm.2.2.1),
        (pow_dvd_iff_le_addVal hϖ 3 W.a₄).mp hterm.2.2.2.1,
        le_trans (by decide) ((pow_dvd_iff_le_addVal hϖ 5 W.a₆).mp hterm.2.2.2.2.1)⟩
    · rw [WeierstrassCurve.isTateTerminal_IIStar] at hterm
      exact ⟨coe_le_addVal_of_dvd hϖ hterm.1,
        (pow_dvd_iff_le_addVal hϖ 2 W.a₂).mp hterm.2.1,
        le_trans (by decide) ((pow_dvd_iff_le_addVal hϖ 3 W.a₃).mp hterm.2.2.1),
        le_trans (by decide) ((pow_dvd_iff_le_addVal hϖ 4 W.a₄).mp hterm.2.2.2.1),
        le_trans (by decide) ((pow_dvd_iff_le_addVal hϖ 5 W.a₆).mp hterm.2.2.2.2.1)⟩
  have hcc_range : s.componentCount = 7 ∨ s.componentCount = 8 ∨ s.componentCount = 9 := by
    rcases hs with rfl | rfl | rfl
    · exact Or.inl TauCeti.ReductionSymbol.componentCount_IVStar
    · exact Or.inr (Or.inl TauCeti.ReductionSymbol.componentCount_IIIStar)
    · exact Or.inr (Or.inr TauCeti.ReductionSymbol.componentCount_IIStar)
  rcases addVal_c₄_c₆_of_gt_Δ W h2 h3 hΔ' with ⟨hc₄, hc₆⟩ | ⟨m, hm, hc₄, hc₆⟩
  · have hcc_ge : 7 ≤ s.componentCount := by rcases hcc_range with h | h | h <;> omega
    have hc4_ge : ((4 * e₂ + 3 : ℕ) : ℕ∞) ≤ v W.c₄ :=
      le_addVal_of_mul_le_nsmul v (k := 3) (by decide)
        (le_trans (Nat.cast_le.mpr
          (by omega : 3 * (4 * e₂ + 3) ≤ 12 * e₂ + (s.componentCount + 1) + 1)) hc₄)
    have hc6_ge : ((6 * e₂ + 5 : ℕ) : ℕ∞) ≤ v W.c₆ := by
      by_cases htop : v W.c₆ < ⊤
      · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
        rw [hn] at hc₆ ⊢; simp only [nsmul_eq_mul] at hc₆; norm_cast at hc₆ ⊢; omega
      · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
    have hb₂_1 : ((2 * e₂ + 1 : ℕ) : ℕ∞) ≤ v W.b₂ :=
      two_mul_add_one_le_addVal_b₂ W h2 h3 hcoeff.1
        (le_trans (by decide) hcoeff.2.2.2.1) (le_trans (by decide) hcoeff.2.2.2.2)
        (le_trans (Nat.cast_le.mpr (by omega : 4 * e₂ + 1 ≤ 4 * e₂ + 3)) hc4_ge)
        (le_trans (Nat.cast_le.mpr (by omega : 6 * e₂ + 1 ≤ 6 * e₂ + 5)) hc6_ge)
    have ha₁_e : ((e₂ + 1 : ℕ) : ℕ∞) ≤ v W.a₁ := by
      have hsq : ((2 * (e₂ + 1) - 1 : ℕ) : ℕ∞) ≤ v (W.a₁ ^ 2) := by
        have heq : W.a₁ ^ 2 = W.b₂ - 4 * W.a₂ := by simp only [WeierstrassCurve.b₂]; ring
        rw [heq]
        refine addVal_sub_le_of_le v
          (le_trans (Nat.cast_le.mpr (by omega : 2 * (e₂ + 1) - 1 ≤ 2 * e₂ + 1)) hb₂_1) ?_
        rw [AddValuation.map_mul, hv4]
        exact le_trans (Nat.cast_le.mpr (by omega : 2 * (e₂ + 1) - 1 ≤ 2 * e₂ + 2))
          (coe_add_le_add (a := 2 * e₂) le_rfl hcoeff.2.1)
      exact le_addVal_of_two_mul_sub_one_le_sq v hsq
    have hb₂_2 : ((2 * e₂ + 2 : ℕ) : ℕ∞) ≤ v W.b₂ := by
      rw [WeierstrassCurve.b₂]
      refine addVal_add_le_of_le v ?_ ?_
      · rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 2 ha₁_e
      · rw [AddValuation.map_mul, hv4]; exact coe_add_le_add (a := 2 * e₂) le_rfl hcoeff.2.1
    rcases hs with rfl | rfl | rfl
    · rw [WeierstrassCurve.isTateTerminal_IVStar] at hterm
      have hb₆_lt : v W.b₆ < 5 := (not_pow_dvd_iff_addVal_lt hϖ 5 W.b₆).mp hterm.2.2.2.2.2
      have hb₄_e : ((e₂ + 3 : ℕ) : ℕ∞) ≤ v W.b₄ := by
        rw [WeierstrassCurve.b₄]
        refine addVal_add_le_of_le v ?_ ?_
        · rw [AddValuation.map_mul, h2]; exact coe_add_le_add (a := e₂) le_rfl hcoeff.2.2.2.1
        · rw [AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : e₂ + 3 ≤ e₂ + 1 + 2))
            (coe_add_le_add ha₁_e hcoeff.2.2.1)
      have h216b6 : ((5 * e₂ + 5 : ℕ) : ℕ∞) ≤ v (216 * W.b₆) := by
        have heq : 216 * W.b₆ = -W.c₆ - W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ := by
          simp only [WeierstrassCurve.c₆]; ring
        rw [heq]
        refine addVal_add_le_of_le v (addVal_sub_le_of_le v ?_ ?_) ?_
        · rw [AddValuation.map_neg]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 5 ≤ 6 * e₂ + 5)) hc6_ge
        · rw [AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 5 ≤ 3 * (2 * e₂ + 2)))
            (coe_mul_le_nsmul 3 hb₂_2)
        · rw [AddValuation.map_mul, AddValuation.map_mul, hv36]
          exact le_trans
            (Nat.cast_le.mpr (by omega : 5 * e₂ + 5 ≤ 2 * e₂ + (2 * e₂ + 2) + (e₂ + 3)))
            (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl hb₂_2) hb₄_e)
      rw [AddValuation.map_mul, hv216] at h216b6
      have hb₆_5 : ((5 : ℕ) : ℕ∞) ≤ v W.b₆ := by
        by_cases htop : v W.b₆ < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at h216b6 ⊢; norm_cast at h216b6 ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact absurd (lt_of_le_of_lt hb₆_5 hb₆_lt) (lt_irrefl _)
    · rw [TauCeti.ReductionSymbol.componentCount_IIIStar] at hΔ
      rw [WeierstrassCurve.isTateTerminal_IIIStar] at hterm
      have ha₃_3 : ((3 : ℕ) : ℕ∞) ≤ v W.a₃ :=
        (pow_dvd_iff_le_addVal hϖ 3 W.a₃).mp hterm.2.2.1
      have ha₄_eq : v W.a₄ = 3 := addVal_eq_of_le_of_lt v hcoeff.2.2.2.1
        ((not_pow_dvd_iff_addVal_lt hϖ 4 W.a₄).mp hterm.2.2.2.2.2)
      have hb₄_eq : v W.b₄ = ((e₂ + 3 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.b₄, addVal_add_of_lt_left v]
        · rw [AddValuation.map_mul, h2, ha₄_eq]; norm_cast
        · rw [AddValuation.map_mul, h2, ha₄_eq, AddValuation.map_mul]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : e₂ + 3 < e₂ + 1 + 3))
            (coe_add_le_add ha₁_e ha₃_3)
      have hc4_lt : v W.c₄ = ((4 * e₂ + 3 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.c₄, addVal_sub_of_lt_right v]
        · rw [AddValuation.map_mul, hv24, hb₄_eq]; norm_cast; omega
        · rw [AddValuation.map_mul, hv24, hb₄_eq, AddValuation.map_pow]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 3 * e₂ + (e₂ + 3) < 2 * (2 * e₂ + 2)))
            (coe_mul_le_nsmul 2 hb₂_2)
      have hc4_4 : ((4 * e₂ + 4 : ℕ) : ℕ∞) ≤ v W.c₄ := by
        have hc4' : ((12 * e₂ + 10 : ℕ) : ℕ∞) ≤ 3 • v W.c₄ := by
          rw [TauCeti.ReductionSymbol.componentCount_IIIStar] at hc₄; exact hc₄
        by_cases htop : v W.c₄ < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at hc4' ⊢; simp only [nsmul_eq_mul] at hc4'; norm_cast at hc4' ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      rw [hc4_lt] at hc4_4; norm_cast at hc4_4; omega
    · rw [TauCeti.ReductionSymbol.componentCount_IIStar] at hΔ
      rw [WeierstrassCurve.isTateTerminal_IIStar] at hterm
      have ha₆_eq : v W.a₆ = 5 := addVal_eq_of_le_of_lt v
        (le_trans (by decide) ((pow_dvd_iff_le_addVal hϖ 5 W.a₆).mp hterm.2.2.2.2.1))
        ((not_pow_dvd_iff_addVal_lt hϖ 6 W.a₆).mp hterm.2.2.2.2.2)
      have hc6_6 : ((6 * e₂ + 6 : ℕ) : ℕ∞) ≤ v W.c₆ := by
        have hc6' : ((12 * e₂ + 11 : ℕ) : ℕ∞) ≤ 2 • v W.c₆ := by
          rw [TauCeti.ReductionSymbol.componentCount_IIStar] at hc₆; exact hc₆
        by_cases htop : v W.c₆ < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at hc6' ⊢; simp only [nsmul_eq_mul] at hc6'; norm_cast at hc6' ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      have hb₄_e : ((e₂ + 4 : ℕ) : ℕ∞) ≤ v W.b₄ := by
        rw [WeierstrassCurve.b₄]
        refine addVal_add_le_of_le v ?_ ?_
        · rw [AddValuation.map_mul, h2]
          exact coe_add_le_add (a := e₂) le_rfl
            ((pow_dvd_iff_le_addVal hϖ 4 W.a₄).mp hterm.2.2.2.1)
        · rw [AddValuation.map_mul]
          exact le_trans (Nat.cast_le.mpr (by omega : e₂ + 4 ≤ e₂ + 1 + 3))
            (coe_add_le_add ha₁_e ((pow_dvd_iff_le_addVal hϖ 3 W.a₃).mp hterm.2.2.1))
      have h216b6 : ((5 * e₂ + 6 : ℕ) : ℕ∞) ≤ v (216 * W.b₆) := by
        have heq : 216 * W.b₆ = -W.c₆ - W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ := by
          simp only [WeierstrassCurve.c₆]; ring
        rw [heq]
        refine addVal_add_le_of_le v (addVal_sub_le_of_le v ?_ ?_) ?_
        · rw [AddValuation.map_neg]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 6 ≤ 6 * e₂ + 6)) hc6_6
        · rw [AddValuation.map_pow]
          exact le_trans (Nat.cast_le.mpr (by omega : 5 * e₂ + 6 ≤ 3 * (2 * e₂ + 2)))
            (coe_mul_le_nsmul 3 hb₂_2)
        · rw [AddValuation.map_mul, AddValuation.map_mul, hv36]
          exact le_trans
            (Nat.cast_le.mpr (by omega : 5 * e₂ + 6 ≤ 2 * e₂ + (2 * e₂ + 2) + (e₂ + 4)))
            (coe_add_le_add (coe_add_le_add (a := 2 * e₂) le_rfl hb₂_2) hb₄_e)
      rw [AddValuation.map_mul, hv216] at h216b6
      have h4a₆ : v (4 * W.a₆) = ((2 * e₂ + 5 : ℕ) : ℕ∞) := by
        rw [AddValuation.map_mul, hv4, ha₆_eq]; norm_cast
      have hne : v (W.a₃ ^ 2) ≠ v (4 * W.a₆) := by
        rw [h4a₆, AddValuation.map_pow]
        exact (ne_two_nsmul_of_odd (by omega) (v W.a₃)).symm
      have hb₆_le : v W.b₆ ≤ ((2 * e₂ + 5 : ℕ) : ℕ∞) := by
        rw [WeierstrassCurve.b₆, addVal_add_of_distinct_val v hne, h4a₆]
        exact min_le_right _ _
      have hbad := le_trans h216b6
        (add_le_add (le_rfl : ((3 * e₂ : ℕ) : ℕ∞) ≤ ((3 * e₂ : ℕ) : ℕ∞)) hb₆_le)
      norm_cast at hbad; omega
  · obtain ⟨x₀, y₀, hxy, ha4', ha6'⟩ :=
      exists_approx_singular_point W h2 h3 hcoeff.1 hc₄ hc₆ hΔ
        (a4Min := s.componentCount - 2) (a6Min := s.componentCount - 1)
        (by rcases hcc_range with h | h | h <;> omega)
        (by rcases hcc_range with h | h | h <;> omega)
        (by rcases hcc_range with h | h | h <;> omega)
        (by rcases hcc_range with h | h | h <;> omega)
    have hx₀ := one_le_addVal_x₀_of_approx W he₂ h2 h3 hcoeff.1
      (le_trans (by decide) hcoeff.2.2.2.1) (le_trans (by
        rcases hcc_range with h | h | h <;> simp [h]) ha4')
    by_cases hx1 : v x₀ = 1
    · have hx1_pow2 : ((2 : ℕ) : ℕ∞) ≤ v (x₀ ^ 2) := by rw [AddValuation.map_pow, hx1]; simp
      have ht1 : v (x₀ ^ 3) = 3 := by rw [AddValuation.map_pow, hx1]; simp
      have ht2 : ((4 : ℕ) : ℕ∞) ≤ v (W.a₂ * x₀ ^ 2) := by
        rw [AddValuation.map_mul]; exact coe_add_le_add hcoeff.2.1 hx1_pow2
      have ht3 : ((4 : ℕ) : ℕ∞) ≤ v (W.a₄ * x₀) := by
        rw [AddValuation.map_mul, hx1]; exact coe_add_le_add hcoeff.2.2.2.1 (b := 1) le_rfl
      have ht_sum : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = 3 := by
        rw [addVal_four_terms_eq v, ht1]
        · rw [ht1]; exact lt_of_lt_of_le (by decide) ht2
        · rw [ht1]; exact lt_of_lt_of_le (by decide) ht3
        · rw [ht1]; exact lt_of_lt_of_le (by decide) hcoeff.2.2.2.2
      have hne : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) ≠ v (y₀ ^ 2) := by
        rw [ht_sum, AddValuation.map_pow]; exact ne_two_nsmul_of_odd (by decide) (v y₀)
      have hle : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) ≤ 3 := by
        rw [addVal_add_of_distinct_val v hne, ht_sum]; exact min_le_left _ _
      have hbad := le_trans ha6' hle
      norm_cast at hbad; rcases hcc_range with h | h | h <;> omega
    · have hx2 : ((2 : ℕ) : ℕ∞) ≤ v x₀ := by
        by_cases htop : v x₀ < ⊤
        · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
          rw [hn] at hx₀ hx1 ⊢; norm_cast at hx₀ hx1 ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      rcases hs with rfl | rfl | rfl
      · rw [TauCeti.ReductionSymbol.componentCount_IVStar] at ha4' ha6'
        rw [WeierstrassCurve.isTateTerminal_IVStar] at hterm
        have hb₆_eq : v W.b₆ = 4 := addVal_eq_of_le_of_lt v (by
          rw [WeierstrassCurve.b₆]
          refine addVal_add_le_of_le v (by
            rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 2 hcoeff.2.2.1) ?_
          rw [AddValuation.map_mul, hv4]
          exact le_trans (Nat.cast_le.mpr (by omega : 4 ≤ 2 * e₂ + 4))
            (coe_add_le_add (a := 2 * e₂) le_rfl hcoeff.2.2.2.2))
          ((not_pow_dvd_iff_addVal_lt hϖ 5 W.b₆).mp hterm.2.2.2.2.2)
        have ha₃_eq : v W.a₃ = 2 := by
          have hsq : v (W.a₃ ^ 2) = 4 := by
            have heq : W.a₃ ^ 2 = W.b₆ - 4 * W.a₆ := by simp only [WeierstrassCurve.b₆]; ring
            rw [heq, addVal_sub_of_lt_left v]
            · exact hb₆_eq
            · rw [hb₆_eq, AddValuation.map_mul, hv4]
              exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 4 < 2 * e₂ + 4))
                (coe_add_le_add (a := 2 * e₂) le_rfl hcoeff.2.2.2.2)
          have ha3_lt : v W.a₃ < ⊤ := by
            by_contra h; rw [not_lt, top_le_iff] at h
            rw [AddValuation.map_pow, h] at hsq; simp at hsq
          obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v ha3_lt
          rw [AddValuation.map_pow, hn] at hsq; simp only [nsmul_eq_mul] at hsq
          rw [hn]; norm_cast at hsq ⊢; omega
        by_cases hy2 : ((2 : ℕ) : ℕ∞) ≤ v y₀
        · have ha3_3 : ((3 : ℕ) : ℕ∞) ≤ v W.a₃ := by
            have heq : W.a₃ = -(2 * y₀ + W.a₁ * x₀) := by linear_combination hxy
            rw [heq, AddValuation.map_neg]
            refine addVal_add_le_of_le v ?_ ?_
            · rw [AddValuation.map_mul, h2]
              exact le_trans (Nat.cast_le.mpr (by omega : 3 ≤ e₂ + 2))
                (coe_add_le_add (a := e₂) le_rfl hy2)
            · rw [AddValuation.map_mul]; exact coe_add_le_add hcoeff.1 hx2
          rw [ha₃_eq] at ha3_3; exact absurd ha3_3 (by decide)
        · rw [not_le] at hy2
          have hy_sq : v (y₀ ^ 2) ≤ 2 := by
            obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v (lt_of_lt_of_le hy2 le_top)
            rw [AddValuation.map_pow, hn]; simp only [nsmul_eq_mul]
            rw [hn] at hy2; norm_cast at hy2 ⊢; omega
          have hrest : ((4 : ℕ) : ℕ∞) ≤ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by
            refine addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_)
              hcoeff.2.2.2.2
            · rw [AddValuation.map_pow]; exact le_trans (by decide) (coe_mul_le_nsmul 3 hx2)
            · rw [AddValuation.map_mul, AddValuation.map_pow]
              exact le_trans (by decide) (coe_add_le_add hcoeff.2.1 (coe_mul_le_nsmul 2 hx2))
            · rw [AddValuation.map_mul]
              exact le_trans (by decide) (coe_add_le_add hcoeff.2.2.2.1 hx2)
          have hne : v (y₀ ^ 2) ≠ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) :=
            ne_of_lt (lt_of_le_of_lt hy_sq (lt_of_lt_of_le (by decide) hrest))
          have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2 =
              y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by ring
          have hle : v (y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)) ≤ 2 := by
            rw [addVal_add_of_distinct_val v hne]; exact le_trans (min_le_left _ _) hy_sq
          rw [heq] at ha6'; exact absurd (le_trans ha6' hle) (by decide)
      · rw [TauCeti.ReductionSymbol.componentCount_IIIStar] at ha4' ha6'
        rw [WeierstrassCurve.isTateTerminal_IIIStar] at hterm
        have ha₄_eq : v W.a₄ = 3 := addVal_eq_of_le_of_lt v hcoeff.2.2.2.1
          ((not_pow_dvd_iff_addVal_lt hϖ 4 W.a₄).mp hterm.2.2.2.2.2)
        have hy_le : v (W.a₁ * y₀) ≤ 3 := by
          by_contra hlt; rw [not_le] at hlt
          have hge4 : ((4 : ℕ) : ℕ∞) ≤ v (W.a₁ * y₀) := by
            by_cases htop : v (W.a₁ * y₀) < ⊤
            · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
              rw [hn] at hlt ⊢; norm_cast at hlt ⊢
            · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
          have hv_other : ((4 : ℕ) : ℕ∞) ≤ v (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀) := by
            refine addVal_sub_le_of_le v (addVal_add_le_of_le v ?_ ?_) hge4
            · rw [AddValuation.map_mul, h3, zero_add, AddValuation.map_pow]
              exact coe_mul_le_nsmul 2 hx2
            · rw [AddValuation.map_mul, AddValuation.map_mul, h2]
              exact le_trans (Nat.cast_le.mpr (by omega : 4 ≤ e₂ + 2 + 2))
                (coe_add_le_add (coe_add_le_add (a := e₂) le_rfl hcoeff.2.1) hx2)
          have heq : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ =
              W.a₄ + (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀) := by ring
          have hv3 : v (W.a₄ + (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ - W.a₁ * y₀)) = 3 := by
            rw [addVal_add_of_lt_left v
              (by rw [ha₄_eq]; exact lt_of_lt_of_le (by decide) hv_other), ha₄_eq]
          rw [heq, hv3] at ha4'; exact absurd ha4' (by decide)
        have hy_2 : v y₀ ≤ 2 := by
          by_cases htop : v y₀ < ⊤
          · obtain ⟨n, hn⟩ := addVal_eq_nat_of_lt_top v htop
            have h1 : 1 ≤ v W.a₁ := hcoeff.1
            by_cases h1t : v W.a₁ < ⊤
            · obtain ⟨m₁, hm₁⟩ := addVal_eq_nat_of_lt_top v h1t
              rw [AddValuation.map_mul, hm₁, hn] at hy_le; rw [hm₁] at h1
              norm_cast at hy_le h1; rw [hn]; norm_cast; omega
            · rw [not_lt, top_le_iff] at h1t
              rw [AddValuation.map_mul, h1t, top_add] at hy_le; simp at hy_le
          · rw [not_lt, top_le_iff] at htop
            rw [AddValuation.map_mul, htop, add_top] at hy_le; simp at hy_le
        have hy_sq : v (y₀ ^ 2) ≤ 4 := by
          rw [AddValuation.map_pow]; exact le_trans (nsmul_le_nsmul_right hy_2 2) (by decide)
        have hrest : ((5 : ℕ) : ℕ∞) ≤ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by
          refine addVal_add_le_of_le v (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_)
            ((pow_dvd_iff_le_addVal hϖ 5 W.a₆).mp hterm.2.2.2.2.1)
          · rw [AddValuation.map_pow]; exact le_trans (by decide) (coe_mul_le_nsmul 3 hx2)
          · rw [AddValuation.map_mul, AddValuation.map_pow]
            exact le_trans (by decide) (coe_add_le_add hcoeff.2.1 (coe_mul_le_nsmul 2 hx2))
          · rw [AddValuation.map_mul]
            exact coe_add_le_add (le_of_eq ha₄_eq.symm) hx2
        have hne : v (y₀ ^ 2) ≠ v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) :=
          ne_of_lt (lt_of_le_of_lt hy_sq (lt_of_lt_of_le (by decide) hrest))
        have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2 =
            y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) := by ring
        have hle : v (y₀ ^ 2 + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)) ≤ 4 := by
          rw [addVal_add_of_distinct_val v hne]; exact le_trans (min_le_left _ _) hy_sq
        rw [heq] at ha6'; exact absurd (le_trans ha6' hle) (by decide)
      · rw [TauCeti.ReductionSymbol.componentCount_IIStar] at ha4' ha6'
        rw [WeierstrassCurve.isTateTerminal_IIStar] at hterm
        have ha₆_eq : v W.a₆ = 5 := addVal_eq_of_le_of_lt v
          (le_trans (by decide) ((pow_dvd_iff_le_addVal hϖ 5 W.a₆).mp hterm.2.2.2.2.1))
          ((not_pow_dvd_iff_addVal_lt hϖ 6 W.a₆).mp hterm.2.2.2.2.2)
        have ht_sum : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = 5 := by
          have heq : x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ =
              W.a₆ + (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀) := by ring
          rw [heq, addVal_add_of_lt_left v]
          · exact ha₆_eq
          · rw [ha₆_eq]
            refine lt_of_lt_of_le (by decide : (5 : ℕ∞) < 6)
              (addVal_add_le_of_le v (addVal_add_le_of_le v ?_ ?_) ?_)
            · rw [AddValuation.map_pow]; exact coe_mul_le_nsmul 3 hx2
            · rw [AddValuation.map_mul, AddValuation.map_pow]
              exact coe_add_le_add hcoeff.2.1 (coe_mul_le_nsmul 2 hx2)
            · rw [AddValuation.map_mul]
              exact coe_add_le_add
                ((pow_dvd_iff_le_addVal hϖ 4 W.a₄).mp hterm.2.2.2.1) hx2
        have hne : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) ≠ v (y₀ ^ 2) := by
          rw [ht_sum, AddValuation.map_pow]; exact ne_two_nsmul_of_odd (by decide) (v y₀)
        have hle : v (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ + y₀ ^ 2) ≤ 5 := by
          rw [addVal_add_of_distinct_val v hne, ht_sum]; exact min_le_left _ _
        exact absurd (le_trans ha6' hle) (by decide)

private lemma addVal_Δ_le_of_addVal_two_pos {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (W : WeierstrassCurve R) {ϖ : R} (hϖ : Irreducible ϖ)
    {e₂ : ℕ} (he₂ : 0 < e₂)
    (h2 : IsDiscreteValuationRing.addVal R 2 = e₂)
    (h3 : IsDiscreteValuationRing.addVal R 3 = 0)
    {s : TauCeti.ReductionSymbol} (hs : ∀ n, s ≠ .I n)
    (hterm : W.IsTateTerminal ϖ s) :
    IsDiscreteValuationRing.addVal R W.Δ ≤ ((s.componentCount + 1 + 6 * e₂ : ℕ) : ℕ∞) := by
  cases s with
  | I n => exact absurd rfl (hs n)
  | IStar n => exact addVal_Δ_le_of_isTateTerminal_IStar W hϖ he₂ h2 h3 hterm
  | II =>
      by_contra hlt; rw [not_le] at hlt
      have hΔ : ((6 * e₂ + TauCeti.ReductionSymbol.II.componentCount + 2 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal R W.Δ := by
        by_cases htop : IsDiscreteValuationRing.addVal R W.Δ < ⊤
        · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top _ htop
          rw [hd] at hlt ⊢; norm_cast at hlt ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact not_gt_Δ_II_III_IV W hϖ he₂ h2 h3 (Or.inl rfl) hterm hΔ
  | III =>
      by_contra hlt; rw [not_le] at hlt
      have hΔ : ((6 * e₂ + TauCeti.ReductionSymbol.III.componentCount + 2 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal R W.Δ := by
        by_cases htop : IsDiscreteValuationRing.addVal R W.Δ < ⊤
        · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top _ htop
          rw [hd] at hlt ⊢; norm_cast at hlt ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact not_gt_Δ_II_III_IV W hϖ he₂ h2 h3 (Or.inr (Or.inl rfl)) hterm hΔ
  | IV =>
      by_contra hlt; rw [not_le] at hlt
      have hΔ : ((6 * e₂ + TauCeti.ReductionSymbol.IV.componentCount + 2 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal R W.Δ := by
        by_cases htop : IsDiscreteValuationRing.addVal R W.Δ < ⊤
        · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top _ htop
          rw [hd] at hlt ⊢; norm_cast at hlt ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact not_gt_Δ_II_III_IV W hϖ he₂ h2 h3 (Or.inr (Or.inr rfl)) hterm hΔ
  | IVStar =>
      by_contra hlt; rw [not_le] at hlt
      have hΔ : ((6 * e₂ + TauCeti.ReductionSymbol.IVStar.componentCount + 2 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal R W.Δ := by
        by_cases htop : IsDiscreteValuationRing.addVal R W.Δ < ⊤
        · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top _ htop
          rw [hd] at hlt ⊢; norm_cast at hlt ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact not_gt_Δ_IVStar_IIIStar_IIStar W hϖ he₂ h2 h3 (Or.inl rfl) hterm hΔ
  | IIIStar =>
      by_contra hlt; rw [not_le] at hlt
      have hΔ : ((6 * e₂ + TauCeti.ReductionSymbol.IIIStar.componentCount + 2 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal R W.Δ := by
        by_cases htop : IsDiscreteValuationRing.addVal R W.Δ < ⊤
        · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top _ htop
          rw [hd] at hlt ⊢; norm_cast at hlt ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact not_gt_Δ_IVStar_IIIStar_IIStar W hϖ he₂ h2 h3 (Or.inr (Or.inl rfl)) hterm hΔ
  | IIStar =>
      by_contra hlt; rw [not_le] at hlt
      have hΔ : ((6 * e₂ + TauCeti.ReductionSymbol.IIStar.componentCount + 2 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal R W.Δ := by
        by_cases htop : IsDiscreteValuationRing.addVal R W.Δ < ⊤
        · obtain ⟨d, hd⟩ := addVal_eq_nat_of_lt_top _ htop
          rw [hd] at hlt ⊢; norm_cast at hlt ⊢; omega
        · rw [not_lt, top_le_iff] at htop; rw [htop]; exact le_top
      exact not_gt_Δ_IVStar_IIIStar_IIStar W hϖ he₂ h2 h3 (Or.inr (Or.inr rfl)) hterm hΔ

end ResidueCharTwoBounds

/-- **Silverman–Ogg conductor exponent bound**: at any height-one prime `v` of `𝓞 K`, the
algorithmic Ogg conductor exponent of an elliptic curve `W / K` satisfies
`f_v(W) ≤ 2 + 3 * idealVal v 3 + 6 * idealVal v 2`. -/
theorem algorithmicOggExponent_le
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤
      2 + 3 * NumberField.idealVal v (3 : 𝓞 K) + 6 * NumberField.idealVal v (2 : 𝓞 K) := by
  set R := Localization.AtPrime v.asIdeal
  by_cases hle2 : W.algorithmicOggExponent R ≤ 2
  · dsimp only [R] at hle2; omega
  · have hf_ge : 2 ≤ W.algorithmicOggExponent R := by omega
    have hadd := (W.two_le_algorithmicOggExponent_iff (R := R)).mp hf_ge
    have hs : ∀ n, W.reductionSymbol R ≠ .I n :=
      (W.forall_reductionSymbol_ne_I_iff (R := R)).mpr hadd
    obtain ⟨W', D, ϖ, hmin, hD, hϖ, hterm⟩ := W.exists_isTateTerminal_reductionSymbol R
    have hvΔ_eq :=
      WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
        R W D hD
    have hogg := W.natCast_algorithmicOggExponent (R := R)
    rw [TauCeti.ReductionSymbol.algorithmicOggExponent_def] at hogg
    have h2_eq := addVal_algebraMap_ringOfIntegers v (x := (2 : 𝓞 K)) (by norm_num)
    have h3_eq := addVal_algebraMap_ringOfIntegers v (x := (3 : 𝓞 K)) (by norm_num)
    have h2_cast : algebraMap (𝓞 K) R (2 : 𝓞 K) = (2 : R) := map_ofNat _ 2
    have h3_cast : algebraMap (𝓞 K) R (3 : 𝓞 K) = (3 : R) := map_ofNat _ 3
    rw [h2_cast] at h2_eq
    rw [h3_cast] at h3_eq
    have hvΔ_le : IsDiscreteValuationRing.addVal R W'.Δ ≤
        (((W.reductionSymbol R).componentCount + 1 + 3 * NumberField.idealVal v (3 : 𝓞 K) +
          6 * NumberField.idealVal v (2 : 𝓞 K) : ℕ) : ℕ∞) := by
      rcases addVal_two_or_three_eq_zero R with h2z | h3z
      · have he2z : NumberField.idealVal v (2 : 𝓞 K) = 0 := by
          rw [h2_eq] at h2z; exact ENat.natCast_inj.mp h2z
        have hle := addVal_Δ_le_of_addVal_two_eq_zero hϖ h2z h3_eq hs hterm
        simpa [he2z] using hle
      · have he3z : NumberField.idealVal v (3 : 𝓞 K) = 0 := by
          rw [h3_eq] at h3z; exact ENat.natCast_inj.mp h3z
        by_cases he2_pos : 0 < NumberField.idealVal v (2 : 𝓞 K)
        · have hle := addVal_Δ_le_of_addVal_two_pos W' hϖ he2_pos h2_eq h3z hs hterm
          simpa [he3z] using hle
        · have he2z : NumberField.idealVal v (2 : 𝓞 K) = 0 := by omega
          have h2z : IsDiscreteValuationRing.addVal R 2 = 0 := by rw [h2_eq, he2z]; rfl
          have hle := addVal_Δ_le_of_addVal_two_eq_zero hϖ h2z h3_eq hs hterm
          simpa [he2z, he3z] using hle
    rw [← hvΔ_eq] at hvΔ_le
    norm_cast at hvΔ_le
    dsimp only [R] at hogg hvΔ_le
    omega

end PaperLib.NumberTheory
