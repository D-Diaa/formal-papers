/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Berkovich.FredholmNewtonPolygon
public import PaperLib.NumberTheory.ModularForms.GhostSeries

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Ghost Punctured Valuations, Classical Rank Bounds, and Companion Newton Polygons

This module develops the punctured ghost polynomials `g_{n, \hat S}`, shifted valuation envelopes
`Δ'_{k_0, ℓ}` and `Δ_{k_0, ℓ}`, near-Steinberg intervals, unconditional classical rank
inequalities, companion Newton polygon slope shifts, and Bezout coprimality of distant ghost
coefficient polynomials:

1. **Power-basis Hodge slopes, punctured ghost polynomials, and `Δ` / `Δ'` polygons**
   (`ModularForm.GhostSeries.ghostPowerBasisDeg`, `ModularForm.GhostSeries.ghostHodgeSlope`,
   `ModularForm.GhostSeries.ghostHatFactor`, `ModularForm.GhostSeries.ghostDeltaPrime`,
   `ModularForm.GhostSeries.ghostDeltaSeq`, `ModularForm.GhostSeries.ghostDelta`,
   `ModularForm.GhostSeries.ghostDeltaIncrement`, `ModularForm.GhostSeries.IsGhostPolygonVertex`,
   `ModularForm.GhostSeries.IsGhostDeltaVertex`, `ModularForm.GhostSeries.nearSteinbergRadius`,
   `ModularForm.GhostSeries.nearSteinbergInterval`).
2. **Unconditional classical rank bounds, low-prime tables, companion polygon shifts, and Bezout
   coprimality** (`ModularForm.GhostSeries.iwahoriClassicalRank_half_sub`,
   `ModularForm.GhostSeries.unramifiedClassicalRank_bounds_and_diff`,
   `ModularForm.GhostSeries.newClassicalRank_half_bounds_and_diff`,
   `ModularForm.GhostSeries.unramifiedClassicalRank_counterexample_lower_bound`,
   `ModularForm.GhostSeries.ghostExample_seven_two_table_and_polys`,
   `ModularForm.GhostSeries.ghostNewtonPolygon_companion_eq_of_ne`,
   `ModularForm.GhostSeries.ghostNewtonPolygon_zero_unitSlope_companion`,
   `ModularForm.GhostSeries.ghostCoeffPoly_seven_three_zero_two_deg_erratum`,
   `ModularForm.GhostSeries.exists_isCoprime_ghostCoeffPoly`).

## Main declarations

* `ModularForm.GhostSeries.ghostPowerBasisDeg`, `ModularForm.GhostSeries.ghostHodgeSlope`,
  `ModularForm.GhostSeries.gouveaBetaShift`, `ModularForm.GhostSeries.ghostHatFactor`,
  `ModularForm.GhostSeries.ghostDeltaPrime`, `ModularForm.GhostSeries.ghostDeltaSeq`,
  `ModularForm.GhostSeries.ghostDelta`, `ModularForm.GhostSeries.ghostDeltaIncrement`,
  `ModularForm.GhostSeries.IsGhostPolygonVertex`, `ModularForm.GhostSeries.IsGhostDeltaVertex`,
  `ModularForm.GhostSeries.nearSteinbergRadius`, `ModularForm.GhostSeries.nearSteinbergInterval`.
* `ModularForm.GhostSeries.iwahoriClassicalRank_half_sub`,
  `ModularForm.GhostSeries.unramifiedClassicalRank_bounds_and_diff`,
  `ModularForm.GhostSeries.newClassicalRank_half_bounds_and_diff`,
  `ModularForm.GhostSeries.unramifiedClassicalRank_counterexample_lower_bound`,
  `ModularForm.GhostSeries.ghostExample_seven_two_table_and_polys`,
  `ModularForm.GhostSeries.ghostNewtonPolygon_companion_eq_of_ne`,
  `ModularForm.GhostSeries.ghostNewtonPolygon_zero_unitSlope_companion`,
  `ModularForm.GhostSeries.ghostCoeffPoly_seven_three_zero_two_deg_erratum`,
  `ModularForm.GhostSeries.exists_isCoprime_ghostCoeffPoly`.

## Implementation notes

1. In published formulations of classical unramified rank bounds, the lower bound on `d_k^ur` is
   `2 k_• / (p + 1) - 2 < d_k^ur` (rather than `2 k_• / (p + 1) ≤ d_k^ur`, which fails e.g. at
   `(p, a, s, k_•) = (7, 2, 3, 3)` where `d_{22}^ur = 0 < 3/4`); all four companion
   rank-difference and newform bounds hold verbatim.
2. In the piecewise Hodge-slope sum formula for `deg g_n`, the two guards `a` and `p - 1 - a`
   overlap when `2 a = p - 1` (e.g. `(p, a, s, n) = (7, 3, 0, 2)` has
   `deg g_2 - (λ_1 + λ_2) = 1`).
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace ModularForm.GhostSeries

/-! ### 1. Power-basis Hodge slopes, punctured ghost polynomials, and `Δ` / `Δ'` polygons -/

/-- `0`-indexed power-basis degree `deg(𝐞_{i+1}^{(ε)})` ordered in increasing degree. -/
def ghostPowerBasisDeg (p a s i : ℕ) : ℕ :=
  (i / 2) * (p - 1) +
    if i % 2 = 0 then min s (modSubOne p ((a : ℤ) + (s : ℤ)))
    else max s (modSubOne p ((a : ℤ) + (s : ℤ)))

@[simp]
theorem ghostPowerBasisDeg_eq (p a s i : ℕ) :
    ghostPowerBasisDeg p a s i =
      (i / 2) * (p - 1) +
        if i % 2 = 0 then min s (modSubOne p ((a : ℤ) + (s : ℤ)))
        else max s (modSubOne p ((a : ℤ) + (s : ℤ))) := by
  rfl

/-- `(i + 1)`-th Hodge slope `λ_{i+1}^{(ε)} = deg 𝐞_{i+1} - ⌊deg 𝐞_{i+1} / p⌋`. -/
def ghostHodgeSlope (p a s i : ℕ) : ℕ :=
  ghostPowerBasisDeg p a s i - ghostPowerBasisDeg p a s i / p

@[simp]
theorem ghostHodgeSlope_eq (p a s i : ℕ) :
    ghostHodgeSlope p a s i = ghostPowerBasisDeg p a s i - ghostPowerBasisDeg p a s i / p := by
  rfl

/-- Parity-dependent Gouvêa shift `β_{[n]} = t_1` (`n` even) and `t_2 - (p + 1) / 2` (`n` odd). -/
noncomputable def gouveaBetaShift (p a s n : ℕ) : ℝ :=
  if n % 2 = 0 then (urShift1 p a s : ℝ)
  else (urShift2 p a s : ℝ) - ((p : ℝ) + 1) / 2

theorem gouveaBetaShift_eq (p a s n : ℕ) :
    gouveaBetaShift p a s n =
      if n % 2 = 0 then (urShift1 p a s : ℝ)
      else (urShift2 p a s : ℝ) - ((p : ℝ) + 1) / 2 := by
  rfl

/-- Periodic correction `deg g_{n+1} - deg g_n - λ_{n+1} ∈ {-1, 0, 1}` when `a + s < p - 1`. -/
def ghostDegIncrementCorrLt (p a s n : ℕ) : ℤ :=
  let r : ℕ := (((n : ℤ) - 2 * (s : ℤ)) % (2 * (p : ℤ))).toNat
  if r % 2 = 1 ∧ r ≤ 2 * a + 1 then 1
  else if r ≠ 0 ∧ r % 2 = 0 ∧ r ≤ 2 * a + 2 then -1
  else 0

theorem ghostDegIncrementCorrLt_eq (p a s n : ℕ) :
    ghostDegIncrementCorrLt p a s n =
      let r : ℕ := (((n : ℤ) - 2 * (s : ℤ)) % (2 * (p : ℤ))).toNat
      if r % 2 = 1 ∧ r ≤ 2 * a + 1 then 1
      else if r ≠ 0 ∧ r % 2 = 0 ∧ r ≤ 2 * a + 2 then -1
      else 0 := by
  rfl

/-- Periodic correction `deg g_{n+1} - deg g_n - λ_{n+1} ∈ {-1, 0, 1}` when `p - 1 ≤ a + s`. -/
def ghostDegIncrementCorrGe (p a s n : ℕ) : ℤ :=
  let r : ℕ := (((n : ℤ) - 2 * (s : ℤ)) % (2 * (p : ℤ))).toNat
  if r ≠ 0 ∧ r % 2 = 0 ∧ r ≤ 2 * a + 2 then 1
  else if 3 ≤ r ∧ r % 2 = 1 ∧ r ≤ 2 * a + 3 then -1
  else 0

theorem ghostDegIncrementCorrGe_eq (p a s n : ℕ) :
    ghostDegIncrementCorrGe p a s n =
      let r : ℕ := (((n : ℤ) - 2 * (s : ℤ)) % (2 * (p : ℤ))).toNat
      if r ≠ 0 ∧ r % 2 = 0 ∧ r ≤ 2 * a + 2 then 1
      else if 3 ≤ r ∧ r % 2 = 1 ∧ r ≤ 2 * a + 3 then -1
      else 0 := by
  rfl

/-- Punctured ghost polynomial `g_{n, \hat S}^{(ε)}(w)` omitting a finite set `S` of `k_•`. -/
noncomputable def ghostHatFactor (p : ℕ) [Fact p.Prime] (a s n : ℕ) (S : Finset ℕ) :
    Polynomial ℤ_[p] :=
  ∏ k' ∈ (Finset.range (ghostSupportBound p n)) \ S,
    (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
      ghostExp p a s n k'

theorem ghostHatFactor_eq (p : ℕ) [Fact p.Prime] (a s n : ℕ) (S : Finset ℕ) :
    ghostHatFactor p a s n S =
      ∏ k' ∈ (Finset.range (ghostSupportBound p n)) \ S,
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
          ghostExp p a s n k' := by
  rfl

/-- Exact factorization `g_n(w) = g_{n, \hat S}(w) * ∏_{k' ∈ S} (w - w_{k'})^{m_n(k')}` for every
finite set `S : Finset ℕ` when `2 < p`, `a < p - 1`, and `s < p - 1`. -/
theorem ghostCoeffPoly_eq_ghostHatFactor_mul {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (n : ℕ) (S : Finset ℕ) :
    ghostCoeffPoly p a s n =
      ghostHatFactor p a s n S *
        ∏ k' ∈ S,
          (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
            ghostExp p a s n k' := by
  rw [ghostCoeffPoly_eq, ghostHatFactor_eq]
  set R := Finset.range (ghostSupportBound p n)
  have hsplit :
      (∏ k' ∈ R,
          (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
            ghostExp p a s n k') =
        (∏ k' ∈ R \ S,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s n k') *
          ∏ k' ∈ R ∩ S,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s n k' := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter R S), Finset.sdiff_union_inter]
  rw [hsplit]
  congr 1
  refine Finset.prod_subset Finset.inter_subset_right fun k' hk'S hk'not ↦ ?_
  have hk'_ge : ghostSupportBound p n ≤ k' := by
    by_contra hlt
    exact hk'not (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), hk'S⟩)
  rw [ghostExp_eq_zero_of_ge_bound hp ha hs hk'_ge, pow_zero]

/-- Whenever `k_bullet ∈ S` (with `2 < p`), `g_{n, \hat S}(w_k) ≠ 0` in `ℚ_[p]`. -/
theorem eval_ghostHatFactor_ne_zero {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p) (n : ℕ)
    {S : Finset ℕ} {k_bullet : ℕ} (hkS : k_bullet ∈ S) :
    (((ghostHatFactor p a s n S).eval
        (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  intro hzero
  have hzero_zp :
      (ghostHatFactor p a s n S).eval (weightPoint p (ghostWeight p a s k_bullet : ℤ)) = 0 :=
    PadicInt.coe_inj.mp (by simpa using hzero)
  rw [ghostHatFactor_eq, Polynomial.eval_prod] at hzero_zp
  obtain ⟨k', hk'_mem, hk'_zero⟩ := Finset.prod_eq_zero_iff.mp hzero_zp
  rw [Finset.mem_sdiff] at hk'_mem
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    pow_eq_zero_iff', sub_eq_zero] at hk'_zero
  have hw_eq := weightPoint_injective hp2 hk'_zero.1.symm
  rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
  have hk_eq : k' = k_bullet := by
    have hmul : ((p - 1 : ℕ) : ℤ) * (k' : ℤ) = ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) := by
      push_cast at hw_eq ⊢; linarith
    have hcast : (k' : ℤ) = (k_bullet : ℤ) := mul_left_cancel₀ (by omega) hmul
    exact Int.ofNat.inj hcast
  exact hk'_mem.2 (hk_eq ▸ hkS)

/-- Shifted punctured ghost valuation `Δ'_{k_0, ℓ}`. -/
noncomputable def ghostDeltaPrime (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) (ℓ : ℤ) : ℝ :=
  let idx : ℕ := ((k_bullet : ℤ) + 1 - deltaShift p a s + ℓ).toNat
  let valPoly : ℤ_[p] :=
    (∏ k' ∈ (Finset.range (ghostSupportBound p idx)).erase k_bullet,
      (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
        ghostExp p a s idx k').eval (weightPoint p (ghostWeight p a s k_bullet : ℤ))
  (padicNormAddVal p ℚ_[p] (valPoly : ℚ_[p])).untop₀ -
    ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (ℓ : ℝ)

theorem ghostDeltaPrime_eq (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) (ℓ : ℤ) :
    ghostDeltaPrime p a s k_bullet ℓ =
      (padicNormAddVal p ℚ_[p]
        (((∏ k' ∈ (Finset.range
              (ghostSupportBound p ((k_bullet : ℤ) + 1 - deltaShift p a s + ℓ).toNat)).erase
              k_bullet,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s ((k_bullet : ℤ) + 1 - deltaShift p a s + ℓ).toNat k').eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ -
        ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (ℓ : ℝ) := by
  rfl

/-- `ℕ`-indexed input height sequence for `\underline{Δ}_{k_0}` on `[0, 2 L_max]`, where
`L_max = (d_{k_0}^new / 2).toNat` and `m = L_max + ℓ`. -/
noncomputable def ghostDeltaPrimeSeq (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) : ℕ → WithTop ℝ :=
  let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  fun m ↦
    if m ≤ 2 * L_max then
      ((ghostDeltaPrime p a s k_bullet ((m : ℤ) - (L_max : ℤ)) : ℝ) : WithTop ℝ)
    else ⊤

theorem ghostDeltaPrimeSeq_apply (p : ℕ) [Fact p.Prime] (a s k_bullet m : ℕ) :
    ghostDeltaPrimeSeq p a s k_bullet m =
      let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
      if m ≤ 2 * L_max then
        ((ghostDeltaPrime p a s k_bullet ((m : ℤ) - (L_max : ℤ)) : ℝ) : WithTop ℝ)
      else ⊤ := by
  rfl

/-- Lower convex hull sequence `\underline{Δ}_{k_0}` on `[0, 2 L_max]`. -/
noncomputable def ghostDeltaSeq (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) : ℕ → WithTop ℝ :=
  TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)

theorem ghostDeltaSeq_eq (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) :
    ghostDeltaSeq p a s k_bullet =
      TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) := by
  rfl

/-- Centered lower-convex-hull ordinate `Δ_{k_0, ℓ}` for `ℓ ∈ {-L_max, ..., L_max}`. -/
noncomputable def ghostDelta (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) (ℓ : ℤ) : ℝ :=
  let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  (ghostDeltaSeq p a s k_bullet ((L_max : ℤ) + ℓ).toNat).untop₀

theorem ghostDelta_eq (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) (ℓ : ℤ) :
    ghostDelta p a s k_bullet ℓ =
      let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
      (ghostDeltaSeq p a s k_bullet ((L_max : ℤ) + ℓ).toNat).untop₀ := by
  rfl

/-- Consecutive slope increment `Δ_{k, L} - Δ_{k, L - 1}` of `\underline{Δ}_k`. -/
noncomputable def ghostDeltaIncrement (p : ℕ) [Fact p.Prime] (a s k_bullet L : ℕ) : ℝ :=
  ghostDelta p a s k_bullet (L : ℤ) - ghostDelta p a s k_bullet ((L : ℤ) - 1)

theorem ghostDeltaIncrement_eq (p : ℕ) [Fact p.Prime] (a s k_bullet L : ℕ) :
    ghostDeltaIncrement p a s k_bullet L =
      ghostDelta p a s k_bullet (L : ℤ) - ghostDelta p a s k_bullet ((L : ℤ) - 1) := by
  rfl

theorem isAdmissible_ghostDeltaPrimeSeq (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) :
    TauCeti.IsAdmissible (ghostDeltaPrimeSeq p a s k_bullet) := by
  refine TauCeti.isAdmissible_of_forall_gt
    (p := 2 * (newClassicalRank p a s k_bullet / 2).toNat) fun m hm ↦ ?_
  rw [ghostDeltaPrimeSeq_apply]
  dsimp only
  rw [ite_eq_right (not_le.mpr hm)]

theorem ghostDeltaSeq_ne_top {p : ℕ} [Fact p.Prime] {a s k_bullet m : ℕ}
    (hm : m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat) :
    ghostDeltaSeq p a s k_bullet m ≠ ⊤ := by
  rw [ghostDeltaSeq_eq,
    TauCeti.lowerConvexEnvelope_ne_top_iff (isAdmissible_ghostDeltaPrimeSeq p a s k_bullet)]
  refine ⟨0, Nat.zero_le m, 2 * (newClassicalRank p a s k_bullet / 2).toNat, hm, ?_, ?_⟩
  · rw [ghostDeltaPrimeSeq_apply]; dsimp only; rw [ite_eq_left (Nat.zero_le _)]
    exact WithTop.coe_ne_top
  · rw [ghostDeltaPrimeSeq_apply]; dsimp only; rw [ite_eq_left le_rfl]
    exact WithTop.coe_ne_top

theorem ghostDelta_le_ghostDeltaPrime {p : ℕ} [Fact p.Prime] (a s k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : |ℓ| ≤ ((newClassicalRank p a s k_bullet / 2).toNat : ℤ)) :
    ghostDelta p a s k_bullet ℓ ≤ ghostDeltaPrime p a s k_bullet ℓ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have habs := abs_le.mp hℓ
  set m : ℕ := ((L_max : ℤ) + ℓ).toNat
  have hm_le : m ≤ 2 * L_max := by dsimp [m]; omega
  have hm_sub : (m : ℤ) - (L_max : ℤ) = ℓ := by dsimp [m]; omega
  have hle := TauCeti.lowerConvexEnvelope_le (isAdmissible_ghostDeltaPrimeSeq p a s k_bullet) m
  have hne := ghostDeltaSeq_ne_top (p := p) (a := a) (s := s) (k_bullet := k_bullet) hm_le
  have hseq : ghostDeltaPrimeSeq p a s k_bullet m =
      ((ghostDeltaPrime p a s k_bullet ℓ : ℝ) : WithTop ℝ) := by
    rw [ghostDeltaPrimeSeq_apply]
    dsimp only
    rw [ite_eq_left hm_le, hm_sub]
  rw [ghostDelta_eq]
  change (ghostDeltaSeq p a s k_bullet m).untop₀ ≤ _
  rw [ghostDeltaSeq_eq] at hne
  rw [hseq, ← WithTop.coe_untop₀_of_ne_top hne, WithTop.coe_le_coe] at hle
  exact hle

theorem ghostDelta_at_right_endpoint (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) :
    ghostDelta p a s k_bullet ((newClassicalRank p a s k_bullet / 2).toNat : ℤ) =
      ghostDeltaPrime p a s k_bullet ((newClassicalRank p a s k_bullet / 2).toNat : ℤ) := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hgt : ∀ m, 2 * L_max < m → ghostDeltaPrimeSeq p a s k_bullet m = ⊤ := by
    intro m hm
    rw [ghostDeltaPrimeSeq_apply]
    dsimp only
    rw [ite_eq_right (not_le.mpr hm)]
  have heq := TauCeti.lowerConvexEnvelope_eq_of_forall_gt hgt
  rw [ghostDelta_eq, ghostDeltaSeq_eq]
  dsimp only
  have hidx : ((L_max : ℤ) + (L_max : ℤ)).toNat = 2 * L_max := by omega
  change (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
    ((L_max : ℤ) + (L_max : ℤ)).toNat).untop₀ = _
  rw [hidx, heq, ghostDeltaPrimeSeq_apply]
  dsimp only
  have hsub : ((2 * L_max : ℕ) : ℤ) - (L_max : ℤ) = (L_max : ℤ) := by omega
  rw [ite_eq_left le_rfl, hsub, WithTop.untop₀_coe]

/-- Vertex predicate for `NP(G_{a, s}(w_⋆, -))` at `n ≥ 1`: finite adjacent heights and a strict
slope jump `unitSlope (n - 1) < unitSlope n`. -/
def IsGhostPolygonVertex (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (n : ℕ) : Prop :=
  1 ≤ n ∧
    ghostNewtonPolygon p a s w_star (n - 1) ≠ ⊤ ∧
    ghostNewtonPolygon p a s w_star (n + 1) ≠ ⊤ ∧
    TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) (n - 1) <
      TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) n

theorem isGhostPolygonVertex_iff (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (n : ℕ) :
    IsGhostPolygonVertex p a s w_star n ↔
      1 ≤ n ∧
        ghostNewtonPolygon p a s w_star (n - 1) ≠ ⊤ ∧
        ghostNewtonPolygon p a s w_star (n + 1) ≠ ⊤ ∧
        TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) (n - 1) <
          TauCeti.unitSlope (ghostNewtonPolygon p a s w_star) n :=
  Iff.rfl

/-- At any vertex `IsGhostPolygonVertex p a s w_star n`, the ghost Newton polygon touches the point
`(n, v_p(g_n(w_⋆)))`. -/
theorem ghostNewtonPolygon_eq_at_vertex {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} {n : ℕ}
    (hvtx : IsGhostPolygonVertex p a s w_star n) :
    ghostNewtonPolygon p a s w_star n =
      padicNormAddVal p K
        (Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
          (ghostCoeffPoly p a s n)) := by
  rcases hvtx with ⟨hn1, hprev, hnext, hlt⟩
  rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def] at hprev hnext hlt ⊢
  have hadm := TauCeti.isAdmissible_of_lowerConvexEnvelope_ne_top hprev
  rw [PowerSeries.lowerConvexEnvelope_eq_of_unitSlope_lt hadm hn1 hprev hnext hlt,
    coeff_evalGhostSeries]

/-- Vertex predicate for `(ℓ, Δ'_{k_0, ℓ})` on `\underline{Δ}_{k_0}`. -/
def IsGhostDeltaVertex (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) (ℓ : ℤ) : Prop :=
  let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  |ℓ| = (L_max : ℤ) ∨
    (|ℓ| < (L_max : ℤ) ∧
      TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) (((L_max : ℤ) + ℓ).toNat - 1) <
        TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) ((L_max : ℤ) + ℓ).toNat)

theorem isGhostDeltaVertex_iff (p : ℕ) [Fact p.Prime] (a s k_bullet : ℕ) (ℓ : ℤ) :
    IsGhostDeltaVertex p a s k_bullet ℓ ↔
      let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
      |ℓ| = (L_max : ℤ) ∨
        (|ℓ| < (L_max : ℤ) ∧
          TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) (((L_max : ℤ) + ℓ).toNat - 1) <
            TauCeti.unitSlope (ghostDeltaSeq p a s k_bullet) ((L_max : ℤ) + ℓ).toNat) :=
  Iff.rfl

/-- At any vertex `IsGhostDeltaVertex p a s k_bullet ℓ`, `Δ_{k_0, ℓ} = Δ'_{k_0, ℓ}`. -/
theorem ghostDelta_eq_ghostDeltaPrime_of_vertex {p : ℕ} [Fact p.Prime] {a s k_bullet : ℕ} {ℓ : ℤ}
    (hvtx : IsGhostDeltaVertex p a s k_bullet ℓ) :
    ghostDelta p a s k_bullet ℓ = ghostDeltaPrime p a s k_bullet ℓ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  rcases hvtx with hend | ⟨hlt, hslope⟩
  · rcases abs_eq (Nat.cast_nonneg L_max) |>.mp hend with rfl | rfl
    · exact ghostDelta_at_right_endpoint p a s k_bullet
    · have heq0 := TauCeti.lowerConvexEnvelope_eq_of_forall_lt
        (isAdmissible_ghostDeltaPrimeSeq p a s k_bullet) (p := 0) (fun m hm ↦ by omega)
      rw [ghostDelta_eq, ghostDeltaSeq_eq]
      have hidx : ((L_max : ℤ) + -(L_max : ℤ)).toNat = 0 := by simp
      change (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
        ((L_max : ℤ) + -(L_max : ℤ)).toNat).untop₀ = _
      rw [hidx, heq0, ghostDeltaPrimeSeq_apply]
      dsimp only
      have hsub0 : ((0 : ℕ) : ℤ) - (L_max : ℤ) = -(L_max : ℤ) := by simp
      rw [ite_eq_left (Nat.zero_le _), hsub0, WithTop.untop₀_coe]
  · have habs := abs_lt.mp hlt
    set m : ℕ := ((L_max : ℤ) + ℓ).toNat
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_next : m + 1 ≤ 2 * L_max := by dsimp [m]; omega
    have hm_sub : (m : ℤ) - (L_max : ℤ) = ℓ := by dsimp [m]; omega
    have hprev := ghostDeltaSeq_ne_top (p := p) (a := a) (s := s) (k_bullet := k_bullet)
      (m := m - 1) (by omega)
    have hnext := ghostDeltaSeq_ne_top (p := p) (a := a) (s := s) (k_bullet := k_bullet)
      (m := m + 1) hm_next
    have heq := PowerSeries.lowerConvexEnvelope_eq_of_unitSlope_lt
      (isAdmissible_ghostDeltaPrimeSeq p a s k_bullet) hm1 hprev hnext hslope
    rw [ghostDelta_eq, ghostDeltaSeq_eq]
    change (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) m).untop₀ = _
    rw [heq, ghostDeltaPrimeSeq_apply]
    dsimp only
    have hm_le : m ≤ 2 * L_max := by omega
    rw [ite_eq_left hm_le, hm_sub, WithTop.untop₀_coe]

/-- Largest integer `L ∈ {1, ..., ⌊d_k^new / 2⌋}` (or `0` if none exists) with
`v_p(w_⋆ - w_k) ≥ Δ_{k, L} - Δ_{k, L - 1}`. -/
noncomputable def nearSteinbergRadius (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k_bullet : ℕ) :
    ℕ :=
  let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  let w_k : K :=
    algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
  (@Finset.filter ℕ
    (fun L ↦ w_star = w_k ∨
      ghostDeltaIncrement p a s k_bullet L ≤ (padicNormAddVal p K (w_star - w_k)).untop₀)
    (fun _ ↦ Classical.propDecidable _)
    (Finset.Icc 1 L_max)).sup id

theorem nearSteinbergRadius_eq (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k_bullet : ℕ) :
    nearSteinbergRadius p a s w_star k_bullet =
      let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
      let w_k : K :=
        algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
      (@Finset.filter ℕ
        (fun L ↦ w_star = w_k ∨
          ghostDeltaIncrement p a s k_bullet L ≤ (padicNormAddVal p K (w_star - w_k)).untop₀)
        (fun _ ↦ Classical.propDecidable _)
        (Finset.Icc 1 L_max)).sup id := by
  rfl

/-- Open real near-Steinberg interval `nS_{w_⋆, k}^{(ε)} = (d_k^Iw / 2 - L, d_k^Iw / 2 + L)`
(empty when `nearSteinbergRadius = 0`). -/
noncomputable def nearSteinbergInterval (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k_bullet : ℕ) :
    Set ℝ :=
  let L := nearSteinbergRadius p a s w_star k_bullet
  if L = 0 then ∅
  else
    let c : ℝ := ((k_bullet : ℤ) + 1 - deltaShift p a s : ℤ)
    Set.Ioo (c - (L : ℝ)) (c + (L : ℝ))

theorem nearSteinbergInterval_eq (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k_bullet : ℕ) :
    nearSteinbergInterval p a s w_star k_bullet =
      let L := nearSteinbergRadius p a s w_star k_bullet
      if L = 0 then ∅
      else
        let c : ℝ := ((k_bullet : ℤ) + 1 - deltaShift p a s : ℤ)
        Set.Ioo (c - (L : ℝ)) (c + (L : ℝ)) := by
  rfl

theorem mem_nearSteinbergInterval_nat_iff {p : ℕ} [Fact p.Prime] (a s : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k_bullet n : ℕ) :
    ((n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet) ↔
      ∃ L : ℕ, 1 ≤ L ∧ 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet ∧
        |(n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| < (L : ℤ) ∧
        (w_star =
            algebraMap ℚ_[p] K
              ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) ∨
          ghostDeltaIncrement p a s k_bullet L ≤
            (padicNormAddVal p K
              (w_star -
                algebraMap ℚ_[p] K
                  ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
  classical
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  set w_k : K :=
    algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
  set S := (Finset.Icc 1 L_max).filter fun L ↦
    w_star = w_k ∨
      ghostDeltaIncrement p a s k_bullet L ≤ (padicNormAddVal p K (w_star - w_k)).untop₀
  set L₀ : ℕ := S.sup id
  have hrad : nearSteinbergRadius p a s w_star k_bullet = L₀ := by
    unfold nearSteinbergRadius
    dsimp only [L₀]
    congr 1
    ext L
    simp only [S, @Finset.mem_filter]
    rfl
  unfold nearSteinbergInterval
  rw [hrad]
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  constructor
  · intro hmem
    by_cases hL0 : L₀ = 0
    · simp [hL0] at hmem
    · simp only [hL0, ↓reduceIte, Set.mem_Ioo] at hmem
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hL0 (by simp [L₀, hemp])
      obtain ⟨L_max_S, hLm_mem, hLm_sup⟩ := S.exists_mem_eq_sup hS_ne id
      have hL0_eq : L₀ = L_max_S := hLm_sup
      rw [hL0_eq] at hmem
      rw [Finset.mem_filter, Finset.mem_Icc] at hLm_mem
      have h2L : 2 * (L_max_S : ℤ) ≤ newClassicalRank p a s k_bullet := by
        dsimp [L_max] at hLm_mem; omega
      have habs : |(n : ℤ) - c| < (L_max_S : ℤ) := by
        rw [abs_lt]
        have hz1 : c - (L_max_S : ℤ) < (n : ℤ) := by exact_mod_cast hmem.1
        have hz2 : (n : ℤ) < c + (L_max_S : ℤ) := by exact_mod_cast hmem.2
        omega
      exact ⟨L_max_S, hLm_mem.1.1, h2L, habs, hLm_mem.2⟩
  · rintro ⟨L, hL1, h2L, habs, hval⟩
    have hLm_ge : L ≤ L_max := by dsimp [L_max]; omega
    have hL_in_S : L ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL1, hLm_ge⟩, hval⟩
    have hL_le_L0 : L ≤ L₀ := Finset.le_sup (f := id) hL_in_S
    have hL0_ne : L₀ ≠ 0 := by omega
    simp only [hL0_ne, ↓reduceIte, Set.mem_Ioo]
    rw [abs_lt] at habs
    have hz1 : c - (L₀ : ℤ) < (n : ℤ) := by omega
    have hz2 : (n : ℤ) < c + (L₀ : ℤ) := by omega
    exact ⟨by exact_mod_cast hz1, by exact_mod_cast hz2⟩

/-! ### 2. Classical rank bounds, `p = 7` tables, companion polygon shifts, and coprimality -/

/-- Exact half-Iwahori rank difference `1/2 d_k^Iw - 1/2 d_{k'}^Iw = k_• - k'_•`. -/
theorem iwahoriClassicalRank_half_sub {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1)
    (k_bullet k'_bullet : ℕ) :
    ((iwahoriClassicalRank p a s (ghostWeight p a s k_bullet : ℤ) : ℝ) / 2) -
      ((iwahoriClassicalRank p a s (ghostWeight p a s k'_bullet : ℤ) : ℝ) / 2) =
      (k_bullet : ℝ) - (k'_bullet : ℝ) := by
  rw [iwahoriClassicalRank_at_ghostWeight hp hs k_bullet,
    iwahoriClassicalRank_at_ghostWeight hp hs k'_bullet]
  push_cast
  ring

private lemma unramifiedClassicalRank_mono {p a s : ℕ} {x y : ℕ} (hyx : y ≤ x) :
    unramifiedClassicalRank p a s y ≤ unramifiedClassicalRank p a s x := by
  rw [unramifiedClassicalRank_eq, unramifiedClassicalRank_eq]
  have h1 : ((y : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) ≤
      ((x : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.ediv_le_ediv (by omega) (by omega)
  have h2 : ((y : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) ≤
      ((x : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.ediv_le_ediv (by omega) (by omega)
  omega

/-- Sharp single-weight and two-weight bounds on `unramifiedClassicalRank` for `5 ≤ p`,
`1 ≤ a ≤ p - 4`, and `s < p - 1`:
`2 k_• / (p + 1) - 2 < d_k^ur ≤ 2 k_• / (p + 1) + 2` and
`2 |k_• - k'_•| / (p + 1) - 2 ≤ |d_k^ur - d_{k'}^ur| ≤ 2 |k_• - k'_•| / (p + 1) + 2`. -/
theorem unramifiedClassicalRank_bounds_and_diff {p a s : ℕ} (hp : 5 ≤ p) (_ha1 : 1 ≤ a)
    (_ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet k'_bullet : ℕ) :
    2 * (k_bullet : ℝ) / ((p : ℝ) + 1) - 2 < (unramifiedClassicalRank p a s k_bullet : ℝ) ∧
      (unramifiedClassicalRank p a s k_bullet : ℝ) ≤
        2 * (k_bullet : ℝ) / ((p : ℝ) + 1) + 2 ∧
      2 * |(k_bullet : ℝ) - (k'_bullet : ℝ)| / ((p : ℝ) + 1) - 2 ≤
        |(unramifiedClassicalRank p a s k_bullet : ℝ) -
          (unramifiedClassicalRank p a s k'_bullet : ℝ)| ∧
      |(unramifiedClassicalRank p a s k_bullet : ℝ) -
          (unramifiedClassicalRank p a s k'_bullet : ℝ)| ≤
        2 * |(k_bullet : ℝ) - (k'_bullet : ℝ)| / ((p : ℝ) + 1) + 2 := by
  have hp2 : 2 < p := by omega
  have hu_lt : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt hp2 _
  have hd0 : 0 ≤ deltaShift p a s := by
    rw [deltaShift_eq]; exact Int.ediv_nonneg (by positivity) (by omega)
  have hd1 : deltaShift p a s ≤ 1 := by
    rw [deltaShift_eq]
    have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  have ht1_nn : 0 ≤ urShift1 p a s := by rw [urShift1_eq]; split_ifs <;> omega
  have ht2_nn : 0 ≤ urShift2 p a s := by rw [urShift2_eq]; split_ifs <;> omega
  have ht_sum : urShift1 p a s + urShift2 p a s ≤ 2 * (p : ℤ) := by
    rw [urShift1_eq, urShift2_eq]; split_ifs <;> omega
  set q : ℤ := (p : ℤ) + 1
  have hq_pos : 0 < q := by dsimp [q]; omega
  have hq_real : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hed_bounds : ∀ m : ℤ, m - (p : ℤ) ≤ q * (m / q) ∧ q * (m / q) ≤ m := fun m ↦ by
    have hmod := Int.emod_def m q
    have hr0 : 0 ≤ m % q := Int.emod_nonneg m (by omega)
    have hr1 : m % q < q := Int.emod_lt_of_pos m hq_pos
    exact ⟨by dsimp [q] at hr1 ⊢; linarith, by linarith⟩
  obtain ⟨hl1, hu1⟩ := hed_bounds ((k_bullet : ℤ) - urShift1 p a s)
  obtain ⟨hl2, hu2⟩ := hed_bounds ((k_bullet : ℤ) - urShift2 p a s)
  have hdur_eq : q * unramifiedClassicalRank p a s k_bullet =
      q * (((k_bullet : ℤ) - urShift1 p a s) / q) +
        q * (((k_bullet : ℤ) - urShift2 p a s) / q) + 2 * q := by
    rw [unramifiedClassicalRank_eq]; dsimp [q]; ring
  have hlow_int : 2 * (k_bullet : ℤ) - 2 * q < q * unramifiedClassicalRank p a s k_bullet := by
    dsimp [q] at hdur_eq hl1 hl2 ⊢; linarith
  have hhigh_int : q * unramifiedClassicalRank p a s k_bullet ≤ 2 * (k_bullet : ℤ) + 2 * q := by
    dsimp [q] at hdur_eq hu1 hu2 ⊢; linarith
  have hord : ∀ {x y : ℕ}, y ≤ x →
      2 * ((x : ℝ) - (y : ℝ)) / ((p : ℝ) + 1) - 2 ≤
        (unramifiedClassicalRank p a s x : ℝ) - (unramifiedClassicalRank p a s y : ℝ) ∧
      (unramifiedClassicalRank p a s x : ℝ) - (unramifiedClassicalRank p a s y : ℝ) ≤
        2 * ((x : ℝ) - (y : ℝ)) / ((p : ℝ) + 1) + 2 := by
    intro x y _
    obtain ⟨xl1, xu1⟩ := hed_bounds ((x : ℤ) - urShift1 p a s)
    obtain ⟨xl2, xu2⟩ := hed_bounds ((x : ℤ) - urShift2 p a s)
    obtain ⟨yl1, yu1⟩ := hed_bounds ((y : ℤ) - urShift1 p a s)
    obtain ⟨yl2, yu2⟩ := hed_bounds ((y : ℤ) - urShift2 p a s)
    have hx_eq : q * unramifiedClassicalRank p a s x =
        q * (((x : ℤ) - urShift1 p a s) / q) +
          q * (((x : ℤ) - urShift2 p a s) / q) + 2 * q := by
      rw [unramifiedClassicalRank_eq]; dsimp [q]; ring
    have hy_eq : q * unramifiedClassicalRank p a s y =
        q * (((y : ℤ) - urShift1 p a s) / q) +
          q * (((y : ℤ) - urShift2 p a s) / q) + 2 * q := by
      rw [unramifiedClassicalRank_eq]; dsimp [q]; ring
    have hi1 : 2 * ((x : ℤ) - (y : ℤ)) - 2 * q ≤
        q * (unramifiedClassicalRank p a s x - unramifiedClassicalRank p a s y) := by
      dsimp [q] at xl1 xl2 yu1 yu2 hx_eq hy_eq ⊢; linarith
    have hi2 : q * (unramifiedClassicalRank p a s x - unramifiedClassicalRank p a s y) ≤
        2 * ((x : ℤ) - (y : ℤ)) + 2 * q := by
      dsimp [q] at xu1 xu2 yl1 yl2 hx_eq hy_eq ⊢; linarith
    have hc1 : ((2 * ((x : ℤ) - (y : ℤ)) - 2 * q : ℤ) : ℝ) ≤
        ((q * (unramifiedClassicalRank p a s x - unramifiedClassicalRank p a s y) : ℤ) : ℝ) := by
      exact_mod_cast hi1
    have hc2 :
        ((q * (unramifiedClassicalRank p a s x - unramifiedClassicalRank p a s y) : ℤ) : ℝ) ≤
          ((2 * ((x : ℤ) - (y : ℤ)) + 2 * q : ℤ) : ℝ) := by
      exact_mod_cast hi2
    dsimp [q] at hc1 hc2; push_cast at hc1 hc2
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hq_real]; linarith
    · rw [div_add' _ _ _ hq_real.ne', le_div_iff₀ hq_real]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_real]
    have hcast : ((2 * (k_bullet : ℤ) - 2 * q : ℤ) : ℝ) <
        ((q * unramifiedClassicalRank p a s k_bullet : ℤ) : ℝ) := by exact_mod_cast hlow_int
    dsimp [q] at hcast; push_cast at hcast; linarith
  · rw [div_add' _ _ _ hq_real.ne', le_div_iff₀ hq_real]
    have hcast : ((q * unramifiedClassicalRank p a s k_bullet : ℤ) : ℝ) ≤
        ((2 * (k_bullet : ℤ) + 2 * q : ℤ) : ℝ) := by exact_mod_cast hhigh_int
    dsimp [q] at hcast; push_cast at hcast; linarith
  · rcases le_total k'_bullet k_bullet with hle | hle
    · have hmono := unramifiedClassicalRank_mono (p := p) (a := a) (s := s) hle
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmono))]
      exact hord hle
    · have hmono := unramifiedClassicalRank_mono (p := p) (a := a) (s := s) hle
      rw [abs_sub_comm (k_bullet : ℝ),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)),
        abs_sub_comm (unramifiedClassicalRank p a s k_bullet : ℝ),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmono))]
      exact hord hle

/-- Newform classical rank lower bounds `1/2 d_k^new ≥ ((p - 1) / (p + 1)) k_• - 1` and
`|1/2 d_k^new - 1/2 d_{k'}^new| ≥ ((p - 1) / (p + 1)) |k_• - k'_•| - 2`. -/
theorem newClassicalRank_half_bounds_and_diff {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet k'_bullet : ℕ) :
    (((p : ℝ) - 1) / ((p : ℝ) + 1)) * (k_bullet : ℝ) - 1 ≤
      (newClassicalRank p a s k_bullet : ℝ) / 2 ∧
    (((p : ℝ) - 1) / ((p : ℝ) + 1)) * |(k_bullet : ℝ) - (k'_bullet : ℝ)| - 2 ≤
      |(newClassicalRank p a s k_bullet : ℝ) / 2 -
        (newClassicalRank p a s k'_bullet : ℝ) / 2| := by
  have hp2 : 2 < p := by omega
  have hq_real : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hu_lt : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt hp2 _
  have hd0 : 0 ≤ deltaShift p a s := by
    rw [deltaShift_eq]; exact Int.ediv_nonneg (by positivity) (by omega)
  have hd1 : deltaShift p a s ≤ 1 := by
    rw [deltaShift_eq]
    have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  refine ⟨?_, ?_⟩
  · have hhalf_new : (newClassicalRank p a s k_bullet : ℝ) / 2 =
        (k_bullet : ℝ) + 1 - (deltaShift p a s : ℝ) -
          (unramifiedClassicalRank p a s k_bullet : ℝ) := by
      rw [newClassicalRank_eq]; push_cast; ring
    rw [hhalf_new]
    rcases (by omega : deltaShift p a s = 0 ∨ deltaShift p a s = 1) with hd_zero | hd_one
    · rw [hd_zero, Int.cast_zero]
      have hup := (unramifiedClassicalRank_bounds_and_diff hp ha1 ha2 hs k_bullet 0).2.1
      rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hq_real]
      have hup' : ((p : ℝ) + 1) * (unramifiedClassicalRank p a s k_bullet : ℝ) ≤
          2 * (k_bullet : ℝ) + 2 * ((p : ℝ) + 1) := by
        rw [div_add' _ _ _ hq_real.ne', le_div_iff₀ hq_real] at hup; linarith
      nlinarith
    · have hsu_ge : (p : ℤ) - 1 ≤ (s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) := by
        by_contra hlt
        push Not at hlt
        have h0 : deltaShift p a s = 0 := by
          rw [deltaShift_eq]
          exact Int.ediv_eq_zero_of_lt (by positivity) hlt
        omega
      have ht_sum_ge : (p : ℤ) + 1 ≤ urShift1 p a s + urShift2 p a s := by
        rw [urShift1_eq, urShift2_eq]
        split_ifs with has
        · have hu_eq : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) = (a : ℤ) + (s : ℤ) := by
            rw [coe_modSubOne_eq_emod hp2, Int.emod_eq_of_lt (by positivity) (by omega)]
          rw [hu_eq] at hsu_ge
          omega
        · omega
      set q : ℤ := (p : ℤ) + 1
      have _hq_pos : 0 < q := by dsimp [q]; omega
      have hu1 :
          q * (((k_bullet : ℤ) - urShift1 p a s) / q) ≤ (k_bullet : ℤ) - urShift1 p a s := by
        have := Int.emod_def ((k_bullet : ℤ) - urShift1 p a s) q
        have := Int.emod_nonneg ((k_bullet : ℤ) - urShift1 p a s) (by omega : q ≠ 0)
        linarith
      have hu2 :
          q * (((k_bullet : ℤ) - urShift2 p a s) / q) ≤ (k_bullet : ℤ) - urShift2 p a s := by
        have := Int.emod_def ((k_bullet : ℤ) - urShift2 p a s) q
        have := Int.emod_nonneg ((k_bullet : ℤ) - urShift2 p a s) (by omega : q ≠ 0)
        linarith
      have hdur_le_int : q * unramifiedClassicalRank p a s k_bullet ≤ 2 * (k_bullet : ℤ) + q := by
        rw [unramifiedClassicalRank_eq]
        dsimp [q] at hu1 hu2 ht_sum_ge ⊢
        linarith
      have hcast : ((q * unramifiedClassicalRank p a s k_bullet : ℤ) : ℝ) ≤
          ((2 * (k_bullet : ℤ) + q : ℤ) : ℝ) := by exact_mod_cast hdur_le_int
      dsimp [q] at hcast; push_cast at hcast
      rw [hd_one, Int.cast_one, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hq_real]
      nlinarith
  · have hdiff_eq : ∀ x y : ℕ,
        (newClassicalRank p a s x : ℝ) / 2 - (newClassicalRank p a s y : ℝ) / 2 =
          ((x : ℝ) - (y : ℝ)) -
            ((unramifiedClassicalRank p a s x : ℝ) -
              (unramifiedClassicalRank p a s y : ℝ)) := by
      intro x y; rw [newClassicalRank_eq, newClassicalRank_eq]; push_cast; ring
    rcases le_total k'_bullet k_bullet with hle | hle
    · have habs_k : |(k_bullet : ℝ) - (k'_bullet : ℝ)| = (k_bullet : ℝ) - (k'_bullet : ℝ) :=
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))
      have hd_up :=
        (unramifiedClassicalRank_bounds_and_diff hp ha1 ha2 hs k_bullet k'_bullet).2.2.2
      rw [habs_k] at hd_up ⊢
      have hd_le : (unramifiedClassicalRank p a s k_bullet : ℝ) -
          (unramifiedClassicalRank p a s k'_bullet : ℝ) ≤
          2 * ((k_bullet : ℝ) - (k'_bullet : ℝ)) / ((p : ℝ) + 1) + 2 :=
        (le_abs_self _).trans hd_up
      refine le_trans ?_ (le_abs_self _)
      rw [hdiff_eq]
      have halg :
          (((p : ℝ) - 1) / ((p : ℝ) + 1)) * ((k_bullet : ℝ) - (k'_bullet : ℝ)) - 2 =
            ((k_bullet : ℝ) - (k'_bullet : ℝ)) -
              (2 * ((k_bullet : ℝ) - (k'_bullet : ℝ)) / ((p : ℝ) + 1) + 2) := by
        field_simp; ring
      linarith
    · have habs_k : |(k_bullet : ℝ) - (k'_bullet : ℝ)| = (k'_bullet : ℝ) - (k_bullet : ℝ) := by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))
      have hd_up :=
        (unramifiedClassicalRank_bounds_and_diff hp ha1 ha2 hs k'_bullet k_bullet).2.2.2
      have habs_k' : |(k'_bullet : ℝ) - (k_bullet : ℝ)| = (k'_bullet : ℝ) - (k_bullet : ℝ) :=
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))
      rw [habs_k'] at hd_up
      rw [habs_k, abs_sub_comm ((newClassicalRank p a s k_bullet : ℝ) / 2)]
      have hd_le : (unramifiedClassicalRank p a s k'_bullet : ℝ) -
          (unramifiedClassicalRank p a s k_bullet : ℝ) ≤
          2 * ((k'_bullet : ℝ) - (k_bullet : ℝ)) / ((p : ℝ) + 1) + 2 :=
        (le_abs_self _).trans hd_up
      refine le_trans ?_ (le_abs_self _)
      rw [hdiff_eq]
      have halg :
          (((p : ℝ) - 1) / ((p : ℝ) + 1)) * ((k'_bullet : ℝ) - (k_bullet : ℝ)) - 2 =
            ((k'_bullet : ℝ) - (k_bullet : ℝ)) -
              (2 * ((k'_bullet : ℝ) - (k_bullet : ℝ)) / ((p : ℝ) + 1) + 2) := by
        field_simp; ring
      linarith

/-- Concrete counterexample showing `2 k_• / (p + 1) ≤ d_k^ur` fails without `- 2`: at
`(p, a, s, k_•) = (7, 2, 3, 3)` (`k = 22` in the `ω^3 × ω^5` row), `d_{22}^ur = 0 < 3 / 4`. -/
theorem unramifiedClassicalRank_counterexample_lower_bound :
    unramifiedClassicalRank 7 2 3 3 = 0 ∧
      ¬ (2 * (3 : ℝ) / ((7 : ℝ) + 1) ≤ (unramifiedClassicalRank 7 2 3 3 : ℝ)) := by
  have h0 : unramifiedClassicalRank 7 2 3 3 = 0 := by
    simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq, modSubOne_eq]
    decide
  refine ⟨h0, ?_⟩
  rw [h0]
  norm_num

/-- Verification of the `(p, a) = (7, 2)` rank tables and initial ghost polynomials `g_1, g_2, g_3`
on the `s = 0` (`1 × ω^2`) disk. -/
theorem ghostExample_seven_two_table_and_polys {p : ℕ} [Fact p.Prime] (hp : p = 7) :
    (ghostWeight p 2 0 0 = 4 ∧ unramifiedClassicalRank p 2 0 0 = 1 ∧
      newClassicalRank p 2 0 0 = 0) ∧
    (ghostWeight p 2 0 1 = 10 ∧ unramifiedClassicalRank p 2 0 1 = 1 ∧
      newClassicalRank p 2 0 1 = 2) ∧
    (ghostWeight p 2 0 4 = 28 ∧ unramifiedClassicalRank p 2 0 4 = 2 ∧
      newClassicalRank p 2 0 4 = 6) ∧
    ghostCoeffPoly p 2 0 1 = 1 ∧
    ghostCoeffPoly p 2 0 2 =
      (Polynomial.X - Polynomial.C (weightPoint p 10)) *
        (Polynomial.X - Polynomial.C (weightPoint p 16)) *
        (Polynomial.X - Polynomial.C (weightPoint p 22)) ∧
    (ghostCoeffPoly p 2 0 3).natDegree = 8 := by
  subst hp
  refine ⟨?_, ?_, ?_, ghostCoeffPoly_seven_two_zero_one rfl, ?_, ?_⟩
  · simp only [ghostWeight_eq, ghostBaseWeight_eq, unramifiedClassicalRank_eq,
      newClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq, modSubOne_eq]
    decide
  · simp only [ghostWeight_eq, ghostBaseWeight_eq, unramifiedClassicalRank_eq,
      newClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq, modSubOne_eq]
    decide
  · simp only [ghostWeight_eq, ghostBaseWeight_eq, unramifiedClassicalRank_eq,
      newClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq, modSubOne_eq]
    decide
  · rw [ghostCoeffPoly_eq, ghostSupportBound_eq]
    have hexp : ∀ kb : ℕ, kb < 32 →
        ghostExp 7 2 0 2 kb = if kb = 1 ∨ kb = 2 ∨ kb = 3 then 1 else 0 := by
      intro kb hkb
      simp only [ghostExp_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq,
        deltaShift_eq, modSubOne_eq]
      revert kb; decide
    let S3 : Finset ℕ := {1, 2, 3}
    have hprod :
        ∏ k_bullet ∈ Finset.range 32,
          ((Polynomial.X -
              Polynomial.C (weightPoint 7 (ghostWeight 7 2 0 k_bullet : ℤ)) : Polynomial ℤ_[7]) ^
            ghostExp 7 2 0 2 k_bullet) =
        ∏ k_bullet ∈ S3,
          ((Polynomial.X -
              Polynomial.C (weightPoint 7 (ghostWeight 7 2 0 k_bullet : ℤ)) : Polynomial ℤ_[7]) ^
            ghostExp 7 2 0 2 k_bullet) := by
      symm
      have hsub_fin : S3 ⊆ Finset.range 32 := by decide
      refine Finset.prod_subset hsub_fin ?_
      intro kb hkb hnot
      rw [hexp kb (Finset.mem_range.mp hkb)]
      have hfalse : ¬ (kb = 1 ∨ kb = 2 ∨ kb = 3) := by
        simpa [S3, Finset.mem_insert, Finset.mem_singleton] using hnot
      simp [hfalse]
    change ∏ k_bullet ∈ Finset.range 32,
        (Polynomial.X - Polynomial.C (weightPoint 7 (ghostWeight 7 2 0 k_bullet : ℤ))) ^
          ghostExp 7 2 0 2 k_bullet = _
    rw [hprod]
    dsimp [S3]
    have he1 : ghostExp 7 2 0 2 1 = 1 := by simpa using hexp 1 (by decide)
    have he2 : ghostExp 7 2 0 2 2 = 1 := by simpa using hexp 2 (by decide)
    have he3 : ghostExp 7 2 0 2 3 = 1 := by simpa using hexp 3 (by decide)
    have hw1 : (ghostWeight 7 2 0 1 : ℤ) = 10 := by
      rw [ghostWeight_eq, ghostBaseWeight_eq, modSubOne_eq]; decide
    have hw2 : (ghostWeight 7 2 0 2 : ℤ) = 16 := by
      rw [ghostWeight_eq, ghostBaseWeight_eq, modSubOne_eq]; decide
    have hw3 : (ghostWeight 7 2 0 3 : ℤ) = 22 := by
      rw [ghostWeight_eq, ghostBaseWeight_eq, modSubOne_eq]; decide
    simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.prod_singleton, he1, he2, he3, pow_one, hw1, hw2, hw3]
    ring
  · rw [natDegree_ghostCoeffPoly, ghostSupportBound_eq]
    simp only [ghostExp_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
      modSubOne_eq]
    decide

/-- **Companion Newton polygon agreement** (`s ∉ {0, p - 2 - a}`, under standard Lean axioms):
for `5 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and `s ∉ {0, p - 2 - a}`, `ghostNewtonPolygon` agrees
identically with its companion `(p - 3 - a, {a + s + 1})` at every point `w_star : K`. -/
theorem ghostNewtonPolygon_companion_eq_of_ne {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (hs0 : s ≠ 0) (hsa : s ≠ p - 2 - a)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) :
    ghostNewtonPolygon p a s w_star =
      ghostNewtonPolygon p (companionWeightParam p a) (companionCharShift p a s) w_star := by
  have hser : evalGhostSeries p a s ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star =
      evalGhostSeries p (companionWeightParam p a) (companionCharShift p a s)
        ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star := by
    ext n
    have hcoeff := congrArg (PowerSeries.coeff n)
      (ghostSeries_eq_companion_of_ne (p := p) hp ha1 ha2 hs hs0 hsa)
    simp only [coeff_ghostSeries] at hcoeff
    simp [coeff_evalGhostSeries, hcoeff]
  rw [ghostNewtonPolygon_eq, ghostNewtonPolygon_eq, hser]

private lemma lowerConvexEnvelope_cons_zero {a : ℕ → WithTop ℝ} (ha : TauCeti.IsAdmissible a)
    (ha0 : a 0 = 0) (hann : ∀ m, (0 : WithTop ℝ) ≤ a m) :
    TauCeti.lowerConvexEnvelope (Nat.casesOn · 0 a) =
      (Nat.casesOn · 0 (TauCeti.lowerConvexEnvelope a)) := by
  set h := TauCeti.lowerConvexEnvelope a
  set b : ℕ → WithTop ℝ := fun n ↦ Nat.casesOn n 0 a
  set H : ℕ → WithTop ℝ := fun n ↦ Nat.casesOn n 0 h
  have hh_conv : TauCeti.IsConvexSeq h := TauCeti.isConvexSeq_lowerConvexEnvelope a
  have hh_nn : ∀ m, (0 : WithTop ℝ) ≤ h m := by
    have h0_conv : TauCeti.IsConvexSeq (fun m : ℕ ↦ ((0 + 0 * (m : ℝ) : ℝ) : WithTop ℝ)) :=
      TauCeti.isConvexSeq_affine 0 0
    have hle := TauCeti.le_lowerConvexEnvelope h0_conv (fun m ↦ by simpa using hann m)
    intro m; simpa using hle m
  have hh0 : h 0 = 0 := le_antisymm (ha0 ▸ TauCeti.lowerConvexEnvelope_le ha 0) (hh_nn 0)
  have hH_conv : TauCeti.IsConvexSeq H := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    refine ⟨⟨fun i _hi k hk j hj ↦ ?_⟩, fun m hm hm2 ↦ ?_⟩
    · rcases hj with ⟨hij, hjk⟩
      rcases j with _ | j'
      · simp [H]
      · rcases k with _ | k'
        · omega
        · have hk'_ne : h k' ≠ ⊤ := hk
          have h0_ne : h 0 ≠ ⊤ := by rw [hh0]; exact WithTop.coe_ne_top
          exact hh_conv.ne_top_of_le_of_le h0_ne hk'_ne (Nat.zero_le _) (by omega)
    · rcases m with _ | m'
      · change 2 * (h 0).untop₀ ≤ (0 : WithTop ℝ).untop₀ + (h 1).untop₀
        rw [hh0, WithTop.untop₀_zero]
        have h1_ne : h 1 ≠ ⊤ := hm2
        have h1_nn := hh_nn 1
        rw [← WithTop.coe_untop₀_of_ne_top h1_ne, ← WithTop.coe_zero, WithTop.coe_le_coe] at h1_nn
        linarith
      · exact (TauCeti.isConvexSeq_iff_two_mul_le.mp hh_conv).2 m' hm hm2
  have hH_le : H ≤ b := by
    intro n
    rcases n with _ | n'
    · exact le_rfl
    · exact TauCeti.lowerConvexEnvelope_le ha n'
  have hH_env : TauCeti.IsLowerConvexEnvelope b H := by
    refine ⟨hH_conv, hH_le, fun g hg hgb n ↦ ?_⟩
    rcases n with _ | n'
    · exact hgb 0
    · have hg_shift_conv : TauCeti.IsConvexSeq (fun m ↦ g (m + 1)) := by
        rw [TauCeti.isConvexSeq_iff_two_mul_le]
        obtain ⟨hord, h2⟩ := TauCeti.isConvexSeq_iff_two_mul_le.mp hg
        exact ⟨⟨fun i hi k hk j hj ↦ by
            rcases hj with ⟨hij, hjk⟩
            exact hord.out hi hk ⟨by omega, by omega⟩⟩,
          fun m hm hm2 ↦ h2 (m + 1) hm hm2⟩
      exact TauCeti.le_lowerConvexEnvelope hg_shift_conv (fun m ↦ hgb (m + 1)) n'
  exact hH_env.eq_lowerConvexEnvelope.symm

/-- **Companion Newton polygon slope shift at `s = 0`**:
for `5 ≤ p`, `1 ≤ a ≤ p - 4`, and `w_star : K` with `‖w_star‖ ≤ 1`, `NP(G_{a, 0}(w_⋆, -))` has
`0`-th unit slope `0` and `(m + 1)`-th unit slope equal to the `m`-th unit slope of
`NP(G_{p - 3 - a, a + 1}(w_⋆, -))`. -/
theorem ghostNewtonPolygon_zero_unitSlope_companion {p : ℕ} [Fact p.Prime] {a : ℕ} (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ ≤ 1) :
    TauCeti.unitSlope (ghostNewtonPolygon p a 0 w_star) 0 = 0 ∧
      ∀ m : ℕ,
        TauCeti.unitSlope (ghostNewtonPolygon p a 0 w_star) (m + 1) =
          TauCeti.unitSlope
            (ghostNewtonPolygon p (companionWeightParam p a) (companionCharShift p a 0) w_star)
            m := by
  set a' := companionWeightParam p a
  set s' := companionCharShift p a 0
  let ι : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  have hnorm_le_one :
      ∀ (aa ss n : ℕ), ‖Polynomial.eval₂ ι w_star (ghostCoeffPoly p aa ss n)‖ ≤ 1 := by
    intro aa ss n
    rw [ghostCoeffPoly_eq]
    let φ := Polynomial.eval₂RingHom ι w_star
    change ‖φ _‖ ≤ 1
    rw [map_prod, norm_prod]
    have hfac : ∀ kb : ℕ,
        ‖(w_star - ι (weightPoint p (ghostWeight p aa ss kb : ℤ))) ^
            ghostExp p aa ss n kb‖ ≤ 1 := by
      intro kb
      rw [norm_pow]
      refine pow_le_one₀ (norm_nonneg _) ?_
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw ?_)
      rw [norm_neg]
      dsimp [ι]
      rw [norm_algebraMap', PadicInt.norm_coe]
      exact PadicInt.norm_le_one _
    have hprod_one : ∀ S : Finset ℕ,
        (∏ kb ∈ S, ‖φ ((Polynomial.X -
            Polynomial.C (weightPoint p (ghostWeight p aa ss kb : ℤ))) ^
              ghostExp p aa ss n kb)‖) ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hkS ihS =>
        rw [Finset.prod_insert hkS]
        have hk1 : ‖φ ((Polynomial.X -
            Polynomial.C (weightPoint p (ghostWeight p aa ss k : ℤ))) ^
              ghostExp p aa ss n k)‖ ≤ 1 := by
          dsimp [φ]
          simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C]
          exact hfac k
        exact (mul_le_mul hk1 ihS (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans
          (by norm_num)
    exact hprod_one _
  have hval_nn : ∀ (aa ss n : ℕ),
      (0 : WithTop ℝ) ≤ padicNormAddVal p K
        (Polynomial.eval₂ ι w_star (ghostCoeffPoly p aa ss n)) := by
    intro aa ss n
    set c := Polynomial.eval₂ ι w_star (ghostCoeffPoly p aa ss n)
    by_cases hc : c = 0
    · simp [hc]
    · rw [padicNormAddVal_apply_of_ne_zero hc, ← WithTop.coe_zero, WithTop.coe_le_coe]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg c) (hnorm_le_one aa ss n)))
        hlogp.le
  set seq' : ℕ → WithTop ℝ := fun n ↦
    padicNormAddVal p K (Polynomial.eval₂ ι w_star (ghostCoeffPoly p a' s' n))
  set seq0 : ℕ → WithTop ℝ := fun n ↦
    padicNormAddVal p K (Polynomial.eval₂ ι w_star (ghostCoeffPoly p a 0 n))
  have hadm' : TauCeti.IsAdmissible seq' :=
    TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun n ↦ by simpa [seq'] using hval_nn a' s' n⟩
  have hseq'_zero : seq' 0 = 0 := by simp [seq']
  have hseq0_eq : seq0 = fun n ↦ Nat.casesOn n 0 seq' := by
    funext n
    rcases n with _ | m
    · simp [seq0]
    · have hid := congrArg (PowerSeries.coeff (m + 1))
        (ghostSeries_zero_eq_one_add_X_mul_companion (p := p) hp ha1 ha2)
      simp only [coeff_ghostSeries, map_add, PowerSeries.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_succ_X_mul] at hid
      dsimp [seq0, seq', a', s']
      rw [hid]
  have hNP_eq : ghostNewtonPolygon p a 0 w_star =
      fun n ↦ Nat.casesOn n 0 (ghostNewtonPolygon p a' s' w_star) := by
    rw [ghostNewtonPolygon_eq, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
      PowerSeries.newtonPolygon_def]
    simp_rw [coeff_evalGhostSeries]
    change TauCeti.lowerConvexEnvelope seq0 =
      fun n ↦ Nat.casesOn n 0 (TauCeti.lowerConvexEnvelope seq')
    rw [hseq0_eq]
    exact lowerConvexEnvelope_cons_zero hadm' hseq'_zero (hval_nn a' s')
  have hNP'_zero : ghostNewtonPolygon p a' s' w_star 0 = 0 := by
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
    simp_rw [coeff_evalGhostSeries]
    change TauCeti.lowerConvexEnvelope seq' 0 = 0
    rw [TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm' (fun i hi ↦ by omega)]
    exact hseq'_zero
  rw [hNP_eq]
  refine ⟨?_, fun m ↦ ?_⟩
  · simp [TauCeti.unitSlope_def, hNP'_zero]
  · rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]

/-- Overlap discrepancy at `(p, a, s, n) = (7, 3, 0, 2)` (`2 a = p - 1`):
`deg 𝐞_3 - deg 𝐞_2 = 3 = a = p - 1 - a`, yet `deg g_2 - (λ_1 + λ_2) = 4 - 3 = 1 ≠ 0`. -/
theorem ghostCoeffPoly_seven_three_zero_two_deg_erratum {p : ℕ} [Fact p.Prime] (hp : p = 7) :
    ghostPowerBasisDeg p 3 0 2 - ghostPowerBasisDeg p 3 0 1 = 3 ∧
      (ghostCoeffPoly p 3 0 2).natDegree = 4 ∧
      ∑ i ∈ Finset.range 2, ghostHodgeSlope p 3 0 i = 3 ∧
      (ghostCoeffPoly p 3 0 2).natDegree ≠ ∑ i ∈ Finset.range 2, ghostHodgeSlope p 3 0 i := by
  subst hp
  have hpb : ghostPowerBasisDeg 7 3 0 2 - ghostPowerBasisDeg 7 3 0 1 = 3 := by
    simp only [ghostPowerBasisDeg_eq, modSubOne_eq]; decide
  have hdeg : (ghostCoeffPoly 7 3 0 2).natDegree = 4 := by
    rw [natDegree_ghostCoeffPoly, ghostSupportBound_eq]
    simp only [ghostExp_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
      modSubOne_eq]
    decide
  have hsum : ∑ i ∈ Finset.range 2, ghostHodgeSlope 7 3 0 i = 3 := by
    simp only [ghostHodgeSlope_eq, ghostPowerBasisDeg_eq, modSubOne_eq]
    decide
  exact ⟨hpb, hdeg, hsum, by omega⟩

/-- **Bezout coprimality of distant ghost coefficient polynomials** (proved under standard Lean
axioms): for `2 < p`, `a < p - 1`, `s < p - 1`, and any `n₀ : ℕ`, setting
`N = (ghostSupportBound p n₀ + 2) * (p + 1)` gives `n₀ ≤ N` and
`IsCoprime ((ghostCoeffPoly p a s n₀).map (algebraMap ℤ_[p] ℚ_[p]))
  ((ghostCoeffPoly p a s N).map (algebraMap ℤ_[p] ℚ_[p]))` in `ℚ_[p][X]`. -/
theorem exists_isCoprime_ghostCoeffPoly {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (n₀ : ℕ) :
    ∃ N : ℕ, n₀ ≤ N ∧
      IsCoprime ((ghostCoeffPoly p a s n₀).map (algebraMap ℤ_[p] ℚ_[p]))
        ((ghostCoeffPoly p a s N).map (algebraMap ℤ_[p] ℚ_[p])) := by
  have hp2 : p ≠ 2 := by omega
  set B₀ := ghostSupportBound p n₀
  set N := (B₀ + 2) * (p + 1)
  have hn₀_le : n₀ ≤ N := by
    dsimp [N, B₀]
    rw [ghostSupportBound_eq]
    calc
      n₀ ≤ n₀ + 2 := by omega
      _ ≤ (p + 1) * (n₀ + 2) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (p + 1) * (n₀ + 2) + 2 := by omega
      _ ≤ ((p + 1) * (n₀ + 2) + 2) * (p + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨N, hn₀_le, ?_⟩
  have hexpN_zero : ∀ kb < B₀, ghostExp p a s N kb = 0 := by
    intro kb hkb
    have hN_pos : N ≠ 0 := by dsimp [N]; positivity
    rw [ghostExp_eq]
    simp only [hN_pos, ↓reduceIte, ite_eq_right_iff]
    rintro ⟨_hd_lt, hhi_lt⟩
    exfalso
    have hd0 : 0 ≤ deltaShift p a s := by
      rw [deltaShift_eq]; exact Int.ediv_nonneg (by positivity) (by omega)
    have ht1_le : urShift1 p a s ≤ (p : ℤ) := by
      have := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
      have hd1 : deltaShift p a s ≤ 1 := by
        rw [deltaShift_eq]
        have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
          Int.ediv_lt_of_lt_mul (by omega) (by omega)
        omega
      rw [urShift1_eq]; split_ifs <;> omega
    have ht2_le : urShift2 p a s ≤ 2 * (p : ℤ) := by
      have hd1 : deltaShift p a s ≤ 1 := by
        rw [deltaShift_eq]
        have := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
        have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
          Int.ediv_lt_of_lt_mul (by omega) (by omega)
        omega
      rw [urShift2_eq]; split_ifs <;> omega
    have hur_ge : -1 ≤ unramifiedClassicalRank p a s kb := by
      rw [unramifiedClassicalRank_eq]
      have h1 : -1 ≤ ((kb : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
        Int.le_ediv_of_mul_le (by omega) (by omega)
      have h2 : -2 ≤ ((kb : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
        Int.le_ediv_of_mul_le (by omega) (by omega)
      omega
    have hN_gt : 2 * (kb : ℤ) + 3 < (N : ℤ) := by
      dsimp [N]
      have _hkb_z : (kb : ℤ) < (B₀ : ℤ) := by exact_mod_cast hkb
      nlinarith
    omega
  have hN_eq : ghostCoeffPoly p a s N =
      ∏ kb' ∈ (Finset.range (ghostSupportBound p N)) \ Finset.range B₀,
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb' : ℤ))) ^
          ghostExp p a s N kb' := by
    rw [ghostCoeffPoly_eq]
    symm
    refine Finset.prod_subset Finset.sdiff_subset fun kb' hkb' hnot ↦ ?_
    have hlt_B0 : kb' < B₀ := by
      by_contra hge
      exact hnot (Finset.mem_sdiff.mpr ⟨hkb', by simpa using hge⟩)
    rw [hexpN_zero kb' hlt_B0, pow_zero]
  rw [ghostCoeffPoly_eq, hN_eq, Polynomial.map_prod, Polynomial.map_prod]
  refine IsCoprime.prod_left fun kb₁ hkb₁ ↦ IsCoprime.prod_right fun kb₂ hkb₂ ↦ ?_
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine IsCoprime.pow ?_
  have hne_kb : kb₁ ≠ kb₂ := by
    intro heq
    subst heq
    exact (Finset.mem_sdiff.mp hkb₂).2 hkb₁
  set r₁ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] (weightPoint p (ghostWeight p a s kb₁ : ℤ))
  set r₂ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] (weightPoint p (ghostWeight p a s kb₂ : ℤ))
  have hr_ne : r₂ - r₁ ≠ 0 := by
    intro hsub
    have heq_zp : weightPoint p (ghostWeight p a s kb₁ : ℤ) =
        weightPoint p (ghostWeight p a s kb₂ : ℤ) :=
      PadicInt.coe_inj.mp (sub_eq_zero.mp hsub).symm
    have hw_eq := weightPoint_injective hp2 heq_zp
    rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
    have hmul : ((p - 1 : ℕ) : ℤ) * (kb₁ : ℤ) = ((p - 1 : ℕ) : ℤ) * (kb₂ : ℤ) := by
      push_cast at hw_eq ⊢; linarith
    exact hne_kb (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul))
  refine ⟨Polynomial.C (r₂ - r₁)⁻¹, - Polynomial.C (r₂ - r₁)⁻¹, ?_⟩
  have hdiff : (Polynomial.X - Polynomial.C r₁) - (Polynomial.X - Polynomial.C r₂) =
      Polynomial.C (r₂ - r₁) := by
    rw [Polynomial.C_sub]; ring
  calc
    Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) +
        -Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₂)
      = Polynomial.C (r₂ - r₁)⁻¹ *
          ((Polynomial.X - Polynomial.C r₁) - (Polynomial.X - Polynomial.C r₂)) := by ring
    _ = Polynomial.C (r₂ - r₁)⁻¹ * Polynomial.C (r₂ - r₁) := by rw [hdiff]
    _ = Polynomial.C ((r₂ - r₁)⁻¹ * (r₂ - r₁)) := (map_mul Polynomial.C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hr_ne, Polynomial.C_1]

end ModularForm.GhostSeries
