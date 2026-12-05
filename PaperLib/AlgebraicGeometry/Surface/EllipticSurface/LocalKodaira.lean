module

public import PaperLib.AlgebraicGeometry.Surface.EllipticSurface.KodairaFibre
public import PaperLib.AlgebraicGeometry.Surface.EllipticSurface.WeierstrassPencil

import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Local Kodaira Fibre Classification and Oguiso's Euler Characteristic Formula

Over a field `F`, evaluating the projective-line chart models `localChartModel W m z` of a
polynomial Weierstrass pencil `W : WeierstrassCurve F[X]` across all places `z : OnePoint F`
attaches to each place a capped valuation triple `pencilValuationTriple W m z` in `ℕ × ℕ × ℕ` and
Tate's local Kodaira reduction symbol `kodairaSymbol W m z : TauCeti.ReductionSymbol`. Under local
minimality in characteristic different from `2` and `3`, Tate's local symbol matches the
Kodaira--Tate valuation criterion, so its topological Euler number equals the local discriminant
order. Summing across the bad locus `badPlaces W m` when `W` is globally minimal of level `m` and
`W.Δ` splits into linear factors establishes Oguiso's Euler characteristic formula
`∑ z ∈ badPlaces W m, eulerNumber (kodairaSymbol W m z) = 12 * m`.

## Main definitions

* `PaperLib.WeierstrassCurve.pencilValuationTriple`,
  `PaperLib.WeierstrassCurve.IsPencilMinimalAt`,
  `PaperLib.WeierstrassCurve.IsGloballyMinimalPencil`,
  `PaperLib.WeierstrassCurve.kodairaSymbol`: local valuation triples, local and global minimality
  predicates, and Tate's Kodaira fibre classifier on `OnePoint F`.
* `PaperLib.WeierstrassCurve.badPlaces`,
  `PaperLib.WeierstrassCurve.singularFibreMultiset`: bad locus and singular fibre multiset of a
  polynomial Weierstrass pencil.

## Main results

* `PaperLib.WeierstrassCurve.matchesValuationTriple_kodairaSymbol`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_coe_eq_I_zero_iff`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_infty_eq_I_zero_iff`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_eq_I_of_c₄_ne_zero`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_eq_IStar_zero_of_valuations`: completeness of Tate
  valuation triples and sharp algebraic criteria for $\mathrm{I}_0$, $\mathrm{I}_n$, and
  $\mathrm{I}_0^*$.
* `PaperLib.WeierstrassCurve.rootMultiplicity_Δ_splitCubic_first_second`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_splitCubic_first_second`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_splitCubic_second_third`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_splitCubic_third_first`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_infty_splitCubic_first_second`,
  `PaperLib.WeierstrassCurve.kodairaSymbol_splitCubic_IStar_zero`: split-cubic $\mathrm{I}_{2d}$ and
  $\mathrm{I}_0^*$ criteria at finite places and at `∞`.
* `PaperLib.WeierstrassCurve.sum_eulerNumber_eq_twelve_mul`,
  `PaperLib.WeierstrassCurve.sum_eulerNumber_eq_twelve_mul_of_isAlgClosed`,
  `PaperLib.WeierstrassCurve.totalEulerNumber_singularFibreMultiset`,
  `PaperLib.WeierstrassCurve.isRationalSurfaceConfig_singularFibreMultiset_of_level_one`,
  `PaperLib.WeierstrassCurve.isK3SurfaceConfig_singularFibreMultiset_of_level_two`,
  `PaperLib.WeierstrassCurve.sum_eulerNumber_eq_twenty_four_iff`,
  `PaperLib.WeierstrassCurve.sum_eulerNumber_level_two_mul`: Oguiso's Euler characteristic formula
  and rational and K3 surface criteria.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces*,
  2nd ed., Springer-Verlag, Berlin, 2004, DOI: `10.1007/978-3-642-57739-0`.
* R. Miranda, *Persson's list of singular fibers for a rational elliptic surface*,
  Math. Z. **205** (1990), 191–211, DOI: `10.1007/bf02571235`.
* K. Oguiso and T. Shioda, *The Mordell-Weil Lattice of a Rational Elliptic Surface*,
  Comment. Math. Univ. St. Pauli **40** (1991), 83–99.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Springer, 1994,
  DOI: `10.1007/978-1-4612-0851-8`.
* J. Tate, *Algorithm for determining the type of a singular fiber in an elliptic pencil*,
  Lecture Notes in Math. **476**, Springer, 1975, 33–52, DOI: `10.1007/bfb0097582`.
-/

public section

namespace PaperLib.WeierstrassCurve

open _root_.WeierstrassCurve
open Polynomial
open PaperLib.ReductionSymbol
open scoped OnePoint

/-! ### Local valuation triples, minimality, and Tate's Kodaira classifier -/

section LocalValuationsAndMinimality
variable {F : Type*} [Field F]

/-- Capped local valuation triple `(v₄, v₆, v_Δ)` of a level-`m` polynomial Weierstrass pencil
`W : WeierstrassCurve F[X]` at a place `z : OnePoint F`, recording `rootMultiplicity 0` on
`localChartModel W m z` and substituting the minimality thresholds `(4, 6, 12)` when `c₄`, `c₆`,
or `Δ` vanishes identically. -/
@[expose] noncomputable def pencilValuationTriple (W : WeierstrassCurve F[X]) (m : ℕ)
    (z : OnePoint F) : ℕ × ℕ × ℕ :=
  let M := localChartModel W m z
  (ordZeroOr 4 M.c₄, ordZeroOr 6 M.c₆, ordZeroOr 12 M.Δ)

/-- Definitional unfolding of `pencilValuationTriple W m z`. -/
lemma pencilValuationTriple_def (W : WeierstrassCurve F[X]) (m : ℕ) (z : OnePoint F) :
    pencilValuationTriple W m z = (ordZeroOr 4 (localChartModel W m z).c₄,
      ordZeroOr 6 (localChartModel W m z).c₆, ordZeroOr 12 (localChartModel W m z).Δ) := rfl

/-- At a finite place `(v : OnePoint F)` with `W.Δ ≠ 0`, the third component of
`pencilValuationTriple W m (v : OnePoint F)` equals `W.Δ.rootMultiplicity v`. -/
lemma pencilValuationTriple_coe_snd_snd {W : WeierstrassCurve F[X]} (m : ℕ) (v : F)
    (hΔ : W.Δ ≠ 0) :
    (pencilValuationTriple W m (v : OnePoint F)).2.2 = W.Δ.rootMultiplicity v := by
  have hcomp : W.Δ.comp (X + C v) ≠ 0 := comp_X_add_C_eq_zero_iff.not.mpr hΔ
  rw [pencilValuationTriple_def, localChartModel_coe, shiftPencil_Δ,
    ordZeroOr_of_ne_zero 12 hcomp, ← Polynomial.rootMultiplicity_eq_rootMultiplicity]

/-- At a finite place `(v : OnePoint F)` with `W.c₄ ≠ 0`, the first component of
`pencilValuationTriple W m (v : OnePoint F)` equals `W.c₄.rootMultiplicity v`. -/
lemma pencilValuationTriple_coe_fst {W : WeierstrassCurve F[X]} (m : ℕ) (v : F) (hc4 : W.c₄ ≠ 0) :
    (pencilValuationTriple W m (v : OnePoint F)).1 = W.c₄.rootMultiplicity v := by
  have hcomp : W.c₄.comp (X + C v) ≠ 0 := comp_X_add_C_eq_zero_iff.not.mpr hc4
  rw [pencilValuationTriple_def, localChartModel_coe, shiftPencil_c₄,
    ordZeroOr_of_ne_zero 4 hcomp, ← Polynomial.rootMultiplicity_eq_rootMultiplicity]

/-- At a finite place `(v : OnePoint F)` with `W.c₆ ≠ 0`, the second component of
`pencilValuationTriple W m (v : OnePoint F)` equals `W.c₆.rootMultiplicity v`. -/
lemma pencilValuationTriple_coe_snd_fst {W : WeierstrassCurve F[X]} (m : ℕ) (v : F)
    (hc6 : W.c₆ ≠ 0) :
    (pencilValuationTriple W m (v : OnePoint F)).2.1 = W.c₆.rootMultiplicity v := by
  have hcomp : W.c₆.comp (X + C v) ≠ 0 := comp_X_add_C_eq_zero_iff.not.mpr hc6
  rw [pencilValuationTriple_def, localChartModel_coe, shiftPencil_c₆,
    ordZeroOr_of_ne_zero 6 hcomp, ← Polynomial.rootMultiplicity_eq_rootMultiplicity]

/-- Under `HasPencilDegreeBound W m` and `W.Δ ≠ 0`, the discriminant valuation at `∞` equals
`12 * m - W.Δ.natDegree`. -/
lemma pencilValuationTriple_infty_snd_snd {W : WeierstrassCurve F[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) (hΔ : W.Δ ≠ 0) :
    (pencilValuationTriple W m ∞).2.2 = 12 * m - W.Δ.natDegree := by
  have href : Polynomial.reflect (12 * m) W.Δ ≠ 0 := reflect_eq_zero_iff.not.mpr hΔ
  rw [pencilValuationTriple_def, localChartModel_infty, inftyModel_Δ h,
    ordZeroOr_of_ne_zero 12 href, W.Δ.rootMultiplicity_reflect_zero hΔ h.natDegree_Δ_le]

/-- Under `HasPencilDegreeBound W m` and `W.c₄ ≠ 0`, the `c₄`-valuation at `∞` equals
`4 * m - W.c₄.natDegree`. -/
lemma pencilValuationTriple_infty_fst {W : WeierstrassCurve F[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) (hc4 : W.c₄ ≠ 0) :
    (pencilValuationTriple W m ∞).1 = 4 * m - W.c₄.natDegree := by
  have href : Polynomial.reflect (4 * m) W.c₄ ≠ 0 := reflect_eq_zero_iff.not.mpr hc4
  rw [pencilValuationTriple_def, localChartModel_infty, inftyModel_c₄ h,
    ordZeroOr_of_ne_zero 4 href, W.c₄.rootMultiplicity_reflect_zero hc4 h.natDegree_c₄_le]

/-- Under `HasPencilDegreeBound W m` and `W.c₆ ≠ 0`, the `c₆`-valuation at `∞` equals
`6 * m - W.c₆.natDegree`. -/
lemma pencilValuationTriple_infty_snd_fst {W : WeierstrassCurve F[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) (hc6 : W.c₆ ≠ 0) :
    (pencilValuationTriple W m ∞).2.1 = 6 * m - W.c₆.natDegree := by
  have href : Polynomial.reflect (6 * m) W.c₆ ≠ 0 := reflect_eq_zero_iff.not.mpr hc6
  rw [pencilValuationTriple_def, localChartModel_infty, inftyModel_c₆ h,
    ordZeroOr_of_ne_zero 6 href, W.c₆.rootMultiplicity_reflect_zero hc6 h.natDegree_c₆_le]

/-- A polynomial Weierstrass pencil `W : WeierstrassCurve F[X]` is minimal of level `m` at a place
`z : OnePoint F` if `v₄(z) < 4`, `v₆(z) < 6`, or `v_Δ(z) < 12`. -/
@[expose] def IsPencilMinimalAt (W : WeierstrassCurve F[X]) (m : ℕ) (z : OnePoint F) : Prop :=
  (pencilValuationTriple W m z).1 < 4 ∨
    (pencilValuationTriple W m z).2.1 < 6 ∨ (pencilValuationTriple W m z).2.2 < 12

/-- Unfolding characterization of `IsPencilMinimalAt W m z`. -/
@[grind =] lemma isPencilMinimalAt_iff (W : WeierstrassCurve F[X]) (m : ℕ) (z : OnePoint F) :
    IsPencilMinimalAt W m z ↔ (pencilValuationTriple W m z).1 < 4 ∨
      (pencilValuationTriple W m z).2.1 < 6 ∨ (pencilValuationTriple W m z).2.2 < 12 := Iff.rfl

/-- A polynomial Weierstrass pencil `W : WeierstrassCurve F[X]` is globally minimal of level `m`
if `W.Δ ≠ 0`, `HasPencilDegreeBound W m`, and `IsPencilMinimalAt W m z` for all `z`. -/
@[expose] def IsGloballyMinimalPencil (W : WeierstrassCurve F[X]) (m : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ HasPencilDegreeBound W m ∧ ∀ z : OnePoint F, IsPencilMinimalAt W m z

/-- Unfolding characterization of `IsGloballyMinimalPencil W m`. -/
@[grind =] lemma isGloballyMinimalPencil_iff (W : WeierstrassCurve F[X]) (m : ℕ) :
    IsGloballyMinimalPencil W m ↔
      W.Δ ≠ 0 ∧ HasPencilDegreeBound W m ∧ ∀ z : OnePoint F, IsPencilMinimalAt W m z := Iff.rfl

/-- A globally minimal level-`m` polynomial Weierstrass pencil has nonzero discriminant. -/
lemma IsGloballyMinimalPencil.Δ_ne_zero {W : WeierstrassCurve F[X]} {m : ℕ}
    (h : IsGloballyMinimalPencil W m) : W.Δ ≠ 0 := h.1

/-- A globally minimal level-`m` pencil satisfies `HasPencilDegreeBound W m`. -/
lemma IsGloballyMinimalPencil.hasPencilDegreeBound {W : WeierstrassCurve F[X]} {m : ℕ}
    (h : IsGloballyMinimalPencil W m) : HasPencilDegreeBound W m := h.2.1

/-- A globally minimal level-`m` pencil is minimal at every place `z : OnePoint F`. -/
lemma IsGloballyMinimalPencil.isPencilMinimalAt {W : WeierstrassCurve F[X]} {m : ℕ}
    (h : IsGloballyMinimalPencil W m) (z : OnePoint F) : IsPencilMinimalAt W m z := h.2.2 z

/-- Tate's local Kodaira reduction symbol of a level-`m` polynomial Weierstrass pencil
`W : WeierstrassCurve F[X]` at `z : OnePoint F`, assigned via
`ofValuationTriple (pencilValuationTriple W m z)`. -/
@[expose] noncomputable def kodairaSymbol (W : WeierstrassCurve F[X]) (m : ℕ) (z : OnePoint F) :
    TauCeti.ReductionSymbol :=
  ofValuationTriple (pencilValuationTriple W m z)

/-- Definitional unfolding of `kodairaSymbol W m z`. -/
lemma kodairaSymbol_def (W : WeierstrassCurve F[X]) (m : ℕ) (z : OnePoint F) :
    kodairaSymbol W m z = ofValuationTriple (pencilValuationTriple W m z) := rfl

/-- Tate's local Kodaira symbol `kodairaSymbol W m z` equals `.I 0` if and only if the third
component of `pencilValuationTriple W m z` vanishes. -/
@[simp, grind =]
lemma kodairaSymbol_eq_I_zero_iff_valuationTriple (W : WeierstrassCurve F[X]) (m : ℕ)
    (z : OnePoint F) :
    kodairaSymbol W m z = .I 0 ↔ (pencilValuationTriple W m z).2.2 = 0 := by
  rw [kodairaSymbol_def, ofValuationTriple_eq_I_zero_iff]

end LocalValuationsAndMinimality

/-! ### Tate valuation completeness and sharp algebraic criteria -/

section TateKodairaCriteria
variable {F : Type*} [Field F]
private lemma rootMultiplicity_zero_sub_ge {f g : F[X]} (hfg : f - g ≠ 0) {k : ℕ}
    (hf : k ≤ f.rootMultiplicity 0) (hg : k ≤ g.rootMultiplicity 0) :
    k ≤ (f - g).rootMultiplicity 0 := by
  rw [Polynomial.le_rootMultiplicity_iff hfg]
  refine dvd_sub ?_ ?_
  · by_cases hf0 : f = 0; · simp [hf0]
    · exact (Polynomial.le_rootMultiplicity_iff hf0).mp hf
  · by_cases hg0 : g = 0; · simp [hg0]
    · exact (Polynomial.le_rootMultiplicity_iff hg0).mp hg

private lemma rootMultiplicity_zero_sub_eq_left {f g : F[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hlt : f.rootMultiplicity 0 < g.rootMultiplicity 0) :
    (f - g).rootMultiplicity 0 = f.rootMultiplicity 0 := by
  rw [sub_eq_add_neg]
  exact Polynomial.rootMultiplicity_add_eq_left_of_dvd hf0
    (dvd_neg.mpr ((Polynomial.le_rootMultiplicity_iff hg0).mp (Nat.succ_le_of_lt hlt)))

private lemma rootMultiplicity_zero_sub_eq_right {f g : F[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hlt : g.rootMultiplicity 0 < f.rootMultiplicity 0) :
    (f - g).rootMultiplicity 0 = g.rootMultiplicity 0 := by
  rw [show f - g = -(g - f) by ring, Polynomial.rootMultiplicity_neg]
  exact rootMultiplicity_zero_sub_eq_left hg0 hf0 hlt

private lemma localChartModel_Δ_ne_zero {W : WeierstrassCurve F[X]} {m : ℕ}
    (hΔ : W.Δ ≠ 0) (hb : HasPencilDegreeBound W m) (z : OnePoint F) :
    (localChartModel W m z).Δ ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => rw [localChartModel_infty, inftyModel_Δ hb]; exact reflect_eq_zero_iff.not.mpr hΔ
  | coe v => rw [localChartModel_coe, shiftPencil_Δ]; exact comp_X_add_C_eq_zero_iff.not.mpr hΔ

/-- Over a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, for every level-`m` pencil `W` with
`W.Δ ≠ 0`, `HasPencilDegreeBound W m`, and `IsPencilMinimalAt W m z`, Tate's local Kodaira symbol
`kodairaSymbol W m z` satisfies `PaperLib.ReductionSymbol.MatchesValuationTriple` for
`pencilValuationTriple W m z`. -/
theorem matchesValuationTriple_kodairaSymbol {W : WeierstrassCurve F[X]} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hΔ : W.Δ ≠ 0) (hb : HasPencilDegreeBound W m)
    {z : OnePoint F} (hmin : IsPencilMinimalAt W m z) :
    MatchesValuationTriple (kodairaSymbol W m z) (pencilValuationTriple W m z) := by
  set M := localChartModel W m z
  have hMΔ : M.Δ ≠ 0 := localChartModel_Δ_ne_zero hΔ hb z
  have h1728 : (1728 : F) ≠ 0 := by
    rw [show (1728 : F) = 2 ^ 6 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have hcrel : C (1728 : F) * M.Δ = M.c₄ ^ 3 - M.c₆ ^ 2 := by
    simpa only [C_ofNat] using M.c_relation
  have hdiff_ne : M.c₄ ^ 3 - M.c₆ ^ 2 ≠ 0 := hcrel ▸ mul_ne_zero (C_ne_zero.mpr h1728) hMΔ
  have hvΔ_eq : (M.c₄ ^ 3 - M.c₆ ^ 2).rootMultiplicity 0 = M.Δ.rootMultiplicity 0 := by
    rw [← hcrel, Polynomial.rootMultiplicity_C_mul h1728]
  rw [isPencilMinimalAt_iff] at hmin; rw [kodairaSymbol_def]
  refine matchesValuationTriple_ofValuationTriple hmin ?_
  rw [pencilValuationTriple_def, ordZeroOr_of_ne_zero 12 hMΔ]; dsimp only
  by_cases hc4 : M.c₄ = 0
  · have hc6 : M.c₆ ≠ 0 := fun h0 ↦ hdiff_ne (by simp [hc4, h0])
    left; rw [hc4, ordZeroOr_zero, ordZeroOr_of_ne_zero 6 hc6, ← hvΔ_eq, hc4, zero_pow (by decide),
      zero_sub, Polynomial.rootMultiplicity_neg, sq,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hc6 hc6)]
    exact ⟨rfl, by omega⟩
  · by_cases hc6 : M.c₆ = 0
    · right; left
      rw [ordZeroOr_of_ne_zero 4 hc4, hc6, ordZeroOr_zero, ← hvΔ_eq, hc6, zero_pow (by decide),
        sub_zero, pow_succ M.c₄ 2, sq,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hc4 hc4) hc4),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hc4 hc4)]
      exact ⟨rfl, by omega⟩
    · right; right; rw [ordZeroOr_of_ne_zero 4 hc4, ordZeroOr_of_ne_zero 6 hc6]
      have hc43 : (M.c₄ ^ 3).rootMultiplicity 0 = 3 * M.c₄.rootMultiplicity 0 := by
        rw [pow_succ M.c₄ 2, sq,
          Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hc4 hc4) hc4),
          Polynomial.rootMultiplicity_mul (mul_ne_zero hc4 hc4)]; omega
      have hc62 : (M.c₆ ^ 2).rootMultiplicity 0 = 2 * M.c₆.rootMultiplicity 0 := by
        rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hc6 hc6)]; omega
      refine ⟨hvΔ_eq ▸ rootMultiplicity_zero_sub_ge hdiff_ne
        (hc43 ▸ min_le_left _ _) (hc62 ▸ min_le_right _ _), fun hne ↦ ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [← hvΔ_eq, rootMultiplicity_zero_sub_eq_left (pow_ne_zero 3 hc4)
          (pow_ne_zero 2 hc6) (by rwa [hc43, hc62]), hc43, min_eq_left hlt.le]
      · rw [← hvΔ_eq, rootMultiplicity_zero_sub_eq_right (pow_ne_zero 3 hc4)
          (pow_ne_zero 2 hc6) (by rwa [hc43, hc62]), hc62, min_eq_right hgt.le]

/-- At any finite place `v : F`, `kodairaSymbol W m (v : OnePoint F) = .I 0` if and only if
`W.Δ.eval v ≠ 0`. -/
theorem kodairaSymbol_coe_eq_I_zero_iff (W : WeierstrassCurve F[X]) (m : ℕ) (v : F) :
    kodairaSymbol W m (v : OnePoint F) = .I 0 ↔ W.Δ.eval v ≠ 0 := by
  rw [kodairaSymbol_eq_I_zero_iff_valuationTriple]
  by_cases hΔ : W.Δ = 0
  · simp [pencilValuationTriple_def, localChartModel_coe, shiftPencil_Δ, hΔ]
  · rw [pencilValuationTriple_coe_snd_snd m v hΔ, Polynomial.rootMultiplicity_eq_zero_iff,
      Polynomial.IsRoot.def]; tauto

/-- Under `HasPencilDegreeBound W m` and `W.Δ ≠ 0`, `kodairaSymbol W m ∞ = .I 0` (smooth fibre at
`∞`) if and only if `W.Δ.natDegree = 12 * m`. -/
theorem kodairaSymbol_infty_eq_I_zero_iff {W : WeierstrassCurve F[X]} {m : ℕ}
    (hb : HasPencilDegreeBound W m) (hΔ : W.Δ ≠ 0) :
    kodairaSymbol W m ∞ = .I 0 ↔ W.Δ.natDegree = 12 * m := by
  have hle := hb.natDegree_Δ_le
  rw [kodairaSymbol_eq_I_zero_iff_valuationTriple, pencilValuationTriple_infty_snd_snd hb hΔ]; omega

/-- Multiplicative $\mathrm{I}_n$ criterion (`n ≥ 0`): if `W.c₄.eval v ≠ 0` and `W.Δ ≠ 0` at
`v : F`, then `kodairaSymbol W m (v : OnePoint F) = .I (W.Δ.rootMultiplicity v)`. -/
theorem kodairaSymbol_eq_I_of_c₄_ne_zero {W : WeierstrassCurve F[X]} (m : ℕ) {v : F}
    (hc4 : W.c₄.eval v ≠ 0) (hΔ : W.Δ ≠ 0) :
    kodairaSymbol W m (v : OnePoint F) = .I (W.Δ.rootMultiplicity v) := by
  have hc40 : W.c₄ ≠ 0 := fun h0 ↦ hc4 (by simp [h0])
  have hv4 : (pencilValuationTriple W m (v : OnePoint F)).1 = 0 := by
    rw [pencilValuationTriple_coe_fst m v hc40]; exact Polynomial.rootMultiplicity_eq_zero hc4
  rw [kodairaSymbol_def, ofValuationTriple_def, hv4, pencilValuationTriple_coe_snd_snd m v hΔ]
  rcases W.Δ.rootMultiplicity v with _ | n <;> simp

/-- If `W.c₄.eval v ≠ 0` at a finite place `v : F`, then `W` is minimal at `(v : OnePoint F)`. -/
lemma isPencilMinimalAt_coe_of_c₄_ne_zero {W : WeierstrassCurve F[X]} (m : ℕ) {v : F}
    (hc4 : W.c₄.eval v ≠ 0) : IsPencilMinimalAt W m (v : OnePoint F) := by
  have hc40 : W.c₄ ≠ 0 := fun h0 ↦ hc4 (by simp [h0])
  rw [isPencilMinimalAt_iff, pencilValuationTriple_coe_fst m v hc40,
    Polynomial.rootMultiplicity_eq_zero hc4]
  exact Or.inl (by decide)

/-- Additive $\mathrm{I}_0^*$ criterion at a place `z : OnePoint F`: if
`pencilValuationTriple W m z` satisfies `2 ≤ v₄`, `3 ≤ v₆`, and `v_Δ = 6`, then
`kodairaSymbol W m z = .IStar 0`. -/
theorem kodairaSymbol_eq_IStar_zero_of_valuations {W : WeierstrassCurve F[X]} {m : ℕ}
    {z : OnePoint F} (hv4 : 2 ≤ (pencilValuationTriple W m z).1)
    (hv6 : 3 ≤ (pencilValuationTriple W m z).2.1)
    (hvΔ : (pencilValuationTriple W m z).2.2 = 6) :
    kodairaSymbol W m z = .IStar 0 := by
  rw [kodairaSymbol_def, ofValuationTriple_def]
  have h2 : ¬ ((pencilValuationTriple W m z).1 = 0 ∨ (pencilValuationTriple W m z).2.1 = 0) := by
    omega
  simp [hvΔ, h2]

/-- Any place `z : OnePoint F` with local discriminant valuation `v_Δ < 12` is minimal. -/
lemma isPencilMinimalAt_of_valuation_Δ_lt {W : WeierstrassCurve F[X]} {m : ℕ} {z : OnePoint F}
    (hvΔ : (pencilValuationTriple W m z).2.2 < 12) : IsPencilMinimalAt W m z :=
  Or.inr (Or.inr hvΔ)

end TateKodairaCriteria

/-! ### Split-cubic Kodaira fibre criteria -/

section SplitCubicKodairaCriteria
variable {F : Type*} [Field F]
private lemma eval_c₄_splitCubic_of_eval_eq {e₁ e₂ e₃ : F[X]} {v : F}
    (hev : e₁.eval v = e₂.eval v) :
    (splitCubic e₁ e₂ e₃).c₄.eval v = 16 * (e₁.eval v - e₃.eval v) ^ 2 := by
  rw [splitCubic_c₄]; simp only [eval_mul, eval_ofNat, eval_sub, eval_add, eval_pow, hev]; ring

private lemma eval_c₄_splitCubic_ne_zero {e₁ e₂ e₃ : F[X]} {v : F} (h2 : (2 : F) ≠ 0)
    (hev : e₁.eval v = e₂.eval v) (hne : e₁.eval v ≠ e₃.eval v) :
    (splitCubic e₁ e₂ e₃).c₄.eval v ≠ 0 := by
  rw [eval_c₄_splitCubic_of_eval_eq hev, show (16 : F) = 2 ^ 4 by norm_num]
  exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 (sub_ne_zero.mpr hne))

/-- At a finite place `v : F` with `(2 : F) ≠ 0`, `e₁ ≠ e₂`, and `e₁.eval v = e₂.eval v ≠
e₃.eval v`, the discriminant root multiplicity of `splitCubic e₁ e₂ e₃` at `v` equals
`2 * (e₁ - e₂).rootMultiplicity v`. -/
lemma rootMultiplicity_Δ_splitCubic_first_second {e₁ e₂ e₃ : F[X]} {v : F}
    (h2 : (2 : F) ≠ 0) (h12 : e₁ ≠ e₂) (hev : e₁.eval v = e₂.eval v)
    (hne : e₁.eval v ≠ e₃.eval v) :
    (splitCubic e₁ e₂ e₃).Δ.rootMultiplicity v = 2 * (e₁ - e₂).rootMultiplicity v := by
  have hsub12 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have hev23 : (e₂ - e₃).eval v ≠ 0 := by rw [eval_sub, ← hev]; exact sub_ne_zero.mpr hne
  have hev31 : (e₃ - e₁).eval v ≠ 0 := by rw [eval_sub]; exact sub_ne_zero.mpr hne.symm
  have hsub23 : e₂ - e₃ ≠ 0 := fun h0 ↦ hev23 (by simp [h0])
  have hsub31 : e₃ - e₁ ≠ 0 := fun h0 ↦ hev31 (by simp [h0])
  have hprod_ne : (e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsub12 hsub23) hsub31
  have h16_ne : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  rw [splitCubic_Δ, ← C_ofNat 16,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr h16_ne) (pow_ne_zero 2 hprod_ne)),
    Polynomial.rootMultiplicity_C, zero_add, sq,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hprod_ne hprod_ne),
    Polynomial.rootMultiplicity_mul hprod_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hsub12 hsub23),
    Polynomial.rootMultiplicity_eq_zero hev23, Polynomial.rootMultiplicity_eq_zero hev31]; omega

/-- Multiplicative $\mathrm{I}_{2d}$ criterion on `splitCubic e₁ e₂ e₃` at a finite place `v : F`
when `e₁.eval v = e₂.eval v ≠ e₃.eval v` in characteristic different from `2`: the Kodaira symbol
equals `.I (2 * (e₁ - e₂).rootMultiplicity v)`. -/
theorem kodairaSymbol_splitCubic_first_second {e₁ e₂ e₃ : F[X]} (m : ℕ) {v : F}
    (h2 : (2 : F) ≠ 0) (h12 : e₁ ≠ e₂) (hev : e₁.eval v = e₂.eval v)
    (hne : e₁.eval v ≠ e₃.eval v) :
    kodairaSymbol (splitCubic e₁ e₂ e₃) m (v : OnePoint F) =
      .I (2 * (e₁ - e₂).rootMultiplicity v) := by
  have hc4 := eval_c₄_splitCubic_ne_zero h2 hev hne
  have h23 : e₂ ≠ e₃ := fun h ↦ hne (hev.trans (congrArg (Polynomial.eval v) h))
  have h31 : e₃ ≠ e₁ := fun h ↦ hne (congrArg (Polynomial.eval v) h).symm
  have h2X : (2 : F[X]) ≠ 0 := by simpa only [C_ofNat] using C_ne_zero.mpr h2
  rw [kodairaSymbol_eq_I_of_c₄_ne_zero m hc4 (splitCubic_Δ_ne_zero h2X h12 h23 h31),
    rootMultiplicity_Δ_splitCubic_first_second h2 h12 hev hne]

/-- Local minimality of `splitCubic e₁ e₂ e₃` at `(v : OnePoint F)` when
`e₁.eval v = e₂.eval v ≠ e₃.eval v` in characteristic different from `2`. -/
lemma isPencilMinimalAt_splitCubic_first_second {e₁ e₂ e₃ : F[X]} (m : ℕ) {v : F}
    (h2 : (2 : F) ≠ 0) (hev : e₁.eval v = e₂.eval v) (hne : e₁.eval v ≠ e₃.eval v) :
    IsPencilMinimalAt (splitCubic e₁ e₂ e₃) m (v : OnePoint F) :=
  isPencilMinimalAt_coe_of_c₄_ne_zero m (eval_c₄_splitCubic_ne_zero h2 hev hne)

/-- Multiplicative $\mathrm{I}_{2d}$ criterion on `splitCubic e₁ e₂ e₃` at `v : F` when
`e₂.eval v = e₃.eval v ≠ e₁.eval v` in characteristic different from `2`. -/
theorem kodairaSymbol_splitCubic_second_third {e₁ e₂ e₃ : F[X]} (m : ℕ) {v : F}
    (h2 : (2 : F) ≠ 0) (h23 : e₂ ≠ e₃) (hev : e₂.eval v = e₃.eval v)
    (hne : e₂.eval v ≠ e₁.eval v) :
    kodairaSymbol (splitCubic e₁ e₂ e₃) m (v : OnePoint F) =
      .I (2 * (e₂ - e₃).rootMultiplicity v) := by
  rw [← splitCubic_rotate e₁ e₂ e₃]; exact kodairaSymbol_splitCubic_first_second m h2 h23 hev hne

/-- Local minimality of `splitCubic e₁ e₂ e₃` at `(v : OnePoint F)` when
`e₂.eval v = e₃.eval v ≠ e₁.eval v` in characteristic different from `2`. -/
lemma isPencilMinimalAt_splitCubic_second_third {e₁ e₂ e₃ : F[X]} (m : ℕ) {v : F}
    (h2 : (2 : F) ≠ 0) (hev : e₂.eval v = e₃.eval v) (hne : e₂.eval v ≠ e₁.eval v) :
    IsPencilMinimalAt (splitCubic e₁ e₂ e₃) m (v : OnePoint F) := by
  rw [← splitCubic_rotate e₁ e₂ e₃]; exact isPencilMinimalAt_splitCubic_first_second m h2 hev hne

/-- Multiplicative $\mathrm{I}_{2d}$ criterion on `splitCubic e₁ e₂ e₃` at `v : F` when
`e₃.eval v = e₁.eval v ≠ e₂.eval v` in characteristic different from `2`. -/
theorem kodairaSymbol_splitCubic_third_first {e₁ e₂ e₃ : F[X]} (m : ℕ) {v : F}
    (h2 : (2 : F) ≠ 0) (h31 : e₃ ≠ e₁) (hev : e₃.eval v = e₁.eval v)
    (hne : e₃.eval v ≠ e₂.eval v) :
    kodairaSymbol (splitCubic e₁ e₂ e₃) m (v : OnePoint F) =
      .I (2 * (e₃ - e₁).rootMultiplicity v) := by
  rw [← splitCubic_rotate e₁ e₂ e₃, ← splitCubic_rotate e₂ e₃ e₁]
  exact kodairaSymbol_splitCubic_first_second m h2 h31 hev hne

/-- Local minimality of `splitCubic e₁ e₂ e₃` at `(v : OnePoint F)` when
`e₃.eval v = e₁.eval v ≠ e₂.eval v` in characteristic different from `2`. -/
lemma isPencilMinimalAt_splitCubic_third_first {e₁ e₂ e₃ : F[X]} (m : ℕ) {v : F}
    (h2 : (2 : F) ≠ 0) (hev : e₃.eval v = e₁.eval v) (hne : e₃.eval v ≠ e₂.eval v) :
    IsPencilMinimalAt (splitCubic e₁ e₂ e₃) m (v : OnePoint F) := by
  rw [← splitCubic_rotate e₁ e₂ e₃, ← splitCubic_rotate e₂ e₃ e₁]
  exact isPencilMinimalAt_splitCubic_first_second m h2 hev hne

private lemma pencilValuationTriple_infty_splitCubic {e₁ e₂ e₃ : F[X]} {m : ℕ}
    (h₁ : e₁.natDegree ≤ 2 * m) (h₂ : e₂.natDegree ≤ 2 * m) (h₃ : e₃.natDegree ≤ 2 * m) :
    pencilValuationTriple (splitCubic e₁ e₂ e₃) m ∞ =
      pencilValuationTriple
        (splitCubic (Polynomial.reflect (2 * m) e₁) (Polynomial.reflect (2 * m) e₂)
          (Polynomial.reflect (2 * m) e₃)) m ((0 : F) : OnePoint F) := by
  simp only [pencilValuationTriple_def, localChartModel_infty, inftyModel_splitCubic h₁ h₂ h₃,
    localChartModel_coe, shiftPencil_zero]

/-- Multiplicative $\mathrm{I}_{2(2m - \deg(e_1 - e_2))}$ criterion on `splitCubic e₁ e₂ e₃` at
`∞` when `natDegree eᵢ ≤ 2 * m`, `e₁ ≠ e₂`, the `X ^ (2 * m)` coefficients of `e₁` and `e₂` agree,
and the `X ^ (2 * m)` coefficients of `e₁` and `e₃` differ. -/
theorem kodairaSymbol_infty_splitCubic_first_second {e₁ e₂ e₃ : F[X]} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (h₁ : e₁.natDegree ≤ 2 * m) (h₂ : e₂.natDegree ≤ 2 * m)
    (h₃ : e₃.natDegree ≤ 2 * m) (h12 : e₁ ≠ e₂)
    (heq : e₁.coeff (2 * m) = e₂.coeff (2 * m))
    (hne : e₁.coeff (2 * m) ≠ e₃.coeff (2 * m)) :
    kodairaSymbol (splitCubic e₁ e₂ e₃) m ∞ = .I (2 * (2 * m - (e₁ - e₂).natDegree)) := by
  have href_eq (p : F[X]) : (Polynomial.reflect (2 * m) p).eval 0 = p.coeff (2 * m) := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  have hr12 : Polynomial.reflect (2 * m) e₁ ≠ Polynomial.reflect (2 * m) e₂ := fun h ↦
    h12 (by simpa using congrArg (Polynomial.reflect (2 * m)) h)
  have hev0 : (Polynomial.reflect (2 * m) e₁).eval 0 = (Polynomial.reflect (2 * m) e₂).eval 0 := by
    rw [href_eq, href_eq, heq]
  have hne0 : (Polynomial.reflect (2 * m) e₁).eval 0 ≠ (Polynomial.reflect (2 * m) e₃).eval 0 := by
    rw [href_eq, href_eq]; exact hne
  have hdeg12 : (e₁ - e₂).natDegree ≤ 2 * m := (natDegree_sub_le e₁ e₂).trans (max_le h₁ h₂)
  have hrm : (Polynomial.reflect (2 * m) e₁ - Polynomial.reflect (2 * m) e₂).rootMultiplicity 0 =
      2 * m - (e₁ - e₂).natDegree := by
    rw [← reflect_sub, (e₁ - e₂).rootMultiplicity_reflect_zero (sub_ne_zero.mpr h12) hdeg12]
  rw [kodairaSymbol_def, pencilValuationTriple_infty_splitCubic h₁ h₂ h₃, ← kodairaSymbol_def,
    kodairaSymbol_splitCubic_first_second m h2 hr12 hev0 hne0, hrm]

/-- Local minimality of `splitCubic e₁ e₂ e₃` at `∞` when `natDegree eᵢ ≤ 2 * m`, the `X ^ (2 * m)`
coefficients of `e₁` and `e₂` agree, and those of `e₁` and `e₃` differ in characteristic `≠ 2`. -/
lemma isPencilMinimalAt_infty_splitCubic_first_second {e₁ e₂ e₃ : F[X]} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (h₁ : e₁.natDegree ≤ 2 * m) (h₂ : e₂.natDegree ≤ 2 * m)
    (h₃ : e₃.natDegree ≤ 2 * m)
    (heq : e₁.coeff (2 * m) = e₂.coeff (2 * m))
    (hne : e₁.coeff (2 * m) ≠ e₃.coeff (2 * m)) :
    IsPencilMinimalAt (splitCubic e₁ e₂ e₃) m ∞ := by
  have href_eq (p : F[X]) : (Polynomial.reflect (2 * m) p).eval 0 = p.coeff (2 * m) := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  rw [isPencilMinimalAt_iff, pencilValuationTriple_infty_splitCubic h₁ h₂ h₃,
    ← isPencilMinimalAt_iff]
  refine isPencilMinimalAt_splitCubic_first_second m h2 (by rw [href_eq, href_eq, heq]) ?_
  rw [href_eq, href_eq]; exact hne

private lemma splitCubic_IStar_zero_valuations {e₁ e₂ e₃ δ : F[X]} (m : ℕ) {c₁ c₂ v : F}
    (h2 : (2 : F) ≠ 0) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hc12 : c₁ + c₂ ≠ 0)
    (he12 : e₁ - e₂ = C c₁ * δ) (he23 : e₂ - e₃ = C c₂ * δ)
    (hrm : δ.rootMultiplicity v = 1) :
    2 ≤ (pencilValuationTriple (splitCubic e₁ e₂ e₃) m (v : OnePoint F)).1 ∧
      3 ≤ (pencilValuationTriple (splitCubic e₁ e₂ e₃) m (v : OnePoint F)).2.1 ∧
      (pencilValuationTriple (splitCubic e₁ e₂ e₃) m (v : OnePoint F)).2.2 = 6 := by
  set W := splitCubic e₁ e₂ e₃
  have hδ0 : δ ≠ 0 := fun h0 ↦ by simp [h0] at hrm
  have he31 : e₃ - e₁ = C (-(c₁ + c₂)) * δ := by
    rw [show e₃ - e₁ = -(e₁ - e₂) - (e₂ - e₃) by ring, he12, he23, map_neg, map_add]; ring
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have hWΔ : W.Δ = C (16 * (c₁ * c₂ * -(c₁ + c₂)) ^ 2) * δ ^ 6 := by
    rw [splitCubic_Δ, he12, he23, he31]; simp only [map_mul, map_pow, map_neg, map_add, C_ofNat]
    ring
  have hcoeffΔ : 16 * (c₁ * c₂ * -(c₁ + c₂)) ^ 2 ≠ 0 :=
    mul_ne_zero h16 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hc1 hc2) (neg_ne_zero.mpr hc12)))
  have hWΔ_ne : W.Δ ≠ 0 := hWΔ ▸ mul_ne_zero (C_ne_zero.mpr hcoeffΔ) (pow_ne_zero 6 hδ0)
  have hvΔ : (pencilValuationTriple W m (v : OnePoint F)).2.2 = 6 := by
    rw [pencilValuationTriple_coe_snd_snd m v hWΔ_ne, hWΔ,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hcoeffΔ) (pow_ne_zero 6 hδ0)),
      Polynomial.rootMultiplicity_C, zero_add]
    have hpow (k : ℕ) : (δ ^ k).rootMultiplicity v = k * δ.rootMultiplicity v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hδ0) hδ0), ih]
        ring
    rw [hpow 6, hrm]
  have hdvd_δ : (X - C v) ∣ δ := by
    simpa using (Polynomial.le_rootMultiplicity_iff hδ0).mp (by omega : 1 ≤ δ.rootMultiplicity v)
  have hv4 : 2 ≤ (pencilValuationTriple W m (v : OnePoint F)).1 := by
    by_cases hc4 : W.c₄ = 0
    · rw [pencilValuationTriple_def, localChartModel_coe, shiftPencil_c₄, hc4, zero_comp,
        ordZeroOr_zero]; dsimp only; decide
    · rw [pencilValuationTriple_coe_fst m v hc4, Polynomial.le_rootMultiplicity_iff hc4]
      have hc4_eq : W.c₄ = C (16 * (c₁ ^ 2 + c₂ ^ 2 + c₁ * c₂)) * δ ^ 2 := by
        have h32 : e₃ - e₂ = -(C c₂ * δ) := by rw [← he23]; ring
        rw [splitCubic_c₄, he12, he23, h32]; simp only [map_mul, map_add, map_pow, C_ofNat]; ring
      rw [hc4_eq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd_δ 2) _
  have hv6 : 3 ≤ (pencilValuationTriple W m (v : OnePoint F)).2.1 := by
    by_cases hc6 : W.c₆ = 0
    · rw [pencilValuationTriple_def, localChartModel_coe, shiftPencil_c₆, hc6, zero_comp,
        ordZeroOr_zero]; dsimp only; decide
    · rw [pencilValuationTriple_coe_snd_fst m v hc6, Polynomial.le_rootMultiplicity_iff hc6]
      have hc6_eq : W.c₆ =
          C (32 * (2 * c₁ + c₂) * (c₂ - c₁) * (-c₁ - 2 * c₂)) * δ ^ 3 := by
        have f1 : 2 * e₁ - e₂ - e₃ = C (2 * c₁ + c₂) * δ := by
          rw [show 2 * e₁ - e₂ - e₃ = 2 * (e₁ - e₂) + (e₂ - e₃) by ring, he12, he23, map_add,
            map_mul, C_ofNat]; ring
        have f2 : 2 * e₂ - e₃ - e₁ = C (c₂ - c₁) * δ := by
          rw [show 2 * e₂ - e₃ - e₁ = (e₂ - e₃) - (e₁ - e₂) by ring, he12, he23, map_sub]; ring
        have f3 : 2 * e₃ - e₁ - e₂ = C (-c₁ - 2 * c₂) * δ := by
          rw [show 2 * e₃ - e₁ - e₂ = -(e₁ - e₂) - 2 * (e₂ - e₃) by ring, he12, he23, map_sub,
            map_neg, map_mul, C_ofNat]; ring
        rw [splitCubic_c₆, f1, f2, f3]; simp only [map_mul, C_ofNat]; ring
      rw [hc6_eq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd_δ 3) _
  exact ⟨hv4, hv6, hvΔ⟩

/-- Additive $\mathrm{I}_0^*$ criterion for an isotrivial twist `splitCubic e₁ e₂ e₃` where
`e₁ - e₂ = C c₁ * δ` and `e₂ - e₃ = C c₂ * δ` (`c₁, c₂, c₁ + c₂ ≠ 0`) at any simple root `v : F`
of `δ` in characteristic different from `2`. -/
theorem kodairaSymbol_splitCubic_IStar_zero {e₁ e₂ e₃ δ : F[X]} (m : ℕ) {c₁ c₂ v : F}
    (h2 : (2 : F) ≠ 0) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hc12 : c₁ + c₂ ≠ 0)
    (he12 : e₁ - e₂ = C c₁ * δ) (he23 : e₂ - e₃ = C c₂ * δ) (hrm : δ.rootMultiplicity v = 1) :
    kodairaSymbol (splitCubic e₁ e₂ e₃) m (v : OnePoint F) = .IStar 0 := by
  obtain ⟨hv4, hv6, hvΔ⟩ := splitCubic_IStar_zero_valuations m h2 hc1 hc2 hc12 he12 he23 hrm
  exact kodairaSymbol_eq_IStar_zero_of_valuations hv4 hv6 hvΔ

/-- Local minimality of an isotrivial twist `splitCubic e₁ e₂ e₃` at any simple root `v : F` of `δ`
where `e₁ - e₂ = C c₁ * δ` and `e₂ - e₃ = C c₂ * δ` (`c₁, c₂, c₁ + c₂ ≠ 0`, `(2 : F) ≠ 0`). -/
lemma isPencilMinimalAt_splitCubic_IStar_zero {e₁ e₂ e₃ δ : F[X]} (m : ℕ) {c₁ c₂ v : F}
    (h2 : (2 : F) ≠ 0) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) (hc12 : c₁ + c₂ ≠ 0)
    (he12 : e₁ - e₂ = C c₁ * δ) (he23 : e₂ - e₃ = C c₂ * δ) (hrm : δ.rootMultiplicity v = 1) :
    IsPencilMinimalAt (splitCubic e₁ e₂ e₃) m (v : OnePoint F) := by
  obtain ⟨_, _, hvΔ⟩ := splitCubic_IStar_zero_valuations m h2 hc1 hc2 hc12 he12 he23 hrm
  exact isPencilMinimalAt_of_valuation_Δ_lt (by omega)

end SplitCubicKodairaCriteria

/-! ### Bad places, singular fibre multiset, and Oguiso's Euler characteristic formula -/

section OguisoEulerCharacteristic
variable {F : Type*} [Field F]

/-- Finite set of bad places `z : OnePoint F` of a level-`m` polynomial Weierstrass pencil
`W : WeierstrassCurve F[X]`, consisting of `(v : OnePoint F)` for `v ∈ W.Δ.roots` (empty when
`W.Δ = 0`) together with `∞` whenever `kodairaSymbol W m ∞ ≠ .I 0`. -/
@[expose] noncomputable def badPlaces (W : WeierstrassCurve F[X]) (m : ℕ) :
    Finset (OnePoint F) := by
  classical exact (W.Δ.roots.toFinset.map ⟨OnePoint.some, OnePoint.coe_injective⟩) ∪
    (if kodairaSymbol W m ∞ = .I 0 then ∅ else {∞})

/-- Definitional unfolding of `badPlaces W m`. -/
lemma badPlaces_def (W : WeierstrassCurve F[X]) (m : ℕ) :
    badPlaces W m = by
      classical exact (W.Δ.roots.toFinset.map ⟨OnePoint.some, OnePoint.coe_injective⟩) ∪
        (if kodairaSymbol W m ∞ = .I 0 then ∅ else {∞}) := rfl

/-- When `W.Δ ≠ 0`, a finite place `(v : OnePoint F)` lies in `badPlaces W m` if and only if
`W.Δ.eval v = 0`. -/
@[simp, grind =] lemma coe_mem_badPlaces_iff {W : WeierstrassCurve F[X]} (m : ℕ) {v : F}
    (hΔ : W.Δ ≠ 0) : (v : OnePoint F) ∈ badPlaces W m ↔ W.Δ.eval v = 0 := by
  classical rw [badPlaces_def]; split_ifs <;> simp [Polynomial.mem_roots hΔ]

/-- The place `∞` lies in `badPlaces W m` if and only if `kodairaSymbol W m ∞ ≠ .I 0`. -/
@[simp, grind =] lemma infty_mem_badPlaces_iff (W : WeierstrassCurve F[X]) (m : ℕ) :
    ∞ ∈ badPlaces W m ↔ kodairaSymbol W m ∞ ≠ .I 0 := by
  classical rw [badPlaces_def]; split_ifs with h0 <;> simp [h0]

/-- When `W.Δ ≠ 0`, a place `z : OnePoint F` lies in `badPlaces W m` if and only if
`IsSingular (kodairaSymbol W m z)`. -/
lemma mem_badPlaces_iff_isSingular {W : WeierstrassCurve F[X]} {m : ℕ} (hΔ : W.Δ ≠ 0)
    (z : OnePoint F) : z ∈ badPlaces W m ↔ IsSingular (kodairaSymbol W m z) := by
  induction z using OnePoint.rec with
  | infty => rw [infty_mem_badPlaces_iff, isSingular_iff]
  | coe v =>
    rw [coe_mem_badPlaces_iff m hΔ, isSingular_iff, ne_eq, kodairaSymbol_coe_eq_I_zero_iff,
      not_not]

/-- Multiset of singular `TauCeti.ReductionSymbol`s of a level-`m` polynomial Weierstrass pencil
`W : WeierstrassCurve F[X]` across `badPlaces W m`. -/
@[expose] noncomputable def singularFibreMultiset (W : WeierstrassCurve F[X]) (m : ℕ) :
    Multiset TauCeti.ReductionSymbol :=
  (badPlaces W m).val.map (kodairaSymbol W m)

/-- Definitional unfolding of `singularFibreMultiset W m`. -/
lemma singularFibreMultiset_def (W : WeierstrassCurve F[X]) (m : ℕ) :
    singularFibreMultiset W m = (badPlaces W m).val.map (kodairaSymbol W m) := rfl

/-- The cardinality of `singularFibreMultiset W m` equals `(badPlaces W m).card`. -/
@[simp, grind =] lemma card_singularFibreMultiset (W : WeierstrassCurve F[X]) (m : ℕ) :
    Multiset.card (singularFibreMultiset W m) = (badPlaces W m).card := by
  simp [singularFibreMultiset_def]

/-- A symbol `s` lies in `singularFibreMultiset W m` if and only if it arises as
`kodairaSymbol W m z` for some `z ∈ badPlaces W m`. -/
@[grind =] lemma mem_singularFibreMultiset_iff {W : WeierstrassCurve F[X]} {m : ℕ}
    {s : TauCeti.ReductionSymbol} :
    s ∈ singularFibreMultiset W m ↔ ∃ z ∈ badPlaces W m, kodairaSymbol W m z = s := by
  simp [singularFibreMultiset_def]

/-- Oguiso's Euler characteristic formula for globally minimal polynomial Weierstrass pencils: over
a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, if `IsGloballyMinimalPencil W m` and `W.Δ.Splits`,
then `∑ z ∈ badPlaces W m, eulerNumber (kodairaSymbol W m z) = 12 * m`. -/
theorem sum_eulerNumber_eq_twelve_mul {W : WeierstrassCurve F[X]} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hmin : IsGloballyMinimalPencil W m) (hsplits : W.Δ.Splits) :
    (∑ z ∈ badPlaces W m, eulerNumber (kodairaSymbol W m z)) = 12 * m := by
  classical
  have hΔ := hmin.Δ_ne_zero
  have hb := hmin.hasPencilDegreeBound
  have heul (z : OnePoint F) :
      eulerNumber (kodairaSymbol W m z) = (pencilValuationTriple W m z).2.2 :=
    (matchesValuationTriple_kodairaSymbol h2 h3 hΔ hb
      (hmin.isPencilMinimalAt z)).snd_snd_eq_eulerNumber.symm
  set finSet : Finset (OnePoint F) :=
    W.Δ.roots.toFinset.map ⟨OnePoint.some, OnePoint.coe_injective⟩
  set infSet : Finset (OnePoint F) := if kodairaSymbol W m ∞ = .I 0 then ∅ else {∞}
  have hdisj : Disjoint finSet infSet := by
    rw [Finset.disjoint_left]; intro z hzfin hzinf
    rcases Finset.mem_map.mp hzfin with ⟨v, _, rfl⟩
    dsimp only [infSet] at hzinf; split_ifs at hzinf <;> simp at hzinf
  rw [show badPlaces W m = finSet ∪ infSet by rw [badPlaces_def], Finset.sum_union hdisj]
  have hfin_sum : (∑ z ∈ finSet, eulerNumber (kodairaSymbol W m z)) = W.Δ.natDegree := by
    rw [Finset.sum_map]
    calc
      (∑ v ∈ W.Δ.roots.toFinset, eulerNumber (kodairaSymbol W m (v : OnePoint F)))
        = ∑ v ∈ W.Δ.roots.toFinset, W.Δ.rootMultiplicity v := Finset.sum_congr rfl fun v _ ↦ by
            rw [heul (v : OnePoint F), pencilValuationTriple_coe_snd_snd m v hΔ]
      _ = ∑ v ∈ W.Δ.roots.toFinset, W.Δ.roots.count v :=
            Finset.sum_congr rfl fun v _ ↦ (Polynomial.count_roots W.Δ).symm
      _ = W.Δ.natDegree := by rw [Multiset.toFinset_sum_count_eq, hsplits.natDegree_eq_card_roots]
  have hinf_sum : (∑ z ∈ infSet, eulerNumber (kodairaSymbol W m z)) = 12 * m - W.Δ.natDegree := by
    dsimp only [infSet]; split_ifs with h0
    · simp [(kodairaSymbol_infty_eq_I_zero_iff hb hΔ).mp h0]
    · simp only [Finset.sum_singleton, heul ∞, pencilValuationTriple_infty_snd_snd hb hΔ]
  have hle := hb.natDegree_Δ_le
  rw [hfin_sum, hinf_sum]; omega

/-- Over an algebraically closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every globally
minimal level-`m` polynomial Weierstrass pencil satisfies
`∑ z ∈ badPlaces W m, eulerNumber (kodairaSymbol W m z) = 12 * m`. -/
theorem sum_eulerNumber_eq_twelve_mul_of_isAlgClosed [IsAlgClosed F]
    {W : WeierstrassCurve F[X]} {m : ℕ} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hmin : IsGloballyMinimalPencil W m) :
    (∑ z ∈ badPlaces W m, eulerNumber (kodairaSymbol W m z)) = 12 * m :=
  sum_eulerNumber_eq_twelve_mul h2 h3 hmin (IsAlgClosed.splits W.Δ)

/-- Multiset Oguiso Euler characteristic identity: under `(2 : F) ≠ 0`, `(3 : F) ≠ 0`,
`IsGloballyMinimalPencil W m`, and `W.Δ.Splits`, the `totalEulerNumber` of
`singularFibreMultiset W m` equals `12 * m`. -/
theorem totalEulerNumber_singularFibreMultiset {W : WeierstrassCurve F[X]} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hmin : IsGloballyMinimalPencil W m) (hsplits : W.Δ.Splits) :
    totalEulerNumber (singularFibreMultiset W m) = 12 * m := by
  rw [totalEulerNumber_def, singularFibreMultiset_def, Multiset.map_map]
  exact sum_eulerNumber_eq_twelve_mul h2 h3 hmin hsplits

/-- A globally minimal level-`1` polynomial Weierstrass pencil in characteristic `∉ {2, 3}` whose
discriminant splits and whose singular fibre multiset has `totalRootLatticeRank ≤ 8` yields a
`PaperLib.ReductionSymbol.IsRationalSurfaceConfig`. -/
theorem isRationalSurfaceConfig_singularFibreMultiset_of_level_one {W : WeierstrassCurve F[X]}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hmin : IsGloballyMinimalPencil W 1)
    (hsplits : W.Δ.Splits)
    (hrank : totalRootLatticeRank (singularFibreMultiset W 1) ≤ 8) :
    IsRationalSurfaceConfig (singularFibreMultiset W 1) := by
  rw [isRationalSurfaceConfig_iff]
  exact ⟨by simpa using totalEulerNumber_singularFibreMultiset h2 h3 hmin hsplits, hrank⟩

/-- A globally minimal level-`2` polynomial Weierstrass pencil in characteristic `∉ {2, 3}` whose
discriminant splits and whose singular fibre multiset has `totalRootLatticeRank ≤ 18` yields a
`PaperLib.ReductionSymbol.IsK3SurfaceConfig`. -/
theorem isK3SurfaceConfig_singularFibreMultiset_of_level_two {W : WeierstrassCurve F[X]}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hmin : IsGloballyMinimalPencil W 2)
    (hsplits : W.Δ.Splits)
    (hrank : totalRootLatticeRank (singularFibreMultiset W 2) ≤ 18) :
    IsK3SurfaceConfig (singularFibreMultiset W 2) := by
  rw [isK3SurfaceConfig_iff]
  exact ⟨by simpa using totalEulerNumber_singularFibreMultiset h2 h3 hmin hsplits, hrank⟩

/-- Under `(2 : F) ≠ 0`, `(3 : F) ≠ 0`, `IsGloballyMinimalPencil W m`, and `W.Δ.Splits`, the sum
of local Euler numbers equals `24` (K3 surface Euler number) if and only if `m = 2`. -/
theorem sum_eulerNumber_eq_twenty_four_iff {W : WeierstrassCurve F[X]} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hmin : IsGloballyMinimalPencil W m) (hsplits : W.Δ.Splits) :
    (∑ z ∈ badPlaces W m, eulerNumber (kodairaSymbol W m z)) = 24 ↔ m = 2 := by
  rw [sum_eulerNumber_eq_twelve_mul h2 h3 hmin hsplits]; omega

/-- A globally minimal level-`2 * k` polynomial Weierstrass pencil in characteristic `∉ {2, 3}`
whose discriminant splits has total singular Euler characteristic `24 * k`. -/
theorem sum_eulerNumber_level_two_mul {W : WeierstrassCurve F[X]} (k : ℕ)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hmin : IsGloballyMinimalPencil W (2 * k)) (hsplits : W.Δ.Splits) :
    (∑ z ∈ badPlaces W (2 * k), eulerNumber (kodairaSymbol W (2 * k) z)) = 24 * k := by
  rw [sum_eulerNumber_eq_twelve_mul h2 h3 hmin hsplits]; ring

end OguisoEulerCharacteristic

/-! ### Non-vacuity and non-tautology witnesses over `ℚ` -/

section MinimalityWitnesses

private noncomputable def legendrePencilRat : WeierstrassCurve ℚ[X] := splitCubic 0 1 X

private noncomputable def nonMinimalWitnessRat : WeierstrassCurve ℚ[X] := ⟨0, 0, 0, 0, X ^ 6⟩

private lemma hasPencilDegreeBound_legendrePencilRat :
    HasPencilDegreeBound legendrePencilRat 1 :=
  hasPencilDegreeBound_splitCubic (by simp) (by rw [natDegree_one]; omega)
    (natDegree_X_le.trans (by decide))

private lemma isGloballyMinimalPencil_legendrePencilRat :
    IsGloballyMinimalPencil legendrePencilRat 1 := by
  have hΔ_eq : legendrePencilRat.Δ = C 16 * (X * (X - 1)) ^ 2 := by
    rw [legendrePencilRat, splitCubic_Δ]; simp only [C_ofNat]; ring
  have hΔ_ne : legendrePencilRat.Δ ≠ 0 := hΔ_eq ▸ mul_ne_zero (C_ne_zero.mpr (by norm_num))
    (pow_ne_zero 2 (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)))
  refine ⟨hΔ_ne, hasPencilDegreeBound_legendrePencilRat, fun z ↦ ?_⟩
  induction z using OnePoint.rec with
  | infty =>
    apply isPencilMinimalAt_of_valuation_Δ_lt
    have hexp : legendrePencilRat.Δ = C 16 * X ^ 4 - C 32 * X ^ 3 + C 16 * X ^ 2 := by
      rw [hΔ_eq]; simp only [C_ofNat]; ring
    have hdeg_ge : 4 ≤ legendrePencilRat.Δ.natDegree := le_natDegree_of_ne_zero
      (by rw [hexp, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]; norm_num)
    rw [pencilValuationTriple_infty_snd_snd hasPencilDegreeBound_legendrePencilRat hΔ_ne]; omega
  | coe v =>
    by_cases hv0 : v = 0
    · subst hv0; exact isPencilMinimalAt_coe_of_c₄_ne_zero 1 (by
        rw [legendrePencilRat, splitCubic_c₄]; norm_num)
    · by_cases hv1 : v = 1
      · subst hv1; exact isPencilMinimalAt_coe_of_c₄_ne_zero 1 (by
          rw [legendrePencilRat, splitCubic_c₄]; norm_num)
      · apply isPencilMinimalAt_of_valuation_Δ_lt
        rw [pencilValuationTriple_coe_snd_snd 1 v hΔ_ne,
          Polynomial.rootMultiplicity_eq_zero (by
            rw [Polynomial.IsRoot.def, hΔ_eq]
            simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
            exact mul_ne_zero (by norm_num)
              (pow_ne_zero 2 (mul_ne_zero hv0 (sub_ne_zero.mpr hv1))))]; decide

private lemma not_isPencilMinimalAt_nonMinimalWitnessRat :
    ¬ IsPencilMinimalAt nonMinimalWitnessRat 1 ((0 : ℚ) : OnePoint ℚ) := by
  have hnf : nonMinimalWitnessRat.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have hc4 : nonMinimalWitnessRat.c₄ = 0 := by rw [c₄_of_isCharNeTwoNF]; simp [nonMinimalWitnessRat]
  have hc6 : nonMinimalWitnessRat.c₆ = C (-864 : ℚ) * X ^ 6 := by
    rw [c₆_of_isCharNeTwoNF]; simp only [nonMinimalWitnessRat, C_neg, C_ofNat]; ring
  have hΔ : nonMinimalWitnessRat.Δ = C (-432 : ℚ) * X ^ 12 := by
    rw [Δ_of_isCharNeTwoNF]; simp only [nonMinimalWitnessRat, C_neg, C_ofNat]; ring
  have hc6_ne : nonMinimalWitnessRat.c₆ ≠ 0 :=
    hc6 ▸ mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero 6 X_ne_zero)
  have hΔ_ne : nonMinimalWitnessRat.Δ ≠ 0 :=
    hΔ ▸ mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero 12 X_ne_zero)
  have hrm_pow (c : ℚ) (hc : c ≠ 0) (k : ℕ) :
      (C c * (X : ℚ[X]) ^ k).rootMultiplicity 0 = k := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero k X_ne_zero)),
      Polynomial.rootMultiplicity_C, zero_add,
      show (X : ℚ[X]) ^ k = (X - C (0 : ℚ)) ^ k by simp, Polynomial.rootMultiplicity_X_sub_C_pow]
  rw [isPencilMinimalAt_iff]
  have hv1 : (pencilValuationTriple nonMinimalWitnessRat 1 ((0 : ℚ) : OnePoint ℚ)).1 = 4 := by
    rw [pencilValuationTriple_def, localChartModel_coe, shiftPencil_c₄, hc4, zero_comp,
      ordZeroOr_zero]
  have hv2 : (pencilValuationTriple nonMinimalWitnessRat 1 ((0 : ℚ) : OnePoint ℚ)).2.1 = 6 := by
    rw [pencilValuationTriple_coe_snd_fst 1 0 hc6_ne, hc6, hrm_pow (-864) (by norm_num) 6]
  have hv3 : (pencilValuationTriple nonMinimalWitnessRat 1 ((0 : ℚ) : OnePoint ℚ)).2.2 = 12 := by
    rw [pencilValuationTriple_coe_snd_snd 1 0 hΔ_ne, hΔ, hrm_pow (-432) (by norm_num) 12]
  rw [hv1, hv2, hv3]; omega

/-- Positive non-vacuity witness for `PaperLib.WeierstrassCurve.IsPencilMinimalAt` over `ℚ[X]`:
the Legendre pencil `splitCubic 0 1 X` is minimal of level `1` at `((0 : ℚ) : OnePoint ℚ)`. -/
theorem exists_isPencilMinimalAt :
    ∃ W : WeierstrassCurve ℚ[X], IsPencilMinimalAt W 1 ((0 : ℚ) : OnePoint ℚ) :=
  ⟨legendrePencilRat,
    isGloballyMinimalPencil_legendrePencilRat.isPencilMinimalAt ((0 : ℚ) : OnePoint ℚ)⟩

/-- Negative non-tautology witness for `PaperLib.WeierstrassCurve.IsPencilMinimalAt` over `ℚ[X]`:
the model `⟨0, 0, 0, 0, X ^ 6⟩` fails minimality at `((0 : ℚ) : OnePoint ℚ)`. -/
theorem exists_not_isPencilMinimalAt :
    ∃ W : WeierstrassCurve ℚ[X], ¬ IsPencilMinimalAt W 1 ((0 : ℚ) : OnePoint ℚ) :=
  ⟨nonMinimalWitnessRat, not_isPencilMinimalAt_nonMinimalWitnessRat⟩

/-- Positive non-vacuity witness for `PaperLib.WeierstrassCurve.IsGloballyMinimalPencil` over
`ℚ[X]`: the Legendre pencil `splitCubic 0 1 X` is globally minimal of level `1`. -/
theorem exists_isGloballyMinimalPencil :
    ∃ W : WeierstrassCurve ℚ[X], IsGloballyMinimalPencil W 1 :=
  ⟨legendrePencilRat, isGloballyMinimalPencil_legendrePencilRat⟩

/-- Negative non-tautology witness for `PaperLib.WeierstrassCurve.IsGloballyMinimalPencil` over
`ℚ[X]`: the model `⟨0, 0, 0, 0, X ^ 6⟩` is not globally minimal of level `1`. -/
theorem exists_not_isGloballyMinimalPencil :
    ∃ W : WeierstrassCurve ℚ[X], ¬ IsGloballyMinimalPencil W 1 :=
  ⟨nonMinimalWitnessRat,
    fun h ↦
      not_isPencilMinimalAt_nonMinimalWitnessRat (h.isPencilMinimalAt ((0 : ℚ) : OnePoint ℚ))⟩

end MinimalityWitnesses

end PaperLib.WeierstrassCurve

end
