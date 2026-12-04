module

public import PaperLib.Optimization.BranchFlow.PiSection

/-!
# Complex BIM and BFM Relaxations, Linking Equalities, and Conic Slack Bounds

Lifted total-current linking expressions, conic and $2 \times 2$ Hermitian semidefinite
characterizations, exact second-order cone slack conservation, and implied series-current bounds
for complex bus-injection model (BIM) and branch-flow model (BFM) relaxations on $\Pi$-section
AC power networks:

1. **Lifted total currents and BIM/BFM linking maps**:
   `Optimization.liftedTotalCurrentExprFrom`, `Optimization.liftedTotalCurrentExprTo`,
   `Optimization.bimSeriesPowerFrom`, `Optimization.bimSeriesPowerTo`,
   `Optimization.bimTotalPowerFrom`, `Optimization.bimTotalPowerTo`,
   `Optimization.bimToBfmSeriesCurrent`, `Optimization.bfmToBimCrossProduct`, and
   `Optimization.bfmToBimMatrix`, together with cleared-denominator and rank-one identities.
2. **Branch relaxation predicates, conic equivalences, and joint convexity**:
   `Optimization.IsPiBranchBIMRelaxed`, `Optimization.IsPiBranchBFMRelaxed`,
   `Optimization.IsPiBranchTotalCurrentBounded`, `Optimization.IsPiBranchAngleBounded`,
   `Optimization.IsPiParallelConsistent`, `Optimization.IsPiGraphSupported`,
   rotated second-order cone and $2 \times 2$ Hermitian PSD equivalences
   (`Optimization.isPiBranchBIMRelaxed_iff_rotatedSOCP`,
   `Optimization.isPiBranchBIMRelaxed_iff_posSemidef`,
   `Optimization.isPiBranchBFMRelaxed_iff_rotatedSOCP`), and joint convexity
   (`Optimization.convex_isPiBranchBIMRelaxed`, `Optimization.convex_isPiBranchBFMRelaxed`).
3. **Exact SOCP slack conservation and series-current bounds**:
   rotated-cone slack conservation (`Optimization.wDiag_mul_liftedTotalCurrentExprFrom_sub_normSq`,
   `Optimization.wDiag_mul_liftedTotalCurrentExprTo_sub_normSq`) and total-current dominance
   over implied series-current limits in both BFM and BIM
   (`Optimization.lSeries_le_piSeriesCurrentMax_sq_of_totalCurrentBounds`,
   `Optimization.bimToBfmSeriesCurrent_le_piSeriesCurrentMax_sq_of_totalCurrentBounds`).

## Main declarations

- `Optimization.liftedTotalCurrentExprFrom`,
  `Optimization.normSq_tap_mul_liftedTotalCurrentExprFrom_eq`,
  `Optimization.liftedTotalCurrentExprTo`, `Optimization.bimSeriesPowerFrom`,
  `Optimization.bimSeriesPowerTo`, `Optimization.bimTotalPowerFrom`,
  `Optimization.bimTotalPowerTo`, `Optimization.bimToBfmSeriesCurrent`,
  `Optimization.bfmToBimCrossProduct`, `Optimization.bfmToBimMatrix`.
- `Optimization.IsPiBranchBIMRelaxed`, `Optimization.IsPiBranchBFMRelaxed`,
  `Optimization.IsPiBranchTotalCurrentBounded`, `Optimization.IsPiBranchAngleBounded`,
  `Optimization.IsPiParallelConsistent`, `Optimization.IsPiGraphSupported`,
  `Optimization.isPiBranchBIMRelaxed_iff_rotatedSOCP`,
  `Optimization.isPiBranchBIMRelaxed_iff_posSemidef`,
  `Optimization.isPiBranchBFMRelaxed_iff_rotatedSOCP`,
  `Optimization.convex_isPiBranchBIMRelaxed`, `Optimization.convex_isPiBranchBFMRelaxed`.
- `Optimization.wDiag_mul_liftedTotalCurrentExprFrom_sub_normSq`,
  `Optimization.wDiag_mul_liftedTotalCurrentExprTo_sub_normSq`,
  `Optimization.normSq_bfmToBimCrossProduct_slack`,
  `Optimization.lSeries_le_piSeriesCurrentMax_sq_of_totalCurrentBounds`,
  `Optimization.isPiBranchBFMRelaxed_of_bim_branch`,
  `Optimization.bimToBfmSeriesCurrent_le_piSeriesCurrentMax_sq_of_totalCurrentBounds`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Optimization

/-! ### 1. Lifted Total Current Expressions and BIM/BFM Linking Maps -/

section LinkingMaps
variable {V E : Type*}

private lemma ofReal_normSq (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
  apply Complex.ext <;> simp [Complex.normSq_apply]; ring

private lemma add_star_re (z : ℂ) : (z + star z).re = 2 * z.re := by
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring

private lemma add_star_eq_ofReal (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring

private lemma div_re_eq_star_mul_re (a b : ℂ) :
    (a / b).re = (star b * a).re / Complex.normSq b := by
  rw [Complex.div_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma mul_star_re_comm (a b : ℂ) : (b * star a).re = (star b * a).re := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma normSq_add_re (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + 2 * (a * star b).re + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma normSq_sub_re (a b : ℂ) :
    Complex.normSq (a - b) = Complex.normSq a - 2 * (a * star b).re + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma mul_star_ofReal_re (a b : ℂ) (r : ℝ) :
    (a * star (star b * (r : ℂ))).re = r * (b * a).re := by
  rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma normSq_star_mul_ofReal (b : ℂ) (r : ℝ) :
    Complex.normSq (star b * (r : ℂ)) = Complex.normSq b * r ^ 2 := by
  rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal, sq]

/-- Lifted squared sending-end total current magnitude expressed in terms of series current
`lSeries e`, series sending power `sSeriesFrom e`, and sending diagonal squared voltage
`wDiag (fromNode e)`. -/
noncomputable def liftedTotalCurrentExprFrom (yShFrom tap : E → ℂ) (wDiag : V → ℝ)
    (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) (fromNode : E → V) (e : E) : ℝ :=
  (lSeries e + 2 * (yShFrom e * sSeriesFrom e).re +
    Complex.normSq (yShFrom e) * (wDiag (fromNode e) / Complex.normSq (tap e))) /
    Complex.normSq (tap e)

theorem liftedTotalCurrentExprFrom_def (yShFrom tap : E → ℂ) (wDiag : V → ℝ)
    (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) (fromNode : E → V) :
    liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode = fun e ↦
      (lSeries e + 2 * (yShFrom e * sSeriesFrom e).re + Complex.normSq (yShFrom e) *
        (wDiag (fromNode e) / Complex.normSq (tap e))) / Complex.normSq (tap e) := rfl

@[simp, grind =] theorem liftedTotalCurrentExprFrom_apply (yShFrom tap : E → ℂ) (wDiag : V → ℝ)
    (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) (fromNode : E → V) (e : E) :
    liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e =
      (lSeries e + 2 * (yShFrom e * sSeriesFrom e).re + Complex.normSq (yShFrom e) *
        (wDiag (fromNode e) / Complex.normSq (tap e))) / Complex.normSq (tap e) := rfl

/-- Equivalent Hermitian-symmetrized form of `liftedTotalCurrentExprFrom`. -/
theorem liftedTotalCurrentExprFrom_eq_add_star (yShFrom tap : E → ℂ) (wDiag : V → ℝ)
    (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) (fromNode : E → V) (e : E) :
    liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e =
      (lSeries e + (yShFrom e * sSeriesFrom e + star (yShFrom e * sSeriesFrom e)).re +
        Complex.normSq (yShFrom e) * (wDiag (fromNode e) / Complex.normSq (tap e))) /
        Complex.normSq (tap e) := by rw [liftedTotalCurrentExprFrom_apply, add_star_re]

/-- Cleared-denominator identity for `liftedTotalCurrentExprFrom` when `tap e ≠ 0`. -/
theorem normSq_tap_mul_liftedTotalCurrentExprFrom_eq {yShFrom tap : E → ℂ} {wDiag : V → ℝ}
    {sSeriesFrom : E → ℂ} {lSeries : E → ℝ} {fromNode : E → V} {e : E} (htap : tap e ≠ 0) :
    Complex.normSq (tap e) *
        liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e =
      lSeries e + 2 * (yShFrom e * sSeriesFrom e).re +
        Complex.normSq (yShFrom e) * (wDiag (fromNode e) / Complex.normSq (tap e)) := by
  rw [liftedTotalCurrentExprFrom_apply, mul_div_cancel₀ _ (Complex.normSq_pos.mpr htap).ne']

/-- Exact rank-one voltage evaluation of `liftedTotalCurrentExprFrom`. -/
theorem liftedTotalCurrentExprFrom_liftedVoltage (fromNode toNode : E → V)
    (tap y yShFrom : E → ℂ) (u : V → ℂ) (e : E) :
    liftedTotalCurrentExprFrom yShFrom tap (liftedVoltageMagSq u)
        (piSeriesPowerFrom fromNode toNode tap y u)
        (liftedCurrentMagSq fromNode toNode tap y u) fromNode e =
      Complex.normSq (piTotalCurrentFrom fromNode toNode tap y yShFrom u e) :=
  (piLiftedTotalCurrentFrom_eq fromNode toNode tap y yShFrom u e).symm

/-- Lifted squared receiving-end total current magnitude expressed in terms of series current
`lSeries e`, series receiving power `sSeriesTo e`, and receiving diagonal squared voltage
`wDiag (toNode e)`. -/
noncomputable def liftedTotalCurrentExprTo (yShTo : E → ℂ) (wDiag : V → ℝ)
    (sSeriesTo : E → ℂ) (lSeries : E → ℝ) (toNode : E → V) (e : E) : ℝ :=
  lSeries e + 2 * (yShTo e * sSeriesTo e).re + Complex.normSq (yShTo e) * wDiag (toNode e)

theorem liftedTotalCurrentExprTo_def (yShTo : E → ℂ) (wDiag : V → ℝ)
    (sSeriesTo : E → ℂ) (lSeries : E → ℝ) (toNode : E → V) :
    liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode = fun e ↦
      lSeries e + 2 * (yShTo e * sSeriesTo e).re +
        Complex.normSq (yShTo e) * wDiag (toNode e) := rfl

@[simp, grind =] theorem liftedTotalCurrentExprTo_apply (yShTo : E → ℂ) (wDiag : V → ℝ)
    (sSeriesTo : E → ℂ) (lSeries : E → ℝ) (toNode : E → V) (e : E) :
    liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e =
      lSeries e + 2 * (yShTo e * sSeriesTo e).re +
        Complex.normSq (yShTo e) * wDiag (toNode e) := rfl

/-- Exact rank-one voltage evaluation of `liftedTotalCurrentExprTo`. -/
theorem liftedTotalCurrentExprTo_liftedVoltage (fromNode toNode : E → V)
    (tap y yShTo : E → ℂ) (u : V → ℂ) (e : E) :
    liftedTotalCurrentExprTo yShTo (liftedVoltageMagSq u)
        (piSeriesPowerTo fromNode toNode tap y u)
        (liftedCurrentMagSq fromNode toNode tap y u) toNode e =
      Complex.normSq (piTotalCurrentTo fromNode toNode tap y yShTo u e) :=
  (piLiftedTotalCurrentTo_eq fromNode toNode tap y yShTo u e).symm

/-- BIM lifted sending-end series power on branch `e`. -/
noncomputable def bimSeriesPowerFrom (y tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) : ℂ :=
  star (y e) * (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
    W (fromNode e) (toNode e) / tap e)

theorem bimSeriesPowerFrom_def (y tap : E → ℂ) (fromNode toNode : E → V) (W : V → V → ℂ) :
    bimSeriesPowerFrom y tap fromNode toNode W = fun e ↦
      star (y e) * (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
        W (fromNode e) (toNode e) / tap e) := rfl

@[simp, grind =] theorem bimSeriesPowerFrom_apply (y tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) :
    bimSeriesPowerFrom y tap fromNode toNode W e =
      star (y e) * (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
        W (fromNode e) (toNode e) / tap e) := rfl

/-- BIM lifted receiving-end series power on branch `e`. -/
noncomputable def bimSeriesPowerTo (y tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) : ℂ :=
  star (y e) * (((W (toNode e) (toNode e)).re : ℂ) - W (toNode e) (fromNode e) / star (tap e))

theorem bimSeriesPowerTo_def (y tap : E → ℂ) (fromNode toNode : E → V) (W : V → V → ℂ) :
    bimSeriesPowerTo y tap fromNode toNode W = fun e ↦
      star (y e) * (((W (toNode e) (toNode e)).re : ℂ) -
        W (toNode e) (fromNode e) / star (tap e)) := rfl

@[simp, grind =] theorem bimSeriesPowerTo_apply (y tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) :
    bimSeriesPowerTo y tap fromNode toNode W e =
      star (y e) * (((W (toNode e) (toNode e)).re : ℂ) -
        W (toNode e) (fromNode e) / star (tap e)) := rfl

/-- BIM lifted sending-end total branch power leaving `fromNode e`. -/
noncomputable def bimTotalPowerFrom (y yShFrom tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) : ℂ :=
  bimSeriesPowerFrom y tap fromNode toNode W e +
    star (yShFrom e) * (((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) : ℝ) : ℂ)

theorem bimTotalPowerFrom_def (y yShFrom tap : E → ℂ) (fromNode toNode : E → V) (W : V → V → ℂ) :
    bimTotalPowerFrom y yShFrom tap fromNode toNode W = fun e ↦
      bimSeriesPowerFrom y tap fromNode toNode W e + star (yShFrom e) *
        (((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) : ℝ) : ℂ) := rfl

@[simp, grind =] theorem bimTotalPowerFrom_apply (y yShFrom tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) :
    bimTotalPowerFrom y yShFrom tap fromNode toNode W e =
      bimSeriesPowerFrom y tap fromNode toNode W e + star (yShFrom e) *
        (((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) : ℝ) : ℂ) := rfl

/-- BIM lifted receiving-end total branch power leaving `toNode e`. -/
noncomputable def bimTotalPowerTo (y yShTo tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) : ℂ :=
  bimSeriesPowerTo y tap fromNode toNode W e + star (yShTo e) * ((W (toNode e) (toNode e)).re : ℂ)

theorem bimTotalPowerTo_def (y yShTo tap : E → ℂ) (fromNode toNode : E → V) (W : V → V → ℂ) :
    bimTotalPowerTo y yShTo tap fromNode toNode W = fun e ↦
      bimSeriesPowerTo y tap fromNode toNode W e +
        star (yShTo e) * ((W (toNode e) (toNode e)).re : ℂ) := rfl

@[simp, grind =] theorem bimTotalPowerTo_apply (y yShTo tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) :
    bimTotalPowerTo y yShTo tap fromNode toNode W e =
      bimSeriesPowerTo y tap fromNode toNode W e +
        star (yShTo e) * ((W (toNode e) (toNode e)).re : ℂ) := rfl

/-- BIM-to-BFM linking map for squared series branch current magnitude on branch `e`. -/
noncomputable def bimToBfmSeriesCurrent (y tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) : ℝ :=
  Complex.normSq (y e) *
    ((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) -
      (star (tap e) * W (fromNode e) (toNode e)).re / Complex.normSq (tap e) -
      (tap e * W (toNode e) (fromNode e)).re / Complex.normSq (tap e) +
      (W (toNode e) (toNode e)).re)

theorem bimToBfmSeriesCurrent_def (y tap : E → ℂ) (fromNode toNode : E → V) (W : V → V → ℂ) :
    bimToBfmSeriesCurrent y tap fromNode toNode W = fun e ↦ Complex.normSq (y e) *
      ((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) -
        (star (tap e) * W (fromNode e) (toNode e)).re / Complex.normSq (tap e) -
        (tap e * W (toNode e) (fromNode e)).re / Complex.normSq (tap e) +
        (W (toNode e) (toNode e)).re) := rfl

@[simp, grind =] theorem bimToBfmSeriesCurrent_apply (y tap : E → ℂ) (fromNode toNode : E → V)
    (W : V → V → ℂ) (e : E) :
    bimToBfmSeriesCurrent y tap fromNode toNode W e = Complex.normSq (y e) *
      ((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) -
        (star (tap e) * W (fromNode e) (toNode e)).re / Complex.normSq (tap e) -
        (tap e * W (toNode e) (fromNode e)).re / Complex.normSq (tap e) +
        (W (toNode e) (toNode e)).re) := rfl

/-- Simplified formula for `bimToBfmSeriesCurrent` when `W` is Hermitian on
`(fromNode e, toNode e)`. -/
theorem bimToBfmSeriesCurrent_eq_of_hermitian {y tap : E → ℂ} {fromNode toNode : E → V}
    {W : V → V → ℂ} {e : E} (hW : W (toNode e) (fromNode e) = star (W (fromNode e) (toNode e))) :
    bimToBfmSeriesCurrent y tap fromNode toNode W e =
      Complex.normSq (y e) *
        ((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) -
          2 * (W (fromNode e) (toNode e) / tap e).re + (W (toNode e) (toNode e)).re) := by
  rw [bimToBfmSeriesCurrent_apply, hW, mul_star_re_comm, div_re_eq_star_mul_re]; ring

/-- Rank-one voltage evaluation of `bimToBfmSeriesCurrent` recovers `liftedCurrentMagSq`. -/
theorem bimToBfmSeriesCurrent_liftedVoltage (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    bimToBfmSeriesCurrent y tap fromNode toNode (liftedVoltagePair u) e =
      liftedCurrentMagSq fromNode toNode tap y u e := by
  rw [bimToBfmSeriesCurrent_eq_of_hermitian (liftedVoltagePair_conj_symm u _ _).symm,
    liftedCurrentMagSq_apply, piSeriesCurrentFrom_apply, Complex.normSq_mul, normSq_sub_re,
    Complex.normSq_div, liftedVoltagePair_self, liftedVoltagePair_self,
    Complex.ofReal_re, Complex.ofReal_re, liftedVoltageMagSq_apply, liftedVoltageMagSq_apply]
  have hcross : ((u (fromNode e) / tap e) * star (u (toNode e))).re =
      (liftedVoltagePair u (fromNode e) (toNode e) / tap e).re := by
    rw [liftedVoltagePair_apply, div_mul_eq_mul_div]
  rw [hcross]

/-- BFM-to-BIM linking map recovering the lifted off-diagonal voltage product `W (fromNode e)
(toNode e)` from `wDiag (fromNode e)` and `sSeriesFrom e`. -/
noncomputable def bfmToBimCrossProduct (z tap : E → ℂ) (fromNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) (e : E) : ℂ :=
  tap e * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) -
    star (z e) * tap e * sSeriesFrom e

theorem bfmToBimCrossProduct_def (z tap : E → ℂ) (fromNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) :
    bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom = fun e ↦
      tap e * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) -
        star (z e) * tap e * sSeriesFrom e := rfl

@[simp, grind =] theorem bfmToBimCrossProduct_apply (z tap : E → ℂ) (fromNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) (e : E) :
    bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e =
      tap e * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ) -
        star (z e) * tap e * sSeriesFrom e := rfl

/-- Applying `bfmToBimCrossProduct` to the BIM series power recovers `W (fromNode e) (toNode e)`. -/
theorem bfmToBimCrossProduct_bimSeriesPowerFrom {y z tap : E → ℂ} {fromNode toNode : E → V}
    {W : V → V → ℂ} {e : E} (htap : tap e ≠ 0) (hyz : y e * z e = 1) :
    bfmToBimCrossProduct z tap fromNode (fun v ↦ (W v v).re)
        (bimSeriesPowerFrom y tap fromNode toNode W) e = W (fromNode e) (toNode e) := by
  rw [bfmToBimCrossProduct_apply, bimSeriesPowerFrom_apply, Complex.ofReal_div]
  have hzy : star (z e) * star (y e) = 1 := by rw [← star_mul, hyz, star_one]
  calc
    tap e * (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ)) -
        star (z e) * tap e * (star (y e) *
          (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
            W (fromNode e) (toNode e) / tap e))
      = tap e * (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ)) -
          (star (z e) * star (y e)) * tap e *
            (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
              W (fromNode e) (toNode e) / tap e) := by ring
    _ = tap e * (W (fromNode e) (toNode e) / tap e) := by rw [hzy]; ring
    _ = W (fromNode e) (toNode e) := mul_div_cancel₀ _ htap

/-- Substituting `bfmToBimCrossProduct` into `bimSeriesPowerFrom` recovers `sSeriesFrom e`. -/
theorem bimSeriesPowerFrom_bfmToBimCrossProduct {y z tap : E → ℂ} {fromNode toNode : E → V}
    {W : V → V → ℂ} {wDiag : V → ℝ} {sSeriesFrom : E → ℂ} {e : E}
    (htap : tap e ≠ 0) (hyz : y e * z e = 1)
    (hwFrom : (W (fromNode e) (fromNode e)).re = wDiag (fromNode e))
    (hW : W (fromNode e) (toNode e) = bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e) :
    bimSeriesPowerFrom y tap fromNode toNode W e = sSeriesFrom e := by
  rw [bimSeriesPowerFrom_apply, hwFrom, hW, bfmToBimCrossProduct_apply, Complex.ofReal_div]
  have hyz' : star (y e) * star (z e) = 1 := by
    rw [← star_mul, mul_comm (z e) (y e), hyz, star_one]
  have hdiv :
      (tap e * ((wDiag (fromNode e) : ℂ) / (Complex.normSq (tap e) : ℂ)) -
        star (z e) * tap e * sSeriesFrom e) / tap e =
      (wDiag (fromNode e) : ℂ) / (Complex.normSq (tap e) : ℂ) -
        star (z e) * sSeriesFrom e := by
    rw [sub_div, mul_div_cancel_left₀ _ htap, mul_comm (star (z e)) (tap e), mul_assoc,
      mul_div_cancel_left₀ _ htap]
  rw [hdiv]
  calc
    star (y e) * (((wDiag (fromNode e) : ℂ) / (Complex.normSq (tap e) : ℂ)) -
        ((wDiag (fromNode e) : ℂ) / (Complex.normSq (tap e) : ℂ) - star (z e) * sSeriesFrom e))
      = (star (y e) * star (z e)) * sSeriesFrom e := by ring
    _ = sSeriesFrom e := by rw [hyz', one_mul]

/-- In BIM, receiving-end series power satisfies the exact complex loss equation
`sSeriesTo = -sSeriesFrom + z * lSeries`. -/
theorem bimSeriesPowerTo_eq_neg_add_mul {y z tap : E → ℂ} {fromNode toNode : E → V}
    {W : V → V → ℂ} {e : E} (hyz : y e * z e = 1)
    (hW : W (toNode e) (fromNode e) = star (W (fromNode e) (toNode e))) :
    bimSeriesPowerTo y tap fromNode toNode W e =
      -bimSeriesPowerFrom y tap fromNode toNode W e +
        z e * (bimToBfmSeriesCurrent y tap fromNode toNode W e : ℂ) := by
  rw [bimToBfmSeriesCurrent_eq_of_hermitian hW, bimSeriesPowerTo_apply, bimSeriesPowerFrom_apply]
  have hzy : z e * (Complex.normSq (y e) : ℂ) = star (y e) := by
    rw [ofReal_normSq, ← mul_assoc, mul_comm (z e) (y e), hyz, one_mul]
  have hsum : W (fromNode e) (toNode e) / tap e + W (toNode e) (fromNode e) / star (tap e) =
      (2 : ℂ) * ((W (fromNode e) (toNode e) / tap e).re : ℂ) := by
    rw [hW, ← star_div₀, add_star_eq_ofReal]; push_cast; rfl
  push_cast; rw [← mul_assoc (z e), hzy, ← hsum]; ring

/-- In BIM, diagonal entries satisfy the complex BFM Ohm voltage-drop identity. -/
theorem bim_ohm_voltage_eq {y z tap : E → ℂ} {fromNode toNode : E → V}
    {W : V → V → ℂ} {e : E} (hyz : y e * z e = 1)
    (hW : W (toNode e) (fromNode e) = star (W (fromNode e) (toNode e))) :
    (W (toNode e) (toNode e)).re =
      (W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) -
        2 * (star (z e) * bimSeriesPowerFrom y tap fromNode toNode W e).re +
        Complex.normSq (z e) * bimToBfmSeriesCurrent y tap fromNode toNode W e := by
  rw [bimToBfmSeriesCurrent_eq_of_hermitian hW, bimSeriesPowerFrom_apply]
  have hzy : star (z e) * star (y e) = 1 := by rw [← star_mul, hyz, star_one]
  have hprod :
      star (z e) * (star (y e) *
        (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
          W (fromNode e) (toNode e) / tap e)) =
      ((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
        W (fromNode e) (toNode e) / tap e := by rw [← mul_assoc, hzy, one_mul]
  have hre :
      (star (z e) * (star (y e) *
        (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
          W (fromNode e) (toNode e) / tap e))).re =
      (W (fromNode e) (fromNode e)).re / Complex.normSq (tap e) -
        (W (fromNode e) (toNode e) / tap e).re := by
    rw [hprod, Complex.sub_re, ← Complex.ofReal_div, Complex.ofReal_re]
  have hnz : Complex.normSq (z e) * Complex.normSq (y e) = 1 := by
    rw [← Complex.normSq_mul, mul_comm, hyz, Complex.normSq_one]
  rw [hre, ← mul_assoc, hnz, one_mul]; ring

/-- Reconstructs a full bus-pair Hermitian matrix `W : V → V → ℂ` from BFM diagonal squared
voltages `wDiag` and sending series powers `sSeriesFrom` via `bfmToBimCrossProduct`. -/
noncomputable def bfmToBimMatrix [Fintype E] [DecidableEq V]
    (z tap : E → ℂ) (fromNode toNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) (i j : V) : ℂ :=
  if i = j then (wDiag i : ℂ)
  else if h : ∃ e : E, fromNode e = i ∧ toNode e = j then
    bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom h.choose
  else if h : ∃ e : E, toNode e = i ∧ fromNode e = j then
    star (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom h.choose)
  else 0

theorem bfmToBimMatrix_def [Fintype E] [DecidableEq V]
    (z tap : E → ℂ) (fromNode toNode : E → V) (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) :
    bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom = fun i j ↦
      if i = j then (wDiag i : ℂ)
      else if h : ∃ e : E, fromNode e = i ∧ toNode e = j then
        bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom h.choose
      else if h : ∃ e : E, toNode e = i ∧ fromNode e = j then
        star (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom h.choose)
      else 0 := rfl

@[simp, grind =] theorem bfmToBimMatrix_apply [Fintype E] [DecidableEq V]
    (z tap : E → ℂ) (fromNode toNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) (i j : V) :
    bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom i j =
      if i = j then (wDiag i : ℂ)
      else if h : ∃ e : E, fromNode e = i ∧ toNode e = j then
        bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom h.choose
      else if h : ∃ e : E, toNode e = i ∧ fromNode e = j then
        star (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom h.choose)
      else 0 := rfl

theorem bfmToBimMatrix_diag [Fintype E] [DecidableEq V]
    (z tap : E → ℂ) (fromNode toNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) (i : V) :
    bfmToBimMatrix z tap fromNode toNode wDiag sSeriesFrom i i = (wDiag i : ℂ) := by
  simp [bfmToBimMatrix_apply]

end LinkingMaps

/-! ### 2. Branch Relaxation Predicates, Conic Equivalences, and Joint Convexity -/

section BranchRelaxations
variable {V E : Type*}

/-- Branchwise $2 \times 2$ Jabr conic relaxation predicate for BIM matrices `W : V → V → ℂ`. -/
def IsPiBranchBIMRelaxed (fromNode toNode : E → V) (W : V → V → ℂ) : Prop :=
  (∀ i : V, 0 ≤ (W i i).re) ∧
    ∀ e : E, Complex.normSq (W (fromNode e) (toNode e)) ≤
      (W (fromNode e) (fromNode e)).re * (W (toNode e) (toNode e)).re

theorem isPiBranchBIMRelaxed_def (fromNode toNode : E → V) (W : V → V → ℂ) :
    IsPiBranchBIMRelaxed fromNode toNode W = ((∀ i : V, 0 ≤ (W i i).re) ∧
      ∀ e : E, Complex.normSq (W (fromNode e) (toNode e)) ≤
        (W (fromNode e) (fromNode e)).re * (W (toNode e) (toNode e)).re) := rfl

@[simp, grind =] theorem isPiBranchBIMRelaxed_iff (fromNode toNode : E → V) (W : V → V → ℂ) :
    IsPiBranchBIMRelaxed fromNode toNode W ↔ (∀ i : V, 0 ≤ (W i i).re) ∧
      ∀ e : E, Complex.normSq (W (fromNode e) (toNode e)) ≤
        (W (fromNode e) (fromNode e)).re * (W (toNode e) (toNode e)).re := .rfl

/-- Equivalence between `IsPiBranchBIMRelaxed` and branchwise membership in
`ProperCone.rotatedSecondOrderCone ℂ`. -/
theorem isPiBranchBIMRelaxed_iff_rotatedSOCP (fromNode toNode : E → V) (W : V → V → ℂ) :
    IsPiBranchBIMRelaxed fromNode toNode W ↔ (∀ i : V, 0 ≤ (W i i).re) ∧
      ∀ e : E, WithLp.toLp 2 (WithLp.toLp 2 ((W (fromNode e) (fromNode e)).re / 2,
          (W (toNode e) (toNode e)).re), W (fromNode e) (toNode e)) ∈
        ProperCone.rotatedSecondOrderCone ℂ := by
  rw [isPiBranchBIMRelaxed_iff]
  refine ⟨fun ⟨hdiag, hbranch⟩ ↦ ⟨hdiag, fun e ↦ (mem_rotatedSecondOrderCone_complex_iff _ _ _).mpr
      ⟨hdiag (fromNode e), hdiag (toNode e), hbranch e⟩⟩,
    fun ⟨hdiag, hcone⟩ ↦ ⟨hdiag, fun e ↦
      ((mem_rotatedSecondOrderCone_complex_iff _ _ _).mp (hcone e)).2.2⟩⟩

/-- Equivalence between `IsPiBranchBIMRelaxed` and branchwise $2 \times 2$ Hermitian positive
semidefiniteness. -/
theorem isPiBranchBIMRelaxed_iff_posSemidef (fromNode toNode : E → V) (W : V → V → ℂ) :
    IsPiBranchBIMRelaxed fromNode toNode W ↔ (∀ i : V, 0 ≤ (W i i).re) ∧
      ∀ e : E, (twoByTwoHermitian (W (fromNode e) (fromNode e)).re
        (W (toNode e) (toNode e)).re (W (fromNode e) (toNode e))).PosSemidef := by
  rw [isPiBranchBIMRelaxed_iff]
  refine ⟨fun ⟨hdiag, hbranch⟩ ↦ ⟨hdiag, fun e ↦ (posSemidef_twoByTwoHermitian_iff _ _ _).mpr
      ⟨hdiag (fromNode e), hdiag (toNode e), hbranch e⟩⟩,
    fun ⟨hdiag, hpsd⟩ ↦ ⟨hdiag, fun e ↦
      ((posSemidef_twoByTwoHermitian_iff _ _ _).mp (hpsd e)).2.2⟩⟩

/-- Joint convexity of the BIM branch relaxation set `{W | IsPiBranchBIMRelaxed fromNode toNode W}`.
-/
theorem convex_isPiBranchBIMRelaxed (fromNode toNode : E → V) :
    Convex ℝ {W : V → V → ℂ | IsPiBranchBIMRelaxed fromNode toNode W} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isPiBranchBIMRelaxed_iff_rotatedSOCP] at hW₁ hW₂ ⊢
  have hre : ∀ u : V, ((a • W₁ + b • W₂) u u).re = a * (W₁ u u).re + b * (W₂ u u).re :=
    fun u ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
  · change 0 ≤ ((a • W₁ + b • W₂) i i).re
    rw [hre i]; exact add_nonneg (mul_nonneg ha (hW₁.1 i)) (mul_nonneg hb (hW₂.1 i))
  · have hcomb := (ProperCone.rotatedSecondOrderCone ℂ).convex (hW₁.2 e) (hW₂.2 e) ha hb hab
    have heq :
        a • WithLp.toLp 2 (WithLp.toLp 2 ((W₁ (fromNode e) (fromNode e)).re / 2,
            (W₁ (toNode e) (toNode e)).re), W₁ (fromNode e) (toNode e)) +
          b • WithLp.toLp 2 (WithLp.toLp 2 ((W₂ (fromNode e) (fromNode e)).re / 2,
            (W₂ (toNode e) (toNode e)).re), W₂ (fromNode e) (toNode e)) =
        WithLp.toLp 2 (WithLp.toLp 2 (((a • W₁ + b • W₂) (fromNode e) (fromNode e)).re / 2,
            ((a • W₁ + b • W₂) (toNode e) (toNode e)).re),
          (a • W₁ + b • W₂) (fromNode e) (toNode e)) := by
      refine (WithLp.equiv 2 _).injective (Prod.ext
        ((WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)) ?_)
      · change a * ((W₁ (fromNode e) (fromNode e)).re / 2) +
            b * ((W₂ (fromNode e) (fromNode e)).re / 2) =
          ((a • W₁ + b • W₂) (fromNode e) (fromNode e)).re / 2
        rw [hre (fromNode e)]; ring
      · change a * (W₁ (toNode e) (toNode e)).re + b * (W₂ (toNode e) (toNode e)).re =
          ((a • W₁ + b • W₂) (toNode e) (toNode e)).re
        rw [hre (toNode e)]
      · rfl
    rwa [heq] at hcomb

/-- Branchwise rotated-cone relaxation predicate for complex BFM variables. -/
def IsPiBranchBFMRelaxed (fromNode : E → V) (tap : E → ℂ) (wDiag : V → ℝ)
    (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) : Prop :=
  (∀ i : V, 0 ≤ wDiag i) ∧ ∀ e : E, 0 ≤ lSeries e ∧
    Complex.normSq (sSeriesFrom e) ≤ (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e

theorem isPiBranchBFMRelaxed_def (fromNode : E → V) (tap : E → ℂ) (wDiag : V → ℝ)
    (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) :
    IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries = ((∀ i : V, 0 ≤ wDiag i) ∧
      ∀ e : E, 0 ≤ lSeries e ∧ Complex.normSq (sSeriesFrom e) ≤
        (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e) := rfl

@[simp, grind =] theorem isPiBranchBFMRelaxed_iff (fromNode : E → V) (tap : E → ℂ)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) :
    IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries ↔ (∀ i : V, 0 ≤ wDiag i) ∧
      ∀ e : E, 0 ≤ lSeries e ∧ Complex.normSq (sSeriesFrom e) ≤
        (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e := .rfl

/-- Equivalence between `IsPiBranchBFMRelaxed` and branchwise membership in
`ProperCone.rotatedSecondOrderCone ℂ`. -/
theorem isPiBranchBFMRelaxed_iff_rotatedSOCP (fromNode : E → V) (tap : E → ℂ)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) (lSeries : E → ℝ) :
    IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries ↔
      (∀ i : V, 0 ≤ wDiag i) ∧
        ∀ e : E, WithLp.toLp 2
          (WithLp.toLp 2 (wDiag (fromNode e) / (2 * Complex.normSq (tap e)), lSeries e),
            sSeriesFrom e) ∈ ProperCone.rotatedSecondOrderCone ℂ := by
  rw [isPiBranchBFMRelaxed_iff]
  refine ⟨fun ⟨hw, he⟩ ↦ ⟨hw, fun e ↦ ?_⟩, fun ⟨hw, hcone⟩ ↦ ⟨hw, fun e ↦ ?_⟩⟩
  · have hdiv : wDiag (fromNode e) / (2 * Complex.normSq (tap e)) =
        (wDiag (fromNode e) / Complex.normSq (tap e)) / 2 := by ring
    rw [hdiv, mem_rotatedSecondOrderCone_complex_iff]
    exact ⟨div_nonneg (hw (fromNode e)) (Complex.normSq_nonneg _), (he e).1, (he e).2⟩
  · have hc := hcone e
    have hdiv : wDiag (fromNode e) / (2 * Complex.normSq (tap e)) =
        (wDiag (fromNode e) / Complex.normSq (tap e)) / 2 := by ring
    rw [hdiv, mem_rotatedSecondOrderCone_complex_iff] at hc
    exact ⟨hc.2.1, hc.2.2⟩

private lemma bfm_branch_convex_of_ne_zero {w₁ w₂ l₁ l₂ tSq a b : ℝ} {s₁ s₂ : ℂ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (h₁ : Complex.normSq s₁ ≤ (w₁ / tSq) * l₁) (h₂ : Complex.normSq s₂ ≤ (w₂ / tSq) * l₂)
    (htSq : 0 ≤ tSq) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Complex.normSq (a • s₁ + b • s₂) ≤ ((a * w₁ + b * w₂) / tSq) * (a * l₁ + b * l₂) := by
  have hdiv₁ : w₁ / (2 * tSq) = (w₁ / tSq) / 2 := by ring
  have hdiv₂ : w₂ / (2 * tSq) = (w₂ / tSq) / 2 := by ring
  have hc₁ : WithLp.toLp 2 (WithLp.toLp 2 (w₁ / (2 * tSq), l₁), s₁) ∈
      ProperCone.rotatedSecondOrderCone ℂ := by
    rw [hdiv₁, mem_rotatedSecondOrderCone_complex_iff]; exact ⟨div_nonneg hw₁ htSq, hl₁, h₁⟩
  have hc₂ : WithLp.toLp 2 (WithLp.toLp 2 (w₂ / (2 * tSq), l₂), s₂) ∈
      ProperCone.rotatedSecondOrderCone ℂ := by
    rw [hdiv₂, mem_rotatedSecondOrderCone_complex_iff]; exact ⟨div_nonneg hw₂ htSq, hl₂, h₂⟩
  have hcomb := (ProperCone.rotatedSecondOrderCone ℂ).convex hc₁ hc₂ ha hb hab
  have heq :
      a • WithLp.toLp 2 (WithLp.toLp 2 (w₁ / (2 * tSq), l₁), s₁) +
        b • WithLp.toLp 2 (WithLp.toLp 2 (w₂ / (2 * tSq), l₂), s₂) =
      WithLp.toLp 2 (WithLp.toLp 2 ((a * w₁ + b * w₂) / (2 * tSq), a * l₁ + b * l₂),
        a • s₁ + b • s₂) := by
    refine (WithLp.equiv 2 _).injective (Prod.ext
      ((WithLp.equiv 2 _).injective (Prod.ext ?_ rfl)) rfl)
    change a * (w₁ / (2 * tSq)) + b * (w₂ / (2 * tSq)) = (a * w₁ + b * w₂) / (2 * tSq); ring
  rw [heq] at hcomb
  have hdivc : (a * w₁ + b * w₂) / (2 * tSq) = ((a * w₁ + b * w₂) / tSq) / 2 := by ring
  change WithLp.toLp 2 (WithLp.toLp 2 ((a * w₁ + b * w₂) / (2 * tSq), a * l₁ + b * l₂),
    a • s₁ + b • s₂) ∈ ProperCone.rotatedSecondOrderCone ℂ at hcomb
  rw [hdivc, mem_rotatedSecondOrderCone_complex_iff] at hcomb; exact hcomb.2.2

/-- Joint convexity of the BFM branch relaxation set
`{x | IsPiBranchBFMRelaxed fromNode tap x.1 x.2.1 x.2.2}`. -/
theorem convex_isPiBranchBFMRelaxed (fromNode : E → V) (tap : E → ℂ) :
    Convex ℝ {x : (V → ℝ) × (E → ℂ) × (E → ℝ) |
      IsPiBranchBFMRelaxed fromNode tap x.1 x.2.1 x.2.2} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isPiBranchBFMRelaxed_iff] at hx₁ hx₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx₁.1 i)) (mul_nonneg hb (hx₂.1 i)), fun e ↦ ?_⟩
  refine ⟨add_nonneg (mul_nonneg ha (hx₁.2 e).1) (mul_nonneg hb (hx₂.2 e).1), ?_⟩
  exact bfm_branch_convex_of_ne_zero (hx₁.1 (fromNode e)) (hx₂.1 (fromNode e))
    (hx₁.2 e).1 (hx₂.2 e).1 (hx₁.2 e).2 (hx₂.2 e).2 (Complex.normSq_nonneg _) ha hb hab

/-- Terminal total-current ampacity bounds `0 ≤ iMaxFrom e`, `0 ≤ iMaxTo e`,
`lTotFrom e ≤ (iMaxFrom e)^2`, and `lTotTo e ≤ (iMaxTo e)^2`. -/
def IsPiBranchTotalCurrentBounded (iMaxFrom iMaxTo lTotFrom lTotTo : E → ℝ) : Prop :=
  ∀ e : E, 0 ≤ iMaxFrom e ∧ 0 ≤ iMaxTo e ∧
    lTotFrom e ≤ (iMaxFrom e) ^ 2 ∧ lTotTo e ≤ (iMaxTo e) ^ 2

theorem isPiBranchTotalCurrentBounded_def (iMaxFrom iMaxTo lTotFrom lTotTo : E → ℝ) :
    IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo lTotFrom lTotTo =
      ∀ e : E, 0 ≤ iMaxFrom e ∧ 0 ≤ iMaxTo e ∧
        lTotFrom e ≤ (iMaxFrom e) ^ 2 ∧ lTotTo e ≤ (iMaxTo e) ^ 2 := rfl

@[simp, grind =] theorem isPiBranchTotalCurrentBounded_iff
    (iMaxFrom iMaxTo lTotFrom lTotTo : E → ℝ) :
    IsPiBranchTotalCurrentBounded iMaxFrom iMaxTo lTotFrom lTotTo ↔
      ∀ e : E, 0 ≤ iMaxFrom e ∧ 0 ≤ iMaxTo e ∧
        lTotFrom e ≤ (iMaxFrom e) ^ 2 ∧ lTotTo e ≤ (iMaxTo e) ^ 2 := .rfl

/-- Linearized phase-angle sector bounds on lifted branch voltage products `wPair e`. -/
def IsPiBranchAngleBounded (thetaMin thetaMax : E → ℝ) (wPair : E → ℂ) : Prop :=
  ∀ e : E, Real.sin (thetaMin e) * (wPair e).re ≤ Real.cos (thetaMin e) * (wPair e).im ∧
    Real.cos (thetaMax e) * (wPair e).im ≤ Real.sin (thetaMax e) * (wPair e).re

theorem isPiBranchAngleBounded_def (thetaMin thetaMax : E → ℝ) (wPair : E → ℂ) :
    IsPiBranchAngleBounded thetaMin thetaMax wPair = ∀ e : E,
      Real.sin (thetaMin e) * (wPair e).re ≤ Real.cos (thetaMin e) * (wPair e).im ∧
        Real.cos (thetaMax e) * (wPair e).im ≤ Real.sin (thetaMax e) * (wPair e).re := rfl

@[simp, grind =] theorem isPiBranchAngleBounded_iff (thetaMin thetaMax : E → ℝ)
    (wPair : E → ℂ) :
    IsPiBranchAngleBounded thetaMin thetaMax wPair ↔ ∀ e : E,
      Real.sin (thetaMin e) * (wPair e).re ≤ Real.cos (thetaMin e) * (wPair e).im ∧
        Real.cos (thetaMax e) * (wPair e).im ≤ Real.sin (thetaMax e) * (wPair e).re := .rfl

/-- Parallel-branch consistency predicate in BFM coordinates. -/
def IsPiParallelConsistent (z tap : E → ℂ) (fromNode toNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) : Prop :=
  ∀ e₁ e₂ : E, fromNode e₁ = fromNode e₂ → toNode e₁ = toNode e₂ →
    bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e₁ =
      bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e₂

theorem isPiParallelConsistent_def (z tap : E → ℂ) (fromNode toNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) :
    IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom =
      ∀ e₁ e₂ : E, fromNode e₁ = fromNode e₂ → toNode e₁ = toNode e₂ →
        bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e₁ =
          bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e₂ := rfl

@[simp, grind =] theorem isPiParallelConsistent_iff (z tap : E → ℂ) (fromNode toNode : E → V)
    (wDiag : V → ℝ) (sSeriesFrom : E → ℂ) :
    IsPiParallelConsistent z tap fromNode toNode wDiag sSeriesFrom ↔
      ∀ e₁ e₂ : E, fromNode e₁ = fromNode e₂ → toNode e₁ = toNode e₂ →
        bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e₁ =
          bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e₂ := .rfl

/-- Graph-supportedness of a bus-pair matrix `W : V → V → ℂ`: off-diagonal entries vanish on
non-adjacent bus pairs. -/
def IsPiGraphSupported (fromNode toNode : E → V) (W : V → V → ℂ) : Prop :=
  ∀ i j : V, i ≠ j → (∀ e : E, ¬(fromNode e = i ∧ toNode e = j)) →
    (∀ e : E, ¬(toNode e = i ∧ fromNode e = j)) → W i j = 0

theorem isPiGraphSupported_def (fromNode toNode : E → V) (W : V → V → ℂ) :
    IsPiGraphSupported fromNode toNode W = ∀ i j : V, i ≠ j →
      (∀ e : E, ¬(fromNode e = i ∧ toNode e = j)) →
      (∀ e : E, ¬(toNode e = i ∧ fromNode e = j)) → W i j = 0 := rfl

@[simp, grind =] theorem isPiGraphSupported_iff (fromNode toNode : E → V) (W : V → V → ℂ) :
    IsPiGraphSupported fromNode toNode W ↔ ∀ i j : V, i ≠ j →
      (∀ e : E, ¬(fromNode e = i ∧ toNode e = j)) →
      (∀ e : E, ¬(toNode e = i ∧ fromNode e = j)) → W i j = 0 := .rfl

end BranchRelaxations

/-! ### 3. Exact SOCP Slack Conservation, Binding Total Current, and Series-Current Bounds -/

section SlackAndCurrentBounds
variable {V E : Type*}

/-- Pure algebraic identity for sending-end total current conic slack. -/
theorem wDiag_mul_liftedTotalCurrentExprFrom_sub_normSq_eq
    {fromNode : E → V} {tap yShFrom : E → ℂ} {wDiag : V → ℝ}
    {sSeriesFrom sTotFrom : E → ℂ} {lSeries : E → ℝ} {e : E}
    (htap : tap e ≠ 0)
    (hsTot : sTotFrom e = sSeriesFrom e +
      star (yShFrom e) * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ)) :
    wDiag (fromNode e) *
        liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e -
        Complex.normSq (sTotFrom e) =
      (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e -
        Complex.normSq (sSeriesFrom e) := by
  have hnsq : Complex.normSq (tap e) ≠ 0 := (Complex.normSq_pos.mpr htap).ne'
  rw [liftedTotalCurrentExprFrom_apply, hsTot, normSq_add_re, mul_star_ofReal_re,
    normSq_star_mul_ofReal]
  set w' : ℝ := wDiag (fromNode e) / Complex.normSq (tap e)
  have hw : wDiag (fromNode e) = w' * Complex.normSq (tap e) := (div_mul_cancel₀ _ hnsq).symm
  rw [hw, mul_assoc w' (Complex.normSq (tap e)), mul_div_cancel₀ _ hnsq]; ring

/-- **Sending-end rotated-cone slack conservation**: in any `IsPiBranchBFMRelaxed` branch with
`tap e ≠ 0`, the sending total-current conic slack equals the nonnegative series conic slack. -/
theorem wDiag_mul_liftedTotalCurrentExprFrom_sub_normSq
    {fromNode : E → V} {tap yShFrom : E → ℂ} {wDiag : V → ℝ}
    {sSeriesFrom sTotFrom : E → ℂ} {lSeries : E → ℝ} {e : E}
    (htap : tap e ≠ 0)
    (hbfm : IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries)
    (hsTot : sTotFrom e = sSeriesFrom e +
      star (yShFrom e) * ((wDiag (fromNode e) / Complex.normSq (tap e) : ℝ) : ℂ)) :
    wDiag (fromNode e) *
        liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e -
        Complex.normSq (sTotFrom e) =
      (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e -
        Complex.normSq (sSeriesFrom e) ∧
    0 ≤ (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e -
      Complex.normSq (sSeriesFrom e) :=
  ⟨wDiag_mul_liftedTotalCurrentExprFrom_sub_normSq_eq htap hsTot,
    sub_nonneg.mpr (((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hbfm).2 e).2⟩

/-- Pure algebraic identity for receiving-end total current conic slack. -/
theorem wDiag_mul_liftedTotalCurrentExprTo_sub_normSq_eq
    {fromNode toNode : E → V} {tap z yShTo : E → ℂ} {wDiag : V → ℝ}
    {sSeriesFrom sSeriesTo sTotTo : E → ℂ} {lSeries : E → ℝ} {e : E}
    (hohm : wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
      2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e)
    (hsSerTo : sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ))
    (hsTotTo : sTotTo e = sSeriesTo e + star (yShTo e) * (wDiag (toNode e) : ℂ)) :
    wDiag (toNode e) *
        liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e -
        Complex.normSq (sTotTo e) =
      (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e -
        Complex.normSq (sSeriesFrom e) := by
  rw [liftedTotalCurrentExprTo_apply, hsTotTo, normSq_add_re, mul_star_ofReal_re,
    normSq_star_mul_ofReal]
  have hser : Complex.normSq (sSeriesTo e) =
      Complex.normSq (sSeriesFrom e) - 2 * lSeries e * (star (z e) * sSeriesFrom e).re +
        Complex.normSq (z e) * lSeries e ^ 2 := by
    have hsub : sSeriesTo e = z e * (lSeries e : ℂ) - sSeriesFrom e := by rw [hsSerTo]; ring
    rw [hsub, normSq_sub_re, Complex.normSq_mul, Complex.normSq_ofReal]
    have hre : (z e * (lSeries e : ℂ) * star (sSeriesFrom e)).re =
        lSeries e * (star (z e) * sSeriesFrom e).re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hre]; ring
  rw [hser, hohm]; ring

/-- **Receiving-end rotated-cone slack conservation**: in any `IsPiBranchBFMRelaxed` branch
satisfying Ohm's voltage drop and `sSeriesTo e = -sSeriesFrom e + z e * lSeries e`, the receiving
total-current conic slack equals the nonnegative series conic slack. -/
theorem wDiag_mul_liftedTotalCurrentExprTo_sub_normSq
    {fromNode toNode : E → V} {tap z yShTo : E → ℂ} {wDiag : V → ℝ}
    {sSeriesFrom sSeriesTo sTotTo : E → ℂ} {lSeries : E → ℝ} {e : E}
    (hbfm : IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries)
    (hohm : wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
      2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e)
    (hsSerTo : sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ))
    (hsTotTo : sTotTo e = sSeriesTo e + star (yShTo e) * (wDiag (toNode e) : ℂ)) :
    wDiag (toNode e) *
        liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e -
        Complex.normSq (sTotTo e) =
      (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e -
        Complex.normSq (sSeriesFrom e) ∧
    0 ≤ (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e -
      Complex.normSq (sSeriesFrom e) :=
  ⟨wDiag_mul_liftedTotalCurrentExprTo_sub_normSq_eq hohm hsSerTo hsTotTo,
    sub_nonneg.mpr (((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hbfm).2 e).2⟩

/-- Slack conservation identity for `bfmToBimCrossProduct` under Ohm's voltage-drop law. -/
theorem normSq_bfmToBimCrossProduct_slack
    {fromNode toNode : E → V} {tap z : E → ℂ} {wDiag : V → ℝ}
    {sSeriesFrom : E → ℂ} {lSeries : E → ℝ} {e : E}
    (htap : tap e ≠ 0)
    (hohm : wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
      2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e) :
    wDiag (fromNode e) * wDiag (toNode e) -
        Complex.normSq (bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e) =
      Complex.normSq (tap e) * Complex.normSq (z e) *
        ((wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e -
          Complex.normSq (sSeriesFrom e)) := by
  have hnsq : Complex.normSq (tap e) ≠ 0 := (Complex.normSq_pos.mpr htap).ne'
  set w' : ℝ := wDiag (fromNode e) / Complex.normSq (tap e)
  have hcross : bfmToBimCrossProduct z tap fromNode wDiag sSeriesFrom e =
      tap e * ((w' : ℂ) - star (z e) * sSeriesFrom e) := by rw [bfmToBimCrossProduct_apply]; ring
  rw [hcross, Complex.normSq_mul, normSq_sub_re, Complex.normSq_ofReal]
  have hre : ((w' : ℂ) * star (star (z e) * sSeriesFrom e)).re =
      w' * (star (z e) * sSeriesFrom e).re := by
    rw [star_mul, star_star]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hnsq_z : Complex.normSq (star (z e) * sSeriesFrom e) =
      Complex.normSq (z e) * Complex.normSq (sSeriesFrom e) := by
    rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  have hw : wDiag (fromNode e) = w' * Complex.normSq (tap e) := (div_mul_cancel₀ _ hnsq).symm
  rw [hre, hnsq_z, hohm, hw]; ring

private lemma sqrt_le_of_sq_sub_mul_le {a b c : ℝ} (hc : 0 ≤ c)
    (h : a ^ 2 - 2 * a * b + b ^ 2 ≤ c ^ 2) : a ≤ c + b := by
  have hsq : (a - b) ^ 2 ≤ c ^ 2 := by linarith
  have habs : |a - b| ≤ c := (sq_le_sq₀ (abs_nonneg _) hc).mp (by simpa [sq_abs] using hsq)
  linarith [(abs_le.mp habs).2]

private lemma neg_re_mul_le_norm_mul {y s : ℂ} {w l : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ l) (hcone : Complex.normSq s ≤ w * l) :
    -(y * s).re ≤ (‖y‖ * Real.sqrt w) * Real.sqrt l := by
  have hre : -(y * s).re ≤ ‖y * s‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hnorm_s : ‖s‖ ≤ Real.sqrt w * Real.sqrt l := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [← Complex.normSq_eq_norm_sq, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hl]; exact hcone
  have hmul : ‖y * s‖ ≤ ‖y‖ * (Real.sqrt w * Real.sqrt l) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hnorm_s (norm_nonneg _)
  linarith

private lemma lSeries_le_piSeriesCurrentMax_sq_of_branch
    {fromNode toNode : E → V} {tap z yShFrom yShTo : E → ℂ} {wDiag uMax : V → ℝ}
    {sSeriesFrom sSeriesTo : E → ℂ} {lSeries iMaxFrom iMaxTo : E → ℝ} {e : E}
    (htap : tap e ≠ 0) (hiFromN : 0 ≤ iMaxFrom e) (hiToN : 0 ≤ iMaxTo e)
    (huMaxFrom : 0 ≤ uMax (fromNode e)) (huMaxTo : 0 ≤ uMax (toNode e))
    (hwFromNN : 0 ≤ wDiag (fromNode e)) (hwToNN : 0 ≤ wDiag (toNode e)) (hlNN : 0 ≤ lSeries e)
    (hconeFrom : Complex.normSq (sSeriesFrom e) ≤
      (wDiag (fromNode e) / Complex.normSq (tap e)) * lSeries e)
    (hwFrom : wDiag (fromNode e) ≤ uMax (fromNode e) ^ 2)
    (hwTo : wDiag (toNode e) ≤ uMax (toNode e) ^ 2)
    (hlFrom : liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e ≤
      iMaxFrom e ^ 2)
    (hlTo : liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e ≤ iMaxTo e ^ 2)
    (hohm : wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
      2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e)
    (hsSerTo : sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ)) :
    lSeries e ≤
      piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo uMax e ^ 2 := by
  have htapPos : 0 < ‖tap e‖ := norm_pos_iff.mpr htap
  have hfrom_sqrt : Real.sqrt (lSeries e) ≤
      piSeriesCurrentMaxFrom fromNode tap yShFrom iMaxFrom uMax e := by
    have hre := neg_re_mul_le_norm_mul (y := yShFrom e)
      (div_nonneg hwFromNN (Complex.normSq_nonneg _)) hlNN hconeFrom
    have hsqrt_div : Real.sqrt (wDiag (fromNode e) / Complex.normSq (tap e)) =
        Real.sqrt (wDiag (fromNode e)) / ‖tap e‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_div hwFromNN, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt_div] at hre
    have hclear := normSq_tap_mul_liftedTotalCurrentExprFrom_eq (yShFrom := yShFrom)
      (wDiag := wDiag) (sSeriesFrom := sSeriesFrom) (lSeries := lSeries) (fromNode := fromNode) htap
    have hle_tap : Complex.normSq (tap e) *
        liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e ≤
        (‖tap e‖ * iMaxFrom e) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, mul_pow]; exact mul_le_mul_of_nonneg_left hlFrom (sq_nonneg _)
    set a : ℝ := Real.sqrt (lSeries e)
    set b : ℝ := ‖yShFrom e‖ * Real.sqrt (wDiag (fromNode e)) / ‖tap e‖
    set c : ℝ := ‖tap e‖ * iMaxFrom e
    have hab_eq : ‖yShFrom e‖ * (Real.sqrt (wDiag (fromNode e)) / ‖tap e‖) * a = a * b := by
      simp only [b]; ring
    rw [hab_eq] at hre
    have hquad : a ^ 2 - 2 * a * b + b ^ 2 ≤ c ^ 2 := by
      have ha2 : a ^ 2 = lSeries e := Real.sq_sqrt hlNN
      have hb2 : b ^ 2 =
          Complex.normSq (yShFrom e) * (wDiag (fromNode e) / Complex.normSq (tap e)) := by
        simp only [b, Complex.normSq_eq_norm_sq, div_pow, mul_pow, Real.sq_sqrt hwFromNN]; ring
      linarith
    have hle_ab := sqrt_le_of_sq_sub_mul_le (mul_nonneg htapPos.le hiFromN) hquad
    have hvu : Real.sqrt (wDiag (fromNode e)) ≤ uMax (fromNode e) :=
      (Real.sqrt_le_iff).mpr ⟨huMaxFrom, hwFrom⟩
    have hmono : b ≤ ‖yShFrom e‖ * uMax (fromNode e) / ‖tap e‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvu (norm_nonneg _)) htapPos.le
    rw [piSeriesCurrentMaxFrom_apply]; linarith
  have hto_sqrt : Real.sqrt (lSeries e) ≤ piSeriesCurrentMaxTo toNode yShTo iMaxTo uMax e := by
    have hslack_to := wDiag_mul_liftedTotalCurrentExprTo_sub_normSq_eq (sSeriesTo := sSeriesTo)
      (sTotTo := sSeriesTo) (yShTo := 0) hohm hsSerTo (by simp)
    simp only [liftedTotalCurrentExprTo_apply, Pi.zero_apply, zero_mul, Complex.zero_re,
      mul_zero, add_zero, Complex.normSq_zero] at hslack_to
    have hconeTo : Complex.normSq (sSeriesTo e) ≤ wDiag (toNode e) * lSeries e := by linarith
    have hre := neg_re_mul_le_norm_mul (y := yShTo e) hwToNN hlNN hconeTo
    set a : ℝ := Real.sqrt (lSeries e)
    set b : ℝ := ‖yShTo e‖ * Real.sqrt (wDiag (toNode e))
    have hab_eq : ‖yShTo e‖ * Real.sqrt (wDiag (toNode e)) * a = a * b := by simp only [b]; ring
    rw [hab_eq] at hre
    have hquad : a ^ 2 - 2 * a * b + b ^ 2 ≤ iMaxTo e ^ 2 := by
      have ha2 : a ^ 2 = lSeries e := Real.sq_sqrt hlNN
      have hb2 : b ^ 2 = Complex.normSq (yShTo e) * wDiag (toNode e) := by
        simp only [b, Complex.normSq_eq_norm_sq, mul_pow, Real.sq_sqrt hwToNN]
      rw [liftedTotalCurrentExprTo_apply] at hlTo; linarith
    have hle_ab := sqrt_le_of_sq_sub_mul_le hiToN hquad
    have hvu : Real.sqrt (wDiag (toNode e)) ≤ uMax (toNode e) :=
      (Real.sqrt_le_iff).mpr ⟨huMaxTo, hwTo⟩
    have hmono : b ≤ ‖yShTo e‖ * uMax (toNode e) := mul_le_mul_of_nonneg_left hvu (norm_nonneg _)
    rw [piSeriesCurrentMaxTo_apply]; linarith
  have hmin : Real.sqrt (lSeries e) ≤
      piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo uMax e := by
    rw [piSeriesCurrentMax_apply]; exact le_min hfrom_sqrt hto_sqrt
  rw [← Real.sq_sqrt hlNN]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hmin 2

/-- **Total-current dominance over implied series-current bounds (BFM)**: in any relaxed BFM
branch satisfying Ohm's law and `sSeriesTo e = -sSeriesFrom e + z e * lSeries e`, terminal
total-current bounds `iMaxFrom e`, `iMaxTo e` together with voltage upper bounds `uMax` imply
`lSeries e ≤ (piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo uMax e)^2`. -/
theorem lSeries_le_piSeriesCurrentMax_sq_of_totalCurrentBounds
    {fromNode toNode : E → V} {tap z yShFrom yShTo : E → ℂ} {wDiag uMax : V → ℝ}
    {sSeriesFrom sSeriesTo : E → ℂ} {lSeries iMaxFrom iMaxTo : E → ℝ} {e : E}
    (htap : tap e ≠ 0) (hiFromN : 0 ≤ iMaxFrom e) (hiToN : 0 ≤ iMaxTo e)
    (huMaxFrom : 0 ≤ uMax (fromNode e)) (huMaxTo : 0 ≤ uMax (toNode e))
    (hwFrom : wDiag (fromNode e) ≤ uMax (fromNode e) ^ 2)
    (hwTo : wDiag (toNode e) ≤ uMax (toNode e) ^ 2)
    (hlFrom : liftedTotalCurrentExprFrom yShFrom tap wDiag sSeriesFrom lSeries fromNode e ≤
      iMaxFrom e ^ 2)
    (hlTo : liftedTotalCurrentExprTo yShTo wDiag sSeriesTo lSeries toNode e ≤ iMaxTo e ^ 2)
    (hbfm : IsPiBranchBFMRelaxed fromNode tap wDiag sSeriesFrom lSeries)
    (hohm : wDiag (toNode e) = wDiag (fromNode e) / Complex.normSq (tap e) -
      2 * (star (z e) * sSeriesFrom e).re + Complex.normSq (z e) * lSeries e)
    (hsSerTo : sSeriesTo e = -sSeriesFrom e + z e * (lSeries e : ℂ)) :
    lSeries e ≤
      piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo uMax e ^ 2 :=
  lSeries_le_piSeriesCurrentMax_sq_of_branch htap hiFromN hiToN huMaxFrom huMaxTo
    (((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hbfm).1 _)
    (((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hbfm).1 _)
    (((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hbfm).2 e).1
    (((isPiBranchBFMRelaxed_iff _ _ _ _ _).mp hbfm).2 e).2 hwFrom hwTo hlFrom hlTo hohm hsSerTo

/-- Branchwise BIM Jabr inequality implies nonnegativity of `bimToBfmSeriesCurrent` and the
rotated second-order cone inequality for `(w_i / |t_e|^2, l_e, s_{ef})`. -/
theorem isPiBranchBFMRelaxed_of_bim_branch {y tap : E → ℂ} {fromNode toNode : E → V}
    {W : V → V → ℂ} {e : E} (htap : tap e ≠ 0) (hwFrom : 0 ≤ (W (fromNode e) (fromNode e)).re)
    (hwTo : 0 ≤ (W (toNode e) (toNode e)).re)
    (hW : W (toNode e) (fromNode e) = star (W (fromNode e) (toNode e)))
    (hdet : Complex.normSq (W (fromNode e) (toNode e)) ≤
      (W (fromNode e) (fromNode e)).re * (W (toNode e) (toNode e)).re) :
    0 ≤ bimToBfmSeriesCurrent y tap fromNode toNode W e ∧
      Complex.normSq (bimSeriesPowerFrom y tap fromNode toNode W e) ≤
        ((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e)) *
          bimToBfmSeriesCurrent y tap fromNode toNode W e := by
  have htapPos : 0 < Complex.normSq (tap e) := Complex.normSq_pos.mpr htap
  have hslack :
      ((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e)) *
          bimToBfmSeriesCurrent y tap fromNode toNode W e -
        Complex.normSq (bimSeriesPowerFrom y tap fromNode toNode W e) =
      (Complex.normSq (y e) / Complex.normSq (tap e)) *
        ((W (fromNode e) (fromNode e)).re * (W (toNode e) (toNode e)).re -
          Complex.normSq (W (fromNode e) (toNode e))) := by
    have hdiv_w : W (fromNode e) (toNode e) / tap e =
        (W (fromNode e) (toNode e) * star (tap e)) / (Complex.normSq (tap e) : ℂ) := by
      rw [div_eq_div_iff htap (Complex.ofReal_ne_zero.mpr htapPos.ne'), ofReal_normSq]; ring
    have hsub_eq :
        ((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
          W (fromNode e) (toNode e) / tap e =
        (((W (fromNode e) (fromNode e)).re : ℂ) -
          W (fromNode e) (toNode e) * star (tap e)) / (Complex.normSq (tap e) : ℂ) := by
      rw [hdiv_w, ← sub_div]
    have hnsq_sub :
        Complex.normSq (((W (fromNode e) (fromNode e)).re : ℂ) / (Complex.normSq (tap e) : ℂ) -
          W (fromNode e) (toNode e) / tap e) =
        ((W (fromNode e) (fromNode e)).re ^ 2 -
          2 * (W (fromNode e) (fromNode e)).re * (W (fromNode e) (toNode e) * star (tap e)).re +
          Complex.normSq (W (fromNode e) (toNode e)) * Complex.normSq (tap e)) /
          Complex.normSq (tap e) ^ 2 := by
      rw [hsub_eq, Complex.normSq_div, normSq_sub_re, Complex.normSq_ofReal, Complex.normSq_ofReal,
        Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      have hre : (((W (fromNode e) (fromNode e)).re : ℂ) *
          (starRingEnd ℂ) (W (fromNode e) (toNode e) * (starRingEnd ℂ) (tap e))).re =
          (W (fromNode e) (fromNode e)).re *
            (W (fromNode e) (toNode e) * (starRingEnd ℂ) (tap e)).re := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]; ring
      rw [hre]; ring
    have hre_div : (W (fromNode e) (toNode e) / tap e).re =
        (W (fromNode e) (toNode e) * star (tap e)).re / Complex.normSq (tap e) := by
      rw [div_re_eq_star_mul_re, mul_comm (star (tap e))]
    rw [bimToBfmSeriesCurrent_eq_of_hermitian hW, bimSeriesPowerFrom_apply, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj, hnsq_sub, hre_div]
    field_simp [htapPos.ne']; ring
  have hcone : Complex.normSq (bimSeriesPowerFrom y tap fromNode toNode W e) ≤
      ((W (fromNode e) (fromNode e)).re / Complex.normSq (tap e)) *
        bimToBfmSeriesCurrent y tap fromNode toNode W e := by
    have hnn := mul_nonneg (div_nonneg (Complex.normSq_nonneg (y e)) htapPos.le)
      (sub_nonneg.mpr hdet)
    linarith
  refine ⟨?_, hcone⟩
  rcases eq_or_lt_of_le hwFrom with hzero | hpos
  · have hWij : W (fromNode e) (toNode e) = 0 := by
      rw [← hzero, zero_mul] at hdet
      exact Complex.normSq_eq_zero.mp (le_antisymm hdet (Complex.normSq_nonneg _))
    rw [bimToBfmSeriesCurrent_eq_of_hermitian hW, ← hzero, hWij, zero_div, zero_div,
      Complex.zero_re]
    simp only [sub_zero, mul_zero, zero_add]; exact mul_nonneg (Complex.normSq_nonneg _) hwTo
  · exact nonneg_of_mul_nonneg_right
      ((Complex.normSq_nonneg _).trans hcone) (div_pos hpos htapPos)

/-- **Total-current dominance over implied series-current bounds (BIM)**: in any relaxed BIM
branch with Hermitian `W` and `tap e ≠ 0`, terminal total-current bounds and voltage upper bounds
imply `bimToBfmSeriesCurrent y tap fromNode toNode W e ≤ (piSeriesCurrentMax ...)^2`. -/
theorem bimToBfmSeriesCurrent_le_piSeriesCurrentMax_sq_of_totalCurrentBounds
    {fromNode toNode : E → V} {tap y yShFrom yShTo : E → ℂ} {uMax : V → ℝ}
    {W : V → V → ℂ} {iMaxFrom iMaxTo : E → ℝ} {e : E}
    (htap : tap e ≠ 0) (hiFromN : 0 ≤ iMaxFrom e) (hiToN : 0 ≤ iMaxTo e)
    (huMaxFrom : 0 ≤ uMax (fromNode e)) (huMaxTo : 0 ≤ uMax (toNode e))
    (hW_herm : W (toNode e) (fromNode e) = star (W (fromNode e) (toNode e)))
    (hwFrom : (W (fromNode e) (fromNode e)).re ≤ uMax (fromNode e) ^ 2)
    (hwTo : (W (toNode e) (toNode e)).re ≤ uMax (toNode e) ^ 2)
    (hlFrom : liftedTotalCurrentExprFrom yShFrom tap (fun v ↦ (W v v).re)
      (bimSeriesPowerFrom y tap fromNode toNode W)
      (bimToBfmSeriesCurrent y tap fromNode toNode W) fromNode e ≤ iMaxFrom e ^ 2)
    (hlTo : liftedTotalCurrentExprTo yShTo (fun v ↦ (W v v).re)
      (bimSeriesPowerTo y tap fromNode toNode W)
      (bimToBfmSeriesCurrent y tap fromNode toNode W) toNode e ≤ iMaxTo e ^ 2)
    (hbim : IsPiBranchBIMRelaxed fromNode toNode W) :
    bimToBfmSeriesCurrent y tap fromNode toNode W e ≤
      piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo uMax e ^ 2 := by
  by_cases hy : y e = 0
  · rw [bimToBfmSeriesCurrent_apply, hy, Complex.normSq_zero, zero_mul]; exact sq_nonneg _
  · set z : E → ℂ := fun e' ↦ (y e')⁻¹
    have hyz : y e * z e = 1 := mul_inv_cancel₀ hy
    have hbr := isPiBranchBFMRelaxed_of_bim_branch (y := y) (tap := tap) htap
      (((isPiBranchBIMRelaxed_iff _ _ _).mp hbim).1 _)
      (((isPiBranchBIMRelaxed_iff _ _ _).mp hbim).1 _) hW_herm
      (((isPiBranchBIMRelaxed_iff _ _ _).mp hbim).2 e)
    exact lSeries_le_piSeriesCurrentMax_sq_of_branch htap hiFromN hiToN huMaxFrom huMaxTo
      (((isPiBranchBIMRelaxed_iff _ _ _).mp hbim).1 _)
      (((isPiBranchBIMRelaxed_iff _ _ _).mp hbim).1 _)
      hbr.1 hbr.2 hwFrom hwTo hlFrom hlTo
      (bim_ohm_voltage_eq hyz hW_herm) (bimSeriesPowerTo_eq_neg_add_mul hyz hW_herm)

end SlackAndCurrentBounds

end Optimization
