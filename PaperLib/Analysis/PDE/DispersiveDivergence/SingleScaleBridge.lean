module

public import PaperLib.Analysis.PDE.DispersiveDivergence.FractalMaximal
public import PaperLib.Analysis.PDE.DispersiveDivergence.SingleScaleCantor

/-!
# Single-Scale Cube-Frostman Bridge to Schrödinger Divergence Dimension

This module combines nested single-scale Cantor cube trees, their canonical $\alpha''$-Frostman
pushforward measures, and parabolic rescaling of frequency packets (`SingleScaleCantor`) with
the windowed Baire–Nikishin–Bernoulli–Rademacher contradiction engine (`FractalMaximal`) to
deduce lower bounds on the Hausdorff dimension of pointwise divergence sets for the free
Schrödinger propagator directly from single-scale Frostman cube-covering packets, under standard
Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.ofReal_le_schrodinger_dispersiveDivergenceDim_of_singleScale_cubes`
  (universal single-scale cube-Frostman-to-Schrödinger divergence-dimension bridge).

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* K. Falconer, *Fractal Geometry*, John Wiley & Sons, 2003, DOI `10.1002/0470013850`.
* E. M. Nikishin, *Resonance theorems and superlinear operators*, Russian Math. Surveys
  **25** (1970), no. 6, 125–187, DOI `10.1070/rm1970v025n06abeh001270`.
* R. Lucà and K. M. Rogers, *Coherence on Fractals Versus Pointwise Convergence for the
  Schrödinger Equation*, Comm. Math. Phys. **351** (2016), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace BigOperators

public section

noncomputable section

namespace PaperLib.DispersiveDivergence

private lemma exists_r_slack {α'' α' C₀ : ℝ} (hα_lt : α'' < α') (hC₀ : 0 < C₀) :
    ∃ r_slack : ℝ, 0 < r_slack ∧ r_slack ≤ 1 / 8 ∧
      ∀ r : ℝ, 0 < r → r ≤ r_slack → C₀ * (2 * r) ^ (α' - α'') ≤ 1 := by
  set d : ℝ := α' - α''
  have hd : 0 < d := sub_pos.mpr hα_lt
  set a : ℝ := min 1 C₀⁻¹
  have ha0 : 0 < a := lt_min zero_lt_one (inv_pos.mpr hC₀)
  have ha_le : a ≤ C₀⁻¹ := min_le_right _ _
  refine ⟨min (1 / 8) (a ^ d⁻¹ / 2), ?_, min_le_left _ _, fun r hr0 hr_le ↦ ?_⟩
  · exact lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos ha0 _) two_pos)
  · have h2r : 2 * r ≤ a ^ d⁻¹ := by linarith [hr_le.trans (min_le_right _ _)]
    have hpow : (2 * r) ^ d ≤ a := by
      calc (2 * r) ^ d
          ≤ (a ^ d⁻¹) ^ d := Real.rpow_le_rpow (by linarith) h2r hd.le
        _ = a ^ (d⁻¹ * d) := (Real.rpow_mul ha0.le d⁻¹ d).symm
        _ = a := by rw [inv_mul_cancel₀ hd.ne', Real.rpow_one]
    calc C₀ * (2 * r) ^ d
        ≤ C₀ * a := mul_le_mul_of_nonneg_left hpow hC₀.le
      _ ≤ C₀ * C₀⁻¹ := mul_le_mul_of_nonneg_left ha_le hC₀.le
      _ = 1 := mul_inv_cancel₀ hC₀.ne'

private lemma levelSide_le_one {n : ℕ} (F : ℕ → SingleScaleCubeFamily n) (k : ℕ) :
    levelSide F k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [levelSide_succ]
    nlinarith [levelSide_pos F k, (F k).radius_pos, (F k).radius_le]

private lemma levelCube_succ_eq_corner_add_side_image {n : ℕ}
    (F : ℕ → SingleScaleCubeFamily n) (k : ℕ)
    (w' : (j : Fin (k + 1)) → Fin (F j).card) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ levelCube F (k + 1) w') :
    ∃ y ∈ closedInfCube ((F k).center (w' (Fin.last k))) (F k).radius,
      x = levelCorner F k (fun j ↦ w' j.castSucc) + levelSide F k • y := by
  let w : (j : Fin k) → Fin (F j).card := fun j ↦ w' j.castSucc
  have hx' : x ∈ cubeMap (levelCenter F k w) (levelRadius F k) ''
      closedInfCube ((F k).center (w' (Fin.last k))) (F k).radius := by
    rw [cubeMap_image_closedInfCube _ _ (levelRadius_pos F k), ← levelRadius_succ,
      ← levelCenter_succ F k w', ← levelCube_def]
    exact hx
  rcases hx' with ⟨y, hy, hxy⟩
  refine ⟨y, hy, ?_⟩
  rw [← hxy]
  ext a
  simp only [cubeMap_apply, levelCorner_def, levelSide_def, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma exists_fourierDispersiveOp_parabolicRescale {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : DispersiveSobolevSpace n s)
    (hf_int : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (z : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    ∃ g : DispersiveSobolevSpace n s,
      Integrable (g : EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      ‖g‖ ^ 2 ≤ L ^ ((n : ℝ) - 2 * s) * ‖f‖ ^ 2 ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) (L ^ 2 * t) g (z + L • x) =
          fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t f x := by
  rcases exists_parabolicRescalePacket hs f hf_int z hL0 hL1 with ⟨g, hg_int, hg_norm, hg_eq⟩
  refine ⟨g, hg_int, hg_norm, fun t x ↦ ?_⟩
  simp only [fourierDispersiveOp_apply]
  exact congrArg (((2 * Real.pi) ^ n : ℝ)⁻¹ • ·) (hg_eq t x)

private structure LevelData (n : ℕ) (s α' C₀ r_slack : ℝ) (k : ℕ) where
  prevCards : ℕ
  prevCards_pos : 0 < prevCards
  prevSide : ℝ
  prevSide_pos : 0 < prevSide
  prevSide_le : prevSide ≤ 1
  fam : SingleScaleCubeFamily n
  count : ℕ
  packets : Fin count → DispersiveSobolevSpace n s
  radius_le : fam.radius ≤ r_slack
  integrable : ∀ j : Fin count, Integrable (packets j : EuclideanSpace ℝ (Fin n) → ℂ) volume
  norm_sum_lt :
    (∑ j : Fin count, ‖packets j‖ ^ 2) <
      (((k + 1 : ℝ) * (prevCards : ℝ) * max 1 (prevSide ^ ((n : ℝ) - 2 * s)))⁻¹)
  cover :
    ∀ i : Fin fam.card, ∀ x ∈ closedInfCube (fam.center i) fam.radius,
      ∃ (j : Fin count) (t : ℝ), |t| < ((k + 1 : ℝ))⁻¹ ∧
        1 < ‖fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (packets j) x‖
  counting :
    ∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), fam.radius ≤ r → r ≤ 1 →
      ((@Finset.filter (Fin fam.card)
        (fun i ↦ (closedInfCube (fam.center i) fam.radius ∩ closedInfCube z r).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
        C₀ * (fam.card : ℝ) * r ^ α'

private def mkLevelData {n : ℕ} {s α' C₀ r_slack : ℝ} (hr_slack : 0 < r_slack)
    (hgen : ∀ (η δ r_max : ℝ), 0 < η → 0 < δ → 0 < r_max →
      ∃ (F : SingleScaleCubeFamily n) (K : ℕ)
        (f : Fin K → DispersiveSobolevSpace n s),
        F.radius ≤ r_max ∧
        (∀ j : Fin K, Integrable (f j : EuclideanSpace ℝ (Fin n) → ℂ) volume) ∧
        (∑ j : Fin K, ‖f j‖ ^ 2) < η ∧
        (∀ i : Fin F.card, ∀ x ∈ closedInfCube (F.center i) F.radius,
          ∃ (j : Fin K) (t : ℝ), |t| < δ ∧
            1 < ‖fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (f j) x‖) ∧
        (∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), F.radius ≤ r → r ≤ 1 →
          ((@Finset.filter (Fin F.card)
            (fun i ↦ (closedInfCube (F.center i) F.radius ∩ closedInfCube z r).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ) ≤
            C₀ * (F.card : ℝ) * r ^ α'))
    (k : ℕ) (prevCards : ℕ) (hM : 0 < prevCards) (prevSide : ℝ)
    (hL0 : 0 < prevSide) (hL1 : prevSide ≤ 1) : LevelData n s α' C₀ r_slack k :=
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hM_real : (0 : ℝ) < (prevCards : ℝ) := Nat.cast_pos.mpr hM
  have hmax_pos : (0 : ℝ) < max 1 (prevSide ^ ((n : ℝ) - 2 * s)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hη : 0 < (((k + 1 : ℝ) * (prevCards : ℝ) * max 1 (prevSide ^ ((n : ℝ) - 2 * s)))⁻¹) :=
    inv_pos.mpr (mul_pos (mul_pos hk1 hM_real) hmax_pos)
  have hδ : 0 < ((k + 1 : ℝ))⁻¹ := inv_pos.mpr hk1
  let hex := hgen _ _ r_slack hη hδ hr_slack
  let F := Classical.choose hex
  let hex1 := Classical.choose_spec hex
  let K := Classical.choose hex1
  let hex2 := Classical.choose_spec hex1
  let f := Classical.choose hex2
  let hspec := Classical.choose_spec hex2
  { prevCards := prevCards
    prevCards_pos := hM
    prevSide := prevSide
    prevSide_pos := hL0
    prevSide_le := hL1
    fam := F
    count := K
    packets := f
    radius_le := hspec.1
    integrable := hspec.2.1
    norm_sum_lt := hspec.2.2.1
    cover := hspec.2.2.2.1
    counting := hspec.2.2.2.2 }

private def buildTower {n : ℕ} {s α' C₀ r_slack : ℝ} (hr_slack : 0 < r_slack)
    (hgen : ∀ (η δ r_max : ℝ), 0 < η → 0 < δ → 0 < r_max →
      ∃ (F : SingleScaleCubeFamily n) (K : ℕ)
        (f : Fin K → DispersiveSobolevSpace n s),
        F.radius ≤ r_max ∧
        (∀ j : Fin K, Integrable (f j : EuclideanSpace ℝ (Fin n) → ℂ) volume) ∧
        (∑ j : Fin K, ‖f j‖ ^ 2) < η ∧
        (∀ i : Fin F.card, ∀ x ∈ closedInfCube (F.center i) F.radius,
          ∃ (j : Fin K) (t : ℝ), |t| < δ ∧
            1 < ‖fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (f j) x‖) ∧
        (∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), F.radius ≤ r → r ≤ 1 →
          ((@Finset.filter (Fin F.card)
            (fun i ↦ (closedInfCube (F.center i) F.radius ∩ closedInfCube z r).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ) ≤
            C₀ * (F.card : ℝ) * r ^ α')) :
    (k : ℕ) → LevelData n s α' C₀ r_slack k
  | 0 => mkLevelData hr_slack hgen 0 1 Nat.one_pos 1 zero_lt_one le_rfl
  | k + 1 =>
    let prev := buildTower hr_slack hgen k
    mkLevelData hr_slack hgen (k + 1)
      (prev.prevCards * prev.fam.card)
      (Nat.mul_pos prev.prevCards_pos prev.fam.card_pos)
      (prev.prevSide * (2 * prev.fam.radius))
      (mul_pos prev.prevSide_pos (by linarith [prev.fam.radius_pos]))
      (by nlinarith [prev.prevSide_pos, prev.prevSide_le, prev.fam.radius_pos, prev.fam.radius_le])

private lemma buildTower_prevCards {n : ℕ} {s α' C₀ r_slack : ℝ} (hr_slack : 0 < r_slack)
    (hgen : ∀ (η δ r_max : ℝ), 0 < η → 0 < δ → 0 < r_max →
      ∃ (F : SingleScaleCubeFamily n) (K : ℕ)
        (f : Fin K → DispersiveSobolevSpace n s),
        F.radius ≤ r_max ∧
        (∀ j : Fin K, Integrable (f j : EuclideanSpace ℝ (Fin n) → ℂ) volume) ∧
        (∑ j : Fin K, ‖f j‖ ^ 2) < η ∧
        (∀ i : Fin F.card, ∀ x ∈ closedInfCube (F.center i) F.radius,
          ∃ (j : Fin K) (t : ℝ), |t| < δ ∧
            1 < ‖fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (f j) x‖) ∧
        (∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), F.radius ≤ r → r ≤ 1 →
          ((@Finset.filter (Fin F.card)
            (fun i ↦ (closedInfCube (F.center i) F.radius ∩ closedInfCube z r).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ) ≤
            C₀ * (F.card : ℝ) * r ^ α')) (k : ℕ) :
    (buildTower hr_slack hgen k).prevCards =
      ∏ j : Fin k, (buildTower hr_slack hgen j).fam.card := by
  induction k with
  | zero => exact (Fin.prod_univ_zero _).symm
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    rfl

private lemma buildTower_prevSide {n : ℕ} {s α' C₀ r_slack : ℝ} (hr_slack : 0 < r_slack)
    (hgen : ∀ (η δ r_max : ℝ), 0 < η → 0 < δ → 0 < r_max →
      ∃ (F : SingleScaleCubeFamily n) (K : ℕ)
        (f : Fin K → DispersiveSobolevSpace n s),
        F.radius ≤ r_max ∧
        (∀ j : Fin K, Integrable (f j : EuclideanSpace ℝ (Fin n) → ℂ) volume) ∧
        (∑ j : Fin K, ‖f j‖ ^ 2) < η ∧
        (∀ i : Fin F.card, ∀ x ∈ closedInfCube (F.center i) F.radius,
          ∃ (j : Fin K) (t : ℝ), |t| < δ ∧
            1 < ‖fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (f j) x‖) ∧
        (∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), F.radius ≤ r → r ≤ 1 →
          ((@Finset.filter (Fin F.card)
            (fun i ↦ (closedInfCube (F.center i) F.radius ∩ closedInfCube z r).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ) ≤
            C₀ * (F.card : ℝ) * r ^ α')) (k : ℕ) :
    (buildTower hr_slack hgen k).prevSide =
      levelSide (fun m ↦ (buildTower hr_slack hgen m).fam) k := by
  induction k with
  | zero => exact (levelSide_zero _).symm
  | succ k ih =>
    rw [levelSide_succ, ← ih]
    rfl

/-- **Single-scale Frostman cube-family to Schrödinger divergence-dimension bridge**:
if `0 < s`, `0 < α'' < α'`, `n - 2 * s < α''`, and there exists `C₀ > 0` such that
for every `η, δ, r_max > 0` there is a `SingleScaleCubeFamily n` `F` with `F.radius ≤ r_max`
and a finite family of integrable frequency packets
`f : Fin K → PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`
with `∑ j, ‖f j‖ ^ 2 < η` covering `⋃ i, closedInfCube (F.center i) F.radius` within time
`|t| < δ` and satisfying the single-scale `α'`-Frostman cube-counting bound with constant `C₀`,
then `ENNReal.ofReal α'' ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s`. -/
theorem ofReal_le_schrodinger_dispersiveDivergenceDim_of_singleScale_cubes
    {n : ℕ} {s α'' α' C₀ : ℝ}
    (hs0 : 0 < s) (hα''0 : 0 < α'') (hα_lt : α'' < α') (hα_sub : (n : ℝ) - 2 * s < α'')
    (hC₀ : 0 < C₀)
    (hgen : ∀ (η δ r_max : ℝ), 0 < η → 0 < δ → 0 < r_max →
      ∃ (F : SingleScaleCubeFamily n) (K : ℕ)
        (f : Fin K → DispersiveSobolevSpace n s),
        F.radius ≤ r_max ∧
        (∀ j : Fin K, Integrable (f j : EuclideanSpace ℝ (Fin n) → ℂ) volume) ∧
        (∑ j : Fin K, ‖f j‖ ^ 2) < η ∧
        (∀ i : Fin F.card, ∀ x ∈ closedInfCube (F.center i) F.radius,
          ∃ (j : Fin K) (t : ℝ), |t| < δ ∧
            1 < ‖fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (f j) x‖) ∧
        (∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), F.radius ≤ r → r ≤ 1 →
          ((@Finset.filter (Fin F.card)
            (fun i ↦ (closedInfCube (F.center i) F.radius ∩ closedInfCube z r).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ) ≤
            C₀ * (F.card : ℝ) * r ^ α')) :
    ENNReal.ofReal α'' ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s := by
  by_contra hnot
  have hlt : dispersiveDivergenceDim (fun r : ℝ ↦ r ^ 2) n s < ENNReal.ofReal α'' :=
    lt_of_not_ge hnot
  rcases exists_r_slack hα_lt hC₀ with ⟨r_slack, hr_slack, _, hr_bound⟩
  let tower := buildTower hr_slack hgen
  let F : ℕ → SingleScaleCubeFamily n := fun k ↦ (tower k).fam
  have hcount : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      (F k).radius ≤ r → r ≤ 1 →
      ((@Finset.filter (Fin (F k).card)
        (fun j ↦ (closedInfCube ((F k).center j) (F k).radius ∩ closedInfCube z r).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ C₀ * ((F k).card : ℝ) * r ^ α' :=
    fun k z r hr1 hr2 ↦ (tower k).counting z r hr1 hr2
  have hslack : ∀ k : ℕ, C₀ * (2 * (F k).radius) ^ (α' - α'') ≤ 1 :=
    fun k ↦ hr_bound (F k).radius (F k).radius_pos (tower k).radius_le
  rcases isFrostmanMeasure_cantorLimitMeasure F hα''0 hα_lt hC₀ hcount hslack with
    ⟨C_F, _, hFrost⟩
  have hprob : IsProbabilityMeasure (cantorLimitMeasure F) :=
    isProbabilityMeasure_cantorLimitMeasure F
  have hB_meas : MeasurableSet (cantorLimitSet F) := (isCompact_cantorLimitSet F).measurableSet
  have hμ_supp : cantorLimitMeasure F (cantorLimitSet F)ᶜ = 0 :=
    cantorLimitMeasure_compl_cantorLimitSet F
  have hμ_pos : 0 < cantorLimitMeasure F (cantorLimitSet F) := by
    rw [cantorLimitMeasure_cantorLimitSet F]; exact zero_lt_one
  rcases exists_fractal_window_bernoulli_contradiction hs0 hα''0.le hα_sub
      (continuous_pow 2).measurable hB_meas hFrost hμ_supp hμ_pos hlt with
    ⟨δ₀, C, hδ₀, hC, hcontra⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max δ₀⁻¹ (C ^ 2))
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hinv_lt_δ₀ : ((k + 1 : ℝ))⁻¹ < δ₀ := by
    have h1 : δ₀⁻¹ < (k + 1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hk.trans (by linarith))
    exact (inv_lt_comm₀ hk1_pos hδ₀).mpr h1
  have hCsq_lt : C ^ 2 * ((k + 1 : ℝ))⁻¹ < 1 := by
    have h2 : C ^ 2 < (k + 1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hk.trans (by linarith))
    rw [mul_inv_lt_iff₀ hk1_pos, one_mul]
    exact h2
  let lvl := tower k
  let W := (j : Fin k) → Fin (F j).card
  let I := W × Fin lvl.count
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hL0 : 0 < levelSide F k := levelSide_pos F k
  have hL1 : levelSide F k ≤ 1 := levelSide_le_one F k
  let hex_p : ∀ p : I, ∃ g : DispersiveSobolevSpace n s,
      Integrable (g : EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      ‖g‖ ^ 2 ≤ (levelSide F k) ^ ((n : ℝ) - 2 * s) * ‖lvl.packets p.2‖ ^ 2 ∧
      ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
        fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) ((levelSide F k) ^ 2 * t) g
          (levelCorner F k p.1 + levelSide F k • y) =
          fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (lvl.packets p.2) y :=
    fun p ↦ exists_fourierDispersiveOp_parabolicRescale hs0.le (lvl.packets p.2)
      (lvl.integrable p.2) (levelCorner F k p.1) hL0 hL1
  let g_raw : I → DispersiveSobolevSpace n s := fun p ↦ Classical.choose (hex_p p)
  have hg_spec : ∀ p : I,
      Integrable (g_raw p : EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      ‖g_raw p‖ ^ 2 ≤ (levelSide F k) ^ ((n : ℝ) - 2 * s) * ‖lvl.packets p.2‖ ^ 2 ∧
      ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
        fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) ((levelSide F k) ^ 2 * t) (g_raw p)
          (levelCorner F k p.1 + levelSide F k • y) =
          fourierDispersiveOp (fun r : ℝ ↦ r ^ 2) t (lvl.packets p.2) y :=
    fun p ↦ Classical.choose_spec (hex_p p)
  let g : Fin (Fintype.card I) → DispersiveSobolevSpace n s := fun idx ↦ g_raw (e.symm idx)
  have hg_int : ∀ idx, Integrable (g idx : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
    fun idx ↦ (hg_spec (e.symm idx)).1
  have hcardW : Fintype.card W = lvl.prevCards := by
    rw [buildTower_prevCards hr_slack hgen k]
    simp [W, F, tower]
  have hside_eq : lvl.prevSide = levelSide F k := buildTower_prevSide hr_slack hgen k
  have hsum_lt : (∑ idx : Fin (Fintype.card I), ‖g idx‖ ^ 2) < ((k + 1 : ℝ))⁻¹ := by
    have hsum_eq : (∑ idx : Fin (Fintype.card I), ‖g idx‖ ^ 2) =
        ∑ w : W, ∑ j : Fin lvl.count, ‖g_raw (w, j)‖ ^ 2 := by
      rw [Fintype.sum_equiv e.symm _ (fun p ↦ ‖g_raw p‖ ^ 2) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
    rw [hsum_eq]
    set M_wt : ℝ := max 1 (lvl.prevSide ^ ((n : ℝ) - 2 * s))
    have hM_wt_pos : 0 < M_wt := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hL_le_M : (levelSide F k) ^ ((n : ℝ) - 2 * s) ≤ M_wt := by
      rw [← hside_eq]; exact le_max_right _ _
    have hterm : ∀ w : W, ∀ j : Fin lvl.count,
        ‖g_raw (w, j)‖ ^ 2 ≤ M_wt * ‖lvl.packets j‖ ^ 2 := fun w j ↦
      (hg_spec (w, j)).2.1.trans (mul_le_mul_of_nonneg_right hL_le_M (sq_nonneg _))
    have hcards_pos : (0 : ℝ) < (lvl.prevCards : ℝ) := Nat.cast_pos.mpr lvl.prevCards_pos
    have hprod_pos : (0 : ℝ) < (lvl.prevCards : ℝ) * M_wt := mul_pos hcards_pos hM_wt_pos
    calc ∑ w : W, ∑ j : Fin lvl.count, ‖g_raw (w, j)‖ ^ 2
        ≤ ∑ _w : W, ∑ j : Fin lvl.count, M_wt * ‖lvl.packets j‖ ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun j _ ↦ hterm w j
      _ = (lvl.prevCards : ℝ) * M_wt * (∑ j : Fin lvl.count, ‖lvl.packets j‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardW, ← Finset.mul_sum,
            mul_assoc]
      _ < (lvl.prevCards : ℝ) * M_wt *
            (((k + 1 : ℝ) * (lvl.prevCards : ℝ) * M_wt)⁻¹) :=
          mul_lt_mul_of_pos_left lvl.norm_sum_lt hprod_pos
      _ = ((k + 1 : ℝ))⁻¹ := by
          field_simp [hk1_pos.ne', hcards_pos.ne', hM_wt_pos.ne']
  have hnorm_bound : C ^ 2 * (∑ idx : Fin (Fintype.card I), ‖g idx‖ ^ 2) < 1 :=
    (mul_lt_mul_of_pos_left hsum_lt (sq_pos_of_pos hC)).trans hCsq_lt
  refine hcontra g hg_int hnorm_bound fun x hx ↦ ?_
  have hx_union : x ∈ levelUnion F (k + 1) := (mem_cantorLimitSet_iff.mp hx) (k + 1)
  rcases mem_levelUnion_iff.mp hx_union with ⟨w', hx_cube⟩
  let w : W := fun j ↦ w' j.castSucc
  let i : Fin (F k).card := w' (Fin.last k)
  rcases levelCube_succ_eq_corner_add_side_image F k w' hx_cube with ⟨y, hy, hxy⟩
  rcases lvl.cover i y hy with ⟨j, t, ht_lt, hbig⟩
  refine ⟨e (w, j), (levelSide F k) ^ 2 * t, ?_, ?_⟩
  · have hLsq_le : (levelSide F k) ^ 2 ≤ 1 := by nlinarith
    calc |(levelSide F k) ^ 2 * t|
        = (levelSide F k) ^ 2 * |t| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hLsq_le (abs_nonneg t)
      _ = |t| := one_mul _
      _ < ((k + 1 : ℝ))⁻¹ := ht_lt
      _ < δ₀ := hinv_lt_δ₀
  · have hg_idx : g (e (w, j)) = g_raw (w, j) := by simp [g]
    rw [hg_idx, hxy, (hg_spec (w, j)).2.2 t y]
    exact hbig

end PaperLib.DispersiveDivergence

end

end
