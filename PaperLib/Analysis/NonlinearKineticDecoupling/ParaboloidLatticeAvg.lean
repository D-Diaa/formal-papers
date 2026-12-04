module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DefBallInfl

/-!
# Weighted Lattice Averages for Paraboloid Ball Inflation

Defines scale-invariant weighted multilinear lattice averages `parabLatticeAvg` and proves the six
transitions (`init`, `l2_to_lq`, `inflate`, `holder_interp`, `l2_orthog`, `lp_to_global`) used in
the Bourgain–Demeter squaring iteration.

## Main declarations

* `MeasureTheory.parabGridCap_subset_center_ball`: ball enclosure for aperture-2 grid caps.
* `MeasureTheory.parabLatticeAvg`, `MeasureTheory.parabLatticeAvg_rpow`: scale-invariant
  weighted multilinear lattice average and its $p$-th power formula.
* `MeasureTheory.parabLatticeAvg_init`, `MeasureTheory.parabLatticeAvg_l2_to_lq`,
  `MeasureTheory.parabLatticeAvg_inflate`, `MeasureTheory.parabLatticeAvg_holder_interp`,
  `MeasureTheory.parabLatticeAvg_l2_orthog`, `MeasureTheory.parabLatticeAvg_lp_to_global`:
  the six transitions driving the Bourgain–Demeter ball-inflation iteration.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal NNReal SchwartzMap

private lemma holderConjugate_inv_ml {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Real.HolderConjugate (1 / θ) (1 / (1 - θ)) :=
  Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_div hθ0]; linarith, by field_simp [hθ0.ne', (sub_pos.mpr hθ1).ne']; ring⟩

private lemma tsum_prodWeight_zero_intPoint_le {n : ℕ} {E : ℝ} (hE : 2 ≤ E) :
    ∑' r : Fin n → ℤ, ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 r)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ n) := by
  have heq : ∀ r : Fin n → ℤ,
      prodWeight E 0 1 (intPoint 1 r) = prodWeight E (0 + intPoint 1 (-r)) 1 0 := fun r ↦ by
    rw [zero_add, prodWeight_sub (c := intPoint 1 (-r)), zero_sub]
    congr 1; ext i; simp [intPoint_apply]
  have htsum : ∑' r : Fin n → ℤ, ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 r)) =
      ∑' r : Fin n → ℤ, ENNReal.ofReal (prodWeight E (0 + intPoint 1 r) 1 0) := by
    simp_rw [heq]
    exact (Equiv.neg (Fin n → ℤ)).tsum_eq
      (fun r ↦ ENNReal.ofReal (prodWeight E (0 + intPoint 1 r) 1 0))
  rw [htsum]
  exact tsum_prodWeight_intPoint_le hE zero_lt_one 0 0

/-- Each scale-`N` paraboloid grid cap of aperture 2 lies inside a closed ball around its lifted
center of radius `4(m + 4) / N`. -/
lemma parabGridCap_subset_center_ball {m N : ℕ} (hN : 1 ≤ N)
    (idx : ParabGridIdx m N) :
    parabGridCap m N 2 idx ⊆
      Metric.closedBall (parabLift (parabGridCenter m N idx))
        ((((m : ℝ) + 4) * (2 : ℝ) ^ 2) / (N : ℝ)) := by
  intro ξ hξ
  rw [mem_parabGridCap_iff] at hξ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let c := parabGridCenter m N idx
  have hcoord : ∀ i : Fin m, |ξ i.castSucc - c i| ≤ 2 / (N : ℝ) := hξ.1
  have hlast : |ξ (Fin.last m) - parabLift c (Fin.last m)| ≤ (4 * (m : ℝ) + 2) / (N : ℝ) := by
    have hsplit : ξ (Fin.last m) - parabLift c (Fin.last m) =
        (ξ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ)) +
        (hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ) -
          hypersurfaceStdParaboloid m c) := by
      rw [parabLift_last]; ring
    have h1 : |ξ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ)| ≤
        2 / (N : ℝ) := by
      have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      exact hξ.2.trans (div_le_div_of_nonneg_left (by norm_num) hN_pos hsq)
    have h2 : |hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ) -
          hypersurfaceStdParaboloid m c| ≤ 4 * (m : ℝ) / (N : ℝ) := by
      rw [hypersurfaceStdParaboloid_eq_sum, hypersurfaceStdParaboloid_eq_sum, ← mul_sub,
        ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsum : |∑ i : Fin m, ((hypersurfaceHorizProj ξ i) ^ 2 - (c i) ^ 2)| ≤
          8 * (m : ℝ) / (N : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin m, |(hypersurfaceHorizProj ξ i) ^ 2 - (c i) ^ 2|
            ≤ ∑ _i : Fin m, 8 / (N : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [hypersurfaceHorizProj_apply, sq_sub_sq, abs_mul]
              have hci : |c i| ≤ 1 := abs_parabGridCenter_le_one hN idx i
              have hdi : |ξ i.castSucc - c i| ≤ 2 / (N : ℝ) := hcoord i
              have hadd : |ξ i.castSucc + c i| ≤ 4 := by
                have htri := abs_add_le (ξ i.castSucc - c i) (2 * c i)
                have heq : ξ i.castSucc - c i + 2 * c i = ξ i.castSucc + c i := by ring
                have h2c : |2 * c i| = 2 * |c i| := by rw [abs_mul, abs_of_pos zero_lt_two]
                rw [heq, h2c] at htri
                have h2N : 2 / (N : ℝ) ≤ 2 := div_le_self (by norm_num) hN_ge1
                linarith
              calc |ξ i.castSucc + c i| * |ξ i.castSucc - c i|
                  ≤ 4 * (2 / (N : ℝ)) :=
                    mul_le_mul hadd hdi (abs_nonneg _) (by norm_num)
                _ = 8 / (N : ℝ) := by ring
          _ = 8 * (m : ℝ) / (N : ℝ) := by simp; ring
      have hhalf : (1 / 2 : ℝ) * (8 * (m : ℝ) / (N : ℝ)) = 4 * (m : ℝ) / (N : ℝ) := by ring
      linarith
    rw [hsplit]
    have htri := abs_add_le
      (ξ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ))
      (hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ) - hypersurfaceStdParaboloid m c)
    linarith [show (4 * (m : ℝ) + 2) / (N : ℝ) = 2 / (N : ℝ) + 4 * (m : ℝ) / (N : ℝ) by ring]
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖ξ - parabLift c‖ ^ 2 ≤ ((((m : ℝ) + 4) * (2 : ℝ) ^ 2) / (N : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, parabLift_castSucc]
    have hsum : ∑ i : Fin m, |ξ i.castSucc - c i| ^ 2 ≤ 4 * (m : ℝ) / (N : ℝ) ^ 2 := by
      calc ∑ i : Fin m, |ξ i.castSucc - c i| ^ 2
          ≤ ∑ _i : Fin m, (2 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = 4 * (m : ℝ) / (N : ℝ) ^ 2 := by simp [div_pow]; ring
    have hlast_sq : |ξ (Fin.last m) - parabLift c (Fin.last m)| ^ 2 ≤
        ((4 * (m : ℝ) + 2) / (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hlast 2
    have hnum : 4 * (m : ℝ) + (4 * (m : ℝ) + 2) ^ 2 ≤ (((m : ℝ) + 4) * (2 : ℝ) ^ 2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (N : ℝ))
    calc ∑ i : Fin m, |ξ i.castSucc - c i| ^ 2 + |ξ (Fin.last m) - parabLift c (Fin.last m)| ^ 2
        ≤ 4 * (m : ℝ) / (N : ℝ) ^ 2 + ((4 * (m : ℝ) + 2) / (N : ℝ)) ^ 2 := add_le_add hsum hlast_sq
      _ = (4 * (m : ℝ) + (4 * (m : ℝ) + 2) ^ 2) / (N : ℝ) ^ 2 := by rw [div_pow, add_div]
      _ ≤ ((((m : ℝ) + 4) * (2 : ℝ) ^ 2) ^ 2) / (N : ℝ) ^ 2 := hdiv
      _ = ((((m : ℝ) + 4) * (2 : ℝ) ^ 2) / (N : ℝ)) ^ 2 := by rw [div_pow]
  nlinarith [norm_nonneg (ξ - parabLift c),
    show (0 : ℝ) ≤ (((m : ℝ) + 4) * (2 : ℝ) ^ 2) / (N : ℝ) by positivity]

/-! ### Section 1: Weighted Lattice Averages and the Six Transitions -/

section ParabLatticeAvg

/-- Scale-invariant weighted multilinear lattice average at spatial scale `L`, inner norm `L^q`,
outer norm `L^p`, and polynomial weight decay `E`. -/
noncomputable def parabLatticeAvg {m : ℕ} (p E L q : ℝ) {ι : Type*}
    (S : Fin (m + 1) → Finset ι)
    (g : Fin (m + 1) → ι → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : ℝ≥0∞ :=
  (ENNReal.ofReal (L ^ (m + 1)) *
    ∑' n : Fin (m + 1) → ℤ,
      (∏ j : Fin (m + 1),
        (∑ θ ∈ S j,
          (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E (intPoint L n) L) ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
        (p / ((m : ℝ) + 1))) ^ (1 / p)

/-- Explicit formula for `parabLatticeAvg p E L q S g ^ p` when `p > 0`. -/
lemma parabLatticeAvg_rpow {m : ℕ} {p E L q : ℝ} (hp : 0 < p) {ι : Type*}
    (S : Fin (m + 1) → Finset ι)
    (g : Fin (m + 1) → ι → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    parabLatticeAvg p E L q S g ^ p =
      ENNReal.ofReal (L ^ (m + 1)) *
        ∑' n : Fin (m + 1) → ℤ,
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j,
              (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
                eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                  (prodWeightMeasure E (intPoint L n) L) ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
            (p / ((m : ℝ) + 1)) := by
  rw [parabLatticeAvg, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Transition 1 (`init`): bound the global multilinear `L^p` norm by `N^{m/2}` times the scale-`N`
weighted `L^2` lattice average via local Bernstein on `N`-caps. -/
lemma parabLatticeAvg_init {m : ℕ} {p E : ℝ} (hp2 : 2 ≤ p) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ (S : Fin (m + 1) → Finset (ParabGridIdx m N))
        (g : Fin (m + 1) → ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ j, ∀ θ ∈ S j, Function.support
          ((𝓕 (g j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m N 2 θ) →
        (∫⁻ x, (∏ j : Fin (m + 1),
            ‖(∑ θ ∈ S j, (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ) ^
              (p / ((m : ℝ) + 1))) ^ (1 / p) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ ((m : ℝ) / 2)) *
            parabLatticeAvg p E (N : ℝ) 2 S g := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨C_B, hC_B_pos, hB⟩ := weighted_bernstein_l2_to_lp (m + 1) hE hp2
  let R₀ : ℝ := ((m : ℝ) + 4) * (2 : ℝ) ^ 2
  have hR₀_ge1 : 1 ≤ R₀ := by dsimp only [R₀]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  let C_w : ℝ := (2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ) / p)
  let C : ℝ := C_w * C_B * R₀ ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p))
  have hC_pos : 0 < C := by dsimp only [C, C_w]; positivity
  refine ⟨C, hC_pos, fun {N} hN S g hsupp ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let Q : (Fin (m + 1) → ℤ) → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun n ↦
    {x | ∀ i, (N : ℝ) * (n i : ℝ) ≤ x i ∧ x i < (N : ℝ) * ((n i : ℝ) + 1)}
  have hQ_meas : ∀ n, MeasurableSet (Q n) := fun n ↦
    measurableSet_euclidIco (fun i ↦ (N : ℝ) * (n i : ℝ)) (fun i ↦ (N : ℝ) * ((n i : ℝ) + 1))
  have hQ_disj : Pairwise (fun n₁ n₂ : Fin (m + 1) → ℤ ↦ Disjoint (Q n₁) (Q n₂)) := by
    intro n₁ n₂ hne; rw [Set.disjoint_left]; intro x h1 h2
    apply hne; funext i
    have hlt1 : n₁ i < n₂ i + 1 := by exact_mod_cast (by nlinarith [(h1 i).1, (h2 i).2] :
      (n₁ i : ℝ) < (n₂ i : ℝ) + 1)
    have hlt2 : n₂ i < n₁ i + 1 := by exact_mod_cast (by nlinarith [(h2 i).1, (h1 i).2] :
      (n₂ i : ℝ) < (n₁ i : ℝ) + 1)
    omega
  have hQ_union : (⋃ n : Fin (m + 1) → ℤ, Q n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Q, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i ↦ ⌊x i / (N : ℝ)⌋, fun i ↦
      ⟨(le_div_iff₀' hN_pos).mp (Int.floor_le _),
        (div_lt_iff₀' hN_pos).mp (Int.lt_floor_add_one _)⟩⟩
  let F : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
    fun j ↦ ∑ θ ∈ S j, (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
  have hF_cont : ∀ j, Continuous (F j) := fun j ↦ by
    dsimp only [F]; convert continuous_finsetSum (S j) fun θ _ ↦ (g j θ).continuous using 1
    ext x; simp
  have hcube : ∀ n : Fin (m + 1) → ℤ,
      ∫⁻ x in Q n, (∏ j : Fin (m + 1), ‖F j x‖ₑ) ^ (p / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal ((C * (N : ℝ) ^ ((m : ℝ) / 2)) ^ p) *
          ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
            (∏ j : Fin (m + 1),
              (∑ θ ∈ S j,
                (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
                  eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                    (prodWeightMeasure E (intPoint (N : ℝ) n) (N : ℝ)) ^ (2 : ℝ)) ^
                  (2 / (2 : ℝ))) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) := by
    intro n
    have hhol := lintegral_prod_rpow_le_prod_lintegral (volume.restrict (Q n))
      (fun j x ↦ ‖F j x‖ₑ ^ p) (fun j ↦ ((hF_cont j).eNorm.measurable.pow_const p).aemeasurable)
    have hLHS_eq : ∀ x, (∏ j : Fin (m + 1), ‖F j x‖ₑ) ^ (p / ((m : ℝ) + 1)) =
        (∏ j : Fin (m + 1), ‖F j x‖ₑ ^ p) ^ (1 / ((m + 1 : ℕ) : ℝ)) := fun x ↦ by
      rw [← ennreal_rpow_finset_prod _ _ hp0.le, ← ENNReal.rpow_mul, Nat.cast_add, Nat.cast_one,
        mul_one_div]
    simp_rw [hLHS_eq]
    refine hhol.trans ?_
    let μ_p := prodWeightMeasure (E * (p / 2)) (intPoint (N : ℝ) n) (N : ℝ)
    let μ_2 := prodWeightMeasure E (intPoint (N : ℝ) n) (N : ℝ)
    have hfac_j : ∀ j, ∫⁻ x in Q n, ‖F j x‖ₑ ^ p ≤
        (ENNReal.ofReal (C * (N : ℝ) ^ ((m : ℝ) / 2)) *
          ENNReal.ofReal ((N : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)) *
          (∑ θ ∈ S j, ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) 2 μ_2 ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)) ^ p := fun j ↦ by
      have hdom : ∫⁻ x in Q n, ‖F j x‖ₑ ^ p ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ))) *
            eLpNorm (F j) (ENNReal.ofReal p) μ_p ^ p := by
        rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hN_pos hp0 _ (hF_cont j),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' (hQ_meas n) fun x hx ↦ ?_).trans
          (setLIntegral_le_lintegral (Q n) _)
        have hclose : ∀ i : Fin (m + 1), |x i - intPoint (N : ℝ) n i| ≤ (N : ℝ) := fun i ↦ by
          rw [intPoint_apply, abs_le]
          exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
        have hge := prodWeight_ge_on_cube (by positivity : 0 ≤ E * (p / 2)) hN_pos hclose
        have hmul1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ)) *
            prodWeight (E * (p / 2)) (intPoint (N : ℝ) n) (N : ℝ) x := by
          have hinv : (2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-(E * (p / 2)) * ((m + 1 : ℕ) : ℝ)) = 1 := by
            rw [← Real.rpow_add zero_lt_two]; simp [neg_mul]
          calc (1 : ℝ) = (2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ)) *
                  (2 : ℝ) ^ (-(E * (p / 2)) * ((m + 1 : ℕ) : ℝ)) := hinv.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)
        calc ‖F j x‖ₑ ^ p = ENNReal.ofReal 1 * ‖F j x‖ₑ ^ p := by simp
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ)) *
                prodWeight (E * (p / 2)) (intPoint (N : ℝ) n) (N : ℝ) x) * ‖F j x‖ₑ ^ p :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal hmul1) _
          _ = ENNReal.ofReal ((2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ))) *
                (ENNReal.ofReal (prodWeight (E * (p / 2)) (intPoint (N : ℝ) n) (N : ℝ) x) *
                  ‖F j x‖ₑ ^ p) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      have hcs := eLpNorm_finset_sum_le_cs_measure μ_p (S j)
        (fun θ ↦ (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
      have hcard : ((S j).card : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ ((m : ℝ) / 2) := by
        have hle : ((S j).card : ℝ) ≤ (N : ℝ) ^ m := by
          simpa [Fintype.card_fun, Fintype.card_fin] using
            (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (S j))
        calc ((S j).card : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((N : ℝ) ^ m) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
          _ = (N : ℝ) ^ ((m : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, mul_one_div]
      have hbern_θ : ∀ θ ∈ S j,
          eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) μ_p ≤
            ENNReal.ofReal (C_B * (R₀ / (N : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p))) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) 2 μ_2 := fun θ hθ ↦
        hB (div_pos (by linarith) hN_pos) hN_pos
          (by rw [div_mul_cancel₀ _ hN_pos.ne']; exact hR₀_ge1)
          (intPoint (N : ℝ) n) (parabLift (parabGridCenter m N θ)) (g j θ)
          ((hsupp j θ hθ).trans (parabGridCap_subset_center_ball hN θ))
      have hnorm : eLpNorm (F j) (ENNReal.ofReal p) μ_p ≤
          ENNReal.ofReal (C_B * R₀ ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p)) *
              (N : ℝ) ^ ((m : ℝ) / 2) * (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)) *
            (∑ θ ∈ S j, ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) 2 μ_2 ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) := by
        refine hcs.trans ?_
        have hsum_b : ∑ θ ∈ S j, eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) μ_p ^ (2 : ℝ) ≤
            ENNReal.ofReal
              (C_B * (R₀ / (N : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p))) ^ (2 : ℝ) *
              ∑ θ ∈ S j, eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) 2 μ_2 ^ (2 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun θ hθ ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
          exact ENNReal.rpow_le_rpow (hbern_θ θ hθ) zero_le_two
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hcard)
          (ENNReal.rpow_le_rpow hsum_b (by norm_num))).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc]
        have hpull_N : (∑ θ ∈ S j, ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) 2 μ_2 ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹ ^ (1 / 2 : ℝ)) *
              (∑ θ ∈ S j, eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) 2 μ_2 ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) := by
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        rw [hpull_N, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hdiv_rpow : (R₀ / (N : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p)) =
            R₀ ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p)) *
              ((N : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) * ((N : ℝ) ^ (m + 1))⁻¹ ^ (1 / 2 : ℝ)) := by
          rw [Real.div_rpow (by linarith) hN_pos.le, Real.inv_rpow (pow_nonneg hN_pos.le _),
            ← Real.rpow_natCast (N : ℝ) (m + 1), ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos, div_eq_mul_inv,
            ← Real.rpow_neg hN_pos.le]
          congr 2; ring
        rw [hdiv_rpow]; ring
      refine hdom.trans ?_
      have hCw_p : ENNReal.ofReal ((2 : ℝ) ^ ((E * (p / 2)) * ((m + 1 : ℕ) : ℝ))) =
          ENNReal.ofReal C_w ^ p := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
        dsimp only [C_w]; rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hp0.ne']
      rw [hCw_p, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      refine ENNReal.rpow_le_rpow ((mul_le_mul_right hnorm _).trans_eq ?_) hp0.le
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2; dsimp only [C]; ring
    refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac_j j)
      (by positivity)).trans_eq ?_
    rw [← ennreal_rpow_finset_prod _ _ hp0.le, ← ENNReal.rpow_mul,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show ((m + 1 : ℕ) : ℝ) * (p * (1 / ((m + 1 : ℕ) : ℝ))) = p by
        field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity],
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← Real.rpow_mul hN_pos.le, div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    congr 1
    simp only [μ_2, ENNReal.ofReal_ofNat, div_self (two_ne_zero (α := ℝ)), ENNReal.rpow_one,
      Nat.cast_add, Nat.cast_one, mul_one_div]
  have htsum : ∫⁻ x, (∏ j : Fin (m + 1), ‖F j x‖ₑ) ^ (p / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal ((C * (N : ℝ) ^ ((m : ℝ) / 2)) ^ p) *
        parabLatticeAvg p E (N : ℝ) 2 S g ^ p := by
    rw [← setLIntegral_univ, ← hQ_union, lintegral_iUnion hQ_meas hQ_disj,
      parabLatticeAvg_rpow hp0, ← mul_assoc, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hcube
  have hfin := ENNReal.rpow_le_rpow htsum (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hfin
  exact hfin

/-- Transition 2 (`l2_to_lq`): weighted Hölder raises the inner norm from $L^2$ to $L^q$ ($2 \le q$)
with scale-independent constant $4^{(m + 1)(1/2 - 1/q)}$. -/
lemma parabLatticeAvg_l2_to_lq {m : ℕ} {p E L q : ℝ} (hp : 0 < p) (hE : 2 ≤ E) (hL : 0 < L)
    (hq2 : 2 ≤ q) {ι : Type*} (S : Fin (m + 1) → Finset ι)
    (g : Fin (m + 1) → ι → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    parabLatticeAvg p E L 2 S g ≤
      ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / q))) *
        parabLatticeAvg p E L q S g := by
  have hq0 : 0 < q := by linarith
  have hexp : 0 ≤ 1 / 2 - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hq2)
  have hpow : parabLatticeAvg p E L 2 S g ^ p ≤
      ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / q))) ^ p *
        parabLatticeAvg p E L q S g ^ p := by
    rw [parabLatticeAvg_rpow hp, parabLatticeAvg_rpow hp, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    have hfac : ∀ j,
        (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
          eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
            (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / q))) *
          (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E (intPoint L n) L) ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ) := fun j ↦ by
      have hsum : ∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
              (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ)) ≤
          ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / q))) ^ (2 : ℝ) *
            ∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E (intPoint L n) L) ^ q) ^ (2 / q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun θ _ ↦ ?_
        have hhol := eLpNorm_prodWeightMeasure_le_of_le hE hL zero_lt_two hq2 (intPoint L n)
          (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        have hsq := ENNReal.rpow_le_rpow hhol zero_le_two
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two] at hsq
        rw [div_self (two_ne_zero (α := ℝ)), ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 / q),
          ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
        refine (mul_le_mul_right hsq _).trans_eq ?_
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow zero_le_four hL.le, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (pow_nonneg hL.le _), ← Real.rpow_natCast L (m + 1),
          ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le,
          ← Real.rpow_neg hL.le, ← Real.rpow_neg hL.le]
        have hL_eq : L ^ (-((m + 1 : ℕ) : ℝ)) * L ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / q) * 2) =
            L ^ (-(((m + 1 : ℕ) : ℝ) * (2 / q))) := by
          rw [← Real.rpow_add hL]; congr 1; ring
        rw [mul_left_comm, hL_eq]
      refine (ENNReal.rpow_le_rpow hsum (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac j) (by positivity)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((m + 1 : ℕ) : ℝ) * (p / ((m : ℝ) + 1)) = p by
        push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]]
  have hfin := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne'] at hfin
  simpa only [ENNReal.rpow_one] using hfin

/-- Transition 3 (`inflate`): global weighted ball inflation from spatial scale $N$ to $N^2$
with $E_{\text{in}} = E_{\text{out}} + 4(m + 2)$. -/
lemma parabLatticeAvg_inflate {m : ℕ} (hm : 1 ≤ m) {p E_out ν ε : ℝ}
    (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hE : 0 ≤ E_out) (hν : 0 < ν) (hε : 0 < ε) :
    let q : ℝ := max 2 (p * (m : ℝ) / ((m : ℝ) + 1))
    let E_in : ℝ := E_out + 4 * ((m : ℝ) + 2)
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ (S : Fin (m + 1) → Finset (ParabGridIdx m N))
        (g : Fin (m + 1) → ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ j, ∀ θ ∈ S j, Function.support
          ((𝓕 (g j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m N 2 θ) →
        (∀ θ : Fin (m + 1) → ParabGridIdx m N, (∀ j, θ j ∈ S j) →
          ν ≤ |(paraboloidNormalMatrix (fun j ↦ parabGridCenter m N (θ j))).det|) →
        parabLatticeAvg p E_in (N : ℝ) q S g ≤
          ENNReal.ofReal (C * (N : ℝ) ^ ε) * parabLatticeAvg p E_out ((N : ℝ) ^ 2) q S g := by
  intro q E_in
  have hp0 : 0 < p := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq2 : 2 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hq_le_p : q ≤ p := max_le hp2 (by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; nlinarith)
  have hE_in : 0 ≤ E_in := by dsimp only [E_in]; positivity
  obtain ⟨C_sh, hC_sh_pos, hsharp⟩ :=
    ball_inflation_sharp hm hp2 hp_hi hE hν (mul_pos hε hp0)
  let C_p : ℝ := (2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (p / q)) *
    ((4 : ℝ) ^ (m + 1)) ^ ((p / 2 - 1) + ((m : ℝ) + 1)) * C_sh
  have hC_p_pos : 0 < C_p := by dsimp only [C_p]; positivity
  refine ⟨C_p ^ (1 / p), Real.rpow_pos_of_pos hC_p_pos _, fun {N} hN S g hsupp htrans ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let gTr : (Fin (m + 1) → ℤ) → Fin (m + 1) → ParabGridIdx m N →
      𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun r j θ ↦ translateSchwartz (intPoint (N : ℝ) r) (g j θ)
  let Q : (Fin (m + 1) → ℤ) → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun n ↦
    {x | ∀ i, (N : ℝ) * (n i : ℝ) ≤ x i ∧ x i < (N : ℝ) * ((n i : ℝ) + 1)}
  let Z : Fin (m + 1) → (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun j n r ↦
    ∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) * ∫⁻ x in Q n, ‖gTr r j θ x‖ₑ ^ q) ^ (2 / q)
  let E_mid : ℝ := E_in * (p / q) - (p - 2)
  have hE_mid_nn : 0 ≤ E_mid := by
    have hp_sub : p - 2 ≤ 4 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : p ≤ 2 + 4 / (m : ℝ) := hp_hi.trans_eq (by field_simp [hm_pos.ne']; ring)
      have : 4 / (m : ℝ) ≤ 4 := div_le_self (by norm_num) hm1
      linarith
    have hpq1 : 1 ≤ p / q := (one_le_div hq0).mpr hq_le_p
    dsimp only [E_mid, E_in]; nlinarith
  have hstep_n : ∀ n : Fin (m + 1) → ℤ,
      (∏ j : Fin (m + 1),
        (∑ θ ∈ S j,
          (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_in (intPoint (N : ℝ) n) (N : ℝ)) ^ q) ^ (2 / q)) ^
          (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (p / q)) *
          ((4 : ℝ) ^ (m + 1)) ^ (p / 2 - 1)) *
        ∑' rvec : Fin (m + 1) → (Fin (m + 1) → ℤ),
          (∏ j : Fin (m + 1),
            ENNReal.ofReal (prodWeight (E_mid / ((m : ℝ) + 1)) 0 1 (intPoint 1 (rvec j)))) *
          (∏ j : Fin (m + 1), Z j n (rvec j) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) := by
    intro n
    have hfac_j : ∀ j,
        (∑ θ ∈ S j,
          (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_in (intPoint (N : ℝ) n) (N : ℝ)) ^ q) ^ (2 / q)) ^ (p / 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (p / q)) *
            ((4 : ℝ) ^ (m + 1)) ^ (p / 2 - 1)) *
          ∑' r : Fin (m + 1) → ℤ,
            ENNReal.ofReal (prodWeight E_mid 0 1 (intPoint 1 r)) * Z j n r ^ (p / 2) := fun j ↦ by
      have hsplit_θ : ∀ θ ∈ S j,
          (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_in (intPoint (N : ℝ) n) (N : ℝ)) ^ q) ^ (2 / q) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (2 / q))) *
            ∑' r : Fin (m + 1) → ℤ,
              ENNReal.ofReal (prodWeight (E_in * (2 / q)) 0 1 (intPoint 1 r)) *
                (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) * ∫⁻ x in Q n, ‖gTr r j θ x‖ₑ ^ q) ^
                  (2 / q) := fun θ _ ↦ by
        have hcube := eLpNorm_prodWeightMeasure_le_tsum_cube hE_in hN_pos hq0 n (g j θ)
        have htr_int : ∀ r : Fin (m + 1) → ℤ,
            ∫⁻ x in {x : EuclideanSpace ℝ (Fin (m + 1)) |
                ∀ i, (N : ℝ) * ((n i + r i : ℤ) : ℝ) ≤ x i ∧
                  x i < (N : ℝ) * (((n i + r i : ℤ) : ℝ) + 1)}, ‖g j θ x‖ₑ ^ q =
              ∫⁻ x in Q n, ‖gTr r j θ x‖ₑ ^ q := fun r ↦ by
          let Qnr : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
            {x | ∀ i, (N : ℝ) * ((n i + r i : ℤ) : ℝ) ≤ x i ∧
              x i < (N : ℝ) * (((n i + r i : ℤ) : ℝ) + 1)}
          have hset : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x + intPoint (N : ℝ) r) ⁻¹'
              Qnr = Q n := by
            ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Qnr, Q, WithLp.ofLp_add,
              Pi.add_apply, intPoint_apply, Int.cast_add]
            exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
              fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
          have h1 := lintegral_add_right_eq_self (μ := volume)
            (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
              Qnr.indicator (fun z ↦ ‖g j θ z‖ₑ ^ q) x) (intPoint (N : ℝ) r)
          rw [lintegral_indicator (measurableSet_euclidIco _ _)] at h1
          rw [← h1]
          have h2 : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
              Qnr.indicator (fun z ↦ ‖g j θ z‖ₑ ^ q) (x + intPoint (N : ℝ) r)) =
              (Q n).indicator (fun x ↦ ‖gTr r j θ x‖ₑ ^ q) := by
            ext x; by_cases hx : x ∈ Q n
            · have hx' : x + intPoint (N : ℝ) r ∈ Qnr := by rwa [← hset] at hx
              simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx', gTr, translateSchwartz_apply]
            · have hx' : x + intPoint (N : ℝ) r ∉ Qnr := by rwa [← hset] at hx
              simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
          rw [h2, lintegral_indicator (measurableSet_euclidIco _ _)]
        simp_rw [htr_int] at hcube
        have hmul := mul_le_mul_right hcube (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹))
        rw [mul_left_comm, ← ENNReal.tsum_mul_left] at hmul
        have hrpow := (ENNReal.rpow_le_rpow hmul (by positivity : (0 : ℝ) ≤ 2 / q)).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))
        refine hrpow.trans ((mul_le_mul_right (tsum_rpow_le_tsum_rpow _ (by positivity)
          ((div_le_one hq0).mpr hq2)) _).trans_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two]
        congr 1
        refine tsum_congr fun r ↦ ?_
        rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (prodWeight_nonneg zero_lt_one _ _) (by positivity),
          prodWeight_rpow E_in 0 zero_lt_one]
      have hsum_j : ∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_in (intPoint (N : ℝ) n) (N : ℝ)) ^ q) ^ (2 / q) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (2 / q))) *
            ∑' r : Fin (m + 1) → ℤ,
              ENNReal.ofReal (prodWeight 2 0 1 (intPoint 1 r)) *
                (ENNReal.ofReal (prodWeight (E_in * (2 / q) - 2) 0 1 (intPoint 1 r)) *
                  Z j n r) := by
        calc _ ≤ ∑ θ ∈ S j, ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (2 / q))) *
                ∑' r : Fin (m + 1) → ℤ,
                  ENNReal.ofReal (prodWeight (E_in * (2 / q)) 0 1 (intPoint 1 r)) *
                    (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
                      ∫⁻ x in Q n, ‖gTr r j θ x‖ₑ ^ q) ^ (2 / q) :=
              Finset.sum_le_sum hsplit_θ
          _ = ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (2 / q))) *
                ∑' r : Fin (m + 1) → ℤ,
                  ENNReal.ofReal (prodWeight (E_in * (2 / q)) 0 1 (intPoint 1 r)) * Z j n r := by
              rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
              congr 1; exact tsum_congr fun r ↦ (Finset.mul_sum _ _ _).symm
          _ = _ := by
              congr 1; refine tsum_congr fun r ↦ ?_
              rw [← mul_assoc, ← ENNReal.ofReal_mul (prodWeight_nonneg zero_lt_one _ _),
                ← prodWeight_add_exp _ _ 0 zero_lt_one]
              congr 3; ring
      have hpow_j := ENNReal.rpow_le_rpow hsum_j (by positivity : (0 : ℝ) ≤ p / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        show E_in * ((m + 1 : ℕ) : ℝ) * (2 / q) * (p / 2) = E_in * ((m + 1 : ℕ) : ℝ) * (p / q) by
          field_simp [hq0.ne']] at hpow_j
      have hwh := tsum_inner_le_weight_mul_Lp
        (fun r : Fin (m + 1) → ℤ ↦ ENNReal.ofReal (prodWeight 2 0 1 (intPoint 1 r)))
        (fun r ↦ ENNReal.ofReal (prodWeight (E_in * (2 / q) - 2) 0 1 (intPoint 1 r)) * Z j n r)
        (by linarith : (1 : ℝ) ≤ p / 2)
      have hu_sum : ∑' r : Fin (m + 1) → ℤ, ENNReal.ofReal (prodWeight 2 0 1 (intPoint 1 r)) ≤
          ENNReal.ofReal ((4 : ℝ) ^ (m + 1)) :=
        tsum_prodWeight_zero_intPoint_le le_rfl
      have hstep := hwh.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hu_sum (by linarith)) _)
      refine hpow_j.trans ((mul_le_mul_right hstep _).trans_eq ?_)
      rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; refine tsum_congr fun r ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
        ENNReal.ofReal_rpow_of_nonneg (prodWeight_nonneg zero_lt_one _ _) (by positivity),
        prodWeight_rpow _ 0 zero_lt_one,
        ← ENNReal.ofReal_mul (prodWeight_nonneg zero_lt_one _ _),
        ← prodWeight_add_exp _ _ 0 zero_lt_one]
      congr 3; dsimp only [E_mid]; field_simp [hq0.ne']; ring
    have hLHS_rew : (∏ j : Fin (m + 1),
          (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_in (intPoint (N : ℝ) n) (N : ℝ)) ^ q) ^ (2 / q)) ^
            (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) =
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_in (intPoint (N : ℝ) n) (N : ℝ)) ^ q) ^ (2 / q)) ^
            (p / 2)) ^ (1 / ((m : ℝ) + 1)) := by
      rw [← ennreal_rpow_finset_prod _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ennreal_rpow_finset_prod _ _ (by positivity : (0 : ℝ) ≤ p / 2),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 1; ring
    rw [hLHS_rew]
    refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac_j j)
      (by positivity)).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 by
        push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity], ENNReal.rpow_one,
      tsum_pi_prod]
    refine mul_le_mul_right ((tsum_rpow_le_tsum_rpow _ (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))).trans_eq ?_) _
    refine tsum_congr fun rvec ↦ ?_
    rw [Finset.prod_mul_distrib, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ennreal_rpow_finset_prod _ _ (by positivity)]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (prodWeight_nonneg zero_lt_one _ _) (by positivity),
        prodWeight_rpow E_mid 0 zero_lt_one, mul_one_div]
    · rw [← ennreal_rpow_finset_prod _ _ (by positivity : (0 : ℝ) ≤ p / 2),
        ← ennreal_rpow_finset_prod _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 1; ring
  have hinner_rvec : ∀ rvec : Fin (m + 1) → (Fin (m + 1) → ℤ),
      ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
        ∑' n : Fin (m + 1) → ℤ,
          (∏ j : Fin (m + 1), Z j n (rvec j) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal (C_sh * (N : ℝ) ^ (ε * p)) *
        (∏ j : Fin (m + 1),
          ENNReal.ofReal (prodWeight (E_out * (p / (q * ((m : ℝ) + 1)))) 0 1
            (intPoint 1 (rvec j)))⁻¹) *
        parabLatticeAvg p E_out ((N : ℝ) ^ 2) q S g ^ p := by
    intro rvec
    let e : (Fin (m + 1) → ℤ) × (Fin (m + 1) → Fin N) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p ↦ fun i ↦ (N : ℤ) * p.1 i + (p.2 i : ℤ)
        invFun := fun n ↦ (fun i ↦ n i / (N : ℤ),
          fun i ↦ ⟨(n i % (N : ℤ)).toNat, by
            have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
            have h1 : 0 ≤ n i % (N : ℤ) := Int.emod_nonneg _ hN0.ne'
            have h2 : n i % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN0
            omega⟩)
        left_inv := fun ⟨k, b⟩ ↦ by
          have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.ext ?_)
          · dsimp only
            rw [Int.mul_add_ediv_left _ _ hN0.ne',
              Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (b i).isLt), add_zero]
          · dsimp only
            rw [Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (b i).isLt)]
            exact Int.toNat_natCast _
        right_inv := fun n ↦ funext fun i ↦ by
          have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
          dsimp only
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN0.ne'), Int.mul_ediv_add_emod] }
    rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
    conv_rhs => rw [parabLatticeAvg_rpow hp0, ← mul_assoc, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    rw [tsum_fintype]
    have hQ_eq : ∀ b : Fin (m + 1) → Fin N,
        Q (e (k, b)) = {y : EuclideanSpace ℝ (Fin (m + 1)) |
          ∀ i, intPoint ((N : ℝ) ^ 2) k i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
            y i < intPoint ((N : ℝ) ^ 2) k i + ((b i : ℝ) + 1) * (N : ℝ)} := fun b ↦ by
      ext y; simp only [Q, e, Equiv.coe_fn_mk, intPoint_apply, Set.mem_ofPred_eq, Int.cast_add,
        Int.cast_mul, Int.cast_natCast]
      exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩,
        fun h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩⟩
    have hsupp_tr : ∀ j, ∀ θ ∈ S j, Function.support
        ((𝓕 (gTr (rvec j) j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m N 2 θ := fun j θ hθ ξ hξ ↦ by
      dsimp only [gTr] at hξ
      rw [mem_support_fourier_translateSchwartz_iff] at hξ
      exact hsupp j θ hθ hξ
    have hsh := hsharp hN (intPoint ((N : ℝ) ^ 2) k) S (fun j θ ↦ gTr (rvec j) j θ) hsupp_tr htrans
    have hLHS_match : ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
        ∑ b : Fin (m + 1) → Fin N,
          (∏ j : Fin (m + 1), Z j (e (k, b)) (rvec j) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) =
        ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
        ∑ b : Fin (m + 1) → Fin N,
          (∏ j : Fin (m + 1), (∑ θ ∈ S j, (ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
              ∀ i, intPoint ((N : ℝ) ^ 2) k i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                y i < intPoint ((N : ℝ) ^ 2) k i + ((b i : ℝ) + 1) * (N : ℝ)},
              ‖gTr (rvec j) j θ y‖ₑ ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) := by
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Z, hQ_eq b]
    rw [hLHS_match]
    refine hsh.trans ?_
    have hundo : (∏ j : Fin (m + 1),
          (∑ θ ∈ S j, (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
            eLpNorm (gTr (rvec j) j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_out (intPoint ((N : ℝ) ^ 2) k) ((N : ℝ) ^ 2)) ^ q) ^ (2 / q)) ^
            (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
        (∏ j : Fin (m + 1),
          ENNReal.ofReal (prodWeight (E_out * (p / (q * ((m : ℝ) + 1)))) 0 1
            (intPoint 1 (rvec j)))⁻¹) *
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j, (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_out (intPoint ((N : ℝ) ^ 2) k) ((N : ℝ) ^ 2)) ^ q) ^ (2 / q)) ^
            (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) := by
      have hfac_j : ∀ j,
          (∑ θ ∈ S j, (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
            eLpNorm (gTr (rvec j) j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_out (intPoint ((N : ℝ) ^ 2) k) ((N : ℝ) ^ 2)) ^ q) ^ (2 / q)) ^
            (1 / 2 : ℝ) ≤
          ENNReal.ofReal ((prodWeight E_out 0 1 (intPoint 1 (rvec j)))⁻¹) ^ (1 / q) *
            (∑ θ ∈ S j, (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E_out (intPoint ((N : ℝ) ^ 2) k) ((N : ℝ) ^ 2)) ^ q) ^ (2 / q)) ^
              (1 / 2 : ℝ) := fun j ↦ by
        have hsum_j : ∑ θ ∈ S j, (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
              eLpNorm (gTr (rvec j) j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E_out (intPoint ((N : ℝ) ^ 2) k) ((N : ℝ) ^ 2)) ^ q) ^ (2 / q) ≤
            ENNReal.ofReal ((prodWeight E_out 0 1 (intPoint 1 (rvec j)))⁻¹) ^ (2 / q) *
              ∑ θ ∈ S j, (ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (m + 1))⁻¹) *
                eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                  (prodWeightMeasure E_out (intPoint ((N : ℝ) ^ 2) k) ((N : ℝ) ^ 2)) ^ q) ^
                (2 / q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun θ _ ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [mul_left_comm]
          exact mul_le_mul_right (eLpNorm_translate_prodWeightMeasure_le hE hN_pos hN_le_sq hq0
            (intPoint ((N : ℝ) ^ 2) k) (rvec j) (g j θ)) _
        refine (ENNReal.rpow_le_rpow hsum_j (by norm_num)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          show 2 / q * (1 / 2 : ℝ) = 1 / q by field_simp [hq0.ne']]
      refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac_j j)
        (by positivity)).trans_eq ?_
      rw [Finset.prod_mul_distrib, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ennreal_rpow_finset_prod _ _ (by positivity)]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (prodWeight_nonneg zero_lt_one _ _))
          (by positivity),
        Real.inv_rpow (prodWeight_nonneg zero_lt_one _ _),
        prodWeight_rpow E_out 0 zero_lt_one]
      congr 3; field_simp [hq0.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
    refine (mul_le_mul_right hundo _).trans_eq ?_
    ring
  have hE_net : 2 ≤ E_mid / ((m : ℝ) + 1) - E_out * (p / (q * ((m : ℝ) + 1))) := by
    have hpq1 : 1 ≤ p / q := (one_le_div hq0).mpr hq_le_p
    have hp_sub : p - 2 ≤ 4 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : p ≤ 2 + 4 / (m : ℝ) := hp_hi.trans_eq (by field_simp [hm_pos.ne']; ring)
      have : 4 / (m : ℝ) ≤ 4 := div_le_self (by norm_num) hm1
      linarith
    have hnum : 2 * ((m : ℝ) + 1) ≤ (E_in - E_out) * (p / q) - (p - 2) := by
      dsimp only [E_in]; nlinarith
    have heq : E_mid / ((m : ℝ) + 1) - E_out * (p / (q * ((m : ℝ) + 1))) =
        ((E_in - E_out) * (p / q) - (p - 2)) / ((m : ℝ) + 1) := by
      dsimp only [E_mid]; field_simp [hq0.ne', show (m : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [heq, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    exact hnum
  have hrvec_sum : ∑' rvec : Fin (m + 1) → (Fin (m + 1) → ℤ),
      (∏ j : Fin (m + 1),
        ENNReal.ofReal (prodWeight (E_mid / ((m : ℝ) + 1)) 0 1 (intPoint 1 (rvec j)))) *
      (∏ j : Fin (m + 1),
        ENNReal.ofReal (prodWeight (E_out * (p / (q * ((m : ℝ) + 1)))) 0 1
          (intPoint 1 (rvec j)))⁻¹) ≤
      ENNReal.ofReal (((4 : ℝ) ^ (m + 1)) ^ (m + 1)) := by
    have hterm : ∀ rvec : Fin (m + 1) → (Fin (m + 1) → ℤ),
        (∏ j : Fin (m + 1),
          ENNReal.ofReal (prodWeight (E_mid / ((m : ℝ) + 1)) 0 1 (intPoint 1 (rvec j)))) *
        (∏ j : Fin (m + 1),
          ENNReal.ofReal (prodWeight (E_out * (p / (q * ((m : ℝ) + 1)))) 0 1
            (intPoint 1 (rvec j)))⁻¹) ≤
        ∏ j : Fin (m + 1), ENNReal.ofReal (prodWeight 2 0 1 (intPoint 1 (rvec j))) := fun rvec ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun j _ ↦ ?_
      rw [← ENNReal.ofReal_mul (prodWeight_nonneg zero_lt_one _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv : prodWeight (E_mid / ((m : ℝ) + 1)) 0 1 (intPoint 1 (rvec j)) *
            (prodWeight (E_out * (p / (q * ((m : ℝ) + 1)))) 0 1 (intPoint 1 (rvec j)))⁻¹ =
          prodWeight (E_mid / ((m : ℝ) + 1) - E_out * (p / (q * ((m : ℝ) + 1)))) 0 1
            (intPoint 1 (rvec j)) := by
        have hpos := prodWeight_pos (E := E_out * (p / (q * ((m : ℝ) + 1)))) zero_lt_one 0
          (intPoint 1 (rvec j))
        rw [mul_inv_eq_iff_eq_mul₀ hpos.ne', ← prodWeight_add_exp _ _ 0 zero_lt_one,
          sub_add_cancel]
      rw [hdiv]
      exact prodWeight_mono_exp hE_net zero_lt_one 0 _
    refine (tsum_le_tsum hterm).trans ?_
    rw [← tsum_pi_prod (f := fun (_ : Fin (m + 1)) (r : Fin (m + 1) → ℤ) ↦
      ENNReal.ofReal (prodWeight 2 0 1 (intPoint 1 r)))]
    calc ∏ _j : Fin (m + 1),
            ∑' r : Fin (m + 1) → ℤ, ENNReal.ofReal (prodWeight 2 0 1 (intPoint 1 r))
        ≤ ∏ _j : Fin (m + 1), ENNReal.ofReal ((4 : ℝ) ^ (m + 1)) :=
          Finset.prod_le_prod fun _ _ ↦ tsum_prodWeight_zero_intPoint_le le_rfl
      _ = ENNReal.ofReal (((4 : ℝ) ^ (m + 1)) ^ (m + 1)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity)]
  have hpow : parabLatticeAvg p E_in (N : ℝ) q S g ^ p ≤
      ENNReal.ofReal (C_p * (N : ℝ) ^ (ε * p)) *
        parabLatticeAvg p E_out ((N : ℝ) ^ 2) q S g ^ p := by
    rw [parabLatticeAvg_rpow hp0]
    calc ENNReal.ofReal ((N : ℝ) ^ (m + 1)) * ∑' n : Fin (m + 1) → ℤ, _
        ≤ ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
            ∑' n : Fin (m + 1) → ℤ,
              ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (p / q)) *
                  ((4 : ℝ) ^ (m + 1)) ^ (p / 2 - 1)) *
                ∑' rvec : Fin (m + 1) → (Fin (m + 1) → ℤ),
                  (∏ j : Fin (m + 1),
                    ENNReal.ofReal (prodWeight (E_mid / ((m : ℝ) + 1)) 0 1 (intPoint 1 (rvec j)))) *
                  (∏ j : Fin (m + 1), Z j n (rvec j) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) :=
          mul_le_mul_right (tsum_le_tsum hstep_n) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (p / q)) *
              ((4 : ℝ) ^ (m + 1)) ^ (p / 2 - 1)) *
            ∑' rvec : Fin (m + 1) → (Fin (m + 1) → ℤ),
              (∏ j : Fin (m + 1),
                ENNReal.ofReal (prodWeight (E_mid / ((m : ℝ) + 1)) 0 1 (intPoint 1 (rvec j)))) *
              (ENNReal.ofReal ((N : ℝ) ^ (m + 1)) *
                ∑' n : Fin (m + 1) → ℤ,
                  (∏ j : Fin (m + 1), Z j n (rvec j) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1))) := by
          rw [ENNReal.tsum_mul_left, mul_left_comm, tsum_comm, ← ENNReal.tsum_mul_left]
          congr 1; refine tsum_congr fun rvec ↦ ?_
          rw [ENNReal.tsum_mul_left, mul_left_comm]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ) * (p / q)) *
              ((4 : ℝ) ^ (m + 1)) ^ (p / 2 - 1)) *
            ∑' rvec : Fin (m + 1) → (Fin (m + 1) → ℤ),
              ((∏ j : Fin (m + 1),
                ENNReal.ofReal (prodWeight (E_mid / ((m : ℝ) + 1)) 0 1 (intPoint 1 (rvec j)))) *
              (∏ j : Fin (m + 1),
                ENNReal.ofReal (prodWeight (E_out * (p / (q * ((m : ℝ) + 1)))) 0 1
                  (intPoint 1 (rvec j)))⁻¹)) *
              (ENNReal.ofReal (C_sh * (N : ℝ) ^ (ε * p)) *
                parabLatticeAvg p E_out ((N : ℝ) ^ 2) q S g ^ p) := by
          refine mul_le_mul_right (tsum_le_tsum fun rvec ↦ ?_) _
          refine (mul_le_mul_right (hinner_rvec rvec) _).trans_eq ?_; ring
      _ ≤ ENNReal.ofReal (C_p * (N : ℝ) ^ (ε * p)) *
            parabLatticeAvg p E_out ((N : ℝ) ^ 2) q S g ^ p := by
          rw [ENNReal.tsum_mul_right, ← mul_assoc, ← mul_assoc]
          refine mul_le_mul_left ?_ _
          refine (mul_le_mul_left (mul_le_mul_right hrvec_sum _) _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [C_p]
          rw [← Real.rpow_natCast ((4 : ℝ) ^ (m + 1)) (m + 1),
            Real.rpow_add (by positivity : (0 : ℝ) < (4 : ℝ) ^ (m + 1))]
          push_cast; ring
  have hfin := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
    Real.mul_rpow hC_p_pos.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
    mul_assoc, mul_one_div_cancel hp0.ne', mul_one] at hfin
  simpa only [ENNReal.rpow_one] using hfin

/-- Transition 4 (`holder_interp`): exact Hölder interpolation of `parabLatticeAvg` in the inner
exponent $q$ between $2$ and $p$ when $1 / q = (1 - \kappa) / 2 + \kappa / p$. -/
lemma parabLatticeAvg_holder_interp {m : ℕ} {p E L q κ : ℝ} (hp : 2 ≤ p) (hL : 0 < L)
    (hq2 : 2 ≤ q) (_hqp : q ≤ p) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hinterp : 1 / q = (1 - κ) / 2 + κ / p) {ι : Type*}
    (S : Fin (m + 1) → Finset ι)
    (g : Fin (m + 1) → ι → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    parabLatticeAvg p E L q S g ≤
      parabLatticeAvg p E L 2 S g ^ (1 - κ) * parabLatticeAvg p E L p S g ^ κ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  rcases hκ0.eq_or_lt with rfl | hκ_pos
  · have hq_eq : q = 2 := by
      rw [sub_zero, zero_div, add_zero] at hinterp
      have := congrArg Inv.inv hinterp
      simpa using this
    rw [hq_eq, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
  rcases hκ1.eq_or_lt with rfl | hκ_lt1
  · have hq_eq : q = p := by
      rw [sub_self, zero_div, zero_add] at hinterp
      have := congrArg Inv.inv hinterp
      simpa using this
    rw [hq_eq, sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul]
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ_lt1
  have hθ_q : q * ((1 - κ) / 2) + q * (κ / p) = 1 := by
    rw [← mul_add, ← hinterp, mul_one_div_cancel hq0.ne']
  have hθ_pos : 0 < q * ((1 - κ) / 2) := by positivity
  have hθ_lt1 : q * ((1 - κ) / 2) < 1 := by
    have : 0 < q * (κ / p) := by positivity
    linarith
  have h1sub_θ : 1 - q * ((1 - κ) / 2) = q * (κ / p) := by linarith
  have hinner : ∀ (n : Fin (m + 1) → ℤ) (j : Fin (m + 1)) (θ : ι),
      (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
          (prodWeightMeasure E (intPoint L n) L) ^ q) ^ (2 / q) ≤
      (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
          (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (1 - κ) *
      ((ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
          (prodWeightMeasure E (intPoint L n) L) ^ p) ^ (2 / p)) ^ κ := by
    intro n j θ
    let μ := prodWeightMeasure E (intPoint L n) L
    have hq_int : eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q) μ ^ q ≤
        (eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2) μ ^ (2 : ℝ)) ^
          (q * ((1 - κ) / 2)) *
        (eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) μ ^ p) ^
          (q * (κ / p)) := by
      rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hL hq0 _ (g j θ).continuous,
        eLpNorm_prodWeightMeasure_rpow_of_continuous hL zero_lt_two _ (g j θ).continuous,
        eLpNorm_prodWeightMeasure_rpow_of_continuous hL hp0 _ (g j θ).continuous]
      have hpt : ∀ x, ENNReal.ofReal (prodWeight E (intPoint L n) L x) * ‖g j θ x‖ₑ ^ q =
          (ENNReal.ofReal (prodWeight E (intPoint L n) L x) * ‖g j θ x‖ₑ ^ (2 : ℝ)) ^
            (q * ((1 - κ) / 2)) *
          (ENNReal.ofReal (prodWeight E (intPoint L n) L x) * ‖g j θ x‖ₑ ^ p) ^
            (1 - q * ((1 - κ) / 2)) := fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hθ_lt1.le),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_mul_mul_comm,
          ← ENNReal.rpow_add_of_nonneg _ _ hθ_pos.le (sub_nonneg.mpr hθ_lt1.le),
          ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          add_sub_cancel, ENNReal.rpow_one, h1sub_θ]
        congr 2
        have : 2 * (q * ((1 - κ) / 2)) + p * (q * (κ / p)) = q * ((1 - κ) + κ) := by
          field_simp [hp0.ne']
        rw [this]; ring
      simp_rw [hpt]
      have hm1 : AEMeasurable (fun x ↦
          (ENNReal.ofReal (prodWeight E (intPoint L n) L x) * ‖g j θ x‖ₑ ^ (2 : ℝ)) ^
            (q * ((1 - κ) / 2))) volume :=
        (((measurable_prodWeight E (intPoint L n) hL).ennreal_ofReal.mul
          ((g j θ).continuous.eNorm.measurable.pow_const 2)).pow_const _).aemeasurable
      have hm2 : AEMeasurable (fun x ↦
          (ENNReal.ofReal (prodWeight E (intPoint L n) L x) * ‖g j θ x‖ₑ ^ p) ^
            (1 - q * ((1 - κ) / 2))) volume :=
        (((measurable_prodWeight E (intPoint L n) hL).ennreal_ofReal.mul
          ((g j θ).continuous.eNorm.measurable.pow_const p)).pow_const _).aemeasurable
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume
        (holderConjugate_inv_ml hθ_pos hθ_lt1) hm1 hm2).trans_eq ?_
      simp only [← ENNReal.rpow_mul, one_div_one_div, mul_one_div_cancel hθ_pos.ne',
        mul_one_div_cancel (sub_pos.mpr hθ_lt1).ne', ENNReal.rpow_one]
      rw [h1sub_θ]
    have hL_split : ENNReal.ofReal ((L ^ (m + 1))⁻¹) =
        ENNReal.ofReal ((L ^ (m + 1))⁻¹) ^ (q * ((1 - κ) / 2)) *
        ENNReal.ofReal ((L ^ (m + 1))⁻¹) ^ (q * (κ / p)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hθ_pos.le (by positivity), hθ_q, ENNReal.rpow_one]
    have hstep := ENNReal.rpow_le_rpow (mul_le_mul_right hq_int (ENNReal.ofReal ((L ^ (m + 1))⁻¹)))
      (by positivity : (0 : ℝ) ≤ 2 / q)
    refine hstep.trans_eq ?_
    conv_lhs => rw [hL_split]
    rw [mul_mul_mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul,
      show q * ((1 - κ) / 2) * (2 / q) = 1 - κ by field_simp [hq0.ne'],
      show q * (κ / p) * (2 / q) = 2 / p * κ by field_simp [hq0.ne', hp0.ne']]
  have hsum_j : ∀ (n : Fin (m + 1) → ℤ) (j : Fin (m + 1)),
      ∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
          (prodWeightMeasure E (intPoint L n) L) ^ q) ^ (2 / q) ≤
      (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
          (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ))) ^ (1 - κ) *
      (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
          (prodWeightMeasure E (intPoint L n) L) ^ p) ^ (2 / p)) ^ κ := by
    intro n j
    refine (Finset.sum_le_sum fun θ _ ↦ hinner n j θ).trans ?_
    refine (ENNReal.inner_le_Lp_mul_Lq (S j)
      (fun θ ↦ (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
          (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (1 - κ))
      (fun θ ↦ ((ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
        eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
          (prodWeightMeasure E (intPoint L n) L) ^ p) ^ (2 / p)) ^ κ)
      (holderConjugate_inv_ml h1κ_pos (by linarith : 1 - κ < 1))).trans_eq ?_
    simp only [← ENNReal.rpow_mul, one_div_one_div, sub_sub_cancel, mul_assoc,
      mul_one_div_cancel h1κ_pos.ne', mul_one_div_cancel hκ_pos.ne', mul_one, ENNReal.rpow_one,
      div_self (two_ne_zero (α := ℝ))]
  have hpow : parabLatticeAvg p E L q S g ^ p ≤
      (parabLatticeAvg p E L 2 S g ^ p) ^ (1 - κ) * (parabLatticeAvg p E L p S g ^ p) ^ κ := by
    rw [parabLatticeAvg_rpow hp0, parabLatticeAvg_rpow hp0, parabLatticeAvg_rpow hp0]
    have htsum : ∑' n : Fin (m + 1) → ℤ,
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E (intPoint L n) L) ^ q) ^ (2 / q)) ^ (1 / 2 : ℝ)) ^
            (p / ((m : ℝ) + 1)) ≤
        (∑' n : Fin (m + 1) → ℤ,
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ))) ^ (1 / 2 : ℝ)) ^
            (p / ((m : ℝ) + 1))) ^ (1 - κ) *
        (∑' n : Fin (m + 1) → ℤ,
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
                (prodWeightMeasure E (intPoint L n) L) ^ p) ^ (2 / p)) ^ (1 / 2 : ℝ)) ^
            (p / ((m : ℝ) + 1))) ^ κ := by
      let A : (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun n ↦
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
              (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ))) ^ (1 / 2 : ℝ)) ^
          (p / ((m : ℝ) + 1))
      let B : (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun n ↦
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
              (prodWeightMeasure E (intPoint L n) L) ^ p) ^ (2 / p)) ^ (1 / 2 : ℝ)) ^
          (p / ((m : ℝ) + 1))
      have hhol_tsum : ∑' n, A n ^ (1 - κ) * B n ^ κ ≤ (∑' n, A n) ^ (1 - κ) * (∑' n, B n) ^ κ := by
        have h := tsum_mul_rpow_le A B h1κ_pos (by linarith : 1 - κ < 1)
        rwa [sub_sub_cancel] at h
      refine (tsum_le_tsum fun n ↦ ?_).trans hhol_tsum
      refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦
        ENNReal.rpow_le_rpow (hsum_j n j) (by norm_num)) (by positivity)).trans_eq ?_
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [Finset.prod_mul_distrib, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      · simp_rw [← ENNReal.rpow_mul, mul_comm (1 - κ) (1 / 2 : ℝ), ENNReal.rpow_mul]
        rw [← ennreal_rpow_finset_prod _ _ (by positivity : (0 : ℝ) ≤ 1 - κ),
          ← ENNReal.rpow_mul, mul_comm (1 - κ), ENNReal.rpow_mul]
      · simp_rw [← ENNReal.rpow_mul, mul_comm κ (1 / 2 : ℝ), ENNReal.rpow_mul]
        rw [← ennreal_rpow_finset_prod _ _ hκ_pos.le, ← ENNReal.rpow_mul, mul_comm κ,
          ENNReal.rpow_mul]
    refine (mul_le_mul_right htsum _).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1κ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hκ_pos.le,
      mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ h1κ_pos.le hκ_pos.le,
      sub_add_cancel, ENNReal.rpow_one]
  have hfin := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    show p * ((1 - κ) * (1 / p)) = 1 - κ by field_simp [hp0.ne'],
    show p * (κ * (1 / p)) = κ by field_simp [hp0.ne']] at hfin
  exact hfin

/-- Transition 5 (`l2_orthog`): weighted $L^2$ almost-orthogonality refines caps from scale `N₁`
to scale `N₁ * N₂` at spatial scale `L = N₁ * N₂` with a scale-independent constant. -/
lemma parabLatticeAvg_l2_orthog {m : ℕ} {p E : ℝ} (hp : 0 < p) (hE : 2 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N₁ N₂ : ℕ}, 1 ≤ N₁ → 1 ≤ N₂ →
      ∀ (S : Fin (m + 1) → Finset (ParabGridIdx m N₁))
        (g : Fin (m + 1) → ParabGridIdx m (N₁ * N₂) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ j α β, α ∈ S j → Function.support
          ((𝓕 (g j (parabRefineIdx α β)) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
          parabGridCap m (N₁ * N₂) 2 (parabRefineIdx α β)) →
        parabLatticeAvg p E ((N₁ * N₂ : ℕ) : ℝ) 2 S
            (fun j α ↦ ∑ β : ParabGridIdx m N₂, g j (parabRefineIdx α β)) ≤
          ENNReal.ofReal C *
            parabLatticeAvg p E ((N₁ * N₂ : ℕ) : ℝ) 2
              (fun j ↦ (S j ×ˢ (Finset.univ : Finset (ParabGridIdx m N₂))).image
                (fun p ↦ parabRefineIdx p.1 p.2)) g := by
  obtain ⟨C_o, hC_o_pos, horth⟩ :=
    weighted_l2_almost_orthogonality (m + 1) hE (r := 1 / 2) (by norm_num)
  let M_ov : ℕ := (2 * ⌈(2 : ℝ) + 1⌉₊ + 1) ^ m
  have hM_ov_pos : 0 < (M_ov : ℝ) := by dsimp only [M_ov]; positivity
  refine ⟨(C_o * (M_ov : ℝ)) ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos (by positivity) _,
    fun {N₁ N₂} hN₁ hN₂ S g hsupp ↦ ?_⟩
  have hN12 : 1 ≤ N₁ * N₂ := Nat.mul_pos hN₁ hN₂
  have hL_pos : (0 : ℝ) < ((N₁ * N₂ : ℕ) : ℝ) := by exact_mod_cast hN12
  let L : ℝ := ((N₁ * N₂ : ℕ) : ℝ)
  have hpow : parabLatticeAvg p E L 2 S
        (fun j α ↦ ∑ β : ParabGridIdx m N₂, g j (parabRefineIdx α β)) ^ p ≤
      ENNReal.ofReal ((C_o * (M_ov : ℝ)) ^ (1 / 2 : ℝ)) ^ p *
        parabLatticeAvg p E L 2
          (fun j ↦ (S j ×ˢ (Finset.univ : Finset (ParabGridIdx m N₂))).image
            (fun p ↦ parabRefineIdx p.1 p.2)) g ^ p := by
    rw [parabLatticeAvg_rpow hp, parabLatticeAvg_rpow hp, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    have hfac : ∀ j,
        (∑ α ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
          eLpNorm (∑ β : ParabGridIdx m N₂, g j (parabRefineIdx α β) :
              𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) (ENNReal.ofReal 2)
            (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((C_o * (M_ov : ℝ)) ^ (1 / 2 : ℝ)) *
          (∑ γ ∈ (S j ×ˢ (Finset.univ : Finset (ParabGridIdx m N₂))).image
              (fun p ↦ parabRefineIdx p.1 p.2),
            (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
              eLpNorm (g j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ))) ^
              (1 / 2 : ℝ) := by
      intro j
      have hα_orth : ∀ α ∈ S j,
          eLpNorm (∑ β : ParabGridIdx m N₂, g j (parabRefineIdx α β) :
              𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) 2 (prodWeightMeasure E (intPoint L n) L) ^ 2 ≤
            ENNReal.ofReal (C_o * (M_ov : ℝ)) *
              ∑ β : ParabGridIdx m N₂,
                eLpNorm (g j (parabRefineIdx α β) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) 2
                  (prodWeightMeasure E (intPoint L n) L) ^ 2 := by
        intro α hα
        have hcoe : ((∑ β : ParabGridIdx m N₂, g j (parabRefineIdx α β) :
            𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
            ∑ β : ParabGridIdx m N₂,
              (g j (parabRefineIdx α β) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
          ext x; simp [Finset.sum_apply]
        rw [hcoe]
        refine horth Finset.univ (fun β ↦ g j (parabRefineIdx α β)) hL_pos (intPoint L n) M_ov ?_
        intro ξ
        obtain ⟨T₀, hT₀_card, hT₀_far⟩ :=
          parabGridCap_bounded_overlap hN12 (by norm_num : (1 : ℝ) ≤ 2) ξ
        let T := Finset.univ.filter fun β : ParabGridIdx m N₂ ↦ parabRefineIdx α β ∈ T₀
        have hinj : Function.Injective (fun β : ParabGridIdx m N₂ ↦ parabRefineIdx α β) :=
          fun β₁ β₂ heq ↦ by
            have h1 := (parabRefineEquiv m N₁ N₂ hN₂).injective (a₁ := (α, β₁)) (a₂ := (α, β₂))
              (by simpa [parabRefineEquiv_apply] using heq)
            exact congrArg Prod.snd h1
        refine ⟨T, Finset.subset_univ _, ?_, fun β _ hβ η hη ↦ ?_⟩
        · calc T.card = (T.image (fun β ↦ parabRefineIdx α β)).card :=
                (Finset.card_image_of_injective T hinj).symm
            _ ≤ T₀.card := Finset.card_le_card fun γ hγ ↦ by
                rcases Finset.mem_image.mp hγ with ⟨β, hβ, rfl⟩
                exact (Finset.mem_filter.mp hβ).2
            _ ≤ M_ov := hT₀_card
        · have hnot : parabRefineIdx α β ∉ T₀ := fun hm' ↦
            hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)
          have hfar := hT₀_far (parabRefineIdx α β) hnot η (hsupp j α β hα hη)
          have hhalf : (1 / 2 : ℝ) / L ≤ 1 / ((N₁ * N₂ : ℕ) : ℝ) := by
            dsimp only [L]
            exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
          exact hhalf.trans hfar
      have hinj_pair : Function.Injective
          (fun p : ParabGridIdx m N₁ × ParabGridIdx m N₂ ↦ parabRefineIdx p.1 p.2) :=
        (parabRefineEquiv m N₁ N₂ hN₂).injective
      have hsum_j : ∑ α ∈ S j, (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
            eLpNorm (∑ β : ParabGridIdx m N₂, g j (parabRefineIdx α β) :
                𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) (ENNReal.ofReal 2)
              (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ)) ≤
          ENNReal.ofReal (C_o * (M_ov : ℝ)) *
            ∑ γ ∈ (S j ×ˢ (Finset.univ : Finset (ParabGridIdx m N₂))).image
                (fun p ↦ parabRefineIdx p.1 p.2),
              (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
                eLpNorm (g j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                  (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (2 / (2 : ℝ)) := by
        rw [div_self (two_ne_zero (α := ℝ))]
        simp_rw [ENNReal.rpow_one, ENNReal.ofReal_ofNat, ENNReal.rpow_two]
        rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj_pair h), Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_le_sum fun α hα ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm]
        exact mul_le_mul_right (hα_orth α hα) _
      refine (ENNReal.rpow_le_rpow hsum_j (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac j) (by positivity)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((m + 1 : ℕ) : ℝ) * (p / ((m : ℝ) + 1)) = p by
        push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]]
  have hfin := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne'] at hfin
  simpa only [ENNReal.rpow_one] using hfin

/-- Transition 6 (`lp_to_global`): eliminates spatial weights when the inner norm equals $L^p$
via multi-factor Hölder, Minkowski ($p / 2 \ge 1$), and `tsum_eLpNorm_prodWeightMeasure_rpow_le`. -/
lemma parabLatticeAvg_lp_to_global {m : ℕ} {p E L : ℝ} (hp2 : 2 ≤ p) (hE : 2 ≤ E) (hL : 0 < L)
    {ι : Type*} (S : Fin (m + 1) → Finset ι)
    (g : Fin (m + 1) → ι → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    parabLatticeAvg p E L p S g ≤
      ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)) *
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j,
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / ((m : ℝ) + 1)) := by
  have hp0 : 0 < p := by linarith
  have hpow : parabLatticeAvg p E L p S g ^ p ≤
      ENNReal.ofReal ((4 : ℝ) ^ (m + 1)) *
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j,
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) := by
    rw [parabLatticeAvg_rpow hp0]
    have hcancel : ∀ n : Fin (m + 1) → ℤ,
        ENNReal.ofReal (L ^ (m + 1)) *
          (∏ j : Fin (m + 1),
            (∑ θ ∈ S j,
              (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
                eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
                  (prodWeightMeasure E (intPoint L n) L) ^ p) ^ (2 / p)) ^ (1 / 2 : ℝ)) ^
            (p / ((m : ℝ) + 1)) =
        (∏ j : Fin (m + 1),
          (∑ θ ∈ S j,
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
              (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (p / 2)) ^
          (1 / ((m + 1 : ℕ) : ℝ)) := fun n ↦ by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 / p),
        ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne', ← Finset.mul_sum,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
        show 2 / p * (1 / 2 : ℝ) = 1 / p by field_simp [hp0.ne'],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ p / ((m : ℝ) + 1)),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show 1 / p * ((m + 1 : ℕ) : ℝ) * (p / ((m : ℝ) + 1)) = 1 by
          push_cast; field_simp [hp0.ne', show (m : ℝ) + 1 ≠ 0 by positivity],
        ENNReal.rpow_one, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hL.le _), mul_inv_cancel₀ (pow_pos hL _).ne',
        ENNReal.ofReal_one, one_mul]
      rw [← ennreal_rpow_finset_prod _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ennreal_rpow_finset_prod _ _ (by positivity : (0 : ℝ) ≤ p / 2),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 1; push_cast; ring
    rw [← ENNReal.tsum_mul_left]
    simp_rw [hcancel]
    refine (tsum_prod_rpow_le_prod_tsum _).trans ?_
    have hmink_j : ∀ j,
        ∑' n : Fin (m + 1) → ℤ,
          (∑ θ ∈ S j,
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
              (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (m + 1)) *
          (∑ θ ∈ S j,
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2) := fun j ↦ by
      have hm1 := ENNReal.rpow_le_rpow
        (tsum_finset_sum_rpow_le (S j)
          (fun θ n ↦ eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
            (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ))
          (by linarith : (1 : ℝ) ≤ p / 2))
        (by positivity : (0 : ℝ) ≤ p / 2)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : p / 2 ≠ 0),
        ENNReal.rpow_one] at hm1
      refine hm1.trans ?_
      have hterm : ∀ θ ∈ S j,
          (∑' n : Fin (m + 1) → ℤ,
            (eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
              (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / (p / 2)) ≤
          ENNReal.ofReal ((4 : ℝ) ^ (m + 1)) ^ (2 / p) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun θ _ ↦ by
        simp_rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring, one_div_div]
        have hts := tsum_eLpNorm_prodWeightMeasure_rpow_le hE hL hp0 0 (g j θ).continuous
        simp only [zero_add] at hts
        refine (ENNReal.rpow_le_rpow hts (by positivity)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_div_cancel₀ _ hp0.ne']
      refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum hterm) (by positivity)).trans_eq ?_
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'], ENNReal.rpow_one]
    refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hmink_j j)
      (by positivity)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), ENNReal.rpow_one,
      ← ennreal_rpow_finset_prod _ _ (by positivity : (0 : ℝ) ≤ p / 2),
      ← ennreal_rpow_finset_prod _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2; push_cast; ring
  have hfin := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
    ← Real.rpow_natCast (4 : ℝ) (m + 1), ← Real.rpow_mul zero_le_four, mul_one_div,
    show p / ((m : ℝ) + 1) * (1 / p) = 1 / ((m : ℝ) + 1) by field_simp [hp0.ne']] at hfin
  exact hfin

end ParabLatticeAvg

end MeasureTheory
