module

public import PaperLib.Analysis.QuantitativeRectifiability.PancakePruning

/-!
# Corona Stopping-Time Tree, Whitney Stopping Cubes, and Cone Bounds

This module builds the stopping-time tree `inCoronaTree`, the Whitney-regularized stopping cubes
`whitneyStopCell`, the quantitative cone bound `coronaTree_cone_bound` on `coronaGraphDomain`, and
neighboring-cube scale comparability `whitneyStopCell_scale_comparable`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter
open PaperLib.Analysis.QuantitativeRectifiability

namespace PaperLib.Analysis.QuantitativeRectifiability

section CoronaParameters

/-- Predicate stating that `Q₀` is a generation-6 dyadic cell contained in `[1/4, 3/4)^n`. -/
def isInnerGen6Cell {n : ℕ} (Q₀ : DyadicCell n) : Prop :=
  Q₀.gen = 6 ∧ ∀ m : Fin n, 16 ≤ Q₀.idx m ∧ Q₀.idx m < 48

lemma dilate11_subset_unitIco_of_subcube {n : ℕ} {R Q₀ : DyadicCell n}
    (hQ₀ : isInnerGen6Cell Q₀) (hsub : R.subcube Q₀) :
    R.dilate 11 ⊆ unitIcoCube n := by
  have h6 : dyadicScale 6 = (1 / 64 : ℝ) := by
    have h := dyadicScale_mul_two_pow 6
    linarith
  have hQ₀_scale : Q₀.scale = (1 / 64 : ℝ) := by
    rw [DyadicCell.scale_def, hQ₀.1, h6]
  have hQ₀_sub : Q₀.cube ⊆ Set.univ.pi fun _ ↦ Set.Ico (1 / 4 : ℝ) (3 / 4) := by
    intro u hu
    rw [DyadicCell.cube_def, mem_dyadicCube_iff] at hu
    intro m _
    have hum := hu m
    have hidx := hQ₀.2 m
    have h1 : (16 : ℝ) ≤ (Q₀.idx m : ℝ) := by exact_mod_cast hidx.1
    have h2 : (Q₀.idx m : ℝ) + 1 ≤ 48 := by
      have : Q₀.idx m + 1 ≤ 48 := by omega
      exact_mod_cast this
    simp only [Set.mem_Ico, hQ₀.1, h6] at hum ⊢
    constructor <;> linarith
  exact DyadicCell.dilate_subset_unitIco_of_subcube (c := 11) (a := 1 / 4) (b := 3 / 4)
    (by norm_num) hsub hQ₀_sub (by rw [hQ₀_scale]; norm_num) (by rw [hQ₀_scale]; norm_num)

lemma idx_mem_dyadicGrid_of_subcube {n : ℕ} {R Q₀ : DyadicCell n}
    (hQ₀ : isInnerGen6Cell Q₀) (hsub : R.subcube Q₀) :
    R.idx ∈ dyadicGrid n R.gen :=
  DyadicCell.idx_mem_dyadicGrid_of_subset_unitIco
    ((DyadicCell.cube_subset_dilate (by norm_num)).trans
      (dilate11_subset_unitIco_of_subcube hQ₀ hsub))

/-- Radius multiplier `16 √n` linking dyadic cell side length to ambient patch ball radius. -/
def patchRadiusFactor (n : ℕ) : ℝ :=
  16 * Real.sqrt n

lemma patchRadiusFactor_def (n : ℕ) : patchRadiusFactor n = 16 * Real.sqrt n := rfl

lemma patchRadiusFactor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < patchRadiusFactor n := by
  unfold patchRadiusFactor
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- Non-degeneracy threshold `σ(n, C, δ₁) ∈ (0, 1]` ensuring degenerate flat subcubes of
`Q₀` carry at most `δ₁ / 4` of the `H^n` measure of `E ∩ g(Q₀)`. -/
def coronaSigma (n : ℕ) (C δ₁ : ℝ) : ℝ :=
  min 1 (δ₁ / (4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1))

lemma coronaSigma_pos {n : ℕ} (hn : 1 ≤ n) {C δ₁ : ℝ} (hC : 0 < C) (hδ₁ : 0 < δ₁) :
    0 < coronaSigma n C δ₁ := by
  unfold coronaSigma
  have hd := degenerateConst_pos hn (by norm_num : (0 : ℝ) < 4)
  have hs := dyadicScale_pos 6
  exact lt_min zero_lt_one (div_pos hδ₁ (by positivity))

lemma coronaSigma_le_one (n : ℕ) (C δ₁ : ℝ) : coronaSigma n C δ₁ ≤ 1 :=
  min_le_left _ _

lemma coronaSigma_measure_bound {n : ℕ} (hn : 1 ≤ n) {C δ₁ : ℝ}
    (hC : 0 < C) (hδ₁ : 0 < δ₁) :
    degenerateConst n 4 * C * coronaSigma n C δ₁ * (dyadicScale 6) ^ n ≤ δ₁ / 4 := by
  have hd := degenerateConst_pos hn (by norm_num : (0 : ℝ) < 4)
  have hs := dyadicScale_pos 6
  have hden_pos : 0 < 4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1 := by positivity
  have hle : coronaSigma n C δ₁ ≤
      δ₁ / (4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1) := min_le_right _ _
  have h1 : degenerateConst n 4 * C * coronaSigma n C δ₁ * (dyadicScale 6) ^ n ≤
      degenerateConst n 4 * C *
        (δ₁ / (4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1)) * (dyadicScale 6) ^ n := by
    have hcoeff : 0 ≤ degenerateConst n 4 * C * (dyadicScale 6) ^ n := by positivity
    nlinarith
  refine h1.trans ?_
  have hnum_le : 4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n ≤
      4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1 := by linarith
  have hdiv : (4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n) /
      (4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1) ≤ 1 :=
    (div_le_one hden_pos).mpr hnum_le
  have hrew : degenerateConst n 4 * C *
      (δ₁ / (4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1)) * (dyadicScale 6) ^ n =
      ((4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n) /
        (4 * degenerateConst n 4 * C * (dyadicScale 6) ^ n + 1)) * (δ₁ / 4) := by
    field_simp [hden_pos.ne']
  rw [hrew]
  nlinarith

/-- Whitney stopping factor `C_W(n, σ) ≥ 8` chosen large enough to guarantee `4`-comparability
of neighboring Whitney stopping cubes. -/
def whitneyFactor (n : ℕ) (σ : ℝ) : ℝ :=
  16 * patchRadiusFactor n / σ + 8

lemma whitneyFactor_def (n : ℕ) (σ : ℝ) :
    whitneyFactor n σ = 16 * patchRadiusFactor n / σ + 8 := rfl

lemma whitneyFactor_ge_eight {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    8 ≤ whitneyFactor n σ := by
  unfold whitneyFactor
  have hr := patchRadiusFactor_pos hn
  have hpos : 0 < 16 * patchRadiusFactor n / σ := by positivity
  linarith

/-- Uniform `L^∞` flatness threshold `ε₁(n, σ)` on `11`-dilates of flat cells. -/
def coronaEps (n : ℕ) (σ : ℝ) : ℝ :=
  min (σ / (32 * (whitneyFactor n σ + 1))) (σ / (100 * (n : ℝ) ^ 2 + 1))

lemma coronaEps_pos {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) : 0 < coronaEps n σ := by
  unfold coronaEps
  have hW := whitneyFactor_ge_eight hn hσ
  exact lt_min (div_pos hσ (by positivity)) (div_pos hσ (by positivity))

lemma coronaEps_le_one {n : ℕ} {σ : ℝ} (hσ1 : σ ≤ 1) :
    coronaEps n σ ≤ 1 := by
  have h1 : coronaEps n σ ≤ σ / (100 * (n : ℝ) ^ 2 + 1) := min_le_right _ _
  have hden : (1 : ℝ) ≤ 100 * (n : ℝ) ^ 2 + 1 := by
    have : (0 : ℝ) ≤ 100 * (n : ℝ) ^ 2 := by positivity
    linarith
  exact h1.trans ((div_le_one (by positivity)).mpr (hσ1.trans hden))

/-- Squared `L^2` Dorronsoro flatness threshold `η(n, σ) ∈ (0, 1]`. -/
def coronaEta (n : ℕ) (σ : ℝ) : ℝ :=
  min 1 ((coronaEps n σ / (16 * (n : ℝ))) ^ (n + 2))

lemma coronaEta_pos {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) : 0 < coronaEta n σ := by
  unfold coronaEta
  have hε := coronaEps_pos hn hσ
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact lt_min zero_lt_one (pow_pos (div_pos hε (by positivity)) (n + 2))

lemma coronaEta_le_one (n : ℕ) (σ : ℝ) : coronaEta n σ ≤ 1 :=
  min_le_left _ _

private lemma coronaEps_slope_bound {n : ℕ} {σ : ℝ} (hσ_pos : 0 < σ) :
    4 * (n : ℝ) ^ 2 * coronaEps n σ ≤ σ / 25 := by
  have hε_le_div : coronaEps n σ ≤ σ / (100 * (n : ℝ) ^ 2 + 1) := min_le_right _ _
  have hden_pos : (0 : ℝ) < 100 * (n : ℝ) ^ 2 + 1 := by positivity
  have h1 : 4 * (n : ℝ) ^ 2 * coronaEps n σ ≤
      4 * (n : ℝ) ^ 2 * (σ / (100 * (n : ℝ) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left hε_le_div (by positivity)
  have h2 : 4 * (n : ℝ) ^ 2 * (σ / (100 * (n : ℝ) ^ 2 + 1)) ≤ σ / 25 := by
    rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 25)]
    nlinarith
  exact h1.trans h2

/-- Corona-specialized quantitative affine approximation, slope comparison, operator norm bound,
and centered `M_Q`-approximation on any flat cell whose `11`-dilate lies inside `[0, 1)^n`. -/
lemma corona_flatCell_approx {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {Q : DyadicCell n} (hsub : Q.dilate 11 ⊆ unitIcoCube n)
    (hflat : isFlatCell g (coronaEta n σ) Q) :
    (∀ u ∈ Q.dilate 11,
      ‖g (WithLp.toLp 2 u) -
        (dorronsoroAffineConst g Q.gen Q.idx +
          dorronsoroAffineLinear g Q.gen Q.idx (WithLp.toLp 2 u))‖ ≤
        coronaEps n σ * Q.scale) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      ‖slopeAvgMap g Q.cube v - dorronsoroAffineLinear g Q.gen Q.idx v‖ ≤
        (σ / 25) * ‖v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      ‖slopeAvgMap g Q.cube v‖ ≤ 4 * ‖v‖) ∧
    (∀ u ∈ Q.cube,
      ‖g (WithLp.toLp 2 u) -
        (g (WithLp.toLp 2 Q.center) +
          slopeAvgMap g Q.cube (WithLp.toLp 2 u - WithLp.toLp 2 Q.center))‖ ≤
        σ * Q.scale) := by
  have hfa := flatCell_approx hn hg hσ_pos
    (coronaEps_pos hn hσ_pos) (coronaEps_le_one hσ_le) (coronaEta_le_one n σ)
    (min_le_right _ _) (coronaEps_slope_bound hσ_pos) hsub hflat
  refine ⟨hfa.1, hfa.2.1, fun v ↦ ?_, hfa.2.2.2⟩
  exact (hfa.2.2.1 v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

/-- Deleting all flat degenerate subcubes of an inner generation-6 cell `Q₀` removes at most
`δ₁ / 4` of the `H^n` measure of `E ∩ g(A₀)`, preserving at least `(3 / 4) * δ₁`. -/
theorem corona_prunedSubset_measure_lower {n : ℕ} (hn : 1 ≤ n)
    {C δ₁ : ℝ} (hC : 0 < C) (hδ₁ : 0 < δ₁)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    {Q₀ : DyadicCell n} (hQ₀ : isInnerGen6Cell Q₀)
    {A₀ : Set (Fin n → ℝ)}
    (hmeas : ENNReal.ofReal δ₁ ≤ μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀))) :
    ENNReal.ofReal ((3 / 4 : ℝ) * δ₁) ≤
      μH[n] (E ∩ g '' (WithLp.toLp 2 ''
        prunedSubset g (coronaSigma n C δ₁)
          (coronaEta n (coronaSigma n C δ₁)) Q₀ A₀)) := by
  let σ : ℝ := coronaSigma n C δ₁
  have hσ_pos : 0 < σ := coronaSigma_pos hn hC hδ₁
  have hσ_le1 : σ ≤ 1 := coronaSigma_le_one n C δ₁
  have hQ₀_dil : Q₀.dilate 11 ⊆ unitIcoCube n :=
    dilate11_subset_unitIco_of_subcube hQ₀ Q₀.subcube_refl
  have hmax_le : max (3 + σ / 25) σ ≤ 4 := max_le (by linarith) (by linarith)
  have hmax_nn : 0 ≤ max (3 + σ / 25) σ := le_trans hσ_pos.le (le_max_right _ _)
  have hdeg_le : degenerateConst n (max (3 + σ / 25) σ) ≤ degenerateConst n 4 :=
    degenerateConst_mono hmax_nn hmax_le
  have hQ₀_scale : Q₀.scale = dyadicScale 6 := by
    rw [DyadicCell.scale_def, hQ₀.1]
  have hbudget : degenerateConst n (max (3 + σ / 25) σ) * C * σ * Q₀.scale ^ n ≤ δ₁ / 4 := by
    rw [hQ₀_scale]
    have hcoeff : 0 ≤ C * σ * (dyadicScale 6) ^ n := by
      have hs := dyadicScale_pos 6
      positivity
    have h1 : degenerateConst n (max (3 + σ / 25) σ) * C * σ * (dyadicScale 6) ^ n ≤
        degenerateConst n 4 * C * σ * (dyadicScale 6) ^ n := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hdeg_le hcoeff
    exact h1.trans (coronaSigma_measure_bound hn hC hδ₁)
  have hres := prunedSubset_measure_lower hn hC hσ_pos
    (coronaEps_pos hn hσ_pos) (coronaEps_le_one hσ_le1) (coronaEta_le_one n σ)
    (min_le_right _ _) (coronaEps_slope_bound hσ_pos)
    hE hg hQ₀_dil hbudget hmeas
  have h34 : (3 / 4 : ℝ) * δ₁ = δ₁ - δ₁ / 4 := by ring
  rw [h34]
  exact hres

end CoronaParameters

end PaperLib.Analysis.QuantitativeRectifiability

namespace MeasureTheory

section StoppingTreeAndCone

variable {n : ℕ}

/-- Raw stopping predicate inside a good cube `Q`: a strict subcube `R` stops when either
`dorronsoroOscSq g R > η` (non-flat) or `frobNormSq (M_R - M_Q) > (σ / 16)^2` (slope tilt). -/
def rawStopPred (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q R : DyadicCell n) : Prop :=
  Q.gen < R.gen ∧
    (η < dorronsoroOscSq g R.gen R.idx ∨
      (σ / 16) ^ 2 <
        frobNormSq (fun i m ↦ slopeAvgEntry g R.cube i m - slopeAvgEntry g Q.cube i m))

/-- Maximal raw stopping cubes `Stop_raw(Q)` inside `Q`. -/
def rawStopCell (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q R : DyadicCell n) : Prop :=
  isMaximalSubcube Q (rawStopPred g σ η Q) R

/-- The stopping-time tree `T(Q)`: subcubes `P ⊆ Q` having no ancestor in `rawStopPred Q`. -/
def inCoronaTree (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q P : DyadicCell n) : Prop :=
  P.subcube Q ∧ ∀ A : DyadicCell n, P.subcube A → A.subcube Q → ¬ rawStopPred g σ η Q A

@[simp]
lemma inCoronaTree_self (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) : inCoronaTree g σ η Q Q := by
  refine ⟨Q.subcube_refl, fun A hQA hAQ hstop ↦ ?_⟩
  have hEq : A = Q := DyadicCell.subcube_antisymm hAQ hQA
  subst hEq
  exact lt_irrefl _ hstop.1

lemma inCoronaTree_upward {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q P A : DyadicCell n}
    (hP : inCoronaTree g σ η Q P) (hPA : P.subcube A) (hAQ : A.subcube Q) :
    inCoronaTree g σ η Q A :=
  ⟨hAQ, fun B hAB hBQ ↦ hP.2 B (DyadicCell.subcube_trans hPA hAB) hBQ⟩

lemma inCoronaTree_flat_and_tilt
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {σ η : ℝ}
    {Q P : DyadicCell n} (hQ_flat : isFlatCell g η Q) (hP : inCoronaTree g σ η Q P) :
    isFlatCell g η P ∧
      frobNormSq (fun i m ↦ slopeAvgEntry g P.cube i m - slopeAvgEntry g Q.cube i m) ≤
        (σ / 16) ^ 2 := by
  by_cases hPQ : P = Q
  · subst hPQ
    refine ⟨hQ_flat, ?_⟩
    have hzero : (fun i m ↦ slopeAvgEntry g P.cube i m - slopeAvgEntry g P.cube i m) = 0 := by
      funext i m; simp
    rw [hzero, frobNormSq_zero]
    exact sq_nonneg _
  · have hlt : Q.gen < P.gen := by
      rcases lt_or_eq_of_le hP.1.1 with h | h
      · exact h
      · exact absurd (DyadicCell.eq_of_gen_eq_of_inter_nonempty h.symm
          ⟨P.center, P.center_mem, hP.1.2 P.center_mem⟩) hPQ
    have hns := hP.2 P P.subcube_refl hP.1
    unfold rawStopPred at hns
    push Not at hns
    exact hns hlt

lemma inCoronaTree_or_subcube_rawStop
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {σ η : ℝ}
    {Q R : DyadicCell n} (hRQ : R.subcube Q) :
    inCoronaTree g σ η Q R ∨ ∃ S : DyadicCell n, rawStopCell g σ η Q S ∧ R.subcube S := by
  by_cases h : inCoronaTree g σ η Q R
  · exact Or.inl h
  · right
    unfold inCoronaTree at h
    push Not at h
    obtain ⟨A, hRA, hAQ, hstop⟩ := h hRQ
    obtain ⟨S, hSmax, hAS⟩ := exists_isMaximalSubcube_of_subcube hAQ hstop
    exact ⟨S, hSmax, DyadicCell.subcube_trans hRA hAS⟩

/-- Distance `d_Q(u) = inf_{P ∈ T(Q)} (infDist_∞(u, P) + ℓ(P))` associated to `T(Q)`. -/
def treeDist (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) (u : Fin n → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ P : DyadicCell n,
    inCoronaTree g σ η Q P ∧ t = Metric.infDist u P.cube + P.scale}

lemma treeDist_nonneg (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) (u : Fin n → ℝ) : 0 ≤ treeDist g σ η Q u := by
  refine Real.sInf_nonneg ?_
  rintro t ⟨P, _, rfl⟩
  exact add_nonneg Metric.infDist_nonneg P.scale_pos.le

lemma treeDist_le {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q P : DyadicCell n} (hP : inCoronaTree g σ η Q P) (u : Fin n → ℝ) :
    treeDist g σ η Q u ≤ Metric.infDist u P.cube + P.scale := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro t ⟨P', _, rfl⟩
  exact add_nonneg Metric.infDist_nonneg P'.scale_pos.le

lemma treeDist_le_add_dist (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) (u v : Fin n → ℝ) :
    treeDist g σ η Q u ≤ treeDist g σ η Q v + dist u v := by
  have hne : {t : ℝ | ∃ P : DyadicCell n, inCoronaTree g σ η Q P ∧
      t = Metric.infDist v P.cube + P.scale}.Nonempty :=
    ⟨Metric.infDist v Q.cube + Q.scale, Q, inCoronaTree_self g σ η Q, rfl⟩
  have hle : treeDist g σ η Q u - dist u v ≤ treeDist g σ η Q v := by
    refine le_csInf hne ?_
    rintro t ⟨P, hP, rfl⟩
    have h1 := treeDist_le hP u
    have h2 : Metric.infDist u P.cube ≤ Metric.infDist v P.cube + dist u v :=
      Metric.infDist_le_infDist_add_dist
    linarith
  linarith

lemma exists_tree_of_treeDist_lt
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q : DyadicCell n} {u : Fin n → ℝ} {r : ℝ}
    (hlt : treeDist g σ η Q u < r) :
    ∃ P : DyadicCell n, inCoronaTree g σ η Q P ∧ Metric.infDist u P.cube + P.scale < r := by
  have hne : {t : ℝ | ∃ P : DyadicCell n, inCoronaTree g σ η Q P ∧
      t = Metric.infDist u P.cube + P.scale}.Nonempty :=
    ⟨Metric.infDist u Q.cube + Q.scale, Q, inCoronaTree_self g σ η Q, rfl⟩
  have hbdd : BddBelow {t : ℝ | ∃ P : DyadicCell n, inCoronaTree g σ η Q P ∧
      t = Metric.infDist u P.cube + P.scale} :=
    ⟨0, fun _ ⟨P, _, ht⟩ ↦ ht ▸ add_nonneg Metric.infDist_nonneg P.scale_pos.le⟩
  rcases (csInf_lt_iff hbdd hne).mp hlt with ⟨t, ⟨P, hP, rfl⟩, ht⟩
  exact ⟨P, hP, ht⟩

/-- Whitney stopping predicate inside `Q`: `Q.gen < R.gen` and `C_W * ℓ(R) ≤ d_Q(w)` on `R`. -/
def whitneyStopPred (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q R : DyadicCell n) : Prop :=
  Q.gen < R.gen ∧ ∀ w ∈ R.cube, whitneyFactor n σ * R.scale ≤ treeDist g σ η Q w

/-- Maximal Whitney stopping cubes `Stop_W(Q)` inside `Q`. -/
def whitneyStopCell (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q R : DyadicCell n) : Prop :=
  isMaximalSubcube Q (whitneyStopPred g σ η Q) R

/-- Good points `F_Q = {u ∈ Q : d_Q(u) = 0}` where the tree persists down to scale `0`. -/
def coronaGoodPoints (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) : Set (Fin n → ℝ) :=
  {u ∈ Q.cube | treeDist g σ η Q u = 0}

/-- Domain `U_Q = F_Q ∪ {c_R : R ∈ Stop_W(Q)}` carrying the quantitative cone bound in `Q`. -/
def coronaGraphDomain (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) : Set (Fin n → ℝ) :=
  coronaGoodPoints g σ η Q ∪
    {u | ∃ R : DyadicCell n, whitneyStopCell g σ η Q R ∧ u = R.center}

/-- Every Whitney stopping cube `R ∈ Stop_W(Q)` is a STRICT subcube of some raw stopping cube
`S ∈ Stop_raw(Q)` (so in particular `Q.gen + 2 ≤ R.gen`). -/
lemma whitneyStopCell_strict_subcube_rawStop (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} (hσ : 0 < σ) {Q R : DyadicCell n}
    (hR : whitneyStopCell g σ η Q R) :
    ∃ S : DyadicCell n, rawStopCell g σ η Q S ∧ R.subcube S ∧ S.gen < R.gen := by
  have hW8 := whitneyFactor_ge_eight hn hσ
  have hnotT : ¬ inCoronaTree g σ η Q R := by
    intro hT
    have h1 := treeDist_le hT R.center
    rw [Metric.infDist_zero_of_mem R.center_mem, zero_add] at h1
    have h2 := hR.2.1.2 R.center R.center_mem
    nlinarith [R.scale_pos]
  rcases inCoronaTree_or_subcube_rawStop hR.1 with hT | ⟨S, hS, hRS⟩
  · exact absurd hT hnotT
  · refine ⟨S, hS, hRS, ?_⟩
    rcases lt_or_eq_of_le hRS.1 with hlt | heq
    · exact hlt
    · exfalso
      have hReqS : R = S := DyadicCell.eq_of_gen_eq_of_inter_nonempty heq.symm
        ⟨R.center, R.center_mem, hRS.2 R.center_mem⟩
      subst hReqS
      have hS_pos : 1 ≤ R.gen := by have := hS.2.1.1; omega
      have hpar_sub_Q : R.parent.subcube Q := by
        have h1 : R.parent.subcube (R.ancestor (R.gen - Q.gen)) :=
          R.ancestor_subcube_ancestor (by have := hS.2.1.1; omega) (Nat.sub_le R.gen Q.gen)
        rwa [R.ancestor_eq_of_subcube hS.1] at h1
      have hpar_T : inCoronaTree g σ η Q R.parent := by
        refine ⟨hpar_sub_Q, fun A hparA hAQ hstop ↦ ?_⟩
        have hRA : R.subcube A := DyadicCell.subcube_trans (R.subcube_ancestor hS_pos) hparA
        have hne : A ≠ R := by
          intro h
          subst h
          have h1 := hparA.1
          rw [DyadicCell.parent_gen] at h1
          omega
        exact hS.2.2 A hRA hAQ hne hstop
      have h1 := treeDist_le hpar_T R.center
      have hmem : R.center ∈ R.parent.cube := (R.subcube_ancestor hS_pos).2 R.center_mem
      rw [Metric.infDist_zero_of_mem hmem, zero_add, R.parent_scale hS_pos] at h1
      have h2 := hR.2.1.2 R.center R.center_mem
      nlinarith [R.scale_pos]

lemma whitneyStopCell_gen_ge_add_two (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} (hσ : 0 < σ) {Q R : DyadicCell n}
    (hR : whitneyStopCell g σ η Q R) : Q.gen + 2 ≤ R.gen := by
  obtain ⟨S, hS, _, hSR⟩ := whitneyStopCell_strict_subcube_rawStop hn hσ hR
  have hQS := hS.2.1.1
  omega

lemma mem_coronaGoodPoints_or_exists_whitneyStop (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} (hσ : 0 < σ) {Q : DyadicCell n} {u : Fin n → ℝ} (hu : u ∈ Q.cube) :
    u ∈ coronaGoodPoints g σ η Q ∨
      ∃ R : DyadicCell n, whitneyStopCell g σ η Q R ∧ u ∈ R.cube := by
  by_cases hd0 : treeDist g σ η Q u = 0
  · exact Or.inl ⟨hu, hd0⟩
  · right
    have hd_pos : 0 < treeDist g σ η Q u :=
      lt_of_le_of_ne (treeDist_nonneg g σ η Q u) (Ne.symm hd0)
    have hW8 := whitneyFactor_ge_eight hn hσ
    obtain ⟨m, hm⟩ := exists_nat_gt ((whitneyFactor n σ + 1) / treeDist g σ η Q u)
    let j : ℕ := max (Q.gen + 1) m
    have hj_gt : Q.gen < j := lt_of_lt_of_le (Nat.lt_succ_self Q.gen) (le_max_left _ _)
    have hj_ge : m ≤ j := le_max_right _ _
    have hscale_le : (whitneyFactor n σ + 1) * dyadicScale j ≤ treeDist g σ η Q u := by
      have h2m : (m : ℝ) ≤ (2 : ℝ) ^ j := by
        have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
        have h2 : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj_ge
        exact_mod_cast h1.trans h2
      have hgt : (whitneyFactor n σ + 1) / treeDist g σ η Q u < (2 : ℝ) ^ j :=
        lt_of_lt_of_le hm h2m
      have hmul : whitneyFactor n σ + 1 < (2 : ℝ) ^ j * treeDist g σ η Q u :=
        (div_lt_iff₀ hd_pos).mp hgt
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      calc (whitneyFactor n σ + 1) * dyadicScale j
          ≤ ((2 : ℝ) ^ j * treeDist g σ η Q u) * dyadicScale j :=
            mul_le_mul_of_nonneg_right hmul.le (dyadicScale_nonneg j)
        _ = (dyadicScale j * (2 : ℝ) ^ j) * treeDist g σ η Q u := by ring
        _ = treeDist g σ η Q u := by rw [dyadicScale_mul_two_pow j, one_mul]
    let R : DyadicCell n := ⟨j, dyadicIndex n j u⟩
    have huR : u ∈ R.cube := by
      rw [DyadicCell.cube_def]
      exact mem_dyadicCube_dyadicIndex n j u
    have hRQ : R.subcube Q := by
      rcases DyadicCell.subcube_or_disjoint (Q₁ := Q) (Q₂ := R) hj_gt.le with hsub | hdisj
      · exact hsub
      · exact absurd (Set.disjoint_left.mp hdisj huR hu) id
    have hpred : whitneyStopPred g σ η Q R := by
      refine ⟨hj_gt, fun w hw ↦ ?_⟩
      have hduw : dist u w ≤ R.scale := by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg R.scale_pos.le]
        intro l
        have hul := (mem_dyadicCube_iff.mp (R.cube_def ▸ huR)) l
        have hwl := (mem_dyadicCube_iff.mp (R.cube_def ▸ hw)) l
        simp only [Set.mem_Ico, Real.norm_eq_abs, Pi.sub_apply, DyadicCell.scale_def] at hul hwl ⊢
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hlip := treeDist_le_add_dist g σ η Q u w
      simp only [R, DyadicCell.scale_def] at hduw ⊢
      linarith
    obtain ⟨M, hMmax, hRM⟩ := exists_isMaximalSubcube_of_subcube hRQ hpred
    exact ⟨M, hMmax, hRM.2 huR⟩

lemma coronaGraphDomain_subset_cube
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) :
    coronaGraphDomain g σ η Q ⊆ Q.cube := by
  rintro u (hu | ⟨R, hR, rfl⟩)
  · exact hu.1
  · exact hR.1.2 R.center_mem

lemma coronaGraphDomain_nonempty (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    {σ η : ℝ} (hσ : 0 < σ) (Q : DyadicCell n) :
    (coronaGraphDomain g σ η Q).Nonempty := by
  rcases mem_coronaGoodPoints_or_exists_whitneyStop hn hσ Q.center_mem with hF | ⟨R, hR, _⟩
  · exact ⟨Q.center, Or.inl hF⟩
  · exact ⟨R.center, Or.inr ⟨R, hR, rfl⟩⟩

private lemma exists_tree_cube_covering_pair (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} (hσ : 0 < σ) {Q : DyadicCell n}
    {u₁ u₂ : Fin n → ℝ} (hu₁ : u₁ ∈ coronaGraphDomain g σ η Q)
    (hu₂ : u₂ ∈ coronaGraphDomain g σ η Q) (hne : u₁ ≠ u₂) :
    ∃ P : DyadicCell n, inCoronaTree g σ η Q P ∧
      u₁ ∈ P.dilate 11 ∧ u₂ ∈ P.dilate 11 ∧
      P.scale ≤ 4 * (whitneyFactor n σ + 1) * dist u₁ u₂ := by
  let d : ℝ := dist u₁ u₂
  have hd_pos : 0 < d := dist_pos.mpr hne
  have hW8 := whitneyFactor_ge_eight hn hσ
  have hP₁ : ∃ P₁ : DyadicCell n, inCoronaTree g σ η Q P₁ ∧
      Metric.infDist u₁ P₁.cube + P₁.scale < 4 * (whitneyFactor n σ + 1) * d := by
    rcases hu₁ with hu₁F | ⟨R₁, hR₁, rfl⟩
    · have hlt : treeDist g σ η Q u₁ < d := by rw [hu₁F.2]; exact hd_pos
      obtain ⟨P₁, hP₁, hdist⟩ := exists_tree_of_treeDist_lt hlt
      exact ⟨P₁, hP₁, lt_of_lt_of_le hdist (by nlinarith)⟩
    · have hu₂_not : u₂ ∉ R₁.cube := by
        rcases hu₂ with hu₂F | ⟨R₂, hR₂, rfl⟩
        · intro hmem
          have h1 := hR₁.2.1.2 u₂ hmem
          rw [hu₂F.2] at h1
          nlinarith [R₁.scale_pos]
        · have hR_ne : R₁ ≠ R₂ := by intro h; subst h; exact hne rfl
          have hdisj := pairwiseDisjoint_isMaximalSubcube Q (whitneyStopPred g σ η Q)
            hR₁ hR₂ hR_ne
          exact fun hmem ↦ Set.disjoint_left.mp hdisj hmem R₂.center_mem
      have hscale_le_2d : R₁.scale ≤ 2 * d := by
        have hex : ∃ m : Fin n,
            ¬ (u₂ m ∈ Set.Ico ((R₁.idx m : ℝ) * R₁.scale)
              (((R₁.idx m : ℝ) + 1) * R₁.scale)) := by
          by_contra hall
          push Not at hall
          exact hu₂_not (by
            rw [DyadicCell.cube_def, mem_dyadicCube_iff]
            simpa only [DyadicCell.scale_def] using hall)
        rcases hex with ⟨m, hm⟩
        simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hm
        have hcoord : R₁.scale / 2 ≤ |R₁.center m - u₂ m| := by
          have hs : 0 < dyadicScale R₁.gen := dyadicScale_pos R₁.gen
          simp only [DyadicCell.center_def, dyadicCenter_apply, DyadicCell.scale_def] at hm ⊢
          rcases hm with hlt | hle
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
        have hle_d : |R₁.center m - u₂ m| ≤ d := by
          simp only [d, dist_eq_norm]
          simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (R₁.center - u₂) m
        linarith
      have hgen2 := whitneyStopCell_gen_ge_add_two hn hσ hR₁
      have hR₁_pos : 1 ≤ R₁.gen := by omega
      have hpar_sub_Q : R₁.parent.subcube Q := by
        have h1 : R₁.parent.subcube (R₁.ancestor (R₁.gen - Q.gen)) :=
          R₁.ancestor_subcube_ancestor (by omega) (Nat.sub_le R₁.gen Q.gen)
        rwa [R₁.ancestor_eq_of_subcube hR₁.1] at h1
      have hpar_ne : R₁.parent ≠ R₁ := by
        intro h
        have hgen : R₁.parent.gen = R₁.gen := congrArg DyadicCell.gen h
        rw [DyadicCell.parent_gen] at hgen
        omega
      have hpar_not : ¬ whitneyStopPred g σ η Q R₁.parent :=
        hR₁.2.2 R₁.parent (R₁.subcube_ancestor hR₁_pos) hpar_sub_Q hpar_ne
      unfold whitneyStopPred at hpar_not
      push Not at hpar_not
      have hpar_gt : Q.gen < R₁.parent.gen := by rw [DyadicCell.parent_gen]; omega
      obtain ⟨w, hw, hdw⟩ := hpar_not hpar_gt
      obtain ⟨P₁, hP₁, hP₁_lt⟩ := exists_tree_of_treeDist_lt hdw
      have hcw : dist R₁.center w ≤ R₁.parent.scale := by
        have hc_mem : R₁.center ∈ R₁.parent.cube :=
          (R₁.subcube_ancestor hR₁_pos).2 R₁.center_mem
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg R₁.parent.scale_pos.le]
        intro m
        have hcm := (mem_dyadicCube_iff.mp (R₁.parent.cube_def ▸ hc_mem)) m
        have hwm := (mem_dyadicCube_iff.mp (R₁.parent.cube_def ▸ hw)) m
        simp only [Set.mem_Ico, Real.norm_eq_abs, Pi.sub_apply, DyadicCell.scale_def] at hcm hwm ⊢
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hinf_tri : Metric.infDist R₁.center P₁.cube ≤
          Metric.infDist w P₁.cube + dist R₁.center w :=
        Metric.infDist_le_infDist_add_dist
      have hps : R₁.parent.scale = 2 * R₁.scale := R₁.parent_scale hR₁_pos
      refine ⟨P₁, hP₁, ?_⟩
      nlinarith
  obtain ⟨P₁, hP₁_T, hP₁_lt⟩ := hP₁
  classical
  let m : ℕ := P₁.gen - Q.gen
  let S : Finset ℕ := (Finset.range (m + 1)).filter
    fun t ↦ (P₁.ancestor t).scale < 4 * (whitneyFactor n σ + 1) * d
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), ?_⟩
    rw [DyadicCell.ancestor_zero]
    linarith [Metric.infDist_nonneg (x := u₁) (s := P₁.cube)]
  let tStar : ℕ := S.max' ⟨0, h0_mem⟩
  have ht_mem : tStar ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have ht_le : tStar ≤ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_lt : (P₁.ancestor tStar).scale < 4 * (whitneyFactor n σ + 1) * d :=
    (Finset.mem_filter.mp ht_mem).2
  let P : DyadicCell n := P₁.ancestor tStar
  have hP₁P : P₁.subcube P := P₁.subcube_ancestor (ht_le.trans (Nat.sub_le P₁.gen Q.gen))
  have hPQ : P.subcube Q := by
    have h1 : P.subcube (P₁.ancestor m) :=
      P₁.ancestor_subcube_ancestor ht_le (Nat.sub_le P₁.gen Q.gen)
    rwa [P₁.ancestor_eq_of_subcube hP₁_T.1] at h1
  have hP_T : inCoronaTree g σ η Q P := inCoronaTree_upward hP₁_T hP₁P hPQ
  refine ⟨P, hP_T, ?_, ?_, ht_lt.le⟩
  · by_cases htm : tStar = m
    · have hPe : P = Q := by
        simpa [P, htm, m] using P₁.ancestor_eq_of_subcube hP₁_T.1
      rw [hPe]
      exact DyadicCell.cube_subset_dilate (by norm_num)
        (coronaGraphDomain_subset_cube g σ η Q hu₁)
    · have ht1_le : tStar + 1 ≤ m := by omega
      have hnot_mem : tStar + 1 ∉ S := fun h ↦ by
        have hle := Finset.le_max' S (tStar + 1) h
        omega
      have hge : 4 * (whitneyFactor n σ + 1) * d ≤ (P₁.ancestor (tStar + 1)).scale := by
        by_contra hlt
        push Not at hlt
        exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
      have h2P : (P₁.ancestor (tStar + 1)).scale = 2 * P.scale :=
        P₁.ancestor_succ_scale (ht1_le.trans (Nat.sub_le P₁.gen Q.gen))
      have hinf_mono : Metric.infDist u₁ P.cube ≤ Metric.infDist u₁ P₁.cube :=
        Metric.infDist_le_infDist_of_subset hP₁P.2 ⟨P₁.center, P₁.center_mem⟩
      refine P.mem_dilate_of_infDist_lt ?_
      linarith [P₁.scale_pos]
  · by_cases htm : tStar = m
    · have hPe : P = Q := by
        simpa [P, htm, m] using P₁.ancestor_eq_of_subcube hP₁_T.1
      rw [hPe]
      exact DyadicCell.cube_subset_dilate (by norm_num)
        (coronaGraphDomain_subset_cube g σ η Q hu₂)
    · have ht1_le : tStar + 1 ≤ m := by omega
      have hnot_mem : tStar + 1 ∉ S := fun h ↦ by
        have hle := Finset.le_max' S (tStar + 1) h
        omega
      have hge : 4 * (whitneyFactor n σ + 1) * d ≤ (P₁.ancestor (tStar + 1)).scale := by
        by_contra hlt
        push Not at hlt
        exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
      have h2P : (P₁.ancestor (tStar + 1)).scale = 2 * P.scale :=
        P₁.ancestor_succ_scale (ht1_le.trans (Nat.sub_le P₁.gen Q.gen))
      have hinf_mono : Metric.infDist u₁ P.cube ≤ Metric.infDist u₁ P₁.cube :=
        Metric.infDist_le_infDist_of_subset hP₁P.2 ⟨P₁.center, P₁.center_mem⟩
      have htri : Metric.infDist u₂ P.cube ≤ Metric.infDist u₁ P.cube + dist u₂ u₁ :=
        Metric.infDist_le_infDist_add_dist
      rw [dist_comm] at htri
      refine P.mem_dilate_of_infDist_lt ?_
      nlinarith [P₁.scale_pos, P.scale_pos]

/-- Quantitative cone condition on `coronaGraphDomain g σ η Q` for any flat cell `Q ⊆ Q₀`. -/
theorem coronaTree_cone_bound (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {Q₀ Q : DyadicCell n} (hQ₀ : isInnerGen6Cell Q₀) (hQQ₀ : Q.subcube Q₀)
    (hQ_flat : isFlatCell g (coronaEta n σ) Q)
    {u₁ u₂ : Fin n → ℝ}
    (hu₁ : u₁ ∈ coronaGraphDomain g σ (coronaEta n σ) Q)
    (hu₂ : u₂ ∈ coronaGraphDomain g σ (coronaEta n σ) Q) :
    ‖(g (WithLp.toLp 2 u₁) - g (WithLp.toLp 2 u₂)) -
        slopeAvgMap g Q.cube (WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂)‖ ≤
      (σ / 2) * ‖WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂‖ := by
  by_cases heq : u₁ = u₂
  · subst heq; simp
  · obtain ⟨P, hP_T, hu₁P, hu₂P, hP_scale⟩ :=
      exists_tree_cube_covering_pair hn hσ_pos hu₁ hu₂ heq
    have hPQ₀ : P.subcube Q₀ := DyadicCell.subcube_trans hP_T.1 hQQ₀
    have hP_ft := inCoronaTree_flat_and_tilt hQ_flat hP_T
    have hfa := corona_flatCell_approx hn hg hσ_pos hσ_le
      (dilate11_subset_unitIco_of_subcube hQ₀ hPQ₀) hP_ft.1
    let b := dorronsoroAffineConst g P.gen P.idx
    let L := dorronsoroAffineLinear g P.gen P.idx
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂
    have hd_le_w : dist u₁ u₂ ≤ ‖w‖ := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg w)]
      intro m
      simpa [w, Real.norm_eq_abs, Pi.sub_apply] using PiLp.norm_apply_le w m
    have hsplit : (g (WithLp.toLp 2 u₁) - g (WithLp.toLp 2 u₂)) - slopeAvgMap g Q.cube w =
        (g (WithLp.toLp 2 u₁) - (b + L (WithLp.toLp 2 u₁))) +
        ((b + L (WithLp.toLp 2 u₂)) - g (WithLp.toLp 2 u₂)) +
        (L w - slopeAvgMap g P.cube w) +
        (slopeAvgMap g P.cube w - slopeAvgMap g Q.cube w) := by
      have hLw : L w = L (WithLp.toLp 2 u₁) - L (WithLp.toLp 2 u₂) := map_sub L _ _
      rw [hLw]; abel
    have h1 : ‖g (WithLp.toLp 2 u₁) - (b + L (WithLp.toLp 2 u₁))‖ ≤
        coronaEps n σ * P.scale := hfa.1 u₁ hu₁P
    have h2 : ‖(b + L (WithLp.toLp 2 u₂)) - g (WithLp.toLp 2 u₂)‖ ≤
        coronaEps n σ * P.scale := by
      rw [norm_sub_rev]
      exact hfa.1 u₂ hu₂P
    have h3 : ‖L w - slopeAvgMap g P.cube w‖ ≤ (σ / 25) * ‖w‖ := by
      rw [norm_sub_rev]
      exact hfa.2.1 w
    have h4 : ‖slopeAvgMap g P.cube w - slopeAvgMap g Q.cube w‖ ≤ (σ / 16) * ‖w‖ := by
      have ht := norm_slopeAvgMap_sub_le_frob g P.cube Q.cube w
      have hsq : Real.sqrt (frobNormSq (fun i m ↦
          slopeAvgEntry g P.cube i m - slopeAvgEntry g Q.cube i m)) ≤ σ / 16 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hP_ft.2⟩
      exact ht.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg w))
    have hε_bound : 2 * coronaEps n σ * P.scale ≤ (σ / 4) * ‖w‖ := by
      have hW8 := whitneyFactor_ge_eight hn hσ_pos
      have hε1 : coronaEps n σ ≤ σ / (32 * (whitneyFactor n σ + 1)) := min_le_left _ _
      have hmul : coronaEps n σ * (8 * (whitneyFactor n σ + 1)) ≤ σ / 4 := by
        have h1' : coronaEps n σ * (8 * (whitneyFactor n σ + 1)) ≤
            (σ / (32 * (whitneyFactor n σ + 1))) * (8 * (whitneyFactor n σ + 1)) :=
          mul_le_mul_of_nonneg_right hε1 (by positivity)
        have hne : whitneyFactor n σ + 1 ≠ 0 := by linarith
        refine h1'.trans_eq ?_
        field_simp [hne]
        ring
      have hP_w : P.scale ≤ 4 * (whitneyFactor n σ + 1) * ‖w‖ :=
        hP_scale.trans (mul_le_mul_of_nonneg_left hd_le_w (by positivity))
      calc 2 * coronaEps n σ * P.scale
          ≤ 2 * coronaEps n σ * (4 * (whitneyFactor n σ + 1) * ‖w‖) :=
            mul_le_mul_of_nonneg_left hP_w (by have := coronaEps_pos hn hσ_pos; positivity)
        _ = (coronaEps n σ * (8 * (whitneyFactor n σ + 1))) * ‖w‖ := by ring
        _ ≤ (σ / 4) * ‖w‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg w)
    change ‖(g (WithLp.toLp 2 u₁) - g (WithLp.toLp 2 u₂)) - slopeAvgMap g Q.cube w‖ ≤
      (σ / 2) * ‖w‖
    rw [hsplit]
    have htri : ‖(g (WithLp.toLp 2 u₁) - (b + L (WithLp.toLp 2 u₁))) +
            ((b + L (WithLp.toLp 2 u₂)) - g (WithLp.toLp 2 u₂)) +
            (L w - slopeAvgMap g P.cube w) +
            (slopeAvgMap g P.cube w - slopeAvgMap g Q.cube w)‖ ≤
          ‖g (WithLp.toLp 2 u₁) - (b + L (WithLp.toLp 2 u₁))‖ +
          ‖(b + L (WithLp.toLp 2 u₂)) - g (WithLp.toLp 2 u₂)‖ +
          ‖L w - slopeAvgMap g P.cube w‖ +
          ‖slopeAvgMap g P.cube w - slopeAvgMap g Q.cube w‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have hcoeff : (σ / 4 + σ / 25 + σ / 16) * ‖w‖ ≤ (σ / 2) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
    have hsum_w : (σ / 4) * ‖w‖ + (σ / 25) * ‖w‖ + (σ / 16) * ‖w‖ =
        (σ / 4 + σ / 25 + σ / 16) * ‖w‖ := by ring
    linarith

/-- Neighboring Whitney stopping cubes whose doubled ambient patch balls intersect have
`4`-comparable side lengths and bounded center separation. -/
theorem whitneyStopCell_scale_comparable (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {Q₀ Q R₁ R₂ : DyadicCell n} (hQ₀ : isInnerGen6Cell Q₀) (hQQ₀ : Q.subcube Q₀)
    (hQ_flat : isFlatCell g (coronaEta n σ) Q) (hQ_nd : isNonDegenerateCell g σ Q)
    (hR₁ : whitneyStopCell g σ (coronaEta n σ) Q R₁)
    (hR₂ : whitneyStopCell g σ (coronaEta n σ) Q R₂)
    (hinter : ¬ Disjoint
      (Metric.ball (g (WithLp.toLp 2 R₁.center)) (2 * (patchRadiusFactor n * R₁.scale)))
      (Metric.ball (g (WithLp.toLp 2 R₂.center)) (2 * (patchRadiusFactor n * R₂.scale)))) :
    R₁.scale ≤ 4 * R₂.scale ∧ R₂.scale ≤ 4 * R₁.scale ∧
      dist R₁.center R₂.center ≤ (20 * patchRadiusFactor n / σ) * R₁.scale := by
  let η : ℝ := coronaEta n σ
  let Cr : ℝ := patchRadiusFactor n
  have hCr_pos : 0 < Cr := patchRadiusFactor_pos hn
  have hW8 := whitneyFactor_ge_eight hn hσ_pos
  have hball_dist : ‖g (WithLp.toLp 2 R₁.center) - g (WithLp.toLp 2 R₂.center)‖ <
      2 * Cr * (R₁.scale + R₂.scale) := by
    rw [Set.not_disjoint_iff] at hinter
    rcases hinter with ⟨y, hy₁, hy₂⟩
    have h1 : dist y (g (WithLp.toLp 2 R₁.center)) < 2 * (Cr * R₁.scale) :=
      Metric.mem_ball.mp hy₁
    have h2 : dist y (g (WithLp.toLp 2 R₂.center)) < 2 * (Cr * R₂.scale) :=
      Metric.mem_ball.mp hy₂
    have htri :=
      dist_triangle_left (g (WithLp.toLp 2 R₁.center)) (g (WithLp.toLp 2 R₂.center)) y
    rw [dist_eq_norm] at htri
    linarith
  have hcone := coronaTree_cone_bound hn hg hσ_pos hσ_le hQ₀ hQQ₀ hQ_flat
    (Or.inr ⟨R₁, hR₁, rfl⟩) (Or.inr ⟨R₂, hR₂, rfl⟩)
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 R₁.center - WithLp.toLp 2 R₂.center
  have hgw_low : (σ / 2) * ‖w‖ ≤
      ‖g (WithLp.toLp 2 R₁.center) - g (WithLp.toLp 2 R₂.center)‖ := by
    have hMw := hQ_nd w
    have htri : ‖slopeAvgMap g Q.cube w‖ ≤
        ‖g (WithLp.toLp 2 R₁.center) - g (WithLp.toLp 2 R₂.center)‖ +
        ‖(g (WithLp.toLp 2 R₁.center) - g (WithLp.toLp 2 R₂.center)) -
          slopeAvgMap g Q.cube w‖ := by
      have h := norm_add_le (g (WithLp.toLp 2 R₁.center) - g (WithLp.toLp 2 R₂.center))
        (slopeAvgMap g Q.cube w - (g (WithLp.toLp 2 R₁.center) - g (WithLp.toLp 2 R₂.center)))
      rw [add_sub_cancel, norm_sub_rev (slopeAvgMap g Q.cube w)] at h
      exact h
    linarith
  have hd_le_w : dist R₁.center R₂.center ≤ ‖w‖ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro m
    simpa [w, Real.norm_eq_abs, Pi.sub_apply] using PiLp.norm_apply_le w m
  have hdist_c : dist R₁.center R₂.center ≤ (4 * Cr / σ) * (R₁.scale + R₂.scale) := by
    have h1 : (σ / 2) * dist R₁.center R₂.center ≤ 2 * Cr * (R₁.scale + R₂.scale) := by
      have h2 : (σ / 2) * dist R₁.center R₂.center ≤ (σ / 2) * ‖w‖ :=
        mul_le_mul_of_nonneg_left hd_le_w (by positivity)
      linarith
    have h2 : dist R₁.center R₂.center ≤ (2 * Cr * (R₁.scale + R₂.scale)) / (σ / 2) :=
      (le_div_iff₀' (by positivity : 0 < σ / 2)).mpr h1
    refine h2.trans_eq ?_
    field_simp [hσ_pos.ne']
    ring
  have hupper_d : ∀ R : DyadicCell n, whitneyStopCell g σ η Q R →
      treeDist g σ η Q R.center ≤ (2 * whitneyFactor n σ + 2) * R.scale := by
    intro R hR
    have hgen2 := whitneyStopCell_gen_ge_add_two hn hσ_pos hR
    have hR_pos : 1 ≤ R.gen := by omega
    have hpar_sub_Q : R.parent.subcube Q := by
      have h1 : R.parent.subcube (R.ancestor (R.gen - Q.gen)) :=
        R.ancestor_subcube_ancestor (by omega) (Nat.sub_le R.gen Q.gen)
      rwa [R.ancestor_eq_of_subcube hR.1] at h1
    have hpar_ne : R.parent ≠ R := by
      intro h
      have hgen : R.parent.gen = R.gen := congrArg DyadicCell.gen h
      rw [DyadicCell.parent_gen] at hgen
      omega
    have hpar_not : ¬ whitneyStopPred g σ η Q R.parent :=
      hR.2.2 R.parent (R.subcube_ancestor hR_pos) hpar_sub_Q hpar_ne
    unfold whitneyStopPred at hpar_not
    push Not at hpar_not
    have hpar_gt : Q.gen < R.parent.gen := by rw [DyadicCell.parent_gen]; omega
    obtain ⟨w', hw', hdw'⟩ := hpar_not hpar_gt
    have hcw : dist R.center w' ≤ R.parent.scale := by
      have hc_mem : R.center ∈ R.parent.cube := (R.subcube_ancestor hR_pos).2 R.center_mem
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg R.parent.scale_pos.le]
      intro m
      have hcm := (mem_dyadicCube_iff.mp (R.parent.cube_def ▸ hc_mem)) m
      have hwm := (mem_dyadicCube_iff.mp (R.parent.cube_def ▸ hw')) m
      simp only [Set.mem_Ico, Real.norm_eq_abs, Pi.sub_apply, DyadicCell.scale_def] at hcm hwm ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlip := treeDist_le_add_dist g σ η Q R.center w'
    have hps := R.parent_scale hR_pos
    rw [hps] at hdw' hcw
    linarith
  have hcomp_dir : ∀ A B : DyadicCell n,
      whitneyStopCell g σ η Q A → whitneyStopCell g σ η Q B →
      dist A.center B.center ≤ (4 * Cr / σ) * (A.scale + B.scale) →
      A.scale ≤ 4 * B.scale := by
    intro A B hA hB hdAB
    have hlowA := hA.2.1.2 A.center A.center_mem
    have hupB := hupper_d B hB
    have hlip := treeDist_le_add_dist g σ η Q A.center B.center
    have h4Cr : 4 * Cr / σ ≤ whitneyFactor n σ / 4 := by
      rw [whitneyFactor_def]
      simp only [Cr]
      have hring : (16 * patchRadiusFactor n / σ + 8) / 4 =
          4 * patchRadiusFactor n / σ + 2 := by ring
      linarith
    have hA_nn := A.scale_pos.le
    have hB_nn := B.scale_pos.le
    have hcomb : whitneyFactor n σ * A.scale ≤
        (2 * whitneyFactor n σ + 2) * B.scale +
          (whitneyFactor n σ / 4) * (A.scale + B.scale) := by
      have hd' : dist A.center B.center ≤ (whitneyFactor n σ / 4) * (A.scale + B.scale) :=
        hdAB.trans (mul_le_mul_of_nonneg_right h4Cr (by linarith))
      linarith
    nlinarith
  have h12 : R₁.scale ≤ 4 * R₂.scale := hcomp_dir R₁ R₂ hR₁ hR₂ hdist_c
  have h21 : R₂.scale ≤ 4 * R₁.scale :=
    hcomp_dir R₂ R₁ hR₂ hR₁ (by rw [dist_comm, add_comm]; exact hdist_c)
  refine ⟨h12, h21, ?_⟩
  have hsum : R₁.scale + R₂.scale ≤ 5 * R₁.scale := by linarith
  calc dist R₁.center R₂.center
      ≤ (4 * Cr / σ) * (R₁.scale + R₂.scale) := hdist_c
    _ ≤ (4 * Cr / σ) * (5 * R₁.scale) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (20 * Cr / σ) * R₁.scale := by ring

end StoppingTreeAndCone

end MeasureTheory

end
