module

public import PaperLib.Geometry.SubRiemannian.SignatureCarnotChow
public import PaperLib.Probability.RoughPath.Signature.Bridge
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carnot–Carathéodory Metric, Constant-Speed Geodesics, and Subspace Topology

Carnot–Carathéodory (CC) sub-Riemannian metric geometry on
`TruncatedTensor.shuffleUnitsSubgroup ℝ ι N`:

- **CC norm, distance & metric wrapper**: `TruncatedTensor.ccNorm`, `TruncatedTensor.ccNorm_def`,
  `TruncatedTensor.ccNorm_eq_sInf_memLp`, `TruncatedTensor.ccDist`, `TruncatedTensor.ccDist_def`,
  `TruncatedTensor.WithCCMetric`, `TruncatedTensor.toWithCCMetric`,
  `TruncatedTensor.ofWithCCMetric`, `TruncatedTensor.instMetricSpaceWithCCMetric`.
- **Reparametrization invariance & Ball–Box bound**:
  `TruncatedTensor.truncatedSignature_comp_monotoneOn`,
  `TruncatedTensor.exists_isSobolevH1On_truncatedSignature_eq_of_hasShuffleRelations`,
  `TruncatedTensor.exists_ccNorm_le_mul_carnotBoxGauge`.
- **Chen factorial bound & metric axioms**:
  `TruncatedTensor.norm_levelPart_le_ccNorm_pow_div_factorial`, `TruncatedTensor.ccNorm_nonneg`,
  `TruncatedTensor.ccNorm_le_integral_norm`, `TruncatedTensor.ccNorm_one`,
  `TruncatedTensor.ccNorm_eq_zero_iff`, `TruncatedTensor.ccNorm_inv_eq`,
  `TruncatedTensor.ccNorm_mul_le`, `TruncatedTensor.ccNorm_carnotDilate`.
- **Attainment, geodesics & topology**: `TruncatedTensor.exists_isSobolevH1On_ccNorm_attained`,
  `TruncatedTensor.ccDist_geodesic`, `TruncatedTensor.exists_geodesic_withCCMetric`,
  `TruncatedTensor.ccDist_tendsto_iff`, `TruncatedTensor.withCCMetricHomeomorph`,
  `TruncatedTensor.ccNorm_reeWitnessReal_pos`, `TruncatedTensor.ccDist_one_reeWitnessReal`.
-/

public section

namespace TruncatedTensor

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Carnot–Carathéodory norm, distance, and metric wrapper -/

section CCNormDefs

/-- Carnot–Carathéodory norm `ccNorm N g` defined as the infimum of $L^1([0, 1])$ velocity
lengths `∫ r in 0..1, ‖a r‖` over all Sobolev paths `RoughPath.IsSobolevH1On x a 0 1` whose
step-`N` signature equals `g` (defaulting to `0` outside the shuffle locus). -/
noncomputable def ccNorm {ι : Type*} [Fintype ι] (N : ℕ) (g : TruncatedTensor ℝ ι N) : ℝ :=
  sInf { L : ℝ | ∃ x a : ℝ → EuclideanSpace ℝ ι,
    RoughPath.IsSobolevH1On x a 0 1 ∧ RoughPath.truncatedSignature N x 0 1 = g ∧
      L = ∫ r in (0 : ℝ)..1, ‖a r‖ }

/-- Definitional unfolding of `TruncatedTensor.ccNorm`. -/
lemma ccNorm_def {ι : Type*} [Fintype ι] (N : ℕ) (g : TruncatedTensor ℝ ι N) :
    ccNorm N g = sInf { L : ℝ | ∃ x a : ℝ → EuclideanSpace ℝ ι,
      RoughPath.IsSobolevH1On x a 0 1 ∧ RoughPath.truncatedSignature N x 0 1 = g ∧
        L = ∫ r in (0 : ℝ)..1, ‖a r‖ } := by rfl

/-- Carnot–Carathéodory distance `ccDist N g h := ccNorm N (invPoly g * h)` on
`TruncatedTensor ℝ ι N`. -/
noncomputable def ccDist {ι : Type*} [Fintype ι] (N : ℕ) (g h : TruncatedTensor ℝ ι N) : ℝ :=
  ccNorm N (invPoly g * h)

/-- Definitional unfolding of `TruncatedTensor.ccDist`. -/
lemma ccDist_def {ι : Type*} [Fintype ι] (N : ℕ) (g h : TruncatedTensor ℝ ι N) :
    ccDist N g h = ccNorm N (invPoly g * h) := by rfl

private lemma mem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one

private lemma mem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one

private lemma isSobolevH1On_zero {ι : Type*} [Fintype ι] :
    RoughPath.IsSobolevH1On (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ ι)) 0 0 1 :=
  ⟨zero_le_one, continuousOn_const, MemLp.zero, fun _ _ ↦ by simp⟩

private lemma intervalIntegrable_of_isSobolevH1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x a : ℝ → E} {s₀ t₀ : ℝ} (hx : RoughPath.IsSobolevH1On x a s₀ t₀) :
    IntervalIntegrable a volume s₀ t₀ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).mpr hx.integrableOn

private lemma isSobolevH1On_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → E} {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀))) :
    RoughPath.IsSobolevH1On (fun t ↦ ∫ r in s₀..t, a r) a s₀ t₀ := by
  let _ : Fact (volume (Icc s₀ t₀) < ⊤) := ⟨measure_Icc_lt_top⟩
  have ha_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀t₀).mpr
    (memLp_one_iff_integrable.mp (ha.mono_exponent one_le_two))
  exact ⟨hs₀t₀, uIcc_of_le hs₀t₀ ▸ intervalIntegral.continuousOn_primitive_interval' ha_iv
    (left_mem_uIcc (a := s₀) (b := t₀)), ha, fun t _ ↦ by simp⟩

/-- Characterization of `TruncatedTensor.ccNorm` via the $L^2([0, 1])$ Carathéodory ODE
formulation `RoughPath.sigControlSol N a 0 1 1 1 = g`. -/
theorem ccNorm_eq_sInf_memLp {ι : Type*} [Fintype ι] (N : ℕ) (g : TruncatedTensor ℝ ι N) :
    ccNorm N g = sInf { L : ℝ | ∃ a : ℝ → EuclideanSpace ℝ ι,
      MemLp a 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
        RoughPath.sigControlSol N a 0 1 1 1 = g ∧ L = ∫ r in (0 : ℝ)..1, ‖a r‖ } := by
  rw [ccNorm_def]; congr 1; ext L
  refine ⟨fun ⟨_, a, hx, hsig, hL⟩ ↦ ⟨a, hx.memLp, ?_, hL⟩, fun ⟨a, ha, hsol, hL⟩ ↦ ?_⟩
  · rw [RoughPath.sigControlSol_one_eq_truncatedSignature N hx mem1, hsig]
  · have hx := isSobolevH1On_primitive zero_le_one ha
    exact ⟨_, a, hx, (RoughPath.sigControlSol_one_eq_truncatedSignature N hx mem1).symm.trans hsol,
      hL⟩

/-- Nonnegativity of `TruncatedTensor.ccNorm`. -/
theorem ccNorm_nonneg {ι : Type*} [Fintype ι] (N : ℕ) (g : TruncatedTensor ℝ ι N) :
    0 ≤ ccNorm N g := by
  rw [ccNorm_def]
  exact Real.sInf_nonneg fun L ⟨_, a, _, _, hL⟩ ↦
    hL ▸ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- Upper bound `ccNorm N g ≤ ∫ r in 0..1, ‖a r‖` for any realizing Sobolev $H^1$ path. -/
theorem ccNorm_le_integral_norm {ι : Type*} [Fintype ι] {N : ℕ}
    {x a : ℝ → EuclideanSpace ℝ ι} {g : TruncatedTensor ℝ ι N}
    (hx : RoughPath.IsSobolevH1On x a 0 1) (hsig : RoughPath.truncatedSignature N x 0 1 = g) :
    ccNorm N g ≤ ∫ r in (0 : ℝ)..1, ‖a r‖ := by
  rw [ccNorm_def]
  exact csInf_le ⟨0, fun L ⟨_, _, _, _, hL⟩ ↦
    hL ▸ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _⟩ ⟨x, a, hx, hsig, rfl⟩

/-- The Carnot–Carathéodory norm of the identity `1` is `0`. -/
@[simp]
theorem ccNorm_one {ι : Type*} [Fintype ι] (N : ℕ) : ccNorm N (1 : TruncatedTensor ℝ ι N) = 0 := by
  have hsig : RoughPath.truncatedSignature N (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ ι)) 0 1 = 1 := by
    simpa only [map_zero, smul_zero, IsNilpotent.exp_zero] using
      RoughPath.truncatedSignature_linear (N := N) (0 : EuclideanSpace ℝ ι) 0 1
  have hle : ccNorm N (1 : TruncatedTensor ℝ ι N) ≤
      ∫ r in (0 : ℝ)..1, ‖(0 : ℝ → EuclideanSpace ℝ ι) r‖ :=
    ccNorm_le_integral_norm isSobolevH1On_zero hsig
  simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero] at hle
  exact le_antisymm hle (ccNorm_nonneg N 1)

/-- Type wrapper equipping `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N` with the CC metric. -/
@[ext]
structure WithCCMetric (ι : Type*) [Fintype ι] (N : ℕ) where
  /-- Underlying group-like unit in `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N`. -/
  val : shuffleUnitsSubgroup ℝ ι N

/-- Canonical wrapper map `shuffleUnitsSubgroup ℝ ι N → WithCCMetric ι N`. -/
def toWithCCMetric {ι : Type*} [Fintype ι] {N : ℕ} (u : shuffleUnitsSubgroup ℝ ι N) :
    WithCCMetric ι N := ⟨u⟩

/-- Definitional unfolding of `TruncatedTensor.toWithCCMetric`. -/
lemma toWithCCMetric_def {ι : Type*} [Fintype ι] {N : ℕ} (u : shuffleUnitsSubgroup ℝ ι N) :
    toWithCCMetric u = ⟨u⟩ := by rfl

/-- Underlying shuffle unit of `toWithCCMetric u` is `u`. -/
@[simp, grind =]
lemma val_toWithCCMetric {ι : Type*} [Fintype ι] {N : ℕ} (u : shuffleUnitsSubgroup ℝ ι N) :
    (toWithCCMetric u).val = u := by rfl

/-- Canonical unwrapper map `WithCCMetric ι N → shuffleUnitsSubgroup ℝ ι N`. -/
def ofWithCCMetric {ι : Type*} [Fintype ι] {N : ℕ} (x : WithCCMetric ι N) :
    shuffleUnitsSubgroup ℝ ι N := x.val

/-- Definitional unfolding of `TruncatedTensor.ofWithCCMetric`. -/
lemma ofWithCCMetric_def {ι : Type*} [Fintype ι] {N : ℕ} (x : WithCCMetric ι N) :
    ofWithCCMetric x = x.val := by rfl

/-- Left inverse `ofWithCCMetric (toWithCCMetric u) = u`. -/
@[simp, grind =]
lemma ofWithCCMetric_toWithCCMetric {ι : Type*} [Fintype ι] {N : ℕ}
    (u : shuffleUnitsSubgroup ℝ ι N) : ofWithCCMetric (toWithCCMetric u) = u := by rfl

/-- Right inverse `toWithCCMetric (ofWithCCMetric x) = x`. -/
@[simp, grind =]
lemma toWithCCMetric_ofWithCCMetric {ι : Type*} [Fintype ι] {N : ℕ} (x : WithCCMetric ι N) :
    toWithCCMetric (ofWithCCMetric x) = x := by rfl

/-- `WithCCMetric ι N` is nonempty, witnessed by the identity `1`. -/
instance instNonemptyWithCCMetric (ι : Type*) [Fintype ι] (N : ℕ) :
    Nonempty (WithCCMetric ι N) := ⟨toWithCCMetric 1⟩

/-- Whenever `ι` is nonempty and `N ≠ 0`, `WithCCMetric ι N` is nontrivial. -/
instance instNontrivialWithCCMetric (ι : Type*) [Fintype ι] [Nonempty ι] (N : ℕ) [NeZero N] :
    Nontrivial (WithCCMetric ι N) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let j1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne N))⟩
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have hv_shuf : (IsNilpotent.exp (inclEuclideanCLM ι N v)).HasShuffleRelations :=
    hasShuffleRelations_exp_inclLinearMap _
  refine ⟨toWithCCMetric 1, toWithCCMetric hv_shuf.toShuffleUnits, fun h ↦ ?_⟩
  have hcoe := congrArg (fun z : WithCCMetric ι N ↦
    ((z.val : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N).coeff j1 (fun _ ↦ i₀)) h
  have h0 : (((1 : shuffleUnitsSubgroup ℝ ι N) : (TruncatedTensor ℝ ι N)ˣ) :
      TruncatedTensor ℝ ι N).coeff j1 (fun _ ↦ i₀) = 0 := by
    simp only [OneMemClass.coe_one, Units.val_one, coeff_one, ite_eq_right_iff]
    intro h10; simp [j1] at h10
  have h1 : (((hv_shuf.toShuffleUnits : shuffleUnitsSubgroup ℝ ι N) : (TruncatedTensor ℝ ι N)ˣ) :
      TruncatedTensor ℝ ι N).coeff j1 (fun _ ↦ i₀) = 1 := by
    change (IsNilpotent.exp (inclEuclideanCLM ι N v)).coeff j1 (fun _ ↦ i₀) = 1
    rw [inclEuclideanCLM_apply, coeff_exp_inclLinearMap]; simp [j1, v]
  simp only [val_toWithCCMetric, h0, h1] at hcoe; exact zero_ne_one hcoe

end CCNormDefs

/-! ### 2. Reparametrization invariance, piecewise-linear realization, and Ball–Box bound -/

section ReparamAndRealization

private lemma intervalIntegrable_sub_Icc {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    {s t : ℝ} (hf : IntervalIntegrable f volume 0 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume s t :=
  hf.mono_set (by
    rw [uIcc_of_le zero_le_one]; rcases le_total s t with h | h
    · exact (uIcc_of_le h).symm ▸ Icc_subset_Icc hs.1 ht.2
    · exact (uIcc_of_ge h).symm ▸ Icc_subset_Icc ht.1 hs.2)

private lemma isSobolevH1On_sub_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x a : ℝ → E} (hx : RoughPath.IsSobolevH1On x a 0 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    x t - x s = ∫ r in s..t, a r := by
  have ha_iv := intervalIntegrable_of_isSobolevH1On hx
  rw [hx.eq_add_intervalIntegral t ht, hx.eq_add_intervalIntegral s hs, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_sub_Icc ha_iv mem0 ht) (intervalIntegrable_sub_Icc ha_iv mem0 hs)]

private lemma intervalIntegrable_sq_norm_of_isSobolevH1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x a : ℝ → E} {s₀ t₀ : ℝ} (hx : RoughPath.IsSobolevH1On x a s₀ t₀) :
    IntervalIntegrable (fun u ↦ ‖a u‖ ^ 2) volume s₀ t₀ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).mpr
    ((memLp_two_iff_integrable_sq_norm hx.memLp.aestronglyMeasurable).mp hx.memLp)

private lemma memLp_two_of_intervalIntegrable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hf_sq : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume a b) :
    MemLp f 2 (volume.restrict (Icc a b)) :=
  (memLp_two_iff_integrable_sq_norm
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf).aestronglyMeasurable).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_sq)

private lemma hasFinitePVariationOn_comp_monotoneOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {φ : ℝ → ℝ} {a b c d : ℝ} (hf : HasFinitePVariationOn 1 f (Icc c d))
    (hφ_mono : MonotoneOn φ (Icc a b)) (hφ_maps : MapsTo φ (Icc a b) (Icc c d)) :
    HasFinitePVariationOn 1 (f ∘ φ) (Icc a b) := by
  rw [hasFinitePVariationOn_iff] at hf ⊢
  exact ne_top_of_le_ne_top hf (ePVariationOn.comp_le_of_monotoneOn f φ hφ_mono hφ_maps)

private lemma youngIntegral_comp_monotoneOn {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {φ : ℝ → ℝ} {a b c d s t : ℝ}
    (hY_cont : ContinuousOn Y (Icc c d)) (hY_var : HasFinitePVariationOn 1 Y (Icc c d))
    (hX_cont : ContinuousOn X (Icc c d)) (hX_var : HasFinitePVariationOn 1 X (Icc c d))
    (hφ_cont : ContinuousOn φ (Icc a b)) (hφ_mono : MonotoneOn φ (Icc a b))
    (hφ_maps : MapsTo φ (Icc a b) (Icc c d)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    RoughPath.youngIntegral (Y ∘ φ) (X ∘ φ) (s, t) =
      RoughPath.youngIntegral Y X (φ s, φ t) := by
  have htwo : (1 : ℝ) < 1 / 1 + 1 / 1 := by norm_num
  have hYφ_c := hY_cont.comp hφ_cont hφ_maps; have hXφ_c := hX_cont.comp hφ_cont hφ_maps
  have hYφ_v := hasFinitePVariationOn_comp_monotoneOn hY_var hφ_mono hφ_maps
  have hXφ_v := hasFinitePVariationOn_comp_monotoneOn hX_var hφ_mono hφ_maps
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      RoughPath.youngIntegral (Y ∘ φ) (X ∘ φ) (u, v) =
        RoughPath.youngIntegral Y X (φ u, φ v) := fun u v hu hv huv ↦ by
    have hlim_lhs := RoughPath.tendsto_dyadicGermSum_sewingMap
      (RoughPath.isControlOn_youngVarControl zero_lt_one zero_lt_one hYφ_v hXφ_v)
      (RoughPath.continuousOn_youngVarControl zero_lt_one zero_lt_one hYφ_c hYφ_v hXφ_c hXφ_v)
      htwo zero_le_one (RoughPath.norm_germCoboundary_youngGerm_le_pVar
        zero_lt_one zero_lt_one hYφ_v hXφ_v) hu hv huv
    rw [← RoughPath.youngIntegral_apply] at hlim_lhs
    let π : ∀ n : ℕ, Fin (2 ^ n + 1) → ℝ := fun n k ↦ φ (RoughPath.dyadicInterpNode n u v k)
    have hmem : ∀ n k, RoughPath.dyadicInterpNode n u v k ∈ Icc a b :=
      fun n k ↦ Icc_subset_Icc hu.1 hv.2 (RoughPath.dyadicInterpNode_mem_Icc n huv k)
    have hπ_mono : ∀ n, Monotone (π n) := fun n _ _ hk ↦
      hφ_mono (hmem n _) (hmem n _) (RoughPath.monotone_dyadicInterpNode n huv hk)
    have hπmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∀ i : Fin (2 ^ n), π n i.succ - π n i.castSucc ≤ δ := fun δ hδ ↦ by
      obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) δ hδ
      obtain ⟨N₀, hN₀⟩ := RoughPath.exists_dyadic_step_lt (s := u) (t := v) hη
      refine eventually_atTop.mpr ⟨N₀, fun n hn i ↦ ?_⟩
      have hlt := hdist _ (hmem n i.succ) _ (hmem n i.castSucc) (by
        rw [Real.dist_eq, RoughPath.dyadicInterpNode_succ_sub_castSucc,
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) (by positivity))]; exact hN₀ n hn)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hπ_mono n (Fin.castSucc_le_succ i)))] at hlt
      exact hlt.le
    have hlim_rhs := RoughPath.tendsto_partitionGermSum_youngIntegral_of_pVar zero_lt_one
      zero_lt_one htwo hY_cont hY_var hX_cont hX_var (hφ_maps hu) (hφ_maps hv)
      (hφ_mono hu hv huv) hπ_mono (fun _ ↦ by simp [π])
      (fun _ ↦ by simp [π, RoughPath.dyadicInterpNode_last]) hπmesh
    simp_rw [show ∀ n, RoughPath.partitionGermSum (RoughPath.youngGerm Y X) (π n) =
      RoughPath.dyadicGermSum n (RoughPath.youngGerm (Y ∘ φ) (X ∘ φ)) (u, v) from
        fun _ ↦ rfl] at hlim_rhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [RoughPath.youngIntegral_swap_of_pVar zero_lt_one zero_lt_one htwo hYφ_c hYφ_v
      hXφ_c hXφ_v ht hs, hle ht hs hts.le, RoughPath.youngIntegral_swap_of_pVar zero_lt_one
        zero_lt_one htwo hY_cont hY_var hX_cont hX_var (hφ_maps ht) (hφ_maps hs)]

private lemma sigPicard_comp_monotoneOn {ι : Type*} [Fintype ι] (N m : ℕ)
    {x : ℝ → EuclideanSpace ℝ ι} {φ : ℝ → ℝ} {a b c d s t : ℝ}
    (hx_cont : ContinuousOn x (Icc c d)) (hx_bv : BoundedVariationOn x (Icc c d))
    (hφ_cont : ContinuousOn φ (Icc a b)) (hφ_mono : MonotoneOn φ (Icc a b))
    (hφ_maps : MapsTo φ (Icc a b) (Icc c d)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    RoughPath.sigPicard N m (x ∘ φ) s t = RoughPath.sigPicard N m x (φ s) (φ t) := by
  induction m generalizing s t with
  | zero => simp
  | succ m ih =>
    rw [RoughPath.sigPicard_succ, RoughPath.sigPicard_succ]; congr 1
    rw [RoughPath.youngIntegral_congr_uIcc (Y₂ := (fun τ ↦
      RoughPath.sigFieldCLM (RoughPath.sigPicard N m x (φ s) τ)) ∘ φ) (X₂ := x ∘ φ)
      (fun _ hr _ ↦ by rw [Function.comp_apply, ih hs (uIcc_subset_Icc hs ht hr)]) (fun _ _ ↦ rfl)]
    let _ : SeminormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N) :=
      ContinuousLinearMap.toNormedSpace
    exact youngIntegral_comp_monotoneOn (RoughPath.sigFieldCLM.continuous.comp_continuousOn
        (RoughPath.continuousOn_sigPicard (N := N) m hx_cont hx_bv (hφ_maps hs)))
      (ContinuousLinearMap.hasFinitePVariationOn_comp (RoughPath.sigFieldCLM (ι := ι) (N := N))
        (zero_le_one : (0 : ℝ) ≤ 1) (RoughPath.hasFinitePVariationOn_one_sigPicard (N := N) m
          hx_cont hx_bv (hφ_maps hs)))
      hx_cont ((hasFinitePVariationOn_one_iff x (Icc c d)).mpr hx_bv) hφ_cont hφ_mono hφ_maps hs ht

/-- **Time-reparametrization invariance of truncated signatures.** If $x$ is continuous of bounded
variation on $[c, d]$ and $\varphi \colon [a, b] \to [c, d]$ is continuous and monotone, then
$S_N(x \circ \varphi)_{s, t} = S_N(x)_{\varphi(s), \varphi(t)}$ for all $s, t \in [a, b]$. -/
theorem truncatedSignature_comp_monotoneOn {ι : Type*} [Fintype ι] (N : ℕ)
    {x : ℝ → EuclideanSpace ℝ ι} {φ : ℝ → ℝ} {a b c d s t : ℝ}
    (hx_cont : ContinuousOn x (Icc c d)) (hx_bv : BoundedVariationOn x (Icc c d))
    (hφ_cont : ContinuousOn φ (Icc a b)) (hφ_mono : MonotoneOn φ (Icc a b))
    (hφ_maps : MapsTo φ (Icc a b) (Icc c d)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    RoughPath.truncatedSignature N (x ∘ φ) s t = RoughPath.truncatedSignature N x (φ s) (φ t) :=
  sigPicard_comp_monotoneOn N N hx_cont hx_bv hφ_cont hφ_mono hφ_maps hs ht

private lemma exists_isSobolevH1On_of_list_exp_eq {ι : Type*} [Fintype ι] {N : ℕ}
    (vs : List (EuclideanSpace ℝ ι)) :
    ∃ x a : ℝ → EuclideanSpace ℝ ι, RoughPath.IsSobolevH1On x a 0 1 ∧
      RoughPath.truncatedSignature N x 0 1 =
        (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod ∧
      ∫ r in (0 : ℝ)..1, ‖a r‖ = (vs.map norm).sum := by
  by_cases hvs : vs.length = 0
  · rw [List.length_eq_zero_iff] at hvs; subst hvs
    refine ⟨fun _ ↦ 0, 0, isSobolevH1On_zero, ?_, by simp⟩
    simpa only [map_zero, smul_zero, IsNilpotent.exp_zero, List.map_nil, List.prod_nil] using
      RoughPath.truncatedSignature_linear (N := N) (0 : EuclideanSpace ℝ ι) 0 1
  · let m : ℕ := vs.length; have hm_real : (0 : ℝ) < (m : ℝ) := by positivity
    let tGrid : ℕ → ℝ := fun k ↦ (k : ℝ) / (m : ℝ)
    have ht0 : tGrid 0 = 0 := by simp [tGrid]
    have htm : tGrid m = 1 := by simp [tGrid, hm_real.ne']
    have ht_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → tGrid k₁ ≤ tGrid k₂ :=
      fun hk ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) hm_real.le
    have ht_mem : ∀ k ≤ m, tGrid k ∈ Icc (0 : ℝ) 1 :=
      fun k hk ↦ ⟨ht0 ▸ ht_mono (Nat.zero_le k), htm ▸ ht_mono hk⟩
    have ht_step : ∀ k : ℕ, tGrid (k + 1) - tGrid k = (m : ℝ)⁻¹ := fun k ↦ by
      simp only [tGrid, Nat.cast_add, Nat.cast_one]; field_simp [hm_real.ne']; ring
    let fJ : Fin m → ℝ → EuclideanSpace ℝ ι := fun j r ↦
      (Ico (tGrid j.val) (tGrid (j.val + 1))).indicator (fun _ ↦ (m : ℝ) • vs[j.val]) r
    let a : ℝ → EuclideanSpace ℝ ι := ∑ j : Fin m, fJ j
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have ha_lp : MemLp a 2 μ := memLp_finsetSum' Finset.univ fun j _ ↦
      (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet
    let x : ℝ → EuclideanSpace ℝ ι := fun t ↦ ∫ r in (0 : ℝ)..t, a r
    have hx := isSobolevH1On_primitive zero_le_one ha_lp
    have ha_iv := intervalIntegrable_of_isSobolevH1On hx
    have ha_ae_Icc : ∀ j : Fin m, a =ᵐ[volume.restrict (Icc (tGrid j.val) (tGrid (j.val + 1)))]
        fun _ ↦ (m : ℝ) • vs[j.val] := fun j ↦ by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ r : ℝ, r ≠ tGrid (j.val + 1))] with r hr_ne hIcc
      have hr : r ∈ Ico (tGrid j.val) (tGrid (j.val + 1)) := ⟨hIcc.1, lt_of_le_of_ne hIcc.2 hr_ne⟩
      rw [show a r = ∑ k : Fin m, fJ k r from Finset.sum_apply r Finset.univ fJ]
      refine (Finset.sum_eq_single j (fun k _ hkj ↦
        indicator_of_notMem (s := Ico (tGrid k.val) (tGrid (k.val + 1))) (fun hk ↦ hkj (Fin.ext (by
          have h1 := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hm_real).mp (hk.1.trans_lt hr.2))
          have h2 := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hm_real).mp (hr.1.trans_lt hk.2))
          omega))) _) fun h ↦ absurd (Finset.mem_univ j) h).trans (by simp [hr])
    have hsol_prefix : ∀ k ≤ m, RoughPath.sigControlSol N a 0 (tGrid k) 1 (tGrid k) =
        ((vs.take k).map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod := by
      intro k hk; induction k with
      | zero => rw [ht0, RoughPath.sigControlSol_initial]; simp
      | succ k ih =>
        have hkk1 := ht_mono (Nat.le_succ k)
        have hlmul := RoughPath.sigControlSol_left_mul N a (tGrid k) (tGrid (k + 1))
          (RoughPath.sigControlSol N a 0 (tGrid k) 1 (tGrid k)) 1 (tGrid (k + 1))
        rw [mul_one] at hlmul
        have hconst : RoughPath.IsSobolevH1On (fun r : ℝ ↦ r • ((m : ℝ) • vs[k]))
            (fun _ ↦ (m : ℝ) • vs[k]) (tGrid k) (tGrid (k + 1)) :=
          ⟨hkk1, continuousOn_id.smul continuousOn_const, memLp_const _,
            fun _ _ ↦ by rw [intervalIntegral.integral_const, sub_smul]; abel⟩
        rw [RoughPath.sigControlSol_concat N (ht_mem k (Nat.le_of_succ_le hk)).1 hkk1
          (hx.integrableOn.mono_set (Icc_subset_Icc_right (ht_mem (k + 1) hk).2))
          1 (tGrid (k + 1)) (right_mem_Icc.mpr hkk1), hlmul, ih (Nat.le_of_succ_le hk),
          RoughPath.sigControlSol_congr_ae N (ha_ae_Icc ⟨k, hk⟩) 1,
          RoughPath.sigControlSol_one_eq_truncatedSignature N hconst (right_mem_Icc.mpr hkk1),
          RoughPath.truncatedSignature_linear, ht_step k, map_smul, smul_smul,
          inv_mul_cancel₀ hm_real.ne', one_smul, List.take_succ_eq_append_getElem hk,
          List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hsig : RoughPath.truncatedSignature N x 0 1 =
        (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod := by
      rw [← RoughPath.sigControlSol_one_eq_truncatedSignature N hx mem1, ← htm,
        hsol_prefix m le_rfl]
      simp [m]
    have hlen : ∫ r in (0 : ℝ)..1, ‖a r‖ = (vs.map norm).sum := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := tGrid) (n := m)
        (f := fun r ↦ ‖a r‖) fun k hk ↦ intervalIntegrable_sub_Icc ha_iv.norm
          (ht_mem k (by omega)) (ht_mem (k + 1) hk)
      rw [ht0, htm] at hsum; rw [← hsum, ← Fin.sum_univ_eq_sum_range]
      have hterm : ∀ j : Fin m,
          (∫ r in (tGrid j.val)..(tGrid (j.val + 1)), ‖a r‖) = ‖vs[j.val]‖ := fun j ↦ by
        rw [show (∫ r in (tGrid j.val)..(tGrid (j.val + 1)), ‖a r‖) =
            ∫ _r in (tGrid j.val)..(tGrid (j.val + 1)), ‖(m : ℝ) • vs[j.val]‖ from
          intervalIntegral.integral_congr_ae (by
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ha_ae_Icc j)] with r hr hru
            rw [uIoc_of_le (ht_mono (Nat.le_succ j.val))] at hru
            exact congrArg norm (hr (Ioc_subset_Icc_self hru))),
          intervalIntegral.integral_const, smul_eq_mul, ht_step j.val, norm_smul,
          Real.norm_eq_abs, abs_of_pos hm_real]; field_simp [hm_real.ne']
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← List.sum_ofFn]
      congr 1; exact List.ext_getElem (by simp [m]) fun i _ _ ↦ by simp
    exact ⟨x, a, hx, hsig, hlen⟩

/-- **Sobolev $H^1$ realization of shuffle-group elements.** Every `g : TruncatedTensor ℝ ι N`
with `g.HasShuffleRelations` equals `RoughPath.truncatedSignature N x 0 1` for an $H^1$ path. -/
theorem exists_isSobolevH1On_truncatedSignature_eq_of_hasShuffleRelations
    {ι : Type*} [Fintype ι] {N : ℕ} {g : TruncatedTensor ℝ ι N} (hg : g.HasShuffleRelations) :
    ∃ x a : ℝ → EuclideanSpace ℝ ι,
      RoughPath.IsSobolevH1On x a 0 1 ∧ RoughPath.truncatedSignature N x 0 1 = g := by
  obtain ⟨vs, hprod⟩ := exists_list_exp_eq_of_hasShuffleRelations hg
  obtain ⟨x, a, hx, hsig, _⟩ := exists_isSobolevH1On_of_list_exp_eq (N := N) vs
  exact ⟨x, a, hx, hsig.trans hprod.symm⟩

/-- **Uniform Ball–Box upper bound on the CC norm:** `ccNorm N g ≤ C * carnotBoxGauge (log g)`. -/
theorem exists_ccNorm_le_mul_carnotBoxGauge (ι : Type*) [Fintype ι] (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : TruncatedTensor ℝ ι N,
      g.HasShuffleRelations → ccNorm N g ≤ C * carnotBoxGauge (IsNilpotent.log g) := by
  obtain ⟨_, C, hC, hball⟩ := exists_scaled_list_exp_eq_of_hasShuffleRelations ι N
  refine ⟨C, hC, fun g hg ↦ ?_⟩
  obtain ⟨vs, _, hsum, hprod⟩ := hball g hg
  obtain ⟨x, a, hx, hsig, hlen⟩ := exists_isSobolevH1On_of_list_exp_eq (N := N) vs
  exact (ccNorm_le_integral_norm hx (hsig.trans hprod.symm)).trans (hlen.le.trans hsum)

end ReparamAndRealization

/-! ### 3. Chen factorial bound, CC metric axioms, and `MetricSpace (WithCCMetric ι N)` -/

section MetricAxioms

private lemma nonempty_ccNorm_set {ι : Type*} [Fintype ι] {N : ℕ} {g : TruncatedTensor ℝ ι N}
    (hg : g.HasShuffleRelations) : { L : ℝ | ∃ x a : ℝ → EuclideanSpace ℝ ι,
      RoughPath.IsSobolevH1On x a 0 1 ∧ RoughPath.truncatedSignature N x 0 1 = g ∧
        L = ∫ r in (0 : ℝ)..1, ‖a r‖ }.Nonempty :=
  let ⟨x, a, hx, hsig⟩ := exists_isSobolevH1On_truncatedSignature_eq_of_hasShuffleRelations hg
  ⟨∫ r in (0 : ℝ)..1, ‖a r‖, x, a, hx, hsig, rfl⟩

private lemma intervalIntegrable_sigDrift {ι : Type*} [Fintype ι] {N : ℕ}
    {x a : ℝ → EuclideanSpace ℝ ι} (hx : RoughPath.IsSobolevH1On x a 0 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun r ↦ RoughPath.truncatedSignature N x s r * inclEuclideanCLM ι N (a r))
      volume 0 t := by
  have hS := RoughPath.continuousOn_truncatedSignature (N := N) hx.continuousOn
    hx.boundedVariationOn hs
  obtain ⟨M_S, hM_S⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  have ha := hx.integrableOn.mono_set (Icc_subset_Icc_right ht.2)
  refine (ha.norm.const_mul (max M_S 0)).mono' (continuous_mul.comp_aestronglyMeasurable
    (((hS.mono (Icc_subset_Icc_right ht.2)).aestronglyMeasurable measurableSet_Icc).prodMk
      ((inclEuclideanCLM ι N).continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr; rw [inclEuclideanCLM_apply]
  exact (norm_mul_inclEuclideanCLM_le _ (a r)).trans (mul_le_mul_of_nonneg_right
    ((hM_S r ⟨hr.1, hr.2.trans ht.2⟩).trans (le_max_left M_S 0)) (norm_nonneg _))

private lemma levelPart_succ_one {ι : Type*} {N m : ℕ} :
    levelPart (m + 1) (1 : TruncatedTensor ℝ ι N) = 0 := by
  ext j w; by_cases hj : j.val = m + 1 <;> simp [hj, coeff_one]

private noncomputable def levelPartCLM {ι : Type*} [Fintype ι] (N m : ℕ) :
    TruncatedTensor ℝ ι N →L[ℝ] TruncatedTensor ℝ ι N :=
  LinearMap.mkContinuous
    { toFun := levelPart m, map_add' := levelPart_add m, map_smul' := levelPart_smul m }
    1 (fun X ↦ (norm_levelPart_le m X).trans_eq (one_mul _).symm)

private lemma levelPart_succ_mul_inclEuclideanCLM {ι : Type*} [Fintype ι] {N : ℕ}
    (k : ℕ) (X : TruncatedTensor ℝ ι N) (v : EuclideanSpace ℝ ι) :
    levelPart (k + 1) (X * inclEuclideanCLM ι N v) =
      levelPart (k + 1) (levelPart k X * inclEuclideanCLM ι N v) := by
  ext j w; by_cases hj : j.val = k + 1
  · simp only [coeff_levelPart, hj, ↓reduceIte, coeff_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases ha : a.val = k
      · simp [ha]
      · simp [inclEuclideanCLM_apply, coeff_inclLinearMap, show j.val - a.val ≠ 1 by omega]
  · simp [hj]

private lemma integral_intervalIntegral_pow_mul {g : ℝ → ℝ} {t : ℝ} (m : ℕ)
    (hg : IntervalIntegrable g volume 0 t) :
    ∫ r in (0 : ℝ)..t, ((∫ u in (0 : ℝ)..r, g u) ^ m / (m.factorial : ℝ)) * g r =
      (∫ r in (0 : ℝ)..t, g r) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let L : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, g u
  have hftc := (hg.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc).integral_fderiv_apply_eq_sub (γ := L) (V := g)
    (by filter_upwards [hg.ae_hasDerivAt_integral] with r hr hmem
        exact hr (uIoc_subset_uIcc hmem) 0 left_mem_uIcc)
    (φ := fun y : ℝ ↦ y ^ (m + 1)) (contDiff_id.pow (m + 1))
  have hfderiv : ∀ r, fderiv ℝ (fun y : ℝ ↦ y ^ (m + 1)) (L r) (g r) =
      ((m + 1 : ℕ) : ℝ) * L r ^ m * g r := fun r ↦ by
    rw [(hasDerivAt_pow (m + 1) (L r)).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Nat.add_sub_cancel]; ring
  simp_rw [hfderiv] at hftc
  rw [show L 0 = 0 by simp [L], zero_pow (Nat.succ_ne_zero m), sub_zero] at hftc
  calc ∫ r in (0 : ℝ)..t, (L r ^ m / (m.factorial : ℝ)) * g r
      = (((m + 1).factorial : ℝ))⁻¹ * ∫ r in (0 : ℝ)..t, ((m + 1 : ℕ) : ℝ) * L r ^ m * g r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    _ = L t ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [hftc, div_eq_inv_mul]

private lemma norm_levelPart_truncatedSignature_le {ι : Type*} [Fintype ι] {N : ℕ}
    {x a : ℝ → EuclideanSpace ℝ ι} (hx : RoughPath.IsSobolevH1On x a 0 1) :
    ∀ (m : ℕ), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖levelPart m (RoughPath.truncatedSignature N x 0 t)‖ ≤
        (∫ r in (0 : ℝ)..t, ‖a r‖) ^ m / (m.factorial : ℝ) := by
  let S : ℝ → TruncatedTensor ℝ ι N := fun t ↦ RoughPath.truncatedSignature N x 0 t
  have ha_iv := intervalIntegrable_of_isSobolevH1On hx
  intro m; induction m with
  | zero =>
    intro t _; have hl0 : levelPart 0 (S t) = 1 := by
      ext j w; by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hj; subst hj0
        have hw0 : w = Fin.elim0 := funext fun r ↦ (Nat.not_lt_zero r.val r.isLt).elim; subst hw0
        change (S t).levelZero = 1; simp [S]
      · simp [hj]
    rw [hl0, norm_one_eq_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  | succ m ih =>
    intro t ht
    have hdrift := intervalIntegrable_sigDrift (N := N) hx mem0 ht
    have hdrift_proj : IntervalIntegrable
        (fun r ↦ levelPartCLM N (m + 1) (S r * inclEuclideanCLM ι N (a r))) volume 0 t :=
      ⟨(levelPartCLM N (m + 1)).integrable_comp hdrift.1,
        (levelPartCLM N (m + 1)).integrable_comp hdrift.2⟩
    have hpart_eq : levelPart (m + 1) (S t) =
        ∫ r in (0 : ℝ)..t, levelPart (m + 1) (S r * inclEuclideanCLM ι N (a r)) := by
      have hcomm := (levelPartCLM N (m + 1)).intervalIntegral_comp_comm hdrift
      change levelPart (m + 1) (S t) = _
      rw [show S t = RoughPath.truncatedSignature N x 0 t from rfl,
        RoughPath.truncatedSignature_eq_one_add_intervalIntegral_of_isSobolevH1On (N := N) hx ht,
        levelPart_add, levelPart_succ_one, zero_add]
      exact hcomm.symm
    have ha_0t := intervalIntegrable_sub_Icc ha_iv.norm mem0 ht
    have hprim := intervalIntegral.continuousOn_primitive_interval' ha_iv.norm
      (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [uIcc_of_le zero_le_one] at hprim
    have hnorm_le : ‖levelPart (m + 1) (S t)‖ ≤
        ∫ r in (0 : ℝ)..t, ((∫ u in (0 : ℝ)..r, ‖a u‖) ^ m / (m.factorial : ℝ)) * ‖a r‖ := by
      rw [hpart_eq]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_on ht.1 hdrift_proj.norm
          (ha_0t.continuousOn_mul (uIcc_of_le ht.1 ▸
            ((hprim.mono (Icc_subset_Icc_right ht.2)).pow m).div_const _)) fun r hr ↦ ?_)
      rw [levelPart_succ_mul_inclEuclideanCLM]
      refine (norm_levelPart_le (m + 1) _).trans ?_; rw [inclEuclideanCLM_apply]
      exact (norm_mul_inclEuclideanCLM_le (levelPart m (S r)) (a r)).trans
        (mul_le_mul_of_nonneg_right (ih r ⟨hr.1, hr.2.trans ht.2⟩) (norm_nonneg _))
    exact hnorm_le.trans_eq (integral_intervalIntegral_pow_mul m ha_0t)

/-- **Level-`m` Chen factorial bound:** `‖levelPart m g‖ ≤ (ccNorm N g) ^ m / m!`. -/
theorem norm_levelPart_le_ccNorm_pow_div_factorial {ι : Type*} [Fintype ι] {N : ℕ}
    {g : TruncatedTensor ℝ ι N} (hg : g.HasShuffleRelations) (m : ℕ) :
    ‖levelPart m g‖ ≤ (ccNorm N g) ^ m / (m.factorial : ℝ) := by
  have hbound : ∀ ε ∈ Ioi (0 : ℝ),
      ‖levelPart m g‖ ≤ (ccNorm N g + ε) ^ m / (m.factorial : ℝ) := fun ε hε ↦ by
    obtain ⟨L, ⟨x, a, hx, hsig, rfl⟩, hL⟩ := exists_lt_of_csInf_lt (nonempty_ccNorm_set hg)
      (by linarith [mem_Ioi.mp hε] : ccNorm N g < ccNorm N g + ε)
    exact (hsig ▸ norm_levelPart_truncatedSignature_le (N := N) hx m 1 mem1).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _) hL.le m)
        (by positivity))
  have hc : Continuous (fun ε : ℝ ↦ (ccNorm N g + ε) ^ m / (m.factorial : ℝ)) := by fun_prop
  exact ge_of_tendsto (by simpa only [add_zero] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (eventually_nhdsWithin_of_forall hbound)

/-- **Positive definiteness of `ccNorm` on shuffle elements:** `ccNorm N g = 0 ↔ g = 1`. -/
theorem ccNorm_eq_zero_iff {ι : Type*} [Fintype ι] {N : ℕ}
    {g : TruncatedTensor ℝ ι N} (hg : g.HasShuffleRelations) : ccNorm N g = 0 ↔ g = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ ccNorm_one N⟩
  rw [← sub_eq_zero, ← sum_levelPart_eq (sub_one_mem_augIdeal_of_levelZero_eq_one hg.1)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)
  rw [sub_eq_add_neg, levelPart_add, show -1 = (-1 : ℝ) • (1 : TruncatedTensor ℝ ι N) by simp,
    levelPart_smul, levelPart_succ_one, smul_zero, add_zero, ← norm_eq_zero]
  have hle := norm_levelPart_le_ccNorm_pow_div_factorial hg (k + 1)
  rw [h0, zero_pow (Nat.succ_ne_zero k), zero_div] at hle; exact le_antisymm hle (norm_nonneg _)

private lemma invPoly_eq_of_mul_eq_one {ι : Type*} {N : ℕ}
    {g h : TruncatedTensor ℝ ι N} (hg0 : g.levelZero ≠ 0) (hgh : g * h = 1) : invPoly g = h := by
  calc invPoly g = invPoly g * (g * h) := by rw [hgh, mul_one]
    _ = (invPoly g * g) * h := (mul_assoc _ _ _).symm
    _ = h := by rw [invPoly_mul_eq_one hg0, one_mul]

private lemma invPoly_levelZero_ne_zero {ι : Type*} {N : ℕ}
    {g : TruncatedTensor ℝ ι N} (hg0 : g.levelZero ≠ 0) : (invPoly g).levelZero ≠ 0 := fun h0 ↦ by
  have h1 := congrArg levelZero (invPoly_mul_eq_one hg0)
  rw [levelZero_mul, h0, zero_mul, levelZero_one] at h1; exact zero_ne_one h1

private lemma hasShuffleRelations_invPoly_iff {ι : Type*} {N : ℕ} (g : TruncatedTensor ℝ ι N) :
    (invPoly g).HasShuffleRelations ↔ g.HasShuffleRelations := by
  constructor
  · intro hinv
    have hg0 : g.levelZero ≠ 0 := fun h0 ↦ by
      have h1 : (0 : TruncatedTensor ℝ ι N).levelZero = 1 := by simpa [invPoly_def, h0] using hinv.1
      rw [levelZero_zero] at h1; exact zero_ne_one h1
    have hg_eq : g = (invPoly g).antipode := by
      rw [← one_mul (invPoly g).antipode, ← mul_invPoly_eq_one hg0, mul_assoc,
        hinv.mul_antipode_eq_one, mul_one]
    exact hg_eq ▸ hinv.antipode
  · intro hg; have hg0 : g.levelZero ≠ 0 := hg.1 ▸ one_ne_zero
    rw [invPoly_eq_of_mul_eq_one hg0 hg.mul_antipode_eq_one]; exact hg.antipode

private lemma invPoly_invPoly_of_levelZero_ne_zero {ι : Type*} {N : ℕ}
    {g : TruncatedTensor ℝ ι N} (hg0 : g.levelZero ≠ 0) : invPoly (invPoly g) = g :=
  invPoly_eq_of_mul_eq_one (invPoly_levelZero_ne_zero hg0) (invPoly_mul_eq_one hg0)

private lemma invPoly_mul_of_levelZero_ne_zero {ι : Type*} {N : ℕ}
    {g h : TruncatedTensor ℝ ι N} (hg0 : g.levelZero ≠ 0) (hh0 : h.levelZero ≠ 0) :
    invPoly (g * h) = invPoly h * invPoly g := by
  refine invPoly_eq_of_mul_eq_one (by rw [levelZero_mul]; exact mul_ne_zero hg0 hh0) ?_
  calc (g * h) * (invPoly h * invPoly g) = g * (h * invPoly h) * invPoly g := by simp [mul_assoc]
    _ = 1 := by rw [mul_invPoly_eq_one hh0, mul_one, mul_invPoly_eq_one hg0]

private lemma invPoly_carnotDilate {ι : Type*} {N : ℕ} (r : ℝ) (g : TruncatedTensor ℝ ι N) :
    invPoly (carnotDilate r g) = carnotDilate r (invPoly g) := by
  rw [invPoly_def, invPoly_def, levelZero_carnotDilate]
  change (g.levelZero)⁻¹ • ∑ j ∈ Finset.range (N + 1),
      (1 - (g.levelZero)⁻¹ • carnotDilateAlgHom r ι N g) ^ j =
    carnotDilateAlgHom r ι N ((g.levelZero)⁻¹ •
      ∑ j ∈ Finset.range (N + 1), (1 - (g.levelZero)⁻¹ • g) ^ j)
  simp only [map_smul, map_sum, map_pow, map_sub, map_one]

private lemma ccNorm_eq_zero_of_not_hasShuffleRelations {ι : Type*} [Fintype ι] {N : ℕ}
    {g : TruncatedTensor ℝ ι N} (hg : ¬ g.HasShuffleRelations) : ccNorm N g = 0 := by
  have hset : { L : ℝ | ∃ x a : ℝ → EuclideanSpace ℝ ι,
      RoughPath.IsSobolevH1On x a 0 1 ∧ RoughPath.truncatedSignature N x 0 1 = g ∧
        L = ∫ r in (0 : ℝ)..1, ‖a r‖ } = ∅ := by
    ext L; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x a hx hsig _
    exact hg (hsig ▸ RoughPath.hasShuffleRelations_truncatedSignature hx.continuousOn
      hx.boundedVariationOn mem0 mem1)
  rw [ccNorm_def, hset, Real.sInf_empty]

private lemma ccNorm_inv_le {ι : Type*} [Fintype ι] (N : ℕ) (g : TruncatedTensor ℝ ι N) :
    ccNorm N (invPoly g) ≤ ccNorm N g := by
  by_cases hg : g.HasShuffleRelations
  · rw [ccNorm_def]; refine le_csInf (nonempty_ccNorm_set hg) fun L ⟨x, a, hx, hsig, hL⟩ ↦ ?_
    let xRev : ℝ → EuclideanSpace ℝ ι := fun t ↦ x (1 - t)
    let aRev : ℝ → EuclideanSpace ℝ ι := fun t ↦ -a (1 - t)
    have hrev : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have haRev_lp : MemLp aRev 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      memLp_two_of_intervalIntegrable zero_le_one
        (by simpa [aRev] using ((intervalIntegrable_of_isSobolevH1On hx).neg.comp_sub_left 1).symm)
        (by simpa [aRev, norm_neg] using
          ((intervalIntegrable_sq_norm_of_isSobolevH1On hx).comp_sub_left 1).symm)
    have hxRev : RoughPath.IsSobolevH1On xRev aRev 0 1 :=
      ⟨zero_le_one, hx.continuousOn.comp (by fun_prop) hrev, haRev_lp, fun t ht ↦ by
        rw [show (∫ r in (0 : ℝ)..t, aRev r) = -∫ u in (1 - t)..1, a u by
          rw [show (∫ r in (0 : ℝ)..t, aRev r) = -∫ r in (0 : ℝ)..t, a (1 - r) from
            intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left a 1]; simp]
        dsimp only [xRev]
        rw [sub_zero, ← isSobolevH1On_sub_eq_intervalIntegral hx (hrev ht) mem1]; abel⟩
    let ξ : ℝ → TruncatedTensor ℝ ι N := fun t ↦ RoughPath.truncatedSignature N x 1 (1 - t)
    have hS_cont := RoughPath.continuousOn_truncatedSignature (N := N) hx.continuousOn
      hx.boundedVariationOn mem1
    let _ : SeminormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N) :=
      ContinuousLinearMap.toNormedSpace
    have hY_cont : ContinuousOn (fun r ↦ RoughPath.sigFieldCLM
        (RoughPath.truncatedSignature N x 1 r)) (Icc 0 1) :=
      RoughPath.sigFieldCLM.continuous.comp_continuousOn hS_cont
    have hY_bv : BoundedVariationOn (fun r ↦ RoughPath.sigFieldCLM
        (RoughPath.truncatedSignature N x 1 r)) (Icc 0 1) :=
      (hasFinitePVariationOn_one_iff _ _).mp (ContinuousLinearMap.hasFinitePVariationOn_comp
        (RoughPath.sigFieldCLM (ι := ι) (N := N)) (zero_le_one : (0 : ℝ) ≤ 1)
        (RoughPath.hasFinitePVariationOn_one_truncatedSignature (N := N) hx.continuousOn
          hx.boundedVariationOn mem1))
    have hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1,
        ξ t = 1 + ∫ r in (0 : ℝ)..t, RoughPath.sigControlDrift N aRev r (ξ r) := fun t ht ↦ by
      rw [show ξ t = RoughPath.truncatedSignature N x 1 (1 - t) from rfl,
        RoughPath.truncatedSignature_eq_one_add_youngIntegral hx.continuousOn hx.boundedVariationOn
          mem1 (hrev ht), RoughPath.youngIntegral_eq_intervalIntegral_of_isSobolevH1On
          hx hY_cont hY_bv mem1 (hrev ht)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u ↦ ξ (1 - u) * inclEuclideanCLM ι N (a u)) 1 (a := 0) (b := t)
      simp only [sub_zero, sub_sub_cancel] at hsub
      congr 1; rw [intervalIntegral.integral_symm (1 - t) 1,
        show (∫ u in (1 - t)..1, RoughPath.sigFieldCLM (RoughPath.truncatedSignature N x 1 u) (a u))
          = ∫ u in (1 - t)..1, ξ (1 - u) * inclEuclideanCLM ι N (a u) from
            intervalIntegral.integral_congr fun u _ ↦ by
              rw [RoughPath.sigFieldCLM_apply_inclEuclideanCLM]; simp [ξ],
        ← hsub, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r _ ↦ by
        simp [aRev, RoughPath.sigControlDrift_apply]
    have hξ_sol := RoughPath.eqOn_sigControlSol_of_eq_add_intervalIntegral zero_le_one
      hxRev.integrableOn (hS_cont.comp (by fun_prop) hrev) hξ_eq mem1
    have hsig_rev : RoughPath.truncatedSignature N xRev 0 1 = invPoly g := by
      rw [← RoughPath.sigControlSol_one_eq_truncatedSignature N hxRev mem1, ← hξ_sol]
      simp only [Function.comp_apply, sub_self]
      have hmul := RoughPath.truncatedSignature_mul_truncatedSignature (N := N) hx.continuousOn
        hx.boundedVariationOn mem0 mem1 mem0
      rw [RoughPath.truncatedSignature_self, hsig] at hmul
      exact (invPoly_eq_of_mul_eq_one (by rw [hg.1]; exact one_ne_zero) hmul).symm
    exact (ccNorm_le_integral_norm hxRev hsig_rev).trans_eq (by
      rw [hL, show (fun r ↦ ‖aRev r‖) = fun r ↦ ‖a (1 - r)‖ from funext fun r ↦ by simp [aRev],
        intervalIntegral.integral_comp_sub_left (fun u ↦ ‖a u‖) 1]; simp)
  · rw [ccNorm_eq_zero_of_not_hasShuffleRelations ((hasShuffleRelations_invPoly_iff g).not.mpr hg)]
    exact ccNorm_nonneg N g

/-- **Inversion symmetry of the Carnot–Carathéodory norm:** `ccNorm N (invPoly g) = ccNorm N g`. -/
@[simp]
theorem ccNorm_inv_eq {ι : Type*} [Fintype ι] (N : ℕ) (g : TruncatedTensor ℝ ι N) :
    ccNorm N (invPoly g) = ccNorm N g := by
  refine le_antisymm (ccNorm_inv_le N g) ?_
  by_cases hg0 : g.levelZero = 0
  · rw [ccNorm_eq_zero_of_not_hasShuffleRelations fun h ↦ one_ne_zero (h.1.symm.trans hg0)]
    exact ccNorm_nonneg N (invPoly g)
  · conv_lhs => rw [← invPoly_invPoly_of_levelZero_ne_zero hg0]
    exact ccNorm_inv_le N (invPoly g)

private lemma intervalIntegrable_comp_affine_pos {F : Type*} [NormedAddCommGroup F] (f : ℝ → F)
    {c d α β : ℝ} (hα : 0 < α) (hf : IntervalIntegrable f volume (α * c + β) (α * d + β)) :
    IntervalIntegrable (fun t ↦ f (α * t + β)) volume c d := by
  have hadd : IntervalIntegrable (fun u ↦ f (u + β)) volume (α * c) (α * d) := by
    simpa [add_sub_cancel_right] using hf.comp_add_right β
  simpa [mul_div_cancel_left₀ _ hα.ne'] using
    (IntervalIntegrable.comp_mul_left_iff (a := α * c) (b := α * d) hα.ne').mpr hadd

private lemma isSobolevH1On_comp_affine_pos {ι : Type*} [Fintype ι]
    {x a : ℝ → EuclideanSpace ℝ ι} {c d α β : ℝ} (hα : 0 < α)
    (hx : RoughPath.IsSobolevH1On x a (α * c + β) (α * d + β)) (hcd : c ≤ d) :
    RoughPath.IsSobolevH1On (fun t ↦ x (α * t + β)) (fun t ↦ α • a (α * t + β)) c d ∧
      ∫ t in c..d, ‖α • a (α * t + β)‖ = ∫ u in (α * c + β)..(α * d + β), ‖a u‖ := by
  have hmaps : MapsTo (fun t ↦ α * t + β) (Icc c d) (Icc (α * c + β) (α * d + β)) :=
    fun _ ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hsmul : IntervalIntegrable (fun t ↦ α • a (α * t + β)) volume c d :=
    (intervalIntegrable_comp_affine_pos a hα (intervalIntegrable_of_isSobolevH1On hx)).smul α
  have hsq : IntervalIntegrable (fun t ↦ ‖α • a (α * t + β)‖ ^ 2) volume c d := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_pow] using
      (intervalIntegrable_comp_affine_pos (fun u ↦ ‖a u‖ ^ 2) hα
        (intervalIntegrable_sq_norm_of_isSobolevH1On hx)).const_mul (α ^ 2)
  refine ⟨⟨hcd, hx.continuousOn.comp (by fun_prop) hmaps,
    memLp_two_of_intervalIntegrable hcd hsmul hsq, fun t ht ↦ ?_⟩, ?_⟩
  · rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_add a α β]
    exact hx.eq_add_intervalIntegral (α * t + β) (hmaps ht)
  · rw [show (fun t ↦ ‖α • a (α * t + β)‖) = fun t ↦ α * ‖a (α * t + β)‖ from funext fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα], intervalIntegral.integral_const_mul,
      ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add (fun u ↦ ‖a u‖) α β]

private lemma intervalIntegrable_concat {F : Type*} [NormedAddCommGroup F] {f₁ f₂ : ℝ → F}
    (hf₁ : IntervalIntegrable f₁ volume 0 1) (hf₂ : IntervalIntegrable f₂ volume 0 1) :
    IntervalIntegrable (fun t ↦ if t ≤ 1 then f₁ t else f₂ (t - 1)) volume 0 1 ∧
      IntervalIntegrable (fun t ↦ if t ≤ 1 then f₁ t else f₂ (t - 1)) volume 1 2 := by
  have hb12 : IntervalIntegrable (fun t ↦ f₂ (t - 1)) volume 1 2 := by
    simpa only [zero_add, one_add_one_eq_two] using hf₂.comp_sub_right 1
  exact ⟨hf₁.congr fun _ ht ↦ by rw [uIoc_of_le zero_le_one] at ht; simp [ht.2],
    hb12.congr fun _ ht ↦ by rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht; simp [ht.1.not_ge]⟩

/-- **Subadditivity (triangle inequality) of the Carnot–Carathéodory norm** on shuffle-group
elements: `ccNorm N (g * h) ≤ ccNorm N g + ccNorm N h`. -/
theorem ccNorm_mul_le {ι : Type*} [Fintype ι] {N : ℕ} {g h : TruncatedTensor ℝ ι N}
    (hg : g.HasShuffleRelations) (hh : h.HasShuffleRelations) :
    ccNorm N (g * h) ≤ ccNorm N g + ccNorm N h := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L₁, ⟨x₁, a₁, hx₁, hsig₁, rfl⟩, hL₁⟩ := exists_lt_of_csInf_lt (nonempty_ccNorm_set hg)
    (by linarith : ccNorm N g < ccNorm N g + ε / 2)
  obtain ⟨L₂, ⟨x₂, a₂, hx₂, hsig₂, rfl⟩, hL₂⟩ := exists_lt_of_csInf_lt (nonempty_ccNorm_set hh)
    (by linarith : ccNorm N h < ccNorm N h + ε / 2)
  let z := RoughPath.pathConcat x₁ x₂ 1
  let b : ℝ → EuclideanSpace ℝ ι := fun t ↦ if t ≤ 1 then a₁ t else a₂ (t - 1)
  obtain ⟨hb_iv01, hb_iv12⟩ := intervalIntegrable_concat
    (intervalIntegrable_of_isSobolevH1On hx₁) (intervalIntegrable_of_isSobolevH1On hx₂)
  obtain ⟨hsq₁, hsq₂⟩ := intervalIntegrable_concat
    (intervalIntegrable_sq_norm_of_isSobolevH1On hx₁)
    (intervalIntegrable_sq_norm_of_isSobolevH1On hx₂)
  have hsq_eq : (fun t ↦ ‖b t‖ ^ 2) = fun t ↦ if t ≤ 1 then ‖a₁ t‖ ^ 2 else ‖a₂ (t - 1)‖ ^ 2 :=
    funext fun t ↦ by by_cases ht : t ≤ 1 <;> simp [b, ht]
  have hb_lp := memLp_two_of_intervalIntegrable (by norm_num) (hb_iv01.trans hb_iv12)
    (hsq_eq ▸ hsq₁.trans hsq₂)
  have hz_int : ∀ t ∈ Icc (0 : ℝ) 2, z t = z 0 + ∫ r in (0 : ℝ)..t, b r := fun t ht ↦ by
    have hz0 := RoughPath.pathConcat_apply_of_le x₁ x₂ zero_le_one
    dsimp only [z]; rcases le_or_gt t 1 with ht1 | h1t
    · rw [RoughPath.pathConcat_apply_of_le x₁ x₂ ht1, hz0,
        hx₁.eq_add_intervalIntegral t ⟨ht.1, ht1⟩]
      exact congrArg (x₁ 0 + ·) (intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le ht.1] at hr; simp [b, hr.2.trans ht1])
    · rw [RoughPath.pathConcat_apply_of_gt x₁ x₂ h1t, hz0, hx₁.eq_add_intervalIntegral 1 mem1,
        hx₂.eq_add_intervalIntegral (t - 1) ⟨by linarith, by linarith [ht.2]⟩, add_sub_cancel_left,
        show ∫ r in (0 : ℝ)..1, a₁ r = ∫ r in (0 : ℝ)..1, b r from intervalIntegral.integral_congr
          fun r hr ↦ by rw [uIcc_of_le zero_le_one] at hr; simp [b, hr.2],
        show ∫ r in (0 : ℝ)..(t - 1), a₂ r = ∫ r in (1 : ℝ)..t, b r by
          rw [show (∫ r in (0 : ℝ)..(t - 1), a₂ r) = ∫ r in (1 : ℝ)..t, a₂ (r - 1) by
            rw [intervalIntegral.integral_comp_sub_right a₂ 1]; simp]
          exact intervalIntegral.integral_congr_ae (by
            filter_upwards with r hr
            rw [uIoc_of_le h1t.le] at hr; simp [b, hr.1.not_ge]),
        add_comm (∫ r in (1 : ℝ)..t, b r), add_assoc,
        intervalIntegral.integral_add_adjacent_intervals hb_iv01 (hb_iv12.mono_set (by
          rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIcc_of_le h1t.le]
          exact Icc_subset_Icc_right ht.2))]
  have hz : RoughPath.IsSobolevH1On z b 0 2 := ⟨by norm_num, by
    simpa only [one_add_one_eq_two] using RoughPath.continuousOn_pathConcat zero_le_one zero_le_one
      hx₁.continuousOn hx₂.continuousOn, hb_lp, hz_int⟩
  have hz_sig : RoughPath.truncatedSignature N z 0 2 = g * h := by
    simpa only [one_add_one_eq_two, hsig₁, hsig₂] using
      RoughPath.truncatedSignature_pathConcat (N := N) zero_le_one zero_le_one hx₁.continuousOn
        hx₁.boundedVariationOn hx₂.continuousOn hx₂.boundedVariationOn
  have hz_len : ∫ r in (0 : ℝ)..2, ‖b r‖ =
      (∫ r in (0 : ℝ)..1, ‖a₁ r‖) + ∫ r in (0 : ℝ)..1, ‖a₂ r‖ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hb_iv01.norm hb_iv12.norm]; congr 1
    · exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le zero_le_one] at hr; simp [hr.2]
    · rw [show (∫ r in (1 : ℝ)..2, ‖b r‖) = ∫ r in (1 : ℝ)..2, ‖a₂ (r - 1)‖ from
        intervalIntegral.integral_congr_ae (by
          filter_upwards with r hr
          rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr; simp [b, hr.1.not_ge]),
        intervalIntegral.integral_comp_sub_right (fun u ↦ ‖a₂ u‖) 1]; norm_num
  obtain ⟨hx_res, hlen_res⟩ := isSobolevH1On_comp_affine_pos (α := 2) (β := 0) (c := 0) (d := 1)
    two_pos (by simpa using hz) zero_le_one
  simp only [mul_zero, add_zero, mul_one] at hx_res hlen_res
  have hsig_res : RoughPath.truncatedSignature N (fun t ↦ z (2 * t)) 0 1 = g * h := by
    simpa [Function.comp_def, hz_sig] using truncatedSignature_comp_monotoneOn N (x := z)
      (φ := fun t ↦ 2 * t) (a := 0) (b := 1) (c := 0) (d := 2) hz.continuousOn
      hz.boundedVariationOn (by fun_prop) (fun _ _ _ _ hle ↦ by linarith)
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) mem0 mem1
  linarith [ccNorm_le_integral_norm hx_res hsig_res, hlen_res, hz_len]

private lemma isSobolevH1On_const_smul {ι : Type*} [Fintype ι] (c : ℝ)
    {x a : ℝ → EuclideanSpace ℝ ι} (hx : RoughPath.IsSobolevH1On x a 0 1) :
    RoughPath.IsSobolevH1On (fun t ↦ c • x t) (fun t ↦ c • a t) 0 1 :=
  ⟨zero_le_one, hx.continuousOn.const_smul c, hx.memLp.const_smul c, fun t ht ↦ by
    rw [intervalIntegral.integral_smul, ← smul_add, ← hx.eq_add_intervalIntegral t ht]⟩

private lemma carnotDilate_truncatedSignature_of_isSobolevH1On {ι : Type*} [Fintype ι]
    {N : ℕ} (r : ℝ) {x a : ℝ → EuclideanSpace ℝ ι} (hx : RoughPath.IsSobolevH1On x a 0 1) :
    carnotDilate r (RoughPath.truncatedSignature N x 0 1) =
      RoughPath.truncatedSignature N (fun t ↦ r • x t) 0 1 := by
  let D : TruncatedTensor ℝ ι N →L[ℝ] TruncatedTensor ℝ ι N :=
    (carnotDilateAlgHom r ι N).toLinearMap.toContinuousLinearMap
  have hy := isSobolevH1On_const_smul r hx
  let ξ : ℝ → TruncatedTensor ℝ ι N := fun t ↦ carnotDilate r (RoughPath.truncatedSignature N x 0 t)
  have hS_cont := RoughPath.continuousOn_truncatedSignature (N := N) hx.continuousOn
    hx.boundedVariationOn mem0
  have hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      ξ t = 1 + ∫ u in (0 : ℝ)..t, RoughPath.sigControlDrift N (fun t ↦ r • a t) u (ξ u) :=
    fun t ht ↦ by
      have hdrift := intervalIntegrable_sigDrift (N := N) hx mem0 ht
      change D (RoughPath.truncatedSignature N x 0 t) = _
      rw [RoughPath.truncatedSignature_eq_one_add_intervalIntegral_of_isSobolevH1On (N := N) hx ht,
        map_add, show D 1 = 1 from carnotDilate_one_tensor r, ← D.intervalIntegral_comp_comm hdrift]
      exact congrArg (1 + ·) (intervalIntegral.integral_congr fun u _ ↦ by
        change carnotDilate r (RoughPath.truncatedSignature N x 0 u * inclEuclideanCLM ι N (a u)) =
          ξ u * inclEuclideanCLM ι N (r • a u)
        rw [carnotDilate_mul, carnotDilate_inclEuclideanCLM])
  have hξ_sol : ξ 1 = RoughPath.sigControlSol N (fun t ↦ r • a t) 0 1 1 1 :=
    RoughPath.eqOn_sigControlSol_of_eq_add_intervalIntegral zero_le_one hy.integrableOn
      ((continuous_carnotDilate r).comp_continuousOn hS_cont) hξ_eq mem1
  exact hξ_sol.trans (RoughPath.sigControlSol_one_eq_truncatedSignature N hy mem1)

/-- **Carnot dilation homogeneity of the CC norm:** `ccNorm N (carnotDilate r g) = |r| * ccNorm N g`
for every `r : ℝ` and `g : TruncatedTensor ℝ ι N`. -/
@[simp]
theorem ccNorm_carnotDilate {ι : Type*} [Fintype ι] (N : ℕ) (r : ℝ)
    (g : TruncatedTensor ℝ ι N) : ccNorm N (carnotDilate r g) = |r| * ccNorm N g := by
  have hzero : ∀ w : TruncatedTensor ℝ ι N, w.levelZero = 1 → carnotDilate 0 w = 1 := fun w hw ↦ by
    ext j w'; rw [coeff_carnotDilate]; by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hj; subst hj0
      have hw0 : w' = Fin.elim0 := funext fun t ↦ (Nat.not_lt_zero t.val t.isLt).elim; subst hw0
      simp only [pow_zero, one_mul, show w.coeff ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0 = 1 by
        simpa [levelZero_def] using hw, coeff_one, ↓reduceIte]
    · simp [hj, coeff_one]
  have hle : ∀ (c : ℝ) (w : TruncatedTensor ℝ ι N),
      ccNorm N (carnotDilate c w) ≤ |c| * ccNorm N w := fun c w ↦ by
    by_cases hc : c = 0
    · subst hc; simp only [abs_zero, zero_mul]
      by_cases hcw : (carnotDilate 0 w).HasShuffleRelations
      · rw [hzero w ((levelZero_carnotDilate 0 w).symm.trans hcw.1), ccNorm_one]
      · rw [ccNorm_eq_zero_of_not_hasShuffleRelations hcw]
    · by_cases hw : w.HasShuffleRelations
      · have hcpos : 0 < |c| := abs_pos.mpr hc
        rw [← div_le_iff₀' hcpos, ccNorm_def]; refine le_csInf (nonempty_ccNorm_set hw) ?_
        rintro L ⟨x, a, hx, hsig, rfl⟩; rw [div_le_iff₀' hcpos]
        have hlen : ∫ u in (0 : ℝ)..1, ‖c • a u‖ = |c| * ∫ u in (0 : ℝ)..1, ‖a u‖ := by
          rw [show (fun u ↦ ‖c • a u‖) = fun u ↦ |c| * ‖a u‖ from funext fun u ↦ by
            rw [norm_smul, Real.norm_eq_abs], intervalIntegral.integral_const_mul]
        exact (ccNorm_le_integral_norm (isSobolevH1On_const_smul c hx)
          (hsig ▸ (carnotDilate_truncatedSignature_of_isSobolevH1On c hx).symm)).trans_eq hlen
      · rw [ccNorm_eq_zero_of_not_hasShuffleRelations fun hcw ↦ hw <|
          (by rw [← carnotDilate_mul_param, inv_mul_cancel₀ hc, carnotDilate_one] :
            carnotDilate c⁻¹ (carnotDilate c w) = w) ▸ carnotDilate_hasShuffleRelations c⁻¹ hcw]
        exact mul_nonneg (abs_nonneg c) (ccNorm_nonneg N w)
  by_cases hr : r = 0
  · subst hr; simp only [abs_zero, zero_mul]
    exact le_antisymm (by simpa using hle 0 g) (ccNorm_nonneg N (carnotDilate 0 g))
  · refine le_antisymm (hle r g) ?_
    have hback := hle r⁻¹ (carnotDilate r g)
    rw [← carnotDilate_mul_param, inv_mul_cancel₀ hr, carnotDilate_one, abs_inv] at hback
    have hrpos : 0 < |r| := abs_pos.mpr hr
    calc |r| * ccNorm N g ≤ |r| * (|r|⁻¹ * ccNorm N (carnotDilate r g)) :=
          mul_le_mul_of_nonneg_left hback hrpos.le
      _ = ccNorm N (carnotDilate r g) := by rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]

/-- Nonnegativity of `TruncatedTensor.ccDist`. -/
theorem ccDist_nonneg {ι : Type*} [Fintype ι] (N : ℕ) (g h : TruncatedTensor ℝ ι N) :
    0 ≤ ccDist N g h := ccNorm_nonneg N _

/-- Reflexivity `ccDist N g g = 0`. -/
@[simp]
theorem ccDist_self {ι : Type*} [Fintype ι] (N : ℕ) (g : TruncatedTensor ℝ ι N) :
    ccDist N g g = 0 := by
  rw [ccDist_def]
  by_cases hg0 : g.levelZero = 0
  · rw [show invPoly g = 0 by simp [invPoly_def, hg0], zero_mul]
    exact ccNorm_eq_zero_of_not_hasShuffleRelations fun h ↦
      zero_ne_one (levelZero_zero (R := ℝ) (ι := ι) (k := N) ▸ h.1)
  · rw [invPoly_mul_eq_one hg0, ccNorm_one]

/-- Symmetry `ccDist N g h = ccDist N h g`. -/
theorem ccDist_comm {ι : Type*} [Fintype ι] (N : ℕ) (g h : TruncatedTensor ℝ ι N) :
    ccDist N g h = ccDist N h g := by
  rw [ccDist_def, ccDist_def]
  have hz : ∀ {u v : TruncatedTensor ℝ ι N}, u.levelZero = 0 ∨ v.levelZero = 0 →
      ccNorm N (invPoly u * v) = 0 := fun {u v} huv ↦
    ccNorm_eq_zero_of_not_hasShuffleRelations fun h1 ↦ by
      have h0 := h1.1
      rcases huv with hu0 | hv0
      · rw [show invPoly u = 0 by simp [invPoly_def, hu0], zero_mul, levelZero_zero] at h0
        exact zero_ne_one h0
      · rw [levelZero_mul, hv0, mul_zero] at h0; exact zero_ne_one h0
  by_cases hg0 : g.levelZero = 0
  · rw [hz (Or.inl hg0), hz (Or.inr hg0)]
  · by_cases hh0 : h.levelZero = 0
    · rw [hz (Or.inr hh0), hz (Or.inl hh0)]
    · rw [← ccNorm_inv_eq N (invPoly g * h),
        invPoly_mul_of_levelZero_ne_zero (invPoly_levelZero_ne_zero hg0) hh0,
        invPoly_invPoly_of_levelZero_ne_zero hg0]

/-- Triangle inequality for `TruncatedTensor.ccDist` on shuffle-group elements. -/
theorem ccDist_triangle {ι : Type*} [Fintype ι] {N : ℕ} {g h k : TruncatedTensor ℝ ι N}
    (hg : g.HasShuffleRelations) (hh : h.HasShuffleRelations) (hk : k.HasShuffleRelations) :
    ccDist N g k ≤ ccDist N g h + ccDist N h k := by
  rw [ccDist_def, ccDist_def, ccDist_def,
    show invPoly g * k = (invPoly g * h) * (invPoly h * k) by
      rw [mul_assoc, ← mul_assoc h, mul_invPoly_eq_one (hh.1 ▸ one_ne_zero), one_mul]]
  exact ccNorm_mul_le (((hasShuffleRelations_invPoly_iff g).mpr hg).mul hh)
    (((hasShuffleRelations_invPoly_iff h).mpr hh).mul hk)

/-- Separation axiom `ccDist N g h = 0 ↔ g = h` on shuffle-group elements. -/
theorem ccDist_eq_zero_iff {ι : Type*} [Fintype ι] {N : ℕ} {g h : TruncatedTensor ℝ ι N}
    (hg : g.HasShuffleRelations) (hh : h.HasShuffleRelations) :
    ccDist N g h = 0 ↔ g = h := by
  rw [ccDist_def, ccNorm_eq_zero_iff (((hasShuffleRelations_invPoly_iff g).mpr hg).mul hh)]
  have hg0 : g.levelZero ≠ 0 := by rw [hg.1]; exact one_ne_zero
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1 ▸ invPoly_mul_eq_one hg0⟩
  have h2 := congrArg (fun X ↦ g * X) h1
  rw [← mul_assoc, mul_invPoly_eq_one hg0, one_mul, mul_one] at h2; exact h2.symm

/-- Left invariance of `ccDist` under multiplication by any `f` with `f.levelZero ≠ 0`. -/
theorem ccDist_mul_left {ι : Type*} [Fintype ι] {N : ℕ} {f : TruncatedTensor ℝ ι N}
    (hf : f.levelZero ≠ 0) (g h : TruncatedTensor ℝ ι N) :
    ccDist N (f * g) (f * h) = ccDist N g h := by
  rw [ccDist_def, ccDist_def]
  by_cases hg0 : g.levelZero = 0
  · simp [invPoly_def, hg0, show (f * g).levelZero = 0 by rw [levelZero_mul, hg0, mul_zero]]
  · rw [invPoly_mul_of_levelZero_ne_zero hf hg0,
      show (invPoly g * invPoly f) * (f * h) = invPoly g * h by
        rw [mul_assoc, ← mul_assoc (invPoly f) f h, invPoly_mul_eq_one hf, one_mul]]

/-- Degree-`1` Carnot dilation homogeneity of `TruncatedTensor.ccDist`. -/
@[simp]
theorem ccDist_carnotDilate {ι : Type*} [Fintype ι] (N : ℕ) (r : ℝ)
    (g h : TruncatedTensor ℝ ι N) :
    ccDist N (carnotDilate r g) (carnotDilate r h) = |r| * ccDist N g h := by
  rw [ccDist_def, ccDist_def, invPoly_carnotDilate, ← carnotDilate_mul, ccNorm_carnotDilate]

/-- Left-invariant Carnot–Carathéodory `MetricSpace` structure on `WithCCMetric ι N`. -/
noncomputable instance instMetricSpaceWithCCMetric (ι : Type*) [Fintype ι] (N : ℕ) :
    MetricSpace (WithCCMetric ι N) where
  dist x y := ccDist N ((x.val : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N)
    ((y.val : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N)
  dist_self x := ccDist_self N _
  dist_comm x y := ccDist_comm N _ _
  dist_triangle x y z := ccDist_triangle x.val.2 y.val.2 z.val.2
  eq_of_dist_eq_zero {x y} h :=
    WithCCMetric.ext (Subtype.ext (Units.ext ((ccDist_eq_zero_iff x.val.2 y.val.2).mp h)))

/-- Definitional unfolding of `dist` on `WithCCMetric ι N`. -/
lemma dist_withCCMetric_def {ι : Type*} [Fintype ι] {N : ℕ} (x y : WithCCMetric ι N) :
    dist x y = ccDist N ((x.val : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N)
      ((y.val : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N) := by rfl

/-- Distance between wrapped shuffle-subgroup elements `toWithCCMetric u` and `toWithCCMetric v`. -/
@[simp, grind =]
lemma dist_toWithCCMetric {ι : Type*} [Fintype ι] {N : ℕ} (u v : shuffleUnitsSubgroup ℝ ι N) :
    dist (toWithCCMetric u) (toWithCCMetric v) =
      ccDist N ((u : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N)
        ((v : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N) := by rfl

/-- Left multiplication by any `u : shuffleUnitsSubgroup ℝ ι N` is an isometry on `WithCCMetric`. -/
theorem isometry_mul_left_withCCMetric {ι : Type*} [Fintype ι] {N : ℕ}
    (u : shuffleUnitsSubgroup ℝ ι N) :
    Isometry (fun x : WithCCMetric ι N ↦ toWithCCMetric (u * x.val)) :=
  Isometry.of_dist_eq fun _ _ ↦ ccDist_mul_left (by rw [u.2.1]; exact one_ne_zero) _ _

end MetricAxioms

/-! ### 4. Constant-speed Lipschitz attainment, geodesics, and subspace topology -/

section AttainmentAndGeodesics

private lemma ae_mem_Ioo_of_Icc {a b : ℝ} : ∀ᵐ r ∂(volume.restrict (Icc a b)), r ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ r : ℝ, r ≠ a),
    (ae_iff.mpr (by simp) : ∀ᵐ r : ℝ, r ≠ b)] with r ha hb hr
  exact ⟨lt_of_le_of_ne hr.1 ha.symm, lt_of_le_of_ne hr.2 hb⟩

private lemma exists_lipschitz_reparam_isSobolevH1On {ι : Type*} [Fintype ι] {N : ℕ}
    {x a : ℝ → EuclideanSpace ℝ ι} (hx : RoughPath.IsSobolevH1On x a 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ xTilde aTilde : ℝ → EuclideanSpace ℝ ι,
      RoughPath.IsSobolevH1On xTilde aTilde 0 1 ∧
      RoughPath.truncatedSignature N xTilde 0 1 = RoughPath.truncatedSignature N x 0 1 ∧
      LipschitzOnWith ⟨(∫ r in (0 : ℝ)..1, ‖a r‖) + ε,
        add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)
          hε.le⟩ xTilde (Icc 0 1) ∧
      ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) 1)),
        ‖aTilde r‖ ≤ (∫ u in (0 : ℝ)..1, ‖a u‖) + ε := by
  classical
  let L : ℝ := ∫ r in (0 : ℝ)..1, ‖a r‖; let M : ℝ := L + ε
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _) hε
  let τ : ℝ → ℝ := fun s ↦ M⁻¹ * ∫ r in (0 : ℝ)..s, (‖a r‖ + ε)
  have ha_iv := intervalIntegrable_of_isSobolevH1On hx
  have ha_eps_iv : IntervalIntegrable (fun r ↦ ‖a r‖ + ε) volume 0 1 :=
    ha_iv.norm.add intervalIntegrable_const
  have hτ_cont : ContinuousOn τ (Icc 0 1) := continuousOn_const.mul
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      intervalIntegral.continuousOn_primitive_interval' ha_eps_iv
        (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1))
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ1 : τ 1 = 1 := by
    simp [τ, M, L, intervalIntegral.integral_add ha_iv.norm intervalIntegrable_const,
      inv_mul_cancel₀ hM.ne']
  have hτ_diff_eq : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 →
      τ s₂ - τ s₁ = M⁻¹ * ∫ r in s₁..s₂, (‖a r‖ + ε) := fun hs₁ hs₂ ↦ by
    dsimp only [τ]; rw [← mul_sub, intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_sub_Icc ha_eps_iv mem0 hs₂)
      (intervalIntegrable_sub_Icc ha_eps_iv mem0 hs₁)]
  have hτ_diff : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
      (ε / M) * (s₂ - s₁) ≤ τ s₂ - τ s₁ := fun s₁ s₂ hs₁ hs₂ hs12 ↦ by
    rw [hτ_diff_eq hs₁ hs₂, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((by rw [intervalIntegral.integral_const, smul_eq_mul,
      mul_comm] : ε * (s₂ - s₁) = ∫ _r in s₁..s₂, ε).trans_le
      (intervalIntegral.integral_mono_on hs12 intervalIntegrable_const
        (intervalIntegrable_sub_Icc ha_eps_iv hs₁ hs₂)
        fun _ _ ↦ le_add_of_nonneg_left (norm_nonneg _))) (by positivity)
  have hτ_strict : StrictMonoOn τ (Icc 0 1) := fun s₁ hs₁ s₂ hs₂ hs12 ↦ by
    linarith [hτ_diff hs₁ hs₂ hs12.le, mul_pos (div_pos hε hM) (sub_pos.mpr hs12)]
  have hivt : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, τ s = t := fun t ht ↦
    intermediate_value_Icc zero_le_one hτ_cont (by simpa [hτ0, hτ1] using ht)
  let σ : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then (hivt t ht).choose else 0
  have hσ_spec : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → σ t ∈ Icc (0 : ℝ) 1 ∧ τ (σ t) = t := fun ht ↦ by
    simp only [σ, ht, ↓reduceDIte]; exact (hivt _ ht).choose_spec
  have hσ0 : σ 0 = 0 := hτ_strict.injOn (hσ_spec mem0).1 mem0 ((hσ_spec mem0).2.trans hτ0.symm)
  have hσ1 : σ 1 = 1 := hτ_strict.injOn (hσ_spec mem1).1 mem1 ((hσ_spec mem1).2.trans hτ1.symm)
  have hσ_mono : MonotoneOn σ (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ ht12 ↦ by
    by_contra hlt; rw [not_le] at hlt
    have hτ_lt := hτ_strict (hσ_spec ht₂).1 (hσ_spec ht₁).1 hlt
    rw [(hσ_spec ht₂).2, (hσ_spec ht₁).2] at hτ_lt; exact ht12.not_gt hτ_lt
  have hσ_cont : ContinuousOn σ (Icc 0 1) := (LipschitzOnWith.of_dist_le_mul
    (K := ⟨M / ε, by positivity⟩) fun t₁ ht₁ t₂ ht₂ ↦ by
      wlog ht12 : t₁ ≤ t₂ generalizing t₁ t₂
      · simpa [dist_comm] using this t₂ ht₂ t₁ ht₁ (le_of_not_ge ht12)
      have hσ12 := hσ_mono ht₁ ht₂ ht12
      have hd := hτ_diff (hσ_spec ht₁).1 (hσ_spec ht₂).1 hσ12
      rw [(hσ_spec ht₁).2, (hσ_spec ht₂).2] at hd
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (σ t₁), abs_sub_comm t₁,
        abs_of_nonneg (sub_nonneg.mpr hσ12), abs_of_nonneg (sub_nonneg.mpr ht12)]
      exact (by field_simp [hM.ne', hε.ne'] : σ t₂ - σ t₁ = (M / ε) * ((ε / M) *
        (σ t₂ - σ t₁))).trans_le (mul_le_mul_of_nonneg_left hd (by positivity))).continuousOn
  let xTilde : ℝ → EuclideanSpace ℝ ι := fun t ↦ x (σ t)
  let aTilde : ℝ → EuclideanSpace ℝ ι := deriv xTilde
  have hxTilde_lip : LipschitzOnWith ⟨M, hM.le⟩ xTilde (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
      wlog ht12 : t₁ ≤ t₂ generalizing t₁ t₂
      · simpa [dist_comm] using this t₂ ht₂ t₁ ht₁ (le_of_not_ge ht12)
      have hs1 := (hσ_spec ht₁).1; have hs2 := (hσ_spec ht₂).1
      have hi12 := intervalIntegrable_sub_Icc ha_iv.norm hs1 hs2
      have hle_int : ‖xTilde t₁ - xTilde t₂‖ ≤ ∫ r in (σ t₁)..(σ t₂), (‖a r‖ + ε) := by
        rw [show xTilde t₁ - xTilde t₂ = -(x (σ t₂) - x (σ t₁)) from (neg_sub _ _).symm, norm_neg,
          isSobolevH1On_sub_eq_intervalIntegral hx hs1 hs2]
        exact (intervalIntegral.norm_integral_le_integral_norm (hσ_mono ht₁ ht₂ ht12)).trans
          (intervalIntegral.integral_mono_on (hσ_mono ht₁ ht₂ ht12) hi12
            (hi12.add intervalIntegrable_const) fun _ _ ↦ le_add_of_nonneg_right hε.le)
      have hdiff := hτ_diff_eq hs1 hs2; rw [(hσ_spec ht₁).2, (hσ_spec ht₂).2] at hdiff
      rw [dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht12)]
      change ‖xTilde t₁ - xTilde t₂‖ ≤ M * (t₂ - t₁)
      exact hle_int.trans_eq (by rw [hdiff, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul])
  have hderiv_ae : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖aTilde r‖ ≤ M := by
    filter_upwards [ae_mem_Ioo_of_Icc] with r hr
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) hxTilde_lip
  have hderiv_lp : MemLp aTilde 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    let _ : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    exact MemLp.of_bound ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
          hxTilde_lip).absolutelyContinuousOnInterval)).aestronglyMeasurable M hderiv_ae
  have hxTilde_int : ∀ t ∈ Icc (0 : ℝ) 1, xTilde t = xTilde 0 + ∫ r in (0 : ℝ)..t, aTilde r :=
    fun t ht ↦ by
      rw [AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional
        (uIcc_of_le ht.1 ▸ hxTilde_lip.mono
          (Icc_subset_Icc_right ht.2)).absolutelyContinuousOnInterval]
      abel
  have hxTilde_sig :
      RoughPath.truncatedSignature N xTilde 0 1 = RoughPath.truncatedSignature N x 0 1 :=
    (truncatedSignature_comp_monotoneOn N (x := x) (φ := σ) hx.continuousOn
      hx.boundedVariationOn hσ_cont hσ_mono (fun _ ht ↦ (hσ_spec ht).1) mem0 mem1).trans
      (by rw [hσ0, hσ1])
  exact ⟨xTilde, aTilde, ⟨zero_le_one, hxTilde_lip.continuousOn, hderiv_lp, hxTilde_int⟩,
    hxTilde_sig, hxTilde_lip, hderiv_ae⟩

/-- **Constant-speed Lipschitz attainment of `ccNorm`.** Every shuffle `g` admits a realizing
`(ccNorm N g)`-Lipschitz Sobolev $H^1$ path with speed `‖a t‖ = ccNorm N g` a.e. on `[0, 1]`. -/
theorem exists_isSobolevH1On_ccNorm_attained {ι : Type*} [Fintype ι] {N : ℕ}
    {g : TruncatedTensor ℝ ι N} (hg : g.HasShuffleRelations) :
    ∃ x a : ℝ → EuclideanSpace ℝ ι,
      RoughPath.IsSobolevH1On x a 0 1 ∧ RoughPath.truncatedSignature N x 0 1 = g ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖x t - x s‖ ≤ ccNorm N g * |t - s|) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖a t‖ = ccNorm N g) ∧
      ∫ r in (0 : ℝ)..1, ‖a r‖ = ccNorm N g := by
  let Lstar : ℝ := ccNorm N g
  rcases eq_or_lt_of_le (ccNorm_nonneg N g) with h0 | hpos
  · have hsig : RoughPath.truncatedSignature N (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ ι)) 0 1 = g := by
      simpa only [(ccNorm_eq_zero_iff hg).mp h0.symm, map_zero, smul_zero, IsNilpotent.exp_zero]
        using RoughPath.truncatedSignature_linear (N := N) (0 : EuclideanSpace ℝ ι) 0 1
    exact ⟨fun _ ↦ 0, 0, isSobolevH1On_zero, hsig, fun _ _ _ _ ↦ by simp [← h0],
      Eventually.of_forall fun _ ↦ by simp [← h0], by simp [← h0]⟩
  · let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hseq : ∀ n : ℕ, ∃ x a : ℝ → EuclideanSpace ℝ ι,
        RoughPath.IsSobolevH1On x a 0 1 ∧ RoughPath.truncatedSignature N x 0 1 = g ∧
        LipschitzOnWith ⟨Lstar + ε n, by positivity⟩ x (Icc 0 1) ∧
        ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖a r‖ ≤ Lstar + ε n := fun n ↦ by
      obtain ⟨L₀, ⟨x₀, a₀, hx₀, hsig₀, rfl⟩, hL₀⟩ := exists_lt_of_csInf_lt (nonempty_ccNorm_set hg)
        (by linarith [show 0 < ε n by positivity] : Lstar < Lstar + ε n / 2)
      obtain ⟨x, a, hx, hsig, hlip, ha_ae⟩ :=
        exists_lipschitz_reparam_isSobolevH1On hx₀ (by positivity : 0 < ε n / 2)
      have hM : (∫ r in (0 : ℝ)..1, ‖a₀ r‖) + ε n / 2 ≤ Lstar + ε n := by linarith
      exact ⟨x, a, hx, hsig.trans hsig₀, hlip.weaken (Subtype.mk_le_mk.mpr hM),
        ha_ae.mono fun _ hr ↦ hr.trans hM⟩
    choose x a hx hsig hlip ha_ae using hseq
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    let u : ℕ → Lp (EuclideanSpace ℝ ι) 2 μ := fun n ↦ (hx n).memLp.toLp (a n)
    have hu_bdd : Bornology.IsBounded (range u) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨Lstar + 1, ?_⟩; rintro _ ⟨n, rfl⟩
      have hμ1 : measureUnivNNReal μ = 1 := by
        rw [← ENNReal.coe_inj, coe_measureUnivNNReal, ENNReal.coe_one]; simp [μ]
      have hle : ‖u n‖ ≤ ↑(measureUnivNNReal μ) ^ (2 : ℝ≥0∞).toReal⁻¹ * (Lstar + 1) :=
        Lp.norm_le_of_ae_bound (by positivity) (by
          filter_upwards [MemLp.coeFn_toLp (hx n).memLp, ha_ae n] with r hr1 hr2
          have hε1 : ε n ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by positivity)
          change ‖(hx n).memLp.toLp (a n) r‖ ≤ _; rw [hr1]; linarith)
      rwa [hμ1, NNReal.coe_one, Real.one_rpow, one_mul] at hle
    obtain ⟨uStar, φ, hφ, hu_weak⟩ := RoughPath.exists_subseq_tendsto_toWeakSpace_of_bounded
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hu_bdd
    let aStar : ℝ → EuclideanSpace ℝ ι := uStar
    let xStar : ℝ → EuclideanSpace ℝ ι := fun t ↦ ∫ r in (0 : ℝ)..t, aStar r
    have hxStar := isSobolevH1On_primitive zero_le_one (Lp.memLp uStar)
    have haStar_iv := intervalIntegrable_of_isSobolevH1On hxStar
    have hsigStar : RoughPath.truncatedSignature N xStar 0 1 = g := by
      have htend := RoughPath.tendsto_sigControlSol_of_tendsto_toWeakSpace N hu_weak 1
      rw [show (fun k ↦ RoughPath.sigControlSol N (u (φ k)) 0 1 1 1) = fun _ ↦ g from
        funext fun k ↦ by rw [RoughPath.sigControlSol_congr_ae N
          (MemLp.coeFn_toLp (hx (φ k)).memLp) 1,
          RoughPath.sigControlSol_one_eq_truncatedSignature N (hx (φ k)) mem1, hsig (φ k)]] at htend
      exact (RoughPath.sigControlSol_one_eq_truncatedSignature N hxStar mem1).symm.trans
        (tendsto_nhds_unique htend tendsto_const_nhds)
    have hlipStar_le : ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
        ‖xStar t - xStar s‖ ≤ Lstar * (t - s) := fun s t hs ht hst ↦ by
      let v : EuclideanSpace ℝ ι := xStar t - xStar s
      have hw_lp : MemLp ((Ioc s t).indicator (fun _ ↦ v)) 2 μ :=
        (memLp_const v).indicator measurableSet_Ioc.nullMeasurableSet
      let w : Lp (EuclideanSpace ℝ ι) 2 μ := hw_lp.toLp ((Ioc s t).indicator (fun _ ↦ v))
      have hsub : Ioc s t ⊆ Icc (0 : ℝ) 1 := fun r hr ↦ ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
      have hinner_eq : ∀ {f : ℝ → EuclideanSpace ℝ ι}, IntegrableOn f (Icc 0 1) →
          ∫ r, ⟪w r, f r⟫_ℝ ∂μ = ⟪v, ∫ r in s..t, f r⟫_ℝ := fun {f} hf_int ↦ by
        rw [integral_congr_ae (by
              filter_upwards [MemLp.coeFn_toLp hw_lp] with r hr
              rw [hr]; by_cases hmem : r ∈ Ioc s t <;> simp [hmem] :
              (fun r ↦ ⟪w r, f r⟫_ℝ) =ᵐ[μ] fun r ↦ (Ioc s t).indicator (fun u ↦ ⟪v, f u⟫_ℝ) r),
          integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left hsub, ← intervalIntegral.integral_of_le hst]
        exact (innerSL ℝ v).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hf_int.mono_set hsub))
      have htend_inner := RoughPath.tendsto_integral_inner_of_tendsto_toWeakSpace_lp hu_weak w
      rw [hinner_eq hxStar.integrableOn, ← isSobolevH1On_sub_eq_intervalIntegral hxStar hs ht,
        real_inner_self_eq_norm_sq] at htend_inner
      have hle_k : ∀ k, ∫ r, ⟪w r, u (φ k) r⟫_ℝ ∂μ ≤ ‖v‖ * ((Lstar + ε (φ k)) * (t - s)) :=
        fun k ↦ by
          rw [integral_congr_ae (by
                filter_upwards [MemLp.coeFn_toLp (hx (φ k)).memLp] with r hr
                rw [hr]), hinner_eq (hx (φ k)).integrableOn,
            ← isSobolevH1On_sub_eq_intervalIntegral (hx (φ k)) hs ht]
          have h := (hlip (φ k)).dist_le_mul t ht s hs
          rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at h
          exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
      have hrhs_tend : Tendsto (fun k ↦ ‖v‖ * ((Lstar + ε (φ k)) * (t - s))) atTop
          (𝓝 (‖v‖ * (Lstar * (t - s)))) := by
        change Tendsto (fun k ↦ ‖v‖ * ((Lstar + 1 / ((φ k : ℝ) + 1)) * (t - s))) atTop
          (𝓝 (‖v‖ * (Lstar * (t - s))))
        simpa only [add_zero, Function.comp_apply] using ((tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)).mul_const
            (t - s)).const_mul ‖v‖
      have hsq_le := le_of_tendsto_of_tendsto htend_inner hrhs_tend (Eventually.of_forall hle_k)
      by_cases hv0 : ‖v‖ = 0
      · change ‖v‖ ≤ _; rw [hv0]; exact mul_nonneg hpos.le (sub_nonneg.mpr hst)
      · rw [sq] at hsq_le
        exact le_of_mul_le_mul_left hsq_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
    have hlipStar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖xStar t - xStar s‖ ≤ Lstar * |t - s| := fun s hs t ht ↦ by
      rcases le_or_gt s t with hst | hts
      · exact (abs_of_nonneg (sub_nonneg.mpr hst)).symm ▸ hlipStar_le hs ht hst
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts.le)]
        exact hlipStar_le ht hs hts.le
    have haStar_ae_le : ∀ᵐ t ∂μ, ‖aStar t‖ ≤ Lstar := by
      filter_upwards [ae_mem_Ioo_of_Icc, hxStar.ae_hasDerivAt] with r hr hderiv
      change ‖uStar r‖ ≤ Lstar; rw [← (hderiv : HasDerivAt xStar (uStar r) r).deriv]
      exact norm_deriv_le_of_lipschitzOn (f := xStar) (Icc_mem_nhds hr.1 hr.2)
        (LipschitzOnWith.of_dist_le_mul (K := ⟨Lstar, hpos.le⟩) fun t ht s hs ↦ by
          rw [dist_eq_norm, Real.dist_eq]; exact hlipStar s hs t ht)
    have hint_eq : ∫ r in (0 : ℝ)..1, ‖aStar r‖ = Lstar := by
      have hge : ccNorm N g ≤ ∫ r in (0 : ℝ)..1, ‖aStar r‖ :=
        ccNorm_le_integral_norm hxStar hsigStar
      have hle : ∫ r in (0 : ℝ)..1, ‖aStar r‖ ≤ Lstar := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact (integral_mono_ae haStar_iv.norm.1
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) haStar_ae_le)).trans_eq
          (by simp; rfl)
      exact le_antisymm hle hge
    have haStar_ae_eq : ∀ᵐ t ∂μ, ‖aStar t‖ = Lstar := by
      have h1 : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), Lstar - ‖aStar r‖ = 0 :=
        (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one (by
          filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) haStar_ae_le]
            with r hr; exact sub_nonneg.mpr hr) (intervalIntegrable_const.sub haStar_iv.norm)).mp
          (by rw [intervalIntegral.integral_sub intervalIntegrable_const haStar_iv.norm,
                intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, hint_eq, sub_self])
      rw [ae_restrict_iff' measurableSet_Ioc] at h1; rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h1, (ae_iff.mpr (by simp) : ∀ᵐ r : ℝ, r ≠ 0)] with r hr_eq hr0 hr
      linarith [hr_eq ⟨lt_of_le_of_ne hr.1 hr0.symm, hr.2⟩]
    exact ⟨xStar, aStar, hxStar, hsigStar, hlipStar, haStar_ae_eq, hint_eq⟩

/-- **Geodesic segments in `(G^N(ℝ^ι), d_CC)`** joining any shuffle elements `g, h`. -/
theorem ccDist_geodesic {ι : Type*} [Fintype ι] {N : ℕ} {g h : TruncatedTensor ℝ ι N}
    (hg : g.HasShuffleRelations) (hh : h.HasShuffleRelations) :
    ∃ γ : ℝ → TruncatedTensor ℝ ι N,
      γ 0 = g ∧ γ 1 = h ∧ (∀ t ∈ Icc (0 : ℝ) 1, (γ t).HasShuffleRelations) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ccDist N (γ s) (γ t) = |t - s| * ccDist N g h := by
  obtain ⟨x, a, hx, hsig, _, ha_ae, _⟩ :=
    exists_isSobolevH1On_ccNorm_attained (((hasShuffleRelations_invPoly_iff g).mpr hg).mul hh)
  let γ : ℝ → TruncatedTensor ℝ ι N := fun t ↦ g * RoughPath.truncatedSignature N x 0 t
  have hγ_shuf : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).HasShuffleRelations := fun t ht ↦
    hg.mul (RoughPath.hasShuffleRelations_truncatedSignature hx.continuousOn hx.boundedVariationOn
      mem0 ht)
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      ccDist N (γ u) (γ v) ≤ (v - u) * ccDist N g h := fun u v hu hv huv ↦ by
    have hmul : γ v = γ u * RoughPath.truncatedSignature N x u v := by
      dsimp only [γ]; rw [mul_assoc, RoughPath.truncatedSignature_mul_truncatedSignature
        hx.continuousOn hx.boundedVariationOn mem0 hu hv]
    rw [ccDist_def, show invPoly (γ u) * γ v = RoughPath.truncatedSignature N x u v by
      rw [hmul, ← mul_assoc, invPoly_mul_eq_one ((hγ_shuf u hu).1 ▸ one_ne_zero), one_mul]]
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    · have hx_uv : RoughPath.IsSobolevH1On x a u v := ⟨huv, hx.continuousOn.mono
        (Icc_subset_Icc hu.1 hv.2), hx.memLp.mono_measure (Measure.restrict_mono
        (Icc_subset_Icc hu.1 hv.2) le_rfl), fun t ht ↦ eq_add_of_sub_eq'
        (isSobolevH1On_sub_eq_intervalIntegral hx hu ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)⟩
      obtain ⟨hy, hlen⟩ := isSobolevH1On_comp_affine_pos (α := v - u) (β := u) (c := 0) (d := 1)
        (sub_pos.mpr huv_lt)
        (by simpa only [mul_zero, zero_add, mul_one, sub_add_cancel] using hx_uv) zero_le_one
      have hsig_y : RoughPath.truncatedSignature N (fun t ↦ x ((v - u) * t + u)) 0 1 =
          RoughPath.truncatedSignature N x u v := by
        simpa [Function.comp_def, mul_zero, zero_add, mul_one, sub_add_cancel] using
          truncatedSignature_comp_monotoneOn N (x := x) (φ := fun t ↦ (v - u) * t + u)
            (a := 0) (b := 1) (c := u) (d := v) hx_uv.continuousOn hx_uv.boundedVariationOn
            (by fun_prop) (fun _ _ _ _ hle' ↦ by nlinarith)
            (fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) mem0 mem1
      have hcong : ∫ r in u..v, ‖a r‖ = ∫ _r in u..v, ccDist N g h :=
        intervalIntegral.integral_congr_ae (by
          rw [ae_restrict_iff' measurableSet_Icc] at ha_ae
          filter_upwards [ha_ae] with r hr hru
          rw [uIoc_of_le huv] at hru; exact hr ⟨hu.1.trans hru.1.le, hru.2.trans hv.2⟩)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hlen
      exact (ccNorm_le_integral_norm hy hsig_y).trans_eq
        (hlen.trans (by rw [hcong, intervalIntegral.integral_const, smul_eq_mul, ccDist_def]))
  refine ⟨γ, by simp [γ], by simp [γ, hsig, ← mul_assoc,
    mul_invPoly_eq_one (by rw [hg.1]; exact one_ne_zero)], hγ_shuf, fun s hs t ht ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [ccDist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
  have h0s := hle mem0 hs hs.1; have hst_le := hle hs ht hst; have ht1 := hle ht mem1 ht.2
  have htri1 := ccDist_triangle (hγ_shuf 0 mem0) (hγ_shuf s hs) (hγ_shuf 1 mem1)
  have htri2 := ccDist_triangle (hγ_shuf s hs) (hγ_shuf t ht) (hγ_shuf 1 mem1)
  simp only [γ, RoughPath.truncatedSignature_self, mul_one, hsig, ← mul_assoc,
    mul_invPoly_eq_one (by rw [hg.1]; exact one_ne_zero), one_mul] at h0s ht1 htri1 htri2
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]; linarith

/-- Every pair of points in `WithCCMetric ι N` is joined by a constant-speed geodesic. -/
theorem exists_geodesic_withCCMetric {ι : Type*} [Fintype ι] {N : ℕ}
    (p q : WithCCMetric ι N) :
    ∃ γ : ℝ → WithCCMetric ι N, γ 0 = p ∧ γ 1 = q ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |t - s| * dist p q := by
  classical
  obtain ⟨γ₀, h0, h1, hshuf, hdist⟩ := ccDist_geodesic p.val.2 q.val.2
  let γ : ℝ → WithCCMetric ι N := fun t ↦
    if ht : t ∈ Icc (0 : ℝ) 1 then toWithCCMetric (hshuf t ht).toShuffleUnits else p
  exact ⟨γ, WithCCMetric.ext (Subtype.ext (Units.ext (by simp [γ, h0]))),
    WithCCMetric.ext (Subtype.ext (Units.ext (by simp [γ, h1]))), fun s hs t ht ↦ by
      simp only [γ, hs, ht, ↓reduceDIte, dist_withCCMetric_def]; exact hdist s hs t ht⟩

/-- **Equivalence of CC-metric convergence and Frobenius convergence** on the shuffle locus. -/
theorem ccDist_tendsto_iff {α ι : Type*} [Fintype ι] {N : ℕ} {l : Filter α}
    {u : α → TruncatedTensor ℝ ι N} {g : TruncatedTensor ℝ ι N}
    (hg : g.HasShuffleRelations) (hu : ∀ᶠ a in l, (u a).HasShuffleRelations) :
    Tendsto (fun a ↦ ccDist N g (u a)) l (𝓝 0) ↔ Tendsto u l (𝓝 g) := by
  have hg0 : g.levelZero ≠ 0 := hg.1 ▸ one_ne_zero
  constructor
  · intro hcc
    have hsum : Tendsto (fun a ↦ ∑ m ∈ Finset.Icc 1 N,
        (ccDist N g (u a)) ^ m / (m.factorial : ℝ)) l (𝓝 0) := by
      have ht := tendsto_finsetSum (Finset.Icc 1 N) fun m hm ↦ by
        simpa [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)] using
          ((hcc.pow m).div_const (m.factorial : ℝ))
      rwa [Finset.sum_const_zero] at ht
    have hnorm : Tendsto (fun a ↦ ‖invPoly g * u a - 1‖) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hu] with a ha
      have hrel := ((hasShuffleRelations_invPoly_iff g).mpr hg).mul ha
      rw [← sum_levelPart_eq (sub_one_mem_augIdeal_of_levelZero_eq_one hrel.1)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)
      rw [sub_eq_add_neg, levelPart_add, show -1 = (-1 : ℝ) • (1 : TruncatedTensor ℝ ι N) by simp,
        levelPart_smul, levelPart_succ_one, smul_zero, add_zero]
      exact norm_levelPart_le_ccNorm_pow_div_factorial hrel (k + 1)
    have htend_g := ((continuous_mul.comp (continuous_const.prodMk continuous_id :
      Continuous fun X : TruncatedTensor ℝ ι N ↦ (g, X))).tendsto 1).comp (by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).add
        (tendsto_const_nhds (x := (1 : TruncatedTensor ℝ ι N))))
    simp only [Function.comp_def, mul_one] at htend_g
    exact htend_g.congr fun a ↦ by rw [← mul_assoc, mul_invPoly_eq_one hg0, one_mul]
  · intro hfro
    have hlog0 : Tendsto (fun a ↦ logPoly (invPoly g * u a)) l (𝓝 0) := by
      have h1 := ((continuous_mul.comp (continuous_const.prodMk continuous_id :
        Continuous fun X : TruncatedTensor ℝ ι N ↦ (invPoly g, X))).tendsto g).comp hfro
      simp only [Function.comp_apply] at h1; rw [invPoly_mul_eq_one hg0] at h1
      simpa only [Function.comp_def, logPoly_one] using (continuous_logPoly.tendsto 1).comp h1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu] with a ha
      have heq1 : invPoly g * u a = 1 := by
        ext j w
        have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj0
        have hw0 : w = Fin.elim0 := funext fun r ↦ (Nat.not_lt_zero r.val r.isLt).elim; subst hw0
        change (invPoly g * u a).levelZero = (1 : TruncatedTensor ℝ ι 0).levelZero
        rw [(((hasShuffleRelations_invPoly_iff g).mpr hg).mul ha).1, levelZero_one]
      simp [ccDist_def, heq1]
    · obtain ⟨C, hC, hbox⟩ := exists_ccNorm_le_mul_carnotBoxGauge ι N
      have hnorm0 := tendsto_zero_iff_norm_tendsto_zero.mp hlog0
      have hc0 := ((Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by positivity) :
        Continuous fun r : ℝ ↦ r ^ ((1 : ℝ) / N)).tendsto 0).comp hnorm0
      rw [Real.zero_rpow (by positivity)] at hc0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [Function.comp_apply, mul_zero] using hc0.const_mul C)
        (Eventually.of_forall fun _ ↦ ccDist_nonneg N _ _) ?_
      filter_upwards [hu, hnorm0.eventually (Iic_mem_nhds zero_lt_one)] with a ha hnorm_le
      have hrel := ((hasShuffleRelations_invPoly_iff g).mpr hg).mul ha
      rw [ccDist_def]; refine (hbox _ hrel).trans ?_
      rw [← logPoly_eq_log_of_levelZero_eq_one hrel.1]
      exact mul_le_mul_of_nonneg_left (carnotBoxGauge_le_rpow_of_norm_le_one hN hnorm_le) hC

/-- **Homeomorphism between the CC metric and Frobenius subspace topologies.** -/
noncomputable def withCCMetricHomeomorph (ι : Type*) [Fintype ι] (N : ℕ) :
    WithCCMetric ι N ≃ₜ shuffleUnitsSubgroup ℝ ι N where
  toFun := ofWithCCMetric
  invFun := toWithCCMetric
  left_inv := toWithCCMetric_ofWithCCMetric
  right_inv := ofWithCCMetric_toWithCCMetric
  continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦ by
    rw [ContinuousAt, tendsto_subtype_rng, isOpenEmbedding_unitsVal.isEmbedding.tendsto_nhds_iff]
    exact ((ccDist_tendsto_iff x.val.2 (Eventually.of_forall fun y ↦ y.val.2)).mp
      ((tendsto_iff_dist_tendsto_zero.mp (tendsto_id : Tendsto id (𝓝 x) (𝓝 x))).congr
        fun y ↦ by rw [id_eq, dist_comm, dist_withCCMetric_def])).congr
      fun y ↦ by simp [ofWithCCMetric]
  continuous_invFun := continuous_iff_continuousAt.mpr fun u ↦ by
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hfro := (isOpenEmbedding_unitsVal.continuous.comp
      continuous_subtype_val).continuousAt.tendsto (x := u)
    simpa only [Function.comp_def, dist_comm, dist_toWithCCMetric] using
      (ccDist_tendsto_iff u.2 (Eventually.of_forall fun v ↦ v.2)).mpr hfro

/-- Underlying equivalence of `TruncatedTensor.withCCMetricHomeomorph`. -/
lemma withCCMetricHomeomorph_toEquiv (ι : Type*) [Fintype ι] (N : ℕ) :
    (withCCMetricHomeomorph ι N).toEquiv =
      ⟨ofWithCCMetric, toWithCCMetric, toWithCCMetric_ofWithCCMetric,
        ofWithCCMetric_toWithCCMetric⟩ := by rfl

/-- Forward evaluation of `TruncatedTensor.withCCMetricHomeomorph`. -/
@[simp, grind =]
lemma withCCMetricHomeomorph_apply {ι : Type*} [Fintype ι] {N : ℕ} (x : WithCCMetric ι N) :
    withCCMetricHomeomorph ι N x = ofWithCCMetric x := by rfl

/-- Inverse evaluation of `TruncatedTensor.withCCMetricHomeomorph`. -/
@[simp, grind =]
lemma withCCMetricHomeomorph_symm_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (u : shuffleUnitsSubgroup ℝ ι N) :
    (withCCMetricHomeomorph ι N).symm u = toWithCCMetric u := by rfl

end AttainmentAndGeodesics

/-! ### 5. Non-degenerate Carnot–Carathéodory witness -/

section NonDegenerateWitness

/-- Strict positivity of the Carnot–Carathéodory norm on `TruncatedTensor.reeWitnessReal`. -/
theorem ccNorm_reeWitnessReal_pos : 0 < ccNorm 2 reeWitnessReal := by
  refine (ccNorm_nonneg 2 reeWitnessReal).lt_of_ne' fun h0 ↦ ?_
  exact reeWitnessReal_mem_shuffleUnits_and_carnotDilate_ne.2.1
    ((ccNorm_eq_zero_iff hasShuffleRelations_reeWitnessReal).mp h0)

/-- Explicit Carnot–Carathéodory distance from `1` to `TruncatedTensor.reeWitnessReal`. -/
theorem ccDist_one_reeWitnessReal : ccDist 2 1 reeWitnessReal = ccNorm 2 reeWitnessReal := by
  rw [ccDist_def, invPoly_one, one_mul]

end NonDegenerateWitness

end TruncatedTensor
