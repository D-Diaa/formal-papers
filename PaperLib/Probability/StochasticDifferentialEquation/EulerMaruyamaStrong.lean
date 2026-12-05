module

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.Process.UniformLimit

/-!
# Strong Convergence for Euler–Maruyama Schemes

Uniform-in-time strong $L^2$ and $L^4$ convergence (Kloeden–Platen order-$1/2$ rate), one-step
increment moduli, Picard existence, and an exact zero-error non-vacuity witness for
`ProbabilityTheory.eulerMaruyamaGrid` against autonomous one-dimensional Itô SDE solutions
(`ProbabilityTheory.IsBrownianItoProcess`) under standard Lean axioms.
-/

public section
noncomputable section
namespace ProbabilityTheory
open MeasureTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-! ### Uniform time grids -/

/-- Uniform deterministic time grid $\tau_n = n \cdot h$ with step $h \in \mathbb{R}_{\ge 0}$. -/
def uniformTimeGrid (h : ℝ≥0) (n : ℕ) : ℝ≥0 := n • h

/-- Function-level unfolding of `uniformTimeGrid`. -/
theorem uniformTimeGrid_def (h : ℝ≥0) : uniformTimeGrid h = fun n ↦ n • h := by rfl

/-- Pointwise `nsmul` unfolding of `uniformTimeGrid`. -/
theorem uniformTimeGrid_eq_nsmul (h : ℝ≥0) (n : ℕ) : uniformTimeGrid h n = n • h := by rfl

/-- Initial value $\tau_0 = 0$ of `uniformTimeGrid`. -/
@[simp, grind =]
theorem uniformTimeGrid_zero (h : ℝ≥0) : uniformTimeGrid h 0 = 0 := zero_nsmul h

/-- One-step recursion $\tau_{n+1} = \tau_n + h$ for `uniformTimeGrid`. -/
@[simp, grind =]
theorem uniformTimeGrid_succ (h : ℝ≥0) (n : ℕ) :
    uniformTimeGrid h (n + 1) = uniformTimeGrid h n + h := succ_nsmul h n

/-- Real coercion $(n \cdot h : \mathbb{R}) = n \cdot h$ of `uniformTimeGrid`. -/
@[simp, grind =]
theorem coe_uniformTimeGrid (h : ℝ≥0) (n : ℕ) :
    ((uniformTimeGrid h n : ℝ≥0) : ℝ) = (n : ℝ) * (h : ℝ) := by simp [uniformTimeGrid_eq_nsmul]

/-- Constant real step increment $\tau_{n+1} - \tau_n = h$ of `uniformTimeGrid`. -/
theorem coe_uniformTimeGrid_succ_sub (h : ℝ≥0) (n : ℕ) :
    ((uniformTimeGrid h (n + 1) : ℝ≥0) : ℝ) - (uniformTimeGrid h n : ℝ) = (h : ℝ) := by
  rw [uniformTimeGrid_succ, NNReal.coe_add, add_sub_cancel_left]

/-- Monotonicity of `uniformTimeGrid h` on $\mathbb{N}$. -/
theorem monotone_uniformTimeGrid (h : ℝ≥0) : Monotone (uniformTimeGrid h) :=
  fun _ _ hij ↦ nsmul_le_nsmul_left zero_le hij

/-! ### Private helpers and error decomposition -/

private lemma pow_four_abs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2)]

private lemma memLp_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (p : ℝ≥0∞) :
    MemLp f p μ :=
  MemLp.of_bound hf B (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

private lemma int_pow_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (k : ℕ) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x ↦ (f x) ^ k) μ :=
  Integrable.of_bound (hf.pow k) (B ^ k) (.of_forall fun x ↦
    (Real.norm_eq_abs _ ▸ abs_pow (f x) k).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb x) k))

private lemma memLp_two_sq_of_four {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ (f ω) ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr
    ((hf.integrable_norm_rpow (by norm_num) (by simp)).congr (.of_forall fun ω ↦ by
      dsimp only [Pi.pow_apply]; rw [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num,
        Real.rpow_natCast, Real.norm_eq_abs, pow_four_abs]; ring))

private lemma int4_of_memLp {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ (f ω) ^ 4) P :=
  (memLp_two_sq_of_four hf).integrable_sq.congr (.of_forall fun _ ↦ by dsimp only; ring)

private lemma memLp_four_of_int4 {f : Ω → ℝ} (hm : AEStronglyMeasurable f P)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) P) : MemLp f 4 P :=
  (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp (hf4.congr (.of_forall fun _ ↦ by
    dsimp only; rw [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, pow_four_abs]))

private lemma tm_eq (t : ℝ≥0) : timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
  rw [timeMeasure_def, nnvolume_def]

private lemma nnvol_Ioc {s t : ℝ≥0} (hst : s ≤ t) : nnvolume.real (Ioc s t) = (t : ℝ) - s := by
  rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hst]

private lemma tm_restrict {s t u : ℝ≥0} (htu : t ≤ u) :
    (timeMeasure u).restrict (Ioc s t) = nnvolume.restrict (Ioc s t) := by
  rw [tm_eq u, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc zero_le htu)]

private lemma disj_Ioc (a b : ℝ≥0) : Disjoint (Ioc 0 a) (Ioc a b) :=
  disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1

private lemma intOn_const_Ioc (r : ℝ) (s t : ℝ≥0) :
    IntegrableOn (fun _ : ℝ≥0 ↦ r) (Ioc s t) nnvolume := by
  rw [IntegrableOn, ← tm_restrict (u := t) le_rfl]; exact integrable_const r

private lemma bi_of_bdd [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    {M : ℝ} (hb : ∀ s ω, |H s ω| ≤ M) : BrownianIntegrable ℱ P H :=
  ⟨hH, fun _ ↦ memLp_bdd _ (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (fun p ↦ hb p.1 p.2) 2⟩

private lemma meas_slice {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) (ω : Ω) :
    Measurable (fun u ↦ H u ω) :=
  (hH.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)

private lemma intOn_Ioc_bdd {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) {M : ℝ}
    (hb : ∀ s ω, |H s ω| ≤ M) (s t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun u ↦ H u ω) (Ioc s t) nnvolume := by
  rw [IntegrableOn, ← tm_restrict (u := t) le_rfl]
  exact ((int_pow_bdd (timeMeasure t) (meas_slice hH ω).aestronglyMeasurable 1
    (fun u ↦ hb u ω)).congr (.of_forall fun _ ↦ pow_one _)).restrict

private lemma abs_setInt_Ioc_le {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) {M : ℝ}
    (hb : ∀ s ω, |H s ω| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    |∫ r in Ioc s t, H r ω ∂nnvolume| ≤ M * ((t : ℝ) - s) :=
  ((by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun r ↦ H r ω) :
    |∫ r in Ioc s t, H r ω ∂nnvolume| ≤ ∫ r in Ioc s t, |H r ω| ∂nnvolume).trans
    (integral_mono (intOn_Ioc_bdd hH hb s t ω).norm (intOn_const_Ioc M s t) (fun r ↦ hb r ω))
    ).trans_eq (by rw [setIntegral_const, smul_eq_mul, nnvol_Ioc hst, mul_comm])

private lemma itoQuadVar_sub_le {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) {M : ℝ}
    (hb : ∀ s ω, |H s ω| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    0 ≤ itoQuadVar H t ω - itoQuadVar H s ω ∧
      itoQuadVar H t ω - itoQuadVar H s ω ≤ M ^ 2 * ((t : ℝ) - s) := by
  have hsq : IsStronglyPredictable ℱ (fun u ω' ↦ (H u ω') ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable hH
  have hB2 : ∀ u ω', |(H u ω') ^ 2| ≤ M ^ 2 :=
    fun u ω' ↦ (abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb u ω') 2)
  have hint0 := intOn_Ioc_bdd hsq hB2 0 t ω
  rw [itoQuadVar_apply, itoQuadVar_apply, ← Ioc_union_Ioc_eq_Ioc zero_le hst,
    setIntegral_union (disj_Ioc s t) measurableSet_Ioc (hint0.mono_set (Ioc_subset_Ioc_right hst))
      (hint0.mono_set (Ioc_subset_Ioc zero_le le_rfl)), add_sub_cancel_left]
  exact ⟨integral_nonneg fun _ ↦ sq_nonneg _,
    (le_abs_self _).trans (abs_setInt_Ioc_le hsq hB2 hst ω)⟩

private lemma int_sq_qv_sub [IsFiniteMeasure P] {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyPredictable ℱ G)
    {K : ℝ} (hb : ∀ s ω, |G s ω| ≤ K) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ (itoQuadVar G t ω - itoQuadVar G s ω) ^ 2) P :=
  int_pow_bdd P ((((isStronglyPredictable_itoQuadVar hG).stronglyAdapted t).mono (ℱ.le t)).sub
    (((isStronglyPredictable_itoQuadVar hG).stronglyAdapted s).mono
      (ℱ.le s))).aestronglyMeasurable 2 fun ω ↦ by
    have ⟨h0, h1⟩ := itoQuadVar_sub_le hG hb hst ω
    change |itoQuadVar G t ω - itoQuadVar G s ω| ≤ _; rwa [abs_of_nonneg h0]

private lemma ps_pi (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (partialSups f n) ω = partialSups (fun k ↦ f k ω) n := by
  induction n with | zero => simp | succ _ ih => simp [ih]

private lemma ps_min_eq (f : ℕ → ℝ) (m : ℕ) :
    partialSups (fun k ↦ f (min k m)) m = partialSups f m :=
  le_antisymm (partialSups_le _ m _ fun k hk ↦ by
    simpa [Nat.min_eq_left hk] using le_partialSups_of_le f hk)
    (partialSups_le _ m _ fun k hk ↦ by
      simpa [Nat.min_eq_left hk] using le_partialSups_of_le (fun j ↦ f (min j m)) hk)

private lemma ps_comp_mono {g : ℕ → ℝ} {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Ici 0)) {n : ℕ}
    (hg0 : ∀ k ≤ n, 0 ≤ g k) : partialSups (fun k ↦ φ (g k)) n = φ (partialSups g n) := by
  have hex : ∀ m, ∃ j ≤ m, partialSups g m = g j := fun m ↦ by
    induction m with
    | zero => exact ⟨0, le_rfl, partialSups_zero g⟩
    | succ k ih =>
      obtain ⟨j, hj, hje⟩ := ih; rw [show partialSups g (k + 1) = partialSups g k ⊔ g (k + 1) from
        partialSups_succ g k, hje]
      exact (le_total (g j) (g (k + 1))).elim (fun h ↦ ⟨k + 1, le_rfl, sup_eq_right.mpr h⟩)
        (fun h ↦ ⟨j, hj.trans k.le_succ, sup_eq_left.mpr h⟩)
  obtain ⟨j₀, hj₀, heq₀⟩ := hex n
  exact le_antisymm (partialSups_le _ n _ fun k hk ↦ hmono (hg0 k hk) (heq₀ ▸ hg0 j₀ hj₀)
    (le_partialSups_of_le g hk)) (heq₀ ▸ le_partialSups_of_le (fun k ↦ φ (g k)) hj₀)

private lemma aesm_ps {f : ℕ → Ω → ℝ} {n : ℕ} (hf : ∀ k ≤ n, AEStronglyMeasurable (f k) P) :
    AEStronglyMeasurable (fun ω ↦ partialSups (fun k ↦ f k ω) n) P := by
  induction n with
  | zero => simpa using hf 0 le_rfl
  | succ m ih =>
    rw [show (fun ω ↦ partialSups (fun k ↦ f k ω) (m + 1)) =
      (fun ω ↦ partialSups (fun k ↦ f k ω) m) ⊔ f (m + 1) from
      funext fun _ ↦ partialSups_succ _ m]
    exact (ih fun k hk ↦ hf k (hk.trans m.le_succ)).sup (hf (m + 1) le_rfl)

private lemma int_ps_nonneg {f : ℕ → Ω → ℝ} {n : ℕ} (hpos : ∀ k ≤ n, ∀ ω, 0 ≤ f k ω)
    (hf : ∀ k ≤ n, Integrable (f k) P) :
    Integrable (fun ω ↦ partialSups (fun k ↦ f k ω) n) P := by
  induction n with
  | zero => simpa using hf 0 le_rfl
  | succ m ih =>
    have ih' := ih (fun k hk ↦ hpos k (hk.trans m.le_succ)) (fun k hk ↦ hf k (hk.trans m.le_succ))
    rw [show (fun ω ↦ partialSups (fun k ↦ f k ω) (m + 1)) =
      (fun ω ↦ partialSups (fun k ↦ f k ω) m) ⊔ f (m + 1) from
      funext fun _ ↦ partialSups_succ _ m]
    refine (ih'.add (hf (m + 1) le_rfl)).mono'
      (ih'.aestronglyMeasurable.sup (hf (m + 1) le_rfl).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    have h0 := (hpos 0 (Nat.zero_le _) ω).trans
      (le_partialSups_of_le (fun k ↦ f k ω) (Nat.zero_le m))
    rw [Pi.sup_apply, Real.norm_of_nonneg (le_sup_of_le_left h0), Pi.add_apply]
    exact sup_le (by linarith [hpos (m + 1) le_rfl ω]) (by linarith)

private lemma ps_norm_sq_eq (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (partialSups (fun k ω' ↦ ‖Z k ω'‖) N ω) ^ 2 = partialSups (fun k ↦ (Z k ω) ^ 2) N := by
  rw [ps_pi, ← ps_comp_mono (fun _ hx _ _ h ↦ pow_le_pow_left₀ hx h 2) (fun _ _ ↦ norm_nonneg _)]
  exact congrArg (fun g ↦ partialSups g N) (funext fun k ↦ sq_abs (Z k ω))

private lemma mart_grid_min {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (h : ℝ≥0) (m : ℕ) :
    Martingale (fun k ω ↦ M (uniformTimeGrid h (min k m)) ω)
      ⟨fun k ↦ ℱ (uniformTimeGrid h (min k m)),
        fun _ _ hij ↦ ℱ.mono (monotone_uniformTimeGrid h (min_le_min_right m hij)),
        fun _ ↦ ℱ.le _⟩ P :=
  ⟨fun _ ↦ hM.1 _, fun _ _ hij ↦ hM.2 _ _ (monotone_uniformTimeGrid h (min_le_min_right m hij))⟩

private lemma sm_em_grid {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) {b σ : ℝ → ℝ} (hb : Measurable b) (hσ : Measurable σ)
    (h : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[ℱ (uniformTimeGrid h k)]
      (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ k) :=
  stronglyMeasurable_eulerMaruyamaGrid hb hσ ((monotone_uniformTimeGrid h).monotoneOn _)
    hW.adapted (by rw [uniformTimeGrid_zero]; exact hX₀) le_rfl

private lemma int_tm_pow (t : ℝ≥0) (k : ℕ) :
    ∫ s, (s : ℝ) ^ k ∂(timeMeasure t) = (t : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [integral_timeMeasure_eq_setIntegral, setIntegral_congr_fun measurableSet_Ioc
    (g := fun s : ℝ ↦ s ^ k) (fun s hs ↦ by dsimp only; rw [Real.coe_toNNReal s hs.1.le]),
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t), integral_pow, zero_pow (by omega),
    sub_zero]

private lemma sq_int_tm_le {f : ℝ≥0 → ℝ} (hf : Measurable f) {K : ℝ} (hb : ∀ s, |f s| ≤ K)
    (t : ℝ≥0) : (∫ s, f s ∂(timeMeasure t)) ^ 2 ≤ (t : ℝ) * ∫ s, (f s) ^ 2 ∂(timeMeasure t) := by
  simpa [mul_comm, Measure.real_def, timeMeasure_univ] using
    sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_bdd (timeMeasure t) hf.aestronglyMeasurable hb 2) (memLp_const (1 : ℝ))

private lemma int_tm_grid_sum (h : ℝ≥0) (m : ℕ) {f : ℝ≥0 → ℝ}
    (hf : Integrable f (timeMeasure (uniformTimeGrid h m))) :
    ∫ s, f s ∂(timeMeasure (uniformTimeGrid h m)) = ∑ k ∈ range m,
      ∫ s in Ioc (uniformTimeGrid h k) (uniformTimeGrid h (k + 1)), f s ∂nnvolume := by
  rw [tm_eq] at hf ⊢
  induction m with
  | zero => simp
  | succ m ih =>
    have hf_on : IntegrableOn f (Ioc 0 (uniformTimeGrid h (m + 1))) nnvolume := hf
    rw [← Ioc_union_Ioc_eq_Ioc zero_le (monotone_uniformTimeGrid h m.le_succ),
      setIntegral_union (disj_Ioc _ _) measurableSet_Ioc
        (hf_on.mono_set (Ioc_subset_Ioc_right (monotone_uniformTimeGrid h m.le_succ)))
        (hf_on.mono_set (Ioc_subset_Ioc zero_le le_rfl)), sum_range_succ,
      ih (hf_on.mono_set (Ioc_subset_Ioc_right (monotone_uniformTimeGrid h m.le_succ)))]

private lemma simpleHolding_bdd {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N : ℕ) {a : ℕ → Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ k ω, |a k ω| ≤ M) (s : ℝ≥0) (ω : Ω) :
    |simpleHolding τ N a s ω| ≤ M := by
  classical
  by_cases hex : ∃ j < N, s ∈ Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, hsj⟩ := hex
    rw [simpleHolding_of_mem_Ioc (hτ.monotoneOn _) hj hsj]; exact ha j ω
  · push Not at hex
    rw [simpleHolding_def, sum_eq_zero fun j hj ↦
      indicator_of_notMem (hex j (mem_range.mp hj)) _, abs_zero]; exact hM

private lemma lip_cont {f : ℝ → ℝ} {L : ℝ} (hfl : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    Continuous f :=
  (LipschitzWith.of_dist_le' fun x y ↦ by simpa [Real.dist_eq] using hfl x y).continuous

private lemma em_grid_err_ae {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    (hb_cont : Continuous b) (hσ_cont : Continuous σ) {M : ℝ} (hb_bdd : ∀ x, |b x| ≤ M)
    (hσ_bdd : ∀ x, |σ x| ≤ M) (h : ℝ≥0) (N : ℕ) :
    let τ := uniformTimeGrid h; let Xem := eulerMaruyamaGrid b σ τ W X₀
    let Btil := simpleHolding τ N (fun k ω ↦ b (Xem k ω)) - fun s ω ↦ b (X s ω)
    let Gtil := simpleHolding τ N (fun k ω ↦ σ (Xem k ω)) - fun s ω ↦ σ (X s ω)
    BrownianIntegrable ℱ P Btil ∧ BrownianIntegrable ℱ P Gtil ∧
      (∀ s ω, |Btil s ω| ≤ 2 * M) ∧ (∀ s ω, |Gtil s ω| ≤ 2 * M) ∧
      ∀ n ≤ N, (fun ω ↦ Xem n ω - X (τ n) ω) =ᵐ[P]
        fun ω ↦ (∫ s, Btil s ω ∂(timeMeasure (τ n))) + hW.itoIntegral Gtil (τ n) ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg (b 0)).trans (hb_bdd 0)
  let τ := uniformTimeGrid h; let Xem := eulerMaruyamaGrid b σ τ W X₀
  have hτ_mono := monotone_uniformTimeGrid h
  have hXem_sm := sm_em_grid (hW := hW) hX.stronglyMeasurable_init hb_cont.measurable
    hσ_cont.measurable h
  let bem : ℕ → Ω → ℝ := fun k ω ↦ b (Xem k ω); let σem : ℕ → Ω → ℝ := fun k ω ↦ σ (Xem k ω)
  have hbem_sm : ∀ j < N, StronglyMeasurable[ℱ (τ j)] (bem j) :=
    fun j _ ↦ hb_cont.comp_stronglyMeasurable (hXem_sm j)
  have hσem_sm : ∀ j < N, StronglyMeasurable[ℱ (τ j)] (σem j) :=
    fun j _ ↦ hσ_cont.comp_stronglyMeasurable (hXem_sm j)
  have hbem_lp : ∀ j < N, MemLp (bem j) 2 P := fun j hj ↦
    memLp_bdd P ((hbem_sm j hj).mono (ℱ.le _)).aestronglyMeasurable (fun _ ↦ hb_bdd _) 2
  have hσem_lp : ∀ j < N, MemLp (σem j) 2 P := fun j hj ↦
    memLp_bdd P ((hσem_sm j hj).mono (ℱ.le _)).aestronglyMeasurable (fun _ ↦ hσ_bdd _) 2
  refine ⟨(brownianIntegrable_simpleHolding hbem_sm hbem_lp).sub hX.brownianIntegrable_drift,
    (brownianIntegrable_simpleHolding hσem_sm hσem_lp).sub hX.brownianIntegrable_diffusion,
    fun s ω ↦ (abs_sub _ _).trans (by
      have := simpleHolding_bdd hτ_mono N hM (a := bem) (fun _ _ ↦ hb_bdd _) s ω
      linarith [hb_bdd (X s ω)]),
    fun s ω ↦ (abs_sub _ _).trans (by
      have := simpleHolding_bdd hτ_mono N hM (a := σem) (fun _ _ ↦ hσ_bdd _) s ω
      linarith [hσ_bdd (X s ω)]), fun n hn ↦ ?_⟩
  filter_upwards [hX.ae_eq_decomp (τ n),
    (hW.itoIntegral_simpleHolding_indist hc (hτ_mono.monotoneOn _) hσem_sm hσem_lp).ae_eq_eval
      (τ n),
    (hW.itoIntegral_sub_indist hc (brownianIntegrable_simpleHolding hσem_sm hσem_lp)
      hX.brownianIntegrable_diffusion).ae_eq_eval (τ n)] with ω hXd hsh hJsub
  have hsh_int : Integrable (fun s ↦ simpleHolding τ N bem s ω) (timeMeasure (τ n)) :=
    (int_pow_bdd (timeMeasure (τ n)) (meas_slice (brownianIntegrable_simpleHolding hbem_sm
      hbem_lp).isStronglyPredictable ω).aestronglyMeasurable 1
      (fun s ↦ simpleHolding_bdd hτ_mono N hM (a := bem) (fun _ _ ↦ hb_bdd _) s ω)).congr
      (.of_forall fun _ ↦ pow_one _)
  have hbX_int : Integrable (fun s ↦ b (X s ω)) (timeMeasure (τ n)) :=
    (int_pow_bdd (timeMeasure (τ n))
      (meas_slice hX.brownianIntegrable_drift.isStronglyPredictable ω).aestronglyMeasurable 1
      (fun _ ↦ hb_bdd _)).congr (.of_forall fun _ ↦ pow_one _)
  have hdrift : (∑ k ∈ range n, b (Xem k ω) * ((τ (k + 1) : ℝ) - τ k)) -
      (∫ s, b (X s ω) ∂(timeMeasure (τ n))) =
      ∫ s, (simpleHolding τ N bem - fun s ω ↦ b (X s ω)) s ω ∂(timeMeasure (τ n)) := by
    change _ = ∫ s, simpleHolding τ N bem s ω - b (X s ω) ∂(timeMeasure (τ n))
    rw [integral_sub hsh_int hbX_int, int_tm_grid_sum h n hsh_int]
    congr 1; exact (sum_congr rfl fun k hk ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        simpleHolding_of_mem_Ioc (hτ_mono.monotoneOn _) ((mem_range.mp hk).trans_le hn) hs ω,
        setIntegral_const, smul_eq_mul, nnvol_Ioc (hτ_mono k.le_succ), mul_comm]).symm
  have hsg := simpleGains_apply_eq_sum (hτ_mono.monotoneOn _) hn W ω (a := σem)
  have h1 : hW.itoIntegral (simpleHolding τ N σem) (τ n) ω = simpleGains τ N σem W (τ n) ω := hsh
  have h2 : hW.itoIntegral (simpleHolding τ N σem - fun s ω ↦ σ (X s ω)) (τ n) ω =
      hW.itoIntegral (simpleHolding τ N σem) (τ n) ω -
        hW.itoIntegral (fun s ω' ↦ σ (X s ω')) (τ n) ω := hJsub
  dsimp [Xem, bem, σem] at hsg h1 h2 hdrift ⊢; rw [eulerMaruyamaGrid_eq_add_sum, hXd]; linarith

/-! ### One-step $L^2$ and $L^4$ moduli of bounded autonomous Itô processes -/

private lemma sub_modulus_of_bdd {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {B G X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ B G X) {M : ℝ} (hB : ∀ s ω, |B s ω| ≤ M)
    (hG : ∀ s ω, |G s ω| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω ↦ X t ω - X s ω) 2 P ∧
      (∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ 2 * M ^ 2 * ((t : ℝ) - s) ^ 2 + 2 * M ^ 2 * ((t : ℝ) - s)) ∧
      MemLp (fun ω ↦ X t ω - X s ω) 4 P ∧
      ∫ ω, (X t ω - X s ω) ^ 4 ∂P ≤
        8 * M ^ 4 * ((t : ℝ) - s) ^ 4 + 288 * M ^ 4 * ((t : ℝ) - s) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A : Ω → ℝ := fun ω ↦ ∫ u in Ioc s t, B u ω ∂nnvolume
  let I : Ω → ℝ := fun ω ↦ hW.itoIntegral G t ω - hW.itoIntegral G s ω
  have hA_bdd := abs_setInt_Ioc_le hX.brownianIntegrable_drift.isStronglyPredictable hB hst
  have hG_bi := hX.brownianIntegrable_diffusion
  have hQ2 := int_sq_qv_sub (P := P) hG_bi.isStronglyPredictable hG hst
  have hI2_lp := (hW.memLp_itoIntegral hc hG_bi t).sub (hW.memLp_itoIntegral hc hG_bi s)
  have hI4_lp := hW.memLp_four_itoIntegral_sub hc hG_bi hst hQ2
  have hI4_int := hW.integrable_pow_four_itoIntegral_sub hc hG_bi hst hQ2
  have hsub_ae : (fun ω ↦ X t ω - X s ω) =ᵐ[P] fun ω ↦ A ω + I ω :=
    (hX.sub_ae_eq hst).mono fun ω hω ↦ by dsimp [A, I] at hω ⊢; rwa [tm_restrict le_rfl] at hω
  have hX_lp2 := (hX.memLp hc t).sub (hX.memLp hc s)
  have hA_meas : AEStronglyMeasurable A P :=
    ((hX_lp2.aestronglyMeasurable.congr hsub_ae).sub hI2_lp.aestronglyMeasurable).congr
      (.of_forall fun ω ↦ by dsimp [A, I]; ring)
  have hGt : Integrable (fun p : ℝ≥0 × Ω ↦ (G p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hG_bi.memLp_timeMeasure t).integrable_sq
  have hGs : Integrable (fun p : ℝ≥0 × Ω ↦ (G p.1 p.2) ^ 2) ((timeMeasure s).prod P) :=
    (hG_bi.memLp_timeMeasure s).integrable_sq
  have hI2_le : ∫ ω, I ω ^ 2 ∂P ≤ M ^ 2 * ((t : ℝ) - s) := by
    rw [hW.integral_sq_itoIntegral_sub hc hG_bi hst, integral_prod_symm _ hGt,
      integral_prod_symm _ hGs, ← integral_sub hGt.integral_prod_right hGs.integral_prod_right]
    refine (integral_mono (hGt.integral_prod_right.sub hGs.integral_prod_right)
      (integrable_const (M ^ 2 * ((t : ℝ) - s))) fun ω ↦ ?_).trans_eq (by simp)
    simp only [Pi.sub_apply, tm_eq]
    simpa only [itoQuadVar_apply] using (itoQuadVar_sub_le hG_bi.isStronglyPredictable hG hst ω).2
  have hI4_le : ∫ ω, I ω ^ 4 ∂P ≤ 36 * (M ^ 4 * ((t : ℝ) - s) ^ 2) := by
    have hq : ∫ ω, (itoQuadVar G t ω - itoQuadVar G s ω) ^ 2 ∂P ≤ (M ^ 2 * ((t : ℝ) - s)) ^ 2 :=
      (integral_mono hQ2 (integrable_const ((M ^ 2 * ((t : ℝ) - s)) ^ 2)) fun ω ↦
        pow_le_pow_left₀ (itoQuadVar_sub_le hG_bi.isStronglyPredictable hG hst ω).1
          (itoQuadVar_sub_le hG_bi.isStronglyPredictable hG hst ω).2 2).trans_eq (by simp)
    linarith [hW.integral_pow_four_itoIntegral_sub_le hc hG_bi hst hQ2,
      show 36 * (M ^ 2 * ((t : ℝ) - s)) ^ 2 = 36 * (M ^ 4 * ((t : ℝ) - s) ^ 2) by ring]
  have hbound (r : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (habs : ∀ x : ℝ, |x| ^ r = x ^ r)
      (htri : ∀ a b : ℝ, (a + b) ^ r ≤ c * a ^ r + c * b ^ r)
      (hIr : Integrable (fun ω ↦ I ω ^ r) P) (hXIr : Integrable (fun ω ↦ (A ω + I ω) ^ r) P) :
      ∫ ω, (X t ω - X s ω) ^ r ∂P ≤ c * (M * ((t : ℝ) - s)) ^ r + c * ∫ ω, I ω ^ r ∂P := by
    rw [integral_congr_ae (hsub_ae.mono fun _ hω ↦ congrArg (· ^ r) hω)]
    refine (integral_mono hXIr ((integrable_const (c * (M * ((t : ℝ) - s)) ^ r)).add
      (hIr.const_mul c)) fun ω ↦ (htri (A ω) (I ω)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (habs (A ω) ▸ pow_le_pow_left₀ (abs_nonneg _) (hA_bdd ω) r)
          hc0) le_rfl)).trans_eq ?_
    simp only [Pi.add_apply]; rw [integral_add (integrable_const _) (hIr.const_mul c),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have h2 := hbound 2 2 (by norm_num) sq_abs (fun a b ↦ by nlinarith [sq_nonneg (a - b)])
    hI2_lp.integrable_sq
      (hX_lp2.integrable_sq.congr (hsub_ae.mono fun _ hω ↦ congrArg (· ^ 2) hω))
  have hX_lp4 : MemLp (fun ω ↦ X t ω - X s ω) 4 P :=
    ((memLp_bdd P hA_meas hA_bdd 4).add hI4_lp).ae_eq hsub_ae.symm
  have h4 := hbound 4 8 (by norm_num) pow_four_abs add_pow_four_le hI4_int
    ((int4_of_memLp hX_lp4).congr (hsub_ae.mono fun _ hω ↦ congrArg (· ^ 4) hω))
  exact ⟨hX_lp2, by nlinarith, hX_lp4, by nlinarith⟩

/-- Square-integrability of increments of an autonomous `IsBrownianItoProcess` with bounded
coefficients. -/
theorem memLp_two_sub_isBrownianItoProcess_of_bdd {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    (s t : ℝ≥0) : MemLp (fun ω ↦ X t ω - X s ω) 2 P := (hX.memLp hc t).sub (hX.memLp hc s)

/-- **One-step $L^2$ modulus** of an autonomous `IsBrownianItoProcess` with coefficients bounded
by $M$: for $s \le t$, $\mathbb{E}[(X_t - X_s)^2] \le 2 M^2 (t - s)^2 + 2 M^2 (t - s)$. -/
theorem integral_sq_sub_isBrownianItoProcess_le_of_bdd {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M : ℝ} (hb : ∀ x, |b x| ≤ M) (hσ : ∀ x, |σ x| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ 2 * M ^ 2 * ((t : ℝ) - s) ^ 2 + 2 * M ^ 2 * ((t : ℝ) - s) :=
  (sub_modulus_of_bdd hc hX (fun u ω ↦ hb (X u ω)) (fun u ω ↦ hσ (X u ω)) hst).2.1

/-- Fourth-moment $L^4(P)$ membership of increments of an autonomous `IsBrownianItoProcess` with
bounded coefficients. -/
theorem memLp_four_sub_isBrownianItoProcess_of_bdd {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M : ℝ} (hb : ∀ x, |b x| ≤ M) (hσ : ∀ x, |σ x| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω ↦ X t ω - X s ω) 4 P :=
  (sub_modulus_of_bdd hc hX (fun u ω ↦ hb (X u ω)) (fun u ω ↦ hσ (X u ω)) hst).2.2.1

/-- **One-step $L^4$ modulus** of an autonomous `IsBrownianItoProcess` with coefficients bounded
by $M$: for $s \le t$, $\mathbb{E}[(X_t - X_s)^4] \le 288 M^4 ((t - s)^4 + (t - s)^2)$. -/
theorem integral_pow_four_sub_isBrownianItoProcess_le_of_bdd
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M : ℝ} (hb : ∀ x, |b x| ≤ M) (hσ : ∀ x, |σ x| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (X t ω - X s ω) ^ 4 ∂P ≤ 288 * M ^ 4 * (((t : ℝ) - s) ^ 4 + ((t : ℝ) - s) ^ 2) := by
  have h := (sub_modulus_of_bdd hc hX (fun u ω ↦ hb (X u ω)) (fun u ω ↦ hσ (X u ω)) hst).2.2.2
  have hM4 : 0 ≤ M ^ 4 := by positivity
  nlinarith [pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) 4]

/-! ### Picard existence for bounded globally Lipschitz autonomous Itô SDEs -/

private def picardIter (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ) (b σ : ℝ → ℝ) :
    ℕ → ℝ≥0 → Ω → ℝ
  | 0 => fun _ ω ↦ X₀ ω
  | k + 1 => hW.itoProcess X₀ (fun s ω ↦ b (picardIter hW X₀ b σ k s ω))
      (fun s ω ↦ σ (picardIter hW X₀ b σ k s ω))

private lemma pred_picardIter (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    {b σ : ℝ → ℝ} (hbc : Continuous b) (hσc : Continuous σ) {M : ℝ} (hσb : ∀ x, |σ x| ≤ M) :
    ∀ k : ℕ, IsStronglyPredictable ℱ (picardIter hW X₀ b σ k)
  | 0 => ((locallyBrownianIntegrable_const_iff (P := P)).mpr hX₀).isStronglyPredictable
  | k + 1 => by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    have ih := pred_picardIter hW hc hX₀ hbc hσc hσb k
    have hbp : IsStronglyPredictable ℱ (fun s ω ↦ b (picardIter hW X₀ b σ k s ω)) :=
      hbc.comp_stronglyMeasurable ih
    rw [show picardIter hW X₀ b σ (k + 1) = fun t ω ↦ X₀ ω +
      (∫ s in Ioc 0 t, b (picardIter hW X₀ b σ k s ω) ∂nnvolume) +
      hW.itoIntegral (fun s ω' ↦ σ (picardIter hW X₀ b σ k s ω')) t ω by
        ext; simp [picardIter, tm_eq]]
    exact (((locallyBrownianIntegrable_const_iff (P := P)).mpr hX₀).isStronglyPredictable.add
      (isStronglyPredictable_integral_Ioc hbp)).add (hW.isStronglyPredictable_itoIntegral hc
        (bi_of_bdd (hσc.comp_stronglyMeasurable ih) fun _ _ ↦ hσb _))

/-- **Picard existence** for autonomous 1D Itô SDEs with bounded globally Lipschitz drift $b$ and
diffusion $\sigma$ on any raw filtered pre-Brownian space with a.s. continuous paths. -/
theorem exists_isBrownianItoProcess_of_lipschitz_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀₂ : MemLp X₀ 2 P) {b σ : ℝ → ℝ} {M L : ℝ}
    (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg (b 0)).trans (hb_bdd 0)
  have hbc := lip_cont hb_lip; have hσc := lip_cont hσ_lip
  let Xp := picardIter hW X₀ b σ; have hXp_p := pred_picardIter hW hc hX₀ hbc hσc hσ_bdd
  have hBk_bi : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ b (Xp k s ω)) :=
    fun k ↦ bi_of_bdd (hbc.comp_stronglyMeasurable (hXp_p k)) fun _ _ ↦ hb_bdd _
  have hGk_bi : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ σ (Xp k s ω)) :=
    fun k ↦ bi_of_bdd (hσc.comp_stronglyMeasurable (hXp_p k)) fun _ _ ↦ hσ_bdd _
  have hXp0 : IsBrownianItoProcess hW X₀ 0 0 (Xp 0) := by
    have h0_bi : BrownianIntegrable ℱ P 0 :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    refine isBrownianItoProcess_iff.mpr ⟨hX₀, hX₀₂, h0_bi, h0_bi, (hXp_p 0).stronglyAdapted,
      .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
    filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω hI0
    have h0 : hW.itoIntegral 0 t ω = 0 := hI0; simp [Xp, picardIter, h0]
  have hXpS : ∀ k, IsBrownianItoProcess hW X₀
      (fun s ω ↦ b (Xp k s ω)) (fun s ω ↦ σ (Xp k s ω)) (Xp (k + 1)) :=
    fun k ↦ hW.isBrownianItoProcess_itoProcess hc hX₀ hX₀₂ (hBk_bi k) (hGk_bi k)
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ Xp (k + 1) - Xp k
  have hD0 : IsBrownianItoProcess hW 0 (fun s ω ↦ b (Xp 0 s ω)) (fun s ω ↦ σ (Xp 0 s ω)) (D 0) :=
    by simpa [D, sub_self] using (hXpS 0).sub hc hXp0
  have hDS : ∀ k, IsBrownianItoProcess hW 0
      ((fun s ω ↦ b (Xp (k + 1) s ω)) - fun s ω ↦ b (Xp k s ω))
      ((fun s ω ↦ σ (Xp (k + 1) s ω)) - fun s ω ↦ σ (Xp k s ω)) (D (k + 1)) := fun k ↦ by
    simpa [D, sub_self] using (hXpS (k + 1)).sub hc (hXpS k)
  have hD_ito : ∀ k, ∃ Bk Gk, IsBrownianItoProcess hW 0 Bk Gk (D k)
    | 0 => ⟨_, _, hD0⟩ | k + 1 => ⟨_, _, hDS k⟩
  have hae_le (t : ℝ≥0) : ∀ᵐ u ∂(timeMeasure t), u ≤ t := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  have hS_sup_le (T : ℝ≥0) : ∀ (k : ℕ) (t : ℝ≥0), t ≤ T →
      ∫ ω, (sSup ((fun r ↦ |D k r ω|) '' Icc 0 t)) ^ 2 ∂P ≤
        ((3 * (T : ℝ) + 12) * M ^ 2 * (T : ℝ)) *
          (((3 * (T : ℝ) + 12) * L ^ 2 * (t : ℝ)) ^ k / (k.factorial : ℝ)) := by
    intro k; induction k with
    | zero =>
      intro t htT
      have hdoob := hD0.integral_sq_sSup_abs_Icc_le hc t
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero, mul_zero, zero_add] at hdoob
      have hb_prod (H : ℝ≥0 → Ω → ℝ) (hH : BrownianIntegrable ℱ P H)
          (hbH : ∀ p : ℝ≥0 × Ω, |H p.1 p.2| ≤ M) :
          ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤ M ^ 2 * (t : ℝ) :=
        (integral_mono (hH.memLp_timeMeasure t).integrable_sq (integrable_const (M ^ 2)) fun p ↦
          sq_abs (H p.1 p.2) ▸ pow_le_pow_left₀ (abs_nonneg _) (hbH p) 2).trans_eq (by
            rw [integral_const, Measure.real_def, ← univ_prod_univ, Measure.prod_prod,
              measure_univ (μ := P), mul_one, timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul,
              mul_comm])
      have h1 := mul_le_mul_of_nonneg_left (hb_prod _ (hBk_bi 0) fun _ ↦ hb_bdd _)
        (by positivity : (0 : ℝ) ≤ 3 * (t : ℝ))
      have h2 := mul_le_mul_of_nonneg_left (hb_prod _ (hGk_bi 0) fun _ ↦ hσ_bdd _)
        (by positivity : (0 : ℝ) ≤ 12)
      have h3 : (3 * (t : ℝ) + 12) * M ^ 2 * (t : ℝ) ≤ (3 * (T : ℝ) + 12) * M ^ 2 * (T : ℝ) := by
        have := NNReal.coe_le_coe.mpr htT; gcongr
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]; linarith
    | succ k ih =>
      intro t htT
      have hdoob := (hDS k).integral_sq_sSup_abs_Icc_le hc t
      simp only [Pi.zero_apply, Pi.sub_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero, mul_zero, zero_add] at hdoob
      obtain ⟨_, _, hDk⟩ := hD_ito k
      have hDk_int : Integrable (fun p : ℝ≥0 × Ω ↦ (D k p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
        (((hDk.memLp_sSup_abs_Icc hc t).comp_snd (timeMeasure t)).mono
          (((hXp_p (k + 1)).sub (hXp_p k)).mono ℱ.predictable_le_prod).aestronglyMeasurable (by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae_le t),
              Measure.quasiMeasurePreserving_snd.ae hDk.ae_continuous] with ⟨u, ω⟩ hut hcω
            have hle := le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩
            change ‖D k u ω‖ ≤ ‖sSup ((fun r ↦ |D k r ω|) '' Icc 0 t)‖
            rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)])
        ).integrable_sq
      have hlip_prod (f : ℝ → ℝ) (hf_bi : ∀ j, BrownianIntegrable ℱ P (fun s ω ↦ f (Xp j s ω)))
          (hfl : ∀ x y, |f x - f y| ≤ L * |x - y|) :
          ∫ p, (f (Xp (k + 1) p.1 p.2) - f (Xp k p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P) ≤
            L ^ 2 * ∫ p, (D k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        rw [← integral_const_mul]
        exact integral_mono (((hf_bi (k + 1)).sub (hf_bi k)).memLp_timeMeasure t).integrable_sq
          (hDk_int.const_mul (L ^ 2)) fun p ↦ by
            have hsq := pow_le_pow_left₀ (abs_nonneg _)
              (hfl (Xp (k + 1) p.1 p.2) (Xp k p.1 p.2)) 2
            rw [sq_abs] at hsq; exact hsq.trans_eq (by rw [mul_pow, sq_abs]; rfl)
      let C₀ : ℝ := (3 * (T : ℝ) + 12) * M ^ 2 * (T : ℝ)
      let K₀ : ℝ := (3 * (T : ℝ) + 12) * L ^ 2
      have hdom_int : Integrable (fun s : ℝ≥0 ↦ C₀ * ((K₀ * (s : ℝ)) ^ k / (k.factorial : ℝ)))
          (timeMeasure t) :=
        ((Integrable.of_bound (measurable_coe_nnreal_real.pow_const k).aestronglyMeasurable
          ((t : ℝ) ^ k) ((hae_le t).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hs) k)).const_mul
          (C₀ * K₀ ^ k / (k.factorial : ℝ))).congr
          (.of_forall fun _ ↦ by simp only [mul_pow]; ring)
      have hfub : ∫ p, (D k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
          C₀ * K₀ ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) := by
        rw [integral_prod _ hDk_int]
        refine (integral_mono_ae hDk_int.integral_prod_left hdom_int ((hae_le t).mono fun s hs ↦
          (integral_mono_ae (hDk.memLp hc s).integrable_sq
            (hDk.memLp_sSup_abs_Icc hc s).integrable_sq (hDk.ae_continuous.mono fun ω hcω ↦ by
              dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
                (le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩) 2)
          ).trans (ih s (hs.trans htT)))).trans_eq ?_
        rw [show (fun s : ℝ≥0 ↦ C₀ * ((K₀ * (s : ℝ)) ^ k / (k.factorial : ℝ))) =
          fun s : ℝ≥0 ↦ (C₀ * K₀ ^ k / (k.factorial : ℝ)) * (s : ℝ) ^ k by
            ext; rw [mul_pow]; ring, integral_const_mul, int_tm_pow]
      have hcomb : ∫ ω, (sSup ((fun r ↦ |D (k + 1) r ω|) '' Icc 0 t)) ^ 2 ∂P ≤
          K₀ * ∫ p, (D k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        have hnn : 0 ≤ ∫ p, (D k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have h1 := mul_le_mul_of_nonneg_left (hlip_prod b hBk_bi hb_lip)
          (by positivity : (0 : ℝ) ≤ 3 * (t : ℝ))
        have h2 := mul_le_mul_of_nonneg_left (hlip_prod σ hGk_bi hσ_lip)
          (by positivity : (0 : ℝ) ≤ 12)
        have h3 : 3 * (t : ℝ) * (L ^ 2 * ∫ p, (D k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) ≤
            3 * (T : ℝ) * (L ^ 2 * ∫ p, (D k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) := by
          have := NNReal.coe_le_coe.mpr htT; gcongr
        dsimp [K₀]; linarith
      refine (hcomb.trans (mul_le_mul_of_nonneg_left hfub
        (by dsimp [K₀]; positivity))).trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [C₀, K₀, mul_pow, pow_succ] at *; field_simp [hfac, hk1]
  have herr_sum : ∀ T : ℕ, (∑' k : ℕ, P {ω | ∃ t ≤ (T : ℝ≥0),
      (2 : ℝ)⁻¹ ^ k < ‖Xp (k + 1) t ω - Xp k t ω‖}) ≠ ∞ := fun T ↦ by
    let C_T : ℝ := (3 * (T : ℝ) + 12) * M ^ 2 * (T : ℝ)
    let A_T : ℝ := 4 * ((3 * (T : ℝ) + 12) * L ^ 2 * (T : ℝ))
    have hle_tsum : (∑' k : ℕ, P {ω | ∃ t ≤ (T : ℝ≥0),
        (2 : ℝ)⁻¹ ^ k < ‖Xp (k + 1) t ω - Xp k t ω‖}) ≤
        ∑' k : ℕ, ENNReal.ofReal (C_T * (A_T ^ k / (k.factorial : ℝ))) := by
      gcongr with k
      obtain ⟨_, _, hDk⟩ := hD_ito k
      let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |D k t ω|) '' Icc 0 (T : ℝ≥0))
      have hsub : {ω | ∃ t ≤ (T : ℝ≥0), (2 : ℝ)⁻¹ ^ k < ‖Xp (k + 1) t ω - Xp k t ω‖} ⊆
          {ω | ¬ Continuous (fun t ↦ D k t ω)} ∪ {ω | (4 : ℝ)⁻¹ ^ k ≤ S ω ^ 2} := fun ω hω ↦ by
        by_cases hcω : Continuous (fun t ↦ D k t ω)
        · right; obtain ⟨t, htT, hgt⟩ := hω
          have h1 := (by rwa [Real.norm_eq_abs] at hgt : (2 : ℝ)⁻¹ ^ k < |D k t ω|).trans_le
            (le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ⟨zero_le, htT⟩, rfl⟩)
          exact (by rw [← pow_mul, mul_comm, pow_mul]; norm_num :
            (4 : ℝ)⁻¹ ^ k = ((2 : ℝ)⁻¹ ^ k) ^ 2) ▸ pow_le_pow_left₀ (by positivity) h1.le 2
        · exact Or.inl hcω
      have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (hDk.memLp_sSup_abs_Icc hc (T : ℝ≥0)).integrable_sq ((4 : ℝ)⁻¹ ^ k)
      have hreal : P.real {ω | (4 : ℝ)⁻¹ ^ k ≤ S ω ^ 2} ≤ (4 : ℝ) ^ k * ∫ ω, S ω ^ 2 ∂P :=
        (by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul] :
          P.real {ω | (4 : ℝ)⁻¹ ^ k ≤ S ω ^ 2} =
            (4 : ℝ) ^ k * ((4 : ℝ)⁻¹ ^ k * P.real {ω | (4 : ℝ)⁻¹ ^ k ≤ S ω ^ 2})).le.trans
          (mul_le_mul_of_nonneg_left hmk (by positivity))
      refine ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
        (by rw [ae_iff.mp hDk.ae_continuous, zero_add]))).trans
        ((ofReal_measureReal (μ := P)).symm.le.trans (ENNReal.ofReal_le_ofReal (hreal.trans ?_)))
      have hSk := hS_sup_le (T : ℝ≥0) k (T : ℝ≥0) le_rfl; simp only [NNReal.coe_natCast] at hSk
      exact (mul_le_mul_of_nonneg_left hSk (by positivity)).trans_eq
        (by simp only [C_T, A_T, mul_pow]; ring)
    refine (lt_of_le_of_lt hle_tsum ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [C_T, A_T]; positivity)
      ((Real.summable_pow_div_factorial A_T).mul_left C_T)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨U, hU_sa, hU_lim⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (fun k ↦ (hXp_p k).stronglyAdapted)
    (fun | 0 => hXp0.ae_continuous | j + 1 => (hXpS j).ae_continuous)
    (summable_geometric_of_abs_lt_one (by norm_num)) herr_sum
  obtain ⟨X, hX_pred, hXU⟩ := hU_sa.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    (hU_lim.mono fun _ hω ↦ hω.1.isLeftContinuous)
  have hX_lim : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
      ∀ T : ℝ≥0, TendstoUniformlyOn (fun k t ↦ Xp k t ω) (fun t ↦ X t ω) atTop (Iic T) := by
    filter_upwards [hXU, hU_lim] with ω hω hlim
    simpa only [show (fun t ↦ X t ω) = fun t ↦ U t ω from funext hω] using hlim
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ b (X s ω); let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ (X s ω)
  have hBp : IsStronglyPredictable ℱ B := hbc.comp_stronglyMeasurable hX_pred
  have hGp : IsStronglyPredictable ℱ G := hσc.comp_stronglyMeasurable hX_pred
  have hB_bi := bi_of_bdd (P := P) hBp fun _ _ ↦ hb_bdd _
  have hG_bi := bi_of_bdd (P := P) hGp fun _ _ ↦ hσ_bdd _
  refine ⟨X, isBrownianItoProcess_iff.mpr ⟨hX₀, hX₀₂, hB_bi, hG_bi, hX_pred.stronglyAdapted,
    hX_lim.mono fun _ hω ↦ hω.1, fun t ↦ ?_⟩⟩
  have hG_eLp : Tendsto (fun k ↦ eLpNorm
      (hW.itoIntegral (fun s ω' ↦ σ (Xp k s ω')) t - hW.itoIntegral G t) 2 P) atTop (𝓝 0) :=
    (tendsto_eLpNorm_sub_of_ae_tendsto (m := (timeMeasure t).prod P) (q := (2 : ℝ≥0∞)) (by simp)
      (.of_forall fun k ↦ ((hGk_bi k).memLp_timeMeasure t).aestronglyMeasurable)
      (memLp_const (1 : ℝ)) (C := (2 * M).toNNReal) (g := fun p : ℝ≥0 × Ω ↦ G p.1 p.2)
      (.of_forall fun k ↦ .of_forall fun p ↦ by
        rw [eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.coe_nnreal_eq,
          Real.coe_toNNReal _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
          (by dsimp [Function.uncurry]; linarith [hσ_bdd (Xp k p.1 p.2), hσ_bdd (X p.1 p.2)])))
      (((Measure.quasiMeasurePreserving_fst.ae (hae_le t)).and
        (Measure.quasiMeasurePreserving_snd.ae hX_lim)).mono fun ⟨s, ω⟩ ⟨hst, hω⟩ ↦
          (hσc.tendsto (X s ω)).comp ((hω.2 t).tendsto_at hst))).congr fun k ↦ by
      rw [show (Function.uncurry fun s ω' ↦ σ (Xp k s ω')) - (fun p : ℝ≥0 × Ω ↦ G p.1 p.2) =
        Function.uncurry ((fun s ω' ↦ σ (Xp k s ω')) - G) by ext ⟨s, ω⟩; rfl,
        ← hW.eLpNorm_itoIntegral_eq hc ((hGk_bi k).sub hG_bi) t]
      exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hGk_bi k) hG_bi).ae_eq_eval t)
  obtain ⟨φ, hφ, hI_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hG_eLp).exists_seq_tendsto_ae
  filter_upwards [hX_lim, hI_ae] with ω hω hIω
  have hB_lim : Tendsto (fun j ↦ ∫ s, b (Xp (φ j) s ω) ∂(timeMeasure t)) atTop
      (𝓝 (∫ s, B s ω ∂(timeMeasure t))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun j ↦ (meas_slice (ℱ := ℱ) (H := fun s ω' ↦ b (Xp (φ j) s ω'))
        (hbc.comp_stronglyMeasurable (hXp_p (φ j))) ω).aestronglyMeasurable)
      (integrable_const M) (fun _ ↦ .of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hb_bdd _)
      ((hae_le t).mono fun s hst ↦ (hbc.tendsto (X s ω)).comp
        (((hω.2 t).tendsto_at hst).comp hφ.tendsto_atTop))
  exact tendsto_nhds_unique (((hω.2 t).tendsto_at le_rfl).comp
    ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)) (by
      dsimp only [Function.comp_def]
      simp_rw [show ∀ j, Xp (φ j + 1) t ω = X₀ ω + (∫ s, b (Xp (φ j) s ω) ∂(timeMeasure t)) +
        hW.itoIntegral (fun s ω' ↦ σ (Xp (φ j) s ω')) t ω from fun j ↦ by
          dsimp [Xp, picardIter]; rw [hW.itoProcess_apply]]
      exact (tendsto_const_nhds.add hB_lim).add hIω)

/-! ### Uniform-in-time strong order-$1/2$ convergence in $L^2$ and $L^4$ -/

/-- Explicit step-independent constant for uniform-in-grid strong $L^2$ Euler–Maruyama
convergence on $[0, T]$. -/
def eulerMaruyamaStrongL2Const (M L : ℝ) (T : ℝ≥0) : ℝ :=
  (8 * (T : ℝ) + 32) * L ^ 2 * M ^ 2 * (T : ℝ) * ((T : ℝ) + 1) *
    Real.exp ((4 * (T : ℝ) + 16) * L ^ 2 * (T : ℝ))

/-- Function-level unfolding of `eulerMaruyamaStrongL2Const`. -/
theorem eulerMaruyamaStrongL2Const_def :
    eulerMaruyamaStrongL2Const = fun (M L : ℝ) (T : ℝ≥0) ↦
      (8 * (T : ℝ) + 32) * L ^ 2 * M ^ 2 * (T : ℝ) * ((T : ℝ) + 1) *
        Real.exp ((4 * (T : ℝ) + 16) * L ^ 2 * (T : ℝ)) := by rfl

/-- Applied unfolding of `eulerMaruyamaStrongL2Const`. -/
@[simp, grind =]
theorem eulerMaruyamaStrongL2Const_apply (M L : ℝ) (T : ℝ≥0) :
    eulerMaruyamaStrongL2Const M L T =
      (8 * (T : ℝ) + 32) * L ^ 2 * M ^ 2 * (T : ℝ) * ((T : ℝ) + 1) *
        Real.exp ((4 * (T : ℝ) + 16) * L ^ 2 * (T : ℝ)) := by rfl

/-- Nonnegativity of `eulerMaruyamaStrongL2Const`. -/
theorem eulerMaruyamaStrongL2Const_nonneg (M L : ℝ) (T : ℝ≥0) :
    0 ≤ eulerMaruyamaStrongL2Const M L T := by rw [eulerMaruyamaStrongL2Const_apply]; positivity

/-- Explicit step-independent constant for uniform-in-grid strong $L^4$ Euler–Maruyama
convergence on $[0, T]$. -/
def eulerMaruyamaStrongL4Const (M L : ℝ) (T : ℝ≥0) : ℝ :=
  2304 * (8 * (T : ℝ) ^ 3 + 1152 * (T : ℝ)) * L ^ 4 * M ^ 4 * (T : ℝ) * ((T : ℝ) ^ 2 + 1) *
    Real.exp ((64 * (T : ℝ) ^ 3 + 9216 * (T : ℝ)) * L ^ 4 * (T : ℝ))

/-- Function-level unfolding of `eulerMaruyamaStrongL4Const`. -/
theorem eulerMaruyamaStrongL4Const_def :
    eulerMaruyamaStrongL4Const = fun (M L : ℝ) (T : ℝ≥0) ↦
      2304 * (8 * (T : ℝ) ^ 3 + 1152 * (T : ℝ)) * L ^ 4 * M ^ 4 * (T : ℝ) * ((T : ℝ) ^ 2 + 1) *
        Real.exp ((64 * (T : ℝ) ^ 3 + 9216 * (T : ℝ)) * L ^ 4 * (T : ℝ)) := by rfl

/-- Applied unfolding of `eulerMaruyamaStrongL4Const`. -/
@[simp, grind =]
theorem eulerMaruyamaStrongL4Const_apply (M L : ℝ) (T : ℝ≥0) :
    eulerMaruyamaStrongL4Const M L T =
      2304 * (8 * (T : ℝ) ^ 3 + 1152 * (T : ℝ)) * L ^ 4 * M ^ 4 * (T : ℝ) * ((T : ℝ) ^ 2 + 1) *
        Real.exp ((64 * (T : ℝ) ^ 3 + 9216 * (T : ℝ)) * L ^ 4 * (T : ℝ)) := by rfl

/-- Nonnegativity of `eulerMaruyamaStrongL4Const`. -/
theorem eulerMaruyamaStrongL4Const_nonneg (M L : ℝ) (T : ℝ≥0) :
    0 ≤ eulerMaruyamaStrongL4Const M L T := by rw [eulerMaruyamaStrongL4Const_apply]; positivity

private lemma int_prod_grid_le [IsProbabilityMeasure P] {Ψ : ℝ≥0 → Ω → ℝ}
    (hΨ : IsStronglyPredictable ℱ Ψ) {B : ℝ} (hb : ∀ s ω, 0 ≤ Ψ s ω ∧ Ψ s ω ≤ B) (h : ℝ≥0)
    (m : ℕ) {c : ℕ → ℝ} (hc : ∀ k < m, ∀ s ∈ Ioc (uniformTimeGrid h k)
      (uniformTimeGrid h (k + 1)), ∫ ω, Ψ s ω ∂P ≤ c k) :
    ∫ p, Ψ p.1 p.2 ∂((timeMeasure (uniformTimeGrid h m)).prod P) ≤
      (h : ℝ) * ∑ k ∈ range m, c k := by
  have hΨ_int : Integrable (fun p : ℝ≥0 × Ω ↦ Ψ p.1 p.2)
      ((timeMeasure (uniformTimeGrid h m)).prod P) :=
    (int_pow_bdd ((timeMeasure (uniformTimeGrid h m)).prod P)
      (hΨ.mono ℱ.predictable_le_prod).aestronglyMeasurable 1 fun p ↦ by
        dsimp [Function.uncurry]; rw [abs_of_nonneg (hb p.1 p.2).1]; exact (hb p.1 p.2).2).congr
      (.of_forall fun _ ↦ pow_one _)
  rw [integral_prod _ hΨ_int, int_tm_grid_sum h m hΨ_int.integral_prod_left, mul_sum]
  have hall : IntegrableOn (fun s ↦ ∫ ω, Ψ s ω ∂P) (Ioc 0 (uniformTimeGrid h m)) nnvolume := by
    rw [IntegrableOn, ← tm_eq]; exact hΨ_int.integral_prod_left
  refine sum_le_sum fun k hk ↦ (setIntegral_mono_on (hall.mono_set (Ioc_subset_Ioc zero_le
    (monotone_uniformTimeGrid h (Nat.succ_le_of_lt (mem_range.mp hk)))))
    (intOn_const_Ioc (c k) _ _) measurableSet_Ioc (hc k (mem_range.mp hk))).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, nnvol_Ioc (monotone_uniformTimeGrid h k.le_succ),
    coe_uniformTimeGrid_succ_sub, mul_comm]

private lemma sum_gronwall_le_exp {u : ℕ → ℝ} {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    {N : ℕ} (hu : ∀ m ≤ N, u m ≤ δ + γ * ∑ k ∈ range m, u k) :
    u N ≤ δ * Real.exp ((N : ℝ) * γ) := by
  have hrec : ∀ m ≤ N, δ + γ * ∑ k ∈ range m, u k ≤ δ * (1 + γ) ^ m := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' := m.le_succ.trans hm; rw [sum_range_succ, mul_add, ← add_assoc]
      calc (δ + γ * ∑ k ∈ range m, u k) + γ * u m
          ≤ (δ + γ * ∑ k ∈ range m, u k) * (1 + γ) := by
            nlinarith [mul_le_mul_of_nonneg_left (hu m hm') hγ]
        _ ≤ δ * (1 + γ) ^ (m + 1) := by
            rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (ih hm') (by linarith)
  exact (hu N le_rfl).trans ((hrec N le_rfl).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp γ] : 1 + γ ≤ Real.exp γ) N)
    hδ).trans_eq (by rw [← Real.exp_nat_mul])))

private lemma int_prod_grid_sub_pow_le [IsProbabilityMeasure P] {h T : ℝ≥0} {N r : ℕ}
    {X : ℝ≥0 → Ω → ℝ} {Xem : ℕ → Ω → ℝ}
    (hXem_sm : ∀ k, StronglyMeasurable[ℱ (uniformTimeGrid h k)] (Xem k))
    (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) (hpow_abs : ∀ x : ℝ, |x| ^ r = x ^ r)
    (hpow_nn : ∀ x : ℝ, 0 ≤ x ^ r) {c_tri B_mod M L : ℝ} (hc_nn : 0 ≤ c_tri) (hB_nn : 0 ≤ B_mod)
    (hL : 0 ≤ L) (htri : ∀ a b : ℝ, (a - b) ^ r ≤ c_tri * a ^ r + c_tri * b ^ r)
    (hErr_int : ∀ k ≤ N, Integrable (fun ω ↦ (Xem k ω - X (uniformTimeGrid h k) ω) ^ r) P)
    (hps_int : ∀ k ≤ N,
      Integrable (fun ω ↦ partialSups (fun n ↦ (Xem n ω - X (uniformTimeGrid h n) ω) ^ r) k) P)
    (hX_mod : ∀ k < N, ∀ s ∈ Ioc (uniformTimeGrid h k) (uniformTimeGrid h (k + 1)),
      Integrable (fun ω ↦ (X s ω - X (uniformTimeGrid h k) ω) ^ r) P ∧
        ∫ ω, (X s ω - X (uniformTimeGrid h k) ω) ^ r ∂P ≤ B_mod)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ M)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (hfX_bi : BrownianIntegrable ℱ P (fun s ω ↦ f (X s ω))) {m : ℕ} (hm : m ≤ N) :
    let τ := uniformTimeGrid h
    let Ftil := simpleHolding τ N (fun k ω ↦ f (Xem k ω)) - fun s ω ↦ f (X s ω)
    ∫ p, (Ftil p.1 p.2) ^ r ∂((timeMeasure (τ m)).prod P) ≤
      c_tri * L ^ r * (h : ℝ) * (∑ k ∈ range m,
        ∫ ω, partialSups (fun n ↦ (Xem n ω - X (τ n) ω) ^ r) k ∂P) +
        c_tri * L ^ r * (T : ℝ) * B_mod := by
  intro τ Ftil; have hτ_mono := monotone_uniformTimeGrid h
  have hFtil_p : IsStronglyPredictable ℱ Ftil :=
    (isStronglyPredictable_simpleHolding fun j _ ↦
      hf_cont.comp_stronglyMeasurable (hXem_sm j)).sub hfX_bi.isStronglyPredictable
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0)
  have hFtil_bdd : ∀ s ω, |Ftil s ω| ≤ 2 * M := fun s ω ↦ by
    dsimp only [Ftil]; rw [Pi.sub_apply, Pi.sub_apply]
    have := simpleHolding_bdd hτ_mono N hM0 (a := fun k ω' ↦ f (Xem k ω'))
      (fun _ _ ↦ hf_bdd _) s ω
    exact (abs_sub _ _).trans (by linarith [hf_bdd (X s ω)])
  let u : ℕ → ℝ := fun k ↦ ∫ ω, partialSups (fun n ↦ (Xem n ω - X (τ n) ω) ^ r) k ∂P
  have hFtil_r_p : IsStronglyPredictable ℱ (fun s ω ↦ (Ftil s ω) ^ r) :=
    (continuous_pow r).comp_stronglyMeasurable hFtil_p
  refine (int_prod_grid_le hFtil_r_p (fun s ω ↦ ⟨hpow_nn _, hpow_abs (Ftil s ω) ▸
      pow_le_pow_left₀ (abs_nonneg _) (hFtil_bdd s ω) r⟩)
    h m (c := fun k ↦ c_tri * L ^ r * u k + c_tri * L ^ r * B_mod) fun k hk s hs ↦ ?_).trans ?_
  · have hkN := hk.trans_le hm; obtain ⟨hXs_int, hXs_le⟩ := hX_mod k hkN s hs
    have hpt : ∀ ω, (Ftil s ω) ^ r ≤
        c_tri * L ^ r * (Xem k ω - X (τ k) ω) ^ r + c_tri * L ^ r * (X s ω - X (τ k) ω) ^ r :=
      fun ω ↦ by
        have hr := pow_le_pow_left₀ (abs_nonneg _) (hf_lip (Xem k ω) (X s ω)) r
        rw [hpow_abs, mul_pow, hpow_abs] at hr
        have hsp : (Xem k ω - X s ω) ^ r ≤
            c_tri * (Xem k ω - X (τ k) ω) ^ r + c_tri * (X s ω - X (τ k) ω) ^ r := by
          simpa [sub_sub_sub_cancel_right] using htri (Xem k ω - X (τ k) ω) (X s ω - X (τ k) ω)
        rw [show Ftil s ω = f (Xem k ω) - f (X s ω) by
          dsimp [Ftil]; rw [simpleHolding_of_mem_Ioc (hτ_mono.monotoneOn _) hkN hs]]
        linarith [mul_le_mul_of_nonneg_left hsp (pow_nonneg hL r)]
    have hErrk_le : ∫ ω, (Xem k ω - X (τ k) ω) ^ r ∂P ≤ u k :=
      integral_mono (hErr_int k hkN.le) (hps_int k hkN.le) fun ω ↦
        le_partialSups_of_le (fun n ↦ (Xem n ω - X (τ n) ω) ^ r) le_rfl
    refine (integral_mono (int_pow_bdd P ((hFtil_p.stronglyAdapted s).mono
      (ℱ.le s)).aestronglyMeasurable r (fun ω ↦ hFtil_bdd s ω))
      (((hErr_int k hkN.le).const_mul _).add (hXs_int.const_mul _)) hpt).trans ?_
    simp only [Pi.add_apply]; rw [integral_add ((hErr_int k hkN.le).const_mul _)
      (hXs_int.const_mul _), integral_const_mul, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hErrk_le (mul_nonneg hc_nn (pow_nonneg hL r)),
      mul_le_mul_of_nonneg_left hXs_le (mul_nonneg hc_nn (pow_nonneg hL r))]
  · simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add, ← mul_assoc]
    have hm_le : (h : ℝ) * (m : ℝ) ≤ (T : ℝ) :=
      mul_comm (h : ℝ) m ▸ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
        (NNReal.coe_nonneg h)).trans hNh
    have hbd : (h : ℝ) * ((m : ℝ) * (c_tri * L ^ r * B_mod)) ≤ c_tri * L ^ r * (T : ℝ) * B_mod :=
      (by ring : (h : ℝ) * ((m : ℝ) * (c_tri * L ^ r * B_mod)) =
        c_tri * L ^ r * ((h : ℝ) * (m : ℝ)) * B_mod).le.trans (by gcongr)
    have hsum_eq : (h : ℝ) * ∑ k ∈ range m, c_tri * L ^ r * u k =
        c_tri * L ^ r * (h : ℝ) * ∑ k ∈ range m, u k := by rw [← mul_sum]; ring_nf
    linarith

private lemma int_ps_err_split {h : ℝ≥0} {N m r : ℕ}
    {Err : ℕ → Ω → ℝ} {Aabs : Ω → ℝ} {Btil : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → ℝ} {c_tri : ℝ}
    (hc_nn : 0 ≤ c_tri) (hpow_abs : ∀ x : ℝ, |x| ^ r = x ^ r)
    (htri : ∀ a b : ℝ, (a + b) ^ r ≤ c_tri * a ^ r + c_tri * b ^ r)
    (hErr_ae : ∀ᵐ ω ∂P, ∀ n ≤ N,
      Err n ω = (∫ s, Btil s ω ∂(timeMeasure (uniformTimeGrid h n))) + J (uniformTimeGrid h n) ω)
    (hAabs_mono : ∀ n ≤ m, ∀ ω, |∫ s, Btil s ω ∂(timeMeasure (uniformTimeGrid h n))| ≤ Aabs ω)
    (hm : m ≤ N) (hps_int : Integrable (fun ω ↦ partialSups (fun n ↦ (Err n ω) ^ r) m) P)
    (hA_int : Integrable (fun ω ↦ (Aabs ω) ^ r) P)
    (hJ_int : Integrable (fun ω ↦ partialSups (fun k ↦ (J (uniformTimeGrid h k) ω) ^ r) m) P) :
    ∫ ω, partialSups (fun n ↦ (Err n ω) ^ r) m ∂P ≤
      c_tri * (∫ ω, (Aabs ω) ^ r ∂P) +
        c_tri * ∫ ω, partialSups (fun k ↦ (J (uniformTimeGrid h k) ω) ^ r) m ∂P := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hA_int.const_mul c_tri) (hJ_int.const_mul c_tri)]
  refine integral_mono_ae hps_int ((hA_int.const_mul c_tri).add (hJ_int.const_mul c_tri))
    (hErr_ae.mono fun ω hω ↦ partialSups_le _ m _ fun n hn ↦ ?_)
  have h3 : (∫ s, Btil s ω ∂(timeMeasure (uniformTimeGrid h n))) ^ r ≤ (Aabs ω) ^ r :=
    hpow_abs _ ▸ pow_le_pow_left₀ (abs_nonneg _) (hAabs_mono n hn ω) r
  rw [hω n (hn.trans hm)]; change _ ≤ c_tri * Aabs ω ^ r + c_tri * _
  exact (htri _ _).trans (add_le_add (mul_le_mul_of_nonneg_left h3 hc_nn)
    (mul_le_mul_of_nonneg_left (le_partialSups_of_le (fun k ↦ (J (uniformTimeGrid h k) ω) ^ r) hn)
      hc_nn))

private lemma strong_error_core {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    let Xem := eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀
    Integrable (fun ω ↦ partialSups (fun n ↦ (Xem n ω - X (uniformTimeGrid h n) ω) ^ 2) N) P ∧
      (∫ ω, partialSups (fun n ↦ (Xem n ω - X (uniformTimeGrid h n) ω) ^ 2) N ∂P ≤
        eulerMaruyamaStrongL2Const M L T * (h : ℝ)) ∧
      Integrable (fun ω ↦ partialSups (fun n ↦ (Xem n ω - X (uniformTimeGrid h n) ω) ^ 4) N) P ∧
      (∫ ω, partialSups (fun n ↦ (Xem n ω - X (uniformTimeGrid h n) ω) ^ 4) N ∂P ≤
        eulerMaruyamaStrongL4Const M L T * (h : ℝ) ^ 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg (b 0)).trans (hb_bdd 0)
  have hL : 0 ≤ L := by simpa using (abs_nonneg (b 1 - b 0)).trans (hb_lip 1 0)
  let τ := uniformTimeGrid h; let Xem := eulerMaruyamaGrid b σ τ W X₀
  let Err : ℕ → Ω → ℝ := fun n ω ↦ Xem n ω - X (τ n) ω
  by_cases hhN : h = 0 ∨ N = 0
  · have hae : ∀ᵐ ω ∂P, ∀ n ≤ N, Err n ω = 0 := by
      filter_upwards [hX.zero_ae_eq hc] with ω hX0 n hn
      rcases hhN with rfl | rfl
      · have hXem0 : Xem n ω = X₀ ω := by
          dsimp [Xem]; rw [eulerMaruyamaGrid_eq_add_sum]; simp [τ, uniformTimeGrid_eq_nsmul]
        simp [Err, hXem0, τ, uniformTimeGrid_eq_nsmul, hX0]
      · simp [Err, Xem, τ, Nat.le_zero.mp hn, hX0]
    have hps_z (r : ℕ) (hr : r ≠ 0) : (fun ω ↦ partialSups (fun n ↦ (Err n ω) ^ r) N) =ᵐ[P] 0 :=
      hae.mono fun ω hω ↦ le_antisymm
        (partialSups_le _ N 0 fun n hn ↦ by simp [hω n hn, zero_pow hr])
        (by simpa [hω 0 (Nat.zero_le N), zero_pow hr] using
          le_partialSups_of_le (fun n ↦ (Err n ω) ^ r) (Nat.zero_le N))
    have h2 := hps_z 2 (by omega); have h4 := hps_z 4 (by omega)
    exact ⟨(integrable_zero _ _ _).congr h2.symm, by
        rw [integral_congr_ae h2, Pi.zero_def, integral_zero]
        exact mul_nonneg (eulerMaruyamaStrongL2Const_nonneg M L T) (NNReal.coe_nonneg h),
      (integrable_zero _ _ _).congr h4.symm, by
        rw [integral_congr_ae h4, Pi.zero_def, integral_zero]
        exact mul_nonneg (eulerMaruyamaStrongL4Const_nonneg M L T) (sq_nonneg _)⟩
  push Not at hhN; obtain ⟨hh_ne, hN_ne⟩ := hhN
  have hh_pos : 0 < (h : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hh_ne)
  have hh_le_T : (h : ℝ) ≤ (T : ℝ) := (one_mul (h : ℝ)) ▸ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN_ne : (1 : ℝ) ≤ (N : ℝ)) hh_pos.le).trans hNh
  have hbc := lip_cont hb_lip; have hσc := lip_cont hσ_lip
  have hτ_mono := monotone_uniformTimeGrid h
  have hτ_le : ∀ {m : ℕ}, m ≤ N → (τ m : ℝ) ≤ (T : ℝ) := fun hm ↦ by
    simpa [τ] using (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le).trans hNh
  have hXem_sm := sm_em_grid (hW := hW) hX.stronglyMeasurable_init hbc.measurable hσc.measurable h
  obtain ⟨hBtil_bi, hGtil_bi, hBtil_bdd, hGtil_bdd, hErr_ae⟩ :=
    em_grid_err_ae hc hX hbc hσc hb_bdd hσ_bdd h N
  let Btil := simpleHolding τ N (fun k ω ↦ b (Xem k ω)) - fun s ω ↦ b (X s ω)
  let Gtil := simpleHolding τ N (fun k ω ↦ σ (Xem k ω)) - fun s ω ↦ σ (X s ω)
  let J : ℝ≥0 → Ω → ℝ := hW.itoIntegral Gtil
  have hErr_ae_all : ∀ᵐ ω ∂P, ∀ n ≤ N,
      Err n ω = (∫ s, Btil s ω ∂(timeMeasure (τ n))) + J (τ n) ω := by
    rw [ae_all_iff]; intro n
    exact if hn : n ≤ N then (hErr_ae n hn).mono fun _ hω _ ↦ hω
      else .of_forall fun _ hle ↦ (hn hle).elim
  let Aabs : ℕ → Ω → ℝ := fun m ω ↦ ∫ s, |Btil s ω| ∂(timeMeasure (τ m))
  have hBabs_p : IsStronglyPredictable ℱ (fun s ω ↦ |Btil s ω|) :=
    continuous_abs.comp_stronglyMeasurable hBtil_bi.isStronglyPredictable
  have hAabs_sm : ∀ m, StronglyMeasurable (Aabs m) := fun m ↦ by
    rw [show Aabs m = fun ω ↦ ∫ s in Ioc 0 (τ m), |Btil s ω| ∂nnvolume by ext; simp [Aabs, tm_eq]]
    exact ((isStronglyPredictable_integral_Ioc hBabs_p).stronglyAdapted (τ m)).mono (ℱ.le _)
  have hAabs_mono : ∀ {n m : ℕ}, n ≤ m → ∀ ω, |∫ s, Btil s ω ∂(timeMeasure (τ n))| ≤ Aabs m ω :=
    fun {n m} hnm ω ↦ (by simpa [Real.norm_eq_abs, Aabs] using
      norm_integral_le_integral_norm (fun s ↦ Btil s ω) :
      |∫ s, Btil s ω ∂(timeMeasure (τ n))| ≤ Aabs n ω).trans (by
      dsimp [Aabs]; rw [tm_eq, tm_eq]
      refine setIntegral_mono_set ?_ (.of_forall fun _ ↦ abs_nonneg _)
        (Ioc_subset_Ioc_right (hτ_mono hnm)).eventuallySubset
      rw [IntegrableOn, ← tm_eq]
      exact (int_pow_bdd (timeMeasure (τ m)) (meas_slice hBabs_p ω).aestronglyMeasurable 1
        fun s ↦ by rw [abs_abs]; exact hBtil_bdd s ω).congr (.of_forall fun _ ↦ pow_one _))
  have hAabs_bdd : ∀ m ≤ N, ∀ ω, |Aabs m ω| ≤ 2 * M * (T : ℝ) := fun m hm ω ↦ by
    have h0 : 0 ≤ Aabs m ω := integral_nonneg fun _ ↦ abs_nonneg _
    have h1 := abs_setInt_Ioc_le hBabs_p (fun s ω' ↦ by rw [abs_abs]; exact hBtil_bdd s ω')
      (s := 0) (t := τ m) zero_le ω
    rw [abs_of_nonneg h0]
    exact ((le_abs_self _).trans (by simpa [Aabs, tm_eq, abs_of_nonneg h0] using h1)).trans
      (mul_le_mul_of_nonneg_left (hτ_le hm) (by positivity))
  have hJn_lp4 : ∀ n, MemLp (J (τ n)) 4 P := fun n ↦
    (hW.memLp_four_itoIntegral_sub hc hGtil_bi (s := 0) (t := τ n) zero_le
      (int_sq_qv_sub (P := P) hGtil_bi.isStronglyPredictable hGtil_bdd zero_le)).ae_eq
      ((hW.itoIntegral_zero_ae_eq hc hGtil_bi).mono fun ω h0 ↦ by
        dsimp [J] at h0 ⊢; rw [h0, sub_zero])
  have hErr_int24 : ∀ n ≤ N,
      Integrable (fun ω ↦ (Err n ω) ^ 2) P ∧ Integrable (fun ω ↦ (Err n ω) ^ 4) P := fun n hn ↦ by
    have hAd : MemLp (fun ω ↦ ∫ s, Btil s ω ∂(timeMeasure (τ n))) 4 P :=
      memLp_bdd P (by
        rw [show (fun ω ↦ ∫ s, Btil s ω ∂(timeMeasure (τ n))) =
          fun ω ↦ ∫ s in Ioc 0 (τ n), Btil s ω ∂nnvolume by ext; rw [tm_eq]]
        exact ((isStronglyPredictable_integral_Ioc hBtil_bi.isStronglyPredictable).stronglyAdapted
          (τ n)).mono (ℱ.le _) |>.aestronglyMeasurable)
        (fun ω ↦ (hAabs_mono hn ω).trans (by
          have h0 : 0 ≤ Aabs N ω := integral_nonneg fun _ ↦ abs_nonneg _
          simpa [abs_of_nonneg h0] using hAabs_bdd N le_rfl ω)) 4
    have hErr_lp4 := (hAd.add (hJn_lp4 n)).ae_eq (hErr_ae n hn).symm
    exact ⟨(hErr_lp4.mono_exponent (by norm_num)).integrable_sq, int4_of_memLp hErr_lp4⟩
  have hps2_int : ∀ m ≤ N, Integrable (fun ω ↦ partialSups (fun n ↦ (Err n ω) ^ 2) m) P :=
    fun m hm ↦ int_ps_nonneg (fun _ _ _ ↦ sq_nonneg _) fun k hk ↦ (hErr_int24 k (hk.trans hm)).1
  have hps4_int : ∀ m ≤ N, Integrable (fun ω ↦ partialSups (fun n ↦ (Err n ω) ^ 4) m) P :=
    fun m hm ↦ int_ps_nonneg (fun _ _ _ ↦ by positivity) fun k hk ↦ (hErr_int24 k (hk.trans hm)).2
  have hXmod2 : ∀ k < N, ∀ s ∈ Ioc (τ k) (τ (k + 1)),
      Integrable (fun ω ↦ (X s ω - X (τ k) ω) ^ 2) P ∧
        ∫ ω, (X s ω - X (τ k) ω) ^ 2 ∂P ≤ 2 * M ^ 2 * ((T : ℝ) + 1) * (h : ℝ) := fun k _ s hs ↦ by
    refine ⟨(memLp_two_sub_isBrownianItoProcess_of_bdd hc hX (τ k) s).integrable_sq, ?_⟩
    have hm0 := integral_sq_sub_isBrownianItoProcess_le_of_bdd hc hX hb_bdd hσ_bdd hs.1.le
    have hds_le : (s : ℝ) - τ k ≤ (h : ℝ) := by
      linarith [NNReal.coe_le_coe.mpr hs.2, coe_uniformTimeGrid_succ_sub h k]
    have hds_nn : 0 ≤ (s : ℝ) - τ k := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le)
    have hds2 : ((s : ℝ) - τ k) ^ 2 ≤ (T : ℝ) * (h : ℝ) := by nlinarith [hds_le.trans hh_le_T]
    change ∫ ω, (X s ω - X (τ k) ω) ^ 2 ∂P ≤
      2 * M ^ 2 * ((s : ℝ) - τ k) ^ 2 + 2 * M ^ 2 * ((s : ℝ) - τ k) at hm0
    nlinarith [sq_nonneg M]
  have hXmod4 : ∀ k < N, ∀ s ∈ Ioc (τ k) (τ (k + 1)),
      Integrable (fun ω ↦ (X s ω - X (τ k) ω) ^ 4) P ∧
        ∫ ω, (X s ω - X (τ k) ω) ^ 4 ∂P ≤ 288 * M ^ 4 * ((T : ℝ) ^ 2 + 1) * (h : ℝ) ^ 2 :=
    fun k _ s hs ↦ by
      refine ⟨int4_of_memLp
        (memLp_four_sub_isBrownianItoProcess_of_bdd hc hX hb_bdd hσ_bdd hs.1.le), ?_⟩
      have hm0 := integral_pow_four_sub_isBrownianItoProcess_le_of_bdd hc hX hb_bdd hσ_bdd hs.1.le
      have hds_nn : 0 ≤ (s : ℝ) - τ k := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le)
      have hds_le : (s : ℝ) - τ k ≤ (h : ℝ) := by
        linarith [NNReal.coe_le_coe.mpr hs.2, coe_uniformTimeGrid_succ_sub h k]
      have hds2 : ((s : ℝ) - τ k) ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ hds_nn hds_le 2
      have hds4 : ((s : ℝ) - τ k) ^ 4 ≤ (T : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
        nlinarith [pow_le_pow_left₀ hds_nn (hds_le.trans hh_le_T) 2]
      change ∫ ω, (X s ω - X (τ k) ω) ^ 4 ∂P ≤
        288 * M ^ 4 * (((s : ℝ) - τ k) ^ 4 + ((s : ℝ) - τ k) ^ 2) at hm0
      nlinarith [pow_nonneg hM 4]
  have hrec (r : ℕ) (hpow_abs : ∀ x : ℝ, |x| ^ r = x ^ r) (hpow_nn : ∀ x : ℝ, 0 ≤ x ^ r)
      {c_tri c_J B_mod : ℝ} (hc_nn : 0 ≤ c_tri) (hcJ_nn : 0 ≤ c_J) (hB_nn : 0 ≤ B_mod)
      (htri : ∀ a b : ℝ, (a + b) ^ r ≤ c_tri * a ^ r + c_tri * b ^ r)
      (hErr_int : ∀ k ≤ N, Integrable (fun ω ↦ (Err k ω) ^ r) P)
      (hps_int : ∀ k ≤ N, Integrable (fun ω ↦ partialSups (fun n ↦ (Err n ω) ^ r) k) P)
      (hX_mod : ∀ k < N, ∀ s ∈ Ioc (τ k) (τ (k + 1)),
        Integrable (fun ω ↦ (X s ω - X (τ k) ω) ^ r) P ∧ ∫ ω, (X s ω - X (τ k) ω) ^ r ∂P ≤ B_mod)
      (hA_le : ∀ m ≤ N, Integrable (fun ω ↦ (Aabs m ω) ^ r) P ∧ ∫ ω, (Aabs m ω) ^ r ∂P ≤
        (T : ℝ) ^ (r - 1) * ∫ p, (Btil p.1 p.2) ^ r ∂((timeMeasure (τ m)).prod P))
      (hJ_max : ∀ m ≤ N, Integrable (fun ω ↦ partialSups (fun k ↦ (J (τ k) ω) ^ r) m) P ∧
        ∫ ω, partialSups (fun k ↦ (J (τ k) ω) ^ r) m ∂P ≤
          c_J * ∫ p, (Gtil p.1 p.2) ^ r ∂((timeMeasure (τ m)).prod P)) :
      ∫ ω, partialSups (fun n ↦ (Err n ω) ^ r) N ∂P ≤
        (c_tri ^ 2 * ((T : ℝ) ^ (r - 1) + c_J) * L ^ r * (T : ℝ) * B_mod) *
          Real.exp (c_tri ^ 2 * ((T : ℝ) ^ (r - 1) + c_J) * L ^ r * (T : ℝ)) := by
    let u : ℕ → ℝ := fun m ↦ ∫ ω, partialSups (fun n ↦ (Err n ω) ^ r) m ∂P
    have htri' : ∀ a b : ℝ, (a - b) ^ r ≤ c_tri * a ^ r + c_tri * b ^ r := fun a b ↦ by
      have hnb : (-b) ^ r = b ^ r := by rw [← hpow_abs (-b), abs_neg, hpow_abs]
      simpa [sub_eq_add_neg, hnb] using htri a (-b)
    have hrec_m (m : ℕ) (hm : m ≤ N) : u m ≤
        c_tri ^ 2 * ((T : ℝ) ^ (r - 1) + c_J) * L ^ r * (T : ℝ) * B_mod +
        c_tri ^ 2 * ((T : ℝ) ^ (r - 1) + c_J) * L ^ r * (h : ℝ) * ∑ k ∈ range m, u k := by
      have hB_p := int_prod_grid_sub_pow_le hXem_sm hNh hpow_abs hpow_nn hc_nn hB_nn hL htri'
        hErr_int hps_int hX_mod hbc hb_bdd hb_lip hX.brownianIntegrable_drift hm
      have hG_p := int_prod_grid_sub_pow_le hXem_sm hNh hpow_abs hpow_nn hc_nn hB_nn hL htri'
        hErr_int hps_int hX_mod hσc hσ_bdd hσ_lip hX.brownianIntegrable_diffusion hm
      have hsplit :=
        int_ps_err_split hc_nn hpow_abs htri hErr_ae_all (fun _ hn ↦ hAabs_mono hn) hm
        (hps_int m hm) (hA_le m hm).1 (hJ_max m hm).1
      have h1 := mul_le_mul_of_nonneg_left ((hA_le m hm).2.trans
        (mul_le_mul_of_nonneg_left hB_p (pow_nonneg (NNReal.coe_nonneg T) _))) hc_nn
      have h2 := mul_le_mul_of_nonneg_left ((hJ_max m hm).2.trans
        (mul_le_mul_of_nonneg_left hG_p hcJ_nn)) hc_nn
      have hS := hsplit.trans (add_le_add h1 h2); dsimp [u, Btil, Gtil, Err] at hS ⊢; linarith
    refine (sum_gronwall_le_exp (by positivity) (by positivity) hrec_m).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact (by ring : (N : ℝ) * (c_tri ^ 2 * ((T : ℝ) ^ (r - 1) + c_J) * L ^ r * (h : ℝ)) =
      c_tri ^ 2 * ((T : ℝ) ^ (r - 1) + c_J) * L ^ r * ((N : ℝ) * (h : ℝ))).le.trans
      (mul_le_mul_of_nonneg_left hNh (by positivity))
  have hA2_le (m : ℕ) (hm : m ≤ N) : Integrable (fun ω ↦ (Aabs m ω) ^ 2) P ∧
      ∫ ω, (Aabs m ω) ^ 2 ∂P ≤ (T : ℝ) ^ (2 - 1) *
        ∫ p, (Btil p.1 p.2) ^ 2 ∂((timeMeasure (τ m)).prod P) := by
    have hB2 : Integrable (fun p : ℝ≥0 × Ω ↦ (Btil p.1 p.2) ^ 2) ((timeMeasure (τ m)).prod P) :=
      (hBtil_bi.memLp_timeMeasure (τ m)).integrable_sq
    refine ⟨int_pow_bdd P (hAabs_sm m).aestronglyMeasurable 2 (hAabs_bdd m hm), ?_⟩
    rw [pow_one, integral_prod_symm (fun p : ℝ≥0 × Ω ↦ (Btil p.1 p.2) ^ 2) hB2,
      ← integral_const_mul]
    refine integral_mono (int_pow_bdd P (hAabs_sm m).aestronglyMeasurable 2 (hAabs_bdd m hm))
      (hB2.integral_prod_right.const_mul (T : ℝ)) fun ω ↦ ?_
    have hcs := sq_int_tm_le (meas_slice hBabs_p ω)
      (fun s ↦ by rw [abs_abs]; exact hBtil_bdd s ω) (τ m)
    simp only [sq_abs] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hτ_le hm) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hA4_le (m : ℕ) (hm : m ≤ N) : Integrable (fun ω ↦ (Aabs m ω) ^ 4) P ∧
      ∫ ω, (Aabs m ω) ^ 4 ∂P ≤ (T : ℝ) ^ (4 - 1) *
        ∫ p, (Btil p.1 p.2) ^ 4 ∂((timeMeasure (τ m)).prod P) := by
    have hB4 : Integrable (fun p : ℝ≥0 × Ω ↦ (Btil p.1 p.2) ^ 4) ((timeMeasure (τ m)).prod P) :=
      int_pow_bdd ((timeMeasure (τ m)).prod P)
        (hBtil_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
        4 (fun p ↦ hBtil_bdd p.1 p.2)
    refine ⟨int_pow_bdd P (hAabs_sm m).aestronglyMeasurable 4 (hAabs_bdd m hm), ?_⟩
    rw [integral_prod_symm _ hB4, ← integral_const_mul]
    refine integral_mono (int_pow_bdd P (hAabs_sm m).aestronglyMeasurable 4 (hAabs_bdd m hm))
      (hB4.integral_prod_right.const_mul ((T : ℝ) ^ (4 - 1))) fun ω ↦ ?_
    have h1 := sq_int_tm_le (meas_slice hBabs_p ω) (fun s ↦ by rw [abs_abs]; exact hBtil_bdd s ω)
      (τ m)
    have h2 := sq_int_tm_le ((meas_slice hBabs_p ω).pow_const 2) (fun s ↦ by
      rw [abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBtil_bdd s ω) 2) (τ m)
    have h4 : (Aabs m ω) ^ 4 ≤ (τ m : ℝ) ^ 3 * ∫ s, (Btil s ω) ^ 4 ∂(timeMeasure (τ m)) := by
      calc (Aabs m ω) ^ 4 = ((Aabs m ω) ^ 2) ^ 2 := by ring
        _ ≤ ((τ m : ℝ) * ∫ s, |Btil s ω| ^ 2 ∂(timeMeasure (τ m))) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ (τ m : ℝ) ^ 2 * ((τ m : ℝ) * ∫ s, (|Btil s ω| ^ 2) ^ 2 ∂(timeMeasure (τ m))) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (τ m : ℝ) ^ 3 * ∫ s, (Btil s ω) ^ 4 ∂(timeMeasure (τ m)) := by
            rw [← mul_assoc, ← pow_succ]; congr 2; ext s; rw [← pow_mul, pow_four_abs]
    exact h4.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hτ_le hm) 3)
      (integral_nonneg fun _ ↦ by positivity))
  have hJ_mart : Martingale J ℱ P := hW.martingale_itoIntegral hc hGtil_bi
  have hJ_max2 (m : ℕ) (_ : m ≤ N) :
      Integrable (fun ω ↦ partialSups (fun k ↦ (J (τ k) ω) ^ 2) m) P ∧
      ∫ ω, partialSups (fun k ↦ (J (τ k) ω) ^ 2) m ∂P ≤
        4 * ∫ p, (Gtil p.1 p.2) ^ 2 ∂((timeMeasure (τ m)).prod P) := by
    refine ⟨int_ps_nonneg (fun _ _ _ ↦ sq_nonneg _) fun k _ ↦
      (hW.memLp_itoIntegral hc hGtil_bi (τ k)).integrable_sq, ?_⟩
    simp_rw [show ∀ ω, partialSups (fun k ↦ (J (τ k) ω) ^ 2) m =
      (partialSups (fun k ω' ↦ ‖J (τ (min k m)) ω'‖) m ω) ^ 2 from fun ω ↦ by
        rw [ps_norm_sq_eq, ps_min_eq (fun k ↦ (J (τ k) ω) ^ 2) m]]
    refine ((mart_grid_min hJ_mart h m).integral_sq_partialSups_norm_le m
      (hW.memLp_itoIntegral hc hGtil_bi _)).trans_eq ?_
    simp only [min_self, Real.norm_eq_abs, sq_abs]
    exact congrArg (4 * ·) (hW.integral_sq_itoIntegral hc hGtil_bi (τ m))
  have hJ_max4 (m : ℕ) (hm : m ≤ N) :
      Integrable (fun ω ↦ partialSups (fun k ↦ (J (τ k) ω) ^ 4) m) P ∧
      ∫ ω, partialSups (fun k ↦ (J (τ k) ω) ^ 4) m ∂P ≤
        144 * (T : ℝ) * ∫ p, (Gtil p.1 p.2) ^ 4 ∂((timeMeasure (τ m)).prod P) := by
    let Ym : ℕ → Ω → ℝ := fun k ω ↦ (J (τ (min k m)) ω) ^ 2
    have hYm_sub : Submartingale Ym ⟨fun k ↦ ℱ (τ (min k m)),
        fun _ _ hij ↦ ℱ.mono (hτ_mono (min_le_min_right m hij)), fun _ ↦ ℱ.le _⟩ P := by
      refine ⟨fun k ↦ (continuous_pow 2).comp_stronglyMeasurable (hJ_mart.1 _),
        fun i j hij ↦ ?_, fun _ ↦ (hW.memLp_itoIntegral hc hGtil_bi _).integrable_sq⟩
      filter_upwards [condExp_nonneg (μ := P) (m := ℱ (τ (min i m)))
        (.of_forall fun ω ↦ sq_nonneg (J (τ (min j m)) ω - J (τ (min i m)) ω)),
        hW.condExp_sq_itoIntegral_sub hc hGtil_bi (hτ_mono (min_le_min_right m hij))]
        with ω hnn hce
      dsimp [Ym] at hnn hce ⊢; linarith
    refine ⟨int_ps_nonneg (fun _ _ _ ↦ by positivity) fun k _ ↦ int4_of_memLp (hJn_lp4 k), ?_⟩
    simp_rw [show ∀ ω, partialSups (fun k ↦ (J (τ k) ω) ^ 4) m = (partialSups Ym m ω) ^ 2 from
      fun ω ↦ by
        rw [ps_pi, ps_min_eq (fun k ↦ (J (τ k) ω) ^ 2) m,
          ← ps_comp_mono (fun _ hx _ _ h ↦ pow_le_pow_left₀ hx h 2) (fun _ _ ↦ sq_nonneg _)]
        exact congrArg (fun g ↦ partialSups g m) (funext fun _ ↦ by ring)]
    have hdoob4 := hYm_sub.integral_sq_partialSups_le (fun _ ↦ .of_forall fun _ ↦ sq_nonneg _) m
      (memLp_two_sq_of_four ((hJn_lp4 m).ae_eq (.of_forall fun ω ↦
        congrFun (congrArg J (congrArg τ (min_self m).symm)) ω)))
    rw [show ∫ ω, (Ym m ω) ^ 2 ∂P = ∫ ω, (J (τ m) ω) ^ 4 ∂P from
      integral_congr_ae (.of_forall fun _ ↦ by dsimp [Ym]; rw [min_self]; ring)] at hdoob4
    have hQ2 := int_sq_qv_sub (P := P) hGtil_bi.isStronglyPredictable hGtil_bdd zero_le (t := τ m)
    have hJ4_eq : ∫ ω, (J (τ m) ω) ^ 4 ∂P = ∫ ω, (J (τ m) ω - J 0 ω) ^ 4 ∂P :=
      integral_congr_ae ((hW.itoIntegral_zero_ae_eq hc hGtil_bi).mono fun ω h0 ↦ by
        dsimp [J] at h0 ⊢; rw [h0, sub_zero])
    have hbdg4 := hW.integral_pow_four_itoIntegral_sub_le hc hGtil_bi zero_le hQ2
    have hG4 : Integrable (fun p : ℝ≥0 × Ω ↦ (Gtil p.1 p.2) ^ 4) ((timeMeasure (τ m)).prod P) :=
      int_pow_bdd ((timeMeasure (τ m)).prod P)
        (hGtil_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
        4 (fun p ↦ hGtil_bdd p.1 p.2)
    have hQ2_le : ∫ ω, (itoQuadVar Gtil (τ m) ω - itoQuadVar Gtil 0 ω) ^ 2 ∂P ≤
        (T : ℝ) * ∫ p, (Gtil p.1 p.2) ^ 4 ∂((timeMeasure (τ m)).prod P) := by
      rw [integral_prod_symm _ hG4, ← integral_const_mul]
      refine integral_mono hQ2 (hG4.integral_prod_right.const_mul (T : ℝ)) fun ω ↦ ?_
      have hcs := sq_int_tm_le ((meas_slice hGtil_bi.isStronglyPredictable ω).pow_const 2)
        (fun s ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGtil_bdd s ω) 2) (τ m)
      dsimp only; rw [show itoQuadVar Gtil (τ m) ω - itoQuadVar Gtil 0 ω =
        ∫ s, (Gtil s ω) ^ 2 ∂(timeMeasure (τ m)) by simp [itoQuadVar_apply, tm_eq]]
      exact (hcs.trans (mul_le_mul_of_nonneg_right (hτ_le hm)
        (integral_nonneg fun _ ↦ sq_nonneg _))).trans_eq
        (by congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring))
    dsimp [J] at hJ4_eq; linarith
  have hu2 := hrec 2 sq_abs (fun _ ↦ sq_nonneg _) (c_tri := 2) (by positivity) (by positivity)
    (by positivity) (fun a b ↦ by nlinarith [sq_nonneg (a - b)]) (fun k hk ↦ (hErr_int24 k hk).1)
    hps2_int hXmod2 hA2_le hJ_max2
  have hu4 := hrec 4 pow_four_abs (fun _ ↦ by positivity) (c_tri := 8) (by positivity)
    (by positivity) (by positivity) add_pow_four_le (fun k hk ↦ (hErr_int24 k hk).2) hps4_int
    hXmod4 hA4_le hJ_max4
  refine ⟨hps2_int N le_rfl, hu2.trans_eq (by
      simp only [eulerMaruyamaStrongL2Const_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring),
    hps4_int N le_rfl, hu4.trans_eq (by
      simp only [eulerMaruyamaStrongL4Const_apply, show (4 : ℕ) - 1 = 3 from rfl]; ring)⟩

/-- Integrability of the uniform-in-grid squared Euler–Maruyama error on $[0, T]$. -/
theorem integrable_partialSups_sq_eulerMaruyamaGrid_sub {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    Integrable (fun ω ↦ partialSups
      (fun n ↦ (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω -
        X (uniformTimeGrid h n) ω) ^ 2) N) P :=
  (strong_error_core hc hX hb_bdd hσ_bdd hb_lip hσ_lip hNh).1

/-- **Uniform-in-time strong order-$1/2$ Euler–Maruyama $L^2$ convergence** (Kloeden–Platen):
$\mathbb{E}[\max_{n \le N} (X^{\mathrm{EM}}_n - X_{\tau_n})^2] \le C_2(M, L, T) \cdot h$
whenever $N \cdot h \le T$. -/
theorem integral_partialSups_sq_eulerMaruyamaGrid_sub_le {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    ∫ ω, partialSups
      (fun n ↦ (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω -
        X (uniformTimeGrid h n) ω) ^ 2) N ∂P ≤
      eulerMaruyamaStrongL2Const M L T * (h : ℝ) :=
  (strong_error_core hc hX hb_bdd hσ_bdd hb_lip hσ_lip hNh).2.1

/-- Uniform-in-grid strong $L^2$ Euler–Maruyama bound for $N \ge 1$ equal subintervals $h = T / N$
on $[0, T]$. -/
theorem integral_partialSups_sq_eulerMaruyamaGrid_div_sub_le
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    (T : ℝ≥0) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, partialSups
      (fun n ↦ (eulerMaruyamaGrid b σ (uniformTimeGrid (T / N)) W X₀ n ω -
        X (uniformTimeGrid (T / N) n) ω) ^ 2) N ∂P ≤
      eulerMaruyamaStrongL2Const M L T * ((T / N : ℝ≥0) : ℝ) := by
  refine integral_partialSups_sq_eulerMaruyamaGrid_sub_le hc hX hb_bdd hσ_bdd hb_lip hσ_lip ?_
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ hN0]

/-- Integrability of the uniform-in-grid fourth-power Euler–Maruyama error on $[0, T]$. -/
theorem integrable_partialSups_pow_four_eulerMaruyamaGrid_sub
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    Integrable (fun ω ↦ partialSups
      (fun n ↦ (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω -
        X (uniformTimeGrid h n) ω) ^ 4) N) P :=
  (strong_error_core hc hX hb_bdd hσ_bdd hb_lip hσ_lip hNh).2.2.1

/-- **Uniform-in-time strong $L^4$ Euler–Maruyama convergence**:
$\mathbb{E}[\max_{n \le N} (X^{\mathrm{EM}}_n - X_{\tau_n})^4] \le C_4(M, L, T) \cdot h^2$
whenever $N \cdot h \le T$. -/
theorem integral_partialSups_pow_four_eulerMaruyamaGrid_sub_le
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    ∫ ω, partialSups
      (fun n ↦ (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω -
        X (uniformTimeGrid h n) ω) ^ 4) N ∂P ≤
      eulerMaruyamaStrongL4Const M L T * (h : ℝ) ^ 2 :=
  (strong_error_core hc hX hb_bdd hσ_bdd hb_lip hσ_lip hNh).2.2.2

/-! ### Exact zero-error non-vacuity witness -/

/-- **Exact zero-error witness**: on a nontrivial continuous filtered Wiener space, constant drift
and volatility ($b \equiv 1, \sigma \equiv 1$) yield identically zero uniform strong
Euler–Maruyama error for all grids while $\mathbb{E}[X_1^2] = 2$. -/
theorem exists_eulerMaruyamaGrid_zero_strong_error :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P) (X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      IsBrownianItoProcess hW 0 (fun _ _ ↦ 1) (fun _ _ ↦ 1) X ∧
      ∫ ω, (X 1 ω) ^ 2 ∂P = 2 ∧
      ∀ (T h : ℝ≥0) (N : ℕ), (N : ℝ) * (h : ℝ) ≤ (T : ℝ) →
        ∫ ω, partialSups
          (fun n ↦ (eulerMaruyamaGrid (fun _ ↦ 1) (fun _ ↦ 1) (uniformTimeGrid h) W 0 n ω -
            X (uniformTimeGrid h n) ω) ^ 2) N ∂P = 0 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, X, hnt, hcW, hX, hEX1⟩ := exists_nontrivial_isBrownianItoProcess
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, X, hnt, hcW, hX, hEX1, fun T h N hNh ↦ le_antisymm ?_ ?_⟩
  · have hle := integral_partialSups_sq_eulerMaruyamaGrid_sub_le (.of_forall hcW)
      (b := fun _ ↦ 1) (σ := fun _ ↦ 1) hX (M := 1) (L := 0)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hNh
    simpa [eulerMaruyamaStrongL2Const_apply] using hle
  · exact integral_nonneg fun ω ↦ (sq_nonneg _).trans
      (le_partialSups_of_le (fun n ↦ (eulerMaruyamaGrid (fun _ ↦ 1) (fun _ ↦ 1)
        (uniformTimeGrid h) W 0 n ω - X (uniformTimeGrid h n) ω) ^ 2) (Nat.zero_le N))

end ProbabilityTheory

end
