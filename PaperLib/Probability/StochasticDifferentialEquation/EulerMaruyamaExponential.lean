module

public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyamaStrong

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.BrownianMotion.GridExponential
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Exponential Transfer and Sharp Strong Rates for Euler–Maruyama Schemes

Uniform-in-time exponential maximal $L^4$ bounds, exponential-composition strong $L^2$ transfer,
and a two-sided $\Theta(h)$ strong-error sharpness witness for
`ProbabilityTheory.eulerMaruyamaGrid` against autonomous one-dimensional Itô SDE solutions under
standard Lean axioms.
-/

public section
noncomputable section
namespace ProbabilityTheory
open MeasureTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-! ### Private helpers -/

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

private lemma int_mul_le_sq {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf2 : ∫ ω, (f ω) ^ 2 ∂P ≤ A ^ 2)
    (hg2 : ∫ ω, (g ω) ^ 2 ∂P ≤ B ^ 2) :
    Integrable (fun ω ↦ f ω * g ω) P ∧ ∫ ω, f ω * g ω ∂P ≤ A * B :=
  ⟨hf.integrable_mul hg, le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (mul_nonneg hA hB)
    ((sq_integral_mul_le_integral_sq_mul_integral_sq hf hg).trans
      ((mul_le_mul hf2 hg2 (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg A)).trans_eq
        (by ring)))⟩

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


/-! ### Exponential maximal moment bounds and exponential-composition transfer -/

/-- Explicit step-independent constant for strong $L^2$ transfer under $\exp$. -/
def eulerMaruyamaExpTransferConst (B₀ M L : ℝ) (T : ℝ≥0) : ℝ :=
  8 * Real.exp (2 * B₀ + (2 * M + 4 * M ^ 2) * (T : ℝ)) *
    Real.sqrt (eulerMaruyamaStrongL4Const M L T)

/-- Function-level unfolding of `eulerMaruyamaExpTransferConst`. -/
theorem eulerMaruyamaExpTransferConst_def :
    eulerMaruyamaExpTransferConst = fun (B₀ M L : ℝ) (T : ℝ≥0) ↦
      8 * Real.exp (2 * B₀ + (2 * M + 4 * M ^ 2) * (T : ℝ)) *
        Real.sqrt (eulerMaruyamaStrongL4Const M L T) := by rfl

/-- Applied unfolding of `eulerMaruyamaExpTransferConst`. -/
@[simp, grind =]
theorem eulerMaruyamaExpTransferConst_apply (B₀ M L : ℝ) (T : ℝ≥0) :
    eulerMaruyamaExpTransferConst B₀ M L T =
      8 * Real.exp (2 * B₀ + (2 * M + 4 * M ^ 2) * (T : ℝ)) *
        Real.sqrt (eulerMaruyamaStrongL4Const M L T) := by rfl

/-- Nonnegativity of `eulerMaruyamaExpTransferConst`. -/
theorem eulerMaruyamaExpTransferConst_nonneg (B₀ M L : ℝ) (T : ℝ≥0) :
    0 ≤ eulerMaruyamaExpTransferConst B₀ M L T := by
  rw [eulerMaruyamaExpTransferConst_apply]; positivity

private lemma abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ (Real.exp u + Real.exp v) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, add_comm, abs_sub_comm u v]; exact this v u (le_of_not_ge huv)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
    abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv),
    show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)])
    (Real.exp_pos v).le).trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos u])
      (sub_nonneg.mpr huv))

private lemma memLp_four_exp_ps_of_mart [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ_mart : Martingale Z 𝒢 P) (hZ_lp2 : ∀ k, MemLp (Z k) 2 P)
    {Y : ℕ → Ω → ℝ} {N : ℕ} (hY_meas : ∀ k ≤ N, AEStronglyMeasurable (Y k) P)
    {B₀ M : ℝ} {T : ℝ≥0} (hZ_sq : ∫ ω, (Z N ω) ^ 2 ∂P ≤ Real.exp (4 * M ^ 2 * (T : ℝ)))
    (hpt : ∀ᵐ ω ∂P, ∀ n ≤ N, Real.exp (2 * Y n ω) ≤
      Real.exp (2 * B₀ + (2 * M + 2 * M ^ 2) * (T : ℝ)) * ‖Z n ω‖) :
    MemLp (fun ω ↦ partialSups (fun n ↦ Real.exp (Y n ω)) N) 4 P ∧
      ∫ ω, (partialSups (fun n ↦ Real.exp (Y n ω)) N) ^ 4 ∂P ≤
        4 * Real.exp (4 * B₀ + (4 * M + 8 * M ^ 2) * (T : ℝ)) := by
  let C_det : ℝ := Real.exp (2 * B₀ + (2 * M + 2 * M ^ 2) * (T : ℝ))
  have hps_Z2_int : Integrable (fun ω ↦ (partialSups (fun k ω' ↦ ‖Z k ω'‖) N ω) ^ 2) P := by
    rw [funext (ps_norm_sq_eq Z N)]
    exact int_ps_nonneg (fun _ _ _ ↦ sq_nonneg _) fun k _ ↦ (hZ_lp2 k).integrable_sq
  let S : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ Real.exp (Y n ω)) N
  have hS_meas := aesm_ps fun k hk ↦ Real.continuous_exp.comp_aestronglyMeasurable (hY_meas k hk)
  have hS4_ae : ∀ᵐ ω ∂P, (S ω) ^ 4 ≤
      C_det ^ 2 * (partialSups (fun k ω' ↦ ‖Z k ω'‖) N ω) ^ 2 := hpt.mono fun ω hω ↦ by
    have hS2 : (S ω) ^ 2 = partialSups (fun n ↦ Real.exp (2 * Y n ω)) N := by
      rw [← ps_comp_mono (fun _ hx _ _ h ↦ pow_le_pow_left₀ hx h 2)
        (fun _ _ ↦ (Real.exp_pos _).le)]
      exact congrArg (fun g ↦ partialSups g N)
        (funext fun _ ↦ by rw [← Real.exp_nat_mul]; congr 1)
    have hle1 : partialSups (fun n ↦ Real.exp (2 * Y n ω)) N ≤
        C_det * partialSups (fun k ω' ↦ ‖Z k ω'‖) N ω := by
      rw [ps_pi]; exact partialSups_le _ N _ fun n hn ↦ (hω n hn).trans
        (mul_le_mul_of_nonneg_left (le_partialSups_of_le (fun k ↦ ‖Z k ω‖) hn) (by positivity))
    have hnn := (Real.exp_pos _).le.trans
      (le_partialSups_of_le (fun n ↦ Real.exp (2 * Y n ω)) (Nat.zero_le N))
    calc (S ω) ^ 4 = (partialSups (fun n ↦ Real.exp (2 * Y n ω)) N) ^ 2 := by rw [← hS2]; ring
      _ ≤ (C_det * partialSups (fun k ω' ↦ ‖Z k ω'‖) N ω) ^ 2 := pow_le_pow_left₀ hnn hle1 2
      _ = C_det ^ 2 * (partialSups (fun k ω' ↦ ‖Z k ω'‖) N ω) ^ 2 := by ring
  have hS4_int : Integrable (fun ω ↦ (S ω) ^ 4) P :=
    (hps_Z2_int.const_mul (C_det ^ 2)).mono' (hS_meas.pow 4)
      (hS4_ae.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hω)
  refine ⟨memLp_four_of_int4 hS_meas hS4_int, (integral_mono_ae hS4_int
    (hps_Z2_int.const_mul (C_det ^ 2)) hS4_ae).trans ?_⟩
  rw [integral_const_mul]
  have hdoob := (hZ_mart.integral_sq_partialSups_norm_le N (hZ_lp2 N)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, sq_abs] using hZ_sq)
      (by positivity : (0 : ℝ) ≤ 4))
  exact (mul_le_mul_of_nonneg_left hdoob (sq_nonneg _)).trans_eq (by
    dsimp [C_det]; rw [← Real.exp_nat_mul, mul_comm _ (4 * _), mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring)

private lemma exp_em_core (hW : IsFilteredPreBrownianReal ℱ W P) {X₀ : Ω → ℝ}
    (hX₀_sm : StronglyMeasurable[ℱ 0] X₀) {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀) {b σ : ℝ → ℝ}
    (hbm : Measurable b) (hσm : Measurable σ) {M : ℝ} (hb_bdd : ∀ x, |b x| ≤ M)
    (hσ_bdd : ∀ x, |σ x| ≤ M) {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    let Xem := eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀
    MemLp (fun ω ↦ partialSups (fun n ↦ Real.exp (Xem n ω)) N) 4 P ∧
      ∫ ω, (partialSups (fun n ↦ Real.exp (Xem n ω)) N) ^ 4 ∂P ≤
        4 * Real.exp (4 * B₀ + (4 * M + 8 * M ^ 2) * (T : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg (b 0)).trans (hb_bdd 0)
  let τ := uniformTimeGrid h; have hτ_mono := monotone_uniformTimeGrid h
  let Xem := eulerMaruyamaGrid b σ τ W X₀
  have hXem_sm := sm_em_grid (hW := hW) hX₀_sm hbm hσm h
  let θ : ℕ → Ω → ℝ := fun j ω ↦ 2 * σ (Xem j ω)
  have hθ_meas : ∀ j, Measurable[ℱ (τ j)] (θ j) :=
    fun j ↦ (measurable_const.mul hσm).comp (hXem_sm j).measurable
  have hθ_bdd : ∀ j, ∀ᵐ ω ∂P, |θ j ω| ≤ 2 * M := fun j ↦ .of_forall fun ω ↦ by
    dsimp [θ]; rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hσ_bdd _) (by positivity)
  have hZ_sq : ∫ ω, (gridExponential τ θ W N ω) ^ 2 ∂P ≤ Real.exp (4 * M ^ 2 * (T : ℝ)) :=
    (hW.integral_sq_gridExponential_le hτ_mono hθ_meas hθ_bdd N).trans (Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left (by simp [τ, hNh] : (τ N : ℝ) - τ 0 ≤ T)
        (by positivity : 0 ≤ 4 * M ^ 2); linarith))
  refine memLp_four_exp_ps_of_mart (hW.martingale_gridExponential hτ_mono hθ_meas hθ_bdd)
    (hW.memLp_two_gridExponential hτ_mono hθ_meas hθ_bdd)
    (fun k _ ↦ ((hXem_sm k).mono (ℱ.le _)).aestronglyMeasurable) hZ_sq
    (.of_forall fun ω n hn ↦ ?_)
  rw [Real.norm_of_nonneg (gridExponential_pos τ θ W n ω).le, gridExponential_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hexp_n : 2 * Xem n ω = 2 * X₀ ω +
      (∑ j ∈ range n, (2 * b (Xem j ω) + 2 * (σ (Xem j ω)) ^ 2) * (h : ℝ)) +
      ∑ j ∈ range n, (θ j ω * (W (τ (j + 1)) ω - W (τ j) ω) -
        (θ j ω) ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2) := by
    dsimp [Xem, θ, τ]; rw [eulerMaruyamaGrid_eq_add_sum]; simp_rw [coe_uniformTimeGrid_succ_sub h]
    rw [add_assoc, ← sum_add_distrib, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  have hsum_le : (∑ j ∈ range n, (2 * b (Xem j ω) + 2 * (σ (Xem j ω)) ^ 2) * (h : ℝ)) ≤
      (2 * M + 2 * M ^ 2) * (T : ℝ) :=
    ((sum_le_sum (g := fun _ ↦ (2 * M + 2 * M ^ 2) * (h : ℝ)) fun j _ ↦
      mul_le_mul_of_nonneg_right (by
        have := (le_abs_self _).trans (hb_bdd (Xem j ω))
        have := sq_abs (σ (Xem j ω)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hσ_bdd (Xem j ω)) 2
        linarith) (NNReal.coe_nonneg h)).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul]; ring)).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (NNReal.coe_nonneg h)).trans hNh)
      (by positivity))
  linarith [hX₀_le ω]

/-- Fourth-moment $L^4(P)$ membership of the running grid maximum of $\exp(X^{\mathrm{EM}}_n)$ on
$[0, T]$. -/
theorem memLp_four_partialSups_exp_eulerMaruyamaGrid (hW : IsFilteredPreBrownianReal ℱ W P)
    {X₀ : Ω → ℝ} (hX₀_sm : StronglyMeasurable[ℱ 0] X₀) {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀)
    {b σ : ℝ → ℝ} (hb_meas : Measurable b) (hσ_meas : Measurable σ)
    {M : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    MemLp (fun ω ↦ partialSups
      (fun n ↦ Real.exp (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω)) N) 4 P :=
  (exp_em_core hW hX₀_sm hX₀_le hb_meas hσ_meas hb_bdd hσ_bdd hNh).1

/-- **Uniform exponential maximal $L^4$ bound** for the Euler–Maruyama grid process
on $[0, T]$. -/
theorem integral_pow_four_partialSups_exp_eulerMaruyamaGrid_le
    (hW : IsFilteredPreBrownianReal ℱ W P) {X₀ : Ω → ℝ} (hX₀_sm : StronglyMeasurable[ℱ 0] X₀)
    {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀) {b σ : ℝ → ℝ} (hb_meas : Measurable b)
    (hσ_meas : Measurable σ) {M : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    ∫ ω, (partialSups
      (fun n ↦ Real.exp (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω)) N) ^ 4 ∂P ≤
      4 * Real.exp (4 * B₀ + (4 * M + 8 * M ^ 2) * (T : ℝ)) :=
  (exp_em_core hW hX₀_sm hX₀_le hb_meas hσ_meas hb_bdd hσ_bdd hNh).2

private lemma exp_ito_grid_core {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀)
    {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    MemLp (fun ω ↦ partialSups (fun n ↦ Real.exp (X (uniformTimeGrid h n) ω)) N) 4 P ∧
      ∫ ω, (partialSups (fun n ↦ Real.exp (X (uniformTimeGrid h n) ω)) N) ^ 4 ∂P ≤
        4 * Real.exp (4 * B₀ + (4 * M + 8 * M ^ 2) * (T : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg (b 0)).trans (hb_bdd 0)
  let τ := uniformTimeGrid h
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * σ (X s ω)
  have hH_pred : IsStronglyPredictable ℱ H := (continuous_const_mul 2).comp_stronglyMeasurable
    hX.brownianIntegrable_diffusion.isStronglyPredictable
  have hH_bdd : ∀ s ω, |H s ω| ≤ 2 * M := fun s ω ↦ by
    dsimp [H]; rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hσ_bdd _) (by positivity)
  have hH_bi := bi_of_bdd (P := P) hH_pred hH_bdd
  let E := hW.stochasticExp H
  obtain ⟨hE_mart, _, hE_sq_le⟩ :=
    hW.martingale_stochasticExp_of_bdd hc hH_pred (by positivity : 0 ≤ 2 * M) hH_bdd
  have hE_lp2 (t : ℝ≥0) : MemLp (E t) 2 P := by
    let H2 : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * H s ω
    have hH2_pred : IsStronglyPredictable ℱ H2 :=
      (continuous_const_mul 2).comp_stronglyMeasurable hH_pred
    have hH2_mart := (hW.martingale_stochasticExp_of_bdd hc hH2_pred (by positivity : 0 ≤ 4 * M)
      fun s ω ↦ by
        dsimp [H2]; rw [abs_mul, abs_of_nonneg (by positivity)]; linarith [hH_bdd s ω]).1
    have hEt_sm : StronglyMeasurable (E t) := (hE_mart.1 t).mono (ℱ.le t)
    refine (memLp_two_iff_integrable_sq hEt_sm.aestronglyMeasurable).mpr
      (((hH2_mart.integrable t).mul_const (Real.exp ((2 * M) ^ 2 * (t : ℝ)))).mono'
        (hEt_sm.pow 2).aestronglyMeasurable
        (((hW.stochasticExp_rpow_indist hc hH_bi.locallyBrownianIntegrable 2).ae_eq_eval t).mono
          fun ω hω ↦ ?_))
    have hqv : itoQuadVar H t ω ≤ (2 * M) ^ 2 * (t : ℝ) := by
      simpa [itoQuadVar_apply] using
        (itoQuadVar_sub_le hH_pred hH_bdd (s := 0) (t := t) zero_le ω).2
    dsimp only [Pi.pow_apply] at hω ⊢
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two (E t ω), hω]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (hW.stochasticExp_nonneg H2 t ω)
  have hae_all : ∀ᵐ ω ∂P, ∀ n ≤ N, Real.exp (2 * X (τ n) ω) ≤
      Real.exp (2 * B₀ + (2 * M + 2 * M ^ 2) * (T : ℝ)) * ‖E (τ (min n N)) ω‖ := by
    rw [ae_all_iff]; intro n; by_cases hn : n ≤ N
    · filter_upwards [hX.ae_eq_decomp (τ n),
        (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval (τ n),
        (hW.itoIntegral_const_mul_indist hc hX.brownianIntegrable_diffusion 2).ae_eq_eval (τ n)]
        with ω hXd hloc hcmul _
      rw [Nat.min_eq_left hn, Real.norm_of_nonneg (hW.stochasticExp_nonneg H (τ n) ω)]
      rw [hW.stochasticExp_apply, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hτn_le : (τ n : ℝ) ≤ (T : ℝ) := by
        simpa [τ] using
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (NNReal.coe_nonneg h)).trans hNh
      have hb_int_le : ∫ s, b (X s ω) ∂(timeMeasure (τ n)) ≤ M * (T : ℝ) := by
        rw [tm_eq]; have h1 := (le_abs_self _).trans (abs_setInt_Ioc_le
          hX.brownianIntegrable_drift.isStronglyPredictable
          (fun _ _ ↦ hb_bdd _) (s := 0) (t := τ n) zero_le ω)
        rw [NNReal.coe_zero, sub_zero] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hτn_le hM)
      have hqv_le : itoQuadVar H (τ n) ω ≤ 4 * M ^ 2 * (T : ℝ) := by
        have h1 : itoQuadVar H (τ n) ω ≤ (2 * M) ^ 2 * (τ n : ℝ) := by
          simpa [itoQuadVar_apply] using
            (itoQuadVar_sub_le hH_pred hH_bdd (s := 0) (t := τ n) zero_le ω).2
        have := mul_le_mul_of_nonneg_left hτn_le (by positivity : 0 ≤ 4 * M ^ 2); linarith
      have hloc' : hW.localItoIntegral H (τ n) ω =
          2 * hW.itoIntegral (fun s ω' ↦ σ (X s ω')) (τ n) ω := hloc.trans hcmul
      linarith [hX₀_le ω]
    · exact .of_forall fun _ hle ↦ (hn hle).elim
  have hEm_sq : ∫ ω, (E (τ (min N N)) ω) ^ 2 ∂P ≤ Real.exp (4 * M ^ 2 * (T : ℝ)) := by
    simpa only [min_self] using (hE_sq_le (τ N)).trans (Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left (by simp [τ, hNh] : (τ N : ℝ) ≤ T)
        (by positivity : 0 ≤ 4 * M ^ 2); linarith))
  exact memLp_four_exp_ps_of_mart (mart_grid_min hE_mart h N) (fun k ↦ hE_lp2 (τ (min k N)))
    (fun k _ ↦ ((hX.stronglyAdapted (τ k)).mono (ℱ.le _)).aestronglyMeasurable) hEm_sq hae_all

/-- Fourth-moment $L^4(P)$ membership of the running grid maximum of $\exp(X_{\tau_n})$ for an
autonomous `IsBrownianItoProcess` on $[0, T]$. -/
theorem memLp_four_partialSups_exp_isBrownianItoProcess_grid
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀) {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    MemLp (fun ω ↦ partialSups (fun n ↦ Real.exp (X (uniformTimeGrid h n) ω)) N) 4 P :=
  (exp_ito_grid_core hc hX₀_le hX hb_bdd hσ_bdd hNh).1

/-- **Uniform exponential maximal $L^4$ bound** for an autonomous `IsBrownianItoProcess` sampled
on `uniformTimeGrid h` over $[0, T]$. -/
theorem integral_pow_four_partialSups_exp_isBrownianItoProcess_grid_le
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀) {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    ∫ ω, (partialSups (fun n ↦ Real.exp (X (uniformTimeGrid h n) ω)) N) ^ 4 ∂P ≤
      4 * Real.exp (4 * B₀ + (4 * M + 8 * M ^ 2) * (T : ℝ)) :=
  (exp_ito_grid_core hc hX₀_le hX hb_bdd hσ_bdd hNh).2

private lemma exp_transfer_core {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {X₀ : Ω → ℝ} {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀)
    {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    let Xem := eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀
    Integrable (fun ω ↦ partialSups
      (fun n ↦ (Real.exp (Xem n ω) - Real.exp (X (uniformTimeGrid h n) ω)) ^ 2) N) P ∧
      ∫ ω, partialSups
        (fun n ↦ (Real.exp (Xem n ω) - Real.exp (X (uniformTimeGrid h n) ω)) ^ 2) N ∂P ≤
        eulerMaruyamaExpTransferConst B₀ M L T * (h : ℝ) := by
  have hbm := (lip_cont hb_lip).measurable; have hσm := (lip_cont hσ_lip).measurable
  let τ := uniformTimeGrid h; let Xem := eulerMaruyamaGrid b σ τ W X₀
  obtain ⟨hSem_lp4, hSem_le⟩ :=
    exp_em_core hW hX.stronglyMeasurable_init hX₀_le hbm hσm hb_bdd hσ_bdd hNh
  obtain ⟨hSX_lp4, hSX_le⟩ := exp_ito_grid_core hc hX₀_le hX hb_bdd hσ_bdd hNh
  have hE4_int := integrable_partialSups_pow_four_eulerMaruyamaGrid_sub hc hX hb_bdd hσ_bdd hb_lip
    hσ_lip hNh
  have hE4_le := integral_partialSups_pow_four_eulerMaruyamaGrid_sub_le hc hX hb_bdd hσ_bdd hb_lip
    hσ_lip hNh
  let Sem : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ Real.exp (Xem n ω)) N
  let SX : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ Real.exp (X (τ n) ω)) N
  let E4 : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ (Xem n ω - X (τ n) ω) ^ 4) N
  let F : Ω → ℝ := fun ω ↦ (Sem ω + SX ω) ^ 2; let G : Ω → ℝ := fun ω ↦ Real.sqrt (E4 ω)
  have hSem4 := int4_of_memLp hSem_lp4; have hSX4 := int4_of_memLp hSX_lp4
  have hF_lp := memLp_two_sq_of_four (hSem_lp4.add hSX_lp4)
  have hG2_eq : (fun ω ↦ (G ω) ^ 2) = E4 :=
    funext fun ω ↦ Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ (Xem 0 ω - X (τ 0) ω) ^ 4).trans
      (le_partialSups_of_le (fun n ↦ (Xem n ω - X (τ n) ω) ^ 4) (Nat.zero_le N)))
  have hG_lp := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hE4_int.aestronglyMeasurable)).mpr
    (hG2_eq ▸ hE4_int)
  let A : ℝ := 8 * Real.exp (2 * B₀ + (2 * M + 4 * M ^ 2) * (T : ℝ))
  let B : ℝ := Real.sqrt (eulerMaruyamaStrongL4Const M L T) * (h : ℝ)
  have hF2_le : ∫ ω, (F ω) ^ 2 ∂P ≤ A ^ 2 := by
    refine (integral_mono hF_lp.integrable_sq ((hSem4.const_mul 8).add (hSX4.const_mul 8))
      fun ω ↦ by
        change ((Sem ω + SX ω) ^ 2) ^ 2 ≤ _
        rw [show ((Sem ω + SX ω) ^ 2) ^ 2 = (Sem ω + SX ω) ^ 4 by ring]
        exact add_pow_four_le (Sem ω) (SX ω)).trans ?_
    simp only [Pi.add_apply]; rw [integral_add (hSem4.const_mul 8) (hSX4.const_mul 8),
      integral_const_mul, integral_const_mul]
    have hA2 : A ^ 2 = 64 * Real.exp (4 * B₀ + (4 * M + 8 * M ^ 2) * (T : ℝ)) := by
      dsimp [A]; rw [mul_pow, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * (2 * B₀ + (2 * M + 4 * M ^ 2) * (T : ℝ)) =
        4 * B₀ + (4 * M + 8 * M ^ 2) * (T : ℝ) by push_cast; ring]; norm_num
    linarith
  have hG2_le : ∫ ω, (G ω) ^ 2 ∂P ≤ B ^ 2 := by
    rw [hG2_eq]; exact hE4_le.trans_eq (by
      dsimp [B]; rw [mul_pow, Real.sq_sqrt (eulerMaruyamaStrongL4Const_nonneg M L T)])
  obtain ⟨hFG_int, hFG_le⟩ := int_mul_le_sq hF_lp hG_lp (by dsimp [A]; positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (NNReal.coe_nonneg h)) hF2_le hG2_le
  have hpt_dom : ∀ ω, partialSups
      (fun n ↦ (Real.exp (Xem n ω) - Real.exp (X (τ n) ω)) ^ 2) N ≤ F ω * G ω := fun ω ↦
    partialSups_le _ N _ fun n hn ↦ by
      have hmvt := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_exp_le (Xem n ω) (X (τ n) ω)) 2
      rw [sq_abs, mul_pow, sq_abs] at hmvt
      have hsum_le := add_le_add (le_partialSups_of_le (fun j ↦ Real.exp (Xem j ω)) hn)
        (le_partialSups_of_le (fun j ↦ Real.exp (X (τ j) ω)) hn)
      have herr_sq : (Xem n ω - X (τ n) ω) ^ 2 ≤ G ω := by
        rw [← Real.sqrt_sq (sq_nonneg _)]; refine Real.sqrt_le_sqrt ?_
        rw [show ((Xem n ω - X (τ n) ω) ^ 2) ^ 2 = (Xem n ω - X (τ n) ω) ^ 4 by ring]
        exact le_partialSups_of_le (fun j ↦ (Xem j ω - X (τ j) ω) ^ 4) hn
      exact hmvt.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hsum_le 2)
        herr_sq (sq_nonneg _) (sq_nonneg _))
  have hps_int : Integrable (fun ω ↦ partialSups
      (fun n ↦ (Real.exp (Xem n ω) - Real.exp (X (τ n) ω)) ^ 2) N) P :=
    hFG_int.mono' (aesm_ps fun k _ ↦ ((Real.continuous_exp.comp_stronglyMeasurable
      ((sm_em_grid (hW := hW) hX.stronglyMeasurable_init hbm hσm h k).mono (ℱ.le _))).sub
      (Real.continuous_exp.comp_stronglyMeasurable
        ((hX.stronglyAdapted (τ k)).mono (ℱ.le _)))).pow 2 |>.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ((sq_nonneg _).trans (le_partialSups_of_le
          (fun n ↦ (Real.exp (Xem n ω) - Real.exp (X (τ n) ω)) ^ 2) (Nat.zero_le N)))]
        exact hpt_dom ω)
  refine ⟨hps_int, (integral_mono hps_int hFG_int hpt_dom).trans (hFG_le.trans_eq ?_)⟩
  dsimp [A, B]; rw [eulerMaruyamaExpTransferConst_apply]; ring

/-- Integrability of the uniform-in-grid squared exponential Euler–Maruyama error on $[0, T]$. -/
theorem integrable_partialSups_sq_exp_eulerMaruyamaGrid_sub
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀) {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    Integrable (fun ω ↦ partialSups
      (fun n ↦ (Real.exp (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω) -
        Real.exp (X (uniformTimeGrid h n) ω)) ^ 2) N) P :=
  (exp_transfer_core hc hX₀_le hX hb_bdd hσ_bdd hb_lip hσ_lip hNh).1

/-- **Uniform-in-time strong order-$1/2$ exponential transfer**:
$\mathbb{E}[\max_{n \le N} (\exp(X^{\mathrm{EM}}_n) - \exp(X_{\tau_n}))^2] \le C_{\exp} \cdot h$
whenever $X_0 \le B_0$ and $N \cdot h \le T$. -/
theorem integral_partialSups_sq_exp_eulerMaruyamaGrid_sub_le
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {B₀ : ℝ} (hX₀_le : ∀ ω, X₀ ω ≤ B₀) {b σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun s ω ↦ b (X s ω)) (fun s ω ↦ σ (X s ω)) X)
    {M L : ℝ} (hb_bdd : ∀ x, |b x| ≤ M) (hσ_bdd : ∀ x, |σ x| ≤ M)
    (hb_lip : ∀ x y, |b x - b y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    ∫ ω, partialSups
      (fun n ↦ (Real.exp (eulerMaruyamaGrid b σ (uniformTimeGrid h) W X₀ n ω) -
        Real.exp (X (uniformTimeGrid h n) ω)) ^ 2) N ∂P ≤
      eulerMaruyamaExpTransferConst B₀ M L T * (h : ℝ) :=
  (exp_transfer_core hc hX₀_le hX hb_bdd hσ_bdd hb_lip hσ_lip hNh).2

/-! ### Non-vacuity and $\Theta(h)$ strong-rate sharpness witnesses -/

/-- **Two-sided $\Theta(h)$ strong-error witness**: there exist a nontrivial continuous filtered
Wiener space, a bounded globally Lipschitz state-dependent volatility $\sigma$, a positive horizon
$T > 0$, an autonomous SDE solution $X$, and explicit positive constants $0 < c_1 \le c_2$ such
that for every $N \ge 1$ and step $h = T / N$,
$c_1 h \le \mathbb{E}[(X^{\mathrm{EM}}_N - X_T)^2] \le
  \mathbb{E}[\max_{n \le N} (X^{\mathrm{EM}}_n - X_{\tau_n})^2] \le c_2 h$. -/
theorem exists_eulerMaruyamaGrid_strong_error_theta_step :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (σ : ℝ → ℝ) (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (c₁ c₂ : ℝ),
      Nontrivial Ω ∧ 0 < T ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ x, |σ x| ≤ 3) ∧ (∀ x y, |σ x - σ y| ≤ |x - y|) ∧
      IsBrownianItoProcess hW 0 (fun _ _ ↦ 0) (fun s ω ↦ σ (X s ω)) X ∧
      ∀ N : ℕ, 1 ≤ N →
        let h : ℝ≥0 := T / N
        c₁ * (h : ℝ) ≤
          ∫ ω, (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 N ω - X T ω) ^ 2 ∂P ∧
        ∫ ω, (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 N ω - X T ω) ^ 2 ∂P ≤
          ∫ ω, partialSups
            (fun n ↦ (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 n ω -
              X (uniformTimeGrid h n) ω) ^ 2) N ∂P ∧
        ∫ ω, partialSups
          (fun n ↦ (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 n ω -
            X (uniformTimeGrid h n) ω) ^ 2) N ∂P ≤ c₂ * (h : ℝ) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, _, hnt, hcW, _, _⟩ := exists_nontrivial_isBrownianItoProcess
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  let σ : ℝ → ℝ := fun x ↦ 2 + max (-1) (min 1 x)
  have hσ_ge : ∀ x, 1 ≤ σ x := fun x ↦ by dsimp [σ]; linarith [le_max_left (-1) (min 1 x)]
  have hσ_bdd : ∀ x, |σ x| ≤ 3 := fun x ↦ by
    rw [abs_of_nonneg (by linarith [hσ_ge x])]; dsimp [σ]
    linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 x)]
  have hσ_lip1 : ∀ x y, |σ x - σ y| ≤ 1 * |x - y| := fun x y ↦ by
    have hh (u v : ℝ) : max (-1) (min 1 u) - max (-1) (min 1 v) ≤ |u - v| :=
      sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (-1) (min 1 v), abs_nonneg (u - v)])
        (by have hm : min 1 u ≤ min 1 v + |u - v| := by
              by_cases hv : 1 ≤ v
              · rw [min_eq_left hv]; linarith [min_le_left 1 u, abs_nonneg (u - v)]
              · rw [min_eq_right (le_of_not_ge hv)]
                linarith [min_le_right 1 u, le_abs_self (u - v)]
            linarith [le_max_right (-1) (min 1 v)]))
    rw [one_mul, show σ x - σ y = max (-1) (min 1 x) - max (-1) (min 1 y) by dsimp [σ]; ring,
      abs_le]
    exact ⟨by linarith [hh y x, abs_sub_comm x y], hh x y⟩
  have hb_bdd : ∀ _ : ℝ, |(0 : ℝ)| ≤ 3 := fun _ ↦ by norm_num
  have hb_lip1 : ∀ x y : ℝ, |(0 : ℝ) - 0| ≤ 1 * |x - y| := fun _ _ ↦ by simp
  obtain ⟨X, hX⟩ := exists_isBrownianItoProcess_of_lipschitz_bdd hW hc stronglyMeasurable_zero
    MemLp.zero hb_bdd hσ_bdd hb_lip1 hσ_lip1
  let T : ℝ≥0 := 1 / 1000000
  have hT_coe : (T : ℝ) = 1 / 1000000 := by simp [T]
  have hT_pos : 0 < T := by rw [← NNReal.coe_pos, hT_coe]; norm_num
  let c₁ : ℝ := (T : ℝ) / 5; let c₂ : ℝ := eulerMaruyamaStrongL2Const 3 1 T
  have hc₂_le : c₂ ≤ 1 / 40 := by
    dsimp [c₂]; rw [eulerMaruyamaStrongL2Const_apply, hT_coe]
    let e : ℝ := (4 * (1 / 1000000) + 16) * 1 ^ 2 * (1 / 1000000)
    have he2 := mul_le_mul_of_nonneg_right ((by dsimp [e]; norm_num : (1 / 2 : ℝ) ≤ -e + 1).trans
      (Real.add_one_le_exp (-e))) (by positivity : 0 ≤ 2 * Real.exp e)
    rw [show Real.exp (-e) * (2 * Real.exp e) = 2 * Real.exp (-e + e) by rw [Real.exp_add]; ring,
      neg_add_cancel, Real.exp_zero, mul_one, ← mul_assoc,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at he2
    have hmul := mul_le_mul_of_nonneg_left he2 (by norm_num : (0 : ℝ) ≤
      (8 * (1 / 1000000) + 32) * 1 ^ 2 * 3 ^ 2 * (1 / 1000000) * (1 / 1000000 + 1))
    dsimp [e] at hmul; linarith
  have hstep_main : ∀ N : ℕ, 1 ≤ N →
      let h : ℝ≥0 := T / N
      c₁ * (h : ℝ) ≤
        ∫ ω, (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 N ω - X T ω) ^ 2 ∂P ∧
      ∫ ω, (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 N ω - X T ω) ^ 2 ∂P ≤
        ∫ ω, partialSups (fun n ↦ (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 n ω -
          X (uniformTimeGrid h n) ω) ^ 2) N ∂P ∧
      ∫ ω, partialSups (fun n ↦ (eulerMaruyamaGrid (fun _ ↦ 0) σ (uniformTimeGrid h) W 0 n ω -
        X (uniformTimeGrid h n) ω) ^ 2) N ∂P ≤ c₂ * (h : ℝ) := by
    intro N hN h
    let τ := uniformTimeGrid h; have hτ_mono := monotone_uniformTimeGrid h
    have hτN : τ N = T := by
      dsimp [τ, h]; rw [uniformTimeGrid_eq_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hNh_eq : (N : ℝ) * (h : ℝ) = (T : ℝ) := by
      dsimp [h]; rw [NNReal.coe_div, NNReal.coe_natCast,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hh_pos : 0 < (h : ℝ) := NNReal.coe_pos.mpr (div_pos hT_pos (Nat.cast_pos.mpr hN))
    let Xem := eulerMaruyamaGrid (fun _ ↦ 0) σ τ W 0
    have hps_int := integrable_partialSups_sq_eulerMaruyamaGrid_sub hc hX hb_bdd hσ_bdd hb_lip1
      hσ_lip1 hNh_eq.le
    have hup := integral_partialSups_sq_eulerMaruyamaGrid_div_sub_le hc hX hb_bdd hσ_bdd hb_lip1
      hσ_lip1 T hN
    have hσc : Continuous σ :=
      continuous_const.add (continuous_const.max (continuous_const.min continuous_id))
    obtain ⟨_, hGtil_bi, _, _, hErr_ae⟩ :=
      em_grid_err_ae hc hX continuous_const hσc hb_bdd hσ_bdd h N
    let Gtil := simpleHolding τ N (fun k ω ↦ σ (Xem k ω)) - fun s ω ↦ σ (X s ω)
    have hEnd_ae : (fun ω ↦ Xem N ω - X T ω) =ᵐ[P] hW.itoIntegral Gtil T :=
      (hErr_ae N le_rfl).mono fun ω hω ↦ by
        let B0 : ℝ≥0 → Ω → ℝ := simpleHolding τ N (fun _ _ ↦ (0 : ℝ)) - fun _ _ ↦ (0 : ℝ)
        have h0 : ∀ s : ℝ≥0, B0 s ω = 0 := fun s ↦ by
          change simpleHolding τ N (0 : ℕ → Ω → ℝ) s ω - 0 = 0
          rw [simpleHolding_zero, sub_zero]
        have h1 : Xem N ω - X (τ N) ω =
            (∫ s, B0 s ω ∂(timeMeasure (τ N))) + hW.itoIntegral Gtil (τ N) ω := hω
        simp_rw [h0, integral_zero, zero_add] at h1; rwa [← hτN]
    have hEnd_sq_ae :
        (fun ω ↦ (Xem N ω - X T ω) ^ 2) =ᵐ[P] fun ω ↦ (hW.itoIntegral Gtil T ω) ^ 2 :=
      hEnd_ae.mono fun _ hω ↦ congrArg (· ^ 2) hω
    have hmid : ∫ ω, (Xem N ω - X T ω) ^ 2 ∂P ≤
        ∫ ω, partialSups (fun n ↦ (Xem n ω - X (τ n) ω) ^ 2) N ∂P :=
      integral_mono ((hW.memLp_itoIntegral hc hGtil_bi T).integrable_sq.congr hEnd_sq_ae.symm)
        hps_int fun ω ↦ by
          simpa [hτN] using le_partialSups_of_le (fun n ↦ (Xem n ω - X (τ n) ω) ^ 2) (le_refl N)
    refine ⟨?_, hmid, hup⟩
    have hG2_int : Integrable (fun p : ℝ≥0 × Ω ↦ (Gtil p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      (hGtil_bi.memLp_timeMeasure T).integrable_sq
    have hG2_left : Integrable (fun s ↦ ∫ ω, (Gtil s ω) ^ 2 ∂P) (timeMeasure (τ N)) := by
      rw [hτN]; exact hG2_int.integral_prod_left
    rw [integral_congr_ae hEnd_sq_ae,
      hW.integral_sq_itoIntegral hc (hGtil_bi : BrownianIntegrable ℱ P Gtil) T,
      integral_prod _ hG2_int, ← hτN, int_tm_grid_sum h N hG2_left]
    have hXr4 (r : ℝ≥0) (hr : r ≤ T) :
        Integrable (fun ω ↦ (X r ω) ^ 4) P ∧ ∫ ω, (X r ω) ^ 4 ∂P ≤ 46656 * (T : ℝ) ^ 2 := by
      have hX0 : (fun ω ↦ (X r ω - X 0 ω) ^ 4) =ᵐ[P] fun ω ↦ (X r ω) ^ 4 :=
        (hX.zero_ae_eq hc).mono fun _ h0 ↦ by simp [h0]
      have hle4 := integral_pow_four_sub_isBrownianItoProcess_le_of_bdd hc hX hb_bdd hσ_bdd
        (s := 0) (t := r) zero_le
      rw [integral_congr_ae hX0] at hle4; simp only [NNReal.coe_zero, sub_zero] at hle4
      have hr_le : (r : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hr
      have hr2 : (r : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (NNReal.coe_nonneg r) hr_le 2
      have hT1 : (T : ℝ) ≤ 1 := by rw [hT_coe]; norm_num
      have hr1 : (r : ℝ) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (NNReal.coe_nonneg r) (hr_le.trans hT1) 2
      have hr4 : (r : ℝ) ^ 4 ≤ (T : ℝ) ^ 2 := by nlinarith [sq_nonneg (r : ℝ)]
      exact ⟨(int4_of_memLp (memLp_four_sub_isBrownianItoProcess_of_bdd hc hX hb_bdd hσ_bdd
        (s := 0) (t := r) zero_le)).congr hX0, by nlinarith⟩
    have hclamp_sq (u v : ℝ) : (u - v) ^ 2 ≤ (σ u - σ v) ^ 2 + (u - v) ^ 2 * (u ^ 2 + v ^ 2) := by
      by_cases huv : |u| ≤ 1 ∧ |v| ≤ 1
      · obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ := abs_le.mp huv.1, abs_le.mp huv.2
        have hsu : σ u = 2 + u := by dsimp [σ]; rw [min_eq_right hu2, max_eq_right hu1]
        have hsv : σ v = 2 + v := by dsimp [σ]; rw [min_eq_right hv2, max_eq_right hv1]
        rw [hsu, hsv]; nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
      · have h1 : 1 ≤ u ^ 2 + v ^ 2 := by
          rcases not_and_or.mp huv with hu | hv
          · have := sq_abs u ▸ pow_le_pow_left₀ zero_le_one (lt_of_not_ge hu).le 2
            linarith [sq_nonneg v]
          · have := sq_abs v ▸ pow_le_pow_left₀ zero_le_one (lt_of_not_ge hv).le 2
            linarith [sq_nonneg u]
        nlinarith [sq_nonneg (σ u - σ v), mul_le_mul_of_nonneg_left h1 (sq_nonneg (u - v))]
    have hXem_sm : ∀ j, StronglyMeasurable[ℱ (τ j)] (Xem j) := fun j ↦
      stronglyMeasurable_eulerMaruyamaGrid measurable_const hσc.measurable
        (hτ_mono.monotoneOn _) hW.adapted
        (by rw [show τ 0 = 0 from uniformTimeGrid_zero h]; exact stronglyMeasurable_zero) le_rfl
    have hslice_lb (k : ℕ) (hk : k < N) (s : ℝ≥0) (hs : s ∈ Ioc (τ k) (τ (k + 1))) :
        (9 / 20 : ℝ) * ((s : ℝ) - τ k) - (1 / 40 : ℝ) * (h : ℝ) ≤ ∫ ω, (Gtil s ω) ^ 2 ∂P := by
      have hsT : s ≤ T := hs.2.trans ((hτ_mono (Nat.succ_le_of_lt hk)).trans_eq hτN)
      have hτkT : τ k ≤ T := hs.1.le.trans hsT; let dt : ℝ := (s : ℝ) - τ k
      have hdt_pos : 0 < dt := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs.1)
      have hdt_le_T : dt ≤ (T : ℝ) := by
        linarith [NNReal.coe_le_coe.mpr hsT, NNReal.coe_nonneg (τ k)]
      have hXsub_sq_ge : dt ≤ ∫ ω, (X s ω - X (τ k) ω) ^ 2 ∂P := by
        have hGt : Integrable (fun p : ℝ≥0 × Ω ↦ (σ (X p.1 p.2)) ^ 2) ((timeMeasure s).prod P) :=
          (hX.brownianIntegrable_diffusion.memLp_timeMeasure s).integrable_sq
        have hGs : Integrable (fun p : ℝ≥0 × Ω ↦ (σ (X p.1 p.2)) ^ 2)
            ((timeMeasure (τ k)).prod P) :=
          (hX.brownianIntegrable_diffusion.memLp_timeMeasure (τ k)).integrable_sq
        rw [integral_congr_ae ((hX.sub_ae_eq hs.1.le).mono fun ω hω ↦
            show (X s ω - X (τ k) ω) ^ 2 = (hW.itoIntegral (fun s ω ↦ σ (X s ω)) s ω -
              hW.itoIntegral (fun s ω ↦ σ (X s ω)) (τ k) ω) ^ 2 by
              dsimp only [Pi.sub_apply] at hω; rw [hω, integral_zero, zero_add]),
          hW.integral_sq_itoIntegral_sub hc hX.brownianIntegrable_diffusion hs.1.le,
          integral_prod_symm _ hGt, integral_prod_symm _ hGs,
          ← integral_sub hGt.integral_prod_right hGs.integral_prod_right]
        refine (by simp [dt] : dt ≤ ∫ _ : Ω, dt ∂P).trans (integral_mono (integrable_const dt)
          (hGt.integral_prod_right.sub hGs.integral_prod_right) fun ω ↦ ?_)
        simp only [tm_eq]
        have hint0 := intOn_Ioc_bdd (H := fun u ω' ↦ (σ (X u ω')) ^ 2)
          ((continuous_pow 2).comp_stronglyMeasurable
            hX.brownianIntegrable_diffusion.isStronglyPredictable)
          (fun _ _ ↦ (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hσ_bdd _) 2)) 0 s ω
        rw [← Ioc_union_Ioc_eq_Ioc zero_le hs.1.le, setIntegral_union (disjoint_left.mpr fun _
            (h1 : _ ∈ Ioc 0 (τ k)) (h2 : _ ∈ Ioc (τ k) s) ↦ h1.2.not_gt h2.1) measurableSet_Ioc
          (hint0.mono_set (Ioc_subset_Ioc_right hs.1.le))
          (hint0.mono_set (Ioc_subset_Ioc zero_le le_rfl)), add_sub_cancel_left]
        have h1_on : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Ioc (τ k) s) nnvolume := by
          rw [IntegrableOn, ← tm_restrict (u := s) le_rfl]; exact integrable_const 1
        refine (by rw [setIntegral_const, smul_eq_mul, mul_one, nnvol_Ioc hs.1.le] :
          dt = ∫ _ in Ioc (τ k) s, (1 : ℝ) ∂nnvolume) ▸
          setIntegral_mono_on h1_on (hint0.mono_set (Ioc_subset_Ioc zero_le le_rfl))
            measurableSet_Ioc fun u _ ↦ by nlinarith [hσ_ge (X u ω)]
      let Z : Ω → ℝ := fun ω ↦ (X s ω - X (τ k) ω) ^ 2
      let Y : Ω → ℝ := fun ω ↦ (X s ω) ^ 2 + (X (τ k) ω) ^ 2
      have hY_lp : MemLp Y 2 P := (memLp_two_sq_of_four (memLp_four_of_int4
        (hX.memLp hc s).aestronglyMeasurable (hXr4 s hsT).1)).add
        (memLp_two_sq_of_four (memLp_four_of_int4 (hX.memLp hc (τ k)).aestronglyMeasurable
          (hXr4 (τ k) hτkT).1))
      have hZ2_le : ∫ ω, (Z ω) ^ 2 ∂P ≤ (216 * dt) ^ 2 := by
        rw [show (fun ω ↦ (Z ω) ^ 2) = fun ω ↦ (X s ω - X (τ k) ω) ^ 4 by ext; dsimp [Z]; ring]
        have hm4 :=
          integral_pow_four_sub_isBrownianItoProcess_le_of_bdd hc hX hb_bdd hσ_bdd hs.1.le
        have hdt4 : dt ^ 4 ≤ dt ^ 2 := by
          nlinarith [sq_nonneg dt, pow_le_pow_left₀ hdt_pos.le
            (hdt_le_T.trans (by rw [hT_coe]; norm_num : (T : ℝ) ≤ 1)) 2]
        dsimp [dt] at hdt4 ⊢; linarith
      have hY2_le : ∫ ω, (Y ω) ^ 2 ∂P ≤ (432 * (T : ℝ)) ^ 2 := by
        refine (integral_mono hY_lp.integrable_sq (((hXr4 s hsT).1.const_mul 2).add
          ((hXr4 (τ k) hτkT).1.const_mul 2)) fun ω ↦ by
            dsimp [Y]; nlinarith [sq_nonneg ((X s ω) ^ 2 - (X (τ k) ω) ^ 2)]).trans ?_
        simp only [Pi.add_apply]; rw [integral_add ((hXr4 s hsT).1.const_mul 2)
          ((hXr4 (τ k) hτkT).1.const_mul 2), integral_const_mul, integral_const_mul]
        linarith [(hXr4 s hsT).2, (hXr4 (τ k) hτkT).2,
          show (432 * (T : ℝ)) ^ 2 = 186624 * (T : ℝ) ^ 2 by ring]
      obtain ⟨hZY_int, hZY_le⟩ := int_mul_le_sq (memLp_two_sq_of_four
        (memLp_four_sub_isBrownianItoProcess_of_bdd hc hX hb_bdd hσ_bdd hs.1.le))
        hY_lp (by positivity) (by positivity) hZ2_le hY2_le
      have hσX_int : Integrable (fun ω ↦ (σ (X s ω) - σ (X (τ k) ω)) ^ 2) P :=
        int_pow_bdd P (((hσc.comp_stronglyMeasurable ((hX.stronglyAdapted s).mono (ℱ.le s))).sub
          (hσc.comp_stronglyMeasurable ((hX.stronglyAdapted (τ k)).mono
            (ℱ.le (τ k))))).aestronglyMeasurable) 2 (B := 6) fun ω ↦
            (abs_sub _ _).trans (by linarith [hσ_bdd (X s ω), hσ_bdd (X (τ k) ω)])
      have hσX_lb : (9 / 10 : ℝ) * dt ≤ ∫ ω, (σ (X s ω) - σ (X (τ k) ω)) ^ 2 ∂P := by
        have h1 := integral_mono ((hX.memLp hc s).sub (hX.memLp hc (τ k))).integrable_sq
          (hσX_int.add hZY_int) fun ω ↦ hclamp_sq (X s ω) (X (τ k) ω)
        simp only [Pi.add_apply, Pi.sub_apply] at h1; rw [integral_add hσX_int hZY_int] at h1
        rw [hT_coe] at hZY_le; linarith
      have hσem_err_int : Integrable (fun ω ↦ (σ (Xem k ω) - σ (X (τ k) ω)) ^ 2) P :=
        int_pow_bdd P (((hσc.comp_stronglyMeasurable (hXem_sm k)).mono (ℱ.le _) |>.sub
          (hσc.comp_stronglyMeasurable ((hX.stronglyAdapted (τ k)).mono
            (ℱ.le (τ k))))).aestronglyMeasurable) 2 (B := 6) fun ω ↦
            (abs_sub _ _).trans (by linarith [hσ_bdd (Xem k ω), hσ_bdd (X (τ k) ω)])
      have hσem_err_le : ∫ ω, (σ (Xem k ω) - σ (X (τ k) ω)) ^ 2 ∂P ≤ (1 / 40 : ℝ) * (h : ℝ) := by
        have hErrk_int : Integrable (fun ω ↦ (Xem k ω - X (τ k) ω) ^ 2) P :=
          hps_int.mono' ((((hXem_sm k).mono (ℱ.le _)).sub
            ((hX.stronglyAdapted (τ k)).mono (ℱ.le _))).pow 2).aestronglyMeasurable
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact le_partialSups_of_le (fun n ↦ (Xem n ω - X (τ n) ω) ^ 2) hk.le)
        refine ((integral_mono hσem_err_int hErrk_int fun ω ↦ by
          simpa only [one_mul, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (hσ_lip1 (Xem k ω) (X (τ k) ω)) 2).trans ((integral_mono hErrk_int hps_int fun ω ↦
          le_partialSups_of_le (fun n ↦ (Xem n ω - X (τ n) ω) ^ 2) hk.le).trans hup)).trans
          (mul_le_mul_of_nonneg_right hc₂_le hh_pos.le)
      have hGs_int : Integrable (fun ω ↦ (Gtil s ω) ^ 2) P :=
        int_pow_bdd P ((hGtil_bi.isStronglyPredictable.stronglyAdapted s).mono
          (ℱ.le s)).aestronglyMeasurable 2 (B := 6) fun ω ↦ by
            change |simpleHolding τ N (fun k ω' ↦ σ (Xem k ω')) s ω - σ (X s ω)| ≤ 6
            rw [simpleHolding_of_mem_Ioc (hτ_mono.monotoneOn _) hk hs]
            exact (abs_sub _ _).trans (by linarith [hσ_bdd (Xem k ω), hσ_bdd (X s ω)])
      have hint_tri := integral_mono ((hσX_int.const_mul (1 / 2)).sub hσem_err_int) hGs_int
        fun ω ↦ by
          change (1 / 2 : ℝ) * (σ (X s ω) - σ (X (τ k) ω)) ^ 2 -
            (σ (Xem k ω) - σ (X (τ k) ω)) ^ 2 ≤ (Gtil s ω) ^ 2
          rw [show Gtil s ω = σ (Xem k ω) - σ (X s ω) by
            change simpleHolding τ N (fun k ω' ↦ σ (Xem k ω')) s ω - σ (X s ω) = _
            rw [simpleHolding_of_mem_Ioc (hτ_mono.monotoneOn _) hk hs]]
          nlinarith [sq_nonneg ((σ (X s ω) - σ (X (τ k) ω)) - 2 * (σ (Xem k ω) - σ (X (τ k) ω)))]
      simp only [Pi.sub_apply] at hint_tri
      rw [integral_sub (hσX_int.const_mul (1 / 2)) hσem_err_int, integral_const_mul] at hint_tri
      linarith
    have hs_int (u : ℝ≥0) : IntegrableOn (fun s : ℝ≥0 ↦ (s : ℝ)) (Ioc 0 u) nnvolume := by
      rw [IntegrableOn, ← tm_eq]
      refine Integrable.of_bound measurable_coe_nnreal_real.aestronglyMeasurable (u : ℝ) ?_
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg s)] using hs.2
    have hint_lin (k : ℕ) :
        IntegrableOn (fun s : ℝ≥0 ↦ (9 / 20 : ℝ) * ((s : ℝ) - τ k) - (1 / 40 : ℝ) * (h : ℝ))
          (Ioc (τ k) (τ (k + 1))) nnvolume ∧
        ∫ s in Ioc (τ k) (τ (k + 1)), ((9 / 20 : ℝ) * ((s : ℝ) - τ k) - (1 / 40 : ℝ) * (h : ℝ))
          ∂nnvolume = (1 / 5 : ℝ) * (h : ℝ) ^ 2 := by
      have hs_sub : IntegrableOn (fun s : ℝ≥0 ↦ (s : ℝ)) (Ioc (τ k) (τ (k + 1))) nnvolume :=
        (hs_int (τ (k + 1))).mono_set (Ioc_subset_Ioc zero_le le_rfl)
      have hc_sub (r : ℝ) : IntegrableOn (fun _ : ℝ≥0 ↦ r) (Ioc (τ k) (τ (k + 1))) nnvolume := by
        rw [IntegrableOn, ← tm_restrict (u := τ (k + 1)) le_rfl]; exact integrable_const r
      have h1_int : IntegrableOn (fun s : ℝ≥0 ↦ (9 / 20 : ℝ) * ((s : ℝ) - τ k))
          (Ioc (τ k) (τ (k + 1))) nnvolume := (hs_sub.sub (hc_sub (τ k))).const_mul (9 / 20)
      refine ⟨h1_int.sub (hc_sub ((1 / 40 : ℝ) * (h : ℝ))), ?_⟩
      have hIoc_s : ∫ s in Ioc (τ k) (τ (k + 1)), (s : ℝ) ∂nnvolume =
          ((τ (k + 1) : ℝ) ^ 2 - (τ k : ℝ) ^ 2) / 2 := by
        have hun := setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 (τ k))
          (h2 : _ ∈ Ioc (τ k) (τ (k + 1))) ↦ h1.2.not_gt h2.1) measurableSet_Ioc (hs_int (τ k))
          hs_sub
        rw [Ioc_union_Ioc_eq_Ioc zero_le (hτ_mono (k.le_succ : k ≤ k + 1))] at hun
        have hp (u : ℝ≥0) : ∫ s in Ioc 0 u, (s : ℝ) ∂nnvolume = (u : ℝ) ^ 2 / 2 := by
          have h1 := int_tm_pow u 1; simp only [pow_one] at h1; rw [← tm_eq, h1]; norm_num
        dsimp only [τ] at hun ⊢
        rw [hp (uniformTimeGrid h (k + 1)), hp (uniformTimeGrid h k)] at hun; linarith
      rw [integral_sub h1_int (hc_sub _), integral_const_mul, integral_sub hs_sub (hc_sub _),
        hIoc_s, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        nnvol_Ioc (hτ_mono k.le_succ), show (τ (k + 1) : ℝ) = (τ k : ℝ) + (h : ℝ) by
          linarith [coe_uniformTimeGrid_succ_sub h k]]; ring
    have hG2_all : IntegrableOn (fun s ↦ ∫ ω, (Gtil s ω) ^ 2 ∂P) (Ioc 0 T) nnvolume := by
      rw [IntegrableOn, ← tm_eq]; exact hG2_int.integral_prod_left
    refine ((by dsimp [c₁]; rw [← hNh_eq]; ring :
      c₁ * (h : ℝ) = (N : ℝ) * ((1 / 5 : ℝ) * (h : ℝ) ^ 2)).le.trans_eq
      (by simp [sum_const, nsmul_eq_mul] :
        (N : ℝ) * ((1 / 5 : ℝ) * (h : ℝ) ^ 2) =
          ∑ _ ∈ range N, (1 / 5 : ℝ) * (h : ℝ) ^ 2)).trans (sum_le_sum fun k hk ↦ ?_)
    rw [← (hint_lin k).2]; have hkN := mem_range.mp hk
    exact setIntegral_mono_on (hint_lin k).1 (hG2_all.mono_set (Ioc_subset_Ioc zero_le
      ((hτ_mono (Nat.succ_le_of_lt hkN)).trans_eq hτN))) measurableSet_Ioc (hslice_lb k hkN)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; rw [hT_coe]; norm_num
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have h1 := hstep_main 1 le_rfl
    exact le_of_mul_le_mul_right (h1.1.trans (h1.2.1.trans h1.2.2))
      (by simp [hT_pos] : (0 : ℝ) < ((T / (1 : ℕ) : ℝ≥0) : ℝ))
  exact ⟨Ω, mΩ, P, hP, ℱ, W, hW, σ, T, X, c₁, c₂, hnt, hT_pos, hc₁_pos, hc₁_le_c₂, hσ_bdd,
    fun x y ↦ by simpa using hσ_lip1 x y, hX, hstep_main⟩

end ProbabilityTheory

end
