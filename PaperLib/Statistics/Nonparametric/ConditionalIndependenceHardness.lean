module

public import PaperLib.Statistics.Nonparametric.ConditionalIndepLaws
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Conditional
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Hardness of Nonparametric Conditional Independence Testing

Formalizes Theorem 2 of Shah and Peters (2020), *Annals of Statistics* 48(3), 1514–1538, under
standard Lean axioms: for `1 ≤ dZ`, any `[0, 1]`-valued Borel test of size `≤ α` over all
Lebesgue-absolutely-continuous conditionally independent laws on
`(Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)` has power `≤ α` against every
Lebesgue-absolutely-continuous probability law.

## Main declarations and source correspondence

- `\label{sec:ci_hardness_overview}`: Overview.
- `\label{thm:ci_hardness_shah_peters}`: `shah_peters_conditional_independence_hardness`,
  `shah_peters_conditional_independence_hardness_alternative`.
- `\label{cor:ci_hardness_euclidean}`: `euclideanTripleEquiv`,
  `euclideanTripleEquiv_def`, `euclideanTripleEquiv_apply`,
  `volume_preserving_euclideanTripleEquiv`,
  `shah_peters_conditional_independence_hardness_euclidean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

noncomputable section

private def unitBox (a b : ℝ) (d : ℕ) : Set (Fin d → ℝ) := univ.pi fun _ ↦ Ico a b

private lemma measurableSet_unitBox (a b : ℝ) (d : ℕ) : MeasurableSet (unitBox a b d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_unitBox {a b : ℝ} (hab : a ≤ b) (d : ℕ) :
    volume (unitBox a b d) = ENNReal.ofReal ((b - a) ^ d) := by
  rw [unitBox, Real.volume_pi_Ico]; simp [ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

private lemma volume_prod₃ {𝒳 𝒴 𝒵 : Type*} [MeasureSpace 𝒳] [MeasureSpace 𝒴] [MeasureSpace 𝒵]
    [SigmaFinite (volume : Measure 𝒴)] [SigmaFinite (volume : Measure 𝒵)]
    (S : Set 𝒳) (T : Set 𝒴) (U : Set 𝒵) :
    volume (S ×ˢ T ×ˢ U) = volume S * (volume T * volume U) := by
  change ((volume : Measure 𝒳).prod ((volume : Measure 𝒴).prod (volume : Measure 𝒵)))
    (S ×ˢ T ×ˢ U) = _; rw [Measure.prod_prod, Measure.prod_prod]

section PeriodicCombHardness

private abbrev Pt (dX dY dZ : ℕ) := (Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)

private lemma abs_integral_pi_sub_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ g : Ω → ℝ, Measurable g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ δ) :
    ∀ (n : ℕ) (φ : (Fin n → Ω) → ℝ), Measurable φ → (∀ ω, φ ω ∈ Icc (0 : ℝ) 1) →
      |∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ P) -
        ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ Q)| ≤ n * δ
  | 0, _, _, _ => by
      have hpi : (Measure.pi fun _ : Fin 0 ↦ P) = Measure.pi fun _ : Fin 0 ↦ Q :=
        Measure.pi_eq fun _ _ ↦ by rw [Measure.pi_pi]; simp
      rw [hpi]; simp
  | n + 1, φ, hφ, hbdd => by
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0).symm
      let φe : Ω × (Fin n → Ω) → ℝ := fun p ↦ φ (e p)
      have hφe_m : Measurable φe := hφ.comp e.measurable
      have hφe_n : ∀ p, ‖φe p‖ ≤ 1 := fun p ↦ by
        rw [Real.norm_of_nonneg (hbdd (e p)).1]; exact (hbdd (e p)).2
      let g (μ : Measure Ω) (x : Ω) : ℝ := ∫ y, φe (x, y) ∂(Measure.pi fun _ : Fin n ↦ μ)
      have h_sp : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ],
          ∫ ω, φ ω ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) = ∫ x, g μ x ∂μ := fun μ _ ↦ by
        rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm.integral_comp'
          (g := φ)]
        exact integral_prod φe (Integrable.of_bound hφe_m.aestronglyMeasurable 1
          (ae_of_all _ hφe_n))
      have hg_b : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω), g μ x ∈ Icc (0 : ℝ) 1 :=
        fun μ _ x ↦ ⟨integral_nonneg fun _ ↦ (hbdd _).1, by
          have hm : Measurable fun y ↦ φe (x, y) :=
            hφe_m.comp (Measurable.prodMk measurable_const measurable_id)
          simpa [probReal_univ] using integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1
            (ae_of_all (Measure.pi fun _ : Fin n ↦ μ) fun y ↦ hφe_n (x, y)))
            (integrable_const (1 : ℝ)) fun _ ↦ (hbdd _).2⟩
      have hg_m : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], Measurable (g μ) := fun _ _ ↦
        hφe_m.stronglyMeasurable.integral_prod_right'.measurable
      have hg_i : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], Integrable (g μ) Q := fun μ _ ↦
        Integrable.of_bound (hg_m μ).aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_b μ x).1]; exact (hg_b μ x).2)
      rw [h_sp P, h_sp Q]
      have ht2 : |∫ x, g P x ∂Q - ∫ x, g Q x ∂Q| ≤ n * δ := by
        rw [← integral_sub (hg_i P) (hg_i Q), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        simpa [probReal_univ] using integral_mono ((hg_i P).sub (hg_i Q)).norm
          (integrable_const (n * δ)) fun x ↦ by
            rw [Real.norm_eq_abs]
            exact abs_integral_pi_sub_le P Q hδ h1 n (fun y ↦ φe (x, y))
              (hφe_m.comp (Measurable.prodMk measurable_const measurable_id)) fun _ ↦ hbdd _
      calc |∫ x, g P x ∂P - ∫ x, g Q x ∂Q|
          ≤ |∫ x, g P x ∂P - ∫ x, g P x ∂Q| + |∫ x, g P x ∂Q - ∫ x, g Q x ∂Q| :=
            abs_sub_le _ (∫ x, g P x ∂Q) _
        _ ≤ δ + n * δ := add_le_add (h1 (g P) (hg_m P) (hg_b P)) ht2
        _ = (n + 1 : ℕ) * δ := by push_cast; ring

private lemma abs_integral_pi_sub_le_of_withDensity_le {Ω : Type*} [MeasureSpace Ω]
    [SigmaFinite (volume : Measure Ω)] {B : Set Ω} (hB : MeasurableSet B) (hB_fin : volume B < ∞)
    {qn : Ω → ℝ≥0∞} (hqn : Measurable qn) [IsProbabilityMeasure (volume.withDensity qn)]
    {K : ℝ} (hK : 0 ≤ K) (hqn_le : ∀ w, qn w ≤ B.indicator (fun _ ↦ ENNReal.ofReal K) w)
    {n : ℕ} {φ ψ : (Fin n → Ω) → ℝ} (hφ : Measurable φ) (hφ_bdd : ∀ ω, φ ω ∈ Icc (0 : ℝ) 1)
    (hψ : Measurable ψ) (hψ_int : Integrable ψ volume) (hψ_bdd : ∃ C : ℝ, ∀ ω, |ψ ω| ≤ C) :
    |∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity qn) -
      ∫ ω, ψ ω ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity qn)| ≤
      K ^ n * ∫ ω, |(univ.pi fun _ : Fin n ↦ B).indicator φ ω - ψ ω| ∂volume := by
  let μ := volume.withDensity qn; let Bn : Set (Fin n → Ω) := univ.pi fun _ : Fin n ↦ B
  have hBn : MeasurableSet Bn := MeasurableSet.univ_pi fun _ ↦ hB
  have hBn_fin : volume Bn < ∞ := by
    rw [show (volume : Measure (Fin n → Ω)) = Measure.pi fun _ ↦ volume from rfl, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ hB_fin
  obtain ⟨C, hC⟩ := hψ_bdd
  have hφ_int : Integrable φ (Measure.pi fun _ : Fin n ↦ μ) := Integrable.of_bound
    hφ.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hφ_bdd ω).1]; exact (hφ_bdd ω).2)
  have hψ_int_μ : Integrable ψ (Measure.pi fun _ : Fin n ↦ μ) := Integrable.of_bound
    hψ.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  have hφR_int : Integrable (Bn.indicator φ) volume :=
    (integrable_indicator_iff hBn).mpr <| IntegrableOn.of_bound hBn_fin
      hφ.aestronglyMeasurable.restrict 1 <| ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hφ_bdd ω).1]; exact (hφ_bdd ω).2
  have hdiff_int : Integrable (fun ω ↦ |Bn.indicator φ ω - ψ ω|) volume := (hφR_int.sub hψ_int).abs
  have hpi : (Measure.pi fun _ : Fin n ↦ μ) =
      (volume : Measure (Fin n → Ω)).withDensity (fun ω ↦ ∏ i : Fin n, qn (ω i)) :=
    TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure Ω)) fun _ ↦ hqn
  have hprod_m : Measurable fun ω : Fin n → Ω ↦ ∏ i : Fin n, qn (ω i) :=
    Finset.measurable_prod _ fun i _ ↦ hqn.comp (measurable_pi_apply i)
  have hpt : ∀ ω : Fin n → Ω, (∏ i : Fin n, qn (ω i)) * ENNReal.ofReal |φ ω - ψ ω| ≤
      ENNReal.ofReal (K ^ n) * ENNReal.ofReal |Bn.indicator φ ω - ψ ω| := fun ω ↦ by
    by_cases hω : ω ∈ Bn
    · rw [indicator_of_mem hω]
      have hle : ∏ i : Fin n, qn (ω i) ≤ ENNReal.ofReal (K ^ n) :=
        (Finset.prod_le_prod fun i _ ↦
          (hqn_le (ω i)).trans_eq (indicator_of_mem (hω i trivial) _)).trans_eq
          (by simp [ENNReal.ofReal_pow hK])
      gcongr
    · obtain ⟨i, hi⟩ := not_forall.mp fun hall ↦ hω (mem_univ_pi.mpr hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (le_antisymm ((hqn_le (ω i)).trans_eq (indicator_of_notMem hi _)) zero_le), zero_mul]
      exact zero_le
  have hle_lint := lintegral_mono (μ := (volume : Measure (Fin n → Ω))) hpt
  have hm_absR : Measurable fun ω ↦ |Bn.indicator φ ω - ψ ω| :=
    continuous_abs.measurable.comp ((hφ.indicator hBn).sub hψ)
  have hm_abs : Measurable fun ω ↦ |φ ω - ψ ω| := continuous_abs.measurable.comp (hφ.sub hψ)
  rw [lintegral_const_mul _ hm_absR.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _)] at hle_lint
  calc |∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ μ) - ∫ ω, ψ ω ∂(Measure.pi fun _ : Fin n ↦ μ)|
      ≤ ∫ ω, ‖φ ω - ψ ω‖ ∂(Measure.pi fun _ : Fin n ↦ μ) := by
        rw [← integral_sub hφ_int hψ_int_μ, ← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ = (∫⁻ ω, (∏ i : Fin n, qn (ω i)) * ENNReal.ofReal |φ ω - ψ ω| ∂volume).toReal := by
        simp_rw [Real.norm_eq_abs]
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          hm_abs.aestronglyMeasurable, hpi,
          lintegral_withDensity_eq_lintegral_mul _ hprod_m hm_abs.ennreal_ofReal]; rfl
    _ ≤ (ENNReal.ofReal (K ^ n) * ENNReal.ofReal (∫ ω, |Bn.indicator φ ω - ψ ω| ∂volume)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
          hle_lint
    _ = K ^ n * ∫ ω, |Bn.indicator φ ω - ψ ω| ∂volume := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hK n),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

private def boxIco (d R : ℕ) : Set (Fin d → ℝ) := unitBox (-(R : ℝ)) R d

private def boxPt (dX dY dZ R : ℕ) : Set (Pt dX dY dZ) :=
  boxIco dX R ×ˢ boxIco dY R ×ˢ boxIco dZ R

private lemma measurableSet_boxPt (dX dY dZ R : ℕ) : MeasurableSet (boxPt dX dY dZ R) :=
  (measurableSet_unitBox _ _ dX).prod
    ((measurableSet_unitBox _ _ dY).prod (measurableSet_unitBox _ _ dZ))

private lemma volume_boxPt_lt_top (dX dY dZ R : ℕ) : volume (boxPt dX dY dZ R) < ∞ := by
  have hb : ∀ d, volume (boxIco d R) < ∞ := fun d ↦ by
    rw [boxIco, unitBox, Real.volume_pi_Ico]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  rw [boxPt, volume_prod₃]; exact ENNReal.mul_lt_top (hb dX) (ENNReal.mul_lt_top (hb dY) (hb dZ))

private def flVec {d : ℕ} (M : ℕ) (x : Fin d → ℝ) : Fin d → ℤ := fun i ↦ ⌊(M : ℝ) * x i⌋

private lemma measurable_flVec {d : ℕ} (M : ℕ) : Measurable (flVec (d := d) M) :=
  measurable_pi_iff.mpr fun i ↦
    Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply i))

private def snapVec {d : ℕ} (M : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ (flVec M x i : ℝ) / M

private lemma measurable_snapVec {d : ℕ} (M : ℕ) : Measurable (snapVec (d := d) M) :=
  (measurable_of_countable fun k : Fin d → ℤ ↦ fun i ↦ (k i : ℝ) / M).comp (measurable_flVec M)

private lemma dist_snapVec_le {d M : ℕ} (hM : 1 ≤ M) (x : Fin d → ℝ) :
    dist (snapVec M x) x ≤ 1 / M := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  refine (dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_
  rw [Real.dist_eq, abs_le, snapVec, flVec]
  have hfl := Int.floor_le ((M : ℝ) * x i)
  have hlt := Int.lt_floor_add_one ((M : ℝ) * x i)
  have hlo : x i - 1 / (M : ℝ) ≤ (⌊(M : ℝ) * x i⌋ : ℝ) / M := by
    rw [le_div_iff₀ hM_pos, sub_mul, one_div_mul_cancel hM_pos.ne']; linarith
  have hhi : (⌊(M : ℝ) * x i⌋ : ℝ) / M ≤ x i := by
    rw [div_le_iff₀ hM_pos]; linarith
  exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / M by positivity]⟩

private def snapPt {dX dY dZ : ℕ} (M : ℕ) (w : Pt dX dY dZ) : Pt dX dY dZ :=
  (snapVec M w.1, snapVec M w.2.1, snapVec M w.2.2)

private lemma measurable_snapPt {dX dY dZ : ℕ} (M : ℕ) :
    Measurable (snapPt (dX := dX) (dY := dY) (dZ := dZ) M) :=
  ((measurable_snapVec M).comp measurable_fst).prodMk
    (((measurable_snapVec M).comp measurable_snd.fst).prodMk
      ((measurable_snapVec M).comp measurable_snd.snd))

private lemma dist_snapPt_le {dX dY dZ M : ℕ} (hM : 1 ≤ M) (w : Pt dX dY dZ) :
    dist (snapPt M w) w ≤ 1 / M := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le (dist_snapVec_le hM w.1)
    (max_le (dist_snapVec_le hM w.2.1) (dist_snapVec_le hM w.2.2))

private lemma exists_snap_indicator_l1_approx {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {S : ℕ → E → E} (hS_meas : ∀ M, Measurable (S M))
    (hS_dist : ∀ {M : ℕ}, 1 ≤ M → ∀ x, dist (S M x) x ≤ 1 / (M : ℝ))
    {B : Set E} (hB : MeasurableSet B) (hB_fin : volume B < ∞)
    {F : E → ℝ} (hF_int : Integrable F volume) (hF_supp : ∀ x, x ∉ B → F x = 0)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (h : E → ℝ), 1 ≤ m ∧ Continuous h ∧ (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧
      Integrable (B.indicator fun x ↦ h (S (N₀ * m) x)) volume ∧
      ∫ x, |F x - B.indicator (fun x ↦ h (S (N₀ * m) x)) x| ∂volume < δ := by
  have : SigmaCompactSpace E := ⟨⟨fun k ↦ Metric.closedBall 0 k, fun _ ↦ isCompact_closedBall _ _,
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr
      ⟨⌈dist x 0⌉₊, Metric.mem_closedBall.mpr (Nat.le_ceil _)⟩⟩⟩
  have : (volume : Measure E).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
  obtain ⟨h, h_cs, h_err, h_cont, h_int⟩ :=
    hF_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < δ / 3)
  obtain ⟨C₀, hC₀⟩ := h_cs.isCompact.exists_bound_of_continuousOn h_cont.continuousOn
  have hh_bdd : ∀ x, |h x| ≤ max C₀ 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport h
    · exact (Real.norm_eq_abs _ ▸ hC₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hden : 0 < (volume B).toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  let η : ℝ := (δ / 3) / ((volume B).toReal + 1)
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (h_cs.uniformContinuous_of_continuous h_cont) η (div_pos (by positivity) hden)
  let m : ℕ := ⌈1 / δ_uc⌉₊ + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hM : 1 ≤ N₀ * m := Nat.mul_pos hN₀ hm
  have hinv_lt : 1 / ((N₀ * m : ℕ) : ℝ) < δ_uc := by
    have hm_gt : 1 / δ_uc < (m : ℝ) :=
      (Nat.le_ceil (1 / δ_uc)).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈1 / δ_uc⌉₊)
    have hM_ge : (m : ℝ) ≤ ((N₀ * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hN₀
    rw [div_lt_iff₀ (by exact_mod_cast hM), mul_comm]
    have := mul_lt_mul_of_pos_right (hm_gt.trans_le hM_ge) hδ_uc_pos
    rwa [div_mul_cancel₀ _ hδ_uc_pos.ne'] at this
  let ψ : E → ℝ := B.indicator fun x ↦ h (S (N₀ * m) x)
  have hψ_int : Integrable ψ volume := (integrable_indicator_iff hB).mpr <|
    IntegrableOn.of_bound hB_fin (h_cont.measurable.comp (hS_meas _)).aestronglyMeasurable.restrict
      (max C₀ 0) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hh_bdd _)
  have hpt : ∀ x, |F x - ψ x| ≤ ‖F x - h x‖ + B.indicator (fun _ ↦ η) x := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [ψ, indicator_of_mem hx]
      have hd : dist (h (S (N₀ * m) x)) (h x) < η := huc ((hS_dist hM x).trans_lt hinv_lt)
      rw [Real.dist_eq, abs_sub_comm] at hd; rw [Real.norm_eq_abs]
      exact (abs_sub_le _ (h x) _).trans (add_le_add le_rfl hd.le)
    · simp [ψ, hF_supp x hx, hx]
  have hη_int : Integrable (B.indicator fun _ ↦ η) volume :=
    (integrable_indicator_iff hB).mpr integrableOn_const
  refine ⟨m, h, hm, h_cont, ⟨max C₀ 0, hh_bdd⟩, hψ_int, ?_⟩
  calc ∫ x, |F x - ψ x| ∂volume
      ≤ ∫ x, (‖F x - h x‖ + B.indicator (fun _ ↦ η) x) ∂volume :=
        integral_mono (hF_int.sub hψ_int).abs ((hF_int.sub h_int).norm.add hη_int) hpt
    _ = (∫ x, ‖F x - h x‖ ∂volume) + η * (volume B).toReal := by
        rw [integral_add (f := fun x ↦ ‖F x - h x‖) (hF_int.sub h_int).norm hη_int,
          integral_indicator hB, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    _ < δ := by
        have : η * (volume B).toReal < δ / 3 := by
          dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith
        linarith

private def gridCell (d N : ℕ) (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  univ.pi fun i ↦ Ico ((k i : ℝ) / N) ((k i + 1 : ℝ) / N)

private lemma measurableSet_gridCell (d N : ℕ) (k : Fin d → ℤ) : MeasurableSet (gridCell d N k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma mem_gridCell_iff {d N : ℕ} (hN : 1 ≤ N) {x : Fin d → ℝ} {k : Fin d → ℤ} :
    x ∈ gridCell d N k ↔ flVec N x = k := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [gridCell, mem_univ_pi, mem_Ico, flVec, funext_iff]
  exact forall_congr' fun i ↦ by
    rw [Int.floor_eq_iff, div_le_iff₀ hN_pos, lt_div_iff₀ hN_pos, mul_comm]

private lemma disjoint_gridCell {d N : ℕ} (hN : 1 ≤ N) {k₁ k₂ : Fin d → ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (gridCell d N k₁) (gridCell d N k₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (((mem_gridCell_iff hN).mp h1).symm.trans ((mem_gridCell_iff hN).mp h2))

private lemma volume_gridCell {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → ℤ) :
    volume (gridCell d N k) = ENNReal.ofReal ((1 / (N : ℝ)) ^ d) := by
  rw [gridCell, Real.volume_pi_Ico]
  have hsub : ∀ i : Fin d, (k i + 1 : ℝ) / N - (k i : ℝ) / N = 1 / N := fun _ ↦ by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / (N : ℝ))]

private lemma gridCell_sub_coarse {d N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (k' : Fin d → ℤ) :
    gridCell d (N * m) k' ⊆ gridCell d N (fun i ↦ k' i / (m : ℤ)) := fun x hx ↦ by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_z : (0 : ℤ) < m := by exact_mod_cast hm
  rw [mem_gridCell_iff hN]; ext i
  have ⟨h1, h2⟩ := Int.floor_eq_iff.mp (congrFun ((mem_gridCell_iff (Nat.mul_pos hN hm)).mp hx) i)
  push_cast at h1 h2
  have hrem := Int.emod_def (k' i) (m : ℤ)
  have hmod0 : 0 ≤ k' i % (m : ℤ) := Int.emod_nonneg _ hm_z.ne'
  have hmod1 : k' i % (m : ℤ) < m := Int.emod_lt_of_pos _ hm_z
  have hlo : (m : ℝ) * ((k' i / (m : ℤ) : ℤ) : ℝ) ≤ (k' i : ℝ) := by
    exact_mod_cast (show (m : ℤ) * (k' i / (m : ℤ)) ≤ k' i by linarith)
  have hhi : (k' i : ℝ) + 1 ≤ (m : ℝ) * (((k' i / (m : ℤ) : ℤ) : ℝ) + 1) := by
    exact_mod_cast (show k' i + 1 ≤ (m : ℤ) * (k' i / (m : ℤ) + 1) by linarith)
  exact Int.floor_eq_iff.mpr ⟨by nlinarith, by nlinarith⟩

private def gridIdx (d R N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (-(R * N : ℤ)) (R * N : ℤ)

private lemma mem_boxIco_iff_flVec {d R N : ℕ} (hN : 1 ≤ N) {x : Fin d → ℝ} :
    x ∈ boxIco d R ↔ flVec N x ∈ gridIdx d R N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [boxIco, unitBox, mem_univ_pi, mem_Ico, gridIdx, Fintype.mem_piFinset, Finset.mem_Ico,
    flVec]
  refine forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · push_cast; nlinarith
  · push_cast; nlinarith
  · have := Int.le_floor.mp h1; push_cast at this; nlinarith
  · have := Int.floor_lt.mp h2; push_cast at this; nlinarith

private lemma snapVec_mem_boxIco_iff {d R M : ℕ} (hM : 1 ≤ M) (x : Fin d → ℝ) :
    snapVec M x ∈ boxIco d R ↔ x ∈ boxIco d R := by
  have hfl : flVec M (snapVec M x) = flVec M x := funext fun i ↦ by
    simp [flVec, snapVec, mul_div_cancel₀ _ (by positivity : (M : ℝ) ≠ 0)]
  rw [mem_boxIco_iff_flVec hM, mem_boxIco_iff_flVec hM, hfl]

private def boxPdf {d : ℕ} (N : ℕ) (a : Fin d → ℤ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  (gridCell d N a).indicator (fun _ ↦ ENNReal.ofReal ((N : ℝ) ^ d)) x

private lemma lintegral_boxPdf {d N : ℕ} (hN : 1 ≤ N) (a : Fin d → ℤ) :
    ∫⁻ x, boxPdf N a x ∂volume = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  unfold boxPdf
  rw [lintegral_indicator (measurableSet_gridCell d N a), lintegral_const,
    Measure.restrict_apply .univ, univ_inter, volume_gridCell hN a,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_one_div_cancel hN_ne, one_pow,
    ENNReal.ofReal_one]

private def combIco {L : ℕ} (w : Fin L → ℝ) (j : Fin L) : Set ℝ :=
  Ico (∑ i ∈ Finset.univ.filter (· < j), w i) (∑ i ∈ Finset.univ.filter (· ≤ j), w i)

private lemma disjoint_combIco {L : ℕ} {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i) {j₁ j₂ : Fin L}
    (hne : j₁ ≠ j₂) : Disjoint (combIco w j₁) (combIco w j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
  have hsub : Finset.univ.filter (· ≤ j₁) ⊆ Finset.univ.filter (· < j₂) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact lt_of_le_of_lt hi hlt
  linarith [ht1.2, ht2.1, Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hw i]

private lemma exists_mem_combIco {L : ℕ} (hL : 1 ≤ L) {w : Fin L → ℝ}
    (hw1 : ∑ i, w i = 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ∃ j, t ∈ combIco w j := by
  let S := Finset.univ.filter fun j : Fin L ↦ t < ∑ i ∈ Finset.univ.filter (· ≤ j), w i
  have hne : S.Nonempty := ⟨⟨L - 1, by omega⟩, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hall : Finset.univ.filter (· ≤ (⟨L - 1, by omega⟩ : Fin L)) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact iff_of_true (Nat.le_sub_one_of_lt i.2) trivial
    rw [hall, hw1]; exact ht.2⟩
  let j₀ := S.min' hne
  refine ⟨j₀, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
  by_cases hj0 : j₀.1 = 0
  · have hemp : Finset.univ.filter (· < j₀) = ∅ := by ext i; simp [Fin.lt_def, hj0]
    rw [hemp, Finset.sum_empty]; exact ht.1
  · let jp : Fin L := ⟨j₀.1 - 1, by omega⟩
    have hlt : jp < j₀ := by simp only [Fin.lt_def, jp]; omega
    have hnmem : jp ∉ S := fun hm ↦ not_le_of_gt hlt (Finset.min'_le S jp hm)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnmem
    have heq : Finset.univ.filter (· < j₀) = Finset.univ.filter (· ≤ jp) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, jp]
      omega
    rwa [heq]

private lemma volume_gridCell_inter_fract_combIco {dZ L M : ℕ} (hdZ : 1 ≤ dZ) (hM : 1 ≤ M)
    {w : Fin L → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (j : Fin L) (k' : Fin dZ → ℤ) :
    volume (gridCell dZ M k' ∩
        (fun z : Fin dZ → ℝ ↦ Int.fract ((M : ℝ) * z ⟨0, hdZ⟩)) ⁻¹' combIco w j) =
      ENNReal.ofReal (w j) * volume (gridCell dZ M k') := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  let i₀ : Fin dZ := ⟨0, hdZ⟩
  let a := ∑ i ∈ Finset.univ.filter (· < j), w i; let b := ∑ i ∈ Finset.univ.filter (· ≤ j), w i
  have hba : b - a = w j := by
    have hflt : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
      ext i; simp [le_iff_eq_or_lt, eq_comm]
    dsimp [a, b]; rw [hflt, Finset.sum_insert (by simp)]; ring
  have h1d : Ico ((k' i₀ : ℝ) / M) ((k' i₀ + 1 : ℝ) / M) ∩
      (fun t : ℝ ↦ Int.fract ((M : ℝ) * t)) ⁻¹' Ico a b =
      Ico (((k' i₀ : ℝ) + a) / M) (((k' i₀ : ℝ) + b) / M) := by
    ext t; simp only [mem_inter_iff, mem_Ico, mem_preimage]; constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; rw [div_le_iff₀ hM_pos] at h1; rw [lt_div_iff₀ hM_pos] at h2
      have hfl : ⌊(M : ℝ) * t⌋ = k' i₀ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [Int.fract, hfl] at h3 h4
      exact ⟨(div_le_iff₀ hM_pos).mpr (by linarith), (lt_div_iff₀ hM_pos).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩; rw [div_le_iff₀ hM_pos] at h1; rw [lt_div_iff₀ hM_pos] at h2
      have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hw0 i
      have hb1 : b ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1
      have hfl : ⌊(M : ℝ) * t⌋ = k' i₀ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨(div_le_iff₀ hM_pos).mpr (by linarith), (lt_div_iff₀ hM_pos).mpr (by linarith)⟩,
        by rw [Int.fract, hfl]; constructor <;> linarith⟩
  let lo : Fin dZ → ℝ := fun i ↦ if i = i₀ then ((k' i : ℝ) + a) / M else (k' i : ℝ) / M
  let hi : Fin dZ → ℝ := fun i ↦ if i = i₀ then ((k' i : ℝ) + b) / M else (k' i + 1 : ℝ) / M
  have hrect : gridCell dZ M k' ∩
      (fun z : Fin dZ → ℝ ↦ Int.fract ((M : ℝ) * z i₀)) ⁻¹' combIco w j =
      univ.pi fun i ↦ Ico (lo i) (hi i) := by
    ext z; simp only [mem_inter_iff, gridCell, mem_univ_pi, mem_preimage, combIco]
    refine ⟨fun ⟨hz, hfr⟩ i ↦ ?_, fun hz ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · by_cases hi0 : i = i₀
      · subst hi0; simpa [lo, hi] using (Set.ext_iff.mp h1d (z i₀)).mp ⟨hz i₀, hfr⟩
      · simpa [lo, hi, hi0] using hz i
    · by_cases hi0 : i = i₀
      · subst hi0; exact ((Set.ext_iff.mp h1d (z i₀)).mpr (by simpa [lo, hi] using hz i₀)).1
      · simpa [lo, hi, hi0] using hz i
    · exact ((Set.ext_iff.mp h1d (z i₀)).mpr (by simpa [lo, hi] using hz i₀)).2
  rw [hrect, Real.volume_pi_Ico, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h_i0 : ENNReal.ofReal (hi i₀ - lo i₀) =
      ENNReal.ofReal (w j) * ENNReal.ofReal (1 / (M : ℝ)) := by
    simp only [lo, hi, ↓reduceIte]
    rw [← sub_div, add_sub_add_left_eq_sub, hba, ← mul_one_div, ENNReal.ofReal_mul (hw0 j)]
  have h_er : ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (hi i - lo i) =
      ∏ _ ∈ Finset.univ.erase i₀, ENNReal.ofReal (1 / (M : ℝ)) :=
    Finset.prod_congr rfl fun i hi_m ↦ by
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi_m
      simp only [lo, hi, hne, ↓reduceIte]; congr 1; ring
  have hprod : ENNReal.ofReal (1 / (M : ℝ)) *
      ∏ _ ∈ Finset.univ.erase i₀, ENNReal.ofReal (1 / (M : ℝ)) =
      ENNReal.ofReal ((1 / (M : ℝ)) ^ dZ) := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ ↦ ENNReal.ofReal (1 / (M : ℝ)))
      (Finset.mem_univ i₀), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity)]
  rw [h_i0, h_er, mul_assoc, hprod, volume_gridCell hM k']

private lemma exists_coarse_step_density {dX dY dZ : ℕ} {P : Measure (Pt dX dY dZ)}
    (hP : IsLebesgueContLaw P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R N : ℕ) (g : Pt dX dY dZ → ℝ) (C_g : ℝ),
      1 ≤ R ∧ 1 ≤ N ∧ Continuous g ∧ (∀ w, 0 < g w) ∧ (∀ w, g w ≤ C_g) ∧
      (let f_step := (boxPt dX dY dZ R).indicator (fun w ↦ g (snapPt N w))
       Integrable f_step volume ∧ ∫ w, f_step w ∂volume = 1 ∧
       ∀ φ : Pt dX dY dZ → ℝ, Measurable φ → (∀ w, φ w ∈ Icc (0 : ℝ) 1) →
         |∫ w, φ w ∂P -
           ∫ w, φ w ∂volume.withDensity (fun w ↦ ENNReal.ofReal (f_step w))| ≤ δ) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let f : Pt dX dY dZ → ℝ := fun w ↦ (P.rnDeriv volume w).toReal
  have hf_meas : Measurable f := (P.measurable_rnDeriv volume).ennreal_toReal
  have hf_int : Integrable f volume := integrable_toReal_of_lintegral_ne_top
    (P.measurable_rnDeriv volume).aemeasurable (Measure.lintegral_rnDeriv_lt_top P volume).ne
  have hf_one : ∫ w, f w ∂volume = 1 := by
    simpa [probReal_univ] using Measure.integral_toReal_rnDeriv hP.absolutelyContinuous
  let η : ℝ := min (δ / 3) (1 / 4); have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have : SigmaCompactSpace (Pt dX dY dZ) := ⟨⟨fun k ↦ Metric.closedBall 0 k,
    fun _ ↦ isCompact_closedBall _ _, eq_univ_of_forall fun x ↦ mem_iUnion.mpr
      ⟨⌈dist x 0⌉₊, Metric.mem_closedBall.mpr (Nat.le_ceil _)⟩⟩⟩
  have : (volume : Measure (Pt dX dY dZ)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
  obtain ⟨f₀, hf₀_cs, hf₀_err, _, hf₀_int⟩ :=
    hf_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < η / 3)
  obtain ⟨C, hC⟩ := hf₀_cs.isCompact.isBounded.subset_ball (0 : Pt dX dY dZ)
  let R : ℕ := ⌈max C 0⌉₊ + 1; have hR : 1 ≤ R := Nat.succ_le_succ (Nat.zero_le _)
  have hf₀_supp : ∀ w, w ∉ boxPt dX dY dZ R → f₀ w = 0 := fun w hw ↦ by
    by_contra hne
    have hball : dist w 0 < (R : ℝ) := (Metric.mem_ball.mp (hC (subset_tsupport _ hne))).trans_le
      ((le_max_left C 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈max C 0⌉₊)))
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hball
    have hc : ∀ {d : ℕ} (v : Fin d → ℝ), dist v 0 < (R : ℝ) → v ∈ boxIco d R := fun v hv i _ ↦ by
      have hi : |v i| < R := by simpa [Real.dist_eq] using (dist_le_pi_dist v 0 i).trans_lt hv
      rw [abs_lt] at hi; exact ⟨hi.1.le, hi.2⟩
    exact hw ⟨hc w.1 hball.1, hc w.2.1 hball.2.1, hc w.2.2 hball.2.2⟩
  let B := boxPt dX dY dZ R; have hB := measurableSet_boxPt dX dY dZ R
  have hB_fin := volume_boxPt_lt_top dX dY dZ R
  obtain ⟨N, h, hN, hh_cont, ⟨C_h, hC_h⟩, hψ₀_int, hψ₀_err⟩ := exists_snap_indicator_l1_approx
    measurable_snapPt (fun hM ↦ dist_snapPt_le hM) hB hB_fin hf₀_int hf₀_supp 1 le_rfl
    (by positivity : 0 < η / 3)
  simp only [one_mul] at hψ₀_int hψ₀_err
  let η_B : ℝ := (η / 3) / ((volume B).toReal + 1)
  have hη_B : 0 < η_B :=
    div_pos (by positivity) (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)
  let ψ₀ : Pt dX dY dZ → ℝ := B.indicator fun w ↦ h (snapPt N w)
  let ψ₁ : Pt dX dY dZ → ℝ := fun w ↦ max (ψ₀ w) 0 + B.indicator (fun _ ↦ η_B) w
  have hηB_int : Integrable (B.indicator fun _ : Pt dX dY dZ ↦ η_B) volume :=
    (integrable_indicator_iff hB).mpr integrableOn_const
  have hψ₁_int : Integrable ψ₁ volume := (hψ₀_int.sup (integrable_zero _ _ _)).add hηB_int
  have hψ₁_nn : ∀ w, 0 ≤ ψ₁ w := fun w ↦
    add_nonneg (le_max_right _ _) (indicator_nonneg (fun _ _ ↦ hη_B.le) _)
  have h_err₁ : ∫ w, |f w - ψ₁ w| ∂volume < η := by
    have hpt : ∀ w, |f w - ψ₁ w| ≤ ‖f w - f₀ w‖ + |f₀ w - ψ₀ w| + B.indicator (fun _ ↦ η_B) w :=
      fun w ↦ by
        have hcl : |f w - max (ψ₀ w) 0| ≤ |f w - ψ₀ w| := by
          by_cases hp : 0 ≤ ψ₀ w
          · simp [max_eq_left hp]
          · simp only [not_le] at hp; simp only [max_eq_right hp.le, sub_zero]
            rw [abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg (by linarith [ENNReal.toReal_nonneg (a := P.rnDeriv volume w)])]
            linarith
        have h1 : |f w - ψ₁ w| ≤ |f w - max (ψ₀ w) 0| + B.indicator (fun _ ↦ η_B) w := by
          dsimp [ψ₁]; rw [sub_add_eq_sub_sub]
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (indicator_nonneg (fun _ _ ↦ hη_B.le) _)])
        rw [Real.norm_eq_abs]; linarith [hcl.trans (abs_sub_le _ (f₀ w) _)]
    have hd₀ : Integrable (fun w ↦ ‖f w - f₀ w‖) volume := (hf_int.sub hf₀_int).norm
    have hd₁ : Integrable (fun w ↦ |f₀ w - ψ₀ w|) volume := (hf₀_int.sub hψ₀_int).abs
    calc ∫ w, |f w - ψ₁ w| ∂volume
        ≤ ∫ w, (‖f w - f₀ w‖ + |f₀ w - ψ₀ w| + B.indicator (fun _ ↦ η_B) w) ∂volume :=
          integral_mono (hf_int.sub hψ₁_int).abs ((hd₀.add hd₁).add hηB_int) hpt
      _ = (∫ w, ‖f w - f₀ w‖ ∂volume) + (∫ w, |f₀ w - ψ₀ w| ∂volume) + η_B * (volume B).toReal := by
          rw [integral_add (f := fun w ↦ ‖f w - f₀ w‖ + |f₀ w - ψ₀ w|) (hd₀.add hd₁) hηB_int,
            integral_add (f := fun w ↦ ‖f w - f₀ w‖) hd₀ hd₁, integral_indicator hB,
            setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ < η := by
          have : η_B * (volume B).toReal < η / 3 := by
            dsimp [η_B]
            rw [div_mul_eq_mul_div,
              div_lt_iff₀ (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)]
            linarith
          linarith
  let c : ℝ := ∫ w, ψ₁ w ∂volume
  have hc_sub : |1 - c| ≤ ∫ w, |f w - ψ₁ w| ∂volume := by
    rw [← hf_one, ← integral_sub hf_int hψ₁_int, ← Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w ↦ f w - ψ₁ w)
  have hc_pos : 0 < c :=
    by linarith [(abs_lt.mp (hc_sub.trans_lt (h_err₁.trans_le (min_le_right _ _)))).2]
  let g : Pt dX dY dZ → ℝ := fun w ↦ (max (h w) 0 + η_B) / c
  have hg_cont : Continuous g := ((hh_cont.max continuous_const).add continuous_const).div_const c
  have hg_pos : ∀ w, 0 < g w := fun _ ↦
    div_pos (add_pos_of_nonneg_of_pos (le_max_right _ _) hη_B) hc_pos
  have hg_bdd : ∀ w, g w ≤ (max C_h 0 + η_B) / c := fun w ↦
    div_le_div_of_nonneg_right (add_le_add_left (max_le_max_right 0 (le_abs_self (h w) |>.trans
      (hC_h w))) η_B) hc_pos.le
  let f_step : Pt dX dY dZ → ℝ := B.indicator fun w ↦ g (snapPt N w)
  have hf_eq : ∀ w, f_step w = ψ₁ w / c := fun w ↦ by
    by_cases hw : w ∈ B <;> simp [f_step, g, ψ₁, ψ₀, hw]
  have hf_step_m : Measurable f_step := (hg_cont.measurable.comp (measurable_snapPt N)).indicator hB
  have hf_step_int : Integrable f_step volume := by simpa [funext hf_eq] using hψ₁_int.div_const c
  have hf_step_err : ∫ w, |f w - f_step w| ∂volume ≤ δ := by
    have hpt : ∀ w, |f w - f_step w| ≤ |f w - ψ₁ w| + |1 - 1 / c| * ψ₁ w := fun w ↦ by
      rw [hf_eq w, show f w - ψ₁ w / c = (f w - ψ₁ w) + (1 - 1 / c) * ψ₁ w by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (hψ₁_nn w)])
    have hmul_c : |1 - 1 / c| * c = |1 - c| := by
      calc |1 - 1 / c| * c = |(1 - 1 / c) * c| := by rw [abs_mul, abs_of_pos hc_pos]
        _ = |1 - c| := by rw [show (1 - 1 / c) * c = c - 1 by field_simp, abs_sub_comm]
    have hd₁ : Integrable (fun w ↦ |f w - ψ₁ w|) volume := (hf_int.sub hψ₁_int).abs
    calc ∫ w, |f w - f_step w| ∂volume
        ≤ ∫ w, (|f w - ψ₁ w| + |1 - 1 / c| * ψ₁ w) ∂volume :=
          integral_mono (hf_int.sub hf_step_int).abs (hd₁.add (hψ₁_int.const_mul _)) hpt
      _ = (∫ w, |f w - ψ₁ w| ∂volume) + |1 - 1 / c| * c := by
          rw [integral_add (f := fun w ↦ |f w - ψ₁ w|) hd₁ (hψ₁_int.const_mul _),
            integral_const_mul]
      _ ≤ δ := by rw [hmul_c]; linarith [min_le_left (δ / 3) (1 / 4)]
  refine ⟨R, N, g, (max C_h 0 + η_B) / c, hR, hN, hg_cont, hg_pos, hg_bdd, hf_step_int,
    by change ∫ w, f_step w ∂volume = 1; simp_rw [hf_eq]; rw [integral_div, div_self hc_pos.ne'],
    fun φ hφ hφ_bdd ↦ ?_⟩
  have hP_int : ∫ w, φ w ∂P = ∫ w, f w * φ w ∂volume := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P volume hP.absolutelyContinuous]
    simpa [f, smul_eq_mul] using integral_withDensity_eq_integral_toReal_smul
      (P.measurable_rnDeriv volume) (Measure.rnDeriv_lt_top P volume) φ
  have hPs_int : ∫ w, φ w ∂volume.withDensity (fun w ↦ ENNReal.ofReal (f_step w)) =
      ∫ w, f_step w * φ w ∂volume := by
    have hnn : ∀ w, 0 ≤ f_step w := fun w ↦ by rw [hf_eq]; exact div_nonneg (hψ₁_nn w) hc_pos.le
    rw [integral_withDensity_eq_integral_toReal_smul hf_step_m.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) φ]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hnn w), smul_eq_mul])
  have hmul : ∀ {u : Pt dX dY dZ → ℝ}, Integrable u volume → Measurable u →
      Integrable (fun w ↦ u w * φ w) volume := fun {u} hu hmu ↦
    Integrable.mono' hu.norm (hmu.mul hφ).aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bdd w).1, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (hφ_bdd w).2)
  rw [hP_int, hPs_int, ← integral_sub (hmul hf_int hf_meas) (hmul hf_step_int hf_step_m),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hmul hf_int hf_meas).sub (hmul hf_step_int hf_step_m)).norm (hf_int.sub hf_step_int).abs
    fun w ↦ ?_).trans hf_step_err)
  dsimp only [Pi.sub_apply]; rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bdd w).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hφ_bdd w).2

private structure CombCtx (dX dY dZ R N m : ℕ) where
  g : Pt dX dY dZ → ℝ
  hg_pos : ∀ w, 0 < g w
  C_g : ℝ
  hg_bdd : ∀ w, g w ≤ C_g
  hdZ : 1 ≤ dZ
  hR : 1 ≤ R
  hN : 1 ≤ N
  hm : 1 ≤ m

private lemma gridIdx_zero_mem {d R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    (0 : Fin d → ℤ) ∈ gridIdx d R N := by
  simp only [gridIdx, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply]
  intro _; have : (0 : ℤ) < (R * N : ℤ) := by exact_mod_cast Nat.mul_pos hR hN
  omega

private noncomputable def ptIdx {d : ℕ} (N : ℕ) (k : Fin d → ℤ) : Fin d → ℝ :=
  fun i ↦ (k i : ℝ) / N

private noncomputable def CombCtx.mWt {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) (p : (Fin dX → ℤ) × (Fin dY → ℤ)) : ℝ :=
  S.g (ptIdx N p.1, ptIdx N p.2, ptIdx N c) * (1 / (N : ℝ)) ^ dX * (1 / (N : ℝ)) ^ dY

private lemma CombCtx.mWt_pos {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) (p : (Fin dX → ℤ) × (Fin dY → ℤ)) : 0 < S.mWt c p :=
  have := S.hN; mul_pos (mul_pos (S.hg_pos _) (by positivity)) (by positivity)

private noncomputable def CombCtx.sMarg {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) : ℝ :=
  ∑ p ∈ gridIdx dX R N ×ˢ gridIdx dY R N, S.mWt c p

private lemma CombCtx.sMarg_pos {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) : 0 < S.sMarg c :=
  Finset.sum_pos (fun p _ ↦ S.mWt_pos c p)
    ⟨(0, 0), Finset.mem_product.mpr ⟨gridIdx_zero_mem S.hR S.hN, gridIdx_zero_mem S.hR S.hN⟩⟩

private lemma fStep_eq_val_on_cell {dX dY dZ R N : ℕ} (hN : 1 ≤ N) {g : Pt dX dY dZ → ℝ}
    {a : Fin dX → ℤ} {b : Fin dY → ℤ} {c : Fin dZ → ℤ} {w : Pt dX dY dZ}
    (ha : a ∈ gridIdx dX R N) (hb : b ∈ gridIdx dY R N) (hc : c ∈ gridIdx dZ R N)
    (hw : w ∈ gridCell dX N a ×ˢ gridCell dY N b ×ˢ gridCell dZ N c) :
    (boxPt dX dY dZ R).indicator (fun u ↦ g (snapPt N u)) w =
      g (ptIdx N a, ptIdx N b, ptIdx N c) := by
  rcases w with ⟨x, y, z⟩; rcases hw with ⟨hx, hy, hz⟩
  have hB : (x, y, z) ∈ boxPt dX dY dZ R :=
    ⟨(mem_boxIco_iff_flVec hN).mpr ((mem_gridCell_iff hN).mp hx ▸ ha),
     (mem_boxIco_iff_flVec hN).mpr ((mem_gridCell_iff hN).mp hy ▸ hb),
     (mem_boxIco_iff_flVec hN).mpr ((mem_gridCell_iff hN).mp hz ▸ hc)⟩
  have hsn : ∀ {d : ℕ} {u : Fin d → ℝ} {k : Fin d → ℤ}, u ∈ gridCell d N k →
      snapVec N u = ptIdx N k := fun h ↦ funext fun i ↦ by
    rw [snapVec, (mem_gridCell_iff hN).mp h, ptIdx]
  simp only [indicator_of_mem hB, snapPt, hsn hx, hsn hy, hsn hz]

private noncomputable def CombCtx.rn {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (z : Fin dZ → ℝ) : ℝ≥0∞ :=
  ∑ c ∈ gridIdx dZ R N, (gridCell dZ N c).indicator (fun _ ↦ ENNReal.ofReal (S.sMarg c)) z

private lemma CombCtx.measurable_rn {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m) :
    Measurable S.rn :=
  Finset.measurable_sum _ fun c _ ↦ measurable_const.indicator (measurableSet_gridCell dZ N c)

private lemma CombCtx.rn_eval {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    {c : Fin dZ → ℤ} {z : Fin dZ → ℝ} (hc : c ∈ gridIdx dZ R N) (hz : z ∈ gridCell dZ N c) :
    S.rn z = ENNReal.ofReal (S.sMarg c) := by
  rw [CombCtx.rn, Finset.sum_eq_single c (fun c' _ hne ↦ by
    simp [Set.disjoint_left.mp (disjoint_gridCell S.hN hne.symm) hz])
    (fun h ↦ (h hc).elim), indicator_of_mem hz]

private lemma CombCtx.rn_lintegral {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (hP_prob : IsProbabilityMeasure (volume.withDensity fun w ↦
      ENNReal.ofReal ((boxPt dX dY dZ R).indicator (fun w ↦ S.g (snapPt N w)) w))) :
    ∫⁻ z, S.rn z ∂volume = 1 := by
  let IXY := gridIdx dX R N ×ˢ gridIdx dY R N; let IZ := gridIdx dZ R N
  let cellPt (c : Fin dZ → ℤ) (p : (Fin dX → ℤ) × (Fin dY → ℤ)) : Set (Pt dX dY dZ) :=
    gridCell dX N p.1 ×ˢ gridCell dY N p.2 ×ˢ gridCell dZ N c
  have hcell_m : ∀ c p, MeasurableSet (cellPt c p) := fun c p ↦
    (measurableSet_gridCell dX N p.1).prod
      ((measurableSet_gridCell dY N p.2).prod (measurableSet_gridCell dZ N c))
  have hdens : ∀ w, ENNReal.ofReal ((boxPt dX dY dZ R).indicator (fun u ↦ S.g (snapPt N u)) w) =
      ∑ c ∈ IZ, ∑ p ∈ IXY, (cellPt c p).indicator
        (fun _ ↦ ENNReal.ofReal (S.g (ptIdx N p.1, ptIdx N p.2, ptIdx N c))) w :=
      fun ⟨x, y, z⟩ ↦ by
    by_cases hw : (x, y, z) ∈ boxPt dX dY dZ R
    · rcases hw with ⟨hx, hy, hz⟩
      have ha := (mem_boxIco_iff_flVec S.hN).mp hx
      have hb := (mem_boxIco_iff_flVec S.hN).mp hy
      have hc := (mem_boxIco_iff_flVec S.hN).mp hz
      have hmem : (x, y, z) ∈ cellPt (flVec N z) (flVec N x, flVec N y) :=
        ⟨(mem_gridCell_iff S.hN).mpr rfl, (mem_gridCell_iff S.hN).mpr rfl,
          (mem_gridCell_iff S.hN).mpr rfl⟩
      rw [fStep_eq_val_on_cell S.hN ha hb hc hmem]; symm
      rw [Finset.sum_eq_single (flVec N z) (fun c _ hne ↦ Finset.sum_eq_zero fun p _ ↦ by
          have hn : (x, y, z) ∉ cellPt c p := fun h ↦ hne ((mem_gridCell_iff S.hN).mp h.2.2).symm
          simp [hn]) (fun h ↦ (h hc).elim),
        Finset.sum_eq_single (flVec N x, flVec N y) (fun p _ hne ↦ by
          have hn : (x, y, z) ∉ cellPt (flVec N z) p := fun h ↦ hne (Prod.ext
            ((mem_gridCell_iff S.hN).mp h.1).symm ((mem_gridCell_iff S.hN).mp h.2.1).symm)
          simp [hn]) (fun h ↦ (h (Finset.mem_product.mpr ⟨ha, hb⟩)).elim),
        indicator_of_mem hmem]
    · simp only [indicator_of_notMem hw, ENNReal.ofReal_zero]; symm
      refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun p hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      have hn : (x, y, z) ∉ cellPt c p := fun ⟨hx, hy, hz⟩ ↦ hw
        ⟨(mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hx ▸ ha),
         (mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hy ▸ hb),
         (mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hz ▸ hc)⟩
      simp [hn]
  have h1 : ∫⁻ w, ENNReal.ofReal
      ((boxPt dX dY dZ R).indicator (fun u ↦ S.g (snapPt N u)) w) ∂volume = 1 := by
    have := hP_prob.measure_univ; rwa [withDensity_apply _ .univ, Measure.restrict_univ] at this
  simp_rw [hdens] at h1
  rw [lintegral_finsetSum _ fun c _ ↦ Finset.measurable_sum _ fun p _ ↦
    measurable_const.indicator (hcell_m c p)] at h1
  rw [show S.rn = fun z ↦ ∑ c ∈ gridIdx dZ R N,
      (gridCell dZ N c).indicator (fun _ ↦ ENNReal.ofReal (S.sMarg c)) z from rfl,
    lintegral_finsetSum _ fun c _ ↦ measurable_const.indicator (measurableSet_gridCell dZ N c),
    ← h1]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lintegral_finsetSum _ fun p _ ↦ measurable_const.indicator (hcell_m c p),
    lintegral_indicator (measurableSet_gridCell dZ N c), lintegral_const,
    Measure.restrict_apply .univ, univ_inter]
  have hp_eq : ∀ p ∈ IXY, (∫⁻ w, (cellPt c p).indicator
      (fun _ ↦ ENNReal.ofReal (S.g (ptIdx N p.1, ptIdx N p.2, ptIdx N c))) w ∂volume) =
      ENNReal.ofReal (S.mWt c p) * volume (gridCell dZ N c) := fun p _ ↦ by
    rw [lintegral_indicator (hcell_m c p), lintegral_const, Measure.restrict_apply .univ,
      univ_inter, volume_prod₃, volume_gridCell S.hN p.1, volume_gridCell S.hN p.2,
      ← mul_assoc, ← mul_assoc]
    dsimp only [CombCtx.mWt]; have := S.hN
    rw [← ENNReal.ofReal_mul (S.hg_pos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (S.hg_pos _).le (by positivity))]
  rw [Finset.sum_congr rfl hp_eq, ← Finset.sum_mul]
  dsimp only [CombCtx.sMarg]
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ (S.mWt_pos c p).le]

private noncomputable def combEquiv (dX dY R N : ℕ) :
    Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card ≃ (gridIdx dX R N ×ˢ gridIdx dY R N) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

private lemma combLen_pos {dX dY R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    1 ≤ (gridIdx dX R N ×ˢ gridIdx dY R N).card :=
  Finset.card_pos.mpr
    ⟨(0, 0), Finset.mem_product.mpr ⟨gridIdx_zero_mem hR hN, gridIdx_zero_mem hR hN⟩⟩

private noncomputable def CombCtx.wWt {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) (j : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card) : ℝ :=
  S.mWt c (combEquiv dX dY R N j).1 / S.sMarg c

private lemma CombCtx.wWt_nonneg {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) (j : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card) : 0 ≤ S.wWt c j :=
  div_nonneg (S.mWt_pos c _).le (S.sMarg_pos c).le

private lemma CombCtx.wWt_sum {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) : ∑ j, S.wWt c j = 1 := by
  dsimp [CombCtx.wWt]
  rw [← Finset.sum_div, Fintype.sum_equiv (combEquiv dX dY R N) _ (fun p ↦ S.mWt c p.1)
    fun _ ↦ rfl, Finset.sum_coe_sort (gridIdx dX R N ×ˢ gridIdx dY R N) (fun p ↦ S.mWt c p)]
  exact div_self (S.sMarg_pos c).ne'

private noncomputable def CombCtx.sliceSet {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) (j : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card) : Set (Fin dZ → ℝ) :=
  gridCell dZ N c ∩
    (fun z ↦ Int.fract (((N * m : ℕ) : ℝ) * z ⟨0, S.hdZ⟩)) ⁻¹' combIco (S.wWt c) j

private lemma CombCtx.measurableSet_sliceSet {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (c : Fin dZ → ℤ) (j : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card) :
    MeasurableSet (S.sliceSet c j) :=
  (measurableSet_gridCell dZ N c).inter (measurableSet_Ico.preimage
    (measurable_fract.comp (measurable_const.mul (measurable_pi_apply _))))

private lemma CombCtx.disjoint_sliceSet {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    {c₁ c₂ : Fin dZ → ℤ} {j₁ j₂ : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card}
    (hne : (c₁, j₁) ≠ (c₂, j₂)) : Disjoint (S.sliceSet c₁ j₁) (S.sliceSet c₂ j₂) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hne <| by
    have hceq := ((mem_gridCell_iff S.hN).mp hz1.1).symm.trans ((mem_gridCell_iff S.hN).mp hz2.1)
    subst hceq; exact Prod.ext rfl (by_contra fun hj ↦
      Set.disjoint_left.mp (disjoint_combIco (S.wWt_nonneg c₁) hj) hz1.2 hz2.2)

private noncomputable def CombCtx.kern {dX dY dZ R N m d : ℕ} (S : CombCtx dX dY dZ R N m)
    (idx : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card → Fin d → ℤ)
    (z : Fin dZ → ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  (∑ c ∈ gridIdx dZ R N, ∑ j, (S.sliceSet c j).indicator 1 z * boxPdf N (idx j) x) +
    (boxIco dZ R)ᶜ.indicator 1 z * (unitBox 0 1 d).indicator 1 x

private lemma CombCtx.measurable_kern {dX dY dZ R N m d : ℕ} (S : CombCtx dX dY dZ R N m)
    (idx : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card → Fin d → ℤ) :
    Measurable fun p : (Fin dZ → ℝ) × (Fin d → ℝ) ↦ S.kern idx p.1 p.2 :=
  (Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((measurable_const.indicator (S.measurableSet_sliceSet c j)).comp measurable_fst).mul
      ((measurable_const.indicator (measurableSet_gridCell d N (idx j))).comp measurable_snd)).add
    (((measurable_const.indicator (measurableSet_unitBox _ _ dZ).compl).comp measurable_fst).mul
      ((measurable_const.indicator (measurableSet_unitBox 0 1 d)).comp measurable_snd))

private lemma CombCtx.kern_eval {dX dY dZ R N m d : ℕ} (S : CombCtx dX dY dZ R N m)
    (idx : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card → Fin d → ℤ)
    {c : Fin dZ → ℤ} {j : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card} {z : Fin dZ → ℝ}
    (hc : c ∈ gridIdx dZ R N) (hz : z ∈ S.sliceSet c j) (x : Fin d → ℝ) :
    S.kern idx z x = boxPdf N (idx j) x := by
  have hzB : z ∉ (boxIco dZ R)ᶜ := fun h ↦
    h ((mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hz.1 ▸ hc))
  dsimp only [CombCtx.kern]
  rw [indicator_of_notMem hzB, zero_mul, add_zero,
    Finset.sum_eq_single c (fun c' _ hne ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp [Set.disjoint_left.mp (S.disjoint_sliceSet fun h ↦ hne (congrArg Prod.fst h).symm) hz])
      (fun h ↦ (h hc).elim),
    Finset.sum_eq_single j (fun j' _ hne ↦ by
      simp [Set.disjoint_left.mp (S.disjoint_sliceSet fun h ↦ hne (congrArg Prod.snd h).symm) hz])
      (fun h ↦ (h (Finset.mem_univ _)).elim), indicator_of_mem hz, Pi.one_apply, one_mul]

private lemma CombCtx.lintegral_kern {dX dY dZ R N m d : ℕ} (S : CombCtx dX dY dZ R N m)
    (idx : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card → Fin d → ℤ) (z : Fin dZ → ℝ) :
    ∫⁻ x, S.kern idx z x ∂volume = 1 := by
  by_cases hz : z ∈ boxIco dZ R
  · obtain ⟨j, hj⟩ := exists_mem_combIco (combLen_pos S.hR S.hN) (S.wWt_sum (flVec N z))
      ⟨Int.fract_nonneg (((N * m : ℕ) : ℝ) * z ⟨0, S.hdZ⟩), Int.fract_lt_one _⟩
    simp_rw [S.kern_eval idx ((mem_boxIco_iff_flVec S.hN).mp hz)
      ⟨(mem_gridCell_iff S.hN).mpr rfl, hj⟩]
    exact lintegral_boxPdf S.hN _
  · have h0 : ∀ x, S.kern idx z x = (unitBox 0 1 d).indicator 1 x := fun x ↦ by
      have hzs : ∀ c ∈ gridIdx dZ R N, ∀ j, z ∉ S.sliceSet c j := fun c hc _ hzj ↦
        hz ((mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hzj.1 ▸ hc))
      have hsum0 : (∑ c ∈ gridIdx dZ R N, ∑ j,
          (S.sliceSet c j).indicator 1 z * boxPdf N (idx j) x) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hzs c hc j]
      simp [CombCtx.kern, hz, hsum0]
    simp_rw [h0]
    rw [lintegral_indicator_one (measurableSet_unitBox 0 1 d)]; simp [volume_unitBox zero_le_one]

private noncomputable def CombCtx.kX {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m) :
    (Fin dZ → ℝ) → (Fin dX → ℝ) → ℝ≥0∞ := S.kern fun j ↦ (combEquiv dX dY R N j).1.1

private noncomputable def CombCtx.kY {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m) :
    (Fin dZ → ℝ) → (Fin dY → ℝ) → ℝ≥0∞ := S.kern fun j ↦ (combEquiv dX dY R N j).1.2

private noncomputable def CombCtx.qn {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (w : Pt dX dY dZ) : ℝ≥0∞ := S.rn w.2.2 * S.kX w.2.2 w.1 * S.kY w.2.2 w.2.1

private lemma CombCtx.measurable_qn {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m) :
    Measurable fun w : Pt dX dY dZ ↦ S.rn w.2.2 * S.kX w.2.2 w.1 * S.kY w.2.2 w.2.1 := by
  have hm_rn : Measurable fun w : Pt dX dY dZ ↦ S.rn w.2.2 :=
    S.measurable_rn.comp measurable_snd.snd
  have hm_k : ∀ {d : ℕ} (idx : Fin (gridIdx dX R N ×ˢ gridIdx dY R N).card → Fin d → ℤ)
      (proj : Pt dX dY dZ → Fin d → ℝ), Measurable proj →
      Measurable fun w : Pt dX dY dZ ↦ S.kern idx w.2.2 (proj w) := fun idx proj hp ↦ by
    unfold CombCtx.kern
    refine (Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_).add ?_
    · exact ((measurable_const.indicator (S.measurableSet_sliceSet c j)).comp
        measurable_snd.snd).mul
        ((measurable_const.indicator (measurableSet_gridCell _ N (idx j))).comp hp)
    · exact ((measurable_const.indicator (measurableSet_unitBox _ _ dZ).compl).comp
        measurable_snd.snd).mul
        ((measurable_const.indicator (measurableSet_unitBox 0 1 _)).comp hp)
  exact (hm_rn.mul (hm_k _ Prod.fst measurable_fst)).mul (hm_k _ (fun w ↦ w.2.1) measurable_snd.fst)

private lemma CombCtx.boxPdf_mul_eq_zero {dX dY N : ℕ} (hN : 1 ≤ N)
    {a₀ p1 : Fin dX → ℤ} {b₀ p2 : Fin dY → ℤ} {x : Fin dX → ℝ} {y : Fin dY → ℝ}
    (hx : x ∈ gridCell dX N a₀) (hy : y ∈ gridCell dY N b₀) (hne : (p1, p2) ≠ (a₀, b₀)) :
    boxPdf N p1 x * boxPdf N p2 y = 0 := by
  by_cases h1 : p1 = a₀
  · have h2 : p2 ≠ b₀ := fun h2 ↦ hne (Prod.ext h1 h2)
    simp [boxPdf, Set.disjoint_left.mp (disjoint_gridCell hN h2.symm) hy]
  · have h1' : a₀ ≠ p1 := fun h ↦ h1 h.symm
    simp [boxPdf, Set.disjoint_left.mp (disjoint_gridCell hN h1') hx]

private lemma CombCtx.qn_le {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m) (w : Pt dX dY dZ) :
    S.qn w ≤ (boxPt dX dY dZ R).indicator (fun _ ↦ ENNReal.ofReal
      (max (max 1 S.C_g) (((gridIdx dX R N ×ˢ gridIdx dY R N).card : ℝ) * S.C_g *
        (N : ℝ) ^ (dX + dY)))) w := by
  have hCg_pos : 0 < S.C_g := (S.hg_pos 0).trans_le (S.hg_bdd 0)
  rcases w with ⟨x, y, z⟩
  by_cases hz : z ∈ boxIco dZ R
  · have hc₀ : flVec N z ∈ gridIdx dZ R N := (mem_boxIco_iff_flVec S.hN).mp hz
    obtain ⟨j₀, hj₀⟩ := exists_mem_combIco (combLen_pos S.hR S.hN) (S.wWt_sum (flVec N z))
      ⟨Int.fract_nonneg (((N * m : ℕ) : ℝ) * z ⟨0, S.hdZ⟩), Int.fract_lt_one _⟩
    have hz0 : z ∈ S.sliceSet (flVec N z) j₀ := ⟨(mem_gridCell_iff S.hN).mpr rfl, hj₀⟩
    have hq : S.qn (x, y, z) = ENNReal.ofReal (S.sMarg (flVec N z)) *
        boxPdf N (combEquiv dX dY R N j₀).1.1 x *
        boxPdf N (combEquiv dX dY R N j₀).1.2 y := by
      dsimp [CombCtx.qn, CombCtx.kX, CombCtx.kY]
      rw [S.rn_eval hc₀ hz0.1, S.kern_eval _ hc₀ hz0 x, S.kern_eval _ hc₀ hz0 y]
    rw [hq]
    by_cases hw : (x, y, z) ∈ boxPt dX dY dZ R
    · rw [indicator_of_mem hw]
      have hS_le : S.sMarg (flVec N z) ≤
          ((gridIdx dX R N ×ˢ gridIdx dY R N).card : ℝ) * S.C_g := by
        calc ∑ p ∈ gridIdx dX R N ×ˢ gridIdx dY R N, S.mWt (flVec N z) p
            ≤ ∑ _ ∈ gridIdx dX R N ×ˢ gridIdx dY R N, S.C_g := Finset.sum_le_sum fun p _ ↦ by
              have h1 : (1 / (N : ℝ)) ^ dX ≤ 1 := pow_le_one₀ (by positivity)
                (div_le_one_of_le₀ (by exact_mod_cast S.hN) (by positivity))
              have h2 : (1 / (N : ℝ)) ^ dY ≤ 1 := pow_le_one₀ (by positivity)
                (div_le_one_of_le₀ (by exact_mod_cast S.hN) (by positivity))
              dsimp [CombCtx.mWt]; have := S.hN
              nlinarith [S.hg_bdd (ptIdx N p.1, ptIdx N p.2, ptIdx N (flVec N z)),
                mul_le_mul (S.hg_bdd (ptIdx N p.1, ptIdx N p.2, ptIdx N (flVec N z))) h1
                  (by positivity) hCg_pos.le,
                mul_le_mul (mul_le_mul (S.hg_bdd (ptIdx N p.1, ptIdx N p.2, ptIdx N (flVec N z))) h1
                  (by positivity) hCg_pos.le) h2 (by positivity) (by positivity)]
          _ = ((gridIdx dX R N ×ˢ gridIdx dY R N).card : ℝ) * S.C_g := by simp
      have hbx : ∀ {d' : ℕ} (a : Fin d' → ℤ) (u : Fin d' → ℝ),
          boxPdf N a u ≤ ENNReal.ofReal ((N : ℝ) ^ d') := fun a u ↦ by
        by_cases hu : u ∈ gridCell _ N a <;> simp [boxPdf, hu]
      calc ENNReal.ofReal (S.sMarg (flVec N z)) *
            boxPdf N (combEquiv dX dY R N j₀).1.1 x * boxPdf N (combEquiv dX dY R N j₀).1.2 y
          ≤ ENNReal.ofReal (((gridIdx dX R N ×ˢ gridIdx dY R N).card : ℝ) * S.C_g) *
              ENNReal.ofReal ((N : ℝ) ^ dX) * ENNReal.ofReal ((N : ℝ) ^ dY) := by
              gcongr <;> exact hbx _ _
        _ = ENNReal.ofReal (((gridIdx dX R N ×ˢ gridIdx dY R N).card : ℝ) * S.C_g *
              (N : ℝ) ^ (dX + dY)) := by
              have := S.hN
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                pow_add]; ring_nf
        _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · rcases Finset.mem_product.mp (combEquiv dX dY R N j₀).2 with ⟨ha, hb⟩
      by_cases hxa : x ∈ gridCell dX N (combEquiv dX dY R N j₀).1.1
      · have hyb : y ∉ gridCell dY N (combEquiv dX dY R N j₀).1.2 := fun hyb ↦ hw
          ⟨(mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hxa ▸ ha),
           (mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hyb ▸ hb), hz⟩
        simp [boxPdf, hyb, hw]
      · simp [boxPdf, hxa, hw]
  · have hrn0 : S.rn z = 0 := Finset.sum_eq_zero fun c hc ↦ by
      simp [show z ∉ gridCell dZ N c from fun hzc ↦
        hz ((mem_boxIco_iff_flVec S.hN).mpr ((mem_gridCell_iff S.hN).mp hzc ▸ hc))]
    simp [CombCtx.qn, hrn0]

private lemma CombCtx.withDensity_qn_box_eq {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (a' : Fin dX → ℤ) (b' : Fin dY → ℤ) (c' : Fin dZ → ℤ) :
    (volume.withDensity S.qn)
        (gridCell dX (N * m) a' ×ˢ gridCell dY (N * m) b' ×ˢ gridCell dZ (N * m) c') =
      (volume.withDensity fun w ↦
        ENNReal.ofReal ((boxPt dX dY dZ R).indicator (fun w ↦ S.g (snapPt N w)) w))
        (gridCell dX (N * m) a' ×ˢ gridCell dY (N * m) b' ×ˢ gridCell dZ (N * m) c') := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by have := S.hN; omega : N ≠ 0)
  have hM : 1 ≤ N * m := Nat.mul_pos S.hN S.hm
  let A' := gridCell dX (N * m) a'; let B' := gridCell dY (N * m) b'
  let C' := gridCell dZ (N * m) c'
  let a₀ : Fin dX → ℤ := fun i ↦ a' i / (m : ℤ); let b₀ : Fin dY → ℤ := fun i ↦ b' i / (m : ℤ)
  let c₀ : Fin dZ → ℤ := fun i ↦ c' i / (m : ℤ)
  have hA' := measurableSet_gridCell dX (N * m) a'
  have hB' := measurableSet_gridCell dY (N * m) b'
  have hC' := measurableSet_gridCell dZ (N * m) c'
  have hsubA : A' ⊆ gridCell dX N a₀ := gridCell_sub_coarse S.hN S.hm a'
  have hsubB : B' ⊆ gridCell dY N b₀ := gridCell_sub_coarse S.hN S.hm b'
  have hsubC : C' ⊆ gridCell dZ N c₀ := gridCell_sub_coarse S.hN S.hm c'
  by_cases hcase : (a₀, b₀) ∈ gridIdx dX R N ×ˢ gridIdx dY R N ∧ c₀ ∈ gridIdx dZ R N
  · rcases hcase with ⟨hab₀, hc₀⟩; rcases Finset.mem_product.mp hab₀ with ⟨ha₀, hb₀⟩
    let j₀ := (combEquiv dX dY R N).symm ⟨(a₀, b₀), hab₀⟩
    have hj₀ : (combEquiv dX dY R N j₀).1 = (a₀, b₀) :=
      congrArg Subtype.val ((combEquiv dX dY R N).apply_symm_apply _)
    let H := A' ×ˢ B' ×ˢ (C' ∩ S.sliceSet c₀ j₀)
    have hH_m : MeasurableSet H := hA'.prod (hB'.prod (hC'.inter (S.measurableSet_sliceSet c₀ j₀)))
    have hqn_on : ∀ w ∈ A' ×ˢ B' ×ˢ C', S.qn w = H.indicator
        (fun _ ↦ ENNReal.ofReal (S.sMarg c₀ * (N : ℝ) ^ dX * (N : ℝ) ^ dY)) w := by
      intro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
      obtain ⟨j, hj⟩ := exists_mem_combIco (combLen_pos S.hR S.hN) (S.wWt_sum c₀)
        ⟨Int.fract_nonneg (((N * m : ℕ) : ℝ) * z ⟨0, S.hdZ⟩), Int.fract_lt_one _⟩
      have hzj : z ∈ S.sliceSet c₀ j := ⟨hsubC hz, hj⟩
      dsimp [CombCtx.qn, CombCtx.kX, CombCtx.kY]
      rw [S.rn_eval hc₀ (hsubC hz), S.kern_eval _ hc₀ hzj x, S.kern_eval _ hc₀ hzj y]
      by_cases hjj : j = j₀
      · subst hjj; have := S.hN
        rw [indicator_of_mem (show (x, y, z) ∈ H from ⟨hx, hy, hz, hzj⟩), hj₀, boxPdf, boxPdf,
          indicator_of_mem (hsubA hx), indicator_of_mem (hsubB hy),
          ← ENNReal.ofReal_mul (S.sMarg_pos c₀).le,
          ← ENNReal.ofReal_mul (mul_nonneg (S.sMarg_pos c₀).le (by positivity))]
      · have hmH : (x, y, z) ∉ H := fun ⟨_, _, _, hz0⟩ ↦
          Set.disjoint_left.mp (disjoint_combIco (S.wWt_nonneg c₀) hjj) hzj.2 hz0.2
        have hne_ab : (combEquiv dX dY R N j).1 ≠ (a₀, b₀) := fun heq ↦
          hjj ((combEquiv dX dY R N).injective (Subtype.ext (heq.trans hj₀.symm)))
        rw [indicator_of_notMem hmH, mul_assoc,
          CombCtx.boxPdf_mul_eq_zero S.hN (hsubA hx) (hsubB hy) hne_ab, mul_zero]
    have hP_sub : (volume.withDensity fun w ↦ ENNReal.ofReal
        ((boxPt dX dY dZ R).indicator (fun w ↦ S.g (snapPt N w)) w)) (A' ×ˢ B' ×ˢ C') =
        ENNReal.ofReal (S.g (ptIdx N a₀, ptIdx N b₀, ptIdx N c₀)) * volume (A' ×ˢ B' ×ˢ C') := by
      rw [withDensity_apply _ (hA'.prod (hB'.prod hC')),
        setLIntegral_congr_fun (hA'.prod (hB'.prod hC')) fun w hw ↦
          congrArg ENNReal.ofReal (fStep_eq_val_on_cell S.hN ha₀ hb₀ hc₀
            (prod_mono hsubA (prod_mono hsubB hsubC) hw)),
        lintegral_const, Measure.restrict_apply .univ, univ_inter]
    have hsubH : H ⊆ A' ×ˢ B' ×ˢ C' := fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩
    rw [withDensity_apply _ (hA'.prod (hB'.prod hC')),
      setLIntegral_congr_fun (hA'.prod (hB'.prod hC')) hqn_on, setLIntegral_indicator hH_m,
      lintegral_const, Measure.restrict_apply .univ, univ_inter,
      inter_eq_self_of_subset_left hsubH, hP_sub, volume_prod₃, volume_prod₃]
    have hslice_eq : C' ∩ S.sliceSet c₀ j₀ = C' ∩
        (fun z ↦ Int.fract (((N * m : ℕ) : ℝ) * z ⟨0, S.hdZ⟩)) ⁻¹' combIco (S.wWt c₀) j₀ := by
      ext z; simp only [CombCtx.sliceSet, mem_inter_iff]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hsubC h1, h3⟩⟩
    rw [hslice_eq,
      volume_gridCell_inter_fract_combIco S.hdZ hM (S.wWt_nonneg c₀) (S.wWt_sum c₀) j₀ c']
    have hw_val : S.sMarg c₀ * (N : ℝ) ^ dX * (N : ℝ) ^ dY * S.wWt c₀ j₀ =
        S.g (ptIdx N a₀, ptIdx N b₀, ptIdx N c₀) := by
      dsimp only [CombCtx.wWt, CombCtx.mWt]; rw [hj₀]
      have hS_ne : S.sMarg c₀ ≠ 0 := (S.sMarg_pos c₀).ne'
      simp only [one_div, inv_pow]; field_simp [hS_ne, hN_ne]
    have := S.hN
    calc ENNReal.ofReal (S.sMarg c₀ * (N : ℝ) ^ dX * (N : ℝ) ^ dY) *
          (volume A' * (volume B' * (ENNReal.ofReal (S.wWt c₀ j₀) * volume C')))
        = (ENNReal.ofReal (S.sMarg c₀ * (N : ℝ) ^ dX * (N : ℝ) ^ dY) *
            ENNReal.ofReal (S.wWt c₀ j₀)) * (volume A' * (volume B' * volume C')) := by ring
      _ = ENNReal.ofReal (S.g (ptIdx N a₀, ptIdx N b₀, ptIdx N c₀)) *
            (volume A' * (volume B' * volume C')) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (S.sMarg_pos c₀).le
              (by positivity)) (by positivity)), hw_val]
  · have hQ0 : (volume.withDensity S.qn) (A' ×ˢ B' ×ˢ C') = 0 := by
      rw [withDensity_apply _ (hA'.prod (hB'.prod hC'))]
      refine (setLIntegral_congr_fun (hA'.prod (hB'.prod hC')) fun w hw ↦ ?_).trans lintegral_zero
      rcases w with ⟨x, y, z⟩; rcases hw with ⟨hx, hy, hz⟩
      by_cases hc₀ : c₀ ∈ gridIdx dZ R N
      · have hab₀ : (a₀, b₀) ∉ gridIdx dX R N ×ˢ gridIdx dY R N := fun h ↦ hcase ⟨h, hc₀⟩
        obtain ⟨j, hj⟩ := exists_mem_combIco (combLen_pos S.hR S.hN) (S.wWt_sum c₀)
          ⟨Int.fract_nonneg (((N * m : ℕ) : ℝ) * z ⟨0, S.hdZ⟩), Int.fract_lt_one _⟩
        have hzj : z ∈ S.sliceSet c₀ j := ⟨hsubC hz, hj⟩
        dsimp [CombCtx.qn, CombCtx.kX, CombCtx.kY]
        rw [S.kern_eval _ hc₀ hzj x, S.kern_eval _ hc₀ hzj y, mul_assoc,
          CombCtx.boxPdf_mul_eq_zero S.hN (hsubA hx) (hsubB hy)
            (fun heq ↦ hab₀ (heq ▸ (combEquiv dX dY R N j).2)), mul_zero]
      · have hrn0 : S.rn z = 0 := Finset.sum_eq_zero fun c hc ↦ by
          have hne : c ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hc)
          simp [Set.disjoint_left.mp (disjoint_gridCell S.hN hne.symm) (hsubC hz)]
        simp [CombCtx.qn, hrn0]
    have hP0 : (volume.withDensity fun w ↦ ENNReal.ofReal
        ((boxPt dX dY dZ R).indicator (fun w ↦ S.g (snapPt N w)) w)) (A' ×ˢ B' ×ˢ C') = 0 := by
      rw [withDensity_apply _ (hA'.prod (hB'.prod hC'))]
      refine (setLIntegral_congr_fun (hA'.prod (hB'.prod hC')) fun w hw ↦ ?_).trans lintegral_zero
      rcases w with ⟨x, y, z⟩; rcases hw with ⟨hx, hy, hz⟩
      have hnB : (x, y, z) ∉ boxPt dX dY dZ R := fun ⟨hbx, hby, hbz⟩ ↦ hcase ⟨Finset.mem_product.mpr
        ⟨(mem_gridCell_iff S.hN).mp (hsubA hx) ▸ (mem_boxIco_iff_flVec S.hN).mp hbx,
         (mem_gridCell_iff S.hN).mp (hsubB hy) ▸ (mem_boxIco_iff_flVec S.hN).mp hby⟩,
        (mem_gridCell_iff S.hN).mp (hsubC hz) ▸ (mem_boxIco_iff_flVec S.hN).mp hbz⟩
      simp [hnB]
    exact hQ0.trans hP0.symm

private lemma CombCtx.null_law {dX dY dZ R N m : ℕ} (S : CombCtx dX dY dZ R N m)
    (hP_prob : IsProbabilityMeasure (volume.withDensity fun w ↦
      ENNReal.ofReal ((boxPt dX dY dZ R).indicator (fun w ↦ S.g (snapPt N w)) w))) :
    let K := max (max 1 S.C_g) (((gridIdx dX R N ×ˢ gridIdx dY R N).card : ℝ) * S.C_g *
      (N : ℝ) ^ (dX + dY))
    ∃ qn : Pt dX dY dZ → ℝ≥0∞, Measurable qn ∧
      IsLebesgueContLaw (volume.withDensity qn) ∧ IsCondIndepLaw (volume.withDensity qn) ∧
      (∀ w, qn w ≤ (boxPt dX dY dZ R).indicator (fun _ ↦ ENNReal.ofReal K) w) ∧
      ∀ (a' : Fin dX → ℤ) (b' : Fin dY → ℤ) (c' : Fin dZ → ℤ),
        (volume.withDensity qn)
            (gridCell dX (N * m) a' ×ˢ gridCell dY (N * m) b' ×ˢ gridCell dZ (N * m) c') =
          (volume.withDensity fun w ↦
            ENNReal.ofReal ((boxPt dX dY dZ R).indicator (fun w ↦ S.g (snapPt N w)) w))
            (gridCell dX (N * m) a' ×ˢ gridCell dY (N * m) b' ×ˢ gridCell dZ (N * m) c') := by
  intro K
  have hkX : Measurable (Function.uncurry S.kX) := S.measurable_kern _
  have hkY : Measurable (Function.uncurry S.kY) := S.measurable_kern _
  have hfact := isLebesgueContLaw_and_isCondIndepLaw_withDensity_factorized S.measurable_rn
    hkX hkY (S.rn_lintegral hP_prob) (S.lintegral_kern _) (S.lintegral_kern _)
  exact ⟨fun w ↦ S.rn w.2.2 * S.kX w.2.2 w.1 * S.kY w.2.2 w.2.1, S.measurable_qn,
    hfact.1, hfact.2, S.qn_le, S.withDensity_qn_box_eq⟩

/-- **Shah–Peters hardness of nonparametric conditional independence testing**
(Shah and Peters 2020, *Annals of Statistics* 48(3), 1514–1538, Theorem 2): when `1 ≤ dZ`, any
`[0, 1]`-valued Borel measurable test `φ` whose Type I error is at most `α` over all
Lebesgue-absolutely-continuous conditionally independent laws has power at most `α` against every
Lebesgue-absolutely-continuous probability law `P`. -/
theorem shah_peters_conditional_independence_hardness
    {dX dY dZ : ℕ} (hdZ : 1 ≤ dZ) (n : ℕ) (α : ℝ)
    {φ : (Fin n → (Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)) → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ ω, φ ω ∈ Icc (0 : ℝ) 1)
    (h_null : ∀ Q : Measure ((Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)),
      IsLebesgueContLaw Q ∧ IsCondIndepLaw Q →
        ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ α)
    {P : Measure ((Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ))}
    (hP : IsLebesgueContLaw P) :
    ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ P) ≤ α := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let δ₁ : ℝ := ε / (3 * (n + 1 : ℝ))
  obtain ⟨R, N, g, C_g, hR, hN, hg_cont, hg_pos, hg_bdd, hf_int, hf_one, hf_tv⟩ :=
    exists_coarse_step_density hP (by positivity : 0 < δ₁)
  let B := boxPt dX dY dZ R
  let f_step : Pt dX dY dZ → ℝ := B.indicator fun w ↦ g (snapPt N w)
  have hf_nn : ∀ w, 0 ≤ f_step w := fun w ↦ by
    by_cases hw : w ∈ B <;> simp [f_step, hw, (hg_pos _).le]
  have hf_meas : Measurable f_step :=
    (hg_cont.measurable.comp (measurable_snapPt N)).indicator (measurableSet_boxPt dX dY dZ R)
  let P_step : Measure (Pt dX dY dZ) := volume.withDensity fun w ↦ ENNReal.ofReal (f_step w)
  have hP_step_prob : IsProbabilityMeasure P_step := ⟨by
    dsimp only [P_step]
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_one, ENNReal.ofReal_one]⟩
  have h_step1 : |∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ P) -
      ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ P_step)| < ε / 3 := by
    refine (abs_integral_pi_sub_le P P_step (by positivity) hf_tv n φ hφ_meas hφ_bdd).trans_lt ?_
    dsimp [δ₁]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  let K : ℝ := max (max 1 C_g)
    (((gridIdx dX R N ×ˢ gridIdx dY R N).card : ℝ) * C_g * (N : ℝ) ^ (dX + dY))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_left 1 C_g).trans (le_max_left _ _))
  have hf_le_K : ∀ w, ENNReal.ofReal (f_step w) ≤ B.indicator (fun _ ↦ ENNReal.ofReal K) w :=
    fun w ↦ by
      by_cases hw : w ∈ B
      · simp only [f_step, indicator_of_mem hw]
        exact ENNReal.ofReal_le_ofReal ((hg_bdd _).trans ((le_max_right 1 C_g).trans
          (le_max_left _ _)))
      · simp [f_step, hw]
  let Bn : Set (Fin n → Pt dX dY dZ) := univ.pi fun _ ↦ B
  have hBn : MeasurableSet Bn := MeasurableSet.univ_pi fun _ ↦ measurableSet_boxPt dX dY dZ R
  have hBn_fin : volume Bn < ∞ := by
    rw [show (volume : Measure (Fin n → Pt dX dY dZ)) = Measure.pi fun _ ↦ volume from rfl,
      Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ volume_boxPt_lt_top dX dY dZ R
  have hφR_int : Integrable (Bn.indicator φ) volume :=
    (integrable_indicator_iff hBn).mpr <| IntegrableOn.of_bound hBn_fin
      hφ_meas.aestronglyMeasurable.restrict 1 <| ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hφ_bdd ω).1]; exact (hφ_bdd ω).2
  let snapPi (M : ℕ) (ω : Fin n → Pt dX dY dZ) : Fin n → Pt dX dY dZ := fun i ↦ snapPt M (ω i)
  have hsnapPi_m : ∀ M, Measurable (snapPi M) := fun M ↦
    measurable_pi_iff.mpr fun i ↦ (measurable_snapPt M).comp (measurable_pi_apply i)
  have hsnapPi_d : ∀ {M : ℕ}, 1 ≤ M → ∀ ω, dist (snapPi M ω) ω ≤ 1 / (M : ℝ) := fun hM ω ↦
    (dist_pi_le_iff (by positivity)).mpr fun i ↦ dist_snapPt_le hM (ω i)
  have hlf_pt : IsLocallyFiniteMeasure (volume : Measure (Pt dX dY dZ)) := inferInstance
  have : ∀ _ : Fin n, IsLocallyFiniteMeasure (volume : Measure (Pt dX dY dZ)) := fun _ ↦ hlf_pt
  have : IsLocallyFiniteMeasure (volume : Measure (Fin n → Pt dX dY dZ)) :=
    Measure.pi.isLocallyFiniteMeasure
  obtain ⟨m, h_φ, hm, hh_φ_cont, hh_φ_bdd, hψ_int, hψ_err⟩ :=
    exists_snap_indicator_l1_approx (E := Fin n → Pt dX dY dZ) hsnapPi_m hsnapPi_d hBn hBn_fin
      hφR_int (fun ω hω ↦ indicator_of_notMem hω _) N hN
      (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) (pow_pos hK_pos n)))
  let M : ℕ := N * m; have hM : 1 ≤ M := Nat.mul_pos hN hm
  let ψ : (Fin n → Pt dX dY dZ) → ℝ := Bn.indicator fun ω ↦ h_φ (snapPi M ω)
  have hψ_meas : Measurable ψ := (hh_φ_cont.measurable.comp (hsnapPi_m M)).indicator hBn
  obtain ⟨C_φ, hC_φ⟩ := hh_φ_bdd
  have hψ_bdd : ∃ C : ℝ, ∀ ω, |ψ ω| ≤ C := ⟨max C_φ 0, fun ω ↦ by
    by_cases hω : ω ∈ Bn
    · simp only [ψ, indicator_of_mem hω]; exact (hC_φ _).trans (le_max_left _ _)
    · simp [ψ, hω]⟩
  have h_step2 : ∀ {qn : Pt dX dY dZ → ℝ≥0∞}, Measurable qn →
      IsProbabilityMeasure (volume.withDensity qn) →
      (∀ w, qn w ≤ B.indicator (fun _ ↦ ENNReal.ofReal K) w) →
      |∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity qn) -
        ∫ ω, ψ ω ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity qn)| < ε / 3 :=
    fun hqm _ hle ↦ by
      refine (abs_integral_pi_sub_le_of_withDensity_le (measurableSet_boxPt dX dY dZ R)
        (volume_boxPt_lt_top dX dY dZ R) hqm hK_pos.le hle hφ_meas hφ_bdd hψ_meas hψ_int
        hψ_bdd).trans_lt ?_
      have := mul_lt_mul_of_pos_left hψ_err (pow_pos hK_pos n)
      rwa [show K ^ n * (ε / (3 * K ^ n)) = ε / 3 by field_simp] at this
  have h_step2_P := h_step2 hf_meas.ennreal_ofReal hP_step_prob hf_le_K
  obtain ⟨qn, hqn_m, hQM_ac, hQM_ci, hqn_le, h_box_eq⟩ :=
    CombCtx.null_law ⟨g, hg_pos, C_g, hg_bdd, hdZ, hR, hN, hm⟩ hP_step_prob
  let Q_M : Measure (Pt dX dY dZ) := volume.withDensity qn
  have : IsProbabilityMeasure Q_M := hQM_ac.isProbabilityMeasure
  have h_step2_Q := h_step2 hqn_m this hqn_le
  have h_psi_eq : ∫ ω, ψ ω ∂(Measure.pi fun _ : Fin n ↦ Q_M) =
      ∫ ω, ψ ω ∂(Measure.pi fun _ : Fin n ↦ P_step) := by
    let flM : Pt dX dY dZ → (Fin dX → ℤ) × (Fin dY → ℤ) × (Fin dZ → ℤ) :=
      fun w ↦ (flVec M w.1, flVec M w.2.1, flVec M w.2.2)
    have hflM_m : Measurable flM := ((measurable_flVec M).comp measurable_fst).prodMk
      (((measurable_flVec M).comp measurable_snd.fst).prodMk
        ((measurable_flVec M).comp measurable_snd.snd))
    let toPt : (Fin dX → ℤ) × (Fin dY → ℤ) × (Fin dZ → ℤ) → Pt dX dY dZ := fun γ ↦
      (fun i ↦ (γ.1 i : ℝ) / M, fun i ↦ (γ.2.1 i : ℝ) / M, fun i ↦ (γ.2.2 i : ℝ) / M)
    have hfl_map : Q_M.map flM = P_step.map flM := Measure.ext_iff_singleton.mpr fun γ ↦ by
      have hpre : flM ⁻¹' {γ} =
          gridCell dX M γ.1 ×ˢ gridCell dY M γ.2.1 ×ˢ gridCell dZ M γ.2.2 := by
        ext ⟨x, y, z⟩; simp [flM, mem_gridCell_iff hM, Prod.ext_iff]
      rw [Measure.map_apply hflM_m (measurableSet_singleton γ),
        Measure.map_apply hflM_m (measurableSet_singleton γ), hpre, h_box_eq]
    have hsnap_map : Q_M.map (snapPt M) = P_step.map (snapPt M) := by
      have hcomp : snapPt (dX := dX) (dY := dY) (dZ := dZ) M = toPt ∘ flM := rfl
      rw [hcomp, ← Measure.map_map (measurable_of_countable toPt) hflM_m, hfl_map,
        Measure.map_map (measurable_of_countable toPt) hflM_m]
    have hpi_map : ∀ (μ : Measure (Pt dX dY dZ)) [IsProbabilityMeasure μ],
        Measure.map (fun ω i ↦ snapPt M (ω i)) (Measure.pi fun _ : Fin n ↦ μ) =
          Measure.pi fun _ : Fin n ↦ μ.map (snapPt M) := fun μ _ ↦
      Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ)
        fun _ ↦ (measurable_snapPt M).aemeasurable
    have hψ_comp : ∀ ω, ψ ω = Bn.indicator h_φ (snapPi M ω) := fun ω ↦ by
      have hiff : snapPi M ω ∈ Bn ↔ ω ∈ Bn := by
        simp only [Bn, mem_univ_pi, snapPi, B, boxPt, mem_prod, snapPt, snapVec_mem_boxIco_iff hM]
      by_cases hω : ω ∈ Bn <;> simp [ψ, hω, hiff.mpr, hiff]
    have h_ind_m : Measurable (Bn.indicator h_φ) := hh_φ_cont.measurable.indicator hBn
    simp_rw [hψ_comp]
    rw [← integral_map (hsnapPi_m M).aemeasurable h_ind_m.aestronglyMeasurable]
    change ∫ x, Bn.indicator h_φ x ∂Measure.map (fun ω i ↦ snapPt M (ω i))
        (Measure.pi fun _ : Fin n ↦ Q_M) = _
    rw [hpi_map Q_M, hsnap_map, ← hpi_map P_step]
    exact integral_map (hsnapPi_m M).aemeasurable h_ind_m.aestronglyMeasurable
  linarith [h_null Q_M ⟨hQM_ac, hQM_ci⟩, (abs_lt.mp h_step1).2, (abs_lt.mp h_step2_P).2,
    (abs_lt.mp h_step2_Q).1]

/-- Specialization of `shah_peters_conditional_independence_hardness` to Lebesgue-continuous
alternative laws `P` satisfying `¬ IsCondIndepLaw P`. -/
theorem shah_peters_conditional_independence_hardness_alternative
    {dX dY dZ : ℕ} (hdZ : 1 ≤ dZ) (n : ℕ) (α : ℝ)
    {φ : (Fin n → (Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)) → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ ω, φ ω ∈ Icc (0 : ℝ) 1)
    (h_null : ∀ Q : Measure ((Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)),
      IsLebesgueContLaw Q ∧ IsCondIndepLaw Q →
        ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ α)
    {P : Measure ((Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ))}
    (hP : IsLebesgueContLaw P ∧ ¬ IsCondIndepLaw P) :
    ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ P) ≤ α :=
  shah_peters_conditional_independence_hardness hdZ n α hφ_meas hφ_bdd h_null hP.1

end PeriodicCombHardness

section EuclideanCorollary

private def tripleIdxEquiv {d : ℕ} (hd : 3 ≤ d) :
    Fin 1 ⊕ (Fin 1 ⊕ Fin (d - 2)) ≃ Fin d where
  toFun
    | .inl _ => ⟨0, by omega⟩
    | .inr (.inl _) => ⟨1, by omega⟩
    | .inr (.inr k) => ⟨k.1 + 2, by omega⟩
  invFun i :=
    if i.1 = 0 then .inl 0 else if i.1 = 1 then .inr (.inl 0) else .inr (.inr ⟨i.1 - 2, by omega⟩)
  left_inv := by
    rintro (a | (b | k))
    · simp [Subsingleton.elim 0 a]
    · simp [Subsingleton.elim 0 b]
    · simp [show k.1 + 2 ≠ 1 by omega]
  right_inv i := by
    by_cases h0 : i.1 = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : i.1 = 1 <;> simp [h0, h1, Fin.ext_iff]; omega

private def finTripleEquiv {d : ℕ} (hd : 3 ≤ d) :
    (Fin d → ℝ) ≃ᵐ (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin (d - 2) → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (tripleIdxEquiv hd)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ (Fin 1 ⊕ Fin (d - 2)) ↦ ℝ))).trans
    ((MeasurableEquiv.refl (Fin 1 → ℝ)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin (d - 2) ↦ ℝ)))

private lemma volume_preserving_finTripleEquiv {d : ℕ} (hd : 3 ≤ d) :
    MeasurePreserving (finTripleEquiv hd) volume volume :=
  ((MeasurePreserving.id volume).prod (volume_measurePreserving_sumPiEquivProdPi _)).comp
    ((volume_measurePreserving_sumPiEquivProdPi _).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) (tripleIdxEquiv hd)).symm)

private def oneTripleEquiv (m : ℕ) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin m → ℝ) ≃ᵐ ℝ × ℝ × (Fin m → ℝ) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr
    ((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.refl (Fin m → ℝ)))

private lemma volume_preserving_oneTripleEquiv (m : ℕ) :
    MeasurePreserving (oneTripleEquiv m) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).prod
    ((volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume))

/-- Coordinate-splitting Borel isomorphism `(Fin d → ℝ) ≃ᵐ ℝ × ℝ × (Fin (d - 2) → ℝ)` for `3 ≤ d`,
sending `v` to `(v 0, v 1, (v 2, ..., v (d - 1)))`. -/
def euclideanTripleEquiv {d : ℕ} (hd : 3 ≤ d) :
    (Fin d → ℝ) ≃ᵐ ℝ × ℝ × (Fin (d - 2) → ℝ) :=
  (finTripleEquiv hd).trans (oneTripleEquiv (d - 2))

/-- Definitional unfolding of the underlying map of `euclideanTripleEquiv`. -/
theorem euclideanTripleEquiv_def {d : ℕ} (hd : 3 ≤ d) :
    ⇑(euclideanTripleEquiv hd) = fun v : Fin d → ℝ ↦
      (v ⟨0, by omega⟩, v ⟨1, by omega⟩, fun k ↦ v ⟨k.1 + 2, by omega⟩) := by
  ext v <;> rfl

/-- Evaluation of `euclideanTripleEquiv` at `v : Fin d → ℝ`. -/
@[simp, grind =]
theorem euclideanTripleEquiv_apply {d : ℕ} (hd : 3 ≤ d) (v : Fin d → ℝ) :
    euclideanTripleEquiv hd v =
      (v ⟨0, by omega⟩, v ⟨1, by omega⟩, fun k ↦ v ⟨k.1 + 2, by omega⟩) := by
  rw [euclideanTripleEquiv_def]

/-- The coordinate-splitting Borel isomorphism `euclideanTripleEquiv` preserves `d`-dimensional
Lebesgue measure. -/
theorem volume_preserving_euclideanTripleEquiv {d : ℕ} (hd : 3 ≤ d) :
    MeasurePreserving (euclideanTripleEquiv hd) volume volume :=
  (volume_preserving_oneTripleEquiv (d - 2)).comp (volume_preserving_finTripleEquiv hd)

private lemma isLebesgueContLaw_map_equiv {E F : Type*} [MeasureSpace E] [MeasureSpace F]
    {e : E ≃ᵐ F} (he : MeasurePreserving e volume volume) {μ : Measure E}
    (hμ : IsLebesgueContLaw μ) : IsLebesgueContLaw (μ.map e) := by
  have : IsProbabilityMeasure μ := hμ.1
  refine ⟨inferInstance, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [e.map_apply]
  have h0 := he.measure_preimage hs.nullMeasurableSet; rw [hvol] at h0; exact hμ.2 h0

private lemma isCondIndepLaw_map_oneTripleEquiv {m : ℕ}
    {Q : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin m → ℝ))} (hQ : IsCondIndepLaw Q) :
    IsCondIndepLaw (Q.map (oneTripleEquiv m)) := by
  let e := oneTripleEquiv m
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hm₁ := Measurable.comap_le (measurable_snd.snd :
    Measurable fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin m → ℝ) ↦ w.2.2)
  have hm₂ := Measurable.comap_le (measurable_snd.snd :
    Measurable fun u : ℝ × ℝ × (Fin m → ℝ) ↦ u.2.2)
  have : IsFiniteMeasure (Q.trim hm₁) := isFiniteMeasure_trim hm₁
  have he_symm : MeasurePreserving e.symm (Q.map e) Q :=
    ⟨e.symm.measurable, by rw [Measure.map_map e.symm.measurable e.measurable]; simp⟩
  have hm_eq : (MeasurableSpace.comap (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin m → ℝ) ↦ w.2.2)
      inferInstance).comap e.symm =
      MeasurableSpace.comap (fun u : ℝ × ℝ × (Fin m → ℝ) ↦ u.2.2) inferInstance := by
    rw [MeasurableSpace.comap_comp]; rfl
  have hce : ∀ {A : Set (ℝ × ℝ × (Fin m → ℝ))}, MeasurableSet A →
      (fun u ↦ Q[(e ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun w ↦ w.2.2) inferInstance] (e.symm u)) =ᵐ[Q.map e]
        (Q.map e)[A.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun u ↦ u.2.2) inferInstance] := fun {A} hA ↦ by
    have h0 := (he_symm.condExp_comap hm₁ (f := (e ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)))
      (stronglyMeasurable_const.indicator (hA.preimage e.measurable)).aestronglyMeasurable).symm
    rw [hm_eq] at h0
    refine h0.trans (condExp_congr_ae (ae_of_all _ fun u ↦ ?_))
    by_cases hu : u ∈ A <;> simp [hu]
  refine ⟨inferInstance,
    (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd.fst).mpr
      fun s t hs ht ↦ ?_⟩
  let e1X := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hbase :=
    (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd.fst).mp
      hQ.condIndepFun (e1X ⁻¹' s) (e1X ⁻¹' t) (hs.preimage e1X.measurable)
      (ht.preimage e1X.measurable)
  let A_st := (fun u : ℝ × ℝ × (Fin m → ℝ) ↦ u.1) ⁻¹' s ∩ (fun u ↦ u.2.1) ⁻¹' t
  let A_s := (fun u : ℝ × ℝ × (Fin m → ℝ) ↦ u.1) ⁻¹' s
  let A_t := (fun u : ℝ × ℝ × (Fin m → ℝ) ↦ u.2.1) ⁻¹' t
  have hpush := he_symm.quasiMeasurePreserving.ae_eq_comp hbase
  filter_upwards [hce ((hs.preimage measurable_fst).inter (ht.preimage measurable_snd.fst)),
    hce (hs.preimage measurable_fst), hce (ht.preimage measurable_snd.fst), hpush]
    with u h1 h2 h3 h4
  change _ = (Q.map e)[A_s.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (fun u ↦ u.2.2) inferInstance] u *
    (Q.map e)[A_t.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (fun u ↦ u.2.2) inferInstance] u
  rw [← h1, ← h2, ← h3]; exact h4

/-- Euclidean `ℝ^d` corollary (`3 ≤ d`) of `shah_peters_conditional_independence_hardness`:
testing conditional independence of the first two coordinates given the remaining `d - 2`
coordinates on `Fin d → ℝ` has power at most `α` against every Lebesgue-absolutely-continuous
law. -/
theorem shah_peters_conditional_independence_hardness_euclidean
    {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (α : ℝ) {φ : (Fin n → Fin d → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ ω, φ ω ∈ Icc (0 : ℝ) 1)
    (h_null : ∀ Q : Measure (Fin d → ℝ),
      IsLebesgueContLaw Q ∧ IsCondIndepLaw (Q.map (euclideanTripleEquiv hd)) →
        ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ α)
    {P : Measure (Fin d → ℝ)} (hP : IsLebesgueContLaw P) :
    ∫ ω, φ ω ∂(Measure.pi fun _ : Fin n ↦ P) ≤ α := by
  let e1 := finTripleEquiv hd
  let en : (Fin n → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin (d - 2) → ℝ)) → Fin n → Fin d → ℝ :=
    fun ω i ↦ e1.symm (ω i)
  have hen_m : Measurable en :=
    measurable_pi_iff.mpr fun i ↦ e1.symm.measurable.comp (measurable_pi_apply i)
  have hpi_map : ∀ (μ : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin (d - 2) → ℝ)))
      [IsProbabilityMeasure μ],
      Measure.map (fun ω i ↦ e1.symm (ω i)) (Measure.pi fun _ : Fin n ↦ μ) =
        Measure.pi fun _ : Fin n ↦ μ.map e1.symm :=
    fun μ _ ↦ Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ)
      fun _ ↦ e1.symm.measurable.aemeasurable
  have hmain := shah_peters_conditional_independence_hardness (show 1 ≤ d - 2 by omega) n α
    (φ := fun ω ↦ φ (en ω)) (hφ_meas.comp hen_m) (fun ω ↦ hφ_bdd (en ω))
    (fun Q' ⟨hQ'_ac, hQ'_ci⟩ ↦ by
      have : IsProbabilityMeasure Q' := hQ'_ac.1
      rw [← integral_map hen_m.aemeasurable hφ_meas.aestronglyMeasurable]
      change ∫ x, φ x ∂Measure.map (fun ω i ↦ e1.symm (ω i)) (Measure.pi fun _ : Fin n ↦ Q') ≤ α
      rw [hpi_map Q']
      refine h_null (Q'.map e1.symm) ⟨isLebesgueContLaw_map_equiv
        (volume_preserving_finTripleEquiv hd).symm hQ'_ac, ?_⟩
      have hmap : (Q'.map e1.symm).map (euclideanTripleEquiv hd) =
          Q'.map (oneTripleEquiv (d - 2)) := by
        rw [euclideanTripleEquiv, Measure.map_map (e1.trans _).measurable e1.symm.measurable,
          show (e1.trans (oneTripleEquiv (d - 2)) : _ → _) ∘ e1.symm = oneTripleEquiv (d - 2) from
            funext fun w ↦ by simp [e1]]
      rw [hmap]; exact isCondIndepLaw_map_oneTripleEquiv hQ'_ci)
    (P := P.map e1) (isLebesgueContLaw_map_equiv (volume_preserving_finTripleEquiv hd) hP)
  have : IsProbabilityMeasure P := hP.1
  rw [← integral_map hen_m.aemeasurable hφ_meas.aestronglyMeasurable] at hmain
  change ∫ x, φ x ∂Measure.map (fun ω i ↦ e1.symm (ω i)) (Measure.pi fun _ : Fin n ↦ P.map e1) ≤
    α at hmain
  rw [hpi_map (P.map e1)] at hmain
  have hP_back : (P.map e1).map e1.symm = P := by
    rw [Measure.map_map e1.symm.measurable e1.measurable]; simp
  rwa [hP_back] at hmain

end EuclideanCorollary

end

end ProbabilityTheory
