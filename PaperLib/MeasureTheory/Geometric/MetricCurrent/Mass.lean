module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Minimal Mass Measures, Dual Total Mass, Fatou Semicontinuity, and Model Currents

This module develops the minimal mass measure `PaperLib.MeasureTheory.MetricCurrent1.massMeasure`
($\mu_T$), the Ambrosio–Kirchheim dual total mass
`PaperLib.MeasureTheory.MetricCurrent1.eTotalMass` and
`PaperLib.MeasureTheory.MetricCurrent1.totalMass` ($\mathbb{M}(T)$), scalar homogeneity and
subadditivity, sequential lower semicontinuity under pointwise convergence via Fatou's lemma on
$\mathbb{N}$, the pointwise-limit current constructor
`PaperLib.MeasureTheory.MetricCurrent1.ofTendsto`, and the canonical unit-interval $1$-current
`PaperLib.MeasureTheory.unitIntervalCurrent` on $\mathbb{R}$.

## Main definitions

- `PaperLib.MeasureTheory.MetricCurrent.massMeasure`,
  `PaperLib.MeasureTheory.MetricCurrent1.massMeasure`: minimal mass Borel measures $\mu_T$ for
  $k$-dimensional and $1$-dimensional metric currents.
- `PaperLib.MeasureTheory.MetricCurrent1.eTotalMass`,
  `PaperLib.MeasureTheory.MetricCurrent1.totalMass`: Ambrosio–Kirchheim dual extended-real and
  real-valued total mass $\mathbb{M}(T)$.
- `PaperLib.MeasureTheory.MetricCurrent1.ofTendsto`: pointwise-limit constructor for $1$-currents.
- `PaperLib.MeasureTheory.unitIntervalCurrent`: canonical unit-interval $1$-current
  $\llbracket [0, 1] \rrbracket \in \mathcal{M}_1(\mathbb{R})$.

## Main results

- `PaperLib.MeasureTheory.MetricCurrent.massMeasure_le_of_isMassDominatingMeasure`,
  `PaperLib.MeasureTheory.MetricCurrent1.massMeasure_le_of_isMassDominatingMeasure1`,
  `PaperLib.MeasureTheory.MetricCurrent1.massMeasure_smul`: minimality and scaling of $\mu_T$.
- `PaperLib.MeasureTheory.MetricCurrent1.abs_eval_le_totalMass`,
  `PaperLib.MeasureTheory.MetricCurrent1.totalMass_eq_zero_iff`,
  `PaperLib.MeasureTheory.MetricCurrent1.totalMass_add_le`,
  `PaperLib.MeasureTheory.MetricCurrent1.totalMass_smul`: evaluation bound and norm axioms for
  $\mathbb{M}(T)$.
- `PaperLib.MeasureTheory.MetricCurrent1.eTotalMass_le_liminf_of_tendsto`,
  `PaperLib.MeasureTheory.MetricCurrent1.totalMass_le_liminf_of_tendsto`,
  `PaperLib.MeasureTheory.MetricCurrent1.totalMass_le_of_tendsto`: Fatou sequential lower
  semicontinuity of total mass under pointwise convergence.
- `PaperLib.MeasureTheory.not_isBoundaryless_unitIntervalCurrent`,
  `PaperLib.MeasureTheory.unitIntervalCurrent_totalMass`: boundary and unit-mass witnesses for
  the canonical unit-interval $1$-current.

## References

- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  <https://doi.org/10.1007/978-3-642-62010-2>.
-/

namespace PaperLib.MeasureTheory

public section

open Set
open _root_.MeasureTheory
open scoped ENNReal Topology

section MassMeasureAndTotalMass

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The mass measure $\mu_T$ of a $k$-dimensional metric current $T \in \mathcal{M}_k(E)$,
defined as the lattice infimum in `Measure E` of all finite Borel measures dominating $T$. -/
@[expose] noncomputable def MetricCurrent.massMeasure {k : ℕ} (T : MetricCurrent E k) :
    Measure E :=
  sInf {μ : Measure E | IsMassDominatingMeasure T μ}

lemma MetricCurrent.massMeasure_le_of_isMassDominatingMeasure {k : ℕ} (T : MetricCurrent E k)
    {μ : Measure E} (hμ : IsMassDominatingMeasure T μ) : T.massMeasure ≤ μ :=
  sInf_le hμ

instance {k : ℕ} (T : MetricCurrent E k) : IsFiniteMeasure T.massMeasure := by
  rcases T.exists_massDominatingMeasure with ⟨μ, hμ⟩
  have := hμ.1
  exact isFiniteMeasure_of_le μ (T.massMeasure_le_of_isMassDominatingMeasure hμ)

/-- The mass measure $\mu_T$ of a $1$-dimensional metric current $T \in \mathcal{M}_1(E)$,
defined as the lattice infimum in `Measure E` of all finite Borel measures dominating $T$. -/
@[expose] noncomputable def MetricCurrent1.massMeasure (T : MetricCurrent1 E) : Measure E :=
  sInf {μ : Measure E | IsMassDominatingMeasure1 T μ}

/-- Minimality of $\mu_T$: for every finite Borel measure $\mu$ dominating $T$, $\mu_T \le \mu$. -/
theorem MetricCurrent1.massMeasure_le_of_isMassDominatingMeasure1 (T : MetricCurrent1 E)
    {μ : Measure E} (hμ : IsMassDominatingMeasure1 T μ) : T.massMeasure ≤ μ :=
  sInf_le hμ

instance (T : MetricCurrent1 E) : IsFiniteMeasure T.massMeasure := by
  rcases T.exists_massDominatingMeasure with ⟨μ, hμ⟩
  have := hμ.1
  exact isFiniteMeasure_of_le μ (T.massMeasure_le_of_isMassDominatingMeasure1 hμ)

@[simp]
lemma MetricCurrent1.massMeasure_zero : (0 : MetricCurrent1 E).massMeasure = 0 :=
  le_antisymm (massMeasure_le_of_isMassDominatingMeasure1 0 isMassDominatingMeasure1_zero)
    (Measure.zero_le _)


private lemma le_massMeasure_of_forall {T : MetricCurrent1 E} {ν : Measure E}
    (h : ∀ μ : Measure E, IsMassDominatingMeasure1 T.toFun μ → ν ≤ μ) : ν ≤ T.massMeasure :=
  le_sInf h

private lemma isMassDominatingMeasure1_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0)
    (T : MetricCurrent1 E) (μ : Measure E) :
    IsMassDominatingMeasure1 (c • T).toFun μ ↔
      IsMassDominatingMeasure1 T.toFun (ENNReal.ofReal |c|⁻¹ • μ) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hc_inv : 0 ≤ |c|⁻¹ := inv_nonneg.mpr hc_pos.le
  constructor
  · rintro ⟨_, hdom⟩
    refine ⟨⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
                exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩,
      fun ω ↦ ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc_inv, smul_eq_mul]
    have hω := hdom ω; change |c * T ω| ≤ lipConst ω.π * ∫ x, |ω.f x| ∂μ at hω
    rw [abs_mul] at hω
    have hmul := mul_le_mul_of_nonneg_left hω hc_inv
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by ring)
  · rintro ⟨_, hdom⟩
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      have hlt : (ENNReal.ofReal |c|⁻¹ • μ) univ < ⊤ := measure_lt_top _ univ
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hlt
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne'] at hlt
      exact lt_irrefl ⊤ hlt⟩
    refine ⟨hμ_fin, fun ω ↦ ?_⟩
    have hω := hdom ω
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc_inv, smul_eq_mul] at hω
    change |c * T ω| ≤ lipConst ω.π * ∫ x, |ω.f x| ∂μ; rw [abs_mul]
    calc |c| * |T ω| ≤ |c| * (lipConst ω.π * (|c|⁻¹ * ∫ x, |ω.f x| ∂μ)) :=
          mul_le_mul_of_nonneg_left hω hc_pos.le
      _ = lipConst ω.π * ∫ x, |ω.f x| ∂μ := by field_simp [hc_pos.ne']

/-- Scaling law for the mass measure of a $1$-current:
$\mu_{cT} = |c| \cdot \mu_T$ for every $c \in \mathbb{R}$. -/
theorem MetricCurrent1.massMeasure_smul (c : ℝ) (T : MetricCurrent1 E) :
    (c • T).massMeasure = ENNReal.ofReal |c| • T.massMeasure := by
  by_cases hc : c = 0
  · subst hc; have h0 : (0 : ℝ) • T = 0 := by ext ω; simp
    simp [h0]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hmul_inv : ENNReal.ofReal |c| * ENNReal.ofReal |c|⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
    have hinv_mul : ENNReal.ofReal |c|⁻¹ * ENNReal.ofReal |c| = 1 := by rw [mul_comm, hmul_inv]
    refine le_antisymm ?_ ?_
    · have hle : ENNReal.ofReal |c|⁻¹ • (c • T).massMeasure ≤ T.massMeasure :=
        le_massMeasure_of_forall fun μ hμ ↦ by
          have hdom : IsMassDominatingMeasure1 (c • T).toFun (ENNReal.ofReal |c| • μ) := by
            rw [isMassDominatingMeasure1_smul_of_ne_zero hc, smul_smul, hinv_mul, one_smul]
            exact hμ
          have h1 := (c • T).massMeasure_le_of_isMassDominatingMeasure1 hdom
          exact (fun s ↦ mul_le_mul_right (h1 s) _ : _ ≤ ENNReal.ofReal |c|⁻¹ • _).trans_eq
            (by rw [smul_smul, hinv_mul, one_smul])
      calc (c • T).massMeasure
          = ENNReal.ofReal |c| • (ENNReal.ofReal |c|⁻¹ • (c • T).massMeasure) := by
            rw [smul_smul, hmul_inv, one_smul]
        _ ≤ ENNReal.ofReal |c| • T.massMeasure := fun s ↦ mul_le_mul_right (hle s) _
    · exact le_massMeasure_of_forall fun μ hμ ↦ by
        have h1 := T.massMeasure_le_of_isMassDominatingMeasure1
          ((isMassDominatingMeasure1_smul_of_ne_zero hc T μ).mp hμ)
        exact (fun s ↦ mul_le_mul_right (h1 s) _ : _ ≤ ENNReal.ofReal |c| • _).trans_eq
          (by rw [smul_smul, hmul_inv, one_smul])

/-- Scaling law for the mass measure under nonnegative scalars $c \ge 0$. -/
lemma MetricCurrent1.massMeasure_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (T : MetricCurrent1 E) :
    (c • T).massMeasure = ENNReal.ofReal c • T.massMeasure := by
  rw [T.massMeasure_smul c, abs_of_nonneg hc]


/-- The extended-real total mass $\mathbb{M}(T) \in \mathbb{R}_{\ge 0}^\infty$ of a $1$-current
$T \in \mathcal{M}_1(E)$, defined via the Ambrosio–Kirchheim dual supremum. -/
@[expose] noncomputable def MetricCurrent1.eTotalMass (T : MetricCurrent1 E) : ℝ≥0∞ :=
  ⨆ (ω : ℕ → MetricForm1 E) (_ : IsAdmissibleMassSeq ω),
    ∑' p : ℕ, ENNReal.ofReal |T (ω p)|

/-- The real-valued total mass $\mathbb{M}(T) \in \mathbb{R}$ of a $1$-current
$T \in \mathcal{M}_1(E)$. -/
@[expose] noncomputable def MetricCurrent1.totalMass (T : MetricCurrent1 E) : ℝ :=
  T.eTotalMass.toReal

lemma MetricCurrent1.totalMass_def (T : MetricCurrent1 E) : T.totalMass = T.eTotalMass.toReal := rfl

lemma MetricCurrent1.totalMass_nonneg (T : MetricCurrent1 E) : 0 ≤ T.totalMass :=
  ENNReal.toReal_nonneg

@[simp]
lemma MetricCurrent1.eTotalMass_zero : (0 : MetricCurrent1 E).eTotalMass = 0 := by
  simp [MetricCurrent1.eTotalMass]

@[simp]
lemma MetricCurrent1.totalMass_zero : (0 : MetricCurrent1 E).totalMass = 0 := by
  simp [MetricCurrent1.totalMass]

lemma MetricCurrent1.eTotalMass_le_measure [BorelSpace E] (T : MetricCurrent1 E)
    {μ : Measure E} (hμ : IsMassDominatingMeasure1 T μ) : T.eTotalMass ≤ μ univ := by
  have := hμ.1
  refine iSup₂_le fun ω hω ↦ ?_
  have hterm (p : ℕ) : ENNReal.ofReal |T (ω p)| ≤ ∫⁻ x, ENNReal.ofReal |(ω p).f x| ∂μ := by
    have hle : |T (ω p)| ≤ ∫ x, |(ω p).f x| ∂μ :=
      (hμ.2 (ω p)).trans <|
        (mul_le_mul_of_nonneg_right (hω.1 p) (integral_nonneg fun _ ↦ abs_nonneg _)).trans_eq
          (one_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_abs_of_isBoundedLip μ (ω p).hf)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle
  calc ∑' p : ℕ, ENNReal.ofReal |T (ω p)|
      ≤ ∑' p : ℕ, ∫⁻ x, ENNReal.ofReal |(ω p).f x| ∂μ := tsum_le_tsum hterm
    _ = ∫⁻ x, (∑' p : ℕ, ENNReal.ofReal |(ω p).f x|) ∂μ :=
        (lintegral_tsum fun p ↦
          ((ω p).hf.continuous.abs.measurable.ennreal_ofReal).aemeasurable).symm
    _ ≤ ∫⁻ _ : E, (1 : ℝ≥0∞) ∂μ := lintegral_mono hω.2
    _ = μ univ := by simp

lemma MetricCurrent1.eTotalMass_ne_top [BorelSpace E] (T : MetricCurrent1 E) :
    T.eTotalMass ≠ ⊤ := by
  rcases T.exists_massDominatingMeasure with ⟨μ, hμ⟩
  have := hμ.1
  exact ne_top_of_le_ne_top (measure_ne_top μ univ) (T.eTotalMass_le_measure hμ)

/-- For every finite Borel measure $\mu$ dominating $T$, $\mathbb{M}(T) \le \mu(E)$. -/
theorem MetricCurrent1.totalMass_le_of_isMassDominatingMeasure1 [BorelSpace E]
    (T : MetricCurrent1 E) {μ : Measure E} (hμ : IsMassDominatingMeasure1 T μ) :
    T.totalMass ≤ μ.real univ := by
  have := hμ.1
  exact ENNReal.toReal_mono (measure_ne_top μ univ) (T.eTotalMass_le_measure hμ)

lemma MetricCurrent1.tsum_ofReal_abs_eval_le_eTotalMass (T : MetricCurrent1 E)
    {ω : ℕ → MetricForm1 E} (hω : IsAdmissibleMassSeq ω) :
    (∑' p : ℕ, ENNReal.ofReal |T (ω p)|) ≤ T.eTotalMass := le_iSup₂_of_le ω hω le_rfl

lemma MetricCurrent1.summable_abs_eval_of_admissible [BorelSpace E] (T : MetricCurrent1 E)
    {ω : ℕ → MetricForm1 E} (hω : IsAdmissibleMassSeq ω) : Summable (fun p : ℕ ↦ |T (ω p)|) :=
  (ENNReal.summable_toReal (ne_top_of_le_ne_top T.eTotalMass_ne_top
    (T.tsum_ofReal_abs_eval_le_eTotalMass hω))).congr fun _ ↦ ENNReal.toReal_ofReal (abs_nonneg _)

/-- For any admissible sequence $\omega_p = (f_p, \pi_p)$,
$\sum_{p=0}^\infty |T(f_p, \pi_p)| \le \mathbb{M}(T)$. -/
theorem MetricCurrent1.tsum_abs_eval_le_totalMass [BorelSpace E] (T : MetricCurrent1 E)
    {ω : ℕ → MetricForm1 E} (hω : IsAdmissibleMassSeq ω) :
    (∑' p : ℕ, |T (ω p)|) ≤ T.totalMass := by
  rw [MetricCurrent1.totalMass, ← ENNReal.ofReal_le_iff_le_toReal T.eTotalMass_ne_top,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (T.summable_abs_eval_of_admissible hω)]
  exact T.tsum_ofReal_abs_eval_le_eTotalMass hω

lemma MetricCurrent1.abs_eval_le_totalMass_of_le_one [BorelSpace E] (T : MetricCurrent1 E)
    (ω : MetricForm1 E) (hf : ∀ x : E, |ω.f x| ≤ 1) (hπ : lipConst ω.π ≤ 1) :
    |T ω| ≤ T.totalMass := by
  have h := T.tsum_abs_eval_le_totalMass (isAdmissibleMassSeq_single hπ hf)
  rw [tsum_eq_single 0 (fun p hp ↦ by simp [hp])] at h
  simpa using h

/-- Fundamental evaluation bound:
$|T(f, \pi)| \le \|f\|_\infty \mathrm{Lip}(\pi) \mathbb{M}(T)$ for $(f, \pi) \in \mathcal{D}^1(E)$.
-/
theorem MetricCurrent1.abs_eval_le_totalMass [BorelSpace E] (T : MetricCurrent1 E)
    (ω : MetricForm1 E) : |T ω| ≤ supNorm ω.f * lipConst ω.π * T.totalMass := by
  rcases eq_or_lt_of_le (supNorm_nonneg ω.f) with hf0 | hf_pos
  · rw [show ω = ⟨0, isBoundedLip_zero, ω.π, ω.hπ⟩ from
      MetricForm1.ext (ω.hf.eq_zero_of_supNorm_eq_zero hf0.symm) rfl, T.map_zero_left]; simp
  · rcases eq_or_lt_of_le (lipConst_nonneg ω.π) with hπ0 | hπ_pos
    · rcases isEmpty_or_nonempty E with _ | hne
      · rw [show ω = ⟨0, isBoundedLip_zero, ω.π, ω.hπ⟩ from
          MetricForm1.ext (Subsingleton.elim _ _) rfl, T.map_zero_left]; simp
      · obtain ⟨x₀⟩ := hne
        rw [T.locality ω (ω.π x₀) (fun x _ ↦ eq_of_lipConst_eq_zero ω.hπ hπ0.symm x x₀), abs_zero]
        exact mul_nonneg (mul_nonneg (supNorm_nonneg _) (lipConst_nonneg _)) T.totalMass_nonneg
    · let ω₀ : MetricForm1 E :=
        ⟨fun x ↦ (supNorm ω.f)⁻¹ * ω.f x, ω.hf.smul _,
          fun x ↦ (lipConst ω.π)⁻¹ * ω.π x, ω.hπ.smul _⟩
      have hbound := T.abs_eval_le_totalMass_of_le_one ω₀ (fun x ↦ by
          dsimp [ω₀]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hf_pos), inv_mul_le_iff₀ hf_pos, mul_one]
          exact ω.hf.abs_le_supNorm x)
        (by
          dsimp [ω₀]
          rw [lipConst_smul, abs_of_pos (inv_pos.mpr hπ_pos), inv_mul_cancel₀ hπ_pos.ne'])
      have heval : T ω₀ = (supNorm ω.f)⁻¹ * ((lipConst ω.π)⁻¹ * T ω) := by
        dsimp [ω₀]
        rw [T.map_smul_left (supNorm ω.f)⁻¹ ⟨ω.f, ω.hf, fun x ↦ (lipConst ω.π)⁻¹ * ω.π x,
          ω.hπ.smul _⟩, T.map_smul_right (lipConst ω.π)⁻¹ ω]
      rwa [heval, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hf_pos),
        abs_of_pos (inv_pos.mpr hπ_pos), ← mul_assoc, ← mul_inv,
        inv_mul_le_iff₀ (mul_pos hf_pos hπ_pos)] at hbound

/-- Definiteness of the total mass norm: $\mathbb{M}(T) = 0 \iff T = 0$. -/
theorem MetricCurrent1.totalMass_eq_zero_iff [BorelSpace E] (T : MetricCurrent1 E) :
    T.totalMass = 0 ↔ T = 0 :=
  ⟨fun h0 ↦ MetricCurrent1.ext fun ω ↦ by
    have hle := T.abs_eval_le_totalMass ω; rwa [h0, mul_zero, abs_nonpos_iff] at hle,
   fun h ↦ h ▸ totalMass_zero⟩

lemma MetricCurrent1.eTotalMass_add_le [BorelSpace E] (T₁ T₂ : MetricCurrent1 E) :
    (T₁ + T₂).eTotalMass ≤ T₁.eTotalMass + T₂.eTotalMass := by
  refine iSup₂_le fun ω hω ↦ ?_
  calc ∑' p : ℕ, ENNReal.ofReal |(T₁ + T₂) (ω p)|
      ≤ ∑' p : ℕ, (ENNReal.ofReal |T₁ (ω p)| + ENNReal.ofReal |T₂ (ω p)|) :=
        tsum_le_tsum fun p ↦ by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = (∑' p : ℕ, ENNReal.ofReal |T₁ (ω p)|) + ∑' p : ℕ, ENNReal.ofReal |T₂ (ω p)| := tsum_add
    _ ≤ T₁.eTotalMass + T₂.eTotalMass :=
        add_le_add (T₁.tsum_ofReal_abs_eval_le_eTotalMass hω)
          (T₂.tsum_ofReal_abs_eval_le_eTotalMass hω)

/-- Triangle inequality for total mass:
$\mathbb{M}(T_1 + T_2) \le \mathbb{M}(T_1) + \mathbb{M}(T_2)$. -/
theorem MetricCurrent1.totalMass_add_le [BorelSpace E] (T₁ T₂ : MetricCurrent1 E) :
    (T₁ + T₂).totalMass ≤ T₁.totalMass + T₂.totalMass := by
  rw [MetricCurrent1.totalMass, MetricCurrent1.totalMass, MetricCurrent1.totalMass,
    ← ENNReal.toReal_add T₁.eTotalMass_ne_top T₂.eTotalMass_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨T₁.eTotalMass_ne_top, T₂.eTotalMass_ne_top⟩)
    (T₁.eTotalMass_add_le T₂)

lemma MetricCurrent1.eTotalMass_smul (c : ℝ) (T : MetricCurrent1 E) :
    (c • T).eTotalMass = ENNReal.ofReal |c| * T.eTotalMass := by
  simp only [MetricCurrent1.eTotalMass, smul_apply, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    ENNReal.tsum_mul_left, ENNReal.mul_iSup]

@[simp]
lemma MetricCurrent1.totalMass_smul (c : ℝ) (T : MetricCurrent1 E) :
    (c • T).totalMass = |c| * T.totalMass := by
  rw [MetricCurrent1.totalMass, T.eTotalMass_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), MetricCurrent1.totalMass]

@[simp]
lemma MetricCurrent1.totalMass_neg (T : MetricCurrent1 E) : (-T).totalMass = T.totalMass := by
  change ((-1 : ℝ) • T).totalMass = T.totalMass; simp

lemma MetricCurrent1.totalMass_sub_le [BorelSpace E] (T₁ T₂ : MetricCurrent1 E) :
    (T₁ - T₂).totalMass ≤ T₁.totalMass + T₂.totalMass := by
  simpa [sub_eq_add_neg] using T₁.totalMass_add_le (-T₂)

lemma MetricCurrent1.totalMass_finset_sum_le [BorelSpace E] {ι : Type*} (s : Finset ι)
    (g : ι → MetricCurrent1 E) : (∑ i ∈ s, g i).totalMass ≤ ∑ i ∈ s, (g i).totalMass := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((g a).totalMass_add_le _).trans (add_le_add_right ih _)

/-- **Lower semicontinuity of extended total mass (Fatou's lemma on $\mathbb{N}$)**: if
$T_l(\omega) \to T(\omega)$ for all $\omega \in \mathcal{D}^1(E)$, then
$\mathbb{M}(T) \le \liminf_{l \to \infty} \mathbb{M}(T_l)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem MetricCurrent1.eTotalMass_le_liminf_of_tendsto {Tseq : ℕ → MetricCurrent1 E}
    {T : MetricCurrent1 E}
    (htend : ∀ ω : MetricForm1 E, Filter.Tendsto (fun l ↦ Tseq l ω) Filter.atTop (nhds (T ω))) :
    T.eTotalMass ≤ Filter.liminf (fun l ↦ (Tseq l).eTotalMass) Filter.atTop := by
  refine iSup₂_le fun ω hω ↦ ?_
  have hlim (p : ℕ) : Filter.liminf (fun l ↦ ENNReal.ofReal |Tseq l (ω p)|) Filter.atTop =
      ENNReal.ofReal |T (ω p)| :=
    ((ENNReal.continuous_ofReal.tendsto _).comp (htend (ω p)).abs).liminf_eq
  calc ∑' p : ℕ, ENNReal.ofReal |T (ω p)|
      = ∫⁻ p : ℕ, Filter.liminf (fun l ↦ ENNReal.ofReal |Tseq l (ω p)|) Filter.atTop
          ∂Measure.count := by rw [lintegral_count]; exact tsum_congr fun p ↦ (hlim p).symm
    _ ≤ Filter.liminf (fun l ↦ ∫⁻ p : ℕ, ENNReal.ofReal |Tseq l (ω p)| ∂Measure.count)
          Filter.atTop := lintegral_liminf_le' fun _ ↦ (measurable_of_countable _).aemeasurable
    _ = Filter.liminf (fun l ↦ ∑' p : ℕ, ENNReal.ofReal |Tseq l (ω p)|) Filter.atTop := by
        simp_rw [lintegral_count]
    _ ≤ Filter.liminf (fun l ↦ (Tseq l).eTotalMass) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun l ↦
          (Tseq l).tsum_ofReal_abs_eval_le_eTotalMass hω)

/-- Unconditional `ℝ≥0∞`-valued lower semicontinuity of total mass under pointwise convergence on
$\mathcal{D}^1(E)$. -/
theorem MetricCurrent1.ofReal_totalMass_le_liminf_of_tendsto [BorelSpace E]
    {Tseq : ℕ → MetricCurrent1 E} {T : MetricCurrent1 E}
    (htend : ∀ ω : MetricForm1 E, Filter.Tendsto (fun l ↦ Tseq l ω) Filter.atTop (nhds (T ω))) :
    ENNReal.ofReal T.totalMass ≤
      Filter.liminf (fun l ↦ ENNReal.ofReal (Tseq l).totalMass) Filter.atTop := by
  simpa only [MetricCurrent1.totalMass, ENNReal.ofReal_toReal T.eTotalMass_ne_top,
    fun l ↦ ENNReal.ofReal_toReal (Tseq l).eTotalMass_ne_top] using
    T.eTotalMass_le_liminf_of_tendsto htend

/-- Lower semicontinuity of real-valued total mass under pointwise convergence on
$\mathcal{D}^1(E)$ when $(\mathbb{M}(T_l))_l$ is bounded above. -/
theorem MetricCurrent1.totalMass_le_liminf_of_tendsto [BorelSpace E]
    {Tseq : ℕ → MetricCurrent1 E} {T : MetricCurrent1 E}
    (htend : ∀ ω : MetricForm1 E, Filter.Tendsto (fun l ↦ Tseq l ω) Filter.atTop (nhds (T ω)))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun l ↦ (Tseq l).totalMass)) :
    T.totalMass ≤ Filter.liminf (fun l ↦ (Tseq l).totalMass) Filter.atTop := by
  have h1 := T.ofReal_totalMass_le_liminf_of_tendsto htend
  have hnn : 0 ≤ Filter.liminf (fun l ↦ (Tseq l).totalMass) Filter.atTop :=
    Filter.le_liminf_of_le hbdd.isCobounded_ge
      (Filter.Eventually.of_forall fun l ↦ (Tseq l).totalMass_nonneg)
  have hmono : Filter.liminf (fun l ↦ ENNReal.ofReal (Tseq l).totalMass) Filter.atTop ≤
      ENNReal.ofReal (Filter.liminf (fun l ↦ (Tseq l).totalMass) Filter.atTop) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : Filter.liminf (fun l ↦ (Tseq l).totalMass) Filter.atTop <
        Filter.liminf (fun l ↦ (Tseq l).totalMass) Filter.atTop + (ε : ℝ) := by
      linarith [NNReal.coe_pos.mpr hε]
    have hfreq := Filter.frequently_lt_of_liminf_lt hbdd.isCobounded_ge hlt
    refine (Filter.liminf_le_of_frequently_le' (hfreq.mono fun l hl ↦
      ENNReal.ofReal_le_ofReal hl.le)).trans ?_
    exact ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp (h1.trans hmono)

/-- Lower semicontinuity with an eventual upper bound: if $T_l \to T$ pointwise on
$\mathcal{D}^1(E)$ and $\mathbb{M}(T_l) \le M$ eventually, then $\mathbb{M}(T) \le M$. -/
theorem MetricCurrent1.totalMass_le_of_tendsto [BorelSpace E] {Tseq : ℕ → MetricCurrent1 E}
    {T : MetricCurrent1 E} {M : ℝ}
    (htend : ∀ ω : MetricForm1 E, Filter.Tendsto (fun l ↦ Tseq l ω) Filter.atTop (nhds (T ω)))
    (hM : ∀ᶠ l in Filter.atTop, (Tseq l).totalMass ≤ M) : T.totalMass ≤ M := by
  have h1 := (T.ofReal_totalMass_le_liminf_of_tendsto htend).trans <|
    Filter.liminf_le_of_frequently_le' (hM.frequently.mono fun l hl ↦ ENNReal.ofReal_le_ofReal hl)
  obtain ⟨l, hl⟩ := hM.exists
  exact (ENNReal.ofReal_le_ofReal_iff ((Tseq l).totalMass_nonneg.trans hl)).mp h1

end MassMeasureAndTotalMass

section LimitConstruction

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Construct a $1$-current from a sequence $T_n \in \mathcal{M}_1(E)$ converging pointwise on
$\mathcal{D}^1(E)$ to a functional $L : \mathcal{D}^1(E) \to \mathbb{R}$: bilinearity and
locality are inherited automatically, given continuity in $\pi$ and a dominating finite measure. -/
@[expose] def MetricCurrent1.ofTendsto (Tseq : ℕ → MetricCurrent1 E) (L : MetricForm1 E → ℝ)
    (htend : ∀ ω : MetricForm1 E, Filter.Tendsto (fun n ↦ Tseq n ω) Filter.atTop (nhds (L ω)))
    (hcont : ∀ (f : E → ℝ) (hf : IsBoundedLip f) (πs : ℕ → E → ℝ) (hπs : ∀ n, IsLip (πs n))
      (π : E → ℝ) (hπ : IsLip π) (C : ℝ),
        (∀ n, lipConst (πs n) ≤ C) →
        (∀ x, Filter.Tendsto (fun n ↦ πs n x) Filter.atTop (nhds (π x))) →
          Filter.Tendsto (fun n ↦ L ⟨f, hf, πs n, hπs n⟩) Filter.atTop (nhds (L ⟨f, hf, π, hπ⟩)))
    (hdom : ∃ μ : Measure E, IsMassDominatingMeasure1 L μ) : MetricCurrent1 E where
  toFun := L
  map_add_left f₁ f₂ hf₁ hf₂ π hπ :=
    tendsto_nhds_unique
      (by simpa only [funext fun n ↦ (Tseq n).map_add_left f₁ f₂ hf₁ hf₂ π hπ] using
        htend ⟨fun x ↦ f₁ x + f₂ x, hf₁.add hf₂, π, hπ⟩)
      ((htend ⟨f₁, hf₁, π, hπ⟩).add (htend ⟨f₂, hf₂, π, hπ⟩))
  map_smul_left c ω :=
    tendsto_nhds_unique
      (by simpa only [funext fun n ↦ (Tseq n).map_smul_left c ω] using
        htend ⟨fun x ↦ c * ω.f x, ω.hf.smul c, ω.π, ω.hπ⟩)
      ((htend ω).const_mul c)
  map_add_right f hf π₁ π₂ hπ₁ hπ₂ :=
    tendsto_nhds_unique
      (by simpa only [funext fun n ↦ (Tseq n).map_add_right f hf π₁ π₂ hπ₁ hπ₂] using
        htend ⟨f, hf, fun x ↦ π₁ x + π₂ x, hπ₁.add hπ₂⟩)
      ((htend ⟨f, hf, π₁, hπ₁⟩).add (htend ⟨f, hf, π₂, hπ₂⟩))
  map_smul_right c ω :=
    tendsto_nhds_unique
      (by simpa only [funext fun n ↦ (Tseq n).map_smul_right c ω] using
        htend ⟨ω.f, ω.hf, fun x ↦ c * ω.π x, ω.hπ.smul c⟩)
      ((htend ω).const_mul c)
  continuous_of_tendsto := hcont
  locality ω c hloc := by
    have h1 := htend ω
    rw [show (fun n ↦ Tseq n ω) = fun _ ↦ 0 from funext fun n ↦ (Tseq n).locality ω c hloc] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  exists_massDominatingMeasure := hdom

@[simp]
lemma MetricCurrent1.ofTendsto_apply (Tseq : ℕ → MetricCurrent1 E) (L : MetricForm1 E → ℝ)
    (htend hcont hdom) (ω : MetricForm1 E) :
    MetricCurrent1.ofTendsto Tseq L htend hcont hdom ω = L ω := rfl


end LimitConstruction

section UnitIntervalCurrent

private lemma IsLip.lipschitzWith_lipConst {π : ℝ → ℝ} (hπ : IsLip π) :
    LipschitzWith ⟨lipConst π, lipConst_nonneg π⟩ π :=
  (lipschitzWith_iff_dist_le_mul (K := ⟨lipConst π, lipConst_nonneg π⟩)).mpr fun x y ↦ by
    rw [Real.dist_eq]; exact abs_sub_le_lipConst_mul_dist hπ x y

private lemma IsLip.absolutelyContinuousOnInterval {π : ℝ → ℝ} (hπ : IsLip π) (a b : ℝ) :
    AbsolutelyContinuousOnInterval π a b :=
  hπ.lipschitzWith_lipConst.lipschitzOnWith.absolutelyContinuousOnInterval

private lemma abs_deriv_le_lipConst {π : ℝ → ℝ} (hπ : IsLip π) (t : ℝ) :
    |deriv π t| ≤ lipConst π := by
  have h := norm_deriv_le_of_lipschitz hπ.lipschitzWith_lipConst (x₀ := t)
  rwa [Real.norm_eq_abs] at h

/-- The Lebesgue measure restricted to $(0, 1]$ dominates the unit-interval functional
$\omega \mapsto \int_0^1 \omega.f(t) \omega.\pi'(t) \, dt$. -/
lemma isMassDominatingMeasure1_unitInterval :
    IsMassDominatingMeasure1 (fun ω : MetricForm1 ℝ ↦ ∫ t in (0 : ℝ)..1, ω.f t * deriv ω.π t)
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  refine ⟨⟨by simp⟩, fun ω ↦ ?_⟩
  dsimp only; rw [intervalIntegral.integral_of_le zero_le_one]
  calc |∫ t in Ioc (0 : ℝ) 1, ω.f t * deriv ω.π t|
      ≤ ∫ t in Ioc (0 : ℝ) 1, |ω.f t * deriv ω.π t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, lipConst ω.π * |ω.f t| :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_abs_of_isBoundedLip (volume.restrict (Ioc 0 1)) ω.hf).const_mul _)
          (Filter.Eventually.of_forall fun t ↦ by
            dsimp only; rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (abs_deriv_le_lipConst ω.hπ t) (abs_nonneg _))
    _ = lipConst ω.π * ∫ t, |ω.f t| ∂(volume.restrict (Ioc (0 : ℝ) 1)) := integral_const_mul _ _

/-- The canonical $1$-dimensional metric current $[0, 1] \in \mathcal{M}_1(\mathbb{R})$, given by
$[0, 1](f, \pi) = \int_0^1 f(t) \pi'(t) \, dt$. -/
@[expose] noncomputable def unitIntervalCurrent : MetricCurrent1 ℝ where
  toFun ω := ∫ t in (0 : ℝ)..1, ω.f t * deriv ω.π t
  map_add_left f₁ f₂ hf₁ hf₂ π hπ := by
    have hac := hπ.absolutelyContinuousOnInterval 0 1
    simp_rw [add_mul]
    exact intervalIntegral.integral_add
      (hac.intervalIntegrable_deriv.continuousOn_mul hf₁.continuous.continuousOn)
      (hac.intervalIntegrable_deriv.continuousOn_mul hf₂.continuous.continuousOn)
  map_smul_left c ω := by simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul c _
  map_add_right f hf π₁ π₂ hπ₁ hπ₂ := by
    have hac₁ := hπ₁.absolutelyContinuousOnInterval 0 1
    have hac₂ := hπ₂.absolutelyContinuousOnInterval 0 1
    have hcongr : ∫ t in (0 : ℝ)..1, f t * deriv (fun x ↦ π₁ x + π₂ x) t =
        ∫ t in (0 : ℝ)..1, (f t * deriv π₁ t + f t * deriv π₂ t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hac₁.ae_differentiableAt, hac₂.ae_differentiableAt] with t ht₁ ht₂ ht
      have ht' : t ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc ht
      rw [((ht₁ ht').hasDerivAt.fun_add (ht₂ ht').hasDerivAt).deriv, mul_add]
    rw [hcongr]
    exact intervalIntegral.integral_add
      (hac₁.intervalIntegrable_deriv.continuousOn_mul hf.continuous.continuousOn)
      (hac₂.intervalIntegrable_deriv.continuousOn_mul hf.continuous.continuousOn)
  map_smul_right c ω := by
    have hac := ω.hπ.absolutelyContinuousOnInterval 0 1
    have hcongr : ∫ t in (0 : ℝ)..1, ω.f t * deriv (fun x ↦ c * ω.π x) t =
        ∫ t in (0 : ℝ)..1, c * (ω.f t * deriv ω.π t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hac.ae_differentiableAt] with t ht ht'
      rw [((ht (uIoc_subset_uIcc ht')).hasDerivAt.const_mul c).deriv]; ring
    rw [hcongr]; exact intervalIntegral.integral_const_mul c _
  continuous_of_tendsto f hf πs hπs π hπ C hC htend := by
    have hac_f := hf.isLip.absolutelyContinuousOnInterval 0 1
    simp_rw [fun n ↦ hac_f.integral_mul_deriv_eq_deriv_mul
      ((hπs n).absolutelyContinuousOnInterval 0 1),
      hac_f.integral_mul_deriv_eq_deriv_mul (hπ.absolutelyContinuousOnInterval 0 1)]
    refine (((htend 1).const_mul (f 1)).sub ((htend 0).const_mul (f 0))).sub ?_
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (htend 0) 1 zero_lt_one
    let B : ℝ := |π 0| + 1 + max C 0
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ lipConst f * B)
      (Filter.Eventually.of_forall fun n ↦ (hac_f.intervalIntegrable_deriv.mul_continuousOn
        (hπs n).continuous.continuousOn).1.aestronglyMeasurable)
      ?_ (integrable_const _) (Filter.Eventually.of_forall fun t ↦ (htend t).const_mul (deriv f t))
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hπ0 : |πs n 0| ≤ |π 0| + 1 := by
      have h1 := hn₀ n hn; rw [Real.dist_eq] at h1
      linarith [abs_sub_abs_le_abs_sub (πs n 0) (π 0)]
    have hπt : |πs n t| ≤ B := by
      have hdist : dist t (0 : ℝ) ≤ 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
      have hlip := (abs_sub_le_lipConst_mul_dist (hπs n) t 0).trans
        ((mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) dist_nonneg).trans
          (mul_le_of_le_one_right (le_max_right C 0) hdist))
      linarith [abs_sub_abs_le_abs_sub (πs n t) (πs n 0)]
    exact mul_le_mul (abs_deriv_le_lipConst hf.isLip t) hπt (abs_nonneg _) (lipConst_nonneg f)
  locality ω c hloc := by
    have hzero (t : ℝ) : ω.f t * deriv ω.π t = 0 := by
      by_cases hft : ω.f t = 0
      · simp [hft]
      · have hev : ω.π =ᶠ[𝓝 t] fun _ ↦ c :=
          Filter.mem_of_superset ((isOpen_ne.preimage ω.hf.continuous).mem_nhds hft)
            fun x hx ↦ hloc x hx
        rw [hev.deriv_eq, deriv_const, mul_zero]
    simp [hzero]
  exists_massDominatingMeasure := ⟨volume.restrict (Ioc 0 1), isMassDominatingMeasure1_unitInterval⟩

@[simp]
lemma unitIntervalCurrent_apply (ω : MetricForm1 ℝ) :
    unitIntervalCurrent ω = ∫ t in (0 : ℝ)..1, ω.f t * deriv ω.π t := rfl

lemma unitIntervalCurrent_boundary (f : ℝ → ℝ) (hf : IsBoundedLip f) :
    unitIntervalCurrent.boundary f hf = f 1 - f 0 := by
  change (∫ t in (0 : ℝ)..1, 1 * deriv f t) = f 1 - f 0
  simp_rw [one_mul]
  exact (hf.isLip.absolutelyContinuousOnInterval 0 1).integral_deriv_eq_sub

/-- Non-tautology witness: `unitIntervalCurrent` is not boundaryless. -/
theorem not_isBoundaryless_unitIntervalCurrent : ¬ unitIntervalCurrent.IsBoundaryless := by
  intro h
  have hf : IsBoundedLip (fun x : ℝ ↦ max (-1) (min x 1)) :=
    (isBoundedLip_iff _).mpr ⟨(isLip_const (-1)).max (isLip_id_real.min (isLip_const 1)), 1,
      zero_le_one, fun x ↦ abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_right x 1)⟩⟩
  have h1 := h _ hf; rw [unitIntervalCurrent_boundary] at h1; norm_num at h1

/-- Non-zero witness: `unitIntervalCurrent ≠ 0`. -/
theorem unitIntervalCurrent_ne_zero : unitIntervalCurrent ≠ 0 := fun h ↦
  not_isBoundaryless_unitIntervalCurrent (h ▸ MetricCurrent1.isBoundaryless_zero)

/-- The total mass of the unit interval current $[0, 1]$ equals $1$. -/
theorem unitIntervalCurrent_totalMass : unitIntervalCurrent.totalMass = 1 := by
  apply le_antisymm
  · simpa [Measure.real] using
      unitIntervalCurrent.totalMass_le_of_isMassDominatingMeasure1
        isMassDominatingMeasure1_unitInterval
  · let ω₁ : MetricForm1 ℝ := ⟨fun _ ↦ 1, isBoundedLip_const 1, id, isLip_id_real⟩
    have hbound := unitIntervalCurrent.abs_eval_le_totalMass_of_le_one ω₁
      (fun _ ↦ by simp [ω₁]) (lipConst_le zero_le_one fun x y ↦ by simp [ω₁, Real.dist_eq])
    have heval : unitIntervalCurrent ω₁ = 1 := by
      change (∫ t in (0 : ℝ)..1, 1 * deriv id t) = 1
      simp_rw [one_mul]
      rw [(isLip_id_real.absolutelyContinuousOnInterval 0 1).integral_deriv_eq_sub]; norm_num
    rwa [heval, abs_one] at hbound

end UnitIntervalCurrent

end

end PaperLib.MeasureTheory
