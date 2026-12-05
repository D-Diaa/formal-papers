module

public import PaperLib.Analysis.UnitBallSpace.BlochZygmund
public import PaperLib.Analysis.UnitBallSpace.ForelliRudin
public import PaperLib.Analysis.UnitBallSpace.WeightedMeasure
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Normal Weights and Mixed-Norm Holomorphic Spaces $H(p, q, \phi)$

Normal radial weights $\phi$ on $[0, 1)$, $L^q$-spherical means $M_q(f, r)$, mixed-norm spaces
$H(p, q, \phi)$ (`Complex.MixedNormSpace`), Stević's radial derivative estimate, and Cauchy--Szegő
test kernel bounds.
-/

public section

open Filter MeasureTheory Metric Set Topology TauCeti.Probability
open scoped ENNReal NNReal Real

namespace Complex

open PaperLib.Complex

private abbrev CS (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable abbrev USph (n : ℕ) := Metric.sphere (0 : CS n) 1

private noncomputable abbrev σSph (n : ℕ) := uniformSphereMeasure (CS n)

private lemma norm_smul_sph {n : ℕ} (ζ : USph n) {r : ℝ} (hr : 0 ≤ r) : ‖r • (ζ : CS n)‖ = r :=
  by rw [norm_smul, mem_sphere_zero_iff_norm.mp ζ.2, mul_one, Real.norm_of_nonneg hr]

private lemma mem_ball_sph {n : ℕ} (ζ : USph n) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    r • (ζ : CS n) ∈ unitBall n := by rw [mem_unitBall_iff, norm_smul_sph ζ hr.1]; exact hr.2

private lemma mem_ball_cb {n : ℕ} {R : ℝ} (hR : R < 1) {z : CS n}
    (hz : z ∈ closedBall (0 : CS n) R) : z ∈ unitBall n :=
  mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR)

private lemma cont_sph {n : ℕ} {f : CS n → ℂ} (hf : ContinuousOn f (unitBall n)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : Continuous fun ζ : USph n ↦ f (r • (ζ : CS n)) :=
  hf.comp_continuous ((continuous_const_smul r).comp continuous_subtype_val)
    fun ζ ↦ mem_ball_sph ζ hr

private lemma mul_rpow_one_div {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ≠ 0) :
    (a ^ p * b) ^ (1 / p) = a * b ^ (1 / p) := by
  rw [Real.mul_rpow (Real.rpow_nonneg ha p) hb, ← Real.rpow_mul ha, mul_one_div_cancel hp,
    Real.rpow_one]

private lemma le_rpow_one_div {a b p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (h : a ^ p ≤ b) :
    a ≤ b ^ (1 / p) := by
  rw [← Real.rpow_rpow_inv ha hp.ne', ← one_div]
  exact Real.rpow_le_rpow (Real.rpow_nonneg ha _) h (one_div_nonneg.mpr hp.le)

private lemma ae_Ioo {P : ℝ → Prop} (h : ∀ r ∈ Ioo (0 : ℝ) 1, P r) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 1), P r := ae_restrict_of_forall_mem measurableSet_Ioo h

/-! ### Normal Weight Functions on $[0, 1)$ -/
section NormalWeights

/-- Positive continuous radial weight $\phi : [0, 1) \to (0, \infty)$ with $\phi(r)/(1-r)^a
\downarrow 0$ and $\phi(r)/(1-r)^b \uparrow \infty$ as $r \to 1^-$ for some $0 < a < b$. -/
def IsNormalWeight (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Ico 0 1) ∧ (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
    ∃ (a b : ℝ), 0 < a ∧ a < b ∧ AntitoneOn (fun r ↦ φ r / (1 - r) ^ a) (Set.Ico 0 1) ∧
      Tendsto (fun r ↦ φ r / (1 - r) ^ a) (𝓝[<] 1) (𝓝 0) ∧
      MonotoneOn (fun r ↦ φ r / (1 - r) ^ b) (Set.Ico 0 1) ∧
      Tendsto (fun r ↦ φ r / (1 - r) ^ b) (𝓝[<] 1) atTop

/-- Definitional characterization of `Complex.IsNormalWeight`. -/
theorem isNormalWeight_def (φ : ℝ → ℝ) : IsNormalWeight φ ↔ ContinuousOn φ (Set.Ico 0 1) ∧
    (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧ ∃ (a b : ℝ), 0 < a ∧ a < b ∧
      AntitoneOn (fun r ↦ φ r / (1 - r) ^ a) (Set.Ico 0 1) ∧
      Tendsto (fun r ↦ φ r / (1 - r) ^ a) (𝓝[<] 1) (𝓝 0) ∧
      MonotoneOn (fun r ↦ φ r / (1 - r) ^ b) (Set.Ico 0 1) ∧
      Tendsto (fun r ↦ φ r / (1 - r) ^ b) (𝓝[<] 1) atTop := Iff.rfl

/-- Continuity on `[0, 1)` of a normal weight. -/
theorem IsNormalWeight.continuousOn {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    ContinuousOn φ (Set.Ico 0 1) := hφ.1

/-- Strict positivity on `[0, 1)` of a normal weight. -/
theorem IsNormalWeight.pos {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 < φ r := hφ.2.1 r hr

/-- Nonnegativity on `[0, 1)` of a normal weight. -/
theorem IsNormalWeight.nonneg {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ φ r := (hφ.pos hr).le

private lemma nw_nn {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r :=
  fun _ hr ↦ hφ.nonneg ⟨hr.1.le, hr.2⟩

/-- Every normal weight is a radial weight in the sense of `Complex.IsRadialWeight`. -/
theorem IsNormalWeight.isRadialWeight {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    IsRadialWeight φ := (isRadialWeight_def φ).mpr ⟨hφ.1, hφ.2.1⟩

/-- Reducing the lower exponent of a normal weight so that `0 < a ≤ 1 / 2` and `a < b`. -/
theorem IsNormalWeight.exists_exponents_le_half {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    ∃ (a b : ℝ), 0 < a ∧ a ≤ 1 / 2 ∧ a < b ∧
      AntitoneOn (fun r ↦ φ r / (1 - r) ^ a) (Set.Ico 0 1) ∧
      Tendsto (fun r ↦ φ r / (1 - r) ^ a) (𝓝[<] 1) (𝓝 0) ∧
      MonotoneOn (fun r ↦ φ r / (1 - r) ^ b) (Set.Ico 0 1) ∧
      Tendsto (fun r ↦ φ r / (1 - r) ^ b) (𝓝[<] 1) atTop := by
  obtain ⟨a₀, b, ha₀, hab, hant, hlim0, hmon, hlimTop⟩ := hφ.2.2
  let a := min a₀ (1 / 2); have ha_le : a ≤ a₀ := min_le_left _ _
  have hfac : ∀ r ∈ Ico (0 : ℝ) 1,
      φ r / (1 - r) ^ a = φ r / (1 - r) ^ a₀ * (1 - r) ^ (a₀ - a) := fun r hr ↦ by
    have h1 := sub_pos.mpr hr.2; field_simp; rw [mul_assoc, ← Real.rpow_add h1, add_sub_cancel]
  have h_ev := Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨a, b, lt_min ha₀ (by norm_num), min_le_right _ _, ha_le.trans_lt hab,
    fun r₁ hr₁ r₂ hr₂ h ↦ ?_, (tendsto_congr' (Filter.eventuallyEq_of_mem h_ev fun r hr ↦
      hfac r ⟨hr.1.le, hr.2⟩)).mpr (squeeze_zero' (Filter.eventually_of_mem h_ev fun r hr ↦ by
        have hφr := hφ.nonneg ⟨hr.1.le, hr.2⟩; have h1r := (sub_pos.mpr hr.2).le
        exact mul_nonneg (div_nonneg hφr (Real.rpow_nonneg h1r a₀)) (Real.rpow_nonneg h1r _))
      (Filter.eventually_of_mem h_ev fun r hr ↦ mul_le_of_le_one_right
        (div_nonneg (hφ.nonneg ⟨hr.1.le, hr.2⟩) (Real.rpow_nonneg (sub_pos.mpr hr.2).le a₀))
        (Real.rpow_le_one (sub_nonneg.mpr hr.2.le) (by linarith [hr.1]) (sub_nonneg.mpr ha_le)))
      hlim0), hmon, hlimTop⟩
  have h2 := sub_nonneg.mpr hr₂.2.le; have := hφ.nonneg hr₂; dsimp only
  rw [hfac r₁ hr₁, hfac r₂ hr₂]
  exact mul_le_mul (hant hr₁ hr₂ h) (Real.rpow_le_rpow h2 (by linarith) (sub_nonneg.mpr ha_le))
    (by positivity) ((by positivity : 0 ≤ φ r₂ / (1 - r₂) ^ a₀).trans (hant hr₁ hr₂ h))

/-- Local doubling comparability of a normal weight on `[r, (3 + r) / 4]`. -/
theorem IsNormalWeight.doubling {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {r t : ℝ}, r ∈ Set.Ico (0 : ℝ) 1 →
      t ∈ Set.Icc r ((3 + r) / 4) → c₁ * φ r ≤ φ t ∧ φ t ≤ c₂ * φ r := by
  obtain ⟨a, b, ha, hab, hant, _, hmon, _⟩ := hφ.2.2
  refine ⟨(1 / 4 : ℝ) ^ b, by positivity, 1, zero_lt_one, fun {r t} hr ht ↦ ?_⟩
  have htm : t ∈ Ico (0 : ℝ) 1 := ⟨hr.1.trans ht.1, by linarith [hr.2, ht.2]⟩
  have h1r := sub_pos.mpr hr.2; have h1t := sub_pos.mpr htm.2
  have := hφ.nonneg hr; have := hφ.nonneg htm
  refine ⟨?_, ?_⟩
  · calc (1 / 4 : ℝ) ^ b * φ r = (φ r / (1 - r) ^ b) * ((1 / 4 : ℝ) * (1 - r)) ^ b := by
          rw [Real.mul_rpow (by norm_num) h1r.le]; field_simp
      _ ≤ (φ t / (1 - t) ^ b) * (1 - t) ^ b := mul_le_mul (hmon hr htm ht.1)
          (Real.rpow_le_rpow (by positivity) (by linarith [ht.2]) (ha.trans hab).le)
          (by positivity) (by positivity)
      _ = φ t := div_mul_cancel₀ _ (by positivity)
  · calc φ t = (φ t / (1 - t) ^ a) * (1 - t) ^ a := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ (φ r / (1 - r) ^ a) * (1 - r) ^ a := mul_le_mul (hant hr htm ht.1)
          (Real.rpow_le_rpow h1t.le (by linarith [ht.1]) ha.le) (by positivity) (by positivity)
      _ = 1 * φ r := by rw [div_mul_cancel₀ _ (by positivity), one_mul]

/-- The standard power weight $\phi(r) = (1 - r)^c$ is a normal weight for every $c > 0$. -/
theorem isNormalWeight_one_sub_rpow {c : ℝ} (hc : 0 < c) :
    IsNormalWeight (fun r ↦ (1 - r) ^ c) := by
  have h_lim : ∀ {d : ℝ}, 0 < d → Tendsto (fun r : ℝ ↦ (1 - r) ^ d) (𝓝[<] 1) (𝓝 0) := fun hd ↦
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hd.le).tendsto 1).mono_left
      nhdsWithin_le_nhds |>.trans_eq (by simp [Real.zero_rpow hd.ne'])
  have h_ev := Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hc.le).continuousOn,
    fun _ hr ↦ Real.rpow_pos_of_pos (sub_pos.mpr hr.2) c, c / 2, 2 * c, half_pos hc, by linarith,
    fun _ hr₁ _ hr₂ _ ↦ by
      dsimp only; rw [← Real.rpow_sub (sub_pos.mpr hr₁.2), ← Real.rpow_sub (sub_pos.mpr hr₂.2),
        show c - c / 2 = c / 2 by ring]
      exact Real.rpow_le_rpow (sub_pos.mpr hr₂.2).le (by linarith) (half_pos hc).le,
    (tendsto_congr' (Filter.eventuallyEq_of_mem h_ev fun r hr ↦ by
      rw [← Real.rpow_sub (sub_pos.mpr hr.2), show c - c / 2 = c / 2 by ring])).mpr
      (h_lim (half_pos hc)),
    fun _ hr₁ _ hr₂ _ ↦ by
      dsimp only; rw [← Real.rpow_sub (sub_pos.mpr hr₁.2), ← Real.rpow_sub (sub_pos.mpr hr₂.2),
        show c - 2 * c = -c by ring]
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr₂.2) (by linarith) (by linarith),
    (tendsto_congr' (Filter.eventuallyEq_of_mem h_ev fun r hr ↦ by
      rw [← Real.rpow_sub (sub_pos.mpr hr.2), show c - 2 * c = -c by ring,
        Real.rpow_neg (sub_nonneg.mpr hr.2.le)])).mpr (by
      simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨h_lim hc, Filter.eventually_of_mem h_ev fun _ hr ↦
          Real.rpow_pos_of_pos (sub_pos.mpr hr.2) c⟩))⟩

/-- Typeclass witness that `r ↦ (1 - r) ^ c` is a normal weight for `0 < c`. -/
instance instFactIsNormalWeightOneSubRpow {c : ℝ} [Fact (0 < c)] :
    Fact (IsNormalWeight (fun r ↦ (1 - r) ^ c)) := ⟨isNormalWeight_one_sub_rpow Fact.out⟩

end NormalWeights

/-! ### Sphere Integral Means and $H(p, q, \phi)$ Quasi-Norm -/
section SphereMeansAndMixedNorm

/-- The $L^q$-integral mean of $f$ on the sphere of radius $r \ge 0$. -/
noncomputable def sphereMean (n : ℕ) (q : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) (r : ℝ) : ℝ :=
  (∫ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖
    ^ q ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ^ (1 / q)

/-- Definitional unfolding of `Complex.sphereMean`. -/
theorem sphereMean_def (n : ℕ) (q : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) (r : ℝ) :
    sphereMean n q f r = (∫ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ^ (1 / q) :=
  by rw [sphereMean]

/-- Nonnegativity of `Complex.sphereMean`. -/
theorem sphereMean_nonneg (n : ℕ) (q : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) (r : ℝ) :
    0 ≤ sphereMean n q f r := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

/-- Sphere mean of the zero function vanishes for `q ≠ 0`. -/
@[simp] theorem sphereMean_zero_fun (n : ℕ) {q : ℝ} (hq : q ≠ 0) (r : ℝ) :
    sphereMean n q (0 : EuclideanSpace ℂ (Fin n) → ℂ) r = 0 := by
  simp [sphereMean_def, Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]

/-- Homogeneity of `Complex.sphereMean` under complex scalar multiplication for `0 < q`. -/
theorem sphereMean_const_smul (n : ℕ) {q : ℝ} (hq : 0 < q) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (r : ℝ) :
    sphereMean n q (fun z ↦ c • f z) r = ‖c‖ * sphereMean n q f r := by
  simp only [sphereMean_def, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
    integral_const_mul]
  exact mul_rpow_one_div (norm_nonneg c) (integral_nonneg fun _ ↦ by positivity) hq.ne'

/-- Pointwise congruence for `Complex.sphereMean`. -/
theorem sphereMean_congr {n : ℕ} (q : ℝ) {f g : EuclideanSpace ℂ (Fin n) → ℂ} {r : ℝ}
    (h : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      f (r • (ζ : EuclideanSpace ℂ (Fin n))) = g (r • (ζ : EuclideanSpace ℂ (Fin n)))) :
    sphereMean n q f r = sphereMean n q g r := by simp only [sphereMean_def, h]

/-- Pointwise norm dominance implies `Complex.sphereMean` dominance for `0 < q`. -/
theorem sphereMean_mono_of_norm_le {n : ℕ} {q : ℝ} (hq : 0 < q)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} {r : ℝ}
    (hg : Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖g (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    (hle : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ ≤ ‖g (r • (ζ : EuclideanSpace ℂ (Fin n)))‖) :
    sphereMean n q f r ≤ sphereMean n q g r := by
  rw [sphereMean_def, sphereMean_def]
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ by positivity) hg (ae_of_all _ fun ζ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hle ζ) hq.le)) (one_div_nonneg.mpr hq.le)

private lemma rpow_add_le_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ max 1 (2 ^ (p - 1)) * (a ^ p + b ^ p) := by
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (Real.rpow_add_le_add_rpow ha hb hp.le hp1).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  exact (mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp1.le : (a + b : ℝ) ^ p ≤
    2 ^ (p - 1) * (a ^ p + b ^ p)).trans (by gcongr; exact le_max_right _ _)

private lemma int_sphere_rpow {n : ℕ} {q : ℝ} (hq : 0 ≤ q) {f : CS n → ℂ}
    (hf : ContinuousOn f (unitBall n)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Integrable (fun ζ : USph n ↦ ‖f (r • (ζ : CS n))‖ ^ q) (σSph n) :=
  ((cont_sph hf hr).norm.rpow_const fun _ ↦ Or.inr hq).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma rpow_integral_norm_add_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (u v : α → E) {p : ℝ} (hp : 0 < p) (hu_m : AEStronglyMeasurable u μ)
    (hv_m : AEStronglyMeasurable v μ) (hu_i : Integrable (fun x ↦ ‖u x‖ ^ p) μ)
    (hv_i : Integrable (fun x ↦ ‖v x‖ ^ p) μ) : (∫ x, ‖(u + v) x‖ ^ p ∂μ) ^ (1 / p) ≤
      max 1 (2 ^ (1 / p - 1)) * ((∫ x, ‖u x‖ ^ p ∂μ) ^ (1 / p) +
        (∫ x, ‖v x‖ ^ p ∂μ) ^ (1 / p)) := by
  have h_en : ∀ (w : α → E) x, ENNReal.ofReal (‖w x‖ ^ p) = ‖w x‖ₑ ^ p := fun w x ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  have heq : ∀ {w : α → E}, Integrable (fun x ↦ ‖w x‖ ^ p) μ →
      (∫ x, ‖w x‖ ^ p ∂μ) ^ (1 / p) = (eLpNorm' w p μ).toReal ∧ eLpNorm' w p μ ≠ ⊤ := fun {w} hi ↦
    ⟨by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
          hi.aestronglyMeasurable, eLpNorm', ← ENNReal.toReal_rpow,
          lintegral_congr_ae (ae_of_all _ (h_en w))],
     ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
       simpa only [← h_en w, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg
         (norm_nonneg _) p)] using hi.hasFiniteIntegral.ne)⟩
  have huv_i : Integrable (fun x ↦ ‖(u + v) x‖ ^ p) μ := Integrable.mono'
    ((hu_i.add hv_i).const_mul (max 1 (2 ^ (p - 1))))
    ((hu_m.add hv_m).norm.aemeasurable.pow_const p).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp.le).trans
        (rpow_add_le_mul (norm_nonneg _) (norm_nonneg _) hp))
  obtain ⟨hUe, hUne⟩ := heq hu_i; obtain ⟨hVe, hVne⟩ := heq hv_i; obtain ⟨hUVe, _⟩ := heq huv_i
  have h_enn : eLpNorm' (u + v) p μ ≤ ENNReal.ofReal (max 1 (2 ^ (1 / p - 1))) *
      (eLpNorm' u p μ + eLpNorm' v p μ) := by
    rcases le_or_gt 1 p with hp1 | hp1
    · exact (eLpNorm'_add_le hu_m hv_m hp1).trans (le_mul_of_one_le_left (by positivity)
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine (eLpNorm'_add_le_of_le_one hu_m hp.le hp1.le).trans (mul_le_mul_of_nonneg_right ?_
      (by positivity))
    rw [show (2 : ℝ≥0∞) ^ (1 / p - 1) = ENNReal.ofReal (2 ^ (1 / p - 1)) by
      rw [← ENNReal.ofReal_rpow_of_pos two_pos]; norm_num]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact (hUVe ▸ ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hUne, hVne⟩)) h_enn).trans_eq (by rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hUne hVne, hUe, hVe])

/-- Quasi-triangle inequality for `Complex.sphereMean` on continuous functions on `unitBall n`. -/
theorem sphereMean_add_le {n : ℕ} {q : ℝ} (hq : 0 < q) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContinuousOn f (unitBall n)) (hg : ContinuousOn g (unitBall n)) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : sphereMean n q (f + g) r ≤
      max 1 (2 ^ (1 / q - 1)) * (sphereMean n q f r + sphereMean n q g r) := by
  simpa only [sphereMean_def, Pi.add_apply] using rpow_integral_norm_add_le
    (fun ζ : USph n ↦ f (r • (ζ : CS n))) (fun ζ : USph n ↦ g (r • (ζ : CS n))) hq
    (cont_sph hf hr).aestronglyMeasurable (cont_sph hg hr).aestronglyMeasurable
    (int_sphere_rpow hq.le hf hr) (int_sphere_rpow hq.le hg hr)

/-- Continuity of `r ↦ sphereMean n q f r` on `[0, 1)` when `f` is continuous on `unitBall n`. -/
theorem continuousOn_sphereMean {n : ℕ} {q : ℝ} (hq : 0 < q)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (unitBall n)) :
    ContinuousOn (sphereMean n q f) (Set.Ico 0 1) := by
  intro r₀ hr₀; let R := (1 + r₀) / 2; have hR : R < 1 := by dsimp [R]; linarith [hr₀.2]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : CS n) R).exists_bound_of_continuousOn
    (hf.mono fun _ hz ↦ mem_ball_cb hR hz)
  have hint := continuousOn_of_dominated (bound := fun _ ↦ M ^ q)
    (fun r (hr : r ∈ Icc 0 R) ↦ (int_sphere_rpow hq.le hf ⟨hr.1, hr.2.trans_lt hR⟩
      ).aestronglyMeasurable) (fun r hr ↦ ae_of_all _ fun ζ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact Real.rpow_le_rpow (norm_nonneg _)
        (hM _ (mem_closedBall_zero_iff.mpr ((norm_smul_sph ζ hr.1).symm ▸ hr.2))) hq.le)
    (integrable_const _) (ae_of_all _ fun ζ r hr ↦ ((ContinuousAt.comp (g := f)
      (f := fun s : ℝ ↦ s • (ζ : CS n)) (hf.continuousAt ((isOpen_unitBall n).mem_nhds
        (mem_ball_sph ζ ⟨hr.1, hr.2.trans_lt hR⟩)))
      (continuous_id.smul continuous_const).continuousAt).norm.rpow_const
      (Or.inr hq.le)).continuousWithinAt)
  rw [show sphereMean n q f = fun r ↦ _ ^ (1 / q) from funext (sphereMean_def n q f)]
  have hnhds : Icc (0 : ℝ) R ∈ 𝓝[Ico (0 : ℝ) 1] r₀ := mem_nhdsWithin.mpr
    ⟨Iio R, isOpen_Iio, show r₀ < R by dsimp [R]; linarith [hr₀.2], fun _ ht ↦ ⟨ht.2.1, ht.1.le⟩⟩
  exact ((hint r₀ ⟨hr₀.1, by dsimp [R]; linarith [hr₀.2]⟩).mono_of_mem_nhdsWithin hnhds).rpow_const
    (Or.inr (one_div_nonneg.mpr hq.le))

/-- Pre-functional $\int_0^1 M_q(f, r)^p \frac{\phi(r)^p}{1 - r}\,\mathrm{d}r$ for
$H(p, q, \phi)$. -/
noncomputable def mixedNormPreFunctional (n : ℕ) (p q : ℝ) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  ∫ r in Set.Ioo (0 : ℝ) 1, sphereMean n q f r ^ p * (φ r ^ p / (1 - r))

/-- Definitional unfolding of `Complex.mixedNormPreFunctional`. -/
theorem mixedNormPreFunctional_def (n : ℕ) (p q : ℝ) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : mixedNormPreFunctional n p q φ f =
      ∫ r in Set.Ioo (0 : ℝ) 1, sphereMean n q f r ^ p * (φ r ^ p / (1 - r)) :=
  by rw [mixedNormPreFunctional]

/-- Nonnegativity of `Complex.mixedNormPreFunctional` when `φ ≥ 0` on `(0, 1)`. -/
theorem mixedNormPreFunctional_nonneg (n : ℕ) (p q : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ r) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ mixedNormPreFunctional n p q φ f := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
  mul_nonneg (Real.rpow_nonneg (sphereMean_nonneg n q f r) p)
    (div_nonneg (Real.rpow_nonneg (hφ r hr) p) (sub_nonneg.mpr hr.2.le))

/-- The $H(p, q, \phi)$ quasi-norm (norm when $1 \le p, q$). -/
noncomputable def mixedNormQuasinorm (n : ℕ) (p q : ℝ) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ := (mixedNormPreFunctional n p q φ f) ^ (1 / p)

/-- Definitional unfolding of `Complex.mixedNormQuasinorm`. -/
theorem mixedNormQuasinorm_def (n : ℕ) (p q : ℝ) (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    mixedNormQuasinorm n p q φ f = (mixedNormPreFunctional n p q φ f) ^ (1 / p) :=
  by rw [mixedNormQuasinorm]

/-- Nonnegativity of `Complex.mixedNormQuasinorm` when `φ ≥ 0` on `(0, 1)`. -/
theorem mixedNormQuasinorm_nonneg (n : ℕ) (p q : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ r) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ mixedNormQuasinorm n p q φ f :=
  Real.rpow_nonneg (mixedNormPreFunctional_nonneg n p q hφ f) _

/-- Quasi-triangle constant $\max(1, 2^{1/p - 1}) \max(1, 2^{1/q - 1})$ for $H(p, q, \phi)$. -/
noncomputable def quasinormAddConst (p q : ℝ) : ℝ :=
  max 1 (2 ^ (1 / p - 1)) * max 1 (2 ^ (1 / q - 1))

/-- When $1 \le p$ and $1 \le q$, `Complex.quasinormAddConst p q = 1`. -/
theorem quasinormAddConst_eq_one {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    quasinormAddConst p q = 1 := by
  have h1 : ∀ {r : ℝ}, 1 ≤ r → 2 ^ (1 / r - 1) ≤ (1 : ℝ) := fun {r} hr ↦
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [div_le_one_of_le₀ hr (by linarith)])).trans_eq (Real.rpow_zero 2)
  rw [quasinormAddConst, max_eq_left (h1 hp), max_eq_left (h1 hq), mul_one]

/-- Membership predicate for the mixed-norm holomorphic space $H(p, q, \phi)$ on `unitBall n`. -/
def MemMixedNormSpace (n : ℕ) (p q : ℝ) (φ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ f (unitBall n) ∧
    IntegrableOn (fun r ↦ sphereMean n q f r ^ p * (φ r ^ p / (1 - r))) (Set.Ioo 0 1)

/-- Definitional equivalence for `Complex.MemMixedNormSpace`. -/
theorem memMixedNormSpace_iff {n : ℕ} {p q : ℝ} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemMixedNormSpace n p q φ f ↔ DifferentiableOn ℂ f (unitBall n) ∧
      IntegrableOn (fun r ↦ sphereMean n q f r ^ p * (φ r ^ p / (1 - r))) (Set.Ioo 0 1) := Iff.rfl

/-- The zero function belongs to `MemMixedNormSpace n p q φ` for `0 < p` and `0 < q`. -/
theorem memMixedNormSpace_zero (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (φ : ℝ → ℝ) :
    MemMixedNormSpace n p q φ 0 :=
  ⟨differentiableOn_const 0, by simp [sphereMean_zero_fun n hq.ne', Real.zero_rpow hp.ne']⟩

/-- Quasi-norm of the zero function vanishes for `0 < p` and `0 < q`. -/
@[simp] theorem mixedNormQuasinorm_zero_fun (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (φ : ℝ → ℝ) : mixedNormQuasinorm n p q φ 0 = 0 := by
  simp [mixedNormQuasinorm_def, mixedNormPreFunctional_def, sphereMean_zero_fun n hq.ne',
    Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Pointwise congruence on `unitBall n` preserves `MemMixedNormSpace`. -/
theorem memMixedNormSpace_congr {n : ℕ} {p q : ℝ} {φ : ℝ → ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hfg : Set.EqOn f g (unitBall n))
    (hf : MemMixedNormSpace n p q φ f) : MemMixedNormSpace n p q φ g :=
  ⟨hf.1.congr hfg.symm, hf.2.congr_fun (fun _ hr ↦ by
    dsimp only; congr 2; exact sphereMean_congr q fun ζ ↦ hfg (mem_ball_sph ζ ⟨hr.1.le, hr.2⟩))
    measurableSet_Ioo⟩

/-- Pointwise congruence on `unitBall n` preserves `mixedNormQuasinorm`. -/
theorem mixedNormQuasinorm_congr {n : ℕ} (p q : ℝ) (φ : ℝ → ℝ)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hfg : Set.EqOn f g (unitBall n)) :
    mixedNormQuasinorm n p q φ f = mixedNormQuasinorm n p q φ g := by
  rw [mixedNormQuasinorm_def, mixedNormPreFunctional_def, mixedNormQuasinorm_def,
    mixedNormPreFunctional_def]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_; congr 2
  exact sphereMean_congr q fun ζ ↦ hfg (mem_ball_sph ζ ⟨hr.1.le, hr.2⟩)

private lemma preInt_smul {n : ℕ} {p q : ℝ} (hq : 0 < q) (φ : ℝ → ℝ) (c : ℂ) (f : CS n → ℂ) :
    (fun r ↦ sphereMean n q (c • f) r ^ p * (φ r ^ p / (1 - r))) =
      fun r ↦ ‖c‖ ^ p * (sphereMean n q f r ^ p * (φ r ^ p / (1 - r))) := by
  ext r; change sphereMean n q (fun z ↦ c • f z) r ^ p * _ = _
  rw [sphereMean_const_smul n hq c f r, Real.mul_rpow (norm_nonneg c) (sphereMean_nonneg n q f r),
    mul_assoc]

/-- `MemMixedNormSpace` is closed under complex scalar multiplication for `0 < p` and `0 < q`. -/
theorem memMixedNormSpace_smul {n : ℕ} {p q : ℝ} (_hp : 0 < p) (hq : 0 < q) {φ : ℝ → ℝ}
    (c : ℂ) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemMixedNormSpace n p q φ f) :
    MemMixedNormSpace n p q φ (c • f) :=
  ⟨hf.1.const_smul c, (preInt_smul hq φ c f).symm ▸ hf.2.const_mul _⟩

/-- Homogeneity of `mixedNormQuasinorm` under scalar multiplication for `0 < p`, `0 < q`. -/
theorem mixedNormQuasinorm_const_smul {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ : ℝ → ℝ}
    (hφ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ r) (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    mixedNormQuasinorm n p q φ (c • f) = ‖c‖ * mixedNormQuasinorm n p q φ f := by
  rw [mixedNormQuasinorm_def, mixedNormPreFunctional_def, preInt_smul hq φ c f,
    integral_const_mul, ← mixedNormPreFunctional_def, mixedNormQuasinorm_def]
  exact mul_rpow_one_div (norm_nonneg c) (mixedNormPreFunctional_nonneg n p q hφ f) hp.ne'

private lemma preInt_nn {n : ℕ} {p q : ℝ} {φ : ℝ → ℝ} (hφ : IsNormalWeight φ)
    (f : CS n → ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ sphereMean n q f r ^ p * (φ r ^ p / (1 - r)) :=
  mul_nonneg (Real.rpow_nonneg (sphereMean_nonneg n q f r) p)
    (div_nonneg (Real.rpow_nonneg (nw_nn hφ r hr) p) (sub_nonneg.mpr hr.2.le))

private lemma weight_cont_Ioo {p : ℝ} {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    ContinuousOn (fun r : ℝ ↦ φ r ^ p / (1 - r)) (Ioo 0 1) :=
  ContinuousOn.div ((hφ.continuousOn.mono Ioo_subset_Ico_self).rpow_const fun _ hr ↦
    Or.inl (hφ.pos ⟨hr.1.le, hr.2⟩).ne') (continuous_const.sub continuous_id).continuousOn
    fun _ hr ↦ (sub_pos.mpr hr.2).ne'

private lemma aem_int_Ioo {n : ℕ} {p q : ℝ} {φ : ℝ → ℝ} (hq : 0 < q)
    (hφ : IsNormalWeight φ) {f : CS n → ℂ} (hf : ContinuousOn f (unitBall n)) :
    AEStronglyMeasurable (fun r ↦ sphereMean n q f r ^ p * (φ r ^ p / (1 - r)))
      (volume.restrict (Ioo 0 1)) :=
  ((((continuousOn_sphereMean hq hf).mono Ioo_subset_Ico_self).aestronglyMeasurable
    measurableSet_Ioo).aemeasurable.pow_const p).aestronglyMeasurable.mul
    ((weight_cont_Ioo hφ).aestronglyMeasurable measurableSet_Ioo)

/-- `MemMixedNormSpace` is closed under addition for `0 < p`, `0 < q`, and `IsNormalWeight φ`. -/
theorem memMixedNormSpace_add {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ : ℝ → ℝ}
    (hφ : IsNormalWeight φ) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemMixedNormSpace n p q φ f) (hg : MemMixedNormSpace n p q φ g) :
    MemMixedNormSpace n p q φ (f + g) := by
  refine ⟨hf.1.add hg.1, Integrable.mono' ((hf.2.add hg.2).const_mul (max 1 (2 ^ (1 / q - 1)) ^ p
    * max 1 (2 ^ (p - 1)))) (aem_int_Ioo hq hφ (hf.1.add hg.1).continuousOn)
    (ae_Ioo fun r hr ↦ ?_)⟩
  rw [Real.norm_of_nonneg (preInt_nn hφ (f + g) hr)]
  have h1 : sphereMean n q (f + g) r ^ p ≤ max 1 (2 ^ (1 / q - 1)) ^ p *
      (max 1 (2 ^ (p - 1)) * (sphereMean n q f r ^ p + sphereMean n q g r ^ p)) :=
    (Real.rpow_le_rpow (sphereMean_nonneg _ _ _ _) (sphereMean_add_le hq hf.1.continuousOn
      hg.1.continuousOn ⟨hr.1.le, hr.2⟩) hp.le).trans ((Real.mul_rpow (by positivity)
      (add_nonneg (sphereMean_nonneg _ _ _ _) (sphereMean_nonneg _ _ _ _))).trans_le
      (mul_le_mul_of_nonneg_left (rpow_add_le_mul (sphereMean_nonneg _ _ _ _)
        (sphereMean_nonneg _ _ _ _) hp) (by positivity)))
  dsimp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.rpow_nonneg (nw_nn hφ r hr) p)
    (sub_nonneg.mpr hr.2.le))]

/-- Quasi-triangle inequality for `Complex.mixedNormQuasinorm` on `MemMixedNormSpace`. -/
theorem mixedNormQuasinorm_add_le {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ : ℝ → ℝ}
    (hφ : IsNormalWeight φ) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemMixedNormSpace n p q φ f) (hg : MemMixedNormSpace n p q φ g) :
    mixedNormQuasinorm n p q φ (f + g) ≤
      quasinormAddConst p q * (mixedNormQuasinorm n p q φ f + mixedNormQuasinorm n p q φ g) := by
  have hw_ae : AEMeasurable (fun r ↦ φ r ^ p / (1 - r)) (volume.restrict (Ioo 0 1)) :=
    ((weight_cont_Ioo (p := p) hφ).aestronglyMeasurable measurableSet_Ioo).aemeasurable
  let w_nn : ℝ → ℝ≥0 := fun r ↦ Real.toNNReal (hw_ae.mk _ r)
  have hw_m : Measurable w_nn := hw_ae.measurable_mk.real_toNNReal
  let μw := (volume.restrict (Ioo 0 1)).withDensity (fun r ↦ (w_nn r : ℝ≥0∞))
  have hsn := sphereMean_nonneg n q
  have h_eq : ∀ h, IntegrableOn (fun r ↦ sphereMean n q h r ^ p * (φ r ^ p / (1 - r))) (Ioo 0 1) →
      Integrable (fun r ↦ ‖sphereMean n q h r‖ ^ p) μw ∧
        ∫ r, ‖sphereMean n q h r‖ ^ p ∂μw = mixedNormPreFunctional n p q φ h := fun h hh ↦ by
    have hae : ∀ᵐ r ∂volume.restrict (Ioo 0 1),
        sphereMean n q h r ^ p * (φ r ^ p / (1 - r)) = w_nn r • ‖sphereMean n q h r‖ ^ p := by
      filter_upwards [hw_ae.ae_eq_mk, ae_Ioo fun r hr ↦
        div_nonneg (Real.rpow_nonneg (nw_nn hφ r hr) p) (sub_nonneg.mpr hr.2.le)] with r hwr hwn
      rw [Real.norm_of_nonneg (hsn _ _), NNReal.smul_def, smul_eq_mul, show (w_nn r : ℝ) =
        φ r ^ p / (1 - r) from by dsimp [w_nn]; rw [← hwr]; exact max_eq_left hwn, mul_comm]
    exact ⟨(integrable_withDensity_iff_integrable_smul hw_m).mpr (hh.congr hae), by
      rw [integral_withDensity_eq_integral_smul hw_m, mixedNormPreFunctional_def]
      exact (integral_congr_ae hae).symm⟩
  let u := sphereMean n q f; let v := sphereMean n q g; let Cq := max (1 : ℝ) (2 ^ (1 / q - 1))
  have hCq : 0 < Cq := zero_lt_one.trans_le (le_max_left _ _)
  have hm : ∀ h, DifferentiableOn ℂ h (unitBall n) → AEStronglyMeasurable (sphereMean n q h) μw :=
    fun _ hh ↦ (((continuousOn_sphereMean hq hh.continuousOn).mono
      Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo).mono_ac
      (withDensity_absolutelyContinuous _ _)
  obtain ⟨hu_i, hu_v⟩ := h_eq f hf.2; obtain ⟨hv_i, hv_v⟩ := h_eq g hg.2
  obtain ⟨hfg_i, hfg_v⟩ := h_eq (f + g) (memMixedNormSpace_add hp hq hφ hf hg).2
  have huv_i : Integrable (fun r ↦ ‖(u + v) r‖ ^ p) μw := Integrable.mono'
    ((hu_i.add hv_i).const_mul (max 1 (2 ^ (p - 1))))
    (((hm f hf.1).add (hm g hg.1)).norm.aemeasurable.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun r ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (add_nonneg (hsn f r)
        (hsn g r)), Real.norm_of_nonneg (hsn f r), Real.norm_of_nonneg (hsn g r)]
      exact rpow_add_le_mul (hsn f r) (hsn g r) hp)
  have hint_le : ∫ r, ‖sphereMean n q (f + g) r‖ ^ p ∂μw ≤ Cq ^ p * ∫ r, ‖(u + v) r‖ ^ p ∂μw := by
    rw [← integral_const_mul]; refine integral_mono_ae hfg_i (huv_i.const_mul _)
      (withDensity_absolutelyContinuous _ _ (ae_Ioo fun r hr ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (hsn _ _), Real.norm_of_nonneg (add_nonneg (hsn f r) (hsn g r)),
          ← Real.mul_rpow hCq.le (add_nonneg (hsn f r) (hsn g r))]
        exact Real.rpow_le_rpow (hsn _ _)
          (sphereMean_add_le hq hf.1.continuousOn hg.1.continuousOn ⟨hr.1.le, hr.2⟩) hp.le))
  rw [quasinormAddConst, mul_comm (max 1 (2 ^ (1 / p - 1))), mul_assoc, mixedNormQuasinorm_def,
    ← hfg_v]
  exact ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le
    (one_div_nonneg.mpr hp.le)).trans_eq (mul_rpow_one_div hCq.le
      (integral_nonneg fun _ ↦ by positivity) hp.ne')).trans (mul_le_mul_of_nonneg_left (by
    rw [mixedNormQuasinorm_def, mixedNormQuasinorm_def, ← hu_v, ← hv_v]
    exact rpow_integral_norm_add_le u v hp (hm f hf.1) (hm g hg.1) hu_i hv_i) hCq.le)

end SphereMeansAndMixedNorm

/-! ### Hardy Monotonicity, Pointwise Bounds, and Stević's Radial Derivative Estimate -/
section PointwiseAndRadialEstimates

private lemma subharmonicOn_norm_rpow_of_analyticOnNhd {q : ℝ} (hq : 0 < q)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    TauCeti.SubharmonicOn (fun z ↦ ‖g z‖ ^ q) (ball 0 1) := by
  refine ⟨(hg.mono ball_subset_closedBall).continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq.le,
    fun x hx ↦ Filter.Eventually.frequently ?_⟩
  by_cases hgx : g x = 0
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r _
    rw [hgx, norm_zero, Real.zero_rpow hq.ne']; exact average_nonneg fun _ ↦ by positivity
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx)
    ((hg x (ball_subset_closedBall hx)).continuousAt.eventually_ne hgx))
  filter_upwards [Ioo_mem_nhdsGT hδ0] with r hr
  have hhm : InnerProductSpace.HarmonicOnNhd (fun y ↦ q * Real.log ‖g y‖) (closedBall x r) :=
    fun y hy ↦ ((hg y (ball_subset_closedBall (hδ (closedBall_subset_ball hr.2 hy)).1)
      ).harmonicAt_log_norm (hδ (closedBall_subset_ball hr.2 hy)).2).const_smul
  calc ‖g x‖ ^ q = Real.exp (⨍ y in ball x r, q * Real.log ‖g y‖) := by
        rw [hhm.setAverage_ball_eq (μ := volume) hr.1, mul_comm,
          ← Real.rpow_def_of_pos (norm_pos_iff.mpr hgx)]
    _ ≤ ⨍ y in ball x r, Real.exp (q * Real.log ‖g y‖) := convexOn_exp.map_set_average_le
        Real.continuous_exp.continuousOn isClosed_univ (measure_ball_pos volume x hr.1).ne'
        measure_ball_lt_top.ne (ae_of_all _ fun _ ↦ mem_univ _)
        ((hhm.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
          ball_subset_closedBall)
        (((Real.continuous_exp.comp_continuousOn hhm.continuousOn).integrableOn_compact
          (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
    _ = ⨍ y in ball x r, ‖g y‖ ^ q := setAverage_congr_fun measurableSet_ball
        (ae_of_all _ fun y hy ↦ by rw [Real.rpow_def_of_pos (norm_pos_iff.mpr
          (hδ (closedBall_subset_ball hr.2 (ball_subset_closedBall hy))).2), mul_comm])

private lemma norm_rpow_le_circleAverage_poissonKernel {q : ℝ} (hq : 0 < q)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖g w‖ ^ q ≤ Real.circleAverage (poissonKernel 0 w • fun z ↦ ‖g z‖ ^ q) 0 1 := by
  let u : ℂ → ℝ := fun z ↦ ‖g z‖ ^ q
  have huc : ContinuousOn u (closedBall 0 1) :=
    hg.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq.le
  have huc_sp : ContinuousOn u (sphere 0 |(1 : ℝ)|) := by
    simpa [abs_one] using huc.mono sphere_subset_closedBall
  classical
  let H : ℂ → ℝ := fun z ↦ if z ∈ ball (0 : ℂ) 1 then TauCeti.planarPoissonIntegral u 0 1 z else u z
  have hHb : ∀ y ∈ ball (0 : ℂ) 1, H y = TauCeti.planarPoissonIntegral u 0 1 y := fun _ hy ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have hHs : ∀ y ∈ sphere (0 : ℂ) 1, H y = u y := fun _ hy ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (sphere_disjoint_ball.notMem_of_mem_left hy)
  have hH_hm : InnerProductSpace.HarmonicOnNhd H (ball 0 1) := fun z hz ↦
    (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem
      ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds hz) hHb)).2
      (TauCeti.harmonicOnNhd_planarPoissonIntegral huc_sp.circleIntegrable' z
        (by simpa [abs_one] using sphere_disjoint_ball.notMem_of_mem_right hz))
  have hH_ct : ContinuousOn H (closedBall 0 1) := fun z hz ↦ by
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · exact (hH_hm z hzb).1.continuousAt.continuousWithinAt.mono (subset_univ _)
    have hz_sp : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (le_antisymm
      (mem_closedBall_zero_iff.mp hz) (not_lt.mp (by simpa [mem_ball_zero_iff] using hzb)))
    have hcb : closedBall (0 : ℂ) 1 = ball 0 1 ∪ sphere 0 1 := by ext y; simp [le_iff_lt_or_eq]
    have hP : Tendsto (TauCeti.planarPoissonIntegral u 0 1) (𝓝[ball 0 1] z) (𝓝 (u z)) := by
      simpa [abs_one] using
        TauCeti.tendsto_planarPoissonIntegral huc_sp (by simpa [abs_one] using hz_sp)
    dsimp only [H]; rw [ContinuousWithinAt, hcb, nhdsWithin_union, tendsto_sup,
      ite_eq_right_iff.mpr fun h ↦ absurd h hzb]
    exact ⟨hP.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hy ↦ (hHb _ hy).symm),
      ((huc z (sphere_subset_closedBall hz_sp)).mono_left (nhdsWithin_mono z
        sphere_subset_closedBall)).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hy ↦ (hHs _ hy).symm)⟩
  exact ((subharmonicOn_norm_rpow_of_analyticOnNhd hq hg).le_of_le_sphere huc hH_hm hH_ct
    (fun _ hz ↦ (hHs _ hz).ge) w (ball_subset_closedBall hw)).trans_eq
    (by rw [hHb w hw, TauCeti.planarPoissonIntegral_def])

/-- **Hardy's convexity theorem for sphere integral means**: for $0 < q$ and $f$ holomorphic on
$\mathbb{B}_n$, the function $r \mapsto M_q(f, r)$ is monotone nondecreasing on $[0, 1)$. -/
theorem monotoneOn_sphereMean {n : ℕ} {q : ℝ} (hq : 0 < q)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n)) :
    MonotoneOn (sphereMean n q f) (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr; rcases eq_or_lt_of_le hr with rfl | hr_lt; · exact le_rfl
  have hr₂_pos : 0 < r₂ := hr₁.1.trans_lt hr_lt; let w : ℂ := ((r₁ / r₂ : ℝ) : ℂ)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (div_nonneg hr₁.1 hr₂_pos.le)]
    exact (div_lt_one hr₂_pos).mpr hr_lt
  let g : ℝ → USph n → ℂ := fun θ ζ ↦ f (((r₂ : ℂ) * circleMap 0 1 θ) • (ζ : CS n))
  have hpt : ∀ ζ : USph n, ‖f (r₁ • (ζ : CS n))‖ ^ q ≤ (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π), poissonKernel 0 w (circleMap 0 1 θ) * ‖g θ ζ‖ ^ q := fun ζ ↦ by
    let hζ : ℂ → ℂ := fun u ↦ f (((r₂ : ℂ) * u) • (ζ : CS n)); let R := (1 + 1 / r₂) / 2
    have hR : 1 < R := by dsimp [R]; linarith [one_lt_one_div hr₂_pos hr₂.2]
    have hhζ : AnalyticOnNhd ℂ hζ (closedBall 0 1) := fun u hu ↦
      (hf.comp (fun _ _ ↦ ((differentiableAt_id.const_mul (r₂ : ℂ)).smul_const
        (ζ : CS n)).differentiableWithinAt) fun v (hv : v ∈ ball 0 R) ↦ by
          rw [mem_unitBall_iff, norm_smul, norm_mul, Complex.norm_of_nonneg hr₂_pos.le,
            mem_sphere_zero_iff_norm.mp ζ.2, mul_one]
          exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) hr₂_pos).trans
            (by dsimp [R]; nlinarith [mul_div_cancel₀ (1 : ℝ) hr₂_pos.ne', hr₂.2])).analyticAt
        ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).mem_nhds (mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hu).trans_lt hR)))
    have hsub := norm_rpow_le_circleAverage_poissonKernel hq hhζ hw_ball
    rw [show hζ w = f (r₁ • (ζ : CS n)) by dsimp [hζ, w]; congr 1; rw [← Complex.ofReal_mul,
        mul_div_cancel₀ _ hr₂_pos.ne', Complex.coe_smul], Real.circleAverage_def, smul_eq_mul]
      at hsub
    simpa only [Pi.smul_apply', smul_eq_mul] using hsub
  rw [sphereMean_def, sphereMean_def]
  refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (one_div_nonneg.mpr hq.le)
  let Fp : USph n × ℝ → ℝ := fun p ↦ poissonKernel 0 w (circleMap 0 1 p.2) * ‖g p.2 p.1‖ ^ q
  have hFp_ct : Continuous Fp := (((TauCeti.continuousOn_poissonKernel
      (sphere_disjoint_ball.notMem_of_mem_right hw_ball)).comp_continuous
      (continuous_circleMap 0 1) (circleMap_mem_sphere 0 zero_le_one)).comp continuous_snd).mul
    ((hf.continuousOn.comp_continuous (Continuous.smul (continuous_const.mul
      ((continuous_circleMap 0 1).comp continuous_snd))
      (continuous_subtype_val.comp continuous_fst)) fun p ↦ by
      change ((r₂ : ℂ) * circleMap 0 1 p.2) • (p.1 : CS n) ∈ unitBall n
      rw [mem_unitBall_iff, norm_smul, norm_mul, Complex.norm_of_nonneg hr₂_pos.le,
        norm_circleMap_zero, abs_one, mul_one, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      exact hr₂.2).norm.rpow_const fun _ ↦ Or.inr hq.le)
  have hFp_int : Integrable Fp ((σSph n).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    have hpr := Measure.prod_restrict (μ := σSph n) (ν := volume) univ (Ioc (0 : ℝ) (2 * π))
    simp only [Measure.restrict_univ] at hpr; rw [hpr]
    exact (hFp_ct.continuousOn.integrableOn_compact
      (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))).mono_set
      (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have h_in : ∀ θ : ℝ, (∫ ζ : USph n, Fp (ζ, θ) ∂σSph n) =
      poissonKernel 0 w (circleMap 0 1 θ) * ∫ ζ : USph n, ‖f (r₂ • (ζ : CS n))‖ ^ q ∂σSph n :=
    fun θ ↦ by
      let c := circleMap 0 1 θ; have hc0 : c ≠ 0 := by simp [c]
      let rot : CS n ≃ₗᵢ[ℝ] CS n :=
        { toFun := (c • ·), map_add' := smul_add c,
          map_smul' := fun (r : ℝ) x ↦ (smul_comm (r : ℂ) c x).symm,
          invFun := (c⁻¹ • ·), left_inv := inv_smul_smul₀ hc0,
          right_inv := smul_inv_smul₀ hc0, norm_map' := fun x ↦ by simp [c, norm_smul] }
      have h_map := rot.map_uniformSphereMeasure
      have h_rot := MeasureTheory.integral_map (μ := σSph n)
        (rot.continuous.measurable.subtype_map _).aemeasurable
        (by rw [h_map]; exact ((cont_sph hf.continuousOn hr₂).norm.rpow_const
              fun _ ↦ Or.inr hq.le).aestronglyMeasurable)
      rw [h_map] at h_rot; dsimp only [Fp]; rw [integral_const_mul]; congr 1
      rw [show (fun ζ : USph n ↦ ‖g θ ζ‖ ^ q) = fun ζ ↦
          ‖f (r₂ • ((Subtype.map rot (fun x hx ↦ by simpa using hx) ζ : USph n) : CS n))‖ ^ q by
        ext ζ; dsimp only [g, Subtype.map]; rw [mul_smul, ← Complex.coe_smul]; rfl]
      exact h_rot.symm
  have hca1 := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := 1)
    (by simpa [abs_one] using hw_ball)
  rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    at hca1
  refine (integral_mono (int_sphere_rpow hq.le hf.continuousOn hr₁) (by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hFp_int.integral_prod_left.const_mul _) hpt).trans_eq ?_
  calc (∫ ζ : USph n, ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Fp (ζ, θ)) ∂σSph n)
      = (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ ζ : USph n, Fp (ζ, θ) ∂σSph n := by
        simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_const_mul]
        rw [integral_integral_swap hFp_int]
    _ = ∫ ζ : USph n, ‖f (r₂ • (ζ : CS n))‖ ^ q ∂σSph n := by
        simp_rw [h_in, integral_mul_const]; rw [← mul_assoc, hca1, one_mul]

private lemma nw_anti {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) : AntitoneOn φ (Ico 0 1) := by
  obtain ⟨a, _, ha, _, hant, _, _, _⟩ := hφ.2.2; intro r₁ hr₁ r₂ hr₂ hle
  have h1 := sub_pos.mpr hr₁.2; have h2 := sub_pos.mpr hr₂.2; have := hφ.nonneg hr₁
  rw [← div_mul_cancel₀ (φ r₁) (Real.rpow_pos_of_pos h1 a).ne',
    ← div_mul_cancel₀ (φ r₂) (Real.rpow_pos_of_pos h2 a).ne']
  exact mul_le_mul (hant hr₁ hr₂ hle) (Real.rpow_le_rpow h2.le (by linarith) ha.le)
    (by positivity) (by positivity)

private lemma diff_comp_mobius {n : ℕ} {f : CS n → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    {a : CS n} (ha : a ∈ ball (0 : CS n) 1) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    DifferentiableOn ℂ (fun u ↦ f ((R : ℂ) • unitBallMobius a u)) (unitBall n) :=
  hf.comp ((unitBall_def n ▸ differentiableOn_unitBallMobius ha).const_smul (R : ℂ)) fun u hu ↦ by
    rw [unitBall_def] at hu; change (R : ℂ) • unitBallMobius a u ∈ unitBall n
    rw [mem_unitBall_iff, norm_smul, Complex.norm_of_nonneg hR0.le]
    exact (mul_le_of_le_one_right hR0.le
      (mem_ball_zero_iff.mp (mapsTo_unitBallMobius ha hu)).le).trans_lt hR1

private lemma tendsto_sphere_mobius {n : ℕ} {q : ℝ} (hq : 0 < q) {f : CS n → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) {a : CS n} (ha : a ∈ ball (0 : CS n) 1) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) :
    Tendsto (fun k : ℕ ↦ ∫ ζ : USph n, ‖f ((R : ℂ) • unitBallMobius a
        ((1 - 1 / ((k : ℝ) + 2)) • (ζ : CS n)))‖ ^ q ∂σSph n)
      atTop (𝓝 (∫ ζ : USph n, ‖f (R • (unitBallMobiusSphere ha ζ : CS n))‖ ^ q ∂σSph n)) := by
  obtain ⟨MR, hMR⟩ := (isCompact_closedBall (0 : CS n) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono fun _ hw ↦ mem_ball_cb hR1 hw)
  let s : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hs01 : ∀ k, s k ∈ Ico (0 : ℝ) 1 := fun k ↦
    ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)),
      sub_lt_self 1 (by positivity)⟩
  have hsl : Tendsto s atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ MR ^ q)
    (fun k ↦ (int_sphere_rpow hq.le (diff_comp_mobius hf ha hR0 hR1).continuousOn
      (hs01 k)).aestronglyMeasurable) (integrable_const _) (fun k ↦ ae_of_all _ fun ζ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hMR _ (mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Complex.norm_of_nonneg hR0.le]; exact mul_le_of_le_one_right hR0.le
          (mem_closedBall_zero_iff.mp (mapsTo_closedBall_unitBallMobius ha
            (mem_closedBall_zero_iff.mpr
              ((norm_smul_sph ζ (hs01 k).1).symm ▸ (hs01 k).2.le))))))) hq.le)
    (ae_of_all _ fun ζ ↦ ?_)
  have hf_at : ContinuousAt f ((R : ℂ) • (unitBallMobiusSphere ha ζ : CS n)) :=
    hf.continuousOn.continuousAt ((isOpen_unitBall n).mem_nhds (by
      rw [mem_unitBall_iff, norm_smul, Complex.norm_of_nonneg hR0.le,
        mem_sphere_zero_iff_norm.mp (unitBallMobiusSphere ha ζ).2, mul_one]; exact hR1))
  rw [coe_unitBallMobiusSphere] at hf_at; rw [coe_unitBallMobiusSphere, ← Complex.coe_smul]
  have hsζ : Tendsto (fun k ↦ s k • (ζ : CS n)) atTop (𝓝[closedBall 0 1] (ζ : CS n)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hsl.smul_const (ζ : CS n),
      Filter.Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr
        ((norm_smul_sph ζ (hs01 k).1).symm ▸ (hs01 k).2.le)⟩
  exact (hf_at.tendsto.comp (tendsto_const_nhds.smul (((continuousOn_unitBallMobius_closedBall ha
    (ζ : CS n) (sphere_subset_closedBall ζ.2)).tendsto).comp hsζ))).norm.rpow_const (Or.inr hq.le)

private lemma poissonSzegoKernel_le_of_div {n : ℕ} {z a : CS n} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hz : (1 + ‖z‖) / 2 < R) (ha : a = R⁻¹ • z) (η : USph n) :
    poissonSzegoKernel a (η : CS n) ≤ (8 / (1 - ‖z‖ ^ 2)) ^ n := by
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, (by linarith : ‖z‖ < R).trans hR1]
  have han : ‖a‖ = ‖z‖ / R := by
    rw [ha, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_mul_eq_div]
  have ha1 : ‖a‖ < 1 := han ▸ (div_lt_one hR0).mpr (by linarith)
  have h1a2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, ha1]
  have hden : 1 - ‖a‖ ≤ ‖1 - inner ℂ (η : CS n) a‖ := by
    have hcs : ‖inner ℂ (η : CS n) a‖ ≤ ‖a‖ := by
      simpa [mem_sphere_zero_iff_norm.mp η.2] using norm_inner_le_norm (η : CS n) a
    linarith [norm_sub_norm_le (1 : ℂ) (inner ℂ (η : CS n) a), show ‖(1 : ℂ)‖ = 1 from norm_one]
  have h1a : (1 - ‖z‖ ^ 2) / 4 ≤ 1 - ‖a‖ := by
    rw [han, show 1 - ‖z‖ / R = (R - ‖z‖) / R by field_simp [hR0.ne']]
    exact (by nlinarith [norm_nonneg z] : (1 - ‖z‖ ^ 2) / 4 ≤ (1 - ‖z‖) / 2).trans
      ((by linarith : (1 - ‖z‖) / 2 ≤ R - ‖z‖).trans (le_div_self (by linarith) hR0 hR1.le))
  rw [poissonSzegoKernel_def]; refine pow_le_pow_left₀ (by positivity) ?_ n
  calc (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ (η : CS n) a‖ ^ 2
      ≤ (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 := div_le_div_of_nonneg_left h1a2
        (sq_pos_of_pos (sub_pos.mpr ha1)) (sq_le_sq' (by linarith) hden)
    _ = (1 + ‖a‖) / (1 - ‖a‖) := by
        rw [show 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) by ring, sq,
          mul_div_mul_left _ _ (sub_pos.mpr ha1).ne']
    _ ≤ 2 / ((1 - ‖z‖ ^ 2) / 4) := div_le_div₀ (by positivity) (by linarith) (by positivity) h1a
    _ = 8 / (1 - ‖z‖ ^ 2) := by field_simp [h1r2.ne']; ring

private lemma norm_apply_le_sphereMean {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    {f : CS n → ℂ} (hf : DifferentiableOn ℂ f (unitBall n)) {z : CS n} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hz : (1 + ‖z‖) / 2 < R) :
    ‖f z‖ ≤ (8 / (1 - ‖z‖ ^ 2)) ^ ((n : ℝ) / q) * sphereMean n q f R := by
  have ha : R⁻¹ • z ∈ ball (0 : CS n) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_mul_eq_div]
    exact (div_lt_one hR0).mpr (by linarith)
  have hlim : ‖f z‖ ^ q ≤
      ∫ ζ : USph n, ‖f (R • (unitBallMobiusSphere ha ζ : CS n))‖ ^ q ∂σSph n := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_sphere_mobius hq hf ha hR0 hR1) (Filter.Eventually.of_forall fun k ↦ ?_)
    have hs0 : 0 ≤ (1 : ℝ) - 1 / ((k : ℝ) + 2) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    have hm := monotoneOn_sphereMean hq (diff_comp_mobius hf ha hR0 hR1) ⟨le_rfl, zero_lt_one⟩
      ⟨hs0, sub_lt_self 1 (by positivity)⟩ hs0
    rw [show sphereMean n q (fun u ↦ f ((R : ℂ) • unitBallMobius (R⁻¹ • z) u)) 0 = ‖f z‖ by
      rw [sphereMean_def]; simp [Measure.real_def, ← Real.rpow_mul (norm_nonneg _), hq.ne',
        unitBallMobius_zero_right, smul_smul, hR0.ne'], sphereMean_def] at hm
    exact (Real.rpow_le_rpow (norm_nonneg _) hm hq.le).trans_eq (by
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hq.ne',
        Real.rpow_one])
  rw [integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel ha
    (fun w ↦ ‖f (R • (unitBallMobiusSphere ha w : CS n))‖ ^ q)] at hlim
  have h_mob : ‖f z‖ ^ q ≤ ∫ η : USph n, poissonSzegoKernel (R⁻¹ • z) η *
      ‖f (R • (η : CS n))‖ ^ q ∂σSph n := hlim.trans_eq (integral_congr_ae (ae_of_all _ fun η ↦
    by dsimp only; rw [unitBallMobiusSphere_unitBallMobiusSphere, mul_comm]))
  have hf_int := int_sphere_rpow hq.le hf.continuousOn ⟨hR0.le, hR1⟩
  have hker := poissonSzegoKernel_le_of_div hR0 hR1 hz rfl
  have h_int_le : (∫ η : USph n, poissonSzegoKernel (R⁻¹ • z) η * ‖f (R • (η : CS n))‖ ^ q
      ∂σSph n) ≤ (8 / (1 - ‖z‖ ^ 2)) ^ n * ∫ η : USph n, ‖f (R • (η : CS n))‖ ^ q ∂σSph n := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun η ↦ mul_nonneg (poissonSzegoKernel_nonneg
      (ball_subset_closedBall ha)) (by positivity)) (hf_int.const_mul _) (ae_of_all _ fun η ↦
      mul_le_mul_of_nonneg_right (hker η) (by positivity))
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, (by linarith : ‖z‖ < R).trans hR1]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (by positivity)
    (sphereMean_nonneg n q f R)) hq).mp ((h_mob.trans h_int_le).trans_eq (by
    rw [Real.mul_rpow (by positivity) (sphereMean_nonneg n q f R),
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hq.ne', Real.rpow_natCast,
      sphereMean_def, one_div, Real.rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) hq.ne']))

/-- Pointwise evaluation estimate for functions in $H(p, q, \phi)$. -/
theorem norm_apply_le_of_memMixedNormSpace {n : ℕ} [NeZero n] {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    ∃ C > (0 : ℝ), ∀ f, MemMixedNormSpace n p q φ f → ∀ z ∈ unitBall n,
      ‖f z‖ ≤ C / (φ ‖z‖ * (1 - ‖z‖ ^ 2) ^ ((n : ℝ) / q)) * mixedNormQuasinorm n p q φ f := by
  obtain ⟨c₁, hc₁, _, _, hdoub⟩ := hφ.doubling
  refine ⟨2 ^ (1 / p) * 8 ^ ((n : ℝ) / q) / c₁, by positivity, fun f hf z hz ↦ ?_⟩
  let r := ‖z‖; have hr0 : 0 ≤ r := norm_nonneg z; have hr1 : r < 1 := mem_unitBall_iff.mp hz
  have hφr : 0 < φ r := hφ.pos ⟨hr0, hr1⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr1; have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  let r₀ := (1 + r) / 2; let r₁ := (3 + r) / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₁ : r₁ < 1 := by dsimp [r₁]; linarith
  let K := (1 - r ^ 2) ^ ((n : ℝ) / q) / 8 ^ ((n : ℝ) / q) * ‖f z‖
  have hK : 0 ≤ K := by positivity
  have hI_sub : Ioo r₀ r₁ ⊆ Ioo 0 1 := fun R hR ↦ ⟨hr₀.trans hR.1, hR.2.trans hr₁⟩
  have h_ev : ∫ _ in Ioo r₀ r₁, (c₁ * φ r) ^ p * (2 / (1 - r)) * K ^ p =
      (1 / 2) * (c₁ * φ r * K) ^ p := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by
      dsimp [r₀, r₁]; linarith), smul_eq_mul, Real.mul_rpow (by positivity) hK,
      show r₁ - r₀ = (1 - r) / 4 by dsimp [r₀, r₁]; ring]
    field_simp [h1r.ne']; norm_num
  have hI_le : (1 / 2) * (c₁ * φ r * K) ^ p ≤ mixedNormPreFunctional n p q φ f := by
    rw [← h_ev, mixedNormPreFunctional_def]
    refine (setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hf.2.mono_set hI_sub) measurableSet_Ioo fun R hR ↦ ?_).trans
      (setIntegral_mono_set hf.2 (ae_Ioo fun _ hr ↦ preInt_nn hφ f hr) hI_sub.eventuallySubset)
    have hsp := norm_apply_le_sphereMean hq hf.1 (hr₀.trans hR.1) (hR.2.trans hr₁) hR.1
    rw [Real.div_rpow (by norm_num) h1r2.le] at hsp
    have hK_le : K ≤ sphereMean n q f R := (mul_le_mul_of_nonneg_left hsp (by positivity)).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < 8 ^ ((n : ℝ) / q)).ne',
        (Real.rpow_pos_of_pos h1r2 ((n : ℝ) / q)).ne'])
    have hc_le := (hdoub ⟨hr0, hr1⟩ ⟨by dsimp [r₀] at hR; linarith [hR.1], hR.2.le⟩).1
    have h1R : 0 < 1 - R := sub_pos.mpr (hR.2.trans hr₁)
    have h2r : 2 / (1 - r) ≤ 1 / (1 - R) := by
      rw [div_le_div_iff₀ h1r h1R]; dsimp [r₀] at hR; linarith [hR.1]
    have hφR := hφ.nonneg ⟨hr₀.le.trans hR.1.le, hR.2.trans hr₁⟩
    rw [show (c₁ * φ r) ^ p * (2 / (1 - r)) * K ^ p = K ^ p * ((c₁ * φ r) ^ p * (2 / (1 - r)))
      by ring, ← mul_one_div (φ R ^ p)]
    exact mul_le_mul (Real.rpow_le_rpow hK hK_le hp.le) (mul_le_mul (Real.rpow_le_rpow
      (by positivity) hc_le hp.le) h2r (by positivity) (Real.rpow_nonneg hφR p)) (by positivity)
      (Real.rpow_nonneg (hK.trans hK_le) p)
  have h_rpow : c₁ * φ r * K ≤ 2 ^ (1 / p) * mixedNormQuasinorm n p q φ f :=
    (le_rpow_one_div (by positivity) hp
      (show (c₁ * φ r * K) ^ p ≤ 2 * mixedNormPreFunctional n p q φ f by linarith)).trans_eq (by
      rw [Real.mul_rpow zero_le_two (mixedNormPreFunctional_nonneg n p q (nw_nn hφ) f),
        mixedNormQuasinorm_def])
  change ‖f z‖ ≤ _ / (φ r * (1 - r ^ 2) ^ ((n : ℝ) / q)) * _
  rw [show ‖f z‖ = (8 ^ ((n : ℝ) / q) / (c₁ * (φ r * (1 - r ^ 2) ^ ((n : ℝ) / q)))) *
      (c₁ * φ r * K) by
    dsimp [K]; field_simp [hc₁.ne', hφr.ne', (Real.rpow_pos_of_pos h1r2 ((n : ℝ) / q)).ne',
      (by positivity : (0 : ℝ) < 8 ^ ((n : ℝ) / q)).ne']]
  exact (mul_le_mul_of_nonneg_left h_rpow (by positivity)).trans_eq (by ring)

private lemma norm_iterate_radialDeriv_le_no_norm {n : ℕ} [NeZero n] (m : ℕ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    ∃ C > (0 : ℝ), ∀ f, MemMixedNormSpace n p q φ f → ∀ z ∈ unitBall n,
      ‖(radialDeriv^[m] f) z‖ ≤ C / (φ ‖z‖ * (1 - ‖z‖ ^ 2) ^ ((m : ℝ) + (n : ℝ) / q)) *
        mixedNormQuasinorm n p q φ f := by
  obtain ⟨C₁, hC₁, hpt⟩ := norm_apply_le_of_memMixedNormSpace (n := n) hp hq hφ
  obtain ⟨c₁, hc₁, _, _, hdoub⟩ := hφ.doubling
  let c₀ := min c₁ 1; have hc₀ : 0 < c₀ := lt_min hc₁ zero_lt_one
  refine ⟨(m.factorial : ℝ) * 4 ^ ((m : ℝ) + (n : ℝ) / q) * C₁ / c₀, by positivity,
    fun f hf z hz ↦ ?_⟩
  let r := ‖z‖; have hr0 : 0 ≤ r := norm_nonneg z; have hr1 : r < 1 := mem_unitBall_iff.mp hz
  have hφr : 0 < φ r := hφ.pos ⟨hr0, hr1⟩; have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  let R := (1 - r) / 2; have hR : 0 < R := by dsimp [R]; linarith
  have hbm : ∀ u ∈ closedBall (0 : ℂ) R, Complex.exp u • z ∈ unitBall n ∧
      (1 - r ^ 2) / 4 ≤ 1 - ‖Complex.exp u • z‖ ^ 2 ∧ c₀ * φ r ≤ φ ‖Complex.exp u • z‖ :=
    fun u hu ↦ by
      have hexp : Real.exp u.re ≤ (1 - R)⁻¹ := (Real.exp_le_exp.mpr ((Complex.re_le_norm u).trans
        (by simpa using hu))).trans ((le_inv_comm₀ (by dsimp [R]; linarith) (Real.exp_pos R)).mp
          (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-R)]))
      have hnu : ‖Complex.exp u • z‖ ≤ 2 * r / (1 + r) := by
        rw [norm_smul, Complex.norm_exp]; exact (mul_le_mul_of_nonneg_right hexp hr0).trans_eq
          (by dsimp [R]; rw [show 1 - (1 - r) / 2 = (1 + r) / 2 by ring, inv_div]; ring)
      have huz := hnu.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
      have hh : (1 - r) / 2 ≤ 1 - ‖Complex.exp u • z‖ := by
        have hle : 2 * r / (1 + r) ≤ (1 + r) / 2 := by
          rw [div_le_div_iff₀ (by linarith) zero_lt_two]; nlinarith
        linarith
      have hpr := mul_le_mul hh (show (1 : ℝ) ≤ 1 + ‖Complex.exp u • z‖ by
        linarith [norm_nonneg (Complex.exp u • z)]) zero_le_one (by linarith)
      refine ⟨mem_unitBall_iff.mpr huz, by nlinarith, ?_⟩
      rcases le_or_gt ‖Complex.exp u • z‖ r with hle | hgt
      · exact (mul_le_of_le_one_left hφr.le (min_le_right _ _)).trans
          (nw_anti hφ ⟨norm_nonneg _, huz⟩ ⟨hr0, hr1⟩ hle)
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hφr.le).trans (hdoub ⟨hr0, hr1⟩
          ⟨hgt.le, hnu.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith)⟩).1
  let N := mixedNormQuasinorm n p q φ f
  have hN : 0 ≤ N := mixedNormQuasinorm_nonneg n p q (nw_nn hφ) f
  let Ms := (4 ^ ((n : ℝ) / q) * C₁ / c₀) / (φ r * (1 - r ^ 2) ^ ((n : ℝ) / q)) * N
  have hcau : ‖(radialDeriv^[m] f) z‖ ≤ (m.factorial : ℝ) * Ms / R ^ m := by
    rw [← iteratedDeriv_comp_exp_smul_zero (isOpen_unitBall n) hf.1 hz m]
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR
      ((DifferentiableOn.mono (fun u hu ↦ (hasDerivAt_comp_exp_smul (isOpen_unitBall n) hf.1
        (hbm u hu).1).differentiableAt.differentiableWithinAt)
        closure_ball_subset_closedBall).diffContOnCl) fun u hu ↦ ?_
    obtain ⟨huz, hlow, hφu⟩ := hbm u (sphere_subset_closedBall hu)
    refine (hpt f hf _ huz).trans (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left hC₁.le
      (mul_pos (mul_pos hc₀ hφr) (Real.rpow_pos_of_pos (by positivity) _)) (mul_le_mul hφu
      (Real.rpow_le_rpow (by positivity) hlow (by positivity)) (by positivity)
      (hφ.nonneg ⟨norm_nonneg _, mem_unitBall_iff.mp huz⟩))).trans_eq ?_) hN)
    rw [Real.div_rpow h1r2.le (by norm_num : (0 : ℝ) ≤ 4)]
    field_simp [hc₀.ne', hφr.ne', (by positivity : (0 : ℝ) < 4 ^ ((n : ℝ) / q)).ne',
      (Real.rpow_pos_of_pos h1r2 ((n : ℝ) / q)).ne']
  have hRm : (1 - r ^ 2) ^ m / (4 : ℝ) ^ m ≤ R ^ m := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) (by dsimp [R]; nlinarith) m
  refine (hcau.trans (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    (div_pos (pow_pos h1r2 m) (pow_pos (by norm_num) m)) hRm)).trans_eq ?_
  change (m.factorial : ℝ) * Ms / ((1 - r ^ 2) ^ m / 4 ^ m) = ((m.factorial : ℝ) *
    4 ^ ((m : ℝ) + (n : ℝ) / q) * C₁ / c₀) / (φ r * (1 - r ^ 2) ^ ((m : ℝ) + (n : ℝ) / q)) * N
  dsimp [Ms]; rw [Real.rpow_add h1r2, Real.rpow_natCast, Real.rpow_add (by norm_num),
    Real.rpow_natCast]
  field_simp [hc₀.ne', hφr.ne', (Real.rpow_pos_of_pos h1r2 ((n : ℝ) / q)).ne',
    (pow_pos h1r2 m).ne', (by positivity : (4 : ℝ) ^ ((n : ℝ) / q) ≠ 0),
    (pow_pos (by norm_num : (0 : ℝ) < 4) m).ne']

/-- **Stević's higher radial derivative estimate** for $H(p, q, \phi)$. -/
theorem norm_iterate_radialDeriv_le_of_memMixedNormSpace {n m : ℕ} [NeZero n] (hm : 1 ≤ m)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) :
    ∃ C > (0 : ℝ), ∀ f, MemMixedNormSpace n p q φ f → ∀ z ∈ unitBall n,
      ‖(radialDeriv^[m] f) z‖ ≤ C * ‖z‖ / (φ ‖z‖ * (1 - ‖z‖ ^ 2) ^ ((m : ℝ) + (n : ℝ) / q)) *
        mixedNormQuasinorm n p q φ f := by
  obtain ⟨C₂, hC₂, hbd⟩ := norm_iterate_radialDeriv_le_no_norm (n := n) m hp hq hφ
  obtain ⟨c₁, hc₁, _, _, hdoub⟩ := hφ.doubling
  let C := max (2 * C₂) (2 * C₂ / (c₁ * (3 / 4 : ℝ) ^ ((m : ℝ) + (n : ℝ) / q)))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun f hf z hz ↦ ?_⟩
  let r := ‖z‖; have hr0 := norm_nonneg z; have hr1 := mem_unitBall_iff.mp hz
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hφr := hφ.pos ⟨hr0, hr1⟩; have hN := mixedNormQuasinorm_nonneg n p q (nw_nn hφ) f
  by_cases hr_half : r < 1 / 2
  · let M₀ := C₂ / (c₁ * φ r * (3 / 4 : ℝ) ^ ((m : ℝ) + (n : ℝ) / q)) *
      mixedNormQuasinorm n p q φ f
    have hmaps : MapsTo (radialDeriv^[m] f) (ball (0 : CS n) (1 / 2))
        (closedBall ((radialDeriv^[m] f) 0) M₀) := fun w hw ↦ by
      rw [iterate_radialDeriv_at_zero f hm, mem_closedBall_zero_iff]
      have hw1 := mem_ball_zero_iff.mp hw
      have hwB : w ∈ unitBall n := mem_unitBall_iff.mpr (hw1.trans (by norm_num))
      have hφw : c₁ * φ r ≤ φ ‖w‖ := (mul_le_mul_of_nonneg_left (nw_anti hφ ⟨le_rfl, zero_lt_one⟩
        ⟨hr0, hr1⟩ hr0) hc₁.le).trans ((hdoub (r := 0) (t := 1 / 2) ⟨le_rfl, zero_lt_one⟩
        ⟨by norm_num, by norm_num⟩).1.trans (nw_anti hφ ⟨norm_nonneg w, hw1.trans (by norm_num)⟩
        ⟨by norm_num, by norm_num⟩ hw1.le))
      exact (hbd f hf w hwB).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC₂.le
        (by positivity) (mul_le_mul hφw (Real.rpow_le_rpow (by norm_num)
          (by nlinarith [norm_nonneg w]) (by positivity)) (by positivity)
          (hφ.nonneg ⟨norm_nonneg w, mem_unitBall_iff.mp hwB⟩))) hN)
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hf.1 m).mono fun _ hw ↦
        mem_unitBall_iff.mpr ((mem_ball_zero_iff.mp hw).trans (by norm_num)))
      hmaps (mem_ball_zero_iff.mpr hr_half)
    rw [iterate_radialDeriv_at_zero f hm, dist_zero_right, dist_zero_right] at hsch
    have hcoef : 2 * C₂ / (c₁ * (3 / 4 : ℝ) ^ ((m : ℝ) + (n : ℝ) / q)) * r / φ r ≤
        C * r / (φ r * (1 - r ^ 2) ^ ((m : ℝ) + (n : ℝ) / q)) := by
      have hle : (1 - r ^ 2) ^ ((m : ℝ) + (n : ℝ) / q) ≤ 1 :=
        Real.rpow_le_one h1r2.le (by nlinarith) (by positivity)
      have hC_ge : 2 * C₂ / (c₁ * (3 / 4 : ℝ) ^ ((m : ℝ) + (n : ℝ) / q)) ≤ C := le_max_right _ _
      rw [div_le_div_iff₀ hφr (mul_pos hφr (Real.rpow_pos_of_pos h1r2 _))]
      calc 2 * C₂ / (c₁ * (3 / 4 : ℝ) ^ ((m : ℝ) + (n : ℝ) / q)) * r *
            (φ r * (1 - r ^ 2) ^ ((m : ℝ) + (n : ℝ) / q))
          ≤ C * r * (φ r * 1) := by gcongr
        _ = C * r * φ r := by ring
    refine hsch.trans (Eq.trans_le ?_ (mul_le_mul_of_nonneg_right hcoef hN)); dsimp [M₀]; ring
  · push Not at hr_half
    exact (hbd f hf z hz).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((by ring : C₂ = (2 * C₂) * (1 / 2)).trans_le (mul_le_mul (le_max_left _ _) hr_half
        (by norm_num) (le_trans (by positivity) (le_max_left _ _)))) (by positivity)) hN)

end PointwiseAndRadialEstimates

/-! ### The Mixed-Norm Holomorphic Space $H(p, q, \phi)$ -/

/-- The mixed-norm holomorphic space $H(p, q, \phi)(\mathbb{B}_n)$ of holomorphic functions on
`unitBall n` satisfying `MemMixedNormSpace n p q φ f`. -/
structure MixedNormSpace (n : ℕ) (p q : ℝ) (φ : ℝ → ℝ) where
  /-- Underlying holomorphic function on `unitBall n`. -/
  toHolomorphic : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin n)) (unitBall n)
  /-- Integrability of the $\phi$-weighted $L^q$-sphere means in $H(p, q, \phi)$. -/
  mem : MemMixedNormSpace n p q φ (HolomorphicFunctionsOn.extend toHolomorphic)

namespace MixedNormSpace

variable {n : ℕ} {p q : ℝ} {φ : ℝ → ℝ}

noncomputable instance instCoeFun :
    CoeFun (MixedNormSpace n p q φ) (fun _ ↦ EuclideanSpace ℂ (Fin n) → ℂ) :=
  ⟨fun f ↦ HolomorphicFunctionsOn.extend f.toHolomorphic⟩

/-- Every element of `MixedNormSpace n p q φ` is holomorphic on `unitBall n`. -/
theorem differentiableOn (f : MixedNormSpace n p q φ) : DifferentiableOn ℂ f (unitBall n) :=
  f.mem.1

/-- Extensionality on `unitBall n` for `MixedNormSpace n p q φ`. -/
@[ext] theorem ext {f g : MixedNormSpace n p q φ} (h : ∀ z ∈ unitBall n, f z = g z) : f = g := by
  have hhol : f.toHolomorphic = g.toHolomorphic := HolomorphicFunctionsOn.ext fun z ↦ by
    simpa [HolomorphicFunctionsOn.extend_apply] using h z.1 z.2
  cases f; cases g; cases hhol; rfl

/-- Construct an element of `MixedNormSpace n p q φ` from a `MemMixedNormSpace` function. -/
noncomputable def of (f : EuclideanSpace ℂ (Fin n) → ℂ) (hf : MemMixedNormSpace n p q φ f) :
    MixedNormSpace n p q φ where
  toHolomorphic := HolomorphicFunctionsOn.of (unitBall n) f hf.1
  mem := memMixedNormSpace_congr (fun _ hz ↦ by
    rw [HolomorphicFunctionsOn.extend_apply_of_mem _ hz, HolomorphicFunctionsOn.of_apply]) hf

/-- Evaluation of `MixedNormSpace.of f hf` at a point `z ∈ unitBall n`. -/
@[simp] theorem of_apply_of_mem (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hf : MemMixedNormSpace n p q φ f) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    of f hf z = f z := by
  rw [of, HolomorphicFunctionsOn.extend_apply_of_mem _ hz, HolomorphicFunctionsOn.of_apply]

noncomputable instance instNorm : Norm (MixedNormSpace n p q φ) :=
  ⟨fun f ↦ mixedNormQuasinorm n p q φ f⟩

/-- Definitional unfolding of the norm / quasi-norm on `MixedNormSpace n p q φ`. -/
theorem norm_def (f : MixedNormSpace n p q φ) : ‖f‖ = mixedNormQuasinorm n p q φ f := rfl

section Algebraic

variable [Fact (0 < p)] [Fact (0 < q)]

noncomputable instance instZero : Zero (MixedNormSpace n p q φ) := ⟨⟨0, memMixedNormSpace_congr
  (fun _ _ ↦ by simp) (memMixedNormSpace_zero n Fact.out Fact.out φ)⟩⟩

noncomputable instance instNeg : Neg (MixedNormSpace n p q φ) := ⟨fun f ↦ ⟨-f.toHolomorphic,
  memMixedNormSpace_congr (fun x _ ↦ (congrFun (HolomorphicFunctionsOn.extend_neg _) x).symm)
    (neg_one_smul ℂ (HolomorphicFunctionsOn.extend f.toHolomorphic) ▸
      memMixedNormSpace_smul (Fact.out : 0 < p) Fact.out (-1 : ℂ) f.mem)⟩⟩

noncomputable instance instSMul : SMul ℂ (MixedNormSpace n p q φ) := ⟨fun c f ↦
  ⟨c • f.toHolomorphic, memMixedNormSpace_congr (fun _ _ ↦ by simp)
    (memMixedNormSpace_smul Fact.out Fact.out c f.mem)⟩⟩

/-- Evaluation at `z` of the zero element of `MixedNormSpace n p q φ`. -/
@[simp] theorem zero_apply (z : EuclideanSpace ℂ (Fin n)) :
    (0 : MixedNormSpace n p q φ) z = 0 := congrFun HolomorphicFunctionsOn.extend_zero z

/-- Evaluation at `z` of `-f` in `MixedNormSpace n p q φ`. -/
@[simp] theorem neg_apply (f : MixedNormSpace n p q φ) (z : EuclideanSpace ℂ (Fin n)) :
    (-f) z = -f z := congrFun (HolomorphicFunctionsOn.extend_neg _) z

/-- Evaluation at `z` of `c • f` in `MixedNormSpace n p q φ`. -/
@[simp] theorem smul_apply (c : ℂ) (f : MixedNormSpace n p q φ) (z : EuclideanSpace ℂ (Fin n)) :
    (c • f) z = c * f z := congrFun (HolomorphicFunctionsOn.extend_smul c _) z

variable [Fact (IsNormalWeight φ)]

noncomputable instance instAdd : Add (MixedNormSpace n p q φ) := ⟨fun f g ↦
  ⟨f.toHolomorphic + g.toHolomorphic, memMixedNormSpace_congr (fun _ _ ↦ by simp)
    (memMixedNormSpace_add Fact.out Fact.out Fact.out f.mem g.mem)⟩⟩

noncomputable instance instSub : Sub (MixedNormSpace n p q φ) := ⟨fun f g ↦
  ⟨f.toHolomorphic - g.toHolomorphic, memMixedNormSpace_congr
    (fun x _ ↦ (congrFun (HolomorphicFunctionsOn.extend_sub _ _) x).symm)
    (sub_eq_add_neg (HolomorphicFunctionsOn.extend f.toHolomorphic)
      (HolomorphicFunctionsOn.extend g.toHolomorphic) ▸ memMixedNormSpace_add Fact.out Fact.out
      Fact.out f.mem (neg_one_smul ℂ (HolomorphicFunctionsOn.extend g.toHolomorphic) ▸
      memMixedNormSpace_smul (Fact.out : 0 < p) Fact.out (-1 : ℂ) g.mem))⟩⟩

/-- Evaluation at `z` of `f + g` in `MixedNormSpace n p q φ`. -/
@[simp] theorem add_apply (f g : MixedNormSpace n p q φ) (z : EuclideanSpace ℂ (Fin n)) :
    (f + g) z = f z + g z := congrFun (HolomorphicFunctionsOn.extend_add _ _) z

/-- Evaluation at `z` of `f - g` in `MixedNormSpace n p q φ`. -/
@[simp] theorem sub_apply (f g : MixedNormSpace n p q φ) (z : EuclideanSpace ℂ (Fin n)) :
    (f - g) z = f z - g z := congrFun (HolomorphicFunctionsOn.extend_sub _ _) z

noncomputable instance instAddCommGroup : AddCommGroup (MixedNormSpace n p q φ) where
  add_assoc _ _ _ := ext fun _ _ ↦ by simp [add_assoc]
  zero_add _ := ext fun _ _ ↦ by simp
  add_zero _ := ext fun _ _ ↦ by simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ ↦ by simp
  add_comm _ _ := ext fun _ _ ↦ by simp [add_comm]
  sub_eq_add_neg _ _ := ext fun _ _ ↦ by simp [sub_eq_add_neg]

noncomputable instance instModule : Module ℂ (MixedNormSpace n p q φ) where
  one_smul _ := ext fun _ _ ↦ by simp
  smul_zero _ := ext fun _ _ ↦ by simp
  mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc]
  smul_add _ _ _ := ext fun _ _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ _ ↦ by simp

/-- Construction of `NormedSpace.Core ℂ (MixedNormSpace n p q φ)` for `1 ≤ p`, `1 ≤ q`. -/
theorem normedSpaceCoreOfNormalWeight [NeZero n] (hp : 1 ≤ p) (hq : 1 ≤ q) :
    NormedSpace.Core ℂ (MixedNormSpace n p q φ) where
  norm_nonneg f := mixedNormQuasinorm_nonneg n p q (nw_nn Fact.out) f
  norm_smul c f := (mixedNormQuasinorm_congr p q φ fun z _ ↦ smul_apply c f z).trans
    (mixedNormQuasinorm_const_smul Fact.out Fact.out (nw_nn Fact.out) c f)
  norm_triangle f g := (mixedNormQuasinorm_congr p q φ (f := ⇑(f + g)) (g := (f : CS n → ℂ) + g)
    fun z _ ↦ add_apply f g z).trans_le (by
      simpa [norm_def, quasinormAddConst_eq_one hp hq] using
        mixedNormQuasinorm_add_le Fact.out Fact.out Fact.out f.mem g.mem)
  norm_eq_zero_iff f := ⟨fun hf0 ↦ by
    obtain ⟨_, _, hpt⟩ := norm_apply_le_of_memMixedNormSpace (n := n)
      (Fact.out : 0 < p) (Fact.out : 0 < q) (Fact.out : IsNormalWeight φ)
    refine ext fun z hz ↦ ?_; have h0 := hpt f f.mem z hz
    rw [norm_def] at hf0; rw [hf0, mul_zero] at h0; rw [zero_apply]; exact norm_le_zero_iff.mp h0,
    by rintro rfl; rw [norm_def, ← mixedNormQuasinorm_zero_fun n (zero_lt_one.trans_le hp)
      (zero_lt_one.trans_le hq) φ]; exact mixedNormQuasinorm_congr p q φ fun z _ ↦ zero_apply z⟩

end Algebraic

noncomputable instance instNormedAddCommGroup [NeZero n] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (IsNormalWeight φ)] : NormedAddCommGroup (MixedNormSpace n p q φ) :=
  let _ : Fact (0 < p) := ⟨zero_lt_one.trans_le Fact.out⟩
  let _ : Fact (0 < q) := ⟨zero_lt_one.trans_le Fact.out⟩
  NormedAddCommGroup.ofCore (normedSpaceCoreOfNormalWeight Fact.out Fact.out)

noncomputable instance instNormedSpace [NeZero n] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (IsNormalWeight φ)] : NormedSpace ℂ (MixedNormSpace n p q φ) :=
  let _ : Fact (0 < p) := ⟨zero_lt_one.trans_le Fact.out⟩
  let _ : Fact (0 < q) := ⟨zero_lt_one.trans_le Fact.out⟩
  NormedSpace.ofCore (normedSpaceCoreOfNormalWeight Fact.out Fact.out)

private lemma tendsto_sphereMean_of_tendstoUniformlyOn {n : ℕ} {q : ℝ} (hq : 0 < q)
    {g : ℕ → CS n → ℂ} {h : CS n → ℂ} (hg : ∀ k, ContinuousOn (g k) (unitBall n))
    (hh : ContinuousOn h (unitBall n)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hunif : TendstoUniformlyOn g h atTop (closedBall (0 : CS n) r)) :
    Tendsto (fun k ↦ sphereMean n q (g k) r) atTop (𝓝 (sphereMean n q h r)) := by
  obtain ⟨Mh, hMh⟩ := (isCompact_closedBall (0 : CS n) r).exists_bound_of_continuousOn
    (hh.mono fun _ hw ↦ mem_ball_cb hr.2 hw)
  have hcb : ∀ ζ : USph n, r • (ζ : CS n) ∈ closedBall (0 : CS n) r :=
    fun ζ ↦ mem_closedBall_zero_iff.mpr (norm_smul_sph ζ hr.1).le
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (Mh + 1) ^ q)
    (Eventually.of_forall fun k ↦ (int_sphere_rpow hq.le (hg k) hr).aestronglyMeasurable)
    ((Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one).mono fun k hk ↦
      Eventually.of_forall fun ζ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le
        have hd := hk _ (hcb ζ); rw [dist_eq_norm, norm_sub_rev] at hd
        exact (norm_le_insert' (g k _) (h _)).trans (by linarith [hMh _ (hcb ζ)]))
    (integrable_const _) (Eventually.of_forall fun ζ ↦
      (hunif.tendsto_at (hcb ζ)).norm.rpow_const (Or.inr hq.le))
  rw [show sphereMean n q h r = _ ^ (1 / q) from sphereMean_def n q h r]; simp_rw [sphereMean_def]
  exact ht.rpow_const (Or.inr (one_div_nonneg.mpr hq.le))

private lemma fatou_mixedNorm {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ : ℝ → ℝ}
    (hφ : IsNormalWeight φ) {g : ℕ → CS n → ℂ} {h : CS n → ℂ}
    (hg : ∀ k, MemMixedNormSpace n p q φ (g k)) (hh : DifferentiableOn ℂ h (unitBall n))
    (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ k, mixedNormPreFunctional n p q φ (g k) ≤ M)
    (hpt : ∀ r ∈ Ioo (0 : ℝ) 1, Tendsto (fun k ↦ sphereMean n q (g k) r) atTop
      (𝓝 (sphereMean n q h r))) :
    MemMixedNormSpace n p q φ h ∧ mixedNormPreFunctional n p q φ h ≤ M := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hle : ∫⁻ r, ENNReal.ofReal (sphereMean n q h r ^ p * (φ r ^ p / (1 - r))) ∂μ ≤
      ENNReal.ofReal M := by
    rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall
      fun r hr ↦ (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hpt r hr).rpow_const (Or.inr hp.le)).mul_const _)).liminf_eq.symm))]
    refine (lintegral_liminf_le' (μ := μ) (u := atTop) (fun k ↦ (aem_int_Ioo hq hφ
      (hg k).1.continuousOn).aemeasurable.ennreal_ofReal)).trans (liminf_le_of_frequently_le'
      (Eventually.of_forall fun k ↦ ?_).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal (hg k).2 (ae_Ioo fun _ hr ↦ preInt_nn hφ _ hr),
      ← mixedNormPreFunctional_def]
    exact ENNReal.ofReal_le_ofReal (hbd k)
  have hnn : 0 ≤ᵐ[μ] fun r ↦ sphereMean n q h r ^ p * (φ r ^ p / (1 - r)) :=
    ae_Ioo fun _ hr ↦ preInt_nn hφ h hr
  have hint : IntegrableOn (fun r ↦ sphereMean n q h r ^ p * (φ r ^ p / (1 - r))) (Ioo 0 1) :=
    ⟨aem_int_Ioo hq hφ hh.continuousOn, by
      rw [hasFiniteIntegral_def]; exact (lintegral_congr_ae (ae_Ioo fun r hr ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (preInt_nn hφ h hr)])).trans_le
        hle |>.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨⟨hh, hint⟩, ?_⟩; rw [mixedNormPreFunctional_def, ← ENNReal.toReal_ofReal hM]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq' (by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)])

private lemma preFun_le_of_qnorm_le {n : ℕ} {p q : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : IsNormalWeight φ) {f : CS n → ℂ} {B : ℝ} (hB : mixedNormQuasinorm n p q φ f ≤ B) :
    mixedNormPreFunctional n p q φ f ≤ B ^ p := by
  have hnn := mixedNormPreFunctional_nonneg n p q (nw_nn hφ) f; rw [mixedNormQuasinorm_def] at hB
  exact (Real.rpow_inv_rpow hnn hp.ne').symm.trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (by simpa [one_div] using hB) hp.le)

noncomputable instance instCompleteSpace [NeZero n] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (IsNormalWeight φ)] : CompleteSpace (MixedNormSpace n p q φ) := by
  let _ : Fact (0 < p) := ⟨zero_lt_one.trans_le Fact.out⟩
  let _ : Fact (0 < q) := ⟨zero_lt_one.trans_le Fact.out⟩
  have hp0 : 0 < p := Fact.out; have hq0 : 0 < q := Fact.out
  have hφ : IsNormalWeight φ := Fact.out
  obtain ⟨C₀, hC₀, hpt⟩ := norm_apply_le_of_memMixedNormSpace (n := n) hp0 hq0 hφ
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_uc : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∀ z ∈ closedBall (0 : CS n) R, ‖u j z - u k z‖ < ε := fun {R} hR0 hR1 ε hε ↦ by
    have h1R2 : 0 < 1 - R ^ 2 := by nlinarith
    let CR := C₀ / (φ R * (1 - R ^ 2) ^ ((n : ℝ) / q))
    have hCR : 0 < CR := by have := hφ.pos ⟨hR0.le, hR1⟩; positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / CR) (div_pos hε hCR)
    refine ⟨N, fun j hj k hk z hz ↦ ?_⟩; have hzB := mem_ball_cb hR1 hz
    rw [← sub_apply (u j) (u k) z]
    exact ((hpt ⇑(u j - u k) (u j - u k).mem z hzB).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC₀.le (mul_pos (hφ.pos ⟨hR0.le, hR1⟩)
        (Real.rpow_pos_of_pos h1R2 _)) (mul_le_mul (nw_anti hφ ⟨norm_nonneg z,
          mem_unitBall_iff.mp hzB⟩ ⟨hR0.le, hR1⟩ (mem_closedBall_zero_iff.mp hz))
          (Real.rpow_le_rpow h1R2.le (by nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])
            (by positivity)) (by positivity) (hφ.nonneg ⟨norm_nonneg z,
              mem_unitBall_iff.mp hzB⟩)))
      (mixedNormQuasinorm_nonneg n p q (nw_nn hφ) _))).trans_lt ((mul_lt_mul_of_pos_left (by
        have hn := hN j hj k hk; rw [dist_eq_norm, norm_def] at hn; exact hn) hCR).trans_eq
        (mul_div_cancel₀ ε hCR.ne'))
  have hpt_c : ∀ z ∈ unitBall n, CauchySeq (fun k ↦ u k z) := fun z hz ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ (hu_uc (by linarith [norm_nonneg z])
      (by linarith [mem_unitBall_iff.mp hz] : (1 + ‖z‖) / 2 < 1) ε hε).imp fun N hN j hj k hk ↦ by
        simpa [dist_eq_norm] using hN j hj k hk z
          (mem_closedBall_zero_iff.mpr (by linarith [mem_unitBall_iff.mp hz]))
  choose f_ball hf_ball using
    fun z (hz : z ∈ unitBall n) ↦ cauchySeq_tendsto_of_complete (hpt_c z hz)
  classical
  let f : CS n → ℂ := fun z ↦ if hz : z ∈ unitBall n then f_ball z hz else 0
  have hunif : ∀ {R : ℝ}, 0 < R → R < 1 →
      TendstoUniformlyOn (fun k ↦ (u k : CS n → ℂ)) f atTop (closedBall (0 : CS n) R) := by
    intro R hR0 hR1; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hu_uc hR0 hR1 (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
    have hten : Tendsto (fun m ↦ u m z) atTop (𝓝 (f z)) := by
      dsimp [f]; rw [dite_eq_left (mem_ball_cb hR1 hz)]; exact hf_ball z _
    have hle := le_of_tendsto ((tendsto_const_nhds.sub hten).norm)
      (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN k hk m hm z hz).le⟩)
    rw [dist_eq_norm, norm_sub_rev]; linarith
  have hf_diff : DifferentiableOn ℂ f (unitBall n) := fun z hz ↦ by
    set R := (1 + ‖z‖) / 2; have hR1 : R < 1 := by dsimp [R]; linarith [mem_unitBall_iff.mp hz]
    exact ((TendstoUniformlyOn.differentiableOn ((hunif (by dsimp [R]; linarith [norm_nonneg z])
      hR1).mono ball_subset_closedBall) (Eventually.of_forall fun k ↦
        (u k).differentiableOn.mono (fun _ hw ↦ mem_unitBall_iff.mpr ((mem_ball_zero_iff.mp
          hw).trans hR1))) isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff]; dsimp [R]
      linarith [mem_unitBall_iff.mp hz]))).differentiableWithinAt
  obtain ⟨M₀, hM₀⟩ := hu.isBounded_range.exists_norm_le; let M := max M₀ 0
  have hf_mem := fatou_mixedNorm hp0 hq0 hφ (fun k ↦ (u k).mem) hf_diff (M ^ p) (by positivity)
    (fun k ↦ preFun_le_of_qnorm_le hp0 hφ ((hM₀ _ (mem_range_self k)).trans (le_max_left _ _)))
    (fun r hr ↦ tendsto_sphereMean_of_tendstoUniformlyOn hq0
      (fun k ↦ (u k).differentiableOn.continuousOn) hf_diff.continuousOn ⟨hr.1.le, hr.2⟩
      (hunif hr.1 hr.2))
  refine ⟨of f hf_mem.1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε); refine ⟨N, fun k hk ↦ ?_⟩
  have hdd := (u k).differentiableOn.sub hf_diff
  have hsub := fatou_mixedNorm hp0 hq0 hφ (fun j ↦ memMixedNormSpace_congr (fun z _ ↦ sub_apply
    (u k) (u (j + N)) z) (u k - u (j + N)).mem) hdd ((ε / 2) ^ p) (by positivity)
    (fun j ↦ preFun_le_of_qnorm_le hp0 hφ (by
      rw [← mixedNormQuasinorm_congr p q φ fun z _ ↦ sub_apply _ _ z, ← norm_def]
      exact (by simpa [dist_eq_norm] using hN k hk (j + N) (Nat.le_add_left N j) :
        ‖u k - u (j + N)‖ < ε / 2).le))
    (fun r hr ↦ (tendsto_sphereMean_of_tendstoUniformlyOn hq0
      (fun j ↦ ((u k).differentiableOn.sub (u j).differentiableOn).continuousOn)
      hdd.continuousOn ⟨hr.1.le, hr.2⟩ (Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦
        (Metric.tendstoUniformlyOn_iff.mp (hunif hr.1 hr.2) δ hδ).mono fun j hj z hz ↦ by
          simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hj z hz)).comp
      (tendsto_add_atTop_nat N))
  rw [dist_eq_norm, norm_def, mixedNormQuasinorm_congr p q φ (f := ⇑(u k - of f hf_mem.1))
    (g := (u k : CS n → ℂ) - f) fun z hz ↦ by
      change (u k - of f hf_mem.1) z = u k z - f z; rw [sub_apply, of_apply_of_mem _ _ hz],
    mixedNormQuasinorm_def]
  exact ((Real.rpow_le_rpow (mixedNormPreFunctional_nonneg n p q (nw_nn hφ) _) hsub.2
    (one_div_nonneg.mpr hp0.le)).trans_eq (by
      rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne'])).trans_lt (half_lt_self hε)

/-- Completeness of `MixedNormSpace n p q φ` whenever `1 ≤ p`, `1 ≤ q`, and `IsNormalWeight φ`. -/
theorem completeSpace_of_le_one [NeZero n] (hp : 1 ≤ p) (hq : 1 ≤ q) (hφ : IsNormalWeight φ) :
    @CompleteSpace (MixedNormSpace n p q φ)
      (@instNormedAddCommGroup n p q φ _ ⟨hp⟩ ⟨hq⟩ ⟨hφ⟩).toUniformSpace :=
  @instCompleteSpace n p q φ _ ⟨hp⟩ ⟨hq⟩ ⟨hφ⟩

end MixedNormSpace

/-! ### Uniform Test Kernel Estimates and Concrete Witness -/

section TestKernelEstimates

private lemma int_one_sub_rpow_Ioc (α : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hα : -1 < α ∨ α ≠ -1 ∧ b < 1) : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α) (Ioc a b) ∧
      ∫ r in Ioc a b, (1 - r) ^ α = ((1 - a) ^ (α + 1) - (1 - b) ^ (α + 1)) / (α + 1) := by
  have h0 : b < 1 → (0 : ℝ) ∉ uIcc (1 - b) (1 - a) := fun hb hm ↦ by
    rw [uIcc_of_le (by linarith)] at hm; linarith [hm.1]
  have hi := hα.elim intervalIntegral.intervalIntegrable_rpow' fun h ↦
    intervalIntegral.intervalIntegrable_rpow (Or.inr (h0 h.2))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (by simpa using (hi.comp_sub_left 1).symm), ?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  simpa using (intervalIntegral.integral_comp_sub_left (· ^ α) 1).trans
    (integral_rpow (hα.elim Or.inl fun h ↦ Or.inr ⟨h.1, h0 h.2⟩))

/-- **Uniform $H(p, q, \phi)$ norm bound for Cauchy--Szegő test kernels**: for $n \ge 1$,
$p, q > 0$, a normal weight $\phi$ with exponents $0 < a < b$, and $\beta > b + n / q$, there
exists $C > 0$ independent of $a_{\mathrm{pt}} \in \mathbb{B}_n$ such that
$F(z) = \frac{(1 - |a_{\mathrm{pt}}|^2)^{\beta - n/q}}{\phi(|a_{\mathrm{pt}}|)}
K_{a_{\mathrm{pt}}, \beta}(z)$ lies in $H(p, q, \phi)$ with $\|F\|_{H(p, q, \phi)} \le C$. -/
theorem memMixedNormSpace_testKernel {n : ℕ} [NeZero n] {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {φ : ℝ → ℝ} (hφ : IsNormalWeight φ) {a b β : ℝ} (ha : 0 < a) (hab : a < b)
    (hant : AntitoneOn (fun r ↦ φ r / (1 - r) ^ a) (Set.Ico 0 1))
    (hmon : MonotoneOn (fun r ↦ φ r / (1 - r) ^ b) (Set.Ico 0 1))
    (hβ : b + (n : ℝ) / q < β) :
    ∃ C > (0 : ℝ), ∀ a_pt ∈ unitBall n,
      let F : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦
        (((1 - ‖a_pt‖ ^ 2) ^ (β - (n : ℝ) / q) / φ ‖a_pt‖ : ℝ) : ℂ) *
          unitBallCauchyKernel a_pt β z
      MemMixedNormSpace n p q φ F ∧ mixedNormQuasinorm n p q φ F ≤ C := by
  let E := β - (n : ℝ) / q; have hE : 0 < E := by dsimp [E]; linarith [ha.trans hab]
  have hc₀ : 0 < q * β - n := by linarith [(div_lt_iff₀ hq).mp (by linarith : (n : ℝ) / q < β)]
  obtain ⟨C_FR, hCFR, hFR⟩ := forelliRudin_sphere_integral_le (n := n) (c := q * β - n) hc₀
  let δ := p * (E - b); have hδ : 0 < δ := mul_pos hp (by dsimp [E]; linarith)
  let C_pre := (C_FR ^ (1 / q) * (2 : ℝ) ^ E) ^ p
  refine ⟨(C_pre * (1 / δ + 1 / (p * a))) ^ (1 / p), by positivity, fun a_pt ha_pt ↦ ?_⟩
  dsimp only; let r₀ := ‖a_pt‖; have hr₀0 : 0 ≤ r₀ := norm_nonneg a_pt
  have hr₀1 : r₀ < 1 := mem_unitBall_iff.mp ha_pt; have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  have h1r₀2 : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hφr₀ : 0 < φ r₀ := hφ.pos ⟨hr₀0, hr₀1⟩; let κ := (1 - r₀ ^ 2) ^ E / φ r₀
  let F : CS n → ℂ := fun z ↦ (κ : ℂ) * unitBallCauchyKernel a_pt β z
  have hF_diff : DifferentiableOn ℂ F (unitBall n) :=
    (differentiableOn_unitBallCauchyKernel ha_pt β).const_smul (κ : ℂ)
  have h_sph : ∀ r ∈ Ioo (0 : ℝ) 1,
      sphereMean n q F r ≤ κ * C_FR ^ (1 / q) * (1 - r * r₀) ^ (-E) := fun r hr ↦ by
    have h1ra : 0 < 1 - r * r₀ := by nlinarith [hr.1, hr.2, hr₀0, hr₀1]
    have hnr : ‖r • a_pt‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le]
      change r * r₀ < 1; nlinarith [hr.1, hr.2, hr₀0, hr₀1]
    have hpow : (1 - ‖r • a_pt‖ ^ 2) ^ (-(q * β - n)) ≤ (1 - r * r₀) ^ (-(q * β - n)) :=
      Real.rpow_le_rpow_of_nonpos h1ra (by
        rw [norm_smul, Real.norm_of_nonneg hr.1.le]; change 1 - r * r₀ ≤ 1 - (r * r₀) ^ 2
        nlinarith [hr.1, hr.2, hr₀0, hr₀1, mul_nonneg hr.1.le hr₀0,
          (mul_le_of_le_one_right hr.1.le hr₀1.le).trans hr.2.le]) (by linarith)
    have hFRr : (∫ ζ : USph n, ‖unitBallCauchyKernel a_pt β (r • (ζ : CS n))‖ ^ q ∂σSph n) ≤
        C_FR * (1 - r * r₀) ^ (-(q * β - n)) := by
      refine (le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ζ ↦ ?_))
        (hFR (mem_unitBall_iff.mpr hnr))).trans (mul_le_mul_of_nonneg_left hpow hCFR.le)
      rw [norm_unitBallCauchyKernel ha_pt (mem_ball_sph ζ ⟨hr.1.le, hr.2⟩) β,
        ← Real.rpow_mul (norm_nonneg _), show (-β) * q = -(n : ℝ) - (q * β - n) by ring]
      congr 2; rw [← Complex.coe_smul, inner_smul_right, ← Complex.coe_smul, inner_smul_left,
        Complex.conj_ofReal]
    rw [show F = fun z ↦ (κ : ℂ) • unitBallCauchyKernel a_pt β z from rfl,
      sphereMean_const_smul n hq, Complex.norm_of_nonneg (by positivity : 0 ≤ κ), mul_assoc,
      sphereMean_def]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      hFRr (one_div_nonneg.mpr hq.le)).trans_eq (by
      rw [Real.mul_rpow hCFR.le (by positivity), ← Real.rpow_mul h1ra.le,
        show (-(q * β - n)) * (1 / q) = -E by dsimp [E]; field_simp [hq.ne']])) (by positivity)
  let f_int : ℝ → ℝ := fun r ↦ sphereMean n q F r ^ p * (φ r ^ p / (1 - r))
  have hm := aem_int_Ioo (p := p) hq hφ hF_diff.continuousOn
  have h_piece : ∀ {s : Set ℝ} {α u v B : ℝ}, s ⊆ Ioo 0 1 → MeasurableSet s →
      (∀ r ∈ s, φ r / (1 - r) ^ α ≤ φ r₀ / (1 - r₀) ^ α) →
      (∀ r ∈ s, (1 - r₀) ^ E * ((1 - r) ^ α / (1 - r₀) ^ α) * (1 - r * r₀) ^ (-E) ≤
        (1 - r₀) ^ u * (1 - r) ^ v) → IntegrableOn (fun r ↦ (1 - r) ^ (p * v - 1)) s →
      (1 - r₀) ^ (p * u) * ∫ r in s, (1 - r) ^ (p * v - 1) ≤ B →
      IntegrableOn f_int s ∧ ∫ r in s, f_int r ≤ C_pre * B := by
    intro s α u v B hs hms hφb huv hI hB; let M := C_pre * (1 - r₀) ^ (p * u)
    have hle : ∀ r ∈ s, f_int r ≤ M * (1 - r) ^ (p * v - 1) := fun r hr ↦ by
      have hr' := hs hr; have h1r := sub_pos.mpr hr'.2; have hφr := hφ.pos ⟨hr'.1.le, hr'.2⟩
      have h2E : (1 - r₀ ^ 2) ^ E ≤ (2 : ℝ) ^ E * (1 - r₀) ^ E :=
        (Real.rpow_le_rpow h1r₀2.le (by nlinarith) hE.le).trans_eq
          (Real.mul_rpow zero_le_two h1r₀.le)
      have hφ_le : φ r / φ r₀ ≤ (1 - r) ^ α / (1 - r₀) ^ α := by
        have hb := hφb r hr
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos h1r α) (Real.rpow_pos_of_pos h1r₀ α)] at hb
        rw [div_le_div_iff₀ hφr₀ (Real.rpow_pos_of_pos h1r₀ α)]; linarith
      have h_lin : sphereMean n q F r * φ r ≤
          C_FR ^ (1 / q) * 2 ^ E * ((1 - r₀) ^ u * (1 - r) ^ v) :=
        calc sphereMean n q F r * φ r
            ≤ κ * C_FR ^ (1 / q) * (1 - r * r₀) ^ (-E) * φ r :=
              mul_le_mul_of_nonneg_right (h_sph r hr') hφr.le
          _ = C_FR ^ (1 / q) * ((1 - r₀ ^ 2) ^ E * (φ r / φ r₀) * (1 - r * r₀) ^ (-E)) := by
              dsimp [κ]; ring
          _ ≤ C_FR ^ (1 / q) * (2 ^ E * ((1 - r₀) ^ E * ((1 - r) ^ α / (1 - r₀) ^ α) *
                (1 - r * r₀) ^ (-E))) :=
              mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right (mul_le_mul h2E hφ_le
                (div_nonneg hφr.le hφr₀.le) (by positivity)) (Real.rpow_nonneg
                (by nlinarith [hr'.1, hr'.2, hr₀0, hr₀1]) _)).trans_eq (by ring))) (by positivity)
          _ ≤ C_FR ^ (1 / q) * 2 ^ E * ((1 - r₀) ^ u * (1 - r) ^ v) := by
              rw [mul_assoc (C_FR ^ (1 / q))]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (huv r hr) (by positivity)) (by positivity)
      refine (le_of_eq_of_le (by dsimp [f_int]; rw [div_eq_mul_inv, ← mul_assoc,
          ← Real.mul_rpow (sphereMean_nonneg _ _ _ _) hφr.le]) (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg (sphereMean_nonneg _ _ _ _) hφr.le) h_lin hp.le)
        (inv_nonneg.mpr h1r.le))).trans_eq ?_
      dsimp [M, C_pre]; rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg h1r₀.le u) (Real.rpow_nonneg h1r.le v),
        ← Real.rpow_mul h1r₀.le, ← Real.rpow_mul h1r.le, mul_assoc ((C_FR ^ (1 / q) * 2 ^ E) ^ p),
        mul_assoc _ ((1 - r) ^ (v * p)), ← Real.rpow_neg_one, ← Real.rpow_add h1r,
        mul_comm u p, mul_comm v p, ← sub_eq_add_neg]; ring
    have hfi : IntegrableOn f_int s := Integrable.mono' (hI.const_mul M) (hm.mono_set hs)
      (ae_restrict_of_forall_mem hms fun r hr ↦ by
        rw [Real.norm_of_nonneg (preInt_nn hφ F (hs hr))]; exact hle r hr)
    refine ⟨hfi, (setIntegral_mono_on hfi (hI.const_mul M) hms hle).trans ?_⟩
    rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hB (by positivity)
  obtain ⟨hI1, hV1⟩ := int_one_sub_rpow_Ioc (-δ - 1) hr₀0 (Or.inr ⟨fun h ↦ by linarith, hr₀1⟩)
  obtain ⟨hI2, hV2⟩ :=
    int_one_sub_rpow_Ioc (p * a - 1) hr₀1.le (Or.inl (by linarith [mul_pos hp ha]))
  have hP1 := h_piece (α := b) (u := E - b) (v := b - E) (B := 1 / δ) (Ioc_subset_Ioo_right hr₀1)
    measurableSet_Ioc (fun r hr ↦ hmon ⟨hr.1.le, hr.2.trans_lt hr₀1⟩ ⟨hr₀0, hr₀1⟩ hr.2)
    (fun r hr ↦ by
      have h1r : 0 < 1 - r := sub_pos.mpr (hr.2.trans_lt hr₀1)
      have hle : (1 - r * r₀) ^ (-E) ≤ (1 - r) ^ (-E) :=
        Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1, hr₀1]) (by linarith)
      calc (1 - r₀) ^ E * ((1 - r) ^ b / (1 - r₀) ^ b) * (1 - r * r₀) ^ (-E)
          ≤ (1 - r₀) ^ E * ((1 - r) ^ b / (1 - r₀) ^ b) * (1 - r) ^ (-E) := by gcongr
        _ = ((1 - r₀) ^ E / (1 - r₀) ^ b) * ((1 - r) ^ b * (1 - r) ^ (-E)) := by ring
        _ = (1 - r₀) ^ (E - b) * (1 - r) ^ (b - E) := by
            rw [← Real.rpow_sub h1r₀ E b, ← Real.rpow_add h1r b (-E), ← sub_eq_add_neg])
    (by simpa only [show p * (b - E) - 1 = -δ - 1 by dsimp [δ]; ring] using hI1)
    (by rw [show p * (E - b) = δ from rfl, show p * (b - E) - 1 = -δ - 1 by dsimp [δ]; ring, hV1,
          sub_zero, Real.one_rpow, show -δ - 1 + 1 = -δ by ring,
          show (1 - (1 - r₀) ^ (-δ)) / (-δ) = ((1 - r₀) ^ (-δ) - 1) / δ by
            field_simp [hδ.ne']; ring,
          mul_div_assoc', mul_sub, mul_one, ← Real.rpow_add h1r₀, add_neg_cancel, Real.rpow_zero]
        exact div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos h1r₀ δ]) hδ.le)
  have hP2 := h_piece (α := a) (u := -a) (v := a) (B := 1 / (p * a)) (Ioo_subset_Ioo_left hr₀0)
    measurableSet_Ioo (fun r hr ↦ hant ⟨hr₀0, hr₀1⟩ ⟨hr₀0.trans hr.1.le, hr.2⟩ hr.1.le)
    (fun r hr ↦ by
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1r₀
        (by nlinarith [hr.2, hr₀0]) (by linarith)) (by positivity)).trans_eq ?_
      rw [Real.rpow_neg h1r₀.le, Real.rpow_neg h1r₀.le, mul_assoc ((1 - r₀) ^ E),
        mul_comm _ ((1 - r₀) ^ E)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos h1r₀ E).ne', one_mul]; ring)
    (hI2.mono_set Ioo_subset_Ioc_self)
    (by rw [setIntegral_congr_set Ioo_ae_eq_Ioc, hV2, sub_self,
          show p * a - 1 + 1 = p * a by ring, Real.zero_rpow (mul_pos hp ha).ne', sub_zero,
          mul_div_assoc', show p * (-a) = -p * a by ring, ← Real.rpow_add h1r₀,
          show -p * a + p * a = 0 by ring, Real.rpow_zero, one_div])
  have hun : Ioc (0 : ℝ) r₀ ∪ Ioo r₀ 1 = Ioo 0 1 := by
    ext r; exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans_lt hr₀1⟩)
      (fun h2 ↦ ⟨hr₀0.trans_lt h2.1, h2.2⟩), fun h ↦ (le_or_gt r r₀).imp (⟨h.1, ·⟩) (⟨·, h.2⟩)⟩
  have hpre : mixedNormPreFunctional n p q φ F ≤ C_pre * (1 / δ + 1 / (p * a)) := by
    rw [mixedNormPreFunctional_def, ← hun, setIntegral_union
      (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_le_of_gt h2.1 h1.2)
      measurableSet_Ioo hP1.1 hP2.1]
    linarith [hP1.2, hP2.2]
  exact ⟨⟨hF_diff, hun ▸ hP1.1.union hP2.1⟩, (mixedNormQuasinorm_def _ _ _ _ _).symm ▸
    Real.rpow_le_rpow (mixedNormPreFunctional_nonneg n p q (nw_nn hφ) F) hpre
      (one_div_nonneg.mpr hp.le)⟩

/-- Concrete non-vacuity witness on $\mathbb{B}_2$: $f_0(z) = 1 + z_0$ lies in
$H(2, 2, r \mapsto (1 - r)^1)$ and satisfies Stević's first-order radial derivative bound. -/
theorem mixedNormSpace_fin2_witness :
    let φ : ℝ → ℝ := fun r ↦ (1 - r) ^ (1 : ℝ)
    let f₀ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 1 + z 0
    MemMixedNormSpace 2 2 2 φ f₀ ∧ ∃ C > (0 : ℝ), ∀ z ∈ unitBall 2, ‖radialDeriv f₀ z‖ ≤
      C * ‖z‖ / (φ ‖z‖ * (1 - ‖z‖ ^ 2) ^ ((1 : ℝ) + (2 : ℝ) / 2)) *
        mixedNormQuasinorm 2 2 2 φ f₀ := by
  let φ : ℝ → ℝ := fun r ↦ (1 - r) ^ (1 : ℝ); let f₀ : CS 2 → ℂ := fun z ↦ 1 + z 0
  have hφ : IsNormalWeight φ := isNormalWeight_one_sub_rpow zero_lt_one
  have hf₀ : DifferentiableOn ℂ f₀ (unitBall 2) := ((differentiable_const (1 : ℂ)).add
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable).differentiableOn
  have hf₀_int : IntegrableOn
      (fun r ↦ sphereMean 2 2 f₀ r ^ (2 : ℝ) * (φ r ^ (2 : ℝ) / (1 - r))) (Ioo 0 1) :=
    Integrable.mono' (integrableOn_const (C := (4 : ℝ)) (hs := measure_Ioo_lt_top.ne))
      (aem_int_Ioo zero_lt_two hφ hf₀.continuousOn) (ae_Ioo fun r hr ↦ by
        have hsp : sphereMean 2 2 f₀ r ^ (2 : ℝ) ≤ 4 := by
          rw [sphereMean_def, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
            one_div_mul_cancel two_ne_zero, Real.rpow_one]
          refine (integral_mono (int_sphere_rpow zero_le_two hf₀.continuousOn ⟨hr.1.le, hr.2⟩)
            (integrable_const (4 : ℝ)) fun ζ ↦ ?_).trans_eq (by simp [Measure.real_def])
          have h2 : ‖(r • (ζ : CS 2)) 0‖ ≤ 1 :=
            (PiLp.norm_apply_le _ 0).trans ((norm_smul_sph ζ hr.1.le).symm ▸ hr.2.le)
          exact (Real.rpow_le_rpow (norm_nonneg _) (show ‖f₀ (r • (ζ : CS 2))‖ ≤ 2 from
            (norm_add_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)) zero_le_two).trans_eq
            (by norm_num)
        rw [Real.norm_of_nonneg (preInt_nn hφ f₀ hr)]
        exact (mul_le_mul hsp (by dsimp [φ]; rw [Real.rpow_one, Real.rpow_two, sq,
          mul_div_cancel_right₀ _ (sub_pos.mpr hr.2).ne']; linarith [hr.1])
          (div_nonneg (Real.rpow_nonneg (nw_nn hφ r hr) 2) (sub_nonneg.mpr hr.2.le))
          zero_le_four).trans_eq (mul_one 4))
  obtain ⟨C, hC, hbd⟩ := norm_iterate_radialDeriv_le_of_memMixedNormSpace (n := 2) (m := 1)
    le_rfl zero_lt_two zero_lt_two hφ
  exact ⟨⟨hf₀, hf₀_int⟩, C, hC, fun z hz ↦ by
    simpa only [Function.iterate_one, Nat.cast_one, Nat.cast_ofNat] using
      hbd f₀ ⟨hf₀, hf₀_int⟩ z hz⟩

end TestKernelEstimates

end Complex
