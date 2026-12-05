module

public import PaperLib.Analysis.UnitBallSpace.Automorphism
public import PaperLib.Analysis.UnitBallSpace.BlochZygmund
public import PaperLib.Analysis.UnitBallSpace.ForelliRudin
public import PaperLib.Analysis.UnitBallSpace.WeightedMeasure

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.RadialUniqueness
import TauCeti.Analysis.Complex.UniformLimit

/-!
# General Function Spaces $F(p, q, s)$ on the Open Unit Ball

Möbius-invariant Green-weighted spaces $F(p, q, s)$ on `Complex.unitBall n`: quasi-Banach and
Banach space structures, pseudo-hyperbolic half-ball estimates, and Zhang's $\alpha$-Bloch
embedding.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Pointwise

namespace Complex

open PaperLib.Complex

private abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev halfBall (n : ℕ) (a : Cn n) : Set (Cn n) :=
  {z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2}

private noncomputable abbrev gfsPhi {n : ℕ} (p q s : ℝ) (f : Cn n → ℂ) (a z : Cn n) : ℝ :=
  ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s

/-! ### Weighted Green-Function Integral and $F(p, q, s)$ Quasi-Norm -/

section GeneralFunctionDefinitions

variable {n : ℕ}

/-- Weighted Green-function integral of $f$ at $a$ against `normalizedBallVolume n`. -/
noncomputable def generalFunctionIntegral (n : ℕ) (p q s : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (a : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∫ z, ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s ∂normalizedBallVolume n

/-- Definitional unfolding of `Complex.generalFunctionIntegral`. -/
theorem generalFunctionIntegral_def (n : ℕ) (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (a : EuclideanSpace ℂ (Fin n)) :
    generalFunctionIntegral n p q s f a = ∫ z, ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q *
      unitBallGreen a z ^ s ∂normalizedBallVolume n := by rw [generalFunctionIntegral]

/-- The $p$-th power pre-functional $\|f(0)\|^p + \sup_{a \in \mathbb{B}_n} I_{p,q,s}(f; a)$. -/
noncomputable def generalFunctionPreFunctional (n : ℕ) (p q s : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  ‖f 0‖ ^ p + sSup ((fun a ↦ generalFunctionIntegral n p q s f a) '' unitBall n)

/-- Definitional unfolding of `Complex.generalFunctionPreFunctional`. -/
theorem generalFunctionPreFunctional_def (n : ℕ) (p q s : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    generalFunctionPreFunctional n p q s f = ‖f 0‖ ^ p +
      sSup ((fun a ↦ generalFunctionIntegral n p q s f a) '' unitBall n) := by
  rw [generalFunctionPreFunctional]

/-- The $F(p, q, s)$ quasi-norm (norm for $p \ge 1$) of $f$ on `unitBall n`. -/
noncomputable def generalFunctionQuasinorm (n : ℕ) (p q s : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  (generalFunctionPreFunctional n p q s f) ^ (1 / p)

/-- Definitional unfolding of `Complex.generalFunctionQuasinorm`. -/
theorem generalFunctionQuasinorm_def (n : ℕ) (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    generalFunctionQuasinorm n p q s f = (generalFunctionPreFunctional n p q s f) ^ (1 / p) := by
  rw [generalFunctionQuasinorm]

/-- Membership predicate for the general function space $F(p, q, s)$ on `unitBall n`. -/
def MemGeneralFunctionSpace (n : ℕ) (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ f (unitBall n) ∧
    (∀ a ∈ unitBall n, Integrable (fun z ↦ ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q *
      unitBallGreen a z ^ s) (normalizedBallVolume n)) ∧
    BddAbove ((fun a ↦ generalFunctionIntegral n p q s f a) '' unitBall n)

/-- Definitional equivalence for `Complex.MemGeneralFunctionSpace`. -/
theorem memGeneralFunctionSpace_iff {n : ℕ} {p q s : ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemGeneralFunctionSpace n p q s f ↔ DifferentiableOn ℂ f (unitBall n) ∧
      (∀ a ∈ unitBall n, Integrable (fun z ↦ ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q *
        unitBallGreen a z ^ s) (normalizedBallVolume n)) ∧
      BddAbove ((fun a ↦ generalFunctionIntegral n p q s f a) '' unitBall n) := Iff.rfl

private lemma ae_mem_unitBall (n : ℕ) : ∀ᵐ z ∂normalizedBallVolume n, z ∈ unitBall n :=
  unitBall_def n ▸ ae_mem_ball_normalizedBallVolume n

private lemma one_sub_norm_sq_pos {z : Cn n} (hz : z ∈ unitBall n) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z, mem_unitBall_iff.mp hz]

private lemma aestronglyMeasurable_unitBall {E : Type*} [NormedAddCommGroup E] {g : Cn n → E}
    (hg : ContinuousOn g (unitBall n)) : AEStronglyMeasurable g (normalizedBallVolume n) :=
  weightedBallMeasure_zero n ▸ aestronglyMeasurable_weightedBallMeasure_of_continuousOn
    (n := n) (s := 0) (unitBall_def n ▸ hg)

private lemma aemeasurable_weight {a : Cn n} (ha : a ∈ unitBall n) (q s : ℝ) :
    AEMeasurable (fun z ↦ (1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s) (normalizedBallVolume n) :=
  ((continuous_const.sub (continuous_norm.pow 2)).aemeasurable.pow_const q).mul
    (((Real.measurable_log.comp_aemeasurable (aestronglyMeasurable_unitBall
      (differentiableOn_unitBallAut ha).continuousOn).norm.aemeasurable).neg.pow_const s).congr
      ((ae_mem_unitBall n).mono fun _ hz ↦ by
        simp only [Function.comp_apply, Pi.neg_apply, unitBallGreen_symm hz ha, unitBallGreen_def]))

private lemma aestronglyMeasurable_integrand {p q s : ℝ} {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) {a : Cn n} (ha : a ∈ unitBall n) :
    AEStronglyMeasurable (gfsPhi p q s f a) (normalizedBallVolume n) :=
  ((((aestronglyMeasurable_unitBall (differentiableOn_radialDeriv
    (isOpen_unitBall n) hf).continuousOn).norm.aemeasurable.pow_const p).mul
    (aemeasurable_weight ha q s)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [gfsPhi]; ring)).aestronglyMeasurable

private lemma weight_nonneg {a z : Cn n} (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) (q s : ℝ) :
    0 ≤ (1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s :=
  mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le q)
    (Real.rpow_nonneg (unitBallGreen_nonneg hz ha) s)

private lemma gfsPhi_nonneg {p q s : ℝ} {f : Cn n → ℂ} {a z : Cn n} (ha : a ∈ unitBall n)
    (hz : z ∈ unitBall n) : 0 ≤ gfsPhi p q s f a z := by
  dsimp only [gfsPhi]; rw [mul_assoc]; exact mul_nonneg (by positivity) (weight_nonneg ha hz q s)

private lemma integrand_nonneg_ae {p q s : ℝ} {f : Cn n → ℂ} {a : Cn n} (ha : a ∈ unitBall n) :
    ∀ᵐ z ∂normalizedBallVolume n, 0 ≤ gfsPhi p q s f a z :=
  (ae_mem_unitBall n).mono fun _ hz ↦ gfsPhi_nonneg ha hz

/-- Nonnegativity of `Complex.generalFunctionIntegral` for `a ∈ unitBall n`. -/
theorem generalFunctionIntegral_nonneg (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ unitBall n) :
    0 ≤ generalFunctionIntegral n p q s f a := integral_nonneg_of_ae (integrand_nonneg_ae ha)

/-- Nonnegativity of `Complex.generalFunctionPreFunctional`. -/
theorem generalFunctionPreFunctional_nonneg (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ generalFunctionPreFunctional n p q s f :=
  add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    (Real.sSup_nonneg fun _ ⟨_, ha, h⟩ ↦ h ▸ generalFunctionIntegral_nonneg p q s f ha)

/-- Nonnegativity of `Complex.generalFunctionQuasinorm`. -/
theorem generalFunctionQuasinorm_nonneg (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ generalFunctionQuasinorm n p q s f :=
  Real.rpow_nonneg (generalFunctionPreFunctional_nonneg p q s f) _

private lemma norm_at_zero_le_generalFunctionQuasinorm {p q s : ℝ} (hp : 0 < p) {f : Cn n → ℂ}
    (hf : MemGeneralFunctionSpace n p q s f) : ‖f 0‖ ≤ generalFunctionQuasinorm n p q s f := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (f 0)) p) (le_add_of_nonneg_right
    (a := ‖f 0‖ ^ p) ((generalFunctionIntegral_nonneg p q s f (zero_mem_unitBall n)).trans
      (le_csSup hf.2.2 ⟨0, zero_mem_unitBall n, rfl⟩))) (one_div_pos.mpr hp).le
  rwa [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp.ne', ← one_div] at h

private lemma generalFunctionIntegral_le_quasinorm_rpow {p q s : ℝ} (hp : 0 < p) {f : Cn n → ℂ}
    (hf : MemGeneralFunctionSpace n p q s f) {a : Cn n} (ha : a ∈ unitBall n) :
    generalFunctionIntegral n p q s f a ≤ generalFunctionQuasinorm n p q s f ^ p := by
  have h := le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg (f 0)) p)
    (le_csSup hf.2.2 ⟨a, ha, rfl⟩)
  rwa [generalFunctionQuasinorm_def, generalFunctionPreFunctional_def, one_div,
    Real.rpow_inv_rpow ((generalFunctionIntegral_nonneg p q s f ha).trans h) hp.ne']

/-- Congruence of `Complex.generalFunctionIntegral` under equality on `unitBall n`. -/
theorem generalFunctionIntegral_congr (p q s : ℝ) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) (a : EuclideanSpace ℂ (Fin n)) :
    generalFunctionIntegral n p q s f a = generalFunctionIntegral n p q s g a :=
  integral_congr_ae <| (ae_mem_unitBall n).mono fun _ hz ↦ by
    dsimp only; rw [radialDeriv_congr (isOpen_unitBall n) hfg hz]

/-- Congruence of `Complex.generalFunctionPreFunctional` under equality on `unitBall n`. -/
theorem generalFunctionPreFunctional_congr (p q s : ℝ) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) :
    generalFunctionPreFunctional n p q s f = generalFunctionPreFunctional n p q s g := by
  simp only [generalFunctionPreFunctional_def, hfg (zero_mem_unitBall n),
    Set.image_congr fun a _ ↦ generalFunctionIntegral_congr p q s hfg a]

/-- Congruence of `Complex.generalFunctionQuasinorm` under equality on `unitBall n`. -/
theorem generalFunctionQuasinorm_congr (p q s : ℝ) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) :
    generalFunctionQuasinorm n p q s f = generalFunctionQuasinorm n p q s g := by
  simp only [generalFunctionQuasinorm_def, generalFunctionPreFunctional_congr p q s hfg]

/-- Congruence of `Complex.MemGeneralFunctionSpace` under equality on `unitBall n`. -/
theorem memGeneralFunctionSpace_congr {p q s : ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) (hf : MemGeneralFunctionSpace n p q s f) :
    MemGeneralFunctionSpace n p q s g :=
  ⟨hf.1.congr hfg.symm, fun a ha ↦ (hf.2.1 a ha).congr ((ae_mem_unitBall n).mono fun _ hz ↦ by
    dsimp only; rw [radialDeriv_congr (isOpen_unitBall n) hfg hz]),
    (Set.image_congr fun a _ ↦ (generalFunctionIntegral_congr p q s hfg a).symm) ▸ hf.2.2⟩

/-- The zero function belongs to `MemGeneralFunctionSpace n p q s` whenever `0 < p`. -/
theorem memGeneralFunctionSpace_zero {p : ℝ} (hp : 0 < p) (q s : ℝ) :
    MemGeneralFunctionSpace n p q s (0 : EuclideanSpace ℂ (Fin n) → ℂ) :=
  ⟨differentiableOn_const 0, fun _ _ ↦ by simp [Real.zero_rpow hp.ne'],
    ⟨0, by rintro _ ⟨a, _, rfl⟩; simp [generalFunctionIntegral_def, Real.zero_rpow hp.ne']⟩⟩

/-- For `0 < p`, `generalFunctionQuasinorm n p q s 0 = 0`. -/
theorem generalFunctionQuasinorm_zero {p : ℝ} (hp : 0 < p) (q s : ℝ) :
    generalFunctionQuasinorm n p q s (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 := by
  have h0 : ∀ a, generalFunctionIntegral n p q s (0 : Cn n → ℂ) a = 0 :=
    fun _ ↦ by simp [generalFunctionIntegral_def, Real.zero_rpow hp.ne']
  simp [generalFunctionQuasinorm_def, generalFunctionPreFunctional_def,
    show (fun a ↦ generalFunctionIntegral n p q s (0 : Cn n → ℂ) a) '' unitBall n = {0} by
      simp_rw [h0]; exact (nonempty_unitBall n).image_const 0,
    Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

private lemma gfsPhi_smul (p q s : ℝ) (c : ℂ) (f : Cn n → ℂ) (a z : Cn n) :
    gfsPhi p q s (c • f) a z = ‖c‖ ^ p * gfsPhi p q s f a z := by
  change ‖radialDeriv (fun x ↦ c • f x) z‖ ^ p * _ * _ = _
  rw [radialDeriv_const_smul, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]; ring

private lemma generalFunctionIntegral_smul (p q s : ℝ) (c : ℂ) (f : Cn n → ℂ) (a : Cn n) :
    generalFunctionIntegral n p q s (c • f) a = ‖c‖ ^ p * generalFunctionIntegral n p q s f a := by
  rw [generalFunctionIntegral_def, generalFunctionIntegral_def, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ gfsPhi_smul p q s c f a z)

/-- Closure of `MemGeneralFunctionSpace n p q s` under complex scalar multiplication (`0 < p`). -/
theorem memGeneralFunctionSpace_smul {p q s : ℝ} (_hp : 0 < p) (c : ℂ)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemGeneralFunctionSpace n p q s f) :
    MemGeneralFunctionSpace n p q s (c • f) := by
  obtain ⟨M, hM⟩ := hf.2.2
  refine ⟨hf.1.const_smul c, fun a ha ↦ ((hf.2.1 a ha).const_mul (‖c‖ ^ p)).congr
    (Filter.Eventually.of_forall fun z ↦ (gfsPhi_smul p q s c f a z).symm),
    ⟨‖c‖ ^ p * max M 0, fun _ ⟨a, ha, h⟩ ↦ h ▸ ?_⟩⟩
  dsimp only; rw [generalFunctionIntegral_smul]
  exact mul_le_mul_of_nonneg_left ((hM ⟨a, ha, rfl⟩).trans (le_max_left M 0)) (by positivity)

/-- Positive homogeneity of `Complex.generalFunctionQuasinorm` for `0 < p`. -/
theorem generalFunctionQuasinorm_smul {p : ℝ} (hp : 0 < p) (q s : ℝ) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    generalFunctionQuasinorm n p q s (c • f) = ‖c‖ * generalFunctionQuasinorm n p q s f := by
  have himg : (fun a ↦ generalFunctionIntegral n p q s (c • f) a) '' unitBall n =
      ‖c‖ ^ p • ((fun a ↦ generalFunctionIntegral n p q s f a) '' unitBall n) := by
    ext x; simp [Set.mem_smul_set, generalFunctionIntegral_smul]
  have hpre : generalFunctionPreFunctional n p q s (c • f) =
      ‖c‖ ^ p * generalFunctionPreFunctional n p q s f := by
    rw [generalFunctionPreFunctional_def, generalFunctionPreFunctional_def, Pi.smul_apply,
      smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), himg,
      Real.sSup_smul_of_nonneg (Real.rpow_nonneg (norm_nonneg c) p), smul_eq_mul, ← mul_add]
  rw [generalFunctionQuasinorm_def, generalFunctionQuasinorm_def, hpre, Real.mul_rpow
    (Real.rpow_nonneg (norm_nonneg c) p) (generalFunctionPreFunctional_nonneg p q s f),
    one_div, Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

private lemma integrand_add_le_two_rpow {p q s : ℝ} (hp : 0 < p) {f g : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    {a z : Cn n} (ha : a ∈ unitBall n) (hz : z ∈ unitBall n) :
    gfsPhi p q s (f + g) a z ≤ (2 : ℝ) ^ p * (gfsPhi p q s f a z + gfsPhi p q s g a z) := by
  have hzn := (isOpen_unitBall n).mem_nhds hz
  have h1 : ‖radialDeriv (f + g) z‖ ≤ 2 * max ‖radialDeriv f z‖ ‖radialDeriv g z‖ := by
    change ‖radialDeriv (fun x ↦ f x + g x) z‖ ≤ _
    rw [radialDeriv_add (hf.differentiableAt hzn) (hg.differentiableAt hzn)]
    linarith [norm_add_le (radialDeriv f z) (radialDeriv g z),
      le_max_left ‖radialDeriv f z‖ ‖radialDeriv g z‖,
      le_max_right ‖radialDeriv f z‖ ‖radialDeriv g z‖]
  have hmax : max ‖radialDeriv f z‖ ‖radialDeriv g z‖ ^ p ≤
      ‖radialDeriv f z‖ ^ p + ‖radialDeriv g z‖ ^ p := by
    rcases le_total ‖radialDeriv f z‖ ‖radialDeriv g z‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (((Real.rpow_le_rpow (norm_nonneg _) h1 hp.le).trans_eq
    (Real.mul_rpow zero_le_two (by positivity))).trans
    (mul_le_mul_of_nonneg_left hmax (by positivity))) (weight_nonneg ha hz q s)]

private lemma integrable_integrand_add {p q s : ℝ} (hp : 0 < p) {f g : Cn n → ℂ}
    (hf : MemGeneralFunctionSpace n p q s f) (hg : MemGeneralFunctionSpace n p q s g)
    {a : Cn n} (ha : a ∈ unitBall n) :
    Integrable (gfsPhi p q s (f + g) a) (normalizedBallVolume n) :=
  ((hf.2.1 a ha).add (hg.2.1 a ha) |>.const_mul ((2 : ℝ) ^ p)).mono'
    (aestronglyMeasurable_integrand (hf.1.add hg.1) ha) ((ae_mem_unitBall n).mono fun _ hz ↦ by
      rw [Real.norm_of_nonneg (gfsPhi_nonneg ha hz)]
      exact integrand_add_le_two_rpow hp hf.1 hg.1 ha hz)

private lemma integral_rpow_add_le_of_one_le {p q s : ℝ} (hp : 1 ≤ p) {f g : Cn n → ℂ}
    (hf : MemGeneralFunctionSpace n p q s f) (hg : MemGeneralFunctionSpace n p q s g)
    {a : Cn n} (ha : a ∈ unitBall n) :
    generalFunctionIntegral n p q s (f + g) a ^ (1 / p) ≤
      generalFunctionIntegral n p q s f a ^ (1 / p) +
        generalFunctionIntegral n p q s g a ^ (1 / p) := by
  have hp0 := zero_lt_one.trans_le hp
  let μa := (normalizedBallVolume n).withDensity
    (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s))
  have hn (h : Cn n → ℂ) (hh : DifferentiableOn ℂ h (unitBall n))
      (hi : Integrable (gfsPhi p q s h a) (normalizedBallVolume n)) :
      (eLpNorm (radialDeriv h) (ENNReal.ofReal p) μa).toReal =
        generalFunctionIntegral n p q s h a ^ (1 / p) ∧
        eLpNorm (radialDeriv h) (ENNReal.ofReal p) μa ≠ ⊤ := by
    have hasm := aestronglyMeasurable_unitBall
      (differentiableOn_radialDeriv (isOpen_unitBall n) hh).continuousOn
    have hlin : ∫⁻ z, ‖radialDeriv h z‖ₑ ^ p ∂μa =
        ENNReal.ofReal (generalFunctionIntegral n p q s h a) := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_weight ha q s).ennreal_ofReal
        (hasm.eNorm.pow_const _), generalFunctionIntegral_def,
        ofReal_integral_eq_lintegral_ofReal hi (integrand_nonneg_ae ha)]
      refine lintegral_congr_ae ((ae_mem_unitBall n).mono fun z _ ↦ ?_)
      simp only [Pi.mul_apply, mul_assoc (‖radialDeriv h z‖ ^ p),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p), mul_comm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (hasm.mono_ac (withDensity_absolutelyContinuous _ _)),
      ENNReal.toReal_ofReal hp0.le, hlin, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (generalFunctionIntegral_nonneg p q s h ha)]
    exact ⟨rfl, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩
  have hnf := hn f hf.1 (hf.2.1 a ha); have hng := hn g hg.1 (hg.2.1 a ha)
  have hnfg := hn (f + g) (hf.1.add hg.1) (integrable_integrand_add hp0 hf hg ha)
  rw [← hnfg.1, ← hnf.1, ← hng.1, ← ENNReal.toReal_add hnf.2 hng.2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnf.2, hng.2⟩)
    ((eLpNorm_congr_ae ((withDensity_absolutelyContinuous _ _) ((ae_mem_unitBall n).mono
      fun z hz ↦ by
        change radialDeriv (fun x ↦ f x + g x) z = radialDeriv f z + radialDeriv g z
        exact radialDeriv_add (hf.1.differentiableAt ((isOpen_unitBall n).mem_nhds hz))
          (hg.1.differentiableAt ((isOpen_unitBall n).mem_nhds hz))))).le.trans
      (eLpNorm_add_le (f := radialDeriv f) (g := radialDeriv g) (p := ENNReal.ofReal p)
        (μ := μa) (by simpa using ENNReal.ofReal_le_ofReal hp)))

/-- Closure of `MemGeneralFunctionSpace n p q s` under addition for `0 < p`. -/
theorem memGeneralFunctionSpace_add {p q s : ℝ} (hp : 0 < p)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemGeneralFunctionSpace n p q s f)
    (hg : MemGeneralFunctionSpace n p q s g) : MemGeneralFunctionSpace n p q s (f + g) := by
  obtain ⟨Mf, hMf⟩ := hf.2.2; obtain ⟨Mg, hMg⟩ := hg.2.2
  refine ⟨hf.1.add hg.1, fun a ha ↦ integrable_integrand_add hp hf hg ha,
    ⟨(2 : ℝ) ^ p * (max Mf 0 + max Mg 0), fun _ ⟨a, ha, h⟩ ↦ h ▸ ?_⟩⟩
  have hi : generalFunctionIntegral n p q s (f + g) a ≤ (2 : ℝ) ^ p *
      (generalFunctionIntegral n p q s f a + generalFunctionIntegral n p q s g a) := by
    rw [generalFunctionIntegral_def, generalFunctionIntegral_def, generalFunctionIntegral_def,
      ← integral_add (hf.2.1 a ha) (hg.2.1 a ha), ← integral_const_mul]
    exact integral_mono_ae (integrable_integrand_add hp hf hg ha)
      (((hf.2.1 a ha).add (hg.2.1 a ha)).const_mul _)
      ((ae_mem_unitBall n).mono fun _ hz ↦ integrand_add_le_two_rpow hp hf.1 hg.1 ha hz)
  exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add ((hMf ⟨a, ha, rfl⟩).trans
    (le_max_left _ 0)) ((hMg ⟨a, ha, rfl⟩).trans (le_max_left _ 0))) (by positivity))

/-- **Quasi-triangle inequality for $F(p, q, s)$**: for `0 < p` and `f, g` in
`MemGeneralFunctionSpace n p q s`,
$\|f + g\|_{F(p,q,s)} \le 2^{\max(1/p - 1, 0)} (\|f\|_{F(p,q,s)} + \|g\|_{F(p,q,s)})$. -/
theorem generalFunctionQuasinorm_add_le {p q s : ℝ} (hp : 0 < p)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemGeneralFunctionSpace n p q s f)
    (hg : MemGeneralFunctionSpace n p q s g) :
    generalFunctionQuasinorm n p q s (f + g) ≤ (2 : ℝ) ^ max (1 / p - 1) 0 *
      (generalFunctionQuasinorm n p q s f + generalFunctionQuasinorm n p q s g) := by
  have h1p : 0 < 1 / p := one_div_pos.mpr hp; have hfg := memGeneralFunctionSpace_add hp hf hg
  by_cases hp1 : 1 ≤ p
  · rw [max_eq_right (sub_nonpos.mpr ((div_le_one hp).mpr hp1)), Real.rpow_zero, one_mul]
    have hsup_le : sSup ((fun a ↦ generalFunctionIntegral n p q s (f + g) a) '' unitBall n) ≤
        (generalFunctionQuasinorm n p q s f + generalFunctionQuasinorm n p q s g) ^ p -
          ‖(f + g) 0‖ ^ p := by
      refine csSup_le ((nonempty_unitBall n).image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ ?_
      have hIf := generalFunctionIntegral_nonneg p q s f ha
      have hIg := generalFunctionIntegral_nonneg p q s g ha
      have hIfg := generalFunctionIntegral_nonneg p q s (f + g) ha
      have hq (h : Cn n → ℂ) (hh : MemGeneralFunctionSpace n p q s h) :
          (‖h 0‖ ^ p + generalFunctionIntegral n p q s h a) ^ (1 / p) ≤
            generalFunctionQuasinorm n p q s h := Real.rpow_le_rpow
        (add_nonneg (by positivity) (generalFunctionIntegral_nonneg p q s h ha))
        (add_le_add_right (le_csSup hh.2.2 ⟨a, ha, rfl⟩) _) h1p.le
      have hmink := Real.Lp_add_le_of_nonneg (Finset.univ : Finset (Fin 2))
        (f := ![‖f 0‖, generalFunctionIntegral n p q s f a ^ (1 / p)])
        (g := ![‖g 0‖, generalFunctionIntegral n p q s g a ^ (1 / p)]) hp1
        (fun i _ ↦ match i with | 0 => norm_nonneg _ | 1 => Real.rpow_nonneg hIf _)
        (fun i _ ↦ match i with | 0 => norm_nonneg _ | 1 => Real.rpow_nonneg hIg _)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_div,
        Real.rpow_inv_rpow hIf hp.ne', Real.rpow_inv_rpow hIg hp.ne'] at hmink
      have hI_p : generalFunctionIntegral n p q s (f + g) a ≤
          (generalFunctionIntegral n p q s f a ^ (1 / p) +
            generalFunctionIntegral n p q s g a ^ (1 / p)) ^ p := by
        have hp0 := Real.rpow_le_rpow (Real.rpow_nonneg hIfg (1 / p))
          (integral_rpow_add_le_of_one_le hp1 hf hg ha) hp.le
        rwa [one_div, Real.rpow_inv_rpow hIfg hp.ne', ← one_div] at hp0
      have hnn : 0 ≤ ‖(f + g) 0‖ ^ p + generalFunctionIntegral n p q s (f + g) a := by positivity
      have hmink' : (‖(f + g) 0‖ ^ p + generalFunctionIntegral n p q s (f + g) a) ^ (1 / p) ≤
          (‖f 0‖ ^ p + generalFunctionIntegral n p q s f a) ^ (1 / p) +
            (‖g 0‖ ^ p + generalFunctionIntegral n p q s g a) ^ (1 / p) := by
        refine (Real.rpow_le_rpow hnn (add_le_add (Real.rpow_le_rpow (norm_nonneg _)
          (norm_add_le _ _) hp.le) hI_p) h1p.le).trans ?_
        simpa only [one_div] using hmink
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / p))
        (hmink'.trans (add_le_add (hq f hf) (hq g hg))) hp.le
      rw [one_div, Real.rpow_inv_rpow hnn hp.ne'] at hpow; linarith
    rw [generalFunctionQuasinorm_def, generalFunctionPreFunctional_def,
      ← Real.rpow_rpow_inv (add_nonneg (generalFunctionQuasinorm_nonneg p q s f)
        (generalFunctionQuasinorm_nonneg p q s g)) hp.ne', ← one_div]
    exact Real.rpow_le_rpow (generalFunctionPreFunctional_nonneg p q s _) (by linarith) h1p.le
  · push Not at hp1; have h1p_ge : 1 ≤ 1 / p := one_le_one_div hp hp1.le
    rw [max_eq_left (sub_nonneg.mpr h1p_ge)]
    have hp_le : ∀ z ∈ unitBall n,
        ‖radialDeriv (f + g) z‖ ^ p ≤ ‖radialDeriv f z‖ ^ p + ‖radialDeriv g z‖ ^ p :=
      fun z hz ↦ by
        change ‖radialDeriv (fun x ↦ f x + g x) z‖ ^ p ≤ _
        rw [radialDeriv_add (hf.1.differentiableAt ((isOpen_unitBall n).mem_nhds hz))
          (hg.1.differentiableAt ((isOpen_unitBall n).mem_nhds hz))]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp.le).trans
          (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp.le hp1.le)
    have hsup_le : sSup ((fun a ↦ generalFunctionIntegral n p q s (f + g) a) '' unitBall n) ≤
        sSup ((fun a ↦ generalFunctionIntegral n p q s f a) '' unitBall n) +
          sSup ((fun a ↦ generalFunctionIntegral n p q s g a) '' unitBall n) :=
      csSup_le ((nonempty_unitBall n).image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ le_trans (by
        simp_rw [generalFunctionIntegral_def]; rw [← integral_add (hf.2.1 a ha) (hg.2.1 a ha)]
        exact integral_mono_ae (hfg.2.1 a ha) ((hf.2.1 a ha).add (hg.2.1 a ha))
          ((ae_mem_unitBall n).mono fun z hz ↦ by
            nlinarith [mul_le_mul_of_nonneg_right (hp_le z hz) (weight_nonneg ha hz q s)]))
        (add_le_add (le_csSup hf.2.2 ⟨a, ha, rfl⟩) (le_csSup hg.2.2 ⟨a, ha, rfl⟩))
    have h0 : ‖(f + g) 0‖ ^ p ≤ ‖f 0‖ ^ p + ‖g 0‖ ^ p :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (f 0) (g 0)) hp.le).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp.le hp1.le)
    have hconst : (generalFunctionPreFunctional n p q s f +
        generalFunctionPreFunctional n p q s g) ^ (1 / p) ≤
        (2 : ℝ) ^ (1 / p - 1) * (generalFunctionQuasinorm n p q s f +
          generalFunctionQuasinorm n p q s g) := by
      simpa only [generalFunctionQuasinorm_def] using show
        (((⟨_, generalFunctionPreFunctional_nonneg p q s f⟩ : ℝ≥0) : ℝ) +
          (⟨_, generalFunctionPreFunctional_nonneg p q s g⟩ : ℝ≥0)) ^ (1 / p) ≤ _ from by
        exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
          ⟨_, generalFunctionPreFunctional_nonneg p q s f⟩
          ⟨_, generalFunctionPreFunctional_nonneg p q s g⟩ h1p_ge
    exact (Real.rpow_le_rpow (generalFunctionPreFunctional_nonneg p q s (f + g)) (by
      rw [generalFunctionPreFunctional_def, generalFunctionPreFunctional_def,
        generalFunctionPreFunctional_def]; linarith) h1p.le).trans hconst

end GeneralFunctionDefinitions

/-! ### Sub-Mean-Value Inequality and Zhang's $\alpha$-Bloch Embedding -/

section SubMeanValueAndEmbedding

private lemma finrank_euclideanComplex (n : ℕ) : Module.finrank ℝ (Cn n) = 2 * n := by
  have h := Module.finrank_mul_finrank ℝ ℂ (Cn n)
  rwa [Complex.finrank_real_complex, finrank_euclideanSpace_fin, eq_comm] at h

private lemma volume_real_ball_one_pos (n : ℕ) : 0 < volume.real (Metric.ball (0 : Cn n) 1) := by
  rw [Measure.real, volume_euclideanComplex_ball_eq, ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma setIntegral_normalizedBallVolume {n : ℕ} {S : Set (Cn n)} (hSm : MeasurableSet S)
    (hSs : S ⊆ Metric.ball 0 1) (g : Cn n → ℝ) :
    ∫ z in S, g z ∂normalizedBallVolume n =
      (volume.real (Metric.ball (0 : Cn n) 1))⁻¹ * ∫ z in S, g z ∂volume := by
  rw [normalizedBallVolume_def, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict hSm, Set.inter_eq_left.mpr hSs, ENNReal.toReal_inv, ← Measure.real,
    smul_eq_mul]

private lemma integrableOn_normalized_of_volume {n : ℕ} {S : Set (Cn n)} (hSm : MeasurableSet S)
    (hSs : S ⊆ Metric.ball 0 1) {g : Cn n → ℝ} (hg : IntegrableOn g S volume) :
    IntegrableOn g S (normalizedBallVolume n) := by
  rw [IntegrableOn, normalizedBallVolume_def, Measure.restrict_smul,
    Measure.restrict_restrict hSm, Set.inter_eq_left.mpr hSs]
  exact hg.smul_measure (ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ zero_lt_one).ne')

private noncomputable def circleRotLIE {n : ℕ} (θ : ℝ) : Cn n ≃ₗᵢ[ℝ] Cn n where
  toFun y := circleMap 0 1 θ • y
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := by simp only [RingHom.id_apply]; rw [smul_comm]
  invFun y := (circleMap 0 1 θ)⁻¹ • y
  left_inv y := by simp [circleMap_ne_center one_ne_zero]
  right_inv y := by simp [circleMap_ne_center one_ne_zero]
  norm_map' y := by
    change ‖circleMap 0 1 θ • y‖ = ‖y‖; rw [norm_smul, norm_circleMap_zero, abs_one, one_mul]

private lemma circleAverage_rpow_norm_ge {p R : ℝ} (hp : 0 < p) (hR : 1 < R) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R)) (hφ0 : φ 0 ≠ 0) :
    ‖φ 0‖ ^ p ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖φ (circleMap 0 1 θ)‖ ^ p := by
  have hj := (hφ.mono (closedBall_subset_ball (by simpa using hR))).le_circleAverage_log_norm
    (r := 1) one_ne_zero
  rw [Real.log_one, mul_zero, zero_add, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero
    (hφ 0 (mem_ball_self (zero_lt_one.trans hR))) hφ0, Real.circleAverage_def, smul_eq_mul] at hj
  let μθ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hinv_nt : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have : IsProbabilityMeasure μθ := ⟨by
    simp only [μθ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top⟩
  have heq : (fun θ ↦ Real.exp (p * Real.log ‖φ (circleMap 0 1 θ)‖)) =ᵐ[μθ]
      fun θ ↦ ‖φ (circleMap 0 1 θ)‖ ^ p :=
    (show ∀ᵐ θ ∂μθ, φ (circleMap 0 1 θ) ≠ 0 by
      simp only [ae_iff, μθ, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
        ENNReal.ofReal_ne_top, false_or, ne_eq, not_not]
      exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq
        (hφ.volume_setOf_circleMap_eq_zero (mem_ball_self (zero_lt_one.trans hR)) hφ0
          zero_lt_one hR))).mono fun θ hθ ↦ by
      dsimp only; rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hθ), mul_comm]
  have hjen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
    ((((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((hφ.mono (sphere_subset_ball (by simpa using hR))).meromorphicOn
        ).circleIntegrable_log_norm).const_mul p).smul_measure hinv_nt)
    (((((continuous_norm.comp_continuousOn ((hφ.mono (sphere_subset_ball
      (by simpa using hR))).continuousOn.comp (continuous_circleMap 0 1).continuousOn
      fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ)).rpow_const
      fun _ _ ↦ Or.inr hp.le).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure
      hinv_nt).congr heq.symm)
  rw [integral_congr_ae heq] at hjen
  simp only [μθ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    Real.two_pi_pos.le, smul_eq_mul, integral_const_mul,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hjen
  exact ((by rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hφ0) p, mul_comm] :
      ‖φ 0‖ ^ p = Real.exp (p * Real.log ‖φ 0‖)).le.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hp.le))).trans hjen

private lemma sub_mean_value_rpow_ball {n : ℕ} [NeZero n] {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {g : Cn n → ℂ} (hg : DifferentiableOn ℂ g (unitBall n)) {a : Cn n}
    (hball_sub : closedBall a r ⊆ unitBall n) :
    r ^ (2 * n) * ‖g a‖ ^ p ≤ ∫ z in Metric.ball a r, ‖g z‖ ^ p ∂normalizedBallVolume n := by
  by_cases hga : g a = 0
  · simp only [hga, norm_zero, Real.zero_rpow hp.ne', mul_zero]
    exact setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hpt : ∀ y ∈ Metric.ball (0 : Cn n) r, ‖g a‖ ^ p ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (a + circleMap 0 1 θ • y)‖ ^ p := fun y hy ↦ by
    by_cases hy0 : y = 0
    · subst hy0; simp only [smul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, le_refl]
    · have hy_pos := norm_pos_iff.mpr hy0
      have h1_lt : 1 < (1 + r / ‖y‖) / 2 := by
        have := (one_lt_div hy_pos).mpr (mem_ball_zero_iff.mp hy); linarith
      have hdiff : DifferentiableOn ℂ (fun w ↦ g (a + w • y))
          (Metric.ball (0 : ℂ) ((1 + r / ‖y‖) / 2)) :=
        hg.comp ((differentiable_const a).add (differentiable_id.smul_const y)).differentiableOn
          fun w hw ↦ hball_sub (by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
            have h1 := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le hy_pos.le
            have h2 : (1 + r / ‖y‖) / 2 * ‖y‖ < r := (lt_div_iff₀ hy_pos).mp (by linarith)
            linarith)
      simpa using circleAverage_rpow_norm_ge hp h1_lt (hdiff.analyticOnNhd isOpen_ball) (by simpa)
  let μB := volume.restrict (Metric.ball (0 : Cn n) r)
  let μI := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable (fun pair : Cn n × ℝ ↦
      ‖g (a + circleMap 0 1 pair.2 • pair.1)‖ ^ p) (μB.prod μI) := by
    have hcont : ContinuousOn (fun pair : Cn n × ℝ ↦ ‖g (a + circleMap 0 1 pair.2 • pair.1)‖ ^ p)
        (closedBall (0 : Cn n) r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (continuous_norm.comp_continuousOn (hg.continuousOn.comp ((continuous_const.add
        ((continuous_circleMap 0 1).comp continuous_snd |>.smul continuous_fst)).continuousOn)
        fun pair hpr ↦ hball_sub (by
          rw [mem_closedBall, dist_eq_norm]; change ‖a + circleMap 0 1 pair.2 • pair.1 - a‖ ≤ r
          rw [add_sub_cancel_left, norm_smul, norm_circleMap_zero, abs_one, one_mul]
          exact mem_closedBall_zero_iff.mp hpr.1))).rpow_const fun _ _ ↦ Or.inr hp.le
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact ((isCompact_closedBall 0 r).prod isCompact_Icc)).mono_set
      (Set.prod_mono ball_subset_closedBall Set.Ioc_subset_Icc_self)
  have hmono_y := integral_mono_ae (integrable_const (‖g a‖ ^ p))
    (by simpa only [μI, intervalIntegral.integral_of_le Real.two_pi_pos.le] using
      hint_prod.integral_prod_left.const_mul (2 * Real.pi)⁻¹)
    (ae_restrict_of_forall_mem measurableSet_ball hpt)
  have hrot_eq : ∀ θ : ℝ, ∫ y, ‖g (a + circleMap 0 1 θ • y)‖ ^ p ∂μB =
      ∫ z in Metric.ball a r, ‖g z‖ ^ p ∂volume := fun θ ↦ by
    have hpre : Metric.ball (0 : Cn n) r =
        (fun y ↦ a + circleRotLIE (n := n) θ y) ⁻¹' Metric.ball a r := by
      ext y; simp [circleRotLIE, mem_ball, dist_eq_norm, norm_smul, norm_circleMap_zero]
    dsimp only [μB]; rw [hpre]
    have hmp : MeasurePreserving (fun y : Cn n ↦ a + circleRotLIE (n := n) θ y) volume volume :=
      (measurePreserving_add_left volume a).comp (circleRotLIE (n := n) θ).measurePreserving
    exact hmp.setIntegral_preimage_emb
      ((circleRotLIE (n := n) θ).toHomeomorph.trans (Homeomorph.addLeft a)).measurableEmbedding
      (fun z ↦ ‖g z‖ ^ p) (Metric.ball a r)
  have hswap_rw : ∫ y, (∫ θ, ‖g (a + circleMap 0 1 θ • y)‖ ^ p ∂μI) ∂μB =
      (2 * Real.pi) * ∫ z in Metric.ball a r, ‖g z‖ ^ p ∂volume := by
    rw [integral_integral_swap hint_prod]; simp_rw [hrot_eq]
    simp only [μI, integral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      Measure.real, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
  rw [integral_const, smul_eq_mul, integral_const_mul] at hmono_y
  simp only [μB, μI, intervalIntegral.integral_of_le Real.two_pi_pos.le, Measure.real,
    Measure.restrict_apply_univ] at hmono_y hswap_rw
  rw [hswap_rw, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul,
    show (volume (Metric.ball (0 : Cn n) r)).toReal =
        r ^ (2 * n) * volume.real (Metric.ball (0 : Cn n) 1) by
      rw [Measure.real, Measure.addHaar_ball volume (0 : Cn n) hr.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanComplex n]] at hmono_y
  rw [setIntegral_normalizedBallVolume measurableSet_ball
    (by rw [← unitBall_def]; exact ball_subset_closedBall.trans hball_sub),
    le_inv_mul_iff₀ (volume_real_ball_one_pos n)]; linarith

private lemma unitBallAut_eq_unitBallMobius {n : ℕ} (a z : Cn n) :
    unitBallAut a z = unitBallMobius a z := by
  rw [unitBallAut_def, unitBallMobius_def]; split_ifs <;> simp

private lemma mobius_image_closedBall_half {n : ℕ} {a : Cn n} (ha : a ∈ unitBall n) :
    halfBall n a = unitBallMobius a '' closedBall (0 : Cn n) (1 / 2) := by
  have ha_b : a ∈ Metric.ball (0 : Cn n) 1 := unitBall_def n ▸ ha
  ext z; simp only [halfBall, Set.mem_ofPred_eq, mem_image, mem_closedBall_zero_iff]
  refine ⟨fun ⟨hz, hle⟩ ↦ ⟨unitBallAut a z, hle, by
    rw [← unitBallAut_eq_unitBallMobius, unitBallAut_involutive ha hz]⟩, fun ⟨w, hw, h⟩ ↦ ?_⟩
  subst h; have hw1 : w ∈ Metric.ball (0 : Cn n) 1 := mem_ball_zero_iff.mpr (by linarith)
  exact ⟨unitBall_def n ▸ mapsTo_unitBallMobius ha_b hw1,
    by rw [unitBallAut_eq_unitBallMobius, unitBallMobius_unitBallMobius ha_b hw1]; exact hw⟩

/-- Compactness of the closed pseudo-hyperbolic half-ball
$\{z \in \mathbb{B}_n : \|\varphi_a(z)\| \le 1/2\}$. -/
theorem isCompact_pseudoHyperbolic_half_ball {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) : IsCompact {z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2} := by
  change IsCompact (halfBall n a); rw [mobius_image_closedBall_half ha]
  exact (isCompact_closedBall 0 (1 / 2)).image_of_continuousOn
    ((continuousOn_unitBallMobius_closedBall (unitBall_def n ▸ ha)).mono
      (closedBall_subset_closedBall (by norm_num)))

/-- Comparability of $(1 - \|z\|^2)^q$ with $(1 - \|a\|^2)^q$ on the pseudo-hyperbolic
half-ball $\|\varphi_a(z)\| \le 1/2$. -/
theorem one_sub_norm_sq_rpow_bounds_of_pseudoHyperbolic_half {n : ℕ}
    {a z : EuclideanSpace ℂ (Fin n)} (ha : a ∈ unitBall n) (hz : z ∈ unitBall n)
    (hz_le : ‖unitBallAut a z‖ ≤ 1 / 2) (q : ℝ) :
    min ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (1 - ‖a‖ ^ 2) ^ q ≤ (1 - ‖z‖ ^ 2) ^ q ∧
    (1 - ‖z‖ ^ 2) ^ q ≤ max ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q) * (1 - ‖a‖ ^ 2) ^ q := by
  have ha1 := one_sub_norm_sq_pos ha; have hz1 := one_sub_norm_sq_pos hz
  have h1 : (1 / 3 : ℝ) * (1 - ‖a‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
    have := one_sub_norm_sq_ge_of_norm_unitBallAut_le ha hz (by norm_num) hz_le
    norm_num at this; linarith
  have h2 : 1 - ‖z‖ ^ 2 ≤ 3 * (1 - ‖a‖ ^ 2) := by
    have := one_sub_norm_sq_le_of_norm_unitBallAut_le ha hz (by norm_num) hz_le
    norm_num at this; linarith
  rcases le_total 0 q with hq0 | hq0
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ha1.le q)).trans
        ((Real.mul_rpow (by norm_num) ha1.le).symm.le.trans (Real.rpow_le_rpow (by positivity)
          h1 hq0)), ((Real.rpow_le_rpow hz1.le h2 hq0).trans_eq (Real.mul_rpow (by norm_num)
          ha1.le)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg ha1.le q))⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ha1.le q)).trans
        ((Real.mul_rpow (by norm_num) ha1.le).symm.le.trans (Real.rpow_le_rpow_of_nonpos hz1
          h2 hq0)), ((Real.rpow_le_rpow_of_nonpos (by positivity) h1 hq0).trans_eq
          (Real.mul_rpow (by norm_num) ha1.le)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg ha1.le q))⟩

/-- Two-sided Möbius change-of-variables integral estimate over the pseudo-hyperbolic half-ball
$\{z \in \mathbb{B}_n : \|\varphi_a(z)\| \le 1/2\}$. -/
theorem integral_pseudoHyperbolic_half_ball_bounds {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ unitBall n) {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (hH_int_cb : IntegrableOn (fun w ↦ H (unitBallMobius a w))
      (closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)) (normalizedBallVolume n))
    (hH_nn : ∀ z ∈ unitBall n, 0 ≤ H z) :
    IntegrableOn H {z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2} (normalizedBallVolume n) ∧
    ((1 - ‖a‖ ^ 2) / 4) ^ (n + 1) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 2),
          H (unitBallMobius a w) ∂normalizedBallVolume n ≤
      ∫ z in {z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2}, H z ∂normalizedBallVolume n ∧
    ∫ z in {z ∈ unitBall n | ‖unitBallAut a z‖ ≤ 1 / 2}, H z ∂normalizedBallVolume n ≤
      (4 * (1 - ‖a‖ ^ 2)) ^ (n + 1) *
        ∫ w in closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2),
          H (unitBallMobius a w) ∂normalizedBallVolume n := by
  have ha_b : a ∈ Metric.ball (0 : Cn n) 1 := unitBall_def n ▸ ha
  have ha1 := one_sub_norm_sq_pos ha
  have hcb : ∀ w ∈ closedBall (0 : Cn n) (1 / 2), w ∈ Metric.ball (0 : Cn n) 1 := fun _ hw ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num))
  have hmaps : ∀ w ∈ closedBall (0 : Cn n) (1 / 2), unitBallMobius a w ∈ unitBall n := fun w hw ↦
    unitBall_def n ▸ mapsTo_unitBallMobius ha_b (hcb w hw)
  have hderiv : ∀ w ∈ closedBall (0 : Cn n) (1 / 2), HasFDerivWithinAt (unitBallMobius a)
      (fderiv ℝ (unitBallMobius a) w) (closedBall (0 : Cn n) (1 / 2)) w := fun w hw ↦
    (((contDiffAt_unitBallMobius ha_b (hcb w hw) (n := 1)).differentiableAt
      one_ne_zero).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (unitBallMobius a) (closedBall (0 : Cn n) (1 / 2)) :=
    fun w₁ hw₁ w₂ hw₂ h ↦ by
      have := congrArg (unitBallMobius a) h
      rwa [unitBallMobius_unitBallMobius ha_b (hcb w₁ hw₁),
        unitBallMobius_unitBallMobius ha_b (hcb w₂ hw₂)] at this
  have himg_eq : ∫ z in halfBall n a, H z ∂volume = ∫ w in closedBall (0 : Cn n) (1 / 2),
      |(fderiv ℝ (unitBallMobius a) w).det| • H (unitBallMobius a w) ∂volume := by
    rw [mobius_image_closedBall_half ha]
    exact integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_closedBall hderiv hinj H
  have hint_cb : IntegrableOn (fun w ↦ H (unitBallMobius a w))
      (closedBall (0 : Cn n) (1 / 2)) volume := by
    have h0 := hH_int_cb
    rw [IntegrableOn, normalizedBallVolume_def, Measure.restrict_smul, Measure.restrict_restrict
      measurableSet_closedBall, Set.inter_eq_left.mpr (closedBall_subset_ball (by norm_num))] at h0
    have h1 := h0.smul_measure (ENNReal.ofReal_ne_top (r := volume.real (Metric.ball (0 : Cn n) 1)))
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne,
      smul_smul, ENNReal.mul_inv_cancel (measure_ball_pos volume _ zero_lt_one).ne'
        (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne, one_smul] at h1
  have hjac : ∀ w ∈ closedBall (0 : Cn n) (1 / 2),
      ((1 - ‖a‖ ^ 2) / 4) ^ (n + 1) ≤ |(fderiv ℝ (unitBallMobius a) w).det| ∧
        |(fderiv ℝ (unitBallMobius a) w).det| ≤ (4 * (1 - ‖a‖ ^ 2)) ^ (n + 1) := fun w hw ↦ by
    rw [abs_det_fderiv_real_unitBallMobius ha_b (ball_subset_closedBall (hcb w hw))]
    have hin : ‖inner ℂ a w‖ ≤ 1 / 2 := (norm_inner_le_norm (𝕜 := ℂ) a w).trans (by
      nlinarith [norm_nonneg a, norm_nonneg w, mem_unitBall_iff.mp ha,
        mem_closedBall_zero_iff.mp hw])
    have h1 : 1 / 2 ≤ ‖1 - inner ℂ a w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (inner ℂ a w); rw [norm_one] at this; linarith
    have h2 : ‖1 - inner ℂ a w‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have hsq1 : 1 / 4 ≤ ‖1 - inner ℂ a w‖ ^ 2 := by nlinarith
    have hsq2 : ‖1 - inner ℂ a w‖ ^ 2 ≤ 4 := by nlinarith
    exact ⟨pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left ha1.le (by positivity) hsq2) _,
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) _⟩
  have hint_jac : IntegrableOn (fun w ↦ |(fderiv ℝ (unitBallMobius a) w).det| •
      H (unitBallMobius a w)) (closedBall (0 : Cn n) (1 / 2)) volume :=
    (hint_cb.const_mul ((4 * (1 - ‖a‖ ^ 2)) ^ (n + 1))).mono'
      ((((measurable_const (a := 1 - ‖a‖ ^ 2)).div (((continuous_const (y := (1 : ℂ))).sub
        (innerSL ℂ a).continuous).norm.measurable.pow_const 2)).pow_const
          (n + 1)).aestronglyMeasurable.mul hint_cb.aestronglyMeasurable |>.congr
        (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
            simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, smul_eq_mul,
              abs_det_fderiv_real_unitBallMobius ha_b (ball_subset_closedBall (hcb w hw))]; rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
          rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hH_nn _ (hmaps w hw)))]
          exact mul_le_mul_of_nonneg_right (hjac w hw).2 (hH_nn _ (hmaps w hw)))
  have hE_sub : halfBall n a ⊆ Metric.ball (0 : Cn n) 1 := fun _ hz ↦ unitBall_def n ▸ hz.1
  have hE_m : MeasurableSet (halfBall n a) :=
    (isCompact_pseudoHyperbolic_half_ball ha).measurableSet
  have hinv_pos : 0 ≤ (volume.real (Metric.ball (0 : Cn n) 1))⁻¹ :=
    (inv_pos.mpr (volume_real_ball_one_pos n)).le
  refine ⟨integrableOn_normalized_of_volume hE_m hE_sub (by
      rw [mobius_image_closedBall_half ha]
      exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        measurableSet_closedBall hderiv hinj H).mpr hint_jac), ?_, ?_⟩
  · rw [setIntegral_normalizedBallVolume measurableSet_ball (ball_subset_ball (by norm_num)),
      setIntegral_normalizedBallVolume hE_m hE_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_cb
      (ae_restrict_of_forall_mem measurableSet_closedBall fun w hw ↦ hH_nn _ (hmaps w hw))
      ball_subset_closedBall.eventuallySubset) (by positivity)).trans ?_) hinv_pos
    rw [← integral_const_mul, himg_eq]
    exact setIntegral_mono_on (hint_cb.const_mul _) hint_jac measurableSet_closedBall
      fun w hw ↦ by simpa [smul_eq_mul] using
        mul_le_mul_of_nonneg_right (hjac w hw).1 (hH_nn _ (hmaps w hw))
  · rw [setIntegral_normalizedBallVolume hE_m hE_sub, setIntegral_normalizedBallVolume
      measurableSet_closedBall (closedBall_subset_ball (by norm_num)),
      mul_left_comm ((4 * (1 - ‖a‖ ^ 2)) ^ (n + 1))]
    refine mul_le_mul_of_nonneg_left ?_ hinv_pos; rw [himg_eq, ← integral_const_mul]
    exact setIntegral_mono_on hint_jac (hint_cb.const_mul _) measurableSet_closedBall
      fun w hw ↦ by simpa [smul_eq_mul] using
        mul_le_mul_of_nonneg_right (hjac w hw).2 (hH_nn _ (hmaps w hw))

/-- **Zhang's Continuous Embedding into $\alpha$-Bloch Space**: for $n \ge 1$, $p > 0$, $s > 0$,
and $q > \max(-n - 1, -s - 1)$, $F(p, q, s)$ embeds continuously into
$\mathcal{B}^{(n + 1 + q) / p}(\mathbb{B}_n)$. -/
theorem norm_blochType_le_of_memGeneralFunctionSpace {n : ℕ} [NeZero n] {p q s : ℝ}
    (hp : 0 < p) (hs : 0 < s) (_hq : max (-(n : ℝ) - 1) (-s - 1) < q) :
    ∃ C > (0 : ℝ), ∀ (f : EuclideanSpace ℂ (Fin n) → ℂ),
      MemGeneralFunctionSpace n p q s f →
        MemBlochType (alphaBlochWeight (((n : ℝ) + 1 + q) / p)) f ∧
          blochTypeSeminorm (alphaBlochWeight (((n : ℝ) + 1 + q) / p)) f ≤
            C * generalFunctionQuasinorm n p q s f := by
  have h1p : 0 < 1 / p := one_div_pos.mpr hp; set α := ((n : ℝ) + 1 + q) / p
  set cq := min ((1 / 3 : ℝ) ^ q) ((3 : ℝ) ^ q)
  have hcq : 0 < cq := lt_min (Real.rpow_pos_of_pos (by norm_num) q)
    (Real.rpow_pos_of_pos (by norm_num) q)
  have hlog2 : 0 < (Real.log 2) ^ s := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) s
  set K0 := ((2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n + 1) / (cq * (Real.log 2) ^ s)) ^ (1 / p)
  have hK0 : 0 < K0 := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨1 + K0, by positivity, fun f hf ↦ ?_⟩
  have hpt : ∀ a ∈ unitBall n, alphaBlochWeight α ‖a‖ * ‖radialDeriv f a‖ ≤
      K0 * generalFunctionQuasinorm n p q s f := fun a ha ↦ by
    have ha_b : a ∈ Metric.ball (0 : Cn n) 1 := unitBall_def n ▸ ha
    have ha1 := one_sub_norm_sq_pos ha
    have hcomp : DifferentiableOn ℂ (fun w ↦ radialDeriv f (unitBallMobius a w)) (unitBall n) :=
      (differentiableOn_radialDeriv (isOpen_unitBall n) hf.1).comp
        ((differentiableOn_unitBallMobius ha_b).mono (by rw [unitBall_def]))
        fun w hw ↦ unitBall_def n ▸ mapsTo_unitBallMobius ha_b (unitBall_def n ▸ hw)
    have hsmv := sub_mean_value_rpow_ball hp (by norm_num : (0 : ℝ) < 1 / 2) hcomp
      fun w hw ↦ mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num))
    rw [unitBallMobius_zero_right] at hsmv
    obtain ⟨hint_E, hmob, _⟩ := integral_pseudoHyperbolic_half_ball_bounds ha
      (((hcomp.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mono fun w hw ↦
        mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num))
        ).integrableOn_compact (isCompact_closedBall 0 (1 / 2)))
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hint_ball : (cq * (Real.log 2) ^ s * (1 - ‖a‖ ^ 2) ^ q) *
          ∫ z in halfBall n a, ‖radialDeriv f z‖ ^ p ∂normalizedBallVolume n ≤
        generalFunctionIntegral n p q s f a := by
      rw [← integral_const_mul, generalFunctionIntegral_def]
      refine (integral_mono_ae (hint_E.const_mul _) (hf.2.1 a ha).integrableOn ?_).trans
        (setIntegral_le_integral (hf.2.1 a ha) (integrand_nonneg_ae ha))
      have hae_ne : ∀ᵐ z ∂(normalizedBallVolume n).restrict (halfBall n a), z ≠ a := by
        rw [ae_iff, Measure.restrict_apply' (isCompact_pseudoHyperbolic_half_ball ha).measurableSet]
        simp only [ne_eq, not_not, normalizedBallVolume_def, smul_apply, smul_eq_mul, mul_eq_zero,
          ENNReal.inv_eq_zero]
        exact Or.inr (measure_mono_null Set.inter_subset_left (measure_singleton a))
      filter_upwards [ae_restrict_mem (isCompact_pseudoHyperbolic_half_ball ha).measurableSet,
        hae_ne] with z hz hza
      have hw_pos : 0 < ‖unitBallAut a z‖ := norm_pos_iff.mpr fun h0 ↦
        hza (by simpa [h0, unitBallAut_zero_right] using (unitBallAut_involutive ha hz.1).symm)
      have hgreen : (Real.log 2) ^ s ≤ unitBallGreen a z ^ s := Real.rpow_le_rpow
        (Real.log_nonneg (by norm_num)) (by
          rw [unitBallGreen_symm hz.1 ha, show Real.log 2 = -Real.log (1 / 2) by
            rw [one_div, Real.log_inv, neg_neg]]
          exact unitBallGreen_ge_of_norm_unitBallAut_le hw_pos hz.2) hs.le
      have hcq_le := (one_sub_norm_sq_rpow_bounds_of_pseudoHyperbolic_half ha hz.1 hz.2 q).1
      have := Real.rpow_nonneg (one_sub_norm_sq_pos hz.1).le q
      calc (cq * (Real.log 2) ^ s * (1 - ‖a‖ ^ 2) ^ q) * ‖radialDeriv f z‖ ^ p
          = ‖radialDeriv f z‖ ^ p * (cq * (1 - ‖a‖ ^ 2) ^ q) * (Real.log 2) ^ s := by ring
        _ ≤ ‖radialDeriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q * unitBallGreen a z ^ s := by gcongr
    set J := ∫ z in halfBall n a, ‖radialDeriv f z‖ ^ p ∂normalizedBallVolume n
    have hmain_p : (1 - ‖a‖ ^ 2) ^ ((n : ℝ) + 1 + q) * ‖radialDeriv f a‖ ^ p ≤
        ((2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n + 1) / (cq * (Real.log 2) ^ s)) *
          generalFunctionIntegral n p q s f a := by
      have h1 : (1 - ‖a‖ ^ 2) ^ ((n : ℝ) + 1 + q) * ‖radialDeriv f a‖ ^ p =
          (1 - ‖a‖ ^ 2) ^ q * ((2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n + 1)) *
            (((1 - ‖a‖ ^ 2) / 4) ^ (n + 1) * ((1 / 2 : ℝ) ^ (2 * n) * ‖radialDeriv f a‖ ^ p)) := by
        rw [Real.rpow_add ha1, ← Nat.cast_add_one, Real.rpow_natCast, div_pow, one_div, inv_pow]
        field_simp
      calc _ ≤ (1 - ‖a‖ ^ 2) ^ q * ((2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n + 1)) * J :=
            h1 ▸ mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hsmv (by positivity)).trans hmob) (by positivity)
        _ = ((2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n + 1) / (cq * (Real.log 2) ^ s)) *
              ((cq * (Real.log 2) ^ s * (1 - ‖a‖ ^ 2) ^ q) * J) := by
            field_simp [(mul_pos hcq hlog2).ne']
        _ ≤ _ := by gcongr
    have hmain := Real.rpow_le_rpow (by positivity) hmain_p h1p.le
    rw [Real.mul_rpow (Real.rpow_nonneg ha1.le _) (Real.rpow_nonneg (norm_nonneg _) p),
      ← Real.rpow_mul ha1.le, one_div, Real.rpow_rpow_inv (norm_nonneg _) hp.ne', ← one_div,
      ← div_eq_mul_one_div, Real.mul_rpow (by positivity)
        (generalFunctionIntegral_nonneg p q s f ha), ← alphaBlochWeight_apply α ‖a‖] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (generalFunctionIntegral_nonneg p q s f ha) (le_add_of_nonneg_of_le (Real.rpow_nonneg
        (norm_nonneg _) p) (le_csSup hf.2.2 ⟨a, ha, rfl⟩)) h1p.le) hK0.le)
  refine ⟨memBlochType_iff.mpr ⟨hf.1, ⟨K0 * generalFunctionQuasinorm n p q s f,
    fun _ ⟨a, ha, h⟩ ↦ h ▸ hpt a ha⟩⟩, ?_⟩
  rw [blochTypeSeminorm_def]; have hf0 := norm_at_zero_le_generalFunctionQuasinorm hp hf
  have hsup : sSup ((fun z ↦ alphaBlochWeight α ‖z‖ * ‖radialDeriv f z‖) '' unitBall n) ≤
      K0 * generalFunctionQuasinorm n p q s f :=
    csSup_le ((nonempty_unitBall n).image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ hpt a ha
  nlinarith [generalFunctionQuasinorm_nonneg p q s f]

end SubMeanValueAndEmbedding

/-! ### Bundled Quasi-Banach and Banach Space `Complex.GeneralFunctionSpace` -/

private lemma norm_apply_le_of_memGeneralFunctionSpace {n : ℕ} {p q s R : ℝ}
    (hp : 0 < p) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ C > (0 : ℝ), ∀ f : Cn n → ℂ, MemGeneralFunctionSpace n p q s f →
      ∀ z ∈ closedBall (0 : Cn n) R, ‖f z‖ ≤ C * generalFunctionQuasinorm n p q s f := by
  by_cases hn : n = 0
  · subst hn; refine ⟨1, zero_lt_one, fun f hf z _ ↦ ?_⟩
    rw [Subsingleton.elim z 0, one_mul]; exact norm_at_zero_le_generalFunctionQuasinorm hp hf
  have : NeZero n := ⟨hn⟩
  set δ := min (R / 2) ((1 - R) / 2); have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hwpos : ∀ t ∈ Set.Icc (R / 2) ((1 + R) / 2), 0 < 1 - t ^ 2 ∧ 0 < -Real.log t :=
    fun t ht ↦ ⟨by nlinarith [ht.1, ht.2],
      neg_pos.mpr (Real.log_neg (by linarith [ht.1]) (by linarith [ht.2]))⟩
  obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨R / 2, Set.left_mem_Icc.mpr (by linarith)⟩
    (((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun t ht ↦
      Or.inl (hwpos t ht).1.ne').mul ((Real.continuousOn_log.mono fun t ht ↦
        (by linarith [ht.1] : t ≠ 0)).neg.rpow_const fun t ht ↦ Or.inl (hwpos t ht).2.ne'))
  set c := (1 - t₀ ^ 2) ^ q * (-Real.log t₀) ^ s
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (hwpos t₀ ht₀).1 _)
    (Real.rpow_pos_of_pos (hwpos t₀ ht₀).2 _)
  set K0 := (δ⁻¹ ^ (2 * n) / c) ^ (1 / p)
  have hK0 : 0 < K0 := Real.rpow_pos_of_pos (by positivity) _
  let A : Set (Cn n) := {w | R / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ (1 + R) / 2}
  have hA_comp : IsCompact A := (isCompact_closedBall 0 ((1 + R) / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun _ hw ↦ mem_closedBall_zero_iff.mpr hw.2)
  have hA_sub : A ⊆ unitBall n := fun _ hw ↦ mem_unitBall_iff.mpr (by linarith [hw.2])
  refine ⟨1 + K0, by positivity, fun f hf z hz ↦ ?_⟩
  have hint_A : IntegrableOn (fun w ↦ ‖radialDeriv f w‖ ^ p) A (normalizedBallVolume n) :=
    (((differentiableOn_radialDeriv (isOpen_unitBall n) hf.1).continuousOn.norm.rpow_const
      fun _ _ ↦ Or.inr hp.le).mono hA_sub).integrableOn_compact hA_comp
  have hA_int : c * ∫ w in A, ‖radialDeriv f w‖ ^ p ∂normalizedBallVolume n ≤
      generalFunctionQuasinorm n p q s f ^ p := by
    rw [← integral_const_mul]
    refine ((integral_mono_ae (hint_A.const_mul _) (hf.2.1 0 (zero_mem_unitBall n)).integrableOn
      ?_).trans (setIntegral_le_integral (hf.2.1 0 (zero_mem_unitBall n))
        (integrand_nonneg_ae (zero_mem_unitBall n)))).trans
      (generalFunctionIntegral_le_quasinorm_rpow hp hf (zero_mem_unitBall n))
    filter_upwards [ae_restrict_mem hA_comp.measurableSet] with w hw
    rw [unitBallGreen_symm (hA_sub hw) (zero_mem_unitBall n), unitBallGreen_def,
      unitBallAut_zero_left, norm_neg, mul_comm c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht₀_min ⟨hw.1, hw.2⟩) (Real.rpow_nonneg (norm_nonneg _) p)
  have hsphere_bd : ∀ a : Cn n, ‖a‖ = R →
      ‖radialDeriv f a‖ ≤ K0 * generalFunctionQuasinorm n p q s f := fun a haR ↦ by
    have hsub_A : closedBall a δ ⊆ A := fun w hw ↦ by
      have hwa : ‖w - a‖ ≤ δ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
      have h1 := norm_sub_norm_le a w; rw [norm_sub_rev] at h1; have h2 := norm_sub_norm_le w a
      exact ⟨by linarith [min_le_left (R / 2) ((1 - R) / 2)],
        by linarith [min_le_right (R / 2) ((1 - R) / 2)]⟩
    have hpow_p : ‖radialDeriv f a‖ ^ p ≤
        (δ⁻¹ ^ (2 * n) / c) * generalFunctionQuasinorm n p q s f ^ p := by
      have hle0 : ‖radialDeriv f a‖ ^ p ≤ δ⁻¹ ^ (2 * n) *
          ∫ w in Metric.ball a δ, ‖radialDeriv f w‖ ^ p ∂normalizedBallVolume n := by
        rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' (pow_pos hδ _)]
        exact sub_mean_value_rpow_ball hp hδ (differentiableOn_radialDeriv (isOpen_unitBall n) hf.1)
          (hsub_A.trans hA_sub)
      have hint_sub := setIntegral_mono_set hint_A (ae_restrict_of_forall_mem hA_comp.measurableSet
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Filter.EventuallySubset.of_subset (ball_subset_closedBall.trans hsub_A))
      exact (hle0.trans (mul_le_mul_of_nonneg_left hint_sub (by positivity))).trans
        ((by field_simp [hc.ne'] :
          δ⁻¹ ^ (2 * n) * ∫ w in A, ‖radialDeriv f w‖ ^ p ∂normalizedBallVolume n =
            (δ⁻¹ ^ (2 * n) / c) * (c * ∫ w in A, ‖radialDeriv f w‖ ^ p ∂normalizedBallVolume n)) ▸
          mul_le_mul_of_nonneg_left hA_int (by positivity))
    have h1p := Real.rpow_le_rpow (by positivity) hpow_p (one_div_pos.mpr hp).le
    rwa [Real.mul_rpow (by positivity)
      (Real.rpow_nonneg (generalFunctionQuasinorm_nonneg p q s f) p),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (generalFunctionQuasinorm_nonneg p q s f),
      mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h1p
  by_cases hz0 : z = 0
  · subst hz0; have := mul_nonneg hK0.le (generalFunctionQuasinorm_nonneg p q s f)
    linarith [norm_at_zero_le_generalFunctionQuasinorm hp hf]
  have hz_pos := norm_pos_iff.mpr hz0
  let zR : Cn n := ((R / ‖z‖ : ℝ) : ℂ) • z
  have hzR_norm : ‖zR‖ = R := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hz_pos.ne']
  let g₁ : ℂ → ℂ := fun u ↦ f (u • zR)
  have hslice_deriv : ∀ u ∈ Metric.ball (0 : ℂ) R⁻¹, HasDerivAt g₁ (fderiv ℂ f (u • zR) zR) u :=
    fun u hu ↦ by
      have hu_mem : u • zR ∈ unitBall n := mem_unitBall_iff.mpr (by
        rw [norm_smul, hzR_norm]
        exact (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hu) hR0).trans_eq
          (inv_mul_cancel₀ hR0.ne'))
      simpa only [Function.comp_def, id_eq, one_smul] using
        ((hf.1.differentiableAt ((isOpen_unitBall n).mem_nhds hu_mem)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).smul_const zR))
  have hslice_diff : DifferentiableOn ℂ g₁ (Metric.ball (0 : ℂ) R⁻¹) := fun u hu ↦
    (hslice_deriv u hu).differentiableAt.differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ (deriv g₁) (Metric.ball (0 : ℂ) R⁻¹) :=
    (hslice_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R⁻¹ := fun u hu ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt ((one_lt_inv₀ hR0).mpr hR1))
  have hψ_bd : ∀ u ∈ closedBall (0 : ℂ) 1, ‖deriv g₁ u‖ ≤ K0 * generalFunctionQuasinorm n p q s f :=
    fun u hu ↦ Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨(hψ_diff.mono hcb_sub).mono ball_subset_closedBall,
        (hψ_diff.mono hcb_sub).continuousOn.mono (by rw [closure_ball (0 : ℂ) one_ne_zero])⟩
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
        have hw1 : ‖w‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp hw
        rw [show ‖deriv g₁ w‖ = ‖w • deriv g₁ w‖ by rw [norm_smul, hw1, one_mul],
          show w • deriv g₁ w = radialDeriv f (w • zR) by
            rw [(hslice_deriv w (hcb_sub (sphere_subset_closedBall hw))).deriv, ← map_smul,
              ← radialDeriv_apply]]
        exact hsphere_bd (w • zR) (by rw [norm_smul, hw1, one_mul, hzR_norm]))
      (closure_ball (0 : ℂ) one_ne_zero ▸ hu)
  let t₁ : ℂ := ((‖z‖ / R : ℝ) : ℂ)
  have ht₁_mem : t₁ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hR0).mpr (mem_closedBall_zero_iff.mp hz))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g₁)
    (fun u hu ↦ hslice_diff.differentiableAt (isOpen_ball.mem_nhds (hcb_sub hu)))
    hψ_bd (convex_closedBall (0 : ℂ) 1) (mem_closedBall_self zero_le_one) ht₁_mem
  have hg1_t₁ : g₁ t₁ = f z := by
    dsimp only [g₁, t₁, zR]; rw [smul_smul, ← Complex.ofReal_mul, div_mul_div_cancel₀ hR0.ne',
      div_self hz_pos.ne', Complex.ofReal_one, one_smul]
  rw [hg1_t₁, show g₁ 0 = f 0 by simp [g₁], sub_zero] at hmvt
  have hmvt2 := hmvt.trans (mul_le_of_le_one_right
    (mul_nonneg hK0.le (generalFunctionQuasinorm_nonneg p q s f))
    (mem_closedBall_zero_iff.mp ht₁_mem))
  have htri : ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := by
    simpa [sub_add_cancel] using norm_add_le (f z - f 0) (f 0)
  linarith [norm_at_zero_le_generalFunctionQuasinorm hp hf]

/-- The general function space $F(p, q, s)$ of holomorphic functions on `unitBall n`. -/
structure GeneralFunctionSpace (n : ℕ) (p q s : ℝ) where
  /-- The underlying holomorphic function on `unitBall n`. -/
  toHolomorphic : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin n)) (unitBall n)
  /-- Membership of the canonical extension in `MemGeneralFunctionSpace n p q s`. -/
  mem : MemGeneralFunctionSpace n p q s (HolomorphicFunctionsOn.extend toHolomorphic)

namespace GeneralFunctionSpace

variable {n : ℕ} {p q s : ℝ}

noncomputable instance instCoeFun :
    CoeFun (GeneralFunctionSpace n p q s) (fun _ ↦ EuclideanSpace ℂ (Fin n) → ℂ) :=
  ⟨fun f ↦ HolomorphicFunctionsOn.extend f.toHolomorphic⟩

/-- Every element of `GeneralFunctionSpace n p q s` is complex differentiable on `unitBall n`. -/
theorem differentiableOn (f : GeneralFunctionSpace n p q s) :
    DifferentiableOn ℂ f (unitBall n) := f.mem.1

/-- Extensionality of `GeneralFunctionSpace n p q s` on `unitBall n`. -/
@[ext]
theorem ext {f g : GeneralFunctionSpace n p q s} (h : ∀ z ∈ unitBall n, f z = g z) : f = g := by
  have hhol : f.toHolomorphic = g.toHolomorphic := HolomorphicFunctionsOn.ext fun z ↦ by
    simpa [HolomorphicFunctionsOn.extend_apply] using h z.1 z.2
  cases f; cases g; cases hhol; rfl

/-- Construct a `GeneralFunctionSpace n p q s` element from a `MemGeneralFunctionSpace`
function. -/
noncomputable def of (f : EuclideanSpace ℂ (Fin n) → ℂ) (hf : MemGeneralFunctionSpace n p q s f) :
    GeneralFunctionSpace n p q s where
  toHolomorphic := HolomorphicFunctionsOn.of (unitBall n) f hf.1
  mem := memGeneralFunctionSpace_congr (fun _ hz ↦ by
    rw [HolomorphicFunctionsOn.extend_apply_of_mem _ hz, HolomorphicFunctionsOn.of_apply]) hf

/-- Evaluation of `GeneralFunctionSpace.of f hf` at a point `z ∈ unitBall n`. -/
@[simp] theorem of_apply_of_mem (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hf : MemGeneralFunctionSpace n p q s f) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    of f hf z = f z := by
  rw [of, HolomorphicFunctionsOn.extend_apply_of_mem _ hz, HolomorphicFunctionsOn.of_apply]

noncomputable instance instZero [Fact (0 < p)] : Zero (GeneralFunctionSpace n p q s) := ⟨⟨0,
  memGeneralFunctionSpace_congr (fun _ _ ↦ by simp) (memGeneralFunctionSpace_zero Fact.out q s)⟩⟩

noncomputable instance instAdd [Fact (0 < p)] : Add (GeneralFunctionSpace n p q s) := ⟨fun f g ↦
  ⟨f.toHolomorphic + g.toHolomorphic, memGeneralFunctionSpace_congr (fun _ _ ↦ by simp)
    (memGeneralFunctionSpace_add Fact.out f.mem g.mem)⟩⟩

noncomputable instance instNeg [Fact (0 < p)] : Neg (GeneralFunctionSpace n p q s) := ⟨fun f ↦
  ⟨-f.toHolomorphic, memGeneralFunctionSpace_congr (f := -(f : EuclideanSpace ℂ (Fin n) → ℂ))
    (fun x _ ↦ (congrFun (HolomorphicFunctionsOn.extend_neg f.toHolomorphic) x).symm)
    (by have h := memGeneralFunctionSpace_smul Fact.out (-1 : ℂ) f.mem; rwa [neg_one_smul] at h)⟩⟩

noncomputable instance instSMul [Fact (0 < p)] : SMul ℂ (GeneralFunctionSpace n p q s) :=
  ⟨fun c f ↦ ⟨c • f.toHolomorphic, memGeneralFunctionSpace_congr
    (fun _ _ ↦ by simp [HolomorphicFunctionsOn.extend_smul])
    (memGeneralFunctionSpace_smul Fact.out c f.mem)⟩⟩

/-- Pointwise evaluation of zero in `GeneralFunctionSpace`. -/
@[simp] theorem zero_apply [Fact (0 < p)] (z : EuclideanSpace ℂ (Fin n)) :
    (0 : GeneralFunctionSpace n p q s) z = 0 := congrFun HolomorphicFunctionsOn.extend_zero z

/-- Pointwise evaluation of addition in `GeneralFunctionSpace`. -/
@[simp] theorem add_apply [Fact (0 < p)] (f g : GeneralFunctionSpace n p q s)
    (z : EuclideanSpace ℂ (Fin n)) : (f + g) z = f z + g z :=
  congrFun (HolomorphicFunctionsOn.extend_add _ _) z

/-- Pointwise evaluation of negation in `GeneralFunctionSpace`. -/
@[simp] theorem neg_apply [Fact (0 < p)] (f : GeneralFunctionSpace n p q s)
    (z : EuclideanSpace ℂ (Fin n)) : (-f) z = -f z :=
  congrFun (HolomorphicFunctionsOn.extend_neg _) z

/-- Pointwise evaluation of scalar multiplication in `GeneralFunctionSpace`. -/
@[simp] theorem smul_apply [Fact (0 < p)] (c : ℂ) (f : GeneralFunctionSpace n p q s)
    (z : EuclideanSpace ℂ (Fin n)) : (c • f) z = c * f z :=
  congrFun (HolomorphicFunctionsOn.extend_smul c _) z

noncomputable instance instAddCommGroup [Fact (0 < p)] :
    AddCommGroup (GeneralFunctionSpace n p q s) where
  add_assoc _ _ _ := ext fun _ _ ↦ by simp [add_assoc]
  zero_add _ := ext fun _ _ ↦ by simp
  add_zero _ := ext fun _ _ ↦ by simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ ↦ by simp
  add_comm _ _ := ext fun _ _ ↦ by simp [add_comm]

/-- Pointwise evaluation of subtraction in `GeneralFunctionSpace`. -/
@[simp] theorem sub_apply [Fact (0 < p)] (f g : GeneralFunctionSpace n p q s)
    (z : EuclideanSpace ℂ (Fin n)) : (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

noncomputable instance instModule [Fact (0 < p)] : Module ℂ (GeneralFunctionSpace n p q s) where
  one_smul _ := ext fun _ _ ↦ by simp
  mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ _ ↦ by simp
  smul_add _ _ _ := ext fun _ _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ _ ↦ by simp

noncomputable instance instNorm : Norm (GeneralFunctionSpace n p q s) :=
  ⟨fun f ↦ generalFunctionQuasinorm n p q s f⟩

/-- Definitional unfolding of the norm/quasi-norm on `GeneralFunctionSpace n p q s`. -/
theorem norm_def (f : GeneralFunctionSpace n p q s) :
    ‖f‖ = generalFunctionQuasinorm n p q s f := rfl

/-- Construction of `NormedSpace.Core ℂ (GeneralFunctionSpace n p q s)` when `1 ≤ p`. -/
theorem normedSpaceCoreOfLeOne [Fact (0 < p)] (hp : 1 ≤ p) :
    NormedSpace.Core ℂ (GeneralFunctionSpace n p q s) where
  norm_nonneg f := generalFunctionQuasinorm_nonneg p q s f
  norm_smul c f := (generalFunctionQuasinorm_congr p q s fun z _ ↦ smul_apply c f z).trans
    (generalFunctionQuasinorm_smul Fact.out q s c f)
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def]
    have h1 := (generalFunctionQuasinorm_congr p q s (f := (f + g : GeneralFunctionSpace n p q s))
      (g := (f : Cn n → ℂ) + g) fun z _ ↦ add_apply f g z).trans_le
      (generalFunctionQuasinorm_add_le Fact.out f.mem g.mem)
    rwa [max_eq_right (sub_nonpos.mpr ((div_le_one Fact.out).mpr hp)), Real.rpow_zero, one_mul]
      at h1
  norm_eq_zero_iff f := ⟨fun hf0 ↦ by
    rw [norm_def] at hf0; refine ext fun z hz ↦ ?_; rw [zero_apply]
    obtain ⟨C, _, hC⟩ := norm_apply_le_of_memGeneralFunctionSpace (n := n) (p := p) (q := q)
      (s := s) (R := (1 + ‖z‖) / 2) Fact.out (by linarith [norm_nonneg z])
      (by linarith [mem_unitBall_iff.mp hz])
    have hle := hC f f.mem z (mem_closedBall_zero_iff.mpr (by linarith [mem_unitBall_iff.mp hz]))
    rw [hf0, mul_zero] at hle; exact norm_le_zero_iff.mp hle, by
    rintro rfl; rw [norm_def, ← generalFunctionQuasinorm_zero (n := n) (Fact.out : 0 < p) q s]
    exact generalFunctionQuasinorm_congr p q s fun z _ ↦ zero_apply z⟩

noncomputable instance instNormedAddCommGroup [Fact (0 < p)] [Fact (1 ≤ p)] :
    NormedAddCommGroup (GeneralFunctionSpace n p q s) :=
  NormedAddCommGroup.ofCore (normedSpaceCoreOfLeOne Fact.out)

noncomputable instance instNormedSpace [Fact (0 < p)] [Fact (1 ≤ p)] :
    NormedSpace ℂ (GeneralFunctionSpace n p q s) :=
  NormedSpace.ofCore (normedSpaceCoreOfLeOne Fact.out)

private lemma fatou_radial_limit {n : ℕ} {p q s : ℝ} (hp0 : 0 < p) {g_seq : ℕ → Cn n → ℂ}
    {g : Cn n → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg_seq_diff : ∀ k, DifferentiableOn ℂ (g_seq k) (unitBall n))
    (hg_diff : DifferentiableOn ℂ g (unitBall n))
    (hrad_lim : ∀ z ∈ unitBall n,
      Tendsto (fun k ↦ radialDeriv (g_seq k) z) atTop (𝓝 (radialDeriv g z)))
    (hseq_bd : ∀ k, ∀ a ∈ unitBall n, Integrable (gfsPhi p q s (g_seq k) a) (normalizedBallVolume n)
      ∧ generalFunctionIntegral n p q s (g_seq k) a ≤ B) :
    (∀ a ∈ unitBall n, Integrable (gfsPhi p q s g a) (normalizedBallVolume n)) ∧
    BddAbove ((fun a ↦ generalFunctionIntegral n p q s g a) '' unitBall n) ∧
    ∀ a ∈ unitBall n, generalFunctionIntegral n p q s g a ≤ B := by
  have hres : ∀ a ∈ unitBall n, Integrable (gfsPhi p q s g a) (normalizedBallVolume n) ∧
      generalFunctionIntegral n p q s g a ≤ B := fun a ha ↦ by
    have hlim : ∀ᵐ z ∂normalizedBallVolume n, ENNReal.ofReal (gfsPhi p q s g a z) ≤
        Filter.liminf (fun k ↦ ENNReal.ofReal (gfsPhi p q s (g_seq k) a z)) atTop :=
      (ae_mem_unitBall n).mono fun z hz ↦ by
        simp only [gfsPhi, mul_assoc (‖radialDeriv _ z‖ ^ p)]
        exact (ENNReal.tendsto_ofReal (((hrad_lim z hz).norm.rpow_const
          (Or.inr hp0.le)).mul_const _)).liminf_eq.ge
    have hev : ∀ᶠ k in atTop,
        ∫⁻ z, ENNReal.ofReal (gfsPhi p q s (g_seq k) a z) ∂normalizedBallVolume n ≤
          ENNReal.ofReal B := Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hseq_bd k a ha).1 (integrand_nonneg_ae ha)]
        exact ENNReal.ofReal_le_ofReal (hseq_bd k a ha).2⟩
    have hlint : ∫⁻ z, ENNReal.ofReal (gfsPhi p q s g a z) ∂normalizedBallVolume n ≤
        ENNReal.ofReal B := (lintegral_mono_ae hlim).trans ((lintegral_liminf_le' fun k ↦
      (aestronglyMeasurable_integrand (hg_seq_diff k) ha).aemeasurable.ennreal_ofReal).trans
      (Filter.liminf_le_of_le ⟨0, by simp⟩ fun b hb ↦ by
        obtain ⟨k, hk⟩ := (hev.and hb).exists; exact hk.2.trans hk.1))
    have hint_g : Integrable (gfsPhi p q s g a) (normalizedBallVolume n) :=
      ⟨aestronglyMeasurable_integrand hg_diff ha, by
        rw [HasFiniteIntegral, lintegral_congr_ae ((integrand_nonneg_ae (f := g) ha).mono
          fun z hnn ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn])]
        exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint_g, ?_⟩
    rw [generalFunctionIntegral_def, ← ENNReal.ofReal_le_ofReal_iff hB,
      ofReal_integral_eq_lintegral_ofReal hint_g (integrand_nonneg_ae (f := g) ha)]
    exact hlint
  exact ⟨fun a ha ↦ (hres a ha).1, ⟨B, fun _ ⟨a, ha, h⟩ ↦ h ▸ (hres a ha).2⟩,
    fun a ha ↦ (hres a ha).2⟩

instance instCompleteSpace [Fact (0 < p)] [Fact (1 ≤ p)] :
    CompleteSpace (GeneralFunctionSpace n p q s) := by
  have hp0 : 0 < p := Fact.out; refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_unif : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∀ z ∈ closedBall (0 : Cn n) R, ‖u j z - u k z‖ < ε := fun {R} hR0 hR1 ε hε ↦ by
    obtain ⟨C, hC0, hC⟩ := norm_apply_le_of_memGeneralFunctionSpace (n := n) (p := p) (q := q)
      (s := s) (R := R) hp0 hR0 hR1
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC0)
    refine ⟨N, fun j hj k hk z hz ↦ ?_⟩
    have hlt : ‖u j - u k‖ < ε / C := by simpa [dist_eq_norm] using hN j hj k hk
    rw [← sub_apply]; exact (hC _ (u j - u k).mem z hz).trans_lt
      ((mul_lt_mul_of_pos_left hlt hC0).trans_eq (mul_div_cancel₀ ε hC0.ne'))
  have hpt_cauchy : ∀ z ∈ unitBall n, CauchySeq (fun k ↦ u k z) := fun z hz ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ (hu_unif (R := (1 + ‖z‖) / 2)
      (by linarith [norm_nonneg z]) (by linarith [mem_unitBall_iff.mp hz]) ε hε).imp
        fun N hN j hj k hk ↦ (dist_eq_norm _ _).trans_lt (hN j hj k hk z
          (mem_closedBall_zero_iff.mpr (by linarith [mem_unitBall_iff.mp hz])))
  choose f_ball hf_ball using fun z (hz : z ∈ unitBall n) ↦
    cauchySeq_tendsto_of_complete (hpt_cauchy z hz)
  classical
  let f : Cn n → ℂ := fun z ↦ if hz : z ∈ unitBall n then f_ball z hz else 0
  have hf_tendsto : ∀ {z : Cn n} (hz : z ∈ unitBall n), Tendsto (fun k ↦ u k z) atTop (𝓝 (f z)) :=
    fun hz ↦ by dsimp only [f]; rw [dite_eq_left hz]; exact hf_ball _ hz
  have hunif : ∀ {R : ℝ}, 0 < R → R < 1 →
      TendstoUniformlyOn (fun k ↦ (u k : Cn n → ℂ)) f atTop (closedBall (0 : Cn n) R) := by
    intro R hR0 hR1; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hu_unif (R := R) hR0 hR1 (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
    have hzB : z ∈ unitBall n := mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)
    have hle_half := le_of_tendsto ((tendsto_const_nhds.sub (hf_tendsto hzB)).norm)
      (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN k hk m hm z hz).le⟩)
    rw [dist_eq_norm, norm_sub_rev]; linarith
  have hf_diff : DifferentiableOn ℂ f (unitBall n) := fun z hz ↦ by
    set R := (1 + ‖z‖) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith [norm_nonneg z]
    have hR1 : R < 1 := by dsimp [R]; linarith [mem_unitBall_iff.mp hz]
    exact ((TendstoUniformlyOn.differentiableOn ((hunif hR0 hR1).mono ball_subset_closedBall)
      (Filter.Eventually.of_forall fun k ↦ (u k).differentiableOn.mono
        fun w hw ↦ mem_unitBall_iff.mpr ((mem_ball_zero_iff.mp hw).trans hR1))
      isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; dsimp [R]
        linarith [mem_unitBall_iff.mp hz]))).differentiableWithinAt
  have hrad_tendsto : ∀ {z : Cn n} (hz : z ∈ unitBall n),
      Tendsto (fun k ↦ radialDeriv (u k) z) atTop (𝓝 (radialDeriv f z)) := fun {z} hz ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε; set R₁ := (1 + ‖z‖) / 2; set r := (R₁ - ‖z‖) / 2
    have hr : 0 < r := by dsimp [r, R₁]; linarith [mem_unitBall_iff.mp hz]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hunif (R := R₁) (by dsimp [R₁]; linarith [norm_nonneg z])
        (by dsimp [R₁]; linarith [mem_unitBall_iff.mp hz])) (ε * r / 4) (by positivity))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hball_sub : Metric.ball z r ⊆ closedBall (0 : Cn n) R₁ := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]; have h1 : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
      have h2 := norm_add_le (w - z) z; simp only [sub_add_cancel] at h2
      dsimp [r, R₁] at h1 ⊢; linarith [mem_unitBall_iff.mp hz]
    have hfd := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (((u k).differentiableOn.sub hf_diff).mono (hball_sub.trans fun _ hw ↦
        mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt
          (by dsimp [R₁]; linarith [mem_unitBall_iff.mp hz])))) hr fun y hy ↦ by
        have h1 := hN k hk y (hball_sub hy); rw [dist_eq_norm, norm_sub_rev] at h1; exact h1.le
    rw [dist_eq_norm, show radialDeriv (u k) z - radialDeriv f z =
        fderiv ℂ ((u k : Cn n → ℂ) - f) z z from by
      change radialDeriv (u k) z - radialDeriv f z = fderiv ℂ (fun x ↦ u k x - f x) z z
      have hzn := (isOpen_unitBall n).mem_nhds hz
      rw [← radialDeriv_apply, radialDeriv_sub ((u k).differentiableOn.differentiableAt hzn)
        (hf_diff.differentiableAt hzn)]]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_lt ((mul_le_mul hfd (mem_unitBall_iff.mp hz).le
      (norm_nonneg z) (by positivity)).trans_lt (by field_simp [hr.ne']; linarith))
  obtain ⟨M₀, hM₀⟩ := hu.isBounded_range.exists_norm_le; let M := max M₀ 0
  obtain ⟨hf_int, hf_bdd, _⟩ := fatou_radial_limit hp0 (B := M ^ p) (by positivity)
    (fun k ↦ (u k).differentiableOn) hf_diff (fun z hz ↦ hrad_tendsto hz)
    fun k a ha ↦ ⟨(u k).mem.2.1 a ha, (generalFunctionIntegral_le_quasinorm_rpow hp0
      (u k).mem ha).trans (Real.rpow_le_rpow (generalFunctionQuasinorm_nonneg p q s _)
      ((hM₀ _ ⟨k, rfl⟩).trans (le_max_left _ _)) hp0.le)⟩
  have hf_mem : MemGeneralFunctionSpace n p q s f := ⟨hf_diff, hf_int, hf_bdd⟩
  refine ⟨of f hf_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set δ := ε / (2 * (2 : ℝ) ^ (1 / p)); have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ; refine ⟨N, fun k hk ↦ ?_⟩
  have hdiff_bdd := (fatou_radial_limit hp0 (B := δ ^ p) (by positivity)
    (fun j ↦ (u k).differentiableOn.sub (u (j + N)).differentiableOn)
    ((u k).differentiableOn.sub hf_diff) (fun z hz ↦ by
      have hznhds := (isOpen_unitBall n).mem_nhds hz
      simp_rw [Pi.sub_def, radialDeriv_sub ((u k).differentiableOn.differentiableAt hznhds)
        ((u _).differentiableOn.differentiableAt hznhds),
        radialDeriv_sub ((u k).differentiableOn.differentiableAt hznhds)
          (hf_diff.differentiableAt hznhds)]
      exact tendsto_const_nhds.sub ((hrad_tendsto hz).comp (tendsto_add_atTop_nat N)))
    (fun j a ha ↦ ⟨(memGeneralFunctionSpace_congr
        (f := (u k - u (j + N) : GeneralFunctionSpace n p q s))
        (g := (u k : Cn n → ℂ) - (u (j + N) : Cn n → ℂ)) (fun w _ ↦ sub_apply _ _ w)
        (u k - u (j + N)).mem).2.1 a ha, by
      have hkj : ‖u k - u (j + N)‖ ≤ δ := by
        have h := hN k hk (j + N) (Nat.le_add_left N j); rw [dist_eq_norm] at h; exact h.le
      rw [norm_def] at hkj
      rw [generalFunctionIntegral_congr p q s (f := (u k : Cn n → ℂ) - (u (j + N) : Cn n → ℂ))
        (g := (u k - u (j + N) : GeneralFunctionSpace n p q s)) fun w _ ↦ (sub_apply _ _ w).symm]
      exact (generalFunctionIntegral_le_quasinorm_rpow hp0 (u k - u (j + N)).mem ha).trans
        (Real.rpow_le_rpow (generalFunctionQuasinorm_nonneg p q s _) hkj hp0.le)⟩)).2.2
  have h0_le : ‖((u k : Cn n → ℂ) - f) 0‖ ≤ δ := le_of_tendsto
    (((tendsto_const_nhds (x := u k 0)).sub (hf_tendsto (zero_mem_unitBall n))).norm)
    (Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ by
      have h0 : ‖(u k - u j) 0‖ ≤ ‖u k - u j‖ := by
        rw [norm_def]; exact norm_at_zero_le_generalFunctionQuasinorm hp0 (u k - u j).mem
      rw [sub_apply] at h0
      exact h0.trans (by simpa [dist_eq_norm] using hN k hk j hj : ‖u k - u j‖ < δ).le⟩)
  rw [dist_eq_norm, norm_def, generalFunctionQuasinorm_congr p q s (f := (u k - of f hf_mem))
    (g := (u k : Cn n → ℂ) - f) fun w hw ↦ by
      change (u k - of f hf_mem) w = u k w - f w; rw [sub_apply, of_apply_of_mem f hf_mem hw],
    generalFunctionQuasinorm_def, generalFunctionPreFunctional_def]
  have hsup_le : sSup ((fun a ↦ generalFunctionIntegral n p q s ((u k : Cn n → ℂ) - f) a) ''
      unitBall n) ≤ δ ^ p :=
    csSup_le ((nonempty_unitBall n).image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ hdiff_bdd a ha
  have hpre_nn := generalFunctionPreFunctional_nonneg p q s ((u k : Cn n → ℂ) - f)
  have hpre_le : generalFunctionPreFunctional n p q s ((u k : Cn n → ℂ) - f) ≤ 2 * δ ^ p := by
    rw [generalFunctionPreFunctional_def]; linarith [Real.rpow_le_rpow (norm_nonneg _) h0_le hp0.le]
  calc generalFunctionPreFunctional n p q s ((u k : Cn n → ℂ) - f) ^ (1 / p)
      ≤ (2 * δ ^ p) ^ (1 / p) := Real.rpow_le_rpow hpre_nn hpre_le (one_div_pos.mpr hp0).le
    _ = (2 : ℝ) ^ (1 / p) * δ := by
        rw [Real.mul_rpow zero_le_two (by positivity), one_div, Real.rpow_rpow_inv hδ.le hp0.ne']
    _ < ε := (by dsimp [δ]; field_simp : (2 : ℝ) ^ (1 / p) * δ = ε / 2) ▸ half_lt_self hε

/-- Completeness of `GeneralFunctionSpace n p q s` whenever `1 ≤ p`. -/
theorem completeSpace_of_le_one (hp : 1 ≤ p) :
    @CompleteSpace (GeneralFunctionSpace n p q s)
      (@instNormedAddCommGroup n p q s ⟨zero_lt_one.trans_le hp⟩ ⟨hp⟩).toUniformSpace :=
  @instCompleteSpace n p q s ⟨zero_lt_one.trans_le hp⟩ ⟨hp⟩

end GeneralFunctionSpace

end Complex
