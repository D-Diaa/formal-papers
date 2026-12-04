module

public import PaperLib.Probability.JumpDirichletHeatKernel.FormContraction

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Whole-Space Dirichlet Form Identification

Identifies the self-adjoint semigroup quadratic form
`semigroupForm (killedSemigroup hsys isOpen_univ)` with
`(1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ`:

1. Dyadic-box Fatou lower bound for `semigroupForm` on `Set.univ`.
2. Exact whole-space identification on `Set.univ`: `u ∈ semigroupFormDom` iff its measurable
   representative lies in `nonlocalEuclideanDirichletDomain`, with exact quadratic and bilinear
   values `(1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Whole-Space Semigroup Form Lower Bound via Dyadic Box Tents and Fatou's Lemma -/

section WholeSpaceLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma lintegral_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ f n a) atTop (nhds (g a)))
    (hbdd : ∀ n, ∫⁻ a, f n a ∂μ ≤ C) :
    ∫⁻ a, g a ∂μ ≤ C := by
  have heq : ∫⁻ a, g a ∂μ = ∫⁻ a, liminf (fun n ↦ f n a) atTop ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with a ha
    exact ha.liminf_eq.symm
  rw [heq]
  exact (lintegral_liminf_le hf).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hbdd))

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]
  constructor
  · rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      linarith [neg_abs_le (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_left h1, min_eq_right h2]
      linarith [neg_abs_le (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_right h1, min_eq_left h2]
      linarith [neg_abs_le (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_right h1, min_eq_right h2]
      linarith [neg_abs_le (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
  · rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      linarith [le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_left h1, min_eq_right h2]
      linarith [le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_right h1, min_eq_left h2]
      linarith [le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_right h1, min_eq_right h2]
      linarith [le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]

private noncomputable def tent1D (a b η t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - (a + η)) / η) (((b - η) - t) / η)))

private lemma tent1D_nonneg (a b η t : ℝ) : 0 ≤ tent1D a b η t :=
  le_max_left _ _

private lemma tent1D_le_one (a b η t : ℝ) : tent1D a b η t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma tent1D_eq_zero_of_le_left {a b η t : ℝ} (hη : 0 < η) (ht : t ≤ a + η) :
    tent1D a b η t = 0 := by
  have h1 : (t - (a + η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h1))

private lemma tent1D_eq_zero_of_ge_right {a b η t : ℝ} (hη : 0 < η) (ht : b - η ≤ t) :
    tent1D a b η t = 0 := by
  have h1 : ((b - η) - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans h1))

private lemma tent1D_eq_one_of_mem {a b η t : ℝ} (hη : 0 < η)
    (ht₁ : a + 2 * η ≤ t) (ht₂ : t ≤ b - 2 * η) :
    tent1D a b η t = 1 := by
  have h1 : 1 ≤ (t - (a + η)) / η := (one_le_div hη).mpr (by linarith)
  have h2 : 1 ≤ ((b - η) - t) / η := (one_le_div hη).mpr (by linarith)
  have hmin : min 1 (min ((t - (a + η)) / η) (((b - η) - t) / η)) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [tent1D, hmin, max_eq_right zero_le_one]

private lemma lipschitzWith_tent1D {a b η : ℝ} (hη : 0 < η) :
    LipschitzWith η⁻¹.toNNReal (tent1D a b η) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hη.le)]
  have hmax : ∀ x y : ℝ, |max (0 : ℝ) x - max 0 y| ≤ |x - y| := fun x y ↦ by
    rw [max_comm 0 x, max_comm 0 y]
    exact abs_max_sub_max_le_abs x y 0
  have h1 : |tent1D a b η t₁ - tent1D a b η t₂| ≤
      |min ((t₁ - (a + η)) / η) (((b - η) - t₁) / η) -
        min ((t₂ - (a + η)) / η) (((b - η) - t₂) / η)| := by
    refine (hmax _ _).trans ?_
    have hmin1 := abs_min_sub_min_le 1 (min ((t₁ - (a + η)) / η) (((b - η) - t₁) / η))
      1 (min ((t₂ - (a + η)) / η) (((b - η) - t₂) / η))
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hmin1
  have hL : |(t₁ - (a + η)) / η - (t₂ - (a + η)) / η| = η⁻¹ * |t₁ - t₂| := by
    rw [show (t₁ - (a + η)) / η - (t₂ - (a + η)) / η = η⁻¹ * (t₁ - t₂) by
        field_simp [hη.ne']; ring, abs_mul, abs_of_nonneg (inv_nonneg.mpr hη.le)]
  have hR : |((b - η) - t₁) / η - ((b - η) - t₂) / η| = η⁻¹ * |t₁ - t₂| := by
    rw [show ((b - η) - t₁) / η - ((b - η) - t₂) / η = -(η⁻¹ * (t₁ - t₂)) by
        field_simp [hη.ne']; ring, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hη.le)]
  exact h1.trans ((abs_min_sub_min_le _ _ _ _).trans_eq (by rw [hL, hR, max_self]))

private def openBox (c : Fin d → ℤ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (c i : ℝ) * h < x i ∧ x i < ((c i : ℝ) + 1) * h}

private lemma openBox_nonempty (c : Fin d → ℤ) {h : ℝ} (hh : 0 < h) :
    (openBox c h).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ ((c i : ℝ) + 1 / 2) * h), fun i ↦ ?_⟩
  change (c i : ℝ) * h < ((c i : ℝ) + 1 / 2) * h ∧ ((c i : ℝ) + 1 / 2) * h < ((c i : ℝ) + 1) * h
  exact ⟨by nlinarith, by nlinarith⟩

private lemma isOpen_openBox (c : Fin d → ℤ) (h : ℝ) : IsOpen (openBox c h) := by
  have heq : openBox c h = ⋂ i : Fin d,
      {x : EuclideanSpace ℝ (Fin d) | (c i : ℝ) * h < x i} ∩
      {x : EuclideanSpace ℝ (Fin d) | x i < ((c i : ℝ) + 1) * h} := by
    ext x; simp [openBox]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := PiLp.continuous_apply 2 _ i
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

private lemma disjoint_openBox {c₁ c₂ : Fin d → ℤ} {h : ℝ} (hh : 0 < h) (hne : c₁ ≠ c₂) :
    Disjoint (openBox c₁ h) (openBox c₂ h) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ : ∃ i : Fin d, c₁ i ≠ c₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have h1 := hx₁ i
  have h2 := hx₂ i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (c₁ i : ℝ) + 1 ≤ (c₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hle : (c₂ i : ℝ) + 1 ≤ (c₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

private noncomputable def boxTent (hd : 1 ≤ d) (c : Fin d → ℤ) (h η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    (fun i : Fin d ↦ tent1D ((c i : ℝ) * h) (((c i : ℝ) + 1) * h) η (x i))

private lemma boxTent_nonneg (hd : 1 ≤ d) (c : Fin d → ℤ) (h η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ boxTent hd c h η x := by
  rw [boxTent, Finset.le_inf'_iff]
  intro i _; exact tent1D_nonneg _ _ _ _

private lemma boxTent_le_one (hd : 1 ≤ d) (c : Fin d → ℤ) (h η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : boxTent hd c h η x ≤ 1 := by
  rw [boxTent]
  exact (Finset.inf'_le _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))).trans (tent1D_le_one _ _ _ _)

private lemma tsupport_boxTent_subset (hd : 1 ≤ d) (c : Fin d → ℤ) {h η : ℝ} (hη : 0 < η) :
    tsupport (boxTent hd c h η) ⊆
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, (c i : ℝ) * h + η ≤ x i ∧ x i ≤ ((c i : ℝ) + 1) * h - η} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, (c i : ℝ) * h + η ≤ x i ∧ x i ≤ ((c i : ℝ) + 1) * h - η} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, (c i : ℝ) * h + η ≤ x i ∧ x i ≤ ((c i : ℝ) + 1) * h - η} =
        ⋂ i : Fin d,
          {x : EuclideanSpace ℝ (Fin d) | (c i : ℝ) * h + η ≤ x i} ∩
          {x : EuclideanSpace ℝ (Fin d) | x i ≤ ((c i : ℝ) + 1) * h - η} := by
      ext x; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := PiLp.continuous_apply 2 _ i
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  refine closure_minimal (fun x hx ↦ ?_) hclosed
  rw [Function.mem_support] at hx
  intro i
  constructor
  · by_contra hlt; push Not at hlt
    have hle : boxTent hd c h η x ≤ 0 :=
      (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq (tent1D_eq_zero_of_le_left hη hlt.le)
    exact hx (le_antisymm hle (boxTent_nonneg hd c h η x))
  · by_contra hgt; push Not at hgt
    have hle : boxTent hd c h η x ≤ 0 :=
      (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq (tent1D_eq_zero_of_ge_right hη hgt.le)
    exact hx (le_antisymm hle (boxTent_nonneg hd c h η x))

private lemma tsupport_boxTent_subset_openBox (hd : 1 ≤ d) (c : Fin d → ℤ) {h η : ℝ} (hη : 0 < η) :
    tsupport (boxTent hd c h η) ⊆ openBox c h := fun x hx i ↦ by
  have hmem := tsupport_boxTent_subset hd c hη hx i
  exact ⟨by linarith, by linarith⟩

private lemma hasCompactSupport_boxTent (hd : 1 ≤ d) (c : Fin d → ℤ) {h η : ℝ} (hη : 0 < η) :
    HasCompactSupport (boxTent hd c h η) := by
  let R : ℝ := ∑ i : Fin d, (|(c i : ℝ) * h + η| + |((c i : ℝ) + 1) * h - η|) + 1
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_
  have hmem := tsupport_boxTent_subset hd c hη (subset_closure hx)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ ≤ ∑ i : Fin d, |x i| := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (∑ i : Fin d, |x i|) ^ 2 := by
      have h1 : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ |x i| * (∑ j : Fin d, |x j|) := fun i ↦ by
        rw [Real.norm_eq_abs, sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)) (abs_nonneg _)
      calc ∑ i : Fin d, ‖x i‖ ^ 2
          ≤ ∑ i : Fin d, |x i| * (∑ j : Fin d, |x j|) := Finset.sum_le_sum fun i _ ↦ h1 i
        _ = (∑ i : Fin d, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
  refine hnorm.trans ?_
  have hsum : ∑ i : Fin d, |x i| ≤
      ∑ i : Fin d, (|(c i : ℝ) * h + η| + |((c i : ℝ) + 1) * h - η|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hmem i
    rw [abs_le]
    constructor <;> linarith [neg_abs_le ((c i : ℝ) * h + η),
      le_abs_self (((c i : ℝ) + 1) * h - η), abs_nonneg ((c i : ℝ) * h + η),
      abs_nonneg (((c i : ℝ) + 1) * h - η)]
  dsimp only [R]; linarith

private lemma lipschitzWith_boxTent (hd : 1 ≤ d) (c : Fin d → ℤ) {h η : ℝ} (hη : 0 < η) :
    LipschitzWith η⁻¹.toNNReal (boxTent hd c h η) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hη.le)]
  have hdir : ∀ u v : EuclideanSpace ℝ (Fin d),
      boxTent hd c h η u - boxTent hd c h η v ≤ η⁻¹ * ‖u - v‖ := fun u v ↦ by
    rw [sub_le_iff_le_add]
    have hle : ∀ i : Fin d, boxTent hd c h η u ≤
        tent1D ((c i : ℝ) * h) (((c i : ℝ) + 1) * h) η (v i) + η⁻¹ * ‖u - v‖ := fun i ↦ by
      have h1 : boxTent hd c h η u ≤ tent1D ((c i : ℝ) * h) (((c i : ℝ) + 1) * h) η (u i) :=
        Finset.inf'_le _ (Finset.mem_univ i)
      have hlip := (lipschitzWith_tent1D (a := (c i : ℝ) * h) (b := ((c i : ℝ) + 1) * h)
        hη).dist_le_mul (u i) (v i)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hη.le)] at hlip
      have hcoord : |u i - v i| ≤ ‖u - v‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
      have h2 := hlip.trans (mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hη.le))
      linarith [(abs_le.mp h2).2]
    have hinf : boxTent hd c h η u - η⁻¹ * ‖u - v‖ ≤ boxTent hd c h η v := by
      change boxTent hd c h η u - η⁻¹ * ‖u - v‖ ≤ Finset.univ.inf' _ _
      rw [Finset.le_inf'_iff]
      intro i _; linarith [hle i]
    linarith
  rw [abs_le]
  have hsym := hdir y x
  rw [norm_sub_rev] at hsym
  exact ⟨by linarith, hdir x y⟩

private lemma tendsto_boxTent_indicator (hd : 1 ≤ d) (c : Fin d → ℤ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℕ ↦ boxTent hd c h (h / ((k : ℝ) + 5)) x) atTop
      (nhds ((openBox c h).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ openBox c h
  · rw [Set.indicator_of_mem hx]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
    set δ : ℝ := Finset.univ.inf' hne
      (fun i : Fin d ↦ min (x i - (c i : ℝ) * h) (((c i : ℝ) + 1) * h - x i))
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact lt_min (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx i).2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 * h / δ))] with k hk
    have hη_pos : 0 < h / ((k : ℝ) + 5) := by positivity
    have h2η : 2 * (h / ((k : ℝ) + 5)) ≤ δ := by
      have hk_le : 2 * h / δ ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      have hden : (0 : ℝ) < (k : ℝ) + 5 := by positivity
      rw [show 2 * (h / ((k : ℝ) + 5)) = (2 * h) / ((k : ℝ) + 5) by ring, div_le_iff₀ hden]
      have hmul := (div_le_iff₀ hδ_pos).mp hk_le
      nlinarith
    have heq1 : boxTent hd c h (h / ((k : ℝ) + 5)) x = 1 := by
      refine le_antisymm (boxTent_le_one hd c h _ x) ?_
      rw [boxTent, Finset.le_inf'_iff]
      intro i _
      have hi_le : δ ≤ min (x i - (c i : ℝ) * h) (((c i : ℝ) + 1) * h - x i) :=
        Finset.inf'_le _ (Finset.mem_univ i)
      have h1 : (c i : ℝ) * h + 2 * (h / ((k : ℝ) + 5)) ≤ x i := by
        linarith [hi_le.trans (min_le_left _ _)]
      have h2 : x i ≤ ((c i : ℝ) + 1) * h - 2 * (h / ((k : ℝ) + 5)) := by
        linarith [hi_le.trans (min_le_right _ _)]
      exact (tent1D_eq_one_of_mem hη_pos h1 h2).ge
    exact heq1.symm
  · rw [Set.indicator_of_notMem hx]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hη_pos : 0 < h / ((k : ℝ) + 5) := by positivity
    have hnot : x ∉ tsupport (boxTent hd c h (h / ((k : ℝ) + 5))) :=
      fun hmem ↦ hx (tsupport_boxTent_subset_openBox hd c hη_pos hmem)
    exact (image_eq_zero_of_notMem_tsupport hnot).symm

private noncomputable def boxValMin (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (c₁ c₂ : Fin d → ℤ) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ openBox c₁ h, ∃ y ∈ openBox c₂ h, r = (v x - v y) ^ 2}

private lemma boxValMin_nonneg (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (c₁ c₂ : Fin d → ℤ) (h : ℝ) : 0 ≤ boxValMin v c₁ c₂ h := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, y, _, rfl⟩
  exact sq_nonneg _

private lemma boxValMin_le (v : EuclideanSpace ℝ (Fin d) → ℝ)
    {c₁ c₂ : Fin d → ℤ} {h : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openBox c₁ h) (hy : y ∈ openBox c₂ h) :
    boxValMin v c₁ c₂ h ≤ (v x - v y) ^ 2 :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact sq_nonneg _⟩ ⟨x, hx, y, hy, rfl⟩

private lemma le_boxValMin (v : EuclideanSpace ℝ (Fin d) → ℝ)
    {c₁ c₂ : Fin d → ℤ} {h m : ℝ} (hh : 0 < h)
    (hm : ∀ x ∈ openBox c₁ h, ∀ y ∈ openBox c₂ h, m ≤ (v x - v y) ^ 2) :
    m ≤ boxValMin v c₁ c₂ h := by
  obtain ⟨x₀, hx₀⟩ := openBox_nonempty c₁ hh
  obtain ⟨y₀, hy₀⟩ := openBox_nonempty c₂ hh
  refine le_csInf ⟨(v x₀ - v y₀) ^ 2, x₀, hx₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hm x hx y hy

private lemma volume_coord_eq_zero (i : Fin d) (r : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = r} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ S := by rw [htop]; trivial
    have h0 : (EuclideanSpace.single i (1 : ℝ)) i = 0 := hmem
    simp at h0
  have hvolS : volume (S : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume S hS_ne
  have hpre : {x : EuclideanSpace ℝ (Fin d) | x i = r} =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (-(r • EuclideanSpace.single i (1 : ℝ)))) ⁻¹'
        (S : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp [S, add_neg_eq_zero]
  rw [hpre, measure_preimage_add_right, hvolS]

private lemma ae_not_dyadic_hyperplane :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ (n : ℕ) (i : Fin d) (m : ℤ), x i ≠ (m : ℝ) * ((2 : ℝ)⁻¹ ^ n) := by
  rw [ae_all_iff]; intro n
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro m
  rw [ae_iff]
  simpa only [not_not] using volume_coord_eq_zero i ((m : ℝ) * ((2 : ℝ)⁻¹ ^ n))

private def dyadicGrid (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(n : ℤ) * 2 ^ n) ((n : ℤ) * 2 ^ n)

private lemma lintegral_dyadic_boxes_le_of_continuous (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : Continuous v)
    (hv_Lp : MemLp v 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hv_dom : hv_Lp.toLp v ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ)) (n : ℕ) :
    let h : ℝ := (2 : ℝ)⁻¹ ^ n
    ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (∑ c ∈ dyadicGrid d n, ∑ c' ∈ (dyadicGrid d n).erase c,
        boxValMin v c c' h * (openBox c h).indicator (fun _ ↦ (1 : ℝ)) q.1 *
          (openBox c' h).indicator (fun _ ↦ (1 : ℝ)) q.2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume) ≤
      ENNReal.ofReal (2 * semigroupForm (killedSemigroup hsys isOpen_univ) (hv_Lp.toLp v)) := by
  intro h
  have hd : 1 ≤ d := hsys.admissible.one_le_dim
  have hh : 0 < h := by dsimp only [h]; positivity
  have hp_univ : IsSymmetricSubMarkovDensity Set.univ p volume := by
    have := hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ
    rwa [hsys.killedFamily.pD_univ] at this
  have hJ_nn : ∀ x y, 0 ≤ stableLikeJumpKernel β α ψ κ x y :=
    stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
  have hJ_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
  set S := dyadicGrid d n
  set E_val : ℝ := semigroupForm (killedSemigroup hsys isOpen_univ) (hv_Lp.toLp v)
  have hstep_k : ∀ k : ℕ,
      let η : ℝ := h / ((k : ℝ) + 5)
      ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (∑ c ∈ S, ∑ c' ∈ S.erase c,
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2)) ∂(volume.prod volume) ≤
        ENNReal.ofReal (2 * E_val) := fun k ↦ by
    intro η
    have hη : 0 < η := by dsimp only [η]; positivity
    have hterm_int_J : ∀ c ∈ S, ∀ c' ∈ S.erase c,
        Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2)) (volume.prod volume) := fun c _ c' hc' ↦ by
      have hne : c ≠ c' := (Finset.mem_erase.mp hc').1.symm
      have hdisj : Disjoint (tsupport (boxTent hd c h η)) (tsupport (boxTent hd c' h η)) :=
        (disjoint_openBox hh hne).mono (tsupport_boxTent_subset_openBox hd c hη)
          (tsupport_boxTent_subset_openBox hd c' hη)
      exact (integrable_disjoint_ccLip_mul_jumpKernel hsys.admissible
        (lipschitzWith_boxTent hd c hη).continuous (lipschitzWith_boxTent hd c' hη).continuous
        (hasCompactSupport_boxTent hd c hη) (hasCompactSupport_boxTent hd c' hη) hdisj).const_mul _
    have hsum_int_J : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ c ∈ S, ∑ c' ∈ S.erase c,
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2)) (volume.prod volume) :=
      integrable_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun c' hc' ↦
        hterm_int_J c hc c' hc'
    have hsum_nn_J : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        0 ≤ ∑ c ∈ S, ∑ c' ∈ S.erase c,
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2) := fun q ↦
      Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun c' _ ↦
        mul_nonneg (boxValMin_nonneg v c c' h)
          (mul_nonneg (mul_nonneg (boxTent_nonneg hd c h η q.1) (boxTent_nonneg hd c' h η q.2))
            (hJ_nn q.1 q.2))
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_int_J (ae_of_all _ hsum_nn_J)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlim_sum : Tendsto (fun t : ℝ ↦ ∑ c ∈ S, ∑ c' ∈ S.erase c,
        boxValMin v c c' h * (t⁻¹ * ∫ x, ∫ y, boxTent hd c h η x * boxTent hd c' h η y *
          p t x y)) (nhdsWithin 0 (Ioi 0))
        (nhds (∑ c ∈ S, ∑ c' ∈ S.erase c,
          boxValMin v c c' h * ∫ x, ∫ y, boxTent hd c h η x * boxTent hd c' h η y *
            stableLikeJumpKernel β α ψ κ x y)) := by
      refine tendsto_finsetSum _ fun c _ ↦ tendsto_finsetSum _ fun c' hc' ↦ ?_
      have hne : c ≠ c' := (Finset.mem_erase.mp hc').1.symm
      have hdisj : Disjoint (tsupport (boxTent hd c h η)) (tsupport (boxTent hd c' h η)) :=
        (disjoint_openBox hh hne).mono (tsupport_boxTent_subset_openBox hd c hη)
          (tsupport_boxTent_subset_openBox hd c' hη)
      exact (tendsto_disjoint_ccLip_kernel_integral hsys
        (hasCompactSupport_boxTent hd c hη) (hasCompactSupport_boxTent hd c' hη)
        (lipschitzWith_boxTent hd c hη) (lipschitzWith_boxTent hd c' hη) hdisj).const_mul _
    have hlim_eq : (∑ c ∈ S, ∑ c' ∈ S.erase c,
        boxValMin v c c' h * ∫ x, ∫ y, boxTent hd c h η x * boxTent hd c' h η y *
          stableLikeJumpKernel β α ψ κ x y) =
        ∫ q, (∑ c ∈ S, ∑ c' ∈ S.erase c,
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2)) ∂(volume.prod volume) := by
      rw [integral_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun c' hc' ↦
        hterm_int_J c hc c' hc']
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [integral_finsetSum _ fun c' hc' ↦ hterm_int_J c hc c' hc']
      refine Finset.sum_congr rfl fun c' hc' ↦ ?_
      rw [integral_const_mul, integral_prod _ (by
        have hne : c ≠ c' := (Finset.mem_erase.mp hc').1.symm
        have hdisj : Disjoint (tsupport (boxTent hd c h η)) (tsupport (boxTent hd c' h η)) :=
          (disjoint_openBox hh hne).mono (tsupport_boxTent_subset_openBox hd c hη)
            (tsupport_boxTent_subset_openBox hd c' hη)
        exact integrable_disjoint_ccLip_mul_jumpKernel hsys.admissible
          (lipschitzWith_boxTent hd c hη).continuous (lipschitzWith_boxTent hd c' hη).continuous
          (hasCompactSupport_boxTent hd c hη) (hasCompactSupport_boxTent hd c' hη) hdisj)]
    rw [← hlim_eq]
    refine le_of_tendsto hlim_sum ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hterm_int_p : ∀ c ∈ S, ∀ c' ∈ S.erase c,
        Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 *
            p t q.1 q.2)) (volume.prod volume) := fun c _ c' _ ↦ by
      have h1 := integrable_prod_kernel_mul hp_univ ht
        (memLp_two_of_continuous_hasCompactSupport (D := Set.univ)
          (lipschitzWith_boxTent hd c' (h := h) hη).continuous
          (hasCompactSupport_boxTent hd c' (h := h) hη))
        (memLp_two_of_continuous_hasCompactSupport (D := Set.univ)
          (lipschitzWith_boxTent hd c (h := h) hη).continuous
          (hasCompactSupport_boxTent hd c (h := h) hη))
      simp only [Measure.restrict_univ] at h1
      exact (h1.congr (ae_of_all _ fun q ↦ by dsimp only; ring)).const_mul _
    have hv_sq_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v q.1 - v q.2) ^ 2 * p t q.1 q.2) (volume.prod volume) := by
      have hfst := integrable_fst_sq_mul_kernel hp_univ ht hv_Lp
      have hsnd := integrable_snd_sq_mul_kernel hp_univ ht hv_Lp
      simp only [Measure.restrict_univ] at hfst hsnd
      have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v q.1 - v q.2) ^ 2 * p t q.1 q.2) :=
        (((hv_cont.measurable.comp measurable_fst).sub
          (hv_cont.measurable.comp measurable_snd)).pow_const 2).mul
          (hp_univ.measurable.comp (measurable_const.prodMk measurable_id))
      refine ((hfst.add hsnd).const_mul 2).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      have hp0 := hp_univ.nonneg ht q.1 q.2
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp0)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (v q.1 + v q.2)]
    have hpt_le : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∑ c ∈ S, ∑ c' ∈ S.erase c,
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2) ≤
        (v q.1 - v q.2) ^ 2 * p t q.1 q.2 := fun q ↦ by
      have hp0 := hp_univ.nonneg ht q.1 q.2
      by_cases h1 : ∃ c₀ ∈ S, q.1 ∈ openBox c₀ h
      · obtain ⟨c₀, hc₀, hq1⟩ := h1
        have houter : ∀ c ∈ S, c ≠ c₀ →
            ∑ c' ∈ S.erase c, boxValMin v c c' h *
              (boxTent hd c h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2) = 0 := fun c _ hne ↦ by
          have hnot : q.1 ∉ tsupport (boxTent hd c h η) := fun hmem ↦
            Set.disjoint_left.mp (disjoint_openBox hh hne)
              (tsupport_boxTent_subset_openBox hd c hη hmem) hq1
          simp [image_eq_zero_of_notMem_tsupport hnot]
        rw [Finset.sum_eq_single c₀ houter (fun h ↦ absurd hc₀ h)]
        by_cases h2 : ∃ c₀' ∈ S.erase c₀, q.2 ∈ openBox c₀' h
        · obtain ⟨c₀', hc₀', hq2⟩ := h2
          have hinner : ∀ c' ∈ S.erase c₀, c' ≠ c₀' →
              boxValMin v c₀ c' h *
                (boxTent hd c₀ h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2) = 0 :=
            fun c' _ hne ↦ by
              have hnot : q.2 ∉ tsupport (boxTent hd c' h η) := fun hmem ↦
                Set.disjoint_left.mp (disjoint_openBox hh hne)
                  (tsupport_boxTent_subset_openBox hd c' hη hmem) hq2
              simp [image_eq_zero_of_notMem_tsupport hnot]
          rw [Finset.sum_eq_single c₀' hinner (fun h ↦ absurd hc₀' h)]
          have hmul1 : boxTent hd c₀ h η q.1 * boxTent hd c₀' h η q.2 ≤ 1 :=
            (mul_le_mul (boxTent_le_one hd c₀ h η q.1) (boxTent_le_one hd c₀' h η q.2)
              (boxTent_nonneg hd c₀' h η q.2) zero_le_one).trans_eq (mul_one 1)
          calc boxValMin v c₀ c₀' h *
                  (boxTent hd c₀ h η q.1 * boxTent hd c₀' h η q.2 * p t q.1 q.2)
              ≤ (v q.1 - v q.2) ^ 2 * (1 * p t q.1 q.2) :=
                mul_le_mul (boxValMin_le v hq1 hq2)
                  (mul_le_mul_of_nonneg_right hmul1 hp0)
                  (mul_nonneg (mul_nonneg (boxTent_nonneg _ _ _ _ _) (boxTent_nonneg _ _ _ _ _))
                    hp0) (sq_nonneg _)
            _ = (v q.1 - v q.2) ^ 2 * p t q.1 q.2 := by ring
        · push Not at h2
          have hzero : ∑ c' ∈ S.erase c₀, boxValMin v c₀ c' h *
              (boxTent hd c₀ h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2) = 0 := by
            refine Finset.sum_eq_zero fun c' hc' ↦ ?_
            have hnot : q.2 ∉ tsupport (boxTent hd c' h η) := fun hmem ↦
              h2 c' hc' (tsupport_boxTent_subset_openBox hd c' hη hmem)
            simp [image_eq_zero_of_notMem_tsupport hnot]
          rw [hzero]; exact mul_nonneg (sq_nonneg _) hp0
      · push Not at h1
        have hzero : ∑ c ∈ S, ∑ c' ∈ S.erase c, boxValMin v c c' h *
            (boxTent hd c h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2) = 0 := by
          refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
          have hnot : q.1 ∉ tsupport (boxTent hd c h η) := fun hmem ↦
            h1 c hc (tsupport_boxTent_subset_openBox hd c hη hmem)
          simp [image_eq_zero_of_notMem_tsupport hnot]
        rw [hzero]; exact mul_nonneg (sq_nonneg _) hp0
    have hlhs_eq : (∑ c ∈ S, ∑ c' ∈ S.erase c,
        boxValMin v c c' h * (t⁻¹ * ∫ x, ∫ y, boxTent hd c h η x * boxTent hd c' h η y *
          p t x y)) =
        t⁻¹ * ∫ q, (∑ c ∈ S, ∑ c' ∈ S.erase c,
          boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2))
          ∂(volume.prod volume) := by
      rw [integral_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun c' hc' ↦
        hterm_int_p c hc c' hc', Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [integral_finsetSum _ fun c' hc' ↦ hterm_int_p c hc c' hc', Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' hc' ↦ ?_
      have hprod_p : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          boxTent hd c h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2) (volume.prod volume) := by
        have h1 := integrable_prod_kernel_mul hp_univ ht
          (memLp_two_of_continuous_hasCompactSupport (D := Set.univ)
            (lipschitzWith_boxTent hd c' (h := h) hη).continuous
            (hasCompactSupport_boxTent hd c' (h := h) hη))
          (memLp_two_of_continuous_hasCompactSupport (D := Set.univ)
            (lipschitzWith_boxTent hd c (h := h) hη).continuous
            (hasCompactSupport_boxTent hd c (h := h) hη))
        simp only [Measure.restrict_univ] at h1
        exact h1.congr (ae_of_all _ fun q ↦ by dsimp only; ring)
      rw [integral_const_mul, integral_prod _ hprod_p]; ring
    have hrhs_eq : t⁻¹ * ∫ q, (v q.1 - v q.2) ^ 2 * p t q.1 q.2 ∂(volume.prod volume) =
        2 * semigroupFormApprox (killedSemigroup hsys isOpen_univ) t (hv_Lp.toLp v) := by
      rw [semigroupFormApprox_ambient_eq_integral hsys ht (hv_Lp.toLp v)]
      simp only [Measure.restrict_univ]
      have hcongr : ∫ q, ((hv_Lp.toLp v) q.1 - (hv_Lp.toLp v) q.2) ^ 2 * p t q.1 q.2
            ∂(volume.prod volume) =
          ∫ q, (v q.1 - v q.2) ^ 2 * p t q.1 q.2 ∂(volume.prod volume) := by
        have hcoe : (hv_Lp.toLp v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v := by
          simpa [Measure.restrict_univ] using hv_Lp.coeFn_toLp
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcoe,
          Measure.quasiMeasurePreserving_snd.ae hcoe] with q h1 h2
        rw [h1, h2]
      rw [hcongr]
      field_simp [ht.ne']
    rw [hlhs_eq]
    calc t⁻¹ * ∫ q, (∑ c ∈ S, ∑ c' ∈ S.erase c,
            boxValMin v c c' h * (boxTent hd c h η q.1 * boxTent hd c' h η q.2 * p t q.1 q.2))
            ∂(volume.prod volume)
        ≤ t⁻¹ * ∫ q, (v q.1 - v q.2) ^ 2 * p t q.1 q.2 ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_left
            (integral_mono
              (integrable_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun c' hc' ↦
                hterm_int_p c hc c' hc')
              hv_sq_int hpt_le)
            (inv_nonneg.mpr ht.le)
      _ = 2 * semigroupFormApprox (killedSemigroup hsys isOpen_univ) t (hv_Lp.toLp v) := hrhs_eq
      _ ≤ 2 * E_val :=
          mul_le_mul_of_nonneg_left (semigroupFormApprox_le_semigroupForm hv_dom ht) zero_le_two
  refine lintegral_le_of_ae_tendsto (fun k ↦ ?_) (ae_of_all _ fun q ↦ ?_) hstep_k
  · have hη : 0 < h / ((k : ℝ) + 5) := by positivity
    refine ENNReal.measurable_ofReal.comp ?_
    refine Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun c' _ ↦ ?_
    exact measurable_const.mul
      ((((lipschitzWith_boxTent hd c hη).continuous.measurable.comp measurable_fst).mul
        ((lipschitzWith_boxTent hd c' hη).continuous.measurable.comp measurable_snd)).mul hJ_meas)
  · refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    refine tendsto_finsetSum _ fun c _ ↦ tendsto_finsetSum _ fun c' _ ↦ ?_
    have h1 := tendsto_boxTent_indicator hd c hh q.1
    have h2 := tendsto_boxTent_indicator hd c' hh q.2
    have hmul := ((h1.mul h2).mul_const (stableLikeJumpKernel β α ψ κ q.1 q.2)).const_mul
      (boxValMin v c c' h)
    convert hmul using 2
    ring

private lemma lintegral_jumpKernel_le_of_continuous (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : Continuous v)
    (hv_Lp : MemLp v 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hv_dom : hv_Lp.toLp v ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ)) :
    ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (2 * semigroupForm (killedSemigroup hsys isOpen_univ) (hv_Lp.toLp v)) := by
  have hJ_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
  let F : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun n q ↦
    let h : ℝ := (2 : ℝ)⁻¹ ^ n
    ∑ c ∈ dyadicGrid d n, ∑ c' ∈ (dyadicGrid d n).erase c,
      boxValMin v c c' h * (openBox c h).indicator (fun _ ↦ (1 : ℝ)) q.1 *
        (openBox c' h).indicator (fun _ ↦ (1 : ℝ)) q.2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2
  refine lintegral_le_of_ae_tendsto (fun n ↦ ?_) ?_
    (fun n ↦ lintegral_dyadic_boxes_le_of_continuous hsys hv_cont hv_Lp hv_dom n)
  · refine ENNReal.measurable_ofReal.comp ?_
    refine Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun c' _ ↦ ?_
    exact (((measurable_const.mul
      ((measurable_const.indicator (isOpen_openBox c _).measurableSet).comp measurable_fst)).mul
      ((measurable_const.indicator (isOpen_openBox c' _).measurableSet).comp measurable_snd)).mul
      hJ_meas)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_not_dyadic_hyperplane (d := d)),
      Measure.quasiMeasurePreserving_snd.ae (ae_not_dyadic_hyperplane (d := d))] with q hq1 hq2
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    by_cases hxy : q.1 = q.2
    · rw [hxy, sub_self, sq, zero_mul, zero_mul]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have h0 : F n (q.2, q.2) = 0 := by
        dsimp only [F]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
        simp
      exact h0.symm
    · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, q.1 i ≠ q.2 i := by
        by_contra hall; push Not at hall; exact hxy (by ext i; exact hall i)
      have hdiff_pos : 0 < |q.1 i₀ - q.2 i₀| := abs_pos.mpr (sub_ne_zero.mpr hi₀)
      have hpow_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hbox_lim : Tendsto (fun n : ℕ ↦
          boxValMin v (fun i ↦ ⌊q.1 i * (2 : ℝ) ^ n⌋) (fun i ↦ ⌊q.2 i * (2 : ℝ) ^ n⌋)
            ((2 : ℝ)⁻¹ ^ n)) atTop (nhds ((v q.1 - v q.2) ^ 2)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hcont_pair : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (v z.1 - v z.2) ^ 2) :=
          ((hv_cont.comp continuous_fst).sub (hv_cont.comp continuous_snd)).pow 2
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_pair.continuousAt (x := q))
          (ε / 2) (half_pos hε)
        have hdh_lim : Tendsto (fun n : ℕ ↦ ((d : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ n)) atTop (nhds 0) := by
          simpa using hpow_lim.const_mul ((d : ℝ) + 1)
        obtain ⟨N, hN⟩ := (hdh_lim.eventually (gt_mem_nhds hδ_pos)).exists_forall_of_atTop
        refine ⟨N, fun n hn ↦ ?_⟩
        set h : ℝ := (2 : ℝ)⁻¹ ^ n
        have hh : 0 < h := by dsimp only [h]; positivity
        let c1 : Fin d → ℤ := fun i ↦ ⌊q.1 i * (2 : ℝ) ^ n⌋
        let c2 : Fin d → ℤ := fun i ↦ ⌊q.2 i * (2 : ℝ) ^ n⌋
        have hmem_box : ∀ (z : EuclideanSpace ℝ (Fin d)),
            (∀ (i : Fin d) (m : ℤ), z i ≠ (m : ℝ) * h) →
            z ∈ openBox (fun i ↦ ⌊z i * (2 : ℝ) ^ n⌋) h := fun z hz i ↦ by
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hinv : (2 : ℝ) ^ n * h = 1 := by
            dsimp only [h]; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
          have hle : ((⌊z i * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) * h ≤ z i := by
            have := mul_le_mul_of_nonneg_right (Int.floor_le (z i * (2 : ℝ) ^ n)) hh.le
            rwa [mul_assoc, hinv, mul_one] at this
          have hlt : z i < (((⌊z i * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) + 1) * h := by
            have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z i * (2 : ℝ) ^ n)) hh
            rwa [mul_assoc, hinv, mul_one] at this
          exact ⟨lt_of_le_of_ne hle (hz i _).symm, hlt⟩
        have hq1_mem : q.1 ∈ openBox c1 h := hmem_box q.1 (hq1 n)
        have hq2_mem : q.2 ∈ openBox c2 h := hmem_box q.2 (hq2 n)
        have hupper : boxValMin v c1 c2 h ≤ (v q.1 - v q.2) ^ 2 :=
          boxValMin_le v hq1_mem hq2_mem
        have hdist_box : ∀ (c : Fin d → ℤ) (a b : EuclideanSpace ℝ (Fin d)),
            a ∈ openBox c h → b ∈ openBox c h → dist a b < δ := fun c a b ha hb ↦ by
          rw [dist_eq_norm]
          have hnorm : ‖a - b‖ ≤ ∑ i : Fin d, |a i - b i| := by
            rw [EuclideanSpace.norm_eq]
            have hsq : ∑ i : Fin d, ‖(a - b) i‖ ^ 2 ≤ (∑ i : Fin d, |a i - b i|) ^ 2 := by
              have h1 : ∀ i : Fin d, ‖(a - b) i‖ ^ 2 ≤ |a i - b i| * ∑ j : Fin d, |a j - b j| :=
                fun i ↦ by
                  rw [PiLp.sub_apply, Real.norm_eq_abs, sq]
                  exact mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (f := fun j : Fin d ↦ |a j - b j|)
                      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
                    (abs_nonneg _)
              calc ∑ i : Fin d, ‖(a - b) i‖ ^ 2
                  ≤ ∑ i : Fin d, |a i - b i| * ∑ j : Fin d, |a j - b j| :=
                    Finset.sum_le_sum fun i _ ↦ h1 i
                _ = (∑ i : Fin d, |a i - b i|) ^ 2 := by rw [← Finset.sum_mul, sq]
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
          have hsum : ∑ i : Fin d, |a i - b i| ≤ (d : ℝ) * h := by
            have hle_i : ∀ i : Fin d, |a i - b i| ≤ h := fun i ↦ by
              rw [abs_le]
              exact ⟨by linarith [(ha i).1, (hb i).2], by linarith [(ha i).2, (hb i).1]⟩
            exact (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq (by simp)
          have hlt : ((d : ℝ) + 1) * h < δ := hN n hn
          nlinarith
        have hlower : (v q.1 - v q.2) ^ 2 - ε / 2 ≤ boxValMin v c1 c2 h := by
          refine le_boxValMin v hh fun x hx y hy ↦ ?_
          have hdist : dist (x, y) q < δ := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨hdist_box c1 x q.1 hx hq1_mem, hdist_box c2 y q.2 hy hq2_mem⟩
          have hv := hδ hdist
          rw [Real.dist_eq] at hv
          linarith [(abs_lt.mp hv).1]
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      refine (hbox_lim.mul_const (stableLikeJumpKernel β α ψ κ q.1 q.2)).congr' ?_
      have hev_sep : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < |q.1 i₀ - q.2 i₀| :=
        hpow_lim.eventually (gt_mem_nhds hdiff_pos)
      have hev_bnd : ∀ᶠ n : ℕ in atTop, ‖q.1‖ < (n : ℝ) ∧ ‖q.2‖ < (n : ℝ) :=
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖q.1‖).and
          (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖q.2‖)
      filter_upwards [hev_sep, hev_bnd] with n hsep ⟨hb1, hb2⟩
      set h : ℝ := (2 : ℝ)⁻¹ ^ n
      have hh : 0 < h := by dsimp only [h]; positivity
      let c1 : Fin d → ℤ := fun i ↦ ⌊q.1 i * (2 : ℝ) ^ n⌋
      let c2 : Fin d → ℤ := fun i ↦ ⌊q.2 i * (2 : ℝ) ^ n⌋
      have hmem_grid : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ < (n : ℝ) →
          (fun i : Fin d ↦ ⌊z i * (2 : ℝ) ^ n⌋) ∈ dyadicGrid d n := fun z hz ↦ by
        rw [dyadicGrid, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Ico]
        have hcoord : |z i| ≤ ‖z‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
        have habs : |z i| < (n : ℝ) := hcoord.trans_lt hz
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        constructor
        · rw [Int.le_floor]
          push_cast
          nlinarith [(abs_lt.mp habs).1]
        · rw [Int.floor_lt]
          push_cast
          nlinarith [(abs_lt.mp habs).2]
      have hc1 : c1 ∈ dyadicGrid d n := hmem_grid q.1 hb1
      have hc2 : c2 ∈ dyadicGrid d n := hmem_grid q.2 hb2
      have hmem_box : ∀ (z : EuclideanSpace ℝ (Fin d)),
          (∀ (i : Fin d) (m : ℤ), z i ≠ (m : ℝ) * h) →
          z ∈ openBox (fun i ↦ ⌊z i * (2 : ℝ) ^ n⌋) h := fun z hz i ↦ by
        have hinv : (2 : ℝ) ^ n * h = 1 := by
          dsimp only [h]; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        have hle : ((⌊z i * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) * h ≤ z i := by
          have := mul_le_mul_of_nonneg_right (Int.floor_le (z i * (2 : ℝ) ^ n)) hh.le
          rwa [mul_assoc, hinv, mul_one] at this
        have hlt : z i < (((⌊z i * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) + 1) * h := by
          have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z i * (2 : ℝ) ^ n)) hh
          rwa [mul_assoc, hinv, mul_one] at this
        exact ⟨lt_of_le_of_ne hle (hz i _).symm, hlt⟩
      have hq1_mem : q.1 ∈ openBox c1 h := hmem_box q.1 (hq1 n)
      have hq2_mem : q.2 ∈ openBox c2 h := hmem_box q.2 (hq2 n)
      have hne : c2 ≠ c1 := by
        intro heq
        have hsame : q.2 ∈ openBox c1 h := heq ▸ hq2_mem
        have h1 := hq1_mem i₀
        have h2 := hsame i₀
        have habs : |q.1 i₀ - q.2 i₀| < h := by
          rw [abs_lt]; exact ⟨by linarith, by linarith⟩
        linarith
      have hc2_er : c2 ∈ (dyadicGrid d n).erase c1 := Finset.mem_erase.mpr ⟨hne, hc2⟩
      change boxValMin v c1 c2 h * stableLikeJumpKernel β α ψ κ q.1 q.2 =
        ∑ c ∈ dyadicGrid d n, ∑ c' ∈ (dyadicGrid d n).erase c,
          boxValMin v c c' h * (openBox c h).indicator (fun _ ↦ (1 : ℝ)) q.1 *
            (openBox c' h).indicator (fun _ ↦ (1 : ℝ)) q.2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2
      rw [Finset.sum_eq_single c1 (fun c _ hnc ↦ Finset.sum_eq_zero fun c' _ ↦ by
            have hnot : q.1 ∉ openBox c h :=
              Set.disjoint_left.mp (disjoint_openBox hh hnc.symm) hq1_mem
            simp [hnot])
          (fun h ↦ absurd hc1 h),
        Finset.sum_eq_single c2 (fun c' _ hnc' ↦ by
            have hnot : q.2 ∉ openBox c' h :=
              Set.disjoint_left.mp (disjoint_openBox hh hnc'.symm) hq2_mem
            simp [hnot])
          (fun h ↦ absurd hc2_er h)]
      simp [hq1_mem, hq2_mem]

/-- Whole-space semigroup form lower bound: every `u ∈ semigroupFormDom` on `Set.univ` has its
measurable representative in `nonlocalEuclideanDirichletDomain β α ψ κ Set.univ`, with
`(1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤ semigroupForm u`. -/
theorem half_dirichletForm_le_semigroupForm_ambient
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : u ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v)
    (hv_ae : v =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ)) :
    v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤
        semigroupForm (killedSemigroup hsys isOpen_univ) u := by
  have hp_univ : IsSymmetricSubMarkovDensity Set.univ p volume := by
    have := hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ
    rwa [hsys.killedFamily.pD_univ] at this
  let S := killedSemigroup hsys isOpen_univ
  let s : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hs_pos : ∀ m : ℕ, 0 < s m := fun m ↦ by dsimp only [s]; positivity
  have hs_lim : Tendsto s atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hSu_lim : Tendsto (fun m : ℕ ↦ S.toStronglyContinuousSemigroup.realOperator (s m) u)
      atTop (nhds u) := by
    simpa only [Function.comp_def, S.toStronglyContinuousSemigroup.realOperator_zero,
      ContinuousLinearMap.id_apply]
      using (S.toStronglyContinuousSemigroup.realOperator_continuousAt_zero u).tendsto.comp hs_lim
  obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hSu_lim).exists_seq_tendsto_ae
  simp only [Measure.restrict_univ] at hφ_ae
  let w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    ∫ y in Set.univ, pD Set.univ (s (φ j)) x y * (u : EuclideanSpace ℝ (Fin d) → ℝ) y
  have hw_cont : ∀ j : ℕ, Continuous (w j) := fun j ↦ by
    have hcontOn := continuousOn_kernelOp_of_memLp
      (hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ) (hs_pos (φ j))
      (hsys.killedFamily.continuousOn_space isOpen_univ (by positivity : 0 < 2 * s (φ j)))
      (Lp.memLp u)
    exact continuousOn_univ.mp hcontOn
  have hw_ae_S : ∀ j : ℕ,
      w j =ᵐ[volume] (S.toStronglyContinuousSemigroup.realOperator (s (φ j)) u :
        EuclideanSpace ℝ (Fin d) → ℝ) := fun j ↦ by
    have ht_nn : 0 < (((s (φ j)).toNNReal : ℝ≥0) : ℝ) := by
      simpa [Real.coe_toNNReal _ (hs_pos (φ j)).le] using hs_pos (φ j)
    have hcoe := coeFn_kernelCLM
      (hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ) ht_nn u
    simp only [Measure.restrict_univ, Real.coe_toNNReal _ (hs_pos (φ j)).le] at hcoe
    filter_upwards [hcoe] with x hx
    rw [killedSemigroup_realOperator]
    simpa only [w, setIntegral_univ] using hx.symm
  have hw_Lp : ∀ j : ℕ,
      MemLp (w j) 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := fun j ↦ by
    rw [Measure.restrict_univ]
    have hS_Lp : MemLp (S.toStronglyContinuousSemigroup.realOperator (s (φ j)) u :
        EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
      simpa [Measure.restrict_univ] using
        Lp.memLp (S.toStronglyContinuousSemigroup.realOperator (s (φ j)) u)
    exact hS_Lp.ae_eq (hw_ae_S j).symm
  have hw_toLp : ∀ j : ℕ, (hw_Lp j).toLp (w j) =
      S.toStronglyContinuousSemigroup.realOperator (s (φ j)) u := fun j ↦ by
    ext1
    have h1 : ((hw_Lp j).toLp (w j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] w j := by
      simpa [Measure.restrict_univ] using (hw_Lp j).coeFn_toLp
    simpa [Measure.restrict_univ] using h1.trans (hw_ae_S j)
  have hJ_nn : ∀ x y, 0 ≤ stableLikeJumpKernel β α ψ κ x y :=
    stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
  have hJ_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff
  have hlint_le : ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (2 * semigroupForm S u) := by
    refine lintegral_le_of_ae_tendsto
      (f := fun j q ↦ ENNReal.ofReal ((w j q.1 - w j q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2))
      (fun j ↦ ?_) ?_ (fun j ↦ ?_)
    · exact ENNReal.measurable_ofReal.comp
        ((((hw_cont j).measurable.comp measurable_fst).sub
          ((hw_cont j).measurable.comp measurable_snd)).pow_const 2 |>.mul hJ_meas)
    · have hw_lim_x : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
          Tendsto (fun j ↦ w j x) atTop (nhds (v x)) := by
        have hall : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
            ∀ j : ℕ, w j x =
              (S.toStronglyContinuousSemigroup.realOperator (s (φ j)) u :
                EuclideanSpace ℝ (Fin d) → ℝ) x :=
          ae_all_iff.mpr hw_ae_S
        filter_upwards [hall, hφ_ae, hv_ae] with x hx hlim hvx
        rw [hvx]
        exact hlim.congr fun j ↦ (hx j).symm
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw_lim_x,
        Measure.quasiMeasurePreserving_snd.ae hw_lim_x] with q h1 h2
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((h1.sub h2).pow 2).mul_const _))
    · obtain ⟨hdom_j, hle_j⟩ := semigroupForm_realOperator_le
        (killedSemigroup_inner_comm hsys isOpen_univ) (hs_pos (φ j)).le hu
      rw [← hw_toLp j] at hdom_j hle_j
      exact (lintegral_jumpKernel_le_of_continuous hsys (hw_cont j) (hw_Lp j) hdom_j).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle_j zero_le_two))
  have hint_v : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) :=
      ((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).pow_const 2).mul
        hJ_meas).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖(v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2‖ₑ =
          ENNReal.ofReal ((v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
      fun q ↦ Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))
    simp_rw [hen]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    ⟨hv_meas, by simpa [univ_prod_univ, integrableOn_univ] using hint_v⟩
  refine ⟨hv_dom, ?_⟩
  have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v =
      ∫ q, (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hv_dom]
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint_v
    (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)), ← hE_eq] at hlint_le
  have hle2 : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v ≤ 2 * semigroupForm S u :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (semigroupForm_nonneg S u))).mp hlint_le
  linarith

end WholeSpaceLower

/-! ### 2. Whole-Space Semigroup Dirichlet Form Identification -/

section WholeSpaceIdentification

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Whole-space semigroup form upper bound: every `u ∈ L²(ℝᵈ) ∩ ℱ(ℝᵈ)` belongs to
`semigroupFormDom (killedSemigroup hsys isOpen_univ)` with
`semigroupForm u ≤ (1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u`. -/
theorem semigroupForm_ambient_le_half_dirichletForm
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_Lp : MemLp u 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    hu_Lp.toLp u ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) ∧
      semigroupForm (killedSemigroup hsys isOpen_univ) (hu_Lp.toLp u) ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  have hu_Lp_vol : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu_Lp
  let S := killedSemigroup hsys isOpen_univ
  have hchoose : ∀ n : ℕ, ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport v ∧ LipschitzWith K v ∧
        ∫ x, (v x - u x) ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 ∧
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u x) (fun x ↦ v x - u x) <
          (1 / ((n : ℝ) + 1)) ^ 2 := fun n ↦
    exists_ccLip_approx_ambient hsys.admissible hu_Lp_vol hu (by positivity)
  choose v K hv_supp hv_lip hv_L2 hv_E using hchoose
  let V : ℕ → Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := fun n ↦
    (memLp_two_of_continuous_hasCompactSupport (D := Set.univ) (hv_lip n).continuous
      (hv_supp n)).toLp (v n)
  have hV_lim : Tendsto V atTop (nhds (hu_Lp.toLp u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsq : ‖V n - hu_Lp.toLp u‖ ^ 2 = ∫ x, (v n x - u x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ]
      refine integral_congr_ae ?_
      have h1 : (V n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v n := by
        simpa [V, Measure.restrict_univ] using
          (memLp_two_of_continuous_hasCompactSupport (D := Set.univ) (hv_lip n).continuous
            (hv_supp n)).coeFn_toLp
      have h2 : (hu_Lp.toLp u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] u := by
        simpa [Measure.restrict_univ] using hu_Lp.coeFn_toLp
      have hsub_ae : ((V n - hu_Lp.toLp u : _) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (V n : EuclideanSpace ℝ (Fin d) → ℝ) - (hu_Lp.toLp u : EuclideanSpace ℝ (Fin d) → ℝ) := by
        simpa [Measure.restrict_univ] using Lp.coeFn_sub (V n) (hu_Lp.toLp u)
      filter_upwards [hsub_ae, h1, h2] with x hsub hx1 hx2
      simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial] at hsub ⊢
      rw [hsub, hx1, hx2, sq]
    have hlt : ‖V n - hu_Lp.toLp u‖ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := hsq.symm ▸ hv_L2 n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [norm_nonneg (V n - hu_Lp.toLp u)]
  have hV_form : ∀ n : ℕ, V n ∈ semigroupFormDom S ∧
      semigroupForm S (V n) =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v n) (v n) := fun n ↦
    semigroupForm_killed_ccLip hsys isOpen_univ (hv_supp n) (hv_lip n) (subset_univ _)
  have hE_bound : ∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ,
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v n) (v n) ≤
        (1 + δ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u +
          (1 + δ⁻¹) * (1 / ((n : ℝ) + 1)) ^ 2 := fun {δ} hδ n ↦ by
    have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ
      (hv_supp n) (hv_lip n)
    have hdiff_dom := mem_nonlocalEuclideanDirichletDomain_sub hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hv_dom hu
    have hint_v : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      simpa [univ_prod_univ, integrableOn_univ] using hv_dom.2
    have hint_u : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      simpa [univ_prod_univ, integrableOn_univ] using hu.2
    have hint_d : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((v n q.1 - u q.1) - (v n q.2 - u q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (volume.prod volume) := by
      simpa [univ_prod_univ, integrableOn_univ] using hdiff_dom.2
    have hE_v : nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v n) (v n) =
        ∫ q, (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hv_dom]; simp
    have hE_u : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u =
        ∫ q, (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hu]; simp
    have hE_d : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ v n x - u x) (fun x ↦ v n x - u x) =
        ∫ q, ((v n q.1 - u q.1) - (v n q.2 - u q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hdiff_dom]; simp
    have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (v n q.1 - v n q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
          (1 + δ) * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
          (1 + δ⁻¹) * (((v n q.1 - u q.1) - (v n q.2 - u q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2) := fun q ↦ by
      have hJ := stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff q.1 q.2
      set a := u q.1 - u q.2
      set b := (v n q.1 - u q.1) - (v n q.2 - u q.2)
      have hab : v n q.1 - v n q.2 = a + b := by dsimp only [a, b]; ring
      have hsq_le : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
        have hmul : 0 ≤ (δ * a - b) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg hmul hδ.le
        have hid : (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
          field_simp [hδ.ne']; ring
        linarith
      rw [hab]
      nlinarith [mul_le_mul_of_nonneg_right hsq_le hJ]
    have hint_le := integral_mono hint_v ((hint_u.const_mul (1 + δ)).add
      (hint_d.const_mul (1 + δ⁻¹))) hpt
    dsimp only [Pi.add_apply] at hint_le
    rw [integral_add (hint_u.const_mul (1 + δ)) (hint_d.const_mul (1 + δ⁻¹)),
      integral_const_mul, integral_const_mul, ← hE_v, ← hE_u, ← hE_d] at hint_le
    have h1d : 0 < 1 + δ⁻¹ := by positivity
    linarith [mul_lt_mul_of_pos_left (hv_E n) h1d]
  have hstep_δ : ∀ {δ : ℝ}, 0 < δ →
      hu_Lp.toLp u ∈ semigroupFormDom S ∧
        semigroupForm S (hu_Lp.toLp u) ≤
          (1 / 2 : ℝ) * ((1 + δ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u + δ) :=
    fun {δ} hδ ↦ by
      have htend : Tendsto (fun n : ℕ ↦ (1 + δ⁻¹) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (1 + δ⁻¹)
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
      have hshift_lim : Tendsto (fun n : ℕ ↦ V (n + N)) atTop (nhds (hu_Lp.toLp u)) :=
        hV_lim.comp (tendsto_add_atTop_nat N)
      refine semigroupForm_le_liminf hshift_lim (fun n ↦ (hV_form (n + N)).1) (fun n ↦ ?_)
      rw [(hV_form (n + N)).2]
      have hb := hE_bound hδ (n + N)
      have hlt := hN (n + N) (Nat.le_add_left N n)
      linarith
  refine ⟨(hstep_δ zero_lt_one).1, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set E0 := nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u
  have hE0 : 0 ≤ E0 := nonlocalEuclideanDirichletForm_self_nonneg
    hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff Set.univ u
  set δ : ℝ := ε / (E0 + 1)
  have hδ : 0 < δ := by positivity
  have hle := (hstep_δ hδ).2
  have hδ_mul : δ * (E0 + 1) = ε := div_mul_cancel₀ ε (by linarith)
  linarith

/-- Exact whole-space domain characterization: `u ∈ semigroupFormDom` on `Set.univ` iff its
measurable representative lies in `nonlocalEuclideanDirichletDomain β α ψ κ Set.univ`. -/
theorem semigroupFormDom_ambient_iff (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v)
    (hv_ae : v =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ)) :
    u ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) ↔
      v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  constructor
  · intro hu
    exact (half_dirichletForm_le_semigroupForm_ambient hsys hu hv_meas hv_ae).1
  · intro hv
    have hu_Lp : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
      simpa [Measure.restrict_univ] using Lp.memLp u
    have hv_Lp : MemLp v 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [Measure.restrict_univ]
      exact hu_Lp.ae_eq hv_ae.symm
    have htoLp : hv_Lp.toLp v = u := by
      ext1
      have h1 : (hv_Lp.toLp v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v := by
        simpa [Measure.restrict_univ] using hv_Lp.coeFn_toLp
      simpa [Measure.restrict_univ] using h1.trans hv_ae
    rw [← htoLp]
    exact (semigroupForm_ambient_le_half_dirichletForm hsys hv_Lp hv).1

/-- Exact whole-space quadratic form identification: on `Set.univ`,
`semigroupForm u = (1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v`
for any `u ∈ semigroupFormDom` and measurable representative `v =ᵐ u`. -/
theorem semigroupForm_ambient_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : u ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v)
    (hv_ae : v =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ)) :
    semigroupForm (killedSemigroup hsys isOpen_univ) u =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v v := by
  obtain ⟨hv_dom, hlow⟩ := half_dirichletForm_le_semigroupForm_ambient hsys hu hv_meas hv_ae
  have hu_Lp : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa [Measure.restrict_univ] using Lp.memLp u
  have hv_Lp : MemLp v 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [Measure.restrict_univ]
    exact hu_Lp.ae_eq hv_ae.symm
  have htoLp : hv_Lp.toLp v = u := by
    ext1
    have h1 : (hv_Lp.toLp v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v := by
      simpa [Measure.restrict_univ] using hv_Lp.coeFn_toLp
    simpa [Measure.restrict_univ] using h1.trans hv_ae
  have hup := (semigroupForm_ambient_le_half_dirichletForm hsys hv_Lp hv_dom).2
  rw [htoLp] at hup
  exact le_antisymm hup hlow

/-- Exact whole-space bilinear form identification: on `Set.univ`,
`semigroupFormBilin u₁ u₂ = (1 / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂`
for any `u₁, u₂ ∈ semigroupFormDom` and measurable representatives `v₁ =ᵐ u₁`, `v₂ =ᵐ u₂`. -/
theorem semigroupFormBilin_ambient_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {u₁ u₂ : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hu₁ : u₁ ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ))
    (hu₂ : u₂ ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ))
    {v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    (hv₁_ae : v₁ =ᵐ[volume] (u₁ : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv₂_ae : v₂ =ᵐ[volume] (u₂ : EuclideanSpace ℝ (Fin d) → ℝ)) :
    semigroupFormBilin (killedSemigroup hsys isOpen_univ) u₁ u₂ =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂ := by
  have hv₁_dom := (semigroupFormDom_ambient_iff hsys hv₁_meas hv₁_ae).mp hu₁
  have hv₂_dom := (semigroupFormDom_ambient_iff hsys hv₂_meas hv₂_ae).mp hu₂
  have hadd_ae : (fun x ↦ v₁ x + v₂ x) =ᵐ[volume]
      ((u₁ + u₂ : _) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hv₁_ae, hv₂_ae,
      (by simpa [Measure.restrict_univ] using Lp.coeFn_add u₁ u₂ :
        ((u₁ + u₂ : _) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (u₁ : EuclideanSpace ℝ (Fin d) → ℝ) + (u₂ : EuclideanSpace ℝ (Fin d) → ℝ))]
      with x h1 h2 ha
    simp only [Pi.add_apply] at ha
    rw [ha, h1, h2]
  have hsub_ae : (fun x ↦ v₁ x - v₂ x) =ᵐ[volume]
      ((u₁ - u₂ : _) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hv₁_ae, hv₂_ae,
      (by simpa [Measure.restrict_univ] using Lp.coeFn_sub u₁ u₂ :
        ((u₁ - u₂ : _) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (u₁ : EuclideanSpace ℝ (Fin d) → ℝ) - (u₂ : EuclideanSpace ℝ (Fin d) → ℝ))]
      with x h1 h2 hs
    simp only [Pi.sub_apply] at hs
    rw [hs, h1, h2]
  have hQ_add := semigroupForm_ambient_eq hsys (semigroupFormDom_add hu₁ hu₂)
    (hv₁_meas.add hv₂_meas) hadd_ae
  have hQ_sub := semigroupForm_ambient_eq hsys (semigroupFormDom_sub hu₁ hu₂)
    (hv₁_meas.sub hv₂_meas) hsub_ae
  have hadd_dom := mem_nonlocalEuclideanDirichletDomain_add hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff hv₁_dom hv₂_dom
  have hsub_dom := mem_nonlocalEuclideanDirichletDomain_sub hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff hv₁_dom hv₂_dom
  have hint_add : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((v₁ q.1 + v₂ q.1) - (v₁ q.2 + v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by simpa [univ_prod_univ, integrableOn_univ] using hadd_dom.2
  have hint_sub : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((v₁ q.1 - v₂ q.1) - (v₁ q.2 - v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by simpa [univ_prod_univ, integrableOn_univ] using hsub_dom.2
  have hE_add : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ v₁ x + v₂ x) (fun x ↦ v₁ x + v₂ x) =
      ∫ q, ((v₁ q.1 + v₂ q.1) - (v₁ q.2 + v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hadd_dom]; simp
  have hE_sub : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ v₁ x - v₂ x) (fun x ↦ v₁ x - v₂ x) =
      ∫ q, ((v₁ q.1 - v₂ q.1) - (v₁ q.2 - v₂ q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hsub_dom]; simp
  have hE_bi : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂ =
      ∫ q, (v₁ q.1 - v₁ q.2) * (v₂ q.1 - v₂ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hv₁_dom hv₂_dom]; simp
  have hpol : nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v₁ + v₂) (v₁ + v₂) -
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v₁ - v₂) (v₁ - v₂) =
      4 * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂ := by
    change nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ v₁ x + v₂ x) (fun x ↦ v₁ x + v₂ x) -
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ v₁ x - v₂ x) (fun x ↦ v₁ x - v₂ x) =
      4 * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₁ v₂
    rw [hE_add, hE_sub, hE_bi, ← integral_sub hint_add hint_sub, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; ring
  rw [semigroupFormBilin_def, hQ_add, hQ_sub]
  linarith

end WholeSpaceIdentification

end ProbabilityTheory
