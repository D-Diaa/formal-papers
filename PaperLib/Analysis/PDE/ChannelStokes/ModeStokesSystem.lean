module

public import PaperLib.Analysis.PDE.ChannelStokes.ModeStokesEstimate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform-in-Frequency 1D Fourier-Mode Channel Stokes Solver

This module establishes existence and uniqueness of strong solutions to the 1D Fourier-mode
channel Stokes system
$$
  -v_1'' + \xi^2 v_1 + i \xi q = F_1, \qquad
  -v_2'' + \xi^2 v_2 + q' = F_2, \qquad
  i \xi v_1 + v_2' = h
$$
with no-slip boundary conditions $v_1(a) = v_1(b) = v_2(a) = v_2(b) = 0$ for forcing data
$F_1, F_2 \in L^2(a, b; \mathbb{C})$ and sharp divergence data $h \in H^1(a, b; \mathbb{C})$
satisfying the compatibility condition $\int_a^b h(y)\,dy = 0$.

The core solver is first proved on the canonical channel cross-section `(-1, 1)` against
`TauCeti.PDE.ChannelStokes.IsModeStokesSol`, and then transferred by affine rescaling to an
arbitrary bounded open interval `(a, b)` (`a < b`) via `IsModeStokesSolOn`.

## Main declarations

* Canonical interval `(-1, 1)`: `existsUnique_modeStokesSol_zero`,
  `existsUnique_modeStokesSol_ne_zero`, `existsUnique_modeStokesSol`.
* General bounded interval `(a, b)`: `IsModeStokesSolOn`, `isModeStokesSolOn_def`,
  `isModeStokesSolOn_iff`, `isModeStokesSolOn_neg_one_one_iff`,
  `existsUnique_modeStokesSolOn_zero`, `existsUnique_modeStokesSolOn_ne_zero`,
  `existsUnique_modeStokesSolOn`.
-/

public section

namespace PaperLib.Analysis.PDE.ChannelStokes

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology InnerProductSpace
open TauCeti.PDE.ChannelStokes

/-! ### Private Sobolev extension, integral, and affine-transport helpers -/

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev O1 : Set ℝ := Set.Ioo (-1 : ℝ) 1

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma uniqueDiffOn_I1 : UniqueDiffOn ℝ I1 := uniqueDiffOn_Icc (by norm_num)

private lemma derivWithin_Icc_eq_deriv_of_mem {a b : ℝ} {u : ℝ → ℂ} {y : ℝ}
    (hy : y ∈ Set.Ioo a b) :
    derivWithin u (Set.Icc a b) y = deriv u y :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_Icc_eq_deriv2_of_mem {a b : ℝ} {u : ℝ → ℂ} {y : ℝ}
    (hy : y ∈ Set.Ioo a b) :
    deriv (derivWithin u (Set.Icc a b)) y = deriv (deriv u) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦
      derivWithin_Icc_eq_deriv_of_mem ht

private lemma derivWithin_I1_eq_deriv_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin u I1 y = deriv u y :=
  derivWithin_Icc_eq_deriv_of_mem hy

private lemma deriv_derivWithin_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin u I1) y = deriv (deriv u) y :=
  deriv_derivWithin_Icc_eq_deriv2_of_mem hy

private lemma deriv2Within_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin (derivWithin u I1) I1 y = deriv (deriv u) y := by
  rw [derivWithin_I1_eq_deriv_of_mem hy, deriv_derivWithin_I1_eq_deriv2_of_mem hy]

private lemma deriv3Within_I1_eq_deriv3_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin (derivWithin u I1) I1) y = deriv (deriv (deriv u)) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦
      deriv2Within_I1_eq_deriv2_of_mem ht

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ O1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[volume.restrict O1] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one hf hg.star

private lemma isInH1Interval_congr_on_Icc {a b : ℝ} {u v : ℝ → ℂ} (huv : EqOn u v (Set.Icc a b))
    (hu : TauCeti.IsInH1Interval a b u) : TauCeti.IsInH1Interval a b v := by
  obtain ⟨hcu, u', hwd, hlp⟩ := TauCeti.isInH1Interval_iff.1 hu
  refine TauCeti.isInH1Interval_iff.2 ⟨hcu.congr huv.symm, u', hwd.congr_ae ?_, hlp⟩
  change u =ᵐ[volume.restrict (Set.Ioo a b)] v
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ hy ↦ huv (Ioo_subset_Icc_self hy)

private lemma isInH1Interval_congr_on_I1 {u v : ℝ → ℂ} (huv : EqOn u v I1)
    (hu : TauCeti.IsInH1Interval (-1) 1 u) : TauCeti.IsInH1Interval (-1) 1 v :=
  isInH1Interval_congr_on_Icc huv hu

private lemma deriv_eq_of_eqOn_I1 {u v : ℝ → ℂ} (huv : EqOn u v I1) :
    deriv u =ᵐ[volume.restrict O1] deriv v := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ huv (Ioo_subset_Icc_self ht)

private lemma h2_primitive_of_h1 {h : ℝ → ℂ}
    (hh : TauCeti.IsInH1Interval (-1) 1 h) (hh_int : ∫ y in (-1 : ℝ)..1, h y = 0) :
    ∃ H : ℝ → ℂ, IsInH2Interval H ∧ H (-1) = 0 ∧ H 1 = 0 ∧
      (∀ y, y ∉ I1 → H y = 0) ∧
      deriv H =ᵐ[volume.restrict O1] h ∧
      deriv (deriv H) =ᵐ[volume.restrict O1] deriv h := by
  classical
  let p : ℝ → ℂ := fun y ↦ ∫ s in (-1 : ℝ)..y, h s
  let H : ℝ → ℂ := fun y ↦ if y ∈ I1 then p y else 0
  have hp_h1 : TauCeti.IsInH1Interval (-1) 1 p ∧ deriv p =ᵐ[volume.restrict O1] h :=
    isInH1Interval_integral_left hh.isInL2Interval
  have heq : EqOn p H I1 := fun y hy ↦ by simp only [H, hy, ↓reduceIte]
  have hH_h1 : TauCeti.IsInH1Interval (-1) 1 H := isInH1Interval_congr_on_I1 heq hp_h1.1
  have hdH_ae : h =ᵐ[volume.restrict O1] deriv H :=
    (hp_h1.2.symm.trans (deriv_eq_of_eqOn_I1 heq))
  obtain ⟨hH2, hdw_eq⟩ := isInH2Interval_of_deriv_ae_eq hH_h1 hh hdH_ae
  have hddH_ae : deriv (deriv H) =ᵐ[volume.restrict O1] deriv h := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ by
      rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ hdw_eq (Ioo_subset_Icc_self ht)
  exact ⟨H, hH2,
    by simp only [H, show (-1 : ℝ) ∈ I1 from ⟨le_rfl, neg_one_le_one⟩, ↓reduceIte, p,
      intervalIntegral.integral_same],
    by simp only [H, show (1 : ℝ) ∈ I1 from ⟨neg_one_le_one, le_rfl⟩, ↓reduceIte, p, hh_int],
    fun y hy ↦ by simp only [H, hy, ↓reduceIte],
    hdH_ae.symm, hddH_ae⟩

private lemma deriv2_eq_deriv_derivWithin_Ioo {u : ℝ → ℂ} :
    deriv (deriv u) =ᵐ[volume.restrict O1] deriv (derivWithin u I1) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ (deriv_derivWithin_I1_eq_deriv2_of_mem hy).symm

private lemma deriv3_eq_deriv_deriv2Within_Ioo {u : ℝ → ℂ} :
    deriv (deriv (deriv u)) =ᵐ[volume.restrict O1] deriv (derivWithin (derivWithin u I1) I1) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ (deriv3Within_I1_eq_deriv3_of_mem hy).symm

/-! ### Existence and uniqueness on `(-1, 1)` for `ξ = 0`, `ξ ≠ 0`, and general `ξ : ℝ` -/

section ExistenceAndUniqueness

/-- Existence and uniqueness on `[-1, 1]` of the 1D Fourier-mode channel Stokes solution at `ξ = 0`
for `F₁, F₂ ∈ L²(-1, 1; ℂ)` and zero-mean `h ∈ H¹(-1, 1; ℂ)`, with zero-mean pressure
normalization `∫_{-1}^1 q = 0`. -/
theorem existsUnique_modeStokesSol_zero {F₁ F₂ h : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂)
    (hh : TauCeti.IsInH1Interval (-1) 1 h) (hh_int : ∫ y in (-1 : ℝ)..1, h y = 0) :
    ∃ v₁ v₂ q : ℝ → ℂ, IsModeStokesSol 0 F₁ F₂ h v₁ v₂ q ∧
      ∫ y in (-1 : ℝ)..1, q y = 0 ∧
      (∀ y, y ∉ Set.Icc (-1 : ℝ) 1 → v₁ y = 0 ∧ v₂ y = 0 ∧ q y = 0) ∧
      (∀ v₁' v₂' q' : ℝ → ℂ, IsModeStokesSol 0 F₁ F₂ h v₁' v₂' q' →
        ∫ y in (-1 : ℝ)..1, q' y = 0 →
        EqOn v₁' v₁ (Set.Icc (-1 : ℝ) 1) ∧ EqOn v₂' v₂ (Set.Icc (-1 : ℝ) 1) ∧
          EqOn q' q (Set.Icc (-1 : ℝ) 1)) := by
  classical
  obtain ⟨v₁, hv₁, hv₁0, hv₁1, hv₁_out, hpde₁, _, _⟩ := existsUnique_helmholtz_dirichlet 0 hF₁
  obtain ⟨H, hH2, hH_neg1, hH_1, hH_out, hdH_ae, hddH_ae⟩ := h2_primitive_of_h1 hh hh_int
  let g : ℝ → ℂ := fun y ↦ F₂ y + deriv h y
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g :=
    hF₂.add (TauCeti.isInL2Interval_iff.2 hh.memLp_deriv)
  obtain ⟨hp_h1, hp_deriv⟩ := isInH1Interval_integral_left hg_l2
  let c : ℂ := (1 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, (∫ s in (-1 : ℝ)..y, g s)
  let q : ℝ → ℂ := fun y ↦ if y ∈ I1 then (∫ s in (-1 : ℝ)..y, g s) - c else 0
  have hq_congr : EqOn (fun y ↦ (∫ s in (-1 : ℝ)..y, g s) - c) q I1 := fun y hy ↦ by
    simp only [q, hy, ↓reduceIte]
  have hq_h1 : TauCeti.IsInH1Interval (-1) 1 q :=
    isInH1Interval_congr_on_I1 hq_congr (hp_h1.sub (TauCeti.isInH1Interval_const (-1) 1 c))
  have hdq_ae : deriv q =ᵐ[volume.restrict O1] g := by
    have hd1 : deriv (fun y ↦ (∫ s in (-1 : ℝ)..y, g s) - c) =ᵐ[volume.restrict O1]
        deriv (fun y ↦ ∫ s in (-1 : ℝ)..y, g s) := by
      filter_upwards [deriv_sub_ae_on_Ioo hp_h1 (TauCeti.isInH1Interval_const (-1) 1 c)] with y hy
      rw [show (fun y ↦ (∫ s in (-1 : ℝ)..y, g s) - c) =
        (fun y ↦ ∫ s in (-1 : ℝ)..y, g s) - (fun _ ↦ c) from rfl, hy, Pi.sub_apply, deriv_const,
        sub_zero]
    exact (deriv_eq_of_eqOn_I1 hq_congr).symm.trans (hd1.trans hp_deriv)
  have hq_mean : ∫ y in (-1 : ℝ)..1, q y = 0 := by
    rw [intervalIntegral_congr_Ioo fun y hy ↦ (hq_congr (Ioo_subset_Icc_self hy)).symm,
      intervalIntegral.integral_sub (hp_h1.isInL2Interval.intervalIntegrable neg_one_le_one)
        intervalIntegrable_const,
      intervalIntegral.integral_const,
      show (1 - (-1 : ℝ)) • c = (2 : ℂ) * c from by rw [Complex.real_smul]; norm_num]
    simp only [c]; ring
  have hsol : IsModeStokesSol 0 F₁ F₂ h v₁ H q := by
    refine ⟨hv₁, hv₁0, hv₁1, hH2, hH_neg1, hH_1, hq_h1, ?_, ?_, ?_⟩
    · filter_upwards [hpde₁] with y hy; simpa using hy
    · filter_upwards [hddH_ae, hdq_ae] with y hyH hyq
      rw [hyH, hyq]
      simp only [g, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul]
      ring
    · filter_upwards [hdH_ae] with y hy; simp [hy]
  refine ⟨v₁, H, q, hsol, hq_mean,
    fun y hy ↦ ⟨hv₁_out y hy, hH_out y hy, ite_eq_right_iff.2 fun hmem ↦ absurd hmem hy⟩, ?_⟩
  intro v₁' v₂' q' hsol' hq'_mean
  exact modeStokesSol_unique_zero hsol' hsol hq'_mean hq_mean

/-- Existence and uniqueness on `[-1, 1]` of the 1D Fourier-mode channel Stokes solution for
`ξ ≠ 0`, `F₁, F₂ ∈ L²(-1, 1; ℂ)`, and zero-mean `h ∈ H¹(-1, 1; ℂ)`. -/
theorem existsUnique_modeStokesSol_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) {F₁ F₂ h : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂)
    (hh : TauCeti.IsInH1Interval (-1) 1 h) (hh_int : ∫ y in (-1 : ℝ)..1, h y = 0) :
    ∃ v₁ v₂ q : ℝ → ℂ, IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q ∧
      (∀ y, y ∉ Set.Icc (-1 : ℝ) 1 → v₁ y = 0 ∧ v₂ y = 0 ∧ q y = 0) ∧
      (∀ v₁' v₂' q' : ℝ → ℂ, IsModeStokesSol ξ F₁ F₂ h v₁' v₂' q' →
        EqOn v₁' v₁ (Set.Icc (-1 : ℝ) 1) ∧ EqOn v₂' v₂ (Set.Icc (-1 : ℝ) 1) ∧
          EqOn q' q (Set.Icc (-1 : ℝ) 1)) := by
  classical
  obtain ⟨H, hH2, hH_neg1, hH_1, hH_out, hdH_ae, hddH_ae⟩ := h2_primitive_of_h1 hh hh_int
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ
  let f₀ : ℝ → ℂ := fun y ↦ (ξ : ℂ) ^ 2 * F₂ y - (ξ : ℂ) ^ 4 * H y
  have hf₀_l2 : TauCeti.IsInL2Interval (-1) 1 f₀ :=
    (hF₂.const_smul ((ξ : ℂ) ^ 2)).sub (hH2.1.isInL2Interval.const_smul ((ξ : ℂ) ^ 4))
  let f₁ : ℝ → ℂ := fun y ↦ Complex.I * (ξ : ℂ) * F₁ y + (ξ : ℂ) ^ 2 * h y
  have hf₁_l2 : TauCeti.IsInL2Interval (-1) 1 f₁ :=
    (hF₁.const_smul (Complex.I * (ξ : ℂ))).add (hh.isInL2Interval.const_smul ((ξ : ℂ) ^ 2))
  let ℓ : HMinusOneComplex := l2ToHMinusOne f₀ hf₀_l2 + derivL2ToHMinusOne f₁ hf₁_l2
  obtain ⟨w, ⟨hw_h3, hw_weak⟩, _⟩ := existsUnique_clamped_biharmonic ξ ℓ
  let v₂ : ℝ → ℂ := fun y ↦ w.1 y + H y
  have hv₂_h2 : IsInH2Interval v₂ := w.2.isInH2Interval.add hH2
  have hv₂_0 : v₂ (-1) = 0 := by simp [v₂, w.2.isInH1ZeroInterval.left_eq_zero, hH_neg1]
  have hv₂_1 : v₂ 1 = 0 := by simp [v₂, w.2.isInH1ZeroInterval.right_eq_zero, hH_1]
  have hdv₂_eq : EqOn (derivWithin v₂ I1) (derivWithin w.1 I1 + derivWithin H I1) I1 :=
    fun t ht ↦ ((w.2.isInH2Interval.hasDerivWithinAt ht).add
      (hH2.hasDerivWithinAt ht)).derivWithin (uniqueDiffOn_I1 t ht)
  have hdv2_ae : deriv v₂ =ᵐ[volume.restrict O1] fun y ↦ deriv w.1 y + h y := by
    filter_upwards [deriv_add_ae_on_Ioo w.2.isInH2Interval.1 hH2.1, hdH_ae]
      with y hy1 hy2
    change deriv (w.1 + H) y = _; rw [hy1, Pi.add_apply, hy2]
  have hddv₂_ae : deriv (deriv v₂) =ᵐ[volume.restrict O1]
      fun y ↦ deriv (deriv w.1) y + deriv h y := by
    have hd1 : deriv (derivWithin v₂ I1) =ᵐ[volume.restrict O1]
        deriv (derivWithin w.1 I1) + deriv (derivWithin H I1) :=
      (deriv_eq_of_eqOn_I1 hdv₂_eq).trans (deriv_add_ae_on_Ioo w.2.isInH2Interval.2 hH2.2)
    filter_upwards [deriv2_eq_deriv_derivWithin_Ioo, hd1,
      deriv2_eq_deriv_derivWithin_Ioo (u := w.1),
      deriv2_eq_deriv_derivWithin_Ioo (u := H), hddH_ae] with y h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, ← h3, ← h4, h5]
  let v₁_raw : ℝ → ℂ := fun y ↦ -(Complex.I * (ξ : ℂ))⁻¹ * derivWithin w.1 I1 y
  let v₁ : ℝ → ℂ := fun y ↦ if y ∈ I1 then v₁_raw y else 0
  have hv₁_congr : EqOn v₁_raw v₁ I1 := fun y hy ↦ by simp only [v₁, hy, ↓reduceIte]
  have hv₁_raw_h2 : IsInH2Interval v₁_raw :=
    ⟨w.2.isInH2Interval.2.const_smul (-(Complex.I * (ξ : ℂ))⁻¹), by
      have hcongr : EqOn (derivWithin v₁_raw I1)
          (-(Complex.I * (ξ : ℂ))⁻¹ • derivWithin (derivWithin w.1 I1) I1) I1 := fun t ht ↦
        ((hw_h3.1.isInH2Interval_derivWithin.hasDerivWithinAt ht).const_smul
          (-(Complex.I * (ξ : ℂ))⁻¹)).derivWithin (uniqueDiffOn_I1 t ht)
      exact isInH1Interval_congr_on_I1 hcongr.symm
        (hw_h3.1.2.const_smul (-(Complex.I * (ξ : ℂ))⁻¹))⟩
  have hv₁_h2 : IsInH2Interval v₁ := hv₁_raw_h2.congr_on_Icc hv₁_congr
  have hv₁_0 : v₁ (-1) = 0 := by
    simp only [v₁, show (-1 : ℝ) ∈ I1 from ⟨le_rfl, neg_one_le_one⟩, ↓reduceIte, v₁_raw,
      w.2.isInH1ZeroInterval_derivWithin.left_eq_zero, mul_zero]
  have hv₁_1 : v₁ 1 = 0 := by
    simp only [v₁, show (1 : ℝ) ∈ I1 from ⟨neg_one_le_one, le_rfl⟩, ↓reduceIte, v₁_raw,
      w.2.isInH1ZeroInterval_derivWithin.right_eq_zero, mul_zero]
  have hdv₁_ae : deriv v₁ =ᵐ[volume.restrict O1]
      fun y ↦ -(Complex.I * (ξ : ℂ))⁻¹ * deriv (deriv w.1) y := by
    have h1 := (deriv_eq_of_eqOn_I1 hv₁_congr).symm.trans
      (deriv_smul_ae_on_Ioo (-(Complex.I * (ξ : ℂ))⁻¹) w.2.isInH2Interval.2)
    filter_upwards [h1, deriv2_eq_deriv_derivWithin_Ioo (u := w.1)] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, ← hy2]
  have hddv₁_ae : deriv (deriv v₁) =ᵐ[volume.restrict O1]
      fun y ↦ -(Complex.I * (ξ : ℂ))⁻¹ * deriv (deriv (deriv w.1)) y := by
    have hcongr_in : EqOn (derivWithin v₁ I1) (derivWithin v₁_raw I1) I1 := fun t ht ↦
      derivWithin_congr hv₁_congr.symm (hv₁_congr ht).symm
    have hcongr2 : EqOn (derivWithin v₁_raw I1)
        (-(Complex.I * (ξ : ℂ))⁻¹ • derivWithin (derivWithin w.1 I1) I1) I1 := fun t ht ↦
      ((hw_h3.1.isInH2Interval_derivWithin.hasDerivWithinAt ht).const_smul
        (-(Complex.I * (ξ : ℂ))⁻¹)).derivWithin (uniqueDiffOn_I1 t ht)
    have hd := (deriv_eq_of_eqOn_I1 (hcongr_in.trans hcongr2)).trans
      (deriv_smul_ae_on_Ioo (-(Complex.I * (ξ : ℂ))⁻¹) hw_h3.1.2)
    filter_upwards [deriv2_eq_deriv_derivWithin_Ioo (u := v₁), hd,
      deriv3_eq_deriv_deriv2Within_Ioo (u := w.1)] with y h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, ← h3]
  let B : ℝ → ℂ := fun y ↦ (ξ : ℂ) ^ 2 * (-deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y - F₂ y)
  have hB_l2 : TauCeti.IsInL2Interval (-1) 1 B :=
    ((hv₂_h2.isInL2Interval_deriv2.neg.add
      (hv₂_h2.1.isInL2Interval.const_smul ((ξ : ℂ) ^ 2))).sub hF₂).const_smul ((ξ : ℂ) ^ 2)
  obtain ⟨hprimB_h1, hprimB_deriv⟩ := isInH1Interval_integral_left hB_l2
  let primB : ℝ → ℂ := fun y ↦ ∫ s in (-1 : ℝ)..y, B s
  let U : ℝ → ℂ := fun y ↦ -deriv (deriv (deriv w.1)) y + (ξ : ℂ) ^ 2 * deriv w.1 y +
    Complex.I * (ξ : ℂ) * F₁ y - primB y
  have hU_l2 : TauCeti.IsInL2Interval (-1) 1 U :=
    (((TauCeti.isInL2Interval_iff.2 hw_h3.1.2.memLp_deriv).congr_ae
      deriv3_eq_deriv_deriv2Within_Ioo.symm).neg.add
      ((TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv).const_smul
        ((ξ : ℂ) ^ 2))).add (hF₁.const_smul (Complex.I * (ξ : ℂ))) |>.sub
      hprimB_h1.isInL2Interval
  obtain ⟨hprimU_h1, hprimU_deriv⟩ := isInH1Interval_integral_left hU_l2
  let primU : ℝ → ℂ := fun y ↦ ∫ s in (-1 : ℝ)..y, U s
  have hprimU_orth : ∀ φ : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1, primU y * deriv (deriv φ.1) y = 0 := fun φ ↦ by
    have hibpU : ∫ y in (-1 : ℝ)..1, primU y * deriv (deriv φ.1) y =
        -∫ y in (-1 : ℝ)..1, U y * deriv φ.1 y := by
      have h1 := integral_deriv_mul_of_h1Zero hprimU_h1 φ.2.isInH1ZeroInterval_derivWithin
      have hae : (fun y ↦ deriv primU y * derivWithin φ.1 I1 y) =ᵐ[volume.restrict O1]
          fun y ↦ U y * deriv φ.1 y := by
        filter_upwards [hprimU_deriv,
          (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
          with y hy hyO
        rw [hy, derivWithin_I1_eq_deriv_of_mem hyO]
      have hL : ∫ y in (-1 : ℝ)..1, primU y * deriv (derivWithin φ.1 I1) y =
          ∫ y in (-1 : ℝ)..1, primU y * deriv (deriv φ.1) y :=
        intervalIntegral_congr_Ioo fun y hy ↦ by rw [deriv_derivWithin_I1_eq_deriv2_of_mem hy]
      rw [intervalIntegral_congr_ae_Ioo hae, hL] at h1
      linear_combination h1
    have hweak := hw_weak φ
    have hℓ_val : ℓ (h2ZeroToH1ZeroL φ) =
        ∫ y in (-1 : ℝ)..1, (f₀ y * φ.1 y - f₁ y * deriv φ.1 y) := by
      change l2ToHMinusOne f₀ hf₀_l2 (h2ZeroToH1ZeroL φ) +
        derivL2ToHMinusOne f₁ hf₁_l2 (h2ZeroToH1ZeroL φ) = _
      rw [l2ToHMinusOne_apply, derivL2ToHMinusOne_apply, h2ZeroToH1ZeroL_apply_val,
        ← sub_eq_add_neg, intervalIntegral.integral_sub
          (intervalIntegrable_mul_of_isInL2 hf₀_l2
            φ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval)
          (intervalIntegrable_mul_of_isInL2 hf₁_l2
            (TauCeti.isInL2Interval_iff.2 φ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv))]
    have hibp_w3 : ∫ y in (-1 : ℝ)..1, deriv (deriv w.1) y * deriv (deriv φ.1) y =
        -∫ y in (-1 : ℝ)..1, deriv (deriv (deriv w.1)) y * deriv φ.1 y := by
      have h1 := integral_deriv3_mul_of_h1Zero hw_h3.1 φ.2.isInH1ZeroInterval_derivWithin
      have haeL : (fun y ↦ deriv (deriv (deriv w.1)) y * derivWithin φ.1 I1 y)
          =ᵐ[volume.restrict O1] fun y ↦ deriv (deriv (deriv w.1)) y * deriv φ.1 y := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ by rw [derivWithin_I1_eq_deriv_of_mem hy]
      have haeR : (fun y ↦ deriv (deriv w.1) y * deriv (derivWithin φ.1 I1) y)
          =ᵐ[volume.restrict O1] fun y ↦ deriv (deriv w.1) y * deriv (deriv φ.1) y := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ by rw [deriv_derivWithin_I1_eq_deriv2_of_mem hy]
      rw [intervalIntegral_congr_ae_Ioo haeL, intervalIntegral_congr_ae_Ioo haeR] at h1
      linear_combination h1
    have hibp_B : ∫ y in (-1 : ℝ)..1, primB y * deriv φ.1 y =
        -∫ y in (-1 : ℝ)..1, B y * φ.1 y := by
      have h1 := integral_deriv_mul_of_h1Zero hprimB_h1 φ.2.isInH1ZeroInterval
      have hae : (fun y ↦ deriv primB y * φ.1 y) =ᵐ[volume.restrict O1] fun y ↦ B y * φ.1 y := by
        filter_upwards [hprimB_deriv] with y hy; rw [hy]
      rw [intervalIntegral_congr_ae_Ioo hae] at h1
      linear_combination h1
    have hibp_v2 : ∫ y in (-1 : ℝ)..1, deriv (deriv v₂) y * φ.1 y =
        -∫ y in (-1 : ℝ)..1, deriv v₂ y * deriv φ.1 y :=
      integral_deriv2_mul_of_h1Zero hv₂_h2 φ.2.isInH1ZeroInterval
    have hi_ddw := (TauCeti.isInL2Interval_iff.2 hw_h3.1.2.memLp_deriv).congr_ae
      deriv3_eq_deriv_deriv2Within_Ioo.symm
    have hi_dw := TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv
    have hi_dφ := TauCeti.isInL2Interval_iff.2 φ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv
    have hi_φ := φ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval
    have hU_split : ∫ y in (-1 : ℝ)..1, U y * deriv φ.1 y =
        -(∫ y in (-1 : ℝ)..1, deriv (deriv (deriv w.1)) y * deriv φ.1 y) +
        (ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, deriv w.1 y * deriv φ.1 y) +
        (∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * F₁ y * deriv φ.1 y) -
        ∫ y in (-1 : ℝ)..1, primB y * deriv φ.1 y := by
      have hae : (fun y ↦ U y * deriv φ.1 y) =ᵐ[volume.restrict O1]
          fun y ↦ -(deriv (deriv (deriv w.1)) y * deriv φ.1 y) +
            (ξ : ℂ) ^ 2 * (deriv w.1 y * deriv φ.1 y) +
            (Complex.I * (ξ : ℂ) * F₁ y * deriv φ.1 y) -
            primB y * deriv φ.1 y := Eventually.of_forall fun _ ↦ by simp only [U]; ring
      have t1 : IntervalIntegrable
          (fun y ↦ -(deriv (deriv (deriv w.1)) y * deriv φ.1 y)) volume (-1) 1 :=
        (intervalIntegrable_mul_of_isInL2 hi_ddw hi_dφ).neg
      have t2 : IntervalIntegrable
          (fun y ↦ (ξ : ℂ) ^ 2 * (deriv w.1 y * deriv φ.1 y)) volume (-1) 1 :=
        (intervalIntegrable_mul_of_isInL2 hi_dw hi_dφ).const_mul ((ξ : ℂ) ^ 2)
      have t3 : IntervalIntegrable
          (fun y ↦ Complex.I * (ξ : ℂ) * F₁ y * deriv φ.1 y) volume (-1) 1 := by
        simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
          intervalIntegrable_mul_of_isInL2 (hF₁.const_smul (Complex.I * (ξ : ℂ))) hi_dφ
      have t4 := intervalIntegrable_mul_of_isInL2 hprimB_h1.isInL2Interval hi_dφ
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub ((t1.add t2).add t3) t4,
        intervalIntegral.integral_add (t1.add t2) t3, intervalIntegral.integral_add t1 t2,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hB_split : ∫ y in (-1 : ℝ)..1, B y * φ.1 y =
        -(ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, deriv (deriv v₂) y * φ.1 y) +
        (ξ : ℂ) ^ 4 * (∫ y in (-1 : ℝ)..1, (w.1 y * φ.1 y + H y * φ.1 y)) -
        (ξ : ℂ) ^ 2 * ∫ y in (-1 : ℝ)..1, F₂ y * φ.1 y := by
      have hae : (fun y ↦ B y * φ.1 y) =ᵐ[volume.restrict O1]
          fun y ↦ -((ξ : ℂ) ^ 2 * (deriv (deriv v₂) y * φ.1 y)) +
            (ξ : ℂ) ^ 4 * (w.1 y * φ.1 y + H y * φ.1 y) -
            (ξ : ℂ) ^ 2 * (F₂ y * φ.1 y) := Eventually.of_forall fun _ ↦ by
        simp only [B, v₂]; ring
      have s1 : IntervalIntegrable
          (fun y ↦ -((ξ : ℂ) ^ 2 * (deriv (deriv v₂) y * φ.1 y))) volume (-1) 1 :=
        ((intervalIntegrable_mul_of_isInL2 hv₂_h2.isInL2Interval_deriv2
          hi_φ).const_mul ((ξ : ℂ) ^ 2)).neg
      have s2 : IntervalIntegrable
          (fun y ↦ (ξ : ℂ) ^ 4 * (w.1 y * φ.1 y + H y * φ.1 y)) volume (-1) 1 :=
        ((intervalIntegrable_mul_of_isInL2 w.2.isInH2Interval.1.isInL2Interval hi_φ).add
          (intervalIntegrable_mul_of_isInL2 hH2.1.isInL2Interval hi_φ)).const_mul
            ((ξ : ℂ) ^ 4)
      have s3 : IntervalIntegrable (fun y ↦ (ξ : ℂ) ^ 2 * (F₂ y * φ.1 y)) volume (-1) 1 :=
        (intervalIntegrable_mul_of_isInL2 hF₂ hi_φ).const_mul ((ξ : ℂ) ^ 2)
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub (s1.add s2) s3,
        intervalIntegral.integral_add s1 s2, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    have hdv2_int : ∫ y in (-1 : ℝ)..1, deriv v₂ y * deriv φ.1 y =
        (∫ y in (-1 : ℝ)..1, deriv w.1 y * deriv φ.1 y) +
        ∫ y in (-1 : ℝ)..1, h y * deriv φ.1 y := by
      have hae : (fun y ↦ deriv v₂ y * deriv φ.1 y) =ᵐ[volume.restrict O1]
          fun y ↦ deriv w.1 y * deriv φ.1 y + h y * deriv φ.1 y := by
        filter_upwards [hdv2_ae] with y hy; rw [hy]; ring
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_add
        (intervalIntegrable_mul_of_isInL2 hi_dw hi_dφ)
        (intervalIntegrable_mul_of_isInL2 hh.isInL2Interval hi_dφ)]
    have hw_lhs_split : ∫ y in (-1 : ℝ)..1, (deriv (deriv w.1) y * deriv (deriv φ.1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv w.1 y * deriv φ.1 y) + (ξ : ℂ) ^ 4 * (w.1 y * φ.1 y)) =
        (∫ y in (-1 : ℝ)..1, deriv (deriv w.1) y * deriv (deriv φ.1) y) +
        2 * (ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, deriv w.1 y * deriv φ.1 y) +
        (ξ : ℂ) ^ 4 * ∫ y in (-1 : ℝ)..1, w.1 y * φ.1 y := by
      have u1 := intervalIntegrable_mul_of_isInL2 w.2.isInH2Interval.isInL2Interval_deriv2
        φ.2.isInH2Interval.isInL2Interval_deriv2
      have u2 := (intervalIntegrable_mul_of_isInL2 hi_dw hi_dφ).const_mul (2 * (ξ : ℂ) ^ 2)
      have u3 := (intervalIntegrable_mul_of_isInL2
        w.2.isInH2Interval.1.isInL2Interval hi_φ).const_mul ((ξ : ℂ) ^ 4)
      rw [intervalIntegral.integral_add (u1.add u2) u3, intervalIntegral.integral_add u1 u2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hrhs_split : ∫ y in (-1 : ℝ)..1, (f₀ y * φ.1 y - f₁ y * deriv φ.1 y) =
        ((ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, F₂ y * φ.1 y) -
          (ξ : ℂ) ^ 4 * (∫ y in (-1 : ℝ)..1, H y * φ.1 y)) -
        ((∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * F₁ y * deriv φ.1 y) +
          (ξ : ℂ) ^ 2 * ∫ y in (-1 : ℝ)..1, h y * deriv φ.1 y) := by
      have hae0 : (fun y ↦ f₀ y * φ.1 y) = fun y ↦
          (ξ : ℂ) ^ 2 * (F₂ y * φ.1 y) - (ξ : ℂ) ^ 4 * (H y * φ.1 y) :=
        funext fun _ ↦ by simp only [f₀]; ring
      have hae1 : (fun y ↦ f₁ y * deriv φ.1 y) = fun y ↦
          Complex.I * (ξ : ℂ) * F₁ y * deriv φ.1 y + (ξ : ℂ) ^ 2 * (h y * deriv φ.1 y) :=
        funext fun _ ↦ by simp only [f₁]; ring
      have r1 : IntervalIntegrable
          (fun y ↦ Complex.I * (ξ : ℂ) * F₁ y * deriv φ.1 y) volume (-1) 1 := by
        simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
          intervalIntegrable_mul_of_isInL2 (hF₁.const_smul (Complex.I * (ξ : ℂ))) hi_dφ
      have r2 : IntervalIntegrable (fun y ↦ (ξ : ℂ) ^ 2 * (h y * deriv φ.1 y)) volume (-1) 1 :=
        (intervalIntegrable_mul_of_isInL2 hh.isInL2Interval hi_dφ).const_mul _
      rw [intervalIntegral.integral_sub (intervalIntegrable_mul_of_isInL2 hf₀_l2 hi_φ)
        (intervalIntegrable_mul_of_isInL2 hf₁_l2 hi_dφ), hae0, hae1,
        intervalIntegral.integral_sub ((intervalIntegrable_mul_of_isInL2 hF₂ hi_φ).const_mul _)
          ((intervalIntegrable_mul_of_isInL2 hH2.1.isInL2Interval hi_φ).const_mul _),
        intervalIntegral.integral_add r1 r2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hB_w : ∫ y in (-1 : ℝ)..1, (w.1 y * φ.1 y + H y * φ.1 y) =
        (∫ y in (-1 : ℝ)..1, w.1 y * φ.1 y) + ∫ y in (-1 : ℝ)..1, H y * φ.1 y :=
      intervalIntegral.integral_add
        (intervalIntegrable_mul_of_isInL2 w.2.isInH2Interval.1.isInL2Interval hi_φ)
        (intervalIntegrable_mul_of_isInL2 hH2.1.isInL2Interval hi_φ)
    rw [hibpU, hU_split, hibp_B, hB_split, hB_w, hibp_v2, hdv2_int]
    rw [hℓ_val, hw_lhs_split, hrhs_split] at hweak
    linear_combination -hweak + hibp_w3
  obtain ⟨c₀, c₁, hprimU_aff⟩ :=
    ae_eq_affine_of_orthogonal_h2Zero hprimU_h1.isInL2Interval hprimU_orth
  have hprimU_eqOn : EqOn primU (fun y ↦ c₀ + c₁ * (y : ℂ)) I1 := by
    refine Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ?_ hprimU_h1.continuousOn
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hU_const : U =ᵐ[volume.restrict O1] fun _ ↦ c₁ := by
    have hd_aff : ∀ y : ℝ, deriv (fun t : ℝ ↦ c₀ + c₁ * (t : ℂ)) y = c₁ := fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * (t : ℂ)) (c₁ * 1) y :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul
          c₁).const_add c₀
      simpa using h1.deriv
    have hloc := deriv_eq_of_eqOn_I1 hprimU_eqOn
    filter_upwards [hprimU_deriv, hloc] with y hy1 hy2
    rw [← hy1, hy2, hd_aff]
  let q_raw : ℝ → ℂ := fun y ↦ (primB y + c₁) / -((ξ : ℂ) ^ 2)
  let q : ℝ → ℂ := fun y ↦ if y ∈ I1 then q_raw y else 0
  have hq_congr : EqOn q_raw q I1 := fun y hy ↦ by simp only [q, hy, ↓reduceIte]
  have hq_raw_h1 : TauCeti.IsInH1Interval (-1) 1 q_raw := by
    have heq : q_raw = (-(ξ : ℂ) ^ 2)⁻¹ • (primB + fun _ ↦ c₁) := funext fun y ↦ by
      simp only [q_raw, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (hprimB_h1.add (TauCeti.isInH1Interval_const (-1) 1 c₁)).const_smul _
  have hq_h1 : TauCeti.IsInH1Interval (-1) 1 q := isInH1Interval_congr_on_I1 hq_congr hq_raw_h1
  have hdq_ae : deriv q =ᵐ[volume.restrict O1]
      fun y ↦ F₂ y + deriv (deriv v₂) y - (ξ : ℂ) ^ 2 * v₂ y := by
    have hq_d_raw : deriv q_raw =ᵐ[volume.restrict O1]
        fun y ↦ (-(ξ : ℂ) ^ 2)⁻¹ * B y := by
      have heq : q_raw = (-(ξ : ℂ) ^ 2)⁻¹ • (primB + fun _ ↦ c₁) := funext fun y ↦ by
        simp only [q_raw, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
      rw [heq]
      filter_upwards [deriv_smul_ae_on_Ioo (-(ξ : ℂ) ^ 2)⁻¹
        (hprimB_h1.add (TauCeti.isInH1Interval_const (-1) 1 c₁)),
        deriv_add_ae_on_Ioo hprimB_h1 (TauCeti.isInH1Interval_const (-1) 1 c₁),
        hprimB_deriv] with y hy1 hy2 hy3
      rw [hy1, Pi.smul_apply, smul_eq_mul, hy2, Pi.add_apply, deriv_const, add_zero, hy3]
    filter_upwards [(deriv_eq_of_eqOn_I1 hq_congr).symm, hq_d_raw] with y hy1 hy2
    rw [hy1, hy2]
    simp only [B]
    field_simp [hξC]
    ring
  have hq_val : ∀ᵐ y ∂(volume.restrict O1), (ξ : ℂ) ^ 2 * q y = -(primB y + c₁) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ by
      rw [← hq_congr (Ioo_subset_Icc_self hy)]
      simp only [q_raw]
      field_simp [hξC]
  have hsol : IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q := by
    refine ⟨hv₁_h2, hv₁_0, hv₁_1, hv₂_h2, hv₂_0, hv₂_1, hq_h1, ?_, ?_, ?_⟩
    · filter_upwards [hddv₁_ae, hq_val, hU_const,
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
        with y hydd hyq hyU hyO
      rw [← hv₁_congr (Ioo_subset_Icc_self hyO)]
      simp only [v₁_raw, U] at hyU ⊢
      have hξ2_inv : (ξ : ℂ) ^ 2 * (Complex.I * (ξ : ℂ))⁻¹ = -(Complex.I * (ξ : ℂ)) := by
        field_simp [hξC]; rw [Complex.I_sq]; ring
      have hq' : Complex.I * (ξ : ℂ) * q y =
          (Complex.I / (ξ : ℂ)) * (-(primB y + c₁)) := by
        have h1 : (Complex.I / (ξ : ℂ)) * ((ξ : ℂ) ^ 2 * q y) = Complex.I * (ξ : ℂ) * q y := by
          field_simp [hξC]
        rw [← h1, hyq]
      rw [hydd, hq', derivWithin_I1_eq_deriv_of_mem hyO]
      have hprimB : primB y + c₁ = -deriv (deriv (deriv w.1)) y + (ξ : ℂ) ^ 2 * deriv w.1 y +
          Complex.I * (ξ : ℂ) * F₁ y := by linear_combination -hyU
      rw [hprimB]
      field_simp [hξC]
      rw [Complex.I_sq]
      ring
    · filter_upwards [hdq_ae] with y hy; rw [hy]; ring
    · filter_upwards [hdv2_ae,
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
        with y hy hyO
      rw [← hv₁_congr (Ioo_subset_Icc_self hyO), hy]
      simp only [v₁_raw]
      rw [← derivWithin_I1_eq_deriv_of_mem hyO]
      have hmul : Complex.I * (ξ : ℂ) * (-(Complex.I * (ξ : ℂ))⁻¹ * derivWithin w.1 I1 y) =
          -derivWithin w.1 I1 y := by
        have hnz : Complex.I * (ξ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hξC
        calc Complex.I * (ξ : ℂ) * (-(Complex.I * (ξ : ℂ))⁻¹ * derivWithin w.1 I1 y)
            = -(Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ))⁻¹) * derivWithin w.1 I1 y := by ring
          _ = -1 * derivWithin w.1 I1 y := by rw [mul_inv_cancel₀ hnz]
          _ = -derivWithin w.1 I1 y := by ring
      rw [hmul]; ring
  refine ⟨v₁, v₂, q, hsol, fun y hy ↦ ⟨ite_eq_right_iff.2 fun hmem ↦ absurd hmem hy,
      by simp [v₂, w.3 y hy, hH_out y hy], ite_eq_right_iff.2 fun hmem ↦ absurd hmem hy⟩, ?_⟩
  intro v₁' v₂' q' hsol'
  exact modeStokesSol_unique_ne_zero hξ hsol' hsol

/-- Unified existence and uniqueness theorem on `[-1, 1]` for the 1D Fourier-mode channel Stokes
system at any horizontal frequency `ξ : ℝ`, for `F₁, F₂ ∈ L²(-1, 1; ℂ)` and zero-mean
`h ∈ H¹(-1, 1; ℂ)`, normalizing `∫_{-1}^1 q = 0` when `ξ = 0`. -/
theorem existsUnique_modeStokesSol (ξ : ℝ) {F₁ F₂ h : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂)
    (hh : TauCeti.IsInH1Interval (-1) 1 h) (hh_int : ∫ y in (-1 : ℝ)..1, h y = 0) :
    ∃ v₁ v₂ q : ℝ → ℂ, IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q ∧
      (ξ = 0 → ∫ y in (-1 : ℝ)..1, q y = 0) ∧
      (∀ y, y ∉ Set.Icc (-1 : ℝ) 1 → v₁ y = 0 ∧ v₂ y = 0 ∧ q y = 0) ∧
      (∀ v₁' v₂' q' : ℝ → ℂ, IsModeStokesSol ξ F₁ F₂ h v₁' v₂' q' →
        (ξ = 0 → ∫ y in (-1 : ℝ)..1, q' y = 0) →
        EqOn v₁' v₁ (Set.Icc (-1 : ℝ) 1) ∧ EqOn v₂' v₂ (Set.Icc (-1 : ℝ) 1) ∧
          EqOn q' q (Set.Icc (-1 : ℝ) 1)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    obtain ⟨v₁, v₂, q, hsol, hqm, hout, huniq⟩ := existsUnique_modeStokesSol_zero hF₁ hF₂ hh hh_int
    exact ⟨v₁, v₂, q, hsol, fun _ ↦ hqm, hout,
      fun v₁' v₂' q' hs hq' ↦ huniq v₁' v₂' q' hs (hq' rfl)⟩
  · obtain ⟨v₁, v₂, q, hsol, hout, huniq⟩ := existsUnique_modeStokesSol_ne_zero hξ hF₁ hF₂ hh hh_int
    exact ⟨v₁, v₂, q, hsol, fun h0 ↦ absurd h0 hξ, hout, fun v₁' v₂' q' hs _ ↦ huniq v₁' v₂' q' hs⟩

end ExistenceAndUniqueness

/-! ### General bounded interval `(a, b)` predicate and affine-rescaled solver -/

section GeneralInterval

/-- Solution predicate for the 1D Fourier-mode channel Stokes system on an arbitrary bounded open
interval `(a, b)` at horizontal frequency `ξ : ℝ`: `v₁, v₂ ∈ H²(a, b; ℂ)` satisfy no-slip boundary
conditions `v₁(a) = v₁(b) = v₂(a) = v₂(b) = 0`, `q ∈ H¹(a, b; ℂ)`, and
`-v₁'' + ξ² v₁ + iξ q = F₁`, `-v₂'' + ξ² v₂ + q' = F₂`, `iξ v₁ + v₂' = h` a.e. on `(a, b)`. -/
@[expose] def IsModeStokesSolOn (a b : ℝ) (ξ : ℝ) (F₁ F₂ h v₁ v₂ q : ℝ → ℂ) : Prop :=
  TauCeti.IsInH1Interval a b v₁ ∧ TauCeti.IsInH1Interval a b (derivWithin v₁ (Set.Icc a b)) ∧
    v₁ a = 0 ∧ v₁ b = 0 ∧
  TauCeti.IsInH1Interval a b v₂ ∧ TauCeti.IsInH1Interval a b (derivWithin v₂ (Set.Icc a b)) ∧
    v₂ a = 0 ∧ v₂ b = 0 ∧
  TauCeti.IsInH1Interval a b q ∧
  (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
    -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y) ∧
  (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
    -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y = F₂ y) ∧
  (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
    Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y)

/-- Definitional equality for `IsModeStokesSolOn`. -/
theorem isModeStokesSolOn_def (a b : ℝ) (ξ : ℝ) (F₁ F₂ h v₁ v₂ q : ℝ → ℂ) :
    IsModeStokesSolOn a b ξ F₁ F₂ h v₁ v₂ q =
      (TauCeti.IsInH1Interval a b v₁ ∧ TauCeti.IsInH1Interval a b (derivWithin v₁ (Set.Icc a b)) ∧
        v₁ a = 0 ∧ v₁ b = 0 ∧
      TauCeti.IsInH1Interval a b v₂ ∧ TauCeti.IsInH1Interval a b (derivWithin v₂ (Set.Icc a b)) ∧
        v₂ a = 0 ∧ v₂ b = 0 ∧
      TauCeti.IsInH1Interval a b q ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
        -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
        -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y = F₂ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
        Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y)) := rfl

/-- Characterization equivalence for `IsModeStokesSolOn`. -/
theorem isModeStokesSolOn_iff {a b : ℝ} {ξ : ℝ} {F₁ F₂ h v₁ v₂ q : ℝ → ℂ} :
    IsModeStokesSolOn a b ξ F₁ F₂ h v₁ v₂ q ↔
      TauCeti.IsInH1Interval a b v₁ ∧ TauCeti.IsInH1Interval a b (derivWithin v₁ (Set.Icc a b)) ∧
        v₁ a = 0 ∧ v₁ b = 0 ∧
      TauCeti.IsInH1Interval a b v₂ ∧ TauCeti.IsInH1Interval a b (derivWithin v₂ (Set.Icc a b)) ∧
        v₂ a = 0 ∧ v₂ b = 0 ∧
      TauCeti.IsInH1Interval a b q ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
        -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
        -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y = F₂ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
        Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y) := Iff.rfl

/-- On `(-1, 1)`, `IsModeStokesSolOn (-1) 1` coincides with `IsModeStokesSol`. -/
theorem isModeStokesSolOn_neg_one_one_iff {ξ : ℝ} {F₁ F₂ h v₁ v₂ q : ℝ → ℂ} :
    IsModeStokesSolOn (-1) 1 ξ F₁ F₂ h v₁ v₂ q ↔ IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q := by
  simp only [IsModeStokesSolOn, isModeStokesSol_iff, isInH2Interval_iff, and_assoc]

private lemma affine_mem_Ioo {c d a₀ b₀ t : ℝ} (hc : 0 < c) :
    c * t + d ∈ Set.Ioo (c * a₀ + d) (c * b₀ + d) ↔ t ∈ Set.Ioo a₀ b₀ := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

private lemma affine_mem_Icc {c d a₀ b₀ t : ℝ} (hc : 0 < c) :
    c * t + d ∈ Set.Icc (c * a₀ + d) (c * b₀ + d) ↔ t ∈ Set.Icc a₀ b₀ := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

private lemma affine_ae_restrict_Ioo {c d a₀ b₀ : ℝ} (hc : 0 < c) {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume.restrict (Set.Ioo (c * a₀ + d) (c * b₀ + d))), P y) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a₀ b₀)), P (c * t + d) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hP ⊢
  have hsub : {t : ℝ | ¬ (t ∈ Set.Ioo a₀ b₀ → P (c * t + d))} =
      (fun t : ℝ ↦ c * t) ⁻¹' ((fun y : ℝ ↦ y + d) ⁻¹'
        {y : ℝ | ¬ (y ∈ Set.Ioo (c * a₀ + d) (c * b₀ + d) → P y)}) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_imp, affine_mem_Ioo hc]
  rw [hsub, Real.volume_preimage_mul_left hc.ne', measure_preimage_add_right, hP, mul_zero]

private lemma affine_isInL2Interval {c d a₀ b₀ : ℝ} (hc : 0 < c) (hab₀ : a₀ < b₀) {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (c * a₀ + d) (c * b₀ + d) f) :
    TauCeti.IsInL2Interval a₀ b₀ (fun t ↦ f (c * t + d)) := by
  have hab₁ : c * a₀ + d ≤ c * b₀ + d := by nlinarith
  obtain ⟨hf_meas, hf_int⟩ := TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf
  refine TauCeti.isInL2Interval_iff_integrableOn_norm_sq.2 ⟨?_, ?_⟩
  · have hg := hf_meas.stronglyMeasurable_mk
    have hae : (fun t ↦ f (c * t + d)) =ᵐ[volume.restrict (Set.Ioo a₀ b₀)]
        fun t ↦ hf_meas.mk f (c * t + d) :=
      affine_ae_restrict_Ioo hc hf_meas.ae_eq_mk
    exact (hg.comp_measurable ((measurable_const.mul measurable_id).add measurable_const)
      ).aestronglyMeasurable.congr hae.symm
  · have hi₁ : IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (c * a₀ + d) (c * b₀ + d) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab₁).2 hf_int
    have hi₀_add : IntervalIntegrable (fun y ↦ ‖f (y + d)‖ ^ 2) volume (c * a₀) (c * b₀) := by
      simpa only [add_sub_cancel_right] using hi₁.comp_add_right d
    have hi₀ : IntervalIntegrable (fun t ↦ ‖f (c * t + d)‖ ^ 2) volume a₀ b₀ := by
      simpa only [mul_div_cancel_left₀ _ hc.ne'] using hi₀_add.comp_mul_left (c := c)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab₀.le).1 hi₀

private lemma affine_isInH1Interval {c d a₀ b₀ : ℝ} (hc : 0 < c) (hab₀ : a₀ < b₀) {u : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (c * a₀ + d) (c * b₀ + d) u) :
    TauCeti.IsInH1Interval a₀ b₀ (fun t ↦ u (c * t + d)) ∧
      deriv (fun t ↦ u (c * t + d)) =ᵐ[volume.restrict (Set.Ioo a₀ b₀)]
        fun t ↦ (c : ℂ) * deriv u (c * t + d) := by
  have hab₁ : c * a₀ + d ≤ c * b₀ + d := by nlinarith
  have hcont : ContinuousOn (fun t ↦ u (c * t + d)) (Set.Icc a₀ b₀) :=
    hu.continuousOn.comp
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      fun t ht ↦ (affine_mem_Icc hc).2 ht
  have hg_l2 : MemLp (fun t ↦ (c : ℂ) * deriv u (c * t + d)) 2 (volume.restrict (Set.Ioo a₀ b₀)) :=
    TauCeti.isInL2Interval_iff.1 <|
      (affine_isInL2Interval hc hab₀ (TauCeti.isInL2Interval_iff.2 hu.memLp_deriv)).const_smul
        (c : ℂ)
  have hftc : ∀ t ∈ Set.Ioo a₀ b₀,
      ∫ s in a₀..t, (c : ℂ) * deriv u (c * s + d) = u (c * t + d) - u (c * a₀ + d) := by
    intro t ht
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun y ↦ deriv u y) hc.ne' d,
      Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_mul]
    exact hu.integral_deriv_eq_sub ⟨le_rfl, hab₁⟩ (Ioo_subset_Icc_self ((affine_mem_Ioo hc).2 ht))
  have hh1 : TauCeti.IsInH1Interval a₀ b₀ (fun t ↦ u (c * t + d)) :=
    TauCeti.isInH1Interval_of_integral_eq_sub hcont hg_l2 hftc
  have hderiv_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioo (c * a₀ + d) (c * b₀ + d))),
      HasDerivAt u (deriv u y) y := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hu.ae_hasDerivAt hab₁] with y hy hyIoo
    exact hy (Set.uIoc_of_le hab₁ ▸ Ioo_subset_Ioc_self hyIoo)
  have hchain : deriv (fun t ↦ u (c * t + d)) =ᵐ[volume.restrict (Set.Ioo a₀ b₀)]
      fun t ↦ (c : ℂ) * deriv u (c * t + d) := by
    filter_upwards [affine_ae_restrict_Ioo hc hderiv_ae] with t ht
    have haff : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const d
    have hcomp := ht.scomp t haff
    simpa only [Function.comp_def, Complex.real_smul] using hcomp.deriv
  exact ⟨hh1, hchain⟩

private lemma hasDerivWithinAt_of_h2 {a b : ℝ} (hab : a < b) {u : ℝ → ℂ}
    (hu1 : TauCeti.IsInH1Interval a b u)
    (hu2 : TauCeti.IsInH1Interval a b (derivWithin u (Set.Icc a b)))
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    HasDerivWithinAt u (derivWithin u (Set.Icc a b) y) (Set.Icc a b) y := by
  let g : ℝ → ℂ := derivWithin u (Set.Icc a b)
  have hftc : ∀ t ∈ Set.Icc a b, ∫ s in a..t, g s = u t - u a := by
    intro t ht
    have hEq : ∫ s in a..t, g s = ∫ s in a..t, deriv u s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        derivWithin_Icc_eq_deriv_of_mem ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    rw [hEq]
    exact hu1.integral_deriv_eq_sub ⟨le_rfl, hab.le⟩ ht
  let clamp : ℝ → ℝ := fun r ↦ max a (min b r)
  have hcm : ∀ r : ℝ, clamp r ∈ Set.Icc a b := fun r ↦
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hce : ∀ r ∈ Set.Icc a b, clamp r = r := fun r hr ↦ by
    simp only [clamp, min_eq_right hr.2, max_eq_right hr.1]
  let gExt : ℝ → ℂ := fun r ↦ g (clamp r)
  have hgExt : Continuous gExt :=
    hu2.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcm
  have hI : HasDerivAt (fun r ↦ ∫ s in a..r, gExt s) (gExt y) y :=
    intervalIntegral.integral_hasDerivAt_right (hgExt.intervalIntegrable a y)
      hgExt.stronglyMeasurable.stronglyMeasurableAtFilter hgExt.continuousAt
  have hfun : HasDerivWithinAt (fun r ↦ u a + ∫ s in a..r, gExt s) (g y) (Set.Icc a b) y := by
    have hgy : gExt y = g y := by simp only [gExt, hce y hy]
    rw [← hgy]
    simpa only [zero_add] using ((hasDerivAt_const y (u a)).fun_add hI).hasDerivWithinAt
  have hcongr : ∀ r ∈ Set.Icc a b, u r = u a + ∫ s in a..r, gExt s := fun r hr ↦ by
    have heq : ∫ s in a..r, gExt s = ∫ s in a..r, g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs; simp only [gExt, hce s ⟨hs.1, hs.2.trans hr.2⟩]
    rw [heq, hftc r hr, add_sub_cancel]
  exact hfun.congr hcongr (hcongr y hy)

private lemma affine_isInH2Interval {c d a₀ b₀ : ℝ} (hc : 0 < c) (hab₀ : a₀ < b₀) {u : ℝ → ℂ}
    (hu1 : TauCeti.IsInH1Interval (c * a₀ + d) (c * b₀ + d) u)
    (hu2 : TauCeti.IsInH1Interval (c * a₀ + d) (c * b₀ + d)
      (derivWithin u (Set.Icc (c * a₀ + d) (c * b₀ + d)))) :
    TauCeti.IsInH1Interval a₀ b₀ (derivWithin (fun t ↦ u (c * t + d)) (Set.Icc a₀ b₀)) ∧
      deriv (deriv (fun t ↦ u (c * t + d))) =ᵐ[volume.restrict (Set.Ioo a₀ b₀)]
        fun t ↦ (c : ℂ) ^ 2 * deriv (deriv u) (c * t + d) := by
  have hab₁ : c * a₀ + d < c * b₀ + d := by nlinarith
  let I₀ := Set.Icc a₀ b₀
  let I₁ := Set.Icc (c * a₀ + d) (c * b₀ + d)
  let v : ℝ → ℂ := fun t ↦ u (c * t + d)
  have hdw_eq : EqOn (derivWithin v I₀)
      (fun t ↦ (c : ℂ) * derivWithin u I₁ (c * t + d)) I₀ := by
    intro t ht
    have hu_hd : HasDerivWithinAt u (derivWithin u I₁ (c * t + d)) I₁ (c * t + d) :=
      hasDerivWithinAt_of_h2 hab₁ hu1 hu2 ((affine_mem_Icc hc).2 ht)
    have haff : HasDerivWithinAt (fun s : ℝ ↦ c * s + d) c I₀ t := by
      simpa using ((hasDerivAt_id t).const_mul c |>.add_const d).hasDerivWithinAt
    have hcomp : HasDerivWithinAt v (c • derivWithin u I₁ (c * t + d)) I₀ t :=
      hu_hd.scomp t haff (fun s hs ↦ (affine_mem_Icc hc).2 hs)
    rw [hcomp.derivWithin (uniqueDiffOn_Icc hab₀ t ht), Complex.real_smul]
  obtain ⟨hdw_h1, hdw_deriv⟩ := affine_isInH1Interval hc hab₀ hu2
  have hv_h2 : TauCeti.IsInH1Interval a₀ b₀ (derivWithin v I₀) :=
    isInH1Interval_congr_on_Icc hdw_eq.symm (hdw_h1.const_smul (c : ℂ))
  have hdd_ae : deriv (deriv v) =ᵐ[volume.restrict (Set.Ioo a₀ b₀)]
      fun t ↦ (c : ℂ) ^ 2 * deriv (deriv u) (c * t + d) := by
    have h1 : deriv (deriv v) =ᵐ[volume.restrict (Set.Ioo a₀ b₀)]
        deriv (fun t ↦ (c : ℂ) * derivWithin u I₁ (c * t + d)) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ by
        rw [← deriv_derivWithin_Icc_eq_deriv2_of_mem ht]
        exact Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
            hdw_eq (Ioo_subset_Icc_self hs)
    have h2 : deriv (fun t ↦ (c : ℂ) * derivWithin u I₁ (c * t + d)) =
        fun t ↦ (c : ℂ) * deriv (fun s ↦ derivWithin u I₁ (c * s + d)) t :=
      funext fun t ↦ deriv_const_mul_field (c : ℂ)
    filter_upwards [h1, hdw_deriv,
      (ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t (ht : t ∈ Set.Ioo a₀ b₀) ↦ ht)] with t ht1 ht2 htO
    dsimp only [I₁] at ht1 ht2 ⊢
    rw [ht1, h2]
    dsimp only
    rw [ht2, deriv_derivWithin_Icc_eq_deriv2_of_mem ((affine_mem_Ioo hc).2 htO)]
    ring
  exact ⟨hv_h2, hdd_ae⟩

private lemma isModeStokesSolOn_of_affine {c d a₀ b₀ : ℝ} (hc : 0 < c) (hab₀ : a₀ < b₀)
    {ξ : ℝ} {F₁ F₂ h v₁ v₂ q : ℝ → ℂ}
    (hsol : IsModeStokesSolOn (c * a₀ + d) (c * b₀ + d) ξ F₁ F₂ h v₁ v₂ q) :
    IsModeStokesSolOn a₀ b₀ (c * ξ)
      (fun t ↦ (c : ℂ) ^ 2 * F₁ (c * t + d))
      (fun t ↦ (c : ℂ) ^ 2 * F₂ (c * t + d))
      (fun t ↦ (c : ℂ) * h (c * t + d))
      (fun t ↦ v₁ (c * t + d))
      (fun t ↦ v₂ (c * t + d))
      (fun t ↦ (c : ℂ) * q (c * t + d)) := by
  obtain ⟨hv₁1, hv₁2, hv₁a, hv₁b, hv₂1, hv₂2, hv₂a, hv₂b, hq1, hpde1, hpde2, hdiv⟩ := hsol
  obtain ⟨hv₁1', _⟩ := affine_isInH1Interval hc hab₀ hv₁1
  obtain ⟨hv₁2', hddv₁⟩ := affine_isInH2Interval hc hab₀ hv₁1 hv₁2
  obtain ⟨hv₂1', hdv₂⟩ := affine_isInH1Interval hc hab₀ hv₂1
  obtain ⟨hv₂2', hddv₂⟩ := affine_isInH2Interval hc hab₀ hv₂1 hv₂2
  obtain ⟨hq1', hdq⟩ := affine_isInH1Interval hc hab₀ hq1
  refine ⟨hv₁1', hv₁2', hv₁a, hv₁b, hv₂1', hv₂2', hv₂a, hv₂b, hq1'.const_smul (c : ℂ), ?_, ?_, ?_⟩
  · filter_upwards [hddv₁, affine_ae_restrict_Ioo hc hpde1] with t hdd hp
    rw [hdd, Complex.ofReal_mul]
    linear_combination (c : ℂ) ^ 2 * hp
  · have hdqc : deriv (fun t ↦ (c : ℂ) * q (c * t + d)) =ᵐ[volume.restrict (Set.Ioo a₀ b₀)]
        fun t ↦ (c : ℂ) ^ 2 * deriv q (c * t + d) := by
      filter_upwards [hdq] with t ht
      rw [deriv_const_mul_field (c : ℂ), ht]; ring
    filter_upwards [hddv₂, hdqc, affine_ae_restrict_Ioo hc hpde2] with t hdd hq' hp
    rw [hdd, hq', Complex.ofReal_mul]
    linear_combination (c : ℂ) ^ 2 * hp
  · filter_upwards [hdv₂, affine_ae_restrict_Ioo hc hdiv] with t hd hp
    rw [hd, Complex.ofReal_mul]
    linear_combination (c : ℂ) * hp

/-- Existence and uniqueness on an arbitrary bounded interval `(a, b)` (`a < b`) of the 1D
Fourier-mode channel Stokes solution at `ξ = 0` for `F₁, F₂ ∈ L²(a, b; ℂ)` and zero-mean
`h ∈ H¹(a, b; ℂ)`, with zero-mean pressure normalization `∫_a^b q = 0`. -/
theorem existsUnique_modeStokesSolOn_zero {a b : ℝ} (hab : a < b) {F₁ F₂ h : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval a b F₁) (hF₂ : TauCeti.IsInL2Interval a b F₂)
    (hh : TauCeti.IsInH1Interval a b h) (hh_int : ∫ y in a..b, h y = 0) :
    ∃ v₁ v₂ q : ℝ → ℂ, IsModeStokesSolOn a b 0 F₁ F₂ h v₁ v₂ q ∧
      ∫ y in a..b, q y = 0 ∧
      (∀ v₁' v₂' q' : ℝ → ℂ, IsModeStokesSolOn a b 0 F₁ F₂ h v₁' v₂' q' →
        ∫ y in a..b, q' y = 0 →
        EqOn v₁' v₁ (Set.Icc a b) ∧ EqOn v₂' v₂ (Set.Icc a b) ∧
          EqOn q' q (Set.Icc a b)) := by
  let L : ℝ := (b - a) / 2
  let m : ℝ := (a + b) / 2
  have hL : 0 < L := by dsimp only [L]; linarith
  have hLa : L * (-1) + m = a := by dsimp only [L, m]; ring
  have hLb : L * 1 + m = b := by dsimp only [L, m]; ring
  have hF₁' : TauCeti.IsInL2Interval (-1) 1 (fun t ↦ (L : ℂ) ^ 2 * F₁ (L * t + m)) := by
    rw [← hLa, ← hLb] at hF₁
    exact (affine_isInL2Interval hL (by norm_num) hF₁).const_smul ((L : ℂ) ^ 2)
  have hF₂' : TauCeti.IsInL2Interval (-1) 1 (fun t ↦ (L : ℂ) ^ 2 * F₂ (L * t + m)) := by
    rw [← hLa, ← hLb] at hF₂
    exact (affine_isInL2Interval hL (by norm_num) hF₂).const_smul ((L : ℂ) ^ 2)
  have hh' : TauCeti.IsInH1Interval (-1) 1 (fun t ↦ (L : ℂ) * h (L * t + m)) := by
    rw [← hLa, ← hLb] at hh
    exact (affine_isInH1Interval hL (by norm_num) hh).1.const_smul (L : ℂ)
  have hh_int' : ∫ t in (-1 : ℝ)..1, (L : ℂ) * h (L * t + m) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add h hL.ne' m, hLa, hLb, hh_int, smul_zero, mul_zero]
  obtain ⟨u₁, u₂, p, hsol_ref, hp_mean, _, huniq_ref⟩ :=
    existsUnique_modeStokesSol_zero hF₁' hF₂' hh' hh_int'
  have hsol_ref' : IsModeStokesSolOn (-1) 1 0
      (fun t ↦ (L : ℂ) ^ 2 * F₁ (L * t + m))
      (fun t ↦ (L : ℂ) ^ 2 * F₂ (L * t + m))
      (fun t ↦ (L : ℂ) * h (L * t + m)) u₁ u₂ p :=
    isModeStokesSolOn_neg_one_one_iff.2 hsol_ref
  have hLinv : 0 < L⁻¹ := inv_pos.2 hL
  have hLi_a : L⁻¹ * a + (-m / L) = -1 := by dsimp only [L, m]; field_simp [hL.ne']; ring
  have hLi_b : L⁻¹ * b + (-m / L) = 1 := by dsimp only [L, m]; field_simp [hL.ne']; ring
  have hcomp_id : ∀ y : ℝ, L * (L⁻¹ * y + (-m / L)) + m = y := fun y ↦ by
    field_simp [hL.ne']; ring
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  rw [← hLi_a, ← hLi_b] at hsol_ref'
  have hsol_push := isModeStokesSolOn_of_affine hLinv hab hsol_ref'
  have hsol_ab : IsModeStokesSolOn a b 0 F₁ F₂ h
      (fun y ↦ u₁ (L⁻¹ * y + (-m / L)))
      (fun y ↦ u₂ (L⁻¹ * y + (-m / L)))
      (fun y ↦ (L⁻¹ : ℂ) * p (L⁻¹ * y + (-m / L))) := by
    have h0 : L⁻¹ * (0 : ℝ) = 0 := mul_zero _
    have hF1_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) ^ 2 * ((L : ℂ) ^ 2 * F₁ (L * (L⁻¹ * y + -m / L) + m))) =
        F₁ := funext fun y ↦ by rw [hcomp_id, Complex.ofReal_inv]; field_simp [hLC]
    have hF2_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) ^ 2 * ((L : ℂ) ^ 2 * F₂ (L * (L⁻¹ * y + -m / L) + m))) =
        F₂ := funext fun y ↦ by rw [hcomp_id, Complex.ofReal_inv]; field_simp [hLC]
    have hh_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) * ((L : ℂ) * h (L * (L⁻¹ * y + -m / L) + m))) = h :=
      funext fun y ↦ by rw [hcomp_id, Complex.ofReal_inv]; field_simp [hLC]
    have hq_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) * p (L⁻¹ * y + -m / L)) =
        fun y ↦ (L⁻¹ : ℂ) * p (L⁻¹ * y + (-m / L)) := by simp [Complex.ofReal_inv]
    rwa [h0, hF1_eq, hF2_eq, hh_eq, hq_eq] at hsol_push
  have hq_mean : ∫ y in a..b, (L⁻¹ : ℂ) * p (L⁻¹ * y + (-m / L)) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add p hLinv.ne' (-m / L), hLi_a, hLi_b, hp_mean,
      smul_zero, mul_zero]
  refine ⟨_, _, _, hsol_ab, hq_mean, fun v₁' v₂' q' hsol' hq'_mean ↦ ?_⟩
  rw [← hLa, ← hLb] at hsol'
  have hpull := isModeStokesSolOn_of_affine hL (by norm_num : (-1 : ℝ) < 1) hsol'
  rw [mul_zero] at hpull
  have hpull_ref := isModeStokesSolOn_neg_one_one_iff.1 hpull
  have hpull_mean : ∫ t in (-1 : ℝ)..1, (L : ℂ) * q' (L * t + m) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add q' hL.ne' m, hLa, hLb, hq'_mean, smul_zero, mul_zero]
  obtain ⟨hu1, hu2, hp⟩ := huniq_ref _ _ _ hpull_ref hpull_mean
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have ht : L⁻¹ * y + (-m / L) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [← hLi_a, ← hLi_b]; exact (affine_mem_Icc hLinv).2 hy
    simpa only [hcomp_id] using hu1 ht
  · have ht : L⁻¹ * y + (-m / L) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [← hLi_a, ← hLi_b]; exact (affine_mem_Icc hLinv).2 hy
    simpa only [hcomp_id] using hu2 ht
  · have ht : L⁻¹ * y + (-m / L) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [← hLi_a, ← hLi_b]; exact (affine_mem_Icc hLinv).2 hy
    have hpt := hp ht
    dsimp only at hpt
    rw [hcomp_id] at hpt
    have := congrArg ((L : ℂ)⁻¹ * ·) hpt
    simpa [inv_mul_cancel_left₀ hLC] using this

/-- Existence and uniqueness on an arbitrary bounded interval `(a, b)` (`a < b`) of the 1D
Fourier-mode channel Stokes solution at nonzero horizontal frequency `ξ ≠ 0`, for
`F₁, F₂ ∈ L²(a, b; ℂ)` and zero-mean `h ∈ H¹(a, b; ℂ)`. -/
theorem existsUnique_modeStokesSolOn_ne_zero {a b : ℝ} (hab : a < b) {ξ : ℝ} (hξ : ξ ≠ 0)
    {F₁ F₂ h : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval a b F₁) (hF₂ : TauCeti.IsInL2Interval a b F₂)
    (hh : TauCeti.IsInH1Interval a b h) (hh_int : ∫ y in a..b, h y = 0) :
    ∃ v₁ v₂ q : ℝ → ℂ, IsModeStokesSolOn a b ξ F₁ F₂ h v₁ v₂ q ∧
      (∀ v₁' v₂' q' : ℝ → ℂ, IsModeStokesSolOn a b ξ F₁ F₂ h v₁' v₂' q' →
        EqOn v₁' v₁ (Set.Icc a b) ∧ EqOn v₂' v₂ (Set.Icc a b) ∧
          EqOn q' q (Set.Icc a b)) := by
  let L : ℝ := (b - a) / 2
  let m : ℝ := (a + b) / 2
  have hL : 0 < L := by dsimp only [L]; linarith
  have hLa : L * (-1) + m = a := by dsimp only [L, m]; ring
  have hLb : L * 1 + m = b := by dsimp only [L, m]; ring
  have hF₁' : TauCeti.IsInL2Interval (-1) 1 (fun t ↦ (L : ℂ) ^ 2 * F₁ (L * t + m)) := by
    rw [← hLa, ← hLb] at hF₁
    exact (affine_isInL2Interval hL (by norm_num) hF₁).const_smul ((L : ℂ) ^ 2)
  have hF₂' : TauCeti.IsInL2Interval (-1) 1 (fun t ↦ (L : ℂ) ^ 2 * F₂ (L * t + m)) := by
    rw [← hLa, ← hLb] at hF₂
    exact (affine_isInL2Interval hL (by norm_num) hF₂).const_smul ((L : ℂ) ^ 2)
  have hh' : TauCeti.IsInH1Interval (-1) 1 (fun t ↦ (L : ℂ) * h (L * t + m)) := by
    rw [← hLa, ← hLb] at hh
    exact (affine_isInH1Interval hL (by norm_num) hh).1.const_smul (L : ℂ)
  have hh_int' : ∫ t in (-1 : ℝ)..1, (L : ℂ) * h (L * t + m) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add h hL.ne' m, hLa, hLb, hh_int, smul_zero, mul_zero]
  have hLξ : L * ξ ≠ 0 := mul_ne_zero hL.ne' hξ
  obtain ⟨u₁, u₂, p, hsol_ref, _, huniq_ref⟩ :=
    existsUnique_modeStokesSol_ne_zero hLξ hF₁' hF₂' hh' hh_int'
  have hsol_ref' : IsModeStokesSolOn (-1) 1 (L * ξ)
      (fun t ↦ (L : ℂ) ^ 2 * F₁ (L * t + m))
      (fun t ↦ (L : ℂ) ^ 2 * F₂ (L * t + m))
      (fun t ↦ (L : ℂ) * h (L * t + m)) u₁ u₂ p :=
    isModeStokesSolOn_neg_one_one_iff.2 hsol_ref
  have hLinv : 0 < L⁻¹ := inv_pos.2 hL
  have hLi_a : L⁻¹ * a + (-m / L) = -1 := by dsimp only [L, m]; field_simp [hL.ne']; ring
  have hLi_b : L⁻¹ * b + (-m / L) = 1 := by dsimp only [L, m]; field_simp [hL.ne']; ring
  have hcomp_id : ∀ y : ℝ, L * (L⁻¹ * y + (-m / L)) + m = y := fun y ↦ by
    field_simp [hL.ne']; ring
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  rw [← hLi_a, ← hLi_b] at hsol_ref'
  have hsol_push := isModeStokesSolOn_of_affine hLinv hab hsol_ref'
  have hsol_ab : IsModeStokesSolOn a b ξ F₁ F₂ h
      (fun y ↦ u₁ (L⁻¹ * y + (-m / L)))
      (fun y ↦ u₂ (L⁻¹ * y + (-m / L)))
      (fun y ↦ (L⁻¹ : ℂ) * p (L⁻¹ * y + (-m / L))) := by
    have hξ_eq : L⁻¹ * (L * ξ) = ξ := inv_mul_cancel_left₀ hL.ne' ξ
    have hF1_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) ^ 2 * ((L : ℂ) ^ 2 * F₁ (L * (L⁻¹ * y + -m / L) + m))) =
        F₁ := funext fun y ↦ by rw [hcomp_id, Complex.ofReal_inv]; field_simp [hLC]
    have hF2_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) ^ 2 * ((L : ℂ) ^ 2 * F₂ (L * (L⁻¹ * y + -m / L) + m))) =
        F₂ := funext fun y ↦ by rw [hcomp_id, Complex.ofReal_inv]; field_simp [hLC]
    have hh_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) * ((L : ℂ) * h (L * (L⁻¹ * y + -m / L) + m))) = h :=
      funext fun y ↦ by rw [hcomp_id, Complex.ofReal_inv]; field_simp [hLC]
    have hq_eq : (fun y ↦ ((L⁻¹ : ℝ) : ℂ) * p (L⁻¹ * y + -m / L)) =
        fun y ↦ (L⁻¹ : ℂ) * p (L⁻¹ * y + (-m / L)) := by simp [Complex.ofReal_inv]
    rwa [hξ_eq, hF1_eq, hF2_eq, hh_eq, hq_eq] at hsol_push
  refine ⟨_, _, _, hsol_ab, fun v₁' v₂' q' hsol' ↦ ?_⟩
  rw [← hLa, ← hLb] at hsol'
  have hpull := isModeStokesSolOn_of_affine hL (by norm_num : (-1 : ℝ) < 1) hsol'
  have hpull_ref := isModeStokesSolOn_neg_one_one_iff.1 hpull
  obtain ⟨hu1, hu2, hp⟩ := huniq_ref _ _ _ hpull_ref
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have ht : L⁻¹ * y + (-m / L) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [← hLi_a, ← hLi_b]; exact (affine_mem_Icc hLinv).2 hy
    simpa only [hcomp_id] using hu1 ht
  · have ht : L⁻¹ * y + (-m / L) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [← hLi_a, ← hLi_b]; exact (affine_mem_Icc hLinv).2 hy
    simpa only [hcomp_id] using hu2 ht
  · have ht : L⁻¹ * y + (-m / L) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [← hLi_a, ← hLi_b]; exact (affine_mem_Icc hLinv).2 hy
    have hpt := hp ht
    dsimp only at hpt
    rw [hcomp_id] at hpt
    have := congrArg ((L : ℂ)⁻¹ * ·) hpt
    simpa [inv_mul_cancel_left₀ hLC] using this

/-- Unified existence and uniqueness theorem on an arbitrary bounded interval `(a, b)` (`a < b`)
for the 1D Fourier-mode channel Stokes system at any horizontal frequency `ξ : ℝ`, for
`F₁, F₂ ∈ L²(a, b; ℂ)` and zero-mean `h ∈ H¹(a, b; ℂ)`, normalizing `∫_a^b q = 0` when `ξ = 0`. -/
theorem existsUnique_modeStokesSolOn {a b : ℝ} (hab : a < b) (ξ : ℝ) {F₁ F₂ h : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval a b F₁) (hF₂ : TauCeti.IsInL2Interval a b F₂)
    (hh : TauCeti.IsInH1Interval a b h) (hh_int : ∫ y in a..b, h y = 0) :
    ∃ v₁ v₂ q : ℝ → ℂ, IsModeStokesSolOn a b ξ F₁ F₂ h v₁ v₂ q ∧
      (ξ = 0 → ∫ y in a..b, q y = 0) ∧
      (∀ v₁' v₂' q' : ℝ → ℂ, IsModeStokesSolOn a b ξ F₁ F₂ h v₁' v₂' q' →
        (ξ = 0 → ∫ y in a..b, q' y = 0) →
        EqOn v₁' v₁ (Set.Icc a b) ∧ EqOn v₂' v₂ (Set.Icc a b) ∧
          EqOn q' q (Set.Icc a b)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    obtain ⟨v₁, v₂, q, hsol, hqm, huniq⟩ := existsUnique_modeStokesSolOn_zero hab hF₁ hF₂ hh hh_int
    exact ⟨v₁, v₂, q, hsol, fun _ ↦ hqm, fun v₁' v₂' q' hs hq' ↦ huniq v₁' v₂' q' hs (hq' rfl)⟩
  · obtain ⟨v₁, v₂, q, hsol, huniq⟩ :=
      existsUnique_modeStokesSolOn_ne_zero hab hξ hF₁ hF₂ hh hh_int
    exact ⟨v₁, v₂, q, hsol, fun h0 ↦ absurd h0 hξ, fun v₁' v₂' q' hs _ ↦ huniq v₁' v₂' q' hs⟩

end GeneralInterval

/-! ### Anonymous non-vacuity checks -/

section NonVacuity

private lemma contDiff_ofReal_poly {p : ℝ → ℝ} (hp : ContDiff ℝ ⊤ p) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ (p y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hp

private lemma hasDerivAt_ofReal_poly {p : ℝ → ℝ} {p' y : ℝ} (hp : HasDerivAt p p' y) :
    HasDerivAt (fun t : ℝ ↦ (p t : ℂ)) (p' : ℂ) y :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hp

-- Non-vacuity check with `h(y) = y ∈ H¹(-1, 1) \ H¹₀(-1, 1)` and `∫_{-1}^1 h = 0` at `ξ = 1`.
example :
    ∃ v₁ v₂ q : ℝ → ℂ,
      IsModeStokesSolOn (-1) 1 1 (fun y : ℝ ↦ Complex.I * (y : ℂ))
        (fun y : ℝ ↦ ((((y ^ 2 - 1) / 2 : ℝ) : ℂ)))
        (fun y : ℝ ↦ (y : ℂ)) v₁ v₂ q := by
  refine ⟨0, fun y : ℝ ↦ (((y ^ 2 - 1) / 2 : ℝ) : ℂ), fun y : ℝ ↦ (y : ℂ), ?_⟩
  have hv₂_cd : ContDiff ℝ 2 (fun y : ℝ ↦ (((y ^ 2 - 1) / 2 : ℝ) : ℂ)) :=
    (contDiff_ofReal_poly (((contDiff_id.pow 2).sub contDiff_const).div_const 2)).of_le le_top
  have hq_cd : ContDiff ℝ 1 (fun y : ℝ ↦ (y : ℂ)) := Complex.ofRealCLM.contDiff
  have hd_v₂ : ∀ y : ℝ, deriv (fun t : ℝ ↦ (((t ^ 2 - 1) / 2 : ℝ) : ℂ)) y = (y : ℂ) :=
    fun y ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) / 2) y y := by
        convert ((hasDerivAt_pow 2 y).sub_const (1 : ℝ)).div_const 2 using 1; ring
      exact (hasDerivAt_ofReal_poly hd).deriv
  have hdd_v₂ : ∀ y : ℝ, deriv (deriv (fun t : ℝ ↦ (((t ^ 2 - 1) / 2 : ℝ) : ℂ))) y = 1 :=
    fun y ↦ by
      rw [show deriv (fun t : ℝ ↦ (((t ^ 2 - 1) / 2 : ℝ) : ℂ)) = fun t : ℝ ↦ (t : ℂ) from
        funext hd_v₂]
      simpa using (hasDerivAt_ofReal_poly (hasDerivAt_id y)).deriv
  have hd_q : ∀ y : ℝ, deriv (fun t : ℝ ↦ (t : ℂ)) y = 1 := fun y ↦ by
    simpa using (hasDerivAt_ofReal_poly (hasDerivAt_id y)).deriv
  rw [isModeStokesSolOn_neg_one_one_iff]
  refine ⟨isInH2Interval_zero, rfl, rfl, isInH2Interval_of_contDiff hv₂_cd, by norm_num,
    by norm_num, TauCeti.isInH1Interval_of_contDiff hq_cd, Eventually.of_forall fun y ↦ ?_,
    Eventually.of_forall fun y ↦ ?_, Eventually.of_forall fun y ↦ ?_⟩
  · simp
  · rw [hdd_v₂ y, hd_q y]; simp
  · rw [hd_v₂ y]; simp

end NonVacuity

end PaperLib.Analysis.PDE.ChannelStokes
