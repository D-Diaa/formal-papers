module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsLemma
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Hartogs's Separate Analyticity Theorem

Extends Hartogs's lemma and holomorphic disc extension from `ℂ` to `Fin m → ℂ` and proves
Hartogs's separate analyticity theorem on arbitrary open subsets `U ⊆ Fin n → ℂ`: any function
`f : (Fin n → ℂ) → ℂ` that is complex differentiable in each coordinate separately on `U` is
jointly complex-analytic (and jointly complex differentiable) on `U`.

## Main declarations

* `Complex.logModulusDeficitPi`, `Complex.logModulusDeficitPi_def`,
  `Complex.logModulusDeficitPi_apply`: the `ℝ≥0∞`-valued logarithmic modulus deficit on
  `Fin m → ℂ`.
* `Complex.lintegral_ball_pi_logModulusDeficit_le`: polydisc area-average submean inequality on
  `Fin m → ℂ`.
* `Complex.eventually_forall_norm_le_of_limsup_norm_le_pi`: Hartogs's lemma for holomorphic
  sequences on open subsets of `Fin m → ℂ`.
* `Complex.differentiableOn_prod_of_differentiableOn_ball_and_slice_pi`: Hartogs's holomorphic disc
  extension lemma over a base domain `G ⊆ Fin m → ℂ`.
* `Complex.analyticOnNhd_of_separately_differentiableAt`,
  `Complex.differentiableOn_of_separately_differentiableAt`: **Hartogs's separate analyticity
  theorem** on open subsets of `Fin n → ℂ`.
* `Complex.exists_separately_differentiable_witness`: positive non-vacuity witness on a polydisc
  in `ℂ^2`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

namespace Complex

/-! ### Logarithmic modulus deficit and Hartogs's lemma on `Fin m → ℂ` -/

section PolydiscDeficit

/-- The nonnegative extended-real logarithmic modulus deficit
`((Real.log B : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal` of `g : (Fin m → ℂ) → ℂ`
relative to a scale `B : ℝ`. -/
@[expose] noncomputable def logModulusDeficitPi {m : ℕ} (g : (Fin m → ℂ) → ℂ) (B : ℝ)
    (z : Fin m → ℂ) : ℝ≥0∞ :=
  (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal

/-- Explicit formula for `Complex.logModulusDeficitPi`. -/
theorem logModulusDeficitPi_def {m : ℕ} (g : (Fin m → ℂ) → ℂ) (B : ℝ) (z : Fin m → ℂ) :
    logModulusDeficitPi g B z =
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal :=
  rfl

@[simp, grind =]
theorem logModulusDeficitPi_apply {m : ℕ} (g : (Fin m → ℂ) → ℂ) (B : ℝ) (z : Fin m → ℂ) :
    logModulusDeficitPi g B z =
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal :=
  rfl

private lemma continuous_const_sub_ereal_pi (c : ℝ) :
    Continuous (fun x : EReal ↦ (c : EReal) - x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) ((c : EReal), -x) :=
    EReal.continuousAt_add (.inl (EReal.coe_ne_top c)) (.inl (EReal.coe_ne_bot c))
  have hcomp : ContinuousAt (fun y : EReal ↦ ((c : EReal), -y)) x :=
    continuousAt_const.prodMk continuous_neg.continuousAt
  simpa only [sub_eq_add_neg, Function.comp_def] using
    ContinuousAt.comp (f := fun y : EReal ↦ ((c : EReal), -y)) hadd hcomp

private lemma measurable_indicator_logModulusDeficitPi {m : ℕ} {U s : Set (Fin m → ℂ)}
    {g : (Fin m → ℂ) → ℂ} (B : ℝ) (hs : MeasurableSet s) (hsU : s ⊆ U)
    (hg : ContinuousOn g U) :
    Measurable (s.indicator (logModulusDeficitPi g B)) := by
  classical
  let g_ext : (Fin m → ℂ) → ℂ := s.indicator g
  have hg_ext_meas : Measurable g_ext :=
    (hg.mono hsU).measurable_piecewise continuous_zero.continuousOn hs
  have hF_eq : s.indicator (logModulusDeficitPi g B) =
      s.indicator (logModulusDeficitPi g_ext B) := by
    ext w
    by_cases hw : w ∈ s <;> simp [g_ext, hw]
  rw [hF_eq]
  refine Measurable.indicator ?_ hs
  exact EReal.continuous_toENNReal.measurable.comp
    ((continuous_const_sub_ereal_pi (Real.log B)).measurable.comp
      (ENNReal.continuous_log.measurable.comp
        (ENNReal.continuous_ofReal.measurable.comp hg_ext_meas.norm)))

private lemma volume_ball_pi {m : ℕ} (z₀ : Fin m → ℂ) {r : ℝ} (hr : 0 < r) :
    volume (ball z₀ r) = ENNReal.ofReal (Real.pi * r ^ 2) ^ m := by
  rw [ball_pi z₀ hr, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, ← NNReal.coe_real_pi,
    ENNReal.ofReal_coe_nnreal, mul_comm]

private lemma piSucc_insertNth_mem_ball_iff {m : ℕ} (j : Fin (m + 1)) (z : Fin (m + 1) → ℂ)
    {R : ℝ} (hR : 0 < R) (w : ℂ) (u : Fin m → ℂ) :
    j.insertNth w u ∈ ball z R ↔ w ∈ ball (z j) R ∧ u ∈ ball (fun k ↦ z (j.succAbove k)) R := by
  rw [ball_pi z hR, ball_pi (fun k ↦ z (j.succAbove k)) hR, mem_univ_pi, mem_univ_pi]
  constructor
  · intro h
    refine ⟨?_, fun k ↦ ?_⟩
    · simpa using h j
    · simpa using h (j.succAbove k)
  · rintro ⟨hw, hu⟩ i
    refine Fin.succAboveCases j ?_ ?_ i
    · simpa using hw
    · intro k; simpa using hu k

private lemma piSucc_insertNth_mem_closedBall_iff {m : ℕ} (j : Fin (m + 1))
    (z : Fin (m + 1) → ℂ) {R : ℝ} (hR : 0 ≤ R) (w : ℂ) (u : Fin m → ℂ) :
    j.insertNth w u ∈ closedBall z R ↔
      w ∈ closedBall (z j) R ∧ u ∈ closedBall (fun k ↦ z (j.succAbove k)) R := by
  rw [closedBall_pi z hR, closedBall_pi (fun k ↦ z (j.succAbove k)) hR, mem_univ_pi, mem_univ_pi]
  constructor
  · intro h
    refine ⟨?_, fun k ↦ ?_⟩
    · simpa using h j
    · simpa using h (j.succAbove k)
  · rintro ⟨hw, hu⟩ i
    refine Fin.succAboveCases j ?_ ?_ i
    · simpa using hw
    · intro k; simpa using hu k

private abbrev insertZero {m : ℕ} (w : ℂ) (u : Fin m → ℂ) : Fin (m + 1) → ℂ :=
  (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℂ) w u

private noncomputable def piSuccLinearEquiv {m : ℕ} (j : Fin (m + 1)) :
    (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin m → ℂ) × ℂ where
  toFun z := (fun k ↦ z (j.succAbove k), z j)
  invFun p := j.insertNth (α := fun _ ↦ ℂ) p.2 p.1
  left_inv z := by
    ext i
    refine Fin.succAboveCases j ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨u, w⟩
    ext k <;> simp
  map_add' x y := by
    ext k <;> rfl
  map_smul' c x := by
    ext k <;> rfl
  continuous_toFun :=
    (continuous_pi fun k ↦ continuous_apply (j.succAbove k)).prodMk (continuous_apply j)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.succAboveCases j ?_ ?_ i
    · simp only [Fin.insertNth_apply_same]; fun_prop
    · intro k; simp only [Fin.insertNth_apply_succAbove]; fun_prop

/-- **Polydisc area-average submean inequality for the logarithmic modulus deficit.** -/
theorem lintegral_ball_pi_logModulusDeficit_le :
    ∀ {m : ℕ} {g : (Fin m → ℂ) → ℂ} {U : Set (Fin m → ℂ)},
      IsOpen U → DifferentiableOn ℂ g U → ∀ {z : Fin m → ℂ} {R B : ℝ}, 0 < R →
      closedBall z R ⊆ U → (∀ w ∈ ball z R, ‖g w‖ ≤ B) →
      (∫⁻ w in ball z R, logModulusDeficitPi g B w) ≤
        ENNReal.ofReal (Real.pi * R ^ 2) ^ m * logModulusDeficitPi g B z
  | 0, g, U, _hU, _hg, z, R, B, hR, _hsub, _hbdd => by
    have huniv : ball z R = univ := by
      ext w
      simpa [Subsingleton.elim w z] using hR
    have huniv_pi : (univ : Set (Fin 0 → ℂ)) = Set.univ.pi (fun _ ↦ univ) := by
      ext; simp
    have hvol : volume (univ : Set (Fin 0 → ℂ)) = 1 := by
      rw [huniv_pi, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
      simp
    have hconst : (fun w : Fin 0 → ℂ ↦ logModulusDeficitPi g B w) =
        fun _ ↦ logModulusDeficitPi g B z := by
      ext w; rw [Subsingleton.elim w z]
    rw [huniv, Measure.restrict_univ, hconst, lintegral_const, hvol, pow_zero, one_mul, mul_one]
  | m + 1, g, U, hU, hg, z, R, B, hR, hsub, hbdd => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0)
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
    let z' : Fin m → ℂ := fun k ↦ z ((0 : Fin (m + 1)).succAbove k)
    let g_ins : ℂ → (Fin m → ℂ) → ℂ := fun w u ↦ g (insertZero w u)
    let U_w : ℂ → Set (Fin m → ℂ) := fun w ↦ {u | insertZero w u ∈ U}
    have hcont_cons : Continuous (fun p : ℂ × (Fin m → ℂ) ↦ insertZero p.1 p.2) :=
      (piSuccLinearEquiv (m := m) 0).symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)
    have hrewrite :
        (∫⁻ w in ball z R, logModulusDeficitPi g B w) =
          ∫⁻ w in ball (z 0) R, ∫⁻ u in ball z' R, logModulusDeficitPi (g_ins w) B u := by
      let F : ℂ × (Fin m → ℂ) → ℝ≥0∞ := fun p ↦
        (ball (z 0) R ×ˢ ball z' R).indicator (fun q ↦ logModulusDeficitPi (g_ins q.1) B q.2) p
      have hF_prod : Measurable F := by
        classical
        let S : Set (ℂ × (Fin m → ℂ)) := ball (z 0) R ×ˢ ball z' R
        have hS_meas : MeasurableSet S := measurableSet_ball.prod measurableSet_ball
        let g_ext : ℂ × (Fin m → ℂ) → ℂ := S.piecewise (fun q ↦ g_ins q.1 q.2) 0
        have hg_cont_S : ContinuousOn (fun q : ℂ × (Fin m → ℂ) ↦ g_ins q.1 q.2) S := by
          refine hg.continuousOn.comp hcont_cons.continuousOn fun q hq ↦ ?_
          exact ball_subset_closedBall.trans hsub
            ((piSucc_insertNth_mem_ball_iff 0 z hR q.1 q.2).2 hq)
        have hg_ext_meas : Measurable g_ext :=
          hg_cont_S.measurable_piecewise continuous_zero.continuousOn hS_meas
        have hF_eq : F = S.indicator (fun q ↦
            (((Real.log B : ℝ) : EReal) -
              ENNReal.log (ENNReal.ofReal ‖g_ext q‖)).toENNReal) := by
          ext q
          dsimp only [F]
          change S.indicator (fun q ↦ logModulusDeficitPi (g_ins q.1) B q.2) q = _
          by_cases hq : q ∈ S
          · rw [indicator_of_mem hq, indicator_of_mem hq]
            dsimp only [g_ext]
            rw [Set.piecewise_eq_of_mem _ _ _ hq]
            rfl
          · rw [indicator_of_notMem hq, indicator_of_notMem hq]
        rw [hF_eq]
        refine Measurable.indicator ?_ hS_meas
        exact EReal.continuous_toENNReal.measurable.comp
          ((continuous_const_sub_ereal_pi (Real.log B)).measurable.comp
            (ENNReal.continuous_log.measurable.comp
              (ENNReal.continuous_ofReal.measurable.comp hg_ext_meas.norm)))
      have hint_eq := hmp.lintegral_comp_emb e.measurableEmbedding F
      have hlhs_eq :
          (∫⁻ p : ℂ × (Fin m → ℂ), F p) =
            ∫⁻ w in ball (z 0) R, ∫⁻ u in ball z' R, logModulusDeficitPi (g_ins w) B u := by
        rw [MeasureTheory.Measure.volume_eq_prod,
          MeasureTheory.lintegral_prod F hF_prod.aemeasurable]
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : w ∈ ball (z 0) R
        · simp only [indicator_of_mem hw, F]
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ ball z' R <;> simp [hw, hu]
        · simp [F, hw]
      have hrhs_eq :
          (∫⁻ w : Fin (m + 1) → ℂ, F (e w)) = ∫⁻ w in ball z R, logModulusDeficitPi g B w := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun w ↦ ?_
        have hins : insertZero (e w).1 (e w).2 = w := by
          change e.symm (e w) = w
          exact e.symm_apply_apply w
        have hmem_iff : e w ∈ ball (z 0) R ×ˢ ball z' R ↔ w ∈ ball z R := by
          rw [mem_prod]
          have hiff : (e w).1 ∈ ball (z 0) R ∧ (e w).2 ∈ ball z' R ↔
              insertZero (e w).1 (e w).2 ∈ ball z R :=
            (piSucc_insertNth_mem_ball_iff 0 z hR (e w).1 (e w).2).symm
          rwa [hins] at hiff
        by_cases hw : w ∈ ball z R
        · have hew : e w ∈ ball (z 0) R ×ˢ ball z' R := hmem_iff.2 hw
          simp only [F, indicator_of_mem hew, indicator_of_mem hw, logModulusDeficitPi_def, g_ins,
            hins]
        · have hew : e w ∉ ball (z 0) R ×ˢ ball z' R := mt hmem_iff.1 hw
          simp only [F, indicator_of_notMem hew, indicator_of_notMem hw]
      exact hrhs_eq.symm.trans (hint_eq.trans hlhs_eq)
    rw [hrewrite]
    let slice : ℂ → ℂ := fun w ↦ g_ins w z'
    have hslice_open : ∀ w : ℂ, IsOpen (U_w w) := fun w ↦
      hU.preimage (hcont_cons.comp (continuous_const.prodMk continuous_id))
    have hslice_diff : ∀ w : ℂ, DifferentiableOn ℂ (g_ins w) (U_w w) := by
      intro w
      have hins_diff : Differentiable ℂ (fun u : Fin m → ℂ ↦ insertZero w u) := by
        rw [differentiable_pi]
        intro i
        refine Fin.succAboveCases 0 ?_ ?_ i
        · change Differentiable ℂ fun _ : Fin m → ℂ ↦ insertZero w _ 0
          simp only [insertZero, Fin.insertNth_apply_same]
          exact differentiable_const w
        · intro k
          change Differentiable ℂ fun u : Fin m → ℂ ↦
            insertZero w u ((0 : Fin (m + 1)).succAbove k)
          simp only [insertZero, Fin.insertNth_apply_succAbove]
          exact differentiable_apply k
      intro u hu
      exact ((hg.differentiableAt (hU.mem_nhds hu)).comp u
        (hins_diff u)).differentiableWithinAt
    have hinner : ∀ w ∈ ball (z 0) R,
        (∫⁻ u in ball z' R, logModulusDeficitPi (g_ins w) B u) ≤
          ENNReal.ofReal (Real.pi * R ^ 2) ^ m * logModulusDeficit (slice) B w := by
      intro w hw
      have hcl_u : closedBall z' R ⊆ U_w w := by
        intro u hu
        refine hsub ?_
        exact (piSucc_insertNth_mem_closedBall_iff 0 z hR.le w u).2
          ⟨ball_subset_closedBall hw, hu⟩
      have hbdd_u : ∀ u ∈ ball z' R, ‖g_ins w u‖ ≤ B := by
        intro u hu
        exact hbdd _ ((piSucc_insertNth_mem_ball_iff 0 z hR w u).2 ⟨hw, hu⟩)
      have hrec := lintegral_ball_pi_logModulusDeficit_le (hslice_open w) (hslice_diff w)
        hR hcl_u hbdd_u
      simpa [logModulusDeficitPi_def, logModulusDeficit_def, slice] using hrec
    have hslice_U_open : IsOpen {w : ℂ | insertZero w z' ∈ U} :=
      hU.preimage (hcont_cons.comp (continuous_id.prodMk continuous_const))
    have hslice_diff' :
        DifferentiableOn ℂ slice {w : ℂ | insertZero w z' ∈ U} := by
      have hins_diff : Differentiable ℂ (fun w : ℂ ↦ insertZero w z') := by
        rw [differentiable_pi]
        intro i
        refine Fin.succAboveCases 0 ?_ ?_ i
        · change Differentiable ℂ fun w : ℂ ↦ insertZero w z' 0
          simp only [insertZero, Fin.insertNth_apply_same]
          exact differentiable_id
        · intro k
          change Differentiable ℂ fun w : ℂ ↦ insertZero w z' ((0 : Fin (m + 1)).succAbove k)
          simp only [insertZero, Fin.insertNth_apply_succAbove]
          exact differentiable_const (z' k)
      intro w hw
      exact ((hg.differentiableAt (hU.mem_nhds hw)).comp w
        (hins_diff w)).differentiableWithinAt
    have hslice_cl : closedBall (z 0) R ⊆ {w : ℂ | insertZero w z' ∈ U} :=
      fun w hw ↦ hsub ((piSucc_insertNth_mem_closedBall_iff 0 z hR.le w z').2
        ⟨hw, mem_closedBall_self hR.le⟩)
    have hslice_bdd : ∀ w ∈ ball (z 0) R, ‖slice w‖ ≤ B := fun w hw ↦
      hbdd _ ((piSucc_insertNth_mem_ball_iff 0 z hR w z').2 ⟨hw, mem_ball_self hR⟩)
    have h1d := lintegral_ball_logModulusDeficit_le hslice_U_open hslice_diff' hR hslice_cl
      hslice_bdd
    calc
      (∫⁻ w in ball (z 0) R, ∫⁻ u in ball z' R, logModulusDeficitPi (g_ins w) B u)
          ≤ ∫⁻ w in ball (z 0) R,
              ENNReal.ofReal (Real.pi * R ^ 2) ^ m * logModulusDeficit slice B w :=
            setLIntegral_mono' measurableSet_ball hinner
      _ = ENNReal.ofReal (Real.pi * R ^ 2) ^ m *
            ∫⁻ w in ball (z 0) R, logModulusDeficit slice B w :=
            lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (Real.pi * R ^ 2) ^ m *
            (ENNReal.ofReal (Real.pi * R ^ 2) * logModulusDeficit slice B (z 0)) :=
            mul_le_mul_right h1d _
      _ = ENNReal.ofReal (Real.pi * R ^ 2) ^ (m + 1) * logModulusDeficitPi g B z := by
            have hz_eq : insertZero (z 0) z' = z := by
              ext i; refine Fin.succAboveCases 0 ?_ ?_ i <;> simp [z', insertZero]
            rw [← mul_assoc, ← pow_succ]
            simp only [logModulusDeficit_def, logModulusDeficitPi_def, slice, g_ins, hz_eq]

private lemma exists_delta_for_hartogs_pi (m : ℕ) {R A B : ℝ} (hR : 0 < R) (hAB : A < B) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ (2 * m) * B := by
  by_cases hB : B ≤ 0
  · refine ⟨R / 4, by positivity, by linarith, ?_⟩
    have hq : (R - 2 * (R / 4)) / (R - R / 4) = 2 / 3 := by
      field_simp [hR.ne']; ring
    rw [hq]
    have hle1 : ((2 / 3 : ℝ) ^ (2 * m)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  · push Not at hB
    have htend :
        Tendsto (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ (2 * m) * B) (𝓝[>] 0) (𝓝 B) := by
      have hcont : ContinuousAt (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ (2 * m) * B) 0 := by
        have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
        fun_prop (disch := assumption)
      have hval : ((R - 2 * (0 : ℝ)) / (R - 0)) ^ (2 * m) * B = B := by
        rw [mul_zero, sub_zero, div_self hR.ne', one_pow, one_mul]
      have ht := (hcont.continuousWithinAt (s := Ioi 0)).tendsto
      rwa [hval] at ht
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ (2 * m) * B := by
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 : ℝ) < δ := self_mem_nhdsWithin
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < R := by
        have hc : ContinuousAt (fun δ : ℝ ↦ 2 * δ) 0 := by fun_prop
        exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using hR))
      exact h1.and (h2.and (htend.eventually (lt_mem_nhds hAB)))
    exact hev.exists

private lemma norm_le_of_ofReal_sub_le_logModulusDeficitPi {m : ℕ} {g : (Fin m → ℂ) → ℂ}
    {B C : ℝ} {z : Fin m → ℂ} (hC : 0 < C) (hgzB : ‖g z‖ ≤ B)
    (hle : ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficitPi g B z) :
    ‖g z‖ ≤ C :=
  norm_le_of_ofReal_sub_le_logModulusDeficit (g := fun _ ↦ g z) (z := 0) hC hgzB hle

private lemma ofReal_sub_le_logModulusDeficitPi {m : ℕ} {g : (Fin m → ℂ) → ℂ} {B C : ℝ}
    {z : Fin m → ℂ} (hgz : ‖g z‖ ≤ C) :
    ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficitPi g B z :=
  ofReal_sub_le_logModulusDeficit (g := fun _ ↦ g z) (z := 0) hgz

private lemma norm_le_of_threshold_lt_scaled_deficit_pi {m : ℕ} {g : (Fin m → ℂ) → ℂ}
    {M c A : ℝ} {n : ℕ} {z : Fin m → ℂ}
    (hn_pos : 0 < n) (hc : 0 < c) (hA : 0 < A) (hgz : ‖g z‖ ≤ M ^ n)
    (hlt : ENNReal.ofReal (A * (Real.log M - Real.log c)) <
      ENNReal.ofReal A * (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficitPi g (M ^ n) z)) :
    ‖g z‖ ≤ c ^ n := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  rw [ENNReal.ofReal_mul hA.le] at hlt
  have hlt_def : ENNReal.ofReal (Real.log M - Real.log c) <
      ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficitPi g (M ^ n) z :=
    (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top).1 hlt
  have hdef_n : ENNReal.ofReal (Real.log (M ^ n) - Real.log (c ^ n)) ≤
      logModulusDeficitPi g (M ^ n) z := by
    have hmul := mul_le_mul_right hlt_def.le (ENNReal.ofReal (n : ℝ))
    have hrhs : ENNReal.ofReal (n : ℝ) *
        (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficitPi g (M ^ n) z) =
        logModulusDeficitPi g (M ^ n) z := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hn_real_pos.le,
        mul_inv_cancel₀ hn_real_pos.ne', ENNReal.ofReal_one, one_mul]
    have hlhs : ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (Real.log M - Real.log c) =
        ENNReal.ofReal (Real.log (M ^ n) - Real.log (c ^ n)) := by
      rw [← ENNReal.ofReal_mul hn_real_pos.le, Real.log_pow, Real.log_pow]; ring_nf
    exact hlhs ▸ hrhs ▸ hmul
  exact norm_le_of_ofReal_sub_le_logModulusDeficitPi (pow_pos hc n) hgz hdef_n

private lemma local_eventually_forall_norm_le_ball_pi {m : ℕ} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) {f : ℕ → (Fin m → ℂ) → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ M ^ n)
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ n in atTop, ‖f n z‖ ≤ (r + η) ^ n)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball z₀ δ ⊆ U ∧ ∀ᶠ n in atTop, ∀ z ∈ ball z₀ δ, ‖f n z‖ ≤ (r + ε) ^ n := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  by_cases hMr : M ≤ r + ε
  · refine ⟨R, hR, ball_subset_closedBall.trans hRU, ?_⟩
    filter_upwards [hbdd] with n hn z hz
    exact (hn z (ball_subset_closedBall.trans hRU hz)).trans (pow_le_pow_left₀ hM.le hMr n)
  push Not at hMr
  have hrε4_pos : 0 < r + ε / 4 := by linarith
  have hlog_strict :
      Real.log M - Real.log (r + ε / 2) < Real.log M - Real.log (r + ε / 4) := by
    linarith [Real.log_lt_log hrε4_pos (by linarith : r + ε / 4 < r + ε / 2)]
  obtain ⟨δ, hδ_pos, h2δR, hδ_ineq⟩ := exists_delta_for_hartogs_pi m hR hlog_strict
  have hδU : ball z₀ δ ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  refine ⟨δ, hδ_pos, hδU, ?_⟩
  let B_in : Set (Fin m → ℂ) := ball z₀ (R - 2 * δ)
  have hR2δ_pos : 0 < R - 2 * δ := by linarith
  have hRδ_pos : 0 < R - δ := by linarith
  have hB_in_U : B_in ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  let u : ℕ → (Fin m → ℂ) → ℝ≥0∞ := fun n w ↦
    B_in.indicator (fun w ↦
      if n = 0 then 0 else ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficitPi (f n) (M ^ n) w) w
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦ by
    by_cases hn0 : n = 0
    · simp [u, hn0]
    · have heq : u n = fun w ↦
          ENNReal.ofReal (n : ℝ)⁻¹ * B_in.indicator (logModulusDeficitPi (f n) (M ^ n)) w := by
        ext w; by_cases hw : w ∈ B_in <;> simp [u, hn0, hw]
      rw [heq]
      exact measurable_const.mul
        (measurable_indicator_logModulusDeficitPi (M ^ n) measurableSet_ball hB_in_U
          (hf n).continuousOn)
  have hliminf_pt : ∀ w, B_in.indicator
      (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w ≤
      liminf (fun n ↦ u n w) atTop := by
    intro w
    by_cases hw : w ∈ B_in
    · rw [indicator_of_mem hw]
      refine le_liminf_of_le (f := atTop) (u := fun n ↦ u n w) (h := ?_)
      filter_upwards [eventually_gt_atTop 0, hpt w (hB_in_U hw) (ε / 4) (by positivity)]
        with n hn_pos hfn
      simp only [u, indicator_of_mem hw, hn_pos.ne', ↓reduceIte]
      have hmul := mul_le_mul_right (ofReal_sub_le_logModulusDeficitPi (B := M ^ n) hfn)
        (ENNReal.ofReal (n : ℝ)⁻¹)
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      have hlhs : ENNReal.ofReal (n : ℝ)⁻¹ *
          ENNReal.ofReal (Real.log (M ^ n) - Real.log ((r + ε / 4) ^ n)) =
          ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
        rw [Real.log_pow, Real.log_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hn_real_pos.le)]
        congr 1; field_simp [hn_real_pos.ne']
      exact hlhs ▸ hmul
    · simp [hw]
  have hvol_in : volume B_in = ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ m) := by
    rw [volume_ball_pi z₀ hR2δ_pos, ENNReal.ofReal_pow (by positivity)]
  have hfatou : ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ m) *
      ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) ≤
      liminf (fun n ↦ ∫⁻ w, u n w) atTop := by
    calc ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ m) *
            ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))
        = ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) * volume B_in := by
          rw [hvol_in, mul_comm]
      _ = ∫⁻ w, B_in.indicator
            (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w :=
          (lintegral_indicator_const measurableSet_ball _).symm
      _ ≤ ∫⁻ w, liminf (fun n ↦ u n w) atTop := lintegral_mono hliminf_pt
      _ ≤ liminf (fun n ↦ ∫⁻ w, u n w) atTop := lintegral_liminf_le hu_meas
  let threshold : ℝ := (Real.pi * (R - δ) ^ 2) ^ m * (Real.log M - Real.log (r + ε / 2))
  have hthresh_lt : ENNReal.ofReal threshold <
      ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ m) *
        ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 ?_
    · refine mul_nonneg (by positivity) ?_
      linarith [Real.log_lt_log (by linarith : 0 < r + ε / 2) (by linarith : r + ε / 2 < M)]
    · dsimp only [threshold]
      have hrel : (Real.pi * (R - 2 * δ) ^ 2) ^ m * (Real.log M - Real.log (r + ε / 4)) =
          (Real.pi * (R - δ) ^ 2) ^ m *
            (((R - 2 * δ) / (R - δ)) ^ (2 * m) * (Real.log M - Real.log (r + ε / 4))) := by
        have hsq : ((R - 2 * δ) / (R - δ)) ^ (2 * m) =
            ((R - 2 * δ) ^ 2 / (R - δ) ^ 2) ^ m := by
          rw [pow_mul, div_pow]
        rw [hsq, ← mul_assoc, ← mul_pow]
        congr 2
        field_simp [hRδ_pos.ne']
      rw [hrel]
      exact mul_lt_mul_of_pos_left hδ_ineq (by positivity)
  have hev_int : ∀ᶠ n in atTop, ENNReal.ofReal threshold < ∫⁻ w, u n w :=
    eventually_lt_of_lt_liminf (hthresh_lt.trans_le hfatou)
  filter_upwards [eventually_gt_atTop 0, hbdd, hev_int] with n hn_pos hn_bdd hn_int z hz
  have hz_in : B_in ⊆ ball z (R - δ) := by
    intro w hw
    rw [mem_ball] at hw hz ⊢
    calc dist w z ≤ dist w z₀ + dist z₀ z := dist_triangle w z₀ z
      _ = dist w z₀ + dist z z₀ := by rw [dist_comm z₀ z]
      _ < (R - 2 * δ) + δ := add_lt_add hw hz
      _ = R - δ := by ring
  have hz_cl : closedBall z (R - δ) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])).trans hRU
  have harea := lintegral_ball_pi_logModulusDeficit_le hU (hf n) hRδ_pos hz_cl
    fun w hw ↦ hn_bdd w (hz_cl (ball_subset_closedBall hw))
  have hu_le : ∫⁻ w, u n w ≤
      ENNReal.ofReal ((Real.pi * (R - δ) ^ 2) ^ m) *
        (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficitPi (f n) (M ^ n) z) := by
    calc ∫⁻ w, u n w
        = ∫⁻ w in B_in,
            ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficitPi (f n) (M ^ n) w := by
          dsimp only [u]; simp only [hn_pos.ne', ↓reduceIte]
          exact lintegral_indicator measurableSet_ball _
      _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ w in B_in, logModulusDeficitPi (f n) (M ^ n) w :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ w in ball z (R - δ), logModulusDeficitPi (f n) (M ^ n) w :=
          mul_le_mul_right (lintegral_mono_set hz_in) _
      _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ *
            (ENNReal.ofReal (Real.pi * (R - δ) ^ 2) ^ m * logModulusDeficitPi (f n) (M ^ n) z) :=
          mul_le_mul_right harea _
      _ = ENNReal.ofReal ((Real.pi * (R - δ) ^ 2) ^ m) *
            (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficitPi (f n) (M ^ n) z) := by
          rw [ENNReal.ofReal_pow (by positivity)]; ring
  have hnorm_half : ‖f n z‖ ≤ (r + ε / 2) ^ n :=
    norm_le_of_threshold_lt_scaled_deficit_pi hn_pos (by linarith) (by positivity)
      (hn_bdd z (hδU hz)) (hn_int.trans_le hu_le)
  exact hnorm_half.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)

/-- **Hartogs's lemma for holomorphic sequences on `Fin m → ℂ`.** -/
theorem eventually_forall_norm_le_of_limsup_norm_le_pi {m : ℕ} {U K : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : ℕ → (Fin m → ℂ) → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ M ^ n)
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ n in atTop, ‖f n z‖ ≤ (r + η) ^ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ (r + ε) ^ n := by
  have hloc : ∀ z ∈ K, ∃ δ > 0, ball z δ ⊆ U ∧
      ∀ᶠ n in atTop, ∀ w ∈ ball z δ, ‖f n w‖ ≤ (r + ε) ^ n :=
    fun z hz ↦ local_eventually_forall_norm_le_ball_pi hU hf hM hr hbdd hpt (hKU hz) hε
  choose! δ hδ_pos _ hδ_ev using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun z ↦ ball z (δ z))
    fun z hz ↦ ball_mem_nhds z (hδ_pos z hz)
  have hall : ∀ᶠ n in atTop, ∀ z ∈ t, ∀ w ∈ ball z (δ z), ‖f n w‖ ≤ (r + ε) ^ n :=
    (eventually_all_finset t).2 fun z hz ↦ hδ_ev z (htK z hz)
  filter_upwards [hall] with n hn w hw
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hcover hw)
  exact hn z hzt w hwz

end PolydiscDeficit

/-! ### Hartogs's holomorphic disc extension lemma over `Fin m → ℂ` -/

section PolydiscDiscExtension

private lemma eventually_norm_circleLaurentCoeff_le_of_slice_pi {V : Set ℂ} (hV : IsOpen V)
    {w₀ : ℂ} {r₁ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hballV : ball w₀ R ⊆ V)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ‖TauCeti.circleLaurentCoeff g w₀ r₁ n‖ ≤ (R⁻¹ + η) ^ n := by
  have hR_pos : 0 < R := hr₁.trans hr₁R
  have htend_inv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[<] R) (𝓝 R⁻¹) :=
    (continuousAt_inv₀ hR_pos.ne').continuousWithinAt.tendsto
  have hev_t : ∀ᶠ t in 𝓝[<] R, r₁ < t ∧ t < R ∧ t⁻¹ < R⁻¹ + η := by
    have h1 : ∀ᶠ t in 𝓝[<] R, r₁ < t :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (lt_mem_nhds hr₁R)
    have h2 : ∀ᶠ t in 𝓝[<] R, t < R := self_mem_nhdsWithin
    exact h1.and (h2.and (htend_inv.eventually (gt_mem_nhds (by linarith))))
  obtain ⟨t, hr₁t, htR, ht_inv⟩ := hev_t.exists
  have ht_pos : 0 < t := hr₁.trans hr₁t
  have hcl_t : closedBall w₀ t ⊆ V := (closedBall_subset_ball htR).trans hballV
  have hg_cont : ContinuousOn g (sphere w₀ t) :=
    hg.continuousOn.mono (sphere_subset_closedBall.trans hcl_t)
  obtain ⟨B, hB⟩ := (isCompact_sphere w₀ t).exists_bound_of_continuousOn hg_cont
  let B' : ℝ := max B 1
  have hratio_lt1 : t⁻¹ / (R⁻¹ + η) < 1 := (div_lt_one (by positivity)).2 ht_inv
  have hpow_ev : ∀ᶠ n in atTop, B' * (t⁻¹ / (R⁻¹ + η)) ^ n ≤ 1 := by
    have ht0 : Tendsto (fun n : ℕ ↦ B' * (t⁻¹ / (R⁻¹ + η)) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1).const_mul B'
    exact (tendsto_order.1 ht0).2 1 zero_lt_one |>.mono fun _ h ↦ h.le
  filter_upwards [hpow_ev] with n hn_pow
  have heq_coeff :
      TauCeti.circleLaurentCoeff g w₀ r₁ n = TauCeti.circleLaurentCoeff g w₀ t n :=
    (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      hr₁ hr₁t.le countable_empty (hg.continuousOn.mono fun w hw ↦ hcl_t hw.1)
      (fun w hw ↦ hg.differentiableAt (hV.mem_nhds (hcl_t (ball_subset_closedBall hw.1.1))))
      (n : ℤ)).symm
  rw [heq_coeff]
  have hle_t := TauCeti.norm_circleLaurentCoeff_le ht_pos.le
    (fun ζ hζ ↦ (hB ζ hζ).trans (le_max_left B 1)) (n : ℤ)
  rw [zpow_neg, zpow_natCast, ← inv_pow] at hle_t
  have hpos_rη : 0 < R⁻¹ + η := by positivity
  calc ‖TauCeti.circleLaurentCoeff g w₀ t n‖
      ≤ B' * t⁻¹ ^ n := hle_t
    _ = (B' * (t⁻¹ / (R⁻¹ + η)) ^ n) * (R⁻¹ + η) ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hpos_rη.ne')]
    _ ≤ 1 * (R⁻¹ + η) ^ n := mul_le_mul_of_nonneg_right hn_pow (by positivity)
    _ = (R⁻¹ + η) ^ n := one_mul _

private lemma tendstoUniformlyOn_circleLaurentCoeff_series_pi {m : ℕ} {G : Set (Fin m → ℂ)}
    {V : Set ℂ} (hV : IsOpen V) {z₀ : Fin m → ℂ} {w₀ : ℂ} {r₁ ρ R_mid R ρ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hρ : 0 < ρ) (hρ_mid : ρ < R_mid) (hmid_R : R_mid < R)
    (hballV : ball w₀ R ⊆ V) (hsubG : ball z₀ ρ₂ ⊆ G) {f : (Fin m → ℂ) × ℂ → ℂ}
    (hf_slice : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V)
    (hhartogs : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall z₀ ρ₂,
      ‖TauCeti.circleLaurentCoeff (fun ζ ↦ f (z, ζ)) w₀ r₁ n‖ ≤ R_mid⁻¹ ^ n) :
    TendstoUniformlyOn
      (fun N (p : (Fin m → ℂ) × ℂ) ↦
        ∑ n ∈ Finset.range N,
          TauCeti.circleLaurentCoeff (fun ζ ↦ f (p.1, ζ)) w₀ r₁ n * (p.2 - w₀) ^ n)
      f atTop (ball z₀ ρ₂ ×ˢ ball w₀ ρ) := by
  let c : ℕ → (Fin m → ℂ) → ℂ := fun n z ↦
    TauCeti.circleLaurentCoeff (fun ζ ↦ f (z, ζ)) w₀ r₁ n
  let Ω : Set ((Fin m → ℂ) × ℂ) := ball z₀ ρ₂ ×ˢ ball w₀ ρ
  let S_N : ℕ → (Fin m → ℂ) × ℂ → ℂ := fun N p ↦
    ∑ n ∈ Finset.range N, c n p.1 * (p.2 - w₀) ^ n
  have hR_mid_pos : 0 < R_mid := hρ.trans hρ_mid
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hhartogs
  let q : ℝ := ρ / R_mid
  have hq_nonneg : 0 ≤ q := div_nonneg hρ.le hR_mid_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hR_mid_pos).2 hρ_mid
  have hhasSum_f : ∀ p ∈ Ω, HasSum (fun n : ℕ ↦ c n p.1 * (p.2 - w₀) ^ n) (f p) := by
    intro p hp
    have hzpG : p.1 ∈ G := hsubG hp.1
    have hcl_mid : closedBall w₀ R_mid ⊆ V := (closedBall_subset_ball hmid_R).trans hballV
    have hf_p1 : DifferentiableOn ℂ (fun ζ ↦ f (p.1, ζ)) (closedBall w₀ R_mid) :=
      (hf_slice p.1 hzpG).mono hcl_mid
    have hc_int : CircleIntegrable (fun ζ ↦ f (p.1, ζ)) w₀ R_mid :=
      (hf_p1.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR_mid_pos.le
    have hp2_mid : p.2 ∈ ball w₀ R_mid := ball_subset_ball hρ_mid.le hp.2
    have hsum := TauCeti.hasSum_circleLaurentCoeff_natCast hc_int hp2_mid
    have hcauchy : (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(w₀, R_mid), (ζ - p.2)⁻¹ • f (p.1, ζ) = f p :=
      (hf_p1.mono closure_ball_subset_closedBall).diffContOnCl
        |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hp2_mid
    rw [hcauchy] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    have heq_c : TauCeti.circleLaurentCoeff (fun ζ ↦ f (p.1, ζ)) w₀ R_mid n = c n p.1 := by
      rcases le_or_gt r₁ R_mid with hle_r | hgt_r
      · exact TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
          hr₁ hle_r countable_empty
          ((hf_slice p.1 hzpG).continuousOn.mono fun w hw ↦ hcl_mid hw.1)
          (fun w hw ↦ (hf_slice p.1 hzpG).differentiableAt
            (hV.mem_nhds (hcl_mid (ball_subset_closedBall hw.1.1)))) (n : ℤ)
      · have hcl_r1 : closedBall w₀ r₁ ⊆ V := (closedBall_subset_ball hr₁R).trans hballV
        exact (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
          hR_mid_pos hgt_r.le countable_empty
          ((hf_slice p.1 hzpG).continuousOn.mono fun w hw ↦ hcl_r1 hw.1)
          (fun w hw ↦ (hf_slice p.1 hzpG).differentiableAt
            (hV.mem_nhds (hcl_r1 (ball_subset_closedBall hw.1.1)))) (n : ℤ)).symm
    rw [heq_c, smul_eq_mul, mul_comm]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have ht0 : Tendsto (fun N : ℕ ↦ q ^ N / (1 - q)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).div_const (1 - q)
  filter_upwards [eventually_ge_atTop N₀, (tendsto_order.1 ht0).2 ε hε] with N hNN₀ hNε p hp
  rw [dist_eq_norm]
  have hshift : HasSum (fun k : ℕ ↦ c (k + N) p.1 * (p.2 - w₀) ^ (k + N)) (f p - S_N N p) := by
    simpa [S_N] using (hasSum_nat_add_iff' N).2 (hhasSum_f p hp)
  have hterm_le : ∀ k : ℕ, ‖c (k + N) p.1 * (p.2 - w₀) ^ (k + N)‖ ≤ q ^ N * q ^ k := by
    intro k
    have hc_le : ‖c (k + N) p.1‖ ≤ R_mid⁻¹ ^ (k + N) :=
      hN₀ (k + N) (Nat.le_add_left_of_le hNN₀) p.1 (ball_subset_closedBall hp.1)
    have hw_le : ‖p.2 - w₀‖ ≤ ρ := (mem_ball_iff_norm.1 hp.2).le
    rw [norm_mul, norm_pow]
    calc ‖c (k + N) p.1‖ * ‖p.2 - w₀‖ ^ (k + N)
        ≤ R_mid⁻¹ ^ (k + N) * ρ ^ (k + N) :=
          mul_le_mul hc_le (pow_le_pow_left₀ (norm_nonneg _) hw_le _) (by positivity)
            (by positivity)
      _ = q ^ (k + N) := by dsimp only [q]; rw [div_eq_mul_inv, mul_comm ρ, mul_pow]
      _ = q ^ N * q ^ k := by rw [add_comm k N, pow_add]
  have hgeom : HasSum (fun k : ℕ ↦ q ^ N * q ^ k) (q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq_nonneg hq_lt1).mul_left (q ^ N)
  have hnorm_tail : ‖f p - S_N N p‖ ≤ q ^ N / (1 - q) := by
    rw [← hshift.tsum_eq, div_eq_mul_inv, ← hgeom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hshift.summable.norm).trans
      (Summable.tsum_le_tsum hterm_le hshift.summable.norm hgeom.summable)
  exact hnorm_tail.trans_lt hNε

private lemma differentiableOn_prod_ball_of_differentiableOn_smaller_ball_pi {m : ℕ}
    {G : Set (Fin m → ℂ)} {V : Set ℂ} (hG : IsOpen G) (hV : IsOpen V) {w₀ : ℂ} {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ ≤ R) (hballV : ball w₀ R ⊆ V) {f : (Fin m → ℂ) × ℂ → ℂ}
    (hf_joint : DifferentiableOn ℂ f (G ×ˢ ball w₀ r₀))
    (hf_slice : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) :
    DifferentiableOn ℂ f (G ×ˢ ball w₀ R) := by
  intro p₀ hp₀
  rcases p₀ with ⟨z₀, w₁⟩
  rcases hp₀ with ⟨hz₀G, hw₁R⟩
  have hR_pos : 0 < R := hr₀.trans_le hrR
  obtain ⟨ρ₁, hρ₁_pos, hρ₁G⟩ := nhds_basis_closedBall.mem_iff.1 (hG.mem_nhds hz₀G)
  let ρ : ℝ := (max (dist w₁ w₀) (r₀ / 2) + R) / 2
  have hw₁_lt_R : dist w₁ w₀ < R := hw₁R
  have hρ_gt_w₁ : dist w₁ w₀ < ρ := by dsimp only [ρ]; linarith [le_max_left (dist w₁ w₀) (r₀ / 2)]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [le_max_right (dist w₁ w₀) (r₀ / 2)]
  have hρ_lt_R : ρ < R := by
    dsimp only [ρ]; linarith [max_lt hw₁_lt_R (by linarith : r₀ / 2 < R)]
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀
  have hr₁_lt_r₀ : r₁ < r₀ := half_lt_self hr₀
  let c : ℕ → (Fin m → ℂ) → ℂ := fun n z ↦
    TauCeti.circleLaurentCoeff (fun ζ ↦ f (z, ζ)) w₀ r₁ n
  have hc_anal : ∀ n, AnalyticOnNhd ℂ (c n) G := by
    intro n
    simp_rw [c, TauCeti.circleLaurentCoeff_def]
    refine analyticOnNhd_const.smul
      (TauCeti.analyticOnNhd_circleIntegral (V := Fin m → ℂ) (E := ℂ) (c := w₀) (R := r₁)
        (f := fun b : (Fin m → ℂ) × ℂ ↦ (b.2 - w₀) ^ (-(n : ℤ) - 1) • f b) fun b hb ↦ ?_)
    have hsp : b.2 ∈ sphere w₀ r₁ := by simpa [abs_of_pos hr₁_pos] using hb.2
    have hne : b.2 - w₀ ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hsp hr₁_pos.ne')
    have hb_in : b ∈ G ×ˢ ball w₀ r₀ := ⟨hb.1, sphere_subset_ball hr₁_lt_r₀ hsp⟩
    have hf_anal : AnalyticAt ℂ f b :=
      (hf_joint.analyticOnNhd_of_finiteDimensional (hG.prod isOpen_ball)) b hb_in
    exact ((analyticAt_snd.sub analyticAt_const).zpow hne).smul hf_anal
  have hc_diff : ∀ n, DifferentiableOn ℂ (c n) G := fun n ↦ (hc_anal n).differentiableOn
  have hK_prod : IsCompact (closedBall z₀ ρ₁ ×ˢ sphere w₀ r₁) :=
    (isCompact_closedBall z₀ ρ₁).prod (isCompact_sphere w₀ r₁)
  have hf_cont_K : ContinuousOn f (closedBall z₀ ρ₁ ×ˢ sphere w₀ r₁) :=
    hf_joint.continuousOn.mono (prod_mono hρ₁G (sphere_subset_ball hr₁_lt_r₀))
  obtain ⟨C₀, hC₀⟩ := hK_prod.exists_bound_of_continuousOn hf_cont_K
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC_ge1 : 1 ≤ C := le_max_right C₀ 1
  let M : ℝ := C * r₁⁻¹
  have hM_pos : 0 < M := mul_pos hC_pos (inv_pos.2 hr₁_pos)
  have hc_bdd : ∀ᶠ n in atTop, ∀ z ∈ ball z₀ ρ₁, ‖c n z‖ ≤ M ^ n := by
    filter_upwards [eventually_gt_atTop 0] with n hn_pos z hz
    have hz_cl : z ∈ closedBall z₀ ρ₁ := ball_subset_closedBall hz
    have hle := TauCeti.norm_circleLaurentCoeff_le hr₁_pos.le
      (fun ζ hζ ↦ (hC₀ (z, ζ) ⟨hz_cl, hζ⟩).trans (le_max_left C₀ 1)) (n : ℤ)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
    calc ‖c n z‖ ≤ C * r₁⁻¹ ^ n := hle
      _ ≤ C ^ n * r₁⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hC_ge1 hn_pos.ne') (by positivity)
      _ = M ^ n := (mul_pow C r₁⁻¹ n).symm
  have hc_pt : ∀ z ∈ ball z₀ ρ₁, ∀ η > 0, ∀ᶠ n in atTop, ‖c n z‖ ≤ (R⁻¹ + η) ^ n :=
    fun z hz _ hη ↦ eventually_norm_circleLaurentCoeff_le_of_slice_pi hV hr₁_pos
      (hr₁_lt_r₀.trans_le hrR) hballV (hf_slice z (hρ₁G (ball_subset_closedBall hz))) hη
  let K₁ : Set (Fin m → ℂ) := closedBall z₀ (ρ₁ / 2)
  have hK₁_compact : IsCompact K₁ := isCompact_closedBall z₀ (ρ₁ / 2)
  have hK₁_sub : K₁ ⊆ ball z₀ ρ₁ := closedBall_subset_ball (half_lt_self hρ₁_pos)
  let R_mid : ℝ := (ρ + R) / 2
  have hR_mid_gt_ρ : ρ < R_mid := by dsimp only [R_mid]; linarith
  have hR_mid_lt_R : R_mid < R := by dsimp only [R_mid]; linarith
  have hR_mid_pos : 0 < R_mid := hρ_pos.trans hR_mid_gt_ρ
  have hε_hartogs : 0 < R_mid⁻¹ - R⁻¹ := sub_pos.2 (inv_strictAnti₀ hR_mid_pos hR_mid_lt_R)
  have hhartogs := eventually_forall_norm_le_of_limsup_norm_le_pi isOpen_ball hK₁_compact hK₁_sub
    (fun n ↦ (hc_diff n).mono (ball_subset_closedBall.trans hρ₁G))
    hM_pos (inv_nonneg.2 hR_pos.le) hc_bdd hc_pt hε_hartogs
  rw [add_sub_cancel] at hhartogs
  let Ω : Set ((Fin m → ℂ) × ℂ) := ball z₀ (ρ₁ / 2) ×ˢ ball w₀ ρ
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hp₀_Ω : (z₀, w₁) ∈ Ω := ⟨mem_ball_self (half_pos hρ₁_pos), hρ_gt_w₁⟩
  let S_N : ℕ → (Fin m → ℂ) × ℂ → ℂ := fun N p ↦
    ∑ n ∈ Finset.range N, c n p.1 * (p.2 - w₀) ^ n
  have hsubG : ball z₀ (ρ₁ / 2) ⊆ G :=
    (ball_subset_closedBall.trans hK₁_sub).trans (ball_subset_closedBall.trans hρ₁G)
  have hS_diff : ∀ N, DifferentiableOn ℂ (S_N N) Ω := by
    intro N
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    have hc_comp : DifferentiableOn ℂ (fun q : (Fin m → ℂ) × ℂ ↦ c n q.1) Ω :=
      (hc_diff n).comp differentiable_fst.differentiableOn fun q hq ↦ hsubG hq.1
    have hw_pow : DifferentiableOn ℂ (fun q : (Fin m → ℂ) × ℂ ↦ (q.2 - w₀) ^ n) Ω :=
      ((differentiable_snd.sub_const w₀).pow n).differentiableOn
    exact hc_comp.mul hw_pow
  have htend_unif : TendstoUniformlyOn S_N f atTop Ω :=
    tendstoUniformlyOn_circleLaurentCoeff_series_pi hV hr₁_pos (hr₁_lt_r₀.trans_le hrR) hρ_pos
      hR_mid_gt_ρ hR_mid_lt_R hballV hsubG hf_slice hhartogs
  have hf_diff_Ω : DifferentiableOn ℂ f Ω :=
    htend_unif.differentiableOn (Eventually.of_forall hS_diff) hΩ_open
  exact (hf_diff_Ω.differentiableAt (hΩ_open.mem_nhds hp₀_Ω)).differentiableWithinAt

/-- **Hartogs's holomorphic disc extension lemma over `Fin m → ℂ`.** -/
theorem differentiableOn_prod_of_differentiableOn_ball_and_slice_pi {m : ℕ}
    {G : Set (Fin m → ℂ)} {V : Set ℂ} (hG : IsOpen G) (hV : IsOpen V) (hV_conn : IsPreconnected V)
    {w₀ : ℂ} (hw₀ : w₀ ∈ V) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀V : ball w₀ r₀ ⊆ V)
    {f : (Fin m → ℂ) × ℂ → ℂ} (hf_ball : DifferentiableOn ℂ f (G ×ˢ ball w₀ r₀))
    (hf_slice : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) :
    DifferentiableOn ℂ f (G ×ˢ V) := by
  let W : Set ℂ := {w ∈ V | ∃ ρ > 0, ball w ρ ⊆ V ∧ DifferentiableOn ℂ f (G ×ˢ ball w ρ)}
  have hw₀W : w₀ ∈ W := ⟨hw₀, r₀, hr₀, hr₀V, hf_ball⟩
  have hW_open : IsOpen W := by
    refine isOpen_iff_forall_mem_open.2 fun w ⟨_, ρ, hρ, hρV, hfρ⟩ ↦
      ⟨ball w ρ, fun w' hw' ↦ ?_, isOpen_ball, mem_ball_self hρ⟩
    have hsub : ball w' (ρ - dist w' w) ⊆ ball w ρ := ball_subset_ball' (by linarith)
    exact ⟨hρV hw', ρ - dist w' w, sub_pos.2 hw', hsub.trans hρV,
      hfρ.mono (prod_mono Subset.rfl hsub)⟩
  have hVW_open : IsOpen (V \ W) := by
    refine isOpen_iff_forall_mem_open.2 fun w hw ↦ ?_
    rcases Metric.isOpen_iff.1 hV w hw.1 with ⟨R, hR, hRV⟩
    refine ⟨ball w (R / 2), fun w' hw' ↦ ?_, isOpen_ball, mem_ball_self (half_pos hR)⟩
    refine ⟨hRV (ball_subset_ball (half_le_self hR.le) hw'), fun ⟨_, ρ, hρ, _, hfρ⟩ ↦ hw.2 ?_⟩
    have hball_w' : ball w' (R / 2) ⊆ V :=
      (ball_subset_ball' (by linarith [mem_ball.1 hw'])).trans hRV
    have hf_big : DifferentiableOn ℂ f (G ×ˢ ball w' (R / 2)) :=
      differentiableOn_prod_ball_of_differentiableOn_smaller_ball_pi hG hV
        (lt_min hρ (half_pos hR)) (min_le_right ρ (R / 2)) hball_w'
        (hfρ.mono (prod_mono Subset.rfl (ball_subset_ball (min_le_left ρ (R / 2))))) hf_slice
    have hw_in : w ∈ ball w' (R / 2) := by rwa [mem_ball, dist_comm]
    have hsub : ball w (R / 2 - dist w w') ⊆ ball w' (R / 2) := ball_subset_ball' (by linarith)
    exact ⟨hw.1, R / 2 - dist w w', sub_pos.2 hw_in, hsub.trans hball_w',
      hf_big.mono (prod_mono Subset.rfl hsub)⟩
  have hV_sub_W : V ⊆ W := by
    have hcov : V ⊆ W ∪ (V \ W) := fun x hx ↦ by
      by_cases hxW : x ∈ W
      · exact Or.inl hxW
      · exact Or.inr ⟨hx, hxW⟩
    rcases hV_conn.subset_or_subset hW_open hVW_open disjoint_sdiff_self_right hcov with h | h
    · exact h
    · exact False.elim ((h hw₀).2 hw₀W)
  intro p hp
  rcases hV_sub_W hp.2 with ⟨_, ρ, hρ, _, hfρ⟩
  exact (hfρ.differentiableAt ((hG.prod isOpen_ball).mem_nhds ⟨hp.1, mem_ball_self hρ⟩))
    |>.differentiableWithinAt

end PolydiscDiscExtension

/-! ### Hartogs's separate analyticity theorem -/

section HartogsSeparateTheorem

private lemma norm_deriv_le_div_of_forall_mem_closedBall {g : ℂ → ℂ} {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (closedBall c r))
    (hb : ∀ w ∈ sphere c r, ‖g w‖ ≤ M) :
    ‖deriv g c‖ ≤ M / r := by
  have hdiff : DiffContOnCl ℂ g (ball c r) :=
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
  let rNN : ℝ≥0 := ⟨r, hr.le⟩
  have hrNN : 0 < rNN := hr
  have hps := hdiff.hasFPowerSeriesOnBall (R := rNN) hrNN
  have hderiv : deriv g c =
      (2 * ↑Real.pi * Complex.I)⁻¹ • ∮ ζ in C(c, r), ((ζ - c)⁻¹ • (ζ - c)⁻¹ • g ζ) := by
    have h1 : deriv g c =
        (2 * ↑Real.pi * Complex.I)⁻¹ •
          ∮ ζ in C(c, (rNN : ℝ)), ((ζ - c)⁻¹ • (ζ - c)⁻¹ • g ζ) := by
      simpa [cauchyPowerSeries] using hps.hasFPowerSeriesAt.deriv
    exact h1
  rw [hderiv, norm_smul, norm_inv]
  have hpi : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hpi]
  have hbound : ∀ ζ ∈ sphere c r, ‖(ζ - c)⁻¹ • (ζ - c)⁻¹ • g ζ‖ ≤ M / r ^ 2 := by
    intro ζ hζ
    have hdist : ‖ζ - c‖ = r := by simpa [mem_sphere_iff_norm] using hζ
    rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_inv, hdist]
    have hM := hb ζ hζ
    calc r⁻¹ * (r⁻¹ * ‖g ζ‖)
        ≤ r⁻¹ * (r⁻¹ * M) := by gcongr
      _ = M / r ^ 2 := by ring
  have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hr.le hbound
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(c, r), (ζ - c)⁻¹ • (ζ - c)⁻¹ • g ζ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / r ^ 2)) :=
        mul_le_mul_of_nonneg_left (by simpa [abs_of_pos hr, mul_assoc] using hint_le)
          (by positivity)
    _ = M / r := by field_simp [Real.pi_pos.ne', hr.ne']

private lemma baire_uniform_bound_on_subball {m : ℕ} {P : Set (Fin m → ℂ)} (hP : IsOpen P)
    (hPne : P.Nonempty) {w₀ : ℂ} {R : ℝ} (_hR : 0 < R) {g : (Fin m → ℂ) × ℂ → ℂ}
    (hg_u : ∀ w ∈ closedBall w₀ R, ContinuousOn (fun u ↦ g (u, w)) P)
    (hg_w : ∀ u ∈ P, ContinuousOn (fun w ↦ g (u, w)) (closedBall w₀ R)) :
    ∃ u₁ ∈ P, ∃ r₁ > 0, ∃ M : ℝ, 0 ≤ M ∧ ball u₁ r₁ ⊆ P ∧
      ∀ u ∈ ball u₁ r₁, ∀ w ∈ closedBall w₀ R, ‖g (u, w)‖ ≤ M := by
  have : BaireSpace P := hP.baireSpace
  have : Nonempty P := hPne.to_subtype
  let E : ℕ → Set P := fun k ↦ {u : P | ∀ w ∈ closedBall w₀ R, ‖g (u.1, w)‖ ≤ k}
  have hE_closed : ∀ k : ℕ, IsClosed (E k) := by
    intro k
    have heq : E k = ⋂ w ∈ closedBall w₀ R, {u : P | ‖g (u.1, w)‖ ≤ k} := by
      ext u; simp [E]
    rw [heq]
    refine isClosed_biInter fun w hw ↦ ?_
    have hcont : Continuous (fun u : P ↦ ‖g (u.1, w)‖) :=
      (continuousOn_univ.1 ((hg_u w hw).comp continuous_subtype_val.continuousOn
        fun u _ ↦ u.2)).norm
    exact isClosed_le hcont continuous_const
  have hE_cover : ⋃ k : ℕ, E k = univ := by
    refine eq_univ_iff_forall.2 fun u ↦ ?_
    obtain ⟨B, hB⟩ := (isCompact_closedBall w₀ R).exists_bound_of_continuousOn (hg_w u.1 u.2)
    obtain ⟨k, hk⟩ := exists_nat_ge B
    exact mem_iUnion.2 ⟨k, fun w hw ↦ (hB w hw).trans hk⟩
  obtain ⟨k, u₁_sub, hu₁_int⟩ := nonempty_interior_of_iUnion_of_closed hE_closed hE_cover
  have hsub_open : IsOpen (Subtype.val '' interior (E k) : Set (Fin m → ℂ)) :=
    hP.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hu₁_mem : u₁_sub.1 ∈ Subtype.val '' interior (E k) := ⟨u₁_sub, hu₁_int, rfl⟩
  obtain ⟨r₁, hr₁, hball_sub⟩ := Metric.isOpen_iff.1 hsub_open u₁_sub.1 hu₁_mem
  refine ⟨u₁_sub.1, u₁_sub.2, r₁, hr₁, k, Nat.cast_nonneg k, ?_, ?_⟩
  · intro u hu
    rcases hball_sub hu with ⟨u', _, rfl⟩
    exact u'.2
  · intro u hu w hw
    rcases hball_sub hu with ⟨u', hu', rfl⟩
    exact interior_subset hu' w hw

private noncomputable def coordSwapEquiv {m : ℕ} (j : Fin m) :
    ((Fin m → ℂ) × ℂ) ≃L[ℂ] ((Fin m → ℂ) × ℂ) where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := by
    rcases p with ⟨u, w⟩
    ext i <;> simp [Function.update_apply]
    split_ifs with h <;> simp [h]
  right_inv p := by
    rcases p with ⟨u, w⟩
    ext i <;> simp [Function.update_apply]
    split_ifs with h <;> simp [h]
  map_add' p q := by
    ext i <;> simp [Function.update_apply]
    split_ifs <;> rfl
  map_smul' c p := by
    ext i <;> simp [Function.update_apply]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ((continuous_apply j).comp continuous_fst)
    refine continuous_pi fun i ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Function.update_apply, ↓reduceIte]; fun_prop
    · simp only [Function.update_apply, hij, ↓reduceIte]; fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ ((continuous_apply j).comp continuous_fst)
    refine continuous_pi fun i ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Function.update_apply, ↓reduceIte]; fun_prop
    · simp only [Function.update_apply, hij, ↓reduceIte]; fun_prop

private lemma differentiableOn_polydisc_extend_coords {m : ℕ} {z₀' u₁ : Fin m → ℂ} {R r₁ : ℝ}
    {w₀ : ℂ} {r_w : ℝ} (hR : 0 < R) (hr₁ : 0 < r₁) (_hr_w : 0 < r_w)
    (hball_sub : ball u₁ r₁ ⊆ ball z₀' R) {g : (Fin m → ℂ) × ℂ → ℂ}
    (hg_small : DifferentiableOn ℂ g (ball u₁ r₁ ×ˢ ball w₀ r_w))
    (hg_u : ∀ w ∈ ball w₀ r_w, DifferentiableOn ℂ (fun u ↦ g (u, w)) (ball z₀' R)) :
    DifferentiableOn ℂ g (ball z₀' R ×ˢ ball w₀ r_w) := by
  let S : ℕ → Set (Fin m → ℂ) := fun k ↦
    {u : Fin m → ℂ | ∀ i : Fin m, (i : ℕ) < k → dist (u i) (z₀' i) < R} ∩
    {u : Fin m → ℂ | ∀ i : Fin m, k ≤ (i : ℕ) → dist (u i) (u₁ i) < r₁}
  have hS_step : ∀ k : ℕ, DifferentiableOn ℂ g (S k ×ˢ ball w₀ r_w) := by
    intro k
    induction k with
    | zero =>
      have hS0 : S 0 = ball u₁ r₁ := by
        ext u
        simp [S, ball_pi u₁ hr₁]
      rwa [hS0]
    | succ k ih =>
      by_cases hkm : k < m
      · let j : Fin m := ⟨k, hkm⟩
        let e := coordSwapEquiv j
        let G_k : Set (Fin m → ℂ) :=
          {v : Fin m → ℂ | (∀ i : Fin m, (i : ℕ) < k → dist (v i) (z₀' i) < R) ∧
            (∀ i : Fin m, k + 1 ≤ (i : ℕ) → dist (v i) (u₁ i) < r₁) ∧
            dist (v j) w₀ < r_w}
        have hG_k_open : IsOpen G_k := by
          have h1 : IsOpen {v : Fin m → ℂ | ∀ i : Fin m, (i : ℕ) < k → dist (v i) (z₀' i) < R} := by
            have heq : {v : Fin m → ℂ | ∀ i : Fin m, (i : ℕ) < k → dist (v i) (z₀' i) < R} =
                ⋂ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
                  (fun v : Fin m → ℂ ↦ v i) ⁻¹' ball (z₀' i) R := by
              ext v; simp
            rw [heq]
            refine isOpen_biInter_finset fun i _ ↦ ?_
            exact isOpen_ball.preimage (continuous_apply i)
          have h2 :
              IsOpen {v : Fin m → ℂ | ∀ i : Fin m, k + 1 ≤ (i : ℕ) → dist (v i) (u₁ i) < r₁} := by
            have heq :
                {v : Fin m → ℂ | ∀ i : Fin m, k + 1 ≤ (i : ℕ) → dist (v i) (u₁ i) < r₁} =
                ⋂ i ∈ Finset.univ.filter (fun i : Fin m ↦ k + 1 ≤ (i : ℕ)),
                  (fun v : Fin m → ℂ ↦ v i) ⁻¹' ball (u₁ i) r₁ := by
              ext v; simp
            rw [heq]
            refine isOpen_biInter_finset fun i _ ↦ ?_
            exact isOpen_ball.preimage (continuous_apply i)
          have h3 : IsOpen {v : Fin m → ℂ | dist (v j) w₀ < r_w} := by
            change IsOpen ((fun v : Fin m → ℂ ↦ v j) ⁻¹' ball w₀ r_w)
            exact isOpen_ball.preimage (continuous_apply j)
          exact h1.inter (h2.inter h3)
        have hu₁_mem_P : u₁ ∈ ball z₀' R := hball_sub (mem_ball_self hr₁)
        have hu₁j_mem : u₁ j ∈ ball (z₀' j) R := by
          rw [ball_pi z₀' hR, mem_univ_pi] at hu₁_mem_P
          exact hu₁_mem_P j
        have hr₁_sub : ball (u₁ j) r₁ ⊆ ball (z₀' j) R := by
          intro ζ hζ
          let u_test : Fin m → ℂ := Function.update u₁ j ζ
          have hu_test : u_test ∈ ball u₁ r₁ := by
            rw [ball_pi u₁ hr₁, mem_univ_pi]
            intro i
            by_cases hij : i = j
            · subst hij; simpa [u_test] using hζ
            · have hself : u₁ i ∈ ball (u₁ i) r₁ := mem_ball_self hr₁
              simpa [u_test, hij] using hself
          have hu_P := hball_sub hu_test
          rw [ball_pi z₀' hR, mem_univ_pi] at hu_P
          simpa [u_test] using hu_P j
        have he_maps_k : ∀ p ∈ G_k ×ˢ ball (u₁ j) r₁, e p ∈ S k ×ˢ ball w₀ r_w := by
          rintro ⟨v, ζ⟩ ⟨⟨hv1, hv2, hvw⟩, hζ⟩
          refine ⟨⟨fun i hik ↦ ?_, fun i hki ↦ ?_⟩, ?_⟩
          · have hij : i ≠ j := fun h ↦ by subst h; exact (lt_irrefl k) hik
            simpa [e, coordSwapEquiv, hij] using hv1 i hik
          · by_cases hij : i = j
            · subst hij; simpa [e, coordSwapEquiv] using hζ
            · have hki1 : k + 1 ≤ (i : ℕ) := by
                have hne : (i : ℕ) ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              simpa [e, coordSwapEquiv, hij] using hv2 i hki1
          · simpa [e, coordSwapEquiv] using hvw
        have hg_ball_k : DifferentiableOn ℂ (fun p ↦ g (e p)) (G_k ×ˢ ball (u₁ j) r₁) :=
          ih.comp e.toContinuousLinearMap.differentiable.differentiableOn he_maps_k
        have hg_slice_k : ∀ v ∈ G_k,
            DifferentiableOn ℂ (fun ζ ↦ g (e (v, ζ))) (ball (z₀' j) R) := by
          intro v hv
          rcases hv with ⟨hv1, hv2, hvw⟩
          let L : ℂ →L[ℂ] (Fin m → ℂ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun ζ ↦ Pi.single j ζ
                map_add' := fun a b ↦ by
                  ext i
                  by_cases hi : i = j <;> simp [hi]
                map_smul' := fun c a ↦ by
                  ext i
                  by_cases hi : i = j <;> simp [hi] }
          let u_base : Fin m → ℂ := Function.update v j 0
          let T : ℂ → (Fin m → ℂ) := fun ζ ↦ u_base + L ζ
          have hT_eq : ∀ ζ, T ζ = Function.update v j ζ := by
            intro ζ
            ext i
            by_cases hij : i = j
            · subst hij; simp [T, u_base, L]
            · simp [T, u_base, L, hij]
          have hT_maps : MapsTo T (ball (z₀' j) R) (ball z₀' R) := by
            intro ζ hζ
            rw [hT_eq ζ, ball_pi z₀' hR, mem_univ_pi]
            intro i
            by_cases hij : i = j
            · subst hij; simpa using hζ
            · rcases Nat.lt_trichotomy (i : ℕ) k with hlt | heq | hgt
              · simpa [hij] using hv1 i hlt
              · exact absurd (Fin.ext heq) hij
              · have hmem_ball : v i ∈ ball (u₁ i) r₁ := hv2 i (by omega)
                have hball_i : ball (u₁ i) r₁ ⊆ ball (z₀' i) R := by
                  intro ξ hξ
                  let ut : Fin m → ℂ := Function.update u₁ i ξ
                  have hut : ut ∈ ball u₁ r₁ := by
                    rw [ball_pi u₁ hr₁, mem_univ_pi]
                    intro i'
                    by_cases hi' : i' = i
                    · subst hi'; simpa [ut] using hξ
                    · have hself : u₁ i' ∈ ball (u₁ i') r₁ := mem_ball_self hr₁
                      simpa [ut, hi'] using hself
                  have huP := hball_sub hut
                  rw [ball_pi z₀' hR, mem_univ_pi] at huP
                  simpa [ut] using huP i
                simpa [hij] using hball_i hmem_ball
          have hdiff_u := hg_u (v j) (by simpa using hvw)
          have hcomp : DifferentiableOn ℂ (fun ζ ↦ g (T ζ, v j)) (ball (z₀' j) R) :=
            hdiff_u.comp ((differentiableOn_const u_base).add L.differentiable.differentiableOn)
              hT_maps
          refine hcomp.congr fun ζ _ ↦ ?_
          simp [e, coordSwapEquiv, hT_eq ζ]
        have hg_ext_k : DifferentiableOn ℂ (fun p ↦ g (e p)) (G_k ×ˢ ball (z₀' j) R) :=
          differentiableOn_prod_of_differentiableOn_ball_and_slice_pi hG_k_open isOpen_ball
            (convex_ball (z₀' j) R).isPreconnected hu₁j_mem hr₁ hr₁_sub hg_ball_k hg_slice_k
        have he_maps_succ : ∀ p ∈ S (k + 1) ×ˢ ball w₀ r_w,
            e p ∈ G_k ×ˢ ball (z₀' j) R := by
          rintro ⟨u, w⟩ ⟨⟨hu1, hu2⟩, hw⟩
          refine ⟨⟨fun i hik ↦ ?_, fun i hki ↦ ?_, ?_⟩, ?_⟩
          · have hij : i ≠ j := fun h ↦ by subst h; exact (lt_irrefl k) hik
            simpa [e, coordSwapEquiv, hij] using hu1 i (Nat.lt_succ_of_lt hik)
          · have hij : i ≠ j := fun h ↦ by subst h; exact Nat.not_succ_le_self k hki
            simpa [e, coordSwapEquiv, hij] using hu2 i hki
          · simpa [e, coordSwapEquiv] using hw
          · simpa [e, coordSwapEquiv] using hu1 j (Nat.lt_succ_self k)
        have hcomp_succ :=
          hg_ext_k.comp e.toContinuousLinearMap.differentiable.differentiableOn he_maps_succ
        refine hcomp_succ.congr fun p _ ↦ ?_
        exact congrArg g (e.left_inv p).symm
      · have hSk_eq : S (k + 1) = S k := by
          ext u
          have hlt_iff : ∀ i : Fin m, (i : ℕ) < k + 1 ↔ (i : ℕ) < k := fun i ↦ by
            have him : (i : ℕ) < m := i.isLt
            omega
          have hle_iff : ∀ i : Fin m, k + 1 ≤ (i : ℕ) ↔ k ≤ (i : ℕ) := fun i ↦ by
            have him : (i : ℕ) < m := i.isLt
            omega
          simp [S, hlt_iff, hle_iff]
        rwa [hSk_eq]
  have hSm : S m = ball z₀' R := by
    ext u
    have hm1 : ∀ i : Fin m, (i : ℕ) < m := fun i ↦ i.isLt
    have hm2 : ∀ i : Fin m, ¬ m ≤ (i : ℕ) := fun i h ↦ (i.isLt).not_ge h
    simp [S, hm1, hm2, ball_pi z₀' hR]
  rw [← hSm]
  exact hS_step m

/-- **Hartogs's separate analyticity theorem.** Any function `f : (Fin n → ℂ) → ℂ` on an open
subset `U ⊆ Fin n → ℂ` that is complex differentiable in each coordinate separately on `U` is
jointly complex-analytic (`AnalyticOnNhd ℂ f U`) on `U`. -/
theorem analyticOnNhd_of_separately_differentiableAt :
    ∀ {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ},
      IsOpen U →
      (∀ z ∈ U, ∀ i : Fin n, DifferentiableAt ℂ (fun x ↦ f (Function.update z i x)) (z i)) →
      AnalyticOnNhd ℂ f U
  | 0, U, f, _hU, _ => by
    intro z _
    have hconst : f = fun _ ↦ f z := by
      ext w; rw [Subsingleton.elim w z]
    rw [hconst]
    exact analyticAt_const
  | m + 1, U, f, hU, hf_sep => by
    intro z₀ hz₀
    obtain ⟨r₂, hr₂, hball₂⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
    let R : ℝ := r₂ / 2
    have hR : 0 < R := half_pos hr₂
    have hR_le : R ≤ r₂ := by dsimp only [R]; linarith
    have h2R : 2 * R = r₂ := by dsimp only [R]; ring
    let z₀' : Fin m → ℂ := fun j ↦ z₀ ((0 : Fin (m + 1)).succAbove j)
    let w₀ : ℂ := z₀ 0
    let P : Set (Fin m → ℂ) := ball z₀' R
    let D : Set ℂ := ball w₀ (2 * R)
    let g : (Fin m → ℂ) × ℂ → ℂ := fun p ↦ f (insertZero p.2 p.1)
    have hcons_cl : ∀ u ∈ P, ∀ w ∈ closedBall w₀ R, insertZero w u ∈ U := by
      intro u hu w hw
      refine hball₂ ?_
      have hw' : w ∈ closedBall w₀ r₂ := closedBall_subset_closedBall hR_le hw
      have hu' : u ∈ closedBall z₀' r₂ :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hR_le)) hu
      exact (piSucc_insertNth_mem_closedBall_iff 0 z₀ hr₂.le w u).2 ⟨hw', hu'⟩
    have hcons_D : ∀ u ∈ P, ∀ w ∈ D, insertZero w u ∈ U := by
      intro u hu w hw
      refine hball₂ ?_
      have hw' : w ∈ closedBall w₀ r₂ := h2R ▸ ball_subset_closedBall hw
      have hu' : u ∈ closedBall z₀' r₂ :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hR_le)) hu
      exact (piSucc_insertNth_mem_closedBall_iff 0 z₀ hr₂.le w u).2 ⟨hw', hu'⟩
    have hg_u_anal : ∀ w ∈ closedBall w₀ R, AnalyticOnNhd ℂ (fun u ↦ g (u, w)) P := by
      intro w hw
      refine analyticOnNhd_of_separately_differentiableAt isOpen_ball fun u hu j ↦ ?_
      have hz_in : insertZero w u ∈ U := hcons_cl u hu w hw
      have hupd := hf_sep _ hz_in ((0 : Fin (m + 1)).succAbove j)
      have hcons_upd : ∀ x : ℂ,
          insertZero w (Function.update u j x) =
            Function.update (insertZero w u) ((0 : Fin (m + 1)).succAbove j) x := by
        intro x
        ext i
        refine Fin.succAboveCases 0 ?_ ?_ i
        · dsimp only [insertZero]
          rw [Fin.insertNth_apply_same,
            Function.update_of_ne (Fin.succAbove_ne 0 j).symm, Fin.insertNth_apply_same]
        · intro k
          dsimp only [insertZero]
          by_cases hkj : k = j
          · subst hkj
            rw [Fin.insertNth_apply_succAbove, Function.update_self, Function.update_self]
          · rw [Fin.insertNth_apply_succAbove, Function.update_of_ne hkj,
              Function.update_of_ne
                ((Fin.succAbove_right_injective (p := (0 : Fin (m + 1)))).ne hkj),
              Fin.insertNth_apply_succAbove]
      have heq_fn : (fun x ↦ g (Function.update u j x, w)) =
          (fun x ↦ f (Function.update (insertZero w u) ((0 : Fin (m + 1)).succAbove j) x)) :=
        funext fun x ↦ congrArg f (hcons_upd x)
      have h0_eq : insertZero w u ((0 : Fin (m + 1)).succAbove j) = u j := by
        dsimp only [insertZero]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 w u j
      rw [heq_fn]
      exact h0_eq ▸ hupd
    have hg_u_cont : ∀ w ∈ closedBall w₀ R, ContinuousOn (fun u ↦ g (u, w)) P :=
      fun w hw ↦ (hg_u_anal w hw).continuousOn
    have hg_u_anal_half : ∀ w ∈ ball w₀ (R / 2), AnalyticOnNhd ℂ (fun u ↦ g (u, w)) P :=
      fun w hw ↦ hg_u_anal w (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    have hg_w_diff : ∀ u ∈ P, DifferentiableOn ℂ (fun w ↦ g (u, w)) D := by
      intro u hu w hw
      have hz_in : insertZero w u ∈ U := hcons_D u hu w hw
      have hupd := hf_sep _ hz_in 0
      have hcons_upd : ∀ x : ℂ,
          insertZero x u = Function.update (insertZero w u) 0 x := by
        intro x
        ext i
        refine Fin.succAboveCases 0 ?_ ?_ i
        · dsimp only [insertZero]
          rw [Fin.insertNth_apply_same, Function.update_self]
        · intro k
          dsimp only [insertZero]
          rw [Fin.insertNth_apply_succAbove,
            Function.update_of_ne (Fin.succAbove_ne 0 k), Fin.insertNth_apply_succAbove]
      have heq_fn : (fun x ↦ g (u, x)) =
          (fun x ↦ f (Function.update (insertZero w u) 0 x)) :=
        funext fun x ↦ congrArg f (hcons_upd x)
      have h0_eq : insertZero w u 0 = w := by
        dsimp only [insertZero]
        exact Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 0 w u
      rw [heq_fn]
      exact (h0_eq ▸ hupd).differentiableWithinAt
    have hg_w_cont : ∀ u ∈ P, ContinuousOn (fun w ↦ g (u, w)) (closedBall w₀ R) :=
      fun u hu ↦ (hg_w_diff u hu).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨u₁, hu₁P, r₁, hr₁, M, hM, hball_sub, hbdd⟩ :=
      baire_uniform_bound_on_subball isOpen_ball ⟨z₀', mem_ball_self hR⟩ hR hg_u_cont hg_w_cont
    let Ω₀ : Set ((Fin m → ℂ) × ℂ) := ball u₁ r₁ ×ˢ ball w₀ (R / 2)
    have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.prod isOpen_ball
    have hg_cont_Ω₀ : ContinuousOn g Ω₀ := by
      refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 ?_)
      rintro ⟨⟨u', w'⟩, hu', hw'⟩
      rw [Metric.continuousAt_iff]
      intro ε hε
      have huc : ContinuousAt (fun u ↦ g (u, w')) u' :=
        (hg_u_cont w' (ball_subset_closedBall (ball_subset_ball (by linarith) hw'))).continuousAt
          (isOpen_ball.mem_nhds (hball_sub hu'))
      obtain ⟨δ_u, hδ_u, hdu⟩ := Metric.continuousAt_iff.1 huc (ε / 2) (half_pos hε)
      let L : ℝ := 2 * M / R + 1
      have hL_pos : 0 < L := by positivity
      let δ_w : ℝ := ε / (2 * L)
      have hδ_w : 0 < δ_w := by positivity
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.1 hΩ₀_open (u', w') ⟨hu', hw'⟩
      refine ⟨min δ₁ (min δ_u δ_w), lt_min hδ₁ (lt_min hδ_u hδ_w), ?_⟩
      rintro ⟨⟨u, w⟩, hu, hw⟩ hdist
      have hdu_lt : dist u u' < δ_u :=
        (le_max_left _ _ |>.trans_lt (show dist (u, w) (u', w') < min δ_u δ_w from
          hdist.trans_le (min_le_right _ _))).trans_le (min_le_left _ _)
      have hdw_lt : dist w w' < δ_w :=
        (le_max_right _ _ |>.trans_lt (show dist (u, w) (u', w') < min δ_u δ_w from
          hdist.trans_le (min_le_right _ _))).trans_le (min_le_right _ _)
      have hterm2 : ‖g (u, w') - g (u', w')‖ < ε / 2 := by
        rw [← dist_eq_norm]; exact hdu hdu_lt
      have hderiv_bdd : ∀ ζ ∈ ball w₀ (R / 2),
          ‖deriv (fun ξ ↦ g (u, ξ)) ζ‖ ≤ M / (R / 2) := by
        intro ζ hζ
        have hcl_ζ : closedBall ζ (R / 2) ⊆ closedBall w₀ R := by
          intro ξ hξ
          rw [mem_closedBall] at hξ ⊢
          have hζ_le : dist ζ w₀ < R / 2 := hζ
          linarith [dist_triangle ξ ζ w₀]
        have hdiff_ζ : DifferentiableOn ℂ (fun ξ ↦ g (u, ξ)) (closedBall ζ (R / 2)) :=
          (hg_w_diff u (hball_sub hu)).mono (hcl_ζ.trans (closedBall_subset_ball (by linarith)))
        refine norm_deriv_le_div_of_forall_mem_closedBall (half_pos hR) hdiff_ζ ?_
        intro ξ hξ
        exact hbdd u hu ξ (hcl_ζ (sphere_subset_closedBall hξ))
      let C_nn : ℝ≥0 := ⟨L, hL_pos.le⟩
      have hbound_nn : ∀ ζ ∈ ball w₀ (R / 2), ‖deriv (fun ξ ↦ g (u, ξ)) ζ‖₊ ≤ C_nn := by
        intro ζ hζ
        change ‖deriv (fun ξ ↦ g (u, ξ)) ζ‖ ≤ L
        have h1 := hderiv_bdd ζ hζ
        have h2 : M / (R / 2) = 2 * M / R := by ring
        linarith
      have hdiff_at_ball : ∀ ζ ∈ ball w₀ (R / 2), DifferentiableAt ℂ (fun ξ ↦ g (u, ξ)) ζ :=
        fun ζ hζ ↦ (hg_w_diff u (hball_sub hu)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hζ))
      have hlip := (convex_ball w₀ (R / 2)).lipschitzOnWith_of_nnNorm_deriv_le
        hdiff_at_ball hbound_nn
      have hterm1_le : ‖g (u, w) - g (u, w')‖ ≤ L * dist w w' := by
        have hnorm := hlip.norm_sub_le hw hw'
        change ‖g (u, w) - g (u, w')‖ ≤ L * ‖w - w'‖ at hnorm
        rwa [dist_eq_norm]
      have hterm1 : ‖g (u, w) - g (u, w')‖ < ε / 2 := by
        calc ‖g (u, w) - g (u, w')‖
            ≤ L * dist w w' := hterm1_le
          _ < L * δ_w := mul_lt_mul_of_pos_left hdw_lt hL_pos
          _ = ε / 2 := by dsimp only [δ_w]; field_simp [hL_pos.ne']
      calc dist (g (u, w)) (g (u', w'))
          = ‖g (u, w) - g (u', w')‖ := dist_eq_norm _ _
        _ = ‖(g (u, w) - g (u, w')) + (g (u, w') - g (u', w'))‖ := by ring_nf
        _ ≤ ‖g (u, w) - g (u, w')‖ + ‖g (u, w') - g (u', w')‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
        _ = ε := add_halves ε
    have hg_diff_Ω₀ : DifferentiableOn ℂ g Ω₀ := by
      let E_equiv : ((Fin m → ℂ) × ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) :=
        (piSuccLinearEquiv (m := m) 0).symm
      have hg_diff_all_coords : ∀ p ∈ Ω₀,
          ∀ j : Fin (m + 1),
            DifferentiableAt ℂ (fun x ↦ g (E_equiv.symm (Function.update (E_equiv p) j x)))
              (E_equiv p j) := by
        rintro ⟨u, w⟩ ⟨hu, hw⟩ j
        refine Fin.succAboveCases 0 ?_ ?_ j
        · have heq : ∀ x, E_equiv.symm (Function.update (E_equiv (u, w)) 0 x) = (u, x) := by
            intro x
            ext i
            · change Function.update (insertZero w u) 0 x ((0 : Fin (m + 1)).succAbove i) = u i
              dsimp only [insertZero]
              rw [Function.update_of_ne (Fin.succAbove_ne 0 i), Fin.insertNth_apply_succAbove]
            · change Function.update (insertZero w u) 0 x 0 = x
              rw [Function.update_self]
          have h0 : E_equiv (u, w) 0 = w := by
            dsimp only [E_equiv, piSuccLinearEquiv]
            exact Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 0 w u
          simp_rw [heq, h0]
          exact (hg_w_diff u (hball_sub hu)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw))
        · intro k
          have heq : ∀ x,
              E_equiv.symm (Function.update (E_equiv (u, w)) ((0 : Fin (m + 1)).succAbove k) x) =
                (Function.update u k x, w) := by
            intro x
            ext i
            · change Function.update (insertZero w u) ((0 : Fin (m + 1)).succAbove k) x
                ((0 : Fin (m + 1)).succAbove i) = Function.update u k x i
              dsimp only [insertZero]
              by_cases hik : i = k
              · subst hik; rw [Function.update_self, Function.update_self]
              · rw [Function.update_of_ne hik,
                  Function.update_of_ne
                    ((Fin.succAbove_right_injective (p := (0 : Fin (m + 1)))).ne hik),
                  Fin.insertNth_apply_succAbove]
            · change Function.update (insertZero w u) ((0 : Fin (m + 1)).succAbove k) x 0 = w
              dsimp only [insertZero]
              rw [Function.update_of_ne (Fin.succAbove_ne 0 k).symm, Fin.insertNth_apply_same]
          have hk : E_equiv (u, w) ((0 : Fin (m + 1)).succAbove k) = u k := by
            dsimp only [E_equiv, piSuccLinearEquiv]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 w u k
          simp_rw [heq, hk]
          have hdu : DifferentiableAt ℂ (fun u' ↦ g (u', w)) u :=
            (hg_u_anal_half w hw).differentiableOn.differentiableAt
              (isOpen_ball.mem_nhds (hball_sub hu))
          have hupd_diff : DifferentiableAt ℂ (Function.update u k) (u k) := by
            rw [differentiableAt_pi]
            intro i
            by_cases hik : i = k
            · subst hik
              simp only [Function.update_self]
              exact differentiableAt_id
            · simp only [Function.update_of_ne hik]
              exact differentiableAt_const (u i)
          exact ((Function.update_eq_self k u).symm ▸ hdu).comp (u k) hupd_diff
      have hg_fin_anal : AnalyticOnNhd ℂ (g ∘ E_equiv.symm) (E_equiv.symm ⁻¹' Ω₀) := by
        refine ContinuousOn.analyticOnNhd_of_differentiableAt_update
          (hg_cont_Ω₀.comp E_equiv.symm.continuous.continuousOn fun _ hz ↦ hz)
          (hΩ₀_open.preimage E_equiv.symm.continuous) fun y hy j ↦ ?_
        have hp : E_equiv.symm y ∈ Ω₀ := hy
        have h1 := hg_diff_all_coords (E_equiv.symm y) hp j
        simpa [E_equiv] using h1
      have hg_anal_Ω₀ : AnalyticOnNhd ℂ g Ω₀ := by
        intro p hp
        have hcomp := (hg_fin_anal (E_equiv p) (by simpa [E_equiv] using hp)).comp
          (E_equiv.toContinuousLinearMap.analyticAt p)
        simpa [Function.comp_def, E_equiv] using hcomp
      exact hg_anal_Ω₀.differentiableOn
    have hg_diff_prod : DifferentiableOn ℂ g (P ×ˢ ball w₀ (R / 2)) :=
      differentiableOn_polydisc_extend_coords hR hr₁ (half_pos hR) hball_sub hg_diff_Ω₀
        fun w hw ↦ (hg_u_anal_half w hw).differentiableOn
    let e0 := piSuccLinearEquiv (m := m) 0
    have hf_anal_prod : AnalyticOnNhd ℂ g (P ×ˢ ball w₀ (R / 2)) :=
      hg_diff_prod.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod isOpen_ball)
    have hme0 : e0 z₀ ∈ P ×ˢ ball w₀ (R / 2) :=
      ⟨mem_ball_self hR, mem_ball_self (half_pos hR)⟩
    have hcomp : AnalyticAt ℂ (g ∘ e0) z₀ :=
      (hf_anal_prod (e0 z₀) hme0).comp (e0.toContinuousLinearMap.analyticAt z₀)
    have hfeq : g ∘ e0 = f := by
      ext z
      exact congrArg f (e0.symm_apply_apply z)
    exact hfeq ▸ hcomp

/-- **Hartogs's separate analyticity theorem (differentiability form).** Any function
`f : (Fin n → ℂ) → ℂ` on an open subset `U ⊆ Fin n → ℂ` that is complex differentiable in each
coordinate separately on `U` is jointly complex differentiable on `U`. -/
theorem differentiableOn_of_separately_differentiableAt {n : ℕ} {U : Set (Fin n → ℂ)}
    {f : (Fin n → ℂ) → ℂ} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i : Fin n, DifferentiableAt ℂ (fun x ↦ f (Function.update z i x)) (z i)) :
    DifferentiableOn ℂ f U :=
  (analyticOnNhd_of_separately_differentiableAt hU hf).differentiableOn

/-- **Positive non-vacuity witness for Hartogs's separate analyticity theorem.** On the open unit
bidisc `ball (0 : Fin 2 → ℂ) 1`, `z ↦ z 0 * z 1` is separately complex differentiable in each
coordinate and hence jointly analytic on the bidisc. -/
theorem exists_separately_differentiable_witness :
    ∃ (U : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ),
      IsOpen U ∧ U.Nonempty ∧
      (∀ z ∈ U, ∀ i : Fin 2, DifferentiableAt ℂ (fun x ↦ f (Function.update z i x)) (z i)) ∧
      AnalyticOnNhd ℂ f U := by
  refine ⟨ball (0 : Fin 2 → ℂ) 1, fun z ↦ z 0 * z 1, isOpen_ball,
    ⟨0, mem_ball_self zero_lt_one⟩, ?_, ?_⟩
  · intro z _ i
    fin_cases i
    · have hfn : (fun x ↦ Function.update z 0 x 0 * Function.update z 0 x 1) =
          fun x ↦ x * z 1 := funext fun x ↦ by simp
      change DifferentiableAt ℂ (fun x ↦ Function.update z 0 x 0 * Function.update z 0 x 1) (z 0)
      rw [hfn]
      exact differentiableAt_id.mul_const (z 1)
    · have hfn : (fun x ↦ Function.update z 1 x 0 * Function.update z 1 x 1) =
          fun x ↦ z 0 * x := funext fun x ↦ by simp
      change DifferentiableAt ℂ (fun x ↦ Function.update z 1 x 0 * Function.update z 1 x 1) (z 1)
      rw [hfn]
      exact (differentiableAt_const (z 0)).mul differentiableAt_id
  · exact analyticOnNhd_of_separately_differentiableAt isOpen_ball fun z _ i ↦ by
      fin_cases i
      · have hfn : (fun x ↦ Function.update z 0 x 0 * Function.update z 0 x 1) =
            fun x ↦ x * z 1 := funext fun x ↦ by simp
        change DifferentiableAt ℂ (fun x ↦ Function.update z 0 x 0 * Function.update z 0 x 1) (z 0)
        rw [hfn]
        exact differentiableAt_id.mul_const (z 1)
      · have hfn : (fun x ↦ Function.update z 1 x 0 * Function.update z 1 x 1) =
            fun x ↦ z 0 * x := funext fun x ↦ by simp
        change DifferentiableAt ℂ (fun x ↦ Function.update z 1 x 0 * Function.update z 1 x 1) (z 1)
        rw [hfn]
        exact (differentiableAt_const (z 0)).mul differentiableAt_id

end HartogsSeparateTheorem

end Complex
