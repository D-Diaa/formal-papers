/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.QuadraticInnerSup

/-!
# Weak 2-Wasserstein Duality for Quadratic-Bilinear Forms

Real-valued and unconditional extended-real 2-Wasserstein Lagrangian weak duality for
`Optimization.quadBilinForm Q b` over `ChanceConstrained.wassersteinAmbiguityBall 2 S`:

1. **Dual objectives**: `Optimization.quadBilinWassersteinDualObj` and
   `Optimization.quadBilinWassersteinEDualObj`, together with closed-form supercritical
   identities under `Optimization.IsOrthDiagPSD Q L D`.
2. **Weak duality**: pointwise real weak duality (`Optimization.integral_quadBilinForm_le_dualObj`,
   `Optimization.integral_quadBilinForm_le_dualObj_of_gt`) and unconditional extended-real weak
   duality (`Optimization.integral_quadBilinForm_le_edualObj`) for all `0 ≤ ε` and `0 ≤ lam`.

## Main declarations

- `Optimization.quadBilinWassersteinDualObj`, `Optimization.quadBilinWassersteinDualObj_def`,
  `Optimization.quadBilinWassersteinDualObj_apply`.
- `Optimization.quadBilinWassersteinEDualObj`, `Optimization.quadBilinWassersteinEDualObj_def`,
  `Optimization.quadBilinWassersteinEDualObj_apply`.
- `Optimization.quadBilinWassersteinDualObj_eq_closed`,
  `Optimization.coe_quadBilinWassersteinDualObj_eq_edualObj`,
  `Optimization.integral_quadBilinForm_le_dualObj`,
  `Optimization.integral_quadBilinForm_le_dualObj_of_gt`,
  `Optimization.integral_quadBilinForm_le_edualObj`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Optimization

section WeakDuality

/-- Real-valued 2-Wasserstein Lagrangian dual objective for `quadBilinForm Q b`. -/
def quadBilinWassersteinDualObj {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (ξHat : κ → EuclideanSpace ℝ ι)
    (w : κ → ℝ) (ε lam : ℝ) : ℝ :=
  lam * ε ^ 2 + ∑ i, w i * quadBilinPenalizedSup Q b (ξHat i) lam

/-- Definitional unfolding of `Optimization.quadBilinWassersteinDualObj`. -/
theorem quadBilinWassersteinDualObj_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (ξHat : κ → EuclideanSpace ℝ ι)
    (w : κ → ℝ) (ε lam : ℝ) : quadBilinWassersteinDualObj Q b ξHat w ε lam =
      lam * ε ^ 2 + ∑ i, w i * quadBilinPenalizedSup Q b (ξHat i) lam := by
  rfl

/-- Evaluation of `Optimization.quadBilinWassersteinDualObj`
(alias of `Optimization.quadBilinWassersteinDualObj_def`). -/
theorem quadBilinWassersteinDualObj_apply {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (ξHat : κ → EuclideanSpace ℝ ι)
    (w : κ → ℝ) (ε lam : ℝ) : quadBilinWassersteinDualObj Q b ξHat w ε lam =
      lam * ε ^ 2 + ∑ i, w i * quadBilinPenalizedSup Q b (ξHat i) lam :=
  quadBilinWassersteinDualObj_def Q b ξHat w ε lam

/-- Extended-real 2-Wasserstein Lagrangian dual objective for `quadBilinForm Q b`. -/
def quadBilinWassersteinEDualObj {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (ξHat : κ → EuclideanSpace ℝ ι)
    (w : κ → ℝ) (ε lam : ℝ) : EReal :=
  ((lam * ε ^ 2 : ℝ) : EReal) +
    ∑ i, ((w i : ℝ) : EReal) * quadBilinPenalizedESup Q b (ξHat i) lam

/-- Definitional unfolding of `Optimization.quadBilinWassersteinEDualObj`. -/
theorem quadBilinWassersteinEDualObj_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (ξHat : κ → EuclideanSpace ℝ ι)
    (w : κ → ℝ) (ε lam : ℝ) : quadBilinWassersteinEDualObj Q b ξHat w ε lam =
      ((lam * ε ^ 2 : ℝ) : EReal) +
        ∑ i, ((w i : ℝ) : EReal) * quadBilinPenalizedESup Q b (ξHat i) lam := by
  rfl

/-- Evaluation of `Optimization.quadBilinWassersteinEDualObj`
(alias of `Optimization.quadBilinWassersteinEDualObj_def`). -/
theorem quadBilinWassersteinEDualObj_apply {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (ξHat : κ → EuclideanSpace ℝ ι)
    (w : κ → ℝ) (ε lam : ℝ) : quadBilinWassersteinEDualObj Q b ξHat w ε lam =
      ((lam * ε ^ 2 : ℝ) : EReal) +
        ∑ i, ((w i : ℝ) : EReal) * quadBilinPenalizedESup Q b (ξHat i) lam :=
  quadBilinWassersteinEDualObj_def Q b ξHat w ε lam

private lemma coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on <;> simp_all

private lemma finset_sum_ereal_ne_bot {α : Type*} (s : Finset α) (f : α → EReal)
    (hne : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have ha_ne := hne a (Finset.mem_insert_self a t)
      have ht_ne := ih fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
      cases h1 : f a <;> cases h2 : ∑ i ∈ t, f i <;> simp_all [← EReal.coe_add]

private lemma finset_sum_ereal_eq_top_of_mem {α : Type*} (s : Finset α) (f : α → EReal)
    (hne : ∀ i ∈ s, f i ≠ ⊥) {i₀ : α} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi₀
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      rcases Finset.mem_insert.mp hi₀ with rfl | hi₀_t
      · rw [htop]; exact EReal.top_add_of_ne_bot
          (finset_sum_ereal_ne_bot t f fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
      · rw [ih (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)) hi₀_t]
        exact EReal.add_top_of_ne_bot (hne a (Finset.mem_insert_self a t))

private lemma finiteProbMeasure_ae_mem_image_ne_zero {κ X : Type*} [Fintype κ]
    [MeasurableSpace X] [MeasurableSingletonClass X] [DecidableEq X]
    (x : κ → X) (w : κ → ℝ) :
    ∀ᵐ a ∂finiteProbMeasure x w, a ∈ (Finset.univ.filter fun i ↦ w i ≠ 0).image x := by
  refine mem_ae_iff.2 ?_
  rw [finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · have hi_not : x i ∉ ((Finset.univ.filter fun j ↦ w j ≠ 0).image x : Set X)ᶜ :=
      Set.notMem_compl_iff.mpr <| Finset.mem_coe.mpr <|
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩, rfl⟩
    rw [Set.indicator_of_notMem (by simpa using hi_not)]; simp

private lemma integral_quadBilinForm_le_sum_add {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) {S : Set (EuclideanSpace ℝ ι)}
    {ξHat : κ → EuclideanSpace ℝ ι} {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    {Qmeas : Measure (EuclideanSpace ℝ ι)}
    (hQ : Qmeas ∈ ChanceConstrained.wassersteinAmbiguityBall 2 S (finiteProbMeasure ξHat w) ε)
    {lam : ℝ} (hlam : 0 ≤ lam) (h : EuclideanSpace ℝ ι → ℝ)
    (hh : ∀ i, w i ≠ 0 → ∀ ξ, quadBilinForm Q b ξ - lam * ‖ξ - ξHat i‖ ^ 2 ≤ h (ξHat i)) :
    ∫ ξ, quadBilinForm Q b ξ ∂Qmeas ≤ lam * ε ^ 2 + ∑ i, w i * h (ξHat i) := by
  classical
  have : IsProbabilityMeasure Qmeas := hQ.1
  let P₀ : Measure (EuclideanSpace ℝ ι) := finiteProbMeasure ξHat w
  have hint_Q : Integrable (quadBilinForm Q b) Qmeas :=
    integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall_finiteProbMeasure Q b hw hQ
  have hint_h : Integrable h P₀ := integrable_finiteProbMeasure ξHat w h
  have hbound : ∀ δ : ℝ, 0 < δ →
      ∫ ξ, quadBilinForm Q b ξ ∂Qmeas ≤ lam * (ε + δ) ^ 2 + ∑ i, w i * h (ξHat i) := by
    intro δ hδ
    obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp
      (hQ.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ε + δ)).mpr
        (by linarith)))
    have hpow_lt : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π < ENNReal.ofReal ((ε + δ) ^ 2) := by
      have h2 := TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        (measurable_edist (α := EuclideanSpace ℝ ι)).aemeasurable (μ := π)
      simp only [ENNReal.toReal_ofNat] at h2
      rw [← h2, ENNReal.rpow_two, ENNReal.ofReal_pow (by linarith)]
      exact ENNReal.pow_lt_pow_left two_ne_zero hπ_lt
    have hlin_sq : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π < ENNReal.ofReal ((ε + δ) ^ 2) :=
      hpow_lt.trans_eq' (lintegral_congr fun z ↦ by
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two])
    have hint_sq : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖z.1 - z.2‖ ^ 2) π :=
      ⟨(continuous_fst.sub continuous_snd).norm.pow 2 |>.measurable.aestronglyMeasurable, by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using
          hlin_sq.trans_le le_top⟩
    have hint_fst := hπ.integrable_comp_fst hint_Q
    have hint_snd := hπ.integrable_comp_snd hint_h
    have hint_mono := integral_mono_ae (hint_fst.sub (hint_sq.const_mul lam)) hint_snd (by
      filter_upwards [hπ.measurePreserving_snd.quasiMeasurePreserving.ae
        (finiteProbMeasure_ae_mem_image_ne_zero ξHat w)] with z hz
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hz
      rw [Pi.sub_apply, ← hi_eq]; exact hh i (Finset.mem_filter.mp hi).2 z.1)
    change ∫ z, (quadBilinForm Q b z.1 - lam * ‖z.1 - z.2‖ ^ 2) ∂π ≤ ∫ z, h z.2 ∂π at hint_mono
    rw [integral_sub hint_fst (hint_sq.const_mul lam), integral_const_mul,
      hπ.integral_comp_fst hint_Q.aestronglyMeasurable,
      hπ.integral_comp_snd hint_h.aestronglyMeasurable,
      show ∫ y, h y ∂P₀ = ∑ i, w i * h (ξHat i) by
        simpa [P₀, smul_eq_mul] using integral_finiteProbMeasure ξHat hw.nonneg h] at hint_mono
    have hint_sq_le : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ (ε + δ) ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun z ↦ sq_nonneg _)
        hint_sq.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hlin_sq.le
    linarith [mul_le_mul_of_nonneg_left hint_sq_le hlam]
  have htend : ContinuousWithinAt
      (fun δ : ℝ ↦ lam * (ε + δ) ^ 2 + ∑ i, w i * h (ξHat i)) (Set.Ioi 0) 0 :=
    (by fun_prop : Continuous fun δ : ℝ ↦
      lam * (ε + δ) ^ 2 + ∑ i, w i * h (ξHat i)).continuousAt.continuousWithinAt
  rw [ContinuousWithinAt, add_zero] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)

/-- **Pointwise real weak duality** on `EuclideanSpace ℝ ι`. -/
theorem integral_quadBilinForm_le_dualObj {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) {S : Set (EuclideanSpace ℝ ι)}
    {ξHat : κ → EuclideanSpace ℝ ι} {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    {Qmeas : Measure (EuclideanSpace ℝ ι)}
    (hQ : Qmeas ∈ ChanceConstrained.wassersteinAmbiguityBall 2 S (finiteProbMeasure ξHat w) ε)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hbdd : ∀ i, BddAbove (Set.range fun ξ : EuclideanSpace ℝ ι ↦
      quadBilinForm Q b ξ - lam * ‖ξ - ξHat i‖ ^ 2)) :
    ∫ ξ, quadBilinForm Q b ξ ∂Qmeas ≤ quadBilinWassersteinDualObj Q b ξHat w ε lam := by
  rw [quadBilinWassersteinDualObj_def]
  exact integral_quadBilinForm_le_sum_add Q b hw hε hQ hlam
    (fun y ↦ quadBilinPenalizedSup Q b y lam) fun i _ ξ ↦ by
      rw [quadBilinPenalizedSup_apply]; exact le_csSup (hbdd i) ⟨ξ, rfl⟩

/-- **Supercritical real weak duality** for `topDiagEntry D < lam`. -/
theorem integral_quadBilinForm_le_dualObj_of_gt {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) {S : Set (EuclideanSpace ℝ (Fin m))}
    {ξHat : κ → EuclideanSpace ℝ (Fin m)} {w : κ → ℝ} (hw : IsWeightVec w)
    {ε : ℝ} (hε : 0 ≤ ε) {Qmeas : Measure (EuclideanSpace ℝ (Fin m))}
    (hQ : Qmeas ∈ ChanceConstrained.wassersteinAmbiguityBall 2 S (finiteProbMeasure ξHat w) ε)
    {lam : ℝ} (hlam : topDiagEntry D < lam) :
    ∫ ξ, quadBilinForm Q b ξ ∂Qmeas ≤ quadBilinWassersteinDualObj Q b ξHat w ε lam :=
  integral_quadBilinForm_le_dualObj Q b hw hε hQ
    (hOrth.topDiagEntry_nonneg.trans hlam.le)
    fun i ↦ bddAbove_quadBilinForm_sub_mul_norm_sq hOrth b (ξHat i) hlam

/-- **Unconditional extended-real weak duality** for all `0 ≤ ε` and all `0 ≤ lam`. -/
theorem integral_quadBilinForm_le_edualObj {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) {S : Set (EuclideanSpace ℝ ι)}
    {ξHat : κ → EuclideanSpace ℝ ι} {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    {Qmeas : Measure (EuclideanSpace ℝ ι)}
    (hQ : Qmeas ∈ ChanceConstrained.wassersteinAmbiguityBall 2 S (finiteProbMeasure ξHat w) ε)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((∫ ξ, quadBilinForm Q b ξ ∂Qmeas : ℝ) : EReal) ≤
      quadBilinWassersteinEDualObj Q b ξHat w ε lam := by
  classical
  by_cases hall : ∀ i, w i ≠ 0 →
      BddAbove (Set.range fun ξ : EuclideanSpace ℝ ι ↦
        quadBilinForm Q b ξ - lam * ‖ξ - ξHat i‖ ^ 2)
  · let h : EuclideanSpace ℝ ι → ℝ := fun y ↦
      if hy : BddAbove (Set.range fun ξ ↦ quadBilinForm Q b ξ - lam * ‖ξ - y‖ ^ 2) then
        quadBilinPenalizedSup Q b y lam else 0
    have hle := integral_quadBilinForm_le_sum_add Q b hw hε hQ hlam h fun i hi ξ ↦ by
      dsimp only [h]; rw [dite_eq_left (hall i hi), quadBilinPenalizedSup_apply]
      exact le_csSup (hall i hi) ⟨ξ, rfl⟩
    have heq : ((lam * ε ^ 2 + ∑ i, w i * h (ξHat i) : ℝ) : EReal) =
        quadBilinWassersteinEDualObj Q b ξHat w ε lam := by
      rw [EReal.coe_add, coe_finset_sum, quadBilinWassersteinEDualObj_def]
      refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      by_cases hwi : w i = 0
      · simp [hwi]
      · dsimp only [h]
        rw [dite_eq_left (hall i hwi), EReal.coe_mul,
          quadBilinPenalizedESup_eq_coe_of_bddAbove Q b (ξHat i) lam (hall i hwi)]
    exact heq ▸ EReal.coe_le_coe_iff.mpr hle
  · push Not at hall; obtain ⟨i₀, hi₀_ne, hi₀_not⟩ := hall
    have htop_i₀ : ((w i₀ : ℝ) : EReal) * quadBilinPenalizedESup Q b (ξHat i₀) lam = ⊤ := by
      rw [quadBilinPenalizedESup_eq_top_of_not_bddAbove Q b (ξHat i₀) lam hi₀_not,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (lt_of_le_of_ne (hw.nonneg i₀) hi₀_ne.symm))]
    have hne_bot : ∀ i ∈ (Finset.univ : Finset κ),
        ((w i : ℝ) : EReal) * quadBilinPenalizedESup Q b (ξHat i) lam ≠ ⊥ := fun i _ ↦
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (by
          rw [quadBilinPenalizedESup_apply]
          exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup (fun ξ ↦
            ((quadBilinForm Q b ξ - lam * ‖ξ - ξHat i‖ ^ 2 : ℝ) : EReal)) (ξHat i))),
        Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (hw.nonneg i))⟩
    rw [quadBilinWassersteinEDualObj_def,
      finset_sum_ereal_eq_top_of_mem Finset.univ _ hne_bot (Finset.mem_univ i₀) htop_i₀,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- Closed-form supercritical evaluation of `Optimization.quadBilinWassersteinDualObj`. -/
theorem quadBilinWassersteinDualObj_eq_closed {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    (w : κ → ℝ) (ε : ℝ) {lam : ℝ} (hlam : topDiagEntry D < lam) :
    quadBilinWassersteinDualObj Q b ξHat w ε lam =
      lam * ε ^ 2 + ∑ i, w i * quadBilinClosedSup L D b (ξHat i) lam := by
  rw [quadBilinWassersteinDualObj_def]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [quadBilinPenalizedSup_eq_quadBilinClosedSup hOrth b (ξHat i) hlam])

/-- Supercritical equality between `quadBilinWassersteinDualObj` (coerced to `EReal`) and
`quadBilinWassersteinEDualObj`. -/
theorem coe_quadBilinWassersteinDualObj_eq_edualObj {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    (w : κ → ℝ) (ε : ℝ) {lam : ℝ} (hlam : topDiagEntry D < lam) :
    ((quadBilinWassersteinDualObj Q b ξHat w ε lam : ℝ) : EReal) =
      quadBilinWassersteinEDualObj Q b ξHat w ε lam := by
  rw [quadBilinWassersteinDualObj_eq_closed hOrth b ξHat w ε hlam,
    quadBilinWassersteinEDualObj_def, EReal.coe_add, coe_finset_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [EReal.coe_mul, quadBilinPenalizedESup_eq_quadBilinClosedSup hOrth b (ξHat i) hlam])

end WeakDuality

end Optimization
