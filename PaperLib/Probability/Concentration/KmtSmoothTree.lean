module

public import PaperLib.Probability.Concentration.KmtCondTail

/-!
# Stage 2 Dyadic Conditional-Quantile Tree Coupling

This module constructs the Stage 2 Markov kernel `stage2Kernel M m` coupling `2 ^ m` i.i.d.
Gaussian-mixture pairs `Z_1, …, Z_{2^m} ~ M.νPair` (with first-coordinate law `M.ν'`) to `2 ^ m`
i.i.d. standard Gaussians `W_1, …, W_{2^m} ~ N(0, 1)` via a dyadic conditional-quantile tree:

* `stage2BridgeKernel M m`: recursive zero-sum Gaussian bridge kernel using `stage2CondGaussian`
  when both halves belong to `gaussianComponentEvent (2 ^ m)` and an independent
  `N(0, 2 * 2 ^ m)` otherwise.
* `stage2BridgeKernel_joint_marginal`: exact induction on `m` proving that on both
  `gaussianComponentEvent (2 ^ m)` and `(gaussianComponentEvent (2 ^ m))ᶜ`, the bridge output is
  `gaussBridge (2 ^ m)` independent of the total sum `∑ i, (z i).1`.
* `stage2Kernel M m`: recombines `stage2BridgeKernel M m z` with `rootQuantileLaw M.ν' (2 ^ m)` via
  `addRootVec (2 ^ m)`, giving exact marginal `stdGaussPi (2 ^ m)` and uniform endpoint +
  polynomial-in-`2 ^ m` prefix-max exponential moments (`stage2Kernel_exp_moments`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.Probability Set Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Dyadic Halving and Stage 2 Tree Kernels -/

section Stage2TreeDef

/-- First-coordinate sum `∑ i, (z i).1` of a vector of Stage 1 pairs. -/
def sumFst (n : ℕ) (z : Fin n → ℝ × Bool) : ℝ :=
  ∑ i : Fin n, (z i).1

lemma sumFst_def (n : ℕ) (z : Fin n → ℝ × Bool) :
    sumFst n z = ∑ i : Fin n, (z i).1 := rfl

lemma measurable_sumFst (n : ℕ) : Measurable (sumFst n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)

/-- Left half of a dyadic vector of length `2 ^ (m + 1)`. -/
def dyadicLeft (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) : Fin (2 ^ m) → ℝ × Bool :=
  fun i ↦ z ⟨i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩

/-- Right half of a dyadic vector of length `2 ^ (m + 1)`. -/
def dyadicRight (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) : Fin (2 ^ m) → ℝ × Bool :=
  fun i ↦ z ⟨2 ^ m + i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩

lemma dyadicLeft_apply (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) (i : Fin (2 ^ m)) :
    dyadicLeft m z i = z ⟨i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩ := rfl

lemma dyadicRight_apply (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) (i : Fin (2 ^ m)) :
    dyadicRight m z i = z ⟨2 ^ m + i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩ := rfl

lemma measurable_dyadicLeft (m : ℕ) : Measurable (dyadicLeft m) :=
  measurable_pi_iff.mpr fun i ↦
    measurable_pi_apply
      (⟨i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ (m + 1)))

lemma measurable_dyadicRight (m : ℕ) : Measurable (dyadicRight m) :=
  measurable_pi_iff.mpr fun i ↦
    measurable_pi_apply
      (⟨2 ^ m + i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ (m + 1)))

/-- Measurable equivalence splitting `Fin (2 ^ (m + 1)) → α` into left and right halves. -/
def dyadicSplitEquiv (m : ℕ) :
    (Fin (2 ^ (m + 1)) → ℝ × Bool) ≃ᵐ
      (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) where
  toFun z := (dyadicLeft m z, dyadicRight m z)
  invFun p i :=
    if hi : i.1 < 2 ^ m then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1 - 2 ^ m, by have := i.isLt; have := pow_succ' 2 m; omega⟩
  left_inv z := by
    ext i
    · by_cases hi : i.1 < 2 ^ m
      · simp only [hi, dite_true, dyadicLeft_apply]
      · simp only [hi, dite_false, dyadicRight_apply]
        have hfin : (⟨2 ^ m + (i.1 - 2 ^ m),
            by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ (m + 1))) = i :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
    · by_cases hi : i.1 < 2 ^ m
      · simp only [hi, dite_true, dyadicLeft_apply]
      · simp only [hi, dite_false, dyadicRight_apply]
        have hfin : (⟨2 ^ m + (i.1 - 2 ^ m),
            by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ (m + 1))) = i :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
  right_inv p := by
    ext i
    · simp only [dyadicLeft_apply, i.isLt, dite_true]
    · simp only [dyadicLeft_apply, i.isLt, dite_true]
    · have hnot : ¬ (2 ^ m + i.1 < 2 ^ m) := by omega
      simp only [dyadicRight_apply, hnot, dite_false]
      have hfin : (⟨2 ^ m + i.1 - 2 ^ m,
          by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ m)) = i :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
    · have hnot : ¬ (2 ^ m + i.1 < 2 ^ m) := by omega
      simp only [dyadicRight_apply, hnot, dite_false]
      have hfin : (⟨2 ^ m + i.1 - 2 ^ m,
          by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ m)) = i :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
  measurable_toFun := (measurable_dyadicLeft m).prodMk (measurable_dyadicRight m)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
      if hi : i.1 < 2 ^ m then p.1 ⟨i.1, hi⟩
      else p.2 ⟨i.1 - 2 ^ m, by have := i.isLt; have := pow_succ' 2 m; omega⟩)
    by_cases hi : i.1 < 2 ^ m
    · have hfun : (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
          if h : i.1 < 2 ^ m then p.1 ⟨i.1, h⟩
          else p.2 ⟨i.1 - 2 ^ m, by have := i.isLt; have := pow_succ' 2 m; omega⟩) =
          fun p ↦ p.1 ⟨i.1, hi⟩ := funext fun _ ↦ by simp [hi]
      rw [hfun]
      exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin (2 ^ m))).comp measurable_fst
    · have hfun : (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
          if h : i.1 < 2 ^ m then p.1 ⟨i.1, h⟩
          else p.2 ⟨i.1 - 2 ^ m, by have := i.isLt; have := pow_succ' 2 m; omega⟩) =
          fun p ↦ p.2 ⟨i.1 - 2 ^ m, by have := i.isLt; have := pow_succ' 2 m; omega⟩ :=
        funext fun _ ↦ by simp [hi]
      rw [hfun]
      exact (measurable_pi_apply
        (⟨i.1 - 2 ^ m, by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ m))).comp
        measurable_snd

lemma measurePreserving_dyadicSplitEquiv (μ : Measure (ℝ × Bool)) [IsProbabilityMeasure μ]
    (m : ℕ) :
    MeasurePreserving (dyadicSplitEquiv m)
      (Measure.pi fun _ : Fin (2 ^ (m + 1)) ↦ μ)
      ((Measure.pi fun _ : Fin (2 ^ m) ↦ μ).prod (Measure.pi fun _ : Fin (2 ^ m) ↦ μ)) := by
  let P : Fin (2 ^ (m + 1)) → Prop := fun i ↦ i.1 < 2 ^ m
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin (2 ^ (m + 1)) ↦ μ) P
  let eL : {i : Fin (2 ^ (m + 1)) // P i} ≃ Fin (2 ^ m) :=
    { toFun := fun i ↦ ⟨i.1.1, i.2⟩
      invFun := fun j ↦ ⟨⟨j.1, by have := j.isLt; have := pow_succ' 2 m; omega⟩, j.isLt⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  let eR : {i : Fin (2 ^ (m + 1)) // ¬ P i} ≃ Fin (2 ^ m) :=
    { toFun := fun i ↦
        ⟨i.1.1 - 2 ^ m, by
          have hlt := i.1.isLt; have hge : ¬ i.1.1 < 2 ^ m := i.2
          have := pow_succ' 2 m; omega⟩
      invFun := fun j ↦
        ⟨⟨2 ^ m + j.1, by have := j.isLt; have := pow_succ' 2 m; omega⟩,
          by dsimp [P]; omega⟩
      left_inv := fun i ↦ by
        have hge : ¬ i.1.1 < 2 ^ m := i.2
        ext; dsimp; omega
      right_inv := fun j ↦ by ext; dsimp; omega }
  have hL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) eL)
      (Measure.pi fun _ : {i : Fin (2 ^ (m + 1)) // P i} ↦ μ)
      (Measure.pi fun _ : Fin (2 ^ m) ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (2 ^ m) ↦ μ) eL
  have hR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) eR)
      (Measure.pi fun _ : {i : Fin (2 ^ (m + 1)) // ¬ P i} ↦ μ)
      (Measure.pi fun _ : Fin (2 ^ m) ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (2 ^ m) ↦ μ) eR
  have hcomp := (hL.prod hR).comp h1
  have hfun : (dyadicSplitEquiv m : (Fin (2 ^ (m + 1)) → ℝ × Bool) → _) =
      (Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) eL)
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) eR)) ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 ^ (m + 1)) ↦ ℝ × Bool) P) := by
    funext z
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · change dyadicLeft m z i =
        Equiv.piCongrLeft (fun _ ↦ ℝ × Bool) eL (fun j ↦ z j.1) i
      rw [show i = eL (eL.symm i) from (eL.apply_symm_apply i).symm,
        Equiv.piCongrLeft_apply_eq_cast]
      rfl
    · change dyadicRight m z i =
        Equiv.piCongrLeft (fun _ ↦ ℝ × Bool) eR (fun j ↦ z j.1) i
      rw [show i = eR (eR.symm i) from (eR.apply_symm_apply i).symm,
        Equiv.piCongrLeft_apply_eq_cast]
      rfl
  rwa [hfun]

lemma sumFst_succ (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) :
    sumFst (2 ^ (m + 1)) z =
      sumFst (2 ^ m) (dyadicLeft m z) + sumFst (2 ^ m) (dyadicRight m z) := by
  have heq : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ', two_mul]
  rw [sumFst_def, ← Equiv.sum_comp (finCongr heq), Fin.sum_univ_add]
  congr 1

lemma mem_stage2Event_succ_iff (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) :
    z ∈ gaussianComponentEvent (2 ^ (m + 1)) ↔
      dyadicLeft m z ∈ gaussianComponentEvent (2 ^ m) ∨
        dyadicRight m z ∈ gaussianComponentEvent (2 ^ m) := by
  simp only [mem_gaussianComponentEvent_iff]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < 2 ^ m
    · left; exact ⟨⟨i.1, hlt⟩, hi⟩
    · right
      refine ⟨⟨i.1 - 2 ^ m, by have := i.isLt; have := pow_succ' 2 m; omega⟩, ?_⟩
      have hfin : (⟨2 ^ m + (i.1 - 2 ^ m),
          by have := i.isLt; have := pow_succ' 2 m; omega⟩ : Fin (2 ^ (m + 1))) = i :=
        Fin.ext (by dsimp; omega)
      simpa only [dyadicRight_apply, hfin] using hi
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨⟨i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩, hi⟩
    · exact ⟨⟨2 ^ m + i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩, hi⟩

/-- Dyadic version of `combineEven (2 ^ m)` targeting `Fin (2 ^ (m + 1)) → ℝ`. -/
noncomputable def dyadicCombine (m : ℕ)
    (p : ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) × ℝ) : Fin (2 ^ (m + 1)) → ℝ :=
  fun i ↦ combineEven (2 ^ m) p ⟨i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩

lemma dyadicCombine_apply (m : ℕ) (p : ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) × ℝ)
    (i : Fin (2 ^ (m + 1))) :
    dyadicCombine m p i =
      combineEven (2 ^ m) p ⟨i.1, by have := i.isLt; have := pow_succ' 2 m; omega⟩ := rfl

lemma measurable_dyadicCombine (m : ℕ) : Measurable (dyadicCombine m) :=
  measurable_pi_iff.mpr fun _i ↦
    (measurable_pi_apply _).comp (show Measurable (combineEven (2 ^ m)) from
      (combineEvenCLM (2 ^ m)).continuous.measurable)

lemma sum_dyadicCombine (m : ℕ) (bL bR : Fin (2 ^ m) → ℝ) (v : ℝ) :
    ∑ i : Fin (2 ^ (m + 1)), dyadicCombine m ((bL, bR), v) i =
      (∑ i : Fin (2 ^ m), bL i) + (∑ i : Fin (2 ^ m), bR i) := by
  have hk_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have heq : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ', two_mul]
  rw [← Equiv.sum_comp (finCongr heq), Fin.sum_univ_add]
  have hL : ∑ i : Fin (2 ^ m),
      dyadicCombine m ((bL, bR), v) (finCongr heq (Fin.castAdd (2 ^ m) i)) =
      (∑ i : Fin (2 ^ m), bL i) + v / 2 := by
    have hpt (i : Fin (2 ^ m)) :
        dyadicCombine m ((bL, bR), v) (finCongr heq (Fin.castAdd (2 ^ m) i)) =
          bL i + ((2 * (2 ^ m : ℕ) : ℝ)⁻¹) * v := by
      have h1 := combineEven_lt (k := 2 ^ m) ((bL, bR), v)
        (i := ⟨i.1, by have := i.isLt; omega⟩) i.isLt
      simpa only [dyadicCombine_apply, finCongr_apply, Fin.val_cast, Fin.val_castAdd] using h1
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hk_pos.ne']
  have hR : ∑ i : Fin (2 ^ m),
      dyadicCombine m ((bL, bR), v) (finCongr heq (Fin.natAdd (2 ^ m) i)) =
      (∑ i : Fin (2 ^ m), bR i) - v / 2 := by
    have hpt (i : Fin (2 ^ m)) :
        dyadicCombine m ((bL, bR), v) (finCongr heq (Fin.natAdd (2 ^ m) i)) =
          bR i - ((2 * (2 ^ m : ℕ) : ℝ)⁻¹) * v := by
      have hge : ¬ (2 ^ m + i.1 < 2 ^ m) := by omega
      have h1 := combineEven_ge (k := 2 ^ m) ((bL, bR), v)
        (i := ⟨2 ^ m + i.1, by have := i.isLt; omega⟩) hge
      have hfin : (⟨2 ^ m + i.1 - 2 ^ m, by omega⟩ : Fin (2 ^ m)) = i :=
        Fin.ext (by dsimp; omega)
      simpa only [dyadicCombine_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hfin] using h1
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hk_pos.ne']
  rw [hL, hR]; ring

lemma map_dyadicCombine_gaussBridge (m : ℕ) :
    (((gaussBridge (2 ^ m)).prod (gaussBridge (2 ^ m))).prod
      (gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0)))).map (dyadicCombine m) =
      gaussBridge (2 ^ (m + 1)) := by
  let e : Fin (2 * 2 ^ m) ≃ Fin (2 ^ (m + 1)) := finCongr (pow_succ' 2 m).symm
  let castMap : (Fin (2 * 2 ^ m) → ℝ) → (Fin (2 ^ (m + 1)) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hcast_apply (f : Fin (2 * 2 ^ m) → ℝ) (i : Fin (2 ^ (m + 1))) :
      castMap f i = f (e.symm i) := by
    change Equiv.piCongrLeft (fun _ ↦ ℝ) e f i = f (e.symm i)
    rw [show i = e (e.symm i) from (e.apply_symm_apply i).symm,
      Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hcast_meas : Measurable castMap :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).measurable
  have hcomb_meas : Measurable (combineEven (2 ^ m)) :=
    (combineEvenCLM (2 ^ m)).continuous.measurable
  have hcomp : dyadicCombine m = castMap ∘ combineEven (2 ^ m) := by
    ext p i
    rw [Function.comp_apply, hcast_apply, dyadicCombine_apply]
    rfl
  have hnn : (2 * ((2 ^ m : ℕ) : ℝ≥0) : ℝ≥0) = ((2 * 2 ^ m : ℕ) : ℝ≥0) := by
    push_cast; rfl
  rw [hcomp, ← Measure.map_map hcast_meas hcomb_meas,
    hnn, map_combineEven_gaussBridge (Nat.one_le_two_pow)]
  rw [gaussBridge_def, gaussBridge_def,
    Measure.map_map hcast_meas (show Measurable (centerVec _) from
      (centerVecCLM _).continuous.measurable)]
  have hmp : MeasurePreserving castMap (stdGaussPi (2 * 2 ^ m)) (stdGaussPi (2 ^ (m + 1))) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) e
  rw [← hmp.map_eq, Measure.map_map (show Measurable (centerVec _) from
      (centerVecCLM _).continuous.measurable) hcast_meas]
  congr 1
  ext g i
  simp only [Function.comp_apply, hcast_apply, centerVec_apply]
  have hcard : ((2 * 2 ^ m : ℕ) : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast (pow_succ' 2 m).symm
  have hsum : ∑ j : Fin (2 * 2 ^ m), g j = ∑ j : Fin (2 ^ (m + 1)), g (e.symm j) :=
    (Equiv.sum_comp e.symm g).symm
  rw [hcard, hsum]

lemma gaussBridge_one_eq_dirac : gaussBridge 1 = Measure.dirac (0 : Fin 1 → ℝ) := by
  have hzero : centerVec 1 = fun _ ↦ (0 : Fin 1 → ℝ) := by
    ext g i
    simp [centerVec_apply, Fin.eq_zero i]
  rw [gaussBridge_def, hzero, Measure.map_const, measure_univ, one_smul]

/-- Conditional difference law at a Stage 2 dyadic node: deterministic `stage2CondGaussian` on
`gaussianComponentEvent (2 ^ m) × gaussianComponentEvent (2 ^ m)`, and independent
`N(0, 2 * 2 ^ m)` otherwise. -/
noncomputable def stage2DiffLaw {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) :
    Measure ℝ :=
  if (∃ i : Fin (2 ^ m), (dyadicLeft m z i).2 = true) ∧
      (∃ i : Fin (2 ^ m), (dyadicRight m z i).2 = true) then
    Measure.dirac (stage2CondGaussian M (2 ^ m)
      (sumFst (2 ^ m) (dyadicLeft m z) + sumFst (2 ^ m) (dyadicRight m z))
      (sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z)))
  else
    gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0))

instance isProbabilityMeasure_stage2DiffLaw {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) (z : Fin (2 ^ (m + 1)) → ℝ × Bool) :
    IsProbabilityMeasure (stage2DiffLaw M m z) := by
  unfold stage2DiffLaw; split_ifs <;> infer_instance

lemma stage2DiffLaw_eq_dirac {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) {z : Fin (2 ^ (m + 1)) → ℝ × Bool}
    (hL : ∃ i : Fin (2 ^ m), (dyadicLeft m z i).2 = true)
    (hR : ∃ i : Fin (2 ^ m), (dyadicRight m z i).2 = true) :
    stage2DiffLaw M m z = Measure.dirac (stage2CondGaussian M (2 ^ m)
      (sumFst (2 ^ m) (dyadicLeft m z) + sumFst (2 ^ m) (dyadicRight m z))
      (sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z))) := by
  unfold stage2DiffLaw
  split_ifs with h
  · rfl
  · exact absurd ⟨hL, hR⟩ h

lemma measurable_stage2DiffLaw {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    Measurable (stage2DiffLaw M m) := by
  have hset : MeasurableSet
      {z : Fin (2 ^ (m + 1)) → ℝ × Bool |
        (∃ i : Fin (2 ^ m), (dyadicLeft m z i).2 = true) ∧
        (∃ i : Fin (2 ^ m), (dyadicRight m z i).2 = true)} := by
    have heq : {z : Fin (2 ^ (m + 1)) → ℝ × Bool |
          (∃ i : Fin (2 ^ m), (dyadicLeft m z i).2 = true) ∧
          (∃ i : Fin (2 ^ m), (dyadicRight m z i).2 = true)} =
        (dyadicLeft m ⁻¹' gaussianComponentEvent (2 ^ m)) ∩
          (dyadicRight m ⁻¹' gaussianComponentEvent (2 ^ m)) := by
      ext z; simp [mem_gaussianComponentEvent_iff]
    rw [heq]
    exact (measurable_dyadicLeft m (measurableSet_gaussianComponentEvent (2 ^ m))).inter
      (measurable_dyadicRight m (measurableSet_gaussianComponentEvent (2 ^ m)))
  have hsL : Measurable (fun z ↦ sumFst (2 ^ m) (dyadicLeft m z)) :=
    (measurable_sumFst (2 ^ m)).comp (measurable_dyadicLeft m)
  have hsR : Measurable (fun z ↦ sumFst (2 ^ m) (dyadicRight m z)) :=
    (measurable_sumFst (2 ^ m)).comp (measurable_dyadicRight m)
  have hdir : Measurable (fun z : Fin (2 ^ (m + 1)) → ℝ × Bool ↦
      Measure.dirac (stage2CondGaussian M (2 ^ m)
        (sumFst (2 ^ m) (dyadicLeft m z) + sumFst (2 ^ m) (dyadicRight m z))
        (sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z)))) :=
    Measure.measurable_dirac.comp ((measurable_stage2CondGaussian M (2 ^ m)).comp
      ((hsL.add hsR).prodMk (hsL.sub hsR)))
  exact Measurable.ite hset hdir measurable_const

/-- Recursive Stage 2 zero-sum Gaussian bridge Markov kernel at dyadic scale `2 ^ m`. -/
noncomputable def stage2BridgeKernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) :
    ∀ m : ℕ, (Fin (2 ^ m) → ℝ × Bool) → Measure (Fin (2 ^ m) → ℝ)
  | 0 => fun _ ↦ Measure.dirac 0
  | m + 1 => fun z ↦
      (((stage2BridgeKernel M m (dyadicLeft m z)).prod
          (stage2BridgeKernel M m (dyadicRight m z))).prod
        (stage2DiffLaw M m z)).map (dyadicCombine m)

@[simp]
lemma stage2BridgeKernel_zero {ν : Measure ℝ} {t₀ : ℝ} (M : GaussianMixtureTruncation ν t₀)
    (z : Fin (2 ^ 0) → ℝ × Bool) :
    stage2BridgeKernel M 0 z = Measure.dirac 0 := rfl

@[simp]
lemma stage2BridgeKernel_succ {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ)
    (z : Fin (2 ^ (m + 1)) → ℝ × Bool) :
    stage2BridgeKernel M (m + 1) z =
      (((stage2BridgeKernel M m (dyadicLeft m z)).prod
          (stage2BridgeKernel M m (dyadicRight m z))).prod
        (stage2DiffLaw M m z)).map (dyadicCombine m) := rfl

instance isProbabilityMeasure_stage2BridgeKernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) :
    ∀ (m : ℕ) (z : Fin (2 ^ m) → ℝ × Bool),
      IsProbabilityMeasure (stage2BridgeKernel M m z)
  | 0, _ => by rw [stage2BridgeKernel_zero]; infer_instance
  | m + 1, z => by
      rw [stage2BridgeKernel_succ]
      let _ := isProbabilityMeasure_stage2BridgeKernel M m (dyadicLeft m z)
      let _ := isProbabilityMeasure_stage2BridgeKernel M m (dyadicRight m z)
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_dyadicCombine m).aemeasurable).mpr inferInstance

lemma measurable_stage2BridgeKernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) :
    ∀ m : ℕ, Measurable (stage2BridgeKernel M m)
  | 0 => measurable_const
  | m + 1 => by
      have ih := measurable_stage2BridgeKernel M m
      exact (Measure.measurable_map _ (measurable_dyadicCombine m)).comp
        (measurable_measure_prod
          (measurable_measure_prod (ih.comp (measurable_dyadicLeft m))
            (ih.comp (measurable_dyadicRight m)))
          (measurable_stage2DiffLaw M m))

lemma stage2BridgeKernel_sum_zero_ae {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) :
    ∀ (m : ℕ) (z : Fin (2 ^ m) → ℝ × Bool),
      ∀ᵐ b ∂(stage2BridgeKernel M m z), ∑ i : Fin (2 ^ m), b i = 0
  | 0, z => by
      rw [stage2BridgeKernel_zero, ae_dirac_iff (measurableSet_eq_fun
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)]
      simp
  | m + 1, z => by
      rw [stage2BridgeKernel_succ]
      have hm_set : MeasurableSet {b : Fin (2 ^ (m + 1)) → ℝ | ∑ i, b i = 0} :=
        measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          measurable_const
      rw [ae_map_iff (measurable_dyadicCombine m).aemeasurable hm_set]
      have hL := stage2BridgeKernel_sum_zero_ae M m (dyadicLeft m z)
      have hR := stage2BridgeKernel_sum_zero_ae M m (dyadicRight m z)
      have hmL : MeasurableSet {b : Fin (2 ^ m) → ℝ | ∑ i, b i = 0} :=
        measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          measurable_const
      have hmP : MeasurableSet
          {p : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ) |
            ∑ i, p.1 i = 0 ∧ ∑ i, p.2 i = 0} :=
        (measurable_fst hmL).inter (measurable_snd hmL)
      have hprod : ∀ᵐ p : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)
          ∂((stage2BridgeKernel M m (dyadicLeft m z)).prod
            (stage2BridgeKernel M m (dyadicRight m z))),
          ∑ i, p.1 i = 0 ∧ ∑ i, p.2 i = 0 := by
        rw [Measure.ae_prod_iff_ae_ae hmP]
        filter_upwards [hL] with bL hbL
        filter_upwards [hR] with bR hbR
        exact ⟨hbL, hbR⟩
      have hmP2 : MeasurableSet
          {w : ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) × ℝ |
            ∑ i, w.1.1 i = 0 ∧ ∑ i, w.1.2 i = 0} :=
        measurable_fst hmP
      have hprod2 : ∀ᵐ w : ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) × ℝ
          ∂(((stage2BridgeKernel M m (dyadicLeft m z)).prod
            (stage2BridgeKernel M m (dyadicRight m z))).prod (stage2DiffLaw M m z)),
          ∑ i, w.1.1 i = 0 ∧ ∑ i, w.1.2 i = 0 := by
        rw [Measure.ae_prod_iff_ae_ae hmP2]
        filter_upwards [hprod] with p hp
        exact ae_of_all _ fun _ ↦ hp
      filter_upwards [hprod2] with w hw
      rw [sum_dyadicCombine, hw.1, hw.2, add_zero]

/-- Full Stage 2 Markov kernel at dyadic scale `2 ^ m`, recombining `stage2BridgeKernel M m z`
with the randomized 1D Gaussian quantile root `rootQuantileLaw M.ν' (2 ^ m)`. -/
noncomputable def stage2Kernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ)
    (z : Fin (2 ^ m) → ℝ × Bool) : Measure (Fin (2 ^ m) → ℝ) :=
  ((stage2BridgeKernel M m z).prod
    (rootQuantileLaw M.ν' (2 ^ m) (fun i ↦ (z i).1))).map (addRootVec (2 ^ m))

lemma stage2Kernel_def {ν : Measure ℝ} {t₀ : ℝ} (M : GaussianMixtureTruncation ν t₀) (m : ℕ)
    (z : Fin (2 ^ m) → ℝ × Bool) :
    stage2Kernel M m z =
      ((stage2BridgeKernel M m z).prod
        (rootQuantileLaw M.ν' (2 ^ m) (fun i ↦ (z i).1))).map (addRootVec (2 ^ m)) := rfl

instance isProbabilityMeasure_stage2Kernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) (z : Fin (2 ^ m) → ℝ × Bool) :
    IsProbabilityMeasure (stage2Kernel M m z) := by
  rw [stage2Kernel_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (addRootVec (2 ^ m)) from
      (addRootVecCLM (2 ^ m)).continuous.measurable).aemeasurable).mpr inferInstance

lemma measurable_stage2Kernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    Measurable (stage2Kernel M m) := by
  have hfst : Measurable (fun z : Fin (2 ^ m) → ℝ × Bool ↦ fun i ↦ (z i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  exact (Measure.measurable_map _ (show Measurable (addRootVec (2 ^ m)) from
      (addRootVecCLM (2 ^ m)).continuous.measurable)).comp
    (measurable_measure_prod (measurable_stage2BridgeKernel M m)
      ((measurable_rootQuantileLaw M.ν' (2 ^ m)).comp hfst))

end Stage2TreeDef

/-! ### Section 2: Exact Joint Marginal, Gaussian Marginal, and Endpoint Exponential Moment -/

section Stage2Marginal

private lemma bind_add_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) {f : α → Measure β} (hf : Measurable f) :
    (μ₁ + μ₂).bind f = μ₁.bind f + μ₂.bind f := by
  ext A hA
  rw [Measure.bind_apply hA hf.aemeasurable, lintegral_add_measure,
    FunLike.coe_add, Pi.add_apply,
    Measure.bind_apply hA hf.aemeasurable, Measure.bind_apply hA hf.aemeasurable]

private lemma measurable_map_sumFst_stage2BridgeKernel {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    Measurable (fun z : Fin (2 ^ m) → ℝ × Bool ↦
      (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun z : Fin (2 ^ m) → ℝ × Bool ↦
      ((stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) A) =
      fun z ↦ ∫⁻ b, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sumFst (2 ^ m) z, b)
        ∂(stage2BridgeKernel M m z) := by
    ext z
    have hmz : Measurable (fun b : Fin (2 ^ m) → ℝ ↦ (sumFst (2 ^ m) z, b)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hmz hA, ← setLIntegral_one, ← lintegral_indicator (hmz hA)]
    refine lintegral_congr fun b ↦ rfl
  rw [heq]
  exact measurable_lintegral_measure_kernel (measurable_stage2BridgeKernel M m)
    ((measurable_const.indicator hA).comp
      (((measurable_sumFst (2 ^ m)).comp measurable_fst).prodMk measurable_snd))

private lemma bind_sum_bridge_lintegral {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀)
    {m : ℕ} {μ : Measure (Fin (2 ^ m) → ℝ × Bool)}
    (hμ : (μ.bind fun z ↦ (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
      (μ.map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m)))
    {F : ℝ × (Fin (2 ^ m) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, (∫⁻ b, F (sumFst (2 ^ m) z, b) ∂(stage2BridgeKernel M m z)) ∂μ =
      ∫⁻ s, (∫⁻ b, F (s, b) ∂(gaussBridge (2 ^ m))) ∂(μ.map (sumFst (2 ^ m))) := by
  have hm_k := measurable_map_sumFst_stage2BridgeKernel M m
  have h1 : ∫⁻ p, F p ∂(μ.bind fun z ↦ (stage2BridgeKernel M m z).map fun b ↦
        (sumFst (2 ^ m) z, b)) =
      ∫⁻ z, (∫⁻ b, F (sumFst (2 ^ m) z, b) ∂(stage2BridgeKernel M m z)) ∂μ := by
    rw [Measure.lintegral_bind hm_k.aemeasurable hF.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    exact lintegral_map hF (measurable_const.prodMk measurable_id)
  rw [← h1, hμ, lintegral_prod _ hF.aemeasurable]

private lemma bind_dyadic_step {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) {m : ℕ}
    {μL μR : Measure (Fin (2 ^ m) → ℝ × Bool)} [IsFiniteMeasure μL] [IsFiniteMeasure μR]
    (hL : (μL.bind fun z ↦ (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
      (μL.map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m)))
    (hR : (μR.bind fun z ↦ (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
      (μR.map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m)))
    (κ : ℝ × ℝ → Measure ℝ) (hκ_meas : Measurable κ)
    [∀ q, IsProbabilityMeasure (κ q)]
    (hκ : ((μL.map (sumFst (2 ^ m))).prod (μR.map (sumFst (2 ^ m)))).bind
        (fun q ↦ (κ q).map fun ξ ↦ (q.1 + q.2, ξ)) =
      (((μL.map (sumFst (2 ^ m))).prod (μR.map (sumFst (2 ^ m)))).map
        (fun q ↦ q.1 + q.2)).prod (gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0)))) :
    ((μL.prod μR).bind fun p ↦
      (((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
        (κ (sumFst (2 ^ m) p.1, sumFst (2 ^ m) p.2))).map
        fun w ↦ (sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2, dyadicCombine m w)) =
      ((μL.prod μR).map fun p ↦ sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2).prod
        (gaussBridge (2 ^ (m + 1))) := by
  let sL_map : (Fin (2 ^ m) → ℝ × Bool) → ℝ := sumFst (2 ^ m)
  let νL : Measure ℝ := μL.map sL_map
  let νR : Measure ℝ := μR.map sL_map
  have hνL_fin : IsFiniteMeasure νL := Measure.isFiniteMeasure_map μL sL_map
  have hνR_fin : IsFiniteMeasure νR := Measure.isFiniteMeasure_map μR sL_map
  have hsum_map : (νL.prod νR).map (fun q : ℝ × ℝ ↦ q.1 + q.2) =
      (μL.prod μR).map (fun p ↦ sL_map p.1 + sL_map p.2) := by
    dsimp only [νL, νR, sL_map]
    rw [Measure.map_prod_map μL μR (measurable_sumFst (2 ^ m)) (measurable_sumFst (2 ^ m)),
      Measure.map_map (show Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) from
        measurable_fst.add measurable_snd)
        ((measurable_sumFst (2 ^ m)).prodMap (measurable_sumFst (2 ^ m)))]
    rfl
  have hm_big : Measurable
      (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
        (((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
          (κ (sL_map p.1, sL_map p.2))).map
          fun w ↦ (sL_map p.1 + sL_map p.2, dyadicCombine m w)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hK_meas : Measurable
        (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
          ((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
            (κ (sL_map p.1, sL_map p.2))) :=
      measurable_measure_prod
        (measurable_measure_prod
          ((measurable_stage2BridgeKernel M m).comp measurable_fst)
          ((measurable_stage2BridgeKernel M m).comp measurable_snd))
        (hκ_meas.comp (((measurable_sumFst (2 ^ m)).comp measurable_fst).prodMk
          ((measurable_sumFst (2 ^ m)).comp measurable_snd)))
    have heq : (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
        ((((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
          (κ (sL_map p.1, sL_map p.2))).map
          fun w ↦ (sL_map p.1 + sL_map p.2, dyadicCombine m w)) A) =
        fun p ↦ ∫⁻ w, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (sL_map p.1 + sL_map p.2, dyadicCombine m w)
          ∂(((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
            (κ (sL_map p.1, sL_map p.2))) := by
      ext p
      have hmp : Measurable (fun w ↦ (sL_map p.1 + sL_map p.2, dyadicCombine m w)) :=
        measurable_const.prodMk (measurable_dyadicCombine m)
      rw [Measure.map_apply hmp hA, ← setLIntegral_one, ← lintegral_indicator (hmp hA)]
      refine lintegral_congr fun w ↦ rfl
    rw [heq]
    exact measurable_lintegral_measure_kernel hK_meas
      ((measurable_const.indicator hA).comp
        (((((measurable_sumFst (2 ^ m)).comp measurable_fst).comp measurable_fst).add
          (((measurable_sumFst (2 ^ m)).comp measurable_snd).comp measurable_fst)).prodMk
          ((measurable_dyadicCombine m).comp measurable_snd)))
  ext A hA
  let indA : ℝ × (Fin (2 ^ (m + 1)) → ℝ) → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hindA : Measurable indA := measurable_const.indicator hA
  rw [Measure.bind_apply hA hm_big.aemeasurable]
  have hinner_eq (p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool)) :
      ((((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
        (κ (sL_map p.1, sL_map p.2))).map
        fun w ↦ (sL_map p.1 + sL_map p.2, dyadicCombine m w)) A =
      ∫⁻ bL, (∫⁻ bR, (∫⁻ ξ,
            indA (sL_map p.1 + sL_map p.2, dyadicCombine m ((bL, bR), ξ))
            ∂(κ (sL_map p.1, sL_map p.2)))
          ∂(stage2BridgeKernel M m p.2)) ∂(stage2BridgeKernel M m p.1) := by
    let φ : ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) × ℝ →
        ℝ × (Fin (2 ^ (m + 1)) → ℝ) :=
      fun w ↦ (sL_map p.1 + sL_map p.2, dyadicCombine m w)
    have hmp : Measurable φ := measurable_const.prodMk (measurable_dyadicCombine m)
    rw [Measure.map_apply hmp hA, ← setLIntegral_one, ← lintegral_indicator (hmp hA)]
    have hind_w : (fun w ↦ (φ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) =
        fun w ↦ indA (φ w) := funext fun _ ↦ rfl
    have hcomp_m : Measurable (fun w ↦ indA (φ w)) := hindA.comp hmp
    rw [hind_w, lintegral_prod _ hcomp_m.aemeasurable,
      lintegral_prod _ (Measurable.lintegral_prod_right' hcomp_m).aemeasurable]
  simp_rw [hinner_eq]
  have hF_meas : Measurable
      (fun q : ((ℝ × (Fin (2 ^ m) → ℝ)) × (ℝ × (Fin (2 ^ m) → ℝ))) ↦
        ∫⁻ ξ, indA (q.1.1 + q.2.1, dyadicCombine m ((q.1.2, q.2.2), ξ))
          ∂(κ (q.1.1, q.2.1))) :=
    measurable_lintegral_measure_kernel
      (show Measurable
          (fun q : ((ℝ × (Fin (2 ^ m) → ℝ)) × (ℝ × (Fin (2 ^ m) → ℝ))) ↦
            κ (q.1.1, q.2.1)) from
        hκ_meas.comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
      (hindA.comp ((((measurable_fst.comp measurable_fst).comp measurable_fst).add
        ((measurable_fst.comp measurable_snd).comp measurable_fst)).prodMk
        ((measurable_dyadicCombine m).comp
          ((((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_snd).comp measurable_fst)).prodMk
            measurable_snd))))
  have hm_outer : Measurable
      (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
        ∫⁻ bL, (∫⁻ bR, (∫⁻ ξ,
              indA (sL_map p.1 + sL_map p.2, dyadicCombine m ((bL, bR), ξ))
              ∂(κ (sL_map p.1, sL_map p.2)))
            ∂(stage2BridgeKernel M m p.2)) ∂(stage2BridgeKernel M m p.1)) := by
    have hK_p : Measurable
        (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
          (stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)) :=
      measurable_measure_prod ((measurable_stage2BridgeKernel M m).comp measurable_fst)
        ((measurable_stage2BridgeKernel M m).comp measurable_snd)
    have heq : (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
          ∫⁻ bL, (∫⁻ bR, (∫⁻ ξ,
                indA (sL_map p.1 + sL_map p.2, dyadicCombine m ((bL, bR), ξ))
                ∂(κ (sL_map p.1, sL_map p.2)))
              ∂(stage2BridgeKernel M m p.2)) ∂(stage2BridgeKernel M m p.1)) =
        fun p ↦ ∫⁻ b : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ),
          (∫⁻ ξ, indA (sL_map p.1 + sL_map p.2, dyadicCombine m (b, ξ))
            ∂(κ (sL_map p.1, sL_map p.2)))
          ∂((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)) := by
      ext p
      have hmp2 : Measurable (fun b : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ) ↦
          ∫⁻ ξ, indA (sL_map p.1 + sL_map p.2, dyadicCombine m (b, ξ))
            ∂(κ (sL_map p.1, sL_map p.2))) :=
        hF_meas.comp (((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)))
      exact (lintegral_prod _ hmp2.aemeasurable).symm
    rw [heq]
    exact measurable_lintegral_measure_kernel hK_p
      (hF_meas.comp (((((measurable_sumFst (2 ^ m)).comp measurable_fst).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)).prodMk
        ((((measurable_sumFst (2 ^ m)).comp measurable_snd).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))))
  rw [lintegral_prod _ hm_outer.aemeasurable]
  have hstep1 : ∀ zL : Fin (2 ^ m) → ℝ × Bool,
      ∫⁻ zR, (∫⁻ bL, (∫⁻ bR, (∫⁻ ξ,
              indA (sL_map zL + sL_map zR, dyadicCombine m ((bL, bR), ξ))
              ∂(κ (sL_map zL, sL_map zR)))
            ∂(stage2BridgeKernel M m zR)) ∂(stage2BridgeKernel M m zL)) ∂μR =
      ∫⁻ bL, (∫⁻ sR, (∫⁻ bR, (∫⁻ ξ,
              indA (sL_map zL + sR, dyadicCombine m ((bL, bR), ξ))
              ∂(κ (sL_map zL, sR)))
            ∂(gaussBridge (2 ^ m))) ∂νR) ∂(stage2BridgeKernel M m zL) := fun zL ↦ by
    have hm_swap : Measurable (fun q : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ) ↦
        ∫⁻ bR, (∫⁻ ξ, indA (sL_map zL + sL_map q.1, dyadicCombine m ((q.2, bR), ξ))
          ∂(κ (sL_map zL, sL_map q.1))) ∂(stage2BridgeKernel M m q.1)) :=
      measurable_lintegral_measure_kernel
        (show Measurable
            (fun q : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ) ↦
              stage2BridgeKernel M m q.1) from
          (measurable_stage2BridgeKernel M m).comp measurable_fst)
        (hF_meas.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
          ((((measurable_sumFst (2 ^ m)).comp measurable_fst).comp measurable_fst).prodMk
            measurable_snd)))
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    refine lintegral_congr fun bL ↦ ?_
    have hFR : Measurable (fun q : ℝ × (Fin (2 ^ m) → ℝ) ↦
        ∫⁻ ξ, indA (sL_map zL + q.1, dyadicCombine m ((bL, q.2), ξ))
          ∂(κ (sL_map zL, q.1))) :=
      hF_meas.comp ((measurable_const (a := (sL_map zL, bL))).prodMk measurable_id)
    exact bind_sum_bridge_lintegral M hR hFR
  simp_rw [hstep1]
  have hFL : Measurable (fun q : ℝ × (Fin (2 ^ m) → ℝ) ↦
      ∫⁻ sR, (∫⁻ bR, (∫⁻ ξ, indA (q.1 + sR, dyadicCombine m ((q.2, bR), ξ))
        ∂(κ (q.1, sR))) ∂(gaussBridge (2 ^ m))) ∂νR) := by
    have h1 : Measurable
        (fun p : (ℝ × (Fin (2 ^ m) → ℝ)) × (ℝ × (Fin (2 ^ m) → ℝ)) ↦
          ∫⁻ ξ, indA (p.1.1 + p.2.1, dyadicCombine m ((p.1.2, p.2.2), ξ))
            ∂(κ (p.1.1, p.2.1))) :=
      hF_meas
    have h2 : Measurable (fun p : (ℝ × (Fin (2 ^ m) → ℝ)) × ℝ ↦
        ∫⁻ bR, (∫⁻ ξ, indA (p.1.1 + p.2, dyadicCombine m ((p.1.2, bR), ξ))
          ∂(κ (p.1.1, p.2))) ∂(gaussBridge (2 ^ m))) :=
      Measurable.lintegral_prod_right' (h1.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact Measurable.lintegral_prod_right' h2
  rw [bind_sum_bridge_lintegral M hL hFL]
  have hswap1 :
      ∫⁻ sL, (∫⁻ bL, (∫⁻ sR, (∫⁻ bR, (∫⁻ ξ,
              indA (sL + sR, dyadicCombine m ((bL, bR), ξ))
              ∂(κ (sL, sR))) ∂(gaussBridge (2 ^ m))) ∂νR)
          ∂(gaussBridge (2 ^ m))) ∂νL =
      ∫⁻ bL, (∫⁻ bR, (∫⁻ q : ℝ × ℝ, (∫⁻ ξ,
              indA (q.1 + q.2, dyadicCombine m ((bL, bR), ξ))
              ∂(κ q)) ∂(νL.prod νR))
          ∂(gaussBridge (2 ^ m))) ∂(gaussBridge (2 ^ m)) := by
    rw [lintegral_lintegral_swap hFL.aemeasurable]
    refine lintegral_congr fun bL ↦ ?_
    have hm2 : Measurable (fun q : ℝ × ℝ ↦
        ∫⁻ bR, (∫⁻ ξ, indA (q.1 + q.2, dyadicCombine m ((bL, bR), ξ))
          ∂(κ q)) ∂(gaussBridge (2 ^ m))) :=
      Measurable.lintegral_prod_right' (hF_meas.comp
        (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    rw [← lintegral_prod _ hm2.aemeasurable]
    have hm3 : Measurable (fun p : (ℝ × ℝ) × (Fin (2 ^ m) → ℝ) ↦
        ∫⁻ ξ, indA (p.1.1 + p.1.2, dyadicCombine m ((bL, p.2), ξ)) ∂(κ p.1)) :=
      hF_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact lintegral_lintegral_swap hm3.aemeasurable
  rw [hswap1]
  have hκ_apply (bL bR : Fin (2 ^ m) → ℝ) :
      ∫⁻ q : ℝ × ℝ, (∫⁻ ξ, indA (q.1 + q.2, dyadicCombine m ((bL, bR), ξ)) ∂(κ q))
          ∂(νL.prod νR) =
      ∫⁻ s, (∫⁻ ξ, indA (s, dyadicCombine m ((bL, bR), ξ))
        ∂(gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0))))
        ∂((νL.prod νR).map fun q ↦ q.1 + q.2) := by
    have hm_κ : Measurable (fun q : ℝ × ℝ ↦ (κ q).map fun ξ ↦ (q.1 + q.2, ξ)) := by
      refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
      have heq : (fun q : ℝ × ℝ ↦ ((κ q).map fun ξ ↦ (q.1 + q.2, ξ)) B) =
          fun q ↦ ∫⁻ ξ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1 + q.2, ξ)
            ∂(κ q) := by
        ext q
        have hmq : Measurable (fun ξ : ℝ ↦ (q.1 + q.2, ξ)) :=
          measurable_const.prodMk measurable_id
        rw [Measure.map_apply hmq hB, ← setLIntegral_one, ← lintegral_indicator (hmq hB)]
        refine lintegral_congr fun ξ ↦ rfl
      rw [heq]
      exact measurable_lintegral_measure_kernel hκ_meas
        ((measurable_const.indicator hB).comp
          (((measurable_fst.comp measurable_fst).add
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    have hG : Measurable (fun p : ℝ × ℝ ↦ indA (p.1, dyadicCombine m ((bL, bR), p.2))) :=
      hindA.comp (measurable_fst.prodMk ((measurable_dyadicCombine m).comp
        (measurable_const.prodMk measurable_snd)))
    have hbind : ∫⁻ p, indA (p.1, dyadicCombine m ((bL, bR), p.2))
        ∂((νL.prod νR).bind fun q ↦ (κ q).map fun ξ ↦ (q.1 + q.2, ξ)) =
        ∫⁻ q : ℝ × ℝ,
          (∫⁻ ξ, indA (q.1 + q.2, dyadicCombine m ((bL, bR), ξ)) ∂(κ q))
          ∂(νL.prod νR) := by
      rw [Measure.lintegral_bind hm_κ.aemeasurable hG.aemeasurable]
      refine lintegral_congr fun q ↦ ?_
      exact lintegral_map hG (measurable_const.prodMk measurable_id)
    rw [← hbind, hκ, lintegral_prod _ hG.aemeasurable]
  simp_rw [hκ_apply, hsum_map]
  set νS : Measure ℝ := (μL.prod μR).map fun p ↦ sL_map p.1 + sL_map p.2
  have hνS_fin : IsFiniteMeasure νS :=
    Measure.isFiniteMeasure_map (μL.prod μR) (fun p ↦ sL_map p.1 + sL_map p.2)
  have hm_comb : Measurable
      (fun q : (((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) × ℝ) × ℝ ↦
        indA (q.2, dyadicCombine m q.1)) :=
    hindA.comp (measurable_snd.prodMk ((measurable_dyadicCombine m).comp measurable_fst))
  have hcollapse :
      ∫⁻ bL, (∫⁻ bR, (∫⁻ s, (∫⁻ ξ, indA (s, dyadicCombine m ((bL, bR), ξ))
          ∂(gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0)))) ∂νS)
        ∂(gaussBridge (2 ^ m))) ∂(gaussBridge (2 ^ m)) =
      ∫⁻ s, (∫⁻ w, indA (s, dyadicCombine m w)
        ∂(((gaussBridge (2 ^ m)).prod (gaussBridge (2 ^ m))).prod
          (gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0))))) ∂νS := by
    have hm_in (bL bR : Fin (2 ^ m) → ℝ) : Measurable (fun p : ℝ × ℝ ↦
        indA (p.1, dyadicCombine m ((bL, bR), p.2))) :=
      hindA.comp (measurable_fst.prodMk ((measurable_dyadicCombine m).comp
        (measurable_const.prodMk measurable_snd)))
    have hsw : ∀ bL bR : Fin (2 ^ m) → ℝ,
        ∫⁻ s, (∫⁻ ξ, indA (s, dyadicCombine m ((bL, bR), ξ))
          ∂(gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0)))) ∂νS =
        ∫⁻ ξ, (∫⁻ s, indA (s, dyadicCombine m ((bL, bR), ξ)) ∂νS)
          ∂(gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0))) := fun bL bR ↦
      lintegral_lintegral_swap (hm_in bL bR).aemeasurable
    simp_rw [hsw]
    have hm_w : Measurable (fun w : ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) × ℝ ↦
        ∫⁻ s, indA (s, dyadicCombine m w) ∂νS) :=
      Measurable.lintegral_prod_right' hm_comb
    have hm_bb : Measurable (fun bb : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ) ↦
        ∫⁻ ξ, (∫⁻ s, indA (s, dyadicCombine m (bb, ξ)) ∂νS)
          ∂(gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0)))) :=
      Measurable.lintegral_prod_right' hm_w
    rw [← lintegral_prod _ hm_bb.aemeasurable, ← lintegral_prod _ hm_w.aemeasurable,
      lintegral_lintegral_swap hm_comb.aemeasurable]
  rw [hcollapse, Measure.prod_apply hA]
  refine lintegral_congr fun s ↦ ?_
  have hms : Measurable (fun b : Fin (2 ^ (m + 1)) → ℝ ↦ indA (s, b)) :=
    hindA.comp (measurable_const.prodMk measurable_id)
  rw [← map_dyadicCombine_gaussBridge m, ← lintegral_map hms (measurable_dyadicCombine m)]
  rw [← setLIntegral_one, ← lintegral_indicator (measurable_prodMk_left hA)]
  refine lintegral_congr fun b ↦ rfl

private lemma bind_const_gauss_eq {νL νR : Measure ℝ} (v : ℝ≥0) :
    (νL.prod νR).bind (fun q ↦ (gaussianReal 0 v).map fun ξ ↦ (q.1 + q.2, ξ)) =
      ((νL.prod νR).map fun q ↦ q.1 + q.2).prod (gaussianReal 0 v) := by
  have hm_k : Measurable
      (fun q : ℝ × ℝ ↦ (gaussianReal 0 v).map fun ξ ↦ (q.1 + q.2, ξ)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have heq : (fun q : ℝ × ℝ ↦ ((gaussianReal 0 v).map fun ξ ↦ (q.1 + q.2, ξ)) A) =
        fun q ↦ ∫⁻ ξ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1 + q.2, ξ)
          ∂(gaussianReal 0 v) := by
      ext q
      have hmq : Measurable (fun ξ : ℝ ↦ (q.1 + q.2, ξ)) :=
        measurable_const.prodMk measurable_id
      rw [Measure.map_apply hmq hA, ← setLIntegral_one, ← lintegral_indicator (hmq hA)]
      refine lintegral_congr fun ξ ↦ rfl
    rw [heq]
    exact Measurable.lintegral_prod_right' ((measurable_const.indicator hA).comp
      (((measurable_fst.comp measurable_fst).add
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  ext A hA
  have hadd : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
  rw [Measure.bind_apply hA hm_k.aemeasurable, Measure.prod_apply hA,
    lintegral_map (measurable_measure_prodMk_left hA) hadd]
  refine lintegral_congr fun q ↦ ?_
  have hmq : Measurable (fun ξ : ℝ ↦ (q.1 + q.2, ξ)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hmq hA]

private lemma bind_cond_gauss_eq {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    let μn :=
      (Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair).restrict (gaussianComponentEvent (2 ^ m))
    ((μn.map (sumFst (2 ^ m))).prod (μn.map (sumFst (2 ^ m)))).bind
        (fun q ↦ (Measure.dirac (stage2CondGaussian M (2 ^ m) (q.1 + q.2) (q.1 - q.2))).map
          fun ξ ↦ (q.1 + q.2, ξ)) =
      (((μn.map (sumFst (2 ^ m))).prod (μn.map (sumFst (2 ^ m)))).map fun q ↦ q.1 + q.2).prod
        (gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0))) := by
  intro μn
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (q.1 + q.2, stage2CondGaussian M (2 ^ m) (q.1 + q.2) (q.1 - q.2))
  have hΦ : Measurable Φ :=
    (measurable_fst.add measurable_snd).prodMk
      ((measurable_stage2CondGaussian M (2 ^ m)).comp
        ((measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)))
  have hdir_map (q : ℝ × ℝ) :
      (Measure.dirac (stage2CondGaussian M (2 ^ m) (q.1 + q.2) (q.1 - q.2))).map
        (fun ξ ↦ (q.1 + q.2, ξ)) = Measure.dirac (Φ q) :=
    Measure.map_dirac' (measurable_const.prodMk measurable_id) _
  simp_rw [hdir_map]
  have hbind_eq :
      ((μn.map (sumFst (2 ^ m))).prod (μn.map (sumFst (2 ^ m)))).bind
          (fun q ↦ Measure.dirac (Φ q)) =
        ((μn.map (sumFst (2 ^ m))).prod (μn.map (sumFst (2 ^ m)))).map Φ := by
    ext A hA
    have hmd : Measurable (fun q : ℝ × ℝ ↦ Measure.dirac (Φ q)) :=
      Measure.measurable_dirac.comp hΦ
    rw [Measure.bind_apply hA hmd.aemeasurable,
      Measure.map_apply hΦ hA, ← setLIntegral_one, ← lintegral_indicator (hΦ hA)]
    refine lintegral_congr fun q ↦ ?_
    rw [Measure.dirac_apply' _ hA]
    rfl
  have hadd : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
  rw [hbind_eq,
    Measure.map_prod_map μn μn (measurable_sumFst (2 ^ m)) (measurable_sumFst (2 ^ m)),
    Measure.map_map hΦ ((measurable_sumFst (2 ^ m)).prodMap (measurable_sumFst (2 ^ m))),
    Measure.map_map hadd ((measurable_sumFst (2 ^ m)).prodMap (measurable_sumFst (2 ^ m)))]
  have hmain := map_sum_stage2CondGaussian_prod M (Nat.one_le_two_pow (n := m))
  dsimp only at hmain
  have hfst : ((μn.prod μn).map (fun p ↦ sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2)) =
      volume.withDensity fun s ↦ ENNReal.ofReal (stage2ConvDensity M (2 ^ m) s) := by
    have h1 := congrArg (fun ρ ↦ ρ.map Prod.fst) hmain
    have hmeas_p : Measurable
        (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
          (∑ i, (p.1 i).1 + ∑ i, (p.2 i).1,
            stage2CondGaussian M (2 ^ m)
              (∑ i, (p.1 i).1 + ∑ i, (p.2 i).1)
              (∑ i, (p.1 i).1 - ∑ i, (p.2 i).1))) :=
      hΦ.comp ((measurable_sumFst (2 ^ m)).prodMap (measurable_sumFst (2 ^ m)))
    rw [Measure.map_map measurable_fst hmeas_p,
      Measure.map_fst_prod, measure_univ, one_smul] at h1
    exact h1
  have hadd_eq :
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (sumFst (2 ^ m)) (sumFst (2 ^ m)) =
        fun p ↦ sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2 := rfl
  rw [hadd_eq, hfst]
  exact hmain

/-- Exact joint marginal induction on `m` on BOTH `gaussianComponentEvent (2 ^ m)` and its
complement. -/
theorem stage2BridgeKernel_joint_marginal_events {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) :
    ∀ m : ℕ,
      let μm := Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair
      let Em := gaussianComponentEvent (2 ^ m)
      ((μm.restrict Em).bind fun z ↦
          (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
        ((μm.restrict Em).map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m)) ∧
      ((μm.restrict Emᶜ).bind fun z ↦
          (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
        ((μm.restrict Emᶜ).map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m))
  | 0 => by
      dsimp only
      have hgb : gaussBridge (2 ^ 0) = Measure.dirac (0 : Fin (2 ^ 0) → ℝ) :=
        gaussBridge_one_eq_dirac
      simp only [stage2BridgeKernel_zero, hgb]
      have h0 (ρ : Measure (Fin 1 → ℝ × Bool)) [IsFiniteMeasure ρ] :
          (ρ.bind fun z ↦ (Measure.dirac (0 : Fin 1 → ℝ)).map fun b ↦ (sumFst 1 z, b)) =
            (ρ.map (sumFst 1)).prod (Measure.dirac (0 : Fin 1 → ℝ)) := by
        have hdir (z : Fin 1 → ℝ × Bool) :
            (Measure.dirac (0 : Fin 1 → ℝ)).map (fun b ↦ (sumFst 1 z, b)) =
              Measure.dirac (sumFst 1 z, (0 : Fin 1 → ℝ)) :=
          Measure.map_dirac' (measurable_const.prodMk measurable_id) _
        simp_rw [hdir]
        have hm : Measurable (fun z : Fin 1 → ℝ × Bool ↦
            Measure.dirac (sumFst 1 z, (0 : Fin 1 → ℝ))) :=
          Measure.measurable_dirac.comp ((measurable_sumFst 1).prodMk measurable_const)
        ext A hA
        rw [Measure.bind_apply hA hm.aemeasurable, Measure.prod_apply hA,
          lintegral_map (measurable_measure_prodMk_left hA) (measurable_sumFst 1)]
        refine lintegral_congr fun z ↦ ?_
        rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (measurable_prodMk_left hA)]
        rfl
      exact ⟨h0 _, h0 _⟩
  | m + 1 => by
      obtain ⟨ihE, ihEc⟩ := stage2BridgeKernel_joint_marginal_events M m
      dsimp only at ihE ihEc ⊢
      set μm := Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair
      set μm1 := Measure.pi fun _ : Fin (2 ^ (m + 1)) ↦ M.νPair
      set Em := gaussianComponentEvent (2 ^ m)
      set Em1 := gaussianComponentEvent (2 ^ (m + 1))
      have hmp := measurePreserving_dyadicSplitEquiv M.νPair m
      have hEm_meas : MeasurableSet Em := measurableSet_gaussianComponentEvent (2 ^ m)
      have hpull (S : Set (Fin (2 ^ (m + 1)) → ℝ × Bool)) (hS : MeasurableSet S)
          (T : Set ((Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool)))
          (hST : dyadicSplitEquiv m ⁻¹' T = S) :
          (μm1.restrict S).map (dyadicSplitEquiv m) = (μm.prod μm).restrict T := by
        have hT : MeasurableSet T :=
          (dyadicSplitEquiv m).measurableSet_preimage.mp (hST.symm ▸ hS)
        rw [← hST, ← hmp.map_eq,
          Measure.restrict_map (dyadicSplitEquiv m).measurable hT]
      have hstep_pull (S : Set (Fin (2 ^ (m + 1)) → ℝ × Bool)) (hS : MeasurableSet S)
          (ρ : Measure ((Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool)))
          (hρ : (μm1.restrict S).map (dyadicSplitEquiv m) = ρ)
          (κ : ℝ × ℝ → Measure ℝ) (hκ_meas : Measurable κ)
          [∀ q, IsProbabilityMeasure (κ q)]
          (hκ_eq : ∀ z ∈ S, stage2DiffLaw M m z =
            κ (sumFst (2 ^ m) (dyadicLeft m z), sumFst (2 ^ m) (dyadicRight m z))) :
          ((μm1.restrict S).bind fun z ↦
              (stage2BridgeKernel M (m + 1) z).map fun b ↦ (sumFst (2 ^ (m + 1)) z, b)) =
            ρ.bind fun p ↦
              (((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
                (κ (sumFst (2 ^ m) p.1, sumFst (2 ^ m) p.2))).map
                fun w ↦ (sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2, dyadicCombine m w) := by
        have hm1 : Measurable (fun z : Fin (2 ^ (m + 1)) → ℝ × Bool ↦
            (stage2BridgeKernel M (m + 1) z).map fun b ↦ (sumFst (2 ^ (m + 1)) z, b)) := by
          refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
          have heq : (fun z : Fin (2 ^ (m + 1)) → ℝ × Bool ↦
              ((stage2BridgeKernel M (m + 1) z).map
                fun b ↦ (sumFst (2 ^ (m + 1)) z, b)) A) =
              fun z ↦ ∫⁻ b, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
                (sumFst (2 ^ (m + 1)) z, b)
                ∂(stage2BridgeKernel M (m + 1) z) := by
            ext z
            have hmz : Measurable (fun b : Fin (2 ^ (m + 1)) → ℝ ↦
                (sumFst (2 ^ (m + 1)) z, b)) := measurable_const.prodMk measurable_id
            rw [Measure.map_apply hmz hA, ← setLIntegral_one, ← lintegral_indicator (hmz hA)]
            refine lintegral_congr fun b ↦ rfl
          rw [heq]
          exact measurable_lintegral_measure_kernel (measurable_stage2BridgeKernel M (m + 1))
            ((measurable_const.indicator hA).comp
              (((measurable_sumFst (2 ^ (m + 1))).comp measurable_fst).prodMk measurable_snd))
        have hm2 : Measurable
            (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
              (((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
                (κ (sumFst (2 ^ m) p.1, sumFst (2 ^ m) p.2))).map
                fun w ↦ (sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2, dyadicCombine m w)) := by
          refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
          have hKp : Measurable
              (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
                ((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
                  (κ (sumFst (2 ^ m) p.1, sumFst (2 ^ m) p.2))) :=
            measurable_measure_prod
              (measurable_measure_prod
                ((measurable_stage2BridgeKernel M m).comp measurable_fst)
                ((measurable_stage2BridgeKernel M m).comp measurable_snd))
              (hκ_meas.comp (((measurable_sumFst (2 ^ m)).comp measurable_fst).prodMk
                ((measurable_sumFst (2 ^ m)).comp measurable_snd)))
          have heq : (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
              ((((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
                (κ (sumFst (2 ^ m) p.1, sumFst (2 ^ m) p.2))).map
                fun w ↦ (sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2, dyadicCombine m w)) A) =
              fun p ↦ ∫⁻ w, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
                (sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2, dyadicCombine m w)
                ∂(((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
                  (κ (sumFst (2 ^ m) p.1, sumFst (2 ^ m) p.2))) := by
            ext p
            have hmp2 : Measurable (fun w ↦
                (sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2, dyadicCombine m w)) :=
              measurable_const.prodMk (measurable_dyadicCombine m)
            rw [Measure.map_apply hmp2 hA, ← setLIntegral_one, ← lintegral_indicator (hmp2 hA)]
            refine lintegral_congr fun w ↦ rfl
          rw [heq]
          exact measurable_lintegral_measure_kernel hKp
            ((measurable_const.indicator hA).comp
              (((((measurable_sumFst (2 ^ m)).comp measurable_fst).comp measurable_fst).add
                (((measurable_sumFst (2 ^ m)).comp measurable_snd).comp measurable_fst)).prodMk
                ((measurable_dyadicCombine m).comp measurable_snd)))
        ext A hA
        have hm2A : Measurable
            (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
              ((((stage2BridgeKernel M m p.1).prod (stage2BridgeKernel M m p.2)).prod
                (κ (sumFst (2 ^ m) p.1, sumFst (2 ^ m) p.2))).map
                fun w ↦ (sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2, dyadicCombine m w)) A) :=
          (Measure.measurable_coe hA).comp hm2
        rw [Measure.bind_apply hA hm1.aemeasurable, Measure.bind_apply hA hm2.aemeasurable, ← hρ,
          lintegral_map hm2A (dyadicSplitEquiv m).measurable]
        refine setLIntegral_congr_fun hS fun z hz ↦ ?_
        have hpair : Measurable (fun b : Fin (2 ^ (m + 1)) → ℝ ↦
            (sumFst (2 ^ (m + 1)) z, b)) := measurable_const.prodMk measurable_id
        rw [stage2BridgeKernel_succ,
          Measure.map_map hpair (measurable_dyadicCombine m),
          hκ_eq z hz, sumFst_succ]
        rfl
      let Q11 : Set (Fin (2 ^ (m + 1)) → ℝ × Bool) := dyadicSplitEquiv m ⁻¹' (Em ×ˢ Em)
      let Q10 : Set (Fin (2 ^ (m + 1)) → ℝ × Bool) := dyadicSplitEquiv m ⁻¹' (Em ×ˢ Emᶜ)
      let Q01 : Set (Fin (2 ^ (m + 1)) → ℝ × Bool) := dyadicSplitEquiv m ⁻¹' (Emᶜ ×ˢ Em)
      let Q00 : Set (Fin (2 ^ (m + 1)) → ℝ × Bool) :=
        dyadicSplitEquiv m ⁻¹' (Emᶜ ×ˢ Emᶜ)
      have hQ11_m : MeasurableSet Q11 := (dyadicSplitEquiv m).measurable (hEm_meas.prod hEm_meas)
      have hQ10_m : MeasurableSet Q10 :=
        (dyadicSplitEquiv m).measurable (hEm_meas.prod hEm_meas.compl)
      have hQ01_m : MeasurableSet Q01 :=
        (dyadicSplitEquiv m).measurable (hEm_meas.compl.prod hEm_meas)
      have hQ00_m : MeasurableSet Q00 :=
        (dyadicSplitEquiv m).measurable (hEm_meas.compl.prod hEm_meas.compl)
      have hQ11_map : (μm1.restrict Q11).map (dyadicSplitEquiv m) =
          (μm.restrict Em).prod (μm.restrict Em) := by
        rw [hpull Q11 hQ11_m (Em ×ˢ Em) rfl, Measure.prod_restrict]
      have hQ10_map : (μm1.restrict Q10).map (dyadicSplitEquiv m) =
          (μm.restrict Em).prod (μm.restrict Emᶜ) := by
        rw [hpull Q10 hQ10_m (Em ×ˢ Emᶜ) rfl, Measure.prod_restrict]
      have hQ01_map : (μm1.restrict Q01).map (dyadicSplitEquiv m) =
          (μm.restrict Emᶜ).prod (μm.restrict Em) := by
        rw [hpull Q01 hQ01_m (Emᶜ ×ˢ Em) rfl, Measure.prod_restrict]
      have hQ00_map : (μm1.restrict Q00).map (dyadicSplitEquiv m) =
          (μm.restrict Emᶜ).prod (μm.restrict Emᶜ) := by
        rw [hpull Q00 hQ00_m (Emᶜ ×ˢ Emᶜ) rfl, Measure.prod_restrict]
      have hsum_push (Q : Set (Fin (2 ^ (m + 1)) → ℝ × Bool))
          (ρ : Measure ((Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool)))
          (hQ : (μm1.restrict Q).map (dyadicSplitEquiv m) = ρ) :
          ρ.map (fun p ↦ sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2) =
            (μm1.restrict Q).map (sumFst (2 ^ (m + 1))) := by
        have hadd_p : Measurable
            (fun p : (Fin (2 ^ m) → ℝ × Bool) × (Fin (2 ^ m) → ℝ × Bool) ↦
              sumFst (2 ^ m) p.1 + sumFst (2 ^ m) p.2) :=
          ((measurable_sumFst (2 ^ m)).comp measurable_fst).add
            ((measurable_sumFst (2 ^ m)).comp measurable_snd)
        rw [← hQ, Measure.map_map hadd_p (dyadicSplitEquiv m).measurable]
        congr 1; ext z; exact (sumFst_succ m z).symm
      have hbind_Q11 : ((μm1.restrict Q11).bind fun z ↦
          (stage2BridgeKernel M (m + 1) z).map fun b ↦ (sumFst (2 ^ (m + 1)) z, b)) =
          ((μm1.restrict Q11).map (sumFst (2 ^ (m + 1)))).prod (gaussBridge (2 ^ (m + 1))) := by
        let κ11 : ℝ × ℝ → Measure ℝ := fun q ↦
          Measure.dirac (stage2CondGaussian M (2 ^ m) (q.1 + q.2) (q.1 - q.2))
        have hκ11_m : Measurable κ11 :=
          Measure.measurable_dirac.comp ((measurable_stage2CondGaussian M (2 ^ m)).comp
            ((measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)))
        rw [hstep_pull Q11 hQ11_m _ hQ11_map κ11 hκ11_m (fun z hz ↦ by
            have hcond : (∃ i : Fin (2 ^ m), (dyadicLeft m z i).2 = true) ∧
                (∃ i : Fin (2 ^ m), (dyadicRight m z i).2 = true) :=
              ⟨mem_gaussianComponentEvent_iff.mp hz.1, mem_gaussianComponentEvent_iff.mp hz.2⟩
            dsimp only [stage2DiffLaw, κ11]
            split_ifs
            rfl),
          bind_dyadic_step M ihE ihE κ11 hκ11_m (bind_cond_gauss_eq M m),
          hsum_push Q11 _ hQ11_map]
      have hbind_const (Q : Set (Fin (2 ^ (m + 1)) → ℝ × Bool)) (hQ_m : MeasurableSet Q)
          (μL μR : Measure (Fin (2 ^ m) → ℝ × Bool))
          [IsFiniteMeasure μL] [IsFiniteMeasure μR]
          (hQ_map : (μm1.restrict Q).map (dyadicSplitEquiv m) = μL.prod μR)
          (hL : (μL.bind fun z ↦
              (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
            (μL.map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m)))
          (hR : (μR.bind fun z ↦
              (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
            (μR.map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m)))
          (hnot : ∀ z ∈ Q, ¬ (dyadicLeft m z ∈ Em ∧ dyadicRight m z ∈ Em)) :
          ((μm1.restrict Q).bind fun z ↦
              (stage2BridgeKernel M (m + 1) z).map fun b ↦ (sumFst (2 ^ (m + 1)) z, b)) =
            ((μm1.restrict Q).map (sumFst (2 ^ (m + 1)))).prod (gaussBridge (2 ^ (m + 1))) := by
        let κc : ℝ × ℝ → Measure ℝ := fun _ ↦
          gaussianReal 0 (2 * ((2 ^ m : ℕ) : ℝ≥0))
        rw [hstep_pull Q hQ_m _ hQ_map κc measurable_const (fun z hz ↦ by
            have hcond : ¬ ((∃ i : Fin (2 ^ m), (dyadicLeft m z i).2 = true) ∧
                (∃ i : Fin (2 ^ m), (dyadicRight m z i).2 = true)) := fun h ↦
              hnot z hz ⟨mem_gaussianComponentEvent_iff.mpr h.1,
                mem_gaussianComponentEvent_iff.mpr h.2⟩
            simp only [stage2DiffLaw, κc, hcond, ite_false]),
          bind_dyadic_step M hL hR κc measurable_const
            (bind_const_gauss_eq (2 * ((2 ^ m : ℕ) : ℝ≥0))),
          hsum_push Q _ hQ_map]
      have hbind_Q10 := hbind_const Q10 hQ10_m _ _ hQ10_map ihE ihEc (fun z hz h ↦ hz.2 h.2)
      have hbind_Q01 := hbind_const Q01 hQ01_m _ _ hQ01_map ihEc ihE (fun z hz h ↦ hz.1 h.1)
      have hbind_Q00 := hbind_const Q00 hQ00_m _ _ hQ00_map ihEc ihEc (fun z hz h ↦ hz.1 h.1)
      have hEc_eq : Em1ᶜ = Q00 := by
        ext z; simp only [Em1, Q00, mem_compl_iff, mem_stage2Event_succ_iff, mem_preimage,
          mem_prod, not_or]; rfl
      have hE_eq : Em1 = (Q11 ∪ Q10) ∪ Q01 := by
        ext z
        simp only [Em1, Q11, Q10, Q01, mem_stage2Event_succ_iff, mem_union, mem_preimage,
          mem_prod, mem_compl_iff]
        change (dyadicLeft m z ∈ Em ∨ dyadicRight m z ∈ Em) ↔ _
        tauto
      have hd1 : Disjoint Q11 Q10 :=
        Set.disjoint_left.mpr fun z h1 h2 ↦ h2.2 h1.2
      have hd2 : Disjoint (Q11 ∪ Q10) Q01 :=
        Set.disjoint_left.mpr fun z h1 h2 ↦ by rcases h1 with h1 | h1 <;> exact h2.1 h1.1
      have hm_kern : Measurable (fun z : Fin (2 ^ (m + 1)) → ℝ × Bool ↦
          (stage2BridgeKernel M (m + 1) z).map fun b ↦ (sumFst (2 ^ (m + 1)) z, b)) := by
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        have heq : (fun z : Fin (2 ^ (m + 1)) → ℝ × Bool ↦
            ((stage2BridgeKernel M (m + 1) z).map
              fun b ↦ (sumFst (2 ^ (m + 1)) z, b)) A) =
            fun z ↦ ∫⁻ b, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sumFst (2 ^ (m + 1)) z, b)
              ∂(stage2BridgeKernel M (m + 1) z) := by
          ext z
          have hmz : Measurable (fun b : Fin (2 ^ (m + 1)) → ℝ ↦
              (sumFst (2 ^ (m + 1)) z, b)) := measurable_const.prodMk measurable_id
          rw [Measure.map_apply hmz hA, ← setLIntegral_one, ← lintegral_indicator (hmz hA)]
          refine lintegral_congr fun b ↦ rfl
        rw [heq]
        exact measurable_lintegral_measure_kernel (measurable_stage2BridgeKernel M (m + 1))
          ((measurable_const.indicator hA).comp
            (((measurable_sumFst (2 ^ (m + 1))).comp measurable_fst).prodMk measurable_snd))
      constructor
      · rw [hE_eq, Measure.restrict_union hd2 hQ01_m, Measure.restrict_union hd1 hQ10_m,
          bind_add_left _ _ hm_kern, bind_add_left _ _ hm_kern,
          hbind_Q11, hbind_Q10, hbind_Q01,
          Measure.map_add _ _ (measurable_sumFst (2 ^ (m + 1))),
          Measure.map_add _ _ (measurable_sumFst (2 ^ (m + 1))),
          Measure.add_prod, Measure.add_prod]
      · rw [hEc_eq]; exact hbind_Q00

lemma map_sumFst_pi_νPair {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ M.νPair).map (sumFst n) = kmtSumLaw M.ν' n := by
  have hfst : (Measure.pi fun _ : Fin n ↦ M.νPair).map
      (fun z : Fin n → ℝ × Bool ↦ fun i ↦ (z i).1) =
      Measure.pi fun _ : Fin n ↦ M.ν' := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin n ↦ M.νPair)
      (f := fun _ : Fin n ↦ Prod.fst) (fun _ ↦ measurable_fst.aemeasurable)
    simp only [M.νPair_map_fst] at h1
    exact h1
  have hmsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmfst : Measurable (fun z : Fin n → ℝ × Bool ↦ fun i ↦ (z i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  rw [kmtSumLaw_def, ← hfst, Measure.map_map hmsum hmfst]
  rfl

/-- Unconditional exact joint marginal of `(∑ i, (z i).1, stage2BridgeKernel M m z)`:
`stage2BridgeKernel M m z` has law `gaussBridge (2 ^ m)` independent of the total sum. -/
theorem stage2BridgeKernel_joint_marginal {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    ((Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair).bind fun z ↦
        (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
      (kmtSumLaw M.ν' (2 ^ m)).prod (gaussBridge (2 ^ m)) := by
  set μm := Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair
  set Em := gaussianComponentEvent (2 ^ m)
  obtain ⟨hE, hEc⟩ := stage2BridgeKernel_joint_marginal_events M m
  have hsplit : μm = μm.restrict Em + μm.restrict Emᶜ :=
    (Measure.restrict_add_restrict_compl (measurableSet_gaussianComponentEvent (2 ^ m))).symm
  have hm_kern := measurable_map_sumFst_stage2BridgeKernel M m
  conv_lhs => rw [hsplit]
  rw [bind_add_left _ _ hm_kern, hE, hEc, ← Measure.add_prod,
    ← Measure.map_add _ _ (measurable_sumFst (2 ^ m)), ← hsplit, map_sumFst_pi_νPair]

/-- Exact marginal of `stage2BridgeKernel M m` is `gaussBridge (2 ^ m)`. -/
theorem stage2BridgeKernel_marginal {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    (Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair).bind (stage2BridgeKernel M m) =
      gaussBridge (2 ^ m) := by
  have h := congrArg (fun ρ ↦ ρ.map Prod.snd) (stage2BridgeKernel_joint_marginal M m)
  have h1 : (((Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair).bind fun z ↦
      (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)).map Prod.snd) =
      (Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair).bind (stage2BridgeKernel M m) := by
    have hm_kern := measurable_map_sumFst_stage2BridgeKernel M m
    ext A hA
    rw [Measure.map_apply measurable_snd hA,
      Measure.bind_apply (measurable_snd hA) hm_kern.aemeasurable,
      Measure.bind_apply hA (measurable_stage2BridgeKernel M m).aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    have hpair : Measurable (fun b : Fin (2 ^ m) → ℝ ↦ (sumFst (2 ^ m) z, b)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hpair (measurable_snd hA)]
    rfl
  rw [h1, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- **Exact Gaussian marginal of Stage 2**: pushing `Measure.pi (fun _ : Fin (2 ^ m) ↦ M.νPair)`
through `stage2Kernel M m` yields `stdGaussPi (2 ^ m)`. -/
theorem stage2Kernel_marginal_eq_stdGaussPi {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (m : ℕ) :
    (Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair).bind (stage2Kernel M m) =
      stdGaussPi (2 ^ m) := by
  set μm := Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair
  have hn : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hadd_m : Measurable (addRootVec (2 ^ m)) :=
    (addRootVecCLM (2 ^ m)).continuous.measurable
  let rq : ℝ → ℝ → ℝ :=
    randGaussianQuantile (kmtSumLaw M.ν' (2 ^ m)) ((2 ^ m : ℕ) : ℝ≥0)
  have hrq : Measurable (fun p : ℝ × ℝ ↦ rq p.1 p.2) := measurable_randGaussianQuantile _ _
  let νU : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hνU : IsProbabilityMeasure νU := by
    constructor; simp [νU, Real.volume_Ioo]
  ext A hA
  let indA : (Fin (2 ^ m) → ℝ) → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hindA : Measurable indA := measurable_const.indicator hA
  have hind_add :
      Measurable (fun p : (Fin (2 ^ m) → ℝ) × ℝ ↦ indA (addRootVec (2 ^ m) p)) :=
    hindA.comp hadd_m
  rw [Measure.bind_apply hA (measurable_stage2Kernel M m).aemeasurable]
  have hinner (z : Fin (2 ^ m) → ℝ × Bool) :
      stage2Kernel M m z A =
        ∫⁻ b, (∫⁻ u, indA (addRootVec (2 ^ m) (b, rq (sumFst (2 ^ m) z) u)) ∂νU)
          ∂(stage2BridgeKernel M m z) := by
    rw [stage2Kernel_def, Measure.map_apply hadd_m hA,
      ← setLIntegral_one, ← lintegral_indicator (hadd_m hA)]
    have hind : (fun p : (Fin (2 ^ m) → ℝ) × ℝ ↦
        (addRootVec (2 ^ m) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) =
        fun p ↦ indA (addRootVec (2 ^ m) p) := funext fun _ ↦ rfl
    rw [hind, lintegral_prod _ hind_add.aemeasurable]
    refine lintegral_congr fun b ↦ ?_
    have hmu : Measurable (fun u : ℝ ↦ rq (sumFst (2 ^ m) z) u) :=
      hrq.comp (measurable_const.prodMk measurable_id)
    have hmb : Measurable (fun w₀ : ℝ ↦ indA (addRootVec (2 ^ m) (b, w₀))) :=
      hindA.comp (hadd_m.comp (measurable_const.prodMk measurable_id))
    rw [rootQuantileLaw_def]
    exact lintegral_map hmb hmu
  simp_rw [hinner]
  have hF : Measurable (fun q : ℝ × (Fin (2 ^ m) → ℝ) ↦
      ∫⁻ u, indA (addRootVec (2 ^ m) (q.2, rq q.1 u)) ∂νU) :=
    Measurable.lintegral_prod_right' (hindA.comp (hadd_m.comp
      ((measurable_snd.comp measurable_fst).prodMk
        (hrq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))
  have hjm : (μm.bind fun z ↦
      (stage2BridgeKernel M m z).map fun b ↦ (sumFst (2 ^ m) z, b)) =
      (μm.map (sumFst (2 ^ m))).prod (gaussBridge (2 ^ m)) := by
    rw [map_sumFst_pi_νPair]; exact stage2BridgeKernel_joint_marginal M m
  rw [bind_sum_bridge_lintegral M hjm hF, map_sumFst_pi_νPair,
    lintegral_lintegral_swap hF.aemeasurable]
  have hinner_s (b : Fin (2 ^ m) → ℝ) :
      ∫⁻ s, (∫⁻ u, indA (addRootVec (2 ^ m) (b, rq s u)) ∂νU)
          ∂(kmtSumLaw M.ν' (2 ^ m)) =
        ∫⁻ w₀, indA (addRootVec (2 ^ m) (b, w₀))
          ∂(gaussianReal 0 ((2 ^ m : ℕ) : ℝ≥0)) := by
    have hm_su : Measurable (fun p : ℝ × ℝ ↦ indA (addRootVec (2 ^ m) (b, rq p.1 p.2))) :=
      hindA.comp (hadd_m.comp (measurable_const.prodMk hrq))
    have hmb : Measurable (fun w₀ : ℝ ↦ indA (addRootVec (2 ^ m) (b, w₀))) :=
      hindA.comp (hadd_m.comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_prod _ hm_su.aemeasurable,
      ← map_randGaussianQuantile (kmtSumLaw M.ν' (2 ^ m)) ((2 ^ m : ℕ) : ℝ≥0)]
    exact (lintegral_map hmb hrq).symm
  simp_rw [hinner_s]
  rw [← lintegral_prod _ hind_add.aemeasurable,
    ← map_addRootVec_gaussBridge hn,
    Measure.map_apply hadd_m hA,
    ← setLIntegral_one, ← lintegral_indicator (hadd_m hA)]
  refine lintegral_congr fun p ↦ rfl

/-- Uniform endpoint exponential-moment bound for `stage2Kernel M m` across all `m : ℕ`. -/
theorem stage2Kernel_end_exp_moment {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (ht₀ : 0 < t₀)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (lam₀ C₁ : ℝ), 0 < lam₀ ∧ 1 ≤ C₁ ∧
      ∀ m : ℕ,
        ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
          (∫⁻ w : Fin (2 ^ m) → ℝ,
            ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))
            ∂(stage2Kernel M m z))
          ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤ ENNReal.ofReal C₁ := by
  obtain ⟨lam₀, C₁, hlam₀, hC₁, hquant⟩ :=
    kmt_quantile_exp_moment_uniform (M.ν'_mean hmean) (M.ν'_var hvar) ht₀ M.ν'_exp
  refine ⟨lam₀, C₁, hlam₀, hC₁, fun m ↦ ?_⟩
  have hn : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hn_ne : ((2 ^ m : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast (show 2 ^ m ≠ 0 by omega)
  have hn_real : ((2 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd_m : Measurable (addRootVec (2 ^ m)) :=
    (addRootVecCLM (2 ^ m)).continuous.measurable
  have hinner (z : Fin (2 ^ m) → ℝ × Bool) :
      ∫⁻ w : Fin (2 ^ m) → ℝ,
          ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))
          ∂(stage2Kernel M m z) =
        ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z -
            randGaussianQuantile (kmtSumLaw M.ν' (2 ^ m)) ((2 ^ m : ℕ) : ℝ≥0)
              (sumFst (2 ^ m) z) u|)) ∂volume := by
    have hf_w : Measurable (fun w : Fin (2 ^ m) → ℝ ↦
        ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - ∑ i : Fin (2 ^ m), w i|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp
          (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))))
    rw [stage2Kernel_def, lintegral_map hf_w hadd_m]
    have hae : ∀ᵐ p : (Fin (2 ^ m) → ℝ) × ℝ
        ∂((stage2BridgeKernel M m z).prod (rootQuantileLaw M.ν' (2 ^ m) (fun i ↦ (z i).1))),
        ∑ i : Fin (2 ^ m), p.1 i = 0 := by
      have hm : MeasurableSet {p : (Fin (2 ^ m) → ℝ) × ℝ | ∑ i, p.1 i = 0} :=
        measurableSet_eq_fun
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
          measurable_const
      exact (Measure.ae_prod_iff_ae_ae hm).mpr
        (by filter_upwards [stage2BridgeKernel_sum_zero_ae M m z] with b hb
            exact ae_of_all _ fun _ ↦ hb)
    have hcongr : ∀ᵐ p : (Fin (2 ^ m) → ℝ) × ℝ
        ∂((stage2BridgeKernel M m z).prod (rootQuantileLaw M.ν' (2 ^ m) (fun i ↦ (z i).1))),
        ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - ∑ i, addRootVec (2 ^ m) p i|)) =
          ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - p.2|)) := by
      filter_upwards [hae] with p hp
      have hsum_add : ∑ i : Fin (2 ^ m), addRootVec (2 ^ m) p i = p.2 := by
        simp only [addRootVec_apply, Finset.sum_add_distrib, hp, zero_add, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hn_real, one_mul]
      rw [hsum_add]
    rw [lintegral_congr_ae hcongr, lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    have hmu : Measurable (fun u : ℝ ↦
        randGaussianQuantile (kmtSumLaw M.ν' (2 ^ m)) ((2 ^ m : ℕ) : ℝ≥0)
          (∑ i : Fin (2 ^ m), (z i).1) u) :=
      (measurable_randGaussianQuantile _ _).comp (measurable_const.prodMk measurable_id)
    have hf_y : Measurable (fun y : ℝ ↦
        ENNReal.ofReal (Real.exp (lam₀ * |sumFst (2 ^ m) z - y|))) := by fun_prop
    rw [rootQuantileLaw_def]
    exact lintegral_map hf_y hmu
  simp_rw [hinner]
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (lam₀ * |p.1 -
        randGaussianQuantile (kmtSumLaw M.ν' (2 ^ m)) ((2 ^ m : ℕ) : ℝ≥0) p.1 p.2|))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp
        (measurable_fst.sub (measurable_randGaussianQuantile _ _)))))
  let G : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (lam₀ * |s -
        randGaussianQuantile (kmtSumLaw M.ν' (2 ^ m)) ((2 ^ m : ℕ) : ℝ≥0) s u|)) ∂volume
  have hG_meas : Measurable G := Measurable.lintegral_prod_right' hF_meas
  change ∫⁻ z : Fin (2 ^ m) → ℝ × Bool, G (sumFst (2 ^ m) z)
    ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤ _
  rw [← lintegral_map hG_meas (measurable_sumFst (2 ^ m)), map_sumFst_pi_νPair,
    ← lintegral_prod _ hF_meas.aemeasurable,
    lintegral_sub_randGaussianQuantile (kmtSumLaw M.ν' (2 ^ m)) hn_ne
      (f := fun t ↦ ENNReal.ofReal (Real.exp (lam₀ * |t|))) (by fun_prop)]
  exact (hquant (2 ^ m) hn).1

end Stage2Marginal

end ProbabilityTheory
