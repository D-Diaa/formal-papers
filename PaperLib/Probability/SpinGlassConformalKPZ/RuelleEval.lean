module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinMatrix
public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraStep
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiContinuity
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCascade

import PaperLib.Probability.SpinGlassConformalKPZ.RuellePolyEval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Ruelle Cascade Evaluation and Discrete Parisi Approximation for Mixed $p$-Spin Models

Defines `pspinInc`, `pspinRadInc`, and `pspinDiscreteFunctional`, proves the `IteratedLim`
convergence to `pspinDiscreteFunctional` (`ruelle_pspin_parisi_iteratedLim`),
finite-`B` approximation with CRP weights (`exists_posBranching_ruelle_pspin_and_crp_approx_upto`),
polynomial evaluation error bound (`ruelle_tree_pspin_cavity_poly_bound`), and embedding of dyadic
Ruelle weights into `ParisiMeasure` (`parisiVariationalInf_le_pspinDiscreteFunctional_add`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped Topology ENNReal Matrix Polynomial NNReal

namespace ProbabilityTheory

/-! ### Exact evaluation of `cascadeExp` at mixed $p$-spin Parisi increments -/

section CascadePSpin

/-- Monotonicity of `pSpinCovDeriv (βTrunc K β)` on `[0, ∞)`. -/
lemma pSpinCovDeriv_βTrunc_mono (β : ℕ → ℝ) (K : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    pSpinCovDeriv (βTrunc K β) x ≤ pSpinCovDeriv (βTrunc K β) y := by
  have hmat := @pspinCovMatZ_eq_pSpinCovDeriv K 1 β
  have hx' := hmat (Matrix.of fun _ _ : Fin 1 ↦ x) 0 0
  have hy' := hmat (Matrix.of fun _ _ : Fin 1 ↦ y) 0 0
  simp only [Matrix.of_apply, pspinCovMatZ_apply] at hx' hy'
  rw [← hx', ← hy']
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (k.1 + 1)) (pspinCoeffZ_nonneg β K k)

/-- Monotonicity of `pSpinCovTheta (βTrunc K β)` on `[0, ∞)`. -/
lemma pSpinCovTheta_βTrunc_mono (β : ℕ → ℝ) (K : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    pSpinCovTheta (βTrunc K β) x ≤ pSpinCovTheta (βTrunc K β) y := by
  have hmat := @pspinCovMatY_eq_pSpinCovTheta K 1 β
  have hx' := hmat (Matrix.of fun _ _ : Fin 1 ↦ x) 0 0
  have hy' := hmat (Matrix.of fun _ _ : Fin 1 ↦ y) 0 0
  simp only [Matrix.of_apply, pspinCovMatY_apply] at hx' hy'
  rw [← hx', ← hy']
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (k.1 + 2)) (pspinCoeffY_nonneg β K k)

/-- Truncated mixed $p$-spin Parisi Gaussian increment `√(ξ'_K(q_{r+1}) - ξ'_K(q_r))`. -/
noncomputable def pspinInc (β : ℕ → ℝ) (K : ℕ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) : ℝ :=
  Real.sqrt (pSpinCovDeriv (βTrunc K β) (q r.succ) - pSpinCovDeriv (βTrunc K β) (q r.castSucc))

/-- Truncated mixed $p$-spin radial Parisi Gaussian increment `√(θ_K(q_{r+1}) - θ_K(q_r))`. -/
noncomputable def pspinRadInc (β : ℕ → ℝ) (K : ℕ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) : ℝ :=
  Real.sqrt (pSpinCovTheta (βTrunc K β) (q r.succ) - pSpinCovTheta (βTrunc K β) (q r.castSucc))

/-- Discrete mixed $p$-spin Parisi functional associated to weights `m` and grid `q`. -/
noncomputable def pspinDiscreteFunctional (β : ℕ → ℝ) (K : ℕ) (h : ℝ) (k : ℕ)
    (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ) : ℝ :=
  stepOpCascade k m
    (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) - pSpinCovDeriv (βTrunc K β) (q p.castSucc))
    h -
    (1 / 2 : ℝ) * ∑ i : Fin k, m i *
      (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc))

lemma pspinInc_def (β : ℕ → ℝ) (K : ℕ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) :
    pspinInc β K q r = Real.sqrt (pSpinCovDeriv (βTrunc K β) (q r.succ) -
      pSpinCovDeriv (βTrunc K β) (q r.castSucc)) := rfl
lemma pspinRadInc_def (β : ℕ → ℝ) (K : ℕ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) :
    pspinRadInc β K q r = Real.sqrt (pSpinCovTheta (βTrunc K β) (q r.succ) -
      pSpinCovTheta (βTrunc K β) (q r.castSucc)) := rfl
lemma pspinDiscreteFunctional_def (β : ℕ → ℝ) (K : ℕ) (h : ℝ) (k : ℕ)
    (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ) :
    pspinDiscreteFunctional β K h k m q = stepOpCascade k m (fun p ↦
        pSpinCovDeriv (βTrunc K β) (q p.succ) - pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h -
      (1 / 2 : ℝ) * ∑ i : Fin k, m i * (pSpinCovTheta (βTrunc K β) (q i.succ) -
        pSpinCovTheta (βTrunc K β) (q i.castSucc)) := rfl
@[simp] lemma pspinDiscreteFunctional_zero (β : ℕ → ℝ) (K : ℕ) (h : ℝ)
    (m : Fin 0 → ℝ) (q : Fin 1 → ℝ) :
    pspinDiscreteFunctional β K h 0 m q = Real.log (2 * Real.cosh h) := by
  simp [pspinDiscreteFunctional_def, stepOpCascade_zero, parisiTerminal_def]

lemma log_cascadeExp_two_cosh :
    ∀ {k : ℕ} (m a : Fin k → ℝ),
      (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → (∀ r : Fin k, 0 ≤ a r) →
      ∀ x : ℝ,
        Real.log (cascadeExp m a (fun y ↦ 2 * Real.cosh y) x) =
          stepOpCascade k m (fun r ↦ a r ^ 2) x
  | 0, _, _, _, _, x => by
    rw [cascadeExp_zero, stepOpCascade_zero, parisiTerminal_def]
  | k + 1, m, a, hm, ha, x => by
    have hm0 : 0 < m 0 := (hm 0).1
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let a' : Fin k → ℝ := fun r ↦ a r.succ
    let ϕ : ℝ → ℝ := stepOpCascade k m' (fun r ↦ a' r ^ 2)
    have hsub (y : ℝ) :
        cascadeExp m' a' (fun u ↦ 2 * Real.cosh u) y = Real.exp (ϕ y) := by
      have hpos := cascadeExp_pos m' a' (fun r ↦ hm r.succ) admissibleLeaf_two_cosh y
      rw [← Real.exp_log hpos, log_cascadeExp_two_cosh m' a' (fun r ↦ hm r.succ)
        (fun r ↦ ha r.succ) y]
    have hfn :
        (fun z : ℝ ↦ (cascadeExp m' a' (fun u ↦ 2 * Real.cosh u) (x + a 0 * z)) ^ (m 0)) =
          fun z : ℝ ↦ Real.exp (m 0 * ϕ (x + z * Real.sqrt (a 0 ^ 2))) := by
      ext z
      rw [hsub, ← Real.exp_mul, Real.sqrt_sq (ha 0), mul_comm (a 0) z, mul_comm _ (m 0)]
    have hcas_pos := cascadeExp_pos m a hm admissibleLeaf_two_cosh x
    have hint_pos :
        0 < ∫ z : ℝ, Real.exp (m 0 * ϕ (x + z * Real.sqrt (a 0 ^ 2))) ∂gaussianReal 0 1 := by
      by_contra hle
      push Not at hle
      have h0 :
          ∫ z : ℝ, Real.exp (m 0 * ϕ (x + z * Real.sqrt (a 0 ^ 2))) ∂gaussianReal 0 1 = 0 :=
        le_antisymm hle (integral_nonneg fun z ↦ (Real.exp_pos _).le)
      rw [cascadeExp_succ, hfn, h0, Real.zero_rpow (div_ne_zero one_ne_zero hm0.ne')] at hcas_pos
      exact lt_irrefl 0 hcas_pos
    rw [cascadeExp_succ, hfn, Real.log_rpow hint_pos, stepOpCascade_succ]
    simp only [parisiStepOp_def, hm0, ↓reduceIte, parisiLogMoment_def, one_div]
    rfl

private lemma cascadeExp_one_eq' :
    ∀ {k : ℕ} (m a : Fin k → ℝ), (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → ∀ x : ℝ,
      cascadeExp m a (fun _ ↦ (1 : ℝ)) x = 1
  | 0, _, _, _, _ => by simp [cascadeExp_zero]
  | _ + 1, m, a, hm, x => by
    rw [cascadeExp_succ]
    have hinner (z : ℝ) :
        (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ)
          (fun _ ↦ (1 : ℝ)) (x + a 0 * z)) ^ (m 0) = 1 := by
      rw [cascadeExp_one_eq' _ _ (fun r ↦ hm r.succ) _, Real.one_rpow]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul, Real.one_rpow]

lemma cascadeExp_pspinRadInc_exp {k : ℕ} (β : ℕ → ℝ) (K : ℕ) {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hm : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1)
    (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    cascadeExp m (pspinRadInc β K q) Real.exp 0 =
      Real.exp ((1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc))) := by
  rw [cascadeExp_exp_eq m (pspinRadInc β K q) hm 0, zero_add]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : 0 ≤ q i.castSucc := hq0.trans (hq (Fin.zero_le _))
  have h2 : q i.castSucc ≤ q i.succ := hq (Fin.castSucc_le_succ i)
  have hnn : 0 ≤ pSpinCovTheta (βTrunc K β) (q i.succ) -
      pSpinCovTheta (βTrunc K β) (q i.castSucc) :=
    sub_nonneg.mpr (pSpinCovTheta_βTrunc_mono β K h1 h2)
  dsimp only [pspinRadInc]
  rw [Real.sq_sqrt hnn]

theorem ruelle_pspin_parisi_iteratedLim (β : ℕ → ℝ) (K : ℕ) (h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (pspinInc β K q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (pspinRadInc β K q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (pspinRadInc β K q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B)
      (pspinDiscreteFunctional β K h k m q) := by
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  have h1 := ruelle_log_ratio_iteratedLim m (pspinInc β K q) hm
    admissibleLeaf_two_cosh admissibleLeaf_one h
  have h2 := ruelle_log_ratio_iteratedLim m (pspinRadInc β K q) hm
    admissibleLeaf_exp admissibleLeaf_one 0
  have hL1 :
      Real.log (cascadeExp m (pspinInc β K q) (fun y ↦ 2 * Real.cosh y) h) -
          Real.log (cascadeExp m (pspinInc β K q) (fun _ ↦ 1) h) =
        stepOpCascade k m
          (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) -
            pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h := by
    rw [log_cascadeExp_two_cosh m (pspinInc β K q) hm_nn
      (fun r ↦ Real.sqrt_nonneg _) h, cascadeExp_one_eq' m _ hm_nn h, Real.log_one, sub_zero]
    congr 2
    ext r
    have hnn : 0 ≤ pSpinCovDeriv (βTrunc K β) (q r.succ) -
        pSpinCovDeriv (βTrunc K β) (q r.castSucc) :=
      sub_nonneg.mpr (pSpinCovDeriv_βTrunc_mono β K (hq0.trans (hq (Fin.zero_le _)))
        (hq (Fin.castSucc_le_succ r)))
    dsimp only [pspinInc]
    rw [Real.sq_sqrt hnn]
  have hL2 :
      Real.log (cascadeExp m (pspinRadInc β K q) Real.exp 0) -
          Real.log (cascadeExp m (pspinRadInc β K q) (fun _ ↦ 1) 0) =
        (1 / 2 : ℝ) * ∑ i : Fin k, m i *
          (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)) := by
    rw [cascadeExp_pspinRadInc_exp β K hm_nn hq hq0, cascadeExp_one_eq' m _ hm_nn 0,
      Real.log_one, sub_zero, Real.log_exp]
  have hsub := iteratedLim_sub h1 h2
  rw [hL1, hL2] at hsub
  change IteratedLim k _ (pspinDiscreteFunctional β K h k m q) at hsub
  refine iteratedLim_congr (fun B hB ↦ ?_) hsub
  have hi1 := integrable_log_ruelleTreeZ m (pspinInc β K q) B admissibleLeaf_two_cosh hB h
  have hi2 := integrable_log_ruelleTreeZ m (pspinInc β K q) B admissibleLeaf_one hB h
  have hi3 := integrable_log_ruelleTreeZ m (pspinRadInc β K q) B admissibleLeaf_exp hB 0
  have hi4 := integrable_log_ruelleTreeZ m (pspinRadInc β K q) B admissibleLeaf_one hB 0
  exact (integral_sub (hi1.sub hi2) (hi3.sub hi4)).symm

theorem exists_posBranching_ruelle_pspin_and_crp_approx_upto (β : ℕ → ℝ) (K : ℕ) (h : ℝ)
    {k : ℕ} {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) (hq : Monotone q)
    (hq0 : 0 ≤ q 0) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin k → ℕ, PosBranching B ∧
      |(∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (pspinInc β K q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (pspinRadInc β K q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (pspinRadInc β K q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B) - pspinDiscreteFunctional β K h k m q| < ε ∧
      ∀ r ∈ Finset.Ico 1 (D + 1), ∀ d : Fin r → Fin r → Fin (k + 1),
        |(∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
              ∂ruelleWeightMeasure k B) -
          crpProb k m Finset.univ d| < ε := by
  classical
  let ι := Option ((r : Finset.Ico 1 (D + 1)) × (Fin r.1 → Fin r.1 → Fin (k + 1)))
  let F : ι → (Fin k → ℕ) → ℝ := fun idx B ↦
    match idx with
    | none =>
      ∫ ω : RuelleState k B,
        ((Real.log (ruelleTreeZ m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) h ω) -
            Real.log (ruelleTreeZ m (pspinInc β K q) B (fun _ ↦ 1) h ω)) -
          (Real.log (ruelleTreeZ m (pspinRadInc β K q) B Real.exp 0 ω) -
            Real.log (ruelleTreeZ m (pspinRadInc β K q) B (fun _ ↦ 1) 0 ω)))
      ∂ruelleMeasure k B
    | some ⟨r, d⟩ =>
      ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ (r : ℕ)
          ∂ruelleWeightMeasure k B
  let L : ι → ℝ := fun idx ↦
    match idx with
    | none => pspinDiscreteFunctional β K h k m q
    | some ⟨_, d⟩ => crpProb k m Finset.univ d
  have hlim : ∀ j : ι, IteratedLim k (F j) (L j) := by
    rintro (rfl | ⟨⟨r, hr⟩, d⟩)
    · exact ruelle_pspin_parisi_iteratedLim β K h hm hq hq0
    · obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Finset.mem_Ico.mp hr).1)
      subst hn'
      have hS : (Finset.univ : Finset (Fin (n' + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      by_cases hd : IsUltrametricOn (Finset.univ : Finset (Fin (n' + 1))) d
      · simpa only [F, L, Finset.card_univ, Fintype.card_fin] using
          ruelle_schwinger_gamma_iteratedLim m hm hS hd
      · have hL0 : L (some ⟨⟨n' + 1, hr⟩, d⟩) = 0 := crpProb_of_not_ultrametric m hd
        rw [hL0]
        refine iteratedLim_congr (fun B _ ↦ ?_) (iteratedLim_const k 0)
        dsimp only [F]
        have hzero (ωW : RuelleWeightState k B) : leafBlockWeight m B ωW Finset.univ d = 0 :=
          leafBlockWeight_eq_zero_of_not_ultrametric m B ωW hd
        simp [hzero]
  obtain ⟨B, hB, herr⟩ := exists_of_iteratedLim_fin_ge (k := k) 1 le_rfl hlim hε
  exact ⟨B, hB, herr none, fun r hr d ↦ herr (some ⟨⟨r, hr⟩, d⟩)⟩

end CascadePSpin

/-! ### Finite-branching Ruelle $p$-spin cavity polynomial bound -/

section RuellePSpinPolyEval

private lemma sum_ite_sub_eq' {k : ℕ} (q : Fin (k + 1) → ℝ) (t : Fin (k + 1)) :
    (∑ s : Fin k, if (s : ℕ) < (t : ℕ) then q s.succ - q s.castSucc else 0) = q t - q 0 := by
  induction t using Fin.induction with
  | zero => simp
  | succ t' ih =>
    have hsplit (s : Fin k) :
        (if (s : ℕ) < (t'.succ : ℕ) then q s.succ - q s.castSucc else 0) =
          (if (s : ℕ) < (t'.castSucc : ℕ) then q s.succ - q s.castSucc else 0) +
            if s = t' then q s.succ - q s.castSucc else 0 := by
      by_cases hlt : (s : ℕ) < (t' : ℕ)
      · have hne : s ≠ t' := fun h ↦ by subst h; omega
        simp [Fin.val_succ, Fin.val_castSucc, hlt, hne, show (s : ℕ) < (t' : ℕ) + 1 by omega]
      · by_cases heq : s = t'
        · subst heq; simp [Fin.val_succ, Fin.val_castSucc]
        · have hnot : ¬ (s : ℕ) < (t' : ℕ) + 1 := by
            have : (s : ℕ) ≠ (t' : ℕ) := fun h ↦ heq (Fin.ext h)
            omega
          simp [Fin.val_succ, Fin.val_castSucc, hlt, heq, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih]
    ring

private lemma measurableSet_ruelleWeightGood' :
    ∀ {k : ℕ} (B : Fin k → ℕ),
      MeasurableSet {ωW : RuelleWeightState k B | RuelleWeightGood ωW}
  | 0, _ => by simp [RuelleWeightGood]
  | _ + 1, B => by
    have heq : {ωW : RuelleWeightState (_ + 1) B | RuelleWeightGood ωW} =
        ⋂ i : Fin (B 0),
          ((fun x : ℝ × RuelleWeightState _ (B ∘ Fin.succ) ↦ x.1) ∘ Function.eval i ⁻¹'
            Set.Ioo (0 : ℝ) 1) ∩
          ((fun x : ℝ × RuelleWeightState _ (B ∘ Fin.succ) ↦ x.2) ∘ Function.eval i ⁻¹'
            {ωW' | RuelleWeightGood ωW'}) := by
      ext ωW
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
        Set.mem_preimage, Function.comp_apply]
      exact Iff.rfl
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply i))
    · exact (measurableSet_ruelleWeightGood' (B ∘ Fin.succ)).preimage
        (measurable_snd.comp (measurable_pi_apply i))

private lemma polynomial_eval_eq_zero_add' {P : ℝ[X]} (x : ℝ) :
    P.eval x = P.eval 0 + ∑ r ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff r * x ^ r := by
  rw [Polynomial.eval_eq_sum_range, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ P.natDegree), pow_zero, mul_one,
    Polynomial.coeff_zero_eq_eval_zero]

private lemma ruelle_block_ae_eq {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (w : RuelleWeightState k B → RuelleLeaf k B → ℝ)
    (hw_eq : ∀ {ωW}, RuelleWeightGood ωW →
      ∀ α, w ωW α = leafWeight m B ωW α / ruelleTotalZ m B ωW)
    (r : ℕ) (d : Fin r → Fin r → Fin (k + 1)) :
    (fun ωW : RuelleWeightState k B ↦
      ∑ τ : Fin r → RuelleLeaf k B,
        if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i) else 0) =ᵐ[
      ruelleWeightMeasure k B]
      fun ωW : RuelleWeightState k B ↦
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r := by
  let S := RuelleLeaf k B
  filter_upwards [ae_ruelleWeightGood B] with ωW hg
  have hz := ruelleTotalZ_pos_of_good m B hB hg
  let eqv : (Fin r → S) ≃ (↥(Finset.univ : Finset (Fin r)) → S) :=
    ⟨fun τ u ↦ τ u.1, fun α i ↦ α ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let fτ : (Fin r → S) → ℝ := fun τ ↦
    if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
      ∏ i : Fin r, leafWeight m B ωW (τ i)
    else 0
  change (∑ τ : Fin r → S, if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
      ∏ i : Fin r, w ωW (τ i) else 0) =
    (∑ α : ↥(Finset.univ : Finset (Fin r)) → S,
      if ∀ u v : ↥(Finset.univ : Finset (Fin r)), meetDepth (α u) (α v) = d u.1 v.1 then
        ∏ u : ↥(Finset.univ : Finset (Fin r)), leafWeight m B ωW (α u) else 0) /
      (ruelleTotalZ m B ωW) ^ r
  rw [← Fintype.sum_equiv eqv fτ (fun α ↦
    if ∀ u v : ↥(Finset.univ : Finset (Fin r)), meetDepth (α u) (α v) = d u.1 v.1 then
      ∏ u : ↥(Finset.univ : Finset (Fin r)), leafWeight m B ωW (α u) else 0)
    (fun τ ↦ by
      have hcond :
          (∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j) ↔
            (∀ u v : ↥(Finset.univ : Finset (Fin r)),
              meetDepth (eqv τ u) (eqv τ v) = d u.1 v.1) :=
        ⟨fun hc u v ↦ hc u.1 v.1,
          fun hc i j ↦ hc ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩⟩
      dsimp only [fτ]
      by_cases h1 : ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j
      · have h2 := hcond.mp h1
        simp only [eq_true h1, eq_true h2, ite_true]
        let eqvFin : Fin r ≃ ↥(Finset.univ : Finset (Fin r)) :=
          ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact Fintype.prod_equiv eqvFin (fun i ↦ leafWeight m B ωW (τ i))
          (fun u ↦ leafWeight m B ωW (eqv τ u)) (fun _ ↦ rfl)
      · have h2 : ¬ ∀ u v : ↥(Finset.univ : Finset (Fin r)),
            meetDepth (eqv τ u) (eqv τ v) = d u.1 v.1 := fun h ↦ h1 (hcond.mpr h)
        simp only [eq_false h1, eq_false h2, ite_false]), Finset.sum_div]
  dsimp only [fτ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  split_ifs
  · simp_rw [hw_eq hg, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · simp

private lemma integral_gauss_pow_pspin {k : ℕ} {B : Fin k → ℕ}
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M) (hf_bdd : ∀ x, |f x| ≤ M)
    {a : Fin k → ℝ} {w : RuelleLeaf k B → ℝ} (hw_nn : ∀ α, 0 ≤ w α)
    (q : Fin (k + 1) → ℝ)
    (covGen : ∀ r, Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ)
    (hcov_psd : ∀ r (τ : Fin r → RuelleLeaf k B),
      (covGen r (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))).PosSemidef)
    (hcov_eq : ∀ α₁ α₂,
      cov[fun ωG ↦ leafField a ωG α₁, fun ωG ↦ leafField a ωG α₂; ruelleGaussMeasure k B] =
        (covGen 1 (Matrix.of fun _ _ ↦ q (meetDepth α₁ α₂))) 0 0)
    (hcovGen_entry : ∀ r (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r),
      covGen r M i j = covGen 1 (Matrix.of fun _ _ ↦ M i j) 0 0) :
    ∀ r : ℕ,
      (∫ ωG, (∑ α : RuelleLeaf k B, w α * f (leafField a ωG α)) ^ r ∂ruelleGaussMeasure k B) =
        ∑ d : Fin r → Fin r → Fin (k + 1),
          (∑ τ : Fin r → RuelleLeaf k B,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w (τ i) else 0) *
          gaussProdExpect f r (covGen r (Matrix.of fun i j ↦ q (d i j))) := fun r ↦ by
  let S := RuelleLeaf k B
  let μG := ruelleGaussMeasure k B
  let Z : RuelleGaussState k B → S → ℝ := fun ωG α ↦ leafField a ωG α
  have hZm (α : S) : Measurable (fun ωG ↦ Z ωG α) := measurable_leafField _ _ _
  have hZ_law : HasGaussianLaw (fun ωG ↦ Z ωG) μG := hasGaussianLaw_leafField _ _
  have hEZ (α : S) : ∫ ωG, Z ωG α ∂μG = 0 := integral_leafField _ _
  have hgauss (τ : Fin r → S) :
      (∫ ωG, ∏ i : Fin r, f (Z ωG (τ i)) ∂μG) =
        gaussProdExpect f r (covGen r (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) := by
    have hX_gauss : HasGaussianLaw (fun ωG i ↦ Z ωG (τ i)) μG := hasGaussianLaw_leafField a τ
    have hX_cov (i j : Fin r) :
        cov[fun ωG ↦ Z ωG (τ i), fun ωG ↦ Z ωG (τ j); μG] =
          (covGen r (Matrix.of fun a b : Fin r ↦ q (meetDepth (τ a) (τ b)))) i j := by
      rw [hcov_eq (τ i) (τ j), hcovGen_entry r _ i j]
      simp
    exact integral_prod_eq_gaussProdExpect hX_gauss (fun i ↦ hEZ (τ i)) (hcov_psd r τ)
      hX_cov hf hM0 hf_bdd
  have hhint (τ : Fin r → S) :
      Integrable (fun ωG ↦ (∏ i : Fin r, w (τ i)) * ∏ i : Fin r, f (Z ωG (τ i))) μG := by
    have hm' :
        Measurable (fun ωG ↦ (∏ i : Fin r, w (τ i)) * ∏ i : Fin r, f (Z ωG (τ i))) :=
      measurable_const.mul
        (Finset.measurable_prod Finset.univ fun i _ ↦ hf.measurable.comp (hZm (τ i)))
    refine Integrable.of_bound hm'.aestronglyMeasurable
      ((∏ i : Fin r, w (τ i)) * M ^ r) (.of_forall fun ωG ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn (τ i))]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nn (τ i))
    rw [Finset.abs_prod]
    calc ∏ i : Fin r, |f (Z ωG (τ i))| ≤ ∏ _i : Fin r, M :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hf_bdd _
      _ = M ^ r := by simp
  have hsplit_pow :
      (fun ωG ↦ (∑ α : S, w α * f (Z ωG α)) ^ r) =
        fun ωG ↦ ∑ τ : Fin r → S, (∏ i : Fin r, w (τ i)) * ∏ i : Fin r, f (Z ωG (τ i)) := by
    ext ωG
    have hpow : (∑ α : S, w α * f (Z ωG α)) ^ r = ∏ _i : Fin r, ∑ α : S, w α * f (Z ωG α) := by
      simp
    rw [hpow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  rw [hsplit_pow, integral_finsetSum Finset.univ fun τ _ ↦ hhint τ]
  simp_rw [integral_const_mul, hgauss]
  let g : (Fin r → S) → Fin r → Fin r → Fin (k + 1) := fun τ i j ↦ meetDepth (τ i) (τ j)
  have hgrp :
      (∑ τ : Fin r → S, (∏ i : Fin r, w (τ i)) *
          gaussProdExpect f r (covGen r (Matrix.of fun i j ↦ q (g τ i j)))) =
        ∑ d : Fin r → Fin r → Fin (k + 1),
          ∑ τ ∈ Finset.univ.filter (fun τ ↦ g τ = d),
            (∏ i : Fin r, w (τ i)) *
              gaussProdExpect f r (covGen r (Matrix.of fun i j ↦ q (d i j))) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin r → S)) g]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hgd : g τ = d := (Finset.mem_filter.mp hτ).2
    simp only [hgd]
  rw [hgrp]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp [g, funext_iff]

/-- Finite-branching Ruelle $p$-spin cavity polynomial error bound. -/
theorem ruelle_tree_pspin_cavity_poly_bound {k : ℕ} (hk : 1 ≤ k) (β : ℕ → ℝ) (K : ℕ) (h : ℝ)
    {m : Fin k → ℝ} (_hm : StrictRuelleWeights m) {B : Fin k → ℕ} (hB : PosBranching B)
    {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy) :
    let q := unifGrid k
    let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
    let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
    let cZ := pspinCoeffZ β K
    let cY := pspinCoeffY β K
    let ruelleVal : ℝ := ∫ ω : RuelleState k B,
      ((Real.log (ruelleTreeZ m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) h ω) -
          Real.log (ruelleTreeZ m (pspinInc β K q) B (fun _ ↦ 1) h ω)) -
        (Real.log (ruelleTreeZ m (pspinRadInc β K q) B Real.exp 0 ω) -
          Real.log (ruelleTreeZ m (pspinRadInc β K q) B (fun _ ↦ 1) 0 ω)))
      ∂ruelleMeasure k B
    let ruellePoly : ℝ :=
      (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
        ∑ d : Fin r → Fin r → Fin (k + 1),
          (∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
            ∂ruelleWeightMeasure k B) *
          gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
      (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
        ∑ d : Fin r → Fin r → Fin (k + 1),
          (∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
            ∂ruelleWeightMeasure k B) *
          gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))))
    |ruellePoly - ruelleVal| ≤
      εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
        8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1) := by
  classical
  dsimp only
  let q := unifGrid k
  have hq : Monotone q := monotone_unifGrid k
  have hq0 : q 0 = 0 := unifGrid_zero k
  have hq1 : q (Fin.last k) = 1 := unifGrid_last hk
  let cZ := pspinCoeffZ β K
  let cY := pspinCoeffY β K
  let VZ : ℝ := pSpinCovDeriv (βTrunc K β) 1
  let VY : ℝ := pSpinCovTheta (βTrunc K β) 1
  have hVZ_nn : 0 ≤ VZ := by
    have h0 : pSpinCovDeriv (βTrunc K β) 0 = 0 := pSpinCovDeriv_zero_right _
    simpa [VZ, h0] using pSpinCovDeriv_βTrunc_mono β K le_rfl zero_le_one
  have hVY_nn : 0 ≤ VY := by
    have h0 : pSpinCovTheta (βTrunc K β) 0 = 0 := by
      simp [pSpinCovTheta_def, pSpinCovSeries_def]
    simpa [VY, h0] using pSpinCovTheta_βTrunc_mono β K le_rfl zero_le_one
  let S := RuelleLeaf k B
  obtain ⟨α₀⟩ := nonempty_ruelleLeaf hB
  let μW := ruelleWeightMeasure k B
  let μG := ruelleGaussMeasure k B
  let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
  let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
  have hfz : Continuous fz := by fun_prop
  have hfy : Continuous fy := by fun_prop
  have hfz_bdd : ∀ z, |fz z| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm' := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm'.1])]
    exact hm'.2
  have hfy_bdd : ∀ y, |fy y| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  let w : RuelleWeightState k B → S → ℝ := fun ωW α ↦
    if RuelleWeightGood ωW then leafWeight m B ωW α / ruelleTotalZ m B ωW
    else (Fintype.card S : ℝ)⁻¹
  have hw_nn (ωW : RuelleWeightState k B) (α : S) : 0 ≤ w ωW α := by
    dsimp only [w]
    split_ifs with hg
    · exact div_nonneg (leafWeight_pos_of_good m B hB hg α).le
        (ruelleTotalZ_pos_of_good m B hB hg).le
    · positivity
  have hw_sum (ωW : RuelleWeightState k B) : ∑ α : S, w ωW α = 1 := by
    dsimp only [w]
    split_ifs with hg
    · rw [← Finset.sum_div,
        show ∑ α : S, leafWeight m B ωW α = ruelleTotalZ m B ωW from rfl,
        div_self (ruelleTotalZ_pos_of_good m B hB hg).ne']
    · have hcard : (Fintype.card S : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨α₀⟩)
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have hw_meas (α : S) : Measurable (fun ωW : RuelleWeightState k B ↦ w ωW α) :=
    Measurable.ite (measurableSet_ruelleWeightGood' B)
      ((measurable_leafWeight m B α).div (measurable_ruelleTotalZ m B)) measurable_const
  let Z : RuelleGaussState k B → S → ℝ := fun ωG α ↦ leafField (pspinInc β K q) ωG α
  let Y : RuelleGaussState k B → S → ℝ := fun ωG α ↦ leafField (pspinRadInc β K q) ωG α
  have hZm (α : S) : Measurable (fun ωG ↦ Z ωG α) := measurable_leafField _ _ _
  have hYm (α : S) : Measurable (fun ωG ↦ Y ωG α) := measurable_leafField _ _ _
  have hZ_law : HasGaussianLaw (fun ωG ↦ Z ωG) μG := hasGaussianLaw_leafField _ _
  have hY_law : HasGaussianLaw (fun ωG ↦ Y ωG) μG := hasGaussianLaw_leafField _ _
  have hEZ (α : S) : ∫ ωG, Z ωG α ∂μG = 0 := integral_leafField _ _
  have hEY (α : S) : ∫ ωG, Y ωG α ∂μG = 0 := integral_leafField _ _
  have hcovZ (α₁ α₂ : S) :
      cov[fun ωG ↦ Z ωG α₁, fun ωG ↦ Z ωG α₂; μG] =
        pSpinCovDeriv (βTrunc K β) (q (meetDepth α₁ α₂)) := by
    rw [covariance_leafField]
    have hterm (s : Fin k) :
        (if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            pspinInc β K q s * pspinInc β K q s else 0) =
          if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            pSpinCovDeriv (βTrunc K β) (q s.succ) - pSpinCovDeriv (βTrunc K β) (q s.castSucc)
          else 0 := by
      split_ifs
      · dsimp only [pspinInc]
        have hnn : 0 ≤ pSpinCovDeriv (βTrunc K β) (q s.succ) -
            pSpinCovDeriv (βTrunc K β) (q s.castSucc) :=
          sub_nonneg.mpr (pSpinCovDeriv_βTrunc_mono β K (hq0 ▸ hq (Fin.zero_le _))
            (hq (Fin.castSucc_le_succ s)))
        exact Real.mul_self_sqrt hnn
      · rfl
    simp_rw [hterm, sum_ite_sub_eq' (fun t ↦ pSpinCovDeriv (βTrunc K β) (q t)), hq0,
      pSpinCovDeriv_zero_right, sub_zero]
  have hcovY (α₁ α₂ : S) :
      cov[fun ωG ↦ Y ωG α₁, fun ωG ↦ Y ωG α₂; μG] =
        pSpinCovTheta (βTrunc K β) (q (meetDepth α₁ α₂)) := by
    rw [covariance_leafField]
    have hterm (s : Fin k) :
        (if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            pspinRadInc β K q s * pspinRadInc β K q s else 0) =
          if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            pSpinCovTheta (βTrunc K β) (q s.succ) - pSpinCovTheta (βTrunc K β) (q s.castSucc)
          else 0 := by
      split_ifs
      · dsimp only [pspinRadInc]
        have hnn : 0 ≤ pSpinCovTheta (βTrunc K β) (q s.succ) -
            pSpinCovTheta (βTrunc K β) (q s.castSucc) :=
          sub_nonneg.mpr (pSpinCovTheta_βTrunc_mono β K (hq0 ▸ hq (Fin.zero_le _))
            (hq (Fin.castSucc_le_succ s)))
        exact Real.mul_self_sqrt hnn
      · rfl
    simp_rw [hterm, sum_ite_sub_eq' (fun t ↦ pSpinCovTheta (βTrunc K β) (q t)), hq0]
    have hθ0 : pSpinCovTheta (βTrunc K β) 0 = 0 := by
      simp [pSpinCovTheta_def, pSpinCovSeries_def]
    rw [hθ0, sub_zero]
  have hvZ_law (α : S) : μG.map (fun ωG ↦ Z ωG α) = gaussianReal 0 VZ.toNNReal := by
    have hlaw := (hZ_law.eval α).map_eq_gaussianReal
    have hvar : Var[fun ωG ↦ Z ωG α; μG] = VZ := by
      rw [← covariance_self (hZ_law.eval α).aemeasurable, hcovZ α α, meetDepth_self, hq1]
    simpa [Z, hEZ α, hvar] using hlaw
  have hvY_law (α : S) : μG.map (fun ωG ↦ Y ωG α) = gaussianReal 0 VY.toNNReal := by
    have hlaw := (hY_law.eval α).map_eq_gaussianReal
    have hvar : Var[fun ωG ↦ Y ωG α; μG] = VY := by
      rw [← covariance_self (hY_law.eval α).aemeasurable, hcovY α α, meetDepth_self, hq1]
    simpa [Y, hEY α, hvar] using hlaw
  let cavFn : RuelleWeightState k B → ℝ := fun ωW ↦
    (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) -
    (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)
  let polyFn : RuelleWeightState k B → ℝ := fun ωW ↦
    (∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
    (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
  have hrhs_eq :
      (∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (pspinInc β K q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (pspinRadInc β K q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (pspinRadInc β K q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B) = ∫ ωW, cavFn ωW ∂μW := by
    let F_split : RuelleWeightState k B × RuelleGaussState k B → ℝ := fun p ↦
      (Real.log (∑ α : S, leafWeight m B p.1 α * (2 * Real.cosh (h + Z p.2 α))) -
          Real.log (ruelleTotalZ m B p.1)) -
        (Real.log (∑ α : S, leafWeight m B p.1 α * Real.exp (Y p.2 α)) -
          Real.log (ruelleTotalZ m B p.1))
    have hsplit_eq :
        (fun ω : RuelleState k B ↦
          ((Real.log (ruelleTreeZ m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (pspinInc β K q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (pspinRadInc β K q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (pspinRadInc β K q) B (fun _ ↦ 1) 0 ω)))) =
          F_split ∘ ruelleStateSplit k B := by
      ext ω
      simp only [Function.comp_apply, F_split, ruelleTreeZ_eq_sum_leafWeight, Z, Y,
        add_comm h, zero_add, mul_one]
      rfl
    have hint_orig : Integrable (F_split ∘ ruelleStateSplit k B) (ruelleMeasure k B) := by
      rw [← hsplit_eq]
      exact ((integrable_log_ruelleTreeZ m (pspinInc β K q) B admissibleLeaf_two_cosh hB h).sub
          (integrable_log_ruelleTreeZ m (pspinInc β K q) B admissibleLeaf_one hB h)).sub
        ((integrable_log_ruelleTreeZ m (pspinRadInc β K q) B admissibleLeaf_exp hB 0).sub
          (integrable_log_ruelleTreeZ m (pspinRadInc β K q) B admissibleLeaf_one hB 0))
    have hint_prod : Integrable F_split (μW.prod μG) :=
      ((measurePreserving_ruelleStateSplit k B).integrable_comp_emb
        (ruelleStateSplit k B).measurableEmbedding).mp hint_orig
    have hmp_int :
        ∫ ω : RuelleState k B, F_split (ruelleStateSplit k B ω) ∂ruelleMeasure k B =
          ∫ p : RuelleWeightState k B × RuelleGaussState k B, F_split p ∂(μW.prod μG) := by
      have hmeas :
          AEStronglyMeasurable F_split ((ruelleMeasure k B).map (ruelleStateSplit k B)) :=
        hint_prod.aestronglyMeasurable.mono_measure
          (measurePreserving_ruelleStateSplit k B).map_eq.le
      rw [← integral_map (ruelleStateSplit k B).measurable.aemeasurable hmeas,
        (measurePreserving_ruelleStateSplit k B).map_eq]
    rw [hsplit_eq]
    change (∫ ω, F_split (ruelleStateSplit k B ω) ∂ruelleMeasure k B) = _
    rw [hmp_int, integral_prod _ hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_ruelleWeightGood B] with ωW hg
    have hz_pos : 0 < ruelleTotalZ m B ωW := ruelleTotalZ_pos_of_good m B hB hg
    have hw_eq (α : S) : w ωW α = leafWeight m B ωW α / ruelleTotalZ m B ωW := by simp [w, hg]
    have hZ_sum_pos (ωG : RuelleGaussState k B) :
        0 < ∑ α : S, leafWeight m B ωW α * (2 * Real.cosh (h + Z ωG α)) :=
      Finset.sum_pos (fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hg α)
        (by linarith [Real.one_le_cosh (h + Z ωG α)])) ⟨α₀, Finset.mem_univ _⟩
    have hY_sum_pos (ωG : RuelleGaussState k B) :
        0 < ∑ α : S, leafWeight m B ωW α * Real.exp (Y ωG α) :=
      Finset.sum_pos (fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hg α)
        (Real.exp_pos _)) ⟨α₀, Finset.mem_univ _⟩
    have hpt (ωG : RuelleGaussState k B) :
        F_split (ωW, ωG) =
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) -
            Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) := by
      dsimp only [F_split]
      have h1 : Real.log (∑ α : S, leafWeight m B ωW α * (2 * Real.cosh (h + Z ωG α))) -
          Real.log (ruelleTotalZ m B ωW) =
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) := by
        rw [← Real.log_div (hZ_sum_pos ωG).ne' hz_pos.ne', Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hw_eq α, add_comm h (Z ωG α), div_mul_eq_mul_div]
      have h2 : Real.log (∑ α : S, leafWeight m B ωW α * Real.exp (Y ωG α)) -
          Real.log (ruelleTotalZ m B ωW) =
          Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) := by
        rw [← Real.log_div (hY_sum_pos ωG).ne' hz_pos.ne', Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hw_eq α, div_mul_eq_mul_div]
      rw [h1, h2]
    simp_rw [hpt]
    have hint_z_abs (α : S) : Integrable (fun ωG ↦ |Z ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hZm α, hvZ_law α⟩).integrable one_le_two
    have hint_y_abs (α : S) : Integrable (fun ωG ↦ |Y ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hYm α, hvY_law α⟩).integrable one_le_two
    have hint_cz : Integrable (fun ωG ↦
        Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)))) μG := by
      have hm_cz : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            ((hZm α).add measurable_const))))
      have hdom : Integrable (fun ωG ↦ Real.log 2 + |h| + ∑ α : S, |Z ωG α|) μG :=
        ((integrable_const _).add (integrable_const _)).add
          (integrable_finsetSum Finset.univ fun α _ ↦ hint_z_abs α)
      refine hdom.mono' hm_cz.aestronglyMeasurable (.of_forall fun ωG ↦ ?_)
      have hlo : 2 ≤ ∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)) := by
        calc (2 : ℝ) = ∑ α : S, w ωW α * 2 := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
              (by linarith [Real.one_le_cosh (Z ωG α + h)]) (hw_nn ωW α)
      have hhi : ∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)) ≤
          2 * Real.exp (|h| + ∑ α' : S, |Z ωG α'|) := by
        calc _ ≤ ∑ α : S, w ωW α * (2 * Real.exp (|h| + ∑ α' : S, |Z ωG α'|)) := by
              refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn ωW α)
              have hc : Real.cosh (Z ωG α + h) ≤ Real.exp |Z ωG α + h| := by
                rw [Real.cosh_eq]
                linarith [Real.exp_le_exp.mpr (le_abs_self (Z ωG α + h)),
                  Real.exp_le_exp.mpr (neg_le_abs (Z ωG α + h))]
              have habs : |Z ωG α + h| ≤ |h| + ∑ α' : S, |Z ωG α'| :=
                (abs_add_le _ _).trans (by
                  rw [add_comm |h|]
                  exact add_le_add (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Z ωG α'))
                    (Finset.mem_univ α)) le_rfl)
              exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr habs)) zero_le_two
          _ = 2 * Real.exp (|h| + ∑ α' : S, |Z ωG α'|) := by
              rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      rw [Real.norm_eq_abs, abs_le]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hsum_nn : 0 ≤ ∑ α' : S, |Z ωG α'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      constructor
      · linarith [Real.log_le_log zero_lt_two hlo, abs_nonneg h]
      · have h1 := Real.log_le_log (by linarith) hhi
        rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at h1
        linarith
    have hint_cy : Integrable (fun ωG ↦
        Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α))) μG := by
      have hm_cy : Measurable (fun ωG ↦ Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp (hYm α)))
      have hdom : Integrable (fun ωG ↦ ∑ α : S, |Y ωG α|) μG :=
        integrable_finsetSum Finset.univ fun α _ ↦ hint_y_abs α
      refine hdom.mono' hm_cy.aestronglyMeasurable (.of_forall fun ωG ↦ ?_)
      have hlo :
          Real.exp (-∑ α' : S, |Y ωG α'|) ≤ ∑ α : S, w ωW α * Real.exp (Y ωG α) := by
        calc Real.exp (-∑ α' : S, |Y ωG α'|)
            = ∑ α : S, w ωW α * Real.exp (-∑ α' : S, |Y ωG α'|) := by
              rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by
                linarith [neg_abs_le (Y ωG α),
                  Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y ωG α'))
                    (Finset.mem_univ α)]))
              (hw_nn ωW α)
      have hhi :
          ∑ α : S, w ωW α * Real.exp (Y ωG α) ≤ Real.exp (∑ α' : S, |Y ωG α'|) := by
        calc _ ≤ ∑ α : S, w ωW α * Real.exp (∑ α' : S, |Y ωG α'|) :=
              Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((le_abs_self (Y ωG α)).trans
                  (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y ωG α'))
                    (Finset.mem_univ α))))
                (hw_nn ωW α)
          _ = Real.exp (∑ α' : S, |Y ωG α'|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
      · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi; rwa [Real.log_exp] at h1
    exact integral_sub hint_cz hint_cy
  have hpoly_eq :
      ((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
            gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
        (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
            gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))))) =
        ∫ ωW, polyFn ωW ∂μW := by
    have hZ_pow (r : ℕ) (ωW : RuelleWeightState k B) :
        (∫ ωG, (∑ α : S, w ωW α * fz (Z ωG α)) ^ r ∂μG) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j))) :=
      integral_gauss_pow_pspin hfz (by positivity) hfz_bdd (hw_nn ωW) q
        (fun s M ↦ pspinCovMatZ cZ M)
        (fun s τ ↦ posSemidef_pspinCovMatZ (pspinCoeffZ_nonneg β K)
          (posSemidef_ultrametric_matrix
            ⟨fun i _ j _ ↦ meetDepth_symm (τ i) (τ j), fun i _ ↦ meetDepth_self (τ i),
              fun i _ j _ l _ ↦ min_meetDepth_le (τ i) (τ j) (τ l)⟩
            hq (by rw [hq0])))
        (fun α₁ α₂ ↦ by
          dsimp only [cZ]
          rw [hcovZ α₁ α₂, @pspinCovMatZ_eq_pSpinCovDeriv K 1 β
            (Matrix.of fun _ _ ↦ q (meetDepth α₁ α₂)) 0 0, Matrix.of_apply])
        (fun s M i j ↦ by simp [pspinCovMatZ_apply]) r
    have hY_pow (r : ℕ) (ωW : RuelleWeightState k B) :
        (∫ ωG, (∑ α : S, w ωW α * fy (Y ωG α)) ^ r ∂μG) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))) :=
      integral_gauss_pow_pspin hfy (Real.exp_pos L).le hfy_bdd (hw_nn ωW) q
        (fun s M ↦ pspinCovMatY cY M)
        (fun s τ ↦ posSemidef_pspinCovMatY (pspinCoeffY_nonneg β K)
          (posSemidef_ultrametric_matrix
            ⟨fun i _ j _ ↦ meetDepth_symm (τ i) (τ j), fun i _ ↦ meetDepth_self (τ i),
              fun i _ j _ l _ ↦ min_meetDepth_le (τ i) (τ j) (τ l)⟩
            hq (by rw [hq0])))
        (fun α₁ α₂ ↦ by
          dsimp only [cY]
          rw [hcovY α₁ α₂, @pspinCovMatY_eq_pSpinCovTheta K 1 β
            (Matrix.of fun _ _ ↦ q (meetDepth α₁ α₂)) 0 0, Matrix.of_apply])
        (fun s M i j ↦ by simp [pspinCovMatY_apply]) r
    have hblock_ae (r : ℕ) (d : Fin r → Fin r → Fin (k + 1)) :=
      ruelle_block_ae_eq m hB w (fun {ωW} hg α ↦ by simp [w, hg]) r d
    have hint_w_block (r : ℕ) (d : Fin r → Fin r → Fin (k + 1)) :
        Integrable (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) μW := by
      have hm_b : Measurable (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) := by
        refine Finset.measurable_sum Finset.univ fun τ _ ↦ ?_
        by_cases hcond : ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j
        · simp only [eq_true hcond, ite_true]
          exact Finset.measurable_prod Finset.univ fun i _ ↦ hw_meas (τ i)
        · simp only [eq_false hcond, ite_false]; exact measurable_const
      refine Integrable.of_bound hm_b.aestronglyMeasurable 1 (.of_forall fun ωW ↦ ?_)
      have hnn : 0 ≤ ∑ τ : Fin r → S,
          if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i) else 0 :=
        Finset.sum_nonneg fun τ _ ↦ by
          split_ifs
          · exact Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i)
          · exact le_rfl
      have hle : (∑ τ : Fin r → S,
          if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
          else 0) ≤ 1 := by
        calc _ ≤ ∑ τ : Fin r → S, ∏ i : Fin r, w ωW (τ i) :=
              Finset.sum_le_sum fun τ _ ↦ by
                split_ifs
                · exact le_rfl
                · exact Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i)
          _ = (∑ α : S, w ωW α) ^ r := by
              have hpow : (∑ α : S, w ωW α) ^ r = ∏ _i : Fin r, ∑ α : S, w ωW α := by simp
              rw [hpow, Fintype.prod_sum]
          _ = 1 := by rw [hw_sum ωW, one_pow]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hpoly_pt (ωW : RuelleWeightState k B) :
        polyFn ωW =
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) := by
      have hZ_pow_int (r : ℕ) :
          Integrable (fun ωG ↦ Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) μG := by
        have hm' :
            Measurable (fun ωG ↦ Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) :=
          measurable_const.mul ((Finset.measurable_sum Finset.univ fun α _ ↦
            measurable_const.mul (hfz.measurable.comp (hZm α))).pow_const r)
        refine Integrable.of_bound hm'.aestronglyMeasurable
          (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
        calc |∑ α : S, w ωW α * fz (Z ωG α)|
            ≤ ∑ α : S, w ωW α * (2 * Real.cosh (L + |h|)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn ωW α)]
                exact mul_le_mul_of_nonneg_left (hfz_bdd _) (hw_nn ωW α))
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      have hY_pow_int (r : ℕ) :
          Integrable (fun ωG ↦ Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) μG := by
        have hm' :
            Measurable (fun ωG ↦ Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) :=
          measurable_const.mul ((Finset.measurable_sum Finset.univ fun α _ ↦
            measurable_const.mul (hfy.measurable.comp (hYm α))).pow_const r)
        refine Integrable.of_bound hm'.aestronglyMeasurable
          (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
        calc |∑ α : S, w ωW α * fy (Y ωG α)|
            ≤ ∑ α : S, w ωW α * Real.exp L :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn ωW α)]
                exact mul_le_mul_of_nonneg_left (hfy_bdd _) (hw_nn ωW α))
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      have hZ_eval :
          (∫ ωG, Pz.eval (∑ α : S, w ωW α * fz (Z ωG α)) ∂μG) =
            Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
              ∑ d : Fin r → Fin r → Fin (k + 1),
                (∑ τ : Fin r → S,
                  if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                  else 0) *
                gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j))) := by
        have hpeq : (fun ωG ↦ Pz.eval (∑ α : S, w ωW α * fz (Z ωG α))) =
            fun ωG ↦ Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
              Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r :=
          funext fun _ ↦ polynomial_eval_eq_zero_add' _
        rw [hpeq, integral_add (integrable_const (Pz.eval 0) (μ := μG))
            (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r),
          integral_const, Measure.real_def, (inferInstance : IsProbabilityMeasure μG).measure_univ,
          ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hZ_pow r ωW]
      have hY_eval :
          (∫ ωG, Py.eval (∑ α : S, w ωW α * fy (Y ωG α)) ∂μG) =
            Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
              ∑ d : Fin r → Fin r → Fin (k + 1),
                (∑ τ : Fin r → S,
                  if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                  else 0) *
                gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))) := by
        have hpeq : (fun ωG ↦ Py.eval (∑ α : S, w ωW α * fy (Y ωG α))) =
            fun ωG ↦ Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
              Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r :=
          funext fun _ ↦ polynomial_eval_eq_zero_add' _
        rw [hpeq, integral_add (integrable_const (Py.eval 0) (μ := μG))
            (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r),
          integral_const, Measure.real_def, (inferInstance : IsProbabilityMeasure μG).measure_univ,
          ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hY_pow r ωW]
      dsimp only [polyFn]; rw [hZ_eval, hY_eval]
    have hZ_int :
        (∫ ωW, (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) ∂μW) =
          Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∫ ωW, leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
              gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j))) := by
      have hint_r (r : ℕ) : Integrable (fun ωW ↦ Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) μW :=
        (integrable_finsetSum Finset.univ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _
      rw [integral_add (integrable_const (Pz.eval 0) (μ := μW))
          (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_r r),
        integral_const, Measure.real_def, (instIsProbRuelleWeight k B).measure_univ,
        ENNReal.toReal_one, one_smul,
        integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_r r]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun d _ ↦
        (hint_w_block r d).mul_const _]
      congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_mul_const, integral_congr_ae (hblock_ae r d)]
    have hY_int :
        (∫ ωW, (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) ∂μW) =
          Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∫ ωW, leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
              gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))) := by
      have hint_r (r : ℕ) : Integrable (fun ωW ↦ Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) μW :=
        (integrable_finsetSum Finset.univ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _
      rw [integral_add (integrable_const (Py.eval 0) (μ := μW))
          (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_r r),
        integral_const, Measure.real_def, (instIsProbRuelleWeight k B).measure_univ,
        ENNReal.toReal_one, one_smul,
        integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_r r]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun d _ ↦
        (hint_w_block r d).mul_const _]
      congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_mul_const, integral_congr_ae (hblock_ae r d)]
    have hint_Z_tot : Integrable (fun ωW ↦ Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        Pz.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
              ∏ i : Fin r, w ωW (τ i) else 0) *
          gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) μW :=
      (integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        (integrable_finsetSum _ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _)
    have hint_Y_tot : Integrable (fun ωW ↦ Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        Py.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
              ∏ i : Fin r, w ωW (τ i) else 0) *
          gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) μW :=
      (integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        (integrable_finsetSum _ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _)
    simp_rw [hpoly_pt]
    rw [integral_sub hint_Z_tot hint_Y_tot, hZ_int, hY_int]
  have hpoly_int : Integrable polyFn μW := by
    have hm_pz : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Pz.eval (∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h)))) :=
      Pz.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (measurable_const.mul
          (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp ((hZm α).comp measurable_snd)).add
              measurable_const))))
    have hm_py : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Py.eval (∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α)))) :=
      Py.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (Real.continuous_exp.measurable.comp
          ((continuous_satL L).measurable.comp ((hYm α).comp measurable_snd))))
    have hint_pz : Integrable (fun ωW ↦ ∫ ωG,
        Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) μW := by
      let Mpz : ℝ := ∑ r ∈ Finset.range (Pz.natDegree + 1),
        |Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Pz.eval (∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h))))
          (μW.prod μG) := by
        refine Integrable.of_bound hm_pz.aestronglyMeasurable Mpz (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h))|
            ≤ ∑ α : S, w p.1 α * (2 * Real.cosh (L + |h|)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn p.1 α), abs_of_pos (by positivity)]
                exact mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).2 (hw_nn p.1 α))
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    have hint_py : Integrable (fun ωW ↦ ∫ ωG,
        Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) μW := by
      let Mpy : ℝ := ∑ r ∈ Finset.range (Py.natDegree + 1), |Py.coeff r| * (Real.exp L) ^ r
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Py.eval (∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α)))) (μW.prod μG) := by
        refine Integrable.of_bound hm_py.aestronglyMeasurable Mpy (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α))|
            ≤ ∑ α : S, w p.1 α * Real.exp L :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn p.1 α), abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).2 (hw_nn p.1 α))
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    exact hint_pz.sub hint_py
  have hcav_int : Integrable cavFn μW := by
    have hm_cz : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Real.log (∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (measurable_const.mul
          (Real.continuous_cosh.measurable.comp
            (((hZm α).comp measurable_snd).add measurable_const))))
    have hm_cy : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Real.log (∑ α : S, w p.1 α * Real.exp (Y p.2 α))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul
          (Real.continuous_exp.measurable.comp ((hYm α).comp measurable_snd)))
    have hint_z_abs (α : S) : Integrable (fun ωG ↦ |Z ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hZm α, hvZ_law α⟩).integrable one_le_two
    have hint_y_abs (α : S) : Integrable (fun ωG ↦ |Y ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hYm α, hvY_law α⟩).integrable one_le_two
    have hint_cz : Integrable (fun ωW ↦ ∫ ωG,
        Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) μW := by
      have hdom : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log 2 + |h| + ∑ α : S, |Z p.2 α|) (μW.prod μG) :=
        ((integrable_const _).add (integrable_const _)).add
          (integrable_finsetSum Finset.univ fun α _ ↦ (hint_z_abs α).comp_snd μW)
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log (∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)))) (μW.prod μG) := by
        refine hdom.mono' hm_cz.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        have hlo : 2 ≤ ∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)) := by
          calc (2 : ℝ) = ∑ α : S, w p.1 α * 2 := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (by linarith [Real.one_le_cosh (Z p.2 α + h)]) (hw_nn p.1 α)
        have hhi : ∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)) ≤
            2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|) := by
          calc _ ≤ ∑ α : S, w p.1 α * (2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|)) := by
                refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn p.1 α)
                have hc : Real.cosh (Z p.2 α + h) ≤ Real.exp |Z p.2 α + h| := by
                  rw [Real.cosh_eq]
                  linarith [Real.exp_le_exp.mpr (le_abs_self (Z p.2 α + h)),
                    Real.exp_le_exp.mpr (neg_le_abs (Z p.2 α + h))]
                have habs : |Z p.2 α + h| ≤ |h| + ∑ α' : S, |Z p.2 α'| :=
                  (abs_add_le _ _).trans (by
                    rw [add_comm |h|]
                    exact add_le_add (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Z p.2 α'))
                      (Finset.mem_univ α)) le_rfl)
                exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr habs)) zero_le_two
            _ = 2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
        rw [Real.norm_eq_abs, abs_le]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hsum_nn : 0 ≤ ∑ α' : S, |Z p.2 α'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        constructor
        · linarith [Real.log_le_log zero_lt_two hlo, abs_nonneg h]
        · have h1 := Real.log_le_log (by linarith) hhi
          rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at h1; linarith
      exact hp_int.integral_prod_left
    have hint_cy : Integrable (fun ωW ↦ ∫ ωG,
        Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG) μW := by
      have hdom : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          ∑ α : S, |Y p.2 α|) (μW.prod μG) :=
        integrable_finsetSum Finset.univ fun α _ ↦ (hint_y_abs α).comp_snd μW
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log (∑ α : S, w p.1 α * Real.exp (Y p.2 α))) (μW.prod μG) := by
        refine hdom.mono' hm_cy.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        have hlo :
            Real.exp (-∑ α' : S, |Y p.2 α'|) ≤ ∑ α : S, w p.1 α * Real.exp (Y p.2 α) := by
          calc Real.exp (-∑ α' : S, |Y p.2 α'|)
              = ∑ α : S, w p.1 α * Real.exp (-∑ α' : S, |Y p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by
                  linarith [neg_abs_le (Y p.2 α),
                    Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y p.2 α'))
                      (Finset.mem_univ α)]))
                (hw_nn p.1 α)
        have hhi :
            ∑ α : S, w p.1 α * Real.exp (Y p.2 α) ≤ Real.exp (∑ α' : S, |Y p.2 α'|) := by
          calc _ ≤ ∑ α : S, w p.1 α * Real.exp (∑ α' : S, |Y p.2 α'|) :=
                Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ((le_abs_self (Y p.2 α)).trans
                    (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y p.2 α'))
                      (Finset.mem_univ α))))
                  (hw_nn p.1 α)
            _ = Real.exp (∑ α' : S, |Y p.2 α'|) := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
        · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi; rwa [Real.log_exp] at h1
      exact hp_int.integral_prod_left
    exact hint_cz.sub hint_cy
  have hpt (ωW : RuelleWeightState k B) :
      |polyFn ωW - cavFn ωW| ≤
        εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ) +
          8 * Real.exp (-L / 2 + 9 / 2 * VY) := by
    have hz_sat := abs_integral_log_sum_two_cosh_sub_satL (w ωW) (hw_nn ωW) (hw_sum ωW) h hL
      (fun _ ↦ le_rfl) hVZ_nn hZm hvZ_law
    have hy_sat := abs_integral_log_sum_exp_sub_satL (w ωW) (hw_nn ωW) (hw_sum ωW) hL
      (fun _ ↦ le_rfl) hVY_nn hYm hvY_law
    have hargZ_mem (ωG : RuelleGaussState k B) :
        ∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)) ∈
          Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)) :=
      ⟨by calc (2 : ℝ) = ∑ α : S, w ωW α * 2 := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).1 (hw_nn ωW α),
       by calc _ ≤ ∑ α : S, w ωW α * (2 * Real.cosh (L + |h|)) :=
              Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).2 (hw_nn ωW α)
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]⟩
    have hargY_mem (ωG : RuelleGaussState k B) :
        ∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)) ∈ Set.Icc (Real.exp (-L)) (Real.exp L) :=
      ⟨by calc Real.exp (-L) = ∑ α : S, w ωW α * Real.exp (-L) := by
                rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).1 (hw_nn ωW α),
       by calc _ ≤ ∑ α : S, w ωW α * Real.exp L := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).2 (hw_nn ωW α)
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]⟩
    have hz_poly :
        |(∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG,
            Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)| ≤ εz := by
      have hm1 : Measurable (fun ωG ↦
          Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) :=
        Pz.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp (hZm α)).add measurable_const))))
      have hm2 : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp (hZm α)).add measurable_const))))
      have hint2 : Integrable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) μG := by
        refine Integrable.of_bound hm2.aestronglyMeasurable
          (Real.log (2 * Real.cosh (L + |h|))) (.of_forall fun ωG ↦ ?_)
        have hm' := hargZ_mem ωG
        rw [Real.norm_eq_abs, abs_le]
        have hlo_log : 0 ≤ Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) :=
          (Real.log_nonneg (by norm_num)).trans (Real.log_le_log two_pos hm'.1)
        have hhi_log : Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ≤
            Real.log (2 * Real.cosh (L + |h|)) :=
          Real.log_le_log (by linarith [hm'.1]) hm'.2
        exact ⟨by linarith, hhi_log⟩
      have hint1 : Integrable (fun ωG ↦
          Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) μG := by
        refine Integrable.of_bound hm1.aestronglyMeasurable
          (Real.log (2 * Real.cosh (L + |h|)) + |εz|) (.of_forall fun ωG ↦ ?_)
        have hm' := hargZ_mem ωG
        have hlo_log : 0 ≤ Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) :=
          (Real.log_nonneg (by norm_num)).trans (Real.log_le_log two_pos hm'.1)
        have hhi_log : Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ≤
            Real.log (2 * Real.cosh (L + |h|)) :=
          Real.log_le_log (by linarith [hm'.1]) hm'.2
        have hlog_bnd :
            |Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))| ≤
            Real.log (2 * Real.cosh (L + |h|)) :=
          abs_le.mpr ⟨by linarith, hhi_log⟩
        rw [Real.norm_eq_abs]
        have hlt := (hPz _ hm').le
        linarith [abs_sub_abs_le_abs_sub
          (Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))))
          (Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))),
          le_abs_self εz]
      rw [← integral_sub hint1 hint2]
      calc |∫ ωG, (Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
              Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) ∂μG|
          ≤ ∫ ωG, |Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
              Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))| ∂μG := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun ωG ↦ Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
                Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))))
        _ ≤ ∫ _ωG, εz ∂μG :=
            integral_mono (hint1.sub hint2).abs (integrable_const εz) fun ωG ↦
              (hPz _ (hargZ_mem ωG)).le
        _ = εz := by simp [Measure.real_def]
    have hy_poly :
        |(∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)| ≤ εy := by
      have hm1 : Measurable (fun ωG ↦ Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) :=
        Py.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            ((continuous_satL L).measurable.comp (hYm α))))
      have hm2 : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            ((continuous_satL L).measurable.comp (hYm α))))
      have hint2 : Integrable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) μG := by
        refine Integrable.of_bound hm2.aestronglyMeasurable L (.of_forall fun ωG ↦ ?_)
        have hm' := hargY_mem ωG
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by have := Real.log_le_log (Real.exp_pos _) hm'.1; rwa [Real.log_exp] at this,
          by have := Real.log_le_log ((Real.exp_pos _).trans_le hm'.1) hm'.2
             rwa [Real.log_exp] at this⟩
      have hint1 : Integrable (fun ωG ↦
          Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) μG := by
        refine Integrable.of_bound hm1.aestronglyMeasurable (L + |εy|) (.of_forall fun ωG ↦ ?_)
        have hm' := hargY_mem ωG
        have hlog_bnd : |Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))| ≤ L :=
          abs_le.mpr
            ⟨by have := Real.log_le_log (Real.exp_pos _) hm'.1; rwa [Real.log_exp] at this,
             by have := Real.log_le_log ((Real.exp_pos _).trans_le hm'.1) hm'.2
                rwa [Real.log_exp] at this⟩
        rw [Real.norm_eq_abs]
        have hlt := (hPy _ hm').le
        linarith [abs_sub_abs_le_abs_sub
          (Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))))
          (Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))), le_abs_self εy]
      rw [← integral_sub hint1 hint2]
      calc |∫ ωG, (Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
              Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) ∂μG|
          ≤ ∫ ωG, |Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
              Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))| ∂μG := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun ωG ↦ Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
                Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))))
        _ ≤ ∫ _ωG, εy ∂μG :=
            integral_mono (hint1.sub hint2).abs (integrable_const εy) fun ωG ↦
              (hPy _ (hargY_mem ωG)).le
        _ = εy := by simp [Measure.real_def]
    dsimp only [polyFn, cavFn]
    have hZ_tot :
        |(∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)| ≤
          εz + 4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ) := by
      have htri := abs_sub_le
        (∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)
      rw [abs_sub_comm
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)] at hz_sat
      linarith
    have hY_tot :
        |(∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)| ≤
          εy + 8 * Real.exp (-L / 2 + 9 / 2 * VY) := by
      have htri := abs_sub_le
        (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)
      rw [abs_sub_comm
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)] at hy_sat
      linarith
    have hsub_eq :
        ((∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)) -
        ((∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)) =
        ((∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)) -
        ((∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)) := by ring
    rw [hsub_eq]
    exact (abs_sub _ _).trans (by linarith)
  rw [hpoly_eq, hrhs_eq, ← integral_sub hpoly_int hcav_int]
  calc |∫ ωW, (polyFn ωW - cavFn ωW) ∂μW|
      ≤ ∫ ωW, |polyFn ωW - cavFn ωW| ∂μW := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ωW ↦ polyFn ωW - cavFn ωW)
    _ ≤ ∫ _ωW, (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ) +
          8 * Real.exp (-L / 2 + 9 / 2 * VY)) ∂μW :=
        integral_mono (hpoly_int.sub hcav_int).abs (integrable_const _) hpt
    _ = εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ) +
          8 * Real.exp (-L / 2 + 9 / 2 * VY) := by simp [Measure.real_def]

end RuellePSpinPolyEval

/-! ### Discrete `ParisiMeasure` Embedding and Variational Comparison -/

section DiscreteParisiMeasure

private lemma sum_smul_dirac_apply'' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ≥0) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, w i • Measure.dirac (x i)) t =
      ∑ i ∈ s, (w i : ℝ≥0∞) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ ht, ih]; rfl

private lemma sum_le_parisiDeltaM {k : ℕ} (m : Fin k → ℝ) (p : Fin k) :
    (∑ c : Fin (k + 1), if (c : ℕ) ≤ (p : ℕ) then parisiDeltaM k m c else 0) = m p := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    refine Fin.cases ?_ (fun p' ↦ ?_) p
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, le_refl, ↓reduceIte, parisiDeltaM_succ_zero, Fin.val_succ,
        Nat.not_add_one_le_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, parisiDeltaM_succ_zero, Fin.val_succ,
        Nat.add_le_add_iff_right]
      have htail :
          (∑ c : Fin (k + 1),
            if (c : ℕ) ≤ (p' : ℕ) then parisiDeltaM (k + 1) m c.succ else 0) =
            (∑ c : Fin (k + 1),
              if (c : ℕ) ≤ (p' : ℕ) then parisiDeltaM k (fun i ↦ m i.succ) c else 0) - m 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.val_succ, parisiDeltaM_succ_one]
        have hrest :
            ∑ c : Fin k,
              (if (c : ℕ) + 1 ≤ (p' : ℕ) then parisiDeltaM (k + 1) m c.succ.succ else 0) =
            ∑ c : Fin k,
              (if (c : ℕ) + 1 ≤ (p' : ℕ) then parisiDeltaM k (fun i ↦ m i.succ) c.succ else 0) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          split_ifs
          · exact parisiDeltaM_succ_succ_of_ne_zero m (Fin.succ_ne_zero c)
          · rfl
        rw [hrest]
        ring
      rw [htail, ih (fun i ↦ m i.succ) p']
      ring

/-- Discrete `ParisiMeasure` supported on the uniform dyadic grid `unifGrid (2 ^ n)` whose CDF
matches `m` at all grid points `(p : ℝ) / 2 ^ n`. -/
noncomputable def discreteParisiMeasure (n : ℕ) {m : Fin (2 ^ n) → ℝ}
    (hm : Monotone m) (hmIcc : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1) : ParisiMeasure :=
  let q := unifGrid (2 ^ n)
  let x : Fin (2 ^ n + 1) → Set.Icc (0 : ℝ) 1 := fun c ↦
    ⟨q c, unifGrid_zero (2 ^ n) ▸ monotone_unifGrid (2 ^ n) (Fin.zero_le c),
      unifGrid_last (Nat.one_le_two_pow) ▸ monotone_unifGrid (2 ^ n) (Fin.le_last c)⟩
  let w : Fin (2 ^ n + 1) → ℝ≥0 := fun c ↦ (parisiDeltaM (2 ^ n) m c).toNNReal
  ⟨∑ c : Fin (2 ^ n + 1), w c • Measure.dirac (x c),
    TauCeti.isProbabilityMeasure_sum_smul_dirac (by
      rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
      have hw :
          ∑ c : Fin (2 ^ n + 1), (w c : ℝ) = ∑ c : Fin (2 ^ n + 1), parisiDeltaM (2 ^ n) m c :=
        Finset.sum_congr rfl fun c _ ↦
          Real.coe_toNNReal _ (parisiDeltaM_nonneg hm hmIcc c)
      rw [hw, sum_parisiDeltaM_eq_one]) x⟩

lemma parisiCDF_discreteParisiMeasure (n : ℕ) {m : Fin (2 ^ n) → ℝ}
    (hm : Monotone m) (hmIcc : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1) (p : Fin (2 ^ n)) :
    parisiCDF (discreteParisiMeasure n hm hmIcc) ((p : ℝ) / (2 : ℝ) ^ n) = m p := by
  let ζ := discreteParisiMeasure n hm hmIcc
  let t : Set (Set.Icc (0 : ℝ) 1) := {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ n}
  have ht : MeasurableSet t := (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have heval : (ζ : Measure (Set.Icc (0 : ℝ) 1)) t =
      ∑ c : Fin (2 ^ n + 1),
        ((parisiDeltaM (2 ^ n) m c).toNNReal : ℝ≥0∞) *
          if (c : ℕ) ≤ (p : ℕ) then 1 else 0 := by
    change (∑ c : Fin (2 ^ n + 1),
        (parisiDeltaM (2 ^ n) m c).toNNReal • Measure.dirac _) t = _
    rw [sum_smul_dirac_apply'' _ _ _ ht]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hpow_ne : (2 ^ n : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp Nat.one_le_two_pow
    have hiff : unifGrid (2 ^ n) c ≤ (p : ℝ) / (2 : ℝ) ^ n ↔ (c : ℕ) ≤ (p : ℕ) := by
      simp only [unifGrid_def, hpow_ne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_le_div_iff_of_pos_right (by positivity), Nat.cast_le]
    let xc : Set.Icc (0 : ℝ) 1 :=
      ⟨unifGrid (2 ^ n) c, unifGrid_zero (2 ^ n) ▸ monotone_unifGrid (2 ^ n) (Fin.zero_le c),
        unifGrid_last (Nat.one_le_two_pow) ▸ monotone_unifGrid (2 ^ n) (Fin.le_last c)⟩
    by_cases hc : (c : ℕ) ≤ (p : ℕ)
    · have hc' : xc ∈ t := hiff.mpr hc
      simp [xc, hc, hc']
    · have hc' : xc ∉ t := by simpa [xc, t, hiff] using hc
      simp [xc, hc, hc']
  rw [parisiCDF_def]
  change ((ζ : Measure (Set.Icc (0 : ℝ) 1)) t).toReal = m p
  rw [heval, ENNReal.toReal_sum fun c _ ↦ by
    split_ifs <;> simp]
  have hsum : ∑ c : Fin (2 ^ n + 1),
      (((parisiDeltaM (2 ^ n) m c).toNNReal : ℝ≥0∞) *
        if (c : ℕ) ≤ (p : ℕ) then (1 : ℝ≥0∞) else 0).toReal =
      ∑ c : Fin (2 ^ n + 1), if (c : ℕ) ≤ (p : ℕ) then parisiDeltaM (2 ^ n) m c else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs
    · simp [Real.coe_toNNReal _ (parisiDeltaM_nonneg hm hmIcc c)]
    · simp
  rw [hsum, sum_le_parisiDeltaM m p]

theorem parisiVariationalInf_le_pspinDiscreteFunctional_add {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (K : ℕ) (h : ℝ) (n : ℕ) {m : Fin (2 ^ n) → ℝ}
    (hm : Monotone m) (hmIcc : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1) :
    parisiVariationalInf (βTrunc K β) h ≤
      pspinDiscreteFunctional β K h (2 ^ n) m (unifGrid (2 ^ n)) +
        pSpinCovSecondDeriv (βTrunc K β) 1 / (2 : ℝ) ^ n := by
  let ζ := discreteParisiMeasure n hm hmIcc
  let βK := βTrunc K β
  have hβK := hβ.βTrunc K
  obtain ⟨ζ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨parisiDiracZero, mem_univ _⟩
    (continuous_parisiFunctional hβK h).continuousOn
  have hinf_le : parisiVariationalInf βK h ≤ parisiFunctional βK h ζ :=
    csInf_le ⟨parisiFunctional βK h ζ₀, by rintro _ ⟨ν, rfl⟩; exact hmin (mem_univ ν)⟩ ⟨ζ, rfl⟩
  have hinit_bd :
      parisiInit βK ζ h ≤
        stepOpCascade (2 ^ n) m
          (fun p : Fin (2 ^ n) ↦
            pSpinCovDeriv βK (unifGrid (2 ^ n) p.succ) -
              pSpinCovDeriv βK (unifGrid (2 ^ n) p.castSucc)) h +
          pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ (n + 1) := by
    have h1 := (abs_le.mp (abs_parisiInit_sub_parisiDyadicInit_le hβK ζ n h)).2
    have hstep := stepOpCascade_dyadicInit βK ζ n h
    have hm_eq : (fun p : Fin (2 ^ n) ↦ parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n)) = m :=
      funext (parisiCDF_discreteParisiMeasure n hm hmIcc)
    have hgrid_eq :
        (fun p : Fin (2 ^ n) ↦
          pSpinCovDeriv βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv βK ((p : ℝ) / (2 : ℝ) ^ n)) =
          fun p : Fin (2 ^ n) ↦
            pSpinCovDeriv βK (unifGrid (2 ^ n) p.succ) -
              pSpinCovDeriv βK (unifGrid (2 ^ n) p.castSucc) := by
      ext p; simp [unifGrid_def]
    rw [← hstep, hm_eq, hgrid_eq] at h1
    linarith
  have hint_bd :
      -(1 / 2 : ℝ) *
          (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv βK t * parisiCDF ζ t) ≤
        -(1 / 2 : ℝ) *
          (∑ p : Fin (2 ^ n), m p *
            (pSpinCovTheta βK (unifGrid (2 ^ n) p.succ) -
              pSpinCovTheta βK (unifGrid (2 ^ n) p.castSucc))) +
          (1 / 2 : ℝ) * (pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ n) := by
    have h1 := (abs_le.mp (abs_integral_parisiCDF_sub_dyadicSum_le hβK ζ n)).1
    have hsum_eq :
        ∑ p : Fin (2 ^ n), parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) *
          (pSpinCovTheta βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovTheta βK ((p : ℝ) / (2 : ℝ) ^ n)) =
        ∑ p : Fin (2 ^ n), m p *
          (pSpinCovTheta βK (unifGrid (2 ^ n) p.succ) -
            pSpinCovTheta βK (unifGrid (2 ^ n) p.castSucc)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [parisiCDF_discreteParisiMeasure n hm hmIcc p]
      simp [unifGrid_def]
    rw [hsum_eq] at h1
    linarith
  have hpow :
      pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ (n + 1) +
        (1 / 2 : ℝ) * (pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ n) =
        pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ n := by
    rw [pow_succ]; ring
  have hpf : parisiFunctional βK h ζ =
      parisiInit βK ζ h -
        (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv βK t * parisiCDF ζ t :=
    parisiFunctional_def βK h ζ
  dsimp only [pspinDiscreteFunctional]
  linarith

end DiscreteParisiMeasure

end ProbabilityTheory
