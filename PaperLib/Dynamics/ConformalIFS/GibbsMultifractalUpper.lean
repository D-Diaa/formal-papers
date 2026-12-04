module

public import PaperLib.Dynamics.ConformalIFS.GibbsPushforward

import PaperLib.Dynamics.HyperbolicMarkovCoding.BirkhoffRatioDichotomy
import PaperLib.MeasureTheory.Geometric.MeasureDimension

/-!
# Jaerisch–Sumi Multifractal Formalism: Ratio Positivity and Upper Bound

Establishes the foundational positivity, Gibbs-slope bridge, and Hausdorff dimension upper bound
for the Jaerisch–Sumi multifractal formalism of pushforward Gibbs measures
`ν := μ.map (fun ω ↦ h.codingMap ω.1)` under finite-alphabet one-dimensional conformal iterated
function systems:

1. **Ratio positivity & Gibbs–slope bridge**: strict positivity
   `Dynamics.birkhoffRatioLower_pos_of_gibbs`, nonnegativity of `sftBetaStar` on `[α₋, α₊]`,
   existence of ergodic Ruelle–Gibbs equilibrium measures `μ_q` at `sftSlopeBeta (FullRel ι) φ ψ q`
   (`Dynamics.exists_gibbsMeasure_slopeBeta`), and uniform lower comparability of `μ_q([u])`
   against `diam(φ_u([a, b])) ^ β * μ([u]) ^ q`.
2. **Upper bound (`Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_le`)**:
   `dimH (lowerPointwiseDimLevelSet ν α) ≤ ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α)` for
   all `α ∈ [α₋, α₊]`, via minimal stopping-cylinder covers (`0 ≤ q`) and prefix cylinder balls
   (`q < 0`).

Note: `birkhoffRatioLower_pos_of_gibbs` uses Lean with standard axioms;
`exists_gibbsMeasure_slopeBeta` and `dimH_lowerPointwiseDimLevelSet_map_codingMap_le` invoke
`sftSlopeBeta` / `sftBetaStar` and the Ruelle–Perron–Frobenius pillar.

## Main declarations

- `Dynamics.birkhoffRatioLower_pos_of_gibbs`
- `Dynamics.sftBetaStar_nonneg_of_mem_Icc`
- `Dynamics.exists_gibbsMeasure_slopeBeta`
- `Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_le`
-/

@[expose] public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Ratio Positivity, Comparability Helpers, and Gibbs Equilibrium Bridge -/

section MultifractalHelpers

private lemma seqRestrict_eq_list_ofFn {ι : Type*} (f : ℕ → ι) (n : ℕ) :
    seqRestrict f n = List.ofFn (fun j : Fin n ↦ f j.1) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => rw [seqRestrict_succ, List.ofFn_succ]; congr 1; exact ih _

private lemma oneSidedCylinder_wordToFin_eq_prefix {ι : Type*} (u : Word ι)
    (ω : OneSidedMarkovSpace (FullRel ι))
    (hω : ω ∈ oneSidedCylinder (FullRel ι) (wordToFin u)) :
    oneSidedCylinder (FullRel ι) (wordToFin u) =
      oneSidedCylinder (FullRel ι) (fun j : Fin u.length ↦ ω.1 j.1) := by
  ext y; simp only [mem_oneSidedCylinder_iff]
  exact forall_congr' fun j ↦ by rw [hω j]

private lemma periodicOneSidedSeq_mem_oneSidedCylinder_prefix {ι : Type*} {u : Word ι}
    (hu : 0 < u.length) :
    oneSidedCylinder (FullRel ι) (wordToFin u) =
      oneSidedCylinder (FullRel ι) (fun j : Fin u.length ↦ (periodicOneSidedSeq hu).1 j.1) :=
  oneSidedCylinder_wordToFin_eq_prefix u (periodicOneSidedSeq hu)
    (periodicOneSidedSeq_mem_oneSidedCylinder hu)

private lemma birkhoffSum_smul_add_smul {X : Type*} (T : X → X) (φ ψ : X → ℝ)
    (β q : ℝ) (n : ℕ) (x : X) :
    birkhoffSum T (β • φ + q • ψ) n x = β * birkhoffSum T φ n x + q * birkhoffSum T ψ n x := by
  simp only [birkhoffSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

private lemma rpow_ge_const_mul_rpow_of_bounds {C a b t : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hb : 0 < b)
    (hlo : C⁻¹ * a ≤ b) (hhi : b ≤ C * a) :
    C ^ (-|t|) * b ^ t ≤ a ^ t := by
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hpow := Real.rpow_le_rpow hb.le hhi ht
    rw [Real.mul_rpow hC_pos.le ha.le] at hpow
    calc C ^ (-t) * b ^ t ≤ C ^ (-t) * (C ^ t * a ^ t) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hC_pos.le _)
      _ = (C ^ (-t) * C ^ t) * a ^ t := by ring
      _ = a ^ t := by rw [← Real.rpow_add hC_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  · rw [abs_of_neg ht, neg_neg]
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hC_pos) ha) hlo ht.le
    rw [Real.mul_rpow (inv_nonneg.mpr hC_pos.le) ha.le, Real.inv_rpow hC_pos.le,
      ← Real.rpow_neg hC_pos.le] at hpow
    calc C ^ t * b ^ t ≤ C ^ t * (C ^ (-t) * a ^ t) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hC_pos.le _)
      _ = (C ^ t * C ^ (-t)) * a ^ t := by ring
      _ = a ^ t := by rw [← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Strict positivity of `birkhoffRatioLower (oneDimGeometricPotential h) ψ` for any one-sided
Gibbs measure of a zero-pressure Hölder potential on a nontrivial finite alphabet. -/
theorem birkhoffRatioLower_pos_of_gibbs {ι : Type*} [Finite ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    0 < birkhoffRatioLower (oneDimGeometricPotential h) ψ := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel ι)
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  obtain ⟨c₁, hc₁, _, _, hb⟩ := hμ.exists_pos_mul_bounds
  obtain ⟨c, hc_pos, θ, hθ, hdec⟩ := hμ.exists_lt_one_cylinder_le hψ hρ
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ.1 hθ.2
  have hMφ_pos : 0 < oneSidedSupNorm φ := by
    let x₀ : OneSidedMarkovSpace (FullRel ι) := constOneSidedFull (Classical.arbitrary ι)
    have hx₀ : 0 < -φ x₀ := neg_pos.mpr (hφ_neg x₀).2
    exact hx₀.trans_le ((neg_le_abs (φ x₀)).trans (abs_apply_le_oneSidedSupNorm hφ_hol x₀))
  have hper_le : ∀ {l : ℕ} (hl : 0 < l) (w : Fin l → ι),
      birkhoffSum σ ψ l (periodicSeq hl w) ≤ (l : ℝ) * Real.log θ := fun {l} hl w ↦ by
    let p := periodicSeq hl w
    have hper : Function.IsPeriodicPt σ l p := isPeriodicPt_periodicSeq hl w
    by_contra hgt; push Not at hgt
    have hdiff_pos : 0 < birkhoffSum σ ψ l p - (l : ℝ) * Real.log θ := sub_pos.mpr hgt
    obtain ⟨q, hq⟩ := exists_nat_gt
      (Real.log (c / c₁) / (birkhoffSum σ ψ l p - (l : ℝ) * Real.log θ))
    let q' := max q 1
    have hq'_gt : Real.log (c / c₁) < (q' : ℝ) * (birkhoffSum σ ψ l p - (l : ℝ) * Real.log θ) := by
      have h1 : Real.log (c / c₁) / (birkhoffSum σ ψ l p - (l : ℝ) * Real.log θ) < (q' : ℝ) :=
        hq.trans_le (Nat.cast_le.mpr (le_max_left q 1))
      exact (div_lt_iff₀ hdiff_pos).mp h1
    have hmul : c₁ * Real.exp ((q' : ℝ) * birkhoffSum σ ψ l p) ≤ c * θ ^ (q' * l) := by
      have hlo : c₁ * Real.exp (birkhoffSum σ ψ (q' * l) p) ≤
          μ.real (oneSidedCylinder (FullRel ι) (fun j : Fin (q' * l) ↦ p.1 j.1)) := by
        simpa [zero_mul, zero_add] using (hb (q' * l) p).1
      rw [birkhoffSum_mul_of_isPeriodicPt ψ hper q', nsmul_eq_mul] at hlo
      exact hlo.trans (hdec (q' * l) (fun j ↦ p.1 j.1))
    have hlog := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) hmul
    rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hc_pos.ne' (pow_pos hθ.1 _).ne', Real.log_pow] at hlog
    have hc_div : Real.log (c / c₁) = Real.log c - Real.log c₁ := Real.log_div hc_pos.ne' hc₁.ne'
    push_cast at hlog
    nlinarith
  have hper_ratio : ∀ r ∈ periodicBirkhoffRatios φ ψ 1, (-Real.log θ) / oneSidedSupNorm φ ≤ r := by
    rintro _ ⟨l, hl, _, w, rfl⟩
    let p := periodicSeq hl w
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hSψ_le := hper_le hl w
    have hSφ_neg : birkhoffSum σ φ l p < 0 := by
      rw [birkhoffSum]; exact Finset.sum_neg (fun k _ ↦ (hφ_neg _).2) ⟨0, Finset.mem_range.mpr hl⟩
    have hSφ_abs : -birkhoffSum σ φ l p ≤ (l : ℝ) * oneSidedSupNorm φ := by
      rw [← abs_of_neg hSφ_neg, birkhoffSum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ abs_apply_le_oneSidedSupNorm hφ_hol _).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hnum_ge : (l : ℝ) * (-Real.log θ) ≤ -birkhoffSum σ ψ l p := by linarith
    have hnum_nn : 0 ≤ -birkhoffSum σ ψ l p :=
      (mul_pos hl_pos (neg_pos.mpr hlogθ)).le.trans hnum_ge
    have hden_pos : 0 < -birkhoffSum σ φ l p := neg_pos.mpr hSφ_neg
    have hrat_eq : birkhoffSum σ ψ l p / birkhoffSum σ φ l p =
        (-birkhoffSum σ ψ l p) / (-birkhoffSum σ φ l p) := by ring
    rw [hrat_eq]
    calc (-Real.log θ) / oneSidedSupNorm φ
        = ((l : ℝ) * (-Real.log θ)) / ((l : ℝ) * oneSidedSupNorm φ) :=
          (mul_div_mul_left _ _ hl_pos.ne').symm
      _ ≤ (-birkhoffSum σ ψ l p) / ((l : ℝ) * oneSidedSupNorm φ) :=
          div_le_div_of_nonneg_right hnum_ge (mul_pos hl_pos hMφ_pos).le
      _ ≤ (-birkhoffSum σ ψ l p) / (-birkhoffSum σ φ l p) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hSφ_abs
  have hIcc_eq := Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios
    (lt_of_lt_of_le hρφ.1 (le_max_left _ _)) (max_lt hρφ.2 hρ.2)
    (hφ_hol.mono (le_max_left _ _)) (hψ.mono (le_max_right _ _)) (fun y ↦ (hφ_neg y).2) 1
  have hmem : birkhoffRatioLower φ ψ ∈ closure (periodicBirkhoffRatios φ ψ 1) := by
    rw [← hIcc_eq]; exact ⟨le_rfl, birkhoffRatioLower_le_birkhoffRatioUpper (max_lt hρφ.2 hρ.2)
      (hφ_hol.mono (le_max_left _ _)) (hψ.mono (le_max_right _ _)) fun y ↦ (hφ_neg y).2⟩
  have hlo : (-Real.log θ) / oneSidedSupNorm φ ≤ birkhoffRatioLower φ ψ :=
    closure_minimal (fun r hr ↦ hper_ratio r hr) isClosed_Ici hmem
  exact (div_pos (neg_pos.mpr hlogθ) hMφ_pos).trans_le hlo

/-- Nonnegativity of `sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α` on
`[birkhoffRatioLower, birkhoffRatioUpper]`. -/
theorem sftBetaStar_nonneg_of_mem_Icc {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) :
    0 ≤ sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨_, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm (oneDimGeometricPotential h) := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hinf_eq := invRatioInf_fullRel_eq_birkhoffRatioLower hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hsup_eq := invRatioSup_fullRel_eq_birkhoffRatioUpper hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  exact sftBetaStar_nonneg hprim hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2)
    ⟨hinf_eq.symm ▸ hα.1, hsup_eq.symm ▸ hα.2⟩

/-- Existence of the ergodic one-sided Gibbs equilibrium measure `μ_q` for the slope potential
`sftSlopeBeta (FullRel ι) φ ψ q • φ + q • ψ` (`φ := oneDimGeometricPotential h`), together with
the exact derivative ratio `deriv (sftSlopeBeta (FullRel ι) φ ψ) q = -(∫ ψ ∂μ_q) / (∫ φ ∂μ_q)`.
-/
theorem exists_gibbsMeasure_slopeBeta {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (q : ℝ) :
    let φ := oneDimGeometricPotential h
    let β := sftSlopeBeta (FullRel ι) φ ψ q
    let η := β • φ + q • ψ
    ∃ (ρm : ℝ) (μ_q : Measure (OneSidedMarkovSpace (FullRel ι))),
      ρm ∈ Ioo (0 : ℝ) 1 ∧ IsOneSidedHolder ρm φ ∧ IsOneSidedHolder ρm ψ ∧
      IsOneSidedHolder ρm η ∧ IsProbabilityMeasure μ_q ∧
      MeasurePreserving (oneSidedMarkovShift (FullRel ι)) μ_q μ_q ∧
      Ergodic (oneSidedMarkovShift (FullRel ι)) μ_q ∧
      IsOneSidedGibbsMeasure (FullRel ι) η 0 μ_q ∧
      deriv (sftSlopeBeta (FullRel ι) φ ψ) q = -(∫ x, ψ x ∂μ_q) / (∫ x, φ x ∂μ_q) ∧
      ∫ x, φ x ∂μ_q < 0 := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let φ := oneDimGeometricPotential h
  let β := sftSlopeBeta (FullRel ι) φ ψ q
  let η := β • φ + q • ψ
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨ξ, hξ, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm φ := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hηm : IsOneSidedHolder ρm η := (hφm.smul β).add (hψm.smul q)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  obtain ⟨lam, hf, m, μ_q, νHat, hRG⟩ :=
    ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρm0 hρm1 hηm
  have hprob : IsProbabilityMeasure μ_q := hRG.isProbabilityMeasure_nu
  have hmp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) μ_q μ_q :=
    hRG.measurePreserving_oneSidedMarkovShift_nu
  have hP0 : sftTopologicalPressure (FullRel ι) η = 0 :=
    sftTopologicalPressure_sftSlopeBeta hprim hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2) q
  have hlog : Real.log lam = 0 := hRG.sftTopologicalPressure_eq_log_eigval.symm.trans hP0
  have hgibbs : IsOneSidedGibbsMeasure (FullRel ι) η 0 μ_q := by
    simpa [hlog] using hRG.isOneSidedGibbsMeasure_nu hprim
  have herg : Ergodic (oneSidedMarkovShift (FullRel ι)) μ_q :=
    hgibbs.ergodic hηm ⟨hρm0, hρm1⟩
  have hfe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) η μ_q =
      sftTopologicalPressure (FullRel ι) η := hRG.measureFreeEnergy_eq_sftTopologicalPressure
  have hderiv : deriv (sftSlopeBeta (FullRel ι) φ ψ) q = -(∫ x, ψ x ∂μ_q) / (∫ x, φ x ∂μ_q) :=
    (hasDerivAt_sftSlopeBeta hprim hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2) hmp hfe).deriv
  have hIφ_neg : ∫ x, φ x ∂μ_q < 0 := by
    obtain ⟨δ, hδ, hbd⟩ := invariantMeasureRatios_bdd hρm1 hφm hψm (fun y ↦ (hφ_neg y).2)
    linarith [(hbd.2 hprob).1]
  exact ⟨ρm, μ_q, ⟨hρm0, hρm1⟩, hφm, hψm, hηm, hprob, hmp, herg, hgibbs, hderiv, hIφ_neg⟩

private lemma exists_gibbs_diam_word_lower_bound {ι : Type*} [MeasurableSpace ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {μ μ_q : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ)
    {β q : ℝ} (hμ_q : IsOneSidedGibbsMeasure (FullRel ι)
      (β • oneDimGeometricPotential h + q • ψ) 0 μ_q) :
    ∃ K_q > 0, ∀ (u : Word ι), 1 ≤ u.length →
      K_q * diam (wordMap Φ u '' Icc a b) ^ β *
          μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q ≤
        μ_q.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := by
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel ι)
  obtain ⟨c₁, hc₁, c₂, hc₂, hb⟩ := hμ.exists_pos_mul_bounds
  obtain ⟨c₁q, hc₁q, _, _, hbq⟩ := hμ_q.exists_pos_mul_bounds
  obtain ⟨Cd, hCd_ge1, hdiam_bds⟩ := exists_diam_wordMap_Icc_birkhoffSum_bounds h
  have hCd_pos : 0 < Cd := zero_lt_one.trans_le hCd_ge1
  let Kψ : ℝ := max 1 (max c₁⁻¹ c₂)
  have hKψ_ge1 : 1 ≤ Kψ := le_max_left _ _
  have hKψ_pos : 0 < Kψ := zero_lt_one.trans_le hKψ_ge1
  have hc₁_inv : Kψ⁻¹ ≤ c₁ := by
    have h1 : c₁⁻¹ ≤ Kψ := (le_max_left _ _).trans (le_max_right _ _)
    exact inv_le_of_inv_le₀ hc₁ h1
  have hc₂_le : c₂ ≤ Kψ := (le_max_right _ _).trans (le_max_right _ _)
  let K_q : ℝ := c₁q * Cd ^ (-|β|) * Kψ ^ (-|q|)
  refine ⟨K_q, by positivity, fun u hu ↦ ?_⟩
  let ω := periodicOneSidedSeq hu
  have hω_cyl : ω ∈ oneSidedCylinder (FullRel ι) (wordToFin u) :=
    periodicOneSidedSeq_mem_oneSidedCylinder hu
  have hcyl_eq := periodicOneSidedSeq_mem_oneSidedCylinder_prefix hu
  have hμ_bounds := hb u.length ω
  have hμq_lo := (hbq u.length ω).1
  rw [neg_zero, zero_mul, zero_add] at hμ_bounds hμq_lo
  rw [← hcyl_eq] at hμ_bounds hμq_lo
  have hμ_pos : 0 < μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) :=
    (mul_pos hc₁ (Real.exp_pos _)).trans_le hμ_bounds.1
  have hdiam_u := hdiam_bds u ω hω_cyl
  have hdiam_pos : 0 < diam (wordMap Φ u '' Icc a b) :=
    (mul_pos (inv_pos.mpr hCd_pos) (Real.exp_pos _)).trans_le hdiam_u.1
  have hφ_pow : Cd ^ (-|β|) * diam (wordMap Φ u '' Icc a b) ^ β ≤
      Real.exp (birkhoffSum σ φ u.length ω) ^ β :=
    rpow_ge_const_mul_rpow_of_bounds hCd_ge1 (Real.exp_pos _) hdiam_pos hdiam_u.1 hdiam_u.2
  have hψ_pow : Kψ ^ (-|q|) * μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q ≤
      Real.exp (birkhoffSum σ ψ u.length ω) ^ q :=
    rpow_ge_const_mul_rpow_of_bounds hKψ_ge1 (Real.exp_pos _) hμ_pos
      ((mul_le_mul_of_nonneg_right hc₁_inv (Real.exp_pos _).le).trans hμ_bounds.1)
      (hμ_bounds.2.trans (mul_le_mul_of_nonneg_right hc₂_le (Real.exp_pos _).le))
  rw [← Real.exp_mul, mul_comm _ β] at hφ_pow
  rw [← Real.exp_mul, mul_comm _ q] at hψ_pow
  have hexp_split : Real.exp (birkhoffSum σ (β • φ + q • ψ) u.length ω) =
      Real.exp (β * birkhoffSum σ φ u.length ω) *
        Real.exp (q * birkhoffSum σ ψ u.length ω) := by
    rw [birkhoffSum_smul_add_smul, Real.exp_add]
  calc K_q * diam (wordMap Φ u '' Icc a b) ^ β *
        μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q
      = c₁q * ((Cd ^ (-|β|) * diam (wordMap Φ u '' Icc a b) ^ β) *
          (Kψ ^ (-|q|) * μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q)) := by
          dsimp [K_q]; ring
    _ ≤ c₁q * (Real.exp (β * birkhoffSum σ φ u.length ω) *
          Real.exp (q * birkhoffSum σ ψ u.length ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hφ_pow hψ_pow (by positivity) (Real.exp_pos _).le)
            hc₁q.le
    _ = c₁q * Real.exp (birkhoffSum σ (β • φ + q • ψ) u.length ω) := by rw [← hexp_split]
    _ ≤ μ_q.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := hμq_lo

end MultifractalHelpers

/-! ### Section 2: Hausdorff Dimension Upper Bound on `[α₋, α₊]` -/

section UpperBound

private lemma exists_cstep_diam_step {ι : Type*} [Finite ι] [Nonempty ι] {Φ : ι → ℝ → ℝ}
    {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ cstep > 0, ∀ (v : Word ι) (i : ι) (r : ℝ),
      r ≤ diam (wordMap Φ v '' Icc a b) →
      cstep * r ≤ diam (wordMap Φ (v ++ [i]) '' Icc a b) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Dx, hDx_ge1, hdiam_x⟩ := h.exists_diam_image_X_bounds
  obtain ⟨K, hK_ge1, hbdp⟩ := h.bdp
  have hDx_pos : 0 < Dx := zero_lt_one.trans_le hDx_ge1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  let dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ derivSupNorm Φ V [i]
  have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ h.derivSupNorm_pos [i]
  let cstep : ℝ := Dx⁻¹ * K⁻¹ * Dx⁻¹ * dmin
  refine ⟨cstep, by positivity, fun v i r hr ↦ ?_⟩
  have hv_norm : Dx⁻¹ * r ≤ derivSupNorm Φ V v :=
    (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hDx_pos.le)).trans
      ((inv_mul_le_iff₀ hDx_pos).mpr (hdiam_x v).2)
  calc cstep * r = Dx⁻¹ * (K⁻¹ * (Dx⁻¹ * r) * dmin) := by dsimp [cstep]; ring
    _ ≤ Dx⁻¹ * (K⁻¹ * derivSupNorm Φ V v * derivSupNorm Φ V [i]) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hv_norm
          (inv_nonneg.mpr hK_pos.le)) (Finset.inf'_le _ (Finset.mem_univ i)) hdmin_pos.le
          (mul_nonneg (inv_nonneg.mpr hK_pos.le) (derivSupNorm_nonneg Φ V v)))
          (inv_nonneg.mpr hDx_pos.le)
    _ ≤ Dx⁻¹ * derivSupNorm Φ V (v ++ [i]) :=
        mul_le_mul_of_nonneg_left (h.le_derivSupNorm_append hK_pos hbdp v [i])
          (inv_nonneg.mpr hDx_pos.le)
    _ ≤ diam (wordMap Φ (v ++ [i]) '' Icc a b) := (hdiam_x _).1

private lemma exists_cstep_and_stopping_cover {ι : Type*} [Finite ι] [Nonempty ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ (cstep : ℝ) (Mcard : ℕ), 0 < cstep ∧ 1 ≤ Mcard ∧
      ∀ (x : ℝ) {r : ℝ}, 0 < r → r < b - a →
        ∃ (Sr : Finset (Word ι)), Sr.card ≤ Mcard ∧
          (∀ u ∈ Sr, 1 ≤ u.length ∧ cstep * r ≤ diam (wordMap Φ u '' Icc a b) ∧
            diam (wordMap Φ u '' Icc a b) < r ∧
            (ball x r ∩ (wordMap Φ u '' Icc a b)).Nonempty) ∧
          (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) ⁻¹' ball x r ⊆
            ⋃ u ∈ Sr, oneSidedCylinder (FullRel ι) (wordToFin u) := by
  classical
  obtain ⟨cstep, hcstep_pos, hstep⟩ := exists_cstep_diam_step h
  let Mcard : ℕ := max 1 (Nat.ceil (4 / cstep))
  obtain ⟨Cpow, _, ξpow, hξpow, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  refine ⟨cstep, Mcard, hcstep_pos, le_max_left _ _, fun x {r} hr_pos hr_lt ↦ ?_⟩
  let IsMinWord : Word ι → Prop := fun u ↦
    (ball x r ∩ (wordMap Φ u '' Icc a b)).Nonempty ∧ diam (wordMap Φ u '' Icc a b) < r ∧
    ∀ k < u.length, r ≤ diam (wordMap Φ (u.take k) '' Icc a b)
  have hmin_len_pos : ∀ u : Word ι, IsMinWord u → 1 ≤ u.length := fun u hu ↦ by
    by_contra h0; have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega); subst hu0
    linarith [hu.2.1, show diam (wordMap Φ [] '' Icc a b) = b - a by
      rw [wordMap_nil, image_id, Real.diam_Icc h.lt_of_Icc.le], hr_lt]
  have hCpow_tend : Tendsto (fun n : ℕ ↦ Cpow * ξpow ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξpow.1.le hξpow.2)
  obtain ⟨N₀, hN₀⟩ := (hCpow_tend.eventually (gt_mem_nhds hr_pos)).exists
  have hmin_len_le : ∀ u : Word ι, IsMinWord u → u.length ≤ N₀ := fun u hu ↦ by
    have hu1 := hmin_len_pos u hu; have hprev := hu.2.2 (u.length - 1) (by omega)
    have hpow := hdiam_pow (u.take (u.length - 1)); simp only [List.length_take] at hpow
    by_contra hgt
    have hC0 : 0 ≤ Cpow := by
      by_contra hCneg; push Not at hCneg
      linarith [diam_nonneg (s := wordMap Φ (u.take (u.length - 1)) '' Icc a b),
        mul_neg_of_neg_of_pos hCneg (pow_pos hξpow.1 (min (u.length - 1) u.length))]
    have hmin : min (u.length - 1) u.length = u.length - 1 := by omega
    linarith [hmin ▸ hpow, mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hξpow.1.le hξpow.2.le (by omega : N₀ ≤ u.length - 1)) hC0]
  have hfin_words : {u : Word ι | IsMinWord u}.Finite :=
    Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.range (N₀ + 1)))
      fun n _ ↦ Set.finite_range fun f : Fin n → ι ↦ List.ofFn f) fun u hu ↦
      mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (hmin_len_le u hu)))
        ⟨fun j ↦ u[j.1], List.ext_getElem (by simp) fun j hj _ ↦ by simp⟩
  let Sr : Finset (Word ι) := hfin_words.toFinset
  have hSr_mem : ∀ {u}, u ∈ Sr ↔ IsMinWord u := fun {u} ↦ hfin_words.mem_toFinset
  have hpair : (Sr : Set (Word ι)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u := by
    have hnot_pre : ∀ {u₀ v₀ : Word ι},
        IsMinWord u₀ → IsMinWord v₀ → u₀ ≠ v₀ → ¬ u₀ <+: v₀ :=
      fun {u₀ v₀} hu₀ hv₀ huv₀ ⟨t, ht⟩ ↦ by
        have hlt : u₀.length < v₀.length := by
          by_contra hge; have ht0 : t = [] := List.length_eq_zero_iff.mp
            (by have := congrArg List.length ht; simp at this; omega)
          exact huv₀ (by simpa [ht0] using ht)
        have := hv₀.2.2 u₀.length hlt; rw [← ht, List.take_left' rfl] at this
        linarith [hu₀.2.1]
    exact fun u hu v hv huv ↦ ⟨hnot_pre (hSr_mem.mp hu) (hSr_mem.mp hv) huv,
      hnot_pre (hSr_mem.mp hv) (hSr_mem.mp hu) huv.symm⟩
  have hdiam_ge : ∀ u ∈ Sr, cstep * r ≤ diam (wordMap Φ u '' Icc a b) := fun u hu ↦ by
    have hu' := hSr_mem.mp hu; have hu1 := hmin_len_pos u hu'
    let v := u.take (u.length - 1); let i := u[u.length - 1]'(by omega)
    have huv : u = v ++ [i] := List.ext_getElem (by simp [v]; omega) fun j hj _ ↦ by
      by_cases hjm : j < u.length - 1
      · simp [v, List.getElem_append_left, hjm]
      · have hjeq : j = u.length - 1 := by omega
        subst hjeq; simp [v, i]
    rw [huv]; exact hstep v i r (hu'.2.2 (u.length - 1) (by omega))
  have hcard_le : Sr.card ≤ Mcard := by
    let sEnd : Word ι → ℝ := fun u ↦ min (wordMap Φ u a) (wordMap Φ u b)
    let tEnd : Word ι → ℝ := fun u ↦ max (wordMap Φ u a) (wordMap Φ u b)
    have hdisj : (Sr : Set (Word ι)).PairwiseDisjoint fun u ↦ Ioo (sEnd u) (tEnd u) :=
      fun u hu v hv huv ↦ by
        dsimp only [Function.onFun]
        rw [← h.wordMap_image_Ioo_eq_Ioo u, ← h.wordMap_image_Ioo_eq_Ioo v, ← interior_Icc]
        exact h.wordMap_osc_pairwise (hpair hu hv huv)
    have hsub_4r : ∀ u ∈ Sr, Ioo (sEnd u) (tEnd u) ⊆ Ioo (x - 2 * r) (x + 2 * r) := fun u hu ↦ by
      have hu' := hSr_mem.mp hu; obtain ⟨y, hy_ball, hy_im⟩ := hu'.1
      have hy_Icc : y ∈ Icc (sEnd u) (tEnd u) := by rwa [← h.wordMap_image_Icc_eq_Icc u]
      have hlen_lt : tEnd u - sEnd u < r := by
        rw [← Real.diam_Icc (min_le_max : sEnd u ≤ tEnd u), ← h.wordMap_image_Icc_eq_Icc u]
        exact hu'.2.1
      have hy_ball' := abs_lt.mp (Real.dist_eq y x ▸ mem_ball.mp hy_ball)
      exact fun z hz ↦ ⟨by linarith [hz.1, hy_Icc.2, hy_ball'.1, hlen_lt],
        by linarith [hz.2, hy_Icc.1, hy_ball'.2, hlen_lt]⟩
    have hsum_enn : ∑ _u ∈ Sr, ENNReal.ofReal (cstep * r) ≤ ENNReal.ofReal (4 * r) :=
      (Finset.sum_le_sum fun u hu ↦ by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by
          rw [← Real.diam_Icc (min_le_max : sEnd u ≤ tEnd u), ← h.wordMap_image_Icc_eq_Icc u]
          exact hdiam_ge u hu)).trans
        ((measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo).symm ▸
          (measure_mono (iUnion₂_subset hsub_4r)).trans_eq
            (by rw [Real.volume_Ioo]; congr 1; ring))
    have hsum_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_pos hcstep_pos hr_pos).le,
      ENNReal.toReal_ofReal (by positivity)] at hsum_real
    exact (Nat.cast_le.mp (((le_div_iff₀ hcstep_pos).mpr
      (le_of_mul_le_mul_right (by linarith) hr_pos)).trans (Nat.le_ceil (4 / cstep)))).trans
      (le_max_right _ _)
  have hcov : (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) ⁻¹' ball x r ⊆
      ⋃ u ∈ Sr, oneSidedCylinder (FullRel ι) (wordToFin u) := by
    intro ω hω
    have hex_n : ∃ n : ℕ, diam (wordMap Φ (seqRestrict ω.1 n) '' Icc a b) < r :=
      (hCpow_tend.eventually (gt_mem_nhds hr_pos)).mono (fun n hn ↦ by
        have := hdiam_pow (seqRestrict ω.1 n)
        rw [length_seqRestrict] at this; exact this.trans_lt hn) |>.exists
    let k₀ := Nat.find hex_n; let u := seqRestrict ω.1 k₀
    have hu_mem : u ∈ Sr := by
      rw [hSr_mem]
      refine ⟨⟨h.codingMap ω.1, hω, h.codingMap_mem_wordMap_image ω.1 k₀⟩,
        Nat.find_spec hex_n, fun k hk ↦ ?_⟩
      have hlen_k : k < k₀ := by simpa [u, length_seqRestrict] using hk
      have htake : u.take k = seqRestrict ω.1 k := by
        rw [show u = seqRestrict ω.1 k₀ from rfl, seqRestrict_eq_list_ofFn,
          seqRestrict_eq_list_ofFn]
        exact List.ext_getElem (by simp [hlen_k.le]) fun j hj _ ↦ by simp
      rw [htake]; exact not_lt.mp (Nat.find_min hex_n hlen_k)
    refine mem_iUnion₂.mpr ⟨u, hu_mem, fun j ↦ ?_⟩
    simp [u, seqRestrict_eq_list_ofFn, wordToFin_apply]
  exact ⟨Sr, hcard_le, fun u hu ↦
    ⟨hmin_len_pos u (hSr_mem.mp hu), hdiam_ge u hu, (hSr_mem.mp hu).2.1, (hSr_mem.mp hu).1⟩, hcov⟩

private lemma exists_prefix_diam_lt_bound {ι : Type*} [Finite ι] [Nonempty ι] {Φ : ι → ℝ → ℝ}
    {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ cstep > 0, ∀ (ω : OneSidedMarkovSpace (FullRel ι)) {r : ℝ}, 0 < r → r < b - a →
      ∃ u : Word ι, 1 ≤ u.length ∧ u = seqRestrict ω.1 u.length ∧
        cstep * r ≤ diam (wordMap Φ u '' Icc a b) ∧ diam (wordMap Φ u '' Icc a b) < r ∧
        wordMap Φ u '' Icc a b ⊆ ball (h.codingMap ω.1) r := by
  obtain ⟨cstep, hcstep_pos, hstep⟩ := exists_cstep_diam_step h
  obtain ⟨Cpow, _, ξpow, hξpow, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  refine ⟨cstep, hcstep_pos, fun ω {r} hr_pos hr_lt ↦ ?_⟩
  have hCpow_tend : Tendsto (fun n : ℕ ↦ Cpow * ξpow ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξpow.1.le hξpow.2)
  have hex_n : ∃ n : ℕ, diam (wordMap Φ (seqRestrict ω.1 n) '' Icc a b) < r :=
    (hCpow_tend.eventually (gt_mem_nhds hr_pos)).mono (fun n hn ↦ by
      have := hdiam_pow (seqRestrict ω.1 n); rw [length_seqRestrict] at this
      exact this.trans_lt hn) |>.exists
  let k₀ := Nat.find hex_n; let u := seqRestrict ω.1 k₀
  have hu_len : u.length = k₀ := length_seqRestrict ω.1 k₀
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0; have hk0 : k₀ = 0 := by omega
    have hdiam0 : diam (wordMap Φ (seqRestrict ω.1 k₀) '' Icc a b) = b - a := by
      rw [hk0, seqRestrict_zero, wordMap_nil, image_id, Real.diam_Icc h.lt_of_Icc.le]
    linarith [Nat.find_spec hex_n]
  have hdiam_lt : diam (wordMap Φ u '' Icc a b) < r := Nat.find_spec hex_n
  have hprev_ge : r ≤ diam (wordMap Φ (seqRestrict ω.1 (k₀ - 1)) '' Icc a b) :=
    not_lt.mp (Nat.find_min hex_n (by omega : k₀ - 1 < k₀))
  let v := seqRestrict ω.1 (k₀ - 1); let i := ω.1 (k₀ - 1)
  have huv : u = v ++ [i] := by
    dsimp only [u, v]; rw [seqRestrict_eq_list_ofFn, seqRestrict_eq_list_ofFn]
    exact List.ext_getElem (by simp; omega) fun j hj _ ↦ by
      simp only [List.length_ofFn] at hj
      by_cases hjm : j < k₀ - 1
      · simp [List.getElem_append_left, hjm]
      · have hjeq : j = k₀ - 1 := by omega
        subst hjeq; simp [i]
  have hdiam_ge : cstep * r ≤ diam (wordMap Φ u '' Icc a b) := by
    rw [huv]; exact hstep v i r hprev_ge
  have hsub : wordMap Φ u '' Icc a b ⊆ ball (h.codingMap ω.1) r := fun z hz ↦ by
    rw [mem_ball]
    have hmem := h.codingMap_mem_wordMap_image ω.1 k₀
    exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X u).isBounded hz hmem).trans_lt
      hdiam_lt
  exact ⟨u, hu_len.symm ▸ hk₀_pos, by rw [hu_len], hdiam_ge, hdiam_lt, hsub⟩

private lemma sftSlopeBeta_add_mul_nonneg_of_mem_Icc_birkhoff {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) (q : ℝ) :
    0 ≤ sftSlopeBeta (FullRel ι) (oneDimGeometricPotential h) ψ q + α * q := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let φ := oneDimGeometricPotential h
  let β := sftSlopeBeta (FullRel ι) φ ψ q
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨_, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρm := max ρφ ρ
  have hρm0 : 0 < ρm := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρφ.2 hρ.2
  have hφm : IsOneSidedHolder ρm φ := hφ_hol.mono (le_max_left _ _)
  have hψm : IsOneSidedHolder ρm ψ := hψ.mono (le_max_right _ _)
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hinf_eq := invRatioInf_fullRel_eq_birkhoffRatioLower hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hsup_eq := invRatioSup_fullRel_eq_birkhoffRatioUpper hρm0 hρm1 hφm hψm
    fun y ↦ (hφ_neg y).2
  have hrat_nonneg : ∀ r ∈ invariantMeasureRatios (FullRel ι) φ ψ, 0 ≤ β + r * q := by
    rintro _ ⟨ν, hprob, hmp, rfl⟩
    obtain ⟨δ, _, _, hbd⟩ := invariantMeasureRatios_bdd hρm1 hφm hψm fun y ↦ (hφ_neg y).2
    have hIφ_neg : ∫ x, φ x ∂ν < 0 := by linarith [(hbd hprob).1]
    have hfe := measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim hρm0 hρm1
      ((hφm.smul β).add (hψm.smul q)) hmp
    rw [sftTopologicalPressure_sftSlopeBeta hprim hρm0 hρm1 hφm hψm (fun y ↦ (hφ_neg y).2) q,
      measureFreeEnergy_def] at hfe
    have hlin : ∫ x, (β • φ + q • ψ) x ∂ν = β * ∫ x, φ x ∂ν + q * ∫ x, ψ x ∂ν := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add ((hφm.integrable hρm1 ν).const_mul _) ((hψm.integrable hρm1 ν).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hlin] at hfe
    have hks_nn : 0 ≤
        (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift (FullRel ι)) ν).toReal :=
      ENNReal.toReal_nonneg
    have hmul_le : β * ∫ x, φ x ∂ν + q * ∫ x, ψ x ∂ν ≤ 0 := by linarith
    have hsub : q * ∫ x, ψ x ∂ν = ((∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) * q) * ∫ x, φ x ∂ν := by
      field_simp [hIφ_neg.ne]
    have hfac : (β + (∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) * q) * ∫ x, φ x ∂ν ≤ 0 := by linarith
    nlinarith
  obtain ⟨hne, _, _⟩ :=
    invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρm0 hρm1 hφm hψm fun y ↦ (hφ_neg y).2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases le_or_gt 0 q with hq | hq
  · have hq1 : 0 < q + 1 := by linarith
    obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (invRatioInf (FullRel ι) φ ψ) (div_pos hε hq1))
    have hle : r ≤ α + ε / (q + 1) := by linarith [hinf_eq.symm ▸ hα.1]
    have h1 : r * q ≤ α * q + ε := by
      calc r * q ≤ (α + ε / (q + 1)) * q := mul_le_mul_of_nonneg_right hle hq
        _ = α * q + (q / (q + 1)) * ε := by ring
        _ ≤ α * q + 1 * ε := by gcongr; exact (div_le_one hq1).mpr (by linarith)
        _ = α * q + ε := by ring
    linarith [hrat_nonneg r hr_mem]
  · have hq1 : 0 < -q + 1 := by linarith
    obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup hne
      (sub_lt_self (invRatioSup (FullRel ι) φ ψ) (div_pos hε hq1))
    have hge : α - ε / (-q + 1) ≤ r := by linarith [hsup_eq.symm ▸ hα.2]
    have h1 : r * q ≤ α * q + ε := by
      calc r * q ≤ (α - ε / (-q + 1)) * q := mul_le_mul_of_nonpos_right hge hq.le
        _ = α * q + ((-q) / (-q + 1)) * ε := by ring
        _ ≤ α * q + 1 * ε := by gcongr; exact (div_le_one hq1).mpr (by linarith)
        _ = α * q + ε := by ring
    linarith [hrat_nonneg r hr_mem]

private lemma dimH_lowerPointwiseDimLevelSet_le_slope_plus {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) (q : ℝ) :
    dimH (lowerPointwiseDimLevelSet
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α) ≤
      ENNReal.ofReal (sftSlopeBeta (FullRel ι) (oneDimGeometricPotential h) ψ q + α * q) := by
  classical
  have hprob_μ : IsProbabilityMeasure μ := hμ.1
  let φ := oneDimGeometricPotential h
  let β := sftSlopeBeta (FullRel ι) φ ψ q
  let s := β + α * q
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let ν := μ.map π
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_map_codingMap h
  have hπ_m : Measurable π := measurable_codingMap_oneSided h
  have hα_pos : 0 < α := (birkhoffRatioLower_pos_of_gibbs h hμ hψ hρ).trans_le hα.1
  obtain ⟨ρm, μ_q, hρm, hφm, hψm, hηm, hprob_q, _, _, hgibbs_q, _, _⟩ :=
    exists_gibbsMeasure_slopeBeta h hψ hρ q
  have hs_nn : 0 ≤ s := sftSlopeBeta_add_mul_nonneg_of_mem_Icc_birkhoff h hψ hρ hα q
  let ν_q := μ_q.map π
  have hprob_νq : IsProbabilityMeasure ν_q := isProbabilityMeasure_map_codingMap h
  have hno_q : NullSingletonClass ν_q := noAtoms_map_codingMap h hgibbs_q hηm hρm
  obtain ⟨K_q, hK_q_pos, hμq_lo⟩ := exists_gibbs_diam_word_lower_bound h hμ hgibbs_q
  refine dimH_le_of_forall_lowerPointwiseDim_le (μ := ν_q) hs_nn fun x hx ↦ ?_
  have hx_supp : x ∈ ν.support := lowerPointwiseDimLevelSet_subset_support ν α hx
  rw [support_map_codingMap_eq_limitSet h hμ] at hx_supp
  obtain ⟨ω₀, hω₀⟩ := hx_supp
  let ω : OneSidedMarkovSpace (FullRel ι) := ⟨ω₀, fun _ ↦ trivial⟩
  have hπω : π ω = x := hω₀
  have hdim_ν : lowerPointwiseDim ν x = ENNReal.ofReal α :=
    (mem_lowerPointwiseDimLevelSet_iff_of_nonneg hα_pos.le).mp hx
  rw [lowerPointwiseDim_le_ofReal_iff hs_nn]
  intro t ht
  have hts : 0 < t - s := sub_pos.mpr ht
  let ε : ℝ := (t - s) / (2 * (|q| + 1))
  have hε_pos : 0 < ε := div_pos hts (by positivity)
  have hqε_lt : |q| * ε < t - s := by
    have h1 : |q| / (|q| + 1) < 1 := (div_lt_one (by positivity : 0 < |q| + 1)).mpr (by linarith)
    have h2 : |q| * ε = (|q| / (|q| + 1)) * ((t - s) / 2) := by
      dsimp [ε]; field_simp
    rw [h2]
    exact (mul_lt_mul_of_pos_right h1 (half_pos hts)).trans (by linarith)
  have hν_cyl_eq : ∀ u : Word ι,
      ν.real (wordMap Φ u '' Icc a b) =
        μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := fun u ↦ by
    have hno : NullSingletonClass ν := noAtoms_map_codingMap h hμ hψ hρ
    have hI := (map_codingMap_wordMap_intervals h hno u).2.2.1
    rw [h.wordMap_image_Icc_eq_Icc u, Measure.real_def, Measure.real_def, hI]
  have hνq_cyl_eq : ∀ u : Word ι,
      ν_q.real (wordMap Φ u '' Icc a b) =
        μ_q.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := fun u ↦ by
    have hI := (map_codingMap_wordMap_intervals h hno_q u).2.2.1
    rw [h.wordMap_image_Icc_eq_Icc u, Measure.real_def, Measure.real_def, hI]
  rw [(nhdsGT_basis 0).frequently_iff]; intro δ hδ
  have hab_pos : 0 < b - a := sub_pos.mpr h.lt_of_Icc
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨cstep, Mcard, hcstep_pos, hMcard, hstop⟩ := exists_cstep_and_stopping_cover h
    let cβ : ℝ := min (cstep ^ β) 1
    have hcβ_pos : 0 < cβ := lt_min (Real.rpow_pos_of_pos hcstep_pos β) one_pos
    let A_const : ℝ := K_q * cβ * (Mcard : ℝ) ^ (-q) * 2 ^ (-(β + q * (α + ε)))
    have hA_pos : 0 < A_const := by
      have hMc : (0 : ℝ) < Mcard := Nat.cast_pos.mpr hMcard
      positivity
    have hgap : 0 < t - (β + q * (α + ε)) := by
      have : q * ε = |q| * ε := by rw [abs_of_nonneg hq]
      dsimp [s] at hqε_lt; linarith
    have htend0 : Tendsto (fun r : ℝ ↦ (2 * r) ^ (t - (β + q * (α + ε)))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ (2 * r) ^ (t - (β + q * (α + ε)))) 0 :=
        ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hgap.le).continuousAt
      simpa [Real.zero_rpow hgap.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (r ^ (α + ε)) ≤ ν (ball x r) := by
      have hle : lowerPointwiseDim ν x ≤ ENNReal.ofReal α := by rw [hdim_ν]
      exact (lowerPointwiseDim_le_ofReal_iff hα_pos.le).mp hle (α + ε) (by linarith)
    have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (min (δ / 2) (min (b - a) 1)) :=
      Ioo_mem_nhdsGT (lt_min (half_pos hδ) (lt_min hab_pos one_pos))
    obtain ⟨r, hr_meas, hr_Ioo, hr_pow⟩ :=
      (hfreq.and_eventually (hIoo.and (htend0.eventually (Iic_mem_nhds hA_pos)))).exists
    have hr_pos : 0 < r := hr_Ioo.1
    have hr_lt : r < min (δ / 2) (min (b - a) 1) := hr_Ioo.2
    have hr_lt_ba : r < b - a := hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2r_pos : 0 < 2 * r := mul_pos two_pos hr_pos
    have h2r_lt : 2 * r < δ := by linarith [hr_lt.trans_le (min_le_left _ _)]
    obtain ⟨Sr, hSr_card, hSr_props, hSr_cov⟩ := hstop x hr_pos hr_lt_ba
    have hν_real_ge : r ^ (α + ε) ≤ ν.real (ball x r) :=
      (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
        (hr_meas.trans_eq (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm)
    have hν_le_sum : ν.real (ball x r) ≤
        ∑ u ∈ Sr, μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := by
      have h1 : ν (ball x r) ≤ ∑ u ∈ Sr, μ (oneSidedCylinder (FullRel ι) (wordToFin u)) := by
        rw [Measure.map_apply hπ_m isOpen_ball.measurableSet]
        exact (measure_mono hSr_cov).trans
          (measure_biUnion_finset_le Sr fun u ↦ oneSidedCylinder (FullRel ι) (wordToFin u))
      have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) h1
      simpa only [Measure.real_def,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)] using h2
    have hSr_ne : Sr.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hν_le_sum
      linarith [Real.rpow_pos_of_pos hr_pos (α + ε)]
    have hmax_ex : ∃ u ∈ Sr,
        (Mcard : ℝ)⁻¹ * ν.real (ball x r) ≤
          μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := by
      by_contra hno; push Not at hno
      have hsum_lt : ∑ u ∈ Sr, μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) <
          ∑ _u ∈ Sr, (Mcard : ℝ)⁻¹ * ν.real (ball x r) :=
        Finset.sum_lt_sum_of_nonempty hSr_ne fun u hu ↦ hno u hu
      have hsum_eq : ∑ _u ∈ Sr, (Mcard : ℝ)⁻¹ * ν.real (ball x r) ≤ ν.real (ball x r) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hMc_pos : (0 : ℝ) < Mcard := Nat.cast_pos.mpr hMcard
        have hcard_le1 : (Sr.card : ℝ) * (Mcard : ℝ)⁻¹ ≤ 1 :=
          (mul_inv_le_iff₀ hMc_pos).mpr (by simpa using (Nat.cast_le (α := ℝ)).mpr hSr_card)
        exact mul_le_of_le_one_left measureReal_nonneg hcard_le1
      linarith
    obtain ⟨u, huSr, hu_ge⟩ := hmax_ex
    obtain ⟨hu_len, hdiam_ge, hdiam_lt, ⟨y, hy_ball, hy_im⟩⟩ := hSr_props u huSr
    have hu_sub : wordMap Φ u '' Icc a b ⊆ ball x (2 * r) := fun z hz ↦ by
      rw [mem_ball]; rw [mem_ball] at hy_ball
      have hzy : dist z y ≤ diam (wordMap Φ u '' Icc a b) :=
        dist_le_diam_of_mem (h.isCompact_wordMap_image_X u).isBounded hz hy_im
      linarith [dist_triangle z y x]
    have hdiam_pow_ge : cβ * r ^ β ≤ diam (wordMap Φ u '' Icc a b) ^ β := by
      rcases le_or_gt 0 β with hβ | hβ
      · have h1 := Real.rpow_le_rpow (mul_pos hcstep_pos hr_pos).le hdiam_ge hβ
        rw [Real.mul_rpow hcstep_pos.le hr_pos.le] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr_pos.le β)).trans h1
      · have hdiam_pos : 0 < diam (wordMap Φ u '' Icc a b) :=
          (mul_pos hcstep_pos hr_pos).trans_le hdiam_ge
        have h1 := Real.rpow_le_rpow_of_nonpos hdiam_pos hdiam_lt.le hβ.le
        exact (mul_le_of_le_one_left (Real.rpow_nonneg hr_pos.le β) (min_le_right _ _)).trans h1
    have hμ_ge : (Mcard : ℝ)⁻¹ * r ^ (α + ε) ≤
        μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) :=
      (mul_le_mul_of_nonneg_left hν_real_ge (by positivity)).trans hu_ge
    have hμ_pow_ge : (Mcard : ℝ) ^ (-q) * r ^ (q * (α + ε)) ≤
        μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q := by
      have h1 := Real.rpow_le_rpow (by positivity) hμ_ge hq
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _),
        Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _),
        ← Real.rpow_mul hr_pos.le, mul_comm (α + ε) q] at h1
      exact h1
    have hpow2 : (2 : ℝ) ^ (-(β + q * (α + ε))) * (2 : ℝ) ^ (β + q * (α + ε)) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hA_eq : A_const * (2 * r) ^ (β + q * (α + ε)) =
        K_q * (cβ * r ^ β) * ((Mcard : ℝ) ^ (-q) * r ^ (q * (α + ε))) := by
      rw [Real.mul_rpow two_pos.le hr_pos.le, Real.rpow_add hr_pos]
      calc A_const * ((2 : ℝ) ^ (β + q * (α + ε)) * (r ^ β * r ^ (q * (α + ε))))
          = K_q * cβ * (Mcard : ℝ) ^ (-q) *
              ((2 : ℝ) ^ (-(β + q * (α + ε))) * (2 : ℝ) ^ (β + q * (α + ε))) *
              (r ^ β * r ^ (q * (α + ε))) := by dsimp [A_const]; ring
        _ = K_q * (cβ * r ^ β) * ((Mcard : ℝ) ^ (-q) * r ^ (q * (α + ε))) := by
              rw [hpow2, mul_one]; ring
    have hνq_ge_real : (2 * r) ^ t ≤ ν_q.real (ball x (2 * r)) := calc
      (2 * r) ^ t = (2 * r) ^ (t - (β + q * (α + ε))) * (2 * r) ^ (β + q * (α + ε)) := by
          rw [← Real.rpow_add h2r_pos]; congr 1; ring
      _ ≤ A_const * (2 * r) ^ (β + q * (α + ε)) :=
          mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg h2r_pos.le _)
      _ = K_q * (cβ * r ^ β) * ((Mcard : ℝ) ^ (-q) * r ^ (q * (α + ε))) := hA_eq
      _ ≤ K_q * diam (wordMap Φ u '' Icc a b) ^ β *
            μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiam_pow_ge hK_q_pos.le) hμ_pow_ge
            (by positivity) (by positivity)
      _ ≤ μ_q.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := hμq_lo u hu_len
      _ = ν_q.real (wordMap Φ u '' Icc a b) := (hνq_cyl_eq u).symm
      _ ≤ ν_q.real (ball x (2 * r)) := measureReal_mono hu_sub (measure_ne_top ν_q _)
    refine ⟨2 * r, ⟨h2r_pos, h2r_lt⟩, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hνq_ge_real).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top ν_q _))
  · have hq_neg : q < 0 := hq
    obtain ⟨cstep, hcstep_pos, hpref⟩ := exists_prefix_diam_lt_bound h
    let cβ : ℝ := min (cstep ^ β) 1
    have hcβ_pos : 0 < cβ := lt_min (Real.rpow_pos_of_pos hcstep_pos β) one_pos
    let A_const : ℝ := K_q * cβ
    have hA_pos : 0 < A_const := mul_pos hK_q_pos hcβ_pos
    have hgap : 0 < t - (β + q * (α - ε)) := by
      have : -q * ε = |q| * ε := by rw [abs_of_neg hq_neg]
      dsimp [s] at hqε_lt; linarith
    have htend0 : Tendsto (fun r : ℝ ↦ r ^ (t - (β + q * (α - ε)))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r ^ (t - (β + q * (α - ε)))) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hgap.le).continuousAt
      simpa [Real.zero_rpow hgap.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev_ball : ∀ᶠ r : ℝ in 𝓝[>] 0, ν (ball x r) ≤ ENNReal.ofReal (r ^ (α - ε)) := by
      have hfin : ∃ r₀ > 0, ν (ball x r₀) < ⊤ := ⟨1, one_pos, measure_lt_top ν _⟩
      have hle : ENNReal.ofReal α ≤ lowerPointwiseDim ν x := by rw [hdim_ν]
      exact (ofReal_le_lowerPointwiseDim_iff hfin α).mp hle (α - ε) (by linarith)
    have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (min δ (min (b - a) 1)) :=
      Ioo_mem_nhdsGT (lt_min hδ (lt_min hab_pos one_pos))
    obtain ⟨r, hr_Ioo, hr_pow, hr_meas⟩ :=
      (hIoo.and ((htend0.eventually (Iic_mem_nhds hA_pos)).and hev_ball)).exists
    have hr_pos : 0 < r := hr_Ioo.1
    have hr_lt : r < min δ (min (b - a) 1) := hr_Ioo.2
    have hr_lt_ba : r < b - a := hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨u, hu_len, _, hdiam_ge, hdiam_lt, hu_sub⟩ := hpref ω hr_pos hr_lt_ba
    rw [show h.codingMap ω.1 = x from hω₀] at hu_sub
    have hν_real_le : ν.real (ball x r) ≤ r ^ (α - ε) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hr_meas).trans_eq
        (ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le _))
    have hμ_le : μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ≤ r ^ (α - ε) := by
      rw [← hν_cyl_eq u]; exact (measureReal_mono hu_sub (measure_ne_top ν _)).trans hν_real_le
    have hμ_pos : 0 < μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := by
      rw [periodicOneSidedSeq_mem_oneSidedCylinder_prefix hu_len]
      exact hμ.cylinder_measureReal_pos (periodicOneSidedSeq hu_len) u.length
    have hμ_pow_ge : r ^ (q * (α - ε)) ≤
        μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q := by
      have h1 := Real.rpow_le_rpow_of_nonpos hμ_pos hμ_le hq_neg.le
      rwa [← Real.rpow_mul hr_pos.le, mul_comm (α - ε) q] at h1
    have hdiam_pow_ge : cβ * r ^ β ≤ diam (wordMap Φ u '' Icc a b) ^ β := by
      rcases le_or_gt 0 β with hβ | hβ
      · have h1 := Real.rpow_le_rpow (mul_pos hcstep_pos hr_pos).le hdiam_ge hβ
        rw [Real.mul_rpow hcstep_pos.le hr_pos.le] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr_pos.le β)).trans h1
      · have hdiam_pos : 0 < diam (wordMap Φ u '' Icc a b) :=
          (mul_pos hcstep_pos hr_pos).trans_le hdiam_ge
        have h1 := Real.rpow_le_rpow_of_nonpos hdiam_pos hdiam_lt.le hβ.le
        exact (mul_le_of_le_one_left (Real.rpow_nonneg hr_pos.le β) (min_le_right _ _)).trans h1
    have hνq_ge_real : r ^ t ≤ ν_q.real (ball x r) := calc
      r ^ t = r ^ (t - (β + q * (α - ε))) * r ^ (β + q * (α - ε)) := by
          rw [← Real.rpow_add hr_pos]; congr 1; ring
      _ ≤ A_const * r ^ (β + q * (α - ε)) :=
          mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hr_pos.le _)
      _ = K_q * (cβ * r ^ β) * r ^ (q * (α - ε)) := by
          rw [Real.rpow_add hr_pos]; dsimp [A_const]; ring
      _ ≤ K_q * diam (wordMap Φ u '' Icc a b) ^ β *
            μ.real (oneSidedCylinder (FullRel ι) (wordToFin u)) ^ q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiam_pow_ge hK_q_pos.le) hμ_pow_ge
            (Real.rpow_nonneg hr_pos.le _) (by positivity)
      _ ≤ μ_q.real (oneSidedCylinder (FullRel ι) (wordToFin u)) := hμq_lo u hu_len
      _ = ν_q.real (wordMap Φ u '' Icc a b) := (hνq_cyl_eq u).symm
      _ ≤ ν_q.real (ball x r) := measureReal_mono hu_sub (measure_ne_top ν_q _)
    refine ⟨r, ⟨hr_pos, hr_lt.trans_le (min_le_left _ _)⟩, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hνq_ge_real).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top ν_q _))

/-- **Multifractal Hausdorff dimension upper bound**: for any zero-pressure Hölder Gibbs measure
`μ` on `OneSidedMarkovSpace (FullRel ι)` and any `α ∈ [α₋, α₊]`, the lower pointwise dimension
level set of `ν = μ.map (fun ω ↦ h.codingMap ω.1)` satisfies
`dimH (lowerPointwiseDimLevelSet ν α) ≤ ENNReal.ofReal (sftBetaStar (FullRel ι) φ ψ α)`. -/
theorem dimH_lowerPointwiseDimLevelSet_map_codingMap_le {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (hψ : IsOneSidedHolder ρ ψ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) :
    dimH (lowerPointwiseDimLevelSet
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α) ≤
      ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α) := by
  let φ := oneDimGeometricPotential h
  have hs_nn := sftBetaStar_nonneg_of_mem_Icc h hψ hρ hα
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : sftBetaStar (FullRel ι) φ ψ α < sftBetaStar (FullRel ι) φ ψ α + (ε : ℝ) :=
    lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
  rw [sftBetaStar_def] at hlt
  obtain ⟨_, ⟨q, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  have hle := (dimH_lowerPointwiseDimLevelSet_le_slope_plus h hμ hψ hρ hα q).trans
    (ENNReal.ofReal_le_ofReal hq_lt.le)
  rw [← sftBetaStar_def, ENNReal.ofReal_add hs_nn (NNReal.coe_nonneg ε),
    ENNReal.ofReal_coe_nnreal] at hle
  exact hle

end UpperBound

end Dynamics
