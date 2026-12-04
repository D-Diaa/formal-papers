module

public import PaperLib.Probability.SpinGlassConformalKPZ.BurkeQueue
public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Quantitative Rost Law of Large Numbers for Exponential LPP

Pure-formalization under standard Lean axioms of the uniform quantitative law of large numbers for
`directedLastPassageTime` with i.i.d.\ $\mathrm{Exp}(1)$ weights, derived from Burke's
stationarity theorem (`BurkeQueue`):
$$\mathbb{P}\Bigl(\bigl|L(m, n) - (\sqrt{m} + \sqrt{n})^2\bigr|
  \ge \eta(\sqrt{m} + \sqrt{n})^2\Bigr)
  \le \frac{C(\eta)}{(\sqrt{m} + \sqrt{n})^2}$$
for all $m, n \ge 1$ and $\eta \in (0, 1)$.

## Main results

- `expLPP_upper_tail_pi`: uniform upper-tail bound $8(\sqrt{m} + \sqrt{n})^2 / \delta^2$ via
  stationary Burke LPP with optimal boundary parameter $\theta^* = \sqrt{n}/(\sqrt{m} + \sqrt{n})$.
- `expLPP_lower_tail_pi`: uniform lower-tail bound $C(\eta) / (\sqrt{m} + \sqrt{n})^2$ via the
  boundary-exit decomposition of stationary Burke LPP and uniform block union bounds.
- `expLPP_tail_bound_pi`: two-sided quantitative Rost LLN on finite product spaces
  `Measure.pi (fun _ : Fin m × Fin n ↦ expMeasure 1)`.
- `IsIIDExpOneWeights.measureReal_abs_directedLastPassageTime_sub_ge_le`: two-sided quantitative
  Rost LLN for any i.i.d.\ $\mathrm{Exp}(1)$ weight array `IsIIDExpOneWeights μ W`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section RostLLN

/-- Directed last-passage time on a finite $m \times n$ grid of weights `Fin m × Fin n → ℝ`. -/
def finGridLPP (m n : ℕ) (w : Fin m × Fin n → ℝ) : ℝ :=
  directedLastPassageTime
    (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ m then if hj : 1 ≤ j ∧ j ≤ n then
      w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) m n

@[simp] lemma finGridLPP_zero_left (n : ℕ) (w : Fin 0 × Fin n → ℝ) :
    finGridLPP 0 n w = 0 := by simp [finGridLPP]

@[simp] lemma finGridLPP_zero_right (m : ℕ) (w : Fin m × Fin 0 → ℝ) :
    finGridLPP m 0 w = 0 := by simp [finGridLPP]

private lemma directedLastPassageTime_congr_box {W₁ W₂ : ℕ → ℕ → ℝ} :
    ∀ M N : ℕ, (∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ N → W₁ m n = W₂ m n) →
      directedLastPassageTime W₁ M N = directedLastPassageTime W₂ M N
  | 0, _, _ => by simp
  | _ + 1, 0, _ => by simp
  | 1, 1, h => by simp [h 1 1 le_rfl le_rfl le_rfl le_rfl]
  | 1, n + 2, h => by
      simp only [directedLastPassageTime_one_succ,
        directedLastPassageTime_congr_box 1 (n + 1) (fun i j hi1 him hj1 hjn ↦
          h i j hi1 him hj1 (by omega)),
        h 1 (n + 2) le_rfl le_rfl (by omega) le_rfl]
  | m + 2, 1, h => by
      simp only [directedLastPassageTime_succ_one,
        directedLastPassageTime_congr_box (m + 1) 1 (fun i j hi1 him hj1 hjn ↦
          h i j hi1 (by omega) hj1 hjn),
        h (m + 2) 1 (by omega) le_rfl le_rfl le_rfl]
  | m + 2, n + 2, h => by
      simp only [directedLastPassageTime_succ_succ,
        directedLastPassageTime_congr_box (m + 1) (n + 2) (fun i j hi1 him hj1 hjn ↦
          h i j hi1 (by omega) hj1 hjn),
        directedLastPassageTime_congr_box (m + 2) (n + 1) (fun i j hi1 him hj1 hjn ↦
          h i j hi1 him hj1 (by omega)),
        h (m + 2) (n + 2) (by omega) le_rfl (by omega) le_rfl]

private lemma measurable_finGridLPP (m n : ℕ) : Measurable (finGridLPP m n) := by
  change Measurable fun w : Fin m × Fin n → ℝ ↦
    directedLastPassageTime
      (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ m then if hj : 1 ≤ j ∧ j ≤ n then
        w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) m n
  refine measurable_directedLastPassageTime (fun i j _ _ ↦ ?_) m n
  by_cases hi : 1 ≤ i ∧ i ≤ m
  · by_cases hj : 1 ≤ j ∧ j ≤ n
    · simp only [hi, hj]
      exact measurable_pi_apply ((⟨i - 1, by omega⟩ : Fin m), (⟨j - 1, by omega⟩ : Fin n))
    · simp only [hi, hj, ↓reduceDIte]; exact measurable_const
  · simp only [hi, ↓reduceDIte]; exact measurable_const

private lemma finGridLPP_eq_curry {m n : ℕ} (w : Fin m × Fin n → ℝ) :
    finGridLPP m n w =
      directedLastPassageTime
        (fun i j ↦ extendFinGrid (fun (r : Fin n) (c : Fin m) ↦ w (c, r))
          (i - 1) (j - 1)) m n := by
  refine directedLastPassageTime_congr_box m n fun i j hi him hj hjn ↦ ?_
  have hi1 : 1 ≤ i ∧ i ≤ m := ⟨hi, him⟩
  have hj1 : 1 ≤ j ∧ j ≤ n := ⟨hj, hjn⟩
  have hc : i - 1 < m := by omega
  have hr : j - 1 < n := by omega
  rw [extendFinGrid_of_lt _ hc hr]
  simp [hi1, hj1]

private lemma ae_nonneg_gridMeasure {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m n : ℕ) :
    ∀ᵐ x ∂gridMeasure θ m n,
      (∀ c : ℕ, 0 ≤ extendFin x.1 c) ∧
      (∀ r : ℕ, 0 ≤ extendFin x.2.1 r) ∧
      (∀ c r : ℕ, 0 ≤ extendFinGrid x.2.2 c r) := by
  have _ : IsProbabilityMeasure (expMeasure (1 - θ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hI : ∀ᵐ x ∂gridMeasure θ m n, ∀ c : Fin m, 0 ≤ x.1 c := by
    rw [ae_all_iff]; intro c
    have hmp : MeasurePreserving
        (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ x.1 c)
        (gridMeasure θ m n) (expMeasure (1 - θ)) :=
      (measurePreserving_eval (fun _ : Fin m ↦ expMeasure (1 - θ)) c).comp measurePreserving_fst
    filter_upwards [hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure (1 - θ))]
      with x hx using hx.le
  have hJ : ∀ᵐ x ∂gridMeasure θ m n, ∀ r : Fin n, 0 ≤ x.2.1 r := by
    rw [ae_all_iff]; intro r
    have hmp : MeasurePreserving
        (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ x.2.1 r)
        (gridMeasure θ m n) (expMeasure θ) :=
      (measurePreserving_eval (fun _ : Fin n ↦ expMeasure θ) r).comp
        (measurePreserving_fst.comp measurePreserving_snd)
    filter_upwards [hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure θ)]
      with x hx using hx.le
  have hW : ∀ᵐ x ∂gridMeasure θ m n, ∀ r : Fin n, ∀ c : Fin m, 0 ≤ x.2.2 r c := by
    rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro c
    have hmp : MeasurePreserving
        (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ x.2.2 r c)
        (gridMeasure θ m n) (expMeasure 1) :=
      (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) c).comp
        ((measurePreserving_eval
            (fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ expMeasure 1) r).comp
          (measurePreserving_snd.comp measurePreserving_snd))
    filter_upwards [hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)]
      with x hx using hx.le
  filter_upwards [hI, hJ, hW] with x hxI hxJ hxW
  refine ⟨fun c ↦ ?_, fun r ↦ ?_, fun c r ↦ ?_⟩
  · by_cases h : c < m
    · rw [extendFin_of_lt _ h]; exact hxI ⟨c, h⟩
    · rw [extendFin_of_ge _ (not_lt.mp h)]
  · by_cases h : r < n
    · rw [extendFin_of_lt _ h]; exact hxJ ⟨r, h⟩
    · rw [extendFin_of_ge _ (not_lt.mp h)]
  · by_cases hc : c < m
    · by_cases hr : r < n
      · rw [extendFinGrid_of_lt _ hc hr]; exact hxW ⟨r, hr⟩ ⟨c, hc⟩
      · rw [extendFinGrid_of_ge_right _ (not_lt.mp hr)]
    · rw [extendFinGrid_of_ge_left _ (not_lt.mp hc)]

/-- Lift any measurable predicate on `Fin n → Fin m → ℝ` from flat `Measure.pi` on
`Fin m × Fin n` to `gridMeasure θ m n`. -/
private lemma pi_preimage_curry_eq_gridMeasure {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m n : ℕ} {A : Set (Fin n → Fin m → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
        ((fun (w : Fin m × Fin n → ℝ) (r : Fin n) (c : Fin m) ↦ w (c, r)) ⁻¹' A) =
      gridMeasure θ m n {x | x.2.2 ∈ A} := by
  have _ : IsProbabilityMeasure (expMeasure (1 - θ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcur := measurePreserving_curry_pi m n (expMeasure 1)
  have hproj : MeasurePreserving
      (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ x.2.2)
      (gridMeasure θ m n)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ expMeasure 1) :=
    measurePreserving_snd.comp measurePreserving_snd
  rw [← Measure.map_apply hcur.measurable hA, hcur.map_eq, ← hproj.map_eq,
    Measure.map_apply hproj.measurable hA]
  rfl

/-- Optimal stationary parameter $\theta = \sqrt{n}/(\sqrt{m} + \sqrt{n})$ and exact mean/variance
identities for an $m \times n$ rectangular grid. -/
private lemma optimal_burke_params {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let sm : ℝ := Real.sqrt m
    let sn : ℝ := Real.sqrt n
    let L : ℝ := sm + sn
    let θ : ℝ := sn / L
    0 < sm ∧ 0 < sn ∧ 0 < L ∧ 0 < θ ∧ θ < 1 ∧ 1 - θ = sm / L ∧
      (m : ℝ) / (1 - θ) + (n : ℝ) / θ = L ^ 2 ∧
      (m : ℝ) / (1 - θ) ^ 2 + (n : ℝ) / θ ^ 2 = 2 * L ^ 2 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set sm : ℝ := Real.sqrt m
  set sn : ℝ := Real.sqrt n
  have hsm : 0 < sm := Real.sqrt_pos.mpr hm0
  have hsn : 0 < sn := Real.sqrt_pos.mpr hn0
  have hL : 0 < sm + sn := by positivity
  have h1mθ : 1 - sn / (sm + sn) = sm / (sm + sn) := by field_simp [hL.ne']; ring
  have hsm2 : (m : ℝ) = sm ^ 2 := (Real.sq_sqrt hm0.le).symm
  have hsn2 : (n : ℝ) = sn ^ 2 := (Real.sq_sqrt hn0.le).symm
  refine ⟨hsm, hsn, hL, by positivity,
    by linarith [show 0 < sm / (sm + sn) by positivity], h1mθ, ?_, ?_⟩
  · rw [h1mθ, hsm2, hsn2]; field_simp [hsm.ne', hsn.ne', hL.ne']
  · rw [h1mθ, hsm2, hsn2]; field_simp [hsm.ne', hsn.ne', hL.ne']; ring

/-- **Uniform Rost upper-tail bound** on finite exponential product grids: for all $m, n \ge 1$ and
$\delta > 0$,
$$\mathbb{P}\bigl(L(m, n) \ge (\sqrt{m} + \sqrt{n})^2 + \delta\bigr)
  \le \frac{8 (\sqrt{m} + \sqrt{n})^2}{\delta^2}.$$ -/
theorem expLPP_upper_tail_pi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
      {w | (Real.sqrt m + Real.sqrt n) ^ 2 + δ ≤ finGridLPP m n w} ≤
      ENNReal.ofReal (8 * (Real.sqrt m + Real.sqrt n) ^ 2 / δ ^ 2) := by
  obtain ⟨hsm, hsn, hL, hθ0, hθ1, h1mθ, hmean, hvar⟩ := optimal_burke_params hm hn
  set sm : ℝ := Real.sqrt m
  set sn : ℝ := Real.sqrt n
  set L : ℝ := sm + sn
  set θ : ℝ := sn / L
  let A : Set (Fin n → Fin m → ℝ) :=
    {W | L ^ 2 + δ ≤ directedLastPassageTime (fun i j ↦ extendFinGrid W (i - 1) (j - 1)) m n}
  have hA_m : MeasurableSet A :=
    measurableSet_le measurable_const
      (measurable_directedLastPassageTime (fun i j _ _ ↦ measurable_extendFinGrid m n _ _) m n)
  have hpre : {w : Fin m × Fin n → ℝ | L ^ 2 + δ ≤ finGridLPP m n w} =
      (fun (w : Fin m × Fin n → ℝ) (r : Fin n) (c : Fin m) ↦ w (c, r)) ⁻¹' A := by
    ext w; simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, finGridLPP_eq_curry]
  rw [hpre, pi_preimage_curry_eq_gridMeasure hθ0 hθ1 hA_m]
  have hae_sub : ∀ᵐ x ∂gridMeasure θ m n, x.2.2 ∈ A →
      δ ≤ |statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n -
        ((m : ℝ) / (1 - θ) + (n : ℝ) / θ)| := by
    filter_upwards [ae_nonneg_gridMeasure hθ0 hθ1 m n] with x ⟨hI, hJ, hW⟩ hxA
    have hle := directedLastPassageTime_le_statLPPRec hI hJ hW m n
    rw [hmean]
    have hge : L ^ 2 + δ ≤
        statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n :=
      hxA.trans hle
    exact (by linarith : δ ≤ _).trans (le_abs_self _)
  have hle_meas : gridMeasure θ m n {x | x.2.2 ∈ A} ≤
      gridMeasure θ m n {x | δ ≤ |statLPPRec (extendFin x.1) (extendFin x.2.1)
        (extendFinGrid x.2.2) m n - ((m : ℝ) / (1 - θ) + (n : ℝ) / θ)|} :=
    measure_mono_ae hae_sub
  refine hle_meas.trans ((statLPP_tail_bound hθ0 hθ1 hδ).trans_eq ?_)
  rw [hvar]; congr 1; ring

/-- Edge case of the Rost lower tail when one aspect ratio side is smaller than $(\eta / 8) L$. -/
private lemma expLPP_lower_tail_edge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hedge : Real.sqrt m ≤ (η / 8) * (Real.sqrt m + Real.sqrt n) ∨
      Real.sqrt n ≤ (η / 8) * (Real.sqrt m + Real.sqrt n)) :
    (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
      {w | finGridLPP m n w ≤ (1 - η) * (Real.sqrt m + Real.sqrt n) ^ 2} ≤
      ENNReal.ofReal (4 / (η ^ 2 * (Real.sqrt m + Real.sqrt n) ^ 2)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set L : ℝ := Real.sqrt m + Real.sqrt n
  have hL : 0 < L := by positivity
  have hae_w : ∀ᵐ w ∂(Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1),
      ∀ p : Fin m × Fin n, 0 ≤ w p := by
    rw [ae_all_iff]; intro p
    filter_upwards [(measurePreserving_eval (fun _ : Fin m × Fin n ↦ expMeasure 1)
      p).quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)] with w hw using hw.le
  rcases hedge with hm_small | hn_small
  · have hsn_ge : (1 - η / 8) * L ≤ Real.sqrt n := by linarith
    have hn_ge : (1 - η / 4) * L ^ 2 ≤ (n : ℝ) := by
      have h1 : ((1 - η / 8) * L) ^ 2 ≤ Real.sqrt n ^ 2 :=
        sq_le_sq' (by nlinarith) hsn_ge
      rw [Real.sq_sqrt hn0.le] at h1
      have h2 : ((1 - η / 8) * L) ^ 2 = (1 - η / 4) * L ^ 2 + (η / 8 * L) ^ 2 := by ring
      nlinarith [sq_nonneg (η / 8 * L)]
    have hn_le : (n : ℝ) ≤ L ^ 2 := by
      have h1 : Real.sqrt n ^ 2 ≤ L ^ 2 :=
        sq_le_sq' (by nlinarith [Real.sqrt_nonneg m, Real.sqrt_nonneg n]) (by
          linarith [Real.sqrt_nonneg m])
      rwa [Real.sq_sqrt hn0.le] at h1
    let e : Fin n ↪ Fin m × Fin n := ⟨fun r ↦ (⟨0, hm⟩, r), fun a b hab ↦ by
      simpa using congrArg Prod.snd hab⟩
    have hmp := measurePreserving_pi_precomp_emb (expMeasure 1) e
    let S : Set (Fin n → ℝ) := {u | (η / 2) * L ^ 2 ≤ |(∑ r : Fin n, u r) - (n : ℝ) / 1|}
    have hS_m : MeasurableSet S :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r).sub measurable_const))
    have hae_sub : ({w : Fin m × Fin n → ℝ | finGridLPP m n w ≤ (1 - η) * L ^ 2} :
        Set (Fin m × Fin n → ℝ)) ≤ᵐ[Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1]
        (fun w r ↦ w (e r)) ⁻¹' S := by
      filter_upwards [hae_w] with w hw hle
      have hWnn : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
          0 ≤ (if hi : 1 ≤ i ∧ i ≤ m then if hj : 1 ≤ j ∧ j ≤ n then
            w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) := fun i j _ _ ↦ by
        split_ifs <;> [exact hw _; exact le_rfl; exact le_rfl]
      have hcol_le : directedLastPassageTime (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ m then
          if hj : 1 ≤ j ∧ j ≤ n then w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) 1 n ≤
          finGridLPP m n w := directedLastPassageTime_mono hWnn hm le_rfl
      have he : ∀ r : Fin n, e r = (⟨0, hm⟩, r) := fun _ ↦ rfl
      have hcol_eq : directedLastPassageTime (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ m then
          if hj : 1 ≤ j ∧ j ≤ n then w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) 1 n =
          ∑ r : Fin n, w (e r) := by
        have hsum_k : ∀ k ≤ n, directedLastPassageTime (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ m then
            if hj : 1 ≤ j ∧ j ≤ n then w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) 1 k =
            ∑ r ∈ range k, if hr : r < n then w (e ⟨r, hr⟩) else 0 := fun k hk ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
              rcases k with _ | k
              · rw [directedLastPassageTime_one_one, Finset.sum_range_one]
                have h1m : 1 ≤ 1 ∧ 1 ≤ m := ⟨le_rfl, hm⟩
                have h1n : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, hn⟩
                have h0n : 0 < n := by omega
                simp [h1m, h1n, h0n, he]
              · rw [directedLastPassageTime_one_succ, ih (by omega),
                  Finset.sum_range_succ (n := k + 1)]
                have h1m : 1 ≤ 1 ∧ 1 ≤ m := ⟨le_rfl, hm⟩
                have hkn : 1 ≤ k + 2 ∧ k + 2 ≤ n := ⟨by omega, hk⟩
                have hk1 : k + 1 < n := by omega
                simp [h1m, hkn, hk1, he]
        rw [hsum_k n le_rfl, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]
      rw [hcol_eq] at hcol_le
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, div_one] at hle ⊢
      have hdiff : (η / 2) * L ^ 2 ≤ (n : ℝ) - ∑ r : Fin n, w (e r) := by nlinarith
      exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hbound := (measure_mono_ae hae_sub).trans_eq
      (by rw [← Measure.map_apply hmp.measurable hS_m, hmp.map_eq])
    refine hbound.trans ((exp_sum_tail_bound zero_lt_one (by positivity)).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_pow, one_mul]
    have hd : (0 : ℝ) < (η / 2 * L ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith
  · have hsm_ge : (1 - η / 8) * L ≤ Real.sqrt m := by linarith
    have hm_ge : (1 - η / 4) * L ^ 2 ≤ (m : ℝ) := by
      have h1 : ((1 - η / 8) * L) ^ 2 ≤ Real.sqrt m ^ 2 :=
        sq_le_sq' (by nlinarith) hsm_ge
      rw [Real.sq_sqrt hm0.le] at h1
      have h2 : ((1 - η / 8) * L) ^ 2 = (1 - η / 4) * L ^ 2 + (η / 8 * L) ^ 2 := by ring
      nlinarith [sq_nonneg (η / 8 * L)]
    have hm_le : (m : ℝ) ≤ L ^ 2 := by
      have h1 : Real.sqrt m ^ 2 ≤ L ^ 2 :=
        sq_le_sq' (by nlinarith [Real.sqrt_nonneg m, Real.sqrt_nonneg n]) (by
          linarith [Real.sqrt_nonneg n])
      rwa [Real.sq_sqrt hm0.le] at h1
    let e : Fin m ↪ Fin m × Fin n := ⟨fun c ↦ (c, ⟨0, hn⟩), fun a b hab ↦ by
      simpa using congrArg Prod.fst hab⟩
    have hmp := measurePreserving_pi_precomp_emb (expMeasure 1) e
    let S : Set (Fin m → ℝ) := {u | (η / 2) * L ^ 2 ≤ |(∑ c : Fin m, u c) - (m : ℝ) / 1|}
    have hS_m : MeasurableSet S :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun c _ ↦ measurable_pi_apply c).sub measurable_const))
    have hae_sub : ({w : Fin m × Fin n → ℝ | finGridLPP m n w ≤ (1 - η) * L ^ 2} :
        Set (Fin m × Fin n → ℝ)) ≤ᵐ[Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1]
        (fun w c ↦ w (e c)) ⁻¹' S := by
      filter_upwards [hae_w] with w hw hle
      have hWnn : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
          0 ≤ (if hi : 1 ≤ i ∧ i ≤ m then if hj : 1 ≤ j ∧ j ≤ n then
            w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) := fun i j _ _ ↦ by
        split_ifs <;> [exact hw _; exact le_rfl; exact le_rfl]
      have hrow_le : directedLastPassageTime (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ m then
          if hj : 1 ≤ j ∧ j ≤ n then w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
          else 0 else 0) m 1 ≤
          finGridLPP m n w := directedLastPassageTime_mono hWnn le_rfl hn
      rw [directedLastPassageTime_one_right] at hrow_le
      have he : ∀ c : Fin m, e c = (c, ⟨0, hn⟩) := fun _ ↦ rfl
      have hrow_eq : (∑ k ∈ range m, if hi : 1 ≤ k + 1 ∧ k + 1 ≤ m then
          if hj : 1 ≤ 1 ∧ 1 ≤ n then w (⟨k + 1 - 1, by omega⟩, ⟨1 - 1, by omega⟩)
          else 0 else 0) =
          ∑ c : Fin m, w (e c) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hcm : 1 ≤ c.val + 1 ∧ c.val + 1 ≤ m := ⟨by omega, c.isLt⟩
        have h1n : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, hn⟩
        simp [hcm, h1n, he]
      rw [hrow_eq] at hrow_le
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, div_one] at hle ⊢
      have hdiff : (η / 2) * L ^ 2 ≤ (m : ℝ) - ∑ c : Fin m, w (e c) := by nlinarith
      exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hbound := (measure_mono_ae hae_sub).trans_eq
      (by rw [← Measure.map_apply hmp.measurable hS_m, hmp.map_eq])
    refine hbound.trans ((exp_sum_tail_bound zero_lt_one (by positivity)).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_pow, one_mul]
    have hd : (0 : ℝ) < (η / 2 * L ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith

/-- Discrete block energy gap for interior exit intervals in the Rost lower-tail proof. -/
private lemma rost_block_gap {m n b₁ b₂ K : ℕ} {η γ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ η ^ 4 / 262144)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsm_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt m)
    (hsn_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt n)
    (hK : 4 / γ ≤ (K : ℝ))
    (hL_big1 : 24 / γ ≤ Real.sqrt m + Real.sqrt n)
    (hL_big2 : 64 / (η * γ) ≤ (Real.sqrt m + Real.sqrt n) ^ 2)
    (hb_low : (η / 32) * (m : ℝ) ≤ (b₁ : ℝ))
    (hb_le : b₁ ≤ m)
    (hb_step : (b₂ : ℝ) - (b₁ : ℝ) ≤ (m : ℝ) / (K : ℝ) + 1) :
    (b₂ : ℝ) * (Real.sqrt m + Real.sqrt n) / Real.sqrt m +
        (Real.sqrt (m - b₁ + 1 : ℕ) + Real.sqrt n) ^ 2 ≤
      (Real.sqrt m + Real.sqrt n) ^ 2 - (γ / 2) * (Real.sqrt m + Real.sqrt n) ^ 2 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hsm, hsn, hL, -, -, -, -, -⟩ := optimal_burke_params hm hn
  set sm : ℝ := Real.sqrt m
  set sn : ℝ := Real.sqrt n
  set L : ℝ := sm + sn
  have hL_ge1 : 1 ≤ L := by
    have : 1 ≤ sm := by rw [Real.le_sqrt zero_le_one hm0.le]; norm_cast
    linarith
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  set u : ℝ := (b₁ : ℝ) / (m : ℝ)
  have hu_ge : η / 32 ≤ u := (le_div_iff₀ hm0).mpr hb_low
  have hu_le1 : u ≤ 1 := (div_le_one hm0).mpr (Nat.cast_le.mpr hb_le)
  have h1mu : 0 ≤ 1 - u := by linarith
  -- Exact continuum gap: L^2 - (u m L / sm + (sqrt((1-u)m) + sn)^2) = (1 - sqrt(1-u))^2 * sm * sn
  have hcont : L ^ 2 - (u * (m : ℝ) * L / sm + (Real.sqrt ((1 - u) * (m : ℝ)) + sn) ^ 2) =
      (1 - Real.sqrt (1 - u)) ^ 2 * (sm * sn) := by
    set q : ℝ := Real.sqrt (1 - u)
    have hq2 : q ^ 2 = 1 - u := Real.sq_sqrt h1mu
    have hsm2 : (m : ℝ) = sm ^ 2 := (Real.sq_sqrt hm0.le).symm
    have hsq : Real.sqrt ((1 - u) * (m : ℝ)) = q * sm :=
      Real.sqrt_mul h1mu (m : ℝ)
    have hu_eq : u = 1 - q ^ 2 := by linarith
    have hterm : u * (m : ℝ) * L / sm = (1 - q ^ 2) * sm * L := by
      rw [hsm2, hu_eq]; field_simp [hsm.ne']
    rw [hterm, hsq]
    dsimp only [L]
    ring
  have h1m_sq : (η / 64) ≤ 1 - Real.sqrt (1 - u) := by
    have hdenom : 1 + Real.sqrt (1 - u) ≤ 2 := by
      have : Real.sqrt (1 - u) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      linarith
    have hprod : (1 - Real.sqrt (1 - u)) * (1 + Real.sqrt (1 - u)) = u := by
      have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1mu
      nlinarith
    nlinarith [Real.sqrt_nonneg (1 - u)]
  have hgap_cont : γ * L ^ 2 ≤ (1 - Real.sqrt (1 - u)) ^ 2 * (sm * sn) := by
    have h1 : (η / 64) ^ 2 ≤ (1 - Real.sqrt (1 - u)) ^ 2 :=
      sq_le_sq' (by linarith) h1m_sq
    have h2 : (η / 8) ^ 2 * L ^ 2 ≤ sm * sn := by
      have hm_mul := mul_le_mul hsm_gt.le hsn_gt.le (by positivity) hsm.le
      calc (η / 8) ^ 2 * L ^ 2 = ((η / 8) * L) * ((η / 8) * L) := by ring
        _ ≤ sm * sn := hm_mul
    have h3 : (η / 64) ^ 2 * ((η / 8) ^ 2 * L ^ 2) ≤ (1 - Real.sqrt (1 - u)) ^ 2 * (sm * sn) :=
      mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
    have h4 : (η / 64) ^ 2 * ((η / 8) ^ 2 * L ^ 2) = (η ^ 4 / 262144) * L ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_right hγ_le (sq_nonneg L)).trans (h4 ▸ h3)
  -- Discrete error 1: (b₂ - b₁) * L / sm ≤ (γ / 4) * L^2 + (8 / η)
  have herr1 : ((b₂ : ℝ) - u * (m : ℝ)) * L / sm ≤ (γ / 4) * L ^ 2 + 8 / η := by
    have hum : u * (m : ℝ) = (b₁ : ℝ) := div_mul_cancel₀ _ hm0.ne'
    rw [hum]
    have h1 : ((b₂ : ℝ) - (b₁ : ℝ)) * L / sm ≤ ((m : ℝ) / (K : ℝ) + 1) * L / sm := by
      gcongr
    have h2 : (m : ℝ) / (K : ℝ) * L / sm ≤ (γ / 4) * L ^ 2 := by
      have hsm2 : (m : ℝ) = sm ^ 2 := (Real.sq_sqrt hm0.le).symm
      have heq : (m : ℝ) / (K : ℝ) * L / sm = sm * L / (K : ℝ) := by
        rw [hsm2]; field_simp [hsm.ne', hKpos.ne']
      rw [heq, div_le_iff₀ hKpos]
      have hsmL : sm * L ≤ L ^ 2 := by
        calc sm * L ≤ L * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
          _ = L ^ 2 := (sq L).symm
      have hK' : 1 ≤ (γ / 4) * (K : ℝ) := by
        have h4 := (div_le_iff₀ hγ0).mp hK
        linarith
      calc sm * L ≤ L ^ 2 := hsmL
        _ = 1 * L ^ 2 := (one_mul _).symm
        _ ≤ ((γ / 4) * (K : ℝ)) * L ^ 2 := mul_le_mul_of_nonneg_right hK' (sq_nonneg L)
        _ = (γ / 4) * L ^ 2 * (K : ℝ) := by ring
    have h3 : L / sm ≤ 8 / η := by
      rw [div_le_div_iff₀ hsm hη0]; linarith
    have hsplit : ((m : ℝ) / (K : ℝ) + 1) * L / sm =
        (m : ℝ) / (K : ℝ) * L / sm + L / sm := by ring
    linarith
  -- Discrete error 2: (sqrt(m - b₁ + 1) + sn)^2 - (sqrt((1-u)m) + sn)^2 ≤ 3 L
  have herr2 : (Real.sqrt (m - b₁ + 1 : ℕ) + sn) ^ 2 -
      (Real.sqrt ((1 - u) * (m : ℝ)) + sn) ^ 2 ≤ 3 * L := by
    have hmb : ((m - b₁ : ℕ) : ℝ) = (1 - u) * (m : ℝ) := by
      rw [Nat.cast_sub hb_le]
      have hum : u * (m : ℝ) = (b₁ : ℝ) := div_mul_cancel₀ _ hm0.ne'
      linarith
    have hcast : ((m - b₁ + 1 : ℕ) : ℝ) = (1 - u) * (m : ℝ) + 1 := by
      push_cast; rw [hmb]
    set a := Real.sqrt ((1 - u) * (m : ℝ))
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = (1 - u) * (m : ℝ) := Real.sq_sqrt (by positivity)
    have hsqrt_le : Real.sqrt (m - b₁ + 1 : ℕ) ≤ a + 1 := by
      rw [hcast, Real.sqrt_le_left (by positivity)]
      have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
      linarith
    have ha_le_sm : a ≤ sm := by
      refine Real.sqrt_le_sqrt ?_
      have h1u : 1 - u ≤ 1 := by linarith [show 0 ≤ u by positivity]
      exact mul_le_of_le_one_left hm0.le h1u
    have hB_le : Real.sqrt (m - b₁ + 1 : ℕ) + sn ≤ (a + sn) + 1 := by linarith
    have hB_sq : (Real.sqrt (m - b₁ + 1 : ℕ) + sn) ^ 2 ≤ ((a + sn) + 1) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (m - b₁ + 1 : ℕ) + sn := by positivity
      exact sq_le_sq' (by linarith) hB_le
    have hexp : ((a + sn) + 1) ^ 2 - (a + sn) ^ 2 = 2 * (a + sn) + 1 := by ring
    linarith
  -- Bound 8 / η + 3 L ≤ (γ / 4) L^2
  have herr_small : 8 / η + 3 * L ≤ (γ / 4) * L ^ 2 := by
    have h1 : 8 / η ≤ (γ / 8) * L ^ 2 := by
      have := (div_le_iff₀ (by positivity : 0 < η * γ)).mp hL_big2
      rw [div_le_iff₀ hη0]; linarith
    have h2 : 3 * L ≤ (γ / 8) * L ^ 2 := by
      have h2' := (div_le_iff₀ hγ0).mp hL_big1
      have h3 : 3 ≤ (γ / 8) * L := by linarith
      calc 3 * L ≤ ((γ / 8) * L) * L := mul_le_mul_of_nonneg_right h3 hL.le
        _ = (γ / 8) * L ^ 2 := by ring
    linarith
  have hsplit_b2 : (b₂ : ℝ) * L / sm =
      u * (m : ℝ) * L / sm + ((b₂ : ℝ) - u * (m : ℝ)) * L / sm := by ring
  linarith

/-- Upper-tail bound for a shifted subgrid `m' × n'` inside `gridMeasure θ m n`. -/
private lemma gridMeasure_subgrid_upper_tail {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m n c₀ r₀ m' n' : ℕ} (hc₀ : c₀ + m' ≤ m) (hr₀ : r₀ + n' ≤ n)
    (hm' : 1 ≤ m') (hn' : 1 ≤ n') {δ : ℝ} (hδ : 0 < δ) :
    gridMeasure θ m n
      {x | (Real.sqrt m' + Real.sqrt n') ^ 2 + δ ≤
        directedLastPassageTime
          (fun i j ↦ extendFinGrid x.2.2 (c₀ + i - 1) (r₀ + j - 1)) m' n'} ≤
      ENNReal.ofReal (8 * (Real.sqrt m' + Real.sqrt n') ^ 2 / δ ^ 2) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let Aw : Set (Fin n → Fin m → ℝ) :=
    {W | (Real.sqrt m' + Real.sqrt n') ^ 2 + δ ≤
      directedLastPassageTime (fun i j ↦ extendFinGrid W (c₀ + i - 1) (r₀ + j - 1)) m' n'}
  have hAw_m : MeasurableSet Aw :=
    measurableSet_le measurable_const
      (measurable_directedLastPassageTime (fun i j _ _ ↦ measurable_extendFinGrid m n _ _) m' n')
  change gridMeasure θ m n {x | x.2.2 ∈ Aw} ≤ _
  rw [← pi_preimage_curry_eq_gridMeasure hθ0 hθ1 hAw_m]
  let e : Fin m' × Fin n' ↪ Fin m × Fin n :=
    ⟨fun p ↦ (⟨c₀ + p.1.val, by omega⟩, ⟨r₀ + p.2.val, by omega⟩), fun a b hab ↦ by
      rcases a with ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩; rcases b with ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
      ext <;> dsimp <;> omega⟩
  have hmp := measurePreserving_pi_precomp_emb (expMeasure 1) e
  let T : Set (Fin m' × Fin n' → ℝ) :=
    {u | (Real.sqrt m' + Real.sqrt n') ^ 2 + δ ≤ finGridLPP m' n' u}
  have hT_m : MeasurableSet T := measurableSet_le measurable_const (measurable_finGridLPP m' n')
  have hpre_eq : ((fun (w : Fin m × Fin n → ℝ) (r' : Fin n) (c : Fin m) ↦ w (c, r')) ⁻¹' Aw) =
      (fun (w : Fin m × Fin n → ℝ) (p : Fin m' × Fin n') ↦ w (e p)) ⁻¹' T := by
    ext w
    simp only [Aw, T, Set.mem_preimage, Set.mem_ofPred_eq, finGridLPP]
    have hcongr : directedLastPassageTime
        (fun i j ↦ extendFinGrid (fun (r' : Fin n) (c : Fin m) ↦ w (c, r'))
          (c₀ + i - 1) (r₀ + j - 1)) m' n' =
        directedLastPassageTime
          (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ m' then if hj : 1 ≤ j ∧ j ≤ n' then
            w (e (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)) else 0 else 0) m' n' := by
      refine directedLastPassageTime_congr_box m' n' fun i j hi him' hj hjn' ↦ ?_
      have hc : c₀ + i - 1 < m := by omega
      have hr' : r₀ + j - 1 < n := by omega
      have hind1 : c₀ + i - 1 = c₀ + (i - 1) := by omega
      have hind2 : r₀ + j - 1 = r₀ + (j - 1) := by omega
      rw [extendFinGrid_of_lt _ hc hr']
      have hi1 : 1 ≤ i ∧ i ≤ m' := ⟨hi, him'⟩
      have hj1 : 1 ≤ j ∧ j ≤ n' := ⟨hj, hjn'⟩
      rw [dite_eq_left hi1, dite_eq_left hj1]
      have he : ∀ p : Fin m' × Fin n', e p = (⟨c₀ + p.1.val, by omega⟩, ⟨r₀ + p.2.val, by omega⟩) :=
        fun _ ↦ rfl
      rw [he]
      congr 2 <;> ext <;> [exact hind1; exact hind2]
    rw [hcongr]
  rw [hpre_eq, ← Measure.map_apply hmp.measurable hT_m, hmp.map_eq]
  exact expLPP_upper_tail_pi hm' hn' hδ

private lemma block_step_le {m b₀ K : ℕ} (hK_pos : 0 < K) (_hb₀_le : b₀ ≤ m) (r : Fin K) :
    ((b₀ + (r.val + 1) * (m - b₀) / K : ℕ) : ℝ) -
        ((b₀ + r.val * (m - b₀) / K : ℕ) : ℝ) ≤ (m : ℝ) / (K : ℝ) + 1 := by
  have hdiv_step : (r.val + 1) * (m - b₀) / K ≤ r.val * (m - b₀) / K + (m - b₀) / K + 1 := by
    have h1 : (r.val + 1) * (m - b₀) = r.val * (m - b₀) + (m - b₀) := by ring
    rw [h1]
    have hmod := Nat.div_add_mod (r.val * (m - b₀)) K
    have hmod2 := Nat.div_add_mod (m - b₀) K
    have hlt1 := Nat.mod_lt (r.val * (m - b₀)) hK_pos
    have hlt2 := Nat.mod_lt (m - b₀) hK_pos
    have hsum_le : r.val * (m - b₀) + (m - b₀) <
        K * (r.val * (m - b₀) / K + (m - b₀) / K + 2) := by
      have : K * (r.val * (m - b₀) / K + (m - b₀) / K + 2) =
          K * (r.val * (m - b₀) / K) + K * ((m - b₀) / K) + 2 * K := by ring
      omega
    have := Nat.div_lt_of_lt_mul hsum_le
    omega
  have hle : b₀ + (r.val + 1) * (m - b₀) / K ≤ b₀ + r.val * (m - b₀) / K + (m - b₀) / K + 1 := by
    omega
  have hleR : ((b₀ + (r.val + 1) * (m - b₀) / K : ℕ) : ℝ) ≤
      ((b₀ + r.val * (m - b₀) / K : ℕ) : ℝ) + ((m - b₀) / K : ℕ) + 1 := by exact_mod_cast hle
  have hq : (((m - b₀) / K : ℕ) : ℝ) ≤ (m : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have : ((m - b₀) / K) * K ≤ m := (Nat.div_mul_le_self _ _).trans (Nat.sub_le m b₀)
    exact_mod_cast this
  linarith

private lemma exists_block_bracket {K : ℕ} {f : ℕ → ℕ} {b₀ m k : ℕ}
    (hf0 : f 0 = b₀) (hfK : f K = m) (hge : b₀ < k) (hle : k ≤ m) :
    ∃ r : Fin K, f r.val ≤ k ∧ k ≤ f (r.val + 1) := by
  have hex_nat : ∀ t ≤ K, b₀ < k → k ≤ f t → ∃ r < t, f r ≤ k ∧ k ≤ f (r + 1) := by
    intro t
    induction t with
    | zero => intro _ h1 h2; omega
    | succ t ih =>
        intro htK h1 h2
        by_cases hkt : k ≤ f t
        · obtain ⟨r, hr, ha, hb⟩ := ih (by omega) h1 hkt
          exact ⟨r, by omega, ha, hb⟩
        · exact ⟨t, Nat.lt_succ_self t, by omega, h2⟩
  obtain ⟨r, hrK, ha, hb⟩ := hex_nat K le_rfl hge (by rw [hfK]; exact hle)
  exact ⟨⟨r, hrK⟩, ha, hb⟩

private lemma interior_cover_col {η γ : ℝ} {K m n : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 < γ) (hγ_eta : γ ≤ η / 4)
    (hγ_pow : γ ≤ η ^ 4 / 262144) (hK_pos : 0 < K) (hK_ge : 4 / γ ≤ (K : ℝ))
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsm_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt m)
    (hsn_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt n)
    (hL_big1 : 24 / γ ≤ Real.sqrt m + Real.sqrt n)
    (hL_big2 : 64 / (η * γ) ≤ (Real.sqrt m + Real.sqrt n) ^ 2)
    (hm_32 : 32 / η ≤ (m : ℝ))
    {I : ℕ → ℝ} {W : ℕ → ℕ → ℝ} (hI : ∀ c, 0 ≤ I c) (hW : ∀ c r, 0 ≤ W c r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : directedLastPassageTime (fun i j ↦ W (i - 1) (j - 1)) m n ≤
      (1 - η) * (Real.sqrt m + Real.sqrt n) ^ 2)
    (hS : (Real.sqrt m + Real.sqrt n) ^ 2 - (γ / 4) * (Real.sqrt m + Real.sqrt n) ^ 2 ≤
      (∑ c ∈ range k, I c) +
        directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (m - k + 1) n) :
    let sm := Real.sqrt m
    let sn := Real.sqrt n
    let L := sm + sn
    let θ := sn / L
    let b₀ := Nat.floor ((η / 16) * (m : ℝ))
    let b := fun r ↦ b₀ + r * (m - b₀) / K
    (η / 2) * L ^ 2 ≤ |(∑ c ∈ range b₀, I c) - (b₀ : ℝ) / (1 - θ)| ∨
      ∃ r : Fin K,
        (γ / 8) * L ^ 2 ≤ |(∑ c ∈ range (b (r.val + 1)), I c) - (b (r.val + 1) : ℝ) / (1 - θ)| ∨
        (Real.sqrt (m - b r.val + 1 : ℕ) + sn) ^ 2 + (γ / 8) * L ^ 2 ≤
          directedLastPassageTime (fun i j ↦ W (b r.val - 1 + i - 1) (j - 1))
            (m - b r.val + 1) n := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hsm, hsn, hL, -, -, h1mθ, -, -⟩ := optimal_burke_params hm hn
  set sm : ℝ := Real.sqrt m
  set sn : ℝ := Real.sqrt n
  set L : ℝ := sm + sn
  set θ : ℝ := sn / L
  set b₀ : ℕ := Nat.floor ((η / 16) * (m : ℝ))
  let b : ℕ → ℕ := fun r ↦ b₀ + r * (m - b₀) / K
  have hb₀_pos : 1 ≤ b₀ := by
    have h2 : (2 : ℝ) ≤ (η / 16) * (m : ℝ) := by have := (div_le_iff₀ hη0).mp hm_32; linarith
    exact Nat.le_floor (by push_cast; linarith : ((1 : ℕ) : ℝ) ≤ (η / 16) * (m : ℝ))
  have hb₀_le : b₀ ≤ m := Nat.cast_le.mp
    ((Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left hm0.le (by linarith)))
  have hb₀_low : (η / 32) * (m : ℝ) ≤ (b₀ : ℝ) := by
    have h1 : (η / 16) * (m : ℝ) - 1 < (b₀ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (η / 16) * (m : ℝ) := by have := (div_le_iff₀ hη0).mp hm_32; linarith
    linarith
  have hb_end : b K = m := by dsimp only [b]; rw [Nat.mul_div_right _ hK_pos]; omega
  have hb_mono : Monotone b := fun i j hij ↦
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) b₀
  have hηL2 : 0 ≤ η * L ^ 2 := by positivity
  by_cases hkb0 : k ≤ b₀
  · left
    have hsum_le : (∑ c ∈ range k, I c) ≤ ∑ c ∈ range b₀, I c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkb0) fun c _ _ ↦ hI c
    have hshift_le : directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (m - k + 1) n ≤
        directedLastPassageTime (fun i j ↦ W (i - 1) (j - 1)) m n := by
      have h1 := directedLastPassageTime_shift_col_le (W := fun i j ↦ W (i - 1) (j - 1))
        (fun i j ↦ hW _ _) (k - 1) (show 1 ≤ m - k + 1 by omega) hn
      have heq : k - 1 + (m - k + 1) = m := by omega
      rw [heq] at h1; exact h1
    have hmean_b0 : (b₀ : ℝ) / (1 - θ) ≤ (η / 16) * L ^ 2 := by
      rw [h1mθ, div_div_eq_mul_div, div_le_iff₀ hsm]
      have hb0_le' : (b₀ : ℝ) ≤ (η / 16) * (m : ℝ) := Nat.floor_le (by positivity)
      have hsm2 : (m : ℝ) = sm ^ 2 := (Real.sq_sqrt hm0.le).symm
      have hsm_le_L : sm ≤ L := by linarith
      calc (b₀ : ℝ) * L ≤ ((η / 16) * (m : ℝ)) * L := mul_le_mul_of_nonneg_right hb0_le' hL.le
        _ = (η / 16) * (sm * L) * sm := by rw [hsm2]; ring
        _ ≤ (η / 16) * (L * L) * sm := by gcongr
        _ = (η / 16) * L ^ 2 * sm := by ring
    have hγL : (γ / 4) * L ^ 2 ≤ (η / 16) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
    have hdiff : (η / 2) * L ^ 2 ≤ (∑ c ∈ range b₀, I c) - (b₀ : ℝ) / (1 - θ) := by linarith
    exact hdiff.trans (le_abs_self _)
  · right
    obtain ⟨r, hr1, hr2⟩ :=
      exists_block_bracket (f := b) (show b 0 = b₀ by simp [b]) hb_end (by omega) hkm
    refine ⟨r, ?_⟩
    have hbr_le : b r.val ≤ m := (hb_mono (by omega : r.val ≤ K)).trans hb_end.le
    have hbr_ge1 : 1 ≤ b r.val := hb₀_pos.trans (Nat.le_add_right b₀ _)
    have hsum_le : (∑ c ∈ range k, I c) ≤ ∑ c ∈ range (b (r.val + 1)), I c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr2) fun c _ _ ↦ hI c
    have hshift_le : directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (m - k + 1) n ≤
        directedLastPassageTime (fun i j ↦ W (b r.val - 1 + i - 1) (j - 1))
          (m - b r.val + 1) n := by
      have h1 := directedLastPassageTime_shift_col_le
        (W := fun i j ↦ W (b r.val - 1 + i - 1) (j - 1))
        (fun i j ↦ hW _ _) (k - b r.val) (show 1 ≤ m - k + 1 by omega) hn
      have hcongr : directedLastPassageTime (fun i j ↦ W (k - 1 + i - 1) (j - 1)) (m - k + 1) n =
          directedLastPassageTime
            (fun i j ↦ W (b r.val - 1 + (k - b r.val + i) - 1) (j - 1)) (m - k + 1) n :=
        directedLastPassageTime_congr (fun i j hi _ ↦ by
          have heq : k - 1 + i - 1 = b r.val - 1 + (k - b r.val + i) - 1 := by omega
          rw [heq]) _ _
      have heq : k - b r.val + (m - k + 1) = m - b r.val + 1 := by omega
      rw [hcongr, ← heq]; exact h1
    have hbr_low : (η / 32) * (m : ℝ) ≤ (b r.val : ℝ) :=
      hb₀_low.trans (Nat.cast_le.mpr (Nat.le_add_right b₀ _))
    have hgap := rost_block_gap hη0 hη1 hγ0 hγ_pow hm hn hsm_gt hsn_gt hK_ge hL_big1 hL_big2
      hbr_low hbr_le (block_step_le hK_pos hb₀_le r)
    have hdiv_eq : (b (r.val + 1) : ℝ) / (1 - θ) = (b (r.val + 1) : ℝ) * L / sm := by
      rw [h1mθ, div_div_eq_mul_div]
    by_contra hnot
    push Not at hnot
    have hI_lt : (∑ c ∈ range (b (r.val + 1)), I c) <
        (b (r.val + 1) : ℝ) / (1 - θ) + (γ / 8) * L ^ 2 := by
      have := (abs_lt.mp hnot.1).2; linarith
    linarith

private lemma interior_cover_row {η γ : ℝ} {K m n : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 < γ) (hγ_eta : γ ≤ η / 4)
    (hγ_pow : γ ≤ η ^ 4 / 262144) (hK_pos : 0 < K) (hK_ge : 4 / γ ≤ (K : ℝ))
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsm_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt m)
    (hsn_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt n)
    (hL_big1 : 24 / γ ≤ Real.sqrt m + Real.sqrt n)
    (hL_big2 : 64 / (η * γ) ≤ (Real.sqrt m + Real.sqrt n) ^ 2)
    (hn_32 : 32 / η ≤ (n : ℝ))
    {J : ℕ → ℝ} {W : ℕ → ℕ → ℝ} (hJ : ∀ r, 0 ≤ J r) (hW : ∀ c r, 0 ≤ W c r)
    {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (hA : directedLastPassageTime (fun i j ↦ W (i - 1) (j - 1)) m n ≤
      (1 - η) * (Real.sqrt m + Real.sqrt n) ^ 2)
    (hS : (Real.sqrt m + Real.sqrt n) ^ 2 - (γ / 4) * (Real.sqrt m + Real.sqrt n) ^ 2 ≤
      (∑ r ∈ range l, J r) +
        directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) m (n - l + 1)) :
    let sm := Real.sqrt m
    let sn := Real.sqrt n
    let L := sm + sn
    let θ := sn / L
    let d₀ := Nat.floor ((η / 16) * (n : ℝ))
    let d := fun s ↦ d₀ + s * (n - d₀) / K
    (η / 2) * L ^ 2 ≤ |(∑ r ∈ range d₀, J r) - (d₀ : ℝ) / θ| ∨
      ∃ s : Fin K,
        (γ / 8) * L ^ 2 ≤ |(∑ r ∈ range (d (s.val + 1)), J r) - (d (s.val + 1) : ℝ) / θ| ∨
        (sm + Real.sqrt (n - d s.val + 1 : ℕ)) ^ 2 + (γ / 8) * L ^ 2 ≤
          directedLastPassageTime (fun i j ↦ W (i - 1) (d s.val - 1 + j - 1))
            m (n - d s.val + 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hsm, hsn, hL, -, -, -, -, -⟩ := optimal_burke_params hm hn
  set sm : ℝ := Real.sqrt m
  set sn : ℝ := Real.sqrt n
  set L : ℝ := sm + sn
  set θ : ℝ := sn / L
  set d₀ : ℕ := Nat.floor ((η / 16) * (n : ℝ))
  let d : ℕ → ℕ := fun s ↦ d₀ + s * (n - d₀) / K
  have hd₀_pos : 1 ≤ d₀ := by
    have h2 : (2 : ℝ) ≤ (η / 16) * (n : ℝ) := by have := (div_le_iff₀ hη0).mp hn_32; linarith
    exact Nat.le_floor (by push_cast; linarith : ((1 : ℕ) : ℝ) ≤ (η / 16) * (n : ℝ))
  have hd₀_le : d₀ ≤ n := Nat.cast_le.mp
    ((Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left hn0.le (by linarith)))
  have hd₀_low : (η / 32) * (n : ℝ) ≤ (d₀ : ℝ) := by
    have h1 : (η / 16) * (n : ℝ) - 1 < (d₀ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (η / 16) * (n : ℝ) := by have := (div_le_iff₀ hη0).mp hn_32; linarith
    linarith
  have hd_end : d K = n := by dsimp only [d]; rw [Nat.mul_div_right _ hK_pos]; omega
  have hd_mono : Monotone d := fun i j hij ↦
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) d₀
  have hηL2 : 0 ≤ η * L ^ 2 := by positivity
  by_cases hld0 : l ≤ d₀
  · left
    have hsum_le : (∑ r ∈ range l, J r) ≤ ∑ r ∈ range d₀, J r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hld0) fun r _ _ ↦ hJ r
    have hshift_le : directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) m (n - l + 1) ≤
        directedLastPassageTime (fun i j ↦ W (i - 1) (j - 1)) m n := by
      have h1 := directedLastPassageTime_shift_row_le (W := fun i j ↦ W (i - 1) (j - 1))
        (fun i j ↦ hW _ _) (l - 1) hm (show 1 ≤ n - l + 1 by omega)
      have heq : l - 1 + (n - l + 1) = n := by omega
      rw [heq] at h1; exact h1
    have hmean_d0 : (d₀ : ℝ) / θ ≤ (η / 16) * L ^ 2 := by
      dsimp only [θ]
      rw [div_div_eq_mul_div, div_le_iff₀ hsn]
      have hd0_le' : (d₀ : ℝ) ≤ (η / 16) * (n : ℝ) := Nat.floor_le (by positivity)
      have hsn2 : (n : ℝ) = sn ^ 2 := (Real.sq_sqrt hn0.le).symm
      have hsn_le_L : sn ≤ L := by linarith
      calc (d₀ : ℝ) * L ≤ ((η / 16) * (n : ℝ)) * L := mul_le_mul_of_nonneg_right hd0_le' hL.le
        _ = (η / 16) * (sn * L) * sn := by rw [hsn2]; ring
        _ ≤ (η / 16) * (L * L) * sn := by gcongr
        _ = (η / 16) * L ^ 2 * sn := by ring
    have hγL : (γ / 4) * L ^ 2 ≤ (η / 16) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
    have hdiff : (η / 2) * L ^ 2 ≤ (∑ r ∈ range d₀, J r) - (d₀ : ℝ) / θ := by linarith
    exact hdiff.trans (le_abs_self _)
  · right
    obtain ⟨s, hs1, hs2⟩ :=
      exists_block_bracket (f := d) (show d 0 = d₀ by simp [d]) hd_end (by omega) hln
    refine ⟨s, ?_⟩
    have hds_le : d s.val ≤ n := (hd_mono (by omega : s.val ≤ K)).trans hd_end.le
    have hds_ge1 : 1 ≤ d s.val := hd₀_pos.trans (Nat.le_add_right d₀ _)
    have hsum_le : (∑ r ∈ range l, J r) ≤ ∑ r ∈ range (d (s.val + 1)), J r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs2) fun r _ _ ↦ hJ r
    have hshift_le : directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) m (n - l + 1) ≤
        directedLastPassageTime (fun i j ↦ W (i - 1) (d s.val - 1 + j - 1))
          m (n - d s.val + 1) := by
      have h1 := directedLastPassageTime_shift_row_le
        (W := fun i j ↦ W (i - 1) (d s.val - 1 + j - 1))
        (fun i j ↦ hW _ _) (l - d s.val) hm (show 1 ≤ n - l + 1 by omega)
      have hcongr : directedLastPassageTime (fun i j ↦ W (i - 1) (l - 1 + j - 1)) m (n - l + 1) =
          directedLastPassageTime
            (fun i j ↦ W (i - 1) (d s.val - 1 + (l - d s.val + j) - 1)) m (n - l + 1) :=
        directedLastPassageTime_congr (fun i j _ hj ↦ by
          have heq : l - 1 + j - 1 = d s.val - 1 + (l - d s.val + j) - 1 := by omega
          rw [heq]) _ _
      have heq : l - d s.val + (n - l + 1) = n - d s.val + 1 := by omega
      rw [hcongr, ← heq]; exact h1
    have hds_low : (η / 32) * (n : ℝ) ≤ (d s.val : ℝ) :=
      hd₀_low.trans (Nat.cast_le.mpr (Nat.le_add_right d₀ _))
    have hgap := rost_block_gap hη0 hη1 hγ0 hγ_pow hn hm
      (by simpa [add_comm] using hsn_gt) (by simpa [add_comm] using hsm_gt)
      hK_ge (by simpa [add_comm] using hL_big1) (by simpa [add_comm] using hL_big2)
      hds_low hds_le (block_step_le hK_pos hd₀_le s)
    have hdiv_eq : (d (s.val + 1) : ℝ) / θ = (d (s.val + 1) : ℝ) * (sn + sm) / sn := by
      dsimp only [θ, L]; rw [div_div_eq_mul_div, add_comm sm sn]
    have hL_comm : sn + sm = L := add_comm _ _
    have hsq_comm : (Real.sqrt (n - d s.val + 1 : ℕ) + sm) ^ 2 =
        (sm + Real.sqrt (n - d s.val + 1 : ℕ)) ^ 2 := by ring
    rw [hL_comm, hsq_comm] at hgap
    rw [hL_comm] at hdiv_eq
    by_contra hnot
    push Not at hnot
    have hJ_lt : (∑ r ∈ range (d (s.val + 1)), J r) <
        (d (s.val + 1) : ℝ) / θ + (γ / 8) * L ^ 2 := by
      have := (abs_lt.mp hnot.1).2; linarith
    linarith

private lemma expLPP_lower_tail_interior {η γ : ℝ} {K m n : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 < γ) (hγ_eta : γ ≤ η / 4)
    (hγ_pow : γ ≤ η ^ 4 / 262144) (hK_pos : 0 < K) (hK_ge : 4 / γ ≤ (K : ℝ))
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsm_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt m)
    (hsn_gt : (η / 8) * (Real.sqrt m + Real.sqrt n) < Real.sqrt n)
    (hL_big1 : 24 / γ ≤ Real.sqrt m + Real.sqrt n)
    (hL_big2 : 64 / (η * γ) ≤ (Real.sqrt m + Real.sqrt n) ^ 2)
    (hm_32 : 32 / η ≤ (m : ℝ)) (hn_32 : 32 / η ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
      {w | finGridLPP m n w ≤ (1 - η) * (Real.sqrt m + Real.sqrt n) ^ 2} ≤
      ENNReal.ofReal ((128 / γ ^ 2 + 8 / η ^ 2 + (K : ℝ) * (1152 / γ ^ 2)) /
        (Real.sqrt m + Real.sqrt n) ^ 2) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hsm, hsn, hL, hθ0, hθ1, h1mθ, hmean, hvar⟩ := optimal_burke_params hm hn
  set sm : ℝ := Real.sqrt m
  set sn : ℝ := Real.sqrt n
  set L : ℝ := sm + sn
  set θ : ℝ := sn / L
  have _ : IsProbabilityMeasure (expMeasure (1 - θ)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ0
  set b₀ : ℕ := Nat.floor ((η / 16) * (m : ℝ))
  set d₀ : ℕ := Nat.floor ((η / 16) * (n : ℝ))
  have hb₀_pos : 1 ≤ b₀ := by
    have h2 : (2 : ℝ) ≤ (η / 16) * (m : ℝ) := by have := (div_le_iff₀ hη0).mp hm_32; linarith
    exact Nat.le_floor (by push_cast; linarith : ((1 : ℕ) : ℝ) ≤ (η / 16) * (m : ℝ))
  have hd₀_pos : 1 ≤ d₀ := by
    have h2 : (2 : ℝ) ≤ (η / 16) * (n : ℝ) := by have := (div_le_iff₀ hη0).mp hn_32; linarith
    exact Nat.le_floor (by push_cast; linarith : ((1 : ℕ) : ℝ) ≤ (η / 16) * (n : ℝ))
  have hb₀_le : b₀ ≤ m := Nat.cast_le.mp
    ((Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left hm0.le (by linarith)))
  have hd₀_le : d₀ ≤ n := Nat.cast_le.mp
    ((Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left hn0.le (by linarith)))
  let b : ℕ → ℕ := fun r ↦ b₀ + r * (m - b₀) / K
  let d : ℕ → ℕ := fun s ↦ d₀ + s * (n - d₀) / K
  have hb_end : b K = m := by dsimp only [b]; rw [Nat.mul_div_right _ hK_pos]; omega
  have hd_end : d K = n := by dsimp only [d]; rw [Nat.mul_div_right _ hK_pos]; omega
  have hb_mono : Monotone b := fun i j hij ↦
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) b₀
  have hd_mono : Monotone d := fun i j hij ↦
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)) d₀
  let A_low : Set (Fin n → Fin m → ℝ) :=
    {W | directedLastPassageTime (fun i j ↦ extendFinGrid W (i - 1) (j - 1)) m n ≤ (1 - η) * L ^ 2}
  have hA_low_m : MeasurableSet A_low :=
    measurableSet_le
      (measurable_directedLastPassageTime (fun i j _ _ ↦ measurable_extendFinGrid m n _ _) m n)
      measurable_const
  have hpre : {w : Fin m × Fin n → ℝ | finGridLPP m n w ≤ (1 - η) * L ^ 2} =
      (fun (w : Fin m × Fin n → ℝ) (r : Fin n) (c : Fin m) ↦ w (c, r)) ⁻¹' A_low := by
    ext w; simp only [A_low, Set.mem_preimage, Set.mem_ofPred_eq, finGridLPP_eq_curry]
  rw [hpre, pi_preimage_curry_eq_gridMeasure hθ0 hθ1 hA_low_m]
  let μ := gridMeasure θ m n
  let EvStat : Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) :=
    {x | (γ / 4) * L ^ 2 ≤ |statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n -
      ((m : ℝ) / (1 - θ) + (n : ℝ) / θ)|}
  let EvI₀ : Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) :=
    {x | (η / 2) * L ^ 2 ≤ |(∑ c ∈ range b₀, extendFin x.1 c) - (b₀ : ℝ) / (1 - θ)|}
  let EvJ₀ : Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) :=
    {x | (η / 2) * L ^ 2 ≤ |(∑ r ∈ range d₀, extendFin x.2.1 r) - (d₀ : ℝ) / θ|}
  let EvIr : Fin K → Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) := fun r ↦
    {x | (γ / 8) * L ^ 2 ≤ |(∑ c ∈ range (b (r.val + 1)), extendFin x.1 c) -
      (b (r.val + 1) : ℝ) / (1 - θ)|}
  let EvWr : Fin K → Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) := fun r ↦
    {x | (Real.sqrt (m - b r.val + 1 : ℕ) + sn) ^ 2 + (γ / 8) * L ^ 2 ≤
      directedLastPassageTime (fun i j ↦ extendFinGrid x.2.2 (b r.val - 1 + i - 1) (j - 1))
        (m - b r.val + 1) n}
  let EvJs : Fin K → Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) := fun s ↦
    {x | (γ / 8) * L ^ 2 ≤ |(∑ r ∈ range (d (s.val + 1)), extendFin x.2.1 r) -
      (d (s.val + 1) : ℝ) / θ|}
  let EvWs : Fin K → Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ)) := fun s ↦
    {x | (sm + Real.sqrt (n - d s.val + 1 : ℕ)) ^ 2 + (γ / 8) * L ^ 2 ≤
      directedLastPassageTime (fun i j ↦ extendFinGrid x.2.2 (i - 1) (d s.val - 1 + j - 1))
        m (n - d s.val + 1)}
  have hae_cover : ({x | x.2.2 ∈ A_low} :
      Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ))) ≤ᵐ[μ]
      EvStat ∪ EvI₀ ∪ EvJ₀ ∪
        (⋃ r : Fin K, EvIr r ∪ EvWr r) ∪ (⋃ s : Fin K, EvJs s ∪ EvWs s) := by
    filter_upwards [ae_nonneg_gridMeasure hθ0 hθ1 m n] with x ⟨hI, hJ, hW⟩ hxA
    by_cases hstat : x ∈ EvStat
    · exact Or.inl (Or.inl (Or.inl (Or.inl hstat)))
    simp only [EvStat, Set.mem_ofPred_eq, not_le, hmean] at hstat
    have hS_ge : L ^ 2 - (γ / 4) * L ^ 2 ≤
        statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n := by
      have := (abs_lt.mp hstat).1; linarith
    rcases exists_exit_statLPPRec (extendFin x.1) (extendFin x.2.1) (extendFinGrid x.2.2) m n hm hn
      with ⟨k, hk1, hkm, hk_le⟩ | ⟨l, hl1, hln, hl_le⟩
    · rcases interior_cover_col hη0 hη1 hγ0 hγ_eta hγ_pow hK_pos hK_ge hm hn hsm_gt hsn_gt
          hL_big1 hL_big2 hm_32 hI hW hk1 hkm hxA (hS_ge.trans hk_le) with h0 | ⟨r, hr⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr h0)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨r, hr⟩))
    · rcases interior_cover_row hη0 hη1 hγ0 hγ_eta hγ_pow hK_pos hK_ge hm hn hsm_gt hsn_gt
          hL_big1 hL_big2 hn_32 hJ hW hl1 hln hxA (hS_ge.trans hl_le) with h0 | ⟨s, hs⟩
      · exact Or.inl (Or.inl (Or.inr h0))
      · exact Or.inr (mem_iUnion.mpr ⟨s, hs⟩)
  have hm_stat : μ EvStat ≤ ENNReal.ofReal (128 / (γ ^ 2 * L ^ 2)) := by
    refine (statLPP_tail_bound hθ0 hθ1 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hvar]
    have heq : 4 / ((γ / 4) * L ^ 2) ^ 2 * (2 * L ^ 2) = 128 / (γ ^ 2 * L ^ 2) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith
  have hm_I_pref : ∀ {q : ℕ} (hq : q ≤ m) {δ' : ℝ} (hδ' : 0 < δ'),
      μ {x | δ' ≤ |(∑ c ∈ range q, extendFin x.1 c) - (q : ℝ) / (1 - θ)|} ≤
        ENNReal.ofReal (L ^ 2 / δ' ^ 2) := fun {q} hq {δ'} hδ' ↦ by
    let S : Set (Fin m → ℝ) := {I | δ' ≤ |(∑ c ∈ range q, extendFin I c) - (q : ℝ) / (1 - θ)|}
    have hS_m : MeasurableSet S := measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun c _ ↦ measurable_extendFin m c).sub measurable_const))
    have hmp : MeasurePreserving
        (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ x.1)
        μ (Measure.pi fun _ : Fin m ↦ expMeasure (1 - θ)) := measurePreserving_fst
    change μ ((fun x ↦ x.1) ⁻¹' S) ≤ _
    rw [← Measure.map_apply hmp.measurable hS_m, hmp.map_eq]
    refine (exp_prefix_sum_tail_bound hq (by linarith) hδ').trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_le : (q : ℝ) ≤ m := Nat.cast_le.mpr hq
    have h1 : (q : ℝ) / ((1 - θ) ^ 2 * δ' ^ 2) ≤ (m : ℝ) / ((1 - θ) ^ 2 * δ' ^ 2) := by gcongr
    have h2 : (m : ℝ) / ((1 - θ) ^ 2 * δ' ^ 2) = L ^ 2 / δ' ^ 2 := by
      rw [h1mθ]
      have hsm2 : (m : ℝ) = sm ^ 2 := (Real.sq_sqrt hm0.le).symm
      rw [hsm2, div_eq_div_iff (by positivity) (by positivity)]
      field_simp [hL.ne']
    linarith
  have hm_J_pref : ∀ {q : ℕ} (hq : q ≤ n) {δ' : ℝ} (hδ' : 0 < δ'),
      μ {x | δ' ≤ |(∑ r ∈ range q, extendFin x.2.1 r) - (q : ℝ) / θ|} ≤
        ENNReal.ofReal (L ^ 2 / δ' ^ 2) := fun {q} hq {δ'} hδ' ↦ by
    let S : Set (Fin n → ℝ) := {J | δ' ≤ |(∑ r ∈ range q, extendFin J r) - (q : ℝ) / θ|}
    have hS_m : MeasurableSet S := measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun r _ ↦ measurable_extendFin n r).sub measurable_const))
    have hmp : MeasurePreserving
        (fun x : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → Fin m → ℝ) ↦ x.2.1)
        μ (Measure.pi fun _ : Fin n ↦ expMeasure θ) :=
      measurePreserving_fst.comp measurePreserving_snd
    change μ ((fun x ↦ x.2.1) ⁻¹' S) ≤ _
    rw [← Measure.map_apply hmp.measurable hS_m, hmp.map_eq]
    refine (exp_prefix_sum_tail_bound hq hθ0 hδ').trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_le : (q : ℝ) ≤ n := Nat.cast_le.mpr hq
    have h1 : (q : ℝ) / (θ ^ 2 * δ' ^ 2) ≤ (n : ℝ) / (θ ^ 2 * δ' ^ 2) := by gcongr
    have h2 : (n : ℝ) / (θ ^ 2 * δ' ^ 2) = L ^ 2 / δ' ^ 2 := by
      have hsn2 : (n : ℝ) = sn ^ 2 := (Real.sq_sqrt hn0.le).symm
      dsimp only [θ]
      rw [hsn2, div_eq_div_iff (by positivity) (by positivity)]
      field_simp [hL.ne']
    linarith
  have hm_I₀ : μ EvI₀ ≤ ENNReal.ofReal (4 / (η ^ 2 * L ^ 2)) := by
    refine (hm_I_pref hb₀_le (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : L ^ 2 / ((η / 2) * L ^ 2) ^ 2 = 4 / (η ^ 2 * L ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith
  have hm_J₀ : μ EvJ₀ ≤ ENNReal.ofReal (4 / (η ^ 2 * L ^ 2)) := by
    refine (hm_J_pref hd₀_le (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : L ^ 2 / ((η / 2) * L ^ 2) ^ 2 = 4 / (η ^ 2 * L ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith
  have hm_Ir : ∀ r : Fin K, μ (EvIr r) ≤ ENNReal.ofReal (64 / (γ ^ 2 * L ^ 2)) := fun r ↦ by
    have hle : b (r.val + 1) ≤ m := (hb_mono r.isLt).trans hb_end.le
    refine (hm_I_pref hle (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : L ^ 2 / ((γ / 8) * L ^ 2) ^ 2 = 64 / (γ ^ 2 * L ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith
  have hm_Js : ∀ s : Fin K, μ (EvJs s) ≤ ENNReal.ofReal (64 / (γ ^ 2 * L ^ 2)) := fun s ↦ by
    have hle : d (s.val + 1) ≤ n := (hd_mono s.isLt).trans hd_end.le
    refine (hm_J_pref hle (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : L ^ 2 / ((γ / 8) * L ^ 2) ^ 2 = 64 / (γ ^ 2 * L ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith
  have hm_Wr : ∀ r : Fin K, μ (EvWr r) ≤ ENNReal.ofReal (512 / (γ ^ 2 * L ^ 2)) := fun r ↦ by
    have hbr_ge1 : 1 ≤ b r.val := hb₀_pos.trans (Nat.le_add_right b₀ _)
    have hbr_le : b r.val ≤ m := (hb_mono (by omega : r.val ≤ K)).trans hb_end.le
    set m' : ℕ := m - b r.val + 1
    have hsub := gridMeasure_subgrid_upper_tail hθ0 hθ1 (m := m) (n := n)
      (c₀ := b r.val - 1) (r₀ := 0) (m' := m') (n' := n) (by omega) (by omega) (by omega) hn
      (δ := (γ / 8) * L ^ 2) (by positivity)
    have hsub' : μ (EvWr r) ≤
        ENNReal.ofReal (8 * (Real.sqrt m' + sn) ^ 2 / ((γ / 8) * L ^ 2) ^ 2) := by
      simpa only [EvWr, zero_add] using hsub
    refine hsub'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hL'_le : Real.sqrt m' + sn ≤ L := by
      have : Real.sqrt m' ≤ sm := Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega : m' ≤ m))
      linarith
    have hL'_sq : (Real.sqrt m' + sn) ^ 2 ≤ L ^ 2 :=
      sq_le_sq' (by nlinarith [Real.sqrt_nonneg m']) hL'_le
    have h1 : 8 * (Real.sqrt m' + sn) ^ 2 / ((γ / 8) * L ^ 2) ^ 2 ≤
        8 * L ^ 2 / ((γ / 8) * L ^ 2) ^ 2 := by gcongr
    have h2 : 8 * L ^ 2 / ((γ / 8) * L ^ 2) ^ 2 = 512 / (γ ^ 2 * L ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith
  have hm_Ws : ∀ s : Fin K, μ (EvWs s) ≤ ENNReal.ofReal (512 / (γ ^ 2 * L ^ 2)) := fun s ↦ by
    have hds_ge1 : 1 ≤ d s.val := hd₀_pos.trans (Nat.le_add_right d₀ _)
    have hds_le : d s.val ≤ n := (hd_mono (by omega : s.val ≤ K)).trans hd_end.le
    set n' : ℕ := n - d s.val + 1
    have hsub := gridMeasure_subgrid_upper_tail hθ0 hθ1 (m := m) (n := n)
      (c₀ := 0) (r₀ := d s.val - 1) (m' := m) (n' := n') (by omega) (by omega) hm (by omega)
      (δ := (γ / 8) * L ^ 2) (by positivity)
    have hsub' : μ (EvWs s) ≤
        ENNReal.ofReal (8 * (sm + Real.sqrt n') ^ 2 / ((γ / 8) * L ^ 2) ^ 2) := by
      simpa only [EvWs, zero_add] using hsub
    refine hsub'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hL'_le : sm + Real.sqrt n' ≤ L := by
      have : Real.sqrt n' ≤ sn := Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega : n' ≤ n))
      linarith
    have hL'_sq : (sm + Real.sqrt n') ^ 2 ≤ L ^ 2 :=
      sq_le_sq' (by nlinarith [Real.sqrt_nonneg n']) hL'_le
    have h1 : 8 * (sm + Real.sqrt n') ^ 2 / ((γ / 8) * L ^ 2) ^ 2 ≤
        8 * L ^ 2 / ((γ / 8) * L ^ 2) ^ 2 := by gcongr
    have h2 : 8 * L ^ 2 / ((γ / 8) * L ^ 2) ^ 2 = 512 / (γ ^ 2 * L ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith
  have hsum_r : μ (⋃ r : Fin K, EvIr r ∪ EvWr r) ≤
      ENNReal.ofReal ((K : ℝ) * (576 / (γ ^ 2 * L ^ 2))) := by
    calc
      μ (⋃ r : Fin K, EvIr r ∪ EvWr r)
        ≤ ∑ r : Fin K, μ (EvIr r ∪ EvWr r) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ r : Fin K, (μ (EvIr r) + μ (EvWr r)) :=
          Finset.sum_le_sum fun r _ ↦ measure_union_le _ _
      _ ≤ ∑ _r : Fin K,
            (ENNReal.ofReal (64 / (γ ^ 2 * L ^ 2)) + ENNReal.ofReal (512 / (γ ^ 2 * L ^ 2))) :=
          Finset.sum_le_sum fun r _ ↦ add_le_add (hm_Ir r) (hm_Wr r)
      _ = ENNReal.ofReal ((K : ℝ) * (576 / (γ ^ 2 * L ^ 2))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
          congr 1; ring
  have hsum_s : μ (⋃ s : Fin K, EvJs s ∪ EvWs s) ≤
      ENNReal.ofReal ((K : ℝ) * (576 / (γ ^ 2 * L ^ 2))) := by
    calc
      μ (⋃ s : Fin K, EvJs s ∪ EvWs s)
        ≤ ∑ s : Fin K, μ (EvJs s ∪ EvWs s) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ s : Fin K, (μ (EvJs s) + μ (EvWs s)) :=
          Finset.sum_le_sum fun s _ ↦ measure_union_le _ _
      _ ≤ ∑ _s : Fin K,
            (ENNReal.ofReal (64 / (γ ^ 2 * L ^ 2)) + ENNReal.ofReal (512 / (γ ^ 2 * L ^ 2))) :=
          Finset.sum_le_sum fun s _ ↦ add_le_add (hm_Js s) (hm_Ws s)
      _ = ENNReal.ofReal ((K : ℝ) * (576 / (γ ^ 2 * L ^ 2))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
          congr 1; ring
  calc
    μ {x | x.2.2 ∈ A_low}
      ≤ μ (EvStat ∪ EvI₀ ∪ EvJ₀ ∪
          (⋃ r : Fin K, EvIr r ∪ EvWr r) ∪ (⋃ s : Fin K, EvJs s ∪ EvWs s)) :=
        measure_mono_ae hae_cover
    _ ≤ μ EvStat + μ EvI₀ + μ EvJ₀ +
          μ (⋃ r : Fin K, EvIr r ∪ EvWr r) + μ (⋃ s : Fin K, EvJs s ∪ EvWs s) := by
        calc
          _ ≤ μ (EvStat ∪ EvI₀ ∪ EvJ₀ ∪ (⋃ r : Fin K, EvIr r ∪ EvWr r)) +
                μ (⋃ s : Fin K, EvJs s ∪ EvWs s) := measure_union_le _ _
          _ ≤ μ (EvStat ∪ EvI₀ ∪ EvJ₀) + μ (⋃ r : Fin K, EvIr r ∪ EvWr r) +
                μ (⋃ s : Fin K, EvJs s ∪ EvWs s) := by
              have hu := measure_union_le (μ := μ) (EvStat ∪ EvI₀ ∪ EvJ₀)
                (⋃ r : Fin K, EvIr r ∪ EvWr r)
              gcongr
          _ ≤ μ (EvStat ∪ EvI₀) + μ EvJ₀ + μ (⋃ r : Fin K, EvIr r ∪ EvWr r) +
                μ (⋃ s : Fin K, EvJs s ∪ EvWs s) := by
              have hu := measure_union_le (μ := μ) (EvStat ∪ EvI₀) EvJ₀
              gcongr
          _ ≤ μ EvStat + μ EvI₀ + μ EvJ₀ + μ (⋃ r : Fin K, EvIr r ∪ EvWr r) +
                μ (⋃ s : Fin K, EvJs s ∪ EvWs s) := by
              have hu := measure_union_le (μ := μ) EvStat EvI₀
              gcongr
    _ ≤ ENNReal.ofReal (128 / (γ ^ 2 * L ^ 2)) + ENNReal.ofReal (4 / (η ^ 2 * L ^ 2)) +
          ENNReal.ofReal (4 / (η ^ 2 * L ^ 2)) +
          ENNReal.ofReal ((K : ℝ) * (576 / (γ ^ 2 * L ^ 2))) +
          ENNReal.ofReal ((K : ℝ) * (576 / (γ ^ 2 * L ^ 2))) :=
        add_le_add (add_le_add (add_le_add (add_le_add hm_stat hm_I₀) hm_J₀) hsum_r) hsum_s
    _ = ENNReal.ofReal ((128 / γ ^ 2 + 8 / η ^ 2 + (K : ℝ) * (1152 / γ ^ 2)) / L ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [← div_div]
        ring

/-- **Uniform Rost lower-tail bound** on finite exponential product grids: for every
$\eta \in (0, 1)$, there exists $C > 0$ such that for all $m, n \ge 1$,
$$\mathbb{P}\bigl(L(m, n) \le (1 - \eta) (\sqrt{m} + \sqrt{n})^2\bigr)
  \le \frac{C}{(\sqrt{m} + \sqrt{n})^2}.$$ -/
theorem expLPP_lower_tail_pi {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
        {w | finGridLPP m n w ≤ (1 - η) * (Real.sqrt m + Real.sqrt n) ^ 2} ≤
        ENNReal.ofReal (C / (Real.sqrt m + Real.sqrt n) ^ 2) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set γ : ℝ := min (η / 4) (η ^ 4 / 262144)
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_eta : γ ≤ η / 4 := min_le_left _ _
  have hγ_pow : γ ≤ η ^ 4 / 262144 := min_le_right _ _
  set K : ℕ := Nat.ceil (4 / γ) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 4 / γ ≤ (K : ℝ) := by
    have := Nat.le_ceil (4 / γ); dsimp only [K]; push_cast; linarith
  set M₀ : ℕ := Nat.ceil (max (32 / η) (max ((24 / γ) ^ 2) (64 / (η * γ)))) + 1
  have hM₀_ge : max (32 / η) (max ((24 / γ) ^ 2) (64 / (η * γ))) ≤ (M₀ : ℝ) := by
    have := Nat.le_ceil (max (32 / η) (max ((24 / γ) ^ 2) (64 / (η * γ))))
    dsimp only [M₀]; push_cast; linarith
  set C_int : ℝ := 128 / γ ^ 2 + 8 / η ^ 2 + (K : ℝ) * (1152 / γ ^ 2)
  set C_small : ℝ := (64 / η ^ 2) * (M₀ : ℝ)
  set C : ℝ := max (max (4 / η ^ 2) C_int) C_small
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 / η ^ 2)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun {m n} hm hn ↦ ?_⟩
  obtain ⟨hsm, hsn, hL, -, -, -, -, -⟩ := optimal_burke_params hm hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set sm : ℝ := Real.sqrt m
  set sn : ℝ := Real.sqrt n
  set L : ℝ := sm + sn
  by_cases hedge : sm ≤ (η / 8) * L ∨ sn ≤ (η / 8) * L
  · refine (expLPP_lower_tail_edge hm hn hη0 hη1 hedge).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 4 / (η ^ 2 * L ^ 2) = (4 / η ^ 2) / L ^ 2 := (div_div _ _ _).symm
    rw [h1]
    exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg L)
  push Not at hedge
  obtain ⟨hsm_gt, hsn_gt⟩ := hedge
  by_cases hsmall : m < M₀ ∨ n < M₀
  · have hL2_le : L ^ 2 ≤ C_small := by
      have hsq_bound : ∀ {s : ℝ}, (η / 8) * L < s → s ^ 2 ≤ (M₀ : ℝ) → L ^ 2 ≤ C_small := by
        intro s hs1 hs2
        have h1 : ((η / 8) * L) ^ 2 ≤ s ^ 2 := sq_le_sq' (by nlinarith) hs1.le
        have h2 : L ^ 2 * η ^ 2 ≤ 64 * (M₀ : ℝ) := by
          have h1' : L ^ 2 * η ^ 2 / 64 = ((η / 8) * L) ^ 2 := by ring
          linarith
        dsimp only [C_small]
        have h3 : L ^ 2 ≤ 64 * (M₀ : ℝ) / η ^ 2 := (le_div_iff₀ (sq_pos_of_pos hη0)).mpr h2
        linarith [show (64 / η ^ 2) * (M₀ : ℝ) = 64 * (M₀ : ℝ) / η ^ 2 by ring]
      rcases hsmall with hm_lt | hn_lt
      · exact hsq_bound hsm_gt (by rw [Real.sq_sqrt hm0.le]; exact Nat.cast_le.mpr hm_lt.le)
      · exact hsq_bound hsn_gt (by rw [Real.sq_sqrt hn0.le]; exact Nat.cast_le.mpr hn_lt.le)
    have h1 : (1 : ℝ) ≤ C / L ^ 2 := (le_div_iff₀ (sq_pos_of_pos hL)).mpr
      (by linarith [le_max_right (max (4 / η ^ 2) C_int) C_small])
    calc
      (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1) {w | finGridLPP m n w ≤ (1 - η) * L ^ 2}
        ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C / L ^ 2) := ENNReal.ofReal_le_ofReal h1
  push Not at hsmall
  obtain ⟨hm_big, hn_big⟩ := hsmall
  have hL_big1 : 24 / γ ≤ L := by
    have h1 : (24 / γ) ^ 2 ≤ (m : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans hM₀_ge)).trans (Nat.cast_le.mpr hm_big)
    have h2 : 24 / γ ≤ sm := (Real.le_sqrt (by positivity) hm0.le).mpr h1
    linarith
  have hL_big2 : 64 / (η * γ) ≤ L ^ 2 := by
    have h1 : 64 / (η * γ) ≤ (m : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM₀_ge)).trans (Nat.cast_le.mpr hm_big)
    have h2 : (m : ℝ) ≤ L ^ 2 := by
      have := sq_le_sq' (by linarith) (by linarith : sm ≤ L)
      rwa [Real.sq_sqrt hm0.le] at this
    linarith
  have hm_32 : 32 / η ≤ (m : ℝ) :=
    ((le_max_left _ _).trans hM₀_ge).trans (Nat.cast_le.mpr hm_big)
  have hn_32 : 32 / η ≤ (n : ℝ) :=
    ((le_max_left _ _).trans hM₀_ge).trans (Nat.cast_le.mpr hn_big)
  refine (expLPP_lower_tail_interior hη0 hη1 hγ0 hγ_eta hγ_pow hK_pos hK_ge hm hn hsm_gt hsn_gt
    hL_big1 hL_big2 hm_32 hn_32).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (sq_nonneg L)

/-- **Two-sided quantitative Rost LLN on finite exponential product grids**: for every
$\eta \in (0, 1)$, there exists $C > 0$ such that for all $m, n \ge 1$,
$$\mathbb{P}\Bigl(\bigl|L(m, n) - (\sqrt{m} + \sqrt{n})^2\bigr|
  \ge \eta(\sqrt{m} + \sqrt{n})^2\Bigr)
  \le \frac{C}{(\sqrt{m} + \sqrt{n})^2}.$$ -/
theorem expLPP_tail_bound_pi {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
        {w | η * (Real.sqrt m + Real.sqrt n) ^ 2 ≤
          |finGridLPP m n w - (Real.sqrt m + Real.sqrt n) ^ 2|} ≤
        ENNReal.ofReal (C / (Real.sqrt m + Real.sqrt n) ^ 2) := by
  obtain ⟨C₁, hC₁, hlow⟩ := expLPP_lower_tail_pi hη0 hη1
  refine ⟨C₁ + 8 / η ^ 2, by positivity, fun {m n} hm hn ↦ ?_⟩
  set L : ℝ := Real.sqrt m + Real.sqrt n
  have hL : 0 < L := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hsub : {w : Fin m × Fin n → ℝ | η * L ^ 2 ≤ |finGridLPP m n w - L ^ 2|} ⊆
      {w | L ^ 2 + η * L ^ 2 ≤ finGridLPP m n w} ∪ {w | finGridLPP m n w ≤ (1 - η) * L ^ 2} := by
    intro w hw
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hw ⊢
    rcases le_abs.mp hw with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc
    (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
        {w | η * L ^ 2 ≤ |finGridLPP m n w - L ^ 2|}
      ≤ (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
          ({w | L ^ 2 + η * L ^ 2 ≤ finGridLPP m n w} ∪
            {w | finGridLPP m n w ≤ (1 - η) * L ^ 2}) := measure_mono hsub
    _ ≤ (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
          {w | L ^ 2 + η * L ^ 2 ≤ finGridLPP m n w} +
        (Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1)
          {w | finGridLPP m n w ≤ (1 - η) * L ^ 2} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (8 * L ^ 2 / (η * L ^ 2) ^ 2) + ENNReal.ofReal (C₁ / L ^ 2) :=
        add_le_add (expLPP_upper_tail_pi hm hn (by positivity)) (hlow hm hn)
    _ = ENNReal.ofReal ((C₁ + 8 / η ^ 2) / L ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [hη0.ne', hL.ne']; ring

/-- **Two-sided quantitative Rost LLN for any i.i.d. $\mathrm{Exp}(1)$ weight array**: for every
$\eta \in (0, 1)$, there exists $C > 0$ such that for all probability spaces $(\Omega, \mu)$ with
i.i.d.\ $\mathrm{Exp}(1)$ weights $W$ and all $m, n \ge 1$,
$$\mu\Bigl(\bigl|L_W(m, n) - (\sqrt{m} + \sqrt{n})^2\bigr| \ge \eta(\sqrt{m} + \sqrt{n})^2\Bigr)
  \le \frac{C}{(\sqrt{m} + \sqrt{n})^2}.$$ -/
theorem IsIIDExpOneWeights.measureReal_abs_directedLastPassageTime_sub_ge_le
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      {W : Ω → ℕ → ℕ → ℝ}, IsIIDExpOneWeights μ W → ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      μ.real {ω | η * (Real.sqrt m + Real.sqrt n) ^ 2 ≤
        |directedLastPassageTime (W ω) m n - (Real.sqrt m + Real.sqrt n) ^ 2|} ≤
        C / (Real.sqrt m + Real.sqrt n) ^ 2 := by
  obtain ⟨C, hC, hpi⟩ := expLPP_tail_bound_pi hη0 hη1
  refine ⟨C, hC, fun {Ω} _ {μ} {W} hW {m n} hm hn ↦ ?_⟩
  have _ : IsProbabilityMeasure μ := hW.1
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let φ : Ω → Fin m × Fin n → ℝ := fun ω p ↦ W ω (p.1.val + 1) (p.2.val + 1)
  have hcoord_aem : ∀ p : Fin m × Fin n, AEMeasurable (fun ω ↦ φ ω p) μ := fun p ↦
    (hW.2.1 (p.1.val + 1) (p.2.val + 1) (Nat.succ_pos _) (Nat.succ_pos _)).aemeasurable
  have hind : iIndepFun (fun (p : Fin m × Fin n) (ω : Ω) ↦ φ ω p) μ := by
    let e : Fin m × Fin n → ℕ × ℕ := fun p ↦ (p.1.val, p.2.val)
    have he_inj : Function.Injective e := fun a b hab ↦ by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only [e, Prod.mk.injEq] at hab
      ext
      · exact hab.1
      · exact hab.2
    exact hW.2.2.precomp he_inj
  have hmap : μ.map φ = Measure.pi fun _ : Fin m × Fin n ↦ expMeasure 1 := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map hcoord_aem).mp hind
    have hlaw : (fun p : Fin m × Fin n ↦ μ.map fun ω ↦ φ ω p) =
        fun _ : Fin m × Fin n ↦ expMeasure 1 :=
      funext fun p ↦ (hW.2.1 (p.1.val + 1) (p.2.val + 1) (Nat.succ_pos _) (Nat.succ_pos _)).map_eq
    simpa [hlaw] using h1
  let S : Set (Fin m × Fin n → ℝ) :=
    {w | η * (Real.sqrt m + Real.sqrt n) ^ 2 ≤
      |finGridLPP m n w - (Real.sqrt m + Real.sqrt n) ^ 2|}
  have hS_m : MeasurableSet S :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_finGridLPP m n).sub measurable_const))
  have hpre : {ω | η * (Real.sqrt m + Real.sqrt n) ^ 2 ≤
      |directedLastPassageTime (W ω) m n - (Real.sqrt m + Real.sqrt n) ^ 2|} = φ ⁻¹' S := by
    ext ω
    have hcongr : directedLastPassageTime (W ω) m n = finGridLPP m n (φ ω) := by
      dsimp only [finGridLPP, φ]
      refine directedLastPassageTime_congr_box m n fun i j hi him hj hjn ↦ ?_
      have hi1 : 1 ≤ i ∧ i ≤ m := ⟨hi, him⟩
      have hj1 : 1 ≤ j ∧ j ≤ n := ⟨hj, hjn⟩
      rw [dite_eq_left hi1, dite_eq_left hj1]
      congr 1 <;> omega
    simp [S, hcongr]
  have hφ_aem : AEMeasurable φ μ := AEMeasurable.of_eval hcoord_aem
  have hmeas : μ {ω | η * (Real.sqrt m + Real.sqrt n) ^ 2 ≤
      |directedLastPassageTime (W ω) m n - (Real.sqrt m + Real.sqrt n) ^ 2|} ≤
      ENNReal.ofReal (C / (Real.sqrt m + Real.sqrt n) ^ 2) := by
    rw [hpre, ← Measure.map_apply_of_aemeasurable hφ_aem hS_m, hmap]
    exact hpi hm hn
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end RostLLN

end ProbabilityTheory
