module

public import PaperLib.Probability.RandomMatrixUniversality.BulkResolventProd
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalizedBlock
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalRelaxation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth-Capped Interior Block Resolvent Product Observable

Constructs the `C¹` smooth-capped interior block resolvent product observable `blockResProd`:
1. `smoothCap M`: a `C¹` cap matching `id` on `(-∞, M]`, bounded in `[0, (4/3) M]` on `[0, ∞)`,
   with derivative in `[0, 1]`.
2. `lorentzTerm`, `imResBlk`, `blockResProd`: the `C¹` interior block Stieltjes product at
   energy `E'` (with fixed density `ρ₀ = stdSemicircleDensity E₀`), satisfying the exact
   translation-derivative identity `∂_{E'} F = - ∑_{j ∈ I_in} ∂_{u_j} F`.
3. Uniform gradient and `∑_j |u_j - E'| * |∂_{u_j} F|` bounds on `rigidBlockBox`.
4. Step 1 truncation comparison between `bulkResolventProd` and `blockResProd` for both
   OU-evolved ensembles and `GOE(N)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. `C¹` smooth cap `smoothCap` -/

section SmoothCap

/-- Unit `C¹` cap function: `t` on `(-∞, 0]`, `t - t^2 + t^3 / 3` on `[0, 1]`, `1 / 3` on `[1, ∞)`.
-/
def unitCap (t : ℝ) : ℝ :=
  if t ≤ 0 then t else if t ≤ 1 then t - t ^ 2 + t ^ 3 / 3 else 1 / 3

theorem unitCap_def (t : ℝ) :
    unitCap t = if t ≤ 0 then t else if t ≤ 1 then t - t ^ 2 + t ^ 3 / 3 else 1 / 3 := (rfl)

/-- Derivative of `unitCap`. -/
def unitCapDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if t ≤ 1 then (1 - t) ^ 2 else 0

theorem unitCapDeriv_def (t : ℝ) :
    unitCapDeriv t = if t ≤ 0 then 1 else if t ≤ 1 then (1 - t) ^ 2 else 0 := (rfl)

private def unitCapMid (t : ℝ) : ℝ := t - t ^ 2 + t ^ 3 / 3

private lemma hasDerivAt_unitCapMid (t : ℝ) :
    HasDerivAt unitCapMid ((1 - t) ^ 2) t := by
  have h1 := hasDerivAt_id t
  have h2 := (hasDerivAt_id t).pow 2
  have h3 := ((hasDerivAt_id t).pow 3).div_const 3
  exact ((h1.sub h2).add h3).congr_deriv (by simp only [id_eq]; ring)

theorem unitCapDeriv_bounds (t : ℝ) : 0 ≤ unitCapDeriv t ∧ unitCapDeriv t ≤ 1 := by
  rw [unitCapDeriv_def]
  split_ifs with h1 h2
  · norm_num
  · have h0 : 0 < t := lt_of_not_ge h1
    exact ⟨sq_nonneg _, by nlinarith⟩
  · norm_num

private lemma unitCapDeriv_eq_clamp (t : ℝ) :
    unitCapDeriv t = (1 - min (max t 0) 1) ^ 2 := by
  rw [unitCapDeriv_def]
  split_ifs with h1 h2
  · simp [max_eq_right h1]
  · have h0 : 0 ≤ t := by linarith
    simp [max_eq_left h0, min_eq_left h2]
  · have h1' : 1 ≤ t := by linarith
    have h0' : 0 ≤ t := by linarith
    simp [max_eq_left h0', min_eq_right h1']

theorem continuous_unitCapDeriv : Continuous unitCapDeriv := by
  have heq : unitCapDeriv = fun t : ℝ ↦ (1 - min (max t 0) 1) ^ 2 :=
    funext unitCapDeriv_eq_clamp
  rw [heq]
  exact (continuous_const.sub ((continuous_id.max continuous_const).min continuous_const)).pow 2

theorem unitCap_eq_integral (t : ℝ) : unitCap t = ∫ s in (0 : ℝ)..t, unitCapDeriv s := by
  rw [unitCap_def]
  have hcont : Continuous unitCapDeriv := continuous_unitCapDeriv
  split_ifs with h1 h2
  · have hcongr : ∀ s ∈ uIcc t 0, unitCapDeriv s = 1 := fun s hs ↦ by
      rw [Set.uIcc_of_le h1] at hs
      rw [unitCapDeriv_def, ite_eq_left hs.2]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr hcongr]
    simp
  · have h0 : 0 ≤ t := by linarith
    have hcongr : ∀ s ∈ uIcc 0 t, unitCapDeriv s = (1 - s) ^ 2 := fun s hs ↦ by
      rw [Set.uIcc_of_le h0] at hs
      rw [unitCapDeriv_def]
      split_ifs with hs0 hs1
      · have : s = 0 := le_antisymm hs0 hs.1
        subst this; ring
      · rfl
      · exact absurd (hs.2.trans h2) hs1
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := unitCapMid) (f' := fun s ↦ (1 - s) ^ 2)
      (fun s _ ↦ hasDerivAt_unitCapMid s)
      (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 t)
    dsimp only [unitCapMid] at hftc
    linarith
  · have h1' : (1 : ℝ) ≤ t := by linarith
    have hsplit : ∫ s in (0 : ℝ)..t, unitCapDeriv s =
        (∫ s in (0 : ℝ)..1, unitCapDeriv s) + ∫ s in (1 : ℝ)..t, unitCapDeriv s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 t)).symm
    have h01 : ∀ s ∈ uIcc (0 : ℝ) 1, unitCapDeriv s = (1 - s) ^ 2 := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [unitCapDeriv_def]
      split_ifs with hs0 hs1
      · have : s = 0 := le_antisymm hs0 hs.1; subst this; ring
      · rfl
      · exact absurd hs.2 hs1
    have hInt01 : ∫ s in (0 : ℝ)..1, unitCapDeriv s = 1 / 3 := by
      rw [intervalIntegral.integral_congr h01]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := unitCapMid) (f' := fun s ↦ (1 - s) ^ 2)
        (fun s _ ↦ hasDerivAt_unitCapMid s)
        (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1)
      dsimp only [unitCapMid] at hftc
      linarith
    have h1t : ∀ᵐ s ∂volume, s ∈ Ioc 1 t → unitCapDeriv s = 0 := by
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [unitCapDeriv_def, ite_eq_right (by linarith [hs.1]), ite_eq_right (not_le.mpr hs.1)]
    have hInt1t : ∫ s in (1 : ℝ)..t, unitCapDeriv s = 0 := by
      rw [intervalIntegral.integral_of_le h1', setIntegral_congr_ae measurableSet_Ioc h1t]
      simp
    linarith

theorem hasDerivAt_unitCap (t : ℝ) : HasDerivAt unitCap (unitCapDeriv t) t := by
  have heq : unitCap = fun x ↦ ∫ s in (0 : ℝ)..x, unitCapDeriv s :=
    funext unitCap_eq_integral
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_unitCapDeriv.intervalIntegrable 0 t)
    (continuous_unitCapDeriv.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_unitCapDeriv.continuousAt

theorem unitCap_le_one_third (t : ℝ) : unitCap t ≤ 1 / 3 := by
  rw [unitCap_def]
  split_ifs with h1 h2
  · linarith
  · have hpos : 0 ≤ 1 - t := by linarith
    nlinarith [pow_nonneg hpos 3, show t - t ^ 2 + t ^ 3 / 3 = 1 / 3 - (1 - t) ^ 3 / 3 by ring]
  · exact le_rfl

theorem unitCap_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ unitCap t := by
  rw [unitCap_def]
  split_ifs with h1 h2
  · exact ht
  · have hle : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith [show t - t ^ 2 + t ^ 3 / 3 = 1 / 3 - (1 - t) ^ 3 / 3 by ring]
  · norm_num

/-- Global `C¹` cap at height `M > 0`: equals `y` on `(-∞, M]` and bounded by `(4/3) M`. -/
def smoothCap (M y : ℝ) : ℝ := M + M * unitCap ((y - M) / M)

theorem smoothCap_def (M y : ℝ) : smoothCap M y = M + M * unitCap ((y - M) / M) := (rfl)

/-- Derivative of `smoothCap M`. -/
def smoothCapDeriv (M y : ℝ) : ℝ := unitCapDeriv ((y - M) / M)

theorem smoothCapDeriv_def (M y : ℝ) :
    smoothCapDeriv M y = unitCapDeriv ((y - M) / M) := (rfl)

theorem smoothCap_eq_self {M y : ℝ} (hM : 0 < M) (hy : y ≤ M) : smoothCap M y = y := by
  rw [smoothCap_def, unitCap_def, ite_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le)]
  field_simp [hM.ne']; ring

theorem smoothCap_le {M : ℝ} (hM : 0 < M) (y : ℝ) : smoothCap M y ≤ (4 / 3) * M := by
  rw [smoothCap_def]
  have h1 := mul_le_mul_of_nonneg_left (unitCap_le_one_third ((y - M) / M)) hM.le
  linarith

theorem smoothCap_nonneg {M y : ℝ} (hM : 0 < M) (hy : 0 ≤ y) : 0 ≤ smoothCap M y := by
  by_cases hyM : y ≤ M
  · rwa [smoothCap_eq_self hM hyM]
  · rw [smoothCap_def]
    have ht : 0 ≤ (y - M) / M := div_nonneg (by linarith) hM.le
    have hu := unitCap_nonneg_of_nonneg ht
    nlinarith

theorem smoothCapDeriv_bounds (M y : ℝ) : 0 ≤ smoothCapDeriv M y ∧ smoothCapDeriv M y ≤ 1 :=
  unitCapDeriv_bounds ((y - M) / M)

theorem continuous_smoothCapDeriv {M : ℝ} : Continuous (smoothCapDeriv M) :=
  continuous_unitCapDeriv.comp ((continuous_id.sub continuous_const).div_const M)

theorem hasDerivAt_smoothCap {M : ℝ} (hM : M ≠ 0) (y : ℝ) :
    HasDerivAt (smoothCap M) (smoothCapDeriv M y) y := by
  have heq : smoothCap M = fun z ↦ M + M * unitCap ((z - M) / M) :=
    funext fun z ↦ smoothCap_def M z
  rw [heq, smoothCapDeriv_def]
  have hlin : HasDerivAt (fun z : ℝ ↦ (z - M) / M) M⁻¹ y := by
    simpa [one_div] using ((hasDerivAt_id' y).sub_const M).div_const M
  have hcomp := ((hasDerivAt_unitCap ((y - M) / M)).comp y hlin).const_mul M
  have hadd := hcomp.const_add M
  refine hadd.congr_deriv ?_
  field_simp [hM]

theorem continuous_smoothCap {M : ℝ} (hM : M ≠ 0) : Continuous (smoothCap M) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_smoothCap hM y).continuousAt

end SmoothCap

/-! ### 2. Interior block Lorentz resolvent product and exact derivatives -/

section BlockResDef

/-- Interior index set `[K/4, 3K/4]` inside `Fin K`. -/
def blkInSet (K : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun j : Fin K ↦ K ≤ 4 * j.val ∧ 4 * j.val ≤ 3 * K

theorem blkInSet_def (K : ℕ) :
    blkInSet K = Finset.univ.filter fun j : Fin K ↦ K ≤ 4 * j.val ∧ 4 * j.val ≤ 3 * K := (rfl)

@[simp] theorem mem_blkInSet {K : ℕ} (j : Fin K) :
    j ∈ blkInSet K ↔ K ≤ 4 * j.val ∧ 4 * j.val ≤ 3 * K := by
  simp [blkInSet_def]

/-- Single-eigenvalue microscopic Lorentzian kernel at energy `E'` with fixed density `ρ₀`. -/
def lorentzTerm (ρ₀ : ℝ) (N : ℕ) (x_val η E' t : ℝ) : ℝ :=
  ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (t - E')) ^ 2 + η ^ 2)

theorem lorentzTerm_def (ρ₀ : ℝ) (N : ℕ) (x_val η E' t : ℝ) :
    lorentzTerm ρ₀ N x_val η E' t =
      ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (t - E')) ^ 2 + η ^ 2) := (rfl)

/-- Derivative of `lorentzTerm` with respect to `t` (equal to `- ∂_{E'} lorentzTerm`). -/
def lorentzTermDeriv (ρ₀ : ℝ) (N : ℕ) (x_val η E' t : ℝ) : ℝ :=
  2 * (N : ℝ) * ρ₀ ^ 2 * η * (x_val - (N : ℝ) * ρ₀ * (t - E')) /
    ((x_val - (N : ℝ) * ρ₀ * (t - E')) ^ 2 + η ^ 2) ^ 2

theorem lorentzTermDeriv_def (ρ₀ : ℝ) (N : ℕ) (x_val η E' t : ℝ) :
    lorentzTermDeriv ρ₀ N x_val η E' t =
      2 * (N : ℝ) * ρ₀ ^ 2 * η * (x_val - (N : ℝ) * ρ₀ * (t - E')) /
        ((x_val - (N : ℝ) * ρ₀ * (t - E')) ^ 2 + η ^ 2) ^ 2 := (rfl)

theorem lorentzTerm_nonneg {ρ₀ η : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η)
    (N : ℕ) (x_val E' t : ℝ) : 0 ≤ lorentzTerm ρ₀ N x_val η E' t := by
  rw [lorentzTerm_def]; positivity

theorem lorentzTerm_le {ρ₀ η : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (N : ℕ) (x_val E' t : ℝ) : lorentzTerm ρ₀ N x_val η E' t ≤ ρ₀ / η := by
  rw [lorentzTerm_def]
  calc ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (t - E')) ^ 2 + η ^ 2)
      ≤ ρ₀ * η / η ^ 2 := div_le_div_of_nonneg_left (mul_nonneg hρ hη.le) (sq_pos_of_pos hη)
          (le_add_of_nonneg_left (sq_nonneg _))
    _ = ρ₀ / η := by field_simp [hη.ne']

theorem continuous_lorentzTerm (ρ₀ : ℝ) (N : ℕ) (x_val : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ lorentzTerm ρ₀ N x_val η p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ lorentzTerm ρ₀ N x_val η p.1 p.2) =
      fun p ↦ ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (p.2 - p.1)) ^ 2 + η ^ 2) :=
    funext fun p ↦ lorentzTerm_def ρ₀ N x_val η p.1 p.2
  rw [heq]
  refine continuous_const.div ?_ fun p ↦ by positivity
  exact ((continuous_const.sub (continuous_const.mul (continuous_snd.sub continuous_fst))).pow
    2).add continuous_const

theorem continuous_lorentzTermDeriv (ρ₀ : ℝ) (N : ℕ) (x_val : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ lorentzTermDeriv ρ₀ N x_val η p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ lorentzTermDeriv ρ₀ N x_val η p.1 p.2) =
      fun p ↦ 2 * (N : ℝ) * ρ₀ ^ 2 * η * (x_val - (N : ℝ) * ρ₀ * (p.2 - p.1)) /
        ((x_val - (N : ℝ) * ρ₀ * (p.2 - p.1)) ^ 2 + η ^ 2) ^ 2 :=
    funext fun p ↦ lorentzTermDeriv_def ρ₀ N x_val η p.1 p.2
  rw [heq]
  refine (continuous_const.mul (continuous_const.sub
    (continuous_const.mul (continuous_snd.sub continuous_fst)))).div ?_ fun p ↦ by positivity
  exact (((continuous_const.sub (continuous_const.mul (continuous_snd.sub continuous_fst))).pow
    2).add continuous_const).pow 2

theorem hasDerivAt_lorentzTerm_t (ρ₀ : ℝ) (N : ℕ) (x_val : ℝ) {η : ℝ} (hη : η ≠ 0)
    (E' t : ℝ) :
    HasDerivAt (fun s ↦ lorentzTerm ρ₀ N x_val η E' s) (lorentzTermDeriv ρ₀ N x_val η E' t) t := by
  have heq : (fun s ↦ lorentzTerm ρ₀ N x_val η E' s) =
      fun s ↦ ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (s - E')) ^ 2 + η ^ 2) :=
    funext fun s ↦ lorentzTerm_def ρ₀ N x_val η E' s
  rw [heq, lorentzTermDeriv_def]
  have hlin : HasDerivAt (fun s ↦ x_val - (N : ℝ) * ρ₀ * (s - E')) (-(N : ℝ) * ρ₀) t := by
    have h1 := ((hasDerivAt_id' t).sub_const E').const_mul ((N : ℝ) * ρ₀)
    exact ((hasDerivAt_const t x_val).fun_sub h1).congr_deriv (by ring)
  have hden : HasDerivAt (fun s ↦ (x_val - (N : ℝ) * ρ₀ * (s - E')) ^ 2 + η ^ 2)
      (2 * (x_val - (N : ℝ) * ρ₀ * (t - E')) * (-(N : ℝ) * ρ₀)) t := by
    simpa using ((hlin.pow 2).add_const (η ^ 2)).congr_deriv (by ring)
  have hden_ne : (x_val - (N : ℝ) * ρ₀ * (t - E')) ^ 2 + η ^ 2 ≠ 0 := by positivity
  exact ((hasDerivAt_const t (ρ₀ * η)).div hden hden_ne).congr_deriv (by ring)

theorem hasDerivAt_lorentzTerm_energy (ρ₀ : ℝ) (N : ℕ) (x_val : ℝ) {η : ℝ} (hη : η ≠ 0)
    (E' t : ℝ) :
    HasDerivAt (fun s ↦ lorentzTerm ρ₀ N x_val η s t)
      (-lorentzTermDeriv ρ₀ N x_val η E' t) E' := by
  have heq : (fun s ↦ lorentzTerm ρ₀ N x_val η s t) =
      (fun u ↦ lorentzTerm ρ₀ N x_val η E' u) ∘ (fun s : ℝ ↦ E' + t - s) := by
    funext s; simp only [Function.comp_apply, lorentzTerm_def]; ring_nf
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ E' + t - s) (-1) E' := by
    simpa using (hasDerivAt_const E' (E' + t)).fun_sub (hasDerivAt_id' E')
  have houter : HasDerivAt (fun u ↦ lorentzTerm ρ₀ N x_val η E' u)
      (lorentzTermDeriv ρ₀ N x_val η E' t) (E' + t - E') := by
    simpa [add_sub_cancel_left] using hasDerivAt_lorentzTerm_t ρ₀ N x_val hη E' t
  exact (houter.comp E' hlin).congr_deriv (by ring)

/-- Interior block Stieltjes imaginary part summed over `blkInSet K`. -/
def imResBlk (ρ₀ : ℝ) (N K : ℕ) (x_val η E' : ℝ) (u : Fin K → ℝ) : ℝ :=
  ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N x_val η E' (u j)

theorem imResBlk_def (ρ₀ : ℝ) (N K : ℕ) (x_val η E' : ℝ) (u : Fin K → ℝ) :
    imResBlk ρ₀ N K x_val η E' u =
      ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N x_val η E' (u j) := (rfl)

theorem imResBlk_nonneg {ρ₀ η : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η)
    (N K : ℕ) (x_val E' : ℝ) (u : Fin K → ℝ) : 0 ≤ imResBlk ρ₀ N K x_val η E' u :=
  Finset.sum_nonneg fun _ _ ↦ lorentzTerm_nonneg hρ hη N x_val E' _

theorem continuous_imResBlk (ρ₀ : ℝ) (N K : ℕ) (x_val : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun p : ℝ × (Fin K → ℝ) ↦ imResBlk ρ₀ N K x_val η p.1 p.2) := by
  have heq : (fun p : ℝ × (Fin K → ℝ) ↦ imResBlk ρ₀ N K x_val η p.1 p.2) =
      fun p ↦ ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N x_val η p.1 (p.2 j) :=
    funext fun p ↦ imResBlk_def ρ₀ N K x_val η p.1 p.2
  rw [heq]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (continuous_lorentzTerm ρ₀ N x_val hη).comp
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

/-- Smooth-capped `k`-point interior block resolvent product observable at energy `E'`. -/
def blockResProd (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ) (η M E' : ℝ) (u : Fin K → ℝ) : ℝ :=
  ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η E' u)

theorem blockResProd_def (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ) (η M E' : ℝ) (u : Fin K → ℝ) :
    blockResProd ρ₀ N K k x η M E' u =
      ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η E' u) := (rfl)

theorem blockResProd_nonneg {ρ₀ η M : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η) (hM : 0 < M)
    (N K k : ℕ) (x : Fin k → ℝ) (E' : ℝ) (u : Fin K → ℝ) :
    0 ≤ blockResProd ρ₀ N K k x η M E' u :=
  Finset.prod_nonneg fun r _ ↦ smoothCap_nonneg hM (imResBlk_nonneg hρ hη N K (x r) E' u)

theorem abs_blockResProd_le {ρ₀ η M : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 ≤ η) (hM : 0 < M)
    (N K k : ℕ) (x : Fin k → ℝ) (E' : ℝ) (u : Fin K → ℝ) :
    |blockResProd ρ₀ N K k x η M E' u| ≤ ((4 / 3) * M) ^ k := by
  rw [abs_of_nonneg (blockResProd_nonneg hρ hη hM N K k x E' u), blockResProd_def]
  calc ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η E' u)
      ≤ ∏ _r : Fin k, ((4 / 3) * M) :=
        Finset.prod_le_prod₀
          (fun r _ ↦ smoothCap_nonneg hM (imResBlk_nonneg hρ hη N K (x r) E' u))
          fun r _ ↦ smoothCap_le hM _
    _ = ((4 / 3) * M) ^ k := by simp

theorem continuous_blockResProd (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ)
    {η M : ℝ} (hη : η ≠ 0) (hM : M ≠ 0) :
    Continuous (fun p : ℝ × (Fin K → ℝ) ↦ blockResProd ρ₀ N K k x η M p.1 p.2) := by
  have heq : (fun p : ℝ × (Fin K → ℝ) ↦ blockResProd ρ₀ N K k x η M p.1 p.2) =
      fun p ↦ ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η p.1 p.2) :=
    funext fun p ↦ blockResProd_def ρ₀ N K k x η M p.1 p.2
  rw [heq]
  exact continuous_finsetProd _ fun r _ ↦
    (continuous_smoothCap hM).comp (continuous_imResBlk ρ₀ N K (x r) hη)

/-- Coordinatewise partial derivative `∂_{u_j} (blockResProd ... E' u)`. -/
def blockResProdDeriv (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ) (η M E' : ℝ)
    (j : Fin K) (u : Fin K → ℝ) : ℝ :=
  if j ∈ blkInSet K then
    ∑ r : Fin k,
      (∏ s ∈ Finset.univ.erase r, smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
        smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
        lorentzTermDeriv ρ₀ N (x r) η E' (u j)
  else 0

theorem blockResProdDeriv_def (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ) (η M E' : ℝ)
    (j : Fin K) (u : Fin K → ℝ) :
    blockResProdDeriv ρ₀ N K k x η M E' j u =
      if j ∈ blkInSet K then
        ∑ r : Fin k,
          (∏ s ∈ Finset.univ.erase r, smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
            smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
            lorentzTermDeriv ρ₀ N (x r) η E' (u j)
      else 0 := (rfl)

theorem continuous_blockResProdDeriv (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ)
    {η M : ℝ} (hη : η ≠ 0) (hM : M ≠ 0) (j : Fin K) :
    Continuous (fun p : ℝ × (Fin K → ℝ) ↦ blockResProdDeriv ρ₀ N K k x η M p.1 j p.2) := by
  have heq : (fun p : ℝ × (Fin K → ℝ) ↦ blockResProdDeriv ρ₀ N K k x η M p.1 j p.2) =
      fun p ↦ if j ∈ blkInSet K then
        ∑ r : Fin k,
          (∏ s ∈ Finset.univ.erase r, smoothCap M (imResBlk ρ₀ N K (x s) η p.1 p.2)) *
            smoothCapDeriv M (imResBlk ρ₀ N K (x r) η p.1 p.2) *
            lorentzTermDeriv ρ₀ N (x r) η p.1 (p.2 j)
      else 0 := funext fun p ↦ blockResProdDeriv_def ρ₀ N K k x η M p.1 j p.2
  rw [heq]
  by_cases hj : j ∈ blkInSet K
  · simp only [ite_eq_left hj]
    refine continuous_finsetSum _ fun r _ ↦ ?_
    refine ((continuous_finsetProd _ fun s _ ↦
      (continuous_smoothCap hM).comp (continuous_imResBlk ρ₀ N K (x s) hη)).mul
      (continuous_smoothCapDeriv.comp (continuous_imResBlk ρ₀ N K (x r) hη))).mul ?_
    exact (continuous_lorentzTermDeriv ρ₀ N (x r) hη).comp
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
  · simp only [ite_eq_right hj]; exact continuous_const

private lemma hasDerivAt_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [hasDerivAt_const]
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasDerivAt_finsetProd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i) t := by
  induction s using Finset.induction with
  | empty => simp [hasDerivAt_const]
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∏ j ∈ insert i s, f j x) = fun x ↦ f i x * ∏ j ∈ s, f j x :=
      funext fun x ↦ Finset.prod_insert hi
    rw [heq]
    have hmul := (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert hi, Finset.erase_insert hi, mul_comm (f' i), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
    have hins : (insert i s).erase j = insert i (s.erase j) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]; constructor
      · rintro ⟨hxj, rfl | hxs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hxs⟩
      · rintro (rfl | ⟨hxj, hxs⟩)
        · exact ⟨hne.symm, Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hxs⟩
    rw [hins, Finset.prod_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]
    ring

theorem hasDerivAt_imResBlk_coord (ρ₀ : ℝ) (N K : ℕ) (x_val : ℝ) {η : ℝ} (hη : η ≠ 0)
    (E' : ℝ) (u : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ imResBlk ρ₀ N K x_val η E' (Function.update u j t))
      (if j ∈ blkInSet K then lorentzTermDeriv ρ₀ N x_val η E' (u j) else 0) (u j) := by
  by_cases hj : j ∈ blkInSet K
  · simp only [ite_eq_left hj]
    have hsplit : (fun t : ℝ ↦ imResBlk ρ₀ N K x_val η E' (Function.update u j t)) =
        fun t ↦ lorentzTerm ρ₀ N x_val η E' t +
          ∑ i ∈ (blkInSet K).erase j, lorentzTerm ρ₀ N x_val η E' (u i) := by
      funext t
      rw [imResBlk_def, ← Finset.add_sum_erase _ _ hj, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsplit]
    exact (hasDerivAt_lorentzTerm_t ρ₀ N x_val hη E' (u j)).add_const _
  · simp only [ite_eq_right hj]
    have hconst : (fun t : ℝ ↦ imResBlk ρ₀ N K x_val η E' (Function.update u j t)) =
        fun _ ↦ imResBlk ρ₀ N K x_val η E' u := by
      funext t
      rw [imResBlk_def, imResBlk_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    rw [hconst]
    exact hasDerivAt_const _ _

theorem hasDerivAt_blockResProd_coord (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ)
    {η M : ℝ} (hη : η ≠ 0) (hM : M ≠ 0) (E' : ℝ) (u : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ blockResProd ρ₀ N K k x η M E' (Function.update u j t))
      (blockResProdDeriv ρ₀ N K k x η M E' j u) (u j) := by
  have heq : (fun t : ℝ ↦ blockResProd ρ₀ N K k x η M E' (Function.update u j t)) =
      fun t ↦ ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η E' (Function.update u j t)) :=
    funext fun t ↦ blockResProd_def ρ₀ N K k x η M E' (Function.update u j t)
  rw [heq]
  have hterm : ∀ r : Fin k, HasDerivAt
      (fun t : ℝ ↦ smoothCap M (imResBlk ρ₀ N K (x r) η E' (Function.update u j t)))
      (smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
        (if j ∈ blkInSet K then lorentzTermDeriv ρ₀ N (x r) η E' (u j) else 0)) (u j) := by
    intro r
    have h1 := hasDerivAt_imResBlk_coord ρ₀ N K (x r) hη E' u j
    have h2 : HasDerivAt (smoothCap M) (smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u))
        (imResBlk ρ₀ N K (x r) η E' (Function.update u j (u j))) := by
      rw [Function.update_eq_self]; exact hasDerivAt_smoothCap hM _
    change HasDerivAt (smoothCap M ∘
      fun t ↦ imResBlk ρ₀ N K (x r) η E' (Function.update u j t)) _ (u j)
    exact h2.comp (u j) h1
  have hprod := hasDerivAt_finsetProd Finset.univ fun r _ ↦ hterm r
  refine hprod.congr_deriv ?_
  rw [blockResProdDeriv_def]
  simp only [Function.update_eq_self]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
  · simp

theorem hasDerivAt_blockResProd_energy (ρ₀ : ℝ) (N K k : ℕ) (x : Fin k → ℝ)
    {η M : ℝ} (hη : η ≠ 0) (hM : M ≠ 0) (E' : ℝ) (u : Fin K → ℝ) :
    HasDerivAt (fun s : ℝ ↦ blockResProd ρ₀ N K k x η M s u)
      (- ∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u) E' := by
  have heq : (fun s : ℝ ↦ blockResProd ρ₀ N K k x η M s u) =
      fun s ↦ ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η s u) :=
    funext fun s ↦ blockResProd_def ρ₀ N K k x η M s u
  rw [heq]
  have him : ∀ r : Fin k, HasDerivAt (fun s : ℝ ↦ imResBlk ρ₀ N K (x r) η s u)
      (- ∑ j ∈ blkInSet K, lorentzTermDeriv ρ₀ N (x r) η E' (u j)) E' := by
    intro r
    have heq_im : (fun s : ℝ ↦ imResBlk ρ₀ N K (x r) η s u) =
        fun s ↦ ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N (x r) η s (u j) :=
      funext fun s ↦ imResBlk_def ρ₀ N K (x r) η s u
    rw [heq_im]
    exact (hasDerivAt_finsetSum (blkInSet K) fun j _ ↦
      hasDerivAt_lorentzTerm_energy ρ₀ N (x r) hη E' (u j)).congr_deriv
      (by rw [Finset.sum_neg_distrib])
  have hterm : ∀ r : Fin k, HasDerivAt
      (fun s : ℝ ↦ smoothCap M (imResBlk ρ₀ N K (x r) η s u))
      (smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
        (- ∑ j ∈ blkInSet K, lorentzTermDeriv ρ₀ N (x r) η E' (u j))) E' := fun r ↦ by
    change HasDerivAt (smoothCap M ∘ fun s ↦ imResBlk ρ₀ N K (x r) η s u) _ E'
    exact (hasDerivAt_smoothCap hM _).comp E' (him r)
  have hprod := hasDerivAt_finsetProd Finset.univ fun r _ ↦ hterm r
  refine hprod.congr_deriv ?_
  have hsum_j : ∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u =
      ∑ j ∈ blkInSet K, ∑ r : Fin k,
        (∏ s ∈ Finset.univ.erase r, smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
          smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
          lorentzTermDeriv ρ₀ N (x r) η E' (u j) := by
    simp_rw [blockResProdDeriv_def]
    rw [← Finset.sum_filter (p := fun j : Fin K ↦ j ∈ blkInSet K)]
    have hfilt : Finset.univ.filter (fun j : Fin K ↦ j ∈ blkInSet K) = blkInSet K := by
      ext j; simp
    rw [hfilt]
  rw [hsum_j, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

end BlockResDef

/-! ### 3. Uniform `imResBlk`, gradient, and moment bounds on `rigidBlockBox` -/

section UniformBounds

private lemma sum_inv_sq_Icc_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hm_pos : (0 : ℝ) < m := by linarith
    have hdiff : (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1) =
        1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
      field_simp [hm_pos.ne']; ring
    rw [hdiff]
    have hmul : (m : ℝ) * ((m : ℝ) + 1) ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ) / (m : ℝ) ^ 2 = 2 * (1 / (2 * (m : ℝ) ^ 2)) := by
          field_simp [hm_pos.ne']
      _ ≤ 2 * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact one_div_le_one_div_of_le (by positivity) hmul
  calc ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, 2 * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ m ∈ Finset.Ico 1 (M + 1),
          ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) := by
        have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [← Finset.mul_sum, hIcc]
    _ = 2 * ∑ m ∈ Finset.range M,
          ((1 : ℝ) / ((1 + m : ℕ) : ℝ) - (1 : ℝ) / ((1 + (m + 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine congrArg (2 * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
        push_cast; ring_nf
    _ = 2 * ((1 : ℝ) / ((1 + 0 : ℕ) : ℝ) - (1 : ℝ) / ((1 + M : ℕ) : ℝ)) := by
        rw [Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((1 + k : ℕ) : ℝ)) M]
    _ ≤ 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((1 + M : ℕ) : ℝ) := by positivity
        norm_num; linarith
    _ = 2 := by ring

private lemma fin_card_near_le (K : ℕ) (jstar : Fin K) (M₀ : ℕ) :
    (Finset.univ.filter fun j : Fin K ↦
      Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀).card ≤ 2 * M₀ + 1 := by
  let S := Finset.univ.filter fun j : Fin K ↦
    Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀
  let T : Finset ℤ := Finset.Icc ((jstar.val : ℤ) - M₀) ((jstar.val : ℤ) + M₀)
  have hinj : Set.InjOn (fun j : Fin K ↦ (j.val : ℤ)) S := fun a _ b _ hab ↦ by
    ext; exact Int.ofNat.inj hab
  have hmap : ∀ j ∈ S, (j.val : ℤ) ∈ T := fun j hj ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hle : |(j.val : ℤ) - (jstar.val : ℤ)| ≤ M₀ := by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hj
    rw [abs_sub_le_iff] at hle
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  calc S.card ≤ T.card := Finset.card_le_card_of_injOn (fun j ↦ (j.val : ℤ)) hmap hinj
    _ = ((jstar.val : ℤ) + M₀ + 1 - ((jstar.val : ℤ) - M₀)).toNat := Int.card_Icc _ _
    _ = 2 * M₀ + 1 := by
        rw [show (jstar.val : ℤ) + M₀ + 1 - ((jstar.val : ℤ) - M₀) = (2 * M₀ + 1 : ℕ) by
          push_cast; ring]
        exact Int.toNat_natCast _

private lemma sum_far_inv_sq_le (K : ℕ) (jstar : Fin K) (M₀ : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦
        M₀ < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ))),
      (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 ≤ 4 := by
  let S := Finset.univ.filter fun j : Fin K ↦
    M₀ < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ))
  let S₁ := S.filter fun j : Fin K ↦ jstar.val < j.val
  let S₂ := S.filter fun j : Fin K ↦ j.val < jstar.val
  have heq_union : S = S₁ ∪ S₂ := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hne : j.val ≠ jstar.val := by
        intro heq; rw [heq, sub_self, Int.natAbs_zero] at hj'; exact Nat.not_lt_zero M₀ hj'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hj, hlt⟩
      · exact Or.inl ⟨hj, hgt⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    omega
  have hle_union :
      ∑ j ∈ S, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 =
        (∑ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2) +
          ∑ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 := by
    rw [heq_union, Finset.sum_union hdisj]
  have h1 : ∑ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun j : Fin K ↦ j.val - jstar.val) S₁ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      ext; omega
    have hmap : ∀ j ∈ S₁, j.val - jstar.val ∈ Finset.Icc 1 K := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hterm : ∀ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 =
        (1 : ℝ) / ((j.val - jstar.val : ℕ) : ℝ) ^ 2 := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rw [Nat.cast_sub hj'.le]
    calc ∑ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2
        = ∑ j ∈ S₁, (1 : ℝ) / ((j.val - jstar.val : ℕ) : ℝ) ^ 2 := Finset.sum_congr rfl hterm
      _ = ∑ m ∈ S₁.image (fun j : Fin K ↦ j.val - jstar.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            fun _ _ _ ↦ by positivity
      _ ≤ 2 := sum_inv_sq_Icc_le K
  have h2 : ∑ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun j : Fin K ↦ jstar.val - j.val) S₂ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      ext; omega
    have hmap : ∀ j ∈ S₂, jstar.val - j.val ∈ Finset.Icc 1 K := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hterm : ∀ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 =
        (1 : ℝ) / ((jstar.val - j.val : ℕ) : ℝ) ^ 2 := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rw [Nat.cast_sub hj'.le, show ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 =
        ((jstar.val : ℝ) - (j.val : ℝ)) ^ 2 by ring]
    calc ∑ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2
        = ∑ j ∈ S₂, (1 : ℝ) / ((jstar.val - j.val : ℕ) : ℝ) ^ 2 := Finset.sum_congr rfl hterm
      _ = ∑ m ∈ S₂.image (fun j : Fin K ↦ jstar.val - j.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            fun _ _ _ ↦ by positivity
      _ ≤ 2 := sum_inv_sq_Icc_le K
  linarith

private lemma rigidBlockBox_far_sq_ge {N a K : ℕ} (hN : 1 ≤ N) (h : a + K ≤ N)
    {ρ₀ Δ₀ : ℝ} (hρ : 0 < ρ₀) (hΔ : 0 < Δ₀) (x_val E' : ℝ)
    (jstar : Fin K)
    (hjstar : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx h jstar) - (E' + x_val / ((N : ℝ) * ρ₀))| ≤
        |classicalIncLoc N (blockIdx h j) - (E' + x_val / ((N : ℝ) * ρ₀))|)
    {u : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K h Δ₀)
    {j : Fin K}
    (hfar : Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ))) :
    (1 / 2 : ℝ) * ρ₀ ^ 2 * ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 ≤
      (x_val - (N : ℝ) * ρ₀ * (u j - E')) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let T : ℝ := E' + x_val / ((N : ℝ) * ρ₀)
  let γ : Fin K → ℝ := fun i ↦ classicalIncLoc N (blockIdx h i)
  let m : ℕ := Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ))
  have hm_int : (m : ℤ) = |(j.val : ℤ) - (jstar.val : ℤ)| := Int.natCast_natAbs _
  have hm_real : (m : ℝ) = |(j.val : ℝ) - (jstar.val : ℝ)| := by exact_mod_cast hm_int
  have hm_gt : 4 * (N : ℝ) * Δ₀ < (m : ℝ) := by
    have h1 : (Nat.ceil (4 * (N : ℝ) * Δ₀) : ℝ) < (m : ℝ) := by
      dsimp only [m]
      exact_mod_cast (lt_trans (Nat.lt_succ_self _) hfar)
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have hgap : Real.pi * (m : ℝ) / (N : ℝ) ≤ |γ j - γ jstar| := by
    rcases le_total jstar j with hle | hle
    · have hle' : blockIdx h jstar ≤ blockIdx h j := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]
        exact Nat.add_le_add_left (Fin.le_def.mp hle) a
      have hsub := classicalIncLoc_sub_ge hN hle'
      have hcard : (blockIdx h j).val - (blockIdx h jstar).val = m := by
        simp only [blockIdx_def]; omega
      rw [hcard] at hsub
      exact hsub.trans (le_abs_self _)
    · have hle' : blockIdx h j ≤ blockIdx h jstar := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]
        exact Nat.add_le_add_left (Fin.le_def.mp hle) a
      have hsub := classicalIncLoc_sub_ge hN hle'
      have hcard : (blockIdx h jstar).val - (blockIdx h j).val = m := by
        simp only [blockIdx_def]; omega
      rw [hcard] at hsub
      rw [abs_sub_comm]
      exact hsub.trans (le_abs_self _)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hgap3 : 3 * (m : ℝ) / (N : ℝ) ≤ |γ j - γ jstar| := by
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    calc 3 * (m : ℝ) / (N : ℝ) ≤ Real.pi * (m : ℝ) / (N : ℝ) := by
          gcongr
      _ ≤ |γ j - γ jstar| := hgap
  have hgap12 : 12 * Δ₀ < |γ j - γ jstar| := by
    have : 12 * Δ₀ < 3 * (m : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]; linarith
    exact lt_of_lt_of_le this hgap3
  have htri : |γ j - γ jstar| ≤ 2 * |γ j - T| := by
    have hmin : |γ jstar - T| ≤ |γ j - T| := hjstar j
    calc |γ j - γ jstar| = |(γ j - T) - (γ jstar - T)| := by ring_nf
      _ ≤ |γ j - T| + |γ jstar - T| := abs_sub _ _
      _ ≤ |γ j - T| + |γ j - T| := by linarith
      _ = 2 * |γ j - T| := by ring
  have hu_lt : |u j - γ j| < Δ₀ := (rigidBlockBox_def N a K h Δ₀ ▸ hu) j
  have huT_ge : (1 / 4 : ℝ) * |γ j - γ jstar| ≤ |u j - T| := by
    have h1 : |γ j - T| - |u j - γ j| ≤ |u j - T| := by
      have := abs_sub_abs_le_abs_sub (γ j - T) (γ j - u j)
      simpa [abs_sub_comm (γ j) (u j), sub_sub_sub_cancel_left] using this
    linarith
  have huT_ge_m : (3 / 4 : ℝ) * (m : ℝ) / (N : ℝ) ≤ |u j - T| := by
    calc (3 / 4 : ℝ) * (m : ℝ) / (N : ℝ)
        = (1 / 4 : ℝ) * (3 * (m : ℝ) / (N : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * |γ j - γ jstar| := mul_le_mul_of_nonneg_left hgap3 (by norm_num)
      _ ≤ |u j - T| := huT_ge
  have hrew : x_val - (N : ℝ) * ρ₀ * (u j - E') = -(N : ℝ) * ρ₀ * (u j - T) := by
    dsimp only [T]; field_simp [hN_pos.ne', hρ.ne']; ring
  rw [hrew, show (-(N : ℝ) * ρ₀ * (u j - T)) ^ 2 =
    ((N : ℝ) * ρ₀) ^ 2 * |u j - T| ^ 2 by rw [sq_abs]; ring]
  have hsq : ((3 / 4 : ℝ) * (m : ℝ) / (N : ℝ)) ^ 2 ≤ |u j - T| ^ 2 := by
    gcongr
  calc (1 / 2 : ℝ) * ρ₀ ^ 2 * ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2
      = (1 / 2 : ℝ) * ρ₀ ^ 2 * (m : ℝ) ^ 2 := by
        rw [hm_real, sq_abs]
    _ ≤ (9 / 16 : ℝ) * ρ₀ ^ 2 * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    _ = ((N : ℝ) * ρ₀) ^ 2 * ((3 / 4 : ℝ) * (m : ℝ) / (N : ℝ)) ^ 2 := by
        field_simp [hN_pos.ne']; ring
    _ ≤ ((N : ℝ) * ρ₀) ^ 2 * |u j - T| ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

theorem imResBlk_le_of_mem_rigidBlockBox {N a K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h : a + K ≤ N)
    {ρ₀ η Δ₀ : ℝ} (hρ : 0 < ρ₀) (hη : 0 < η) (hΔ : 0 < Δ₀)
    (x_val E' : ℝ) {u : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K h Δ₀) :
    imResBlk ρ₀ N K x_val η E' u ≤
      (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀) := by
  let M₀ : ℕ := Nat.ceil (4 * (N : ℝ) * Δ₀) + 1
  let T : ℝ := E' + x_val / ((N : ℝ) * ρ₀)
  obtain ⟨jstar, _, hjstar⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin K ↦ |classicalIncLoc N (blockIdx h j) - T|)
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let Snear := Finset.univ.filter fun j : Fin K ↦
    Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀
  let Sfar := Finset.univ.filter fun j : Fin K ↦
    M₀ < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ))
  have hpart : imResBlk ρ₀ N K x_val η E' u ≤
      (∑ j ∈ Snear, lorentzTerm ρ₀ N x_val η E' (u j)) +
        ∑ j ∈ Sfar, lorentzTerm ρ₀ N x_val η E' (u j) := by
    rw [imResBlk_def]
    calc ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N x_val η E' (u j)
        ≤ ∑ j : Fin K, lorentzTerm ρ₀ N x_val η E' (u j) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ lorentzTerm_nonneg hρ.le hη.le N x_val E' (u j)
      _ = (∑ j ∈ Snear, lorentzTerm ρ₀ N x_val η E' (u j)) +
            ∑ j ∈ Sfar, lorentzTerm ρ₀ N x_val η E' (u j) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin K ↦ Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀)]
          simp only [not_le, Snear, Sfar]
  have hnear : ∑ j ∈ Snear, lorentzTerm ρ₀ N x_val η E' (u j) ≤
      (2 * (M₀ : ℝ) + 1) * (ρ₀ / η) := by
    calc ∑ j ∈ Snear, lorentzTerm ρ₀ N x_val η E' (u j)
        ≤ ∑ _j ∈ Snear, (ρ₀ / η) :=
          Finset.sum_le_sum fun j _ ↦ lorentzTerm_le hρ.le hη N x_val E' (u j)
      _ = (Snear.card : ℝ) * (ρ₀ / η) := by simp
      _ ≤ (2 * (M₀ : ℝ) + 1) * (ρ₀ / η) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [Snear]; exact_mod_cast fin_card_near_le K jstar M₀
  have hfar : ∑ j ∈ Sfar, lorentzTerm ρ₀ N x_val η E' (u j) ≤ 8 * (η / ρ₀) := by
    have hterm : ∀ j ∈ Sfar, lorentzTerm ρ₀ N x_val η E' (u j) ≤
        (2 * (η / ρ₀)) * ((1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2) := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      have hsq := rigidBlockBox_far_sq_ge hN h hρ hΔ x_val E' jstar
        (fun i ↦ hjstar i (Finset.mem_univ i)) hu hj'
      have hne : ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 ≠ 0 := by
        have hm_pos : 0 < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) :=
          lt_of_le_of_lt (Nat.zero_le _) hj'
        intro hz
        have hsub0 : (j.val : ℝ) - (jstar.val : ℝ) = 0 := sq_eq_zero_iff.mp hz
        have heq : (j.val : ℤ) = (jstar.val : ℤ) := by
          exact_mod_cast sub_eq_zero.mp hsub0
        rw [heq, sub_self, Int.natAbs_zero] at hm_pos
        exact Nat.lt_irrefl 0 hm_pos
      have hden_pos : 0 < (1 / 2 : ℝ) * ρ₀ ^ 2 * ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 := by
        positivity
      rw [lorentzTerm_def]
      calc ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (u j - E')) ^ 2 + η ^ 2)
          ≤ ρ₀ * η / ((1 / 2 : ℝ) * ρ₀ ^ 2 * ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_
            exact hsq.trans (le_add_of_nonneg_right (sq_nonneg η))
        _ = (2 * (η / ρ₀)) * ((1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2) := by
            field_simp [hρ.ne', hne]
    calc ∑ j ∈ Sfar, lorentzTerm ρ₀ N x_val η E' (u j)
        ≤ ∑ j ∈ Sfar, (2 * (η / ρ₀)) * ((1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (2 * (η / ρ₀)) * ∑ j ∈ Sfar, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (η / ρ₀)) * 4 :=
          mul_le_mul_of_nonneg_left (sum_far_inv_sq_le K jstar M₀) (by positivity)
      _ = 8 * (η / ρ₀) := by ring
  linarith

private lemma abs_lorentzTermDeriv_le_of_sq_ge {ρ₀ η y : ℝ} (_hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (N : ℕ) {c : ℝ} (hc : 0 < c) (hy : c ≤ y ^ 2 + η ^ 2) :
    |2 * (N : ℝ) * ρ₀ ^ 2 * η * y / (y ^ 2 + η ^ 2) ^ 2| ≤ (N : ℝ) * ρ₀ ^ 2 / c := by
  have hden_pos : 0 < y ^ 2 + η ^ 2 := by positivity
  rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
  have h2ab : 2 * η * |y| ≤ y ^ 2 + η ^ 2 := by
    have : 0 ≤ (|y| - η) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at this
    linarith
  have hnum : |2 * (N : ℝ) * ρ₀ ^ 2 * η * y| ≤ (N : ℝ) * ρ₀ ^ 2 * (y ^ 2 + η ^ 2) := by
    have hrew : 2 * (N : ℝ) * ρ₀ ^ 2 * η * y = ((N : ℝ) * ρ₀ ^ 2) * (2 * η * y) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h2ab (by positivity)
  calc |2 * (N : ℝ) * ρ₀ ^ 2 * η * y| / (y ^ 2 + η ^ 2) ^ 2
      ≤ ((N : ℝ) * ρ₀ ^ 2 * (y ^ 2 + η ^ 2)) / (y ^ 2 + η ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (N : ℝ) * ρ₀ ^ 2 / (y ^ 2 + η ^ 2) := by
        field_simp [hden_pos.ne']
    _ ≤ (N : ℝ) * ρ₀ ^ 2 / c :=
        div_le_div_of_nonneg_left (by positivity) hc hy

theorem exists_coord_bound_lorentzTermDeriv {N a K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (h : a + K ≤ N) {ρ₀ η Δ₀ : ℝ} (hρ : 0 < ρ₀) (hη : 0 < η) (hΔ : 0 < Δ₀)
    (x_val E' : ℝ) :
    ∃ d : Fin K → ℝ, (∀ j, 0 ≤ d j) ∧
      (∑ j : Fin K, d j ≤
        (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
          ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) + 8 * (N : ℝ)) ∧
      (∀ u ∈ rigidBlockBox N a K h Δ₀, ∀ j : Fin K,
        |lorentzTermDeriv ρ₀ N x_val η E' (u j)| ≤ d j) := by
  let M₀ : ℕ := Nat.ceil (4 * (N : ℝ) * Δ₀) + 1
  let T : ℝ := E' + x_val / ((N : ℝ) * ρ₀)
  obtain ⟨jstar, _, hjstar⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin K ↦ |classicalIncLoc N (blockIdx h j) - T|)
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let d : Fin K → ℝ := fun j ↦
    if Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀
    then (N : ℝ) * ρ₀ ^ 2 / η ^ 2
    else 2 * (N : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2
  refine ⟨d, fun j ↦ ?_, ?_, fun u hu j ↦ ?_⟩
  · dsimp only [d]; split_ifs <;> positivity
  · let Snear := Finset.univ.filter fun j : Fin K ↦
      Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀
    let Sfar := Finset.univ.filter fun j : Fin K ↦
      M₀ < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ))
    have hsplit : ∑ j : Fin K, d j = (∑ j ∈ Snear, d j) + ∑ j ∈ Sfar, d j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin K ↦ Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀)]
      simp only [not_le, Snear, Sfar]
    have hnear : ∑ j ∈ Snear, d j ≤ (2 * (M₀ : ℝ) + 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) := by
      have hterm : ∀ j ∈ Snear, d j = (N : ℝ) * ρ₀ ^ 2 / η ^ 2 := fun j hj ↦ by
        simp only [d, (Finset.mem_filter.mp hj).2, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [Snear]; exact_mod_cast fin_card_near_le K jstar M₀
    have hfar : ∑ j ∈ Sfar, d j ≤ 8 * (N : ℝ) := by
      have hterm : ∀ j ∈ Sfar, d j = (2 * (N : ℝ)) *
          ((1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2) := fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        have hnot : ¬Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) ≤ M₀ := not_le.mpr hj'
        dsimp only [d]
        simp only [hnot, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      calc (2 * (N : ℝ)) * ∑ j ∈ Sfar, (1 : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2
          ≤ (2 * (N : ℝ)) * 4 :=
            mul_le_mul_of_nonneg_left (sum_far_inv_sq_le K jstar M₀) (by positivity)
        _ = 8 * (N : ℝ) := by ring
    rw [hsplit]; exact add_le_add hnear hfar
  · rw [lorentzTermDeriv_def]
    dsimp only [d]
    split_ifs with hle
    · have hsq_nn : η ^ 2 ≤ (x_val - (N : ℝ) * ρ₀ * (u j - E')) ^ 2 + η ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      exact abs_lorentzTermDeriv_le_of_sq_ge hρ.le hη N
        (y := x_val - (N : ℝ) * ρ₀ * (u j - E')) (sq_pos_of_pos hη) hsq_nn
    · have hj' : M₀ < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) := not_le.mp hle
      have hsq := rigidBlockBox_far_sq_ge hN h hρ hΔ x_val E' jstar
        (fun i ↦ hjstar i (Finset.mem_univ i)) hu hj'
      have hne : ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 ≠ 0 := by
        have hm_pos : 0 < Int.natAbs ((j.val : ℤ) - (jstar.val : ℤ)) :=
          lt_of_le_of_lt (Nat.zero_le _) hj'
        intro hz
        have hsub0 : (j.val : ℝ) - (jstar.val : ℝ) = 0 := sq_eq_zero_iff.mp hz
        have heq : (j.val : ℤ) = (jstar.val : ℤ) := by exact_mod_cast sub_eq_zero.mp hsub0
        rw [heq, sub_self, Int.natAbs_zero] at hm_pos
        exact Nat.lt_irrefl 0 hm_pos
      have hc_pos : 0 < (1 / 2 : ℝ) * ρ₀ ^ 2 * ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 := by
        have : 0 < ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 := lt_of_le_of_ne (sq_nonneg _) hne.symm
        positivity
      calc |2 * (N : ℝ) * ρ₀ ^ 2 * η * (x_val - (N : ℝ) * ρ₀ * (u j - E')) /
              ((x_val - (N : ℝ) * ρ₀ * (u j - E')) ^ 2 + η ^ 2) ^ 2|
          ≤ (N : ℝ) * ρ₀ ^ 2 /
              ((1 / 2 : ℝ) * ρ₀ ^ 2 * ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2) :=
            abs_lorentzTermDeriv_le_of_sq_ge hρ.le hη N hc_pos
              (hsq.trans (le_add_of_nonneg_right (sq_nonneg η)))
        _ = 2 * (N : ℝ) / ((j.val : ℝ) - (jstar.val : ℝ)) ^ 2 := by
            field_simp [hρ.ne', hne]

theorem exists_coord_bound_blockResProdDeriv {N a K k : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (h : a + K ≤ N) (x : Fin k → ℝ) {ρ₀ η M Δ₀ : ℝ}
    (hρ : 0 < ρ₀) (hη : 0 < η) (hM : 0 < M) (hΔ : 0 < Δ₀) (E' : ℝ) :
    ∃ C : Fin K → ℝ, (∀ j, 0 ≤ C j) ∧
      (∑ j : Fin K, C j ≤
        (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) *
          ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
            ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) + 8 * (N : ℝ))) ∧
      (∀ u ∈ rigidBlockBox N a K h Δ₀, ∀ j : Fin K,
        |blockResProdDeriv ρ₀ N K k x η M E' j u| ≤ C j) := by
  have hcho : ∀ r : Fin k, ∃ d : Fin K → ℝ, (∀ j, 0 ≤ d j) ∧
      (∑ j : Fin K, d j ≤
        (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
          ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) + 8 * (N : ℝ)) ∧
      (∀ u ∈ rigidBlockBox N a K h Δ₀, ∀ j : Fin K,
        |lorentzTermDeriv ρ₀ N (x r) η E' (u j)| ≤ d j) := fun r ↦
    exists_coord_bound_lorentzTermDeriv hN hK h hρ hη hΔ (x r) E'
  choose d hd_nn hd_sum hd_bd using hcho
  let B : ℝ := (4 / 3 : ℝ) * M
  have hB_nn : 0 ≤ B := by positivity
  let C : Fin K → ℝ := fun j ↦ B ^ (k - 1) * ∑ r : Fin k, d r j
  refine ⟨C, fun j ↦ mul_nonneg (pow_nonneg hB_nn _)
    (Finset.sum_nonneg fun r _ ↦ hd_nn r j), ?_, fun u hu j ↦ ?_⟩
  · calc ∑ j : Fin K, C j
        = B ^ (k - 1) * ∑ j : Fin K, ∑ r : Fin k, d r j := by
          dsimp only [C]; rw [← Finset.mul_sum]
      _ = B ^ (k - 1) * ∑ r : Fin k, ∑ j : Fin K, d r j := by rw [Finset.sum_comm]
      _ ≤ B ^ (k - 1) * ∑ _r : Fin k,
            ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
              ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) + 8 * (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hd_sum r)
            (pow_nonneg hB_nn _)
      _ = (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) *
            ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
              ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) + 8 * (N : ℝ)) := by
          simp [B]; ring
  · rw [blockResProdDeriv_def]
    split_ifs with hj
    · calc |∑ r : Fin k,
              (∏ s ∈ Finset.univ.erase r,
                smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
                smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
                lorentzTermDeriv ρ₀ N (x r) η E' (u j)|
          ≤ ∑ r : Fin k,
              |(∏ s ∈ Finset.univ.erase r,
                smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
                smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
                lorentzTermDeriv ρ₀ N (x r) η E' (u j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin k, B ^ (k - 1) * d r j := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hprod : |∏ s ∈ Finset.univ.erase r,
                smoothCap M (imResBlk ρ₀ N K (x s) η E' u)| ≤ B ^ (k - 1) := by
              rw [Finset.abs_prod]
              calc ∏ s ∈ Finset.univ.erase r,
                    |smoothCap M (imResBlk ρ₀ N K (x s) η E' u)|
                  ≤ ∏ _s ∈ Finset.univ.erase r, B :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ by
                      rw [abs_of_nonneg (smoothCap_nonneg hM
                        (imResBlk_nonneg hρ.le hη.le N K (x s) E' u))]
                      exact smoothCap_le hM _
                _ = B ^ (k - 1) := by
                    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                      Finset.card_univ, Fintype.card_fin]
            have hcapd : |smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u)| ≤ 1 := by
              have hsc := smoothCapDeriv_bounds M (imResBlk ρ₀ N K (x r) η E' u)
              rw [abs_of_nonneg hsc.1]; exact hsc.2
            rw [abs_mul, abs_mul]
            calc |∏ s ∈ Finset.univ.erase r,
                    smoothCap M (imResBlk ρ₀ N K (x s) η E' u)| *
                  |smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u)| *
                  |lorentzTermDeriv ρ₀ N (x r) η E' (u j)|
                ≤ B ^ (k - 1) * 1 * d r j :=
                  mul_le_mul (mul_le_mul hprod hcapd (abs_nonneg _) (pow_nonneg hB_nn _))
                    (hd_bd r u hu j) (abs_nonneg _) (mul_nonneg (pow_nonneg hB_nn _) zero_le_one)
              _ = B ^ (k - 1) * d r j := by ring
        _ = C j := by dsimp only [C]; rw [← Finset.mul_sum]
    · rw [abs_zero]
      exact mul_nonneg (pow_nonneg hB_nn _) (Finset.sum_nonneg fun r _ ↦ hd_nn r j)

theorem sum_abs_sub_mul_lorentzTermDeriv_le {N a K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (h : a + K ≤ N) {ρ₀ η Δ₀ R : ℝ} (hρ : 0 < ρ₀) (hη : 0 < η) (hΔ : 0 < Δ₀)
    {x_val : ℝ} (hx : |x_val| ≤ R) (E' : ℝ) {u : Fin K → ℝ}
    (hu : u ∈ rigidBlockBox N a K h Δ₀) :
    ∑ j ∈ blkInSet K, |u j - E'| * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| ≤
      2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
        (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
          (ρ₀ ^ 2 / η ^ 2) + 8) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_nn : 0 ≤ R := (abs_nonneg x_val).trans hx
  obtain ⟨d, _, hd_sum, hd_bd⟩ :=
    exists_coord_bound_lorentzTermDeriv hN hK h hρ hη hΔ x_val E'
  have hpt : ∀ j ∈ blkInSet K, |u j - E'| * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| ≤
      2 * lorentzTerm ρ₀ N x_val η E' (u j) +
        (R / ((N : ℝ) * ρ₀)) * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| := by
    intro j _
    let y : ℝ := x_val - (N : ℝ) * ρ₀ * (u j - E')
    have hu_rew : |u j - E'| ≤ ((N : ℝ) * ρ₀)⁻¹ * (|y| + R) := by
      have heq : u j - E' = ((N : ℝ) * ρ₀)⁻¹ * (x_val - y) := by
        dsimp only [y]; field_simp [hN_pos.ne', hρ.ne']; ring
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hN_pos hρ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |x_val - y| ≤ |x_val| + |y| := abs_sub x_val y
        _ ≤ R + |y| := by linarith
        _ = |y| + R := add_comm _ _
    have hy_term : ((N : ℝ) * ρ₀)⁻¹ * |y| * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| ≤
        2 * lorentzTerm ρ₀ N x_val η E' (u j) := by
      rw [lorentzTermDeriv_def, lorentzTerm_def]
      change ((N : ℝ) * ρ₀)⁻¹ * |y| *
          |2 * (N : ℝ) * ρ₀ ^ 2 * η * y / (y ^ 2 + η ^ 2) ^ 2| ≤
        2 * (ρ₀ * η / (y ^ 2 + η ^ 2))
      have hden_pos : 0 < y ^ 2 + η ^ 2 := by positivity
      rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) * ρ₀ ^ 2 * η)]
      have hlhs : ((N : ℝ) * ρ₀)⁻¹ * |y| *
          (2 * (N : ℝ) * ρ₀ ^ 2 * η * |y| / (y ^ 2 + η ^ 2) ^ 2) =
          (2 * ρ₀ * η) * (y ^ 2 / (y ^ 2 + η ^ 2) ^ 2) := by
        rw [← sq_abs y]; field_simp [hN_pos.ne', hρ.ne']
      rw [hlhs]
      calc (2 * ρ₀ * η) * (y ^ 2 / (y ^ 2 + η ^ 2) ^ 2)
          ≤ (2 * ρ₀ * η) * ((y ^ 2 + η ^ 2) / (y ^ 2 + η ^ 2) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg η)) (by positivity)
        _ = 2 * (ρ₀ * η / (y ^ 2 + η ^ 2)) := by
            field_simp [hden_pos.ne']
    calc |u j - E'| * |lorentzTermDeriv ρ₀ N x_val η E' (u j)|
        ≤ (((N : ℝ) * ρ₀)⁻¹ * (|y| + R)) * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| :=
          mul_le_mul_of_nonneg_right hu_rew (abs_nonneg _)
      _ = ((N : ℝ) * ρ₀)⁻¹ * |y| * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| +
            (R / ((N : ℝ) * ρ₀)) * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| := by ring
      _ ≤ 2 * lorentzTerm ρ₀ N x_val η E' (u j) +
            (R / ((N : ℝ) * ρ₀)) * |lorentzTermDeriv ρ₀ N x_val η E' (u j)| := by linarith
  have him_le := imResBlk_le_of_mem_rigidBlockBox hN hK h hρ hη hΔ x_val E' hu
  have hsum_d : ∑ j ∈ blkInSet K, |lorentzTermDeriv ρ₀ N x_val η E' (u j)| ≤
      (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
        ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) + 8 * (N : ℝ) := by
    calc ∑ j ∈ blkInSet K, |lorentzTermDeriv ρ₀ N x_val η E' (u j)|
        ≤ ∑ j : Fin K, |lorentzTermDeriv ρ₀ N x_val η E' (u j)| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ ≤ ∑ j : Fin K, d j := Finset.sum_le_sum fun j _ ↦ hd_bd u hu j
      _ ≤ _ := hd_sum
  calc ∑ j ∈ blkInSet K, |u j - E'| * |lorentzTermDeriv ρ₀ N x_val η E' (u j)|
      ≤ ∑ j ∈ blkInSet K, (2 * lorentzTerm ρ₀ N x_val η E' (u j) +
          (R / ((N : ℝ) * ρ₀)) * |lorentzTermDeriv ρ₀ N x_val η E' (u j)|) :=
        Finset.sum_le_sum hpt
    _ = 2 * imResBlk ρ₀ N K x_val η E' u +
          (R / ((N : ℝ) * ρ₀)) * ∑ j ∈ blkInSet K, |lorentzTermDeriv ρ₀ N x_val η E' (u j)| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, imResBlk_def]
    _ ≤ 2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
          (R / ((N : ℝ) * ρ₀)) *
            ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
              ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) + 8 * (N : ℝ)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left him_le (by norm_num))
          (mul_le_mul_of_nonneg_left hsum_d (by positivity))
    _ = 2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
          (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
            (ρ₀ ^ 2 / η ^ 2) + 8) := by
        field_simp [hN_pos.ne', hρ.ne']

theorem sum_abs_sub_mul_blockResProdDeriv_le {N a K k : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (h : a + K ≤ N) {x : Fin k → ℝ} {ρ₀ η M Δ₀ R : ℝ}
    (hρ : 0 < ρ₀) (hη : 0 < η) (hM : 0 < M) (hΔ : 0 < Δ₀)
    (hx : ∀ r, |x r| ≤ R) (E' : ℝ) {u : Fin K → ℝ}
    (hu : u ∈ rigidBlockBox N a K h Δ₀) :
    ∑ j : Fin K, |u j - E'| * |blockResProdDeriv ρ₀ N K k x η M E' j u| ≤
      (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) *
        (2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
          (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
            (ρ₀ ^ 2 / η ^ 2) + 8)) := by
  let B : ℝ := (4 / 3 : ℝ) * M
  have hB_nn : 0 ≤ B := by positivity
  have hpt : ∀ j : Fin K,
      |u j - E'| * |blockResProdDeriv ρ₀ N K k x η M E' j u| ≤
        if j ∈ blkInSet K
        then B ^ (k - 1) * ∑ r : Fin k, |u j - E'| * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)|
        else 0 := by
    intro j
    rw [blockResProdDeriv_def]
    split_ifs with hj
    · calc |u j - E'| * |∑ r : Fin k,
              (∏ s ∈ Finset.univ.erase r,
                smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
                smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
                lorentzTermDeriv ρ₀ N (x r) η E' (u j)|
          ≤ |u j - E'| * ∑ r : Fin k,
              |(∏ s ∈ Finset.univ.erase r,
                smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
                smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
                lorentzTermDeriv ρ₀ N (x r) η E' (u j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ ≤ |u j - E'| * ∑ r : Fin k, B ^ (k - 1) * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (abs_nonneg _)
            have hprod : |∏ s ∈ Finset.univ.erase r,
                smoothCap M (imResBlk ρ₀ N K (x s) η E' u)| ≤ B ^ (k - 1) := by
              rw [Finset.abs_prod]
              calc ∏ s ∈ Finset.univ.erase r,
                    |smoothCap M (imResBlk ρ₀ N K (x s) η E' u)|
                  ≤ ∏ _s ∈ Finset.univ.erase r, B :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ by
                      rw [abs_of_nonneg (smoothCap_nonneg hM
                        (imResBlk_nonneg hρ.le hη.le N K (x s) E' u))]
                      exact smoothCap_le hM _
                _ = B ^ (k - 1) := by
                    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                      Finset.card_univ, Fintype.card_fin]
            have hcapd : |smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u)| ≤ 1 := by
              have hsc := smoothCapDeriv_bounds M (imResBlk ρ₀ N K (x r) η E' u)
              rw [abs_of_nonneg hsc.1]; exact hsc.2
            rw [abs_mul, abs_mul]
            calc |∏ s ∈ Finset.univ.erase r,
                    smoothCap M (imResBlk ρ₀ N K (x s) η E' u)| *
                  |smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u)| *
                  |lorentzTermDeriv ρ₀ N (x r) η E' (u j)|
                ≤ B ^ (k - 1) * 1 * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)| :=
                  mul_le_mul (mul_le_mul hprod hcapd (abs_nonneg _) (pow_nonneg hB_nn _))
                    le_rfl (abs_nonneg _) (mul_nonneg (pow_nonneg hB_nn _) zero_le_one)
              _ = B ^ (k - 1) * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)| := by ring
        _ = B ^ (k - 1) * ∑ r : Fin k, |u j - E'| * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)| := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    · simp
  calc ∑ j : Fin K, |u j - E'| * |blockResProdDeriv ρ₀ N K k x η M E' j u|
      ≤ ∑ j : Fin K, (if j ∈ blkInSet K
          then B ^ (k - 1) * ∑ r : Fin k, |u j - E'| * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)|
          else 0) := Finset.sum_le_sum fun j _ ↦ hpt j
    _ = ∑ j ∈ blkInSet K, B ^ (k - 1) *
          ∑ r : Fin k, |u j - E'| * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)| := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    _ = B ^ (k - 1) * ∑ r : Fin k,
          ∑ j ∈ blkInSet K, |u j - E'| * |lorentzTermDeriv ρ₀ N (x r) η E' (u j)| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ B ^ (k - 1) * ∑ _r : Fin k,
          (2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
            (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
              (ρ₀ ^ 2 / η ^ 2) + 8)) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ ↦
            sum_abs_sub_mul_lorentzTermDeriv_le hN hK h hρ hη hΔ (hx r) E' hu)
          (pow_nonneg hB_nn _)
    _ = (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) *
          (2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
            (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
              (ρ₀ ^ 2 / η ^ 2) + 8)) := by
        simp [B]; ring

end UniformBounds

end ProbabilityTheory
