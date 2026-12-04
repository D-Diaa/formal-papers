/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Beta-Independent Three-Block Rescaling of Uniform Order Statistics

Given `n` independent `uniformMeasure 0 1` random variables with order statistics
`U_(0) < ... < U_(n-1)` (0-indexed in `Fin n`, corresponding to `U_(1) < ... < U_(n)` in
1-indexed notation) and `0 ≤ m < n`, this module proves the classical three-block factorization
around `R = U_(m)`: `(V_lo, R, V_hi)` are mutually independent with
`R ~ betaMeasure (m + 1) (n - m)` and `V_lo`, `V_hi` distributed as the order statistics of `m` and
`n - m - 1` i.i.d. `uniformMeasure 0 1` variables, together with exact and Stirling log-Beta
density bounds and anti-concentration inequalities.

## References

* A. Rényi, *On the theory of order statistics*, Acta Math. Acad. Sci. Hungar. 4 (1953), 191–231.
* R. Pyke, *Spacings*, J. Roy. Statist. Soc. Ser. B 27 (1965), 395–449.
* H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley, 2003.
* R.-D. Reiss, *Approximate Distributions of Order Statistics*, Springer, 1989.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Lower, upper, and rescaled order statistics -/

/-- The first `m` order statistics (indexed by `0, ..., m - 1`) of a tuple `x : Fin n → ℝ`,
for `m ≤ n`. -/
def lowerOrderStats (m n : ℕ) (hm : m ≤ n) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ TauCeti.orderStatistic ⟨i.1, i.2.trans_le hm⟩ x

/-- Definitional unfolding of `lowerOrderStats`. -/
theorem lowerOrderStats_def (m n : ℕ) (hm : m ≤ n) (x : Fin n → ℝ) :
    lowerOrderStats m n hm x =
      fun i ↦ TauCeti.orderStatistic ⟨i.1, i.2.trans_le hm⟩ x := by rfl

/-- Evaluation of `lowerOrderStats` at a coordinate `i : Fin m`. -/
@[simp] theorem lowerOrderStats_apply (m n : ℕ) (hm : m ≤ n) (x : Fin n → ℝ) (i : Fin m) :
    lowerOrderStats m n hm x i = TauCeti.orderStatistic ⟨i.1, i.2.trans_le hm⟩ x := by rfl

/-- Prefix coordinates of `lowerOrderStats (m + 1) n hm x` agree with `lowerOrderStats m n hm.le x`.
-/
theorem lowerOrderStats_succ_castSucc (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) (i : Fin m) :
    lowerOrderStats (m + 1) n hm x i.castSucc = lowerOrderStats m n hm.le x i := by rfl

/-- Last coordinate of `lowerOrderStats (m + 1) n hm x` is the pivot order statistic at index `m`.
-/
theorem lowerOrderStats_succ_last (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    lowerOrderStats (m + 1) n hm x (Fin.last m) = TauCeti.orderStatistic ⟨m, hm⟩ x := by rfl

/-- Permuting the input tuple leaves `lowerOrderStats` unchanged. -/
@[simp] theorem lowerOrderStats_comp_perm (m n : ℕ) (hm : m ≤ n) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    lowerOrderStats m n hm (x ∘ σ) = lowerOrderStats m n hm x := by ext i; simp

/-- The lower order-statistic map `lowerOrderStats` is measurable. -/
@[fun_prop] theorem measurable_lowerOrderStats (m n : ℕ) (hm : m ≤ n) :
    Measurable (lowerOrderStats m n hm) :=
  measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic ⟨i.1, i.2.trans_le hm⟩

/-- The upper `n - m - 1` order statistics (indexed strictly above `m`) of `x : Fin n → ℝ`,
for `m < n`. -/
def upperOrderStats (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) : Fin (n - m - 1) → ℝ :=
  fun j ↦ TauCeti.orderStatistic ⟨m + 1 + j.1, by omega⟩ x

/-- Definitional unfolding of `upperOrderStats`. -/
theorem upperOrderStats_def (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    upperOrderStats m n hm x = fun j ↦ TauCeti.orderStatistic ⟨m + 1 + j.1, by omega⟩ x := by rfl

/-- Evaluation of `upperOrderStats` at a coordinate `j : Fin (n - m - 1)`. -/
@[simp] theorem upperOrderStats_apply (m n : ℕ) (hm : m < n) (x : Fin n → ℝ)
    (j : Fin (n - m - 1)) :
    upperOrderStats m n hm x j = TauCeti.orderStatistic ⟨m + 1 + j.1, by omega⟩ x := by rfl

/-- Permuting the input tuple leaves `upperOrderStats` unchanged. -/
@[simp] theorem upperOrderStats_comp_perm (m n : ℕ) (hm : m < n) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    upperOrderStats m n hm (x ∘ σ) = upperOrderStats m n hm x := by ext j; simp

/-- The upper order-statistic map `upperOrderStats` is measurable. -/
@[fun_prop] theorem measurable_upperOrderStats (m n : ℕ) (hm : m < n) :
    Measurable (upperOrderStats m n hm) :=
  measurable_pi_iff.mpr fun j ↦ TauCeti.measurable_orderStatistic ⟨m + 1 + j.1, by omega⟩

/-- The `(m + 1)`-st order statistic paired with the first `m` order statistics rescaled by it. -/
def lowerOrderStatRescale (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) : ℝ × (Fin m → ℝ) :=
  (TauCeti.orderStatistic ⟨m, hm⟩ x,
    fun i ↦ TauCeti.orderStatistic ⟨i.1, i.2.trans hm⟩ x / TauCeti.orderStatistic ⟨m, hm⟩ x)

/-- Definitional unfolding of `lowerOrderStatRescale`. -/
theorem lowerOrderStatRescale_def (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    lowerOrderStatRescale m n hm x = (TauCeti.orderStatistic ⟨m, hm⟩ x,
      fun i ↦ TauCeti.orderStatistic ⟨i.1, i.2.trans hm⟩ x /
        TauCeti.orderStatistic ⟨m, hm⟩ x) := by rfl

/-- First projection of `lowerOrderStatRescale` is the pivot order statistic at index `m`. -/
@[simp] theorem lowerOrderStatRescale_fst (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    (lowerOrderStatRescale m n hm x).1 = TauCeti.orderStatistic ⟨m, hm⟩ x := by rfl

/-- Second projection of `lowerOrderStatRescale` is the rescaled lower order-statistic tuple. -/
theorem lowerOrderStatRescale_snd (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    (lowerOrderStatRescale m n hm x).2 = fun i ↦
      TauCeti.orderStatistic ⟨i.1, i.2.trans hm⟩ x / TauCeti.orderStatistic ⟨m, hm⟩ x := by rfl

/-- Coordinatewise evaluation of the second projection of `lowerOrderStatRescale`. -/
@[simp] theorem lowerOrderStatRescale_snd_apply (m n : ℕ) (hm : m < n) (x : Fin n → ℝ)
    (i : Fin m) :
    (lowerOrderStatRescale m n hm x).2 i =
      TauCeti.orderStatistic ⟨i.1, i.2.trans hm⟩ x / TauCeti.orderStatistic ⟨m, hm⟩ x := by rfl

/-- Permuting the input tuple leaves `lowerOrderStatRescale` unchanged. -/
@[simp] theorem lowerOrderStatRescale_comp_perm (m n : ℕ) (hm : m < n) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    lowerOrderStatRescale m n hm (x ∘ σ) = lowerOrderStatRescale m n hm x := by
  apply Prod.ext <;> [simp; (ext i; simp)]

/-- The rescaling map `lowerOrderStatRescale` is measurable. -/
@[fun_prop] theorem measurable_lowerOrderStatRescale (m n : ℕ) (hm : m < n) :
    Measurable (lowerOrderStatRescale m n hm) :=
  (TauCeti.measurable_orderStatistic ⟨m, hm⟩).prodMk <| measurable_pi_iff.mpr fun i ↦
    (TauCeti.measurable_orderStatistic ⟨i.1, i.2.trans hm⟩).div
      (TauCeti.measurable_orderStatistic ⟨m, hm⟩)

/-- Three-block rescaling map around the pivot `U_(m)`: `(R, V_lo, V_hi)` where `R = U_(m)`,
`V_lo i = U_(i) / R`, and `V_hi j = (U_(m + 1 + j) - R) / (1 - R)`. -/
def orderStatSplitRescale (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) :=
  (TauCeti.orderStatistic ⟨m, hm⟩ x,
    (fun i ↦ TauCeti.orderStatistic ⟨i.1, i.2.trans hm⟩ x / TauCeti.orderStatistic ⟨m, hm⟩ x,
     fun j ↦ (TauCeti.orderStatistic ⟨m + 1 + j.1, by omega⟩ x -
         TauCeti.orderStatistic ⟨m, hm⟩ x) / (1 - TauCeti.orderStatistic ⟨m, hm⟩ x)))

/-- Definitional unfolding of `orderStatSplitRescale`. -/
theorem orderStatSplitRescale_def (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    orderStatSplitRescale m n hm x =
      (TauCeti.orderStatistic ⟨m, hm⟩ x,
        (fun i ↦ TauCeti.orderStatistic ⟨i.1, i.2.trans hm⟩ x / TauCeti.orderStatistic ⟨m, hm⟩ x,
         fun j ↦ (TauCeti.orderStatistic ⟨m + 1 + j.1, by omega⟩ x -
             TauCeti.orderStatistic ⟨m, hm⟩ x) /
           (1 - TauCeti.orderStatistic ⟨m, hm⟩ x))) := by rfl

/-- First projection of `orderStatSplitRescale` is the pivot order statistic at index `m`. -/
@[simp] theorem orderStatSplitRescale_fst (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    (orderStatSplitRescale m n hm x).1 = TauCeti.orderStatistic ⟨m, hm⟩ x := by rfl

/-- Lower rescaled block of `orderStatSplitRescale`. -/
@[simp] theorem orderStatSplitRescale_snd_fst (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    (orderStatSplitRescale m n hm x).2.1 = (lowerOrderStatRescale m n hm x).2 := by rfl

/-- Upper rescaled block of `orderStatSplitRescale`. -/
@[simp] theorem orderStatSplitRescale_snd_snd (m n : ℕ) (hm : m < n) (x : Fin n → ℝ) :
    (orderStatSplitRescale m n hm x).2.2 =
      fun j ↦ (TauCeti.orderStatistic ⟨m + 1 + j.1, by omega⟩ x -
          TauCeti.orderStatistic ⟨m, hm⟩ x) / (1 - TauCeti.orderStatistic ⟨m, hm⟩ x) := by rfl

/-- Permuting the input tuple leaves `orderStatSplitRescale` unchanged. -/
@[simp] theorem orderStatSplitRescale_comp_perm (m n : ℕ) (hm : m < n) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    orderStatSplitRescale m n hm (x ∘ σ) = orderStatSplitRescale m n hm x := by
  refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> ext _ <;> simp

/-- The three-block rescaling map `orderStatSplitRescale` is measurable. -/
@[fun_prop] theorem measurable_orderStatSplitRescale (m n : ℕ) (hm : m < n) :
    Measurable (orderStatSplitRescale m n hm) := by
  refine (TauCeti.measurable_orderStatistic ⟨m, hm⟩).prodMk ?_
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
  · exact (TauCeti.measurable_orderStatistic ⟨i.1, i.2.trans hm⟩).div
      (TauCeti.measurable_orderStatistic ⟨m, hm⟩)
  · exact ((TauCeti.measurable_orderStatistic ⟨m + 1 + j.1, by omega⟩).sub
      (TauCeti.measurable_orderStatistic ⟨m, hm⟩)).div
      (measurable_const.sub (TauCeti.measurable_orderStatistic ⟨m, hm⟩))

/-- Reconstruction of the lower order statistics from `lowerOrderStatRescale` when the pivot is
nonzero. -/
theorem lowerOrderStats_eq_smul_snd (m n : ℕ) (hm : m < n) {x : Fin n → ℝ}
    (hx : TauCeti.orderStatistic ⟨m, hm⟩ x ≠ 0) :
    lowerOrderStats m n hm.le x =
      (lowerOrderStatRescale m n hm x).1 • (lowerOrderStatRescale m n hm x).2 := by
  ext i
  simp only [lowerOrderStats_apply, Pi.smul_apply, smul_eq_mul, lowerOrderStatRescale_fst,
    lowerOrderStatRescale_snd_apply]
  exact (mul_div_cancel₀ _ hx).symm

/-- Reconstruction of the first `m + 1` order statistics via `Fin.snoc`. -/
theorem lowerOrderStats_succ_eq_snoc (m n : ℕ) (hm : m < n) {x : Fin n → ℝ}
    (hx : TauCeti.orderStatistic ⟨m, hm⟩ x ≠ 0) :
    lowerOrderStats (m + 1) n hm x =
      Fin.snoc ((lowerOrderStatRescale m n hm x).1 • (lowerOrderStatRescale m n hm x).2)
        (lowerOrderStatRescale m n hm x).1 := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  rw [Fin.snoc_castSucc, lowerOrderStats_succ_castSucc, lowerOrderStats_eq_smul_snd m n hm hx]

/-- Reconstruction of `upperOrderStats` from `orderStatSplitRescale` when `U_(m) ≠ 1`. -/
theorem upperOrderStats_eq_add_smul (m n : ℕ) (hm : m < n) {x : Fin n → ℝ}
    (hx : TauCeti.orderStatistic ⟨m, hm⟩ x ≠ 1) :
    upperOrderStats m n hm x =
      fun j ↦ (orderStatSplitRescale m n hm x).1 +
        (1 - (orderStatSplitRescale m n hm x).1) * (orderStatSplitRescale m n hm x).2.2 j := by
  ext j
  have h1 : 1 - TauCeti.orderStatistic ⟨m, hm⟩ x ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [upperOrderStats_apply, orderStatSplitRescale_fst, orderStatSplitRescale_snd_snd]
  rw [mul_div_cancel₀ _ h1]; ring

/-! ### Joint three-block Beta-independent rescaling law -/

private def splitFinEquiv (m n : ℕ) (hm : m < n) :
    Unit ⊕ (Fin m ⊕ Fin (n - m - 1)) ≃ Fin n where
  toFun
    | .inl () => ⟨m, hm⟩
    | .inr (.inl i) => ⟨i.1, i.2.trans hm⟩
    | .inr (.inr j) => ⟨m + 1 + j.1, by omega⟩
  invFun t := if h1 : t.1 < m then .inr (.inl ⟨t.1, h1⟩)
    else if _ : t.1 = m then .inl () else .inr (.inr ⟨t.1 - m - 1, by omega⟩)
  left_inv
    | .inl () => by simp
    | .inr (.inl i) => by simp [i.2]
    | .inr (.inr j) => by
      simp only [show ¬ m + 1 + j.1 < m by omega, dite_false, show m + 1 + j.1 ≠ m by omega]
      congr 2; exact Fin.ext (by dsimp; omega)
  right_inv t := by
    by_cases h1 : t.1 < m
    · simp [h1]
    · by_cases h2 : t.1 = m
      · simp only [h2, lt_self_iff_false, dite_false, dite_true]; exact Fin.ext h2.symm
      · simp only [h1, dite_false, h2]; exact Fin.ext (by dsimp; omega)

private def splitTupleEquiv (m n : ℕ) (hm : m < n) :
    (Fin n → ℝ) ≃ᵐ ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (splitFinEquiv m n hm)).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans <|
      (MeasurableEquiv.funUnique Unit ℝ).prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

private lemma splitTupleEquiv_apply (m n : ℕ) (hm : m < n) (y : Fin n → ℝ) :
    splitTupleEquiv m n hm y = (y ⟨m, hm⟩,
      (fun i : Fin m ↦ y ⟨i.1, i.2.trans hm⟩,
       fun j : Fin (n - m - 1) ↦ y ⟨m + 1 + j.1, by omega⟩)) := rfl

private lemma measurePreserving_splitTupleEquiv (m n : ℕ) (hm : m < n) :
    MeasurePreserving (splitTupleEquiv m n hm) volume volume := by
  have h3 : MeasurePreserving ((MeasurableEquiv.funUnique Unit ℝ).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (n - m - 1) ↦ ℝ))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (volume_preserving_funUnique Unit ℝ).prod (volume_measurePreserving_sumPiEquivProdPi _)
  exact (h3.comp (volume_measurePreserving_sumPiEquivProdPi _)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) (splitFinEquiv m n hm)).symm

private lemma mem_strictMono_Ioo_iff_splitTuple (m n : ℕ) (hm : m < n) (y : Fin n → ℝ) :
    (StrictMono y ∧ ∀ t, y t ∈ Ioo (0 : ℝ) 1) ↔
      let p := splitTupleEquiv m n hm y
      p.1 ∈ Ioo (0 : ℝ) 1 ∧
        (StrictMono p.2.1 ∧ ∀ i, p.2.1 i ∈ Ioo (0 : ℝ) p.1) ∧
        (StrictMono p.2.2 ∧ ∀ j, p.2.2 j ∈ Ioo p.1 1) := by
  simp only [splitTupleEquiv_apply]
  constructor
  · rintro ⟨hmono, hmem⟩
    exact ⟨hmem ⟨m, hm⟩,
      ⟨fun _ _ hi ↦ hmono hi, fun i ↦ ⟨(hmem _).1, hmono (Fin.mk_lt_mk.mpr i.2)⟩⟩,
      ⟨fun _ _ hj ↦ hmono (Fin.mk_lt_mk.mpr (by omega)),
       fun j ↦ ⟨hmono (Fin.mk_lt_mk.mpr (by omega)), (hmem _).2⟩⟩⟩
  · rintro ⟨hv, ⟨hlo_mono, hlo_mem⟩, ⟨hhi_mono, hhi_mem⟩⟩
    have hsub : ∀ {t : Fin n} (ht : m < t.1), y t = y ⟨m + 1 + (t.1 - m - 1), by omega⟩ :=
      fun ht ↦ congrArg y (Fin.ext (by dsimp; omega))
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun t ↦ ?_⟩
    · rcases lt_trichotomy t₁.1 m with h1 | h1eq | h1
      · rcases lt_trichotomy t₂.1 m with h2 | h2eq | h2
        · exact hlo_mono (show (⟨t₁.1, h1⟩ : Fin m) < ⟨t₂.1, h2⟩ from ht)
        · rw [show t₂ = ⟨m, hm⟩ from Fin.ext h2eq]; exact (hlo_mem ⟨t₁.1, h1⟩).2
        · rw [hsub h2]; exact (hlo_mem ⟨t₁.1, h1⟩).2.trans (hhi_mem ⟨t₂.1 - m - 1, by omega⟩).1
      · rw [show t₁ = ⟨m, hm⟩ from Fin.ext h1eq, hsub (show m < t₂.1 by omega)]
        exact (hhi_mem ⟨t₂.1 - m - 1, by omega⟩).1
      · rw [hsub h1, hsub (h1.trans ht)]
        exact hhi_mono (show (⟨t₁.1 - m - 1, by omega⟩ : Fin (n - m - 1)) <
          ⟨t₂.1 - m - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    · rcases lt_trichotomy t.1 m with h1 | heq | h1
      · exact ⟨(hlo_mem ⟨t.1, h1⟩).1, (hlo_mem ⟨t.1, h1⟩).2.trans hv.2⟩
      · rw [show t = ⟨m, hm⟩ from Fin.ext heq]; exact hv
      · rw [hsub h1]
        exact ⟨hv.1.trans (hhi_mem ⟨t.1 - m - 1, by omega⟩).1,
          (hhi_mem ⟨t.1 - m - 1, by omega⟩).2⟩

private lemma beta_nat_eq_factorial (m n : ℕ) (hm : m < n) :
    beta ((m : ℝ) + 1) ((n : ℝ) - m) =
      (m.factorial : ℝ) * ((n - m - 1).factorial : ℝ) / (n.factorial : ℝ) := by
  have hnm : ((n : ℝ) - m) = ((n - m - 1 : ℕ) : ℝ) + 1 := by
    rw [← Nat.cast_add_one, show (n - m - 1 : ℕ) + 1 = n - m by omega, Nat.cast_sub hm.le]
  rw [beta, show ((m : ℝ) + 1) + ((n : ℝ) - m) = (n : ℝ) + 1 by ring, hnm,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

private lemma betaPDFReal_nat_eq (m n : ℕ) (hm : m < n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v =
      (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m - 1).factorial : ℝ)) *
        v ^ m * (1 - v) ^ (n - m - 1) := by
  have hnm : ((n : ℝ) - m) - 1 = ((n - m - 1 : ℕ) : ℝ) := by
    have : ((n - m - 1 : ℕ) : ℝ) + 1 = (n : ℝ) - m := by
      rw [← Nat.cast_add_one, show (n - m - 1 : ℕ) + 1 = n - m by omega, Nat.cast_sub hm.le]
    linarith
  rw [betaPDFReal, ite_eq_left ⟨hv.1, hv.2⟩, beta_nat_eq_factorial m n hm, one_div_div,
    add_sub_cancel_right, hnm, Real.rpow_natCast, Real.rpow_natCast]

private def splitRescaleFun (m n : ℕ) (hm : m < n) (y : Fin n → ℝ) :
    ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) :=
  (y ⟨m, hm⟩,
    (fun i ↦ y ⟨i.1, i.2.trans hm⟩ / y ⟨m, hm⟩,
     fun j ↦ (y ⟨m + 1 + j.1, by omega⟩ - y ⟨m, hm⟩) / (1 - y ⟨m, hm⟩)))

private lemma measurable_splitRescaleFun (m n : ℕ) (hm : m < n) :
    Measurable (splitRescaleFun m n hm) :=
  (measurable_pi_apply (⟨m, hm⟩ : Fin n)).prodMk
    ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (⟨i.1, i.2.trans hm⟩ : Fin n)).div
        (measurable_pi_apply (⟨m, hm⟩ : Fin n))).prodMk
      (measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply (⟨m + 1 + j.1, by omega⟩ : Fin n)).sub
            (measurable_pi_apply (⟨m, hm⟩ : Fin n))).div
          (measurable_const.sub (measurable_pi_apply (⟨m, hm⟩ : Fin n)))))

private lemma volume_strictMono_inter_preimage_splitRescale (m n : ℕ) (hm : m < n)
    {A : Set (ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)))} (hA : MeasurableSet A) :
    volume ({y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1} ∩
        splitRescaleFun m n hm ⁻¹' A) =
      ∫⁻ v : ℝ, (Ioo (0 : ℝ) 1).indicator (fun v ↦
        ENNReal.ofReal (v ^ m) * ENNReal.ofReal ((1 - v) ^ (n - m - 1)) * (volume.prod volume)
          (({w : Fin m → ℝ | StrictMono w ∧ ∀ i, w i ∈ Ioo (0 : ℝ) 1} ×ˢ
            {z : Fin (n - m - 1) → ℝ | StrictMono z ∧ ∀ j, z j ∈ Ioo (0 : ℝ) 1}) ∩
            {q | (v, q) ∈ A})) v := by
  let Δn : Set (Fin n → ℝ) := {y | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}
  let Δm : Set (Fin m → ℝ) := {w | StrictMono w ∧ ∀ i, w i ∈ Ioo (0 : ℝ) 1}
  let Δk : Set (Fin (n - m - 1) → ℝ) := {z | StrictMono z ∧ ∀ j, z j ∈ Ioo (0 : ℝ) 1}
  let Ψ : ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) →
      ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) :=
    fun p ↦ (p.1, (fun i ↦ p.2.1 i / p.1, fun j ↦ (p.2.2 j - p.1) / (1 - p.1)))
  let S : Set (ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ))) :=
    {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ (StrictMono p.2.1 ∧ ∀ i, p.2.1 i ∈ Ioo (0 : ℝ) p.1) ∧
      (StrictMono p.2.2 ∧ ∀ j, p.2.2 j ∈ Ioo p.1 1)} ∩ Ψ ⁻¹' A
  have hpre : splitTupleEquiv m n hm ⁻¹' S = Δn ∩ splitRescaleFun m n hm ⁻¹' A := by
    ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, S, Δn, splitRescaleFun, Ψ,
      Set.mem_ofPred_eq]
    rw [mem_strictMono_Ioo_iff_splitTuple m n hm y, splitTupleEquiv_apply]
  have hSmeas : MeasurableSet S := by
    have hEq := (splitTupleEquiv m n hm).measurableSet_preimage (s := S)
    rw [hpre] at hEq
    exact hEq.mp ((TauCeti.measurableSet_strictMono_mem_Ioo n 0 1).inter
      (measurable_splitRescaleFun m n hm hA))
  change volume (Δn ∩ splitRescaleFun m n hm ⁻¹' A) = _
  rw [← hpre, (measurePreserving_splitTupleEquiv m n hm).measure_preimage hSmeas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hSmeas]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hv]
    have hv0 : 0 < v := hv.1; have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    let f : (Fin m → ℝ) → (Fin m → ℝ) := fun ylo ↦ v⁻¹ • ylo
    let g : (Fin (n - m - 1) → ℝ) → (Fin (n - m - 1) → ℝ) :=
      fun yhi ↦ (1 - v)⁻¹ • ((fun _ : Fin (n - m - 1) ↦ -v) +ᵥ yhi)
    have hf : Measurable f := measurable_const_smul _
    have hg : Measurable g :=
      (measurable_const_smul _).comp (measurable_const_vadd (fun _ : Fin (n - m - 1) ↦ -v))
    have hlo_iff : ∀ ylo : Fin m → ℝ, (StrictMono ylo ∧ ∀ i, ylo i ∈ Ioo (0 : ℝ) v) ↔
        (StrictMono (f ylo) ∧ ∀ i, f ylo i ∈ Ioo (0 : ℝ) 1) := fun ylo ↦ by
      have hf_ev : ∀ i, f ylo i = ylo i / v := fun i ↦ by simp [f, div_eq_inv_mul]
      simp only [StrictMono, hf_ev, mem_Ioo, div_lt_div_iff_of_pos_right hv0,
        lt_div_iff₀ hv0, div_lt_iff₀ hv0, zero_mul, one_mul]
    have hhi_iff : ∀ yhi : Fin (n - m - 1) → ℝ, (StrictMono yhi ∧ ∀ j, yhi j ∈ Ioo v 1) ↔
        (StrictMono (g yhi) ∧ ∀ j, g yhi j ∈ Ioo (0 : ℝ) 1) := fun yhi ↦ by
      have hg_ev : ∀ j, g yhi j = (yhi j - v) / (1 - v) := fun j ↦ by
        simp [g, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]; ring
      simp only [StrictMono, hg_ev, mem_Ioo, div_lt_div_iff_of_pos_right h1v,
        lt_div_iff₀ h1v, div_lt_iff₀ h1v, zero_mul, one_mul, sub_lt_sub_iff_right, sub_pos]
    have hslice : Prod.mk v ⁻¹' S = Prod.map f g ⁻¹' ((Δm ×ˢ Δk) ∩ {q | (v, q) ∈ A}) := by
      ext ⟨ylo, yhi⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
        Prod.map_apply, S, Ψ, Δm, Δk, hv, true_and]
      rw [show (fun i ↦ ylo i / v) = f ylo by ext i; simp [f, div_eq_inv_mul],
        show (fun j ↦ (yhi j - v) / (1 - v)) = g yhi by ext j; simp [g, div_eq_inv_mul]; ring,
        hlo_iff ylo, hhi_iff yhi]
    have hmap_f : (volume : Measure (Fin m → ℝ)).map f =
        ENNReal.ofReal (v ^ m) • (volume : Measure (Fin m → ℝ)) := by
      ext U hU
      rw [Measure.map_apply hf hU, Measure.addHaar_preimage_smul volume (inv_ne_zero hv0.ne'),
        Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (pow_pos hv0 m)]; rfl
    have hmap_g : (volume : Measure (Fin (n - m - 1) → ℝ)).map g =
        ENNReal.ofReal ((1 - v) ^ (n - m - 1)) • (volume : Measure (Fin (n - m - 1) → ℝ)) := by
      ext V hV; rw [Measure.map_apply hg hV, smul_apply, smul_eq_mul]
      change volume ((fun yhi : Fin (n - m - 1) → ℝ ↦ (fun _ ↦ -v) +ᵥ yhi) ⁻¹'
        ((fun z : Fin (n - m - 1) → ℝ ↦ (1 - v)⁻¹ • z) ⁻¹' V)) = _
      rw [measure_preimage_vadd volume (fun _ : Fin (n - m - 1) ↦ -v),
        Measure.addHaar_preimage_smul volume (inv_ne_zero h1v.ne'),
        Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (pow_pos h1v (n - m - 1))]
    have hE : MeasurableSet ((Δm ×ˢ Δk) ∩ {q | (v, q) ∈ A}) :=
      ((TauCeti.measurableSet_strictMono_mem_Ioo m 0 1).prod
        (TauCeti.measurableSet_strictMono_mem_Ioo (n - m - 1) 0 1)).inter
        (measurable_prodMk_left hA)
    rw [hslice, Measure.volume_eq_prod, ← Measure.map_apply (hf.prodMap hg) hE,
      ← Measure.map_prod_map volume volume hf hg, hmap_f, hmap_g, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [Set.indicator_of_notMem hv, show Prod.mk v ⁻¹' S = ∅ by
      ext ⟨ylo, yhi⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, S]; exact fun h ↦ hv h.1.1, measure_empty]

private lemma isProb_map_orderStat (k : ℕ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1).map
      (fun y i ↦ TauCeti.orderStatistic i y)) :=
  (Measure.isProbabilityMeasure_map_iff (by
    fun_prop : Measurable fun y : Fin k → ℝ ↦ fun i ↦ TauCeti.orderStatistic i y).aemeasurable).2
    inferInstance

/-- **Joint three-block Beta-independent rescaling law of uniform order statistics.**
For `n` independent `uniformMeasure 0 1` variables and `m < n`, the pivot `U_(m)`, the rescaled
lower order statistics `i ↦ U_(i) / U_(m)`, and the rescaled upper order statistics
`j ↦ (U_(m + 1 + j) - U_(m)) / (1 - U_(m))` are mutually independent, with
`U_(m) ~ betaMeasure (m + 1) (n - m)`, the lower rescaled tuple distributed as the order
statistics of `m` independent `uniformMeasure 0 1` variables, and the upper rescaled tuple
distributed as the order statistics of `n - m - 1` independent `uniformMeasure 0 1` variables. -/
theorem map_orderStatSplitRescale_pi_uniformMeasure (m n : ℕ) (hm : m < n) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (orderStatSplitRescale m n hm) =
      (betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)).prod
        (((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
            (fun y i ↦ TauCeti.orderStatistic i y)).prod
          ((Measure.pi fun _ : Fin (n - m - 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
            (fun z j ↦ TauCeti.orderStatistic j z))) := by
  let μn := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let μm := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  let μk := Measure.pi fun _ : Fin (n - m - 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  let Sn : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  let Sm : (Fin m → ℝ) → (Fin m → ℝ) := fun y i ↦ TauCeti.orderStatistic i y
  let Sk : (Fin (n - m - 1) → ℝ) → (Fin (n - m - 1) → ℝ) := fun z j ↦ TauCeti.orderStatistic j z
  let Δn : Set (Fin n → ℝ) := {y | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}
  let Δm : Set (Fin m → ℝ) := {w | StrictMono w ∧ ∀ i, w i ∈ Ioo (0 : ℝ) 1}
  let Δk : Set (Fin (n - m - 1) → ℝ) := {z | StrictMono z ∧ ∀ j, z j ∈ Ioo (0 : ℝ) 1}
  have hΔn : MeasurableSet Δn := TauCeti.measurableSet_strictMono_mem_Ioo n 0 1
  have hΔm : MeasurableSet Δm := TauCeti.measurableSet_strictMono_mem_Ioo m 0 1
  have hΔk : MeasurableSet Δk := TauCeti.measurableSet_strictMono_mem_Ioo (n - m - 1) 0 1
  let _ : IsProbabilityMeasure (betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)) :=
    isProbabilityMeasureBeta (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr hm))
  let _ := isProb_map_orderStat m; let _ := isProb_map_orderStat (n - m - 1)
  ext A hA
  have hLHS : (μn.map (orderStatSplitRescale m n hm)) A =
      (n.factorial : ℝ≥0∞) * volume (Δn ∩ splitRescaleFun m n hm ⁻¹' A) := by
    rw [show orderStatSplitRescale m n hm = splitRescaleFun m n hm ∘ Sn from rfl,
      ← Measure.map_map (measurable_splitRescaleFun m n hm) (by fun_prop : Measurable Sn),
      Measure.map_apply (measurable_splitRescaleFun m n hm) hA,
      TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n,
      withDensity_apply _ (measurable_splitRescaleFun m n hm hA), lintegral_indicator hΔn,
      lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.restrict_apply hΔn]
  have hprod_law : (μm.map Sm).prod (μk.map Sk) = (volume.prod volume).withDensity
      ((Δm ×ˢ Δk).indicator fun _ ↦ (m.factorial : ℝ≥0∞) * ((n - m - 1).factorial : ℝ≥0∞)) := by
    ext B hB
    rw [Measure.prod_apply hB, withDensity_apply _ hB,
      TauCeti.Probability.map_orderStatistics_pi_uniformMeasure m,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_const.indicator hΔm)
        (measurable_measure_prodMk_left hB)]
    simp only [Pi.mul_apply]
    have hslice : ∀ w : Fin m → ℝ,
        Δm.indicator (fun _ ↦ (m.factorial : ℝ≥0∞)) w * (μk.map Sk) (Prod.mk w ⁻¹' B) =
          (m.factorial : ℝ≥0∞) * ((n - m - 1).factorial : ℝ≥0∞) *
            volume (Prod.mk w ⁻¹' ((Δm ×ˢ Δk) ∩ B)) := fun w ↦ by
      by_cases hw : w ∈ Δm
      · rw [Set.indicator_of_mem hw, TauCeti.Probability.map_orderStatistics_pi_uniformMeasure _,
          withDensity_apply _ (measurable_prodMk_left hB), lintegral_indicator hΔk, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.restrict_apply hΔk,
          show Prod.mk w ⁻¹' ((Δm ×ˢ Δk) ∩ B) = Δk ∩ Prod.mk w ⁻¹' B by ext z; simp [hw], mul_assoc]
      · rw [Set.indicator_of_notMem hw, zero_mul,
          show Prod.mk w ⁻¹' ((Δm ×ˢ Δk) ∩ B) = ∅ by ext z; simp [hw], measure_empty, mul_zero]
    simp_rw [hslice]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left ((hΔm.prod hΔk).inter hB)),
      ← Measure.prod_apply ((hΔm.prod hΔk).inter hB),
      ← setLIntegral_const ((Δm ×ˢ Δk) ∩ B)
        ((m.factorial : ℝ≥0∞) * ((n - m - 1).factorial : ℝ≥0∞))]
    exact (setLIntegral_indicator (hΔm.prod hΔk)
      (fun _ ↦ (m.factorial : ℝ≥0∞) * ((n - m - 1).factorial : ℝ≥0∞)) (t := B)).symm
  have hRHS : ((betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)).prod
      ((μm.map Sm).prod (μk.map Sk))) A =
      ∫⁻ v : ℝ, betaPDF ((m : ℝ) + 1) ((n : ℝ) - m) v *
        ((m.factorial : ℝ≥0∞) * ((n - m - 1).factorial : ℝ≥0∞) *
          (volume.prod volume) ((Δm ×ˢ Δk) ∩ {q | (v, q) ∈ A})) := by
    have hpdfm : Measurable (betaPDF ((m : ℝ) + 1) ((n : ℝ) - m)) :=
      (measurable_betaPDFReal _ _).ennreal_ofReal
    rw [Measure.prod_apply hA, betaMeasure,
      lintegral_withDensity_eq_lintegral_mul volume hpdfm (measurable_measure_prodMk_left hA)]
    refine lintegral_congr fun v ↦ ?_
    simp only [Pi.mul_apply]; congr 1
    rw [hprod_law, withDensity_apply _ (measurable_prodMk_left hA),
      lintegral_indicator (hΔm.prod hΔk), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.restrict_apply (hΔm.prod hΔk)]; rfl
  rw [hLHS, volume_strictMono_inter_preimage_splitRescale m n hm hA, hRHS,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hv, betaPDF, betaPDFReal_nat_eq m n hm hv]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfk : ((n - m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcoeff :
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal (v ^ m) * ENNReal.ofReal ((1 - v) ^ (n - m - 1))) =
          ENNReal.ofReal ((n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m - 1).factorial : ℝ)) *
              v ^ m * (1 - v) ^ (n - m - 1)) *
            ((m.factorial : ℝ≥0∞) * ((n - m - 1).factorial : ℝ≥0∞)) := by
      have hv0 : 0 ≤ v := hv.1.le
      have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2.le
      rw [← ENNReal.ofReal_natCast n.factorial, ← ENNReal.ofReal_natCast m.factorial,
        ← ENNReal.ofReal_natCast (n - m - 1).factorial,
        ← ENNReal.ofReal_mul (pow_nonneg hv0 m), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hfm, hfk]
    rw [← mul_assoc, hcoeff, mul_assoc]
  · rw [Set.indicator_of_notMem hv, mul_zero,
      show betaPDF ((m : ℝ) + 1) ((n : ℝ) - m) v = 0 by
        rcases le_or_gt v 0 with hle | hgt
        · exact betaPDF_eq_zero_of_nonpos hle
        · exact betaPDF_eq_zero_of_one_le (not_lt.mp fun hlt ↦ hv ⟨hgt, hlt⟩),
      zero_mul]

/-- **Joint Beta-independent rescaling law of lower uniform order statistics.**
For `n` independent `uniformMeasure 0 1` variables and `m < n`, the `(m + 1)`-st order statistic
`U_(m)` and the rescaled lower order statistics `i ↦ U_(i) / U_(m)` are independent, with
`U_(m) ~ betaMeasure (m + 1) (n - m)` and the rescaled tuple distributed as the order statistics
of `m` independent `uniformMeasure 0 1` variables. -/
theorem map_lowerOrderStatRescale_pi_uniformMeasure (m n : ℕ) (hm : m < n) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (lowerOrderStatRescale m n hm) =
      (betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)).prod
        ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (fun y i ↦ TauCeti.orderStatistic i y)) := by
  let _ : IsProbabilityMeasure (betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)) :=
    isProbabilityMeasureBeta (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr hm))
  let _ := isProb_map_orderStat m; let _ := isProb_map_orderStat (n - m - 1)
  let π : ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) → ℝ × (Fin m → ℝ) := Prod.map id Prod.fst
  rw [show lowerOrderStatRescale m n hm = π ∘ orderStatSplitRescale m n hm from rfl,
    ← Measure.map_map (measurable_id.prodMap measurable_fst)
      (measurable_orderStatSplitRescale m n hm),
    map_orderStatSplitRescale_pi_uniformMeasure m n hm,
    ← Measure.map_prod_map (betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)) _ measurable_id measurable_fst,
    Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]

/-- **Exact Beta marginal law of the `(m + 1)`-st uniform order statistic.** -/
theorem map_orderStatistic_pi_uniformMeasure (m n : ℕ) (hm : m < n) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (TauCeti.orderStatistic ⟨m, hm⟩) =
      betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m) := by
  let _ := isProb_map_orderStat m
  rw [show TauCeti.orderStatistic ⟨m, hm⟩ = Prod.fst ∘ lowerOrderStatRescale m n hm from rfl,
    ← Measure.map_map measurable_fst (measurable_lowerOrderStatRescale m n hm),
    map_lowerOrderStatRescale_pi_uniformMeasure m n hm,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- **Independence of the rescaled lower order statistics from the upper tail.**
The rescaled lower block `i ↦ U_(i) / U_(m)` is independent of the upper-tail pair
`(U_(m), upperOrderStats m n hm)`. -/
theorem map_lowerRescale_prod_upperTail_pi_uniformMeasure (m n : ℕ) (hm : m < n) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ ((lowerOrderStatRescale m n hm x).2,
          (TauCeti.orderStatistic ⟨m, hm⟩ x, upperOrderStats m n hm x))) =
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (fun y i ↦ TauCeti.orderStatistic i y)).prod
        ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (fun x ↦ (TauCeti.orderStatistic ⟨m, hm⟩ x, upperOrderStats m n hm x))) := by
  let μn := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let μm := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  let μk := Measure.pi fun _ : Fin (n - m - 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  let Sm : (Fin m → ℝ) → (Fin m → ℝ) := fun y i ↦ TauCeti.orderStatistic i y
  let Sk : (Fin (n - m - 1) → ℝ) → (Fin (n - m - 1) → ℝ) := fun z j ↦ TauCeti.orderStatistic j z
  let βm := betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)
  let _ : IsProbabilityMeasure βm :=
    isProbabilityMeasureBeta (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr hm))
  let _ := isProb_map_orderStat m; let _ := isProb_map_orderStat (n - m - 1)
  let tailMap : ℝ × (Fin (n - m - 1) → ℝ) → ℝ × (Fin (n - m - 1) → ℝ) :=
    fun q ↦ (q.1, fun j ↦ q.1 + (1 - q.1) * q.2 j)
  have htailMap : Measurable tailMap := measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
    measurable_fst.add ((measurable_const.sub measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)))
  let swap : ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) →
      (Fin m → ℝ) × (ℝ × (Fin (n - m - 1) → ℝ)) := fun p ↦ (p.2.1, (p.1, p.2.2))
  have hswap : Measurable swap := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hne1_ae : ∀ᵐ x ∂μn, TauCeti.orderStatistic ⟨m, hm⟩ x ≠ 1 :=
    (ae_of_ae_map (TauCeti.measurable_orderStatistic ⟨m, hm⟩).aemeasurable (by
      rw [map_orderStatistic_pi_uniformMeasure m n hm]
      exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _ :
        ∀ᵐ r ∂(μn.map (TauCeti.orderStatistic ⟨m, hm⟩)), r ∈ Ioo (0 : ℝ) 1)).mono
      fun _ hr ↦ hr.2.ne
  have hfull_ae :
      (fun x ↦ ((lowerOrderStatRescale m n hm x).2,
          (TauCeti.orderStatistic ⟨m, hm⟩ x, upperOrderStats m n hm x))) =ᵐ[μn]
        (Prod.map id tailMap ∘ swap) ∘ orderStatSplitRescale m n hm :=
    hne1_ae.mono fun x hx ↦ Prod.ext rfl (Prod.ext rfl (upperOrderStats_eq_add_smul m n hm hx))
  have htail_ae : (fun x ↦ (TauCeti.orderStatistic ⟨m, hm⟩ x, upperOrderStats m n hm x)) =ᵐ[μn]
      (tailMap ∘ Prod.map id Prod.snd) ∘ orderStatSplitRescale m n hm :=
    hne1_ae.mono fun x hx ↦ Prod.ext rfl (upperOrderStats_eq_add_smul m n hm hx)
  have hLHS :
      μn.map (fun x ↦ ((lowerOrderStatRescale m n hm x).2,
          (TauCeti.orderStatistic ⟨m, hm⟩ x, upperOrderStats m n hm x))) =
        ((βm.prod ((μm.map Sm).prod (μk.map Sk))).map swap).map (Prod.map id tailMap) := by
    rw [Measure.map_congr hfull_ae, ← Measure.map_map ((measurable_id.prodMap htailMap).comp hswap)
        (measurable_orderStatSplitRescale m n hm),
      map_orderStatSplitRescale_pi_uniformMeasure m n hm,
      ← Measure.map_map (measurable_id.prodMap htailMap) hswap]
  have htail_map : μn.map (fun x ↦ (TauCeti.orderStatistic ⟨m, hm⟩ x, upperOrderStats m n hm x)) =
      (βm.prod (μk.map Sk)).map tailMap := by
    rw [Measure.map_congr htail_ae,
      ← Measure.map_map (htailMap.comp (measurable_id.prodMap measurable_snd))
        (measurable_orderStatSplitRescale m n hm),
      map_orderStatSplitRescale_pi_uniformMeasure m n hm,
      ← Measure.map_map htailMap (measurable_id.prodMap measurable_snd),
      ← Measure.map_prod_map βm ((μm.map Sm).prod (μk.map Sk)) measurable_id measurable_snd,
      Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]
  have hswap_law : (βm.prod ((μm.map Sm).prod (μk.map Sk))).map swap =
      (μm.map Sm).prod (βm.prod (μk.map Sk)) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hswap (hs.prod ht), Measure.prod_apply (hswap (hs.prod ht))]
    simp_rw [show ∀ r : ℝ, ((μm.map Sm).prod (μk.map Sk)) (Prod.mk r ⁻¹' (swap ⁻¹' (s ×ˢ t))) =
        (μm.map Sm) s * (μk.map Sk) (Prod.mk r ⁻¹' t) from fun r ↦ by
      rw [show Prod.mk r ⁻¹' (swap ⁻¹' (s ×ˢ t)) = s ×ˢ (Prod.mk r ⁻¹' t) by
        ext ⟨_, _⟩; simp [swap], Measure.prod_prod],
      lintegral_const_mul _ (measurable_measure_prodMk_left ht), Measure.prod_apply ht]
  rw [hLHS, htail_map, hswap_law, ← Measure.map_prod_map (μm.map Sm) (βm.prod (μk.map Sk))
    measurable_id htailMap, Measure.map_id]

private lemma orderStatistic_comp_monotone {k : ℕ} {f : ℝ → ℝ} (hf : Monotone f)
    (x : Fin k → ℝ) (i : Fin k) :
    TauCeti.orderStatistic i (f ∘ x) = f (TauCeti.orderStatistic i x) := by
  have hmono : Monotone ((f ∘ x) ∘ ⇑(Tuple.sort x)) := hf.comp (Tuple.monotone_sort x)
  rw [← TauCeti.orderStatistic_comp_perm i (f ∘ x) (Tuple.sort x), TauCeti.orderStatistic_def,
    Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.refl_apply, Function.comp_apply,
    Function.comp_apply, TauCeti.orderStatistic_def]

private lemma map_smul_uniformMeasure_zero_one {r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun t ↦ r * t) =
      TauCeti.Probability.uniformMeasure 0 r := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul r) hs, TauCeti.Probability.uniformMeasure_apply,
    TauCeti.Probability.uniformMeasure_apply, sub_zero, sub_zero, ENNReal.ofReal_one, inv_one,
    one_mul]
  have hpre : (fun t : ℝ ↦ r • t) ⁻¹' (s ∩ Ioc 0 r) = (fun t : ℝ ↦ r * t) ⁻¹' s ∩ Ioc 0 1 := by
    ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, smul_eq_mul]
    exact ⟨fun ⟨hts, h0, hr1⟩ ↦
        ⟨hts, pos_of_mul_pos_right h0 hr.le, (mul_le_iff_le_one_right hr).mp hr1⟩,
      fun ⟨hts, h0, ht1⟩ ↦ ⟨hts, mul_pos hr h0, (mul_le_iff_le_one_right hr).mpr ht1⟩⟩
  change volume ((fun t : ℝ ↦ r * t) ⁻¹' s ∩ Ioc 0 1) = (ENNReal.ofReal r)⁻¹ * volume (s ∩ Ioc 0 r)
  rw [← hpre, Measure.addHaar_preimage_smul volume hr.ne', Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr hr), ENNReal.ofReal_inv_of_pos hr]

private lemma map_affine_uniformMeasure_zero_one {r : ℝ} (hr : r < 1) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ r + (1 - r) * u) =
      TauCeti.Probability.uniformMeasure r 1 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hmeas : Measurable (fun u : ℝ ↦ r + (1 - r) * u) :=
    measurable_const.add (measurable_const_mul (1 - r))
  ext s hs
  rw [Measure.map_apply hmeas hs, TauCeti.Probability.uniformMeasure_apply,
    TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hpre : (fun u : ℝ ↦ (1 - r) • u) ⁻¹' ((fun z : ℝ ↦ r +ᵥ z) ⁻¹' (s ∩ Ioc r 1)) =
      (fun u : ℝ ↦ r + (1 - r) * u) ⁻¹' s ∩ Ioc 0 1 := by
    ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, vadd_eq_add, smul_eq_mul]
    exact ⟨fun ⟨hus, _, _⟩ ↦ ⟨hus, pos_of_mul_pos_right (by linarith) h1r.le, by nlinarith⟩,
      fun ⟨hus, _, _⟩ ↦ ⟨hus, by nlinarith, by nlinarith⟩⟩
  change volume ((fun u : ℝ ↦ r + (1 - r) * u) ⁻¹' s ∩ Ioc 0 1) = _
  rw [← hpre, Measure.addHaar_preimage_smul volume h1r.ne', measure_preimage_vadd volume r,
    Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr h1r), ENNReal.ofReal_inv_of_pos h1r]

/-- **Conditional uniform law given the pivot `U_(m) = r`.**
Disintegrating the joint law of `(U_(m), lowerOrderStats m n hm.le, upperOrderStats m n hm)`
against `U_(m) ~ betaMeasure (m + 1) (n - m)` yields, for each `r ∈ (0, 1)`, the independent
product of the order-statistic laws of `m` i.i.d. `uniformMeasure 0 r` variables and
`n - m - 1` i.i.d. `uniformMeasure r 1` variables. -/
theorem measure_pivot_lower_upper_pi_uniformMeasure (m n : ℕ) (hm : m < n)
    {A : Set (ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)))} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
        {x | (TauCeti.orderStatistic ⟨m, hm⟩ x,
          (lowerOrderStats m n hm.le x, upperOrderStats m n hm x)) ∈ A} =
      ∫⁻ r,
        (((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 r).map
            (fun y i ↦ TauCeti.orderStatistic i y)).prod
          ((Measure.pi fun _ : Fin (n - m - 1) ↦ TauCeti.Probability.uniformMeasure r 1).map
            (fun z j ↦ TauCeti.orderStatistic j z)))
          (Prod.mk r ⁻¹' A)
        ∂(betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)) := by
  let μn := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let μm := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  let μk := Measure.pi fun _ : Fin (n - m - 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  let Sm : (Fin m → ℝ) → (Fin m → ℝ) := fun y i ↦ TauCeti.orderStatistic i y
  let Sk : (Fin (n - m - 1) → ℝ) → (Fin (n - m - 1) → ℝ) := fun z j ↦ TauCeti.orderStatistic j z
  let βm := betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)
  let _ : IsProbabilityMeasure βm :=
    isProbabilityMeasureBeta (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr hm))
  let _ := isProb_map_orderStat m; let _ := isProb_map_orderStat (n - m - 1)
  let Rmap : ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) →
      ℝ × ((Fin m → ℝ) × (Fin (n - m - 1) → ℝ)) :=
    fun p ↦ (p.1, (p.1 • p.2.1, fun j ↦ p.1 + (1 - p.1) * p.2.2 j))
  have hRmap : Measurable Rmap := measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun i ↦ measurable_fst.mul
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_fst.add ((measurable_const.sub measurable_fst).mul
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))))
  have hne01_ae : ∀ᵐ x ∂μn,
      TauCeti.orderStatistic ⟨m, hm⟩ x ≠ 0 ∧ TauCeti.orderStatistic ⟨m, hm⟩ x ≠ 1 := by
    have hmem : ∀ᵐ r ∂(μn.map (TauCeti.orderStatistic ⟨m, hm⟩)), r ∈ Ioo (0 : ℝ) 1 := by
      rw [map_orderStatistic_pi_uniformMeasure m n hm]
      exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _
    exact (ae_of_ae_map (TauCeti.measurable_orderStatistic ⟨m, hm⟩).aemeasurable hmem).mono
      fun _ hr ↦ ⟨hr.1.ne', hr.2.ne⟩
  have hreconst_ae :
      (fun x ↦ (TauCeti.orderStatistic ⟨m, hm⟩ x,
          (lowerOrderStats m n hm.le x, upperOrderStats m n hm x))) =ᵐ[μn]
        Rmap ∘ orderStatSplitRescale m n hm :=
    hne01_ae.mono fun x ⟨hx0, hx1⟩ ↦ Prod.ext rfl (Prod.ext (lowerOrderStats_eq_smul_snd m n hm hx0)
      (upperOrderStats_eq_add_smul m n hm hx1))
  have hLHS : μn {x | (TauCeti.orderStatistic ⟨m, hm⟩ x,
      (lowerOrderStats m n hm.le x, upperOrderStats m n hm x)) ∈ A} =
      ∫⁻ r, ((μm.map Sm).prod (μk.map Sk))
        ((fun q : (Fin m → ℝ) × (Fin (n - m - 1) → ℝ) ↦
          (r • q.1, fun j ↦ r + (1 - r) * q.2 j)) ⁻¹' (Prod.mk r ⁻¹' A)) ∂βm := by
    have hm_joint : Measurable (fun x ↦ (TauCeti.orderStatistic ⟨m, hm⟩ x,
        (lowerOrderStats m n hm.le x, upperOrderStats m n hm x))) :=
      (TauCeti.measurable_orderStatistic ⟨m, hm⟩).prodMk
        ((measurable_lowerOrderStats m n hm.le).prodMk (measurable_upperOrderStats m n hm))
    have hmap_lhs : μn {x | (TauCeti.orderStatistic ⟨m, hm⟩ x,
        (lowerOrderStats m n hm.le x, upperOrderStats m n hm x)) ∈ A} =
        (μn.map (fun x ↦ (TauCeti.orderStatistic ⟨m, hm⟩ x,
          (lowerOrderStats m n hm.le x, upperOrderStats m n hm x)))) A := by
      rw [Measure.map_apply hm_joint hA]; rfl
    rw [hmap_lhs, Measure.map_congr hreconst_ae,
      ← Measure.map_map hRmap (measurable_orderStatSplitRescale m n hm),
      map_orderStatSplitRescale_pi_uniformMeasure m n hm,
      Measure.map_apply hRmap hA, Measure.prod_apply (hRmap hA)]; rfl
  rw [hLHS]
  refine lintegral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)] with r hr
  have hf_meas : Measurable (fun w : Fin m → ℝ ↦ r • w) := measurable_const_smul r
  have hg_meas : Measurable (fun z : Fin (n - m - 1) → ℝ ↦ fun j ↦ r + (1 - r) * z j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.add ((measurable_const_mul (1 - r)).comp
      (measurable_pi_apply j))
  have hlo : (μm.map Sm).map (fun w : Fin m → ℝ ↦ r • w) =
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 r).map Sm := by
    have hcomm : (fun w : Fin m → ℝ ↦ r • w) ∘ Sm = Sm ∘ (fun y i ↦ r * y i) := by
      ext y i; exact (orderStatistic_comp_monotone (monotone_id.const_mul hr.1.le) y i).symm
    have hsf : ∀ _ : Fin m,
        SigmaFinite ((TauCeti.Probability.uniformMeasure 0 1).map (fun t ↦ r * t)) :=
      fun _ ↦ by rw [map_smul_uniformMeasure_zero_one hr.1]; infer_instance
    rw [Measure.map_map hf_meas (by fun_prop : Measurable Sm), hcomm,
      ← Measure.map_map (by fun_prop : Measurable Sm) (by fun_prop),
      Measure.pi_map_pi (fun _ ↦ (measurable_const_mul r).aemeasurable)]
    simp_rw [map_smul_uniformMeasure_zero_one hr.1]
  have hhi : (μk.map Sk).map (fun z : Fin (n - m - 1) → ℝ ↦ fun j ↦ r + (1 - r) * z j) =
      (Measure.pi fun _ : Fin (n - m - 1) ↦ TauCeti.Probability.uniformMeasure r 1).map Sk := by
    have hmono : Monotone (fun u : ℝ ↦ r + (1 - r) * u) :=
      fun _ _ h ↦ add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr.2.le)) r
    have hcomm : (fun z : Fin (n - m - 1) → ℝ ↦ fun j ↦ r + (1 - r) * z j) ∘ Sk =
        Sk ∘ (fun y : Fin (n - m - 1) → ℝ ↦ fun j ↦ r + (1 - r) * y j) := by
      ext y j; exact (orderStatistic_comp_monotone hmono y j).symm
    have haff_m : Measurable (fun u : ℝ ↦ r + (1 - r) * u) :=
      measurable_const.add (measurable_const_mul (1 - r))
    have haff_pi : Measurable (fun y : Fin (n - m - 1) → ℝ ↦ fun j ↦ r + (1 - r) * y j) :=
      measurable_pi_iff.mpr fun j ↦ haff_m.comp (measurable_pi_apply j)
    have hsf : ∀ _ : Fin (n - m - 1),
        SigmaFinite ((TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ r + (1 - r) * u)) :=
      fun _ ↦ by rw [map_affine_uniformMeasure_zero_one hr.2]; infer_instance
    rw [Measure.map_map hg_meas (by fun_prop : Measurable Sk), hcomm,
      ← Measure.map_map (by fun_prop : Measurable Sk) haff_pi,
      Measure.pi_map_pi (fun _ ↦ haff_m.aemeasurable)]
    simp_rw [map_affine_uniformMeasure_zero_one hr.2]
  have hsfin :
      SFinite ((μk.map Sk).map (fun z : Fin (n - m - 1) → ℝ ↦ fun j ↦ r + (1 - r) * z j)) := by
    rw [hhi]; infer_instance
  rw [← hlo, ← hhi, Measure.map_prod_map (μm.map Sm) (μk.map Sk) hf_meas hg_meas,
    Measure.map_apply (hf_meas.prodMap hg_meas) (measurable_prodMk_left hA)]; rfl

/-! ### Exact log-Beta density, general supremum, and Stirling bounds -/

/-- Explicit formula for the log-Beta density `exp y * betaPDFReal a b (exp y)` on `(-∞, 0)`. -/
theorem exp_mul_betaPDFReal_exp {a b y : ℝ} (hy : y < 0) :
    Real.exp y * betaPDFReal a b (Real.exp y) =
      1 / beta a b * Real.exp (a * y) * (1 - Real.exp y) ^ (b - 1) := by
  have hexp_mem : Real.exp y ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos y, Real.exp_lt_one_iff.mpr hy⟩
  rw [betaPDFReal, ite_eq_left ⟨hexp_mem.1, hexp_mem.2⟩]
  calc
    Real.exp y * (1 / beta a b * (Real.exp y) ^ (a - 1) * (1 - Real.exp y) ^ (b - 1))
        = 1 / beta a b * ((Real.exp y) ^ (a - 1) * Real.exp y) * (1 - Real.exp y) ^ (b - 1) := by
      ring
    _ = 1 / beta a b * (Real.exp y) ^ a * (1 - Real.exp y) ^ (b - 1) := by
      rw [← Real.rpow_add_one (Real.exp_pos y).ne', sub_add_cancel]
    _ = 1 / beta a b * Real.exp (a * y) * (1 - Real.exp y) ^ (b - 1) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm y a]

/-- Exact pushforward density of `betaMeasure a b` under `Real.log` for arbitrary real
parameters `a, b : ℝ`. -/
theorem map_log_betaMeasure_eq_withDensity (a b : ℝ) :
    (betaMeasure a b).map Real.log =
      volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp y * betaPDFReal a b (Real.exp y))) := by
  ext s hs
  rw [Measure.map_apply Real.measurable_log hs,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo,
    withDensity_apply _ (Real.measurable_log hs),
    Measure.restrict_restrict (Real.measurable_log hs), withDensity_apply _ hs]
  have himg : Real.exp '' (s ∩ Iio (0 : ℝ)) = Real.log ⁻¹' s ∩ Ioo (0 : ℝ) 1 := by
    ext v; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Iio, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨z, ⟨hzs, hz0⟩, hze⟩ ↦ hze ▸
      ⟨by rwa [Real.log_exp], Real.exp_pos z, Real.exp_lt_one_iff.mpr hz0⟩,
      fun ⟨hvs, hv0, hv1⟩ ↦ ⟨Real.log v, ⟨hvs, Real.log_neg hv0 hv1⟩, Real.exp_log hv0⟩⟩
  rw [← himg, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (hs.inter measurableSet_Iio)
    (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _),
    setLIntegral_congr_fun (hs.inter measurableSet_Iio) fun z _ ↦ by
      rw [betaPDF, ← ENNReal.ofReal_mul (Real.exp_pos z).le],
    ← lintegral_inter_add_sdiff _ s measurableSet_Iio,
    setLIntegral_congr_fun (hs.diff measurableSet_Iio) (fun z hz ↦ by
      have hge : 1 ≤ Real.exp z := Real.one_le_exp (not_lt.mp hz.2)
      rw [betaPDFReal, ite_eq_right (fun h : 0 < Real.exp z ∧ Real.exp z < 1 ↦ by linarith [h.2]),
        mul_zero, ENNReal.ofReal_zero]), lintegral_zero, add_zero]

private lemma beta_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < beta a b :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

private lemma beta_one_eq_inv {a : ℝ} (ha : 0 < a) : beta a 1 = a⁻¹ := by
  rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']
  field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne']

private lemma rpow_mul_one_sub_rpow_ratio {a c v : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    ((a + c) * v / a) ^ a * ((a + c) * (1 - v) / c) ^ c =
      (v ^ a * (1 - v) ^ c) / ((a / (a + c)) ^ a * (c / (a + c)) ^ c) := by
  have hac : 0 < a + c := add_pos ha hc
  rw [show (a + c) * v / a = v / (a / (a + c)) by field_simp [ha.ne', hac.ne'],
    show (a + c) * (1 - v) / c = (1 - v) / (c / (a + c)) by field_simp [hc.ne', hac.ne'],
    Real.div_rpow hv.1.le (div_pos ha hac).le,
    Real.div_rpow (sub_pos.mpr hv.2).le (div_pos hc hac).le]; ring

private lemma rpow_mul_one_sub_rpow_lt_of_ne {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hne : v ≠ a / (a + c)) :
    v ^ a * (1 - v) ^ c < (a / (a + c)) ^ a * (c / (a + c)) ^ c := by
  have hac : 0 < a + c := add_pos ha hc
  have hx1 : 0 < (a + c) * v / a := div_pos (mul_pos hac hv.1) ha
  have hx2 : 0 < (a + c) * (1 - v) / c := div_pos (mul_pos hac (sub_pos.mpr hv.2)) hc
  have hx1_ne : (a + c) * v / a ≠ 1 := fun heq ↦ hne <| by
    rw [div_eq_iff ha.ne', one_mul] at heq; exact (eq_div_iff hac.ne').mpr (by linarith)
  have hsum : a * Real.log ((a + c) * v / a) + c * Real.log ((a + c) * (1 - v) / c) < 0 := by
    have h1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx1 hx1_ne) ha
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx2) hc.le
    have : a * ((a + c) * v / a - 1) + c * ((a + c) * (1 - v) / c - 1) = 0 := by
      field_simp [ha.ne', hc.ne']; ring
    linarith
  have hprod_lt : ((a + c) * v / a) ^ a * ((a + c) * (1 - v) / c) ^ c < 1 := by
    rw [Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hx2, mul_comm (Real.log _),
      mul_comm (Real.log _), ← Real.exp_add]
    exact (Real.exp_lt_exp.mpr hsum).trans_eq Real.exp_zero
  rwa [rpow_mul_one_sub_rpow_ratio ha hc hv, div_lt_one (by positivity)] at hprod_lt

private lemma rpow_mul_one_sub_rpow_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    v ^ a * (1 - v) ^ c ≤ (a / (a + c)) ^ a * (c / (a + c)) ^ c := by
  by_cases hne : v = a / (a + c)
  · have h1v : 1 - a / (a + c) = c / (a + c) := by field_simp [(add_pos ha hc).ne']; ring
    rw [hne, h1v]
  · exact (rpow_mul_one_sub_rpow_lt_of_ne ha hc hv hne).le

/-- Explicit formula for `v * betaPDFReal a 1 v` on `(0, 1)`. -/
theorem mul_betaPDFReal_one_eq {a v : ℝ} (ha : 0 < a) (hv : v ∈ Ioo (0 : ℝ) 1) :
    v * betaPDFReal a 1 v = a * v ^ a := by
  rw [betaPDFReal, ite_eq_left ⟨hv.1, hv.2⟩, beta_one_eq_inv ha, one_div, inv_inv, sub_self,
    Real.rpow_zero, mul_one, mul_left_comm, mul_comm v, ← Real.rpow_add_one hv.1.ne',
    sub_add_cancel]

/-- Uniform upper bound `v * betaPDFReal a 1 v ≤ a` for all `v : ℝ` when `a > 0`. -/
theorem mul_betaPDFReal_one_le {a : ℝ} (ha : 0 < a) (v : ℝ) :
    v * betaPDFReal a 1 v ≤ a := by
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · rw [mul_betaPDFReal_one_eq ha hv]; nlinarith [Real.rpow_le_one hv.1.le hv.2.le ha.le]
  · rw [betaPDFReal, ite_eq_right (fun h : 0 < v ∧ v < 1 ↦ hv h), mul_zero]; exact ha.le

/-- When `b = 1`, `v * betaPDFReal a 1 v` approaches its supremum `a` as `v → 1⁻`. -/
theorem tendsto_mul_betaPDFReal_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun v ↦ v * betaPDFReal a 1 v) (𝓝[<] 1) (𝓝 a) := by
  have h1 : Tendsto (fun v : ℝ ↦ a * v ^ a) (𝓝 1) (𝓝 (a * (1 : ℝ) ^ a)) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)).tendsto.const_mul a
  simp only [Real.one_rpow, mul_one] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
  exact (mul_betaPDFReal_one_eq ha hv).symm

/-- **Canonical global log-Beta density bound for arbitrary real `a > 0` and `b ≥ 1`.**
For every `v : ℝ`,
`v * betaPDFReal a b v ≤ (1 / beta a b) * (a / (a + b - 1)) ^ a * ((b - 1) / (a + b - 1)) ^ (b - 1)`
(with `0 ^ 0 = 1` when `b = 1`). -/
theorem mul_betaPDFReal_le {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (v : ℝ) :
    v * betaPDFReal a b v ≤
      1 / beta a b * (a / (a + b - 1)) ^ a * ((b - 1) / (a + b - 1)) ^ (b - 1) := by
  rcases eq_or_lt_of_le hb with rfl | hb1
  · rw [show 1 / beta a 1 * (a / (a + 1 - 1)) ^ a * ((1 - 1) / (a + 1 - 1)) ^ (1 - 1 : ℝ) = a by
      rw [beta_one_eq_inv ha, one_div, inv_inv, add_sub_cancel_right, div_self ha.ne',
        Real.one_rpow, sub_self, Real.rpow_zero, mul_one, mul_one]]
    exact mul_betaPDFReal_one_le ha v
  · have hbeta_pos : 0 < beta a b := beta_pos_of_pos ha (by linarith)
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · rw [show v * betaPDFReal a b v = 1 / beta a b * (v ^ a * (1 - v) ^ (b - 1)) by
        rw [betaPDFReal, ite_eq_left ⟨hv.1, hv.2⟩,
          show v ^ a = v ^ (a - 1) * v by rw [← Real.rpow_add_one hv.1.ne', sub_add_cancel]]
        ring, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [add_sub_assoc] using rpow_mul_one_sub_rpow_le ha (sub_pos.mpr hb1) hv
    · rw [betaPDFReal, ite_eq_right (fun h : 0 < v ∧ v < 1 ↦ hv h), mul_zero]
      have : 0 < b - 1 := sub_pos.mpr hb1
      have : 0 < a + b - 1 := by linarith
      positivity

/-- **Exact attainment at the unique maximizer `v_* = a / (a + b - 1)` when `a > 0, b > 1`.** -/
theorem mul_betaPDFReal_mode {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    (a / (a + b - 1)) * betaPDFReal a b (a / (a + b - 1)) =
      1 / beta a b * (a / (a + b - 1)) ^ a * ((b - 1) / (a + b - 1)) ^ (b - 1) := by
  have hac : 0 < a + b - 1 := by linarith
  have hv0 : 0 < a / (a + b - 1) := div_pos ha hac
  have h1v : 1 - a / (a + b - 1) = (b - 1) / (a + b - 1) := by field_simp [hac.ne']; ring
  rw [betaPDFReal, ite_eq_left ⟨hv0, (div_lt_one hac).mpr (by linarith)⟩, h1v,
    show (a / (a + b - 1)) ^ a = (a / (a + b - 1)) ^ (a - 1) * (a / (a + b - 1)) by
      rw [← Real.rpow_add_one hv0.ne', sub_add_cancel]]
  ring

/-- **Strict uniqueness of the global maximizer `a / (a + b - 1)` for `a > 0, b > 1`.** -/
theorem mul_betaPDFReal_lt_of_ne {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hne : v ≠ a / (a + b - 1)) :
    v * betaPDFReal a b v <
      1 / beta a b * (a / (a + b - 1)) ^ a * ((b - 1) / (a + b - 1)) ^ (b - 1) := by
  have hbeta_pos : 0 < beta a b := beta_pos_of_pos ha (by linarith)
  rw [show v * betaPDFReal a b v = 1 / beta a b * (v ^ a * (1 - v) ^ (b - 1)) by
    rw [betaPDFReal, ite_eq_left ⟨hv.1, hv.2⟩,
      show v ^ a = v ^ (a - 1) * v by rw [← Real.rpow_add_one hv.1.ne', sub_add_cancel]]; ring,
    mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hbeta_pos)
  simpa [add_sub_assoc] using rpow_mul_one_sub_rpow_lt_of_ne ha (sub_pos.mpr hb) hv
    (by simpa [add_sub_assoc] using hne)

private lemma factorial_eq_stirlingSeq_mul {r : ℕ} (hr : r ≠ 0) :
    (r.factorial : ℝ) =
      Stirling.stirlingSeq r * (Real.sqrt (2 * r) * ((r : ℝ) / Real.exp 1) ^ r) := by
  have : Real.sqrt (2 * r) * ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by
    have : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr); positivity
  rw [Stirling.stirlingSeq, div_mul_cancel₀ _ this]

/-- **Sharp Stirling upper bound on the log-Beta density for integer parameters `(m + 1, n - m)`.**
Whenever `m + 1 < n`, for every `v : ℝ`,
`v * betaPDFReal (m + 1) (n - m) v ≤ √((m + 1) * n / (2 * π * (n - m - 1)))`. -/
theorem mul_betaPDFReal_nat_le_sqrt_div_two_pi {m n : ℕ} (hm : m + 1 < n) (v : ℝ) :
    v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤
      Real.sqrt (((m : ℝ) + 1) * n / (2 * Real.pi * (n - m - 1))) := by
  set a := m + 1; set k := n - m - 1
  have ha_pos : 0 < a := Nat.succ_pos m
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := by omega
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_cast : (k : ℝ) = (n : ℝ) - m - 1 := by
    have : (k : ℝ) + m + 1 = n := by exact_mod_cast (by omega : k + m + 1 = n)
    linarith
  have hb_ge : (1 : ℝ) ≤ (n : ℝ) - m := by
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
    linarith
  have hgen := mul_betaPDFReal_le (a := (m : ℝ) + 1) (b := (n : ℝ) - m) (by positivity) hb_ge v
  have hsup_eq :
      1 / beta ((m : ℝ) + 1) ((n : ℝ) - m) *
          (((m : ℝ) + 1) / (((m : ℝ) + 1) + ((n : ℝ) - m) - 1)) ^ ((m : ℝ) + 1) *
          ((((n : ℝ) - m) - 1) / (((m : ℝ) + 1) + ((n : ℝ) - m) - 1)) ^ (((n : ℝ) - m) - 1) =
        (a : ℝ) * ((n.factorial : ℝ) / ((a.factorial : ℝ) * (k.factorial : ℝ))) *
          ((a : ℝ) ^ a * (k : ℝ) ^ k / (n : ℝ) ^ n) := by
    rw [show ((m : ℝ) + 1) + ((n : ℝ) - m) - 1 = (n : ℝ) by ring, ← hk_cast,
      beta_nat_eq_factorial m n (by omega), one_div_div, show ((m : ℝ) + 1) = (a : ℝ) by simp [a],
      Real.rpow_natCast, Real.rpow_natCast,
      show ((n - m - 1).factorial : ℝ) = (k.factorial : ℝ) from rfl,
      show (a.factorial : ℝ) = (a : ℝ) * (m.factorial : ℝ) by simp [a, Nat.factorial_succ],
      div_pow, div_pow, show (n : ℝ) ^ n = (n : ℝ) ^ a * (n : ℝ) ^ k by
        rw [← pow_add, show a + k = n by omega]]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [ha'.ne', hfm, hfk, hn'.ne']
  have hsa : 0 < Stirling.stirlingSeq a := by simpa [a] using Stirling.stirlingSeq'_pos m
  have hpi_le_sk : Real.sqrt Real.pi ≤ Stirling.stirlingSeq k :=
    Stirling.sqrt_pi_le_stirlingSeq hk_pos.ne'
  have hsk : 0 < Stirling.stirlingSeq k :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) hpi_le_sk
  have hstirl_eq :
      (a : ℝ) * ((n.factorial : ℝ) / ((a.factorial : ℝ) * (k.factorial : ℝ))) *
          ((a : ℝ) ^ a * (k : ℝ) ^ k / (n : ℝ) ^ n) =
        Real.sqrt ((a : ℝ) * n / (2 * k)) *
          (Stirling.stirlingSeq n / (Stirling.stirlingSeq a * Stirling.stirlingSeq k)) := by
    rw [factorial_eq_stirlingSeq_mul hn_pos.ne', factorial_eq_stirlingSeq_mul ha_pos.ne',
      factorial_eq_stirlingSeq_mul hk_pos.ne']
    have hsqrt : (a : ℝ) * Real.sqrt (2 * n) / (Real.sqrt (2 * a) * Real.sqrt (2 * k)) =
        Real.sqrt ((a : ℝ) * n / (2 * k)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul ha'.le, Real.sqrt_mul (by norm_num),
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
      field_simp [(by positivity : Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt a ≠ 0),
        (by positivity : Real.sqrt k ≠ 0)]
      exact (Real.sq_sqrt ha'.le).symm
    rw [← hsqrt, div_pow, div_pow, div_pow, show (Real.exp 1) ^ n =
        (Real.exp 1) ^ a * (Real.exp 1) ^ k by rw [← pow_add, show a + k = n by omega]]
    field_simp [hsa.ne', hsk.ne', (by positivity : Real.sqrt (2 * a) ≠ 0),
      (by positivity : Real.sqrt (2 * k) ≠ 0), ha'.ne', hk'.ne', hn'.ne', (Real.exp_pos 1).ne']
  have hsn_le_sa : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq a := by
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel ha_pos,
      Nat.sub_add_cancel hn_pos] using Stirling.stirlingSeq'_antitone (by omega : a - 1 ≤ n - 1)
  have hratio : Stirling.stirlingSeq n / (Stirling.stirlingSeq a * Stirling.stirlingSeq k) ≤
      1 / Real.sqrt Real.pi := by
    rw [div_le_div_iff₀ (mul_pos hsa hsk) (Real.sqrt_pos.mpr Real.pi_pos), one_mul]
    exact (mul_le_mul_of_nonneg_right hsn_le_sa (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hpi_le_sk hsa.le)
  have h_le : v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤
      Real.sqrt ((a : ℝ) * n / (2 * k)) * (1 / Real.sqrt Real.pi) :=
    (by linarith [hgen, hsup_eq, hstirl_eq] : v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤
      Real.sqrt ((a : ℝ) * n / (2 * k)) *
        (Stirling.stirlingSeq n / (Stirling.stirlingSeq a * Stirling.stirlingSeq k))).trans
      (mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _))
  refine h_le.trans_eq ?_
  rw [mul_one_div, ← Real.sqrt_div (by positivity), div_div]
  congr 1; simp only [a, Nat.cast_add, Nat.cast_one, hk_cast]; ring

/-- **Parametric ratio Stirling bound on the log-Beta density.**
For any `γ < 1` and `m < n` with `(m : ℝ) + 1 ≤ γ * n`,
`v * betaPDFReal (m + 1) (n - m) v ≤ √((m + 1) / (2 * π * (1 - γ)))`. -/
theorem mul_betaPDFReal_nat_le_of_le_mul {m n : ℕ} {γ : ℝ} (hm : m < n) (hγ : γ < 1)
    (hmn : ((m : ℝ) + 1) ≤ γ * n) (v : ℝ) :
    v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤
      Real.sqrt (((m : ℝ) + 1) / (2 * Real.pi * (1 - γ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have hlt : m + 1 < n := by
    exact_mod_cast (by nlinarith [mul_lt_mul_of_pos_right hγ hn_pos] : ((m : ℝ) + 1) < n)
  refine (mul_betaPDFReal_nat_le_sqrt_div_two_pi hlt v).trans (Real.sqrt_le_sqrt ?_)
  have hk_ge : (1 - γ) * n ≤ (n : ℝ) - m - 1 := by linarith
  have hk_pos : 0 < (n : ℝ) - m - 1 := lt_of_lt_of_le (mul_pos (sub_pos.mpr hγ) hn_pos) hk_ge
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hk_ge (by positivity : 0 ≤ ((m : ℝ) + 1) * (2 * Real.pi))]

/-- **Unconditional square-root bound on the log-Beta density for all `m < n`.**
For every `m < n` and `v : ℝ`,
`v * betaPDFReal (m + 1) (n - m) v ≤ √((m + 1) * n / (n - m))`. -/
theorem mul_betaPDFReal_nat_le_sqrt_div {m n : ℕ} (hm : m < n) (v : ℝ) :
    v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤
      Real.sqrt (((m : ℝ) + 1) * n / (n - m)) := by
  by_cases h_eq : m + 1 = n
  · have hn_cast : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h_eq.symm
    rw [show (n : ℝ) - m = 1 by linarith, div_one, hn_cast, ← sq, Real.sqrt_sq (by positivity)]
    exact mul_betaPDFReal_one_le (by positivity) v
  · have hlt : m + 1 < n := by omega
    refine (mul_betaPDFReal_nat_le_sqrt_div_two_pi hlt v).trans (Real.sqrt_le_sqrt ?_)
    have hnm_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hm)
    have hk_ge : (1 : ℝ) ≤ (n : ℝ) - m - 1 := by
      have : ((m : ℝ) + 1) + 1 ≤ n := by exact_mod_cast hlt
      linarith
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact div_le_div_of_nonneg_left (by positivity) hnm_pos (by nlinarith)

/-- **Unconditional linear upper bound `v * betaPDFReal (m + 1) (n - m) v ≤ m + 1` for all
`m < n`.** -/
theorem mul_betaPDFReal_nat_le_add_one {m n : ℕ} (hm : m < n) (v : ℝ) :
    v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤ (m : ℝ) + 1 := by
  refine (mul_betaPDFReal_nat_le_sqrt_div hm v).trans ?_
  have hnm_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hm)
  have hk_nonneg : (0 : ℝ) ≤ (n : ℝ) - m - 1 := by
    have : ((m : ℝ) + 1) ≤ n := by exact_mod_cast hm
    linarith
  have := mul_nonneg (Nat.cast_nonneg m) hk_nonneg
  exact (Real.sqrt_le_sqrt ((div_le_iff₀ hnm_pos).mpr (by nlinarith))).trans_eq
    (Real.sqrt_sq (by positivity))

/-- **Corollary: `√(m + 1)` log-Beta density bound when `4 * (m + 1) ≤ 3 * n`.** -/
theorem mul_betaPDFReal_le_sqrt (m n : ℕ) (hm : m < n) (hmn : 4 * (m + 1) ≤ 3 * n) (v : ℝ) :
    v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤ Real.sqrt ((m : ℝ) + 1) := by
  have hgamma : ((m : ℝ) + 1) ≤ (3 / 4 : ℝ) * n := by
    have : 4 * ((m : ℝ) + 1) ≤ 3 * (n : ℝ) := by exact_mod_cast hmn
    linarith
  refine (mul_betaPDFReal_nat_le_of_le_mul hm (by norm_num : (3 / 4 : ℝ) < 1) hgamma v).trans
    (Real.sqrt_le_sqrt ?_)
  have := Real.pi_gt_three
  exact div_le_self (by positivity) (by linarith)

/-! ### Abstract log-Beta pushforward domination -/

/-- **Abstract upper bound on the log-Beta law by Lebesgue measure.**
If `v * betaPDFReal a b v ≤ M` for all `v ∈ (0, 1)`, then `(betaMeasure a b).map Real.log` is
bounded above by `ENNReal.ofReal M • volume`. -/
theorem map_log_betaMeasure_le_smul_volume {a b M : ℝ}
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal a b v ≤ M) :
    (betaMeasure a b).map Real.log ≤ ENNReal.ofReal M • volume := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [map_log_betaMeasure_eq_withDensity a b, withDensity_apply _ hs]
  refine (setLIntegral_mono' hs fun z _ ↦ ?_).trans_eq (setLIntegral_const s (ENNReal.ofReal M))
  by_cases hz : z < 0
  · exact ENNReal.ofReal_le_ofReal (hM _ ⟨Real.exp_pos z, Real.exp_lt_one_iff.mpr hz⟩)
  · have hge : 1 ≤ Real.exp z := Real.one_le_exp (not_lt.mp hz)
    rw [betaPDFReal, ite_eq_right (fun h : 0 < Real.exp z ∧ Real.exp z < 1 ↦ by linarith [h.2]),
      mul_zero, ENNReal.ofReal_zero]; exact bot_le

/-- Real-valued (`Measure.real`) form of `map_log_betaMeasure_le_smul_volume` on any set `s` of
finite Lebesgue measure. -/
theorem measureReal_map_log_betaMeasure_le {a b M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal a b v ≤ M)
    {s : Set ℝ} (hs : volume s ≠ ⊤) :
    ((betaMeasure a b).map Real.log).real s ≤ M * volume.real s := by
  have hfin : (ENNReal.ofReal M • (volume : Measure ℝ)) s ≠ ⊤ := by
    rw [_root_.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  exact (ENNReal.toReal_mono hfin (map_log_betaMeasure_le_smul_volume hM s)).trans_eq <| by
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]; rfl

/-- Small-ball inequality on closed intervals `[u, v]` for `log R` with `R ~ betaMeasure a b`. -/
theorem measureReal_log_betaMeasure_Icc_le {a b M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal a b v ≤ M)
    {u v : ℝ} (huv : u ≤ v) :
    ((betaMeasure a b).map Real.log).real (Icc u v) ≤ M * (v - u) := by
  refine (measureReal_map_log_betaMeasure_le hM0 hM (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans_eq ?_
  rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

private lemma measure_betaMeasure_Icc_mul_le {a b M : ℝ}
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal a b v ≤ M)
    {t₀ lam : ℝ} (ht₀ : 0 < t₀) (hlam : 1 ≤ lam) :
    betaMeasure a b (Icc t₀ (lam * t₀)) ≤ ENNReal.ofReal (M * Real.log lam) := by
  have hsub : Icc t₀ (lam * t₀) ⊆ Real.log ⁻¹' Icc (Real.log t₀) (Real.log t₀ + Real.log lam) := by
    intro r hr
    rw [Set.mem_preimage, Set.mem_Icc, add_comm,
      ← Real.log_mul (lt_of_lt_of_le zero_lt_one hlam).ne' ht₀.ne']
    exact ⟨Real.log_le_log ht₀ hr.1, Real.log_le_log (lt_of_lt_of_le ht₀ hr.1) hr.2⟩
  calc
    betaMeasure a b (Icc t₀ (lam * t₀))
        ≤ ((betaMeasure a b).map Real.log) (Icc (Real.log t₀) (Real.log t₀ + Real.log lam)) := by
      rw [Measure.map_apply Real.measurable_log measurableSet_Icc]; exact measure_mono hsub
    _ ≤ ENNReal.ofReal M * volume (Icc (Real.log t₀) (Real.log t₀ + Real.log lam)) :=
      map_log_betaMeasure_le_smul_volume hM _
    _ = ENNReal.ofReal (M * Real.log lam) := by
      rw [Real.volume_Icc, show Real.log t₀ + Real.log lam - Real.log t₀ = Real.log lam by ring,
        ← ENNReal.ofReal_mul' (Real.log_nonneg hlam), mul_comm]

/-- Multiplicative-interval bound `(betaMeasure a b).real (Icc t₀ (lam * t₀)) ≤ M * Real.log lam`.
-/
theorem measureReal_betaMeasure_Icc_mul_le {a b M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal a b v ≤ M)
    {t₀ lam : ℝ} (ht₀ : 0 < t₀) (hlam : 1 ≤ lam) :
    (betaMeasure a b).real (Icc t₀ (lam * t₀)) ≤ M * Real.log lam :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (measure_betaMeasure_Icc_mul_le hM ht₀ hlam)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hM0 (Real.log_nonneg hlam)))

/-! ### Anti-concentration for functionals of lower uniform order statistics -/

private lemma volume_le_of_sub_le {S : Set ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hdiam : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≤ z₂ → z₂ - z₁ ≤ d) :
    volume S ≤ ENNReal.ofReal d := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  · have hbdd : BddBelow S := ⟨z₀ - d, fun z hz ↦ by
      rcases le_total z z₀ with h | _ <;> [linarith [hdiam z hz z₀ hz₀ h]; linarith]⟩
    have hsub : S ⊆ Icc (sInf S) (sInf S + d) := fun z hz ↦ ⟨csInf_le hbdd hz, by
      have : z - d ≤ sInf S := le_csInf ⟨z₀, hz₀⟩ fun z' hz' ↦ by
        rcases le_total z' z with h | _ <;> [linarith [hdiam z' hz' z hz h]; linarith]
      linarith⟩
    exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc]; ring_nf)

private lemma betaMeasure_preimage_log_le {a b M d : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal a b v ≤ M)
    {s Sw : Set ℝ} (hSw_meas : MeasurableSet Sw)
    (hsub : ∀ᵐ v ∂betaMeasure a b, v ∈ s → v ∈ Real.log ⁻¹' Sw)
    (hvol : volume Sw ≤ ENNReal.ofReal d) :
    betaMeasure a b s ≤ ENNReal.ofReal (M * d) := by
  calc
    betaMeasure a b s ≤ (betaMeasure a b).map Real.log Sw := by
      rw [Measure.map_apply Real.measurable_log hSw_meas]; exact measure_mono_ae hsub
    _ ≤ ENNReal.ofReal M * volume Sw := map_log_betaMeasure_le_smul_volume hM Sw
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal d := by gcongr
    _ = ENNReal.ofReal (M * d) := by rw [← ENNReal.ofReal_mul hM0]

private lemma measureReal_preimage_rescale_le {m n : ℕ} (hm : m < n) {E : Set (Fin n → ℝ)}
    {B : Set (ℝ × (Fin m → ℝ))} (hBmeas : MeasurableSet B)
    (hE_ae : E =ᵐ[Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1]
      lowerOrderStatRescale m n hm ⁻¹' B)
    {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ w : Fin m → ℝ, StrictMono w → (∀ i, w i ∈ Ioo (0 : ℝ) 1) →
      betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m) ((Prod.mk · w) ⁻¹' B) ≤ ENNReal.ofReal c) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real E ≤ c := by
  let μn := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let μm := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  let βm := betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m)
  let σm := μm.map (fun y i ↦ TauCeti.orderStatistic i y)
  let _ : IsProbabilityMeasure βm :=
    isProbabilityMeasureBeta (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr hm))
  let _ := isProb_map_orderStat m
  have hσm_ae : ∀ᵐ w ∂σm, StrictMono w ∧ ∀ i, w i ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ w ∂(μm.map (fun y i ↦ TauCeti.orderStatistic i y)), _
    rw [TauCeti.Probability.map_orderStatistics_pi_uniformMeasure m,
      ae_withDensity_iff (measurable_const.indicator
        (TauCeti.measurableSet_strictMono_mem_Ioo m 0 1))]
    filter_upwards with w hw; by_contra hnot; exact hw (Set.indicator_of_notMem hnot _)
  have hENN : μn E ≤ ENNReal.ofReal c := by
    rw [measure_congr hE_ae, ← Measure.map_apply (measurable_lowerOrderStatRescale m n hm) hBmeas,
      map_lowerOrderStatRescale_pi_uniformMeasure m n hm, Measure.prod_apply_symm hBmeas]
    calc
      ∫⁻ w, βm ((Prod.mk · w) ⁻¹' B) ∂σm
          ≤ ∫⁻ _, ENNReal.ofReal c ∂σm :=
        lintegral_mono_ae (hσm_ae.mono fun w hw ↦ hslice w hw.1 hw.2)
      _ = ENNReal.ofReal c := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN).trans_eq (ENNReal.toReal_ofReal hc)

private lemma ae_pos_orderStatistic_pi_uniformMeasure (m n : ℕ) (hm : m < n) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1),
      0 < TauCeti.orderStatistic ⟨m, hm⟩ x := by
  have hcoord : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ i : Fin n, x i ∈ Ioc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun _ ↦
      Measure.tendsto_eval_ae_ae.eventually TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [hcoord] with x hx; rw [TauCeti.orderStatistic_def]; exact (hx _).1

/-- **One-sided half-open anti-concentration for log-slope functionals of `lowerOrderStats`.** -/
theorem measureReal_Ioc_lowerOrderStats_le {m n : ℕ} (hm : m < n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤ M)
    {F : (Fin m → ℝ) → ℝ} (hFmeas : Measurable F) {L : ℝ} (hL : 0 < L)
    (hslope : ∀ w : Fin m → ℝ, StrictMono w → (∀ i, w i ∈ Ioo (0 : ℝ) 1) →
      ∀ z₁ z₂ : ℝ, z₁ ≤ z₂ → z₂ < 0 →
        L * (z₂ - z₁) ≤ F (fun i ↦ Real.exp z₁ * w i) - F (fun i ↦ Real.exp z₂ * w i))
    (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | F (lowerOrderStats m n hm.le x) ∈ Ioc (h - ε) h} ≤
      M / L * ε := by
  let B : Set (ℝ × (Fin m → ℝ)) := {p | F (p.1 • p.2) ∈ Ioc (h - ε) h}
  have hBmeas : MeasurableSet B := (hFmeas.comp (measurable_fst.smul measurable_snd))
    measurableSet_Ioc
  have hE_ae : {x : Fin n → ℝ | F (lowerOrderStats m n hm.le x) ∈ Ioc (h - ε) h} =ᵐ[
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1]
      lowerOrderStatRescale m n hm ⁻¹' B :=
    (ae_pos_orderStatistic_pi_uniformMeasure m n hm).mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
      rw [lowerOrderStats_eq_smul_snd m n hm hx.ne']
  refine measureReal_preimage_rescale_le hm hBmeas hE_ae (by positivity) fun w hmono hw ↦ ?_
  let Sw : Set ℝ := {z | z < 0 ∧ F (fun i ↦ Real.exp z * w i) ∈ Ioc (h - ε) h}
  have hSw_meas : MeasurableSet Sw := measurableSet_Iio.inter
    ((hFmeas.comp (measurable_pi_iff.mpr fun _ ↦ Real.measurable_exp.mul measurable_const))
      measurableSet_Ioc)
  have hsub_ae : ∀ᵐ v ∂betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m),
      v ∈ (Prod.mk · w) ⁻¹' B → v ∈ Real.log ⁻¹' Sw := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _] with v hv hvB
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Sw] at hvB ⊢
    exact ⟨Real.log_neg hv.1 hv.2, (show (fun i ↦ Real.exp (Real.log v) * w i) = v • w by
      ext i; simp [Real.exp_log hv.1]) ▸ hvB⟩
  have hvol : volume Sw ≤ ENNReal.ofReal (ε / L) :=
    volume_le_of_sub_le (div_nonneg hε hL.le) fun z₁ hz₁ z₂ hz₂ hle ↦ by
      have hs := hslope w hmono hw z₁ z₂ hle hz₂.1
      rw [le_div_iff₀' hL]; linarith [hz₁.2.2, hz₂.2.1]
  exact (betaMeasure_preimage_log_le hM0 hM hSw_meas hsub_ae hvol).trans_eq
    (by congr 1; ring)

private lemma measurable_snoc_smul (m : ℕ) :
    Measurable (fun p : ℝ × (Fin m → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) (p.1 • p.2) p.1) := by
  rw [measurable_pi_iff]
  exact Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_fst) fun j ↦ by
    simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    exact measurable_fst.mul ((measurable_pi_apply j).comp measurable_snd)

/-- **Two-sided radial log-sensitivity anti-concentration on the first `m + 1` order statistics
restricted to a Borel event `A`.** -/
theorem measureReal_abs_sub_le_lowerOrderStats_inter_le {m n : ℕ} (hm : m < n) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤ M)
    {Φ : (Fin (m + 1) → ℝ) → ℝ} (hΦmeas : Measurable Φ)
    {A : Set (Fin (m + 1) → ℝ)} (hAmeas : MeasurableSet A) {κ : ℝ} (hκ : 0 < κ)
    (hslope : ∀ w : Fin m → ℝ, StrictMono w → (∀ i, w i ∈ Ioo (0 : ℝ) 1) →
      ∀ z₁ z₂ : ℝ, z₁ ≤ z₂ → z₂ < 0 →
        Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₁ • w) (Real.exp z₁) ∈ A →
        Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₂ • w) (Real.exp z₂) ∈ A →
          κ * (z₂ - z₁) ≤
            |Φ (Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₂ • w) (Real.exp z₂)) -
              Φ (Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₁ • w) (Real.exp z₁))|)
    (z : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | |Φ (lowerOrderStats (m + 1) n hm x) - z| ≤ ε ∧
          lowerOrderStats (m + 1) n hm x ∈ A} ≤
      2 * M / κ * ε := by
  let B : Set (ℝ × (Fin m → ℝ)) :=
    {p | |Φ (Fin.snoc (α := fun _ ↦ ℝ) (p.1 • p.2) p.1) - z| ≤ ε ∧
      Fin.snoc (α := fun _ ↦ ℝ) (p.1 • p.2) p.1 ∈ A}
  have hsnoc := measurable_snoc_smul m
  have hBmeas : MeasurableSet B :=
    (((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      (hΦmeas.comp hsnoc)) measurableSet_Iic).inter (hsnoc hAmeas)
  have hE_ae :
      {x : Fin n → ℝ | |Φ (lowerOrderStats (m + 1) n hm x) - z| ≤ ε ∧
          lowerOrderStats (m + 1) n hm x ∈ A} =ᵐ[
        Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1]
      lowerOrderStatRescale m n hm ⁻¹' B :=
    (ae_pos_orderStatistic_pi_uniformMeasure m n hm).mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
      rw [lowerOrderStats_succ_eq_snoc m n hm hx.ne']
  refine measureReal_preimage_rescale_le hm hBmeas hE_ae (by positivity) fun w hmono hw ↦ ?_
  let Iw : Set ℝ :=
    {y | y < 0 ∧ |Φ (Fin.snoc (α := fun _ ↦ ℝ) (Real.exp y • w) (Real.exp y)) - z| ≤ ε ∧
      Fin.snoc (α := fun _ ↦ ℝ) (Real.exp y • w) (Real.exp y) ∈ A}
  have hIw_meas : MeasurableSet Iw := by
    have hray : Measurable (fun y : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (Real.exp y • w) (Real.exp y)) :=
      hsnoc.comp (Real.measurable_exp.prodMk measurable_const)
    exact measurableSet_Iio.inter
      ((((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
        (hΦmeas.comp hray)) measurableSet_Iic).inter (hray hAmeas))
  have hsub_ae : ∀ᵐ v ∂betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m),
      v ∈ (Prod.mk · w) ⁻¹' B → v ∈ Real.log ⁻¹' Iw := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _] with v hv hvB
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Iw] at hvB ⊢
    exact ⟨Real.log_neg hv.1 hv.2, by simpa [Real.exp_log hv.1] using hvB⟩
  have hvol : volume Iw ≤ ENNReal.ofReal (2 * ε / κ) :=
    volume_le_of_sub_le (by positivity) fun y₁ hy₁ y₂ hy₂ hle ↦ by
      have hs := hslope w hmono hw y₁ y₂ hle hy₂.1 hy₁.2.2 hy₂.2.2
      have htri := abs_sub_le (Φ (Fin.snoc (α := fun _ ↦ ℝ) (Real.exp y₂ • w) (Real.exp y₂))) z
        (Φ (Fin.snoc (α := fun _ ↦ ℝ) (Real.exp y₁ • w) (Real.exp y₁)))
      rw [abs_sub_comm z _] at htri; rw [le_div_iff₀' hκ]; linarith [hy₁.2.1, hy₂.2.1]
  exact (betaMeasure_preimage_log_le hM0 hM hIw_meas hsub_ae hvol).trans_eq
    (by congr 1; ring)

/-- **Unconditional two-sided radial log-sensitivity anti-concentration bound**, adding the
failure probability of the event `A`. -/
theorem measureReal_abs_sub_le_lowerOrderStats_le {m n : ℕ} (hm : m < n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤ M)
    {Φ : (Fin (m + 1) → ℝ) → ℝ} (hΦmeas : Measurable Φ)
    {A : Set (Fin (m + 1) → ℝ)} (hAmeas : MeasurableSet A) {κ : ℝ} (hκ : 0 < κ)
    (hslope : ∀ w : Fin m → ℝ, StrictMono w → (∀ i, w i ∈ Ioo (0 : ℝ) 1) →
      ∀ z₁ z₂ : ℝ, z₁ ≤ z₂ → z₂ < 0 →
        Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₁ • w) (Real.exp z₁) ∈ A →
        Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₂ • w) (Real.exp z₂) ∈ A →
          κ * (z₂ - z₁) ≤
            |Φ (Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₂ • w) (Real.exp z₂)) -
              Φ (Fin.snoc (α := fun _ ↦ ℝ) (Real.exp z₁ • w) (Real.exp z₁))|)
    (z : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | |Φ (lowerOrderStats (m + 1) n hm x) - z| ≤ ε} ≤
      2 * M / κ * ε +
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
          {x | lowerOrderStats (m + 1) n hm x ∉ A} := by
  let μn := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  have hsub : {x : Fin n → ℝ | |Φ (lowerOrderStats (m + 1) n hm x) - z| ≤ ε} ⊆
      {x | |Φ (lowerOrderStats (m + 1) n hm x) - z| ≤ ε ∧ lowerOrderStats (m + 1) n hm x ∈ A} ∪
        {x | lowerOrderStats (m + 1) n hm x ∉ A} := fun x hx ↦ by
    by_cases hA : lowerOrderStats (m + 1) n hm x ∈ A <;> [exact Or.inl ⟨hx, hA⟩; exact Or.inr hA]
  have h1 := measureReal_mono hsub (measure_ne_top μn _)
  have h2 := measureReal_union_le (μ := μn)
    {x | |Φ (lowerOrderStats (m + 1) n hm x) - z| ≤ ε ∧ lowerOrderStats (m + 1) n hm x ∈ A}
    {x | lowerOrderStats (m + 1) n hm x ∉ A}
  have h3 := measureReal_abs_sub_le_lowerOrderStats_inter_le hm hM0 hM hΦmeas hAmeas hκ hslope z hε
  linarith

/-- **Anti-concentration for negatively homogeneous functionals of the first `m + 1` order
statistics.** -/
theorem measureReal_Icc_homogeneous_lowerOrderStats_le {m n : ℕ} (hm : m < n) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤ M)
    {Φ : (Fin (m + 1) → ℝ) → ℝ} (hΦmeas : Measurable Φ) {α : ℝ} (hα : 0 < α)
    (hhom : ∀ (r : ℝ) (u : Fin (m + 1) → ℝ), 0 < r → (∀ i, 0 < u i) →
      Φ (r • u) = r ^ (-α) * Φ u)
    (hpos : ∀ u : Fin (m + 1) → ℝ, StrictMono u → (∀ i, u i ∈ Ioo (0 : ℝ) 1) → 0 < Φ u)
    {z₀ : ℝ} (hz₀ : 0 < z₀) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | Φ (lowerOrderStats (m + 1) n hm x) ∈ Icc z₀ (z₀ + ε)} ≤
      M / α * Real.log (1 + ε / z₀) ∧
      M / α * Real.log (1 + ε / z₀) ≤ M / α * (ε / z₀) := by
  let B : Set (ℝ × (Fin m → ℝ)) :=
    {p | Φ (Fin.snoc (α := fun _ ↦ ℝ) (p.1 • p.2) p.1) ∈ Icc z₀ (z₀ + ε)}
  have hBmeas : MeasurableSet B := (hΦmeas.comp (measurable_snoc_smul m)) measurableSet_Icc
  have hE_ae :
      {x : Fin n → ℝ | Φ (lowerOrderStats (m + 1) n hm x) ∈ Icc z₀ (z₀ + ε)} =ᵐ[
        Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1]
      lowerOrderStatRescale m n hm ⁻¹' B :=
    (ae_pos_orderStatistic_pi_uniformMeasure m n hm).mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
      rw [lowerOrderStats_succ_eq_snoc m n hm hx.ne']
  have hlog_nonneg : 0 ≤ Real.log (1 + ε / z₀) :=
    Real.log_nonneg (by linarith [div_nonneg hε hz₀.le])
  refine ⟨measureReal_preimage_rescale_le hm hBmeas hE_ae
      (mul_nonneg (div_nonneg hM0 hα.le) hlog_nonneg) fun w hmono hw ↦ ?_, ?_⟩
  · let uw : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w 1
    have huw_pos : ∀ i, 0 < uw i := Fin.lastCases (by simp [uw]) (fun j ↦ by simp [uw, (hw j).1])
    have huw_mono : StrictMono uw := fun i j hij ↦ by
      dsimp only [uw]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.2) with hj | hj
      · have hi : i.1 < m := by omega
        rw [show j = Fin.last m from Fin.ext hj,
          show i = (⟨i.1, hi⟩ : Fin m).castSucc from Fin.ext rfl,
          Fin.snoc_last, Fin.snoc_castSucc]; exact (hw ⟨i.1, hi⟩).2
      · have hi : i.1 < m := by omega
        rw [show i = (⟨i.1, hi⟩ : Fin m).castSucc from Fin.ext rfl,
          show j = (⟨j.1, hj⟩ : Fin m).castSucc from Fin.ext rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hmono (show (⟨i.1, hi⟩ : Fin m) < ⟨j.1, hj⟩ from hij)
    have hhalf_mem : ∀ i, ((1 / 2 : ℝ) • uw) i ∈ Ioo (0 : ℝ) 1 :=
      Fin.lastCases (by simp [uw]; norm_num) fun j ↦ by
        change (1 / 2 : ℝ) * uw j.castSucc ∈ Ioo (0 : ℝ) 1
        simp only [uw, Fin.snoc_castSucc]; have := (hw j).1
        exact ⟨by positivity, by linarith [(hw j).2]⟩
    have hSw_pos : 0 < Φ uw := by
      have h1 := hpos ((1 / 2 : ℝ) • uw)
        (fun _ _ hij ↦ mul_lt_mul_of_pos_left (huw_mono hij) (by norm_num)) hhalf_mem
      rw [hhom (1 / 2 : ℝ) uw (by norm_num) huw_pos] at h1
      exact pos_of_mul_pos_right h1 (Real.rpow_pos_of_pos (by norm_num) (-α)).le
    set Sw := Φ uw; set t₀ := (Sw / (z₀ + ε)) ^ (1 / α); set lam := (1 + ε / z₀) ^ (1 / α)
    have hae : ∀ᵐ r ∂betaMeasure ((m : ℝ) + 1) ((n : ℝ) - m),
        r ∈ (Prod.mk · w) ⁻¹' B → r ∈ Icc t₀ (lam * t₀) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _] with r ⟨hr0, _⟩ hrB
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_Icc] at hrB
      have hsnoc_eq : Fin.snoc (α := fun _ ↦ ℝ) (r • w) r = r • uw := by
        ext i; refine Fin.lastCases (by simp [uw]) (fun j ↦ by simp [uw]) i
      rw [hsnoc_eq, hhom r uw hr0 huw_pos] at hrB
      have h1 := mul_le_mul_of_nonneg_left hrB.2 (Real.rpow_nonneg hr0.le α)
      have h2 := mul_le_mul_of_nonneg_left hrB.1 (Real.rpow_nonneg hr0.le α)
      rw [← mul_assoc, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul] at h1 h2
      have hr_rpow : (r ^ α) ^ (1 / α) = r := by
        rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      have hlam_mul : lam * t₀ = (Sw / z₀) ^ (1 / α) := by
        dsimp only [lam, t₀]; rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hz₀.ne', (by linarith : z₀ + ε ≠ 0)]
      exact ⟨(Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by linarith)).mpr h1)
          (by positivity)).trans_eq hr_rpow,
        (by
          rw [hlam_mul, ← hr_rpow]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hr0.le α)
            ((le_div_iff₀ hz₀).mpr h2) (by positivity))⟩
    have hlog_lam : M * Real.log lam = M / α * Real.log (1 + ε / z₀) := by
      dsimp only [lam]; rw [Real.log_rpow (by linarith [div_nonneg hε hz₀.le])]; ring
    exact (measure_mono_ae hae).trans ((measure_betaMeasure_Icc_mul_le hM
      (Real.rpow_pos_of_pos (div_pos hSw_pos (by linarith)) _)
      (Real.one_le_rpow (by linarith [div_nonneg hε hz₀.le]) (by positivity))).trans_eq
      (by rw [hlog_lam]))
  · have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε / z₀ by
      linarith [div_nonneg hε hz₀.le])
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hM0 hα.le)

/-- **Anti-concentration for power-weighted maxima `max_i c_i / U_(i)^α` of the first `m + 1`
uniform order statistics.** -/
theorem measureReal_Icc_sup_div_rpow_lowerOrderStats_le {m n : ℕ} (hm : m < n) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Ioo (0 : ℝ) 1, v * betaPDFReal ((m : ℝ) + 1) ((n : ℝ) - m) v ≤ M)
    {α : ℝ} (hα : 0 < α) {c : Fin (m + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {z₀ : ℝ} (hz₀ : 0 < z₀) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ c i / (lowerOrderStats (m + 1) n hm x i) ^ α) ∈ Icc z₀ (z₀ + ε)} ≤
      M / α * (ε / z₀) := by
  let Φ : (Fin (m + 1) → ℝ) → ℝ :=
    fun u ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ c i / (u i) ^ α)
  have hΦ_eq : Φ = Finset.univ.sup' Finset.univ_nonempty
      (fun i (u : Fin (m + 1) → ℝ) ↦ c i / (u i) ^ α) := by ext u; simp [Φ]
  have hΦmeas : Measurable Φ := hΦ_eq ▸ Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦
    measurable_const.div
      ((measurable_pi_apply i : Measurable fun u : Fin (m + 1) → ℝ ↦ u i).pow_const α)
  have hhom : ∀ (r : ℝ) (u : Fin (m + 1) → ℝ), 0 < r → (∀ i, 0 < u i) →
      Φ (r • u) = r ^ (-α) * Φ u := fun r u hr hu ↦ by
    have hterm : ∀ i : Fin (m + 1), c i / ((r • u) i) ^ α = r ^ (-α) * (c i / (u i) ^ α) :=
      fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hr.le (hu i).le, Real.rpow_neg hr.le]
        field_simp [(Real.rpow_pos_of_pos hr α).ne', (Real.rpow_pos_of_pos (hu i) α).ne']
    dsimp only [Φ]; simp_rw [hterm]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty
      (f := fun i : Fin (m + 1) ↦ r ^ (-α) * (c i / u i ^ α)) fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin (m + 1) ↦ c j / u j ^ α) hi)
          (Real.rpow_pos_of_pos hr (-α)).le) ?_
    obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ c i / u i ^ α)
    rw [hi₀_eq]
    exact Finset.le_sup' (f := fun i : Fin (m + 1) ↦ r ^ (-α) * (c i / u i ^ α)) hi₀
  have hpos : ∀ u : Fin (m + 1) → ℝ, StrictMono u → (∀ i, u i ∈ Ioo (0 : ℝ) 1) → 0 < Φ u :=
    fun u _ hu ↦ lt_of_lt_of_le (div_pos (hc 0) (Real.rpow_pos_of_pos (hu 0).1 α))
      (Finset.le_sup' (f := fun i : Fin (m + 1) ↦ c i / u i ^ α) (Finset.mem_univ 0))
  have hb := measureReal_Icc_homogeneous_lowerOrderStats_le hm hM0 hM hΦmeas hα hhom hpos hz₀ hε
  exact hb.1.trans hb.2

/-! ### Non-vacuity witness -/

private theorem map_lowerOrderStatRescale_witness (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | -Real.log (lowerOrderStats 1 4 (by omega) x 0) ∈ Ioc (h - ε) h} ≤
      Real.sqrt 2 * ε := by
  have hbound := measureReal_Ioc_lowerOrderStats_le (m := 1) (n := 4) (by omega)
    (Real.sqrt_nonneg _) (fun v _ ↦ mul_betaPDFReal_le_sqrt 1 4 (by omega) (by omega) v)
    (F := fun w : Fin 1 → ℝ ↦ -Real.log (w 0)) (by fun_prop) (L := 1) zero_lt_one
    (fun w _ hw z₁ z₂ _ _ ↦ by
      rw [Real.log_mul (Real.exp_pos z₁).ne' (hw 0).1.ne',
        Real.log_mul (Real.exp_pos z₂).ne' (hw 0).1.ne', Real.log_exp, Real.log_exp]; linarith)
    h hε
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, div_one] at hbound; exact hbound

end PaperLib.ProbabilityTheory
