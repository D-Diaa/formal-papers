module

public import PaperLib.Analysis.Asymptotics.WeightDilation.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lower and Upper Regularity Properties and Dilation Index Sharpness

This module characterizes the Lower Regularity Property (LRP) and Upper Regularity Property (URP)
for positive nondecreasing divergent weight sequences `ω : ℕ → ℝ` in terms of their lower and
upper dilation sequences and dilation indices from
`PaperLib.Analysis.Asymptotics.WeightDilation.Basic`, and constructs concrete polynomial,
logarithmic, and square-root-logarithmic sharpness witnesses.

## Main definitions

* `PaperLib.WeightDilation.HasLRPWith`, `PaperLib.WeightDilation.HasLRP`,
  `PaperLib.WeightDilation.HasURPWith`, `PaperLib.WeightDilation.HasURP`: lower and upper
  regularity predicates with `_def` and `_iff` APIs.
* `PaperLib.WeightDilation.powerWeight`, `PaperLib.WeightDilation.logWeight`,
  `PaperLib.WeightDilation.sqrtLogWeight`: canonical polynomial, logarithmic, and
  $\sqrt{n}(\ln(n+1))^\gamma$ sharpness witnesses.

## Main results

* `PaperLib.WeightDilation.IsWeight.hasLRPWith_iff`,
  `PaperLib.WeightDilation.IsWeight.hasURPWith_iff`: characterization of $\mathrm{LRP}(\alpha)$
  via $\varphi_\omega(M) \ge c M^\alpha$ and $\mathrm{URP}(\beta)$ via
  $\Phi_\omega(M) \le c M^\beta$.
* `PaperLib.WeightDilation.IsWeight.hasLRP_tfae`,
  `PaperLib.WeightDilation.IsWeight.hasURP_tfae`: three-way TFAE characterizations of LRP and URP
  via dilation limits and single-scale tests.
* `PaperLib.WeightDilation.IsWeight.hasLRP_iff_lowerDilationIndex_pos`,
  `PaperLib.WeightDilation.IsWeight.lowerDilationIndex_eq_iSup_hasLRPWith`,
  `PaperLib.WeightDilation.IsWeight.hasURP_iff_upperDilationIndex_lt_one`,
  `PaperLib.WeightDilation.IsWeight.upperDilationIndex_eq_iInf_hasURPWith`: identification of LRP
  with $i_\omega > 0$, URP with $I_\omega < 1$, and exact supremum/infimum formulas for $i_\omega$
  and $I_\omega$.
* `PaperLib.WeightDilation.not_hasLRPWith_half_sqrtLogWeight_neg`,
  `PaperLib.WeightDilation.not_hasURPWith_half_sqrtLogWeight_pos`: sharpness witnesses showing that
  $\mathrm{LRP}(i_\omega)$ and $\mathrm{URP}(I_\omega)$ may fail at the critical index.

## References

* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Cambridge University Press,
  1987 (DOI: `10.1017/cbo9780511721434`).
* D. W. Boyd, *Indices of Function Spaces and their Relationship to Interpolation*, Canadian
  Journal of Mathematics 21 (1969), 1245–1254 (DOI: `10.4153/cjm-1969-137-x`).
* D. W. Boyd, *Indices for the Orlicz spaces*, Pacific Journal of Mathematics 38 (1971), no. 2,
  315–323 (DOI: `10.2140/pjm.1971.38.315`).
* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Springer, 2019
  (DOI: `10.1007/978-3-030-15100-3`).
* W. Matuszewska, *On a generalization of regularly increasing functions*, Studia Mathematica 24
  (1964), no. 3, 271–279 (DOI: `10.4064/sm-24-3-271-279`).
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Springer, 1983 (DOI: `10.1007/bfb0072210`).
-/

open Filter Topology

namespace PaperLib.WeightDilation

public section

/-! ### Lower and Upper Regularity Predicates -/

/-- A sequence `ω : ℕ → ℝ` satisfies the lower regularity property with exponent `α`
($\omega \in \mathrm{LRP}(\alpha)$) if `0 < α` and there exists `C > 0` such that
`C * ((N : ℝ) / k) ^ α * ω k ≤ ω N` for all `1 ≤ k ≤ N`. -/
def HasLRPWith (ω : ℕ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∃ C > 0, ∀ (k N : ℕ), 1 ≤ k → k ≤ N → C * ((N : ℝ) / k) ^ α * ω k ≤ ω N

lemma hasLRPWith_def (ω : ℕ → ℝ) (α : ℝ) :
    HasLRPWith ω α =
      (0 < α ∧ ∃ C > 0, ∀ (k N : ℕ), 1 ≤ k → k ≤ N → C * ((N : ℝ) / k) ^ α * ω k ≤ ω N) := by
  rfl

@[grind =]
lemma hasLRPWith_iff (ω : ℕ → ℝ) (α : ℝ) :
    HasLRPWith ω α ↔
      0 < α ∧ ∃ C > 0, ∀ (k N : ℕ), 1 ≤ k → k ≤ N → C * ((N : ℝ) / k) ^ α * ω k ≤ ω N := by
  exact Iff.rfl

/-- A sequence `ω : ℕ → ℝ` satisfies the lower regularity property ($\omega \in \mathrm{LRP}$) if
`HasLRPWith ω α` holds for some `α > 0`. -/
def HasLRP (ω : ℕ → ℝ) : Prop :=
  ∃ α, HasLRPWith ω α

lemma hasLRP_def (ω : ℕ → ℝ) : HasLRP ω = (∃ α, HasLRPWith ω α) := by rfl

@[grind =]
lemma hasLRP_iff (ω : ℕ → ℝ) : HasLRP ω ↔ ∃ α, HasLRPWith ω α := by exact Iff.rfl

/-- A sequence `ω : ℕ → ℝ` satisfies the upper regularity property with exponent `β`
($\omega \in \mathrm{URP}(\beta)$) if `β < 1` and there exists `C ≥ 1` such that
`ω N ≤ C * ((N : ℝ) / k) ^ β * ω k` for all `1 ≤ k ≤ N`. -/
def HasURPWith (ω : ℕ → ℝ) (β : ℝ) : Prop :=
  β < 1 ∧ ∃ C ≥ 1, ∀ (k N : ℕ), 1 ≤ k → k ≤ N → ω N ≤ C * ((N : ℝ) / k) ^ β * ω k

lemma hasURPWith_def (ω : ℕ → ℝ) (β : ℝ) :
    HasURPWith ω β =
      (β < 1 ∧ ∃ C ≥ 1, ∀ (k N : ℕ), 1 ≤ k → k ≤ N → ω N ≤ C * ((N : ℝ) / k) ^ β * ω k) := by
  rfl

@[grind =]
lemma hasURPWith_iff (ω : ℕ → ℝ) (β : ℝ) :
    HasURPWith ω β ↔
      β < 1 ∧ ∃ C ≥ 1, ∀ (k N : ℕ), 1 ≤ k → k ≤ N → ω N ≤ C * ((N : ℝ) / k) ^ β * ω k := by
  exact Iff.rfl

/-- A sequence `ω : ℕ → ℝ` satisfies the upper regularity property ($\omega \in \mathrm{URP}$) if
`HasURPWith ω β` holds for some `β < 1`. -/
def HasURP (ω : ℕ → ℝ) : Prop :=
  ∃ β, HasURPWith ω β

lemma hasURP_def (ω : ℕ → ℝ) : HasURP ω = (∃ β, HasURPWith ω β) := by rfl

@[grind =]
lemma hasURP_iff (ω : ℕ → ℝ) : HasURP ω ↔ ∃ β, HasURPWith ω β := by exact Iff.rfl

/-! ### Characterization via Dilation Sequences -/

section RegularityDilation

variable {ω : ℕ → ℝ}

private lemma log_nat_pos' {M : ℕ} (hM : 2 ≤ M) : 0 < Real.log (M : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < M))

/-- For a weight `ω` and `α > 0`, `HasLRPWith ω α` holds if and only if there exists `c > 0` such
that `c * (M : ℝ) ^ α ≤ lowerDilation ω M` for all `M ≥ 1`. -/
theorem IsWeight.hasLRPWith_iff (hω : IsWeight ω) {α : ℝ} (hα : 0 < α) :
    HasLRPWith ω α ↔ ∃ c > 0, ∀ M : ℕ, 1 ≤ M → c * (M : ℝ) ^ α ≤ lowerDilation ω M := by
  constructor
  · rintro ⟨_, C, hC, hbound⟩
    refine ⟨C, hC, fun M hM ↦ ?_⟩
    rw [hω.le_lowerDilation_iff hM]
    intro k hk
    have hMk : k ≤ M * k := Nat.le_mul_of_pos_left k hM
    have h := hbound k (M * k) hk hMk
    have hdiv : ((M * k : ℕ) : ℝ) / (k : ℝ) = (M : ℝ) := by
      push_cast
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hdiv] at h
    exact (le_div_iff₀ (hω.pos hk)).mpr h
  · rintro ⟨c, hc, hbound⟩
    refine ⟨hα, c * (2 : ℝ) ^ (-α), mul_pos hc (Real.rpow_pos_of_pos two_pos _),
      fun k N hk hkN ↦ ?_⟩
    set M := N / k
    have hM1 : 1 ≤ M := Nat.div_pos hkN (by omega)
    have hMk_le : M * k ≤ N := Nat.div_mul_le_self N k
    have hN_lt : N < (M + 1) * k := by
      have hdiv : k * M + N % k = N := Nat.div_add_mod N k
      have hmod := Nat.mod_lt N (by omega : 0 < k)
      have hmul : k * M = M * k := Nat.mul_comm k M
      have hexp : (M + 1) * k = M * k + k := Nat.add_one_mul M k
      omega
    have hNk_le : (N : ℝ) / (k : ℝ) ≤ 2 * (M : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
      have h1 : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hN_lt.le
      have h2 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        linarith
      nlinarith
    have hrpow : ((N : ℝ) / (k : ℝ)) ^ α ≤ (2 : ℝ) ^ α * (M : ℝ) ^ α := by
      rw [← Real.mul_rpow two_pos.le (Nat.cast_nonneg M)]
      exact Real.rpow_le_rpow (by positivity) hNk_le hα.le
    have hφ := le_trans (hbound M hM1) (hω.lowerDilation_le_ratio hM1 hk)
    have hωM : c * (M : ℝ) ^ α * ω k ≤ ω (M * k) := (le_div_iff₀ (hω.pos hk)).mp hφ
    have hω_mono : ω (M * k) ≤ ω N := hω.mono (Nat.mul_pos hM1 hk) hMk_le
    have hcancel : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    calc c * (2 : ℝ) ^ (-α) * ((N : ℝ) / (k : ℝ)) ^ α * ω k
        ≤ c * (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α * (M : ℝ) ^ α) * ω k := by
          gcongr
          exact hω.nonneg hk
      _ = c * ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α) * (M : ℝ) ^ α * ω k := by ring
      _ = c * (M : ℝ) ^ α * ω k := by rw [hcancel, mul_one]
      _ ≤ ω (M * k) := hωM
      _ ≤ ω N := hω_mono

/-- For a weight `ω` and `β < 1`, `HasURPWith ω β` holds if and only if there exists `c > 0` such
that `upperDilation ω M ≤ ENNReal.ofReal (c * (M : ℝ) ^ β)` for all `M ≥ 1`. -/
theorem IsWeight.hasURPWith_iff (hω : IsWeight ω) {β : ℝ} (hβ : β < 1) :
    HasURPWith ω β ↔
      ∃ c > 0, ∀ M, 1 ≤ M → upperDilation ω M ≤ ENNReal.ofReal (c * (M : ℝ) ^ β) := by
  constructor
  · rintro ⟨_, C, hC, hbound⟩
    refine ⟨C, lt_of_lt_of_le zero_lt_one hC, fun M hM ↦ ?_⟩
    rw [upperDilation_le_iff]
    intro k hk
    apply ENNReal.ofReal_le_ofReal
    have hMk : k ≤ M * k := Nat.le_mul_of_pos_left k hM
    have h := hbound k (M * k) hk hMk
    have hdiv : ((M * k : ℕ) : ℝ) / (k : ℝ) = (M : ℝ) := by
      push_cast
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hdiv] at h
    exact (div_le_iff₀ (hω.pos hk)).mpr h
  · rintro ⟨c, hc, hbound⟩
    have hβ_nonneg : 0 ≤ β := by
      by_contra hneg
      push Not at hneg
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (c ^ (-(1 / β)))
      set M := max M₀ 2
      have hM1 : 1 ≤ M := by omega
      have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (c * (M : ℝ) ^ β) :=
        le_trans (hω.one_le_upperDilation hM1) (hbound M hM1)
      have h1_real : 1 ≤ c * (M : ℝ) ^ β := by
        rw [← ENNReal.ofReal_one] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le
          (Real.rpow_nonneg (Nat.cast_nonneg M) β))).mp h1
      have hM_gt : c ^ (-(1 / β)) < (M : ℝ) :=
        lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 2)
      have hpow_lt : (M : ℝ) ^ β < (c ^ (-(1 / β))) ^ β :=
        Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hc _) hM_gt hneg
      rw [← Real.rpow_mul hc.le] at hpow_lt
      have hexp : -(1 / β) * β = -1 := by field_simp [hneg.ne]
      rw [hexp, Real.rpow_neg_one] at hpow_lt
      have hprod : c * (M : ℝ) ^ β < c * c⁻¹ := mul_lt_mul_of_pos_left hpow_lt hc
      rw [mul_inv_cancel₀ hc.ne'] at hprod
      linarith
    refine ⟨hβ, max (c * (2 : ℝ) ^ β) 1, le_max_right _ _, fun k N hk hkN ↦ ?_⟩
    set M := N / k
    have hM1 : 1 ≤ M := Nat.div_pos hkN (by omega)
    have hN_le : N ≤ (M + 1) * k := by
      have hdiv : k * M + N % k = N := Nat.div_add_mod N k
      have hmod := Nat.mod_lt N (by omega : 0 < k)
      have hmul : k * M = M * k := Nat.mul_comm k M
      have hexp : (M + 1) * k = M * k + k := Nat.add_one_mul M k
      omega
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((N : ℝ) / (k : ℝ)) := by
      have hMk_le : (M : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
        exact_mod_cast Nat.div_mul_le_self N k
      have h1_le : (1 : ℝ) ≤ (N : ℝ) / (k : ℝ) :=
        (one_le_div (by positivity : (0 : ℝ) < (k : ℝ))).mpr (by exact_mod_cast hkN)
      push_cast
      linarith
    have hfin : upperDilation ω (M + 1) ≠ ⊤ :=
      (lt_of_le_of_lt (hbound (M + 1) (by omega)) ENNReal.ofReal_lt_top).ne
    have hΦ_le : (upperDilation ω (M + 1)).toReal ≤ c * ((M + 1 : ℕ) : ℝ) ^ β := by
      have h := hbound (M + 1) (by omega)
      rw [← ENNReal.ofReal_toReal hfin] at h
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le
        (Real.rpow_nonneg (Nat.cast_nonneg _) β))).mp h
    have hrpow : ((M + 1 : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ β * ((N : ℝ) / (k : ℝ)) ^ β := by
      rw [← Real.mul_rpow two_pos.le (by positivity)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hM1_le hβ_nonneg
    calc ω N ≤ ω ((M + 1) * k) := hω.mono (by omega) hN_le
      _ ≤ (upperDilation ω (M + 1)).toReal * ω k :=
          hω.mul_le_upperDilation_toReal hk hfin
      _ ≤ c * ((M + 1 : ℕ) : ℝ) ^ β * ω k :=
          mul_le_mul_of_nonneg_right hΦ_le (hω.nonneg hk)
      _ ≤ c * ((2 : ℝ) ^ β * ((N : ℝ) / (k : ℝ)) ^ β) * ω k := by
          gcongr
          exact hω.nonneg hk
      _ = c * (2 : ℝ) ^ β * ((N : ℝ) / (k : ℝ)) ^ β * ω k := by ring
      _ ≤ max (c * (2 : ℝ) ^ β) 1 * ((N : ℝ) / (k : ℝ)) ^ β * ω k := by
          gcongr
          · exact hω.nonneg hk
          · exact le_max_left _ _

/-- Three-way characterization of the Lower Regularity Property for a weight `ω`. -/
theorem IsWeight.hasLRP_tfae (hω : IsWeight ω) :
    List.TFAE
      [HasLRP ω,
       Tendsto (lowerDilation ω) atTop atTop,
       ∃ M₀, 2 ≤ M₀ ∧ 1 < lowerDilation ω M₀] := by
  tfae_have 1 → 2 := by
    rintro ⟨α, hα⟩
    obtain ⟨c, hc, hbound⟩ := (hω.hasLRPWith_iff hα.1).mp hα
    have hpow : Tendsto (fun M : ℕ ↦ c * (M : ℝ) ^ α) atTop atTop :=
      Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hα.1).comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact hbound M hM
  tfae_have 2 → 3 := by
    intro ht
    have hev : ∀ᶠ M in atTop, (1 : ℝ) < lowerDilation ω M :=
      ht.eventually (eventually_gt_atTop 1)
    rw [eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    exact ⟨max M₀ 2, le_max_right _ _, hM₀ (max M₀ 2) (le_max_left _ _)⟩
  tfae_have 3 → 1 := by
    rintro ⟨M₀, hM₀, hgt⟩
    set lam := lowerDilation ω M₀
    set α := Real.log lam / Real.log (M₀ : ℝ)
    have hα_pos : 0 < α := div_pos (Real.log_pos hgt) (log_nat_pos' hM₀)
    have hM₀_rpow : (M₀ : ℝ) ^ α = lam := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (M₀ : ℝ))]
      have hlogM₀_ne : Real.log (M₀ : ℝ) ≠ 0 := (log_nat_pos' hM₀).ne'
      have : Real.log (M₀ : ℝ) * α = Real.log lam := by simp only [α]; field_simp
      rw [this, Real.exp_log (lt_trans zero_lt_one hgt)]
    refine ⟨α, hα_pos, (M₀ : ℝ) ^ (-α), Real.rpow_pos_of_pos (by positivity) _,
      fun k N hk hkN ↦ ?_⟩
    set j := Nat.log M₀ (N / k)
    have hdiv_pos : 1 ≤ N / k := Nat.div_pos hkN (by omega)
    have hj_le : M₀ ^ j ≤ N / k := Nat.pow_log_le_self M₀ (by omega)
    have hj_lt : N / k < M₀ ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < M₀) (N / k)
    have hM₀jk_le : M₀ ^ j * k ≤ N :=
      le_trans (Nat.mul_le_mul_right k hj_le) (Nat.div_mul_le_self N k)
    have hN_lt_pow : (N : ℝ) / (k : ℝ) ≤ (M₀ : ℝ) ^ (j + 1) := by
      have hN_lt : N < M₀ ^ (j + 1) * k := by
        have _h1 : N / k + 1 ≤ M₀ ^ (j + 1) := hj_lt
        have hdiv := Nat.div_add_mod N k
        have hmod := Nat.mod_lt N (by omega : 0 < k)
        nlinarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
      exact_mod_cast hN_lt.le
    have hφ_pow : lam ^ j ≤ ω (M₀ ^ j * k) / ω k :=
      le_trans (hω.lowerDilation_pow_le (by omega) j)
        (hω.lowerDilation_le_ratio (Nat.one_le_pow j M₀ (by omega)) hk)
    have hlam_pow : lam ^ j = (M₀ : ℝ) ^ ((j : ℝ) * α) := by
      rw [← hM₀_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M₀)]
      congr 1; ring
    have hrpow_le : ((N : ℝ) / (k : ℝ)) ^ α ≤ (M₀ : ℝ) ^ α * (M₀ : ℝ) ^ ((j : ℝ) * α) := by
      calc ((N : ℝ) / (k : ℝ)) ^ α
          ≤ ((M₀ : ℝ) ^ (j + 1)) ^ α :=
            Real.rpow_le_rpow (by positivity) hN_lt_pow hα_pos.le
        _ = (M₀ : ℝ) ^ (((j + 1 : ℕ) : ℝ) * α) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M₀)]
        _ = (M₀ : ℝ) ^ (α + (j : ℝ) * α) := by
            congr 1; push_cast; ring
        _ = (M₀ : ℝ) ^ α * (M₀ : ℝ) ^ ((j : ℝ) * α) :=
            Real.rpow_add (by positivity) α ((j : ℝ) * α)
    have hcancel : (M₀ : ℝ) ^ (-α) * (M₀ : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    calc (M₀ : ℝ) ^ (-α) * ((N : ℝ) / (k : ℝ)) ^ α * ω k
        ≤ (M₀ : ℝ) ^ (-α) * ((M₀ : ℝ) ^ α * (M₀ : ℝ) ^ ((j : ℝ) * α)) * ω k := by
          gcongr; exact hω.nonneg hk
      _ = ((M₀ : ℝ) ^ (-α) * (M₀ : ℝ) ^ α) * lam ^ j * ω k := by rw [← hlam_pow]; ring
      _ = lam ^ j * ω k := by rw [hcancel, one_mul]
      _ ≤ ω (M₀ ^ j * k) := (le_div_iff₀ (hω.pos hk)).mp hφ_pow
      _ ≤ ω N := hω.mono (Nat.mul_pos (Nat.pow_pos (by omega)) hk) hM₀jk_le
  tfae_finish

lemma IsWeight.hasLRP_iff_tendsto_atTop (hω : IsWeight ω) :
    HasLRP ω ↔ Tendsto (lowerDilation ω) atTop atTop :=
  hω.hasLRP_tfae.out 1 2

lemma IsWeight.hasLRP_iff_exists_one_lt_lowerDilation (hω : IsWeight ω) :
    HasLRP ω ↔ ∃ M₀, 2 ≤ M₀ ∧ 1 < lowerDilation ω M₀ :=
  hω.hasLRP_tfae.out 1 3

/-- Three-way characterization of the Upper Regularity Property for a weight `ω`. -/
theorem IsWeight.hasURP_tfae (hω : IsWeight ω) :
    List.TFAE
      [HasURP ω,
       IsDoubling ω ∧ Tendsto (fun M : ℕ ↦ (upperDilation ω M).toReal / (M : ℝ)) atTop (𝓝 0),
       ∃ M₀, 2 ≤ M₀ ∧ upperDilation ω M₀ < ENNReal.ofReal (M₀ : ℝ)] := by
  tfae_have 1 → 2 := by
    rintro ⟨β, hβ⟩
    obtain ⟨c, hc, hbound⟩ := (hω.hasURPWith_iff hβ.1).mp hβ
    have hdoub : IsDoubling ω :=
      hω.isDoubling_iff_forall_upperDilation_lt_top.mpr fun M hM ↦
        lt_of_le_of_lt (hbound M hM) ENNReal.ofReal_lt_top
    refine ⟨hdoub, ?_⟩
    have hneg : β - 1 < 0 := sub_neg.mpr hβ.1
    have htend : Tendsto (fun M : ℕ ↦ c * (M : ℝ) ^ (β - 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (β - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp tendsto_natCast_atTop_atTop
          |>.congr fun M ↦ by simp [neg_sub]
      simpa using h0.const_mul c
    refine squeeze_zero' ?_ ?_ htend
    · filter_upwards [eventually_ge_atTop 1] with M _
      exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg M)
    · filter_upwards [eventually_ge_atTop 1] with M hM
      have hfin : upperDilation ω M ≠ ⊤ := hdoub.upperDilation_ne_top hM
      have hΦ_le : (upperDilation ω M).toReal ≤ c * (M : ℝ) ^ β := by
        have h := hbound M hM
        rw [← ENNReal.ofReal_toReal hfin] at h
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le
          (Real.rpow_nonneg (Nat.cast_nonneg M) β))).mp h
      calc (upperDilation ω M).toReal / (M : ℝ)
          ≤ (c * (M : ℝ) ^ β) / (M : ℝ) := div_le_div_of_nonneg_right hΦ_le (Nat.cast_nonneg M)
        _ = c * (M : ℝ) ^ (β - 1) := by
            rw [mul_div_assoc, Real.rpow_sub (by positivity : (0 : ℝ) < (M : ℝ)), Real.rpow_one]
  tfae_have 2 → 3 := by
    rintro ⟨hdoub, htend⟩
    have hev : ∀ᶠ M in atTop, (upperDilation ω M).toReal / (M : ℝ) < 1 :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    set M := max M₀ 2
    have hM2 : 2 ≤ M := le_max_right _ _
    have hfin : upperDilation ω M ≠ ⊤ := hdoub.upperDilation_ne_top (by omega)
    have hlt := hM₀ M (le_max_left _ _)
    have hreal : (upperDilation ω M).toReal < (M : ℝ) :=
      (div_lt_one (by positivity : (0 : ℝ) < (M : ℝ))).mp hlt
    refine ⟨M, hM2, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal
  tfae_have 3 → 1 := by
    rintro ⟨M₀, hM₀, hlt⟩
    have hfin : upperDilation ω M₀ ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by positivity
    set lam := (upperDilation ω M₀).toReal
    have hlam_ge1 : 1 ≤ lam := hω.one_le_toReal_upperDilation (by omega) hfin
    have hlam_lt : lam < (M₀ : ℝ) := by
      rw [← ENNReal.ofReal_toReal hfin] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hM₀_pos).mp hlt
    set β := Real.log lam / Real.log (M₀ : ℝ)
    have hβ_lt1 : β < 1 := by
      rw [div_lt_one (log_nat_pos' hM₀)]
      exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one hlam_ge1) hlam_lt
    have hβ_nonneg : 0 ≤ β := div_nonneg (Real.log_nonneg hlam_ge1) (log_nat_pos' hM₀).le
    have hM₀_rpow : (M₀ : ℝ) ^ β = lam := by
      rw [Real.rpow_def_of_pos hM₀_pos]
      have hlogM₀_ne : Real.log (M₀ : ℝ) ≠ 0 := (log_nat_pos' hM₀).ne'
      have : Real.log (M₀ : ℝ) * β = Real.log lam := by simp only [β]; field_simp
      rw [this, Real.exp_log (lt_of_lt_of_le zero_lt_one hlam_ge1)]
    refine ⟨β, hβ_lt1, lam, hlam_ge1, fun k N hk hkN ↦ ?_⟩
    set j := Nat.log M₀ (N / k)
    have hdiv_pos : 1 ≤ N / k := Nat.div_pos hkN (by omega)
    have hj_le : M₀ ^ j ≤ N / k := Nat.pow_log_le_self M₀ (by omega)
    have hj_lt : N / k < M₀ ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < M₀) (N / k)
    have hN_le : N ≤ M₀ ^ (j + 1) * k := by
      have _h1 : N / k + 1 ≤ M₀ ^ (j + 1) := hj_lt
      have hdiv := Nat.div_add_mod N k
      have hmod := Nat.mod_lt N (by omega : 0 < k)
      nlinarith
    have hpow_le : (M₀ : ℝ) ^ j ≤ (N : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
      exact_mod_cast le_trans (Nat.mul_le_mul_right k hj_le) (Nat.div_mul_le_self N k)
    have hfin_pow : upperDilation ω (M₀ ^ (j + 1)) ≠ ⊤ :=
      (lt_of_le_of_lt (hω.upperDilation_pow_le (by omega) (j + 1))
        (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin))).ne
    have hΦ_pow : (upperDilation ω (M₀ ^ (j + 1))).toReal ≤ lam ^ (j + 1) := by
      have h := ENNReal.toReal_mono (ENNReal.pow_ne_top hfin)
        (hω.upperDilation_pow_le (by omega) (j + 1))
      simpa [ENNReal.toReal_pow] using h
    have hlam_pow : lam ^ j = ((M₀ : ℝ) ^ j) ^ β := by
      rw [← hM₀_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hM₀_pos.le, ← Real.rpow_mul hM₀_pos.le]
      congr 1; ring
    calc ω N ≤ ω (M₀ ^ (j + 1) * k) := hω.mono (by omega) hN_le
      _ ≤ (upperDilation ω (M₀ ^ (j + 1))).toReal * ω k :=
          hω.mul_le_upperDilation_toReal hk hfin_pow
      _ ≤ lam ^ (j + 1) * ω k := mul_le_mul_of_nonneg_right hΦ_pow (hω.nonneg hk)
      _ = lam * (((M₀ : ℝ) ^ j) ^ β) * ω k := by rw [pow_succ, ← hlam_pow]; ring
      _ ≤ lam * ((N : ℝ) / (k : ℝ)) ^ β * ω k := by
          gcongr
          exact hω.nonneg hk
  tfae_finish

lemma IsWeight.hasURP_iff_isDoubling_and_tendsto_zero (hω : IsWeight ω) :
    HasURP ω ↔
      IsDoubling ω ∧ Tendsto (fun M : ℕ ↦ (upperDilation ω M).toReal / (M : ℝ)) atTop (𝓝 0) :=
  hω.hasURP_tfae.out 1 2

lemma IsWeight.hasURP_iff_exists_upperDilation_lt (hω : IsWeight ω) :
    HasURP ω ↔ ∃ M₀, 2 ≤ M₀ ∧ upperDilation ω M₀ < ENNReal.ofReal (M₀ : ℝ) :=
  hω.hasURP_tfae.out 1 3

/-! ### Identification with Lower and Upper Dilation Indices -/

/-- A weight `ω` satisfies the Lower Regularity Property if and only if its lower dilation index is
strictly positive. -/
theorem IsWeight.hasLRP_iff_lowerDilationIndex_pos (hω : IsWeight ω) :
    HasLRP ω ↔ 0 < lowerDilationIndex ω := by
  rw [hω.hasLRP_iff_exists_one_lt_lowerDilation, lt_lowerDilationIndex_iff]
  constructor
  · rintro ⟨M₀, hM₀, hgt⟩
    exact ⟨M₀, hM₀, ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos hgt) (log_nat_pos' hM₀))⟩
  · rintro ⟨M₀, hM₀, hpos⟩
    have hdiv : 0 < Real.log (lowerDilation ω M₀) / Real.log (M₀ : ℝ) :=
      ENNReal.ofReal_pos.mp hpos
    have hlog : 0 < Real.log (lowerDilation ω M₀) :=
      (div_pos_iff_of_pos_right (log_nat_pos' hM₀)).mp hdiv
    refine ⟨M₀, hM₀, ?_⟩
    by_contra hle
    push Not at hle
    have := Real.log_nonpos (hω.lowerDilation_pos (by omega)).le hle
    linarith

/-- For a weight `ω`, if `HasLRPWith ω α` then `ENNReal.ofReal α ≤ lowerDilationIndex ω`. -/
lemma IsWeight.ofReal_le_lowerDilationIndex_of_hasLRPWith (hω : IsWeight ω) {α : ℝ}
    (hα : HasLRPWith ω α) : ENNReal.ofReal α ≤ lowerDilationIndex ω := by
  obtain ⟨c, hc, hbound⟩ := (hω.hasLRPWith_iff hα.1).mp hα
  have htend := hω.tendsto_lowerDilationIndex
  have hlow : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (α + Real.log c / Real.log (M : ℝ)))
      atTop (𝓝 (ENNReal.ofReal α)) := by
    have hdiv : Tendsto (fun M : ℕ ↦ Real.log c / Real.log (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd : Tendsto (fun M : ℕ ↦ α + Real.log c / Real.log (M : ℝ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add hdiv
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
  refine le_of_tendsto_of_tendsto hlow htend ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  apply ENNReal.ofReal_le_ofReal
  have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos' hM
  have hM1 : 1 ≤ M := by omega
  have hlog_le : Real.log c + α * Real.log (M : ℝ) ≤ Real.log (lowerDilation ω M) := by
    have h1 := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos (by positivity) α))
      (hbound M hM1)
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (by positivity) α).ne',
      Real.log_rpow (by positivity)] at h1
    exact h1
  rw [add_div_eq_mul_add_div _ _ hlogM.ne']
  exact (div_le_div_iff_of_pos_right hlogM).mpr (by linarith)

/-- For any weight `ω`, the lower dilation index equals the supremum of all LRP exponents:
$i_\omega = \sup \{ \alpha > 0 : \omega \in \mathrm{LRP}(\alpha) \}$. -/
theorem IsWeight.lowerDilationIndex_eq_iSup_hasLRPWith (hω : IsWeight ω) :
    lowerDilationIndex ω = ⨆ α ∈ {α : ℝ | HasLRPWith ω α}, ENNReal.ofReal α := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨a, ha_gt, ha_lt⟩ := exists_between hlt
    have ha_ne_top : a ≠ ⊤ := (lt_of_lt_of_le ha_lt le_top).ne
    have ha_pos : 0 < a.toReal := by
      have : (0 : ENNReal) < a := lt_of_le_of_lt (zero_le) ha_gt
      exact ENNReal.toReal_pos this.ne' ha_ne_top
    have ha_lrp : HasLRPWith ω a.toReal := by
      rw [hω.hasLRPWith_iff ha_pos]
      have htend := hω.tendsto_lowerDilationIndex
      have hev : ∀ᶠ M in atTop,
          a < ENNReal.ofReal (Real.log (lowerDilation ω M) / Real.log (M : ℝ)) :=
        htend.eventually (lt_mem_nhds ha_lt)
      rw [eventually_atTop] at hev
      obtain ⟨M₀, hM₀⟩ := hev
      set M₁ := max M₀ 2
      have hbig : ∀ M, M₁ ≤ M → (M : ℝ) ^ a.toReal ≤ lowerDilation ω M := by
        intro M hM
        have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
        have hltM := hM₀ M (le_trans (le_max_left _ _) hM)
        rw [← ENNReal.ofReal_toReal ha_ne_top] at hltM
        have hlog_gt : a.toReal < Real.log (lowerDilation ω M) / Real.log (M : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_pos.le).mp hltM
        have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos' hM2
        have hlog_le : a.toReal * Real.log (M : ℝ) ≤ Real.log (lowerDilation ω M) :=
          ((lt_div_iff₀ hlogM).mp hlog_gt).le
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (M : ℝ)),
          ← Real.exp_log (hω.lowerDilation_pos (by omega))]
        exact Real.exp_le_exp.mpr (by linarith)
      refine ⟨(M₁ : ℝ) ^ (-a.toReal), Real.rpow_pos_of_pos (by positivity) _, fun M hM ↦ ?_⟩
      by_cases hle : M₁ ≤ M
      · have hc1 : (M₁ : ℝ) ^ (-a.toReal) ≤ 1 := by
          rw [Real.rpow_neg (Nat.cast_nonneg M₁)]
          exact inv_le_one_of_one_le₀
            (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M₁)) ha_pos.le)
        calc (M₁ : ℝ) ^ (-a.toReal) * (M : ℝ) ^ a.toReal
            ≤ 1 * (M : ℝ) ^ a.toReal :=
              mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (Nat.cast_nonneg M) _)
          _ = (M : ℝ) ^ a.toReal := one_mul _
          _ ≤ lowerDilation ω M := hbig M hle
      · push Not at hle
        have hpow_le : (M : ℝ) ^ a.toReal ≤ (M₁ : ℝ) ^ a.toReal :=
          Real.rpow_le_rpow (Nat.cast_nonneg M) (by exact_mod_cast hle.le) ha_pos.le
        have hcancel : (M₁ : ℝ) ^ (-a.toReal) * (M₁ : ℝ) ^ a.toReal = 1 := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
        calc (M₁ : ℝ) ^ (-a.toReal) * (M : ℝ) ^ a.toReal
            ≤ (M₁ : ℝ) ^ (-a.toReal) * (M₁ : ℝ) ^ a.toReal :=
              mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (Nat.cast_nonneg M₁) _)
          _ = 1 := hcancel
          _ ≤ lowerDilation ω M := hω.one_le_lowerDilation hM
    have hle_sup : a ≤ ⨆ α ∈ {α : ℝ | HasLRPWith ω α}, ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact le_biSup (fun α : ℝ ↦ ENNReal.ofReal α) ha_lrp
    exact not_lt_of_ge hle_sup ha_gt
  · refine iSup₂_le fun α hα ↦ hω.ofReal_le_lowerDilationIndex_of_hasLRPWith hα

/-- A weight `ω` satisfies the Upper Regularity Property if and only if its upper dilation index is
strictly less than `1`. -/
theorem IsWeight.hasURP_iff_upperDilationIndex_lt_one (hω : IsWeight ω) :
    HasURP ω ↔ upperDilationIndex ω < 1 := by
  rw [hω.hasURP_iff_exists_upperDilation_lt, upperDilationIndex_lt_iff]
  constructor
  · rintro ⟨M₀, hM₀, hlt⟩
    have hfin : upperDilation ω M₀ ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by positivity
    have hreal : (upperDilation ω M₀).toReal < (M₀ : ℝ) := by
      rw [← ENNReal.ofReal_toReal hfin] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hM₀_pos).mp hlt
    have hpos : 0 < (upperDilation ω M₀).toReal :=
      lt_of_lt_of_le zero_lt_one (hω.one_le_toReal_upperDilation (by omega) hfin)
    refine ⟨M₀, hM₀, hfin, ?_⟩
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      ((div_lt_one (log_nat_pos' hM₀)).mpr (Real.log_lt_log hpos hreal))
  · rintro ⟨M₀, hM₀, hfin, hlt⟩
    rw [← ENNReal.ofReal_one] at hlt
    have hdiv : Real.log (upperDilation ω M₀).toReal / Real.log (M₀ : ℝ) < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt
    have hlog : Real.log (upperDilation ω M₀).toReal < Real.log (M₀ : ℝ) :=
      (div_lt_one (log_nat_pos' hM₀)).mp hdiv
    have hpos : 0 < (upperDilation ω M₀).toReal :=
      lt_of_lt_of_le zero_lt_one (hω.one_le_toReal_upperDilation (by omega) hfin)
    have hreal : (upperDilation ω M₀).toReal < (M₀ : ℝ) :=
      (Real.log_lt_log_iff hpos (by positivity)).mp hlog
    refine ⟨M₀, hM₀, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal

/-- For a weight `ω`, if `HasURPWith ω β` then `upperDilationIndex ω ≤ ENNReal.ofReal β`. -/
lemma IsWeight.upperDilationIndex_le_ofReal_of_hasURPWith (hω : IsWeight ω) {β : ℝ}
    (hβ : HasURPWith ω β) : upperDilationIndex ω ≤ ENNReal.ofReal β := by
  obtain ⟨c, hc, hbound⟩ := (hω.hasURPWith_iff hβ.1).mp hβ
  have hdoub : IsDoubling ω :=
    hω.isDoubling_iff_forall_upperDilation_lt_top.mpr fun M hM ↦
      lt_of_le_of_lt (hbound M hM) ENNReal.ofReal_lt_top
  have htend := hω.tendsto_upperDilationIndex
  have hup : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (β + Real.log c / Real.log (M : ℝ)))
      atTop (𝓝 (ENNReal.ofReal β)) := by
    have hdiv : Tendsto (fun M : ℕ ↦ Real.log c / Real.log (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd : Tendsto (fun M : ℕ ↦ β + Real.log c / Real.log (M : ℝ)) atTop (𝓝 β) := by
      simpa using tendsto_const_nhds.add hdiv
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
  refine le_of_tendsto_of_tendsto htend hup ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hfin : upperDilation ω M ≠ ⊤ := hdoub.upperDilation_ne_top (by omega)
  simp only [hfin, ↓reduceIte]
  apply ENNReal.ofReal_le_ofReal
  have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos' hM
  have hΦ_le : (upperDilation ω M).toReal ≤ c * (M : ℝ) ^ β := by
    have h := hbound M (by omega)
    rw [← ENNReal.ofReal_toReal hfin] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le
      (Real.rpow_nonneg (Nat.cast_nonneg M) β))).mp h
  have hΦ_pos : 0 < (upperDilation ω M).toReal :=
    lt_of_lt_of_le zero_lt_one (hω.one_le_toReal_upperDilation (by omega) hfin)
  have hlog_le : Real.log (upperDilation ω M).toReal ≤ Real.log c + β * Real.log (M : ℝ) := by
    have h1 := Real.log_le_log hΦ_pos hΦ_le
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (by positivity) β).ne',
      Real.log_rpow (by positivity)] at h1
    exact h1
  rw [add_div_eq_mul_add_div _ _ hlogM.ne']
  exact (div_le_div_iff_of_pos_right hlogM).mpr (by linarith)

/-- For any weight `ω` satisfying URP, the upper dilation index equals the infimum of all URP
exponents: $I_\omega = \inf \{ \beta < 1 : \omega \in \mathrm{URP}(\beta) \}$. -/
theorem IsWeight.upperDilationIndex_eq_iInf_hasURPWith (hω : IsWeight ω) (hurp : HasURP ω) :
    upperDilationIndex ω = ⨅ β ∈ {β : ℝ | HasURPWith ω β}, ENNReal.ofReal β := by
  have hI_lt1 : upperDilationIndex ω < 1 := hω.hasURP_iff_upperDilationIndex_lt_one.mp hurp
  have hdoub : IsDoubling ω :=
    hω.isDoubling_iff_upperDilationIndex_lt_top.mpr (lt_trans hI_lt1 ENNReal.one_lt_top)
  apply le_antisymm
  · exact le_iInf₂ fun β hβ ↦ hω.upperDilationIndex_le_ofReal_of_hasURPWith hβ
  · by_contra hlt
    push Not at hlt
    set m := min 1 (⨅ β ∈ {β : ℝ | HasURPWith ω β}, ENNReal.ofReal β)
    have hI_lt_m : upperDilationIndex ω < m := lt_min hI_lt1 hlt
    obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hI_lt_m
    have hb_lt1 : b < 1 := lt_of_lt_of_le hb_lt (min_le_left _ _)
    have hb_lt_inf : b < ⨅ β ∈ {β : ℝ | HasURPWith ω β}, ENNReal.ofReal β :=
      lt_of_lt_of_le hb_lt (min_le_right _ _)
    have hb_ne_top : b ≠ ⊤ := (lt_trans hb_lt1 ENNReal.one_lt_top).ne
    have hb_toReal_lt1 : b.toReal < 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hb_ne_top] at hb_lt1
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hb_lt1
    have hI_lt_ofReal : upperDilationIndex ω < ENNReal.ofReal b.toReal := by
      rwa [ENNReal.ofReal_toReal hb_ne_top]
    obtain ⟨C, hC, hbound⟩ := hdoub.exists_mul_rpow_bound hI_lt_ofReal
    have hb_urp : HasURPWith ω b.toReal := by
      rw [hω.hasURPWith_iff hb_toReal_lt1]
      refine ⟨C, hC, fun M hM ↦ ?_⟩
      rw [upperDilation_le_iff]
      intro k hk
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ (hω.pos hk)).mpr (hbound M k hM hk)
    have hinf_le : ⨅ β ∈ {β : ℝ | HasURPWith ω β}, ENNReal.ofReal β ≤ b := by
      rw [← ENNReal.ofReal_toReal hb_ne_top]
      exact biInf_le (fun β : ℝ ↦ ENNReal.ofReal β) hb_urp
    exact not_lt_of_ge hinf_le hb_lt_inf

end RegularityDilation

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- The power weight `n ↦ (n : ℝ) ^ α`. -/
noncomputable def powerWeight (α : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ α

lemma powerWeight_def (α : ℝ) (n : ℕ) : powerWeight α n = (n : ℝ) ^ α := by rfl

@[grind =]
lemma powerWeight_apply (α : ℝ) (n : ℕ) : powerWeight α n = (n : ℝ) ^ α := by rfl

/-- For `α > 0`, `powerWeight α` is `(2 ^ α)`-doubling. -/
theorem isDoublingWeight_powerWeight {α : ℝ} (hα : 0 < α) :
    IsDoublingWeight (powerWeight α) ((2 : ℝ) ^ α) := by
  rw [isDoublingWeight_iff, isWeight_iff]
  refine ⟨⟨by simp [powerWeight_def], fun m n _hm hmn ↦ ?_, ?_⟩,
    Real.one_le_rpow (by norm_num) hα.le, fun n _hn ↦ ?_⟩
  · exact Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) hα.le
  · exact (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  · simp only [powerWeight_def, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.mul_rpow two_pos.le (Nat.cast_nonneg n)]

lemma lowerDilation_powerWeight {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 1 ≤ M) :
    lowerDilation (powerWeight α) M = (M : ℝ) ^ α := by
  have hω := (isDoublingWeight_powerWeight hα).isWeight
  apply le_antisymm
  · have h := hω.lowerDilation_le_div_one hM
    simpa [powerWeight_def] using h
  · rw [hω.le_lowerDilation_iff hM]
    intro k hk
    simp only [powerWeight_def, Nat.cast_mul]
    rw [Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg k),
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by positivity) α).ne']

lemma upperDilation_powerWeight (α : ℝ) (M : ℕ) :
    upperDilation (powerWeight α) M = ENNReal.ofReal ((M : ℝ) ^ α) := by
  apply le_antisymm
  · rw [upperDilation_le_iff]
    intro k hk
    simp only [powerWeight_def, Nat.cast_mul]
    rw [Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg k),
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by positivity) α).ne']
  · simpa [powerWeight_def] using ofReal_div_one_le_upperDilation (ω := powerWeight α) (M := M)

/-- For `α > 0`, `lowerDilationIndex (powerWeight α) = ENNReal.ofReal α`. -/
theorem lowerDilationIndex_powerWeight {α : ℝ} (hα : 0 < α) :
    lowerDilationIndex (powerWeight α) = ENNReal.ofReal α := by
  apply le_antisymm
  · rw [lowerDilationIndex_le_iff]
    intro M hM
    rw [lowerDilation_powerWeight hα (by omega), Real.log_rpow (by positivity)]
    have hlogM : Real.log (M : ℝ) ≠ 0 := (log_nat_pos' hM).ne'
    simp [mul_div_cancel_right₀ _ hlogM]
  · calc ENNReal.ofReal α
        = ENNReal.ofReal (Real.log (lowerDilation (powerWeight α) 2) / Real.log ((2 : ℕ) : ℝ)) := by
          rw [lowerDilation_powerWeight hα (by omega), Real.log_rpow (by positivity)]
          simp [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
      _ ≤ lowerDilationIndex (powerWeight α) := le_lowerDilationIndex_of_ge_two le_rfl

/-- For `α ∈ ℝ`, `upperDilationIndex (powerWeight α) = ENNReal.ofReal α`. -/
theorem upperDilationIndex_powerWeight (α : ℝ) :
    upperDilationIndex (powerWeight α) = ENNReal.ofReal α := by
  apply le_antisymm
  · have hfin : upperDilation (powerWeight α) 2 ≠ ⊤ := by
      rw [upperDilation_powerWeight]
      exact ENNReal.ofReal_ne_top
    calc upperDilationIndex (powerWeight α)
        ≤ ENNReal.ofReal
            (Real.log (upperDilation (powerWeight α) 2).toReal / Real.log ((2 : ℕ) : ℝ)) :=
          upperDilationIndex_le_of_ge_two le_rfl hfin
      _ = ENNReal.ofReal α := by
          rw [upperDilation_powerWeight,
            ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) α),
            Real.log_rpow (by positivity)]
          simp [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  · rw [le_upperDilationIndex_iff]
    intro M hM _
    rw [upperDilation_powerWeight,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg M) α),
      Real.log_rpow (by positivity),
      mul_div_cancel_right₀ _ (log_nat_pos' hM).ne']

/-- For `α > 0`, `powerWeight α` satisfies `HasLRPWith (powerWeight α) α`. -/
theorem hasLRPWith_powerWeight {α : ℝ} (hα : 0 < α) : HasLRPWith (powerWeight α) α := by
  refine ⟨hα, 1, zero_lt_one, fun k N hk _ ↦ ?_⟩
  simp only [powerWeight_def, one_mul]
  rw [Real.div_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg k),
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) α).ne']

/-- For `α < 1`, `powerWeight α` satisfies `HasURPWith (powerWeight α) α`. -/
theorem hasURPWith_powerWeight {α : ℝ} (hα1 : α < 1) :
    HasURPWith (powerWeight α) α := by
  refine ⟨hα1, 1, le_rfl, fun k N hk _ ↦ ?_⟩
  simp only [powerWeight_def, one_mul]
  rw [Real.div_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg k),
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) α).ne']

/-- The logarithmic weight `n ↦ Real.log (n + 1)`. -/
noncomputable def logWeight (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 1)

lemma logWeight_def (n : ℕ) : logWeight n = Real.log ((n : ℝ) + 1) := by rfl

@[grind =]
lemma logWeight_apply (n : ℕ) : logWeight n = Real.log ((n : ℝ) + 1) := by rfl

/-- `logWeight` is a positive nondecreasing divergent weight. -/
theorem isWeight_logWeight : IsWeight logWeight := by
  rw [isWeight_iff]
  refine ⟨?_, fun m n hm hmn ↦ ?_, ?_⟩
  · simp only [logWeight_def, Nat.cast_one]
    exact Real.log_pos (by norm_num)
  · simp only [logWeight_def]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Real.tendsto_log_atTop.comp hadd

/-- `logWeight` is a doubling weight (in fact `2`-doubling). -/
theorem isDoubling_logWeight : IsDoubling logWeight := by
  rw [isDoubling_iff]
  refine ⟨2, (isDoublingWeight_iff logWeight 2).mpr
    ⟨isWeight_logWeight, by norm_num, fun n hn ↦ ?_⟩⟩
  simp only [logWeight_def, Nat.cast_mul, Nat.cast_ofNat]
  have hle : 2 * (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  calc Real.log (2 * (n : ℝ) + 1)
      ≤ Real.log (((n : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) hle
    _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num

lemma lowerDilation_logWeight {M : ℕ} (hM : 1 ≤ M) : lowerDilation logWeight M = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hlogM_le : ∀ k : ℕ, 1 ≤ k →
        lowerDilation logWeight M ≤ Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1) :=
      fun k hk ↦ by
        simpa [logWeight_def] using isWeight_logWeight.lowerDilation_le_ratio hM hk
    have htend : Tendsto (fun k : ℕ ↦ Real.log ((M : ℝ) * (k : ℝ) + 1) / Real.log ((k : ℝ) + 1))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ Real.log ((M : ℝ) + 1 / (k : ℝ)) / Real.log ((k : ℝ) + 1))
          atTop (𝓝 0) := by
        have hnum : Tendsto (fun k : ℕ ↦ Real.log ((M : ℝ) + 1 / (k : ℝ))) atTop
            (𝓝 (Real.log (M : ℝ))) := by
          have hinner : Tendsto (fun k : ℕ ↦ (M : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (M : ℝ)) := by
            have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
            simpa using (tendsto_const_nhds (x := (M : ℝ))).add hinv
          exact (Real.continuousAt_log (by positivity)).tendsto.comp hinner
        have hden : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) atTop atTop :=
          Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hnum.div_atTop hden
      have h2 : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + 1) / (k : ℝ)) /
            Real.log ((k : ℝ) + 1)) atTop (𝓝 0) := by
          have hnum : Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + 1) / (k : ℝ))) atTop
              (𝓝 (Real.log 1)) := by
            have hinner : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
              have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              have h : Tendsto (fun k : ℕ ↦ 1 + 1 / (k : ℝ)) atTop (𝓝 1) := by
                simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
              refine h.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with k hk
              have hk_ne : (k : ℝ) ≠ 0 := by positivity
              field_simp
            exact (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
          have hden : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) atTop atTop :=
            Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact hnum.div_atTop hden
        have h1sub : Tendsto (fun k : ℕ ↦ 1 - Real.log (((k : ℝ) + 1) / (k : ℝ)) /
            Real.log ((k : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hsub
        refine h1sub.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have _hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
        rw [Real.log_div (by linarith) hk_pos.ne']
        field_simp [hlog_pos.ne']
        ring
      have hsum := h1.add h2
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hprod : ((M : ℝ) + 1 / (k : ℝ)) * (k : ℝ) = (M : ℝ) * (k : ℝ) + 1 := by
        field_simp [hk_pos.ne']
      rw [← add_div, ← Real.log_mul (by positivity) hk_pos.ne', hprod]
    have hle1 : lowerDilation logWeight M ≤ 1 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have := hlogM_le k hk
      simpa [Nat.cast_mul] using this
    linarith
  · exact isWeight_logWeight.one_le_lowerDilation hM

/-- The lower dilation index of `logWeight` is `0`, so `logWeight` does not satisfy LRP. -/
theorem lowerDilationIndex_logWeight : lowerDilationIndex logWeight = 0 := by
  apply le_antisymm _ zero_le
  rw [lowerDilationIndex_le_iff]
  intro M hM
  have hM1 : 1 ≤ M := by omega
  simp [lowerDilation_logWeight hM1]

/-- `logWeight` does not satisfy the Lower Regularity Property. -/
theorem not_hasLRP_logWeight : ¬ HasLRP logWeight := by
  rw [isWeight_logWeight.hasLRP_iff_lowerDilationIndex_pos, lowerDilationIndex_logWeight]
  exact lt_irrefl 0

/-- The square-root-logarithmic weight $\omega_\gamma(n) = \sqrt{n} (\ln(n+1))^\gamma$. -/
noncomputable def sqrtLogWeight (γ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ

lemma sqrtLogWeight_def (γ : ℝ) (n : ℕ) :
    sqrtLogWeight γ n = Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ := by rfl

@[grind =]
lemma sqrtLogWeight_apply (γ : ℝ) (n : ℕ) :
    sqrtLogWeight γ n = Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ := by rfl

/-- Helper: for any `γ ∈ ℝ`, `sqrtLogWeight γ` tends to `+∞`. -/
private lemma tendsto_sqrtLogWeight_atTop (γ : ℝ) :
    Tendsto (sqrtLogWeight γ) atTop atTop := by
  by_cases hγ : 0 ≤ γ
  · have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (Real.log ((n : ℝ) + 1)) ^ γ := by
      have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      filter_upwards [hlog_tend.eventually (eventually_ge_atTop 1)] with n hn
      exact Real.one_le_rpow hn hγ
    refine tendsto_atTop_mono' atTop ?_ hsqrt
    filter_upwards [hlog_ge] with n hn
    simp only [sqrtLogWeight_def]
    calc Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ :=
          mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
  · push Not at hγ
    have hpos : 0 < -γ := neg_pos.mpr hγ
    have hlittle : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / (4 * (-γ)))) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop (by positivity) |>.tendsto_div_nhds_zero
    have hev : ∀ᶠ n : ℕ in atTop,
        Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ ((1 : ℝ) / (4 * (-γ))) < 1 :=
      (hlittle.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually
        (gt_mem_nhds zero_lt_one)
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4))
        atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hlog_lt : Real.log ((n : ℝ) + 1) < ((n : ℝ) + 1) ^ ((1 : ℝ) / (4 * (-γ))) :=
      (div_lt_one (Real.rpow_pos_of_pos (by positivity) _)).mp hn
    have hlog_rpow : (Real.log ((n : ℝ) + 1)) ^ (-γ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow hlog_pos.le hlog_lt.le hpos.le
      rw [← Real.rpow_mul (by positivity)] at h1
      have hexp : (1 : ℝ) / (4 * (-γ)) * (-γ) = 1 / 4 := by
        have hγ_ne : γ ≠ 0 := hγ.ne
        field_simp [hγ_ne]
      rwa [hexp] at h1
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hden_le : (Real.log ((n : ℝ) + 1)) ^ (-γ) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (Real.log ((n : ℝ) + 1)) ^ (-γ)
          ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := hlog_rpow
        _ ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h2n (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow two_pos.le hn_pos.le
    simp only [sqrtLogWeight_def]
    rw [Real.sqrt_eq_rpow, show γ = -(-γ) by ring, Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv]
    have hsplit : (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsplit]
    calc (n : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4)
        = ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) /
            ((2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
          have hne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [hne]
      _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) /
            (Real.log ((n : ℝ) + 1)) ^ (-γ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos _) hden_le

/-- For `γ ≥ 0`, `sqrtLogWeight γ` is a weight. -/
theorem isWeight_sqrtLogWeight_pos {γ : ℝ} (hγ : 0 ≤ γ) : IsWeight (sqrtLogWeight γ) := by
  rw [isWeight_iff]
  refine ⟨?_, fun m n hm hmn ↦ ?_, tendsto_sqrtLogWeight_atTop γ⟩
  · simp only [sqrtLogWeight_def, Nat.cast_one, Real.sqrt_one, one_mul]
    exact Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) γ
  · simp only [sqrtLogWeight_def]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hlogm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact mul_le_mul (Real.sqrt_le_sqrt hmn_r)
      (Real.rpow_le_rpow hlogm (Real.log_le_log (by positivity) (by linarith)) hγ)
      (Real.rpow_nonneg hlogm γ) (Real.sqrt_nonneg _)

/-- For `-(Real.log 2 / 2) < γ` with `γ < 0`, `sqrtLogWeight γ` is a weight (its derivative on
`[1, ∞)` is strictly positive). -/
theorem isWeight_sqrtLogWeight_neg {γ : ℝ} (hγ_lo : -(Real.log 2 / 2) < γ) (hγ_hi : γ < 0) :
    IsWeight (sqrtLogWeight γ) := by
  rw [isWeight_iff]
  refine ⟨?_, fun m n hm hmn ↦ ?_, tendsto_sqrtLogWeight_atTop γ⟩
  · simp only [sqrtLogWeight_def, Nat.cast_one, Real.sqrt_one, one_mul]
    exact Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) γ
  · let f : ℝ → ℝ := fun x ↦ x ^ ((1 : ℝ) / 2) * (Real.log (x + 1)) ^ γ
    have hderiv : ∀ x : ℝ, 1 < x →
        HasDerivAt f
          ((1 : ℝ) / 2 * x ^ ((1 : ℝ) / 2 - 1) * (Real.log (x + 1)) ^ γ +
            x ^ ((1 : ℝ) / 2) * (1 / (x + 1) * γ * (Real.log (x + 1)) ^ (γ - 1))) x := by
      intro x hx
      have hx_ne : x ≠ 0 := by linarith
      have hx1_ne : x + 1 ≠ 0 := by linarith
      have hlog_ne : Real.log (x + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2))
          ((1 : ℝ) / 2 * x ^ ((1 : ℝ) / 2 - 1)) x := by
        simpa [one_mul] using (hasDerivAt_id x).rpow_const (p := (1 : ℝ) / 2) (Or.inl hx_ne)
      have hadd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := by
        simpa using (hasDerivAt_id x).add_const (1 : ℝ)
      have hlogx : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x :=
        hadd.log hx1_ne
      have h2 : HasDerivAt (fun t : ℝ ↦ (Real.log (t + 1)) ^ γ)
          (1 / (x + 1) * γ * (Real.log (x + 1)) ^ (γ - 1)) x :=
        hlogx.rpow_const (Or.inl hlog_ne)
      exact h1.mul h2
    have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · refine ContinuousOn.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_) ?_
        · simp only [Set.mem_Ici, id_eq] at hx ⊢; linarith
        · refine ContinuousOn.rpow_const ?_ fun x hx ↦ Or.inl ?_
          · refine Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn ?_
            intro x hx
            simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
            change x + 1 ≠ 0
            linarith
          · simp only [Set.mem_Ici] at hx
            exact (Real.log_pos (by linarith)).ne'
      · rw [interior_Ici]
        intro x hx
        exact (hderiv x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro x hx
        simp only [Set.mem_Ioi] at hx
        have hx_pos : 0 < x := by linarith
        have hlog_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
        rw [(hderiv x hx).deriv]
        have hlog_ge : Real.log 2 ≤ Real.log (x + 1) := Real.log_le_log two_pos (by linarith)
        have hfactor : (Real.log (x + 1)) ^ γ =
            (Real.log (x + 1)) ^ (γ - 1) * Real.log (x + 1) := by
          rw [← Real.rpow_add_one hlog_pos.ne', sub_add_cancel]
        have hpow_half : x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2 - 1) * x := by
          rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
        have hxpow_pos : 0 < x ^ ((1 : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hx_pos _
        have hrpow_pos : 0 < (Real.log (x + 1)) ^ (γ - 1) := Real.rpow_pos_of_pos hlog_pos _
        have hrewrite :
            (1 : ℝ) / 2 * x ^ ((1 : ℝ) / 2 - 1) * (Real.log (x + 1)) ^ γ +
              x ^ ((1 : ℝ) / 2) * (1 / (x + 1) * γ * (Real.log (x + 1)) ^ (γ - 1)) =
            x ^ ((1 : ℝ) / 2 - 1) * (Real.log (x + 1)) ^ (γ - 1) / (2 * (x + 1)) *
              ((x + 1) * Real.log (x + 1) + 2 * γ * x) := by
          rw [hfactor, hpow_half]
          field_simp [(by linarith : x + 1 ≠ 0)]
        rw [hrewrite]
        apply mul_nonneg (div_nonneg (mul_nonneg hxpow_pos.le hrpow_pos.le) (by positivity))
        have h1' : (x + 1) * Real.log 2 ≤ (x + 1) * Real.log (x + 1) :=
          mul_le_mul_of_nonneg_left hlog_ge (by linarith)
        have h2' : 0 ≤ x * (Real.log 2 + 2 * γ) :=
          mul_nonneg hx_pos.le (by linarith)
        nlinarith [Real.log_pos one_lt_two]
    have hfm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hfn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hm hmn
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hstep := hmono hfm hfn hmn_r
    simpa only [f, sqrtLogWeight_def, Real.sqrt_eq_rpow] using hstep

/-- Key log-ratio bound: for all `M, k ≥ 1`,
`1 ≤ log (M * k + 1) / log (k + 1) ≤ 1 + log M / log 2`. -/
private lemma log_mul_add_one_ratio_bounds {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    1 ≤ Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1) ∧
      Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1) ≤
        1 + Real.log (M : ℝ) / Real.log 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogk_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log two_pos (by linarith)
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 1) := lt_of_lt_of_le hlog2_pos hlogk_ge
  refine ⟨?_, ?_⟩
  · rw [one_le_div hlogk_pos]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  · have hle : ((M * k : ℕ) : ℝ) + 1 ≤ (M : ℝ) * ((k : ℝ) + 1) := by
      push_cast; nlinarith
    have hlog_le : Real.log ((M * k : ℕ) + 1 : ℝ) ≤ Real.log (M : ℝ) + Real.log ((k : ℝ) + 1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hle
    calc Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1)
        ≤ (Real.log (M : ℝ) + Real.log ((k : ℝ) + 1)) / Real.log ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right hlog_le hlogk_pos.le
      _ = 1 + Real.log (M : ℝ) / Real.log ((k : ℝ) + 1) := by
          rw [add_div, div_self hlogk_pos.ne', add_comm]
      _ ≤ 1 + Real.log (M : ℝ) / Real.log 2 := by
          gcongr

/-- Helper: `lowerDilationIndex` and `upperDilationIndex` both equal `ENNReal.ofReal (1 / 2)` for
any `sqrtLogWeight γ` that is a weight. -/
private lemma dilationIndices_sqrtLogWeight_eq_half {γ : ℝ} (hω : IsWeight (sqrtLogWeight γ)) :
    lowerDilationIndex (sqrtLogWeight γ) = ENNReal.ofReal (1 / 2) ∧
      upperDilationIndex (sqrtLogWeight γ) = ENNReal.ofReal (1 / 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlow : ∀ M : ℕ, 1 ≤ M →
      Real.sqrt (M : ℝ) * (1 + Real.log (M : ℝ) / Real.log 2) ^ (-|γ|) ≤
        lowerDilation (sqrtLogWeight γ) M := by
    intro M hM
    rw [hω.le_lowerDilation_iff hM]
    intro k hk
    have ⟨hr_ge1, hr_le⟩ := log_mul_add_one_ratio_bounds hM hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hMk1 : (1 : ℝ) ≤ ((M * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hk
    have hlogk_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hlogMk_pos : 0 < Real.log ((M * k : ℕ) + 1 : ℝ) := Real.log_pos (by linarith)
    have hratio : sqrtLogWeight γ (M * k) / sqrtLogWeight γ k =
        Real.sqrt (M : ℝ) * (Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1)) ^ γ := by
      rw [Real.div_rpow hlogMk_pos.le hlogk_pos.le]
      simp only [sqrtLogWeight_def, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg M)]
      have hsq_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq_ne]
    rw [hratio]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    set r := Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1)
    set B := 1 + Real.log (M : ℝ) / Real.log 2
    have _hB_ge1 : 1 ≤ B := by
      have : 0 ≤ Real.log (M : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) hlog2_pos.le
      linarith
    have hr_pos : 0 < r := by linarith
    calc B ^ (-|γ|) ≤ r ^ (-|γ|) :=
          Real.rpow_le_rpow_of_nonpos hr_pos hr_le (neg_nonpos.mpr (abs_nonneg γ))
      _ ≤ r ^ γ :=
          Real.rpow_le_rpow_of_exponent_le hr_ge1 (neg_abs_le γ)
  have hup : ∀ M : ℕ, 1 ≤ M →
      upperDilation (sqrtLogWeight γ) M ≤
        ENNReal.ofReal (Real.sqrt (M : ℝ) * (1 + Real.log (M : ℝ) / Real.log 2) ^ |γ|) := by
    intro M hM
    rw [upperDilation_le_iff]
    intro k hk
    apply ENNReal.ofReal_le_ofReal
    have ⟨hr_ge1, hr_le⟩ := log_mul_add_one_ratio_bounds hM hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hMk1 : (1 : ℝ) ≤ ((M * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hk
    have hlogk_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hlogMk_pos : 0 < Real.log ((M * k : ℕ) + 1 : ℝ) := Real.log_pos (by linarith)
    have hratio : sqrtLogWeight γ (M * k) / sqrtLogWeight γ k =
        Real.sqrt (M : ℝ) * (Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1)) ^ γ := by
      rw [Real.div_rpow hlogMk_pos.le hlogk_pos.le]
      simp only [sqrtLogWeight_def, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg M)]
      have hsq_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq_ne]
    rw [hratio]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    set r := Real.log ((M * k : ℕ) + 1 : ℝ) / Real.log ((k : ℝ) + 1)
    set B := 1 + Real.log (M : ℝ) / Real.log 2
    calc r ^ γ ≤ r ^ |γ| := Real.rpow_le_rpow_of_exponent_le hr_ge1 (le_abs_self γ)
      _ ≤ B ^ |γ| := Real.rpow_le_rpow (by linarith) hr_le (abs_nonneg γ)
  have hlogB_zero : Tendsto (fun M : ℕ ↦
      Real.log (1 + Real.log (M : ℝ) / Real.log 2) / Real.log (M : ℝ)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have hinner : Tendsto (fun M : ℕ ↦ 1 + Real.log (M : ℝ) / Real.log 2) atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog2_pos)
    have hcomp := ht1.comp hinner
    have hratio : Tendsto (fun M : ℕ ↦ (1 + Real.log (M : ℝ) / Real.log 2) / Real.log (M : ℝ))
        atTop (𝓝 (1 / Real.log 2)) := by
      have h0 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / Real.log (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hadd := h0.add (tendsto_const_nhds (x := 1 / Real.log 2))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hne : Real.log (M : ℝ) ≠ 0 := (log_nat_pos' hM).ne'
      field_simp [hne, hlog2_pos.ne']
    have hmul := hcomp.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    simp only [Function.comp_apply]
    have hB_pos : 0 < 1 + Real.log (M : ℝ) / Real.log 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (log_nat_pos' hM).le hlog2_pos.le)
    rw [div_mul_div_cancel₀ hB_pos.ne']
  have hi_ge : ENNReal.ofReal (1 / 2) ≤ lowerDilationIndex (sqrtLogWeight γ) := by
    have ht_low : Tendsto (fun M : ℕ ↦
        ENNReal.ofReal (1 / 2 - |γ| * (Real.log (1 + Real.log (M : ℝ) / Real.log 2) /
          Real.log (M : ℝ)))) atTop (𝓝 (ENNReal.ofReal (1 / 2))) := by
      have hsub : Tendsto (fun M : ℕ ↦
          1 / 2 - |γ| * (Real.log (1 + Real.log (M : ℝ) / Real.log 2) / Real.log (M : ℝ)))
          atTop (𝓝 (1 / 2)) := by
        simpa using tendsto_const_nhds.sub (hlogB_zero.const_mul |γ|)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    refine le_of_tendsto_of_tendsto ht_low hω.tendsto_lowerDilationIndex ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    apply ENNReal.ofReal_le_ofReal
    have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos' hM
    have hB_pos : 0 < 1 + Real.log (M : ℝ) / Real.log 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hlogM.le hlog2_pos.le)
    have hM1 : 1 ≤ M := by omega
    have hlog_le : Real.log (Real.sqrt (M : ℝ) * (1 + Real.log (M : ℝ) / Real.log 2) ^ (-|γ|)) ≤
        Real.log (lowerDilation (sqrtLogWeight γ) M) :=
      Real.log_le_log (mul_pos (Real.sqrt_pos.mpr (by positivity))
        (Real.rpow_pos_of_pos hB_pos _)) (hlow M hM1)
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne'
      (Real.rpow_pos_of_pos hB_pos _).ne', Real.log_sqrt (Nat.cast_nonneg M),
      Real.log_rpow hB_pos] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlogM.le
    calc 1 / 2 - |γ| * (Real.log (1 + Real.log (M : ℝ) / Real.log 2) / Real.log (M : ℝ))
        = (Real.log (M : ℝ) / 2 + -|γ| * Real.log (1 + Real.log (M : ℝ) / Real.log 2)) /
            Real.log (M : ℝ) := by
          field_simp [hlogM.ne']
          ring
      _ ≤ Real.log (lowerDilation (sqrtLogWeight γ) M) / Real.log (M : ℝ) := hdiv
  have hI_le : upperDilationIndex (sqrtLogWeight γ) ≤ ENNReal.ofReal (1 / 2) := by
    have ht_up : Tendsto (fun M : ℕ ↦
        ENNReal.ofReal (1 / 2 + |γ| * (Real.log (1 + Real.log (M : ℝ) / Real.log 2) /
          Real.log (M : ℝ)))) atTop (𝓝 (ENNReal.ofReal (1 / 2))) := by
      have hadd : Tendsto (fun M : ℕ ↦
          1 / 2 + |γ| * (Real.log (1 + Real.log (M : ℝ) / Real.log 2) / Real.log (M : ℝ)))
          atTop (𝓝 (1 / 2)) := by
        simpa using tendsto_const_nhds.add (hlogB_zero.const_mul |γ|)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
    refine le_of_tendsto_of_tendsto hω.tendsto_upperDilationIndex ht_up ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM1 : 1 ≤ M := by omega
    have hfin : upperDilation (sqrtLogWeight γ) M ≠ ⊤ :=
      (lt_of_le_of_lt (hup M hM1) ENNReal.ofReal_lt_top).ne
    simp only [hfin, ↓reduceIte]
    apply ENNReal.ofReal_le_ofReal
    have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos' hM
    have hB_pos : 0 < 1 + Real.log (M : ℝ) / Real.log 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hlogM.le hlog2_pos.le)
    have hΦ_le : (upperDilation (sqrtLogWeight γ) M).toReal ≤
        Real.sqrt (M : ℝ) * (1 + Real.log (M : ℝ) / Real.log 2) ^ |γ| := by
      have h := hup M hM1
      rw [← ENNReal.ofReal_toReal hfin] at h
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg hB_pos.le _))).mp h
    have hΦ_pos : 0 < (upperDilation (sqrtLogWeight γ) M).toReal :=
      lt_of_lt_of_le zero_lt_one (hω.one_le_toReal_upperDilation hM1 hfin)
    have hlog_le : Real.log (upperDilation (sqrtLogWeight γ) M).toReal ≤
        Real.log (M : ℝ) / 2 + |γ| * Real.log (1 + Real.log (M : ℝ) / Real.log 2) := by
      have h1 := Real.log_le_log hΦ_pos hΦ_le
      rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne'
        (Real.rpow_pos_of_pos hB_pos _).ne', Real.log_sqrt (Nat.cast_nonneg M),
        Real.log_rpow hB_pos] at h1
      exact h1
    calc Real.log (upperDilation (sqrtLogWeight γ) M).toReal / Real.log (M : ℝ)
        ≤ (Real.log (M : ℝ) / 2 + |γ| * Real.log (1 + Real.log (M : ℝ) / Real.log 2)) /
            Real.log (M : ℝ) := div_le_div_of_nonneg_right hlog_le hlogM.le
      _ = 1 / 2 + |γ| * (Real.log (1 + Real.log (M : ℝ) / Real.log 2) / Real.log (M : ℝ)) := by
          field_simp [hlogM.ne']
  have hle := hω.lowerDilationIndex_le_upperDilationIndex
  exact ⟨le_antisymm (le_trans hle hI_le) hi_ge, le_antisymm hI_le (le_trans hi_ge hle)⟩

/-- For `-(Real.log 2 / 2) < γ < 0`, the lower dilation index of `sqrtLogWeight γ` is `1 / 2`. -/
theorem lowerDilationIndex_sqrtLogWeight_neg {γ : ℝ} (hγ_lo : -(Real.log 2 / 2) < γ)
    (hγ_hi : γ < 0) :
    lowerDilationIndex (sqrtLogWeight γ) = ENNReal.ofReal (1 / 2) :=
  (dilationIndices_sqrtLogWeight_eq_half (isWeight_sqrtLogWeight_neg hγ_lo hγ_hi)).1

/-- For `-(Real.log 2 / 2) < γ < 0`, the upper dilation index of `sqrtLogWeight γ` is `1 / 2`. -/
theorem upperDilationIndex_sqrtLogWeight_neg {γ : ℝ} (hγ_lo : -(Real.log 2 / 2) < γ)
    (hγ_hi : γ < 0) :
    upperDilationIndex (sqrtLogWeight γ) = ENNReal.ofReal (1 / 2) :=
  (dilationIndices_sqrtLogWeight_eq_half (isWeight_sqrtLogWeight_neg hγ_lo hγ_hi)).2

/-- For `γ < 0`, `sqrtLogWeight γ` fails `HasLRPWith · (1 / 2)`. -/
theorem not_hasLRPWith_half_sqrtLogWeight_neg {γ : ℝ} (hγ_hi : γ < 0) :
    ¬ HasLRPWith (sqrtLogWeight γ) (1 / 2) := by
  intro hlrp
  obtain ⟨_, C, hC, hbound⟩ := hlrp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < C * (Real.log 2) ^ γ := mul_pos hC (Real.rpow_pos_of_pos hlog2_pos γ)
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have htend : Tendsto (fun N : ℕ ↦ (Real.log ((N : ℝ) + 1)) ^ γ) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hγ_hi)).comp hlog_atTop).congr fun N ↦ by simp
  have hle0 : C * (Real.log 2) ^ γ ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := hbound 1 N le_rfl hN
    simp only [sqrtLogWeight_def, Nat.cast_one, div_one, Real.sqrt_one, one_mul,
      ← Real.sqrt_eq_rpow] at h
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hmul : Real.sqrt (N : ℝ) * (C * (Real.log 2) ^ γ) ≤
        Real.sqrt (N : ℝ) * (Real.log ((N : ℝ) + 1)) ^ γ := by
      have h2 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h2] at h
      linarith
    exact le_of_mul_le_mul_left hmul hsq_pos
  linarith

/-- For `γ > 0`, the lower dilation index of `sqrtLogWeight γ` is `1 / 2`. -/
theorem lowerDilationIndex_sqrtLogWeight_pos {γ : ℝ} (hγ : 0 < γ) :
    lowerDilationIndex (sqrtLogWeight γ) = ENNReal.ofReal (1 / 2) :=
  (dilationIndices_sqrtLogWeight_eq_half (isWeight_sqrtLogWeight_pos hγ.le)).1

/-- For `γ > 0`, the upper dilation index of `sqrtLogWeight γ` is `1 / 2`. -/
theorem upperDilationIndex_sqrtLogWeight_pos {γ : ℝ} (hγ : 0 < γ) :
    upperDilationIndex (sqrtLogWeight γ) = ENNReal.ofReal (1 / 2) :=
  (dilationIndices_sqrtLogWeight_eq_half (isWeight_sqrtLogWeight_pos hγ.le)).2

/-- For `γ > 0`, `sqrtLogWeight γ` fails `HasURPWith · (1 / 2)` even though its upper dilation
index equals `1 / 2`. -/
theorem not_hasURPWith_half_sqrtLogWeight_pos {γ : ℝ} (hγ : 0 < γ) :
    ¬ HasURPWith (sqrtLogWeight γ) (1 / 2) := by
  intro hurp
  obtain ⟨_, C, _hC, hbound⟩ := hurp
  have htend : Tendsto (fun N : ℕ ↦ (Real.log ((N : ℝ) + 1)) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp htend (C * (Real.log 2) ^ γ + 1)
  set N := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have h := hbound 1 N le_rfl hN1
  simp only [sqrtLogWeight_def, Nat.cast_one, div_one, Real.sqrt_one, one_mul,
    ← Real.sqrt_eq_rpow] at h
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2] at h
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hmul : Real.sqrt (N : ℝ) * (Real.log ((N : ℝ) + 1)) ^ γ ≤
      Real.sqrt (N : ℝ) * (C * (Real.log 2) ^ γ) := by linarith
  have hle := le_of_mul_le_mul_left hmul hsq_pos
  have hge := hN₀ N (le_max_left _ _)
  linarith

end Witnesses

end

end PaperLib.WeightDilation
