module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Mass Dimension of Subsets of `ℕ`

Lower and upper mass dimension of subsets $A \subseteq \mathbb{N}$ via `Dynamics.prefixCardIcc`,
power-law threshold characterizations in `ℝ≥0∞`, positive-density and prime-number evaluations,
the power-weighted counting sum dichotomy via Abel summation, and separation witnesses.

## Main declarations

- `PaperLib.Dynamics.lowerMassDim`, `PaperLib.Dynamics.upperMassDim`,
  `PaperLib.Dynamics.HasMassDim`, `PaperLib.Dynamics.hasMassDim_iff_tendsto`, unit-interval bounds,
  boundedness/coboundedness guards, monotonicity, finite sets, `∅`/`Set.univ`, and `Set.Ici 1`
  congruence.
- `PaperLib.Dynamics.tendsto_prefixCardIcc_div_rpow_zero_of_upperMassDim_lt`,
  `PaperLib.Dynamics.frequently_le_prefixCardIcc_div_rpow_of_lt_upperMassDim`,
  `PaperLib.Dynamics.limsup_prefixCardIcc_div_rpow_eq_top_of_lt_upperMassDim`,
  `PaperLib.Dynamics.tendsto_prefixCardIcc_div_rpow_atTop_of_lt_lowerMassDim`,
  `PaperLib.Dynamics.liminf_prefixCardIcc_div_rpow_eq_top_of_lt_lowerMassDim`,
  `PaperLib.Dynamics.upperMassDim_le_of_tendsto_div_rpow_zero`,
  `PaperLib.Dynamics.le_upperMassDim_of_limsup_div_rpow_pos`,
  `PaperLib.Dynamics.le_lowerMassDim_of_liminf_div_rpow_pos`,
  `PaperLib.Dynamics.le_lowerMassDim_of_tendsto_div_rpow_atTop`,
  `PaperLib.Dynamics.upperMassDim_eq_sSup`, `PaperLib.Dynamics.lowerMassDim_eq_sSup`,
  `PaperLib.Dynamics.hasMassDim_of_tendsto_prefixCardIcc_div_rpow`.
- `PaperLib.Dynamics.upperMassDim_eq_one_of_upperNaturalDensity_pos`,
  `PaperLib.Dynamics.hasMassDim_primes`, `PaperLib.Dynamics.upperMassDim_primes`,
  `PaperLib.Dynamics.lowerMassDim_primes`.
- `PaperLib.Dynamics.weightedPowerSum`,
  `PaperLib.Dynamics.tendsto_weightedPowerSum_div_rpow_zero_of_gt`,
  `PaperLib.Dynamics.frequently_le_weightedPowerSum_div_rpow_of_lt`,
  `PaperLib.Dynamics.limsup_weightedPowerSum_div_rpow_eq_top_of_lt`,
  `PaperLib.Dynamics.tendsto_weightedPowerSum_div_rpow_atTop_of_hasMassDim`,
  `PaperLib.Dynamics.liminf_weightedPowerSum_div_rpow_eq_top_of_hasMassDim`,
  `PaperLib.Dynamics.summable_indicator_rpow_neg_of_upperMassDim_lt`,
  `PaperLib.Dynamics.summable_ite_rpow_neg_of_upperMassDim_lt`.
- `PaperLib.Dynamics.dyadicPowSet`, `PaperLib.Dynamics.hasMassDim_dyadicPowSet`,
  `PaperLib.Dynamics.upperMassDim_dyadicPowSet`, `PaperLib.Dynamics.oscillatingMassSet`,
  `PaperLib.Dynamics.lowerMassDim_oscillatingMassSet_le`,
  `PaperLib.Dynamics.upperMassDim_oscillatingMassSet`,
  `PaperLib.Dynamics.not_hasMassDim_oscillatingMassSet`, `PaperLib.Dynamics.exists_hasMassDim`,
  `PaperLib.Dynamics.exists_not_hasMassDim`.
-/

public section

open Dynamics

namespace PaperLib.Dynamics

section Basic

private lemma log_natCast_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < N))

private lemma tendsto_log_natCast :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Lower mass dimension
$\underline{\dim}_{\mathrm{M}}(A) = \liminf_{N \to \infty} \log |A \cap \{1, \dots, N\}| / \log N$
of $A \subseteq \mathbb{N}$. -/
noncomputable def lowerMassDim (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ)) Filter.atTop

/-- Upper mass dimension
$\overline{\dim}_{\mathrm{M}}(A) = \limsup_{N \to \infty} \log |A \cap \{1, \dots, N\}| / \log N$
of $A \subseteq \mathbb{N}$. -/
noncomputable def upperMassDim (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ)) Filter.atTop

/-- Predicate asserting that $A \subseteq \mathbb{N}$ has a well-defined mass dimension
($\underline{\dim}_{\mathrm{M}}(A) = \overline{\dim}_{\mathrm{M}}(A)$). -/
def HasMassDim (A : Set ℕ) : Prop :=
  lowerMassDim A = upperMassDim A

/-- Unfolding equation for `lowerMassDim`. -/
lemma lowerMassDim_def (A : Set ℕ) :
    lowerMassDim A =
      Filter.liminf (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ))
        Filter.atTop := by rfl

/-- Unfolding equation for `upperMassDim`. -/
lemma upperMassDim_def (A : Set ℕ) :
    upperMassDim A =
      Filter.limsup (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ))
        Filter.atTop := by rfl

/-- Unfolding equation for `HasMassDim`. -/
lemma hasMassDim_def (A : Set ℕ) : HasMassDim A = (lowerMassDim A = upperMassDim A) := by rfl

/-- Characterization of `HasMassDim A` as `lowerMassDim A = upperMassDim A`. -/
@[simp, grind =]
lemma hasMassDim_iff (A : Set ℕ) : HasMassDim A ↔ lowerMassDim A = upperMassDim A := by
  exact Iff.rfl

/-- Every logarithmic prefix ratio $\log |A \cap \{1, \dots, N\}| / \log N$ is nonnegative. -/
theorem log_prefixCardIcc_div_log_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ) := by
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp
  · rcases eq_or_ne (prefixCardIcc A N) 0 with h0 | hne
    · simp [h0]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne))
        (log_natCast_pos (by omega)).le

/-- Every logarithmic prefix ratio $\log |A \cap \{1, \dots, N\}| / \log N$ is at most $1$. -/
theorem log_prefixCardIcc_div_log_le_one (A : Set ℕ) (N : ℕ) :
    Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ) ≤ 1 := by
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp
  · rcases eq_or_ne (prefixCardIcc A N) 0 with h0 | hne
    · simp [h0]
    · exact (div_le_one (log_natCast_pos (by omega))).mpr (Real.log_le_log
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_le.mpr (prefixCardIcc_le A N)))

/-- Upper-boundedness guard for `Filter.limsup` of the logarithmic prefix ratio on `ℝ`. -/
theorem isBoundedUnder_le_log_prefixCardIcc_div_log (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, log_prefixCardIcc_div_log_le_one A⟩

/-- Coboundedness guard for `Filter.limsup` of the logarithmic prefix ratio on `ℝ`. -/
theorem isCoboundedUnder_le_log_prefixCardIcc_div_log (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (log_prefixCardIcc_div_log_nonneg A)

/-- Lower-boundedness guard for `Filter.liminf` of the logarithmic prefix ratio on `ℝ`. -/
theorem isBoundedUnder_ge_log_prefixCardIcc_div_log (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, log_prefixCardIcc_div_log_nonneg A⟩

/-- Coboundedness guard for `Filter.liminf` of the logarithmic prefix ratio on `ℝ`. -/
theorem isCoboundedUnder_ge_log_prefixCardIcc_div_log (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (log_prefixCardIcc_div_log_le_one A)

/-- Lower mass dimension is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem lowerMassDim_nonneg (A : Set ℕ) : 0 ≤ lowerMassDim A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_log_prefixCardIcc_div_log A)
    (Filter.Eventually.of_forall (log_prefixCardIcc_div_log_nonneg A))

/-- Lower mass dimension never exceeds upper mass dimension. -/
theorem lowerMassDim_le_upperMassDim (A : Set ℕ) : lowerMassDim A ≤ upperMassDim A :=
  Filter.liminf_le_limsup (isBoundedUnder_le_log_prefixCardIcc_div_log A)
    (isBoundedUnder_ge_log_prefixCardIcc_div_log A)

/-- Upper mass dimension is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem upperMassDim_nonneg (A : Set ℕ) : 0 ≤ upperMassDim A :=
  (lowerMassDim_nonneg A).trans (lowerMassDim_le_upperMassDim A)

/-- Upper mass dimension is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem upperMassDim_le_one (A : Set ℕ) : upperMassDim A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_log_prefixCardIcc_div_log A)
    (Filter.Eventually.of_forall (log_prefixCardIcc_div_log_le_one A))

/-- Lower mass dimension is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem lowerMassDim_le_one (A : Set ℕ) : lowerMassDim A ≤ 1 :=
  (lowerMassDim_le_upperMassDim A).trans (upperMassDim_le_one A)

private lemma log_prefixCardIcc_div_log_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ) ≤
      Real.log (prefixCardIcc B N : ℝ) / Real.log (N : ℝ) := by
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp
  · rcases eq_or_ne (prefixCardIcc A N) 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]; exact log_prefixCardIcc_div_log_nonneg B N
    · exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
        (Nat.cast_le.mpr (prefixCardIcc_mono h N))) (log_natCast_pos (by omega)).le

/-- Monotonicity of lower mass dimension under set inclusion $A \subseteq B$. -/
theorem lowerMassDim_mono {A B : Set ℕ} (h : A ⊆ B) : lowerMassDim A ≤ lowerMassDim B :=
  Filter.liminf_le_liminf (Filter.Eventually.of_forall (log_prefixCardIcc_div_log_mono h))
    (isBoundedUnder_ge_log_prefixCardIcc_div_log A)
    (isCoboundedUnder_ge_log_prefixCardIcc_div_log B)

/-- Monotonicity of upper mass dimension under set inclusion $A \subseteq B$. -/
theorem upperMassDim_mono {A B : Set ℕ} (h : A ⊆ B) : upperMassDim A ≤ upperMassDim B :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall (log_prefixCardIcc_div_log_mono h))
    (isCoboundedUnder_le_log_prefixCardIcc_div_log A)
    (isBoundedUnder_le_log_prefixCardIcc_div_log B)

/-- Every finite subset of $\mathbb{N}$ has upper mass dimension $0$. -/
theorem upperMassDim_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) : upperMassDim A = 0 := by
  have htop : Filter.Tendsto (fun N : ℕ ↦ Real.log ((A.ncard : ℝ) + 1) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast
  have hlim : Filter.Tendsto (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall (log_prefixCardIcc_div_log_nonneg A))
      ((Filter.eventually_ge_atTop 2).mono fun N hN ↦ ?_) htop
    rcases eq_or_ne (prefixCardIcc A N) 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
      exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
        (log_natCast_pos hN).le
    · exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
        ((Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left hA)).trans
          (le_add_of_nonneg_right zero_le_one))) (log_natCast_pos hN).le
  exact hlim.limsup_eq

/-- Every finite subset of $\mathbb{N}$ has lower mass dimension $0$. -/
theorem lowerMassDim_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) : lowerMassDim A = 0 :=
  le_antisymm ((lowerMassDim_le_upperMassDim A).trans (upperMassDim_eq_zero_of_finite hA).le)
    (lowerMassDim_nonneg A)

/-- Every finite subset of $\mathbb{N}$ has a well-defined mass dimension (equal to $0$). -/
theorem hasMassDim_of_finite {A : Set ℕ} (hA : A.Finite) : HasMassDim A := by
  rw [hasMassDim_iff, lowerMassDim_eq_zero_of_finite hA, upperMassDim_eq_zero_of_finite hA]

/-- The empty set has lower mass dimension $0$. -/
@[simp]
theorem lowerMassDim_empty : lowerMassDim ∅ = 0 :=
  lowerMassDim_eq_zero_of_finite Set.finite_empty

/-- The empty set has upper mass dimension $0$. -/
@[simp]
theorem upperMassDim_empty : upperMassDim ∅ = 0 :=
  upperMassDim_eq_zero_of_finite Set.finite_empty

private lemma tendsto_log_prefixCardIcc_div_log_univ :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (prefixCardIcc Set.univ N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 2).mono fun N hN ↦ by
    dsimp only; rw [prefixCardIcc_univ, div_self (log_natCast_pos hN).ne'])

/-- The full set $\mathbb{N}$ has lower mass dimension $1$. -/
@[simp]
theorem lowerMassDim_univ : lowerMassDim Set.univ = 1 :=
  tendsto_log_prefixCardIcc_div_log_univ.liminf_eq

/-- The full set $\mathbb{N}$ has upper mass dimension $1$. -/
@[simp]
theorem upperMassDim_univ : upperMassDim Set.univ = 1 :=
  tendsto_log_prefixCardIcc_div_log_univ.limsup_eq

/-- The full set $\mathbb{N}$ has a well-defined mass dimension (equal to $1$). -/
theorem hasMassDim_univ : HasMassDim Set.univ := by
  rw [hasMassDim_iff, lowerMassDim_univ, upperMassDim_univ]

private lemma prefixCardIcc_congr_Ici {A B : Set ℕ} (h : A ∩ Set.Ici 1 = B ∩ Set.Ici 1) (N : ℕ) :
    prefixCardIcc A N = prefixCardIcc B N := by
  rw [prefixCardIcc_def, prefixCardIcc_def, ← Set.Ici_inter_Iic, ← Set.inter_assoc,
    ← Set.inter_assoc, h]

/-- Lower mass dimension depends only on $A \cap [1, \infty)$. -/
theorem lowerMassDim_congr_Ici {A B : Set ℕ} (h : A ∩ Set.Ici 1 = B ∩ Set.Ici 1) :
    lowerMassDim A = lowerMassDim B := by
  simp only [lowerMassDim_def, prefixCardIcc_congr_Ici h]

/-- Upper mass dimension depends only on $A \cap [1, \infty)$. -/
theorem upperMassDim_congr_Ici {A B : Set ℕ} (h : A ∩ Set.Ici 1 = B ∩ Set.Ici 1) :
    upperMassDim A = upperMassDim B := by
  simp only [upperMassDim_def, prefixCardIcc_congr_Ici h]

/-- When $A$ has a mass dimension, the logarithmic prefix ratio converges to `upperMassDim A`. -/
theorem HasMassDim.tendsto_upperMassDim {A : Set ℕ} (hA : HasMassDim A) :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds (upperMassDim A)) :=
  tendsto_of_le_liminf_of_limsup_le hA.symm.le le_rfl
    (isBoundedUnder_le_log_prefixCardIcc_div_log A) (isBoundedUnder_ge_log_prefixCardIcc_div_log A)

/-- $A \subseteq \mathbb{N}$ has a mass dimension iff $\log |A \cap \{1, \dots, N\}| / \log N$
converges to a real limit as $N \to \infty$. -/
theorem hasMassDim_iff_tendsto (A : Set ℕ) :
    HasMassDim A ↔ ∃ d : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ))
        Filter.atTop (nhds d) :=
  ⟨fun hA ↦ ⟨upperMassDim A, hA.tendsto_upperMassDim⟩, fun ⟨_, hd⟩ ↦ by
    rw [hasMassDim_iff, lowerMassDim_def, upperMassDim_def, hd.liminf_eq, hd.limsup_eq]⟩

end Basic

section PowerLaw

private lemma prefixCardIcc_div_rpow_le_of_log_div_le {A : Set ℕ} {β γ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hlog : Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ) ≤ β) :
    (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ ≤ (N : ℝ) ^ (β - γ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rcases eq_or_ne (prefixCardIcc A N) 0 with h0 | hne
  · rw [h0, Nat.cast_zero, zero_div]; exact Real.rpow_nonneg hNpos.le _
  · have hcle : (prefixCardIcc A N : ℝ) ≤ (N : ℝ) ^ β := by
      rw [← Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)), Real.rpow_def_of_pos hNpos,
        mul_comm]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ (log_natCast_pos hN)).mp hlog)
    rw [Real.rpow_sub hNpos]
    exact div_le_div_of_nonneg_right hcle (Real.rpow_nonneg hNpos.le γ)

private lemma rpow_le_prefixCardIcc_div_rpow_of_lt_log_div {A : Set ℕ} {β γ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hβ : 0 ≤ β)
    (hlog : β < Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ)) :
    (N : ℝ) ^ (β - γ) ≤ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hne : prefixCardIcc A N ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero, Real.log_zero, zero_div] at hlog; linarith
  have hcle : (N : ℝ) ^ β ≤ (prefixCardIcc A N : ℝ) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)), Real.rpow_def_of_pos hNpos,
      mul_comm]
    exact Real.exp_le_exp.mpr ((lt_div_iff₀ (log_natCast_pos hN)).mp hlog).le
  rw [Real.rpow_sub hNpos]
  exact div_le_div_of_nonneg_right hcle (Real.rpow_nonneg hNpos.le γ)

private lemma ennreal_limsup_eq_top_of_frequently {u : ℕ → ℝ}
    (hfreq : ∀ M : ℝ, ∃ᶠ N : ℕ in Filter.atTop, M ≤ u N) :
    Filter.limsup (fun N : ℕ ↦ ENNReal.ofReal (u N)) Filter.atTop = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  lift c to NNReal using hc.ne
  refine ((by exact_mod_cast lt_add_one c : (c : ENNReal) < ((c + 1 : NNReal) : ENNReal)).trans_le
    (Filter.le_limsup_of_frequently_le ((hfreq ((c + 1 : NNReal) : ℝ)).mono fun _ hN ↦ ?_)))
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hN

private lemma ennreal_liminf_eq_top_of_tendsto_atTop {u : ℕ → ℝ}
    (htend : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (u N)) Filter.atTop = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  lift c to NNReal using hc.ne
  refine ((by exact_mod_cast lt_add_one c : (c : ENNReal) < ((c + 1 : NNReal) : ENNReal)).trans_le
    (Filter.le_liminf_of_le (by isBoundedDefault)
      ((htend.eventually (Filter.eventually_ge_atTop ((c + 1 : NNReal) : ℝ))).mono fun _ hN ↦ ?_)))
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hN

private lemma tendsto_natCast_rpow_neg_zero {s : ℝ} (hs : s < 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ s) Filter.atTop (nhds 0) :=
  ((tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp tendsto_natCast_atTop_atTop).congr fun _ ↦ by
    simp only [Function.comp_def, neg_neg]

/-- Above the upper mass dimension ($\overline{\dim}_{\mathrm{M}}(A) < \gamma$),
$|A \cap \{1, \dots, N\}| / N^\gamma \to 0$. -/
theorem tendsto_prefixCardIcc_div_rpow_zero_of_upperMassDim_lt {A : Set ℕ} {γ : ℝ}
    (hγ : upperMassDim A < γ) :
    Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)
      Filter.atTop (nhds 0) := by
  let β : ℝ := (upperMassDim A + γ) / 2
  have hβ : upperMassDim A < β := by dsimp only [β]; linarith
  have hev := Filter.eventually_lt_of_limsup_lt hβ (isBoundedUnder_le_log_prefixCardIcc_div_log A)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (((Filter.eventually_ge_atTop 2).and hev).mono fun _ ⟨hN, hlog⟩ ↦
      prefixCardIcc_div_rpow_le_of_log_div_le hN hlog.le)
    (tendsto_natCast_rpow_neg_zero (by dsimp only [β]; linarith))

/-- Below the upper mass dimension ($0 \le \gamma < \overline{\dim}_{\mathrm{M}}(A)$),
$|A \cap \{1, \dots, N\}| / N^\gamma$ is unbounded along `Filter.atTop`. -/
theorem frequently_le_prefixCardIcc_div_rpow_of_lt_upperMassDim {A : Set ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < upperMassDim A) (M : ℝ) :
    ∃ᶠ N : ℕ in Filter.atTop, M ≤ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ := by
  let β : ℝ := (γ + upperMassDim A) / 2
  have hβ : β < upperMassDim A := by dsimp only [β]; linarith
  have hfreq := Filter.frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_log_prefixCardIcc_div_log A) hβ
  have hevM : ∀ᶠ N : ℕ in Filter.atTop, M ≤ (N : ℝ) ^ (β - γ) :=
    ((tendsto_rpow_atTop (by dsimp only [β]; linarith)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop M)
  exact (hfreq.and_eventually ((Filter.eventually_ge_atTop 2).and hevM)).mono
    fun _ ⟨hlog, hN, hM⟩ ↦ hM.trans
      (rpow_le_prefixCardIcc_div_rpow_of_lt_log_div hN (by dsimp only [β]; linarith) hlog)

/-- Below the upper mass dimension ($0 \le \gamma < \overline{\dim}_{\mathrm{M}}(A)$), the
`ℝ≥0∞`-valued upper limit of $|A \cap \{1, \dots, N\}| / N^\gamma$ equals $\top$. -/
theorem limsup_prefixCardIcc_div_rpow_eq_top_of_lt_upperMassDim {A : Set ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < upperMassDim A) :
    Filter.limsup (fun N : ℕ ↦ ENNReal.ofReal ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ))
      Filter.atTop = ⊤ :=
  ennreal_limsup_eq_top_of_frequently
    (frequently_le_prefixCardIcc_div_rpow_of_lt_upperMassDim hγ0 hγ)

/-- Below the lower mass dimension ($0 \le \gamma < \underline{\dim}_{\mathrm{M}}(A)$),
$|A \cap \{1, \dots, N\}| / N^\gamma \to +\infty$. -/
theorem tendsto_prefixCardIcc_div_rpow_atTop_of_lt_lowerMassDim {A : Set ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < lowerMassDim A) :
    Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)
      Filter.atTop Filter.atTop := by
  let β : ℝ := (γ + lowerMassDim A) / 2
  have hβ : β < lowerMassDim A := by dsimp only [β]; linarith
  have hev := Filter.eventually_lt_of_lt_liminf hβ (isBoundedUnder_ge_log_prefixCardIcc_div_log A)
  exact Filter.tendsto_atTop_mono' Filter.atTop
    (((Filter.eventually_ge_atTop 2).and hev).mono fun _ ⟨hN, hlog⟩ ↦
      rpow_le_prefixCardIcc_div_rpow_of_lt_log_div hN (by dsimp only [β]; linarith) hlog)
    ((tendsto_rpow_atTop (by dsimp only [β]; linarith)).comp tendsto_natCast_atTop_atTop)

/-- Below the lower mass dimension ($0 \le \gamma < \underline{\dim}_{\mathrm{M}}(A)$), the
`ℝ≥0∞`-valued lower limit of $|A \cap \{1, \dots, N\}| / N^\gamma$ equals $\top$. -/
theorem liminf_prefixCardIcc_div_rpow_eq_top_of_lt_lowerMassDim {A : Set ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < lowerMassDim A) :
    Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ))
      Filter.atTop = ⊤ :=
  ennreal_liminf_eq_top_of_tendsto_atTop
    (tendsto_prefixCardIcc_div_rpow_atTop_of_lt_lowerMassDim hγ0 hγ)

/-- If $\gamma \ge 0$ and $|A \cap \{1, \dots, N\}| / N^\gamma \to 0$, then
$\overline{\dim}_{\mathrm{M}}(A) \le \gamma$. -/
theorem upperMassDim_le_of_tendsto_div_rpow_zero {A : Set ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hlim : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)
      Filter.atTop (nhds 0)) :
    upperMassDim A ≤ γ := by
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_log_prefixCardIcc_div_log A)
    (((Filter.eventually_ge_atTop 2).and
      ((hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)).mono fun N ⟨hN, hle⟩ ↦ ?_)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rcases eq_or_ne (prefixCardIcc A N) 0 with h0 | hne
  · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]; exact hγ0
  · have hcle : (prefixCardIcc A N : ℝ) ≤ (N : ℝ) ^ γ := by
      simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hNpos γ)).mp hle
    exact (div_le_iff₀ (log_natCast_pos hN)).mpr ((Real.log_le_log
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) hcle).trans_eq (Real.log_rpow hNpos γ))

/-- If $\limsup_{N \to \infty} \mathrm{ofReal}(|A \cap \{1, \dots, N\}| / N^\gamma) > 0$ in
`ℝ≥0∞`, then $\gamma \le \overline{\dim}_{\mathrm{M}}(A)$. -/
theorem le_upperMassDim_of_limsup_div_rpow_pos {A : Set ℕ} {γ : ℝ}
    (hpos : 0 < Filter.limsup
      (fun N : ℕ ↦ ENNReal.ofReal ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)) Filter.atTop) :
    γ ≤ upperMassDim A := by
  by_contra hlt
  push Not at hlt
  have hzero : Filter.Tendsto
      (fun N : ℕ ↦ ENNReal.ofReal ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_prefixCardIcc_div_rpow_zero_of_upperMassDim_lt hlt)
  rw [hzero.limsup_eq] at hpos
  exact lt_irrefl 0 hpos

/-- If $\liminf_{N \to \infty} \mathrm{ofReal}(|A \cap \{1, \dots, N\}| / N^\gamma) > 0$ in
`ℝ≥0∞`, then $\gamma \le \underline{\dim}_{\mathrm{M}}(A)$. -/
theorem le_lowerMassDim_of_liminf_div_rpow_pos {A : Set ℕ} {γ : ℝ}
    (hpos : 0 < Filter.liminf
      (fun N : ℕ ↦ ENNReal.ofReal ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)) Filter.atTop) :
    γ ≤ lowerMassDim A := by
  obtain ⟨r, hr0, hrl⟩ := exists_between hpos
  lift r to NNReal using hrl.ne_top
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hlim : Filter.Tendsto (fun N : ℕ ↦ γ + Real.log (r : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds γ) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_log_natCast)
  have hle_ev : ∀ᶠ N : ℕ in Filter.atTop,
      γ + Real.log (r : ℝ) / Real.log (N : ℝ) ≤
        Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ) := by
    refine ((Filter.eventually_ge_atTop 2).and
      (Filter.eventually_lt_of_lt_liminf hrl (by isBoundedDefault))).mono fun N ⟨hN, hNlt⟩ ↦ ?_
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN : 0 < Real.log (N : ℝ) := log_natCast_pos hN
    have hlt_real : (r : ℝ) < (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ :=
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (hr0.trans hNlt))).mp
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hNlt)
    have hrpow_pos : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hNpos γ
    have hlog_le : Real.log ((r : ℝ) * (N : ℝ) ^ γ) ≤ Real.log (prefixCardIcc A N : ℝ) :=
      Real.log_le_log (mul_pos hrpos hrpow_pos) ((lt_div_iff₀ hrpow_pos).mp hlt_real).le
    rw [Real.log_mul hrpos.ne' hrpow_pos.ne', Real.log_rpow hNpos γ] at hlog_le
    calc γ + Real.log (r : ℝ) / Real.log (N : ℝ)
        = (Real.log (r : ℝ) + γ * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hlogN.ne', add_comm]
      _ ≤ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hlogN.le
  exact hlim.liminf_eq.symm.trans_le (Filter.liminf_le_liminf hle_ev hlim.isBoundedUnder_ge
    (isCoboundedUnder_ge_log_prefixCardIcc_div_log A))

/-- If $|A \cap \{1, \dots, N\}| / N^\gamma \to +\infty$, then
$\gamma \le \underline{\dim}_{\mathrm{M}}(A)$. -/
theorem le_lowerMassDim_of_tendsto_div_rpow_atTop {A : Set ℕ} {γ : ℝ}
    (htend : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)
      Filter.atTop Filter.atTop) :
    γ ≤ lowerMassDim A :=
  le_lowerMassDim_of_liminf_div_rpow_pos
    (by rw [ennreal_liminf_eq_top_of_tendsto_atTop htend]; exact ENNReal.zero_lt_top)

private lemma dim_eq_sSup_of_threshold {d : ℝ} {P : ℝ → Prop} (hd0 : 0 ≤ d)
    (hle : ∀ γ, P γ → γ ≤ d) (hmem : ∀ γ, 0 ≤ γ → γ < d → P γ) :
    d = sSup {γ : ℝ | 0 ≤ γ ∧ P γ} := by
  set S : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ P γ}
  have hbdd : BddAbove S := ⟨d, fun γ hγ ↦ hle γ hγ.2⟩
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  · rw [← h0]
    by_cases hne : S.Nonempty
    · obtain ⟨γ, hγ⟩ := hne
      exact le_antisymm (hγ.1.trans (le_csSup hbdd hγ))
        (csSup_le ⟨γ, hγ⟩ fun x hx ↦ h0 ▸ hle x hx.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (csSup_le ⟨0, le_rfl, hmem 0 le_rfl hpos⟩ fun γ hγ ↦ hle γ hγ.2)
    by_cases hε' : ε ≤ d
    · linarith [le_csSup hbdd ⟨sub_nonneg.mpr hε', hmem _ (sub_nonneg.mpr hε') (sub_lt_self _ hε)⟩]
    · linarith [le_csSup hbdd ⟨le_rfl, hmem 0 le_rfl hpos⟩]

/-- Supremum characterization of upper mass dimension in `ℝ≥0∞`. -/
theorem upperMassDim_eq_sSup (A : Set ℕ) :
    upperMassDim A = sSup {γ : ℝ | 0 ≤ γ ∧ 0 < Filter.limsup
      (fun N : ℕ ↦ ENNReal.ofReal ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)) Filter.atTop} :=
  dim_eq_sSup_of_threshold (upperMassDim_nonneg A)
    (fun _ h ↦ le_upperMassDim_of_limsup_div_rpow_pos h)
    (fun _ h0 hlt ↦ by
      rw [limsup_prefixCardIcc_div_rpow_eq_top_of_lt_upperMassDim h0 hlt]
      exact ENNReal.zero_lt_top)

/-- Supremum characterization of lower mass dimension in `ℝ≥0∞`. -/
theorem lowerMassDim_eq_sSup (A : Set ℕ) :
    lowerMassDim A = sSup {γ : ℝ | 0 ≤ γ ∧ 0 < Filter.liminf
      (fun N : ℕ ↦ ENNReal.ofReal ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ γ)) Filter.atTop} :=
  dim_eq_sSup_of_threshold (lowerMassDim_nonneg A)
    (fun _ h ↦ le_lowerMassDim_of_liminf_div_rpow_pos h)
    (fun _ h0 hlt ↦ by
      rw [liminf_prefixCardIcc_div_rpow_eq_top_of_lt_lowerMassDim h0 hlt]
      exact ENNReal.zero_lt_top)

/-- If $|A \cap \{1, \dots, N\}| / N^\alpha \to c > 0$, then
$\log |A \cap \{1, \dots, N\}| / \log N \to \alpha$. -/
theorem tendsto_log_prefixCardIcc_div_log_of_tendsto_div_rpow {A : Set ℕ} {α c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ α)
      Filter.atTop (nhds c)) :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (prefixCardIcc A N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds α) := by
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ α + Real.log ((prefixCardIcc A N : ℝ) / (N : ℝ) ^ α) / Real.log (N : ℝ))
      Filter.atTop (nhds α) := by
    simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add
      (((Real.continuousAt_log hc.ne').tendsto.comp hlim).div_atTop tendsto_log_natCast)
  refine hsum.congr' (((Filter.eventually_ge_atTop 2).and
    (hlim.eventually (lt_mem_nhds hc))).mono fun N ⟨hN, hpos⟩ ↦ ?_)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrpow_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hc_pos : 0 < (prefixCardIcc A N : ℝ) := by
    have := mul_pos hpos hrpow_pos; rwa [div_mul_cancel₀ _ hrpow_pos.ne'] at this
  rw [Real.log_div hc_pos.ne' hrpow_pos.ne', Real.log_rpow hNpos α, sub_div,
    mul_div_cancel_right₀ _ (log_natCast_pos hN).ne']
  ring

/-- Asymptotic power-law criterion: if $|A \cap \{1, \dots, N\}| / N^\alpha \to c > 0$, then $A$
has a well-defined mass dimension equal to $\alpha$. -/
theorem hasMassDim_of_tendsto_prefixCardIcc_div_rpow {A : Set ℕ} {α c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ α)
      Filter.atTop (nhds c)) :
    HasMassDim A ∧ upperMassDim A = α := by
  have htend := tendsto_log_prefixCardIcc_div_log_of_tendsto_div_rpow hc hlim
  exact ⟨(hasMassDim_iff_tendsto A).mpr ⟨α, htend⟩, htend.limsup_eq⟩

/-- Under $|A \cap \{1, \dots, N\}| / N^\alpha \to c > 0$, `lowerMassDim A = α`. -/
theorem lowerMassDim_eq_of_tendsto_prefixCardIcc_div_rpow {A : Set ℕ} {α c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ) ^ α)
      Filter.atTop (nhds c)) :
    lowerMassDim A = α :=
  (tendsto_log_prefixCardIcc_div_log_of_tendsto_div_rpow hc hlim).liminf_eq

end PowerLaw

section DensityAndPrimes

/-- Every subset $A \subseteq \mathbb{N}$ of positive upper natural density has upper mass
dimension $1$. -/
theorem upperMassDim_eq_one_of_upperNaturalDensity_pos {A : Set ℕ}
    (hA : 0 < upperNaturalDensity A) : upperMassDim A = 1 := by
  refine le_antisymm (upperMassDim_le_one A) (le_upperMassDim_of_limsup_div_rpow_pos ?_)
  have hfreq := Filter.frequently_lt_of_lt_limsup
    (isCoboundedUnder_prefixCardIcc_div A) (half_lt_self hA)
  refine (ENNReal.ofReal_pos.mpr (half_pos hA)).trans_le
    (Filter.le_limsup_of_frequently_le (hfreq.mono fun _ hN ↦ ?_))
  rw [Real.rpow_one]; exact ENNReal.ofReal_le_ofReal hN.le

private lemma prefixCardIcc_primes_eq_primeCounting (N : ℕ) :
    prefixCardIcc {p : ℕ | Nat.Prime p} N = Nat.primeCounting N := by
  classical
  rw [prefixCardIcc_eq_card_filter, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le hle, hp⟩,
    fun ⟨hlt, hp⟩ ↦ ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩⟩

private lemma tendsto_log_prefixCardIcc_div_log_primes :
    Filter.Tendsto
      (fun N : ℕ ↦ Real.log (prefixCardIcc {p : ℕ | Nat.Prime p} N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hloglog : Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) :=
    (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
      tendsto_log_natCast).congr fun _ ↦ by simp only [Function.comp_def, Real.rpow_one]
  have hlow0 : Filter.Tendsto
      (fun N : ℕ ↦ 1 + (Real.log (Real.log 2) / Real.log (N : ℝ) -
        Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))) Filter.atTop (nhds 1) := by
    simpa only [sub_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop tendsto_log_natCast).sub hloglog)
  have hlow : Filter.Tendsto
      (fun N : ℕ ↦ 1 + (Real.log (Real.log 2) - Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ))
      Filter.atTop (nhds 1) := hlow0.congr fun _ ↦ by rw [sub_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow
    tendsto_const_nhds ((Filter.eventually_ge_atTop 4).mono fun N hN ↦ ?_)
    (Filter.Eventually.of_forall (log_prefixCardIcc_div_log_le_one _))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := log_natCast_pos (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcheb : (N : ℝ) * Real.log 2 / Real.log (N : ℝ) ≤
      (prefixCardIcc {p : ℕ | Nat.Prime p} N : ℝ) := by
    rw [prefixCardIcc_primes_eq_primeCounting]; exact Chebyshev.pi_ge_of_four_le hN
  have hlog_le := Real.log_le_log (by positivity) hcheb
  rw [Real.log_div (mul_pos hNpos hlog2).ne' hlogN.ne',
    Real.log_mul hNpos.ne' hlog2.ne'] at hlog_le
  calc 1 + (Real.log (Real.log 2) - Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ)
      = (Real.log (N : ℝ) + Real.log (Real.log 2) - Real.log (Real.log (N : ℝ))) /
          Real.log (N : ℝ) := by rw [add_sub_assoc, add_div, div_self hlogN.ne']
    _ ≤ Real.log (prefixCardIcc {p : ℕ | Nat.Prime p} N : ℝ) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hlogN.le

/-- The set of prime numbers has lower mass dimension $1$. -/
theorem lowerMassDim_primes : lowerMassDim {p : ℕ | Nat.Prime p} = 1 :=
  tendsto_log_prefixCardIcc_div_log_primes.liminf_eq

/-- The set of prime numbers has upper mass dimension $1$. -/
theorem upperMassDim_primes : upperMassDim {p : ℕ | Nat.Prime p} = 1 :=
  tendsto_log_prefixCardIcc_div_log_primes.limsup_eq

/-- The set of prime numbers has a well-defined mass dimension (equal to $1$). -/
theorem hasMassDim_primes : HasMassDim {p : ℕ | Nat.Prime p} := by
  rw [hasMassDim_iff, lowerMassDim_primes, upperMassDim_primes]

end DensityAndPrimes

section WeightedPowerSum

/-- The power-weighted partial counting sum $S_a(A, N) = \sum_{1 \le n \le N,\, n \in A} n^{-a}$,
defined without decidability assumptions via `Set.indicator`. -/
noncomputable def weightedPowerSum (A : Set ℕ) (a : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, A.indicator (fun k : ℕ ↦ (k : ℝ) ^ (-a)) n

/-- Unfolding equation for `weightedPowerSum`. -/
lemma weightedPowerSum_def (A : Set ℕ) (a : ℝ) (N : ℕ) :
    weightedPowerSum A a N =
      ∑ n ∈ Finset.Icc 1 N, A.indicator (fun k : ℕ ↦ (k : ℝ) ^ (-a)) n := by rfl

/-- Decidable `if`-expression for `weightedPowerSum`. -/
lemma weightedPowerSum_eq_sum_ite (A : Set ℕ) [DecidablePred (· ∈ A)] (a : ℝ) (N : ℕ) :
    weightedPowerSum A a N = ∑ n ∈ Finset.Icc 1 N, if n ∈ A then (n : ℝ) ^ (-a) else 0 :=
  Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ A <;> simp [Set.indicator, hn]

/-- The power-weighted partial sum up to $N = 0$ vanishes. -/
@[simp, grind =]
lemma weightedPowerSum_zero (A : Set ℕ) (a : ℝ) : weightedPowerSum A a 0 = 0 := by
  simp [weightedPowerSum_def]

/-- Every power-weighted partial sum is nonnegative. -/
theorem weightedPowerSum_nonneg (A : Set ℕ) (a : ℝ) (N : ℕ) : 0 ≤ weightedPowerSum A a N :=
  Finset.sum_nonneg fun n _ ↦
    Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) n

/-- Monotonicity of `weightedPowerSum` in the subset $A \subseteq B$. -/
theorem weightedPowerSum_mono {A B : Set ℕ} (h : A ⊆ B) (a : ℝ) (N : ℕ) :
    weightedPowerSum A a N ≤ weightedPowerSum B a N :=
  Finset.sum_le_sum fun n _ ↦
    Set.indicator_le_indicator_of_subset h (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) n

/-- Monotonicity of `weightedPowerSum` in the cutoff $N$. -/
theorem weightedPowerSum_mono_right (A : Set ℕ) (a : ℝ) {M N : ℕ} (h : M ≤ N) :
    weightedPowerSum A a M ≤ weightedPowerSum A a N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) fun n _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) n

private lemma prefixCardIcc_succ_real (A : Set ℕ) (N : ℕ) :
    (prefixCardIcc A (N + 1) : ℝ) =
      (prefixCardIcc A N : ℝ) + A.indicator (fun _ ↦ (1 : ℝ)) (N + 1) := by
  classical
  rw [prefixCardIcc_eq_card_filter, prefixCardIcc_eq_card_filter, Finset.card_filter,
    Finset.card_filter, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.cast_add]
  congr 1; by_cases h : N + 1 ∈ A <;> simp [Set.indicator, h]

private lemma weightedPowerSum_abel (A : Set ℕ) (a : ℝ) (N : ℕ) :
    weightedPowerSum A a N =
      (prefixCardIcc A N : ℝ) * (N : ℝ) ^ (-a) +
        ∑ n ∈ Finset.Icc 1 (N - 1),
          (prefixCardIcc A n : ℝ) * ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsucc : weightedPowerSum A a (N + 1) =
        weightedPowerSum A a N + A.indicator (fun k : ℕ ↦ (k : ℝ) ^ (-a)) (N + 1) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1) _
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [hsucc, weightedPowerSum_zero, zero_add, Nat.sub_self,
        Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, add_zero, Nat.cast_one,
        Real.one_rpow, mul_one, prefixCardIcc_succ_real, prefixCardIcc_zero, Nat.cast_zero]
      by_cases h1 : 1 ∈ A <;> simp [Set.indicator, h1]
    · have hind : A.indicator (fun k : ℕ ↦ (k : ℝ) ^ (-a)) (N + 1) =
          ((prefixCardIcc A (N + 1) : ℝ) - (prefixCardIcc A N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-a) := by
        rw [prefixCardIcc_succ_real, add_sub_cancel_left]
        by_cases h : N + 1 ∈ A <;> simp [Set.indicator, h]
      have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)
      have hsplit : ∑ n ∈ Finset.Icc 1 N,
            (prefixCardIcc A n : ℝ) * ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)) =
          (∑ n ∈ Finset.Icc 1 (N - 1),
            (prefixCardIcc A n : ℝ) * ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a))) +
            (prefixCardIcc A N : ℝ) * ((N : ℝ) ^ (-a) - ((N + 1 : ℕ) : ℝ) ^ (-a)) := by
        conv_lhs => rw [← hN_eq]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1), hN_eq]
      rw [hsucc, ih, hind, Nat.add_sub_cancel, hsplit]; ring

private lemma rpow_neg_sub_succ_le {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a) ≤ a * (n : ℝ) ^ (-a - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1x_pos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  have hlog : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos h1x_pos]
  have hexp : 1 - a * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ (-a) :=
    calc 1 - a * (1 / (n : ℝ)) = -a * (1 / (n : ℝ)) + 1 := by ring
      _ ≤ Real.exp (-a * (1 / (n : ℝ))) := Real.add_one_le_exp _
      _ ≤ Real.exp (-a * Real.log (1 + 1 / (n : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (1 + 1 / (n : ℝ)) ^ (-a) := by rw [Real.rpow_def_of_pos h1x_pos, mul_comm]
  have hsucc : ((n + 1 : ℕ) : ℝ) ^ (-a) = (n : ℝ) ^ (-a) * (1 + 1 / (n : ℝ)) ^ (-a) := by
    rw [← Real.mul_rpow hn_pos.le h1x_pos.le]; congr 1; push_cast; field_simp
  have hcomb : (n : ℝ) ^ (-a) * (1 / (n : ℝ)) = (n : ℝ) ^ (-a - 1) := by
    rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, sub_eq_add_neg]
  calc (n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a)
      = (n : ℝ) ^ (-a) * (1 - (1 + 1 / (n : ℝ)) ^ (-a)) := by rw [hsucc]; ring
    _ ≤ (n : ℝ) ^ (-a) * (a * (1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hn_pos.le (-a))
    _ = a * (n : ℝ) ^ (-a - 1) := by rw [← hcomb]; ring

private lemma sum_Icc_rpow_sub_one_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (δ - 1) ≤ (M : ℝ) ^ δ / δ := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      δ * (n : ℝ) ^ (δ - 1) ≤ (n : ℝ) ^ δ - ((n - 1 : ℕ) : ℝ) ^ δ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hδ0.le (sub_nonneg.mpr hδ1)
      hq_nonneg zero_le_one (by ring : δ + (1 - δ) = 1)
    rw [Real.one_rpow, mul_one, mul_one] at hamgm
    have hratio : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left
      (show (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ δ ≤ 1 - δ * (1 / (n : ℝ)) by
        rw [hratio] at hamgm ⊢; linarith) (Real.rpow_nonneg hn_pos.le δ)
    have hlhs : (n : ℝ) ^ δ * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ δ = ((n - 1 : ℕ) : ℝ) ^ δ := by
      rw [← Real.mul_rpow hn_pos.le hq_nonneg, mul_div_cancel₀ _ hn_pos.ne']
    have hcomb : (n : ℝ) ^ δ * (1 / (n : ℝ)) = (n : ℝ) ^ (δ - 1) := by
      rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, sub_eq_add_neg]
    rw [hlhs] at hmul; nlinarith [hcomb]
  have htel : ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ δ - ((n - 1 : ℕ) : ℝ) ^ δ) = (M : ℝ) ^ δ := by
    induction M with
    | zero => simp [Real.zero_rpow hδ0.ne']
    | succ M ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih, Nat.add_sub_cancel]; ring
  rw [le_div_iff₀' hδ0, Finset.mul_sum]
  exact (Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_Icc.mp hn).1).trans_eq htel

private lemma exists_prefixCardIcc_le_const_mul_rpow {A : Set ℕ} {β : ℝ}
    (hβ : upperMassDim A < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → (prefixCardIcc A n : ℝ) ≤ K * (n : ℝ) ^ β := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_prefixCardIcc_div_rpow_zero_of_upperMassDim_lt hβ).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨max 1 ((N₀ : ℝ) + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hrpow_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) β
  by_cases hge : N₀ ≤ n
  · exact (by simpa only [one_mul] using (div_le_iff₀ hrpow_pos).mp (hN₀ n hge).le :
      (prefixCardIcc A n : ℝ) ≤ 1 * (n : ℝ) ^ β).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le)
  · have hcard : (prefixCardIcc A n : ℝ) ≤ (N₀ : ℝ) + 1 := by
      exact_mod_cast (prefixCardIcc_le A n).trans (by omega : n ≤ N₀ + 1)
    exact (hcard.trans (le_max_right _ _)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (by exact_mod_cast hn) ((upperMassDim_nonneg A).trans hβ.le))
        (le_trans zero_le_one (le_max_left 1 ((N₀ : ℝ) + 1))))

private lemma weightedPowerSum_le_abel_bound {A : Set ℕ} {a β K : ℝ} (ha : 0 ≤ a) (hKpos : 0 ≤ K)
    (hK : ∀ n : ℕ, 1 ≤ n → (prefixCardIcc A n : ℝ) ≤ K * (n : ℝ) ^ β) {N : ℕ} (hN : 1 ≤ N) :
    weightedPowerSum A a N ≤
      K * (N : ℝ) ^ (β - a) + K * a * ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (β - a - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [weightedPowerSum_abel, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun n hn ↦ ?_)
  · calc (prefixCardIcc A N : ℝ) * (N : ℝ) ^ (-a)
        ≤ (K * (N : ℝ) ^ β) * (N : ℝ) ^ (-a) :=
          mul_le_mul_of_nonneg_right (hK N hN) (Real.rpow_nonneg hNpos.le _)
      _ = K * (N : ℝ) ^ (β - a) := by rw [mul_assoc, ← Real.rpow_add hNpos, sub_eq_add_neg]
  · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdiff_nonneg : 0 ≤ (n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a) :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n)
        (neg_nonpos.mpr ha))
    calc (prefixCardIcc A n : ℝ) * ((n : ℝ) ^ (-a) - ((n + 1 : ℕ) : ℝ) ^ (-a))
        ≤ (K * (n : ℝ) ^ β) * (a * (n : ℝ) ^ (-a - 1)) :=
          mul_le_mul (hK n hn1) (rpow_neg_sub_succ_le ha hn1) hdiff_nonneg (by positivity)
      _ = K * a * (n : ℝ) ^ (β - a - 1) := by
          have : (n : ℝ) ^ β * (n : ℝ) ^ (-a - 1) = (n : ℝ) ^ (β - a - 1) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          rw [← this]; ring

private lemma exists_weightedPowerSum_le_of_upperMassDim_lt {A : Set ℕ} {a : ℝ}
    (ha : upperMassDim A < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, weightedPowerSum A a N ≤ M := by
  have ha0 : 0 < a := (upperMassDim_nonneg A).trans_lt ha
  let β : ℝ := (upperMassDim A + a) / 2
  have hβ1 : upperMassDim A < β := by dsimp only [β]; linarith
  have hβ2 : β - a - 1 < -1 := by dsimp only [β]; linarith
  obtain ⟨K, hKpos, hK⟩ := exists_prefixCardIcc_le_const_mul_rpow hβ1
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (β - a - 1)) := Real.summable_nat_rpow.mpr hβ2
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (β - a - 1) :=
    tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨K + K * a * ∑' n : ℕ, (n : ℝ) ^ (β - a - 1), by positivity, fun N ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · rw [weightedPowerSum_zero]; positivity
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    have h1 : K * (N : ℝ) ^ (β - a) ≤ K := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by dsimp only [β]; linarith))
        hKpos.le
    have h2 : K * a * ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (β - a - 1) ≤
        K * a * ∑' n : ℕ, (n : ℝ) ^ (β - a - 1) :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun n _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
    exact (weightedPowerSum_le_abel_bound ha0.le hKpos.le hK hN1).trans (add_le_add h1 h2)

/-- Summability criterion (decidability-free `Set.indicator` form): whenever
$\overline{\dim}_{\mathrm{M}}(A) < a$, the series $\sum_{n \ge 1,\, n \in A} n^{-a}$ converges. -/
theorem summable_indicator_rpow_neg_of_upperMassDim_lt {A : Set ℕ} {a : ℝ}
    (ha : upperMassDim A < a) :
    Summable (fun n : ℕ ↦ (A ∩ Set.Ici 1).indicator (fun k : ℕ ↦ (k : ℝ) ^ (-a)) n) := by
  obtain ⟨M, _, hM⟩ := exists_weightedPowerSum_le_of_upperMassDim_lt ha
  refine summable_of_sum_range_le (c := M)
    (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) n)
    (fun N ↦ le_trans ?_ (hM N))
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      show (A ∩ Set.Ici 1).indicator (fun k : ℕ ↦ (k : ℝ) ^ (-a)) 0 = 0 by simp [Set.indicator],
      zero_add]
    have hcongr : ∑ n ∈ Finset.Icc 1 (N - 1),
          (A ∩ Set.Ici 1).indicator (fun k : ℕ ↦ (k : ℝ) ^ (-a)) n =
        weightedPowerSum A a (N - 1) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        by_cases hnA : n ∈ A <;> simp [Set.indicator, hnA, hn1]
    rw [hcongr]; exact weightedPowerSum_mono_right A a (Nat.sub_le N 1)

/-- Summability criterion (decidable `if`-form): whenever $\overline{\dim}_{\mathrm{M}}(A) < a$,
the series $\sum_{n \ge 1,\, n \in A} n^{-a}$ converges. -/
theorem summable_ite_rpow_neg_of_upperMassDim_lt {A : Set ℕ} [DecidablePred (· ∈ A)] {a : ℝ}
    (ha : upperMassDim A < a) :
    Summable (fun n : ℕ ↦ if 1 ≤ n ∧ n ∈ A then (n : ℝ) ^ (-a) else 0) :=
  (summable_indicator_rpow_neg_of_upperMassDim_lt ha).congr fun n ↦ by
    by_cases hn : 1 ≤ n ∧ n ∈ A
    · simp [Set.indicator, hn.1, hn.2]
    · have hn' : n ∉ A ∩ Set.Ici 1 := by simp only [Set.mem_inter_iff, Set.mem_Ici]; tauto
      simp [Set.indicator, hn, hn']

/-- Upper dichotomy bound for power-weighted counting sums: for $a \ge 0$ and
$\gamma > \max(0, \overline{\dim}_{\mathrm{M}}(A) - a)$, one has
$S_a(A, N) / N^\gamma \to 0$. -/
theorem tendsto_weightedPowerSum_div_rpow_zero_of_gt {A : Set ℕ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : max 0 (upperMassDim A - a) < γ) :
    Filter.Tendsto (fun N : ℕ ↦ weightedPowerSum A a N / (N : ℝ) ^ γ)
      Filter.atTop (nhds 0) := by
  have hγ0 : 0 < γ := (le_max_left 0 _).trans_lt hγ
  have hγd : upperMassDim A - a < γ := (le_max_right 0 _).trans_lt hγ
  rcases ha.eq_or_lt with rfl | hapos
  · have hdim : upperMassDim A < γ := by linarith
    refine (tendsto_prefixCardIcc_div_rpow_zero_of_upperMassDim_lt hdim).congr fun N ↦ ?_
    congr 1; classical
    rw [weightedPowerSum_eq_sum_ite, prefixCardIcc_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ A <;> simp [hn]
  · by_cases hlt : upperMassDim A < a
    · obtain ⟨M, _, hM⟩ := exists_weightedPowerSum_le_of_upperMassDim_lt hlt
      exact squeeze_zero (fun N ↦ div_nonneg (weightedPowerSum_nonneg A a N)
        (Real.rpow_nonneg (Nat.cast_nonneg N) γ))
        (fun N ↦ div_le_div_of_nonneg_right (hM N) (Real.rpow_nonneg (Nat.cast_nonneg N) γ))
        (tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop))
    · push Not at hlt
      have hmin_gt : upperMassDim A < min (a + γ) (a + 1) :=
        lt_min (by linarith) ((upperMassDim_le_one A).trans_lt (by linarith))
      let β : ℝ := (upperMassDim A + min (a + γ) (a + 1)) / 2
      have hβ_gt : upperMassDim A < β := by dsimp only [β]; linarith
      have hβ_lt1 : β < a + γ := by
        have := min_le_left (a + γ) (a + 1); dsimp only [β]; linarith
      have hβ_lt2 : β < a + 1 := by
        have := min_le_right (a + γ) (a + 1); dsimp only [β]; linarith
      let δ : ℝ := β - a
      have hδ0 : 0 < δ := by dsimp only [δ]; linarith
      have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
      obtain ⟨K, hKpos, hK⟩ := exists_prefixCardIcc_le_const_mul_rpow hβ_gt
      let C : ℝ := K * (1 + a / δ)
      have htop : Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (δ - γ)) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_natCast_rpow_neg_zero (by dsimp only [δ]; linarith)).const_mul C
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun N ↦ div_nonneg (weightedPowerSum_nonneg A a N)
          (Real.rpow_nonneg (Nat.cast_nonneg N) γ))
        ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_) htop
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsum_le : ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (δ - 1) ≤ (N : ℝ) ^ δ / δ :=
        (sum_Icc_rpow_sub_one_le hδ0 hδ1 (N - 1)).trans (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) hδ0.le) hδ0.le)
      have hS_le : weightedPowerSum A a N ≤ C * (N : ℝ) ^ δ :=
        calc weightedPowerSum A a N
            ≤ K * (N : ℝ) ^ δ + K * a * ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (δ - 1) :=
              weightedPowerSum_le_abel_bound hapos.le hKpos.le hK hN
          _ ≤ K * (N : ℝ) ^ δ + K * a * ((N : ℝ) ^ δ / δ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hKpos.le hapos.le))
          _ = C * (N : ℝ) ^ δ := by dsimp only [C]; ring
      calc weightedPowerSum A a N / (N : ℝ) ^ γ
          ≤ (C * (N : ℝ) ^ δ) / (N : ℝ) ^ γ :=
            div_le_div_of_nonneg_right hS_le (Real.rpow_nonneg hNpos.le γ)
        _ = C * (N : ℝ) ^ (δ - γ) := by rw [mul_div_assoc, ← Real.rpow_sub hNpos]

private lemma prefixCardIcc_div_rpow_le_weightedPowerSum_div_rpow (A : Set ℕ) {a : ℝ} (ha : 0 ≤ a)
    (γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (prefixCardIcc A N : ℝ) / (N : ℝ) ^ (a + γ) ≤ weightedPowerSum A a N / (N : ℝ) ^ γ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS : (prefixCardIcc A N : ℝ) * (N : ℝ) ^ (-a) ≤ weightedPowerSum A a N := by
    classical
    rw [weightedPowerSum_eq_sum_ite, prefixCardIcc_eq_card_filter, Finset.card_filter,
      Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    by_cases hnA : n ∈ A
    · simp only [hnA, ↓reduceIte, Nat.cast_one, one_mul]
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (neg_nonpos.mpr ha)
    · simp [hnA]
  calc (prefixCardIcc A N : ℝ) / (N : ℝ) ^ (a + γ)
      = ((prefixCardIcc A N : ℝ) * (N : ℝ) ^ (-a)) / (N : ℝ) ^ γ := by
        rw [Real.rpow_add hNpos, Real.rpow_neg hNpos.le]; ring
    _ ≤ weightedPowerSum A a N / (N : ℝ) ^ γ :=
        div_le_div_of_nonneg_right hS (Real.rpow_nonneg hNpos.le γ)

/-- Lower dichotomy bound for power-weighted counting sums: for $a \ge 0$ and
$0 < \gamma < \max(0, \overline{\dim}_{\mathrm{M}}(A) - a)$, $S_a(A, N) / N^\gamma$ is unbounded. -/
theorem frequently_le_weightedPowerSum_div_rpow_of_lt {A : Set ℕ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ0 : 0 < γ) (hγ : γ < max 0 (upperMassDim A - a)) (M : ℝ) :
    ∃ᶠ N : ℕ in Filter.atTop, M ≤ weightedPowerSum A a N / (N : ℝ) ^ γ := by
  have hlt : a + γ < upperMassDim A := by
    rcases max_cases (0 : ℝ) (upperMassDim A - a) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hfreq := frequently_le_prefixCardIcc_div_rpow_of_lt_upperMassDim (by linarith) hlt M
  exact (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun _ ⟨hM, hN⟩ ↦
    hM.trans (prefixCardIcc_div_rpow_le_weightedPowerSum_div_rpow A ha γ hN)

/-- Below $\max(0, \overline{\dim}_{\mathrm{M}}(A) - a)$, the `ℝ≥0∞`-valued upper limit of
$S_a(A, N) / N^\gamma$ equals $\top$. -/
theorem limsup_weightedPowerSum_div_rpow_eq_top_of_lt {A : Set ℕ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ0 : 0 < γ) (hγ : γ < max 0 (upperMassDim A - a)) :
    Filter.limsup (fun N : ℕ ↦ ENNReal.ofReal (weightedPowerSum A a N / (N : ℝ) ^ γ))
      Filter.atTop = ⊤ :=
  ennreal_limsup_eq_top_of_frequently (frequently_le_weightedPowerSum_div_rpow_of_lt ha hγ0 hγ)

/-- When $A$ has a mass dimension, $a \ge 0$, and
$0 < \gamma < \max(0, \overline{\dim}_{\mathrm{M}}(A) - a)$, $S_a(A, N) / N^\gamma \to +\infty$. -/
theorem tendsto_weightedPowerSum_div_rpow_atTop_of_hasMassDim {A : Set ℕ} {a γ : ℝ} (ha : 0 ≤ a)
    (hA : HasMassDim A) (hγ0 : 0 < γ) (hγ : γ < max 0 (upperMassDim A - a)) :
    Filter.Tendsto (fun N : ℕ ↦ weightedPowerSum A a N / (N : ℝ) ^ γ)
      Filter.atTop Filter.atTop := by
  have hlt : a + γ < lowerMassDim A := by
    rw [hA]; rcases max_cases (0 : ℝ) (upperMassDim A - a) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  exact Filter.tendsto_atTop_mono' Filter.atTop
    ((Filter.eventually_ge_atTop 1).mono fun _ hN ↦
      prefixCardIcc_div_rpow_le_weightedPowerSum_div_rpow A ha γ hN)
    (tendsto_prefixCardIcc_div_rpow_atTop_of_lt_lowerMassDim (by linarith) hlt)

/-- When $A$ has a mass dimension, $a \ge 0$, and
$0 < \gamma < \max(0, \overline{\dim}_{\mathrm{M}}(A) - a)$, the `ℝ≥0∞`-valued lower limit of
$S_a(A, N) / N^\gamma$ equals $\top$. -/
theorem liminf_weightedPowerSum_div_rpow_eq_top_of_hasMassDim {A : Set ℕ} {a γ : ℝ} (ha : 0 ≤ a)
    (hA : HasMassDim A) (hγ0 : 0 < γ) (hγ : γ < max 0 (upperMassDim A - a)) :
    Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (weightedPowerSum A a N / (N : ℝ) ^ γ))
      Filter.atTop = ⊤ :=
  ennreal_liminf_eq_top_of_tendsto_atTop
    (tendsto_weightedPowerSum_div_rpow_atTop_of_hasMassDim ha hA hγ0 hγ)

end WeightedPowerSum

section Witnesses

/-- The set of powers of two $\{2^k \mid k \in \mathbb{N}\} \subseteq \mathbb{N}$. -/
def dyadicPowSet : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, n = 2 ^ k}

/-- Unfolding equation for `dyadicPowSet`. -/
lemma dyadicPowSet_def : dyadicPowSet = {n : ℕ | ∃ k : ℕ, n = 2 ^ k} := by rfl

/-- Membership characterization for `dyadicPowSet`. -/
@[simp, grind =]
lemma mem_dyadicPowSet {n : ℕ} : n ∈ dyadicPowSet ↔ ∃ k : ℕ, n = 2 ^ k := by exact Iff.rfl

private lemma prefixCardIcc_dyadicPowSet_le (N : ℕ) :
    prefixCardIcc dyadicPowSet N ≤ Nat.log 2 N + 1 := by
  classical
  have hsub : dyadicPowSet ∩ Set.Icc 1 N ⊆
      (((Finset.range (Nat.log 2 N + 1)).image (fun k : ℕ ↦ 2 ^ k) : Finset ℕ) : Set ℕ) := by
    rintro n ⟨⟨k, rfl⟩, _, hkN⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨k, Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two hkN), rfl⟩
  calc prefixCardIcc dyadicPowSet N
      ≤ (((Finset.range (Nat.log 2 N + 1)).image (fun k : ℕ ↦ 2 ^ k) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range (Nat.log 2 N + 1)).image (fun k : ℕ ↦ 2 ^ k)).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (Nat.log 2 N + 1)).card := Finset.card_image_le
    _ = Nat.log 2 N + 1 := Finset.card_range _

/-- The set of powers of two has upper mass dimension $0$. -/
theorem upperMassDim_dyadicPowSet : upperMassDim dyadicPowSet = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun γ hγ ↦ ?_) (upperMassDim_nonneg dyadicPowSet)
  rw [zero_add]
  refine upperMassDim_le_of_tendsto_div_rpow_zero hγ.le ?_
  have htop0 : Filter.Tendsto
      (fun N : ℕ ↦ (1 / Real.log 2) * (Real.log (N : ℝ) / (N : ℝ) ^ γ) + 1 / (N : ℝ) ^ γ)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, add_zero, Function.comp_def] using
      (((isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (1 / Real.log 2)).add
        (tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop))
  have htop : Filter.Tendsto
      (fun N : ℕ ↦ (Real.log (N : ℝ) / Real.log 2 + 1) / (N : ℝ) ^ γ)
      Filter.atTop (nhds 0) := htop0.congr fun _ ↦ by ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity)
    ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_) htop
  have hnatlog : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ))
    rw [Real.log_pow] at hlog; exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog
  have h1 : (prefixCardIcc dyadicPowSet N : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    exact_mod_cast prefixCardIcc_dyadicPowSet_le N
  exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg N) γ)

/-- The set of powers of two has lower mass dimension $0$. -/
theorem lowerMassDim_dyadicPowSet : lowerMassDim dyadicPowSet = 0 :=
  le_antisymm ((lowerMassDim_le_upperMassDim dyadicPowSet).trans upperMassDim_dyadicPowSet.le)
    (lowerMassDim_nonneg dyadicPowSet)

/-- The set of powers of two has a well-defined mass dimension (equal to $0$). -/
theorem hasMassDim_dyadicPowSet : HasMassDim dyadicPowSet := by
  rw [hasMassDim_iff, lowerMassDim_dyadicPowSet, upperMassDim_dyadicPowSet]

/-- Block set $\bigcup_{k \in \mathbb{N}} (2^{2^{2k}}, 2^{2^{2k+1}}] \subseteq \mathbb{N}$
separating lower mass dimension ($\le 1/2$) from upper mass dimension ($= 1$). -/
def oscillatingMassSet : Set ℕ :=
  ⋃ k : ℕ, Set.Ioc (2 ^ (2 ^ (2 * k))) (2 ^ (2 ^ (2 * k + 1)))

/-- Unfolding equation for `oscillatingMassSet`. -/
lemma oscillatingMassSet_def :
    oscillatingMassSet = ⋃ k : ℕ, Set.Ioc (2 ^ (2 ^ (2 * k))) (2 ^ (2 ^ (2 * k + 1))) := by rfl

/-- Membership characterization for `oscillatingMassSet`. -/
@[simp, grind =]
lemma mem_oscillatingMassSet {n : ℕ} :
    n ∈ oscillatingMassSet ↔
      ∃ k : ℕ, 2 ^ (2 ^ (2 * k)) < n ∧ n ≤ 2 ^ (2 ^ (2 * k + 1)) := by
  simp [oscillatingMassSet_def]

private lemma two_le_two_pow_two_pow (m : ℕ) : 2 ≤ 2 ^ (2 ^ m) :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow (n := m)))

private lemma strictMono_two_pow_two_pow : StrictMono (fun m : ℕ ↦ 2 ^ (2 ^ m)) :=
  fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two h)

/-- The oscillating block set `oscillatingMassSet` has upper mass dimension $1$. -/
theorem upperMassDim_oscillatingMassSet : upperMassDim oscillatingMassSet = 1 := by
  refine upperMassDim_eq_one_of_upperNaturalDensity_pos ?_
  let C : ℕ → ℕ := fun k ↦ 2 ^ (2 ^ (2 * k + 1))
  have hC_mono : StrictMono C := strictMono_two_pow_two_pow.comp fun _ _ h ↦ by omega
  have hdens : (1 / 2 : ℝ) ≤ upperNaturalDensity oscillatingMassSet := by
    refine le_upperNaturalDensity_of_le_liminf_subseq_Icc hC_mono.tendsto_atTop
      (Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCardIcc_div_comp _ _)
        (Filter.Eventually.of_forall fun k ↦ ?_))
    let B : ℕ := 2 ^ (2 ^ (2 * k))
    have hB2 : 2 ≤ B := two_le_two_pow_two_pow (2 * k)
    have hCB : C k = B ^ 2 := by dsimp only [C, B]; rw [pow_succ, pow_mul]
    have hsub : Set.Ioc B (C k) ⊆ oscillatingMassSet ∩ Set.Icc 1 (C k) := fun _ ⟨hBn, hnC⟩ ↦
      ⟨mem_oscillatingMassSet.mpr ⟨k, hBn, hnC⟩, by omega, hnC⟩
    have hcard : C k - B ≤ prefixCardIcc oscillatingMassSet (C k) := by
      calc C k - B = (Set.Ioc B (C k)).ncard := by
            rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
        _ ≤ prefixCardIcc oscillatingMassSet (C k) :=
            Set.ncard_le_ncard hsub ((Set.finite_Icc 1 (C k)).subset Set.inter_subset_right)
    have hhalf_nat : C k ≤ 2 * (C k - B) := by
      have : 2 * B ≤ B ^ 2 := (Nat.mul_le_mul_right B hB2).trans_eq (sq B).symm; omega
    have hCpos : (0 : ℝ) < (C k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_two_pow_two_pow (2 * k + 1))
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hCpos, one_mul]
    have h1 : (C k : ℝ) ≤ 2 * ((C k - B : ℕ) : ℝ) := by exact_mod_cast hhalf_nat
    have h2 : ((C k - B : ℕ) : ℝ) ≤ (prefixCardIcc oscillatingMassSet (C k) : ℝ) := by
      exact_mod_cast hcard
    linarith
  linarith

/-- The oscillating block set `oscillatingMassSet` has lower mass dimension at most $1/2$. -/
theorem lowerMassDim_oscillatingMassSet_le : lowerMassDim oscillatingMassSet ≤ 1 / 2 := by
  let seq : ℕ → ℕ := fun k ↦ 2 ^ (2 ^ (2 * (k + 1)))
  have hseq_mono : StrictMono seq := strictMono_two_pow_two_pow.comp fun _ _ h ↦ by omega
  refine Filter.liminf_le_of_frequently_le ?_
    (isBoundedUnder_ge_log_prefixCardIcc_div_log oscillatingMassSet)
  rw [Filter.frequently_atTop]; intro M
  obtain ⟨k, hk⟩ := (hseq_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop M)).exists
  refine ⟨seq k, hk, ?_⟩
  let C : ℕ := 2 ^ (2 ^ (2 * k + 1))
  have hseq_eq : seq k = C ^ 2 := by
    dsimp only [seq, C]; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, pow_mul]
  have hC2 : 2 ≤ C := two_le_two_pow_two_pow (2 * k + 1)
  have hsub : oscillatingMassSet ∩ Set.Icc 1 (seq k) ⊆ Set.Icc 1 C := by
    rintro n ⟨hn, hn1, hnseq⟩
    obtain ⟨j, hj1, hj2⟩ := mem_oscillatingMassSet.mp hn
    refine ⟨hn1, ?_⟩
    by_cases hjk : j ≤ k
    · exact hj2.trans (strictMono_two_pow_two_pow.monotone (by omega : 2 * j + 1 ≤ 2 * k + 1))
    · have hle : seq k ≤ 2 ^ (2 ^ (2 * j)) :=
        strictMono_two_pow_two_pow.monotone (by omega : 2 * (k + 1) ≤ 2 * j)
      omega
  have hcard : prefixCardIcc oscillatingMassSet (seq k) ≤ C :=
    (Set.ncard_le_ncard hsub (Set.finite_Icc 1 C)).trans_eq
      (by rw [← Set.univ_inter (Set.Icc 1 C), ← prefixCardIcc_def, prefixCardIcc_univ])
  have hlogC : 0 < Real.log (C : ℝ) := log_natCast_pos hC2
  rw [show Real.log (seq k : ℝ) = 2 * Real.log (C : ℝ) by
    rw [hseq_eq, Nat.cast_pow, Real.log_pow]; norm_num]
  rcases eq_or_ne (prefixCardIcc oscillatingMassSet (seq k)) 0 with h0 | hne
  · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]; norm_num
  · have hlog_le := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
      (Nat.cast_le.mpr hcard)
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith

/-- The oscillating block set `oscillatingMassSet` does not have a mass dimension. -/
theorem not_hasMassDim_oscillatingMassSet : ¬ HasMassDim oscillatingMassSet := by
  rw [hasMassDim_iff, upperMassDim_oscillatingMassSet]; intro heq
  linarith [lowerMassDim_oscillatingMassSet_le]

/-- Non-vacuity witness: there exists a subset of $\mathbb{N}$ having a mass dimension. -/
theorem exists_hasMassDim : ∃ A : Set ℕ, HasMassDim A :=
  ⟨dyadicPowSet, hasMassDim_dyadicPowSet⟩

/-- Separation witness: there exists a subset of $\mathbb{N}$ without a mass dimension. -/
theorem exists_not_hasMassDim : ∃ A : Set ℕ, ¬ HasMassDim A :=
  ⟨oscillatingMassSet, not_hasMassDim_oscillatingMassSet⟩

end Witnesses

end PaperLib.Dynamics
