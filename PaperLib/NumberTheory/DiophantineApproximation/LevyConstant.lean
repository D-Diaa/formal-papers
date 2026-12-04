module

public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounded-Lévy-Growth Irrationals and the Chow--Zafeiropoulos Theorem

This module formalizes both the global supremum Lévy growth constant $\Lambda_{\sup}(\beta)$ and
the asymptotic Khinchin--Lévy limit superior $\Lambda(\beta)$ of a real number $\beta \in
\mathbb{R}$, the class of irrational numbers with bounded Lévy growth
(`PaperLib.Real.HasBoundedLevyGrowth`), its structural and invariance properties, the
Chow--Zafeiropoulos (2021) lacunary inhomogeneous Diophantine approximation theorem along six-step
continued-fraction convergent blocks, and the sharpness of irrationality on rational inputs:

- **Convergent-denominator Lévy growth constants** (`PaperLib.Real.levyGrowthRatio`,
  `PaperLib.Real.levyGrowthConstant`, `PaperLib.Real.levyLimsupConstant`,
  `PaperLib.Real.HasBoundedLevyGrowth`): normalized logarithmic convergent-denominator ratios
  $\frac{\log q_k(\beta)}{k}$, their global supremum
  $\Lambda_{\sup}(\beta) = \sup_{k \ge 1} \frac{\log q_k(\beta)}{k}$ and asymptotic Khinchin--Lévy
  limit superior $\Lambda(\beta) = \limsup_{k \to \infty} \frac{\log q_k(\beta)}{k}$, the
  equivalence between uniform upper boundedness over $k \ge 1$ and eventual upper boundedness along
  `Filter.atTop`, lower coboundedness of `PaperLib.Real.levyGrowthRatio`, guarded exponential upper
  bounds $q_k(\beta) \le \exp(k\,\Lambda_{\sup}(\beta))$, and the universal Fibonacci chain
  $0 < \frac{\log 13}{6} \le \Lambda(\beta) \le \Lambda_{\sup}(\beta)$ for every $\beta$ with
  bounded Lévy growth.
- **Invariance, badly approximable inclusion, and `[Nontrivial]` witnesses**: integer-translation
  invariance of convergent denominators, `PaperLib.Real.levyGrowthRatio`,
  `PaperLib.Real.levyGrowthConstant`, `PaperLib.Real.levyLimsupConstant`, and
  `PaperLib.Real.HasBoundedLevyGrowth`; the inclusion from `TauCeti.BadlyApproximable` into
  `PaperLib.Real.HasBoundedLevyGrowth`; concrete positive witnesses at $\sqrt{2}$ and the golden
  ratio $\varphi$; and rational plus explicit super-exponential irrational negative witnesses
  (`GenContFract.infEvalInt 0 (fun k ↦ 2 ^ (k ^ 2))`).
- **Chow--Zafeiropoulos lacunary inhomogeneous approximation theorem**
  (`PaperLib.Real.HasBoundedLevyGrowth.exists_const_lacunary_inhomogeneous_approx`,
  `PaperLib.Real.HasBoundedLevyGrowth.exists_lacunary_inhomogeneous_approx`): for every $\beta \in
  \mathbb{R}$ with bounded Lévy growth there exists $C_\beta > 0$ (depending only on $\beta$) such
  that for every shift $\zeta \in \mathbb{R}$ there exists a lacunary sequence
  $a : \mathbb{N} \to \mathbb{N}$ satisfying $a_n > 0$, $3 a_n \le a_{n+1}$,
  $8^n < a_n \le 4^{6 \Lambda_{\sup}(\beta) n}$, $a_n \le C_\beta 4^{6 \Lambda(\beta) n}$, and
  $a_n \|\beta a_n - \zeta\|_{\mathbb{Z}} \le 8$ for all $n \ge 1$.
- **Sharpness of irrationality** (`PaperLib.Rat.bddAbove_levyGrowthRatio`,
  `PaperLib.Rat.levyLimsupConstant_eq_zero`,
  `PaperLib.Rat.one_div_two_mul_den_le_abs_mul_sub_round`,
  `PaperLib.Rat.not_exists_chow_zafeiropoulos`): every rational number $r \in \mathbb{Q}$ has
  bounded convergent-denominator logarithmic growth ratios on $k \ge 1$ and $\Lambda(r) = 0$, yet
  at the half-denominator shift $\zeta = \frac{1}{2 q(r)}$ every integer $m$ has
  $\|r m - \zeta\|_{\mathbb{Z}} \ge \frac{1}{2 q(r)}$, refuting the Chow--Zafeiropoulos
  conclusion.

## Main definitions

- `PaperLib.Real.levyGrowthRatio`, `PaperLib.Real.levyGrowthConstant`,
  `PaperLib.Real.levyLimsupConstant`, `PaperLib.Real.HasBoundedLevyGrowth`: logarithmic
  convergent-denominator growth ratios, global supremum Lévy constant $\Lambda_{\sup}(\beta)$,
  asymptotic Khinchin--Lévy limit superior $\Lambda(\beta)$, and bounded-Lévy-growth predicate.

## Main results

- `PaperLib.Real.isCoboundedUnder_atTop_levyGrowthRatio`,
  `PaperLib.Real.isBoundedUnder_atTop_levyGrowthRatio_iff_bddAbove`,
  `PaperLib.Real.hasBoundedLevyGrowth_iff_isBoundedUnder_atTop`: filter coboundedness and
  boundedness equivalences for `PaperLib.Real.levyGrowthRatio`.
- `PaperLib.Real.HasBoundedLevyGrowth.log_den_convergent_le`,
  `PaperLib.Real.HasBoundedLevyGrowth.den_convergent_le_exp`,
  `PaperLib.Real.HasBoundedLevyGrowth.levyLimsupConstant_le_levyGrowthConstant`,
  `PaperLib.Real.HasBoundedLevyGrowth.log_thirteen_div_six_le_levyLimsupConstant`,
  `PaperLib.Real.HasBoundedLevyGrowth.levyLimsupConstant_pos`,
  `PaperLib.Real.HasBoundedLevyGrowth.log_thirteen_div_six_le`,
  `PaperLib.Real.HasBoundedLevyGrowth.levyGrowthConstant_pos`: guarded upper and lower bounds on
  $\Lambda(\beta)$, $\Lambda_{\sup}(\beta)$, and $q_k(\beta)$.
- `PaperLib.Real.levyGrowthConstant_add_intCast`, `PaperLib.Real.levyLimsupConstant_add_intCast`,
  `PaperLib.Real.hasBoundedLevyGrowth_add_intCast_iff`,
  `PaperLib.Real.hasBoundedLevyGrowth_of_badlyApproximable`,
  `PaperLib.Real.hasBoundedLevyGrowth_sqrt_two`,
  `PaperLib.Real.hasBoundedLevyGrowth_goldenRatio`, `PaperLib.Rat.not_hasBoundedLevyGrowth`,
  `PaperLib.Real.exists_irrational_not_hasBoundedLevyGrowth`: integer-shift invariance, inclusion
  of badly approximable numbers, and positive/negative witnesses.
- `PaperLib.Real.HasBoundedLevyGrowth.exists_const_lacunary_inhomogeneous_approx`,
  `PaperLib.Real.HasBoundedLevyGrowth.exists_lacunary_inhomogeneous_approx`: Chow--Zafeiropoulos
  lacunary inhomogeneous Diophantine approximation theorems.
- `PaperLib.Rat.bddAbove_levyGrowthRatio`, `PaperLib.Rat.levyLimsupConstant_eq_zero`,
  `PaperLib.Rat.one_div_two_mul_den_le_abs_mul_sub_round`,
  `PaperLib.Rat.not_exists_chow_zafeiropoulos`,
  `PaperLib.Rat.not_forall_exists_lacunary_inhomogeneous_approx`,
  `PaperLib.Rat.not_forall_exists_const_lacunary_inhomogeneous_approx`: rational Lévy ratio
  properties and refutation of lacunary inhomogeneous approximation at rational slopes.

## References

- S. Chow and A. Zafeiropoulos, *Fully inhomogeneous multiplicative Diophantine approximation of
  badly approximable numbers*, Mathematika 67 (2021), no. 3, 639–646.
- C. Faivre, *Distribution of Lévy constants for quadratic numbers*, Acta Arith. 61 (1992),
  no. 1, 13–34.
- W. M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Lecture Notes in
  Mathematics 1467, Springer, 1991.
-/

public section

open GenContFract
open GenContFract (of)
open Real

namespace PaperLib.Real

/-! ### Convergent-denominator Lévy growth constant and guarded bounds -/

/-- Normalized logarithmic convergent-denominator growth ratio
`log ((β.convergent k).den) / k` of `β ∈ ℝ` at index `k ∈ ℕ` (with totalized value `0` at
`k = 0`). -/
noncomputable def levyGrowthRatio (β : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else Real.log (((β.convergent k).den : ℕ) : ℝ) / (k : ℝ)

/-- Definitional equality for `PaperLib.Real.levyGrowthRatio`. -/
theorem levyGrowthRatio_def (β : ℝ) (k : ℕ) :
    levyGrowthRatio β k =
      if k = 0 then 0 else Real.log (((β.convergent k).den : ℕ) : ℝ) / (k : ℝ) := by rfl

/-- At `k = 0`, `levyGrowthRatio β 0 = 0`. -/
@[simp, grind =]
theorem levyGrowthRatio_zero (β : ℝ) : levyGrowthRatio β 0 = 0 := by simp [levyGrowthRatio_def]

/-- For `k ≥ 1`, `levyGrowthRatio β k = Real.log ((β.convergent k).den) / k`. -/
@[grind =]
theorem levyGrowthRatio_of_one_le (β : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    levyGrowthRatio β k = Real.log (((β.convergent k).den : ℕ) : ℝ) / (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  simp [levyGrowthRatio_def, hk0]

/-- For every `β ∈ ℝ` and `k ∈ ℕ`, `0 ≤ levyGrowthRatio β k`. -/
theorem levyGrowthRatio_nonneg (β : ℝ) (k : ℕ) : 0 ≤ levyGrowthRatio β k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [levyGrowthRatio_of_one_le β (Nat.one_le_iff_ne_zero.mpr hk0)]
    have hden1 : (1 : ℝ) ≤ ((β.convergent k).den : ℝ) := by exact_mod_cast (β.convergent k).pos
    exact div_nonneg (Real.log_nonneg hden1) (Nat.cast_nonneg k)

/-- The **global supremum Lévy growth constant**
`Λ_sup(β) = ⨆_{k ≥ 1} log ((β.convergent k).den) / k` of `β ∈ ℝ`. -/
noncomputable def levyGrowthConstant (β : ℝ) : ℝ :=
  ⨆ k : {k : ℕ // 1 ≤ k}, Real.log (((β.convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ)

/-- Definitional equality for `PaperLib.Real.levyGrowthConstant`. -/
theorem levyGrowthConstant_def (β : ℝ) :
    levyGrowthConstant β =
      ⨆ k : {k : ℕ // 1 ≤ k}, Real.log (((β.convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ) := by rfl

/-- `PaperLib.Real.levyGrowthConstant β` agrees with the supremum of `levyGrowthRatio β` over
`k ≥ 1`. -/
theorem levyGrowthConstant_eq_iSup_levyGrowthRatio (β : ℝ) :
    levyGrowthConstant β = ⨆ k : {k : ℕ // 1 ≤ k}, levyGrowthRatio β k.1 := by
  rw [levyGrowthConstant_def]
  congr 1 with k
  exact (levyGrowthRatio_of_one_le β k.2).symm

/-- The **asymptotic Khinchin--Lévy limit superior**
`Λ(β) = limsup_{k → ∞} log ((β.convergent k).den) / k` of `β ∈ ℝ`. -/
noncomputable def levyLimsupConstant (β : ℝ) : ℝ :=
  Filter.limsup (levyGrowthRatio β) Filter.atTop

/-- Definitional equality for `PaperLib.Real.levyLimsupConstant`. -/
theorem levyLimsupConstant_def (β : ℝ) :
    levyLimsupConstant β = Filter.limsup (levyGrowthRatio β) Filter.atTop := by rfl

/-- Explicit lower coboundedness guard for `PaperLib.Real.levyGrowthRatio` along `Filter.atTop`
(automatic from `0 ≤ levyGrowthRatio β k` for every `k ∈ ℕ`). -/
theorem isCoboundedUnder_atTop_levyGrowthRatio (β : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (levyGrowthRatio β) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall (levyGrowthRatio_nonneg β))

/-- Eventual upper boundedness of `levyGrowthRatio β` along `Filter.atTop` is equivalent to global
upper boundedness of `log ((β.convergent k).den) / k` over all `k ≥ 1`. -/
theorem isBoundedUnder_atTop_levyGrowthRatio_iff_bddAbove (β : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (levyGrowthRatio β) ↔
      BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦
        Real.log (((β.convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ)) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ Filter.isBoundedUnder_of ⟨max 0 C, fun k ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp hC)
    refine ⟨max C (Real.log (((β.convergent N).den : ℕ) : ℝ)), ?_⟩
    rintro _ ⟨⟨k, hk⟩, rfl⟩; dsimp only
    rcases le_or_gt N k with hNk | hkN
    · rw [← levyGrowthRatio_of_one_le β hk]; exact (hN k hNk).trans (le_max_left _ _)
    · have hmono : ((β.convergent k).den : ℝ) ≤ ((β.convergent N).den : ℝ) := by
        exact_mod_cast monotone_den_convergent β hkN.le
      have hq_pos : (0 : ℝ) < ((β.convergent k).den : ℝ) := by exact_mod_cast (β.convergent k).pos
      exact ((div_le_self (Real.log_nonneg (by exact_mod_cast (β.convergent k).pos))
        (by exact_mod_cast hk)).trans (Real.log_le_log hq_pos hmono)).trans (le_max_right _ _)
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [levyGrowthRatio_of_one_le β hk1]; exact (hC ⟨⟨k, hk1⟩, rfl⟩).trans (le_max_right _ _)

/-- A real number `β` *has bounded Lévy growth* if `β` is irrational and the set of normalized
logarithmic convergent-denominator growth ratios `log ((β.convergent k).den) / k` (`k ≥ 1`) is
bounded above in `ℝ`. -/
def HasBoundedLevyGrowth (β : ℝ) : Prop :=
  Irrational β ∧
    BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦
      Real.log (((β.convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ))

/-- Definitional equality for `PaperLib.Real.HasBoundedLevyGrowth`. -/
theorem hasBoundedLevyGrowth_def (β : ℝ) :
    HasBoundedLevyGrowth β =
      (Irrational β ∧
        BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦
          Real.log (((β.convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ))) := by rfl

/-- Unfolding characterization of `PaperLib.Real.HasBoundedLevyGrowth`. -/
@[grind =]
theorem hasBoundedLevyGrowth_iff {β : ℝ} :
    HasBoundedLevyGrowth β ↔
      Irrational β ∧
        BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦
          Real.log (((β.convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ)) := by rfl

/-- Characterization of `PaperLib.Real.HasBoundedLevyGrowth` via eventual upper boundedness along
`Filter.atTop`. -/
theorem hasBoundedLevyGrowth_iff_isBoundedUnder_atTop {β : ℝ} :
    HasBoundedLevyGrowth β ↔
      Irrational β ∧ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (levyGrowthRatio β) := by
  rw [hasBoundedLevyGrowth_iff, isBoundedUnder_atTop_levyGrowthRatio_iff_bddAbove]

/-- Explicit upper-bound characterization of `PaperLib.Real.HasBoundedLevyGrowth`. -/
theorem hasBoundedLevyGrowth_iff_exists_bound {β : ℝ} :
    HasBoundedLevyGrowth β ↔
      Irrational β ∧
        ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → Real.log (((β.convergent k).den : ℕ) : ℝ) / (k : ℝ) ≤ C := by
  rw [hasBoundedLevyGrowth_iff]
  refine and_congr_right' ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k hk ↦ hC ⟨⟨k, hk⟩, rfl⟩⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  exact hC k hk

/-- Every real number with bounded Lévy growth is irrational. -/
theorem HasBoundedLevyGrowth.irrational {β : ℝ} (hβ : HasBoundedLevyGrowth β) : Irrational β :=
  hβ.1

/-- Guarded `BddAbove` witness for the logarithmic convergent-denominator growth ratios of `β`. -/
theorem HasBoundedLevyGrowth.bddAbove {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦
      Real.log (((β.convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ)) :=
  hβ.2

/-- Guarded `Filter.IsBoundedUnder` witness for `levyGrowthRatio β` along `Filter.atTop`. -/
theorem HasBoundedLevyGrowth.isBoundedUnder_atTop {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (levyGrowthRatio β) :=
  (hasBoundedLevyGrowth_iff_isBoundedUnder_atTop.mp hβ).2

/-- Under `HasBoundedLevyGrowth β`, for every `k ≥ 1` one has
`Real.log ((β.convergent k).den) ≤ k * levyGrowthConstant β`. -/
theorem HasBoundedLevyGrowth.log_den_convergent_le {β : ℝ} (hβ : HasBoundedLevyGrowth β)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.log (((β.convergent k).den : ℕ) : ℝ) ≤ (k : ℝ) * levyGrowthConstant β := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : Real.log (((β.convergent k).den : ℕ) : ℝ) / (k : ℝ) ≤ levyGrowthConstant β := by
    rw [levyGrowthConstant_def]
    exact le_ciSup hβ.bddAbove ⟨k, hk⟩
  linarith [(div_le_iff₀ hk_pos).mp hle]

/-- Under `HasBoundedLevyGrowth β`, every convergent denominator obeys
`(β.convergent k).den ≤ Real.exp (k * levyGrowthConstant β)`. -/
theorem HasBoundedLevyGrowth.den_convergent_le_exp {β : ℝ} (hβ : HasBoundedLevyGrowth β)
    (k : ℕ) :
    (((β.convergent k).den : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * levyGrowthConstant β) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [convergent_zero]
  · have hq_pos : (0 : ℝ) < ((β.convergent k).den : ℝ) := by exact_mod_cast (β.convergent k).pos
    rw [← Real.exp_log hq_pos]
    exact Real.exp_le_exp.mpr (hβ.log_den_convergent_le (Nat.one_le_iff_ne_zero.mpr hk0))

private lemma den_convergent_add_le_succ_succ {β : ℝ} (hβ : Irrational β) (j : ℕ) :
    (β.convergent j).den + (β.convergent (j + 1)).den ≤ (β.convergent (j + 2)).den := by
  rw [Dynamics.den_convergent_eq_convDen hβ j, Dynamics.den_convergent_eq_convDen hβ (j + 1),
    Dynamics.den_convergent_eq_convDen hβ (j + 2), Dynamics.convDen_add_two]
  have h1 : 1 ≤ Dynamics.cfPartQuotNat β (j + 2) := Dynamics.one_le_cfPartQuotNat_succ hβ (j + 1)
  have hmul : Dynamics.convDen β (j + 1) ≤
      Dynamics.cfPartQuotNat β (j + 2) * Dynamics.convDen β (j + 1) :=
    Nat.le_mul_of_pos_left _ h1
  omega

private lemma thirteen_mul_den_convergent_le {β : ℝ} (hβ : Irrational β) (m : ℕ) :
    13 * (β.convergent m).den ≤ (β.convergent (m + 6)).den := by
  have h01 : (β.convergent m).den ≤ (β.convergent (m + 1)).den :=
    monotone_den_convergent β m.le_succ
  have h2 : (β.convergent m).den + (β.convergent (m + 1)).den ≤ (β.convergent (m + 2)).den :=
    den_convergent_add_le_succ_succ hβ m
  have h3 : (β.convergent (m + 1)).den + (β.convergent (m + 2)).den ≤
      (β.convergent (m + 3)).den := den_convergent_add_le_succ_succ hβ (m + 1)
  have h4 : (β.convergent (m + 2)).den + (β.convergent (m + 3)).den ≤
      (β.convergent (m + 4)).den := den_convergent_add_le_succ_succ hβ (m + 2)
  have h5 : (β.convergent (m + 3)).den + (β.convergent (m + 4)).den ≤
      (β.convergent (m + 5)).den := den_convergent_add_le_succ_succ hβ (m + 3)
  have h6 : (β.convergent (m + 4)).den + (β.convergent (m + 5)).den ≤
      (β.convergent (m + 6)).den := den_convergent_add_le_succ_succ hβ (m + 4)
  omega

private lemma thirteen_pow_le_den_convergent_six_mul {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    13 ^ n ≤ (β.convergent (6 * n)).den := by
  induction n with
  | zero => simp [convergent_zero]
  | succ m ih =>
    calc 13 ^ (m + 1) = 13 * 13 ^ m := pow_succ' 13 m
      _ ≤ 13 * (β.convergent (6 * m)).den := Nat.mul_le_mul_left 13 ih
      _ ≤ (β.convergent (6 * m + 6)).den := thirteen_mul_den_convergent_le hβ (6 * m)
      _ = (β.convergent (6 * (m + 1))).den := by ring_nf

/-- Under `HasBoundedLevyGrowth β`, every index `k ∈ ℕ` satisfies
`levyGrowthRatio β k ≤ levyGrowthConstant β`. -/
theorem HasBoundedLevyGrowth.levyGrowthRatio_le {β : ℝ} (hβ : HasBoundedLevyGrowth β) (k : ℕ) :
    levyGrowthRatio β k ≤ levyGrowthConstant β := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [levyGrowthRatio_zero, levyGrowthConstant_def]
    have h0 : 0 ≤ Real.log (((β.convergent 1).den : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (β.convergent 1).pos)
    exact h0.trans (by simpa using le_ciSup hβ.bddAbove ⟨1, le_rfl⟩)
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [levyGrowthRatio_of_one_le β hk1, levyGrowthConstant_def]
    exact le_ciSup hβ.bddAbove ⟨k, hk1⟩

/-- Under `HasBoundedLevyGrowth β`, the asymptotic Khinchin--Lévy limit superior never exceeds
the global supremum: `levyLimsupConstant β ≤ levyGrowthConstant β`. -/
theorem HasBoundedLevyGrowth.levyLimsupConstant_le_levyGrowthConstant
    {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    levyLimsupConstant β ≤ levyGrowthConstant β := by
  rw [levyLimsupConstant_def]
  exact Filter.limsup_le_of_le (isCoboundedUnder_atTop_levyGrowthRatio β)
    (Filter.Eventually.of_forall hβ.levyGrowthRatio_le)

/-- **Universal Fibonacci lower bound on the asymptotic Khinchin--Lévy limit superior**: for every
`β` with bounded Lévy growth, `Real.log 13 / 6 ≤ levyLimsupConstant β`. -/
theorem HasBoundedLevyGrowth.log_thirteen_div_six_le_levyLimsupConstant
    {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    Real.log 13 / 6 ≤ levyLimsupConstant β := by
  rw [levyLimsupConstant_def]
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ?_)
    hβ.isBoundedUnder_atTop
  refine ⟨6 * (N + 1), by omega, ?_⟩
  have hk1 : 1 ≤ 6 * (N + 1) := by omega
  rw [levyGrowthRatio_of_one_le β hk1]
  have hpow : ((13 : ℝ) ^ (N + 1)) ≤ (((β.convergent (6 * (N + 1))).den : ℕ) : ℝ) := by
    exact_mod_cast thirteen_pow_le_den_convergent_six_mul hβ.irrational (N + 1)
  have hlog : ((N + 1 : ℕ) : ℝ) * Real.log 13 ≤
      Real.log (((β.convergent (6 * (N + 1))).den : ℕ) : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have hk_pos : (0 : ℝ) < (6 * (N + 1) : ℕ) := by exact_mod_cast hk1
  rw [le_div_iff₀ hk_pos]; push_cast at hlog ⊢; linarith

/-- Every real number with bounded Lévy growth has strictly positive asymptotic Khinchin--Lévy
limit superior. -/
theorem HasBoundedLevyGrowth.levyLimsupConstant_pos {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    0 < levyLimsupConstant β :=
  (div_pos (Real.log_pos (by norm_num)) (by norm_num : (0 : ℝ) < 6)).trans_le
    hβ.log_thirteen_div_six_le_levyLimsupConstant

/-- **Universal Fibonacci lower bound on the global Lévy growth constant**: for every `β` with
bounded Lévy growth, `Real.log 13 / 6 ≤ levyGrowthConstant β`. -/
theorem HasBoundedLevyGrowth.log_thirteen_div_six_le {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    Real.log 13 / 6 ≤ levyGrowthConstant β :=
  hβ.log_thirteen_div_six_le_levyLimsupConstant.trans hβ.levyLimsupConstant_le_levyGrowthConstant

/-- Every real number with bounded Lévy growth has strictly positive global Lévy growth constant. -/
theorem HasBoundedLevyGrowth.levyGrowthConstant_pos {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    0 < levyGrowthConstant β :=
  hβ.levyLimsupConstant_pos.trans_le hβ.levyLimsupConstant_le_levyGrowthConstant

/-! ### Integer-shift invariance, inclusion of `BadlyApproximable`, and witnesses -/

/-- Shifting `β ∈ ℝ` by an integer `m ∈ ℤ` translates every rational convergent by `m`. -/
@[simp, grind =]
theorem convergent_add_intCast (β : ℝ) (m : ℤ) (k : ℕ) :
    (β + m).convergent k = β.convergent k + m := by
  cases k with
  | zero => simp [convergent_zero, Int.floor_add_intCast]
  | succ n =>
    rw [convergent_succ, convergent_succ, Int.floor_add_intCast, Int.fract_add_intCast]
    push_cast; ring

/-- Shifting `β ∈ ℝ` by an integer `m ∈ ℤ` preserves every convergent denominator. -/
@[grind =]
theorem den_convergent_add_intCast (β : ℝ) (m : ℤ) (k : ℕ) :
    ((β + m).convergent k).den = (β.convergent k).den := by
  rw [convergent_add_intCast, Rat.add_intCast_den]

/-- Integer-shift invariance of `PaperLib.Real.levyGrowthRatio`. -/
@[simp, grind =]
theorem levyGrowthRatio_add_intCast (β : ℝ) (m : ℤ) (k : ℕ) :
    levyGrowthRatio (β + m) k = levyGrowthRatio β k := by simp [levyGrowthRatio_def]

/-- Integer-shift invariance of `PaperLib.Real.levyGrowthConstant`. -/
@[simp, grind =]
theorem levyGrowthConstant_add_intCast (β : ℝ) (m : ℤ) :
    levyGrowthConstant (β + m) = levyGrowthConstant β := by simp [levyGrowthConstant_def]

/-- Integer-shift invariance of `PaperLib.Real.levyLimsupConstant`. -/
@[simp, grind =]
theorem levyLimsupConstant_add_intCast (β : ℝ) (m : ℤ) :
    levyLimsupConstant (β + m) = levyLimsupConstant β := by
  rw [levyLimsupConstant_def, levyLimsupConstant_def]
  congr 1
  ext k
  exact levyGrowthRatio_add_intCast β m k

/-- Integer-shift invariance of `PaperLib.Real.HasBoundedLevyGrowth`. -/
@[simp, grind =]
theorem hasBoundedLevyGrowth_add_intCast_iff {β : ℝ} {m : ℤ} :
    HasBoundedLevyGrowth (β + m) ↔ HasBoundedLevyGrowth β := by simp [hasBoundedLevyGrowth_iff]

private lemma hasBoundedLevyGrowth_of_hasBoundedPartialQuotients {β : ℝ}
    (h : β.HasBoundedPartialQuotients) : HasBoundedLevyGrowth β := by
  obtain ⟨hβ, M, hM⟩ := hasBoundedPartialQuotients_iff.mp h
  have hpow : ∀ k : ℕ, (β.convergent k).den ≤ (M + 1) ^ k := fun k ↦ by
    induction k with
    | zero => simp [convergent_zero]
    | succ j ih =>
      calc (β.convergent (j + 1)).den
          ≤ (β.partialQuotient j + 1) * (β.convergent j).den :=
            hβ.den_convergent_succ_le_partialQuotient_add_one_mul j
        _ ≤ (M + 1) * (M + 1) ^ j := Nat.mul_le_mul (Nat.add_le_add_right (hM j) 1) ih
        _ = (M + 1) ^ (j + 1) := (pow_succ' (M + 1) j).symm
  refine hasBoundedLevyGrowth_iff_exists_bound.mpr ⟨hβ, Real.log (M + 1 : ℝ), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hq_pos : (0 : ℝ) < ((β.convergent k).den : ℝ) := by exact_mod_cast (β.convergent k).pos
  have hq_le : (((β.convergent k).den : ℕ) : ℝ) ≤ ((M + 1 : ℝ)) ^ k := by exact_mod_cast hpow k
  have hlog : Real.log (((β.convergent k).den : ℕ) : ℝ) ≤ (k : ℝ) * Real.log (M + 1 : ℝ) := by
    calc Real.log (((β.convergent k).den : ℕ) : ℝ)
        ≤ Real.log (((M + 1 : ℝ)) ^ k) := Real.log_le_log hq_pos hq_le
      _ = (k : ℝ) * Real.log (M + 1 : ℝ) := Real.log_pow (M + 1 : ℝ) k
  exact (div_le_iff₀ hk_pos).mpr (by linarith)

/-- Every badly approximable real number has bounded Lévy growth. -/
theorem hasBoundedLevyGrowth_of_badlyApproximable {β : ℝ}
    (hβ : TauCeti.BadlyApproximable β) : HasBoundedLevyGrowth β :=
  hasBoundedLevyGrowth_of_hasBoundedPartialQuotients hβ.hasBoundedPartialQuotients

/-- Concrete positive witness: `√2` has bounded Lévy growth. -/
theorem hasBoundedLevyGrowth_sqrt_two : HasBoundedLevyGrowth (√2) :=
  hasBoundedLevyGrowth_of_badlyApproximable TauCeti.badlyApproximable_sqrt_two

/-- Concrete positive witness: the golden ratio `φ = (1 + √5) / 2` has bounded Lévy growth. -/
theorem hasBoundedLevyGrowth_goldenRatio : HasBoundedLevyGrowth goldenRatio :=
  hasBoundedLevyGrowth_of_hasBoundedPartialQuotients hasBoundedPartialQuotients_goldenRatio

/-- Nontrivial positive witness for `PaperLib.Real.HasBoundedLevyGrowth`. -/
theorem exists_hasBoundedLevyGrowth : ∃ β : ℝ, HasBoundedLevyGrowth β :=
  ⟨√2, hasBoundedLevyGrowth_sqrt_two⟩

/-- **Nontrivial irrational negative witness for `PaperLib.Real.HasBoundedLevyGrowth`**: the
infinite regular continued fraction `[0; 2^(1^2), 2^(2^2), 2^(3^2), …]` is irrational and has
unbounded convergent-denominator Lévy growth ratios. -/
theorem exists_irrational_not_hasBoundedLevyGrowth :
    ∃ β : ℝ, Irrational β ∧ ¬HasBoundedLevyGrowth β := by
  let a : ℕ → ℕ := fun k ↦ 2 ^ (k ^ 2)
  have ha : ∀ i : ℕ, 1 ≤ i → 1 ≤ a i := fun _ _ ↦ Nat.one_le_two_pow
  let β : ℝ := infEvalInt 0 a
  have hβ_irr : Irrational β := irrational_infEvalInt 0 ha
  have hβ_Ico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩
  refine ⟨β, hβ_irr, fun hβ ↦ ?_⟩
  obtain ⟨_, C, hC⟩ := hasBoundedLevyGrowth_iff_exists_bound.mp hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 1 (C / Real.log 2))
  have hk1 : 1 ≤ k := by
    exact_mod_cast ((le_max_left 1 (C / Real.log 2)).trans_lt hk_gt).le
  have hkC : C < (k : ℝ) * Real.log 2 := by
    linarith [(div_lt_iff₀ hlog2).mp ((le_max_right 1 (C / Real.log 2)).trans_lt hk_gt)]
  have hden_eq : (β.convergent k).den = cfDenSeq a k := by
    rw [Dynamics.den_convergent_eq_convDen hβ_irr k, ← cfDenSeq_cfDigit_eq_convDen hβ_Ico k]
    exact cfDenSeq_congr fun j hj1 _ ↦ cfDigit_infEvalInt_zero ha hj1
  have hak_le : a k ≤ cfDenSeq a k := by
    rcases k with _ | _ | m
    · omega
    · simp [cfDenSeq_one]
    · rw [cfDenSeq_add_two]
      exact (Nat.le_mul_of_pos_right (a (m + 2))
        (one_le_cfDenSeq fun j hj1 _ ↦ ha j hj1)).trans (Nat.le_add_right _ _)
  have hpow_le : ((2 : ℝ) ^ (k ^ 2)) ≤ (((β.convergent k).den : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ^ (k ^ 2) ≤ (β.convergent k).den from hden_eq ▸ hak_le)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hratio_ge : (k : ℝ) * Real.log 2 ≤
      Real.log (((β.convergent k).den : ℕ) : ℝ) / (k : ℝ) := by
    have hlog_ge : ((k ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
        Real.log (((β.convergent k).den : ℕ) : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_le
    rw [le_div_iff₀ hk_pos]; push_cast at hlog_ge; nlinarith
  linarith [hC k hk1]

/-! ### Chow--Zafeiropoulos lacunary inhomogeneous approximation theorem -/

private lemma abs_den_convergent_mul_sub_num_le_inv_succ (β : ℝ) (j : ℕ) :
    |((β.convergent j).den : ℝ) * β - (β.convergent j).num| ≤
      1 / ((β.convergent (j + 1)).den : ℝ) := by
  set qj : ℝ := ((β.convergent j).den : ℝ); set qj1 : ℝ := ((β.convergent (j + 1)).den : ℝ)
  have hqj : 0 < qj := Nat.cast_pos.mpr (β.convergent j).pos
  have herr := abs_sub_convergent_le β j
  have hlin : |qj * β - (β.convergent j).num| = qj * |β - β.convergent j| := by
    rw [Rat.cast_def, show qj * β - (β.convergent j).num =
        qj * (β - (β.convergent j).num / qj) by field_simp, abs_mul, abs_of_pos hqj]
  rw [hlin]
  calc qj * |β - β.convergent j|
      ≤ qj * (1 / (qj * qj1)) := mul_le_mul_of_nonneg_left herr hqj.le
    _ = 1 / qj1 := by field_simp

/-- Six-step convergent linear-form errors at `k = 6 * n` (`n ≥ 1`): both
`δ₁ = q_k β - p_k` and `δ₂ = p_{k-1} - q_{k-1} β` lie strictly inside `(0, 1 / q_k)`. -/
private lemma even_convergent_linear_errors_mem_Ioo {β : ℝ} (hβ : Irrational β)
    {n : ℕ} (hn : 1 ≤ n) :
    let k := 6 * n; let Q := (β.convergent k).den; let Q' := (β.convergent (k - 1)).den
    let p := (β.convergent k).num; let p' := (β.convergent (k - 1)).num
    0 < (Q : ℝ) * β - p ∧ (Q : ℝ) * β - p < 1 / (Q : ℝ) ∧
      0 < (p' : ℝ) - (Q' : ℝ) * β ∧ (p' : ℝ) - (Q' : ℝ) * β < 1 / (Q : ℝ) := by
  dsimp only; set k := 6 * n
  have hk_succ : k - 1 + 1 = k := by omega
  set Q := (β.convergent k).den; set Q' := (β.convergent (k - 1)).den
  set Q₁ := (β.convergent (k + 1)).den; set Q₂ := (β.convergent (k + 2)).den
  set p := (β.convergent k).num; set p' := (β.convergent (k - 1)).num
  set p₁ := (β.convergent (k + 1)).num
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (β.convergent k).pos
  have hQ'_pos : (0 : ℝ) < Q' := Nat.cast_pos.mpr (β.convergent (k - 1)).pos
  have hQ₁_pos : (0 : ℝ) < Q₁ := Nat.cast_pos.mpr (β.convergent (k + 1)).pos
  have hQ₂_pos : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (β.convergent (k + 2)).pos
  have hdet_k : (p : ℝ) * Q₁ - (Q : ℝ) * p₁ = -1 := by
    have hd : (of β).nums k * (of β).dens (k + 1) - (of β).dens k * (of β).nums (k + 1) =
        (-1 : ℝ) ^ (k + 1) := (SimpContFract.of β).determinant (hβ.not_of_terminatedAt k)
    have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
      rw [show k + 1 = 2 * (3 * n) + 1 by omega, pow_add, pow_mul]; norm_num
    rw [← num_convergent, ← den_convergent, ← den_convergent, ← num_convergent, hpow] at hd
    exact hd
  have hQ_lt_Q₂ : (Q : ℝ) < Q₂ := by
    have := den_convergent_add_le_succ_succ hβ k
    have : 1 ≤ Q₁ := (β.convergent (k + 1)).pos
    exact_mod_cast (by omega : Q < Q₂)
  have hmul_k1 : (Q : ℝ) * |(Q₁ : ℝ) * β - p₁| < 1 := by
    calc (Q : ℝ) * |(Q₁ : ℝ) * β - p₁|
        ≤ (Q : ℝ) * (1 / (Q₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_den_convergent_mul_sub_num_le_inv_succ β (k + 1)) hQ_pos.le
      _ = (Q : ℝ) / (Q₂ : ℝ) := mul_one_div _ _
      _ < 1 := (div_lt_one hQ₂_pos).mpr hQ_lt_Q₂
  have hprod_k1 : -1 < (Q : ℝ) * ((Q₁ : ℝ) * β - p₁) := by
    have := neg_abs_le ((Q : ℝ) * ((Q₁ : ℝ) * β - p₁))
    rw [abs_mul, abs_of_pos hQ_pos] at this; linarith
  have hr_pos : 0 < (Q : ℝ) * β - p := by
    have : (Q₁ : ℝ) * ((Q : ℝ) * β - p) = 1 + (Q : ℝ) * ((Q₁ : ℝ) * β - p₁) := by
      linear_combination -hdet_k
    exact pos_of_mul_pos_right (by linarith) hQ₁_pos.le
  have hQ_lt_Q₁ : (Q : ℝ) < Q₁ := by
    have hadd := den_convergent_add_le_succ_succ hβ (k - 1)
    rw [hk_succ, show k - 1 + 2 = k + 1 by omega] at hadd
    have : 1 ≤ Q' := (β.convergent (k - 1)).pos
    exact_mod_cast (by omega : Q < Q₁)
  have hr_lt : (Q : ℝ) * β - p < 1 / (Q : ℝ) := by
    have herr_k := abs_den_convergent_mul_sub_num_le_inv_succ β k
    rw [abs_of_pos hr_pos] at herr_k
    exact herr_k.trans_lt (one_div_lt_one_div_of_lt hQ_pos hQ_lt_Q₁)
  have hdet_km1 : (p' : ℝ) * Q - (Q' : ℝ) * p = 1 := by
    have hd : (of β).nums (k - 1) * (of β).dens ((k - 1) + 1) -
        (of β).dens (k - 1) * (of β).nums ((k - 1) + 1) = (-1 : ℝ) ^ ((k - 1) + 1) :=
      (SimpContFract.of β).determinant (hβ.not_of_terminatedAt (k - 1))
    have hpow : (-1 : ℝ) ^ k = 1 := by rw [show k = 2 * (3 * n) by omega, pow_mul]; norm_num
    rw [hk_succ, ← num_convergent, ← den_convergent, ← den_convergent, ← num_convergent, hpow] at hd
    exact hd
  have : (Q : ℝ) * ((p' : ℝ) - (Q' : ℝ) * β) + (Q' : ℝ) * ((Q : ℝ) * β - p) = 1 := by
    linear_combination hdet_km1
  have hQ'_lt_Q₁ : (Q' : ℝ) < Q₁ :=
    (show (Q' : ℝ) ≤ Q by exact_mod_cast monotone_den_convergent β (by omega : k - 1 ≤ k)).trans_lt
      hQ_lt_Q₁
  have hQ'_r_lt1 : (Q' : ℝ) * ((Q : ℝ) * β - p) < 1 := by
    have herr_k := abs_den_convergent_mul_sub_num_le_inv_succ β k
    rw [abs_of_pos hr_pos] at herr_k
    calc (Q' : ℝ) * ((Q : ℝ) * β - p)
        ≤ (Q' : ℝ) * (1 / (Q₁ : ℝ)) := mul_le_mul_of_nonneg_left herr_k hQ'_pos.le
      _ = (Q' : ℝ) / (Q₁ : ℝ) := mul_one_div _ _
      _ < 1 := (div_lt_one hQ₁_pos).mpr hQ'_lt_Q₁
  have hr'_pos : 0 < (p' : ℝ) - (Q' : ℝ) * β :=
    pos_of_mul_pos_right (by linarith : 0 < (Q : ℝ) * ((p' : ℝ) - (Q' : ℝ) * β)) hQ_pos.le
  have hr'_lt : (p' : ℝ) - (Q' : ℝ) * β < 1 / (Q : ℝ) := by
    have : 0 < (Q' : ℝ) * ((Q : ℝ) * β - p) := mul_pos hQ'_pos hr_pos
    rw [lt_div_iff₀ hQ_pos]; linarith
  exact ⟨hr_pos, hr_lt, hr'_pos, hr'_lt⟩

private lemma abs_sub_round_le_fract (z : ℝ) : |z - round z| ≤ Int.fract z := by
  calc |z - round z| ≤ |z - ⌊z⌋| := round_le z ⌊z⌋
    _ = |Int.fract z| := by rw [Int.self_sub_floor]
    _ = Int.fract z := abs_of_nonneg (Int.fract_nonneg z)

private lemma abs_sub_round_le_one_sub_fract (z : ℝ) : |z - round z| ≤ 1 - Int.fract z := by
  calc |z - round z| ≤ |z - ((⌊z⌋ + 1 : ℤ) : ℝ)| := round_le z (⌊z⌋ + 1)
    _ = |Int.fract z - 1| := by
        push_cast; rw [show z - (⌊z⌋ + 1 : ℝ) = (z - ⌊z⌋) - 1 by ring, Int.self_sub_floor]
    _ = 1 - Int.fract z := by
        rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr (Int.fract_lt_one z))

/-- Inhomogeneous convergent-block selection: on `I = [A + 1, A + Q + Q']` (`k = 6 * n`, `n ≥ 1`),
maximizing `j ↦ Int.fract (j * β - ζ)` and applying the return map `τ` yields an integer `a ∈ I`
with `|β * a - ζ - round (β * a - ζ)| ≤ 1 / (2 * Q)`. -/
private lemma exists_mem_block_abs_sub_round_le {β : ℝ} (hβ : Irrational β) (ζ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (A : ℕ) :
    let k := 6 * n; let Q := (β.convergent k).den; let Q' := (β.convergent (k - 1)).den
    ∃ a ∈ Finset.Icc (A + 1) (A + Q + Q'),
      |β * (a : ℝ) - ζ - round (β * (a : ℝ) - ζ)| ≤ 1 / (2 * (Q : ℝ)) := by
  dsimp only; set k := 6 * n
  set Q := (β.convergent k).den; set Q' := (β.convergent (k - 1)).den
  set p := (β.convergent k).num; set p' := (β.convergent (k - 1)).num
  have hQ_ge13 : 13 ≤ Q :=
    (Nat.le_self_pow (by omega : n ≠ 0) 13).trans (thirteen_pow_le_den_convergent_six_mul hβ n)
  have hQ'_pos : 1 ≤ Q' := (β.convergent (k - 1)).pos
  set I : Finset ℕ := Finset.Icc (A + 1) (A + Q + Q')
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := I.exists_max_image (fun j : ℕ ↦ Int.fract ((j : ℝ) * β - ζ))
    ⟨A + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨hj₀_lo, hj₀_hi⟩ := Finset.mem_Icc.mp hj₀_mem
  obtain ⟨hδ₁_pos, hδ₁_lt, hδ₂_pos, hδ₂_lt⟩ := even_convergent_linear_errors_mem_Ioo hβ hn
  let j₁ : ℕ := if j₀ ≤ A + Q' then j₀ + Q else j₀ - Q'
  have hj₁_mem : j₁ ∈ I := by
    dsimp only [j₁]; split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hstep : ∃ (δ : ℝ) (m : ℤ), 0 < δ ∧ δ < 1 / (Q : ℝ) ∧
      ((j₁ : ℝ) * β - ζ) = ((j₀ : ℝ) * β - ζ) + δ + (m : ℝ) := by
    dsimp only [j₁]; split_ifs with hle
    · exact ⟨(Q : ℝ) * β - p, p, hδ₁_pos, hδ₁_lt, by push_cast; ring⟩
    · refine ⟨(p' : ℝ) - (Q' : ℝ) * β, -p', hδ₂_pos, hδ₂_lt, ?_⟩
      rw [Nat.cast_sub (by omega : Q' ≤ j₀)]; push_cast; ring
  obtain ⟨δ, m, hδ_pos, hδ_lt, hy_eq⟩ := hstep
  set x₀ : ℝ := Int.fract ((j₀ : ℝ) * β - ζ); set x₁ : ℝ := Int.fract ((j₁ : ℝ) * β - ζ)
  have hδ_lt1 : δ < 1 :=
    hδ_lt.trans ((div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < Q)))
  have hx₁_le : x₁ ≤ x₀ := hj₀_max j₁ hj₁_mem
  have hx₁_eq_fract : x₁ = Int.fract (x₀ + δ) := by
    dsimp only [x₁]; rw [hy_eq, Int.fract_add_intCast]
    have hdecomp : ((j₀ : ℝ) * β - ζ) + δ = (x₀ + δ) + (⌊(j₀ : ℝ) * β - ζ⌋ : ℝ) := by
      dsimp only [x₀]; linarith [Int.floor_add_fract ((j₀ : ℝ) * β - ζ)]
    rw [hdecomp, Int.fract_add_intCast]
  have hx₀_lo : 0 ≤ x₀ := Int.fract_nonneg _; have hx₀_hi : x₀ < 1 := Int.fract_lt_one _
  have hsum_ge1 : 1 ≤ x₀ + δ := by
    by_contra hlt1
    linarith [hx₁_eq_fract, hx₁_le, Int.fract_eq_self.mpr ⟨by linarith, not_le.mp hlt1⟩]
  have hx₁_val : x₁ = x₀ + δ - 1 := by
    calc x₁ = Int.fract ((x₀ + δ - 1) + ((1 : ℤ) : ℝ)) := by
          rw [hx₁_eq_fract]; congr 1; push_cast; ring
      _ = Int.fract (x₀ + δ - 1) := Int.fract_add_intCast (x₀ + δ - 1) 1
      _ = x₀ + δ - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rcases le_or_gt (1 - x₀) (1 / (2 * (Q : ℝ))) with hleft | hright
  · refine ⟨j₀, hj₀_mem, ?_⟩
    rw [mul_comm β (j₀ : ℝ)]; exact (abs_sub_round_le_one_sub_fract _).trans hleft
  · have hx₁_half : x₁ ≤ 1 / (2 * (Q : ℝ)) := by
      have : 1 / (2 * (Q : ℝ)) + 1 / (2 * (Q : ℝ)) = 1 / (Q : ℝ) := by field_simp; ring
      linarith [hδ_lt]
    refine ⟨j₁, hj₁_mem, ?_⟩
    rw [mul_comm β (j₁ : ℝ)]; exact (abs_sub_round_le_fract _).trans hx₁_half

/-- Numerical logarithm inequality `log (34 / 13) < log 13 * (log 4 - 1)` powering the base-`4`
exponential upper bound in the Chow--Zafeiropoulos theorem. -/
private lemma log_thirty_four_div_thirteen_lt_log_thirteen_mul_log_four_sub_one :
    Real.log (34 / 13 : ℝ) < Real.log 13 * (Real.log 4 - 1) := by
  have h_hi : Real.log (34 / 13 : ℝ) < 97 / 100 := by
    set u : ℝ := 34 / (13 * Real.exp 1)
    have hu_pos : 0 < u := by positivity
    have hsplit : (34 / 13 : ℝ) = u * Real.exp 1 := by
      simp only [u]; field_simp [(Real.exp_pos 1).ne']
    have hlog_u : Real.log (34 / 13 : ℝ) ≤ u := by
      rw [hsplit, Real.log_mul hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hu_lt : u < 97 / 100 := by rw [div_lt_iff₀ (by positivity)]; linarith [Real.exp_one_gt_d9]
    exact hlog_u.trans_lt hu_lt
  have hlog4_sub : (386 / 1000 : ℝ) < Real.log 4 - 1 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  have hlog13 : (64 / 25 : ℝ) < Real.log 13 := by
    have h12_13 : Real.log (12 / 13 : ℝ) ≤ -1 / 13 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12 / 13)]
    rw [Real.log_div (by norm_num) (by norm_num)] at h12_13
    have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_four_eq]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  refine h_hi.trans ?_
  calc (97 / 100 : ℝ) < (64 / 25) * (386 / 1000) := by norm_num
    _ < Real.log 13 * (Real.log 4 - 1) :=
        mul_lt_mul'' hlog13 hlog4_sub (by norm_num) (by norm_num)

/-- **Chow--Zafeiropoulos Lacunary Inhomogeneous Approximation Theorem (Uniform Constant)** (2021):
for every real number `β` with bounded Lévy growth, there exists a positive constant `C > 0`
(depending only on `β`) such that for every real shift `ζ`, there exists a sequence `a : ℕ → ℕ` of
positive integers (`n ≥ 1`) with lacunary growth `3 * a n ≤ a (n + 1)`, two-sided exponential
bounds `8 ^ n < a n ≤ 4 ^ (6 * levyGrowthConstant β * n)` and
`a n ≤ C * 4 ^ (6 * levyLimsupConstant β * n)`, and uniform inhomogeneous Diophantine error
`a n * |β * a n - ζ - round (β * a n - ζ)| ≤ 8` for all `n ≥ 1`. -/
theorem HasBoundedLevyGrowth.exists_const_lacunary_inhomogeneous_approx
    {β : ℝ} (hβ : HasBoundedLevyGrowth β) :
    ∃ C > (0 : ℝ), ∀ ζ : ℝ, ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → 3 * a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (8 : ℝ) ^ n < (a n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ (4 : ℝ) ^ (6 * levyGrowthConstant β * (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * (4 : ℝ) ^ (6 * levyLimsupConstant β * (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) * |β * (a n : ℝ) - ζ - round (β * (a n : ℝ) - ζ)| ≤ 8) := by
  classical
  have hlog4_gt1 : 1 < Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  have hΛ_pos : 0 < levyLimsupConstant β := hβ.levyLimsupConstant_pos
  have hlt_limsup : Filter.limsup (levyGrowthRatio β) Filter.atTop <
      Real.log 4 * levyLimsupConstant β := by
    rw [← levyLimsupConstant_def]
    calc levyLimsupConstant β = 1 * levyLimsupConstant β := (one_mul _).symm
      _ < Real.log 4 * levyLimsupConstant β := mul_lt_mul_of_pos_right hlog4_gt1 hΛ_pos
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hlt_limsup hβ.isBoundedUnder_atTop)
  set C : ℝ := (34 / 13 : ℝ) * (((β.convergent K₀).den : ℕ) : ℝ)
  have hdenK₀_pos : 1 ≤ (β.convergent K₀).den := (β.convergent K₀).pos
  have hC_ge : (34 / 13 : ℝ) ≤ C := by
    have h1 : (1 : ℝ) ≤ ((β.convergent K₀).den : ℝ) := by exact_mod_cast hdenK₀_pos
    dsimp only [C]; linarith
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun ζ ↦ ?_⟩
  have hex : ∀ n : {n : ℕ // 1 ≤ n},
      let Q := (β.convergent (6 * n.1)).den; let Q' := (β.convergent (6 * n.1 - 1)).den
      ∃ a ∈ Finset.Icc ((8 * Q) / 13 + 1) ((8 * Q) / 13 + Q + Q'),
        |β * (a : ℝ) - ζ - round (β * (a : ℝ) - ζ)| ≤ 1 / (2 * (Q : ℝ)) :=
    fun n ↦ exists_mem_block_abs_sub_round_le hβ.irrational ζ n.2
      ((8 * (β.convergent (6 * n.1)).den) / 13)
  let a : ℕ → ℕ := fun n ↦ if hn : 1 ≤ n then Classical.choose (hex ⟨n, hn⟩) else 1
  have ha_spec : ∀ n : ℕ, 1 ≤ n →
      let Q := (β.convergent (6 * n)).den; let Q' := (β.convergent (6 * n - 1)).den
      a n ∈ Finset.Icc ((8 * Q) / 13 + 1) ((8 * Q) / 13 + Q + Q') ∧
        |β * (a n : ℝ) - ζ - round (β * (a n : ℝ) - ζ)| ≤ 1 / (2 * (Q : ℝ)) := by
    intro n hn; simp only [a, hn, ↓reduceDIte]; exact Classical.choose_spec (hex ⟨n, hn⟩)
  have ha_nat_bounds : ∀ n : ℕ, 1 ≤ n →
      8 * (β.convergent (6 * n)).den < 13 * a n ∧ 13 * a n ≤ 34 * (β.convergent (6 * n)).den := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (ha_spec n hn).1
    have hQ'_le : (β.convergent (6 * n - 1)).den ≤ (β.convergent (6 * n)).den :=
      monotone_den_convergent β (by omega : 6 * n - 1 ≤ 6 * n)
    omega
  have ha_le_Q : ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) ≤ (34 / 13 : ℝ) * ((β.convergent (6 * n)).den : ℝ) := by
    intro n hn
    have hhi : (13 : ℝ) * (a n : ℝ) ≤ 34 * ((β.convergent (6 * n)).den : ℝ) := by
      exact_mod_cast (ha_nat_bounds n hn).2
    linarith
  refine ⟨a, fun n hn ↦ by have := (Finset.mem_Icc.mp (ha_spec n hn).1).1; omega,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have := (ha_nat_bounds n hn).2; have := (ha_nat_bounds (n + 1) (by omega)).1
    have hgrowth : 13 * (β.convergent (6 * n)).den ≤ (β.convergent (6 * (n + 1))).den := by
      simpa [show 6 * (n + 1) = 6 * n + 6 by ring] using
        thirteen_mul_den_convergent_le hβ.irrational (6 * n)
    omega
  · intro n hn
    have hlo := (ha_nat_bounds n hn).1
    have h13_pow := thirteen_pow_le_den_convergent_six_mul hβ.irrational n
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hmul : 13 * 8 ^ (m + 1) ≤ 8 * 13 ^ (m + 1) := by
      calc 13 * 8 ^ (m + 1) = 8 * (13 * 8 ^ m) := by ring
        _ ≤ 8 * (13 * 13 ^ m) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left (by omega) m))
        _ = 8 * 13 ^ (m + 1) := by ring
    have : 13 * 8 ^ (m + 1) < 13 * a (m + 1) :=
      hmul.trans_lt ((Nat.mul_le_mul_left 8 h13_pow).trans_lt hlo)
    exact_mod_cast (by omega : 8 ^ (m + 1) < a (m + 1))
  · intro n hn
    set Q := (β.convergent (6 * n)).den; set X : ℝ := 6 * levyGrowthConstant β * (n : ℝ)
    have hQ_exp : (Q : ℝ) ≤ Real.exp X := by
      simpa [Q, X, mul_assoc, mul_comm, mul_left_comm] using hβ.den_convergent_le_exp (6 * n)
    have hX_ge : Real.log 13 ≤ X := by
      have h6Λ : Real.log 13 ≤ 6 * levyGrowthConstant β := by linarith [hβ.log_thirteen_div_six_le]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : 0 < Real.log 13 := Real.log_pos (by norm_num)
      calc Real.log 13 = Real.log 13 * 1 := (mul_one _).symm
        _ ≤ (6 * levyGrowthConstant β) * (n : ℝ) := mul_le_mul h6Λ hn1 zero_le_one (by linarith)
    have hexp_ineq : Real.log (34 / 13 : ℝ) + X ≤ Real.log 4 * X := by
      have := log_thirty_four_div_thirteen_lt_log_thirteen_mul_log_four_sub_one
      linarith [mul_le_mul_of_nonneg_right hX_ge (by linarith : 0 ≤ Real.log 4 - 1)]
    calc (a n : ℝ) ≤ (34 / 13 : ℝ) * (Q : ℝ) := ha_le_Q n hn
      _ ≤ (34 / 13 : ℝ) * Real.exp X := mul_le_mul_of_nonneg_left hQ_exp (by norm_num)
      _ = Real.exp (Real.log (34 / 13 : ℝ) + X) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 34 / 13)]
      _ ≤ Real.exp (Real.log 4 * X) := Real.exp_le_exp.mpr hexp_ineq
      _ = (4 : ℝ) ^ X := (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4) X).symm
  · intro n hn
    set Q := (β.convergent (6 * n)).den; set Y : ℝ := 6 * levyLimsupConstant β * (n : ℝ)
    rcases le_or_gt K₀ (6 * n) with hK | hK
    · have hk1 : 1 ≤ 6 * n := by omega
      have hk_pos : (0 : ℝ) < (6 * n : ℕ) := by exact_mod_cast hk1
      have hrat_lt : Real.log ((Q : ℕ) : ℝ) / ((6 * n : ℕ) : ℝ) <
          Real.log 4 * levyLimsupConstant β := by
        simpa only [Q, levyGrowthRatio_of_one_le β hk1] using hK₀ (6 * n) hK
      have hlogQ_lt : Real.log ((Q : ℕ) : ℝ) < Real.log 4 * Y := by
        have hmul := (div_lt_iff₀ hk_pos).mp hrat_lt
        push_cast at hmul; dsimp only [Y]; linarith
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (β.convergent (6 * n)).pos
      have hQ_le_rpow : (Q : ℝ) ≤ (4 : ℝ) ^ Y := by
        rw [← Real.exp_log hQ_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4) Y]
        exact Real.exp_le_exp.mpr hlogQ_lt.le
      exact (ha_le_Q n hn).trans (mul_le_mul hC_ge hQ_le_rpow hQ_pos.le hC_pos.le)
    · have hQ_le_K₀ : (Q : ℝ) ≤ ((β.convergent K₀).den : ℝ) := by
        exact_mod_cast monotone_den_convergent β hK.le
      have ha_le_C : (a n : ℝ) ≤ C :=
        (ha_le_Q n hn).trans (mul_le_mul_of_nonneg_left hQ_le_K₀ (by norm_num))
      have hone_le : (1 : ℝ) ≤ (4 : ℝ) ^ Y := Real.one_le_rpow (by norm_num) (by positivity)
      exact ha_le_C.trans (le_mul_of_one_le_right hC_pos.le hone_le)
  · intro n hn
    set Q := (β.convergent (6 * n)).den
    have ha_le_3Q : (a n : ℝ) ≤ 3 * (Q : ℝ) := by
      have := (ha_nat_bounds n hn).2; exact_mod_cast (by omega : a n ≤ 3 * Q)
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (β.convergent (6 * n)).pos
    calc (a n : ℝ) * |β * (a n : ℝ) - ζ - round (β * (a n : ℝ) - ζ)|
        ≤ (3 * (Q : ℝ)) * (1 / (2 * (Q : ℝ))) :=
          mul_le_mul ha_le_3Q (ha_spec n hn).2 (abs_nonneg _) (by positivity)
      _ = 3 / 2 := by field_simp
      _ ≤ 8 := by norm_num

/-- **Chow--Zafeiropoulos Lacunary Inhomogeneous Approximation Theorem** (2021): for every real
number `β` with bounded Lévy growth and every real shift `ζ`, there exists a sequence
`a : ℕ → ℕ` of positive integers (`n ≥ 1`) with lacunary growth `3 * a n ≤ a (n + 1)`, two-sided
exponential bounds `8 ^ n < a n ≤ 4 ^ (6 * levyGrowthConstant β * n)` together with
`a n ≤ C * 4 ^ (6 * levyLimsupConstant β * n)` for some `C > 0`, and uniform inhomogeneous
Diophantine error `a n * |β * a n - ζ - round (β * a n - ζ)| ≤ 8` for all `n ≥ 1`. -/
theorem HasBoundedLevyGrowth.exists_lacunary_inhomogeneous_approx
    {β : ℝ} (hβ : HasBoundedLevyGrowth β) (ζ : ℝ) :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → 3 * a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (8 : ℝ) ^ n < (a n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ (4 : ℝ) ^ (6 * levyGrowthConstant β * (n : ℝ))) ∧
      (∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) ≤ C * (4 : ℝ) ^ (6 * levyLimsupConstant β * (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) * |β * (a n : ℝ) - ζ - round (β * (a n : ℝ) - ζ)| ≤ 8) := by
  obtain ⟨C, hC, hall⟩ := hβ.exists_const_lacunary_inhomogeneous_approx
  obtain ⟨a, hpos, hstep, hlo, hsup, hlimsup, herr⟩ := hall ζ
  exact ⟨a, hpos, hstep, hlo, hsup, ⟨C, hC, hlimsup⟩, herr⟩

end PaperLib.Real

namespace PaperLib.Rat

open PaperLib.Real

/-! ### Sharpness of irrationality on rational slopes -/

/-- No rational number has bounded Lévy growth. -/
theorem not_hasBoundedLevyGrowth (r : ℚ) : ¬HasBoundedLevyGrowth (r : ℝ) :=
  fun h ↦ r.not_irrational h.irrational

/-- Every rational number `r : ℚ` has bounded convergent-denominator logarithmic growth ratios
`k ↦ log (((r : ℝ).convergent k).den) / k` on `k ≥ 1`, demonstrating that `Irrational β` in
`PaperLib.Real.HasBoundedLevyGrowth` is not automatic from `BddAbove` alone. -/
theorem bddAbove_levyGrowthRatio (r : ℚ) :
    BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦
      Real.log ((((r : ℝ).convergent k.1).den : ℕ) : ℝ) / (k.1 : ℝ)) := by
  obtain ⟨N, ht⟩ := (terminates_iff_rat (r : ℝ)).mpr ⟨r, rfl⟩
  have hconvN : (r : ℝ).convergent N = r :=
    Rat.cast_injective ((convs_eq_convergent (r : ℝ) N).symm.trans
      (of_correctness_of_terminatedAt ht).symm)
  refine ⟨Real.log (r.den : ℝ), ?_⟩
  rintro _ ⟨⟨k, hk1⟩, rfl⟩
  have hden_le : (((r : ℝ).convergent k).den : ℝ) ≤ r.den := by
    rcases le_or_gt k N with hkN | hNk
    · have hmono : ((r : ℝ).convergent k).den ≤ ((r : ℝ).convergent N).den :=
        monotone_den_convergent (r : ℝ) hkN
      rw [hconvN] at hmono; exact_mod_cast hmono
    · rw [den_convergent, dens_stable_of_terminated hNk.le ht, ← den_convergent, hconvN]
  have hq_pos : (0 : ℝ) < (((r : ℝ).convergent k).den : ℝ) :=
    by exact_mod_cast ((r : ℝ).convergent k).pos
  calc Real.log ((((r : ℝ).convergent k).den : ℕ) : ℝ) / (k : ℝ)
      ≤ Real.log (r.den : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log hq_pos hden_le) (by positivity)
    _ ≤ Real.log (r.den : ℝ) :=
        div_le_self (Real.log_nonneg (by exact_mod_cast r.pos)) (by exact_mod_cast hk1)

/-- Every rational number `r : ℚ` has vanishing asymptotic Khinchin--Lévy limit superior
`levyLimsupConstant (r : ℝ) = 0` (since `(r : ℝ).convergent k` stabilizes at `r` for `k ≥ N`, so
`levyGrowthRatio (r : ℝ) k = log r.den / k → 0` as `k → ∞`). -/
@[simp, grind =]
theorem levyLimsupConstant_eq_zero (r : ℚ) :
    levyLimsupConstant (r : ℝ) = 0 := by
  obtain ⟨N, ht⟩ := (terminates_iff_rat (r : ℝ)).mpr ⟨r, rfl⟩
  have hconvN : (r : ℝ).convergent N = r :=
    Rat.cast_injective ((convs_eq_convergent (r : ℝ) N).symm.trans
      (of_correctness_of_terminatedAt ht).symm)
  have hev : levyGrowthRatio (r : ℝ) =ᶠ[Filter.atTop]
      fun k : ℕ ↦ Real.log (r.den : ℝ) / (k : ℝ) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨max N 1, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := (le_max_left N 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
    rw [levyGrowthRatio_of_one_le (r : ℝ) hk1, den_convergent,
      dens_stable_of_terminated hkN ht, ← den_convergent, hconvN]
  have htend : Filter.Tendsto (fun k : ℕ ↦ Real.log (r.den : ℝ) / (k : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [levyLimsupConstant_def]
  exact (htend.congr' hev.symm).limsup_eq

/-- **Uniform inhomogeneous nearest-integer obstruction at rational slopes**: for every rational
`r : ℚ` and every integer `m : ℤ`, at the shift `ζ = 1 / (2 * r.den)` one has
`1 / (2 * r.den) ≤ |(r : ℝ) * m - ζ - round ((r : ℝ) * m - ζ)|`. -/
theorem one_div_two_mul_den_le_abs_mul_sub_round (r : ℚ) (m : ℤ) :
    1 / (2 * (r.den : ℝ)) ≤
      |(r : ℝ) * (m : ℝ) - 1 / (2 * (r.den : ℝ)) -
        round ((r : ℝ) * (m : ℝ) - 1 / (2 * (r.den : ℝ)))| := by
  set q : ℕ := r.den; set p : ℤ := r.num
  set z : ℤ := round ((r : ℝ) * (m : ℝ) - 1 / (2 * (q : ℝ)))
  have : (0 : ℝ) < q := by exact_mod_cast r.pos
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  set K : ℤ := 2 * (p * m - (q : ℤ) * z) - 1
  have hK_abs : (1 : ℝ) ≤ |(K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show K ≠ 0 by dsimp only [K]; omega)
  have hid : (K : ℝ) = 2 * (q : ℝ) * ((r : ℝ) * (m : ℝ) - 1 / (2 * (q : ℝ)) - (z : ℝ)) := by
    rw [Rat.cast_def]; dsimp only [K, p, q]; push_cast; field_simp; ring
  rw [hid, abs_mul, abs_of_pos h2q_pos] at hK_abs
  exact (div_le_iff₀ h2q_pos).mpr (by linarith)

/-- **Sharpness of `Irrational β` in the Chow--Zafeiropoulos theorem**: for every rational `r : ℚ`,
at `ζ = 1 / (2 * r.den)` no sequence `a : ℕ → ℕ` can simultaneously satisfy `8 ^ n < a n` and
`a n * |(r : ℝ) * a n - ζ - round ((r : ℝ) * a n - ζ)| ≤ 8` for all `n ≥ 1`. -/
theorem not_exists_chow_zafeiropoulos (r : ℚ) :
    ¬∃ a : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n → (8 : ℝ) ^ n < (a n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) *
          |(r : ℝ) * (a n : ℝ) - 1 / (2 * (r.den : ℝ)) -
            round ((r : ℝ) * (a n : ℝ) - 1 / (2 * (r.den : ℝ)))| ≤ 8) := by
  rintro ⟨a, hpow, herr⟩
  set n : ℕ := 16 * r.den + 1
  have hn1 : 1 ≤ n := by omega
  have h8_gt : (8 : ℝ) ^ n < (a n : ℝ) := hpow n hn1
  have h2q_pos : (0 : ℝ) < 2 * (r.den : ℝ) := by
    have : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    positivity
  have hdist_ge : 1 / (2 * (r.den : ℝ)) ≤
      |(r : ℝ) * (a n : ℝ) - 1 / (2 * (r.den : ℝ)) -
        round ((r : ℝ) * (a n : ℝ) - 1 / (2 * (r.den : ℝ)))| := by
    simpa using one_div_two_mul_den_le_abs_mul_sub_round r (a n : ℤ)
  have hupper : (a n : ℝ) * (1 / (2 * (r.den : ℝ))) ≤ 8 :=
    (mul_le_mul_of_nonneg_left hdist_ge (Nat.cast_nonneg _)).trans (herr n hn1)
  have han_le : (a n : ℝ) ≤ 16 * (r.den : ℝ) := by
    have hdiv : (a n : ℝ) / (2 * (r.den : ℝ)) ≤ 8 := by
      linarith [mul_one_div (a n : ℝ) (2 * (r.den : ℝ))]
    linarith [(div_le_iff₀ h2q_pos).mp hdiv]
  have hn_lt_pow : n < 8 ^ n := Nat.lt_pow_self (by omega : 1 < 8)
  have h16_lt : 16 * (r.den : ℝ) < (8 : ℝ) ^ n := by
    exact_mod_cast (show 16 * r.den < 8 ^ n by omega)
  linarith

/-- Consequently, no rational number `r : ℚ` satisfies the universally-shifted
Chow--Zafeiropoulos conclusion
(`PaperLib.Real.HasBoundedLevyGrowth.exists_lacunary_inhomogeneous_approx`). -/
theorem not_forall_exists_lacunary_inhomogeneous_approx (r : ℚ) :
    ¬∀ ζ : ℝ, ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → 3 * a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (8 : ℝ) ^ n < (a n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ (4 : ℝ) ^ (6 * levyGrowthConstant (r : ℝ) * (n : ℝ))) ∧
      (∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) ≤ C * (4 : ℝ) ^ (6 * levyLimsupConstant (r : ℝ) * (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) * |(r : ℝ) * (a n : ℝ) - ζ - round ((r : ℝ) * (a n : ℝ) - ζ)| ≤ 8) := by
  intro hall
  obtain ⟨a, _, _, hpow, _, _, herr⟩ := hall (1 / (2 * (r.den : ℝ)))
  exact not_exists_chow_zafeiropoulos r ⟨a, hpow, herr⟩

/-- Likewise, no rational number `r : ℚ` satisfies the uniform-constant universally-shifted
Chow--Zafeiropoulos conclusion
(`PaperLib.Real.HasBoundedLevyGrowth.exists_const_lacunary_inhomogeneous_approx`). -/
theorem not_forall_exists_const_lacunary_inhomogeneous_approx (r : ℚ) :
    ¬∃ C > (0 : ℝ), ∀ ζ : ℝ, ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → 3 * a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → (8 : ℝ) ^ n < (a n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ (4 : ℝ) ^ (6 * levyGrowthConstant (r : ℝ) * (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) ≤ C * (4 : ℝ) ^ (6 * levyLimsupConstant (r : ℝ) * (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        (a n : ℝ) * |(r : ℝ) * (a n : ℝ) - ζ - round ((r : ℝ) * (a n : ℝ) - ζ)| ≤ 8) := by
  rintro ⟨C, hC, hall⟩
  refine not_forall_exists_lacunary_inhomogeneous_approx r fun ζ ↦ ?_
  obtain ⟨a, hpos, hstep, hlo, hsup, hlimsup, herr⟩ := hall ζ
  exact ⟨a, hpos, hstep, hlo, hsup, ⟨C, hC, hlimsup⟩, herr⟩

end PaperLib.Rat
