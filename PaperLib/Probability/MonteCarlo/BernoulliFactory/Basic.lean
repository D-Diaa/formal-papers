module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Foundations of Bernoulli Factories: Interval Hölder Spaces and Bernstein Ladders

This module develops the foundational analytic, combinatorial, and probabilistic machinery for
Bernoulli factories and unbiased probability estimation on `[0, 1]`, working under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Interval Hölder differentiability spaces** (`PaperLib.Real.MemHolderDiffIcc`): the nested
  smoothness scale $C^\rho[0, 1]$ ($\rho > 0$), coinciding with `ContDiffOn ℝ k f (Set.Icc 0 1)` at
  positive integer orders $\rho = k \in \mathbb{N}$ and requiring `HolderOnWith` regularity of
  exponent $\rho - \lfloor \rho \rfloor \in (0, 1)$ for
  `iteratedDerivWithin ⌊ρ⌋₊ f (Set.Icc 0 1)` at non-integer orders, together with nesting,
  $C^n$ embedding, non-integer exponent density, Keane–O'Brien interior polynomial domination, and
  Robbins' two-sided non-asymptotic factorial bounds.
- **Coefficient Bernstein polynomials and hypergeometric lifts**
  (`PaperLib.ProbabilityTheory.bernsteinCoeffPoly`,
  `PaperLib.ProbabilityTheory.hypergeomLift`): binomial expectation representation, Vandermonde
  semigroup transitivity, degree-elevation invariance, subsample binomial expectation, and
  falling-factorial domination.
- **Bernstein ladders, Robbins coefficient gap, Nacu–Peres $C^2$ ladder, and Bernoulli coin
  realization** (`PaperLib.ProbabilityTheory.IsLowerBernsteinLadder`,
  `PaperLib.ProbabilityTheory.IsUpperBernsteinLadder`): single-step characterizations, telescoping
  increment bounds, polynomial monotonicity, Robbins' uniform coefficient gap estimate, the
  explicit Nacu–Peres $O(n^{-1})$ ladder, and randomization of an unbiased `[0, 1]` estimator.

## Main definitions

- `PaperLib.Real.MemHolderDiffIcc`: interval smoothness scale $C^\rho[0, 1]$ for $\rho > 0$.
- `PaperLib.ProbabilityTheory.bernsteinCoeffPoly`: degree-`n` Bernstein polynomial associated with
  a coefficient sequence `c : ℕ → ℝ`.
- `PaperLib.ProbabilityTheory.hypergeomLift`: hypergeometric degree-elevation lift of a triangular
  array.
- `PaperLib.ProbabilityTheory.IsLowerBernsteinLadder`,
  `PaperLib.ProbabilityTheory.IsUpperBernsteinLadder`: lower and upper Bernstein ladders on
  `[0, 1]`.

## Main results

- `PaperLib.Real.memHolderDiffIcc_natCast_iff`, `PaperLib.Real.memHolderDiffIcc_of_not_natCast_iff`,
  `PaperLib.Real.MemHolderDiffIcc.congr`, `PaperLib.Real.MemHolderDiffIcc.continuousOn`,
  `PaperLib.Real.memHolderDiffIcc_of_contDiffOn`, `PaperLib.Real.MemHolderDiffIcc.mono`,
  `PaperLib.Real.exists_not_natCast_mem_Ioo`, `PaperLib.Real.exists_not_intCast_mem_Ioo`,
  `PaperLib.Real.exists_min_pow_le_min_of_continuousOn_mapsTo_Ioo`,
  `PaperLib.Real.robbins_factorial_bounds`.
- `PaperLib.ProbabilityTheory.integral_binomial_eq_bernsteinCoeffPoly`,
  `PaperLib.ProbabilityTheory.hypergeomLift_one_sub`,
  `PaperLib.ProbabilityTheory.hypergeomLift_succ_eq`,
  `PaperLib.ProbabilityTheory.hypergeomLift_trans`,
  `PaperLib.ProbabilityTheory.bernsteinCoeffPoly_hypergeomLift`,
  `PaperLib.ProbabilityTheory.integral_hypergeomLift_binomial`,
  `PaperLib.ProbabilityTheory.hypergeomLift_le_pow_mul_bernsteinCoeffPoly`.
- `PaperLib.ProbabilityTheory.isLowerBernsteinLadder_iff_succ`,
  `PaperLib.ProbabilityTheory.isUpperBernsteinLadder_iff_succ`,
  `PaperLib.ProbabilityTheory.hypergeomLift_sub_nonneg_of_step`,
  `PaperLib.ProbabilityTheory.hypergeomLift_sub_le_of_step`,
  `PaperLib.ProbabilityTheory.IsLowerBernsteinLadder.hypergeomLift_sub_nonneg`,
  `PaperLib.ProbabilityTheory.hypergeomLift_sub_le_of_isUpperBernsteinLadder`,
  `PaperLib.ProbabilityTheory.IsLowerBernsteinLadder.bernsteinCoeffPoly_mono`,
  `PaperLib.ProbabilityTheory.IsLowerBernsteinLadder.bernsteinCoeffPoly_le`,
  `PaperLib.ProbabilityTheory.IsUpperBernsteinLadder.bernsteinCoeffPoly_antitone`,
  `PaperLib.ProbabilityTheory.IsUpperBernsteinLadder.le_bernsteinCoeffPoly`,
  `PaperLib.ProbabilityTheory.sub_le_of_bernsteinCoeffPoly_sub_le`,
  `PaperLib.ProbabilityTheory.nacu_peres_c2_bernstein_ladder`,
  `PaperLib.ProbabilityTheory.hasLaw_bernoulli_of_unbiased_ae_mem_Icc`.

## References

- M. Keane and G. L. O'Brien, *A Bernoulli factory*, ACM Transactions on Modeling and Computer
  Simulation (1994), DOI: `10.1145/175007.175019`.
- Ş. Nacu and Y. Peres, *Fast simulation of new coins from old*, The Annals of Applied
  Probability (2005), DOI: `10.1214/105051604000000549`.
- K. Łatuszyński, I. Kosmidis, O. Papaspiliopoulos, and G. O. Roberts, *Simulating events of
  unknown probabilities via reverse time martingales*, Random Structures and Algorithms (2010),
  DOI: `10.1002/rsa.20333`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

/-! ### Interval Hölder differentiability spaces $C^\rho[0, 1]$ and factorial bounds -/

namespace PaperLib.Real

open _root_.Real

/-- Membership in the interval smoothness space $C^\rho[0, 1]$ ($\rho > 0$): for integer
$\rho = m \in \mathbb{N}$ this is $C^m$ regularity on $[0, 1]$, and for non-integer $\rho > 0$ it
is $C^{\lfloor \rho \rfloor}$ regularity on $[0, 1]$ together with $(\rho - \lfloor \rho \rfloor)$
Hölder continuity of the $\lfloor \rho \rfloor$-th derivative within $[0, 1]$. -/
def MemHolderDiffIcc (ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ρ ∧
    @ite Prop (∃ m : ℕ, ρ = (m : ℝ)) (Classical.propDecidable _)
      (ContDiffOn ℝ ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1))
      (ContDiffOn ℝ ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1) ∧
        ∃ C : NNReal,
          HolderOnWith C (_root_.Real.toNNReal (ρ - (⌊ρ⌋₊ : ℝ)))
            (iteratedDerivWithin ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1))

/-- Unfolding equivalence for `PaperLib.Real.MemHolderDiffIcc`. -/
lemma memHolderDiffIcc_def (ρ : ℝ) (f : ℝ → ℝ) :
    MemHolderDiffIcc ρ f ↔
      0 < ρ ∧
        @ite Prop (∃ m : ℕ, ρ = (m : ℝ)) (Classical.propDecidable _)
          (ContDiffOn ℝ ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1))
          (ContDiffOn ℝ ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1) ∧
            ∃ C : NNReal,
              HolderOnWith C (_root_.Real.toNNReal (ρ - (⌊ρ⌋₊ : ℝ)))
                (iteratedDerivWithin ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)) :=
  Iff.rfl

/-- Every function in `PaperLib.Real.MemHolderDiffIcc ρ f` has strictly positive smoothness
index `0 < ρ`. -/
lemma MemHolderDiffIcc.pos {ρ : ℝ} {f : ℝ → ℝ} (hf : MemHolderDiffIcc ρ f) : 0 < ρ := hf.1

/-- No function belongs to `PaperLib.Real.MemHolderDiffIcc ρ` when `ρ ≤ 0`. -/
@[simp]
lemma not_memHolderDiffIcc_of_le_zero {ρ : ℝ} (hρ : ρ ≤ 0) (f : ℝ → ℝ) :
    ¬ MemHolderDiffIcc ρ f := fun hf ↦ not_lt_of_ge hρ hf.pos

/-- For integer `k ≥ 1`, `PaperLib.Real.MemHolderDiffIcc k f` coincides with
`ContDiffOn ℝ k f [0, 1]`. -/
@[simp]
lemma memHolderDiffIcc_natCast_iff {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} :
    MemHolderDiffIcc (k : ℝ) f ↔ ContDiffOn ℝ k f (Set.Icc (0 : ℝ) 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [memHolderDiffIcc_def, ite_eq_left ⟨k, rfl⟩, Nat.floor_natCast, and_iff_right hk_pos]

/-- Characterization of `PaperLib.Real.MemHolderDiffIcc ρ f` for non-integer `ρ > 0`. -/
lemma memHolderDiffIcc_of_not_natCast_iff {ρ : ℝ} (hρ : 0 < ρ) (hnot : ∀ m : ℕ, ρ ≠ (m : ℝ))
    {f : ℝ → ℝ} :
    MemHolderDiffIcc ρ f ↔
      ContDiffOn ℝ ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1) ∧
        ∃ C : NNReal,
          HolderOnWith C (_root_.Real.toNNReal (ρ - (⌊ρ⌋₊ : ℝ)))
            (iteratedDerivWithin ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
  have hne : ¬ ∃ m : ℕ, ρ = (m : ℝ) := by rintro ⟨m, hm⟩; exact hnot m hm
  rw [memHolderDiffIcc_def, ite_eq_right hne, and_iff_right hρ]

/-- `PaperLib.Real.MemHolderDiffIcc ρ` depends only on the values of the function on `[0, 1]`. -/
theorem MemHolderDiffIcc.congr {ρ : ℝ} {f g : ℝ → ℝ} (hf : MemHolderDiffIcc ρ f)
    (hfg : Set.EqOn f g (Set.Icc (0 : ℝ) 1)) : MemHolderDiffIcc ρ g := by
  rw [memHolderDiffIcc_def] at hf ⊢
  refine ⟨hf.1, ?_⟩
  by_cases hm : ∃ m : ℕ, ρ = (m : ℝ)
  · rw [ite_eq_left hm] at hf ⊢; exact hf.2.congr hfg.symm
  · rw [ite_eq_right hm] at hf ⊢
    rcases hf.2 with ⟨hcd, C, hC⟩
    refine ⟨hcd.congr hfg.symm, C, fun x hx y hy ↦ ?_⟩
    have hid := iteratedDerivWithin_congr (n := ⌊ρ⌋₊) hfg
    rw [← hid hx, ← hid hy]; exact hC x hx y hy

/-- Every function in `PaperLib.Real.MemHolderDiffIcc ρ` is continuous on `[0, 1]`. -/
theorem MemHolderDiffIcc.continuousOn {ρ : ℝ} {f : ℝ → ℝ} (hf : MemHolderDiffIcc ρ f) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  rw [memHolderDiffIcc_def] at hf
  by_cases hm : ∃ m : ℕ, ρ = (m : ℝ)
  · rw [ite_eq_left hm] at hf; exact hf.2.continuousOn
  · rw [ite_eq_right hm] at hf; exact hf.2.1.continuousOn

private lemma edist_le_one_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : edist x y ≤ (1 : ℝ≥0) := by
  rw [edist_dist, _root_.Real.dist_eq]
  have habs : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  simpa using ENNReal.ofReal_le_ofReal habs

/-- A $C^n$ function on $[0, 1]$ belongs to `PaperLib.Real.MemHolderDiffIcc ρ` for every
$0 < \rho \le n$. -/
theorem memHolderDiffIcc_of_contDiffOn {n : ℕ} {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ)
    (hle : ρ ≤ (n : ℝ)) (hf : ContDiffOn ℝ n f (Set.Icc (0 : ℝ) 1)) : MemHolderDiffIcc ρ f := by
  have hk_le : ⌊ρ⌋₊ ≤ n := (Nat.floor_mono hle).trans_eq (Nat.floor_natCast n)
  have hcd : ContDiffOn ℝ ⌊ρ⌋₊ f (Set.Icc (0 : ℝ) 1) := hf.of_le (by exact_mod_cast hk_le)
  rw [memHolderDiffIcc_def]; refine ⟨hρ, ?_⟩
  by_cases hm : ∃ m : ℕ, ρ = (m : ℝ)
  · rw [ite_eq_left hm]; exact hcd
  · rw [ite_eq_right hm]
    have hk_lt : ⌊ρ⌋₊ < n := lt_of_le_of_ne hk_le fun h_eq ↦
      hm ⟨n, le_antisymm hle (h_eq ▸ Nat.floor_le hρ.le)⟩
    let s := Set.Icc (0 : ℝ) 1
    have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
    have hg_diff : DifferentiableOn ℝ (iteratedDerivWithin ⌊ρ⌋₊ f s) s :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk_lt) hu
    have hderiv_cont : ContinuousOn (derivWithin (iteratedDerivWithin ⌊ρ⌋₊ f s) s) s := by
      rw [← iteratedDerivWithin_succ]
      exact hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.succ_le_of_lt hk_lt) hu
    obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hderiv_cont.nnNorm
    have hlip : LipschitzOnWith ‖derivWithin (iteratedDerivWithin ⌊ρ⌋₊ f s) s x₀‖₊
        (iteratedDerivWithin ⌊ρ⌋₊ f s) s :=
      (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le hg_diff fun x hx ↦ hx₀ hx
    have hβ_le : _root_.Real.toNNReal (ρ - (⌊ρ⌋₊ : ℝ)) ≤ 1 :=
      _root_.Real.toNNReal_le_one.mpr (by linarith [Nat.lt_floor_add_one ρ])
    exact ⟨hcd, _, hlip.holderOnWith.of_le (fun _ hx _ hy ↦ edist_le_one_of_mem_Icc hx hy) hβ_le⟩

/-- Nesting of the interval Hölder spaces: if $0 < \rho_2 \le \rho_1$, then
$C^{\rho_1}[0, 1] \subseteq C^{\rho_2}[0, 1]$. -/
theorem MemHolderDiffIcc.mono {ρ₁ ρ₂ : ℝ} {f : ℝ → ℝ} (h₀ : 0 < ρ₂) (hle : ρ₂ ≤ ρ₁)
    (hf : MemHolderDiffIcc ρ₁ f) : MemHolderDiffIcc ρ₂ f := by
  rw [memHolderDiffIcc_def] at hf
  by_cases hm₁ : ∃ m : ℕ, ρ₁ = (m : ℝ)
  · rw [ite_eq_left hm₁] at hf; rcases hm₁ with ⟨m, rfl⟩
    rw [Nat.floor_natCast] at hf; exact memHolderDiffIcc_of_contDiffOn h₀ hle hf.2
  · rw [ite_eq_right hm₁] at hf; rcases hf.2 with ⟨hcd₁, C₁, hC₁⟩
    by_cases hle_floor : ρ₂ ≤ (⌊ρ₁⌋₊ : ℝ)
    · exact memHolderDiffIcc_of_contDiffOn h₀ hle_floor hcd₁
    · push Not at hle_floor
      have hlt₁ : ρ₁ < (⌊ρ₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ρ₁
      have hnot₂ : ∀ m : ℕ, ρ₂ ≠ (m : ℝ) := fun m hm ↦ by
        have h1 : ⌊ρ₁⌋₊ < m := Nat.cast_lt.mp (hm ▸ hle_floor)
        have h2 : m < ⌊ρ₁⌋₊ + 1 := by exact_mod_cast (hm ▸ hle.trans_lt hlt₁)
        omega
      have hfloor_eq : ⌊ρ₂⌋₊ = ⌊ρ₁⌋₊ :=
        (Nat.floor_eq_iff h₀.le).mpr ⟨hle_floor.le, hle.trans_lt hlt₁⟩
      rw [memHolderDiffIcc_of_not_natCast_iff h₀ hnot₂, hfloor_eq]
      have hβ_le : _root_.Real.toNNReal (ρ₂ - (⌊ρ₁⌋₊ : ℝ)) ≤
        _root_.Real.toNNReal (ρ₁ - (⌊ρ₁⌋₊ : ℝ)) :=
        _root_.Real.toNNReal_mono (by linarith)
      exact ⟨hcd₁, _, hC₁.of_le (fun _ hx _ hy ↦ edist_le_one_of_mem_Icc hx hy) hβ_le⟩

/-- Every nonempty open interval `(a, b)` in `ℝ` contains a point not equal to any integer. -/
theorem exists_not_intCast_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∃ η ∈ Set.Ioo a b, ∀ m : ℤ, η ≠ (m : ℝ) := by
  let b' := min b (a + 1)
  have hab' : a < b' := lt_min hab (lt_add_one a)
  let η₁ := a + (b' - a) / 3
  let η₂ := a + 2 * (b' - a) / 3
  have hη₁ : η₁ ∈ Set.Ioo a b :=
    ⟨by dsimp [η₁]; linarith, by dsimp [η₁]; linarith [min_le_left b (a + 1)]⟩
  have hη₂ : η₂ ∈ Set.Ioo a b :=
    ⟨by dsimp [η₂]; linarith, by dsimp [η₂]; linarith [min_le_left b (a + 1)]⟩
  by_cases h₁ : ∀ m : ℤ, η₁ ≠ (m : ℝ)
  · exact ⟨η₁, hη₁, h₁⟩
  · push Not at h₁; rcases h₁ with ⟨m₁, hm₁⟩
    refine ⟨η₂, hη₂, fun m₂ hm₂ ↦ ?_⟩
    have hm_lt : m₁ < m₂ := Int.cast_lt.mp (by rw [← hm₁, ← hm₂]; dsimp [η₁, η₂]; linarith)
    have hm_ge : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hm_lt
    have hdiff_le : η₂ - η₁ ≤ 1 / 3 := by dsimp [η₂, η₁]; linarith [min_le_right b (a + 1)]
    linarith

/-- Every nonempty open interval `(a, b)` in `ℝ` contains a point not equal to any natural
number. -/
theorem exists_not_natCast_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∃ η ∈ Set.Ioo a b, ∀ m : ℕ, η ≠ (m : ℝ) := by
  obtain ⟨η, hη, hnot⟩ := exists_not_intCast_mem_Ioo hab
  exact ⟨η, hη, fun m ↦ by exact_mod_cast hnot (m : ℤ)⟩

/-- Any continuous function `f : [0, 1] → (0, 1)` satisfies the Keane–O'Brien polynomial boundary
condition `min x (1 - x) ^ n ≤ min (f x) (1 - f x)` on `[0, 1]` for some `n ≥ 1`. -/
theorem exists_min_pow_le_min_of_continuousOn_mapsTo_Ioo {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, min x (1 - x) ^ n ≤ min (f x) (1 - f x) := by
  let g : ℝ → ℝ := fun x ↦ min (f x) (1 - f x)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (hf_cont.inf (continuousOn_const.sub hf_cont))
  have hg_pos : 0 < g x₀ := lt_min (hf_maps x₀ hx₀_mem).1 (sub_pos.mpr (hf_maps x₀ hx₀_mem).2)
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn₁, hn_lt⟩ :=
    ((eventually_ge_atTop 1).and (hpow.eventually (gt_mem_nhds hg_pos))).exists
  refine ⟨n, hn₁, fun x hx ↦ ?_⟩
  have hmin_nonneg : 0 ≤ min x (1 - x) := le_min hx.1 (sub_nonneg.mpr hx.2)
  have hmin_half : min x (1 - x) ≤ 1 / 2 := by
    linarith [min_le_left x (1 - x), min_le_right x (1 - x)]
  exact (pow_le_pow_left₀ hmin_nonneg hmin_half n).trans (hn_lt.le.trans (hx₀_min hx))

/-- Robbins' two-sided non-asymptotic Stirling bounds: for every `n ≥ 1`,
`√(2π) n^(n + 1/2) e^(-n) ≤ n! ≤ √(2π) n^(n + 1/2) e^(1 - n)`. -/
theorem robbins_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    _root_.Real.sqrt (2 * _root_.Real.pi) * (n : ℝ) ^ ((n : ℝ) +
      1 / 2) * _root_.Real.exp (-(n : ℝ)) ≤
      (n.factorial : ℝ) ∧
    (n.factorial : ℝ) ≤
      _root_.Real.sqrt (2 * _root_.Real.pi) * (n : ℝ) ^ ((n : ℝ) +
        1 / 2) * _root_.Real.exp (1 - (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_eq : _root_.Real.sqrt (2 * _root_.Real.pi) * (n : ℝ) ^ ((n : ℝ) +
    1 / 2) * _root_.Real.exp (-(n : ℝ)) =
      _root_.Real.sqrt (2 * _root_.Real.pi * (n : ℝ)) * ((n : ℝ) / _root_.Real.exp 1) ^ n := by
    rw [_root_.Real.rpow_add hn_pos, _root_.Real.rpow_natCast, ← _root_.Real.sqrt_eq_rpow,
      _root_.Real.sqrt_mul (by positivity : 0 ≤
        2 * _root_.Real.pi), div_pow, ← _root_.Real.exp_nat_mul, mul_one,
      _root_.Real.exp_neg]
    ring
  refine ⟨hbase_eq.trans_le (Stirling.le_factorial_stirling n), ?_⟩
  have hseq_le : Stirling.stirlingSeq n ≤ _root_.Real.exp 1 / _root_.Real.sqrt 2 := by
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, Nat.zero_add,
      Stirling.stirlingSeq_one] using Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  have hpi_gt : (1 : ℝ) ≤ _root_.Real.sqrt (2 * _root_.Real.pi) := by
    rw [← _root_.Real.sqrt_one]
    exact _root_.Real.sqrt_le_sqrt (by linarith [_root_.Real.two_le_pi])
  have hseq_pi : Stirling.stirlingSeq n ≤ _root_.Real.sqrt _root_.Real.pi * _root_.Real.exp 1 := by
    refine hseq_le.trans ((div_le_iff₀ (by positivity : (0 : ℝ) < _root_.Real.sqrt 2)).mpr ?_)
    have hmul : 1 ≤ _root_.Real.sqrt _root_.Real.pi * _root_.Real.sqrt 2 := by
      rwa [← _root_.Real.sqrt_mul _root_.Real.pi_nonneg, mul_comm]
    nlinarith [_root_.Real.exp_pos 1]
  have hdenom_pos : 0 < _root_.Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / _root_.Real.exp 1) ^ n := by
    positivity
  refine ((div_le_iff₀ hdenom_pos).mp hseq_pi).trans_eq ?_
  rw [show (1 : ℝ) - (n : ℝ) = 1 + (-(n : ℝ)) by ring, _root_.Real.exp_add,
    show _root_.Real.sqrt (2 * _root_.Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) *
        (_root_.Real.exp 1 * _root_.Real.exp (-(n : ℝ))) =
      (_root_.Real.sqrt (2 * _root_.Real.pi) * (n : ℝ) ^ ((n : ℝ) +
        1 / 2) * _root_.Real.exp (-(n : ℝ))) *
        _root_.Real.exp 1 by ring,
    hbase_eq, _root_.Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
    _root_.Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * _root_.Real.pi),
    _root_.Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  ring

end PaperLib.Real

/-! ### Coefficient Bernstein polynomials, hypergeometric lifts, and Bernstein ladders -/

namespace PaperLib.ProbabilityTheory

open Filter MeasureTheory _root_.ProbabilityTheory Set

/-- The degree-`n` Bernstein polynomial associated with a coefficient sequence `c : ℕ → ℝ`,
evaluated at `x : ℝ`: `∑_{k = 0}^n C(n, k) c(k) x^k (1 - x)^(n - k)`. -/
noncomputable def bernsteinCoeffPoly (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c k * x ^ k * (1 - x) ^ (n - k)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.bernsteinCoeffPoly`. -/
lemma bernsteinCoeffPoly_def (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    bernsteinCoeffPoly c n x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c k * x ^ k * (1 - x) ^ (n - k) := by
  rfl

/-- At degree `0`, `PaperLib.ProbabilityTheory.bernsteinCoeffPoly c 0 x` equals `c 0`. -/
@[simp, grind =]
lemma bernsteinCoeffPoly_zero (c : ℕ → ℝ) (x : ℝ) : bernsteinCoeffPoly c 0 x = c 0 := by
  simp [bernsteinCoeffPoly_def]

/-- `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` of the zero sequence vanishes identically. -/
@[simp, grind =]
lemma bernsteinCoeffPoly_zero_left (n : ℕ) (x : ℝ) : bernsteinCoeffPoly 0 n x = 0 := by
  simp [bernsteinCoeffPoly_def]

private lemma sum_bernsteinBasis_eq_one (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) = 1 := by
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1), x ^ k * (1 - x) ^ (n - k) * (n.choose k : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (x + (1 - x)) ^ n := (add_pow x (1 - x) n).symm
    _ = 1 := by simp

/-- `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` reproduces constant functions `fun _ ↦ a`. -/
@[simp]
lemma bernsteinCoeffPoly_const (a : ℝ) (n : ℕ) (x : ℝ) :
    bernsteinCoeffPoly (fun _ ↦ a) n x = a := by
  calc
    bernsteinCoeffPoly (fun _ ↦ a) n x
      = a * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
      rw [bernsteinCoeffPoly_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = a := by rw [sum_bernsteinBasis_eq_one, mul_one]

/-- `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` reproduces `Function.const ℕ a`. -/
@[simp, grind =]
lemma bernsteinCoeffPoly_function_const (a : ℝ) (n : ℕ) (x : ℝ) :
    bernsteinCoeffPoly (Function.const ℕ a) n x = a := bernsteinCoeffPoly_const a n x

/-- Evaluating `PaperLib.ProbabilityTheory.bernsteinCoeffPoly c n` at `0` recovers `c 0`. -/
@[simp, grind =]
lemma bernsteinCoeffPoly_eval_zero (c : ℕ → ℝ) (n : ℕ) : bernsteinCoeffPoly c n 0 = c 0 := by
  rw [bernsteinCoeffPoly_def, Finset.sum_range_succ']; simp

/-- Evaluating `PaperLib.ProbabilityTheory.bernsteinCoeffPoly c n` at `1` recovers `c n`. -/
@[simp, grind =]
lemma bernsteinCoeffPoly_eval_one (c : ℕ → ℝ) (n : ℕ) : bernsteinCoeffPoly c n 1 = c n := by
  rw [bernsteinCoeffPoly_def, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro k hk; simp [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk))]

/-- Additivity of `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` in the coefficient sequence. -/
@[to_fun bernsteinCoeffPoly_fun_add]
lemma bernsteinCoeffPoly_add (c₁ c₂ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    bernsteinCoeffPoly (c₁ + c₂) n x =
      bernsteinCoeffPoly c₁ n x + bernsteinCoeffPoly c₂ n x := by
  simp only [bernsteinCoeffPoly_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction linearity of `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` in the coefficient
sequence. -/
@[to_fun bernsteinCoeffPoly_fun_sub]
lemma bernsteinCoeffPoly_sub (c₁ c₂ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    bernsteinCoeffPoly (c₁ - c₂) n x =
      bernsteinCoeffPoly c₁ n x - bernsteinCoeffPoly c₂ n x := by
  simp only [bernsteinCoeffPoly_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` in the coefficient
sequence. -/
@[to_fun bernsteinCoeffPoly_fun_smul]
lemma bernsteinCoeffPoly_smul (r : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    bernsteinCoeffPoly (r • c) n x = r * bernsteinCoeffPoly c n x := by
  simp only [bernsteinCoeffPoly_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` in `c k` (`k ≤ n`) for
`x ∈ [0, 1]`. -/
lemma bernsteinCoeffPoly_mono {c₁ c₂ : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ k ≤ n, c₁ k ≤ c₂ k) :
    bernsteinCoeffPoly c₁ n x ≤ bernsteinCoeffPoly c₂ n x := by
  rw [bernsteinCoeffPoly_def, bernsteinCoeffPoly_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hle : c₁ k ≤ c₂ k := hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hw : 0 ≤ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by positivity
  nlinarith

/-- Nonnegativity of `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` on `[0, 1]` when `0 ≤ c k`
(`k ≤ n`). -/
lemma bernsteinCoeffPoly_nonneg {c : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ k ≤ n, 0 ≤ c k) : 0 ≤ bernsteinCoeffPoly c n x := by
  simpa using bernsteinCoeffPoly_mono (c₁ := fun _ ↦ 0) hx hc

/-- Upper bound `≤ B` on `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` on `[0, 1]` when
`c k ≤ B`. -/
lemma bernsteinCoeffPoly_le_of_le {c : ℕ → ℝ} {B : ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ k ≤ n, c k ≤ B) : bernsteinCoeffPoly c n x ≤ B := by
  simpa using bernsteinCoeffPoly_mono (c₂ := fun _ ↦ B) hx hc

/-- `[0, 1]` range preservation of `PaperLib.ProbabilityTheory.bernsteinCoeffPoly` on `[0, 1]`. -/
lemma bernsteinCoeffPoly_mem_Icc {c : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ k ≤ n, c k ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinCoeffPoly c n x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bernsteinCoeffPoly_nonneg hx fun k hk ↦ (hc k hk).1,
    bernsteinCoeffPoly_le_of_le hx fun k hk ↦ (hc k hk).2⟩

/-- Continuity of `x ↦ PaperLib.ProbabilityTheory.bernsteinCoeffPoly c n x` on `ℝ`. -/
lemma continuous_bernsteinCoeffPoly (c : ℕ → ℝ) (n : ℕ) : Continuous (bernsteinCoeffPoly c n) := by
  unfold bernsteinCoeffPoly; fun_prop

/-- Expectation of `c : ℕ → ℝ` under `PaperLib.ProbabilityTheory.binomial n p` equals
`bernsteinCoeffPoly c n p`. -/
theorem integral_binomial_eq_bernsteinCoeffPoly (c : ℕ → ℝ) (n : ℕ) (p : unitInterval) :
    ∫ k, c k ∂(binomial n p) = bernsteinCoeffPoly c n (p : ℝ) := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, bernsteinCoeffPoly_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]; ring

/-- Hypergeometric degree-elevation lift of a triangular array `a : ℕ → ℕ → ℝ` from sample size
`m` to sample size `n` at count `k`:
`∑_{i = 0}^k (C(n - m, k - i) C(m, i) / C(n, k)) a(m, i)` for `m ≤ n` and `k ≤ n`, and `0`
otherwise. -/
noncomputable def hypergeomLift (a : ℕ → ℕ → ℝ) (n m k : ℕ) : ℝ :=
  if m ≤ n ∧ k ≤ n then
    ∑ i ∈ Finset.range (k + 1),
      ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) * a m i
  else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.hypergeomLift`. -/
lemma hypergeomLift_def (a : ℕ → ℕ → ℝ) (n m k : ℕ) :
    hypergeomLift a n m k =
      if m ≤ n ∧ k ≤ n then
        ∑ i ∈ Finset.range (k + 1),
          ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) * a m i
      else 0 := by
  rfl

/-- Sum formula for `PaperLib.ProbabilityTheory.hypergeomLift a n m k` when `m ≤ n` and `k ≤ n`. -/
lemma hypergeomLift_of_le (a : ℕ → ℕ → ℝ) {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift a n m k =
      ∑ i ∈ Finset.range (k + 1),
        ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) * a m i := by
  rw [hypergeomLift_def, ite_eq_left ⟨hmn, hkn⟩]

private lemma sum_choose_mul_choose_range {n m : ℕ} (hmn : m ≤ n) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (n - m).choose (k - i) * m.choose i = n.choose k := by
  have h := Nat.add_choose_eq m (n - m) k
  rw [Nat.add_sub_of_le hmn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _).trans h.symm

private lemma sum_hypergeomWeight_eq_one {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) :
    ∑ i ∈ Finset.range (k + 1),
      ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) = 1 := by
  have hchoose_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hsum : ∑ i ∈ Finset.range (k + 1), ((n - m).choose (k - i) * m.choose i : ℝ) =
      (n.choose k : ℝ) := by exact_mod_cast sum_choose_mul_choose_range hmn k
  rw [← Finset.sum_div, hsum, div_self hchoose_ne]

/-- At `m = n` with `k ≤ n`, `PaperLib.ProbabilityTheory.hypergeomLift a n n k` equals `a n k`. -/
@[simp, grind =]
lemma hypergeomLift_self {n k : ℕ} (hk : k ≤ n) (a : ℕ → ℕ → ℝ) :
    hypergeomLift a n n k = a n k := by
  rw [hypergeomLift_of_le a le_rfl hk, Nat.sub_self, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne']
  · intro i hi; simp [Nat.choose_eq_zero_of_lt (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))]

/-- At `m = 0` with `k ≤ n`, `PaperLib.ProbabilityTheory.hypergeomLift a n 0 k` equals `a 0 0`. -/
@[simp, grind =]
lemma hypergeomLift_zero_mid {n k : ℕ} (hk : k ≤ n) (a : ℕ → ℕ → ℝ) :
    hypergeomLift a n 0 k = a 0 0 := by
  rw [hypergeomLift_of_le a (Nat.zero_le n) hk, Nat.sub_zero, Finset.sum_range_succ',
    Finset.sum_eq_zero]
  · simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne']
  · intro _ _; simp

/-- `PaperLib.ProbabilityTheory.hypergeomLift` preserves constants `c` when `m ≤ n` and `k ≤ n`. -/
lemma hypergeomLift_const (c : ℝ) {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift (fun _ _ ↦ c) n m k = c := by
  rw [hypergeomLift_of_le _ hmn hkn, ← Finset.sum_mul, sum_hypergeomWeight_eq_one hmn hkn, one_mul]

private lemma hypergeomLift_sub_pointwise (a b : ℕ → ℕ → ℝ) {n m k : ℕ} (hmn : m ≤ n)
    (hkn : k ≤ n) :
    hypergeomLift b n m k - hypergeomLift a n m k =
      hypergeomLift (fun m' i ↦ b m' i - a m' i) n m k := by
  rw [hypergeomLift_of_le b hmn hkn, hypergeomLift_of_le a hmn hkn,
    hypergeomLift_of_le _ hmn hkn, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Complementarity identity `hypergeomLift (1 - b) L m S = 1 - hypergeomLift b L m S` for
`m ≤ L` and `S ≤ L`. -/
theorem hypergeomLift_one_sub (b : ℕ → ℕ → ℝ) {L m S : ℕ} (hmL : m ≤ L) (hSL : S ≤ L) :
    hypergeomLift (fun n j ↦ 1 - b n j) L m S = 1 - hypergeomLift b L m S := by
  rw [← hypergeomLift_sub_pointwise b (fun _ _ ↦ 1) hmL hSL, hypergeomLift_const 1 hmL hSL]

/-- Monotonicity of `PaperLib.ProbabilityTheory.hypergeomLift` in `a m i` (`i ≤ m`) for `m ≤ n`,
`k ≤ n`. -/
lemma hypergeomLift_mono {a b : ℕ → ℕ → ℝ} {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n)
    (hab : ∀ i ≤ m, a m i ≤ b m i) :
    hypergeomLift a n m k ≤ hypergeomLift b n m k := by
  rw [hypergeomLift_of_le a hmn hkn, hypergeomLift_of_le b hmn hkn]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases him : i ≤ m
  · exact mul_le_mul_of_nonneg_left (hab i him) (by positivity)
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge him)]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.hypergeomLift` for `m ≤ n`, `k ≤ n`, and
`0 ≤ a m i`. -/
lemma hypergeomLift_nonneg {a : ℕ → ℕ → ℝ} {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n)
    (ha : ∀ i ≤ m, 0 ≤ a m i) : 0 ≤ hypergeomLift a n m k := by
  simpa [hypergeomLift_const 0 hmn hkn] using hypergeomLift_mono (a := fun _ _ ↦ 0) hmn hkn ha

/-- Upper bound `≤ B` on `PaperLib.ProbabilityTheory.hypergeomLift` for `m ≤ n`, `k ≤ n`, and
`a m i ≤ B`. -/
lemma hypergeomLift_le_of_le {a : ℕ → ℕ → ℝ} {B : ℝ} {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n)
    (ha : ∀ i ≤ m, a m i ≤ B) : hypergeomLift a n m k ≤ B := by
  simpa [hypergeomLift_const B hmn hkn] using hypergeomLift_mono (b := fun _ _ ↦ B) hmn hkn ha

/-- `[0, 1]` range preservation of `PaperLib.ProbabilityTheory.hypergeomLift` for `m ≤ n` and
`k ≤ n`. -/
lemma hypergeomLift_mem_Icc {a : ℕ → ℕ → ℝ} {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n)
    (ha : ∀ i ≤ m, a m i ∈ Set.Icc (0 : ℝ) 1) :
    hypergeomLift a n m k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hypergeomLift_nonneg hmn hkn fun i hi ↦ (ha i hi).1,
    hypergeomLift_le_of_le hmn hkn fun i hi ↦ (ha i hi).2⟩

/-- Explicit two-point barycentric formula for single-step degree elevation
`PaperLib.ProbabilityTheory.hypergeomLift u (n + 1) n k` when `k ≤ n + 1`. -/
theorem hypergeomLift_succ_eq {u : ℕ → ℕ → ℝ} {n k : ℕ} (hk : k ≤ n + 1) :
    hypergeomLift u (n + 1) n k =
      (((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * (if k ≤ n then u n k else 0) +
        ((k : ℝ) / ((n : ℝ) + 1)) * (if 1 ≤ k then u n (k - 1) else 0) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hypergeomLift_of_le u (Nat.le_succ n) hk, show n + 1 - n = 1 by omega]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.choose_zero_right, div_self hn1_pos.ne']
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [Nat.succ_eq_add_one, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right,
      Finset.sum_range_succ, show j + 1 - j = 1 by omega, Nat.choose_one_right, Finset.sum_eq_zero]
    · simp only [Nat.cast_one, one_mul, zero_add, hk1, ↓reduceIte, Nat.add_sub_cancel]
      have hch1 : (((n + 1).choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) =
          ((n : ℝ) + 1) * (n.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
      have hch1_ne : (((n + 1).choose (j + 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
      have hw0 : (n.choose j : ℝ) / (((n + 1).choose (j + 1) : ℕ) : ℝ) =
          (((j + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
        rw [div_eq_div_iff hch1_ne hn1_pos.ne', Nat.cast_add, Nat.cast_one]; linarith [hch1]
      by_cases hjn : j + 1 ≤ n
      · rw [ite_eq_left hjn]
        have hch2 : (((n + 1).choose (j + 1) : ℕ) : ℝ) * ((n + 1 - (j + 1) : ℕ) : ℝ) =
            (n.choose (j + 1) : ℝ) * ((n : ℝ) + 1) := by
          exact_mod_cast (Nat.choose_mul_succ_eq n (j + 1)).symm
        have hw1 : (n.choose (j + 1) : ℝ) / (((n + 1).choose (j + 1) : ℕ) : ℝ) =
            ((n + 1 - (j + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) := by
          rw [div_eq_div_iff hch1_ne hn1_pos.ne']; linarith [hch2]
        rw [hw1, hw0]; ring
      · have hj_eq : j = n := by omega
        subst hj_eq; simp [div_self hn1_pos.ne']
    · intro i hi
      simp [Nat.choose_eq_zero_of_lt (show 1 < j + 1 - i by have := Finset.mem_range.mp hi; omega)]

private lemma sum_range_sum_range_succ {α : Type*} [AddCommMonoid α] (k : ℕ) (F : ℕ → ℕ → α) :
    ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), F j i =
      ∑ i ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k - i + 1), F (i + s) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (n := k + 1), ih]
    conv_lhs => arg 2; rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Nat.sub_self, Finset.sum_range_one, add_zero, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    conv_rhs => rw [show k + 1 - i = (k - i) + 1 by omega, Finset.sum_range_succ,
      show i + (k - i + 1) = k + 1 by omega]

/-- Semigroup transitivity of `PaperLib.ProbabilityTheory.hypergeomLift`: lifting from `r` to `m`
and then
from `m` to `n` coincides with lifting directly from `r` to `n` for `r ≤ m ≤ n` and `k ≤ n`. -/
theorem hypergeomLift_trans (a : ℕ → ℕ → ℝ) {r m n k : ℕ} (hrm : r ≤ m) (hmn : m ≤ n)
    (hkn : k ≤ n) :
    hypergeomLift (fun m' j ↦ hypergeomLift a m' r j) n m k = hypergeomLift a n r k := by
  have hrn : r ≤ n := hrm.trans hmn
  rw [hypergeomLift_of_le _ hmn hkn, hypergeomLift_of_le a hrn hkn]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((n - m).choose (k - j) * m.choose j : ℝ) / (n.choose k : ℝ) * hypergeomLift a m r j =
        ∑ i ∈ Finset.range (j + 1),
          ((n - m).choose (k - j) * (m - r).choose (j - i) * r.choose i : ℝ) /
            (n.choose k : ℝ) * a r i := by
    intro j _
    by_cases hjm : j ≤ m
    · rw [hypergeomLift_of_le a hrm hjm, Finset.mul_sum]
      have hm_ne : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hm_ne]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjm), Nat.cast_zero, mul_zero, zero_div,
        zero_mul]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      by_cases hir : i ≤ r
      · simp [Nat.choose_eq_zero_of_lt (show m - r < j - i by omega)]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hir)]
  rw [Finset.sum_congr rfl hterm, sum_range_sum_range_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∑ s ∈ Finset.range (k - i + 1),
      ((n - m).choose (k - (i + s)) * (m - r).choose (i + s - i) * r.choose i : ℝ) /
        (n.choose k : ℝ) * a r i =
      (∑ s ∈ Finset.range (k - i + 1), ((n - m).choose (k - i - s) * (m - r).choose s : ℝ)) *
        ((r.choose i : ℝ) / (n.choose k : ℝ) * a r i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.sub_add_eq, Nat.add_sub_cancel_left]; ring
  have hvand : ∑ s ∈ Finset.range (k - i + 1),
      ((n - m).choose (k - i - s) * (m - r).choose s : ℝ) = ((n - r).choose (k - i) : ℝ) := by
    have h := sum_choose_mul_choose_range (Nat.sub_le_sub_right hmn r) (k - i)
    rw [show n - r - (m - r) = n - m by omega] at h
    exact_mod_cast h
  rw [hinner, hvand]; ring

/-- Degree-elevation invariance of Bernstein polynomials: lifting coefficients from level `m` to
`n ≥ m` via `PaperLib.ProbabilityTheory.hypergeomLift` leaves `bernsteinCoeffPoly` identically
unchanged. -/
theorem bernsteinCoeffPoly_hypergeomLift (a : ℕ → ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    bernsteinCoeffPoly (hypergeomLift a n m) n x = bernsteinCoeffPoly (a m) m x := by
  rw [bernsteinCoeffPoly_def]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * hypergeomLift a n m k * x ^ k * (1 - x) ^ (n - k) =
        ∑ i ∈ Finset.range (k + 1),
          ((n - m).choose (k - i) * m.choose i : ℝ) * a m i * x ^ k * (1 - x) ^ (n - k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [hypergeomLift_of_le a hmn hkn, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hchoose_ne]
  rw [Finset.sum_congr rfl hterm, sum_range_sum_range_succ]
  have htrim_i : (∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - i + 1),
      ((n - m).choose (i + s - i) * m.choose i : ℝ) * a m i *
        x ^ (i + s) * (1 - x) ^ (n - (i + s))) =
      ∑ i ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (n - i + 1),
        ((n - m).choose (i + s - i) * m.choose i : ℝ) * a m i *
          x ^ (i + s) * (1 - x) ^ (n - (i + s)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun i _ him ↦ ?_
    simp [Nat.choose_eq_zero_of_lt
      (Nat.lt_of_not_ge fun h ↦ him (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
  rw [htrim_i, bernsteinCoeffPoly_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have htrim_s : (∑ s ∈ Finset.range (n - i + 1),
      ((n - m).choose (i + s - i) * m.choose i : ℝ) * a m i *
        x ^ (i + s) * (1 - x) ^ (n - (i + s))) =
      ∑ s ∈ Finset.range (n - m + 1),
        ((n - m).choose s * m.choose i : ℝ) * a m i * x ^ (i + s) * (1 - x) ^ (n - (i + s)) := by
    symm
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hsm ↦ ?_).trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_sub_cancel_left])
    simp [Nat.choose_eq_zero_of_lt
      (Nat.lt_of_not_ge fun h ↦ hsm (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
  rw [htrim_s]
  calc
    ∑ s ∈ Finset.range (n - m + 1),
        ((n - m).choose s * m.choose i : ℝ) * a m i * x ^ (i + s) * (1 - x) ^ (n - (i + s))
      = ((m.choose i : ℝ) * a m i * x ^ i * (1 - x) ^ (m - i)) *
          ∑ s ∈ Finset.range (n - m + 1),
            ((n - m).choose s : ℝ) * x ^ s * (1 - x) ^ (n - m - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsnm : s ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [pow_add, show n - (i + s) = (m - i) + (n - m - s) by omega, pow_add]; ring
    _ = (m.choose i : ℝ) * a m i * x ^ i * (1 - x) ^ (m - i) := by
      rw [sum_bernsteinBasis_eq_one, mul_one]

/-- Expectation of `hypergeomLift a L m` under `binomial L p` (`m ≤ L`) equals the level-`m`
Bernstein polynomial `bernsteinCoeffPoly (a m) m p`. -/
theorem integral_hypergeomLift_binomial (a : ℕ → ℕ → ℝ) {m L : ℕ} (hmL : m ≤ L)
    (p : unitInterval) :
    ∫ s, hypergeomLift a L m s ∂(binomial L p) = bernsteinCoeffPoly (a m) m (p : ℝ) := by
  rw [integral_binomial_eq_bernsteinCoeffPoly, bernsteinCoeffPoly_hypergeomLift a hmL]

private lemma choose_sub_mul_descFactorial_eq {N m s i : ℕ} (hmN : m ≤ N) (him : i ≤ m)
    (his : i ≤ s) (hs_sub : s - i ≤ N - m) :
    (N - m).choose (s - i) * N.descFactorial m =
      (s.descFactorial i * (N - s).descFactorial (m - i)) * N.choose s := by
  have hsN : s ≤ N := by omega
  have hmi_Ns : m - i ≤ N - s := by omega
  have hsub_eq : N - m - (s - i) = N - s - (m - i) := by omega
  have hpos : 0 < (s - i).factorial * (N - m - (s - i)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc
    (N - m).choose (s - i) * N.descFactorial m * ((s - i).factorial * (N - m - (s - i)).factorial)
      = ((N - m).choose (s - i) * (s - i).factorial * (N - m - (s - i)).factorial) *
          N.descFactorial m := by ring
    _ = (N - m).factorial * N.descFactorial m := by
      rw [Nat.choose_mul_factorial_mul_factorial hs_sub]
    _ = N.factorial := Nat.factorial_mul_descFactorial hmN
    _ = N.choose s * s.factorial * (N - s).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hsN).symm
    _ = N.choose s * ((s - i).factorial * s.descFactorial i) *
          ((N - s - (m - i)).factorial * (N - s).descFactorial (m - i)) := by
      rw [Nat.factorial_mul_descFactorial his, Nat.factorial_mul_descFactorial hmi_Ns]
    _ = (s.descFactorial i * (N - s).descFactorial (m - i)) * N.choose s *
          ((s - i).factorial * (N - m - (s - i)).factorial) := by rw [hsub_eq]; ring

private lemma pow_sub_le_descFactorial {N m : ℕ} : (N - m) ^ m ≤ N.descFactorial m := by
  rw [Nat.descFactorial_eq_prod_range]
  calc
    (N - m) ^ m = ∏ _ ∈ Finset.range m, (N - m) := by simp
    _ ≤ ∏ j ∈ Finset.range m, (N - j) :=
      Finset.prod_le_prod fun j hj ↦ Nat.sub_le_sub_left (Nat.le_of_lt (Finset.mem_range.mp hj)) N

/-- Falling-factorial domination of `PaperLib.ProbabilityTheory.hypergeomLift` by
`bernsteinCoeffPoly` at
the empirical frequency `s / N`: for `m < N`, `s ≤ N`, and nonnegative coefficients `b m i ≥ 0`,
`hypergeomLift b N m s ≤ (N / (N - m)) ^ m * bernsteinCoeffPoly (b m) m (s / N)`. -/
theorem hypergeomLift_le_pow_mul_bernsteinCoeffPoly (b : ℕ → ℕ → ℝ) {m N s : ℕ} (hmN : m < N)
    (hsN : s ≤ N) (hb : ∀ i ≤ m, 0 ≤ b m i) :
    hypergeomLift b N m s ≤
      ((N : ℝ) / ((N : ℝ) - (m : ℝ))) ^ m * bernsteinCoeffPoly (b m) m ((s : ℝ) / (N : ℝ)) := by
  have hmN_le : m ≤ N := hmN.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmN)
  have hNs_nonneg : 0 ≤ (N : ℝ) - (s : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hsN)
  have hsN_div : (s : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg s) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hsN)⟩
  rw [hypergeomLift_of_le b hmN_le hsN, bernsteinCoeffPoly_def, Finset.mul_sum]
  have htrim : (∑ i ∈ Finset.range (s + 1),
      ((N - m).choose (s - i) * m.choose i : ℝ) / (N.choose s : ℝ) * b m i) =
      ∑ i ∈ Finset.range (m + 1),
        if i ≤ s then ((N - m).choose (s - i) * m.choose i : ℝ) / (N.choose s : ℝ) * b m i
        else 0 := by
    by_cases hsm : s ≤ m
    · rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hsm 1))]
      · exact Finset.sum_congr rfl fun i hi ↦
          (ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
      · intro i _ his
        exact ite_eq_right fun h ↦ his (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    · have hms : m ≤ s := Nat.le_of_not_ge hsm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hms 1))]
      · exact Finset.sum_congr rfl fun i hi ↦
          (ite_eq_left ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hms)).symm
      · intro i _ him
        simp [Nat.choose_eq_zero_of_lt
          (Nat.lt_of_not_ge fun h ↦ him (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
  rw [htrim]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hbi : 0 ≤ b m i := hb i him
  have hrhs_nonneg : 0 ≤ ((N : ℝ) / ((N : ℝ) - (m : ℝ))) ^ m *
      ((m.choose i : ℝ) * b m i * ((s : ℝ) / (N : ℝ)) ^ i *
        (1 - (s : ℝ) / (N : ℝ)) ^ (m - i)) := by
    have h1sub : 0 ≤ 1 - (s : ℝ) / (N : ℝ) := sub_nonneg.mpr hsN_div.2
    positivity
  split_ifs with his
  · by_cases hs_sub : s - i ≤ N - m
    · have hid := choose_sub_mul_descFactorial_eq hmN_le him his hs_sub
      have hNdesc_pos : (0 : ℝ) < (N.descFactorial m : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (Nat.sub_pos_of_lt hmN))
          pow_sub_le_descFactorial)
      have hchoose_pos : (0 : ℝ) < (N.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsN)
      have hratio_eq : ((N - m).choose (s - i) : ℝ) / (N.choose s : ℝ) =
          ((s.descFactorial i : ℝ) * ((N - s).descFactorial (m - i) : ℝ)) /
            (N.descFactorial m : ℝ) := by
        rw [div_eq_div_iff hchoose_pos.ne' hNdesc_pos.ne']; exact_mod_cast hid
      have hnum_le : (s.descFactorial i : ℝ) * ((N - s).descFactorial (m - i) : ℝ) ≤
          (s : ℝ) ^ i * ((N : ℝ) - (s : ℝ)) ^ (m - i) := by
        have h1 : (s.descFactorial i : ℝ) ≤ (s : ℝ) ^ i := by
          exact_mod_cast Nat.descFactorial_le_pow s i
        have h2 : ((N - s).descFactorial (m - i) : ℝ) ≤ ((N : ℝ) - (s : ℝ)) ^ (m - i) := by
          rw [← Nat.cast_sub hsN]; exact_mod_cast Nat.descFactorial_le_pow (N - s) (m - i)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hden_ge : ((N : ℝ) - (m : ℝ)) ^ m ≤ (N.descFactorial m : ℝ) := by
        rw [← Nat.cast_sub hmN_le]; exact_mod_cast pow_sub_le_descFactorial
      have hratio_le : ((N - m).choose (s - i) : ℝ) / (N.choose s : ℝ) ≤
          ((N : ℝ) / ((N : ℝ) - (m : ℝ))) ^ m *
            (((s : ℝ) / (N : ℝ)) ^ i * (1 - (s : ℝ) / (N : ℝ)) ^ (m - i)) := by
        rw [hratio_eq]
        refine (div_le_div₀ (by positivity) hnum_le (pow_pos hNm_pos m) hden_ge).trans_eq ?_
        have h1sub : 1 - (s : ℝ) / (N : ℝ) = ((N : ℝ) - (s : ℝ)) / (N : ℝ) := by
          field_simp [hN_pos.ne']
        rw [h1sub, div_pow, div_pow, div_pow]
        field_simp [hN_pos.ne', hNm_pos.ne']
        rw [mul_assoc _ ((N : ℝ) ^ i), ← pow_add, Nat.add_sub_of_le him]
      calc
        ((N - m).choose (s - i) * m.choose i : ℝ) / (N.choose s : ℝ) * b m i
          = (((N - m).choose (s - i) : ℝ) / (N.choose s : ℝ)) * ((m.choose i : ℝ) * b m i) := by
          ring
        _ ≤ (((N : ℝ) / ((N : ℝ) - (m : ℝ))) ^ m *
              (((s : ℝ) / (N : ℝ)) ^ i * (1 - (s : ℝ) / (N : ℝ)) ^ (m - i))) *
              ((m.choose i : ℝ) * b m i) :=
          mul_le_mul_of_nonneg_right hratio_le (by positivity)
        _ = _ := by ring
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs_sub), hrhs_nonneg]
  · exact hrhs_nonneg

/-- A triangular array `a : ℕ → ℕ → ℝ` is a *lower Bernstein ladder* for `f : ℝ → ℝ` on `[0, 1]`
if all coefficients `a n k` (`k ≤ n`) lie in `[0, 1]`, satisfy the hypergeometric super-consistency
inequality `hypergeomLift a n m k ≤ a n k` (`m ≤ n`, `k ≤ n`), and have Bernstein polynomials
converging pointwise to `f` on `[0, 1]`. -/
@[expose] def IsLowerBernsteinLadder (a : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ n k, k ≤ n → a n k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m n k, m ≤ n → k ≤ n → hypergeomLift a n m k ≤ a n k) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ bernsteinCoeffPoly (a n) n x) Filter.atTop (nhds (f x))

/-- A triangular array `b : ℕ → ℕ → ℝ` is an *upper Bernstein ladder* for `f : ℝ → ℝ` on `[0, 1]`
if all coefficients `b n k` (`k ≤ n`) lie in `[0, 1]`, satisfy the hypergeometric sub-consistency
inequality `b n k ≤ hypergeomLift b n m k` (`m ≤ n`, `k ≤ n`), and have Bernstein polynomials
converging pointwise to `f` on `[0, 1]`. -/
@[expose] def IsUpperBernsteinLadder (b : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ n k, k ≤ n → b n k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m n k, m ≤ n → k ≤ n → b n k ≤ hypergeomLift b n m k) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ bernsteinCoeffPoly (b n) n x) Filter.atTop (nhds (f x))

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.IsLowerBernsteinLadder`. -/
lemma isLowerBernsteinLadder_def (a : ℕ → ℕ → ℝ) (f : ℝ → ℝ) :
    IsLowerBernsteinLadder a f ↔
      (∀ n k, k ≤ n → a n k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m n k, m ≤ n → k ≤ n → hypergeomLift a n m k ≤ a n k) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          Filter.Tendsto (fun n ↦ bernsteinCoeffPoly (a n) n x) Filter.atTop (nhds (f x)) := Iff.rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.IsUpperBernsteinLadder`. -/
lemma isUpperBernsteinLadder_def (b : ℕ → ℕ → ℝ) (f : ℝ → ℝ) :
    IsUpperBernsteinLadder b f ↔
      (∀ n k, k ≤ n → b n k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m n k, m ≤ n → k ≤ n → b n k ≤ hypergeomLift b n m k) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          Filter.Tendsto (fun n ↦ bernsteinCoeffPoly (b n) n x) Filter.atTop (nhds (f x)) := Iff.rfl

/-- Single-step characterization of `PaperLib.ProbabilityTheory.IsLowerBernsteinLadder`: the
all-pairs
hypergeometric inequality for `m ≤ n` is equivalent to the step condition from `n` to `n + 1`. -/
theorem isLowerBernsteinLadder_iff_succ {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ} :
    IsLowerBernsteinLadder a f ↔
      (∀ n k, k ≤ n → a n k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ n k, k ≤ n + 1 → hypergeomLift a (n + 1) n k ≤ a (n + 1) k) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          Filter.Tendsto (fun n ↦ bernsteinCoeffPoly (a n) n x) Filter.atTop (nhds (f x)) := by
  rw [isLowerBernsteinLadder_def]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h n k hk ↦ h n (n + 1) k (by omega) hk, fun hsucc m n k hmn ↦ ?_⟩
  induction hmn generalizing k with
  | refl => intro hk; rw [hypergeomLift_self hk]
  | @step n' hmn' ih =>
    intro hk; rw [← hypergeomLift_trans a hmn' (Nat.le_succ n') hk]
    exact (hypergeomLift_mono (Nat.le_succ n') hk fun j hj ↦ ih j hj).trans (hsucc n' k hk)

/-- Single-step characterization of `PaperLib.ProbabilityTheory.IsUpperBernsteinLadder`: the
all-pairs
hypergeometric inequality for `m ≤ n` is equivalent to the step condition from `n` to `n + 1`. -/
theorem isUpperBernsteinLadder_iff_succ {b : ℕ → ℕ → ℝ} {f : ℝ → ℝ} :
    IsUpperBernsteinLadder b f ↔
      (∀ n k, k ≤ n → b n k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ n k, k ≤ n + 1 → b (n + 1) k ≤ hypergeomLift b (n + 1) n k) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          Filter.Tendsto (fun n ↦ bernsteinCoeffPoly (b n) n x) Filter.atTop (nhds (f x)) := by
  rw [isUpperBernsteinLadder_def]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h n k hk ↦ h n (n + 1) k (by omega) hk, fun hsucc m n k hmn ↦ ?_⟩
  induction hmn generalizing k with
  | refl => intro hk; rw [hypergeomLift_self hk]
  | @step n' hmn' ih =>
    intro hk; rw [← hypergeomLift_trans b hmn' (Nat.le_succ n') hk]
    exact (hsucc n' k hk).trans (hypergeomLift_mono (Nat.le_succ n') hk fun j hj ↦ ih j hj)

/-- Pointwise nonnegativity of consecutive hypergeometric lift increments under the single-level
step inequality at `m`: if `1 ≤ m ≤ n`, `k ≤ n`, and `hypergeomLift a m (m - 1) i ≤ a m i` for
all `i ≤ m`, then `0 ≤ hypergeomLift a n m k - hypergeomLift a n (m - 1) k`. -/
theorem hypergeomLift_sub_nonneg_of_step {a : ℕ → ℕ → ℝ} {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hkn : k ≤ n) (hstep : ∀ i ≤ m, hypergeomLift a m (m - 1) i ≤ a m i) :
    0 ≤ hypergeomLift a n m k - hypergeomLift a n (m - 1) k := by
  rw [sub_nonneg, ← hypergeomLift_trans a (by omega : m - 1 ≤ m) hmn hkn]
  exact hypergeomLift_mono hmn hkn hstep

/-- Pointwise nonnegativity of consecutive hypergeometric lift increments for a lower Bernstein
ladder: for `1 ≤ m ≤ n` and `k ≤ n`, `0 ≤ hypergeomLift a n m k - hypergeomLift a n (m - 1) k`. -/
theorem IsLowerBernsteinLadder.hypergeomLift_sub_nonneg {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (ha : IsLowerBernsteinLadder a f) {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hkn : k ≤ n) :
    0 ≤ hypergeomLift a n m k - hypergeomLift a n (m - 1) k :=
  hypergeomLift_sub_nonneg_of_step hm hmn hkn fun i hi ↦ ha.2.1 (m - 1) m i (by omega) hi

/-- Upper bound on consecutive hypergeometric lift increments of `a` dominated at level `m` under
a single-level upper step inequality for `b`: if `1 ≤ m ≤ n`, `k ≤ n`, `a m j ≤ b m j`, and
`b m j ≤ hypergeomLift b m (m - 1) j` (`j ≤ m`), then
`hypergeomLift a n m k - hypergeomLift a n (m - 1) k` is bounded above by lifting `b - a` from
level `m - 1`. -/
theorem hypergeomLift_sub_le_of_step {a b : ℕ → ℕ → ℝ} {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hkn : k ≤ n) (hab : ∀ j ≤ m, a m j ≤ b m j)
    (hb : ∀ j ≤ m, b m j ≤ hypergeomLift b m (m - 1) j) :
    hypergeomLift a n m k - hypergeomLift a n (m - 1) k ≤
      hypergeomLift (fun m' i ↦ b m' i - a m' i) n (m - 1) k := by
  have hm1_le : m - 1 ≤ m := by omega
  have h1 : hypergeomLift a n m k ≤ hypergeomLift b n m k := hypergeomLift_mono hmn hkn hab
  have h2 : hypergeomLift b n m k ≤ hypergeomLift b n (m - 1) k := by
    rw [← hypergeomLift_trans b hm1_le hmn hkn]
    exact hypergeomLift_mono hmn hkn hb
  rw [← hypergeomLift_sub_pointwise a b (hm1_le.trans hmn) hkn]
  exact sub_le_sub_right (h1.trans h2) _

/-- Upper bound on consecutive hypergeometric lift increments of a lower array `a` dominated at
level `m` by an upper Bernstein ladder `b`. -/
theorem hypergeomLift_sub_le_of_isUpperBernsteinLadder {a b : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (hb : IsUpperBernsteinLadder b f) {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hkn : k ≤ n)
    (hab : ∀ j ≤ m, a m j ≤ b m j) :
    hypergeomLift a n m k - hypergeomLift a n (m - 1) k ≤
      hypergeomLift (fun m' i ↦ b m' i - a m' i) n (m - 1) k :=
  hypergeomLift_sub_le_of_step hm hmn hkn hab fun j hj ↦ hb.2.1 (m - 1) m j (by omega) hj

/-- For a lower Bernstein ladder `a`, the sequence `n ↦ bernsteinCoeffPoly (a n) n x` is
monotonically nondecreasing at every `x ∈ [0, 1]`. -/
theorem IsLowerBernsteinLadder.bernsteinCoeffPoly_mono {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (ha : IsLowerBernsteinLadder a f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun n ↦ bernsteinCoeffPoly (a n) n x) := by
  intro m n hmn; dsimp only
  rw [← bernsteinCoeffPoly_hypergeomLift a hmn x]
  exact PaperLib.ProbabilityTheory.bernsteinCoeffPoly_mono hx fun k hk ↦ ha.2.1 m n k hmn hk

/-- Every degree-`n` polynomial of a lower Bernstein ladder for `f` lies below `f` on `[0, 1]`. -/
theorem IsLowerBernsteinLadder.bernsteinCoeffPoly_le {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (ha : IsLowerBernsteinLadder a f) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinCoeffPoly (a n) n x ≤ f x :=
  (ha.bernsteinCoeffPoly_mono hx).ge_of_tendsto (ha.2.2 x hx) n

/-- For an upper Bernstein ladder `b`, the sequence `n ↦ bernsteinCoeffPoly (b n) n x` is
monotonically nonincreasing at every `x ∈ [0, 1]`. -/
theorem IsUpperBernsteinLadder.bernsteinCoeffPoly_antitone {b : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (hb : IsUpperBernsteinLadder b f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (fun n ↦ bernsteinCoeffPoly (b n) n x) := by
  intro m n hmn; dsimp only
  rw [← bernsteinCoeffPoly_hypergeomLift b hmn x]
  exact PaperLib.ProbabilityTheory.bernsteinCoeffPoly_mono hx fun k hk ↦ hb.2.1 m n k hmn hk

/-- Every degree-`n` polynomial of an upper Bernstein ladder for `f` lies above `f` on `[0, 1]`. -/
theorem IsUpperBernsteinLadder.le_bernsteinCoeffPoly {b : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (hb : IsUpperBernsteinLadder b f) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f x ≤ bernsteinCoeffPoly (b n) n x :=
  (hb.bernsteinCoeffPoly_antitone hx).le_of_tendsto (hb.2.2 x hx) n

private lemma inv_mode_binomial_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    1 ≤ ((n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) *
      (_root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * _root_.Real.sqrt (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hkn_le : k ≤ n := hkn.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_rob := (PaperLib.Real.robbins_factorial_bounds hn1).1
  have hk_rob := (PaperLib.Real.robbins_factorial_bounds hk1).2
  have hnk_rob := (PaperLib.Real.robbins_factorial_bounds hnk1).2
  rw [_root_.Real.rpow_add hn_pos, _root_.Real.rpow_natCast, ← _root_.Real.sqrt_eq_rpow] at hn_rob
  rw [_root_.Real.rpow_add hk_pos, _root_.Real.rpow_natCast, ← _root_.Real.sqrt_eq_rpow] at hk_rob
  rw [_root_.Real.rpow_add hnk_pos, _root_.Real.rpow_natCast, ← _root_.Real.sqrt_eq_rpow] at hnk_rob
  have hfac_eq : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn_le
  have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn_le]; field_simp [hn_pos.ne']
  have hprod_upper : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≤
      (2 * _root_.Real.pi * _root_.Real.exp 2 * _root_.Real.exp (-(n : ℝ))) *
        ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) *
        (_root_.Real.sqrt (k : ℝ) * _root_.Real.sqrt ((n - k : ℕ) : ℝ)) := by
    refine (mul_le_mul hk_rob hnk_rob (by positivity) (by positivity)).trans_eq ?_
    calc
      (_root_.Real.sqrt (2 * _root_.Real.pi) * ((k : ℝ) ^ k * _root_.Real.sqrt (k : ℝ)) *
          _root_.Real.exp (1 - (k : ℝ))) * (_root_.Real.sqrt (2 * _root_.Real.pi) *
            (((n - k : ℕ) : ℝ) ^ (n - k) * _root_.Real.sqrt ((n - k : ℕ) : ℝ)) *
            _root_.Real.exp (1 - ((n - k : ℕ) : ℝ)))
        = _root_.Real.sqrt (2 * _root_.Real.pi) ^ 2 *
            (_root_.Real.exp (1 - (k : ℝ)) * _root_.Real.exp (1 - ((n - k : ℕ) : ℝ))) *
            ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) *
            (_root_.Real.sqrt (k : ℝ) * _root_.Real.sqrt ((n - k : ℕ) : ℝ)) := by ring
      _ = _ := by
        rw [_root_.Real.sq_sqrt (by positivity : 0 ≤ 2 * _root_.Real.pi), ← _root_.Real.exp_add,
          show 1 - (k : ℝ) + (1 - ((n - k : ℕ) : ℝ)) = 2 + -(n : ℝ) by
            rw [Nat.cast_sub hkn_le]; ring, _root_.Real.exp_add]
        ring
  have hsqrt_amgm : _root_.Real.sqrt (k : ℝ) * _root_.Real.sqrt ((n - k : ℕ) : ℝ) ≤
      (n : ℝ) / 2 := by
    rw [← _root_.Real.sqrt_mul hk_pos.le, ← _root_.Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) / 2)]
    refine _root_.Real.sqrt_le_sqrt ?_
    have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hkn_le]; ring
    nlinarith [sq_nonneg ((k : ℝ) - ((n - k : ℕ) : ℝ)), hsum]
  have hprod_upper2 : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≤
      _root_.Real.pi * _root_.Real.exp 2 * _root_.Real.exp (-(n : ℝ)) * (n : ℝ) *
        ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) :=
    (hprod_upper.trans (mul_le_mul_of_nonneg_left hsqrt_amgm (by positivity))).trans_eq (by ring)
  have hpi_id : _root_.Real.sqrt (2 * _root_.Real.pi) * _root_.Real.sqrt (_root_.Real.pi / 2) =
      _root_.Real.pi := by
    rw [← _root_.Real.sqrt_mul (by positivity : 0 ≤ 2 * _root_.Real.pi), show 2 * _root_.Real.pi *
      (_root_.Real.pi / 2) = _root_.Real.pi ^ 2 by ring, _root_.Real.sqrt_sq _root_.Real.pi_nonneg]
  have hstep1 : _root_.Real.sqrt (2 * _root_.Real.pi) * ((n : ℝ) ^ n * _root_.Real.sqrt (n : ℝ)) *
        _root_.Real.exp (-(n : ℝ)) ≤
      (n.choose k : ℝ) * (_root_.Real.pi * _root_.Real.exp 2 * _root_.Real.exp (-(n : ℝ)) *
        (n : ℝ) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
    refine hn_rob.trans ?_
    rw [← hfac_eq, mul_assoc (n.choose k : ℝ)]
    exact mul_le_mul_of_nonneg_left hprod_upper2 (Nat.cast_nonneg _)
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 (by
    positivity : 0 ≤ _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 *
      _root_.Real.sqrt (n : ℝ) / (n : ℝ) ^ n * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)))
  have hc_pos : 0 < _root_.Real.pi * _root_.Real.exp 2 * _root_.Real.exp (-(n : ℝ)) * (n : ℝ) *
      ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by positivity
  refine (le_mul_iff_one_le_left hc_pos).mp ((le_of_eq ?_).trans (hstep2.trans_eq ?_))
  · have hsq : _root_.Real.sqrt (n : ℝ) * _root_.Real.sqrt (n : ℝ) = (n : ℝ) :=
      _root_.Real.mul_self_sqrt hn_pos.le
    calc
      _root_.Real.pi * _root_.Real.exp 2 * _root_.Real.exp (-(n : ℝ)) * (n : ℝ) *
          ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))
        = (_root_.Real.sqrt (2 * _root_.Real.pi) * _root_.Real.sqrt (_root_.Real.pi / 2)) *
            _root_.Real.exp 2 * _root_.Real.exp (-(n : ℝ)) *
            (_root_.Real.sqrt (n : ℝ) * _root_.Real.sqrt (n : ℝ)) *
            (((n : ℝ) ^ n / (n : ℝ) ^ n) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
        rw [hpi_id, hsq, div_self (pow_ne_zero n hn_pos.ne'), one_mul]
      _ = _ := by ring
  · rw [h1sub, div_pow, div_pow]
    field_simp [hn_pos.ne']
    rw [mul_assoc _ ((n : ℝ) ^ k), ← pow_add, Nat.add_sub_of_le hkn_le]

/-- Robbins coefficient gap estimate: if `a n j ≤ b n j` (`j ≤ n`) and
`bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * n ^ (-ρ / 2)` uniformly on
`[0, 1]` for `n ≥ 1` and real `C, ρ : ℝ`, then `0 ≤ C` and every coefficient gap satisfies
`b n k - a n k ≤ C * √(π / 2) * exp 2 * n ^ ((1 - ρ) / 2)`. -/
theorem sub_le_of_bernsteinCoeffPoly_sub_le {a b : ℕ → ℕ → ℝ} {C ρ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hab : ∀ j ≤ n, a n j ≤ b n j)
    (hpoly : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * (n : ℝ) ^ (-ρ / 2)) :
    0 ≤ C ∧ ∀ k ≤ n, b n k - a n k ≤
      C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (n : ℝ) ^ ((1 - ρ) / 2) := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_one
  have hrpow_pos : 0 < (n : ℝ) ^ (ρ / 2) := _root_.Real.rpow_pos_of_pos hn_pos (ρ / 2)
  have hneg_rpow_pos : 0 < (n : ℝ) ^ (-ρ / 2) := _root_.Real.rpow_pos_of_pos hn_pos (-ρ / 2)
  have h0_bound := hpoly 0 ⟨le_rfl, zero_le_one⟩
  rw [bernsteinCoeffPoly_eval_zero, bernsteinCoeffPoly_eval_zero] at h0_bound
  have h0_nonneg : 0 ≤ b n 0 - a n 0 := sub_nonneg.mpr (hab 0 (Nat.zero_le n))
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right hneg_rpow_pos).mp (h0_nonneg.trans h0_bound)
  have hrpow_split : (n : ℝ) ^ ((1 - ρ) / 2) =
      _root_.Real.sqrt (n : ℝ) * ((n : ℝ) ^ (ρ / 2))⁻¹ := by
    rw [show (1 - ρ) / 2 = (1 / 2 : ℝ) + -(ρ / 2) by ring, _root_.Real.rpow_add hn_pos,
      ← _root_.Real.sqrt_eq_rpow, _root_.Real.rpow_neg hn_pos.le]
  have hrpow_neg_eq : (n : ℝ) ^ (-ρ / 2) = ((n : ℝ) ^ (ρ / 2))⁻¹ := by
    rw [show -ρ / 2 = -(ρ / 2) by ring, _root_.Real.rpow_neg hn_pos.le]
  have htriv_le : C * (n : ℝ) ^ (-ρ / 2) ≤
      C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (n : ℝ) ^ ((1 - ρ) / 2) := by
    rw [hrpow_neg_eq, hrpow_split]
    have hpi2 : (1 : ℝ) ≤ _root_.Real.sqrt (_root_.Real.pi / 2) := by
      rw [← _root_.Real.sqrt_one]
      exact _root_.Real.sqrt_le_sqrt (by linarith [_root_.Real.two_le_pi])
    have hexp2 : (1 : ℝ) ≤ _root_.Real.exp 2 := _root_.Real.one_le_exp (by norm_num)
    have hsqrt1 : 1 ≤ _root_.Real.sqrt (n : ℝ) := by simpa using _root_.Real.sqrt_le_sqrt hn_one
    have hprod : 1 ≤
        _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * _root_.Real.sqrt (n : ℝ) := by
      have : 1 ≤ _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 := by nlinarith
      nlinarith
    have hnum : C ≤ C * (_root_.Real.sqrt (_root_.Real.pi / 2) *
        _root_.Real.exp 2 * _root_.Real.sqrt (n : ℝ)) :=
      le_mul_of_one_le_right hC hprod
    exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hrpow_pos.le)).trans_eq (by ring)
  refine ⟨hC, fun k hkn ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact h0_bound.trans htriv_le
  · rcases eq_or_lt_of_le hkn with rfl | hkn_lt
    · have h1 := hpoly 1 ⟨zero_le_one, le_rfl⟩
      rw [bernsteinCoeffPoly_eval_one, bernsteinCoeffPoly_eval_one] at h1
      exact h1.trans htriv_le
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let x₀ : ℝ := (k : ℝ) / (n : ℝ)
      have hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
      have hsingle : (n.choose k : ℝ) * (b n k - a n k) * x₀ ^ k * (1 - x₀) ^ (n - k) ≤
          bernsteinCoeffPoly (b n) n x₀ - bernsteinCoeffPoly (a n) n x₀ := by
        rw [← bernsteinCoeffPoly_sub, bernsteinCoeffPoly_def]
        simp only [Pi.sub_apply]
        refine Finset.single_le_sum
          (f := fun j ↦ (n.choose j : ℝ) * (b n j - a n j) * x₀ ^ j * (1 - x₀) ^ (n - j))
          (fun j hj ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
        have hdiff_j : 0 ≤ b n j - a n j :=
          sub_nonneg.mpr (hab j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        have hx₀_1 : 0 ≤ 1 - x₀ := sub_nonneg.mpr hx₀.2
        positivity
      calc
        b n k - a n k
          ≤ (b n k - a n k) * (((n.choose k : ℝ) * x₀ ^ k * (1 - x₀) ^ (n - k)) *
              (_root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 *
                _root_.Real.sqrt (n : ℝ))) :=
          le_mul_of_one_le_right (sub_nonneg.mpr (hab k hkn)) (inv_mode_binomial_le hk1 hkn_lt)
        _ = ((n.choose k : ℝ) * (b n k - a n k) * x₀ ^ k * (1 - x₀) ^ (n - k)) *
              (_root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * _root_.Real.sqrt (n : ℝ))
                := by ring
        _ ≤ (C * (n : ℝ) ^ (-ρ / 2)) *
              (_root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * _root_.Real.sqrt (n : ℝ))
                :=
          mul_le_mul_of_nonneg_right (hsingle.trans (hpoly x₀ hx₀)) (by positivity)
        _ = _ := by rw [hrpow_neg_eq, hrpow_split]; ring

private lemma abs_taylor_quad_bound_Icc {f : ℝ → ℝ} {M : ℝ}
    (hf_diff : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (hM : ∀ z ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) z| ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |f y - f x - derivWithin f (Set.Icc (0 : ℝ) 1) x * (y - x)| ≤ M / 2 * (y - x) ^ 2 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · let J := uIcc x y
    have hJ_sub : J ⊆ Set.Icc (0 : ℝ) 1 := uIcc_subset_Icc hx hy
    have hfJ : ContDiffOn ℝ (1 + 1 : ℕ) f J := hf_diff.mono hJ_sub
    have huJ : UniqueDiffOn ℝ J := uniqueDiffOn_uIcc hxy
    have hdJ : DifferentiableOn ℝ (iteratedDerivWithin 1 f J) J :=
      hfJ.differentiableOn_iteratedDerivWithin (by norm_cast) huJ
    obtain ⟨z, hz_mem, hz_eq⟩ :=
      taylor_mean_remainder_lagrange hxy hfJ.of_succ (hdJ.mono Ioo_subset_Icc_self)
    have hderiv_x : derivWithin f J x = derivWithin f (Set.Icc (0 : ℝ) 1) x :=
      (((hf_diff.differentiableOn (by norm_num) x hx).hasDerivWithinAt).mono hJ_sub).derivWithin
        (huJ x left_mem_uIcc)
    have htaylor_eval :
        taylorWithinEval f 1 J x y = f x + derivWithin f (Set.Icc (0 : ℝ) 1) x * (y - x) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hderiv_x]
      simp [smul_eq_mul, mul_comm]
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (le_min hx.1 hy.1) hz_mem.1, lt_of_lt_of_le hz_mem.2 (max_le hx.2 hy.2)⟩
    have hz_id : iteratedDerivWithin 2 f J z = iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) z := by
      have hcJ : ContDiffAt ℝ 2 f z := hfJ.contDiffAt (Icc_mem_nhds hz_mem.1 hz_mem.2)
      rw [iteratedDerivWithin_eq_iteratedDeriv huJ hcJ (Ioo_subset_Icc_self hz_mem),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcJ
          (Ioo_subset_Icc_self hz_Ioo)]
    rw [htaylor_eval] at hz_eq
    have hsub_eq : f y - f x - derivWithin f (Set.Icc (0 : ℝ) 1) x * (y - x) =
        iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) z * (y - x) ^ 2 / 2 := by
      rw [← hz_id]
      have h2fac : ((1 + 1).factorial : ℝ) = 2 := by norm_num
      linarith [hz_eq, h2fac]
    rw [hsub_eq, abs_div, abs_mul, Nat.abs_ofNat, abs_sq]
    linarith [mul_le_mul_of_nonneg_right (hM z (Ioo_subset_Icc_self hz_Ioo)) (sq_nonneg (y - x))]

private lemma abs_hypergeomLift_succ_grid_sub_le {f : ℝ → ℝ} {M : ℝ}
    (hf_diff : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (hM : ∀ z ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) z| ≤ M)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    |hypergeomLift (fun m i ↦ f ((i : ℝ) / (m : ℝ))) (n + 1) n k -
        f ((k : ℝ) / ((n : ℝ) + 1))| ≤
      (M / 4) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrhs_nonneg : 0 ≤ (M / 4) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by linarith)))
  rw [hypergeomLift_succ_eq hk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one, Nat.zero_le, ↓reduceIte, Nat.cast_zero,
      zero_div, zero_mul, add_zero, div_self hn1_pos.ne', one_mul, sub_self, abs_zero]
    exact hrhs_nonneg
  · rcases eq_or_lt_of_le hk with rfl | hkn_lt
    · have h1 : 1 ≤ n + 1 := by omega
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, zero_add, h1, ↓reduceIte,
        Nat.add_sub_cancel, div_self hn_pos.ne', Nat.cast_add, Nat.cast_one, div_self hn1_pos.ne',
        one_mul, sub_self, abs_zero]
      exact hrhs_nonneg
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hkn_lt
      rw [ite_eq_left hkn, ite_eq_left hk1]
      let xstar : ℝ := (k : ℝ) / ((n : ℝ) + 1)
      let x1 : ℝ := (k : ℝ) / (n : ℝ)
      let x0 : ℝ := ((k - 1 : ℕ) : ℝ) / (n : ℝ)
      let w1 : ℝ := ((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)
      let w0 : ℝ := (k : ℝ) / ((n : ℝ) + 1)
      have hxstar : xstar ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hn1_pos.le,
          (div_le_one hn1_pos).mpr (by exact_mod_cast hk)⟩
      have hx1 : x1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
      have hx0 : x0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      have hw1_0 : 0 ≤ w1 := by dsimp [w1]; positivity
      have hw0_0 : 0 ≤ w0 := by dsimp [w0]; positivity
      have hw_sum : w1 + w0 = 1 := by
        dsimp [w1, w0]; rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
        field_simp [hn1_pos.ne']; ring
      have hbary : w1 * (x1 - xstar) + w0 * (x0 - xstar) = 0 := by
        dsimp [w1, w0, x1, x0, xstar]
        rw [Nat.cast_sub hk, Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one]
        field_simp [hn_pos.ne', hn1_pos.ne']; ring
      let d := derivWithin f (Set.Icc (0 : ℝ) 1) xstar
      have hdecomp : w1 * f x1 + w0 * f x0 - f xstar =
          w1 * (f x1 - f xstar - d * (x1 - xstar)) +
            w0 * (f x0 - f xstar - d * (x0 - xstar)) := by
        calc
          w1 * f x1 + w0 * f x0 - f xstar
            = w1 * f x1 + w0 * f x0 - (w1 + w0) * f xstar -
                d * (w1 * (x1 - xstar) + w0 * (x0 - xstar)) := by rw [hw_sum, hbary]; ring
          _ = w1 * (f x1 - f xstar - d * (x1 - xstar)) +
                w0 * (f x0 - f xstar - d * (x0 - xstar)) := by ring
      have hb1 := abs_taylor_quad_bound_Icc hf_diff hM hxstar hx1
      have hb0 := abs_taylor_quad_bound_Icc hf_diff hM hxstar hx0
      have hvar_le : w1 * (x1 - xstar) ^ 2 + w0 * (x0 - xstar) ^ 2 ≤
          1 / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
        have hvar : w1 * (x1 - xstar) ^ 2 + w0 * (x0 - xstar) ^ 2 =
            (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
          dsimp [w1, w0, x1, x0, xstar]
          rw [Nat.cast_sub hk, Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one]
          field_simp [hn_pos.ne', hn1_pos.ne']; ring
        rw [hvar, div_le_div_iff₀ (by positivity) (by positivity)]
        have hamgm : 4 * ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 := by
          have hsum : (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 := by
            rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; ring
          nlinarith [sq_nonneg ((k : ℝ) - ((n + 1 - k : ℕ) : ℝ)), hsum]
        have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
        nlinarith [mul_nonneg hn_pos.le (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 2),
          show 0 ≤ (n : ℝ) * ((n : ℝ) + 1) by positivity]
      change |w1 * f x1 + w0 * f x0 - f xstar| ≤ _
      rw [hdecomp]
      calc
        |w1 * (f x1 - f xstar - d * (x1 - xstar)) + w0 * (f x0 - f xstar - d * (x0 - xstar))|
          ≤ w1 * |f x1 - f xstar - d * (x1 - xstar)| +
              w0 * |f x0 - f xstar - d * (x0 - xstar)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hw1_0, abs_of_nonneg hw0_0]
        _ ≤ w1 * (M / 2 * (x1 - xstar) ^ 2) + w0 * (M / 2 * (x0 - xstar) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 hw1_0) (mul_le_mul_of_nonneg_left hb0 hw0_0)
        _ ≤ (M / 2) * (1 / (2 * (n : ℝ) * ((n : ℝ) + 1))) :=
          (show w1 * (M / 2 * (x1 - xstar) ^ 2) + w0 * (M / 2 * (x0 - xstar) ^ 2) =
            (M / 2) * (w1 * (x1 - xstar) ^ 2 + w0 * (x0 - xstar) ^ 2) by ring).trans_le
            (mul_le_mul_of_nonneg_left hvar_le (by positivity))
        _ = (M / 4) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
          field_simp [hn_pos.ne', hn1_pos.ne']; ring

private lemma hypergeomLift_ite_add (u : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (d : ℝ) {N₀ n m k : ℕ}
    (hm : N₀ ≤ m) (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift (fun m' i ↦ if N₀ ≤ m' then u m' i + c m' else d) n m k =
      hypergeomLift u n m k + c m := by
  have h1 : hypergeomLift (fun m' i ↦ if N₀ ≤ m' then u m' i + c m' else d) n m k -
      hypergeomLift u n m k = c m := by
    rw [hypergeomLift_sub_pointwise u _ hmn hkn, hypergeomLift_of_le _ hmn hkn,
      show (∑ i ∈ Finset.range (k + 1),
          ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) *
            ((if N₀ ≤ m then u m i + c m else d) - u m i)) =
        ∑ i ∈ Finset.range (k + 1),
          ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) * c m from
        Finset.sum_congr rfl fun _ _ ↦ by rw [ite_eq_left hm]; ring,
      ← Finset.sum_mul, sum_hypergeomWeight_eq_one hmn hkn, one_mul]
  linarith

private lemma hypergeomLift_ite_lt (u : ℕ → ℕ → ℝ) (d : ℝ) {N₀ n m k : ℕ}
    (hm : ¬ N₀ ≤ m) (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift (fun m' i ↦ if N₀ ≤ m' then u m' i else d) n m k = d := by
  rw [hypergeomLift_of_le _ hmn hkn,
    show (∑ i ∈ Finset.range (k + 1),
        ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) *
          (if N₀ ≤ m then u m i else d)) =
      ∑ i ∈ Finset.range (k + 1),
        ((n - m).choose (k - i) * m.choose i : ℝ) / (n.choose k : ℝ) * d from
      Finset.sum_congr rfl fun _ _ ↦ by rw [ite_eq_right hm],
    ← Finset.sum_mul, sum_hypergeomWeight_eq_one hmn hkn, one_mul]

private lemma tendsto_bernsteinCoeffPoly_grid {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ bernsteinCoeffPoly (fun k ↦ f ((k : ℝ) / (n : ℝ))) n x) atTop
      (nhds (f x)) := by
  let fI : C(unitInterval, ℝ) :=
    ⟨(Set.Icc (0 : ℝ) 1).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩
  let p : unitInterval := ⟨x, hx⟩
  refine (((continuous_eval_const p).tendsto fI).comp
    (bernsteinApproximation_uniform fI)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Function.comp_apply, bernsteinApproximation.apply]
  have hfI_eval : ∀ k : Fin (n + 1), fI (bernstein.z k) = f (((k : ℕ) : ℝ) / (n : ℝ)) :=
    fun _ ↦ rfl
  simp_rw [hfI_eval]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bernstein n k p • f ((k : ℝ) / (n : ℝ))) (n + 1),
    bernsteinCoeffPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernstein_apply, smul_eq_mul]
  change ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) * f ((k : ℝ) / (n : ℝ)) = _
  ring

/-- Nacu–Peres $C^2$ Bernstein ladder construction: every $f \in C^2([0, 1])$ taking values in
$(0, 1)$ admits a lower Bernstein ladder $a$ and an upper Bernstein ladder $b$ with
$a(n, k) \le b(n, k)$ and uniform polynomial gap $O(n^{-1})$ on $[0, 1]$. -/
theorem nacu_peres_c2_bernstein_ladder {f : ℝ → ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hf_diff : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) :
    ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ), 0 < C ∧
      IsLowerBernsteinLadder a f ∧ IsUpperBernsteinLadder b f ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * (n : ℝ)⁻¹ := by
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := hf_diff.continuousOn
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (hf_cont.inf (continuousOn_const.sub hf_cont))
  let δ : ℝ := min (f x₀) (1 - f x₀)
  have hδ_pos : 0 < δ := lt_min (hf_maps x₀ hx₀_mem).1 (sub_pos.mpr (hf_maps x₀ hx₀_mem).2)
  have hd2_cont : ContinuousOn (iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    hf_diff.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
  obtain ⟨z₀, -, hz₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hd2_cont.norm
  let M : ℝ := |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) z₀|
  have hM_bound : ∀ z ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) z| ≤ M :=
    fun z hz ↦ hz₀_max hz
  let α : ℝ := M / 4 + 1
  have hα_pos : 0 < α := by have : 0 ≤ M := abs_nonneg _; dsimp [α]; positivity
  let N₀ : ℕ := ⌊α / δ⌋₊ + 1
  have hN₀_pos : 1 ≤ N₀ := Nat.succ_pos _
  have hα_div_N₀ : α / (N₀ : ℝ) ≤ δ := by
    have hlt : α / δ < (N₀ : ℝ) := by dsimp [N₀]; push_cast; exact Nat.lt_floor_add_one (α / δ)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN₀_pos), mul_comm]; exact ((div_lt_iff₀ hδ_pos).mp hlt).le
  let a : ℕ → ℕ → ℝ := fun n k ↦ if N₀ ≤ n then f ((k : ℝ) / (n : ℝ)) - α / (n : ℝ) else 0
  let b : ℕ → ℕ → ℝ := fun n k ↦ if N₀ ≤ n then f ((k : ℝ) / (n : ℝ)) + α / (n : ℝ) else 1
  have ha_mem : ∀ n k, k ≤ n → a n k ∈ Set.Icc (0 : ℝ) 1 := by
    intro n k hkn; dsimp [a]; split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
      have hkn_mem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
      have hαn : α / (n : ℝ) ≤ δ := (div_le_div_of_nonneg_left hα_pos.le
        (Nat.cast_pos.mpr hN₀_pos) (Nat.cast_le.mpr hn)).trans hα_div_N₀
      have hf_ge : δ ≤ f ((k : ℝ) / (n : ℝ)) := (hx₀_min hkn_mem).trans (min_le_left _ _)
      exact ⟨by linarith, by linarith [(hf_maps _ hkn_mem).2, div_pos hα_pos hn_pos]⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hb_mem : ∀ n k, k ≤ n → b n k ∈ Set.Icc (0 : ℝ) 1 := by
    intro n k hkn; dsimp [b]; split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
      have hkn_mem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
      have hαn : α / (n : ℝ) ≤ δ := (div_le_div_of_nonneg_left hα_pos.le
        (Nat.cast_pos.mpr hN₀_pos) (Nat.cast_le.mpr hn)).trans hα_div_N₀
      have hf_le : δ ≤ 1 - f ((k : ℝ) / (n : ℝ)) := (hx₀_min hkn_mem).trans (min_le_right _ _)
      exact ⟨by linarith [(hf_maps _ hkn_mem).1, div_pos hα_pos hn_pos], by linarith⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hab_le : ∀ n k, k ≤ n → a n k ≤ b n k := by
    intro n k _; dsimp [a, b]; split_ifs with hn
    · linarith [div_pos hα_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn))]
    · exact zero_le_one
  have hM_le_α : M / 4 ≤ α := by dsimp [α]; linarith
  have ha_step : ∀ n k, k ≤ n + 1 → hypergeomLift a (n + 1) n k ≤ a (n + 1) k := by
    intro n k hk; by_cases hn : N₀ ≤ n
    · have hn_ge1 : 1 ≤ n := hN₀_pos.trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
      have hlift_eq : hypergeomLift a (n + 1) n k =
          hypergeomLift (fun m i ↦ f ((i : ℝ) / (m : ℝ))) (n + 1) n k - α / (n : ℝ) := by
        simpa only [a, sub_eq_add_neg] using hypergeomLift_ite_add
          (fun m i ↦ f ((i : ℝ) / (m : ℝ))) (fun m ↦ -(α / (m : ℝ))) 0 hn (Nat.le_succ n) hk
      have hgrid := (abs_le.mp (abs_hypergeomLift_succ_grid_sub_le hf_diff hM_bound hn_ge1 hk)).2
      have hstep_α : M / 4 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          α / (n : ℝ) - α / ((n : ℝ) + 1) := (mul_le_mul_of_nonneg_right hM_le_α
        (sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by linarith)))).trans_eq (by ring)
      have ha_succ : a (n + 1) k = f ((k : ℝ) / ((n : ℝ) + 1)) - α / ((n : ℝ) + 1) := by
        dsimp [a]; rw [ite_eq_left (Nat.le_succ_of_le hn), Nat.cast_add, Nat.cast_one]
      rw [hlift_eq, ha_succ]; linarith
    · rw [hypergeomLift_ite_lt _ 0 hn (Nat.le_succ n) hk]; exact (ha_mem (n + 1) k hk).1
  have hb_step : ∀ n k, k ≤ n + 1 → b (n + 1) k ≤ hypergeomLift b (n + 1) n k := by
    intro n k hk; by_cases hn : N₀ ≤ n
    · have hn_ge1 : 1 ≤ n := hN₀_pos.trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
      have hlift_eq : hypergeomLift b (n + 1) n k =
          hypergeomLift (fun m i ↦ f ((i : ℝ) / (m : ℝ))) (n + 1) n k + α / (n : ℝ) :=
        hypergeomLift_ite_add (fun m i ↦ f ((i : ℝ) / (m : ℝ))) (fun m ↦ α / (m : ℝ)) 1
          hn (Nat.le_succ n) hk
      have hgrid := (abs_le.mp (abs_hypergeomLift_succ_grid_sub_le hf_diff hM_bound hn_ge1 hk)).1
      have hstep_α : M / 4 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          α / (n : ℝ) - α / ((n : ℝ) + 1) := (mul_le_mul_of_nonneg_right hM_le_α
        (sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by linarith)))).trans_eq (by ring)
      have hb_succ : b (n + 1) k = f ((k : ℝ) / ((n : ℝ) + 1)) + α / ((n : ℝ) + 1) := by
        dsimp [b]; rw [ite_eq_left (Nat.le_succ_of_le hn), Nat.cast_add, Nat.cast_one]
      rw [hlift_eq, hb_succ]; linarith
    · rw [hypergeomLift_ite_lt _ 1 hn (Nat.le_succ n) hk]; exact (hb_mem (n + 1) k hk).2
  have hshift_zero : Tendsto (fun n : ℕ ↦ α / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha_tendsto : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ bernsteinCoeffPoly (a n) n x) atTop (nhds (f x)) := by
    intro x hx
    have hlim := (tendsto_bernsteinCoeffPoly_grid hf_cont hx).sub hshift_zero
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have ha_eq : a n = fun k : ℕ ↦ f ((k : ℝ) / (n : ℝ)) - α / (n : ℝ) := by
      ext k; dsimp [a]; rw [ite_eq_left hn]
    rw [ha_eq, bernsteinCoeffPoly_fun_sub, bernsteinCoeffPoly_const]
  have hb_tendsto : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ bernsteinCoeffPoly (b n) n x) atTop (nhds (f x)) := by
    intro x hx
    have hlim := (tendsto_bernsteinCoeffPoly_grid hf_cont hx).add hshift_zero
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hb_eq : b n = fun k : ℕ ↦ f ((k : ℝ) / (n : ℝ)) + α / (n : ℝ) := by
      ext k; dsimp [b]; rw [ite_eq_left hn]
    rw [hb_eq, bernsteinCoeffPoly_fun_add, bernsteinCoeffPoly_const]
  let C : ℝ := max (2 * α) (N₀ : ℝ)
  refine ⟨a, b, C, lt_of_lt_of_le (by positivity : 0 < 2 * α) (le_max_left _ _),
    isLowerBernsteinLadder_iff_succ.mpr ⟨ha_mem, ha_step, ha_tendsto⟩,
    isUpperBernsteinLadder_iff_succ.mpr ⟨hb_mem, hb_step, hb_tendsto⟩,
    hab_le, fun n hn x _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← bernsteinCoeffPoly_sub]
  by_cases hn_ge : N₀ ≤ n
  · have hdiff_eq : b n - a n = fun _ ↦ 2 * α * (n : ℝ)⁻¹ := by
      ext k; simp only [Pi.sub_apply, b, a, ite_eq_left hn_ge]; rw [div_eq_mul_inv]; ring
    rw [hdiff_eq, bernsteinCoeffPoly_const]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hn_pos.le)
  · have hdiff_eq : b n - a n = fun _ ↦ (1 : ℝ) := by
      ext k; simp [Pi.sub_apply, b, a, ite_eq_right hn_ge]
    rw [hdiff_eq, bernsteinCoeffPoly_const]
    calc
      (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
      _ ≤ (N₀ : ℝ) * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_not_ge hn_ge))
          (inv_nonneg.mpr hn_pos.le)
      _ ≤ C * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hn_pos.le)

/-- Randomizing an integrable unbiased estimator `Y` taking values almost surely in `[0, 1]` via an
independent `Uniform[0, 1]` variable `U` produces an exact `bernoulliMeasure 1 0 p` random
variable `if U ω ≤ Y ω then 1 else 0`. -/
theorem hasLaw_bernoulli_of_unbiased_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {Y U : Ω → ℝ} {p : unitInterval}
    (hY_int : MeasureTheory.Integrable Y P)
    (hY_mean : ∫ ω, Y ω ∂P = (p : ℝ))
    (hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1)
    (hU_law : HasLaw U (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)) P)
    (hUY_indep : IndepFun U Y P) :
    HasLaw (fun ω ↦ if U ω ≤ Y ω then (1 : ℕ) else 0) (bernoulliMeasure (1 : ℕ) 0 p) P := by
  let μU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μY : Measure ℝ := P.map Y
  have hU_ae : AEMeasurable U P := hU_law.aemeasurable
  have hY_ae : AEMeasurable Y P := hY_int.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure μU := hU_law.isProbabilityMeasure_iff.mp ‹_›
  have : IsProbabilityMeasure μY := (hasLaw_map hY_ae).isProbabilityMeasure_iff.mp ‹_›
  let E : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hE_meas : MeasurableSet E := (isClosed_le continuous_fst continuous_snd).measurableSet
  let A : Set Ω := (fun ω ↦ (U ω, Y ω)) ⁻¹' E
  have hA_null : NullMeasurableSet A P :=
    (hU_ae.prodMk hY_ae).nullMeasurable hE_meas
  have hprod_map : P.map (fun ω ↦ (U ω, Y ω)) = μU.prod μY := by
    rw [hUY_indep.map_prod_eq_prod_map_map hU_ae hY_ae, hU_law.map_eq]
  have hPA : P A = ENNReal.ofReal (p : ℝ) := by
    rw [← Measure.map_apply_of_aemeasurable (hU_ae.prodMk hY_ae) hE_meas, hprod_map,
      Measure.prod_apply_symm hE_meas]
    have hY_Icc_map : ∀ᵐ y ∂μY, y ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff hY_ae measurableSet_Icc).mpr hY_mem
    have hslice : (fun y : ℝ ↦ μU ((fun u ↦ (u, y)) ⁻¹' E)) =ᵐ[μY] fun y ↦ ENNReal.ofReal y := by
      filter_upwards [hY_Icc_map] with y hy
      have hset : ((fun u ↦ (u, y)) ⁻¹' E) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) y := by
        ext u
        simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨huy, hu0, _⟩ ↦ ⟨hu0, huy⟩, fun ⟨hu0, huy⟩ ↦ ⟨huy, hu0, huy.trans hy.2⟩⟩
      dsimp [μU]
      rw [Measure.restrict_apply (hE_meas.preimage (by fun_prop : Measurable fun u : ℝ ↦ (u, y))),
        hset, _root_.Real.volume_Icc, sub_zero]
    rw [lintegral_congr_ae hslice,
      lintegral_map' (ENNReal.measurable_ofReal.aemeasurable) hY_ae,
      ← ofReal_integral_eq_lintegral_ofReal hY_int (hY_mem.mono fun _ hω ↦ hω.1), hY_mean]
  have hp_eq : (⟨P.real A, by simp⟩ : unitInterval) = p := by
    ext; rw [Subtype.coe_mk, measureReal_def, hPA, ENNReal.toReal_ofReal p.2.1]
  have hind := hasLaw_indicator_bernoulliMeasure (P := P) (1 : ℕ) hA_null
  rw [hp_eq] at hind
  refine hind.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [A, E, Set.indicator_apply]

end PaperLib.ProbabilityTheory
