module

public import PaperLib.Topology.MetricSpace.FuzzyMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic

/-!
# M-Convergence, Completeness, and Fuzzy Contraction Fixed-Point Theorems

This module develops M-convergence, M-Cauchy sequences, and M-completeness in George–Veeramani
fuzzy metric spaces, proves equivalence with metric convergence and completeness under
`ofMetricFun`, establishes the Grabiec–George–Veeramani fixed-point theorem for idempotent
(equivalently Gödel) t-norms, bridges Grabiec and Gregori–Sapena contractions on metric spaces to
`ContractingWith`, and separates `HasAsymptoticOne` via `discreteThresholdFun`:

1. **M-convergence, M-Cauchy sequences, and M-completeness**: `PaperLib.FuzzyMetric.Tendsto`,
   `PaperLib.FuzzyMetric.IsCauchySeq`, `PaperLib.FuzzyMetric.IsComplete`, `Tendsto.comp_tendsto`,
   and (under `PaperLib.TNorm.IsContinuous`) `IsFuzzyMetricSpace.tendsto_unique` and
   `isCauchySeq_of_tendsto`.
2. **Induced-metric and discrete completeness**: `tendsto_ofMetricFun_iff`,
   `isCauchySeq_ofMetricFun_iff`, `isComplete_ofMetricFun_iff`, `isComplete_discreteThresholdFun`.
3. **Grabiec contractions and fixed-point theorem**: `IsGrabiecContractionWith`,
   `IsGrabiecContraction`, iterate bounds, fixed-point uniqueness, M-Cauchyness of Picard orbits,
   and `IsFuzzyMetricSpace.existsUnique_fixedPoint_grabiec` / `_grabiec_godel`.
4. **Gregori–Sapena contractions and Banach bridge**: `IsGregoriSapenaContractionWith`,
   `IsGregoriSapenaContraction`, `ofMetricFun` and `ContractingWith` equivalences, and
   `existsUnique_fixedPoint_gregoriSapena_ofMetric`.
5. **Sharpness counterexample**: `isGrabiecContractionWith_discreteThreshold_not` and
   `not_exists_fixedPoint_discreteThreshold_not`.

## Main declarations

- `PaperLib.FuzzyMetric.Tendsto`, `PaperLib.FuzzyMetric.IsCauchySeq`,
  `PaperLib.FuzzyMetric.IsComplete`, `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.tendsto_const`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.tendsto_unique`,
  `PaperLib.FuzzyMetric.Tendsto.comp_tendsto`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.isCauchySeq_of_tendsto`,
  `PaperLib.FuzzyMetric.tendsto_ofMetricFun_iff`,
  `PaperLib.FuzzyMetric.isCauchySeq_ofMetricFun_iff`,
  `PaperLib.FuzzyMetric.isComplete_ofMetricFun_iff`,
  `PaperLib.FuzzyMetric.isComplete_discreteThresholdFun`.
- `PaperLib.FuzzyMetric.IsGrabiecContractionWith`, `PaperLib.FuzzyMetric.IsGrabiecContraction`,
  `PaperLib.FuzzyMetric.IsGrabiecContractionWith.iterate_le`, `eq_of_isFixedPt`,
  `cauchySeq_iterate`, `cauchySeq_iterate_of_godel`,
  `IsFuzzyMetricSpace.existsUnique_fixedPoint_grabiec`,
  `IsFuzzyMetricSpace.existsUnique_fixedPoint_grabiec_godel`.
- `PaperLib.FuzzyMetric.IsGregoriSapenaContractionWith`,
  `PaperLib.FuzzyMetric.IsGregoriSapenaContraction`,
  `PaperLib.FuzzyMetric.isGregoriSapenaContractionWith_ofMetricFun_iff`,
  `PaperLib.FuzzyMetric.isGrabiecContractionWith_ofMetricFun_iff`,
  `PaperLib.FuzzyMetric.existsUnique_fixedPoint_gregoriSapena_ofMetric`,
  `PaperLib.FuzzyMetric.isGrabiecContractionWith_discreteThreshold_not`,
  `PaperLib.FuzzyMetric.not_exists_fixedPoint_discreteThreshold_not`.

## References

- A. George and P. Veeramani, *On some results in fuzzy metric spaces*, Fuzzy Sets and Systems 64
  (1994), 395–399, DOI: 10.1016/0165-0114(94)90162-7.
- M. Grabiec, *Fixed points in fuzzy metric spaces*, Fuzzy Sets and Systems 27 (1988), 385–389,
  DOI: 10.1016/0165-0114(88)90064-4.
- V. Gregori and A. Sapena, *On fixed-point theorems in fuzzy metric spaces*, Fuzzy Sets and
  Systems 125 (2002), 245–252, DOI: 10.1016/S0165-0114(00)00088-9.
- R. Vasuki and P. Veeramani, *Fixed point theorems and Cauchy sequences in fuzzy metric spaces*,
  Fuzzy Sets and Systems 135 (2003), 415–417, DOI: 10.1016/S0165-0114(02)00132-X.
- O. Hadžić and E. Pap, *Fixed Point Theory in Probabilistic Metric Spaces*, Kluwer Academic
  Publishers, Dordrecht, 2001, DOI: 10.1007/978-94-017-1560-7.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  1990, DOI: 10.1017/CBO9780511526152.
-/

public section

namespace PaperLib.FuzzyMetric

/-! ### M-Convergence, M-Cauchy Sequences, and M-Completeness -/

section ConvergenceAndCompleteness

variable {X : Type*}

/-- A sequence $u : \mathbb{N} \to X$ M-converges to $x \in X$ with respect to $M$ if
$\lim_{n \to \infty} M(u_n, x, t) = 1$ for every $t > 0$. -/
@[expose]
def Tendsto (M : X → X → ℝ → unitInterval) (u : ℕ → X) (x : X) : Prop :=
  ∀ t : ℝ, 0 < t → Filter.Tendsto (fun n : ℕ ↦ (M (u n) x t : ℝ)) Filter.atTop (nhds 1)

/-- Definitional unfolding of `PaperLib.FuzzyMetric.Tendsto`. -/
lemma tendsto_def (M : X → X → ℝ → unitInterval) (u : ℕ → X) (x : X) : Tendsto M u x =
    (∀ t : ℝ, 0 < t →
      Filter.Tendsto (fun n : ℕ ↦ (M (u n) x t : ℝ)) Filter.atTop (nhds 1)) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.Tendsto`. -/
@[grind =]
lemma tendsto_iff {M : X → X → ℝ → unitInterval} {u : ℕ → X} {x : X} : Tendsto M u x ↔
    ∀ t : ℝ, 0 < t →
      Filter.Tendsto (fun n : ℕ ↦ (M (u n) x t : ℝ)) Filter.atTop (nhds 1) := Iff.rfl

/-- A sequence $u : \mathbb{N} \to X$ is M-Cauchy with respect to $M$ if for every $t > 0$ and
every $\varepsilon > 0$, there is $N \in \mathbb{N}$ with $1 - \varepsilon < M(u_m, u_n, t)$ for
all $m, n \ge N$. -/
@[expose]
def IsCauchySeq (M : X → X → ℝ → unitInterval) (u : ℕ → X) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n → 1 - ε < (M (u m) (u n) t : ℝ)

/-- Definitional unfolding of `PaperLib.FuzzyMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (M : X → X → ℝ → unitInterval) (u : ℕ → X) : IsCauchySeq M u =
    (∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n → 1 - ε < (M (u m) (u n) t : ℝ)) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {M : X → X → ℝ → unitInterval} {u : ℕ → X} : IsCauchySeq M u ↔
    ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n → 1 - ε < (M (u m) (u n) t : ℝ) := Iff.rfl

/-- A fuzzy metric function $M$ is M-complete if every M-Cauchy sequence M-converges in $X$. -/
@[expose]
def IsComplete (M : X → X → ℝ → unitInterval) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq M u → ∃ x : X, Tendsto M u x

/-- Definitional unfolding of `PaperLib.FuzzyMetric.IsComplete`. -/
lemma isComplete_def (M : X → X → ℝ → unitInterval) :
    IsComplete M = (∀ u : ℕ → X, IsCauchySeq M u → ∃ x : X, Tendsto M u x) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {M : X → X → ℝ → unitInterval} :
    IsComplete M ↔ ∀ u : ℕ → X, IsCauchySeq M u → ∃ x : X, Tendsto M u x := Iff.rfl

/-- Any constant sequence $n \mapsto x$ M-converges to $x$. -/
theorem IsFuzzyMetricSpace.tendsto_const {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x : X) : Tendsto M (fun _ ↦ x) x := fun t ht ↦ by
  simp only [hM.self_of_pos x ht]; exact tendsto_const_nhds

/-- Subsequences of an M-convergent sequence M-converge to the same limit. -/
theorem Tendsto.comp_tendsto {M : X → X → ℝ → unitInterval} {u : ℕ → X} {x : X} {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) (hu : Tendsto M u x) :
    Tendsto M (u ∘ φ) x := fun t ht ↦ (hu t ht).comp hφ

private lemma tendsto_tNorm_one {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) :
    Filter.Tendsto (fun p : unitInterval × unitInterval ↦ (T p.1 p.2 : ℝ))
      (nhds ((1 : unitInterval), (1 : unitInterval))) (nhds 1) := by
  have h1 : ((T 1 1 : unitInterval) : ℝ) = 1 := by simp [T.one_left]
  simpa [Function.comp_def, h1] using
    (continuous_subtype_val.comp hT).tendsto ((1 : unitInterval), (1 : unitInterval))

/-- Limits of M-convergent sequences in a fuzzy metric space with a continuous t-norm are unique. -/
theorem IsFuzzyMetricSpace.tendsto_unique {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (hT : PaperLib.TNorm.IsContinuous T) {u : ℕ → X} {x y : X}
    (hx : Tendsto M u x) (hy : Tendsto M u y) : x = y := by
  refine hM.eq_one_iff.mp fun t ht ↦ ?_
  have ht2 : 0 < t / 2 := half_pos ht
  have hTlim := (tendsto_tNorm_one hT).comp
    ((tendsto_subtype_rng.mpr (hx (t / 2) ht2)).prodMk_nhds
      (tendsto_subtype_rng.mpr (hy (t / 2) ht2)))
  have hle : ∀ n : ℕ, (T (M (u n) x (t / 2)) (M (u n) y (t / 2)) : ℝ) ≤ (M x y t : ℝ) := fun n ↦ by
    have htri := hM.triangle x (u n) y ht2 ht2
    rw [add_halves, hM.symm x (u n) (t / 2)] at htri; exact htri
  exact Subtype.ext (le_antisymm (unitInterval.le_one _)
    (le_of_tendsto_of_tendsto hTlim tendsto_const_nhds (Filter.Eventually.of_forall hle)))

/-- Every M-convergent sequence in a fuzzy metric space with a continuous t-norm is M-Cauchy. -/
theorem IsFuzzyMetricSpace.isCauchySeq_of_tendsto {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (hT : PaperLib.TNorm.IsContinuous T) {u : ℕ → X} {x : X}
    (hu : Tendsto M u x) : IsCauchySeq M u := by
  intro t ht ε hε; have ht2 : 0 < t / 2 := half_pos ht
  have hmem : ∀ᶠ p : unitInterval × unitInterval in nhds ((1 : unitInterval), (1 : unitInterval)),
      1 - ε < (T p.1 p.2 : ℝ) :=
    (tendsto_tNorm_one hT).eventually (Ioi_mem_nhds (sub_lt_self 1 hε))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hmem
  rcases hmem with ⟨p, hp, q, hq, hpq⟩
  have hu1 : Filter.Tendsto (fun n : ℕ ↦ M (u n) x (t / 2)) Filter.atTop (nhds 1) :=
    tendsto_subtype_rng.mpr (hu (t / 2) ht2)
  rcases Filter.eventually_atTop.mp ((hu1.eventually hp).and (hu1.eventually hq)) with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htri : T (M (u m) x (t / 2)) (M (u n) x (t / 2)) ≤ M (u m) (u n) t := by
    have h := hM.triangle (u m) x (u n) ht2 ht2
    rwa [add_halves, hM.symm x (u n) (t / 2)] at h
  exact (hpq (hN m hm).1 (hN n hn).2).trans_le htri

end ConvergenceAndCompleteness

/-! ### Standard Metric-Induced and Discrete-Threshold Equivalences -/

section InducedAndDiscrete

variable {X : Type*}

/-- M-convergence in `ofMetricFun` coincides with metric convergence. -/
theorem tendsto_ofMetricFun_iff [PseudoMetricSpace X] {u : ℕ → X} {x : X} :
    Tendsto (ofMetricFun (X := X)) u x ↔ Filter.Tendsto u Filter.atTop (nhds x) := by
  constructor
  · intro h
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (ofMetricFun (u n) x 1 : ℝ) - 1)
        Filter.atTop (nhds (1 / 1 - 1)) :=
      (tendsto_const_nhds.div (h 1 zero_lt_one) one_ne_zero).sub tendsto_const_nhds
    have heq : (fun n : ℕ ↦ 1 / (ofMetricFun (u n) x 1 : ℝ) - 1) = fun n ↦ dist (u n) x := by
      ext n; rw [ofMetricFun_of_pos _ _ zero_lt_one]
      have hpos : (0 : ℝ) < 1 + dist (u n) x := add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg
      field_simp [hpos.ne']; ring
    rw [heq, div_one, sub_self] at hinv; exact tendsto_iff_dist_tendsto_zero.mpr hinv
  · intro h t ht
    have hdiv := (tendsto_const_nhds (x := t)).div
      ((tendsto_const_nhds (x := t)).add (tendsto_iff_dist_tendsto_zero.mp h))
      (by linarith : t + 0 ≠ 0)
    rw [add_zero, div_self ht.ne'] at hdiv
    exact hdiv.congr fun n ↦ (ofMetricFun_of_pos (u n) x ht).symm

/-- M-Cauchy sequences in `ofMetricFun` coincide with metric Cauchy sequences. -/
theorem isCauchySeq_ofMetricFun_iff [PseudoMetricSpace X] {u : ℕ → X} :
    IsCauchySeq (ofMetricFun (X := X)) u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff]; constructor
  · intro h ε hε; have hε1 : 0 < 1 + ε := by linarith
    rcases h 1 zero_lt_one (ε / (1 + ε)) (div_pos hε hε1) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn; rw [ofMetricFun_of_pos _ _ zero_lt_one] at hlt
    have hsub : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp; ring
    rw [hsub, div_lt_div_iff₀ hε1 (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg)] at hlt
    linarith
  · intro h t ht ε hε; by_cases hε1 : 1 ≤ ε
    · refine ⟨0, fun m _ n _ ↦ ?_⟩; rw [ofMetricFun_of_pos _ _ ht]
      have hpos : 0 < t / (t + dist (u m) (u n)) :=
        div_pos ht (add_pos_of_pos_of_nonneg ht dist_nonneg)
      linarith
    · have h1ε : 0 < 1 - ε := sub_pos.mpr (lt_of_not_ge hε1)
      rcases h (ε * t / (1 - ε)) (div_pos (mul_pos hε ht) h1ε) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd := (lt_div_iff₀ h1ε).mp (hN m hm n hn)
      rw [ofMetricFun_of_pos _ _ ht, lt_div_iff₀ (add_pos_of_pos_of_nonneg ht dist_nonneg)]
      nlinarith

/-- M-completeness of `ofMetricFun` is equivalent to `CompleteSpace X`. -/
theorem isComplete_ofMetricFun_iff [PseudoMetricSpace X] :
    IsComplete (ofMetricFun (X := X)) ↔ CompleteSpace X := by
  constructor
  · intro h; refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    rcases h u (isCauchySeq_ofMetricFun_iff.mpr hu) with ⟨x, hx⟩
    exact ⟨x, tendsto_ofMetricFun_iff.mp hx⟩
  · intro h u hu
    rcases cauchySeq_tendsto_of_complete (isCauchySeq_ofMetricFun_iff.mp hu) with ⟨x, hx⟩
    exact ⟨x, tendsto_ofMetricFun_iff.mpr hx⟩

/-- For any type $X$ with decidable equality, `discreteThresholdFun X` is M-complete. -/
theorem isComplete_discreteThresholdFun {X : Type*} [DecidableEq X] :
    IsComplete (discreteThresholdFun X) := by
  intro u hu; rcases hu 1 zero_lt_one (1 / 4) (by norm_num) with ⟨N, hN⟩
  have hconst : ∀ n : ℕ, N ≤ n → u n = u N := fun n hn ↦ by
    by_contra hne; have hlt := hN n hn N le_rfl
    rw [coe_discreteThresholdFun_of_pos_of_ne zero_lt_one hne] at hlt; norm_num at hlt
  refine ⟨u N, fun t ht ↦ Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := (1 : ℝ)))⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [hconst n hn, discreteThresholdFun_self_of_pos (u N) ht]; rfl

end InducedAndDiscrete

/-! ### Grabiec Contractions and Fixed-Point Theorem -/

section Grabiec

variable {X : Type*}

/-- A self-map $f : X \to X$ is a Grabiec contraction with constant $k \in (0, 1)$ with respect to
$M$ if $M(x, y, t) \le M(f(x), f(y), k t)$ for all $x, y \in X$ and $t > 0$. -/
@[expose]
def IsGrabiecContractionWith (M : X → X → ℝ → unitInterval) (k : ℝ) (f : X → X) : Prop :=
  0 < k ∧ k < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → M x y t ≤ M (f x) (f y) (k * t)

/-- Definitional unfolding of `PaperLib.FuzzyMetric.IsGrabiecContractionWith`. -/
lemma isGrabiecContractionWith_def (M : X → X → ℝ → unitInterval) (k : ℝ) (f : X → X) :
    IsGrabiecContractionWith M k f =
      (0 < k ∧ k < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → M x y t ≤ M (f x) (f y) (k * t)) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.IsGrabiecContractionWith`. -/
@[grind =]
lemma isGrabiecContractionWith_iff {M : X → X → ℝ → unitInterval} {k : ℝ} {f : X → X} :
    IsGrabiecContractionWith M k f ↔
      0 < k ∧ k < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → M x y t ≤ M (f x) (f y) (k * t) := Iff.rfl

/-- A self-map $f : X \to X$ is a Grabiec contraction with respect to $M$ if it is a Grabiec
contraction with some constant $k \in (0, 1)$. -/
@[expose]
def IsGrabiecContraction (M : X → X → ℝ → unitInterval) (f : X → X) : Prop :=
  ∃ k : ℝ, IsGrabiecContractionWith M k f

/-- Definitional unfolding of `PaperLib.FuzzyMetric.IsGrabiecContraction`. -/
lemma isGrabiecContraction_def (M : X → X → ℝ → unitInterval) (f : X → X) :
    IsGrabiecContraction M f = (∃ k : ℝ, IsGrabiecContractionWith M k f) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.IsGrabiecContraction`. -/
@[grind =]
lemma isGrabiecContraction_iff {M : X → X → ℝ → unitInterval} {f : X → X} :
    IsGrabiecContraction M f ↔ ∃ k : ℝ, IsGrabiecContractionWith M k f := Iff.rfl

/-- Iterated Grabiec contraction bound: $M(x, y, t) \le M(f^n(x), f^n(y), k^n t)$ for all
$n \in \mathbb{N}$ and $t > 0$. -/
theorem IsGrabiecContractionWith.iterate_le {M : X → X → ℝ → unitInterval} {k : ℝ} {f : X → X}
    (hf : IsGrabiecContractionWith M k f) (n : ℕ) (x y : X) {t : ℝ} (ht : 0 < t) :
    M x y t ≤ M (f^[n] x) (f^[n] y) (k ^ n * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hkn : 0 < k ^ n * t := mul_pos (pow_pos hf.1 n) ht
    calc
      M x y t ≤ M (f^[n] x) (f^[n] y) (k ^ n * t) := ih
      _ ≤ M (f (f^[n] x)) (f (f^[n] y)) (k * (k ^ n * t)) := hf.2.2 _ _ _ hkn
      _ = M (f^[n + 1] x) (f^[n + 1] y) (k ^ (n + 1) * t) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]

private lemma tendsto_div_pow_atTop {k t : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 0 < t) :
    Filter.Tendsto (fun n : ℕ ↦ t / k ^ n) Filter.atTop Filter.atTop := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ k ^ n) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hk0.le hk1,
        Filter.Eventually.of_forall fun n ↦ pow_pos hk0 n⟩
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hpow).const_mul_atTop ht

/-- Under `IsFuzzyMetricSpace M T` and `HasAsymptoticOne M`, any Grabiec contraction has at most
one fixed point. -/
theorem IsGrabiecContractionWith.eq_of_isFixedPt {M : X → X → ℝ → unitInterval} {T : TNorm}
    {k : ℝ} {f : X → X} (hf : IsGrabiecContractionWith M k f)
    (hM : IsFuzzyMetricSpace M T) (hAsymp : HasAsymptoticOne M) {x y : X}
    (hx : f x = x) (hy : f y = y) : x = y := by
  refine hM.eq_one_iff.mp fun t ht ↦ ?_
  have hle : ∀ n : ℕ, (M x y (t / k ^ n) : ℝ) ≤ (M x y t : ℝ) := fun n ↦ by
    have hit := hf.iterate_le n x y (div_pos ht (pow_pos hf.1 n))
    rw [Function.IsFixedPt.iterate hx n, Function.IsFixedPt.iterate hy n,
      mul_div_cancel₀ _ (pow_pos hf.1 n).ne'] at hit
    exact hit
  have hlim := (hAsymp x y).comp (tendsto_div_pow_atTop hf.1 hf.2.1 ht)
  exact Subtype.ext (le_antisymm (unitInterval.le_one _)
    (le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Filter.Eventually.of_forall hle)))

private lemma triangle_chain {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (hIdem : ∀ a : unitInterval, T a a = a)
    (y : ℕ → X) (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (c : unitInterval)
    (hc : ∀ i, c ≤ M (y i) (y (i + 1)) (s i)) :
    ∀ m : ℕ, c ≤ M (y 0) (y (m + 1)) (∑ i ∈ Finset.range (m + 1), s i)
  | 0 => by simpa using hc 0
  | m + 1 => by
    have ih := triangle_chain hM hIdem y s hs c hc m
    have hS : 0 < ∑ i ∈ Finset.range (m + 1), s i :=
      Finset.sum_pos (fun i _ ↦ hs i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    rw [Finset.sum_range_succ]
    calc
      c = T c c := (hIdem c).symm
      _ ≤ T (M (y 0) (y (m + 1)) (∑ i ∈ Finset.range (m + 1), s i))
            (M (y (m + 1)) (y (m + 2)) (s (m + 1))) := T.mono ih (hc (m + 1))
      _ ≤ M (y 0) (y (m + 2)) ((∑ i ∈ Finset.range (m + 1), s i) + s (m + 1)) :=
        hM.triangle _ _ _ hS (hs (m + 1))

/-- Every idempotent triangular norm equals the Gödel t-norm `TNorm.godel`. -/
lemma tNorm_eq_godel_of_idem {T : TNorm} (hIdem : ∀ a : unitInterval, T a a = a) :
    T = TNorm.godel := by
  ext a b
  refine le_antisymm (T.le_min a b) ?_
  calc
    TNorm.godel a b = min a b := rfl
    _ = T (min a b) (min a b) := (hIdem _).symm
    _ ≤ T a b := T.mono (min_le_left a b) (min_le_right a b)

/-- Under `IsFuzzyMetricSpace M T` with an idempotent t-norm `T` and `HasAsymptoticOne M`, the
Picard iterate sequence $n \mapsto f^n(x_0)$ of any Grabiec contraction is M-Cauchy. -/
theorem IsGrabiecContractionWith.cauchySeq_iterate {M : X → X → ℝ → unitInterval} {T : TNorm}
    {k : ℝ} {f : X → X} (hf : IsGrabiecContractionWith M k f)
    (hM : IsFuzzyMetricSpace M T) (hIdem : ∀ a : unitInterval, T a a = a)
    (hAsymp : HasAsymptoticOne M) (x₀ : X) :
    IsCauchySeq M (fun n ↦ f^[n] x₀) := by
  intro t ht ε hε
  have h1k : 0 < 1 - k := sub_pos.mpr hf.2.1
  have hstep : ∀ n p : ℕ, M x₀ (f x₀) ((1 - k) * t / k ^ n) ≤ M (f^[n] x₀) (f^[n + p] x₀) t := by
    intro n p; cases p with
    | zero => rw [add_zero, hM.self_of_pos (f^[n] x₀) ht]; exact unitInterval.le_one _
    | succ m =>
      have hkn : 0 < (1 - k) * t / k ^ n := div_pos (mul_pos h1k ht) (pow_pos hf.1 n)
      have hchain := triangle_chain hM hIdem (fun i ↦ f^[n + i] x₀)
        (fun i ↦ (1 - k) * k ^ i * t) (fun i ↦ mul_pos (mul_pos h1k (pow_pos hf.1 i)) ht)
        (M x₀ (f x₀) ((1 - k) * t / k ^ n)) (fun i ↦ ?_) m
      · have hsum : ∑ i ∈ Finset.range (m + 1), (1 - k) * k ^ i * t =
            t * (1 - k ^ (m + 1)) := by
          rw [← geom_sum_mul_neg k (m + 1), Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hpos_sum : 0 < ∑ i ∈ Finset.range (m + 1), (1 - k) * k ^ i * t :=
          hsum ▸ mul_pos ht (sub_pos.mpr (pow_lt_one₀ hf.1.le hf.2.1 (Nat.succ_ne_zero m)))
        have hle_t : ∑ i ∈ Finset.range (m + 1), (1 - k) * k ^ i * t ≤ t := by
          rw [hsum]; have hpow0 : 0 ≤ k ^ (m + 1) := (pow_pos hf.1 (m + 1)).le; nlinarith
        exact hchain.trans (hM.monotoneOn_time _ _ hpos_sum hle_t)
      · have hit := hf.iterate_le (n + i) x₀ (f x₀) hkn
        have htime : k ^ (n + i) * ((1 - k) * t / k ^ n) = (1 - k) * k ^ i * t := by
          rw [pow_add]; field_simp [(pow_pos hf.1 n).ne']
        rwa [htime, ← Function.iterate_succ_apply f (n + i) x₀] at hit
  have hlim := (hAsymp x₀ (f x₀)).comp (tendsto_div_pow_atTop hf.1 hf.2.1 (mul_pos h1k ht))
  rcases Filter.eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (sub_lt_self 1 hε))) with
    ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmin : ∀ a b : ℕ, N ≤ a → a ≤ b → 1 - ε < (M (f^[a] x₀) (f^[b] x₀) t : ℝ) := by
    intro a b ha hab
    have hmono := hM.monotoneOn_time x₀ (f x₀) (div_pos (mul_pos h1k ht) (pow_pos hf.1 N))
      (div_le_div_of_nonneg_left (mul_pos h1k ht).le (pow_pos hf.1 a)
        (pow_le_pow_of_le_one hf.1.le hf.2.1.le ha))
    have hbound := hmono.trans (hstep a (b - a))
    rw [Nat.add_sub_cancel' hab] at hbound; exact (hN N le_rfl).trans_le hbound
  rcases le_total m n with hmn | hnm
  · exact hmin m n hm hmn
  · rw [hM.symm (f^[m] x₀) (f^[n] x₀) t]; exact hmin n m hn hnm

/-- Specialization of `IsGrabiecContractionWith.cauchySeq_iterate` to `TNorm.godel`. -/
theorem IsGrabiecContractionWith.cauchySeq_iterate_of_godel {M : X → X → ℝ → unitInterval}
    {k : ℝ} {f : X → X} (hf : IsGrabiecContractionWith M k f)
    (hM : IsFuzzyMetricSpace M TNorm.godel) (hAsymp : HasAsymptoticOne M) (x₀ : X) :
    IsCauchySeq M (fun n ↦ f^[n] x₀) :=
  hf.cauchySeq_iterate hM (fun _ ↦ min_self _) hAsymp x₀

/-- Grabiec–George–Veeramani fixed-point theorem for idempotent t-norms: on a nonempty M-complete
fuzzy metric space $(X, M, T)$ satisfying `HasAsymptoticOne M` with an idempotent t-norm $T$,
every Grabiec contraction admits a unique fixed point $x$, and every orbit $n \mapsto f^n(x_0)$
M-converges to $x$. -/
theorem IsFuzzyMetricSpace.existsUnique_fixedPoint_grabiec [Nonempty X]
    {M : X → X → ℝ → unitInterval} {T : TNorm} (hM : IsFuzzyMetricSpace M T)
    (hIdem : ∀ a : unitInterval, T a a = a) (hAsymp : HasAsymptoticOne M)
    (hComp : IsComplete M) {f : X → X} (hf : IsGrabiecContraction M f) :
    ∃ x : X, f x = x ∧ (∀ y : X, f y = y → y = x) ∧
      ∀ x₀ : X, Tendsto M (fun n ↦ f^[n] x₀) x := by
  rcases hf with ⟨k, hkf⟩; obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases hComp _ (hkf.cauchySeq_iterate hM hIdem hAsymp x₀) with ⟨x, hx⟩
  have hTgodel : T = TNorm.godel := tNorm_eq_godel_of_idem hIdem
  have hfx : f x = x := by
    symm; refine hM.eq_one_iff.mp fun t ht ↦ ?_
    have ht2 : 0 < t / 2 := half_pos ht
    have htk : 0 < t / (2 * k) := div_pos ht (mul_pos two_pos hkf.1)
    have hmin : Filter.Tendsto (fun n : ℕ ↦
        min (M (f^[n + 1] x₀) x (t / 2) : ℝ) (M (f^[n] x₀) x (t / (2 * k)) : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using ((hx (t / 2) ht2).comp (Filter.tendsto_add_atTop_nat 1)).min (hx _ htk)
    have hle : ∀ n : ℕ,
        min (M (f^[n + 1] x₀) x (t / 2) : ℝ) (M (f^[n] x₀) x (t / (2 * k)) : ℝ) ≤
          (M x (f x) t : ℝ) := fun n ↦ by
      have htri := hM.triangle x (f^[n + 1] x₀) (f x) ht2 ht2
      rw [hTgodel, TNorm.godel_apply, add_halves, hM.symm x (f^[n + 1] x₀) (t / 2)] at htri
      have hcon : M (f^[n] x₀) x (t / (2 * k)) ≤ M (f^[n + 1] x₀) (f x) (t / 2) := by
        have hc := hkf.2.2 (f^[n] x₀) x (t / (2 * k)) htk
        have hkt : k * (t / (2 * k)) = t / 2 := by field_simp [hkf.1.ne']
        rwa [hkt, ← Function.iterate_succ_apply' f n x₀] at hc
      exact (min_le_min le_rfl hcon).trans htri
    exact Subtype.ext (le_antisymm (unitInterval.le_one _)
      (le_of_tendsto_of_tendsto hmin tendsto_const_nhds (Filter.Eventually.of_forall hle)))
  refine ⟨x, hfx, fun y hy ↦ hkf.eq_of_isFixedPt hM hAsymp hy hfx, fun y₀ t ht ↦ ?_⟩
  have hlow : ∀ n : ℕ, (M y₀ x (t / k ^ n) : ℝ) ≤ (M (f^[n] y₀) x t : ℝ) := fun n ↦ by
    have hit := hkf.iterate_le n y₀ x (div_pos ht (pow_pos hkf.1 n))
    rwa [Function.IsFixedPt.iterate hfx n, mul_div_cancel₀ _ (pow_pos hkf.1 n).ne'] at hit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((hAsymp y₀ x).comp (tendsto_div_pow_atTop hkf.1 hkf.2.1 ht))
    tendsto_const_nhds hlow fun n ↦ unitInterval.le_one (M (f^[n] y₀) x t)

/-- Specialization of `IsFuzzyMetricSpace.existsUnique_fixedPoint_grabiec` to `TNorm.godel`. -/
theorem IsFuzzyMetricSpace.existsUnique_fixedPoint_grabiec_godel [Nonempty X]
    {M : X → X → ℝ → unitInterval} (hM : IsFuzzyMetricSpace M TNorm.godel)
    (hAsymp : HasAsymptoticOne M) (hComp : IsComplete M) {f : X → X}
    (hf : IsGrabiecContraction M f) :
    ∃ x : X, f x = x ∧ (∀ y : X, f y = y → y = x) ∧
      ∀ x₀ : X, Tendsto M (fun n ↦ f^[n] x₀) x :=
  hM.existsUnique_fixedPoint_grabiec (fun _ ↦ min_self _) hAsymp hComp hf

end Grabiec

/-! ### Gregori–Sapena Contractions and Metric Bridge -/

section GregoriSapena

variable {X : Type*}

/-- A self-map $f : X \to X$ is a Gregori–Sapena fuzzy contraction with constant $k \in (0, 1)$
with respect to $M$ if $M(x, y, t) > 0$ and $1 / M(f(x), f(y), t) - 1 \le k (1 / M(x, y, t) - 1)$
for all $x, y \in X$ and $t > 0$. -/
@[expose]
def IsGregoriSapenaContractionWith (M : X → X → ℝ → unitInterval) (k : ℝ) (f : X → X) : Prop :=
  0 < k ∧ k < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t →
    0 < (M x y t : ℝ) ∧ 1 / (M (f x) (f y) t : ℝ) - 1 ≤ k * (1 / (M x y t : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.FuzzyMetric.IsGregoriSapenaContractionWith`. -/
lemma isGregoriSapenaContractionWith_def (M : X → X → ℝ → unitInterval) (k : ℝ) (f : X → X) :
    IsGregoriSapenaContractionWith M k f = (0 < k ∧ k < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t →
      0 < (M x y t : ℝ) ∧ 1 / (M (f x) (f y) t : ℝ) - 1 ≤ k * (1 / (M x y t : ℝ) - 1)) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.IsGregoriSapenaContractionWith`. -/
@[grind =]
lemma isGregoriSapenaContractionWith_iff {M : X → X → ℝ → unitInterval} {k : ℝ} {f : X → X} :
    IsGregoriSapenaContractionWith M k f ↔ 0 < k ∧ k < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t →
      0 < (M x y t : ℝ) ∧ 1 / (M (f x) (f y) t : ℝ) - 1 ≤ k * (1 / (M x y t : ℝ) - 1) := Iff.rfl

/-- A self-map $f : X \to X$ is a Gregori–Sapena fuzzy contraction with respect to $M$ if it is
a Gregori–Sapena fuzzy contraction with some constant $k \in (0, 1)$. -/
@[expose]
def IsGregoriSapenaContraction (M : X → X → ℝ → unitInterval) (f : X → X) : Prop :=
  ∃ k : ℝ, IsGregoriSapenaContractionWith M k f

/-- Definitional unfolding of `PaperLib.FuzzyMetric.IsGregoriSapenaContraction`. -/
lemma isGregoriSapenaContraction_def (M : X → X → ℝ → unitInterval) (f : X → X) :
    IsGregoriSapenaContraction M f = (∃ k : ℝ, IsGregoriSapenaContractionWith M k f) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.IsGregoriSapenaContraction`. -/
@[grind =]
lemma isGregoriSapenaContraction_iff {M : X → X → ℝ → unitInterval} {f : X → X} :
    IsGregoriSapenaContraction M f ↔ ∃ k : ℝ, IsGregoriSapenaContractionWith M k f := Iff.rfl

private lemma one_div_ofMetricFun_sub_one [PseudoMetricSpace X] (x y : X) {t : ℝ} (ht : 0 < t) :
    1 / (ofMetricFun x y t : ℝ) - 1 = dist x y / t := by
  rw [ofMetricFun_of_pos x y ht]
  have hpos : (0 : ℝ) < t + dist x y := add_pos_of_pos_of_nonneg ht dist_nonneg
  field_simp [hpos.ne']; ring

/-- On any pseudometric space, `IsGregoriSapenaContractionWith` for `ofMetricFun` is equivalent to
the metric contraction condition with constant $k \in (0, 1)$. -/
theorem isGregoriSapenaContractionWith_ofMetricFun_iff [PseudoMetricSpace X] {k : ℝ}
    {f : X → X} :
    IsGregoriSapenaContractionWith (ofMetricFun (X := X)) k f ↔
      0 < k ∧ k < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ k * dist x y := by
  constructor
  · rintro ⟨hk0, hk1, h⟩; refine ⟨hk0, hk1, fun x y ↦ ?_⟩
    have h1 := (h x y 1 zero_lt_one).2
    rw [one_div_ofMetricFun_sub_one (f x) (f y) zero_lt_one,
      one_div_ofMetricFun_sub_one x y zero_lt_one, div_one, div_one] at h1
    exact h1
  · rintro ⟨hk0, hk1, h⟩; refine ⟨hk0, hk1, fun x y t ht ↦ ⟨?_, ?_⟩⟩
    · rw [ofMetricFun_of_pos x y ht]
      exact div_pos ht (add_pos_of_pos_of_nonneg ht dist_nonneg)
    · rw [one_div_ofMetricFun_sub_one (f x) (f y) ht, one_div_ofMetricFun_sub_one x y ht,
        div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x y) (inv_nonneg.mpr ht.le)

/-- On any pseudometric space, `IsGrabiecContractionWith` for `ofMetricFun` is equivalent to the
metric contraction condition with constant $k \in (0, 1)$. -/
theorem isGrabiecContractionWith_ofMetricFun_iff [PseudoMetricSpace X] {k : ℝ} {f : X → X} :
    IsGrabiecContractionWith (ofMetricFun (X := X)) k f ↔
      0 < k ∧ k < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ k * dist x y := by
  constructor
  · rintro ⟨hk0, hk1, h⟩; refine ⟨hk0, hk1, fun x y ↦ ?_⟩
    have h1 := h x y 1 zero_lt_one
    rw [← Subtype.coe_le_coe, ofMetricFun_of_pos x y zero_lt_one,
      ofMetricFun_of_pos (f x) (f y) (mul_pos hk0 zero_lt_one),
      div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg)
        (add_pos_of_pos_of_nonneg (mul_pos hk0 zero_lt_one) dist_nonneg)] at h1
    linarith
  · rintro ⟨hk0, hk1, h⟩; refine ⟨hk0, hk1, fun x y t ht ↦ ?_⟩
    have hkt : 0 < k * t := mul_pos hk0 ht
    rw [← Subtype.coe_le_coe, ofMetricFun_of_pos x y ht, ofMetricFun_of_pos (f x) (f y) hkt,
      div_le_div_iff₀ (add_pos_of_pos_of_nonneg ht dist_nonneg)
        (add_pos_of_pos_of_nonneg hkt dist_nonneg)]
    have hmul : t * dist (f x) (f y) ≤ t * (k * dist x y) := mul_le_mul_of_nonneg_left (h x y) ht.le
    linarith

/-- Any `IsGrabiecContractionWith` map on `ofMetricFun` is `ContractingWith`. -/
theorem contractingWith_of_isGrabiecContractionWith [MetricSpace X] {k : ℝ} {f : X → X}
    (hf : IsGrabiecContractionWith (ofMetricFun (X := X)) k f) :
    ContractingWith ⟨k, (isGrabiecContractionWith_ofMetricFun_iff.mp hf).1.le⟩ f := by
  rcases isGrabiecContractionWith_ofMetricFun_iff.mp hf with ⟨_, hk1, hdist⟩
  exact ⟨NNReal.coe_lt_one.mp hk1, LipschitzWith.of_dist_le_mul hdist⟩

/-- Any `IsGregoriSapenaContractionWith` map on `ofMetricFun` is `ContractingWith`. -/
theorem contractingWith_of_isGregoriSapenaContractionWith [MetricSpace X] {k : ℝ} {f : X → X}
    (hf : IsGregoriSapenaContractionWith (ofMetricFun (X := X)) k f) :
    ContractingWith ⟨k, (isGregoriSapenaContractionWith_ofMetricFun_iff.mp hf).1.le⟩ f := by
  rcases isGregoriSapenaContractionWith_ofMetricFun_iff.mp hf with ⟨_, hk1, hdist⟩
  exact ⟨NNReal.coe_lt_one.mp hk1, LipschitzWith.of_dist_le_mul hdist⟩

/-- On any pseudometric space, `IsGrabiecContraction` and `IsGregoriSapenaContraction` coincide for
`ofMetricFun`. -/
theorem isGrabiecContraction_ofMetricFun_iff_isGregoriSapenaContraction [PseudoMetricSpace X]
    {f : X → X} :
    IsGrabiecContraction (ofMetricFun (X := X)) f ↔
      IsGregoriSapenaContraction (ofMetricFun (X := X)) f :=
  exists_congr fun _ ↦
    isGrabiecContractionWith_ofMetricFun_iff.trans
      isGregoriSapenaContractionWith_ofMetricFun_iff.symm

/-- On any metric space, `IsGrabiecContraction` for `ofMetricFun` holds iff `f` is
`ContractingWith` for some `K : ℝ≥0`. -/
theorem isGrabiecContraction_ofMetricFun_iff_contractingWith [MetricSpace X] {f : X → X} :
    IsGrabiecContraction (ofMetricFun (X := X)) f ↔ ∃ K : NNReal, ContractingWith K f := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨⟨k, hk.1.le⟩, contractingWith_of_isGrabiecContractionWith hk⟩
  · rintro ⟨K, hK⟩
    have hK1 : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK.1
    refine ⟨((K : ℝ) + 1) / 2, isGrabiecContractionWith_ofMetricFun_iff.mpr
      ⟨by positivity, by linarith, fun x y ↦ ?_⟩⟩
    exact (hK.toLipschitzWith.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-- On any metric space, `IsGregoriSapenaContraction` for `ofMetricFun` holds iff `f` is
`ContractingWith` for some `K : ℝ≥0`. -/
theorem isGregoriSapenaContraction_ofMetricFun_iff_contractingWith [MetricSpace X] {f : X → X} :
    IsGregoriSapenaContraction (ofMetricFun (X := X)) f ↔ ∃ K : NNReal, ContractingWith K f :=
  isGrabiecContraction_ofMetricFun_iff_isGregoriSapenaContraction.symm.trans
    isGrabiecContraction_ofMetricFun_iff_contractingWith

/-- Gregori–Sapena fixed-point theorem on standard metric-induced fuzzy metric spaces: on any
nonempty complete metric space $X$, every Gregori–Sapena contraction for `ofMetricFun` admits a
unique fixed point $x$, and every orbit $n \mapsto f^n(x_0)$ converges to $x$ both in
`ofMetricFun` and in the metric topology. -/
theorem existsUnique_fixedPoint_gregoriSapena_ofMetric [MetricSpace X] [Nonempty X]
    [CompleteSpace X] {f : X → X}
    (hf : IsGregoriSapenaContraction (ofMetricFun (X := X)) f) :
    ∃ x : X, f x = x ∧ (∀ y : X, f y = y → y = x) ∧
      ∀ x₀ : X, Tendsto (ofMetricFun (X := X)) (fun n ↦ f^[n] x₀) x ∧
        Filter.Tendsto (fun n ↦ f^[n] x₀) Filter.atTop (nhds x) := by
  rcases hf with ⟨k, hkf⟩
  have hC := contractingWith_of_isGregoriSapenaContractionWith hkf
  refine ⟨hC.fixedPoint f, hC.fixedPoint_isFixedPt, fun y hy ↦ hC.fixedPoint_unique hy,
    fun x₀ ↦ ⟨tendsto_ofMetricFun_iff.mpr (hC.tendsto_iterate_fixedPoint x₀),
      hC.tendsto_iterate_fixedPoint x₀⟩⟩

end GregoriSapena

/-! ### Sharpness Counterexample -/

section Sharpness

/-- Negation `Bool.not` on `Bool` is a Grabiec contraction with constant $1/2$ with respect to the
discrete-threshold fuzzy metric `discreteThresholdFun Bool`. -/
theorem isGrabiecContractionWith_discreteThreshold_not :
    IsGrabiecContractionWith (discreteThresholdFun Bool) (1 / 2) Bool.not := by
  refine ⟨by norm_num, by norm_num, fun x y t ht ↦ ?_⟩
  have ht2 : 0 < (1 / 2 : ℝ) * t := by positivity
  cases x <;> cases y
  · simp [discreteThresholdFun_self_of_pos, ht]
  · rw [discreteThresholdFun_of_pos_of_ne ht (by decide),
      discreteThresholdFun_of_pos_of_ne ht2 (by decide)]
  · rw [discreteThresholdFun_of_pos_of_ne ht (by decide),
      discreteThresholdFun_of_pos_of_ne ht2 (by decide)]
  · simp [discreteThresholdFun_self_of_pos, ht]

/-- Sharpness witness for `HasAsymptoticOne`: on `(Bool, discreteThresholdFun Bool, TNorm.godel)`,
the axioms `IsFuzzyMetricSpace`, `PaperLib.TNorm.IsContinuous TNorm.godel`, `IsComplete`, and
`IsGrabiecContraction` all hold for `Bool.not`, yet `Bool.not` has no fixed point. -/
theorem not_exists_fixedPoint_discreteThreshold_not :
    IsFuzzyMetricSpace (discreteThresholdFun Bool) TNorm.godel ∧
      PaperLib.TNorm.IsContinuous TNorm.godel ∧
      IsComplete (discreteThresholdFun Bool) ∧
      IsGrabiecContraction (discreteThresholdFun Bool) Bool.not ∧
      ¬ ∃ x : Bool, Bool.not x = x := by
  refine ⟨isFuzzyMetricSpace_discreteThresholdFun TNorm.godel,
    PaperLib.TNorm.isContinuous_godel, isComplete_discreteThresholdFun,
    ⟨1 / 2, isGrabiecContractionWith_discreteThreshold_not⟩, ?_⟩
  rintro ⟨x, hx⟩; cases x <;> cases hx

end Sharpness

end PaperLib.FuzzyMetric
