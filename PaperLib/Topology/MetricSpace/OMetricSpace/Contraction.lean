module

public import PaperLib.Topology.MetricSpace.OMetricSpace.Polygon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.FixedPoints.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Contraction Control Functions, Contraction Radius $C_\varphi$, and Fixed-Point Theorems

Under standard Lean axioms, this module develops contraction controls, the contraction radius
$C_\varphi$, the $O$-metric Banach contraction principle, $\alpha$-$\psi$ theory, and witnesses.

## Main definitions

- `PaperLib.OMetric.IsContractionControl`, `PaperLib.OMetric.IsSemigroupContractionControl`,
  `PaperLib.OMetric.IsKPhiLipschitz`, `PaperLib.OMetric.IsKPhiContraction`,
  `PaperLib.OMetric.IsKPhiContractiveSeq`, `PaperLib.OMetric.contractionRadiusSet`,
  `PaperLib.OMetric.IsKPhiContraction.fixedPoint`, `PaperLib.OMetric.IsAlphaAdmissible`,
  `PaperLib.OMetric.IsPsiSeries`, `PaperLib.OMetric.IsAlphaPsiContractive`,
  `PaperLib.OMetric.IsAlphaPsiContractiveOn`.

## Main results

- `PaperLib.OMetric.IsContractionControl.of_rightContinuous`,
  `PaperLib.OMetric.IsSemigroupContractionControl.toIsContractionControl`,
  `PaperLib.OMetric.ordConnected_contractionRadiusSet`,
  `PaperLib.OMetric.contractionRadiusSet_eq_Ico_of_E1_E2`,
  `PaperLib.OMetric.contractionRadiusSet_bMetric_eq_Ico`,
  `PaperLib.OMetric.IsKPhiContraction.existsUnique_fixedPt`,
  `PaperLib.OMetric.IsKPhiContraction.existsUnique_fixedPt_bMetric`,
  `PaperLib.OMetric.isPsiSeries_add_iff_summable`,
  `PaperLib.OMetric.IsAlphaPsiContractive.existsUnique_fixedPt_of_seqContinuous`,
  `PaperLib.OMetric.IsAlphaPsiContractive.existsUnique_fixedPt_of_frequently_alpha`.

## References

- H. O. Olaoluwa, A. O. Ige, J. O. Olaleru, *O-metrics: new metric-types, polygon inequalities
  and fixed point theorems*, Arab. J. Math. (2025), `doi:10.1007/s40065-025-00493-4`.
- B. Samet, C. Vetro, P. Vetro, *Fixed point theorems for $\alpha$-$\psi$-contractive type
  mappings*, Nonlinear Anal. **75** (2012), 2154–2165, `doi:10.1016/j.na.2011.10.014`.
- S. Banach, *Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales*, Fund. Math. **3** (1922), 133–181, `doi:10.4064/fm-3-1-133-181`.
- S. Czerwik, *Nonlinear set-valued contraction mappings in b-metric spaces*, Atti Sem. Mat. Fis.
  Univ. Modena **46** (1998), 263–276.
- W. A. Kirk, N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  `doi:10.1007/978-3-319-10927-5`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.OMetric

/-! ### Section 1: Contraction Control Functions -/

section ContractionControl

/-- A bivariate function $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a
*contraction control function* at base value $a$ if on $[0, \infty) \times [a, \infty)$ it maps
into $[a, \infty)$, is nondecreasing in both arguments, satisfies $\varphi(0, t) = a$,
$\varphi(k, a) = a$, $\varphi(k, t) \ge t$ for $k \ge 1$, $\varphi(k, t) < t$ for $k \in [0, 1)$
and $t > a$, and satisfies $\varphi_k^{[n]}(t) \to a$ for all $k \in [0, 1)$ and $t \ge a$. -/
@[expose] def IsContractionControl (a : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ k ≥ 0, ∀ t ≥ a, a ≤ φ k t) ∧
    (∀ k₁ k₂ t, 0 ≤ k₁ → k₁ ≤ k₂ → a ≤ t → φ k₁ t ≤ φ k₂ t) ∧
    (∀ k t₁ t₂, 0 ≤ k → a ≤ t₁ → t₁ ≤ t₂ → φ k t₁ ≤ φ k t₂) ∧
    (∀ t ≥ a, φ 0 t = a) ∧ (∀ k ≥ 0, φ k a = a) ∧ (∀ k ≥ 1, ∀ t ≥ a, t ≤ φ k t) ∧
    (∀ k, 0 ≤ k → k < 1 → ∀ t > a, φ k t < t) ∧
    (∀ k, 0 ≤ k → k < 1 → ∀ t ≥ a, Tendsto (fun n ↦ (φ k)^[n] t) atTop (nhds a))
lemma isContractionControl_def (a : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsContractionControl a φ = ((∀ k ≥ 0, ∀ t ≥ a, a ≤ φ k t) ∧
      (∀ k₁ k₂ t, 0 ≤ k₁ → k₁ ≤ k₂ → a ≤ t → φ k₁ t ≤ φ k₂ t) ∧
      (∀ k t₁ t₂, 0 ≤ k → a ≤ t₁ → t₁ ≤ t₂ → φ k t₁ ≤ φ k t₂) ∧
      (∀ t ≥ a, φ 0 t = a) ∧ (∀ k ≥ 0, φ k a = a) ∧ (∀ k ≥ 1, ∀ t ≥ a, t ≤ φ k t) ∧
      (∀ k, 0 ≤ k → k < 1 → ∀ t > a, φ k t < t) ∧
      (∀ k, 0 ≤ k → k < 1 → ∀ t ≥ a, Tendsto (fun n ↦ (φ k)^[n] t) atTop (nhds a))) := rfl
@[grind =] lemma isContractionControl_iff {a : ℝ} {φ : ℝ → ℝ → ℝ} :
    IsContractionControl a φ ↔ (∀ k ≥ 0, ∀ t ≥ a, a ≤ φ k t) ∧
      (∀ k₁ k₂ t, 0 ≤ k₁ → k₁ ≤ k₂ → a ≤ t → φ k₁ t ≤ φ k₂ t) ∧
      (∀ k t₁ t₂, 0 ≤ k → a ≤ t₁ → t₁ ≤ t₂ → φ k t₁ ≤ φ k t₂) ∧
      (∀ t ≥ a, φ 0 t = a) ∧ (∀ k ≥ 0, φ k a = a) ∧ (∀ k ≥ 1, ∀ t ≥ a, t ≤ φ k t) ∧
      (∀ k, 0 ≤ k → k < 1 → ∀ t > a, φ k t < t) ∧
      (∀ k, 0 ≤ k → k < 1 → ∀ t ≥ a, Tendsto (fun n ↦ (φ k)^[n] t) atTop (nhds a)) := Iff.rfl

namespace IsContractionControl

section API

variable {a : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : IsContractionControl a φ)
include hφ

lemma a_le {k t : ℝ} (hk : 0 ≤ k) (ht : a ≤ t) : a ≤ φ k t := hφ.1 k hk t ht
lemma mono_left {k₁ k₂ t : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₂) (ht : a ≤ t) : φ k₁ t ≤ φ k₂ t :=
  hφ.2.1 k₁ k₂ t hk₁ hk ht
lemma mono_right {k t₁ t₂ : ℝ} (hk : 0 ≤ k) (ht₁ : a ≤ t₁) (ht : t₁ ≤ t₂) : φ k t₁ ≤ φ k t₂ :=
  hφ.2.2.1 k t₁ t₂ hk ht₁ ht
lemma zero_apply {t : ℝ} (ht : a ≤ t) : φ 0 t = a := hφ.2.2.2.1 t ht
lemma apply_a {k : ℝ} (hk : 0 ≤ k) : φ k a = a := hφ.2.2.2.2.1 k hk
lemma le_apply {k t : ℝ} (hk : 1 ≤ k) (ht : a ≤ t) : t ≤ φ k t := hφ.2.2.2.2.2.1 k hk t ht
lemma apply_lt {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ht : a < t) : φ k t < t :=
  hφ.2.2.2.2.2.2.1 k hk0 hk1 t ht
lemma tendsto_iterate {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ht : a ≤ t) :
    Filter.Tendsto (fun n ↦ (φ k)^[n] t) Filter.atTop (nhds a) := hφ.2.2.2.2.2.2.2 k hk0 hk1 t ht

lemma apply_le_self {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ht : a ≤ t) : φ k t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact (hφ.apply_a hk0).le
  · exact (hφ.apply_lt hk0 hk1 hlt).le

lemma iterate_a_le {k t : ℝ} (hk : 0 ≤ k) (ht : a ≤ t) (n : ℕ) : a ≤ (φ k)^[n] t := by
  induction n with | zero => simpa using ht | succ n ih =>
    rw [Function.iterate_succ_apply']; exact hφ.a_le hk ih

lemma iterate_le_self {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ht : a ≤ t) (n : ℕ) :
    (φ k)^[n] t ≤ t := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hφ.apply_le_self hk0 hk1 (hφ.iterate_a_le hk0 ht n)).trans ih

lemma iterate_a {k : ℝ} (hk : 0 ≤ k) (n : ℕ) : (φ k)^[n] a = a := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hφ.apply_a hk]

lemma iterate_mono {k t₁ t₂ : ℝ} (hk : 0 ≤ k) (ht₁ : a ≤ t₁) (ht : t₁ ≤ t₂) (n : ℕ) :
    (φ k)^[n] t₁ ≤ (φ k)^[n] t₂ := by
  induction n with | zero => simpa using ht | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hφ.mono_right hk (hφ.iterate_a_le hk ht₁ n) ih

lemma iterate_mono_left {k₁ k₂ t : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₂) (ht : a ≤ t) (n : ℕ) :
    (φ k₁)^[n] t ≤ (φ k₂)^[n] t := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hmem : a ≤ (φ k₁)^[n] t := hφ.iterate_a_le hk₁ ht n
    exact (hφ.mono_left hk₁ hk hmem).trans (hφ.mono_right (hk₁.trans hk) hmem ih)

/-- Right-continuity at $a$: $\varphi(k, t) \to a$ as $t \to a^+$ for any $k \in [0, 1)$. -/
theorem tendsto_apply_a_nhdsWithin {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Filter.Tendsto (φ k) (nhdsWithin a (Set.Ici a)) (nhds a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds continuous_id.continuousWithinAt
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ ht ↦ hφ.a_le hk0 ht)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ ht ↦ hφ.apply_le_self hk0 hk1 ht)

end API

end IsContractionControl

private lemma iterate_ge_and_antitone {a : ℝ} {f : ℝ → ℝ} (ha : ∀ t ≥ a, a ≤ f t)
    (hfa : f a = a) (hlt : ∀ t > a, f t < t) {t : ℝ} (ht : a ≤ t) :
    (∀ n : ℕ, a ≤ f^[n] t) ∧ Antitone (fun n ↦ f^[n] t) := by
  have hge : ∀ n : ℕ, a ≤ f^[n] t := fun n ↦ by
    induction n with | zero => simpa using ht | succ n ih =>
      rw [Function.iterate_succ_apply']; exact ha _ ih
  refine ⟨hge, antitone_nat_of_succ_le fun n ↦ ?_⟩
  rw [Function.iterate_succ_apply']
  rcases eq_or_lt_of_le (hge n) with heq | hgt
  · rw [← heq, hfa]
  · exact (hlt _ hgt).le

/-- A function satisfying the monotonicity and boundary axioms of
`PaperLib.OMetric.IsContractionControl` that is right-continuous in its second argument satisfies
`PaperLib.OMetric.IsContractionControl`. -/
theorem IsContractionControl.of_rightContinuous {a : ℝ} {φ : ℝ → ℝ → ℝ}
    (ha_le : ∀ k ≥ 0, ∀ t ≥ a, a ≤ φ k t)
    (hmono_left : ∀ k₁ k₂ t, 0 ≤ k₁ → k₁ ≤ k₂ → a ≤ t → φ k₁ t ≤ φ k₂ t)
    (hmono_right : ∀ k t₁ t₂, 0 ≤ k → a ≤ t₁ → t₁ ≤ t₂ → φ k t₁ ≤ φ k t₂)
    (hzero : ∀ t ≥ a, φ 0 t = a) (happly_a : ∀ k ≥ 0, φ k a = a)
    (hle_apply : ∀ k ≥ 1, ∀ t ≥ a, t ≤ φ k t)
    (happly_lt : ∀ k, 0 ≤ k → k < 1 → ∀ t > a, φ k t < t)
    (hrc : ∀ k, 0 ≤ k → k < 1 → ∀ t ≥ a, ContinuousWithinAt (φ k) (Set.Ici t) t) :
    IsContractionControl a φ := by
  refine ⟨ha_le, hmono_left, hmono_right, hzero, happly_a, hle_apply, happly_lt,
    fun k hk0 hk1 t ht ↦ ?_⟩
  obtain ⟨hu_ge, hu_anti⟩ := iterate_ge_and_antitone (ha_le k hk0) (happly_a k hk0)
    (happly_lt k hk0 hk1) ht
  let u : ℕ → ℝ := fun n ↦ (φ k)^[n] t
  have hbdd : BddBelow (Set.range u) := ⟨a, by rintro _ ⟨n, rfl⟩; exact hu_ge n⟩
  have hconv := tendsto_atTop_ciInf hu_anti hbdd; set L : ℝ := ⨅ n, u n; have hLa := le_ciInf hu_ge
  have hfix := tendsto_nhds_unique (by
    simpa only [u, Function.iterate_succ_apply', Function.comp_def] using
      (hrc k hk0 hk1 L hLa).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hconv (Filter.Eventually.of_forall fun n ↦ ciInf_le hbdd n)) :
    Filter.Tendsto (fun n ↦ u (n + 1)) Filter.atTop (nhds (φ k L)))
    (hconv.comp (Filter.tendsto_add_atTop_nat 1))
  have hLeq : L = a := by
    by_contra hne; exact (happly_lt k hk0 hk1 L (lt_of_le_of_ne hLa (Ne.symm hne))).ne hfix
  simpa [hLeq] using hconv

/-- A *semigroup contraction control function* at base value $a$ satisfies positivity above $a$,
zero and $a$ boundary identities, strict monotonicity in both variables, right-continuity at $a$,
and $\varphi(r_1, \varphi(r_2, t)) = \varphi(r_1 r_2, t)$. -/
@[expose] def IsSemigroupContractionControl (a : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ k ≥ 0, ∀ t ≥ a, a ≤ φ k t) ∧ (∀ t ≥ a, φ 0 t = a) ∧ (∀ k ≥ 0, φ k a = a) ∧
    (∀ k₁ k₂ t, 0 < k₁ → k₁ < k₂ → a < t → φ k₁ t < φ k₂ t) ∧
    (∀ k t₁ t₂, 0 < k → a < t₁ → t₁ < t₂ → φ k t₁ < φ k t₂) ∧
    (∀ k > 0, ContinuousWithinAt (φ k) (Set.Ici a) a) ∧
    (∀ r₁ r₂ t, 0 ≤ r₁ → 0 ≤ r₂ → a ≤ t → φ r₁ (φ r₂ t) = φ (r₁ * r₂) t)
lemma isSemigroupContractionControl_def (a : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsSemigroupContractionControl a φ = ((∀ k ≥ 0, ∀ t ≥ a, a ≤ φ k t) ∧ (∀ t ≥ a, φ 0 t = a) ∧
      (∀ k ≥ 0, φ k a = a) ∧ (∀ k₁ k₂ t, 0 < k₁ → k₁ < k₂ → a < t → φ k₁ t < φ k₂ t) ∧
      (∀ k t₁ t₂, 0 < k → a < t₁ → t₁ < t₂ → φ k t₁ < φ k t₂) ∧
      (∀ k > 0, ContinuousWithinAt (φ k) (Set.Ici a) a) ∧
      (∀ r₁ r₂ t, 0 ≤ r₁ → 0 ≤ r₂ → a ≤ t → φ r₁ (φ r₂ t) = φ (r₁ * r₂) t)) := rfl
@[grind =] lemma isSemigroupContractionControl_iff {a : ℝ} {φ : ℝ → ℝ → ℝ} :
    IsSemigroupContractionControl a φ ↔ (∀ k ≥ 0, ∀ t ≥ a, a ≤ φ k t) ∧ (∀ t ≥ a, φ 0 t = a) ∧
      (∀ k ≥ 0, φ k a = a) ∧ (∀ k₁ k₂ t, 0 < k₁ → k₁ < k₂ → a < t → φ k₁ t < φ k₂ t) ∧
      (∀ k t₁ t₂, 0 < k → a < t₁ → t₁ < t₂ → φ k t₁ < φ k t₂) ∧
      (∀ k > 0, ContinuousWithinAt (φ k) (Set.Ici a) a) ∧
      (∀ r₁ r₂ t, 0 ≤ r₁ → 0 ≤ r₂ → a ≤ t → φ r₁ (φ r₂ t) = φ (r₁ * r₂) t) := Iff.rfl

namespace IsSemigroupContractionControl

theorem iterate_eq_apply_pow {a : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsSemigroupContractionControl a φ) {k t : ℝ} (hk : 0 ≤ k) (ht : a ≤ t) :
    ∀ n : ℕ, (φ k)^[n] t = φ (k ^ n) t
  | 0 => by
    have hm : φ 1 (φ 1 t) = φ 1 t := by simpa using hφ.2.2.2.2.2.2 1 1 t zero_le_one zero_le_one ht
    rcases eq_or_lt_of_le ht with rfl | hlt; · simpa using (hφ.2.2.1 1 zero_le_one).symm
    have hhalf : a < φ 1 t := (hφ.1 (1 / 2) (by norm_num) t ht).trans_lt
      (hφ.2.2.2.1 (1 / 2) 1 t (by norm_num) (by norm_num) hlt)
    rcases lt_trichotomy (φ 1 t) t with hlt1 | heq | hgt1
    · exact False.elim ((hφ.2.2.2.2.1 1 (φ 1 t) t zero_lt_one hhalf hlt1).ne hm)
    · simpa using heq.symm
    · exact False.elim ((hφ.2.2.2.2.1 1 t (φ 1 t) zero_lt_one hlt hgt1).ne hm.symm)
  | n + 1 => by
    rw [Function.iterate_succ_apply', hφ.iterate_eq_apply_pow hk ht n,
      hφ.2.2.2.2.2.2 k (k ^ n) t hk (pow_nonneg hk n) ht, pow_succ']

private lemma one_apply {a : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : IsSemigroupContractionControl a φ)
    {t : ℝ} (ht : a ≤ t) : φ 1 t = t := by
  simpa using (hφ.iterate_eq_apply_pow zero_le_one ht 0).symm

/-- Every semigroup contraction control function is a contraction control function. -/
theorem toIsContractionControl {a : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsSemigroupContractionControl a φ) : IsContractionControl a φ := by
  have hmonoL : ∀ k₁ k₂ t, 0 ≤ k₁ → k₁ ≤ k₂ → a ≤ t → φ k₁ t ≤ φ k₂ t :=
    fun k₁ k₂ t hk₁ hkk ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt; · rw [hφ.2.2.1 k₁ hk₁, hφ.2.2.1 k₂ (hk₁.trans hkk)]
      rcases eq_or_lt_of_le hk₁ with rfl | hp
      · rw [hφ.2.1 t ht]; exact hφ.1 k₂ (hk₁.trans hkk) t ht
      rcases eq_or_lt_of_le hkk with rfl | hkk'; · exact le_rfl
      exact (hφ.2.2.2.1 k₁ k₂ t hp hkk' hlt).le
  have hmonoR : ∀ k t₁ t₂, 0 ≤ k → a ≤ t₁ → t₁ ≤ t₂ → φ k t₁ ≤ φ k t₂ :=
    fun k t₁ t₂ hk ht₁ ht ↦ by
      rcases eq_or_lt_of_le hk with rfl | hp; · rw [hφ.2.1 t₁ ht₁, hφ.2.1 t₂ (ht₁.trans ht)]
      rcases eq_or_lt_of_le ht₁ with rfl | hgt
      · rw [hφ.2.2.1 k hk]; exact hφ.1 k hk t₂ (ht₁.trans ht)
      rcases eq_or_lt_of_le ht with rfl | ht'; · exact le_rfl
      exact (hφ.2.2.2.2.1 k t₁ t₂ hp hgt ht').le
  have hlt : ∀ k, 0 ≤ k → k < 1 → ∀ t > a, φ k t < t := fun k hk0 hk1 t ht ↦ by
    rcases eq_or_lt_of_le hk0 with rfl | hp; · simpa [hφ.2.1 t ht.le] using ht
    exact (hφ.2.2.2.1 k 1 t hp hk1 ht).trans_eq (hφ.one_apply ht.le)
  refine ⟨hφ.1, hmonoL, hmonoR, hφ.2.1, hφ.2.2.1,
    fun k hk t ht ↦ (hφ.one_apply ht).symm.trans_le (hmonoL 1 k t zero_le_one hk ht),
    hlt, fun k hk0 hk1 t ht ↦ ?_⟩
  rcases eq_or_lt_of_le hk0 with rfl | hp
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : ∀ j : ℕ, a ≤ (φ 0)^[j] t := fun j ↦ by
      induction j with | zero => simpa using ht | succ j ih =>
        rw [Function.iterate_succ_apply']; exact hφ.1 0 le_rfl _ ih
    rw [Function.iterate_succ_apply', hφ.2.1 _ (hm m)]
  rcases eq_or_lt_of_le ht with rfl | _ht_gt
  · refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun n ↦ ?_)
    induction n with | zero => rfl | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hφ.2.2.1 k hp.le]
  obtain ⟨hu_ge, hu_anti⟩ := iterate_ge_and_antitone (hφ.1 k hp.le) (hφ.2.2.1 k hp.le)
    (hlt k hp.le hk1) ht
  let u : ℕ → ℝ := fun n ↦ (φ k)^[n] t
  have hbdd : BddBelow (Set.range u) := ⟨a, by rintro _ ⟨n, rfl⟩; exact hu_ge n⟩
  have hconv := tendsto_atTop_ciInf hu_anti hbdd; set L : ℝ := ⨅ n, u n; have hLa := le_ciInf hu_ge
  have hLeq : L = a := by
    by_contra hne
    have hLgt : a < L := lt_of_le_of_ne hLa (Ne.symm hne)
    have hphiL : a < φ k L := (hφ.1 (k / 2) (half_pos hp).le L hLa).trans_lt
      (hφ.2.2.2.1 (k / 2) k L (half_pos hp) (half_lt_self hp) hLgt)
    let z : ℝ := (φ k L + L) / 2; have hlt_L := hlt k hp.le hk1 L hLgt
    have hz_gt : a < z := hphiL.trans (by dsimp [z]; linarith)
    let w : ℝ := φ (1 / k) z; have hi : 0 < 1 / k := one_div_pos.mpr hp
    have hLw : L < w := by
      have hid : φ (1 / k) (φ k L) = L := by
        rw [hφ.2.2.2.2.2.2 (1 / k) k L hi.le hp.le hLgt.le, one_div_mul_cancel hp.ne',
          hφ.one_apply hLgt.le]
      rw [← hid]; exact hφ.2.2.2.2.1 (1 / k) (φ k L) z hi hphiL (by dsimp [z]; linarith)
    have hev : ∀ᶠ n in Filter.atTop, u n < w := hconv (Iio_mem_nhds hLw)
    rcases hev.exists with ⟨N, hNw⟩
    have hkw : φ k w = z := by
      dsimp [w]; rw [hφ.2.2.2.2.2.2 k (1 / k) z hp.le hi.le hz_gt.le,
        mul_one_div_cancel hp.ne', hφ.one_apply hz_gt.le]
    have hstep : u (N + 1) < z := by
      rw [show u (N + 1) = φ k (u N) from Function.iterate_succ_apply' _ _ _, ← hkw]
      exact hφ.2.2.2.2.1 k (u N) w hp (hLgt.trans_le (ciInf_le hbdd N)) hNw
    exact absurd (hstep.trans (by dsimp [z]; linarith)) (not_lt_of_ge (ciInf_le hbdd (N + 1)))
  simpa [hLeq] using hconv

end IsSemigroupContractionControl

theorem isSemigroupContractionControl_of_transform {a : ℝ} {lam lamInv : ℝ → ℝ}
    (hlam_a : lam a = 0) (hlam_mono : StrictMonoOn lam (Set.Ici a))
    (hlamInv_mono : StrictMonoOn lamInv (Set.Ici 0))
    (hlam_left : ∀ t ≥ a, lamInv (lam t) = t) (hlam_right : ∀ u ≥ 0, lam (lamInv u) = u) :
    IsSemigroupContractionControl a (fun k t ↦ lamInv (k * lam t)) := by
  have hz : lamInv 0 = a := by simpa [hlam_a] using hlam_left a le_rfl
  have hnn : ∀ t ≥ a, 0 ≤ lam t := fun t ht ↦ by
    simpa [hlam_a] using hlam_mono.monotoneOn le_rfl ht ht
  refine ⟨fun k hk t ht ↦ ?_, fun _ _ ↦ by simp [hz], fun _ _ ↦ by simp [hlam_a, hz],
    fun k₁ k₂ t hk₁ hkk ht ↦ ?_, fun k t₁ t₂ hk ht₁ htt ↦ ?_, fun k hk ↦ ?_,
    fun r₁ r₂ t _ hr₂ ht ↦ by dsimp only; rw [hlam_right _ (mul_nonneg hr₂ (hnn t ht)), mul_assoc]⟩
  · rw [← hz]
    exact hlamInv_mono.monotoneOn le_rfl (mul_nonneg hk (hnn t ht)) (mul_nonneg hk (hnn t ht))
  · have hp : 0 < lam t := by simpa [hlam_a] using hlam_mono le_rfl (Set.mem_Ici.mpr ht.le) ht
    exact hlamInv_mono (mul_nonneg hk₁.le hp.le) (mul_nonneg (hk₁.trans hkk).le hp.le)
      (mul_lt_mul_of_pos_right hkk hp)
  · exact hlamInv_mono (mul_nonneg hk.le (hnn t₁ ht₁.le))
      (mul_nonneg hk.le (hnn t₂ (ht₁.trans htt).le))
      (mul_lt_mul_of_pos_left (hlam_mono ht₁.le (ht₁.trans htt).le htt) hk)
  · dsimp only; rw [ContinuousWithinAt, hlam_a, mul_zero, hz, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hc : 0 < lam (a + ε / 2) := by
      rw [← hlam_a]; exact hlam_mono le_rfl (Set.mem_Ici.mpr (by linarith)) (by linarith)
    let t₀ : ℝ := lamInv (lam (a + ε / 2) / k)
    have ht₀ : a < t₀ := by rw [← hz]; exact hlamInv_mono le_rfl (div_pos hc hk).le (div_pos hc hk)
    refine ⟨t₀ - a, sub_pos.mpr ht₀, fun t ht hdist ↦ ?_⟩
    have htt₀ : t < t₀ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)] at hdist; linarith
    have hmul : k * lam t < lam (a + ε / 2) := (lt_div_iff₀' hk).mp
      ((hlam_mono ht ht₀.le htt₀).trans_eq (hlam_right _ (div_pos hc hk).le))
    have hge : a ≤ lamInv (k * lam t) := by
      rw [← hz]
      exact hlamInv_mono.monotoneOn le_rfl (mul_nonneg hk.le (hnn t ht))
        (mul_nonneg hk.le (hnn t ht))
    have hstep := hlamInv_mono (mul_nonneg hk.le (hnn t ht)) (hnn (a + ε / 2) (by linarith)) hmul
    rw [hlam_left (a + ε / 2) (by linarith)] at hstep
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

end ContractionControl

/-! ### Section 2: $k$-$\varphi$ Maps and Contraction Radius $C_\varphi$ -/

section ContractionRadius

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is *$k$-$\varphi$ Lipschitz* if $0 \le k$ and
$d(T(x), T(y)) \le \varphi(k, d(x, y))$ for all $x, y \in X$. -/
@[expose] def IsKPhiLipschitz (d : X → X → ℝ) (φ : ℝ → ℝ → ℝ) (k : ℝ) (T : X → X) : Prop :=
  0 ≤ k ∧ ∀ x y : X, d (T x) (T y) ≤ φ k (d x y)
lemma isKPhiLipschitz_def (d : X → X → ℝ) (φ : ℝ → ℝ → ℝ) (k : ℝ) (T : X → X) :
    IsKPhiLipschitz d φ k T = (0 ≤ k ∧ ∀ x y : X, d (T x) (T y) ≤ φ k (d x y)) := rfl
@[grind =] lemma isKPhiLipschitz_iff {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} :
    IsKPhiLipschitz d φ k T ↔ 0 ≤ k ∧ ∀ x y : X, d (T x) (T y) ≤ φ k (d x y) := Iff.rfl

/-- Every $k$-$\varphi$ Lipschitz map on an upward $O$-metric space is sequentially $O$-continuous
whenever $\varphi(k, \cdot)$ is right-continuous at $a$ with $\varphi(k, a) = a$. -/
theorem IsKPhiLipschitz.seqContinuous {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} (hT : IsKPhiLipschitz d φ k T)
    (hd : IsUpwardOMetric I a o d) (hcont : ContinuousWithinAt (φ k) (Set.Ici a) a)
    (hφa : φ k a = a) {x : ℕ → X} {x₀ : X} (hx : OConverges d a x x₀) :
    OConverges d a (T ∘ x) (T x₀) := by
  rw [oConverges_iff] at hx ⊢
  have hphi : Filter.Tendsto (fun n ↦ φ k (d (x n) x₀)) Filter.atTop (nhds a) := by
    rw [← hφa]; exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hx (Filter.Eventually.of_forall fun n ↦ hd.a_le_dist (x n) x₀))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hphi
    (fun n ↦ hd.a_le_dist (T (x n)) (T x₀)) (fun n ↦ hT.2 (x n) x₀)

theorem IsKPhiLipschitz.continuous_inducedTopology {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} (hT : IsKPhiLipschitz d φ k T)
    (hd : IsUpwardOMetric I a o d) (hcont : ContinuousWithinAt (φ k) (Set.Ici a) a)
    (hφa : φ k a = a) : @Continuous X X (inducedTopology d a) (inducedTopology d a) T := by
  let : TopologicalSpace X := inducedTopology d a; rw [continuous_def]; intro U hU
  rw [isOpen_inducedTopology_iff] at hU ⊢; intro x₀ hx₀
  rcases hU (T x₀) hx₀ with ⟨ε, hε, hball⟩
  rcases (hd.seqContinuous_iff_eps_delta hd).mp
      (fun _ hx ↦ hT.seqContinuous hd hcont hφa hx) ε hε with ⟨δ, hδ, hmap⟩
  refine ⟨δ, hδ, fun x hx ↦ hball ?_⟩
  rw [hd.mem_openBall_iff, hd.isOMetric.symm] at hx ⊢; exact hmap x hx

/-- A self-mapping $T : X \to X$ is a *$k$-$\varphi$ contraction* if $0 \le k < 1$ and
$d(T(x), T(y)) \le \varphi(k, d(x, y))$ for all $x, y \in X$. -/
@[expose] def IsKPhiContraction (d : X → X → ℝ) (φ : ℝ → ℝ → ℝ) (k : ℝ) (T : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ φ k (d x y)
lemma isKPhiContraction_def (d : X → X → ℝ) (φ : ℝ → ℝ → ℝ) (k : ℝ) (T : X → X) :
    IsKPhiContraction d φ k T = (0 ≤ k ∧ k < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ φ k (d x y)) := rfl
@[grind =] lemma isKPhiContraction_iff {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} :
    IsKPhiContraction d φ k T ↔ 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ φ k (d x y) := Iff.rfl

lemma IsKPhiContraction.isKPhiLipschitz {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X}
    (hT : IsKPhiContraction d φ k T) : IsKPhiLipschitz d φ k T := ⟨hT.1, hT.2.2⟩

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is *$k$-$\varphi$ contractive* if $0 \le k < 1$ and
$d(x_{n + 1}, x_{n + 2}) \le \varphi(k, d(x_n, x_{n + 1}))$ for all $n$. -/
@[expose] def IsKPhiContractiveSeq (d : X → X → ℝ) (φ : ℝ → ℝ → ℝ) (k : ℝ) (x : ℕ → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ n : ℕ, d (x (n + 1)) (x (n + 2)) ≤ φ k (d (x n) (x (n + 1)))
lemma isKPhiContractiveSeq_def (d : X → X → ℝ) (φ : ℝ → ℝ → ℝ) (k : ℝ) (x : ℕ → X) :
    IsKPhiContractiveSeq d φ k x =
      (0 ≤ k ∧ k < 1 ∧ ∀ n : ℕ, d (x (n + 1)) (x (n + 2)) ≤ φ k (d (x n) (x (n + 1)))) := rfl
@[grind =] lemma isKPhiContractiveSeq_iff {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {x : ℕ → X} :
    IsKPhiContractiveSeq d φ k x ↔
      0 ≤ k ∧ k < 1 ∧ ∀ n : ℕ, d (x (n + 1)) (x (n + 2)) ≤ φ k (d (x n) (x (n + 1))) := Iff.rfl

theorem IsKPhiContractiveSeq.step_iterate_le {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {x : ℕ → X} (hx : IsKPhiContractiveSeq d φ k x)
    (hd : IsUpwardOMetric I a o d) (hφ : IsContractionControl a φ) (n : ℕ) :
    d (x n) (x (n + 1)) ≤ (φ k)^[n] (d (x 0) (x 1)) := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hx.2.2 n).trans (hφ.mono_right hx.1 (hd.a_le_dist (x n) (x (n + 1))) ih)

/-- The *contraction radius set* $C_\varphi$: all $k \ge 0$ such that for every $t \in I$ the
iterate sequence $(\varphi_k^{[j]}(t))_{j \in \mathbb{N}}$ has vanishing $o$-polygon tails at $a$.
-/
@[expose] def contractionRadiusSet (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Set ℝ :=
  {k : ℝ | 0 ≤ k ∧ ∀ t ∈ I, ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m →
    ∃ tr : BinaryTree Unit, tr.numLeaves = m - n ∧
      evalTreeAt o tr (fun j ↦ (φ k)^[j] t) n < a + ε}
lemma contractionRadiusSet_def (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    contractionRadiusSet I a o φ = {k : ℝ | 0 ≤ k ∧ ∀ t ∈ I, ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ n → n < m → ∃ tr : BinaryTree Unit, tr.numLeaves = m - n ∧
        evalTreeAt o tr (fun j ↦ (φ k)^[j] t) n < a + ε} := rfl
@[grind =] lemma mem_contractionRadiusSet_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {k : ℝ} :
    k ∈ contractionRadiusSet I a o φ ↔ 0 ≤ k ∧ ∀ t ∈ I, ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ n → n < m → ∃ tr : BinaryTree Unit, tr.numLeaves = m - n ∧
        evalTreeAt o tr (fun j ↦ (φ k)^[j] t) n < a + ε := Iff.rfl

private lemma evalTreeAt_const_eq_of_idem (o : ℝ → ℝ → ℝ) (a : ℝ) (hoa : o a a = a)
    (tr : BinaryTree Unit) (u : ℕ → ℝ) (k : ℕ)
    (hu : ∀ i, k ≤ i → i < k + tr.numLeaves → u i = a) : evalTreeAt o tr u k = a := by
  induction tr using BinaryTree.unitRecOn generalizing k with
  | base => exact hu k le_rfl (by simp)
  | ind l r ihl ihr =>
    simp only [evalTreeAt_node, BinaryTree.numLeaves] at hu ⊢
    rw [ihl k (fun i hi₁ _ ↦ hu i hi₁ (by omega)),
      ihr (k + l.numLeaves) (fun i _ _ ↦ hu i (by omega) (by omega)), hoa]

theorem zero_mem_contractionRadiusSet {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hI : IsUpward I a) (hoa : o a a = a) (hφ : IsContractionControl a φ) :
    0 ∈ contractionRadiusSet I a o φ := by
  refine ⟨le_rfl, fun t ht ε hε ↦ ⟨1, fun m n hn hnm ↦ ⟨fifoTree (m - n),
    numLeaves_fifoTree (by omega), ?_⟩⟩⟩
  rw [evalTreeAt_const_eq_of_idem o a hoa _ _ n fun i hi _ ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact hφ.zero_apply (hφ.iterate_a_le le_rfl (hI.le_of_mem ht) j)]
  linarith

theorem contractionRadiusSet_subset_Ico {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hI : IsUpward I a) (hI_ne : ∃ t₀ ∈ I, a < t₀) (hφ : IsContractionControl a φ) :
    contractionRadiusSet I a o φ ⊆ Set.Ico 0 1 := by
  intro k hk; refine ⟨hk.1, ?_⟩; by_contra hge; push Not at hge
  rcases hI_ne with ⟨t₀, ht₀I, ht₀⟩
  rcases hk.2 t₀ ht₀I (t₀ - a) (sub_pos.mpr ht₀) with ⟨N, hN⟩
  rcases hN (N + 1) N le_rfl (Nat.lt_succ_self N) with ⟨tr, hleaves, heval⟩
  have htr : tr = .nil := by
    cases tr with | nil => rfl | node _ l r =>
      have hl := l.numLeaves_pos; have hr := r.numLeaves_pos; simp at hleaves; omega
  subst htr; simp only [evalTreeAt_nil] at heval
  have hge_t₀ : ∀ j : ℕ, t₀ ≤ (φ k)^[j] t₀ := fun j ↦ by
    induction j with | zero => simp | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hφ.le_apply hge ((hI.le_of_mem ht₀I).trans ih))
  linarith [hge_t₀ N]

theorem contractionRadiusSet_downward {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hI : IsUpward I a) (hφ : IsContractionControl a φ) (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hφ_maps : ∀ k ≥ 0, Set.MapsTo (φ k) I I) (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I →
      v₁ ∈ I → v₂ ∈ I → u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    {k k' : ℝ} (hk : k ∈ contractionRadiusSet I a o φ) (hk'0 : 0 ≤ k') (hk'k : k' ≤ k) :
    k' ∈ contractionRadiusSet I a o φ := by
  refine ⟨hk'0, fun t ht ε hε ↦ ?_⟩
  rcases hk.2 t ht ε hε with ⟨N, hN⟩; refine ⟨N, fun m n hn hnm ↦ ?_⟩
  rcases hN m n hn hnm with ⟨tr, hleaves, heval⟩
  exact ⟨tr, hleaves, (evalTreeAt_mono hclosed hmono tr
    (fun j _ _ ↦ (hφ_maps k' hk'0).iterate j ht) (fun j _ _ ↦ (hφ_maps k hk.1).iterate j ht)
    (fun j _ _ ↦ hφ.iterate_mono_left hk'0 hk'k (hI.le_of_mem ht) j)).trans_lt heval⟩

theorem ordConnected_contractionRadiusSet {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hI : IsUpward I a) (hφ : IsContractionControl a φ) (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hφ_maps : ∀ k ≥ 0, Set.MapsTo (φ k) I I) (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I →
      v₁ ∈ I → v₂ ∈ I → u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂) :
    (contractionRadiusSet I a o φ).OrdConnected :=
  ⟨fun _ hk₁ _ hk₂ _ hmem ↦
    contractionRadiusSet_downward hI hφ hclosed hφ_maps hmono hk₂ (hk₁.1.trans hmem.1) hmem.2⟩

private lemma evalTreeAt_lifoTree_phi_le {I : Set ℝ} {o : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I →
      v₁ ∈ I → v₂ ∈ I → u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    {k : ℝ} (hk : k ∈ Set.Ico (0 : ℝ) 1) (hφ_maps : ∀ k ≥ 0, Set.MapsTo (φ k) I I)
    (hE1 : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ u ∈ I, ∀ v ∈ I, o (φ k u) (φ k v) ≤ φ k (o u v)) :
    ∀ (r : ℕ) (u : ℕ → ℝ) (j : ℕ), (∀ i, j ≤ i → i < j + (r + 1) → u i ∈ I) →
      evalTreeAt o (lifoTree (r + 1)) (fun i ↦ φ k (u i)) j ≤
        φ k (evalTreeAt o (lifoTree (r + 1)) u j)
  | 0, u, j, _ => by simp
  | r + 1, u, j, hu => by
    rw [lifoTree_succ_succ, evalTreeAt_node, evalTreeAt_nil, BinaryTree.numLeaves,
      evalTreeAt_node, evalTreeAt_nil]
    have hj : u j ∈ I := hu j le_rfl (by omega)
    have hrec : ∀ i, j + 1 ≤ i → i < (j + 1) + (r + 1) → u i ∈ I :=
      fun i _ _ ↦ hu i (by omega) (by omega)
    have hR : evalTreeAt o (lifoTree (r + 1)) u (j + 1) ∈ I :=
      evalTreeAt_mem hclosed (lifoTree (r + 1)) fun i hi₁ hi₂ ↦ by
        rw [numLeaves_lifoTree (Nat.succ_pos r)] at hi₂; exact hrec i hi₁ hi₂
    exact (hmono _ _ _ _ (hφ_maps k hk.1 hj) (hφ_maps k hk.1 hj)
      (evalTreeAt_mem hclosed (lifoTree (r + 1)) fun i hi₁ hi₂ ↦ by
        rw [numLeaves_lifoTree (Nat.succ_pos r)] at hi₂; exact hφ_maps k hk.1 (hrec i hi₁ hi₂))
      (hφ_maps k hk.1 hR) le_rfl
      (evalTreeAt_lifoTree_phi_le hclosed hmono hk hφ_maps hE1 r u (j + 1) hrec)).trans
      (hE1 k hk (u j) hj _ hR)

/-- Under $(E_1)$ and $(E_2)$, every $k \in [0, 1)$ belongs to $C_\varphi$. -/
theorem Ico_subset_contractionRadiusSet_of_E1_E2 {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} (hI : IsUpward I a) (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (hφ : IsContractionControl a φ) (hφ_maps : ∀ k ≥ 0, Set.MapsTo (φ k) I I)
    (hE1 : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ u ∈ I, ∀ v ∈ I, o (φ k u) (φ k v) ≤ φ k (o u v))
    (hE2 : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ I, ∃ M ∈ I, t ≤ M ∧ o t (φ k M) ≤ M) :
    Set.Ico (0 : ℝ) 1 ⊆ contractionRadiusSet I a o φ := by
  intro k hk; refine ⟨hk.1, fun t ht ε hε ↦ ?_⟩
  rcases hE2 k hk t ht with ⟨M, hMI, htM, hoM⟩
  have hmem : ∀ j : ℕ, (φ k)^[j] t ∈ I := fun j ↦ (hφ_maps k hk.1).iterate j ht
  have hsh : ∀ (r n : ℕ), evalTreeAt o (lifoTree (r + 1)) (fun j ↦ (φ k)^[j] t) n ≤
      (φ k)^[n] (evalTreeAt o (lifoTree (r + 1)) (fun j ↦ (φ k)^[j] t) 0) := fun r n ↦ by
    induction n with | zero => simp | succ n ih =>
      have hseq : evalTreeAt o (lifoTree (r + 1)) (fun j ↦ (φ k)^[j] t) (n + 1) =
          evalTreeAt o (lifoTree (r + 1)) (fun j ↦ φ k ((φ k)^[j] t)) n := by
        rw [← evalTreeAt_shift o (lifoTree (r + 1)) (fun j ↦ (φ k)^[j] t) n 1]
        exact evalTreeAt_congr o _ fun i _ _ ↦ by
          simpa [add_comm i 1] using Function.iterate_succ_apply' (φ k) i t
      rw [hseq, Function.iterate_succ_apply']
      exact (evalTreeAt_lifoTree_phi_le hclosed hmono hk hφ_maps hE1 r _ n fun i _ _ ↦
        hmem i).trans (hφ.mono_right hk.1 (hI.le_of_mem
          (evalTreeAt_mem hclosed (lifoTree (r + 1)) (k := n) fun i _ _ ↦ hmem i)) ih)
  have hM : ∀ r : ℕ, evalTreeAt o (lifoTree (r + 1)) (fun j ↦ (φ k)^[j] t) 0 ≤ M := fun r ↦ by
    induction r with | zero => simpa using htM | succ r ih =>
      rw [lifoTree_succ_succ, evalTreeAt_node, evalTreeAt_nil, BinaryTree.numLeaves, zero_add]
      have h1 := hsh r 1; simp only [Function.iterate_one] at h1
      exact (hmono _ _ _ _ ht ht (evalTreeAt_mem hclosed _ (k := 1) fun i _ _ ↦ hmem i)
        (hφ_maps k hk.1 hMI) le_rfl (h1.trans (hφ.mono_right hk.1 (hI.le_of_mem
          (evalTreeAt_mem hclosed _ (k := 0) fun i _ _ ↦ hmem i)) ih))).trans hoM
  rcases Metric.tendsto_atTop.mp (hφ.tendsto_iterate hk.1 hk.2 (hI.le_of_mem hMI)) ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hn hnm ↦ ⟨lifoTree (m - n), numLeaves_lifoTree (by omega), ?_⟩⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m - n = r + 1 := ⟨m - n - 1, by omega⟩; rw [hr]
  have hle2 := hφ.iterate_mono hk.1
    (hI.le_of_mem (evalTreeAt_mem hclosed _ (k := 0) fun i _ _ ↦ hmem i)) (hM r) n
  have hd := hN n hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hφ.iterate_a_le hk.1 (hI.le_of_mem hMI) n))]
    at hd
  linarith [hsh r n]

/-- Characterization $C_\varphi = [0, 1)$ under $(E_1)$ and $(E_2)$. -/
theorem contractionRadiusSet_eq_Ico_of_E1_E2 {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} (hI : IsUpward I a) (hI_ne : ∃ t₀ ∈ I, a < t₀)
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I →
      v₁ ∈ I → v₂ ∈ I → u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (hφ : IsContractionControl a φ) (hφ_maps : ∀ k ≥ 0, Set.MapsTo (φ k) I I)
    (hE1 : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ u ∈ I, ∀ v ∈ I, o (φ k u) (φ k v) ≤ φ k (o u v))
    (hE2 : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ I, ∃ M ∈ I, t ≤ M ∧ o t (φ k M) ≤ M) :
    contractionRadiusSet I a o φ = Set.Ico 0 1 :=
  Subset.antisymm (contractionRadiusSet_subset_Ico hI hI_ne hφ)
    (Ico_subset_contractionRadiusSet_of_E1_E2 hI hclosed hmono hφ hφ_maps hE1 hE2)

private def blockTree (M n : ℕ) : BinaryTree Unit :=
  if M = 0 then .nil else if n ≤ M then dyadicTree n
  else .node () (dyadicTree M) (blockTree M (n - M))
decreasing_by omega

private lemma numLeaves_blockTree {M : ℕ} (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    (blockTree M n).numLeaves = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    unfold blockTree; rw [ite_eq_right (by omega)]; split_ifs with hle
    · exact numLeaves_dyadicTree hn
    · simp only [BinaryTree.numLeaves]
      rw [numLeaves_dyadicTree hM, ih (n - M) (by omega) (by omega)]; omega

private lemma geom_sum_range_le_inv {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (L : ℕ) :
    ∑ i ∈ Finset.range L, k ^ i ≤ 1 / (1 - k) := by
  rw [le_div_iff₀ (sub_pos.mpr hk1)]
  have hid : (∑ i ∈ Finset.range L, k ^ i) * (1 - k) = 1 - k ^ L := by
    induction L with | zero => simp | succ L ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [hid]; linarith [pow_nonneg hk0 L]

private lemma evalTreeAt_bMetric_blockTree_le {s k t : ℝ} (hs : 1 ≤ s) (hk0 : 0 ≤ k)
    (hk1 : k < 1) (ht : 0 ≤ t) {u : ℕ → ℝ} (hu_nn : ∀ j, 0 ≤ u j)
    (hu_le : ∀ j, u j ≤ k ^ j * t) {p : ℕ} (hsk : s * k ^ (2 ^ p) < 1)
    {len : ℕ} (hlen : 1 ≤ len) (n : ℕ) :
    evalTreeAt (fun x y ↦ s * (x + y)) (blockTree (2 ^ p) len) u n ≤
      (s / (1 - s * k ^ (2 ^ p))) * (s ^ p * t / (1 - k)) * k ^ n := by
  have hM : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 zero_lt_two
  have h1sk : 0 < 1 - s * k ^ (2 ^ p) := sub_pos.mpr hsk
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hC : 0 ≤ s ^ p * t / (1 - k) := div_nonneg (mul_nonneg (pow_nonneg hs0 p) ht) h1k.le
  have hdyad : ∀ {L : ℕ}, 1 ≤ L → L ≤ 2 ^ p → ∀ j : ℕ,
      evalTreeAt (fun x y ↦ s * (x + y)) (dyadicTree L) u j ≤ (s ^ p * t / (1 - k)) * k ^ j :=
    fun {L} hL1 hLM j ↦ by
      have h2 : ∑ i ∈ Finset.range L, u (j + i) ≤ (t / (1 - k)) * k ^ j := calc
        ∑ i ∈ Finset.range L, u (j + i) ≤ ∑ i ∈ Finset.range L, k ^ (j + i) * t :=
          Finset.sum_le_sum fun i _ ↦ hu_le (j + i)
        _ = t * k ^ j * ∑ i ∈ Finset.range L, k ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
        _ ≤ t * k ^ j * (1 / (1 - k)) := mul_le_mul_of_nonneg_left
          (geom_sum_range_le_inv hk0 hk1 L) (mul_nonneg ht (pow_nonneg hk0 j))
        _ = (t / (1 - k)) * k ^ j := by ring
      exact (evalTreeAt_bMetric_dyadicTree_le_pow hs hL1 hLM u hu_nn j).trans
        ((mul_le_mul_of_nonneg_left h2 (pow_nonneg hs0 p)).trans_eq (by ring))
  induction len using Nat.strong_induction_on generalizing n with | ind len ih =>
    unfold blockTree; rw [ite_eq_right (by omega)]; split_ifs with hle
    · have hfac : 1 ≤ s / (1 - s * k ^ (2 ^ p)) := by
        rw [one_le_div h1sk]; linarith [mul_nonneg hs0 (pow_nonneg hk0 (2 ^ p))]
      have hle' := mul_le_mul_of_nonneg_right hfac (mul_nonneg hC (pow_nonneg hk0 n))
      linarith [hdyad hlen hle n]
    · rw [evalTreeAt_node, numLeaves_dyadicTree hM]
      have hstep := mul_le_mul_of_nonneg_left
        (add_le_add (hdyad hM le_rfl n) (ih (len - 2 ^ p) (by omega) (by omega) (n + 2 ^ p))) hs0
      refine hstep.trans_eq ?_; rw [pow_add]; field_simp [h1sk.ne', h1k.ne']; ring

/-- For $b$-metric scaling $o(u, v) = s(u + v)$ with $s \ge 1$ on $I = [0, \infty)$ ($a = 0$),
any contraction control function satisfying $\varphi(k, t) \le k t$ for $k \in [0, 1)$ and
$t \ge 0$ satisfies $C_\varphi = [0, 1)$. -/
theorem contractionRadiusSet_bMetric_eq_Ico {s : ℝ} {φ : ℝ → ℝ → ℝ} (hs : 1 ≤ s)
    (hφ : IsContractionControl 0 φ) (hφ_le : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ t ≥ 0, φ k t ≤ k * t) :
    contractionRadiusSet (Set.Ici 0) 0 (fun u v ↦ s * (u + v)) φ = Set.Ico 0 1 := by
  refine Subset.antisymm
    (contractionRadiusSet_subset_Ico Subset.rfl ⟨1, zero_le_one, zero_lt_one⟩ hφ)
    fun k hk ↦ ⟨hk.1, fun t ht ε hε ↦ ?_⟩
  have ht0 : 0 ≤ t := ht; have hnn : ∀ j : ℕ, 0 ≤ (φ k)^[j] t := fun j ↦ hφ.iterate_a_le hk.1 ht0 j
  have hle : ∀ j : ℕ, (φ k)^[j] t ≤ k ^ j * t := fun j ↦ by
    induction j with | zero => simp | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hφ_le k hk _ (hnn j)).trans ((mul_le_mul_of_nonneg_left ih hk.1).trans_eq (by ring))
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hs0) hk.2 with ⟨p, hp⟩
  have hsk : s * k ^ (2 ^ p) < 1 := by
    have hlt := (pow_le_pow_of_le_one hk.1 hk.2.le (Nat.lt_two_pow_self (n := p)).le).trans_lt hp
    linarith [(lt_div_iff₀ hs0).mp hlt]
  let C : ℝ := (s / (1 - s * k ^ (2 ^ p))) * (s ^ p * t / (1 - k))
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hs0.le (sub_pos.mpr hsk).le)
    (div_nonneg (mul_nonneg (pow_nonneg hs0.le p) ht0) (sub_pos.mpr hk.2).le)
  have hC_lim : Filter.Tendsto (fun n : ℕ ↦ C * k ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hk.1 hk.2)
  rcases Metric.tendsto_atTop.mp hC_lim ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hn hnm ↦ ⟨blockTree (2 ^ p) (m - n),
    numLeaves_blockTree (Nat.one_le_pow p 2 zero_lt_two) (by omega), ?_⟩⟩
  have hb := evalTreeAt_bMetric_blockTree_le hs hk.1 hk.2 ht0 hnn hle hsk (Nat.sub_pos_of_lt hnm) n
  have hd := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (pow_nonneg hk.1 n))] at hd; linarith

/-- For $b$-metric scaling with $s > 1$ and any $k \ge 1 / s$ and $t > 0$, condition $(E_2)$
fails: no $M \ge t$ satisfies $s(t + k M) \le M$. -/
theorem bMetric_not_E2_of_one_lt {s k t : ℝ} (hs : 1 < s) (hk : 1 / s ≤ k) (ht : 0 < t) :
    ¬ ∃ M : ℝ, t ≤ M ∧ s * (t + k * M) ≤ M := by
  rintro ⟨M, htM, hle⟩
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hskM : M ≤ s * (k * M) := (one_mul M).symm.trans_le
    ((mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hs0).mp hk])
      (ht.le.trans htM)).trans_eq (mul_assoc s k M))
  linarith [mul_pos hs0 ht]

end ContractionRadius

/-! ### Section 3: $O$-Metric Banach Contraction Principle -/

section BanachPrinciple

variable {X : Type*}

private theorem isOCauchy_iterate_of_step_le {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} (hd : IsUpwardOMetric I a o d) (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    {T : X → X} (x₀ : X) {u : ℕ → ℝ} (hu_mem : ∀ j : ℕ, u j ∈ I)
    (hstep : ∀ i : ℕ, d (T^[i] x₀) (T^[i + 1] x₀) ≤ u i)
    (htail : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m →
      ∃ tr : BinaryTree Unit, tr.numLeaves = m - n ∧ evalTreeAt o tr u n < a + ε) :
    IsOCauchy d a (fun n ↦ T^[n] x₀) := by
  rw [isOCauchy_iff_eps]; intro ε hε
  rcases htail ε hε with ⟨N, hN⟩; refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hbound : ∀ {p q : ℕ}, N ≤ p → p < q → d (T^[p] x₀) (T^[q] x₀) < a + ε :=
    fun {p q} hp hpq ↦ by
    rcases hN q p hp hpq with ⟨tr, hleaves, heval⟩
    have hpoly := hd.isOMetric.polygon_inequality hclosed hmono tr (fun i ↦ T^[i] x₀) p
    rw [hleaves, Nat.add_sub_cancel' hpq.le] at hpoly
    exact (hpoly.trans (evalTreeAt_mono hclosed hmono tr (k := p)
      (fun i _ _ ↦ hd.isOMetric.dist_mem _ _) (fun j _ _ ↦ hu_mem j)
      (fun i _ _ ↦ hstep i))).trans_lt heval
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist _ _)), sub_lt_iff_lt_add']; exact hbound hm hmn
  · simpa [hd.isOMetric.self] using hε
  · rw [hd.isOMetric.symm (T^[m] x₀) (T^[n] x₀),
      abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist _ _)), sub_lt_iff_lt_add']; exact hbound hn hnm

/-- Uniqueness of fixed points for any $k$-$\varphi$ contraction on an upward $O$-metric space. -/
theorem IsKPhiContraction.eq_of_isFixedPt {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X}
    (hT : IsKPhiContraction d φ k T) (hd : IsUpwardOMetric I a o d)
    (hφ : IsContractionControl a φ) {p q : X}
    (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) : p = q := by
  by_contra hne
  exact (hφ.apply_lt hT.1 hT.2.1 (hd.a_lt_dist_of_ne hne)).not_ge
    (by simpa [hp.eq, hq.eq] using hT.2.2 p q)

/-- Every Picard orbit of a $k$-$\varphi$ Lipschitz map with $k \in C_\varphi$ on an upward
$O$-metric space (with $o$ closed and coordinatewise nondecreasing on $I$) is $O$-Cauchy. -/
theorem IsKPhiLipschitz.isOCauchy_iterate {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X}
    (hT : IsKPhiLipschitz d φ k T) (hd : IsUpwardOMetric I a o d)
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I →
      v₁ ∈ I → v₂ ∈ I → u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (hφ : IsContractionControl a φ) (hk : k ∈ contractionRadiusSet I a o φ) (x₀ : X) :
    IsOCauchy d a (fun n ↦ T^[n] x₀) := by
  by_cases hI_ne : ∃ t₀ ∈ I, a < t₀
  · refine isOCauchy_iterate_of_step_le hd hclosed hmono x₀
      (fun j ↦ hd.isOMetric.ordConnected.out hd.isOMetric.a_mem (hd.isOMetric.dist_mem _ _)
        ⟨hφ.iterate_a_le hT.1 (hd.a_le_dist _ _) j,
          hφ.iterate_le_self hT.1 (contractionRadiusSet_subset_Ico hd.isUpward hI_ne hφ hk).2
            (hd.a_le_dist _ _) j⟩)
      (fun i ↦ by
        induction i with | zero => simp | succ i ih =>
          simpa only [Function.iterate_succ_apply'] using
            (hT.2 (T^[i] x₀) (T^[i + 1] x₀)).trans (hφ.mono_right hT.1 (hd.a_le_dist _ _) ih))
      (hk.2 (d x₀ (T x₀)) (hd.isOMetric.dist_mem _ _))
  · push Not at hI_ne
    have hfix0 : T x₀ = x₀ := (hd.isOMetric.eq_a_iff.mp (le_antisymm
      (hI_ne _ (hd.isOMetric.dist_mem _ _)) (hd.a_le_dist _ _))).symm
    have hconst : (fun n ↦ T^[n] x₀) = fun _ ↦ x₀ := by
      ext n; induction n with | zero => rfl | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hfix0]
    rw [hconst]; exact hd.isOMetric.isOCauchy_const x₀

/-- Every $O$-limit of a Picard orbit of a $k$-$\varphi$ contraction under $(U_1)$ is a fixed
point of $T$. -/
theorem IsKPhiContraction.isFixedPt_of_oConverges_iterate {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X}
    (hT : IsKPhiContraction d φ k T) (hd : IsUpwardOMetric I a o d)
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hφ : IsContractionControl a φ) {x₀ p : X}
    (hp : OConverges d a (fun n ↦ T^[n] x₀) p) : Function.IsFixedPt T p := by
  have ht1 : Filter.Tendsto (fun n ↦ d p (T^[n + 1] x₀)) Filter.atTop (nhds a) := by
    simpa only [hd.isOMetric.symm p] using oConverges_iff.mp (hp.shift 1)
  have ht2 : Filter.Tendsto (fun n ↦ d (T^[n + 1] x₀) (T p)) Filter.atTop (nhds a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (oConverges_iff.mp hp)
      (fun n ↦ hd.a_le_dist _ _) fun n ↦ by
        rw [Function.iterate_succ_apply']
        exact (hT.2.2 (T^[n] x₀) p).trans (hφ.apply_le_self hT.1 hT.2.1 (hd.a_le_dist _ _))
  have hlim : Filter.Tendsto (fun n ↦ o (d p (T^[n + 1] x₀)) (d (T^[n + 1] x₀) (T p)))
      Filter.atTop (nhds a) := by
    rw [← hoa]; exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht1.prodMk_nhds ht2) (Filter.Eventually.of_forall fun _ ↦
        ⟨hd.isOMetric.dist_mem _ _, hd.isOMetric.dist_mem _ _⟩))
  exact (hd.isOMetric.eq_a_iff.mp (le_antisymm (ge_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ hd.isOMetric.triangle _ _ _))
    (hd.a_le_dist _ _))).symm

/-- $O$-metric Banach contraction principle: every $k$-$\varphi$ contraction with $k \in C_\varphi$
on a nonempty $O$-complete upward $O$-metric space satisfying $(U_1)$ admits a unique fixed point.
-/
theorem IsKPhiContraction.existsUnique_fixedPt [Nonempty X] {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} (hT : IsKPhiContraction d φ k T)
    (hd : IsUpwardOMetric I a o d) (hc : IsOComplete d a) (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hφ : IsContractionControl a φ) (hk : k ∈ contractionRadiusSet I a o φ) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases (isOComplete_iff.mp hc (fun n ↦ T^[n] x₀)).mp
      (hT.isKPhiLipschitz.isOCauchy_iterate hd hclosed hmono hφ hk x₀) with ⟨p, hp⟩
  have hfix := hT.isFixedPt_of_oConverges_iterate hd hcont hoa hφ hp
  exact ⟨p, hfix, fun q hq ↦ hT.eq_of_isFixedPt hd hφ hq hfix⟩

namespace IsKPhiContraction

section FixedPointAPI

variable [Nonempty X] {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
  {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} (hT : IsKPhiContraction d φ k T)
  (hd : IsUpwardOMetric I a o d) (hc : IsOComplete d a) (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
  (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
    u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
  (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
  (hφ : IsContractionControl a φ) (hk : k ∈ contractionRadiusSet I a o φ)

/-- Distinguished unique fixed point given by the $O$-metric Banach contraction principle. -/
@[expose] noncomputable def fixedPoint : X :=
  (hT.existsUnique_fixedPt hd hc hclosed hmono hcont hoa hφ hk).choose
lemma fixedPoint_def : hT.fixedPoint hd hc hclosed hmono hcont hoa hφ hk =
    (hT.existsUnique_fixedPt hd hc hclosed hmono hcont hoa hφ hk).choose := rfl
theorem isFixedPt_fixedPoint :
    Function.IsFixedPt T (hT.fixedPoint hd hc hclosed hmono hcont hoa hφ hk) :=
  (hT.existsUnique_fixedPt hd hc hclosed hmono hcont hoa hφ hk).choose_spec.1
theorem eq_fixedPoint_of_isFixedPt {q : X} (hq : Function.IsFixedPt T q) :
    q = hT.fixedPoint hd hc hclosed hmono hcont hoa hφ hk :=
  (hT.existsUnique_fixedPt hd hc hclosed hmono hcont hoa hφ hk).choose_spec.2 q hq
theorem tendsto_iterate_fixedPoint (x₀ : X) :
    OConverges d a (fun n ↦ T^[n] x₀) (hT.fixedPoint hd hc hclosed hmono hcont hoa hφ hk) := by
  rcases (isOComplete_iff.mp hc (fun n ↦ T^[n] x₀)).mp
      (hT.isKPhiLipschitz.isOCauchy_iterate hd hclosed hmono hφ hk x₀) with ⟨p, hp⟩
  rwa [← hT.eq_fixedPoint_of_isFixedPt hd hc hclosed hmono hcont hoa hφ hk
    (hT.isFixedPt_of_oConverges_iterate hd hcont hoa hφ hp)]

end FixedPointAPI

/-- $O$-metric Banach contraction principle under $(E_1)$ and $(E_2)$. -/
theorem existsUnique_fixedPt_of_E1_E2 [Nonempty X] {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {d : X → X → ℝ} {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} (hT : IsKPhiContraction d φ k T)
    (hd : IsUpwardOMetric I a o d) (hc : IsOComplete d a) (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I)
    (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I → v₁ ∈ I → v₂ ∈ I →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hφ : IsContractionControl a φ) (hφ_maps : ∀ k ≥ 0, Set.MapsTo (φ k) I I)
    (hE1 : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ u ∈ I, ∀ v ∈ I, o (φ k u) (φ k v) ≤ φ k (o u v))
    (hE2 : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ I, ∃ M ∈ I, t ≤ M ∧ o t (φ k M) ≤ M) :
    ∃! p : X, Function.IsFixedPt T p :=
  hT.existsUnique_fixedPt hd hc hclosed hmono hcont hoa hφ
    (Ico_subset_contractionRadiusSet_of_E1_E2 hd.isUpward hclosed hmono hφ hφ_maps hE1 hE2
      ⟨hT.1, hT.2.1⟩)

/-- $O$-metric Banach contraction principle on any complete Bakhtin–Czerwik $b$-metric space
when $\varphi(k, t) \le k t$ for $k \in [0, 1)$ and $t \ge 0$. -/
theorem existsUnique_fixedPt_bMetric [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    {φ : ℝ → ℝ → ℝ} {k : ℝ} {T : X → X} (hd : BMetric.IsBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsKPhiContraction d φ k T) (hφ : IsContractionControl 0 φ)
    (hφ_le : ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ t ≥ 0, φ k t ≤ k * t) :
    ∃! p : X, Function.IsFixedPt T p := by
  have hk : k ∈ contractionRadiusSet (Set.Ici 0) 0 (fun u v ↦ s * (u + v)) φ := by
    rw [contractionRadiusSet_bMetric_eq_Ico hd.one_le hφ hφ_le]; exact ⟨hT.1, hT.2.1⟩
  exact hT.existsUnique_fixedPt (isOMetric_of_isBMetric hd) ((isOComplete_bMetric_iff hd).mpr hc)
    (fun _ hu _ hv ↦ mul_nonneg hd.s_nonneg (add_nonneg hu hv))
    (fun _ _ _ _ _ _ _ _ hu hv ↦ mul_le_mul_of_nonneg_left (add_le_add hu hv) hd.s_nonneg)
    (continuousAt_const.mul (continuousAt_fst.add continuousAt_snd)).continuousWithinAt
    (by ring) hφ hk

end IsKPhiContraction

end BanachPrinciple

/-! ### Section 4: $\alpha$-Admissibility, $\Psi_{\mathbf{o}}$ Series, and $\alpha$-$\psi$
Fixed-Point Theorems -/

section AlphaPsi

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is *$\alpha$-admissible* if $\alpha(x, y) \ge 1$ implies
$\alpha(T(x), T(y)) \ge 1$ for all $x, y \in X$. -/
@[expose] def IsAlphaAdmissible (α : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y)
lemma isAlphaAdmissible_def (α : X → X → ℝ) (T : X → X) :
    IsAlphaAdmissible α T = (∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y)) := rfl
@[grind =] lemma isAlphaAdmissible_iff {α : X → X → ℝ} {T : X → X} :
    IsAlphaAdmissible α T ↔ ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y) := Iff.rfl

lemma IsAlphaAdmissible.iterate {α : X → X → ℝ} {T : X → X} (hα : IsAlphaAdmissible α T)
    {x y : X} (hxy : 1 ≤ α x y) (n : ℕ) : 1 ≤ α (T^[n] x) (T^[n] y) := by
  induction n with | zero => exact hxy | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hα _ _ ih

lemma IsAlphaAdmissible.iterate_pair {α : X → X → ℝ} {T : X → X} (hα : IsAlphaAdmissible α T)
    {x : X} (hx : 1 ≤ α x (T x)) (n : ℕ) : 1 ≤ α (T^[n] x) (T^[n + 1] x) := by
  simpa only [Function.iterate_succ_apply] using hα.iterate hx n

/-- The series class $\Psi_{\mathbf{o}}(I, a)$: nondecreasing self-maps $\psi : I \to I$ whose
orbits $(\psi^{[j]}(t))_{j \in \mathbb{N}}$ have vanishing $o$-polygon tails at $a$. -/
@[expose] def IsPsiSeries (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) : Prop :=
  MonotoneOn ψ I ∧ Set.MapsTo ψ I I ∧ ∀ t ∈ I, ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m →
    ∃ tr : BinaryTree Unit, tr.numLeaves = m - n ∧ evalTreeAt o tr (fun j ↦ ψ^[j] t) n < a + ε
lemma isPsiSeries_def (I : Set ℝ) (a : ℝ) (o : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) :
    IsPsiSeries I a o ψ = (MonotoneOn ψ I ∧ Set.MapsTo ψ I I ∧ ∀ t ∈ I, ∀ ε > 0, ∃ N : ℕ,
      ∀ m n : ℕ, N ≤ n → n < m → ∃ tr : BinaryTree Unit, tr.numLeaves = m - n ∧
        evalTreeAt o tr (fun j ↦ ψ^[j] t) n < a + ε) := rfl
@[grind =] lemma isPsiSeries_iff {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} :
    IsPsiSeries I a o ψ ↔ MonotoneOn ψ I ∧ Set.MapsTo ψ I I ∧ ∀ t ∈ I, ∀ ε > 0, ∃ N : ℕ,
      ∀ m n : ℕ, N ≤ n → n < m → ∃ tr : BinaryTree Unit, tr.numLeaves = m - n ∧
        evalTreeAt o tr (fun j ↦ ψ^[j] t) n < a + ε := Iff.rfl

namespace IsPsiSeries

section API

variable {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiSeries I a o ψ)
include hψ

lemma monotoneOn : MonotoneOn ψ I := hψ.1
lemma mapsTo : Set.MapsTo ψ I I := hψ.2.1
lemma iterate_mem {t : ℝ} (ht : t ∈ I) (n : ℕ) : ψ^[n] t ∈ I := hψ.mapsTo.iterate n ht

theorem tendsto_iterate (hI : IsUpward I a) {t : ℝ} (ht : t ∈ I) :
    Filter.Tendsto (fun n ↦ ψ^[n] t) Filter.atTop (nhds a) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases hψ.2.2 t ht ε hε with ⟨N, hN⟩; refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN (n + 1) n hn (Nat.lt_succ_self n) with ⟨tr, hleaves, heval⟩
  have htr : tr = .nil := by
    cases tr with | nil => rfl | node _ l r =>
      have hl := l.numLeaves_pos; have hr := r.numLeaves_pos; simp at hleaves; omega
  subst htr; simp only [evalTreeAt_nil] at heval
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hI.le_of_mem (hψ.iterate_mem ht n)))]; linarith

theorem le_self_of_mem (hI : IsUpward I a) {t : ℝ} (ht : t ∈ I) : a ≤ ψ t ∧ ψ t ≤ t := by
  refine ⟨hI.le_of_mem (hψ.mapsTo ht), ?_⟩; by_contra hlt; push Not at hlt
  have hincr : ∀ n : ℕ, ψ t ≤ ψ^[n + 1] t := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hψ.monotoneOn ht (hψ.iterate_mem ht (n + 1)) ((le_of_lt hlt).trans ih)
  linarith [ge_of_tendsto ((hψ.tendsto_iterate hI ht).comp (Filter.tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall hincr), hI.le_of_mem ht]

theorem lt_self_of_lt (hI : IsUpward I a) {t : ℝ} (ht : t ∈ I) (hat : a < t) : ψ t < t := by
  by_contra hge; push Not at hge
  have hincr : ∀ n : ℕ, t ≤ ψ^[n] t := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Function.iterate_succ_apply']; exact hge.trans (hψ.monotoneOn ht (hψ.iterate_mem ht n) ih)
  linarith [ge_of_tendsto (hψ.tendsto_iterate hI ht) (Filter.Eventually.of_forall hincr)]

lemma apply_a (hI : IsUpward I a) (ha : a ∈ I) : ψ a = a :=
  le_antisymm (hψ.le_self_of_mem hI ha).2 (hψ.le_self_of_mem hI ha).1

theorem tendsto_nhdsWithin_a (hI : IsUpward I a) : Filter.Tendsto ψ (nhdsWithin a I) (nhds a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds continuous_id.continuousWithinAt
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ ht ↦ (hψ.le_self_of_mem hI ht).1)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ ht ↦ (hψ.le_self_of_mem hI ht).2)

end API

theorem of_contractionControl_mem_contractionRadiusSet {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {k : ℝ} (hI : IsUpward I a) (hφ : IsContractionControl a φ)
    (hφ_maps : ∀ k ≥ 0, Set.MapsTo (φ k) I I) (hk : k ∈ contractionRadiusSet I a o φ) :
    IsPsiSeries I a o (φ k) :=
  ⟨fun _ ht₁ _ _ h ↦ hφ.mono_right hk.1 (hI.le_of_mem ht₁) h, hφ_maps k hk.1, hk.2⟩

end IsPsiSeries

/-- Under addition on $[0, \infty)$ ($a = 0$), $\psi \in \Psi_+$ holds iff $\psi$ is monotone,
maps $[0, \infty)$ into $[0, \infty)$, and $\sum_{n=0}^\infty \psi^{[n]}(t) < \infty$. -/
theorem isPsiSeries_add_iff_summable {ψ : ℝ → ℝ} :
    IsPsiSeries (Set.Ici 0) 0 (· + ·) ψ ↔ MonotoneOn ψ (Set.Ici 0) ∧
      Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0) ∧ ∀ t ≥ 0, Summable (fun n ↦ ψ^[n] t) := by
  have hdiff : ∀ (t : ℝ) (p q : ℕ), p ≤ q → ∑ j ∈ Finset.range q, ψ^[j] t -
      ∑ j ∈ Finset.range p, ψ^[j] t = ∑ i ∈ Finset.range (q - p), ψ^[p + i] t :=
    fun t p q hpq ↦ by (conv_lhs => rw [← Nat.add_sub_of_le hpq, Finset.sum_range_add]); ring
  refine ⟨fun hψ ↦ ⟨hψ.1, hψ.2.1, fun t ht ↦ ?_⟩, fun ⟨hmono, hmaps, hsum⟩ ↦ ⟨hmono, hmaps, ?_⟩⟩
  · have hnn : ∀ j : ℕ, 0 ≤ ψ^[j] t := fun j ↦ hψ.iterate_mem ht j
    have hcauchy : CauchySeq (fun n ↦ ∑ j ∈ Finset.range n, ψ^[j] t) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      rcases hψ.2.2 t ht ε hε with ⟨N, hN⟩; refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hpair : ∀ {p q : ℕ}, N ≤ p → p ≤ q →
          |∑ j ∈ Finset.range q, ψ^[j] t - ∑ j ∈ Finset.range p, ψ^[j] t| < ε :=
        fun {p q} hp hpq ↦ by
          rcases eq_or_lt_of_le hpq with rfl | hlt; · simpa using hε
          rcases hN q p hp hlt with ⟨tr, hl, hev⟩; rw [evalTreeAt_add, hl] at hev
          rw [hdiff t p q hpq, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn (p + i))]; linarith
      rcases le_total m n with hmn | hnm
      · simpa [Real.dist_eq, abs_sub_comm] using hpair hm hmn
      · simpa [Real.dist_eq] using hpair hn hnm
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L, hL⟩
    exact ⟨L, (hasSum_iff_tendsto_nat_of_nonneg hnn L).mpr hL⟩
  · intro t ht ε hε
    have hnn : ∀ j : ℕ, 0 ≤ ψ^[j] t := fun j ↦ hmaps.iterate j ht
    rcases hsum t ht with ⟨L, hL⟩
    rcases Metric.cauchySeq_iff.mp ((hasSum_iff_tendsto_nat_of_nonneg hnn L).mp hL).cauchySeq ε hε
      with ⟨N, hN⟩
    refine ⟨N, fun m n hn hnm ↦ ⟨fifoTree (m - n), numLeaves_fifoTree (by omega), ?_⟩⟩
    rw [evalTreeAt_add, numLeaves_fifoTree (by omega), zero_add]
    have hd := hN m (hn.trans hnm.le) n hn
    rw [Real.dist_eq, hdiff t n m hnm.le, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn _)] at hd
    exact hd

/-- Transport of `PaperLib.OMetric.IsPsiSeries` across a monotone order equivalence
`lam : I ↔ I'`. -/
theorem isPsiSeries_of_transform {I I' : Set ℝ} {a b : ℝ} {o o' : ℝ → ℝ → ℝ}
    {lam lamInv ψ ψ₀ : ℝ → ℝ} (hI : IsUpward I a) (hI' : IsUpward I' b)
    (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (hclosed' : ∀ u ∈ I', ∀ v ∈ I', o' u v ∈ I')
    (hmono' : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I' → u₂ ∈ I' → v₁ ∈ I' → v₂ ∈ I' →
      u₁ ≤ u₂ → v₁ ≤ v₂ → o' u₁ v₁ ≤ o' u₂ v₂)
    (hlam_maps : Set.MapsTo lam I I') (hlamInv_maps : Set.MapsTo lamInv I' I)
    (hinv_left : ∀ t ∈ I, lamInv (lam t) = t) (hinv_right : ∀ u ∈ I', lam (lamInv u) = u)
    (hlam_mono : MonotoneOn lam I) (hlamInv_mono : MonotoneOn lamInv I')
    (hlamInv_cont : ContinuousWithinAt lamInv I' b) (hlamInv_b : lamInv b = a)
    (ho_le : ∀ u ∈ I, ∀ v ∈ I, lam (o u v) ≤ o' (lam u) (lam v))
    (hψ_eq : ∀ t ∈ I, ψ t = lamInv (ψ₀ (lam t))) (hψ₀ : IsPsiSeries I' b o' ψ₀) :
    IsPsiSeries I a o ψ := by
  have hmaps : Set.MapsTo ψ I I := fun t ht ↦ by
    rw [hψ_eq t ht]; exact hlamInv_maps (hψ₀.mapsTo (hlam_maps ht))
  refine ⟨fun t₁ ht₁ t₂ ht₂ h ↦ by
    rw [hψ_eq t₁ ht₁, hψ_eq t₂ ht₂]
    exact hlamInv_mono (hψ₀.mapsTo (hlam_maps ht₁)) (hψ₀.mapsTo (hlam_maps ht₂))
      (hψ₀.monotoneOn (hlam_maps ht₁) (hlam_maps ht₂) (hlam_mono ht₁ ht₂ h)), hmaps,
    fun t ht ε hε ↦ ?_⟩
  have hit : ∀ j : ℕ, ψ^[j] t = lamInv (ψ₀^[j] (lam t)) := fun j ↦ by
    induction j with | zero => simpa using (hinv_left t ht).symm | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        hψ_eq _ (hlamInv_maps (hψ₀.iterate_mem (hlam_maps ht) j)),
        hinv_right _ (hψ₀.iterate_mem (hlam_maps ht) j)]
  have htr : ∀ (tr : BinaryTree Unit) (k : ℕ),
      lam (evalTreeAt o tr (fun j ↦ ψ^[j] t) k) ≤ evalTreeAt o' tr (fun j ↦ ψ₀^[j] (lam t)) k :=
    fun tr k ↦ by
      induction tr using BinaryTree.unitRecOn generalizing k with
      | base =>
        simp only [evalTreeAt_nil]; rw [hit k, hinv_right _ (hψ₀.iterate_mem (hlam_maps ht) k)]
      | ind l r ihl ihr =>
        simp only [evalTreeAt_node]
        have hl := evalTreeAt_mem hclosed l (k := k) fun j _ _ ↦ hmaps.iterate j ht
        have hr := evalTreeAt_mem hclosed r (k := k + l.numLeaves) fun j _ _ ↦ hmaps.iterate j ht
        exact (ho_le _ hl _ hr).trans (hmono' _ _ _ _ (hlam_maps hl)
          (evalTreeAt_mem hclosed' l (k := k) fun j _ _ ↦ hψ₀.iterate_mem (hlam_maps ht) j)
          (hlam_maps hr) (evalTreeAt_mem hclosed' r (k := k + l.numLeaves) fun j _ _ ↦
            hψ₀.iterate_mem (hlam_maps ht) j) (ihl k) (ihr (k + l.numLeaves)))
  rw [ContinuousWithinAt, hlamInv_b, Metric.tendsto_nhdsWithin_nhds] at hlamInv_cont
  rcases hlamInv_cont ε hε with ⟨δ, hδ, hmap⟩
  rcases hψ₀.2.2 (lam t) (hlam_maps ht) δ hδ with ⟨N, hN⟩; refine ⟨N, fun m n hn hnm ↦ ?_⟩
  rcases hN m n hn hnm with ⟨tr, hleaves, heval⟩; refine ⟨tr, hleaves, ?_⟩
  have h_out := evalTreeAt_mem hclosed tr (k := n) fun j _ _ ↦ hmaps.iterate j ht
  have h'_out := evalTreeAt_mem hclosed' tr (k := n) fun j _ _ ↦ hψ₀.iterate_mem (hlam_maps ht) j
  have hres := hmap h'_out
    (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hI'.le_of_mem h'_out))]; linarith)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hI.le_of_mem (hlamInv_maps h'_out)))] at hres
  have hle : evalTreeAt o tr (fun j ↦ ψ^[j] t) n ≤
      lamInv (evalTreeAt o' tr (fun j ↦ ψ₀^[j] (lam t)) n) := by
    rw [← hinv_left _ h_out]; exact hlamInv_mono (hlam_maps h_out) h'_out (htr tr n)
  linarith

theorem isPsiSeries_bMetric_of_weighted_summable {s : ℝ} {ψ : ℝ → ℝ} (hs : 1 ≤ s)
    (hmono : MonotoneOn ψ (Set.Ici 0)) (hmaps : Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0))
    (hsum : ∀ t ≥ 0, Summable (fun j ↦ s ^ j * ψ^[j] t)) :
    IsPsiSeries (Set.Ici 0) 0 (fun u v ↦ s * (u + v)) ψ := by
  refine ⟨hmono, hmaps, fun t ht ε hε ↦ ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hnn : ∀ j : ℕ, 0 ≤ s ^ j * ψ^[j] t :=
    fun j ↦ mul_nonneg (pow_nonneg hs0.le j) (hmaps.iterate j ht)
  rcases hsum t ht with ⟨L, hL⟩
  rcases Metric.cauchySeq_iff.mp ((hasSum_iff_tendsto_nat_of_nonneg hnn L).mp hL).cauchySeq
    (ε / s) (div_pos hε hs0) with ⟨N, hN⟩
  refine ⟨N, fun m n hn hnm ↦ ⟨lifoTree (m - n), numLeaves_lifoTree (by omega), ?_⟩⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m - n = r + 1 := ⟨m - n - 1, by omega⟩
  rw [hr, evalTreeAt_bMetric_lifoTree_range]
  have hle1 : (∑ i ∈ Finset.range r, s ^ (i + 1) * ψ^[n + i] t) + s ^ r * ψ^[n + r] t ≤
      s * ∑ i ∈ Finset.range (r + 1), s ^ (n + i) * ψ^[n + i] t := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_ <;>
      · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (by rw [← pow_succ']; exact pow_le_pow_right₀ hs (by omega)) (hmaps.iterate _ ht)
  have hsub : ∑ i ∈ Finset.range (r + 1), s ^ (n + i) * ψ^[n + i] t =
      ∑ j ∈ Finset.range m, s ^ j * ψ^[j] t - ∑ j ∈ Finset.range n, s ^ j * ψ^[j] t := by
    (conv_rhs => rw [← show n + (r + 1) = m by omega, Finset.sum_range_add]); ring
  have hdist := hN m (hn.trans hnm.le) n hn
  rw [Real.dist_eq, ← hsub, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn (n + i))] at hdist
  have hmul := mul_lt_mul_of_pos_left hdist hs0; rw [mul_div_cancel₀ ε hs0.ne'] at hmul; linarith

theorem isPsiSeries_bMetric_of_dyadic_tail {s : ℝ} {ψ : ℝ → ℝ} (hs : 1 ≤ s)
    (hmono : MonotoneOn ψ (Set.Ici 0)) (hmaps : Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0))
    (htail : ∀ t ≥ 0, ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m →
      s ^ (Nat.clog 2 (m - n)) * ∑ i ∈ Finset.range (m - n), ψ^[n + i] t < ε) :
    IsPsiSeries (Set.Ici 0) 0 (fun u v ↦ s * (u + v)) ψ := by
  refine ⟨hmono, hmaps, fun t ht ε hε ↦ ?_⟩
  rcases htail t ht ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hn hnm ↦ ⟨dyadicTree (m - n), numLeaves_dyadicTree (by omega), ?_⟩⟩
  exact (evalTreeAt_bMetric_dyadicTree_le hs (Nat.sub_pos_of_lt hnm) (fun j ↦ ψ^[j] t)
    (fun j ↦ hmaps.iterate j ht) n).trans_lt (by simpa using hN m n hn hnm)

/-- A self-mapping $T : X \to X$ is *$\alpha$-$\psi$ contractive* with base value $a$ if
$\alpha(x, y)(d(T(x), T(y)) - a) \le \psi(d(x, y)) - a$ for all $x, y \in X$. -/
@[expose] def IsAlphaPsiContractive (d : X → X → ℝ) (a : ℝ) (α : X → X → ℝ) (ψ : ℝ → ℝ)
    (T : X → X) : Prop := ∀ x y : X, α x y * (d (T x) (T y) - a) ≤ ψ (d x y) - a
lemma isAlphaPsiContractive_def (d : X → X → ℝ) (a : ℝ) (α : X → X → ℝ) (ψ : ℝ → ℝ) (T : X → X) :
    IsAlphaPsiContractive d a α ψ T =
      (∀ x y : X, α x y * (d (T x) (T y) - a) ≤ ψ (d x y) - a) := rfl
@[grind =] lemma isAlphaPsiContractive_iff {d : X → X → ℝ} {a : ℝ} {α : X → X → ℝ}
    {ψ : ℝ → ℝ} {T : X → X} :
    IsAlphaPsiContractive d a α ψ T ↔ ∀ x y : X, α x y * (d (T x) (T y) - a) ≤ ψ (d x y) - a :=
  Iff.rfl

/-- Conditional $\alpha$-$\psi$ contraction: whenever $\alpha(x, y) \ge 1$,
$d(T(x), T(y)) \le \psi(d(x, y))$. -/
@[expose] def IsAlphaPsiContractiveOn (d : X → X → ℝ) (α : X → X → ℝ) (ψ : ℝ → ℝ)
    (T : X → X) : Prop := ∀ x y : X, 1 ≤ α x y → d (T x) (T y) ≤ ψ (d x y)
lemma isAlphaPsiContractiveOn_def (d : X → X → ℝ) (α : X → X → ℝ) (ψ : ℝ → ℝ) (T : X → X) :
    IsAlphaPsiContractiveOn d α ψ T = (∀ x y : X, 1 ≤ α x y → d (T x) (T y) ≤ ψ (d x y)) := rfl
@[grind =] lemma isAlphaPsiContractiveOn_iff {d : X → X → ℝ} {α : X → X → ℝ}
    {ψ : ℝ → ℝ} {T : X → X} :
    IsAlphaPsiContractiveOn d α ψ T ↔ ∀ x y : X, 1 ≤ α x y → d (T x) (T y) ≤ ψ (d x y) := Iff.rfl

lemma IsAlphaPsiContractive.toOn {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ}
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} (hT : IsAlphaPsiContractive d a α ψ T)
    (hd : IsUpwardOMetric I a o d) : IsAlphaPsiContractiveOn d α ψ T := fun x y hxy ↦ by
  linarith [mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr (hd.a_le_dist (T x) (T y))), hT x y]

lemma isAlphaPsiContractiveOn_of_mul_le {d : X → X → ℝ} {α : X → X → ℝ} {ψ : ℝ → ℝ}
    {T : X → X} (hd_nn : ∀ x y : X, 0 ≤ d x y)
    (hmul : ∀ x y : X, α x y * d (T x) (T y) ≤ ψ (d x y)) :
    IsAlphaPsiContractiveOn d α ψ T := fun x y hxy ↦ by
  linarith [mul_le_mul_of_nonneg_right hxy (hd_nn (T x) (T y)), hmul x y]

namespace IsAlphaPsiContractiveOn

variable {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} {α : X → X → ℝ} {ψ : ℝ → ℝ}
  {T : X → X} (hT : IsAlphaPsiContractiveOn d α ψ T) (hα : IsAlphaAdmissible α T)
  (hd : IsUpwardOMetric I a o d)
include hT hα hd

theorem eq_of_exists_common (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a))
    (hoa : o a a = a) (hψ : IsPsiSeries I a o ψ) {u v : X} (hu : Function.IsFixedPt T u)
    (hv : Function.IsFixedPt T v) (hcommon : ∃ z : X, 1 ≤ α u z ∧ 1 ≤ α v z) : u = v := by
  rcases hcommon with ⟨z, huz, hvz⟩
  have hconv : ∀ w : X, Function.IsFixedPt T w → 1 ≤ α w z →
      OConverges d a (fun n ↦ T^[n] z) w := fun w hw hwz ↦ by
    have hle : ∀ n : ℕ, d w (T^[n] z) ≤ ψ^[n] (d w z) := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; nth_rw 1 [← hw.eq]
        exact (hT _ _ (hw.iterate n ▸ hα.iterate hwz n)).trans
          (hψ.monotoneOn (hd.isOMetric.dist_mem _ _) (hψ.iterate_mem (hd.isOMetric.dist_mem _ _) n)
            ih)
    rw [oConverges_iff]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hψ.tendsto_iterate hd.isUpward (hd.isOMetric.dist_mem w z))
      (fun n ↦ hd.a_le_dist _ _) fun n ↦ by rw [hd.isOMetric.symm]; exact hle n
  exact hd.oConverges_unique hcont hoa (hconv u hu huz) (hconv v hv hvz)

variable (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I →
  v₁ ∈ I → v₂ ∈ I → u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
include hclosed hmono

theorem isOCauchy_iterate (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀)) :
    IsOCauchy d a (fun n ↦ T^[n] x₀) :=
  isOCauchy_iterate_of_step_le hd hclosed hmono x₀
    (fun j ↦ hψ.iterate_mem (hd.isOMetric.dist_mem _ _) j)
    (fun i ↦ by
      induction i with | zero => simp | succ i ih =>
        simpa only [Function.iterate_succ_apply'] using (hT _ _ (hα.iterate_pair hx₀ i)).trans
          (hψ.monotoneOn (hd.isOMetric.dist_mem _ _) (hψ.iterate_mem (hd.isOMetric.dist_mem _ _) i)
            ih))
    (hψ.2.2 (d x₀ (T x₀)) (hd.isOMetric.dist_mem _ _))

variable (hc : IsOComplete d a)
include hc

theorem exists_fixedPt_of_seqContinuous
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀))
    (hseq : ∀ x : ℕ → X, ∀ l : X, OConverges d a x l → OConverges d a (T ∘ x) (T l)) :
    ∃ p : X, Function.IsFixedPt T p ∧ OConverges d a (fun n ↦ T^[n] x₀) p := by
  rcases (isOComplete_iff.mp hc (fun n ↦ T^[n] x₀)).mp
      (hT.isOCauchy_iterate hα hd hclosed hmono hψ hx₀) with ⟨p, hp⟩
  have hshift : OConverges d a (fun n ↦ T (T^[n] x₀)) p := by
    simpa only [Function.iterate_succ_apply'] using hp.shift 1
  exact ⟨p, (hd.oConverges_unique hcont hoa hshift (hseq _ p hp)).symm, hp⟩

theorem exists_fixedPt_of_frequently_alpha
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀))
    (hfreq : ∀ (x : ℕ → X) (l : X), (∀ n, 1 ≤ α (x n) (x (n + 1))) →
      OConverges d a x l → ∃ᶠ n in Filter.atTop, 1 ≤ α (x n) l) :
    ∃ p : X, Function.IsFixedPt T p ∧ OConverges d a (fun n ↦ T^[n] x₀) p := by
  rcases (isOComplete_iff.mp hc (fun n ↦ T^[n] x₀)).mp
      (hT.isOCauchy_iterate hα hd hclosed hmono hψ hx₀) with ⟨p, hp⟩
  have hle : d p (T p) ≤ a := le_of_forall_pos_lt_add fun ε hε ↦ by
    have hc' := hcont; rw [ContinuousWithinAt, hoa, Metric.tendsto_nhdsWithin_nhds] at hc'
    rcases hc' ε hε with ⟨δ, hδ, ho_close⟩
    rcases oConverges_iff_eps.mp hp (δ / 2) (half_pos hδ) with ⟨N, hN⟩
    rcases Filter.frequently_atTop.mp
      (hfreq (fun n ↦ T^[n] x₀) p (fun n ↦ hα.iterate_pair hx₀ n) hp) N with ⟨n, hn, han⟩
    have hn1 := hN n hn; have hn2 := hN (n + 1) (Nat.le_succ_of_le hn)
    rw [abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist _ _))] at hn1 hn2
    have hdx1_lt : d p (T^[n + 1] x₀) < a + δ / 2 := by rw [hd.isOMetric.symm]; linarith
    have hdT_le : d (T^[n + 1] x₀) (T p) ≤ d (T^[n] x₀) p := by
      rw [Function.iterate_succ_apply']
      exact (hT _ _ han).trans (hψ.le_self_of_mem hd.isUpward (hd.isOMetric.dist_mem _ _)).2
    have hpair_dist : dist (d p (T^[n + 1] x₀), d (T^[n + 1] x₀) (T p)) (a, a) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist _ _))]; linarith,
        by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd.a_le_dist _ _))]; linarith⟩
    have ho_lt := ho_close ⟨hd.isOMetric.dist_mem _ _, hd.isOMetric.dist_mem _ _⟩ hpair_dist
    rw [Real.dist_eq, abs_lt] at ho_lt
    exact (hd.isOMetric.triangle p (T^[n + 1] x₀) (T p)).trans_lt (by linarith)
  exact ⟨p, (hd.isOMetric.eq_a_iff.mp (le_antisymm hle (hd.a_le_dist _ _))).symm, hp⟩

end IsAlphaPsiContractiveOn

namespace IsAlphaPsiContractive

variable {I : Set ℝ} {a : ℝ} {o : ℝ → ℝ → ℝ} {d : X → X → ℝ} {α : X → X → ℝ} {ψ : ℝ → ℝ}
  {T : X → X} (hT : IsAlphaPsiContractive d a α ψ T) (hα : IsAlphaAdmissible α T)
  (hd : IsUpwardOMetric I a o d)
include hT hα hd

theorem eq_of_exists_common (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a))
    (hoa : o a a = a) (hψ : IsPsiSeries I a o ψ) {u v : X} (hu : Function.IsFixedPt T u)
    (hv : Function.IsFixedPt T v) (hcommon : ∃ z : X, 1 ≤ α u z ∧ 1 ≤ α v z) : u = v :=
  (hT.toOn hd).eq_of_exists_common hα hd hcont hoa hψ hu hv hcommon

variable (hclosed : ∀ u ∈ I, ∀ v ∈ I, o u v ∈ I) (hmono : ∀ u₁ u₂ v₁ v₂, u₁ ∈ I → u₂ ∈ I →
  v₁ ∈ I → v₂ ∈ I → u₁ ≤ u₂ → v₁ ≤ v₂ → o u₁ v₁ ≤ o u₂ v₂)
include hclosed hmono

theorem isOCauchy_iterate (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀)) :
    IsOCauchy d a (fun n ↦ T^[n] x₀) :=
  (hT.toOn hd).isOCauchy_iterate hα hd hclosed hmono hψ hx₀

variable (hc : IsOComplete d a)
include hc

theorem exists_fixedPt_of_seqContinuous
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀))
    (hseq : ∀ x : ℕ → X, ∀ l : X, OConverges d a x l → OConverges d a (T ∘ x) (T l)) :
    ∃ p : X, Function.IsFixedPt T p ∧ OConverges d a (fun n ↦ T^[n] x₀) p :=
  (hT.toOn hd).exists_fixedPt_of_seqContinuous hα hd hclosed hmono hc hcont hoa hψ hx₀ hseq

theorem exists_fixedPt_of_frequently_alpha
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀))
    (hfreq : ∀ (x : ℕ → X) (l : X), (∀ n, 1 ≤ α (x n) (x (n + 1))) →
      OConverges d a x l → ∃ᶠ n in Filter.atTop, 1 ≤ α (x n) l) :
    ∃ p : X, Function.IsFixedPt T p ∧ OConverges d a (fun n ↦ T^[n] x₀) p :=
  (hT.toOn hd).exists_fixedPt_of_frequently_alpha hα hd hclosed hmono hc hcont hoa hψ hx₀ hfreq

theorem existsUnique_fixedPt_of_seqContinuous
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀))
    (hseq : ∀ x : ℕ → X, ∀ l : X, OConverges d a x l → OConverges d a (T ∘ x) (T l))
    (huniq : ∀ u v : X, Function.IsFixedPt T u → Function.IsFixedPt T v →
      ∃ z : X, 1 ≤ α u z ∧ 1 ≤ α v z) : ∃! p : X, Function.IsFixedPt T p :=
  let ⟨p, hp, _⟩ := hT.exists_fixedPt_of_seqContinuous hα hd hclosed hmono hc hcont hoa hψ hx₀ hseq
  ⟨p, hp, fun q hq ↦ hT.eq_of_exists_common hα hd hcont hoa hψ hq hp (huniq q p hq hp)⟩

theorem existsUnique_fixedPt_of_frequently_alpha
    (hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ o p.1 p.2) (I ×ˢ I) (a, a)) (hoa : o a a = a)
    (hψ : IsPsiSeries I a o ψ) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀))
    (hfreq : ∀ (x : ℕ → X) (l : X), (∀ n, 1 ≤ α (x n) (x (n + 1))) →
      OConverges d a x l → ∃ᶠ n in Filter.atTop, 1 ≤ α (x n) l)
    (huniq : ∀ u v : X, Function.IsFixedPt T u → Function.IsFixedPt T v →
      ∃ z : X, 1 ≤ α u z ∧ 1 ≤ α v z) : ∃! p : X, Function.IsFixedPt T p :=
  let ⟨p, hp, _⟩ :=
    hT.exists_fixedPt_of_frequently_alpha hα hd hclosed hmono hc hcont hoa hψ hx₀ hfreq
  ⟨p, hp, fun q hq ↦ hT.eq_of_exists_common hα hd hcont hoa hψ hq hp (huniq q p hq hp)⟩

end IsAlphaPsiContractive

end AlphaPsi

/-! ### Section 5: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Shifted Euclidean distance $(\mathbb{R}, a + |x - y|)$ with $o(u, v) = u + v - a$ forms an
upward $O$-metric space on $[a, \infty)$ for $a \ge 0$. -/
theorem isUpwardOMetric_shiftedAbs {a : ℝ} (ha : 0 ≤ a) :
    IsUpwardOMetric (Set.Ici a) a (fun u v ↦ u + v - a) (fun x y ↦ a + |x - y|) :=
  ⟨⟨ha, le_rfl, fun _ ht ↦ ha.trans ht, Set.ordConnected_Ici,
    fun _ hu _ hv ↦ by dsimp [Set.Ici] at hu hv; linarith,
    fun x y ↦ Set.mem_Ici.mpr (le_add_of_nonneg_right (abs_nonneg (x - y))),
    fun _ _ ↦ ⟨fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp (by linarith)), fun h ↦ by subst h; simp⟩,
    fun x y ↦ by dsimp only; rw [abs_sub_comm], fun x y z ↦ by linarith [abs_sub_le x y z]⟩,
    Subset.rfl⟩

/-- Completeness of the shifted Euclidean upward $O$-metric space $(\mathbb{R}, a + |x - y|)$. -/
theorem isOComplete_shiftedAbs (a : ℝ) : IsOComplete (fun x y : ℝ ↦ a + |x - y|) a := fun x ↦
  ⟨fun hx ↦ by
    have hc : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      rcases isOCauchy_iff_eps.mp hx ε hε with ⟨N, hN⟩
      exact ⟨N, fun m hm n hn ↦ by simpa [Real.dist_eq] using hN m hm n hn⟩
    rcases cauchySeq_tendsto_of_complete hc with ⟨l, hl⟩
    exact ⟨l, oConverges_iff.mpr (by simpa using tendsto_const_nhds.add (hl.sub_const l).abs)⟩,
   fun ⟨l, hl⟩ ↦ isOCauchy_iff_eps.mpr fun ε hε ↦ by
    have hlim : Filter.Tendsto x Filter.atTop (nhds l) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
      rcases oConverges_iff_eps.mp hl δ hδ with ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    rcases Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ by simpa [Real.dist_eq] using hN m hm n hn⟩⟩

theorem isContractionControl_shiftedMul (a : ℝ) :
    IsContractionControl a (fun k t ↦ a + k * (t - a)) :=
  (isSemigroupContractionControl_of_transform (a := a) (lam := fun t ↦ t - a)
    (lamInv := fun u ↦ a + u) (sub_self a) (fun _ _ _ _ h ↦ by linarith)
    (fun _ _ _ _ h ↦ by linarith) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)).toIsContractionControl

theorem contractionRadiusSet_shiftedMul_eq_Ico (a : ℝ) :
    contractionRadiusSet (Set.Ici a) a (fun u v ↦ u + v - a) (fun k t ↦ a + k * (t - a)) =
      Set.Ico 0 1 := by
  refine contractionRadiusSet_eq_Ico_of_E1_E2 Subset.rfl
    ⟨a + 1, le_add_of_nonneg_right zero_le_one, lt_add_one a⟩
    (fun _ hu _ hv ↦ by dsimp [Set.Ici] at hu hv ⊢; linarith)
    (fun _ _ _ _ _ _ _ _ hu hv ↦ by linarith) (isContractionControl_shiftedMul a)
    (fun k hk t ht ↦ by dsimp [Set.Ici] at ht ⊢; nlinarith [sub_nonneg.mpr ht])
    (fun _ _ _ _ _ _ ↦ by ring_nf; rfl) (fun k hk t ht ↦ ?_)
  have h1k : 0 < 1 - k := sub_pos.mpr hk.2
  refine ⟨a + (t - a) / (1 - k), le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ht) h1k.le),
    ?_, ?_⟩
  · have hsub : a + (t - a) / (1 - k) - t = k * (t - a) / (1 - k) := by field_simp [h1k.ne']; ring
    linarith [div_nonneg (mul_nonneg hk.1 (sub_nonneg.mpr ht)) h1k.le]
  · have heq : t + (a + k * (a + (t - a) / (1 - k) - a)) - a = a + (t - a) / (1 - k) := by
      rw [show a + (t - a) / (1 - k) - a = (t - a) / (1 - k) by ring]; field_simp [h1k.ne']; ring
    exact heq.le

theorem existsUnique_fixedPt_shiftedAbs {a : ℝ} (ha : 0 ≤ a) :
    ∃! p : ℝ, Function.IsFixedPt (fun x : ℝ ↦ x / 2) p :=
  IsKPhiContraction.existsUnique_fixedPt (d := fun x y : ℝ ↦ a + |x - y|)
    (φ := fun k t ↦ a + k * (t - a)) (k := 1 / 2) (T := fun x : ℝ ↦ x / 2)
    ⟨by norm_num, by norm_num, fun x y ↦ by
      have : |x / 2 - y / 2| = (1 / 2) * |x - y| := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      linarith⟩ (isUpwardOMetric_shiftedAbs ha) (isOComplete_shiftedAbs a)
    (fun _ hu _ hv ↦ by dsimp [Set.Ici] at hu hv ⊢; linarith)
    (fun _ _ _ _ _ _ _ _ hu hv ↦ by linarith)
    ((continuousAt_fst.add continuousAt_snd).sub continuousAt_const).continuousWithinAt
    (by ring) (isContractionControl_shiftedMul a)
    (by rw [contractionRadiusSet_shiftedMul_eq_Ico a]; norm_num)

theorem isOComplete_real_exp_abs : IsOComplete (fun x y : ℝ ↦ Real.exp |x - y|) 1 := by
  have ho : ∀ (x : ℕ → ℝ) (l : ℝ), OConverges (fun x y : ℝ ↦ Real.exp |x - y|) 1 x l ↔
      Filter.Tendsto x Filter.atTop (nhds l) := fun x l ↦
    ⟨fun hx ↦ by
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp (oConverges_iff.mp hx)
      simp only [Function.comp_def, Real.log_exp, Real.log_one] at hlog
      rw [tendsto_iff_dist_tendsto_zero]; simpa [Real.dist_eq] using hlog,
     fun hx ↦ oConverges_iff.mpr (by simpa [Function.comp_def] using
      ((Real.continuous_exp.tendsto 0).comp
        (by simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hx)))⟩
  intro seq; refine ⟨fun hseq ↦ ?_, fun ⟨l, hl⟩ ↦ isOCauchy_iff_eps.mpr fun ε hε ↦ ?_⟩
  · have hc : CauchySeq seq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      rcases isOCauchy_iff_eps.mp hseq (Real.exp ε - 1) (by linarith [Real.one_lt_exp_iff.mpr hε])
        with ⟨N, hN⟩; refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _)))] at h1
      rw [Real.dist_eq, ← Real.exp_lt_exp]; linarith
    rcases cauchySeq_tendsto_of_complete hc with ⟨l, hl⟩; exact ⟨l, (ho seq l).mpr hl⟩
  · rcases Metric.cauchySeq_iff.mp ((ho seq l).mp hl).cauchySeq (Real.log (1 + ε))
      (Real.log_pos (by linarith)) with ⟨N, hN⟩; refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))), sub_lt_iff_lt_add']
    exact (Real.exp_lt_exp.mpr (by simpa [Real.dist_eq] using hN m hm n hn)).trans_eq
      (Real.exp_log (by linarith))

theorem isSemigroupContractionControl_rpow_one :
    IsSemigroupContractionControl 1 (fun k t : ℝ ↦ (t ^ k : ℝ)) := by
  have htr := isSemigroupContractionControl_of_transform (a := 1) (lam := Real.log)
    (lamInv := Real.exp) Real.log_one
    (fun _ hx _ _ hxy ↦ Real.log_lt_log (by have : (1 : ℝ) ≤ _ := hx; linarith) hxy)
    (fun _ _ _ _ h ↦ Real.exp_lt_exp.mpr h) (fun t ht ↦ Real.exp_log (by linarith))
    (fun u _ ↦ Real.log_exp u)
  have heq : ∀ k : ℝ, ∀ t ≥ (1 : ℝ), (t ^ k : ℝ) = Real.exp (k * Real.log t) :=
    fun k t ht ↦ by rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  exact ⟨fun k hk t ht ↦ by simpa [heq k t ht] using htr.1 k hk t ht,
    fun t ht ↦ by simp [heq 0 t ht],
    fun k _hk ↦ by simp [heq k 1 le_rfl],
    fun k₁ k₂ t hk₁ hkk ht ↦ by
      simpa [heq k₁ t ht.le, heq k₂ t ht.le] using htr.2.2.2.1 k₁ k₂ t hk₁ hkk ht,
    fun k t₁ t₂ hk ht₁ htt ↦ by
      simpa [heq k t₁ ht₁.le, heq k t₂ (ht₁.trans htt).le] using htr.2.2.2.2.1 k t₁ t₂ hk ht₁ htt,
    fun k hk ↦ (htr.2.2.2.2.2.1 k hk).congr (fun t ht ↦ heq k t ht) (heq k 1 le_rfl),
    fun r₁ r₂ t hr₁ hr₂ ht ↦ by
      simpa [heq r₂ t ht, heq r₁ _ (htr.1 r₂ hr₂ t ht), heq (r₁ * r₂) t ht] using
        htr.2.2.2.2.2.2 r₁ r₂ t hr₁ hr₂ ht⟩

theorem isContractionControl_rpow_one : IsContractionControl 1 (fun k t : ℝ ↦ (t ^ k : ℝ)) :=
  isSemigroupContractionControl_rpow_one.toIsContractionControl

theorem isPsiSeries_mul_rpow {k : ℝ} (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    IsPsiSeries (Set.Ici 1) 1 (· * ·) (fun t : ℝ ↦ (t ^ k : ℝ)) :=
  isPsiSeries_of_transform (I := Set.Ici 1) (I' := Set.Ici 0) (a := 1) (b := 0)
    (o := (· * ·)) (o' := (· + ·)) (lam := Real.log) (lamInv := Real.exp)
    Subset.rfl Subset.rfl (fun _ hu _ hv ↦ one_le_mul_of_one_le_of_one_le hu hv)
    (fun _ hu _ hv ↦ add_nonneg hu hv) (fun _ _ _ _ _ _ _ _ hu hv ↦ add_le_add hu hv)
    (fun _ ht ↦ Real.log_nonneg ht) (fun _ hu ↦ Real.one_le_exp hu)
    (fun _ ht ↦ Real.exp_log (by have : (1 : ℝ) ≤ _ := ht; linarith)) (fun u _ ↦ Real.log_exp u)
    (fun _ ht₁ _ _ h ↦ Real.log_le_log (by have : (1 : ℝ) ≤ _ := ht₁; linarith) h)
    (fun _ _ _ _ h ↦ Real.exp_le_exp.mpr h) Real.continuous_exp.continuousWithinAt Real.exp_zero
    (fun u hu v hv ↦ by
      have h1 : (1 : ℝ) ≤ u := hu; have h2 : (1 : ℝ) ≤ v := hv
      rw [Real.log_mul (by linarith) (by linarith)])
    (fun t ht ↦ by have h1 : (1 : ℝ) ≤ t := ht; rw [Real.rpow_def_of_pos (by linarith), mul_comm])
    (isPsiSeries_add_iff_summable.mpr ⟨fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hk.1,
      fun _ hu ↦ mul_nonneg hk.1 hu, fun t _ ↦ by
        have hit : ∀ n : ℕ, (fun u ↦ k * u)^[n] t = k ^ n * t := fun n ↦ by
          induction n with | zero => simp | succ n ih =>
            rw [Function.iterate_succ_apply', ih, pow_succ']; ring
        simp only [hit]; exact (summable_geometric_of_lt_one hk.1 hk.2).mul_right t⟩)

theorem contractionRadiusSet_mul_rpow_eq_Ico :
    contractionRadiusSet (Set.Ici 1) 1 (· * ·) (fun k t : ℝ ↦ (t ^ k : ℝ)) = Set.Ico 0 1 :=
  Subset.antisymm (contractionRadiusSet_subset_Ico Subset.rfl ⟨2, by norm_num, by norm_num⟩
    isContractionControl_rpow_one) fun _ hk ↦ ⟨hk.1, (isPsiSeries_mul_rpow hk).2.2⟩

theorem existsUnique_fixedPt_real_exp_abs :
    ∃! p : ℝ, Function.IsFixedPt (fun x : ℝ ↦ x / 2) p :=
  IsKPhiContraction.existsUnique_fixedPt (d := fun x y : ℝ ↦ Real.exp |x - y|)
    (φ := fun k t : ℝ ↦ (t ^ k : ℝ)) (k := 1 / 2) (T := fun x : ℝ ↦ x / 2)
    ⟨by norm_num, by norm_num, fun x y ↦ by
      have : |x / 2 - y / 2| = |x - y| * (1 / 2) := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      dsimp only; rw [this, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]⟩
    isUpwardOMetric_real_exp_abs isOComplete_real_exp_abs
    (fun _ hu _ hv ↦ one_le_mul_of_one_le_of_one_le hu hv)
    (fun u₁ _ v₁ _ hu₁ _ hv₁ _ hu hv ↦ by
      have h1 : (1 : ℝ) ≤ u₁ := hu₁; have h2 : (1 : ℝ) ≤ v₁ := hv₁
      exact mul_le_mul hu hv (by linarith) (by linarith))
    (continuousAt_fst.mul continuousAt_snd).continuousWithinAt (one_mul 1)
    isContractionControl_rpow_one (by rw [contractionRadiusSet_mul_rpow_eq_Ico]; norm_num)

theorem contractionRadiusSet_sqDist_mul_eq_Ico :
    contractionRadiusSet (Set.Ici 0) 0 (fun u v ↦ 2 * (u + v)) (fun k t ↦ k * t) = Set.Ico 0 1 :=
  contractionRadiusSet_bMetric_eq_Ico (by norm_num)
    (by simpa using isContractionControl_shiftedMul 0) (fun _ _ _ _ ↦ le_rfl)

theorem sqDist_not_E2_half : ¬ ∃ M : ℝ, 1 ≤ M ∧ 2 * (1 + (1 / 2) * M) ≤ M :=
  bMetric_not_E2_of_one_lt (by norm_num) (by norm_num) one_pos

theorem existsUnique_fixedPt_sqDist :
    ∃! p : ℝ, Function.IsFixedPt (fun x : ℝ ↦ (3 / 4 : ℝ) * x) p :=
  IsKPhiContraction.existsUnique_fixedPt_bMetric BMetric.isBMetric_two_sqDist
    BMetric.isComplete_sqDist (φ := fun k t ↦ k * t) (k := 9 / 16)
    (T := fun x : ℝ ↦ (3 / 4 : ℝ) * x) ⟨by norm_num, by norm_num, fun x y ↦ by
      simp only [BMetric.sqDist_apply]; linarith [le_refl ((x - y) ^ 2)]⟩
    (by simpa using isContractionControl_shiftedMul 0) (fun _ _ _ _ ↦ le_rfl)

/-- Discontinuous $\alpha$-$\psi$ witness map on $\mathbb{R}$: $x / 2$ for $x \le 1$,
$x + 2$ otherwise. -/
@[expose] noncomputable def discontAlphaPsiMap (x : ℝ) : ℝ := if x ≤ 1 then x / 2 else x + 2
/-- Coupling function $\alpha(x, y) = 1$ when $x, y \le 1$ and $0$ otherwise. -/
@[expose] noncomputable def discontAlpha (x y : ℝ) : ℝ := if x ≤ 1 ∧ y ≤ 1 then 1 else 0

theorem isAlphaPsiContractive_discontAlphaPsiMap :
    IsAlphaPsiContractive (dist : ℝ → ℝ → ℝ) 0 discontAlpha (fun t ↦ t / 2)
      discontAlphaPsiMap := fun x y ↦ by
  by_cases hxy : x ≤ 1 ∧ y ≤ 1
  · simp only [discontAlpha, hxy, and_self, ↓reduceIte, one_mul, sub_zero, discontAlphaPsiMap,
      Real.dist_eq]; rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · simp only [discontAlpha, hxy, ↓reduceIte, zero_mul, sub_zero]
    exact div_nonneg dist_nonneg (by norm_num)

theorem isAlphaAdmissible_discontAlphaPsiMap :
    IsAlphaAdmissible discontAlpha discontAlphaPsiMap := fun x y hxy ↦ by
  by_cases h : x ≤ 1 ∧ y ≤ 1
  · simp [discontAlpha, show discontAlphaPsiMap x ≤ 1 by simp [discontAlphaPsiMap, h.1]; linarith,
      show discontAlphaPsiMap y ≤ 1 by simp [discontAlphaPsiMap, h.2]; linarith]
  · simp [discontAlpha, h] at hxy; linarith

theorem isPsiSeries_half : IsPsiSeries (Set.Ici 0) 0 (· + ·) (fun t ↦ t / 2) := by
  rw [isPsiSeries_add_iff_summable]
  refine ⟨fun _ _ _ _ h ↦ by linarith, fun _ (ht : 0 ≤ _) ↦ by change 0 ≤ _ / 2; linarith,
    fun t _ ↦ ?_⟩
  have hit : ∀ n : ℕ, (fun u : ℝ ↦ u / 2)^[n] t = (1 / 2 : ℝ) ^ n * t := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']; ring
  simp only [hit]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right t

theorem existsUnique_fixedPt_discontAlphaPsiMap :
    ∃! p : ℝ, Function.IsFixedPt discontAlphaPsiMap p := by
  have hfix : ∀ u : ℝ, Function.IsFixedPt discontAlphaPsiMap u → u = 0 := fun u hu ↦ by
    have heq := hu.eq; unfold discontAlphaPsiMap at heq; split_ifs at heq <;> linarith
  refine IsAlphaPsiContractive.existsUnique_fixedPt_of_frequently_alpha
    isAlphaPsiContractive_discontAlphaPsiMap isAlphaAdmissible_discontAlphaPsiMap
    (isUpwardOMetric_dist (X := ℝ)) (fun _ hu _ hv ↦ add_nonneg hu hv)
    (fun _ _ _ _ _ _ _ _ hu hv ↦ add_le_add hu hv) (isOComplete_dist_iff.mpr inferInstance)
    (continuousAt_fst.add continuousAt_snd).continuousWithinAt (add_zero 0)
    isPsiSeries_half (x₀ := 0) (by simp [discontAlpha, discontAlphaPsiMap]) ?_
    (fun u v hu hv ↦ ⟨0, by simp [discontAlpha, hfix u hu], by simp [discontAlpha, hfix v hv]⟩)
  intro x l hx hl
  have hx_le : ∀ n : ℕ, x n ≤ 1 := fun n ↦ by
    by_contra hgt; have := hx n; simp [discontAlpha, hgt] at this; linarith
  exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ by
    simp [discontAlpha, hx_le n, le_of_tendsto (oConverges_dist_iff.mp hl)
      (Filter.Eventually.of_forall hx_le)])

theorem isFixedPt_discontAlphaPsiMap_zero : Function.IsFixedPt discontAlphaPsiMap 0 := by
  simp [Function.IsFixedPt, discontAlphaPsiMap]

theorem not_continuous_discontAlphaPsiMap : ¬ Continuous discontAlphaPsiMap := by
  intro hc
  have hlim := (hc.continuousAt.tendsto).comp (by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (1 : ℝ)))
  have hval : ∀ n : ℕ, discontAlphaPsiMap (1 + 1 / ((n : ℝ) + 1)) = 3 + 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [discontAlphaPsiMap]; split_ifs <;> linarith
  have heq := tendsto_nhds_unique (hlim.congr fun n ↦ hval n) (by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat :
    Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 3))
  norm_num [discontAlphaPsiMap] at heq

theorem not_isKPhiContraction_discontAlphaPsiMap :
    ∀ k ∈ Set.Ico (0 : ℝ) 1,
      ¬ IsKPhiContraction (dist : ℝ → ℝ → ℝ) (fun k t ↦ k * t) k discontAlphaPsiMap := by
  intro k hk ⟨_, _, hle⟩
  have h12 := hle 1 2; norm_num [discontAlphaPsiMap, Real.dist_eq] at h12; linarith [hk.2]

end Witnesses

end PaperLib.OMetric
