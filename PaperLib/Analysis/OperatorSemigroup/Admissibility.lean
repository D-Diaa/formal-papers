module

public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Optimization.RobustControl.InfiniteDimLTI
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# $\infty$-Admissible Control Operators on Extrapolation Spaces

For a strongly continuous semigroup `S` on a real Banach space `X`, a bounded linear control
operator `B : U →L[ℝ] ExtrapolationSpace S` taking values in the first extrapolation space
$X_{-1}$ defines an $X_{-1}$-valued Duhamel convolution
`extDuhamel S B u t = ∫ s in Set.Ioc 0 t, (semigroup S).realOperator (t - s) (B (u s))`
for essentially bounded inputs `u : Lp U ⊤ (volume.restrict (Set.Ici 0))`.

We formalize:
1. Bochner integrability, linearity, causality on `(0, t]`, exponential growth bounds, and the
   Duhamel cocycle decomposition for `extDuhamel`.
2. `IsInftyAdmissible S B` ($\int_0^t S_{-1}(t-s) B u(s)\,ds \in X$ for all $t > 0$ and
   $u \in L^\infty(\mathbb{R}_+, U)$), the state-space lift `liftDuhamel`, and
   `IsInfiniteTimeInftyAdmissible S B` (uniform bound $\| \cdot \|_X \le h \| u \|_{L^\infty}$).
3. `InftyAdmissibleContinuousMildHypothesis`: the named `Prop` predicate asserting norm-continuity
   in `X` on `[0, ∞)` of mild trajectories for every $\infty$-admissible operator (Arora, Preußler,
   and Schwenninger 2026, Corollary 1.2).
4. Unconditional base-case theorems for bounded input operators `B₀ : U →L[ℝ] X` (showing
   $\infty$-admissibility, continuity of mild trajectories, and infinite-time $\infty$-admissibility
   under exponential stability) and a separation witness showing that $\infty$-admissibility need
   not imply infinite-time $\infty$-admissibility without exponential stability.

## Main declarations

* `TauCeti.Semigroups.ExtrapolationSpace.extDuhamel`: $X_{-1}$-valued Duhamel integral.
* `TauCeti.Semigroups.ExtrapolationSpace.IsInftyAdmissible`: finite-time $\infty$-admissibility.
* `TauCeti.Semigroups.ExtrapolationSpace.liftDuhamel`: lifted $X$-valued Duhamel integral.
* `TauCeti.Semigroups.ExtrapolationSpace.IsInfiniteTimeInftyAdmissible`: infinite-time
  $\infty$-admissibility.
* `TauCeti.Semigroups.ExtrapolationSpace.InftyAdmissibleContinuousMildHypothesis`: continuity
  hypothesis for mild solutions of $\infty$-admissible linear systems.
* `TauCeti.Semigroups.ExtrapolationSpace.isInftyAdmissible_embed_comp`: every bounded input
  operator `B₀ : U →L[ℝ] X` yields an $\infty$-admissible control operator.
* `TauCeti.Semigroups.ExtrapolationSpace.isInfiniteTimeInftyAdmissible_embed_comp_of_isExpStable`:
  exponential stability plus bounded `B₀` implies infinite-time $\infty$-admissibility.
* `TauCeti.Semigroups.ExtrapolationSpace.exists_isInftyAdmissible_not_isInfiniteTime`:
  $\infty$-admissible control operator failing infinite-time $\infty$-admissibility.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti.Semigroups

namespace ExtrapolationSpace

section Admissibility

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma ioc_subset_ici_zero (t : ℝ) : Ioc 0 t ⊆ Ici (0 : ℝ) := fun _ hs ↦ hs.1.le

omit [NormedSpace ℝ U] in
private lemma ae_norm_le_lp_Iic (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), ‖u s‖ ≤ ‖u‖ := by
  have hne : eLpNorm (⇑u) ⊤ (volume.restrict (Ici (0 : ℝ))) ≠ ⊤ := Lp.eLpNorm_ne_top u
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hne
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑u) (μ := volume.restrict (Ici (0 : ℝ)))]
    with s hs
  have h1 : ‖u s‖ₑ ≤ ENNReal.ofReal ‖u‖ := by
    refine hs.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hne, Lp.norm_def,
      eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)] at h1

omit [NormedSpace ℝ U] in
private lemma ae_norm_le_lp_Ioc (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), ‖u s‖ ≤ ‖u‖ :=
  ae_mono (Measure.restrict_mono (ioc_subset_ici_zero t) le_rfl) (ae_norm_le_lp_Iic u)

/-- Bochner integrability on `(0, t]` of `s ↦ S_{-1}(t - s)(B (u s))` for any `u` in
`L^∞([0, ∞), U)`. -/
theorem integrableOn_extDuhamelIntegrand (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    IntegrableOn (fun s ↦ (semigroup S).realOperator (t - s) (B (u s))) (Ioc 0 t) volume := by
  obtain ⟨ω, M, hb⟩ := (semigroup S).existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * max t 0)
  have hScont : Continuous (fun p : ℝ × ExtrapolationSpace S ↦
      (semigroup S).realOperator p.1 p.2) :=
    continuousOn_univ.mp
      ((semigroup S).continuousOn_realOperator_apply continuousOn_fst continuousOn_snd)
  have hu_sm : StronglyMeasurable (fun s ↦ B (u s)) :=
    B.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)
  have hmeas : AEStronglyMeasurable
      (fun s ↦ (semigroup S).realOperator (t - s) (B (u s))) (volume.restrict (Ioc 0 t)) :=
    hScont.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        hu_sm.aestronglyMeasurable)
  have hconst : IntegrableOn (fun _ : ℝ ↦ K * (‖B‖ * ‖u‖)) (Ioc 0 t) volume :=
    integrableOn_const (by simp)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_norm_le_lp_Ioc u t] with s hs hus
  have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have htsT : t - s ≤ max t 0 := by linarith [hs.1, le_max_left t 0]
  have hop : ‖(semigroup S).realOperator (t - s)‖ ≤ K := by
    have h2 : ‖(semigroup S).realOperator (t - s)‖ ≤ M * Real.exp (ω * (t - s)) :=
      hb.bound (t - s) hts0
    refine h2.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hb.one_le)
    exact (mul_le_mul_of_nonneg_right (le_max_left ω 0) hts0).trans
      (mul_le_mul_of_nonneg_left htsT (le_max_right ω 0))
  calc ‖(semigroup S).realOperator (t - s) (B (u s))‖
      ≤ ‖(semigroup S).realOperator (t - s)‖ * ‖B (u s)‖ :=
        ((semigroup S).realOperator _).le_opNorm _
    _ ≤ K * (‖B‖ * ‖u‖) :=
        mul_le_mul hop ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hus (norm_nonneg B)))
          (norm_nonneg _) (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _))

/-- Extrapolation-space Duhamel integral
`extDuhamel S B u t = ∫ s in (0, t], S_{-1}(t - s)(B (u s))` in `ExtrapolationSpace S`. -/
def extDuhamel (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) : ExtrapolationSpace S :=
  ∫ s in Ioc 0 t, (semigroup S).realOperator (t - s) (B (u s))

theorem extDuhamel_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    extDuhamel S B u t = ∫ s in Ioc 0 t, (semigroup S).realOperator (t - s) (B (u s)) := rfl

@[simp]
theorem extDuhamel_of_nonpos (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))))
    {t : ℝ} (ht : t ≤ 0) : extDuhamel S B u t = 0 := by
  simp [extDuhamel_def, Ioc_eq_empty_of_le ht]

theorem extDuhamel_zero (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    extDuhamel S B u 0 = 0 :=
  extDuhamel_of_nonpos S B u le_rfl

theorem extDuhamel_add (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    extDuhamel S B (u + v) t = extDuhamel S B u t + extDuhamel S B v t := by
  rw [extDuhamel_def, extDuhamel_def, extDuhamel_def, ← integral_add
    (integrableOn_extDuhamelIntegrand S B u t) (integrableOn_extDuhamelIntegrand S B v t)]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hadd := ae_mono (Measure.restrict_mono (ioc_subset_ici_zero t) le_rfl) (Lp.coeFn_add u v)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hadd] with s hs hmem
  have hmem' := hs hmem
  simp only [Pi.add_apply] at hmem'
  simp only [hmem', map_add]

@[simp]
theorem extDuhamel_zero_input (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) (t : ℝ) :
    extDuhamel S B (0 : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) t = 0 := by
  have h := extDuhamel_add S B 0 0 t
  rw [zero_add] at h
  exact left_eq_add.mp h

theorem extDuhamel_smul (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (c : ℝ) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    extDuhamel S B (c • u) t = c • extDuhamel S B u t := by
  rw [extDuhamel_def, extDuhamel_def, ← integral_smul]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hsm := ae_mono (Measure.restrict_mono (ioc_subset_ici_zero t) le_rfl) (Lp.coeFn_smul c u)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsm] with s hs hmem
  have hmem' := hs hmem
  simp only [Pi.smul_apply] at hmem'
  simp only [hmem', map_smul]

theorem extDuhamel_neg (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    extDuhamel S B (-u) t = -extDuhamel S B u t := by
  have h : -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
  rw [h, extDuhamel_smul, neg_one_smul]

theorem extDuhamel_sub (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    extDuhamel S B (u - v) t = extDuhamel S B u t - extDuhamel S B v t := by
  rw [sub_eq_add_neg, extDuhamel_add, extDuhamel_neg, ← sub_eq_add_neg]

theorem extDuhamel_congr_ae_Ioc (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S)
    {u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))} {t : ℝ}
    (huv : (⇑u) =ᵐ[volume.restrict (Ioc 0 t)] (⇑v)) :
    extDuhamel S B u t = extDuhamel S B v t := by
  rw [extDuhamel_def, extDuhamel_def]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp huv] with s hs hmem
  rw [hs hmem]

/-- Cocycle decomposition of `extDuhamel` along `t + s` (`0 ≤ t`, `0 ≤ s`). -/
theorem extDuhamel_add_right (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S)
    (u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h2 : ∀ᵐ r ∂(volume.restrict (Ioc 0 s)), u (t + r) = v r) :
    extDuhamel S B u (t + s) =
      (semigroup S).realOperator s (extDuhamel S B u t) + extDuhamel S B v s := by
  rw [extDuhamel_def, extDuhamel_def, extDuhamel_def]
  have hint_all := integrableOn_extDuhamelIntegrand S B u (t + s)
  have hsplit : Ioc 0 (t + s) = Ioc 0 t ∪ Ioc t (t + s) :=
    (Ioc_union_Ioc_eq_Ioc ht (le_add_of_nonneg_right hs)).symm
  have hdisj : Disjoint (Ioc 0 t) (Ioc t (t + s)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
    (hint_all.mono_set (hsplit ▸ Set.subset_union_left))
    (hint_all.mono_set (hsplit ▸ Set.subset_union_right))]
  congr 1
  · rw [← ((semigroup S).realOperator s).integral_comp_comm
      (integrableOn_extDuhamelIntegrand S B u t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have htr : 0 ≤ t - r := sub_nonneg.mpr hr.2
    rw [show t + s - r = s + (t - r) by ring]
    exact congrArg (fun f ↦ f (B (u r))) ((semigroup S).realOperator_add s (t - r) hs htr)
  · have hcomp := intervalIntegral.integral_comp_add_right
      (fun r ↦ (semigroup S).realOperator (t + s - r) (B (u r))) t (a := 0) (b := s)
    rw [zero_add, add_comm s t] at hcomp
    rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right hs),
      ← intervalIntegral.integral_of_le hs, ← hcomp,
      intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h2] with r hr hmem
    have htr : u (r + t) = v r := by simpa [add_comm r t] using hr hmem
    rw [htr, show t + s - (r + t) = s - r by ring]

/-- An input operator `B : U →L[ℝ] ExtrapolationSpace S` is **$\infty$-admissible** for `S` if
`extDuhamel S B u t` lies in `X` (the range of `embed S`) for every `t > 0` and
`u ∈ L^∞([0, ∞), U)`. -/
def IsInftyAdmissible (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))),
    extDuhamel S B u t ∈ LinearMap.range (embed S).toLinearMap

theorem isInftyAdmissible_def (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) :
    IsInftyAdmissible S B =
      (∀ t : ℝ, 0 < t → ∀ u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))),
        extDuhamel S B u t ∈ LinearMap.range (embed S).toLinearMap) := rfl

@[simp]
theorem isInftyAdmissible_iff (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) :
    IsInftyAdmissible S B ↔
      ∀ t : ℝ, 0 < t → ∀ u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))),
        ∃ x : X, embed S x = extDuhamel S B u t := Iff.rfl

theorem IsInftyAdmissible.exists_embed_eq {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] ExtrapolationSpace S} (hB : IsInftyAdmissible S B) {t : ℝ} (ht : 0 ≤ t)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    ∃ x : X, embed S x = extDuhamel S B u t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact ⟨0, by simp⟩
  · exact hB t hpos u

/-- State-space lift `X` of the extrapolation-space Duhamel integral for an $\infty$-admissible
control operator `B`. -/
def liftDuhamel (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) : X :=
  if ht : 0 ≤ t then Classical.choose (hB.exists_embed_eq ht u) else 0

@[simp]
theorem embed_liftDuhamel (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))))
    {t : ℝ} (ht : 0 ≤ t) :
    embed S (liftDuhamel S B hB u t) = extDuhamel S B u t := by
  rw [liftDuhamel]
  split_ifs
  exact Classical.choose_spec (hB.exists_embed_eq ht u)

@[simp]
theorem liftDuhamel_of_neg (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))))
    {t : ℝ} (ht : t < 0) :
    liftDuhamel S B hB u t = 0 := by
  rw [liftDuhamel]
  split_ifs with h
  · exact absurd ht (not_lt.mpr h)
  · rfl

@[simp]
theorem liftDuhamel_zero (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    liftDuhamel S B hB u 0 = 0 := by
  apply embed_injective S
  simp [embed_liftDuhamel S B hB u le_rfl]

@[simp]
theorem liftDuhamel_zero_input (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) (hB : IsInftyAdmissible S B) (t : ℝ) :
    liftDuhamel S B hB (0 : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) t = 0 := by
  by_cases ht : 0 ≤ t
  · apply embed_injective S
    simp [embed_liftDuhamel S B hB 0 ht]
  · simp [liftDuhamel_of_neg S B hB 0 (not_le.mp ht)]

theorem liftDuhamel_add (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))))
    {t : ℝ} (ht : 0 ≤ t) :
    liftDuhamel S B hB (u + v) t = liftDuhamel S B hB u t + liftDuhamel S B hB v t := by
  apply embed_injective S
  rw [map_add, embed_liftDuhamel S B hB (u + v) ht, embed_liftDuhamel S B hB u ht,
    embed_liftDuhamel S B hB v ht, extDuhamel_add]

theorem liftDuhamel_smul (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (c : ℝ) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))))
    {t : ℝ} (ht : 0 ≤ t) :
    liftDuhamel S B hB (c • u) t = c • liftDuhamel S B hB u t := by
  apply embed_injective S
  rw [map_smul, embed_liftDuhamel S B hB (c • u) ht, embed_liftDuhamel S B hB u ht, extDuhamel_smul]

theorem liftDuhamel_neg (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))))
    {t : ℝ} (ht : 0 ≤ t) :
    liftDuhamel S B hB (-u) t = -liftDuhamel S B hB u t := by
  have h : -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
  rw [h, liftDuhamel_smul S B hB _ _ ht, neg_one_smul]

theorem liftDuhamel_sub (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))))
    {t : ℝ} (ht : 0 ≤ t) :
    liftDuhamel S B hB (u - v) t = liftDuhamel S B hB u t - liftDuhamel S B hB v t := by
  rw [sub_eq_add_neg, liftDuhamel_add S B hB _ _ ht, liftDuhamel_neg S B hB _ ht,
    ← sub_eq_add_neg]

theorem liftDuhamel_congr_ae_Ioc (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) (hB : IsInftyAdmissible S B)
    {u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))} {t : ℝ}
    (huv : (⇑u) =ᵐ[volume.restrict (Ioc 0 t)] (⇑v)) :
    liftDuhamel S B hB u t = liftDuhamel S B hB v t := by
  by_cases ht : 0 ≤ t
  · apply embed_injective S
    rw [embed_liftDuhamel S B hB u ht, embed_liftDuhamel S B hB v ht]
    exact extDuhamel_congr_ae_Ioc S B huv
  · rw [liftDuhamel_of_neg S B hB u (not_le.mp ht), liftDuhamel_of_neg S B hB v (not_le.mp ht)]

theorem semigroup_realOperator_embed (S : StronglyContinuousSemigroup X) {t : ℝ} (_ht : 0 ≤ t)
    (x : X) :
    (semigroup S).realOperator t (embed S x) = embed S (S.realOperator t x) := by
  rw [(semigroup S).realOperator_def, S.realOperator_def, semigroup_apply_embed]

theorem liftDuhamel_add_right (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) (hB : IsInftyAdmissible S B)
    (u v : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h2 : ∀ᵐ r ∂(volume.restrict (Ioc 0 s)), u (t + r) = v r) :
    liftDuhamel S B hB u (t + s) =
      S.realOperator s (liftDuhamel S B hB u t) + liftDuhamel S B hB v s := by
  apply embed_injective S
  rw [map_add, embed_liftDuhamel S B hB u (add_nonneg ht hs),
    ← semigroup_realOperator_embed S hs, embed_liftDuhamel S B hB u ht,
    embed_liftDuhamel S B hB v hs]
  exact extDuhamel_add_right S B u v ht hs h2

/-- An operator `B : U →L[ℝ] ExtrapolationSpace S` is **infinite-time $\infty$-admissible** if
it is $\infty$-admissible and there exists `h > 0` such that
`‖liftDuhamel S B hB u t‖ ≤ h * ‖u‖` uniformly over all `t > 0` and `u ∈ L^∞([0, ∞), U)`. -/
def IsInfiniteTimeInftyAdmissible (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) : Prop :=
  IsInftyAdmissible S B ∧
    ∃ h > (0 : ℝ), ∀ t : ℝ, 0 < t →
      ∀ u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))), ∀ x : X,
        embed S x = extDuhamel S B u t → ‖x‖ ≤ h * ‖u‖

theorem isInfiniteTimeInftyAdmissible_def (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) :
    IsInfiniteTimeInftyAdmissible S B =
      (IsInftyAdmissible S B ∧
        ∃ h > (0 : ℝ), ∀ t : ℝ, 0 < t →
          ∀ u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))), ∀ x : X,
            embed S x = extDuhamel S B u t → ‖x‖ ≤ h * ‖u‖) := rfl

@[simp]
theorem isInfiniteTimeInftyAdmissible_iff (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] ExtrapolationSpace S) :
    IsInfiniteTimeInftyAdmissible S B ↔
      IsInftyAdmissible S B ∧
        ∃ h > (0 : ℝ), ∀ t : ℝ, 0 < t →
          ∀ u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))), ∀ x : X,
            embed S x = extDuhamel S B u t → ‖x‖ ≤ h * ‖u‖ := Iff.rfl

theorem IsInfiniteTimeInftyAdmissible.isInftyAdmissible {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] ExtrapolationSpace S} (h : IsInfiniteTimeInftyAdmissible S B) :
    IsInftyAdmissible S B := h.1

theorem IsInfiniteTimeInftyAdmissible.exists_norm_le {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] ExtrapolationSpace S} (h : IsInfiniteTimeInftyAdmissible S B) :
    ∃ h₀ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → ∀ u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ))),
      ‖liftDuhamel S B h.isInftyAdmissible u t‖ ≤ h₀ * ‖u‖ := by
  obtain ⟨h₀, hh₀, hbound⟩ := h.2
  refine ⟨h₀, hh₀, fun t ht u ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [mul_nonneg hh₀.le (norm_nonneg u)]
  · exact hbound t hpos u _ (embed_liftDuhamel S B h.isInftyAdmissible u ht)

end Admissibility

/-- **Continuity hypothesis for mild trajectories of $\infty$-admissible linear systems**
(Arora, Preußler, and Schwenninger 2026, Corollary 1.2): for every $C_0$-semigroup `S` on a Banach
space `X`, every $\infty$-admissible control operator `B : U →L[ℝ] ExtrapolationSpace S`, every
initial state `x : X`, and every `u ∈ L^∞([0, ∞), U)`, the mild solution
`t ↦ S.realOperator t x + liftDuhamel S B hB u t` is continuous on `[0, ∞)` in the norm of `X`. -/
def InftyAdmissibleContinuousMildHypothesis (X U : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] : Prop :=
  ∀ (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
    (hB : IsInftyAdmissible S B) (x : X)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))),
    ContinuousOn (fun t : ℝ ↦ S.realOperator t x + liftDuhamel S B hB u t) (Ici 0)

theorem inftyAdmissibleContinuousMildHypothesis_def (X U : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] :
    InftyAdmissibleContinuousMildHypothesis X U =
      (∀ (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
        (hB : IsInftyAdmissible S B) (x : X)
        (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))),
        ContinuousOn (fun t : ℝ ↦ S.realOperator t x + liftDuhamel S B hB u t) (Ici 0)) := rfl

@[simp]
theorem inftyAdmissibleContinuousMildHypothesis_iff (X U : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] :
    InftyAdmissibleContinuousMildHypothesis X U ↔
      ∀ (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] ExtrapolationSpace S)
        (hB : IsInftyAdmissible S B) (x : X)
        (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))),
        ContinuousOn (fun t : ℝ ↦ S.realOperator t x + liftDuhamel S B hB u t) (Ici 0) :=
  Iff.rfl

/-! ### Unconditional base cases and separation witnesses -/

section BaseCases

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The zero control operator is $\infty$-admissible. -/
theorem isInftyAdmissible_zero (S : StronglyContinuousSemigroup X) :
    IsInftyAdmissible S (0 : U →L[ℝ] ExtrapolationSpace S) := by
  intro t _ u
  refine ⟨0, ?_⟩
  simp [extDuhamel_def]

/-- The zero control operator is infinite-time $\infty$-admissible. -/
theorem isInfiniteTimeInftyAdmissible_zero (S : StronglyContinuousSemigroup X) :
    IsInfiniteTimeInftyAdmissible S (0 : U →L[ℝ] ExtrapolationSpace S) := by
  refine ⟨isInftyAdmissible_zero S, 1, zero_lt_one, fun t _ u x hx ↦ ?_⟩
  have hx0 : embed S x = 0 := by simpa [extDuhamel_def] using hx
  have h0 : x = 0 := embed_injective S (hx0.trans (map_zero _).symm)
  simp [h0, norm_nonneg u]

private lemma integrableOn_duhamel_bounded (S : StronglyContinuousSemigroup X)
    (B₀ : U →L[ℝ] X) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) (t : ℝ) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (B₀ (u s))) (Ioc 0 t) volume := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * max t 0)
  have hScont : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
    continuousOn_univ.mp (S.continuousOn_realOperator_apply continuousOn_fst continuousOn_snd)
  have hu_sm : StronglyMeasurable (fun s ↦ B₀ (u s)) :=
    B₀.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)
  have hmeas : AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (B₀ (u s)))
      (volume.restrict (Ioc 0 t)) :=
    hScont.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        hu_sm.aestronglyMeasurable)
  have hconst : IntegrableOn (fun _ : ℝ ↦ K * (‖B₀‖ * ‖u‖)) (Ioc 0 t) volume :=
    integrableOn_const (by simp)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_norm_le_lp_Ioc u t] with s hs hus
  have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have htsT : t - s ≤ max t 0 := by linarith [hs.1, le_max_left t 0]
  have hop : ‖S.realOperator (t - s)‖ ≤ K := by
    have h2 : ‖S.realOperator (t - s)‖ ≤ M * Real.exp (ω * (t - s)) := hb.bound (t - s) hts0
    refine h2.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hb.one_le)
    exact (mul_le_mul_of_nonneg_right (le_max_left ω 0) hts0).trans
      (mul_le_mul_of_nonneg_left htsT (le_max_right ω 0))
  calc ‖S.realOperator (t - s) (B₀ (u s))‖
      ≤ ‖S.realOperator (t - s)‖ * ‖B₀ (u s)‖ := (S.realOperator _).le_opNorm _
    _ ≤ K * (‖B₀‖ * ‖u‖) :=
        mul_le_mul hop ((B₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left hus (norm_nonneg B₀)))
          (norm_nonneg _) (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _))

/-- For a bounded input operator `B₀ : U →L[ℝ] X`, the extrapolation Duhamel integral of
`(embed S).comp B₀` equals the embedded state-space Bochner integral. -/
theorem extDuhamel_embed_comp (S : StronglyContinuousSemigroup X) (B₀ : U →L[ℝ] X)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) {t : ℝ} (_ht : 0 ≤ t) :
    extDuhamel S ((embed S).comp B₀) u t =
      embed S (∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s))) := by
  rw [extDuhamel_def, ← (embed S).integral_comp_comm (integrableOn_duhamel_bounded S B₀ u t)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  change ((semigroup S).realOperator (t - s)) ((embed S) (B₀ (u s))) =
    (embed S) ((S.realOperator (t - s)) (B₀ (u s)))
  exact semigroup_realOperator_embed S (sub_nonneg.mpr hs.2) (B₀ (u s))

/-- Every bounded input operator `B₀ : U →L[ℝ] X` lifts via `embed S` to an $\infty$-admissible
control operator. -/
theorem isInftyAdmissible_embed_comp (S : StronglyContinuousSemigroup X) (B₀ : U →L[ℝ] X) :
    IsInftyAdmissible S ((embed S).comp B₀) := by
  intro t ht u
  exact ⟨∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s)),
    (extDuhamel_embed_comp S B₀ u ht.le).symm⟩

theorem liftDuhamel_embed_comp (S : StronglyContinuousSemigroup X) (B₀ : U →L[ℝ] X)
    (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) {t : ℝ} (ht : 0 ≤ t) :
    liftDuhamel S ((embed S).comp B₀) (isInftyAdmissible_embed_comp S B₀) u t =
      ∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s)) := by
  apply embed_injective S
  rw [embed_liftDuhamel S _ _ u ht, extDuhamel_embed_comp S B₀ u ht]

/-- Unconditional continuity on `[0, ∞)` of mild trajectories for any bounded input operator
`B₀ : U →L[ℝ] X` and `u ∈ L^∞([0, ∞), U)`. -/
theorem continuousOn_mild_embed_comp (S : StronglyContinuousSemigroup X) (B₀ : U →L[ℝ] X)
    (x : X) (u : Lp U ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    ContinuousOn (fun t : ℝ ↦ S.realOperator t x +
      liftDuhamel S ((embed S).comp B₀) (isInftyAdmissible_embed_comp S B₀) u t) (Ici 0) := by
  refine (S.realOperator_continuousOn_Ici x).add fun t₀ ht₀ ↦ ?_
  have hcongr : ContinuousWithinAt
      (fun t : ℝ ↦ ∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s))) (Ici 0) t₀ →
      ContinuousWithinAt (fun t : ℝ ↦ liftDuhamel S ((embed S).comp B₀)
        (isInftyAdmissible_embed_comp S B₀) u t) (Ici 0) t₀ := by
    refine fun hc ↦ hc.congr_of_eventuallyEq ?_ (liftDuhamel_embed_comp S B₀ u ht₀)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact liftDuhamel_embed_comp S B₀ u ht
  refine hcongr ?_
  set T : ℝ := t₀ + 1
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * T)
  have hK0 : 0 ≤ K := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let F : ℝ → ℝ → X :=
    fun t s ↦ (Ioc 0 t).indicator (fun s ↦ S.realOperator (t - s) (B₀ (u s))) s
  have hScont : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
    continuousOn_univ.mp (S.continuousOn_realOperator_apply continuousOn_fst continuousOn_snd)
  have hu_sm : StronglyMeasurable (fun s ↦ B₀ (u s)) :=
    B₀.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)
  have hmeas_all : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Icc 0 T)) := fun t ↦
    (hScont.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        hu_sm.aestronglyMeasurable)).indicator measurableSet_Ioc
  have hbound_int : IntegrableOn (fun _ : ℝ ↦ K * (‖B₀‖ * ‖u‖)) (Icc 0 T) volume :=
    integrableOn_const (by simp)
  have hint_eq : ∀ t ∈ Icc 0 T,
      (∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s))) = ∫ s in Icc 0 T, F t s := by
    intro t ht
    have hinter : Icc 0 T ∩ Ioc 0 t = Ioc 0 t :=
      inter_eq_right.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc, hinter]
  have hmem_Icc : t₀ ∈ Icc 0 T := ⟨ht₀, by linarith⟩
  have hwithin : ContinuousWithinAt (fun t ↦ ∫ s in Icc 0 T, F t s) (Icc 0 T) t₀ := by
    refine continuousWithinAt_of_dominated (μ := volume.restrict (Icc 0 T))
      (bound := fun _ ↦ K * (‖B₀‖ * ‖u‖)) (Eventually.of_forall hmeas_all) ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) (ae_norm_le_lp_Iic u)]
        with s _ hus
      dsimp only [F]
      by_cases hst : s ∈ Ioc 0 t
      · rw [Set.indicator_of_mem hst]
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst.2
        have htsT : t - s ≤ T := by linarith [hst.1, ht.2]
        have hop : ‖S.realOperator (t - s)‖ ≤ K := by
          refine (hb.bound (t - s) hts0).trans ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hb.one_le)
          exact (mul_le_mul_of_nonneg_right (le_max_left ω 0) hts0).trans
            (mul_le_mul_of_nonneg_left htsT (le_max_right ω 0))
        calc ‖S.realOperator (t - s) (B₀ (u s))‖
            ≤ ‖S.realOperator (t - s)‖ * ‖B₀ (u s)‖ := (S.realOperator _).le_opNorm _
          _ ≤ K * (‖B₀‖ * ‖u‖) := mul_le_mul hop
              ((B₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left hus (norm_nonneg B₀)))
              (norm_nonneg _) hK0
      · rw [Set.indicator_of_notMem hst, norm_zero]
        exact mul_nonneg hK0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (volume.ae_ne t₀)] with s _ hsne
      rcases le_or_gt s 0 with hs0 | hs0
      · have hzero : ∀ t : ℝ, F t s = 0 := fun t ↦
          Set.indicator_of_notMem (fun h : s ∈ Ioc 0 t ↦ hs0.not_gt h.1) _
        simpa [hzero] using (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ ↦ (0 : X)) (Icc 0 T) t₀)
      · rcases lt_or_gt_of_ne hsne with hst₀ | ht₀s
        · have hcont_all : Continuous (fun t : ℝ ↦ S.realOperator (t - s) (B₀ (u s))) :=
            (S.continuous_realOperator_apply (B₀ (u s))).comp (continuous_id.sub continuous_const)
          refine hcont_all.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hst₀)] with t ht
            exact Set.indicator_of_mem (⟨hs0, ht.le⟩ : s ∈ Ioc 0 t) _
          · exact Set.indicator_of_mem (⟨hs0, hst₀.le⟩ : s ∈ Ioc 0 t₀) _
        · refine (continuousWithinAt_const :
              ContinuousWithinAt (fun _ : ℝ ↦ (0 : X)) (Icc 0 T) t₀).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₀s)] with t ht
            exact Set.indicator_of_notMem (fun h : s ∈ Ioc 0 t ↦ ht.not_ge h.2) _
          · exact Set.indicator_of_notMem (fun h : s ∈ Ioc 0 t₀ ↦ ht₀s.not_ge h.2) _
  have hIcc_cont : ContinuousWithinAt
      (fun t ↦ ∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s))) (Icc 0 T) t₀ :=
    hwithin.congr (fun t ht ↦ hint_eq t ht) (hint_eq t₀ hmem_Icc)
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio T, isOpen_Iio, lt_add_one t₀, ?_⟩
    rintro t ⟨ht2, ht1⟩
    exact ⟨ht1, le_of_lt ht2⟩
  exact hIcc_cont.tendsto.mono_left (nhdsWithin_le_of_mem hnhds)

/-- If `S` is exponentially stable and `B₀ : U →L[ℝ] X` is bounded, then `(embed S).comp B₀` is
infinite-time $\infty$-admissible. -/
theorem isInfiniteTimeInftyAdmissible_embed_comp_of_isExpStable
    {S : StronglyContinuousSemigroup X} (hexp : RobustControl.IsExpStable S) (B₀ : U →L[ℝ] X) :
    IsInfiniteTimeInftyAdmissible S ((embed S).comp B₀) := by
  obtain ⟨ω, hω, M, hM, hbound⟩ := hexp.exists_norm_bound
  have hpos_den : 0 < -ω := neg_pos.mpr hω
  let h₀ : ℝ := (M * ‖B₀‖ + 1) / (-ω)
  refine ⟨isInftyAdmissible_embed_comp S B₀, h₀, div_pos (by positivity) hpos_den, ?_⟩
  intro t ht u x hx
  have hx_eq : x = ∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s)) :=
    embed_injective S (hx.trans (extDuhamel_embed_comp S B₀ u ht.le))
  rw [hx_eq]
  have hint_norm := (integrableOn_duhamel_bounded S B₀ u t).norm
  have hrhs_int : IntegrableOn (fun s ↦ M * Real.exp (ω * (t - s)) * (‖B₀‖ * ‖u‖))
      (Ioc 0 t) volume := by
    have hcont : Continuous (fun s : ℝ ↦ M * Real.exp (ω * (t - s)) * (‖B₀‖ * ‖u‖)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).mul continuous_const
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hle_int : ‖∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s))‖ ≤
      ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) * (‖B₀‖ * ‖u‖) := by
    calc ‖∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s))‖
        ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (B₀ (u s))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) * (‖B₀‖ * ‖u‖) := by
          refine setIntegral_mono_ae_restrict hint_norm hrhs_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_norm_le_lp_Ioc u t] with s hs hus
          have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
          calc ‖S.realOperator (t - s) (B₀ (u s))‖
              ≤ ‖S.realOperator (t - s)‖ * ‖B₀ (u s)‖ := (S.realOperator _).le_opNorm _
            _ ≤ (M * Real.exp (ω * (t - s))) * (‖B₀‖ * ‖u‖) :=
                mul_le_mul (hbound (t - s) hts0)
                  ((B₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left hus (norm_nonneg B₀)))
                  (norm_nonneg _) (mul_nonneg (zero_le_one.trans hM) (Real.exp_nonneg _))
  have hexp_int : ∫ s in Ioc 0 t, Real.exp (ω * (t - s)) =
      (1 - Real.exp (ω * t)) / (-ω) := by
    rw [← intervalIntegral.integral_of_le ht.le]
    have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ -Real.exp (ω * (t - r)) / ω)
        (Real.exp (ω * (t - s))) s := by
      intro s _
      have h1 : HasDerivAt (fun r ↦ ω * (t - r)) (-ω) s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul ω
      have h2 := h1.exp
      have h3 : HasDerivAt (fun r ↦ -Real.exp (ω * (t - r)) / ω)
          (-(Real.exp (ω * (t - s)) * -ω) / ω) s :=
        h2.neg.div_const ω
      have hval : -(Real.exp (ω * (t - s)) * -ω) / ω = Real.exp (ω * (t - s)) := by
        field_simp [hω.ne]
      exact hval ▸ h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.intervalIntegrable 0 t)]
    have hneg : t - t = 0 := sub_self t
    rw [hneg, mul_zero, Real.exp_zero, sub_zero]
    field_simp [hω.ne]
    ring
  have heq_mul : (∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) * (‖B₀‖ * ‖u‖)) =
      M * (‖B₀‖ * ‖u‖) * ∫ s in Ioc 0 t, Real.exp (ω * (t - s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  calc ‖∫ s in Ioc 0 t, S.realOperator (t - s) (B₀ (u s))‖
      ≤ ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) * (‖B₀‖ * ‖u‖) := hle_int
    _ = M * (‖B₀‖ * ‖u‖) * ∫ s in Ioc 0 t, Real.exp (ω * (t - s)) := heq_mul
    _ = M * (‖B₀‖ * ‖u‖) * ((1 - Real.exp (ω * t)) / (-ω)) := by rw [hexp_int]
    _ ≤ M * (‖B₀‖ * ‖u‖) * (1 / (-ω)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_nonneg _)) hpos_den.le
    _ ≤ ((M * ‖B₀‖ + 1) / (-ω)) * ‖u‖ := by
        have hdiff : ((M * ‖B₀‖ + 1) / (-ω)) * ‖u‖ - M * (‖B₀‖ * ‖u‖) * (1 / (-ω)) =
            ‖u‖ / (-ω) := by ring
        linarith [show 0 ≤ ‖u‖ / (-ω) from div_nonneg (norm_nonneg u) hpos_den.le]

/-- Separation witness: the identity operator on the non-exponentially-stable identity semigroup
over `ℝ` is $\infty$-admissible, yet not infinite-time $\infty$-admissible. -/
theorem exists_isInftyAdmissible_not_isInfiniteTime :
    ∃ (S : StronglyContinuousSemigroup ℝ) (B : ℝ →L[ℝ] ExtrapolationSpace S),
      IsInftyAdmissible S B ∧ ¬ IsInfiniteTimeInftyAdmissible S B := by
  let S : StronglyContinuousSemigroup ℝ := StronglyContinuousSemigroup.id ℝ
  let B : ℝ →L[ℝ] ExtrapolationSpace S := (embed S).comp (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨S, B, isInftyAdmissible_embed_comp S (ContinuousLinearMap.id ℝ ℝ), fun hinf ↦ ?_⟩
  obtain ⟨h₀, hh₀, hbound⟩ := hinf.exists_norm_le
  have hmem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ⊤ (volume.restrict (Ici (0 : ℝ))) :=
    memLp_top_const (1 : ℝ)
  let u : Lp ℝ ⊤ (volume.restrict (Ici (0 : ℝ))) := hmem.toLp (fun _ : ℝ ↦ (1 : ℝ))
  have hu_norm : ‖u‖ ≤ 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmem),
      eLpNorm_exponent_top aestronglyMeasurable_const]
    have hle : eLpNormEssSup (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ici (0 : ℝ))) ≤
        ENNReal.ofReal 1 := by
      refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun _ ↦ ?_)
      simp
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hval : liftDuhamel S B (isInftyAdmissible_embed_comp S (ContinuousLinearMap.id ℝ ℝ)) u
      (h₀ + 1) = h₀ + 1 := by
    rw [liftDuhamel_embed_comp S (ContinuousLinearMap.id ℝ ℝ) u (by linarith)]
    have hsub := Measure.restrict_mono (ioc_subset_ici_zero (h₀ + 1)) (le_refl (volume : Measure ℝ))
    have hcongr : (fun s : ℝ ↦ S.realOperator (h₀ + 1 - s) ((ContinuousLinearMap.id ℝ ℝ) (u s)))
        =ᵐ[volume.restrict (Ioc 0 (h₀ + 1))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_mono hsub (MemLp.coeFn_toLp hmem)] with s hs
      have hrop : S.realOperator (h₀ + 1 - s) ((ContinuousLinearMap.id ℝ ℝ) (u s)) = u s := by
        simp [S, StronglyContinuousSemigroup.realOperator_def]
      rw [hrop, hs]
    rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hcongr),
      setIntegral_const, smul_eq_mul]
    simp [Real.volume_real_Ioc_of_le (by linarith : (0 : ℝ) ≤ h₀ + 1)]
  have hle := hbound (h₀ + 1) (by linarith) u
  rw [hval, Real.norm_of_nonneg (by linarith)] at hle
  have hmul : h₀ * ‖u‖ ≤ h₀ := by simpa using mul_le_mul_of_nonneg_left hu_norm hh₀.le
  linarith

end BaseCases

end ExtrapolationSpace

end TauCeti.Semigroups
