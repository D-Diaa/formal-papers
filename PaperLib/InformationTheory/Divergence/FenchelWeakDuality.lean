module

public import PaperLib.InformationTheory.Divergence.Bregman.Generators
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Complex.Exponential
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Nonnegative-Domain Fenchel Conjugates, Ben-Tal Weak Duality, and Variance Expansions

This module develops the nonnegative-domain Legendre–Fenchel conjugate `f^*(s) = sup_{t ≥ 0}
(t s - f(t))` of convex $f$-divergence generators on `[0, ∞)`, establishes the Ben-Tal weak
duality bound for worst-case expectations over $f$-divergence ambiguity balls, and derives
closed-form conjugates and non-asymptotic variance expansions for Kullback–Leibler divergence
and squared Hellinger distance.

## Main declarations

* `InformationTheory.fDivScalarConj`, `InformationTheory.fDivScalarConj_def`,
  `InformationTheory.fDivScalarConj_apply`, `InformationTheory.fDivScalarConj_ne_bot`,
  `InformationTheory.fDivScalarConj_le_iff`: nonnegative-domain scalar Fenchel conjugate defined
  via `TauCeti.fenchelConjugate` on `LinearMap.mul ℝ ℝ`.
* `InformationTheory.sub_le_fDivScalarConj_of_nonneg`,
  `InformationTheory.mul_sub_le_toReal_fDivScalarConj`: nonnegative-domain Fenchel–Young
  inequalities in `EReal` and `ℝ`.
* `InformationTheory.absolutelyContinuous_of_fDiv_ne_top`,
  `InformationTheory.integrable_of_fDiv_ne_top_of_nonneg`,
  `InformationTheory.integral_eq_toReal_fDiv_of_nonneg`: absolute continuity and Bochner integral
  representation for finite nonnegative right-continuous $f$-divergences.
* `InformationTheory.integral_le_fenchelDualObj_of_fDiv_ne_top`,
  `InformationTheory.integral_le_fenchelDualObj_of_fDiv_le`: Ben-Tal weak duality upper bound on
  `∫ x, h x ∂P` over $f$-divergence balls `{P : D_f(P ‖ Q) ≤ ε}`.
* `InformationTheory.hellingerGen`, `InformationTheory.fDiv_klGen_eq_klDiv`,
  `InformationTheory.fDiv_hellingerGen_eq_ofReal_hellingerSq`: normalized KL and squared Hellinger
  generator bridges to `klDiv` and `hellingerSq`.
* `InformationTheory.fDivScalarConj_klGen`, `InformationTheory.exp_sub_one_le_add_sq`,
  `InformationTheory.fDivScalarConj_hellingerGen_of_lt_one`,
  `InformationTheory.fDivScalarConj_hellingerGen_of_one_le`,
  `InformationTheory.div_one_sub_le_add_two_mul_sq`: exact conjugates and quadratic Taylor upper
  bounds for KL and squared Hellinger generators.
* `InformationTheory.integral_sub_integral_le_two_mul_sqrt_variance_of_klDiv_le`,
  `InformationTheory.integral_sub_integral_le_three_mul_sqrt_variance_of_klDiv_le`,
  `InformationTheory.integral_sub_integral_le_two_mul_sqrt_two_mul_sqrt_variance_of_hellingerSq_le`,
  `InformationTheory.integral_sub_integral_le_two_add_sqrt_two_mul_sqrt_variance_of_hellingerSq_le`:
  non-asymptotic variance expansions for bounded measurable observables under small `klDiv` and
  `hellingerSq` perturbations.
* `InformationTheory.fDivScalarConj_klGen_attained`,
  `InformationTheory.fDivScalarConj_hellingerGen_attained`,
  `InformationTheory.exists_bernoulliMeasure_klDiv_variance_bound_witness`,
  `InformationTheory.exists_bernoulliMeasure_hellingerSq_variance_bound_witness`: exact conjugate
  attainment and concrete `Bool` non-vacuity witnesses.
-/

@[expose] public section

open Filter MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Part 1: Nonnegative-Domain Fenchel Conjugate and Ben-Tal Weak Duality -/

section WeakDuality

/-- Nonnegative-domain Legendre–Fenchel conjugate `f^*(s) = sup_{t ≥ 0} (t s - f(t))` of a real
generator `f : ℝ → ℝ`, valued in `EReal` and defined via `TauCeti.fenchelConjugate` on the
standard multiplication pairing `LinearMap.mul ℝ ℝ` by extending `f` by `⊤` on `(-∞, 0)`. -/
noncomputable def fDivScalarConj (f : ℝ → ℝ) (s : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun t : ℝ ↦ if 0 ≤ t then (f t : EReal) else ⊤) s

/-- Unapplied definitional formula for `fDivScalarConj` via `TauCeti.fenchelConjugate`. -/
theorem fDivScalarConj_def (f : ℝ → ℝ) :
    fDivScalarConj f = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun t : ℝ ↦ if 0 ≤ t then (f t : EReal) else ⊤) := rfl

/-- Explicit supremum representation of `fDivScalarConj f s` over nonnegative reals `t ≥ 0`. -/
theorem fDivScalarConj_apply (f : ℝ → ℝ) (s : ℝ) :
    fDivScalarConj f s = ⨆ (t : ℝ) (_ : 0 ≤ t), ((t * s - f t : ℝ) : EReal) := by
  rw [fDivScalarConj, TauCeti.fenchelConjugate_apply]
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · simp only [LinearMap.mul_apply', ht, ↓reduceIte, ← EReal.coe_sub]
      exact le_iSup₂_of_le t ht le_rfl
    · simp [ht]
  · refine iSup₂_le fun t ht ↦ le_iSup_of_le t (by simp [ht, EReal.coe_sub])

/-- The nonnegative-domain conjugate `fDivScalarConj f s` is never `-∞` (`⊥`), since the extended
generator is finite at `t = 0`. -/
theorem fDivScalarConj_ne_bot (f : ℝ → ℝ) (s : ℝ) : fDivScalarConj f s ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (x := (0 : ℝ)) (by simp) s

/-- Upper-bound characterization for `fDivScalarConj`: `fDivScalarConj f s ≤ a` if and only if
`((t * s - f t : ℝ) : EReal) ≤ a` for every `t ≥ 0`. -/
theorem fDivScalarConj_le_iff {f : ℝ → ℝ} {s : ℝ} {a : EReal} :
    fDivScalarConj f s ≤ a ↔ ∀ t : ℝ, 0 ≤ t → ((t * s - f t : ℝ) : EReal) ≤ a := by
  rw [fDivScalarConj_apply, iSup₂_le_iff]

/-- **Nonnegative-domain Fenchel–Young inequality in `EReal`**: for every `t ≥ 0`,
`((t * s - f t : ℝ) : EReal) ≤ fDivScalarConj f s`. -/
theorem sub_le_fDivScalarConj_of_nonneg (f : ℝ → ℝ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((t * s - f t : ℝ) : EReal) ≤ fDivScalarConj f s := by
  rw [fDivScalarConj_apply]
  exact le_iSup₂ (f := fun (u : ℝ) (_ : 0 ≤ u) ↦ ((u * s - f u : ℝ) : EReal)) t ht

/-- **Nonnegative-domain Fenchel–Young inequality in `ℝ`**: for every `t ≥ 0`, whenever
`fDivScalarConj f s ≠ ⊤`, one has `t * s ≤ f t + (fDivScalarConj f s).toReal`. -/
theorem mul_sub_le_toReal_fDivScalarConj {f : ℝ → ℝ} {s t : ℝ} (ht : 0 ≤ t)
    (hfin : fDivScalarConj f s ≠ ⊤) :
    t * s ≤ f t + (fDivScalarConj f s).toReal := by
  have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (f := fun u : ℝ ↦ if 0 ≤ u then (f u : EReal) else ⊤) (x := t) (y := s) (by simp [ht]) hfin
  simpa [ht, fDivScalarConj] using h

private lemma nonneg_of_pos_of_tendsto_zero {f : ℝ → ℝ} (hnonneg : ∀ t > 0, 0 ≤ f t)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact ge_of_tendsto hcont0 (eventually_nhdsWithin_of_forall fun u hu ↦ hnonneg u hu)
  · exact hnonneg t ht_pos

private lemma continuousOn_Ici_of_convexOn_Ioi {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ContinuousOn f (Set.Ici 0) := by
  have hf_pos : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · change Tendsto f (𝓝[Set.Ici 0] 0) (𝓝 (f 0))
    rw [show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by rw [← Set.insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hcont0⟩
  · exact (hf_pos.continuousAt (Ioi_mem_nhds ht_pos)).continuousWithinAt

private lemma measurable_comp_nonneg_of_convexOn_Ioi {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {r : α → ℝ} (hr : Measurable r) (hr_nn : ∀ x, 0 ≤ r x) :
    Measurable (fun x ↦ f (r x)) := by
  have hpiece : Measurable ((Set.Ici (0 : ℝ)).piecewise f (fun _ ↦ f 0)) :=
    (continuousOn_Ici_of_convexOn_Ioi hf hcont0).measurable_piecewise continuousOn_const
      measurableSet_Ici
  have heq : (fun x ↦ f (r x)) = fun x ↦ (Set.Ici (0 : ℝ)).piecewise f (fun _ ↦ f 0) (r x) := by
    ext x
    simp [Set.piecewise, hr_nn x]
  rw [heq]
  exact hpiece.comp hr

/-- Finiteness of `fDiv f P Q` implies absolute continuity `P ≪ Q`. -/
theorem absolutelyContinuous_of_fDiv_ne_top {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} {P Q : Measure α} (hfin : fDiv f P Q ≠ ⊤) : P ≪ Q := by
  by_contra hnac
  exact hfin (fDiv_of_not_ac f hnac)

/-- For a nonnegative right-continuous convex generator `f` normalized by `f 1 = 0`, finiteness of
`fDiv f P Q` between probability measures implies `Q`-integrability of
`x ↦ f (P.rnDeriv Q x).toReal`. -/
theorem integrable_of_fDiv_ne_top_of_nonneg {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : fDiv f P Q ≠ ⊤) :
    Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q := by
  have hPQ := absolutelyContinuous_of_fDiv_ne_top hfin
  have hm := measurable_comp_nonneg_of_convexOn_Ioi hf hcont0
    (P.measurable_rnDeriv Q).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
  have hnn : ∀ x, 0 ≤ f (P.rnDeriv Q x).toReal :=
    fun _ ↦ nonneg_of_pos_of_tendsto_zero hnonneg hcont0 ENNReal.toReal_nonneg
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ hnn)).mp ?_
  rwa [← fDiv_eq_lintegral_of_nonneg hf hf1 hnonneg hcont0 hPQ]

/-- For a nonnegative right-continuous convex generator `f` normalized by `f 1 = 0` and probability
measures `P, Q` with `fDiv f P Q ≠ ⊤`, the Bochner integral `∫ x, f (P.rnDeriv Q x).toReal ∂Q`
equals `(fDiv f P Q).toReal`. -/
theorem integral_eq_toReal_fDiv_of_nonneg {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : fDiv f P Q ≠ ⊤) :
    ∫ x, f (P.rnDeriv Q x).toReal ∂Q = (fDiv f P Q).toReal := by
  have hPQ := absolutelyContinuous_of_fDiv_ne_top hfin
  have hint := integrable_of_fDiv_ne_top_of_nonneg hf hf1 hnonneg hcont0 hfin
  have hnn : ∀ x, 0 ≤ f (P.rnDeriv Q x).toReal :=
    fun _ ↦ nonneg_of_pos_of_tendsto_zero hnonneg hcont0 ENNReal.toReal_nonneg
  rw [fDiv_eq_lintegral_of_nonneg hf hf1 hnonneg hcont0 hPQ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- **Exact Ben-Tal Fenchel weak duality for finite $f$-divergence**: for a nonnegative
right-continuous convex generator `f` on `(0, ∞)` with `f 1 = 0`, probability measures `P, Q`
with `fDiv f P Q ≠ ⊤`, multipliers `0 < lam` and `mu : ℝ`, and `h : α → ℝ` integrable under `P`
whose scaled conjugate `x ↦ (fDivScalarConj f ((h x - mu) / lam)).toReal` is finite `Q`-a.e. and
`Q`-integrable,
`∫ x, h x ∂P ≤ mu + lam * (fDiv f P Q).toReal +
  lam * ∫ x, (fDivScalarConj f ((h x - mu) / lam)).toReal ∂Q`. -/
theorem integral_le_fenchelDualObj_of_fDiv_ne_top {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : fDiv f P Q ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) (mu : ℝ) {h : α → ℝ}
    (hhP : Integrable h P)
    (hhQ : Integrable (fun x ↦ (fDivScalarConj f ((h x - mu) / lam)).toReal) Q)
    (hconj : ∀ᵐ x ∂Q, fDivScalarConj f ((h x - mu) / lam) ≠ ⊤) :
    ∫ x, h x ∂P ≤ mu + lam * (fDiv f P Q).toReal +
      lam * ∫ x, (fDivScalarConj f ((h x - mu) / lam)).toReal ∂Q := by
  have hPQ := absolutelyContinuous_of_fDiv_ne_top hfin
  set s : α → ℝ := fun x ↦ (h x - mu) / lam
  have hsP : Integrable s P := (hhP.sub (integrable_const mu)).div_const lam
  have hrsQ : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * s x) Q :=
    (integrable_toReal_rnDeriv_mul_iff hPQ).mpr hsP
  have hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q :=
    integrable_of_fDiv_ne_top_of_nonneg hf hf1 hnonneg hcont0 hfin
  have hae : (fun x ↦ (P.rnDeriv Q x).toReal * s x) ≤ᵐ[Q]
      fun x ↦ f (P.rnDeriv Q x).toReal + (fDivScalarConj f (s x)).toReal := by
    filter_upwards [hconj] with x hx
    exact mul_sub_le_toReal_fDivScalarConj ENNReal.toReal_nonneg hx
  have hint_le : ∫ x, s x ∂P ≤ (fDiv f P Q).toReal +
      ∫ x, (fDivScalarConj f (s x)).toReal ∂Q := by
    calc ∫ x, s x ∂P
        = ∫ x, (P.rnDeriv Q x).toReal * s x ∂Q := (integral_toReal_rnDeriv_mul hPQ).symm
      _ ≤ ∫ x, (f (P.rnDeriv Q x).toReal + (fDivScalarConj f (s x)).toReal) ∂Q :=
          integral_mono_ae hrsQ (hfQ.add hhQ) hae
      _ = (fDiv f P Q).toReal + ∫ x, (fDivScalarConj f (s x)).toReal ∂Q := by
          rw [integral_add hfQ hhQ, integral_eq_toReal_fDiv_of_nonneg hf hf1 hnonneg hcont0 hfin]
  have hsP_eq : ∫ x, s x ∂P = (∫ x, h x ∂P - mu) / lam := by
    dsimp [s]
    rw [integral_div, integral_sub hhP (integrable_const mu), integral_const, probReal_univ,
      one_smul]
  rw [hsP_eq, div_le_iff₀ hlam] at hint_le
  linarith

/-- **Ben-Tal Fenchel weak duality over an $f$-divergence ambiguity ball**: for a nonnegative
right-continuous convex generator `f` on `(0, ∞)` with `f 1 = 0`, probability measures `P, Q`
satisfying `fDiv f P Q ≤ ENNReal.ofReal ε` (`0 ≤ ε`), multipliers `0 < lam` and `mu : ℝ`, and
`h : α → ℝ` integrable under `P` whose scaled conjugate is finite `Q`-a.e. and `Q`-integrable,
`∫ x, h x ∂P ≤ mu + lam * ε + lam * ∫ x, (fDivScalarConj f ((h x - mu) / lam)).toReal ∂Q`. -/
theorem integral_le_fenchelDualObj_of_fDiv_le {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) (hdiv : fDiv f P Q ≤ ENNReal.ofReal ε)
    {lam : ℝ} (hlam : 0 < lam) (mu : ℝ) {h : α → ℝ}
    (hhP : Integrable h P)
    (hhQ : Integrable (fun x ↦ (fDivScalarConj f ((h x - mu) / lam)).toReal) Q)
    (hconj : ∀ᵐ x ∂Q, fDivScalarConj f ((h x - mu) / lam) ≠ ⊤) :
    ∫ x, h x ∂P ≤ mu + lam * ε +
      lam * ∫ x, (fDivScalarConj f ((h x - mu) / lam)).toReal ∂Q := by
  have hfin : fDiv f P Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiv
  have htoReal : (fDiv f P Q).toReal ≤ ε := (ENNReal.le_ofReal_iff_toReal_le hfin hε).mp hdiv
  have hbase := integral_le_fenchelDualObj_of_fDiv_ne_top hf hf1 hnonneg hcont0 hfin hlam mu
    hhP hhQ hconj
  nlinarith

end WeakDuality

/-! ### Part 2: Closed-Form Conjugates and Non-Asymptotic Variance Expansions -/

section KLAndHellinger

/-- Squared Hellinger convex generator `t ↦ (√t - 1) ^ 2` on `ℝ`, normalized by
`hellingerGen 1 = 0`. -/
noncomputable def hellingerGen (t : ℝ) : ℝ := (√t - 1) ^ 2

/-- Definitional formula for `hellingerGen`. -/
theorem hellingerGen_def (t : ℝ) : hellingerGen t = (√t - 1) ^ 2 := rfl

/-- Boundary value of `hellingerGen` at `0`. -/
@[simp, grind =]
theorem hellingerGen_zero : hellingerGen 0 = 1 := by simp [hellingerGen]

/-- Normalization of `hellingerGen` at `1`. -/
@[simp, grind =]
theorem hellingerGen_one : hellingerGen 1 = 0 := by simp [hellingerGen]

/-- `hellingerGen t` is nonnegative for every `t : ℝ`. -/
theorem hellingerGen_nonneg (t : ℝ) : 0 ≤ hellingerGen t := sq_nonneg _

/-- Equivalent subtraction form `klGen t = t * Real.log t - (t - 1)` of the normalized KL
generator `InformationTheory.klGen`. -/
theorem klGen_eq_mul_log_sub (t : ℝ) : klGen t = t * Real.log t - (t - 1) := by
  rw [klGen_def]
  ring

private lemma klGen_eq_klFun : klGen = klFun := by
  ext t
  rw [klGen_def, klFun_apply]
  ring

/-- `klGen t` is nonnegative for every `t ≥ 0`. -/
theorem klGen_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ klGen t := by
  rw [congrFun klGen_eq_klFun t]
  exact klFun_nonneg ht

private lemma convexOn_klGen_Ioi : ConvexOn ℝ (Set.Ioi 0) klGen := by
  rw [klGen_eq_klFun]
  exact convexOn_klFun.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)

private lemma tendsto_klGen_nhdsGT_zero : Tendsto klGen (𝓝[>] 0) (𝓝 (klGen 0)) := by
  have hc : Continuous klGen := klGen_eq_klFun ▸ continuous_klFun
  exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma convexOn_hellingerGen_Ioi : ConvexOn ℝ (Set.Ioi 0) hellingerGen := by
  change ConvexOn ℝ (Set.Ioi 0) (fun u ↦ (√u - 1) ^ 2)
  exact isStrictBregmanGenerator_sqrt_sub_one_sq.isBregmanGenerator.1.subset
    (Ioi_subset_Ici le_rfl) (convex_Ioi 0)

private lemma tendsto_hellingerGen_nhdsGT_zero :
    Tendsto hellingerGen (𝓝[>] 0) (𝓝 (hellingerGen 0)) := by
  have hc : Continuous hellingerGen := by unfold hellingerGen; fun_prop
  exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- **Normalized KL generator bridge**: for any probability measures `P` and `Q`,
`fDiv klGen P Q = klDiv P Q`. -/
theorem fDiv_klGen_eq_klDiv {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    fDiv klGen P Q = klDiv P Q := by
  by_cases hPQ : P ≪ Q; swap
  · rw [fDiv_of_not_ac _ hPQ, klDiv_of_not_ac hPQ]
  rw [fDiv_eq_lintegral_of_nonneg convexOn_klGen_Ioi klGen_one
    (fun _ ht ↦ klGen_nonneg ht.le) tendsto_klGen_nhdsGT_zero hPQ, ← fDiv_mul_log P Q]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have ha1 : ∀ t > 0, (1 : ℝ) * (t - 1) ≤ t * Real.log t := fun t ht ↦ by
    have h := klGen_nonneg ht.le; rw [klGen_eq_mul_log_sub] at h; linarith
  rw [fDiv_eq_lintegral_of_subgrad hcvx (by simp) ha1 hPQ]
  have h0 : ENNReal.ofReal (klGen 0) = fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 0 := by
    have ht1 : Tendsto (fDivShifted (fun t : ℝ ↦ t * Real.log t) 1) (𝓝[>] 0)
        (𝓝 (fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 0)) :=
      (continuousOn_fDivShifted hcvx (by simp) ha1 0 (by simp)).mono (Ioi_subset_Ici le_rfl)
    have hev : (fun t ↦ ENNReal.ofReal (klGen t)) =ᶠ[𝓝[>] 0]
        fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [fDivShifted_of_pos _ 1 ht, klGen_eq_mul_log_sub]; congr 1; ring
    exact tendsto_nhds_unique
      ((ENNReal.continuous_ofReal.tendsto (klGen 0)).comp tendsto_klGen_nhdsGT_zero)
      (ht1.congr' hev.symm)
  refine lintegral_congr fun x ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P.rnDeriv Q x)) with hx0 | hx_pos
  · rw [← hx0, h0]
  · rw [fDivShifted_of_pos _ 1 hx_pos, klGen_eq_mul_log_sub]; congr 1; ring

/-- **Squared Hellinger generator bridge**: for probability measures `P ≪ Q`,
`fDiv hellingerGen P Q = ENNReal.ofReal (hellingerSq P Q)`. -/
theorem fDiv_hellingerGen_eq_ofReal_hellingerSq {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv hellingerGen P Q = ENNReal.ofReal (hellingerSq P Q) :=
  fDiv_sqrt_sub_one_sq hPQ

private lemma exp_mul_sub_klGen (s : ℝ) :
    Real.exp s * s - klGen (Real.exp s) = Real.exp s - 1 := by
  rw [klGen_def, Real.log_exp]; ring

/-- **Closed-form Fenchel conjugate of `klGen`**: for every `s : ℝ`,
`fDivScalarConj klGen s = ((Real.exp s - 1 : ℝ) : EReal)`. -/
theorem fDivScalarConj_klGen (s : ℝ) :
    fDivScalarConj klGen s = ((Real.exp s - 1 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [fDivScalarConj_le_iff]; intro t ht; rw [EReal.coe_le_coe_iff]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_mul, klGen_zero, zero_sub]; linarith [Real.exp_pos s]
    · have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s - Real.log t)) ht_pos.le
      rw [Real.exp_sub, Real.exp_log ht_pos, mul_div_cancel₀ _ ht_pos.ne'] at hexp
      rw [klGen_def]; linarith
  · rw [← exp_mul_sub_klGen s]
    exact sub_le_fDivScalarConj_of_nonneg klGen s (Real.exp_pos s).le

/-- **Quadratic upper bound on the KL conjugate**: for all `|s| ≤ 1`,
`Real.exp s - 1 ≤ s + s ^ 2`. -/
theorem exp_sub_one_le_add_sq {s : ℝ} (hs : |s| ≤ 1) : Real.exp s - 1 ≤ s + s ^ 2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2]

private lemma inv_one_sub_sq_mul_sub_hellingerGen {s : ℝ} (hs : s < 1) :
    (1 - s)⁻¹ ^ 2 * s - hellingerGen ((1 - s)⁻¹ ^ 2) = s / (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  rw [hellingerGen_def, Real.sqrt_sq (inv_nonneg.mpr h1s.le)]
  field_simp [h1s.ne']; ring

/-- **Closed-form Fenchel conjugate of `hellingerGen` on `(-∞, 1)`**: for every `s < 1`,
`fDivScalarConj hellingerGen s = ((s / (1 - s) : ℝ) : EReal)`. -/
theorem fDivScalarConj_hellingerGen_of_lt_one {s : ℝ} (hs : s < 1) :
    fDivScalarConj hellingerGen s = ((s / (1 - s) : ℝ) : EReal) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  apply le_antisymm
  · rw [fDivScalarConj_le_iff]; intro t ht
    rw [EReal.coe_le_coe_iff, hellingerGen_def, le_div_iff₀ h1s]
    have hsq : 0 ≤ ((1 - s) * √t - 1) ^ 2 := sq_nonneg _
    have hid : (t * s - (√t - 1) ^ 2) * (1 - s) = s - ((1 - s) * √t - 1) ^ 2 := by
      calc (t * s - (√t - 1) ^ 2) * (1 - s)
          = (√t ^ 2 * s - (√t - 1) ^ 2) * (1 - s) := by rw [Real.sq_sqrt ht]
        _ = s - ((1 - s) * √t - 1) ^ 2 := by ring
    linarith
  · rw [← inv_one_sub_sq_mul_sub_hellingerGen hs]
    exact sub_le_fDivScalarConj_of_nonneg hellingerGen s (sq_nonneg _)

/-- **Divergence of the `hellingerGen` conjugate on `[1, ∞)`**: for every `1 ≤ s`,
`fDivScalarConj hellingerGen s = ⊤`. -/
theorem fDivScalarConj_hellingerGen_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    fDivScalarConj hellingerGen s = ⊤ := by
  by_contra hne
  set r : ℝ := (fDivScalarConj hellingerGen s).toReal + 1
  set u : ℝ := max 0 ((r + 2) / 2)
  have hu : 0 ≤ u := le_max_left 0 _
  have hur : (r + 2) / 2 ≤ u := le_max_right 0 _
  have hle := mul_sub_le_toReal_fDivScalarConj (f := hellingerGen) (s := s) (sq_nonneg u) hne
  rw [hellingerGen_def, Real.sqrt_sq hu] at hle
  have hmul : 0 ≤ u ^ 2 * (s - 1) := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hs)
  dsimp [r] at hur
  linarith

/-- **Quadratic upper bound on the Hellinger conjugate**: for all `|s| ≤ 1 / 2`,
`s / (1 - s) ≤ s + 2 * s ^ 2`. -/
theorem div_one_sub_le_add_two_mul_sq {s : ℝ} (hs : |s| ≤ 1 / 2) :
    s / (1 - s) ≤ s + 2 * s ^ 2 := by
  have hs_le : s ≤ 1 / 2 := (abs_le.mp hs).2
  have h1s : 0 < 1 - s := by linarith
  rw [div_le_iff₀ h1s]
  have hnonneg : 0 ≤ s ^ 2 * (1 - 2 * s) := mul_nonneg (sq_nonneg s) (by linarith)
  linarith

private lemma abs_sub_integral_le_two_mul_bound {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {h : α → ℝ} (hh_meas : Measurable h)
    {B : ℝ} (hh_bound : ∀ x, |h x| ≤ B) (x : α) :
    |h x - ∫ y, h y ∂Q| ≤ 2 * B := by
  have hhQ : Integrable h Q :=
    Integrable.of_bound hh_meas.aestronglyMeasurable B (ae_of_all _ hh_bound)
  have hmean : |∫ y, h y ∂Q| ≤ B := by
    calc |∫ y, h y ∂Q|
        ≤ ∫ y, |h y| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂Q := integral_mono hhQ.abs (integrable_const B) hh_bound
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  linarith [abs_sub (h x) (∫ y, h y ∂Q), hh_bound x]

private lemma integral_centered_div_eq_zero {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {h : α → ℝ} (hh_meas : Measurable h)
    {B : ℝ} (hh_bound : ∀ x, |h x| ≤ B) (lam : ℝ) :
    ∫ x, (h x - ∫ y, h y ∂Q) / lam ∂Q = 0 := by
  have hhQ : Integrable h Q :=
    Integrable.of_bound hh_meas.aestronglyMeasurable B (ae_of_all _ hh_bound)
  rw [integral_div, integral_sub hhQ (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self, zero_div]

private lemma integral_sq_centered_div_eq_variance_div_sq {α : Type*} [MeasurableSpace α]
    {Q : Measure α} {h : α → ℝ} (hh_meas : Measurable h) (lam : ℝ) :
    ∫ x, ((h x - ∫ y, h y ∂Q) / lam) ^ 2 ∂Q = variance h Q / lam ^ 2 := by
  simp_rw [div_pow]; rw [integral_div, ← variance_eq_integral hh_meas.aemeasurable]

/-- **Sharp factor-`2` KL non-asymptotic variance expansion**: for probability measures `P, Q`,
measurable `h : α → ℝ` with `∀ x, |h x| ≤ B` (`0 < B`) and `0 < variance h Q`, and `0 < ε`
satisfying `klDiv P Q ≤ ENNReal.ofReal ε` and `ε ≤ variance h Q / (4 * B ^ 2)`,
`∫ x, h x ∂P ≤ ∫ x, h x ∂Q + 2 * √(variance h Q * ε)`. -/
theorem integral_sub_integral_le_two_mul_sqrt_variance_of_klDiv_le {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {h : α → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : 0 < B) (hh_bound : ∀ x, |h x| ≤ B)
    (hvar : 0 < variance h Q) {ε : ℝ} (hε : 0 < ε) (hkl : klDiv P Q ≤ ENNReal.ofReal ε)
    (hε_le : ε ≤ variance h Q / (4 * B ^ 2)) :
    ∫ x, h x ∂P ≤ ∫ x, h x ∂Q + 2 * √(variance h Q * ε) := by
  set V := variance h Q
  set μQ := ∫ y, h y ∂Q
  set lam := √(V / ε)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hvar hε)
  have h2B_le : 2 * B ≤ lam := by
    have hmul : ε * (4 * B ^ 2) ≤ V := (le_div_iff₀ (by positivity)).mp hε_le
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * B)]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hε).mpr (by linarith))
  set s : α → ℝ := fun x ↦ (h x - μQ) / lam
  have hs_meas : Measurable s := (hh_meas.sub measurable_const).div_const lam
  have hs_abs : ∀ x, |s x| ≤ 1 := fun x ↦ by
    dsimp [s]; rw [abs_div, abs_of_pos hlam_pos, div_le_one hlam_pos]
    exact (abs_sub_integral_le_two_mul_bound Q hh_meas hh_bound x).trans h2B_le
  have hhP : Integrable h P :=
    Integrable.of_bound hh_meas.aestronglyMeasurable B (ae_of_all _ hh_bound)
  have hconj_eq : (fun x ↦ (fDivScalarConj klGen (s x)).toReal) = fun x ↦ Real.exp (s x) - 1 := by
    ext x; rw [fDivScalarConj_klGen, EReal.toReal_coe]
  have hexp_int : Integrable (fun x ↦ Real.exp (s x) - 1) Q := by
    refine Integrable.of_bound ((Real.measurable_exp.comp hs_meas).sub
      measurable_const).aestronglyMeasurable (Real.exp 1 + 1) (ae_of_all _ fun x ↦ ?_)
    have hexp_le : Real.exp (s x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp (hs_abs x)).2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.exp_pos (s x), Real.exp_pos 1], by linarith⟩
  have hhQ : Integrable (fun x ↦ (fDivScalarConj klGen (s x)).toReal) Q := hconj_eq ▸ hexp_int
  have hconj_fin : ∀ᵐ x ∂Q, fDivScalarConj klGen (s x) ≠ ⊤ :=
    ae_of_all _ fun x ↦ by rw [fDivScalarConj_klGen]; exact EReal.coe_ne_top _
  have hfDiv : fDiv klGen P Q ≤ ENNReal.ofReal ε := (fDiv_klGen_eq_klDiv P Q).trans_le hkl
  have hdual := integral_le_fenchelDualObj_of_fDiv_le convexOn_klGen_Ioi klGen_one
    (fun _ ht ↦ klGen_nonneg ht.le) tendsto_klGen_nhdsGT_zero hε.le hfDiv hlam_pos μQ
    hhP hhQ hconj_fin
  have hs_int : Integrable s Q :=
    Integrable.of_bound hs_meas.aestronglyMeasurable 1 (ae_of_all _ hs_abs)
  have hs2_int : Integrable (fun x ↦ s x ^ 2) Q := by
    refine Integrable.of_bound (hs_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [hs_abs x, abs_nonneg (s x)]
  have hint_conj : ∫ x, (fDivScalarConj klGen (s x)).toReal ∂Q ≤ ε := by
    rw [hconj_eq]
    calc ∫ x, (Real.exp (s x) - 1) ∂Q
        ≤ ∫ x, (s x + s x ^ 2) ∂Q :=
          integral_mono hexp_int (hs_int.add hs2_int) fun x ↦ exp_sub_one_le_add_sq (hs_abs x)
      _ = ∫ x, s x ∂Q + ∫ x, s x ^ 2 ∂Q := integral_add hs_int hs2_int
      _ = 0 + V / lam ^ 2 := by
          rw [integral_centered_div_eq_zero hh_meas hh_bound lam,
            integral_sq_centered_div_eq_variance_div_sq hh_meas lam]
      _ = ε := by rw [zero_add, Real.sq_sqrt (div_nonneg hvar.le hε.le), div_div_cancel₀ hvar.ne']
  have hlam_eps : lam * ε = √(V * ε) := by
    calc √(V / ε) * ε
        = √(V / ε) * √(ε ^ 2) := by rw [Real.sqrt_sq hε.le]
      _ = √(V / ε * ε ^ 2) := (Real.sqrt_mul (div_nonneg hvar.le hε.le) _).symm
      _ = √(V * ε) := by congr 1; field_simp [hε.ne']
  have hmul_conj : lam * ∫ x, (fDivScalarConj klGen (s x)).toReal ∂Q ≤ lam * ε :=
    mul_le_mul_of_nonneg_left hint_conj hlam_pos.le
  linarith

/-- **Non-asymptotic KL variance expansion**: for probability measures `P, Q`, measurable
`h : α → ℝ` with `∀ x, |h x| ≤ B` (`0 < B`) and `0 < variance h Q`, and `0 < ε` satisfying
`klDiv P Q ≤ ENNReal.ofReal ε` and `ε ≤ variance h Q / (4 * B ^ 2)`,
`∫ x, h x ∂P ≤ ∫ x, h x ∂Q + 3 * √(variance h Q * ε)`. -/
theorem integral_sub_integral_le_three_mul_sqrt_variance_of_klDiv_le {α : Type*}
    [MeasurableSpace α] {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {h : α → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : 0 < B) (hh_bound : ∀ x, |h x| ≤ B)
    (hvar : 0 < variance h Q) {ε : ℝ} (hε : 0 < ε) (hkl : klDiv P Q ≤ ENNReal.ofReal ε)
    (hε_le : ε ≤ variance h Q / (4 * B ^ 2)) :
    ∫ x, h x ∂P ≤ ∫ x, h x ∂Q + 3 * √(variance h Q * ε) := by
  have h2 := integral_sub_integral_le_two_mul_sqrt_variance_of_klDiv_le hh_meas hB hh_bound hvar
    hε hkl hε_le
  linarith [Real.sqrt_nonneg (variance h Q * ε)]

/-- **Sharp factor-`2√2` squared-Hellinger non-asymptotic variance expansion**: for probability
measures `P ≪ Q`, measurable `h : α → ℝ` with `∀ x, |h x| ≤ B` (`0 < B`) and `0 < variance h Q`,
and `0 < ε` satisfying `hellingerSq P Q ≤ ε` and `ε ≤ variance h Q / (8 * B ^ 2)`,
`∫ x, h x ∂P ≤ ∫ x, h x ∂Q + 2 * √2 * √(variance h Q * ε)`. -/
theorem integral_sub_integral_le_two_mul_sqrt_two_mul_sqrt_variance_of_hellingerSq_le
    {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {h : α → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : 0 < B) (hh_bound : ∀ x, |h x| ≤ B)
    (hvar : 0 < variance h Q) {ε : ℝ} (hε : 0 < ε) (hhel : hellingerSq P Q ≤ ε)
    (hε_le : ε ≤ variance h Q / (8 * B ^ 2)) :
    ∫ x, h x ∂P ≤ ∫ x, h x ∂Q + 2 * √2 * √(variance h Q * ε) := by
  set V := variance h Q
  set μQ := ∫ y, h y ∂Q
  set lam := √(2 * V / ε)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by positivity) hε)
  have h4B_le : 4 * B ≤ lam := by
    have hmul : ε * (8 * B ^ 2) ≤ V := (le_div_iff₀ (by positivity)).mp hε_le
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * B)]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hε).mpr (by linarith))
  set s : α → ℝ := fun x ↦ (h x - μQ) / lam
  have hs_meas : Measurable s := (hh_meas.sub measurable_const).div_const lam
  have hs_abs : ∀ x, |s x| ≤ 1 / 2 := fun x ↦ by
    dsimp [s]; rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
    have hbd := abs_sub_integral_le_two_mul_bound Q hh_meas hh_bound x
    linarith
  have hs_lt_one : ∀ x, s x < 1 := fun x ↦ by linarith [(abs_le.mp (hs_abs x)).2]
  have hhP : Integrable h P :=
    Integrable.of_bound hh_meas.aestronglyMeasurable B (ae_of_all _ hh_bound)
  have hconj_eq : (fun x ↦ (fDivScalarConj hellingerGen (s x)).toReal) =
      fun x ↦ s x / (1 - s x) := by
    ext x; rw [fDivScalarConj_hellingerGen_of_lt_one (hs_lt_one x), EReal.toReal_coe]
  have hrat_int : Integrable (fun x ↦ s x / (1 - s x)) Q := by
    refine Integrable.of_bound (hs_meas.div (measurable_const.sub hs_meas)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ ?_)
    have hsx := hs_abs x
    have h1s : 1 / 2 ≤ 1 - s x := by linarith [(abs_le.mp hsx).2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - s x),
      div_le_one (by linarith : 0 < 1 - s x)]
    exact hsx.trans h1s
  have hhQ : Integrable (fun x ↦ (fDivScalarConj hellingerGen (s x)).toReal) Q :=
    hconj_eq ▸ hrat_int
  have hconj_fin : ∀ᵐ x ∂Q, fDivScalarConj hellingerGen (s x) ≠ ⊤ :=
    ae_of_all _ fun x ↦ by
      rw [fDivScalarConj_hellingerGen_of_lt_one (hs_lt_one x)]; exact EReal.coe_ne_top _
  have hfDiv : fDiv hellingerGen P Q ≤ ENNReal.ofReal ε :=
    (fDiv_hellingerGen_eq_ofReal_hellingerSq hPQ).trans_le (ENNReal.ofReal_le_ofReal hhel)
  have hdual := integral_le_fenchelDualObj_of_fDiv_le convexOn_hellingerGen_Ioi hellingerGen_one
    (fun t _ ↦ hellingerGen_nonneg t) tendsto_hellingerGen_nhdsGT_zero hε.le hfDiv hlam_pos μQ
    hhP hhQ hconj_fin
  have hs_int : Integrable s Q :=
    Integrable.of_bound hs_meas.aestronglyMeasurable (1 / 2) (ae_of_all _ hs_abs)
  have hs2_int : Integrable (fun x ↦ 2 * s x ^ 2) Q := by
    refine Integrable.of_bound (measurable_const.mul (hs_meas.pow_const 2)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs]; nlinarith [hs_abs x, abs_nonneg (s x)]
  have hint_conj : ∫ x, (fDivScalarConj hellingerGen (s x)).toReal ∂Q ≤ ε := by
    rw [hconj_eq]
    calc ∫ x, s x / (1 - s x) ∂Q
        ≤ ∫ x, (s x + 2 * s x ^ 2) ∂Q :=
          integral_mono hrat_int (hs_int.add hs2_int)
            fun x ↦ div_one_sub_le_add_two_mul_sq (hs_abs x)
      _ = ∫ x, s x ∂Q + 2 * ∫ x, s x ^ 2 ∂Q := by
          rw [integral_add hs_int hs2_int, integral_const_mul]
      _ = 0 + 2 * (V / lam ^ 2) := by
          rw [integral_centered_div_eq_zero hh_meas hh_bound lam,
            integral_sq_centered_div_eq_variance_div_sq hh_meas lam]
      _ = ε := by
          rw [zero_add, Real.sq_sqrt (div_nonneg (by positivity) hε.le)]
          field_simp [hvar.ne', hε.ne']
  have hlam_eps : lam * ε = √2 * √(V * ε) := by
    calc √(2 * V / ε) * ε
        = √(2 * V / ε) * √(ε ^ 2) := by rw [Real.sqrt_sq hε.le]
      _ = √(2 * V / ε * ε ^ 2) := (Real.sqrt_mul (div_nonneg (by positivity) hε.le) _).symm
      _ = √(2 * (V * ε)) := by congr 1; field_simp [hε.ne']
      _ = √2 * √(V * ε) := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  have hmul_conj : lam * ∫ x, (fDivScalarConj hellingerGen (s x)).toReal ∂Q ≤ lam * ε :=
    mul_le_mul_of_nonneg_left hint_conj hlam_pos.le
  linarith

/-- **Non-asymptotic squared-Hellinger variance expansion**: for probability measures `P ≪ Q`,
measurable `h : α → ℝ` with `∀ x, |h x| ≤ B` (`0 < B`) and `0 < variance h Q`, and `0 < ε`
satisfying `hellingerSq P Q ≤ ε` and `ε ≤ variance h Q / (8 * B ^ 2)`,
`∫ x, h x ∂P ≤ ∫ x, h x ∂Q + (2 + √2) * √(variance h Q * ε)`. -/
theorem integral_sub_integral_le_two_add_sqrt_two_mul_sqrt_variance_of_hellingerSq_le
    {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {h : α → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : 0 < B) (hh_bound : ∀ x, |h x| ≤ B)
    (hvar : 0 < variance h Q) {ε : ℝ} (hε : 0 < ε) (hhel : hellingerSq P Q ≤ ε)
    (hε_le : ε ≤ variance h Q / (8 * B ^ 2)) :
    ∫ x, h x ∂P ≤ ∫ x, h x ∂Q + (2 + √2) * √(variance h Q * ε) := by
  have hsharp := integral_sub_integral_le_two_mul_sqrt_two_mul_sqrt_variance_of_hellingerSq_le
    hPQ hh_meas hB hh_bound hvar hε hhel hε_le
  have hsqrt2_le : √2 ≤ 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg (variance h Q * ε)]

end KLAndHellinger

/-! ### Part 3: Conjugate Attainment and Concrete `Bool` Non-Vacuity Witnesses -/

section Witnesses

/-- **Exact attainment of the KL conjugate**: for every `s : ℝ`, the nonnegative-domain Fenchel
supremum `fDivScalarConj klGen s` is attained at the strictly positive point `t = Real.exp s`. -/
theorem fDivScalarConj_klGen_attained (s : ℝ) :
    0 < Real.exp s ∧
      Real.exp s * s - klGen (Real.exp s) = Real.exp s - 1 ∧
      ((Real.exp s * s - klGen (Real.exp s) : ℝ) : EReal) = fDivScalarConj klGen s :=
  ⟨Real.exp_pos s, exp_mul_sub_klGen s, by rw [exp_mul_sub_klGen, fDivScalarConj_klGen]⟩

/-- **Exact attainment of the squared-Hellinger conjugate**: for every `s < 1`, the
nonnegative-domain Fenchel supremum `fDivScalarConj hellingerGen s` is attained at the strictly
positive point `t = (1 - s)⁻¹ ^ 2`. -/
theorem fDivScalarConj_hellingerGen_attained {s : ℝ} (hs : s < 1) :
    0 < (1 - s)⁻¹ ^ 2 ∧
      (1 - s)⁻¹ ^ 2 * s - hellingerGen ((1 - s)⁻¹ ^ 2) = s / (1 - s) ∧
      (((1 - s)⁻¹ ^ 2 * s - hellingerGen ((1 - s)⁻¹ ^ 2) : ℝ) : EReal) =
        fDivScalarConj hellingerGen s :=
  ⟨sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hs)), inv_one_sub_sq_mul_sub_hellingerGen hs,
    by rw [inv_one_sub_sq_mul_sub_hellingerGen hs, fDivScalarConj_hellingerGen_of_lt_one hs]⟩

private lemma bernoulli_integral_bool (p : unitInterval) (f : Bool → ℝ) :
    ∫ x, f x ∂bernoulliMeasure true false p = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have ht : (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hf : (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl
  simp [smul_eq_mul, ht, hf]

private lemma bernoulli_variance_bool (q : unitInterval) (f : Bool → ℝ) :
    variance f (bernoulliMeasure true false q) =
      (q : ℝ) * (1 - (q : ℝ)) * (f true - f false) ^ 2 := by
  rw [variance_eq_integral AEMeasurable.of_discrete, bernoulli_integral_bool,
    bernoulli_integral_bool]
  ring

private lemma bernoulli_five_eighths_half_props :
    let P : Measure Bool := bernoulliMeasure true false ⟨5 / 8, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let h : Bool → ℝ := fun b ↦ if b then 1 else -1
    P ≪ Q ∧ Measurable h ∧ (∀ b, |h b| ≤ 1) ∧ variance h Q = 1 ∧
      0 < klDiv P Q ∧ klDiv P Q ≤ ENNReal.ofReal (1 / 16 : ℝ) ∧
      0 < hellingerSq P Q ∧ hellingerSq P Q ≤ (1 / 16 : ℝ) ∧
      0 < ∫ x, h x ∂P - ∫ x, h x ∂Q := by
  let p : unitInterval := ⟨5 / 8, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  let h : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hq0 : 0 < (q : ℝ) := by norm_num [q]
  have hq1 : (q : ℝ) < 1 := by norm_num [q]
  have hQ_ne : ∀ b : Bool, Q {b} ≠ 0 := by
    rintro (_ | _)
    · rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
        ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      change (1 - (q : ℝ)) ≠ 0; norm_num [q]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
        ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      exact hq0.ne'
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_ne
  have hh_meas : Measurable h := fun _ _ ↦ trivial
  have hh_bd : ∀ b : Bool, |h b| ≤ 1 := by rintro (_ | _) <;> norm_num [h]
  have hvar_eq : variance h Q = 1 := by rw [bernoulli_variance_bool]; norm_num [q, h]
  have hkl_pos : 0 < klDiv P Q := by
    have hpin := ofReal_two_mul_sq_sub_le_binaryKL p q
    rw [binaryKL_def] at hpin
    exact lt_of_lt_of_le (by rw [ENNReal.ofReal_pos]; norm_num [p, q]) hpin
  have hkl_le : klDiv P Q ≤ ENNReal.ofReal (1 / 16 : ℝ) := by
    refine (klDiv_le_chiSqDiv P Q).trans ?_
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1]
    exact ENNReal.ofReal_le_ofReal (by norm_num [p, q])
  have hPQ_ne : P ≠ Q := fun heq ↦ by
    have ht := congrArg (fun μ : Measure Bool ↦ μ.real {true}) heq
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
      at ht
    norm_num [p, q] at ht
  have hhel_pos : 0 < hellingerSq P Q :=
    lt_of_le_of_ne (hellingerSq_nonneg P Q) (Ne.symm (hellingerSq_eq_zero_iff.not.mpr hPQ_ne))
  have hhel_le : hellingerSq P Q ≤ (1 / 16 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 16)).mp
      ((ofReal_hellingerSq_le_klDiv P Q).trans hkl_le)
  have hshift : 0 < ∫ x, h x ∂P - ∫ x, h x ∂Q := by
    rw [bernoulli_integral_bool, bernoulli_integral_bool]; norm_num [p, q, h]
  exact ⟨hPQ, hh_meas, hh_bd, hvar_eq, hkl_pos, hkl_le, hhel_pos, hhel_le, hshift⟩

/-- **Concrete `Bool` non-vacuity witness for the KL variance expansion**: taking
`P = Ber(5/8)`, `Q = Ber(1/2)`, `h = ±1` (`B = 1`), and `ε = 1 / 16` simultaneously satisfies
all hypotheses of `integral_sub_integral_le_three_mul_sqrt_variance_of_klDiv_le` with strictly
positive `klDiv P Q` and strictly positive expectation shift `∫ h ∂P - ∫ h ∂Q = 1 / 4`. -/
theorem exists_bernoulliMeasure_klDiv_variance_bound_witness :
    ∃ (P Q : Measure Bool) (h : Bool → ℝ) (B ε : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      Measurable h ∧ 0 < B ∧ (∀ b, |h b| ≤ B) ∧
      0 < variance h Q ∧ 0 < ε ∧
      0 < klDiv P Q ∧ klDiv P Q ≤ ENNReal.ofReal ε ∧
      ε ≤ variance h Q / (4 * B ^ 2) ∧
      0 < ∫ x, h x ∂P - ∫ x, h x ∂Q ∧
      ∫ x, h x ∂P ≤ ∫ x, h x ∂Q + 3 * √(variance h Q * ε) := by
  obtain ⟨_, hh_meas, hh_bd, hvar_eq, hkl_pos, hkl_le, _, _, hshift⟩ :=
    bernoulli_five_eighths_half_props
  have hvar_pos : 0 < variance (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by linarith
  have hε_le : (1 / 16 : ℝ) ≤ variance (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) / (4 * (1 : ℝ) ^ 2) := by
    rw [hvar_eq]; norm_num
  exact ⟨_, _, _, 1, 1 / 16, inferInstance, inferInstance, hh_meas, zero_lt_one, hh_bd,
    hvar_pos, by norm_num, hkl_pos, hkl_le, hε_le, hshift,
    integral_sub_integral_le_three_mul_sqrt_variance_of_klDiv_le hh_meas zero_lt_one hh_bd
      hvar_pos (by norm_num) hkl_le hε_le⟩

/-- **Concrete `Bool` non-vacuity witness for the squared-Hellinger variance expansion**: taking
`P = Ber(5/8)`, `Q = Ber(1/2)`, `h = ±1` (`B = 1`), and `ε = 1 / 16` simultaneously satisfies
all hypotheses of
`integral_sub_integral_le_two_add_sqrt_two_mul_sqrt_variance_of_hellingerSq_le` with `P ≪ Q`,
strictly positive `hellingerSq P Q`, and strictly positive expectation shift. -/
theorem exists_bernoulliMeasure_hellingerSq_variance_bound_witness :
    ∃ (P Q : Measure Bool) (h : Bool → ℝ) (B ε : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
      Measurable h ∧ 0 < B ∧ (∀ b, |h b| ≤ B) ∧
      0 < variance h Q ∧ 0 < ε ∧
      0 < hellingerSq P Q ∧ hellingerSq P Q ≤ ε ∧
      ε ≤ variance h Q / (8 * B ^ 2) ∧
      0 < ∫ x, h x ∂P - ∫ x, h x ∂Q ∧
      ∫ x, h x ∂P ≤ ∫ x, h x ∂Q + (2 + √2) * √(variance h Q * ε) := by
  obtain ⟨hPQ, hh_meas, hh_bd, hvar_eq, _, _, hhel_pos, hhel_le, hshift⟩ :=
    bernoulli_five_eighths_half_props
  have hvar_pos : 0 < variance (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by linarith
  have hε_le : (1 / 16 : ℝ) ≤ variance (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) / (8 * (1 : ℝ) ^ 2) := by
    rw [hvar_eq]; norm_num
  exact ⟨_, _, _, 1, 1 / 16, inferInstance, inferInstance, hPQ, hh_meas, zero_lt_one, hh_bd,
    hvar_pos, by norm_num, hhel_pos, hhel_le, hε_le, hshift,
    integral_sub_integral_le_two_add_sqrt_two_mul_sqrt_variance_of_hellingerSq_le hPQ hh_meas
      zero_lt_one hh_bd hvar_pos (by norm_num) hhel_le hε_le⟩

end Witnesses

end InformationTheory
