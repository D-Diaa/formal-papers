module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.Rolle

/-!
# Extended-Real Interval Integrals, Fundamental Theorem of Calculus, and Rolle's Theorem

This module develops oriented interval integration over `[-\infty, \infty]` (`EReal`), local
integrability up to infinite endpoints, continuity of primitives on `EReal` (including at `⊥` and
`⊤`), the Fundamental Theorem of Calculus and Lebesgue Differentiation Theorem on order-connected
subsets of `EReal`, and Rolle's theorem on compactified intervals `[a, b] \subseteq EReal`.

## Main definitions

* `PaperLib.MeasureTheory.erealIntervalIntegral`: oriented Lebesgue integral over `(c, x) ∩ ℝ` for
  endpoints `c, x : EReal`.
* `PaperLib.MeasureTheory.LocallyIntegrableOnEReal`: integrability over `([a, b] ∩ ℝ)` for all
  ordered pairs `a ≤ b` in `I ⊆ EReal`.
* `PaperLib.MeasureTheory.AENonzeroSignOn`: almost-everywhere strict positivity or strict
  negativity on `I ∩ ℝ`.

## Main results

* `PaperLib.MeasureTheory.AENonzeroSignOn.erealIntervalIntegral_ne_zero`: nonvanishing of
  `erealIntervalIntegral g c x` for `c ≠ x` under almost-everywhere constant strict sign.
* `PaperLib.MeasureTheory.erealIntervalIntegral_add_adjacent`: interval additivity across adjacent
  endpoints in `EReal`.
* `PaperLib.MeasureTheory.continuousOn_erealIntervalIntegral`: continuity of
  `x ↦ erealIntervalIntegral f c x` on `I ⊆ EReal`, including at `⊥` and `⊤`.
* `PaperLib.MeasureTheory.hasDerivWithinAt_erealIntervalIntegral_of_continuousOn`: FTC-1 on
  `(↑) ⁻¹' I`.
* `PaperLib.MeasureTheory.ae_hasDerivAt_erealIntervalIntegral`: Lebesgue Differentiation Theorem on
  `(↑) ⁻¹' I`.
* `PaperLib.MeasureTheory.erealIntervalIntegral_eq_sub_of_hasDerivWithinAt`: FTC-2 on `I ⊆ EReal`.
* `PaperLib.EReal.exists_hasDerivAt_eq_zero_Icc`,
  `PaperLib.EReal.exists_hasDerivWithinAt_eq_zero_Icc`,
  `PaperLib.EReal.exists_deriv_eq_zero_Icc`: Rolle's theorem on `[a, b] ⊆ EReal`.

## References

* V. I. Bogachev, *Measure Theory*, Springer, 2007, doi:10.1007/978-3-540-34514-5.
* D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013, doi:10.1007/978-1-4614-6956-8.
* G. D. Anderson, M. K. Vamanamurthy, and M. Vuorinen, *Monotonicity Rules in Calculus*,
  Amer. Math. Monthly 113 (2006), no. 9, 805–816, doi:10.1080/00029890.2006.11920367.
* I. Pinelis, *L'Hospital Rules for Monotonicity and the Wilker–Anglesio Inequality*,
  Amer. Math. Monthly 111 (2004), no. 10, 905–909, doi:10.1080/00029890.2004.11920156.
-/

public section

open Filter Set Topology

/-! ### 1. Extended-real interval integrals and local integrability -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section ERealIntervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oriented Lebesgue integral of `f : EReal → E` from `c : EReal` to `x : EReal`, integrating
`t ↦ f (t : EReal)` over `{t : ℝ | c < t < x}` when `c ≤ x` and negating the integral over
`{t : ℝ | x < t < c}` when `x < c`. -/
@[expose] noncomputable def erealIntervalIntegral (f : EReal → E) (c x : EReal) : E :=
  if c ≤ x then
    ∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo c x, f (t : EReal)
  else
    -∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo x c, f (t : EReal)

theorem erealIntervalIntegral_def (f : EReal → E) (c x : EReal) :
    erealIntervalIntegral f c x =
      if c ≤ x then
        ∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo c x, f (t : EReal)
      else
        -∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo x c, f (t : EReal) :=
  rfl

/-- When `c ≤ x`, `erealIntervalIntegral f c x` is the set integral over `(↑) ⁻¹' Ioo c x`. -/
theorem erealIntervalIntegral_of_le (f : EReal → E) {c x : EReal} (h : c ≤ x) :
    erealIntervalIntegral f c x = ∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo c x, f (t : EReal) := by
  simp [erealIntervalIntegral, h]

/-- When `x ≤ c`, `erealIntervalIntegral f c x` is `-∫ t in (↑) ⁻¹' Ioo x c, f t`. -/
theorem erealIntervalIntegral_of_ge (f : EReal → E) {c x : EReal} (h : x ≤ c) :
    erealIntervalIntegral f c x = -∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo x c, f (t : EReal) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp [erealIntervalIntegral]
  · simp [erealIntervalIntegral, hlt.not_ge]

@[simp, grind =]
theorem erealIntervalIntegral_self (f : EReal → E) (c : EReal) :
    erealIntervalIntegral f c c = 0 := by
  simp [erealIntervalIntegral]

@[simp, grind =]
theorem erealIntervalIntegral_zero (c x : EReal) :
    erealIntervalIntegral (0 : EReal → E) c x = 0 := by
  simp [erealIntervalIntegral]

/-- Swapping the endpoints negates `erealIntervalIntegral`. -/
theorem erealIntervalIntegral_swap (f : EReal → E) (c x : EReal) :
    erealIntervalIntegral f x c = -erealIntervalIntegral f c x := by
  rcases lt_trichotomy c x with hlt | rfl | hgt
  · rw [erealIntervalIntegral_of_le f hlt.le, erealIntervalIntegral_of_ge f hlt.le]
  · simp
  · rw [erealIntervalIntegral_of_ge f hgt.le, erealIntervalIntegral_of_le f hgt.le, neg_neg]

@[simp, grind =]
theorem erealIntervalIntegral_coe_coe (f : EReal → E) (a b : ℝ) :
    erealIntervalIntegral f (a : EReal) (b : EReal) = ∫ t in a..b, f (t : EReal) := by
  have hpre : ∀ u v : ℝ, ((↑) : ℝ → EReal) ⁻¹' Set.Ioo (u : EReal) (v : EReal) = Set.Ioo u v := by
    intro u v; ext t; simp
  rcases le_or_gt a b with hab | hba
  · rw [erealIntervalIntegral_of_le f (EReal.coe_le_coe_iff.mpr hab), hpre,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  · rw [erealIntervalIntegral_of_ge f (EReal.coe_le_coe_iff.mpr hba.le), hpre,
      intervalIntegral.integral_of_ge hba.le, integral_Ioc_eq_integral_Ioo]

@[simp, grind =]
theorem erealIntervalIntegral_neg (f : EReal → E) (c x : EReal) :
    erealIntervalIntegral (-f) c x = -erealIntervalIntegral f c x := by
  by_cases h : c ≤ x
  · simp [erealIntervalIntegral_of_le _ h, integral_neg]
  · simp [erealIntervalIntegral_of_ge _ (le_of_not_ge h), integral_neg]

@[simp]
theorem erealIntervalIntegral_neg' (f : EReal → E) (c x : EReal) :
    erealIntervalIntegral (fun t ↦ -f t) c x = -erealIntervalIntegral f c x :=
  erealIntervalIntegral_neg f c x

@[simp, grind =]
theorem erealIntervalIntegral_const_smul (r : ℝ) (f : EReal → E) (c x : EReal) :
    erealIntervalIntegral (r • f) c x = r • erealIntervalIntegral f c x := by
  by_cases h : c ≤ x
  · simp [erealIntervalIntegral_of_le _ h, integral_smul]
  · simp [erealIntervalIntegral_of_ge _ (le_of_not_ge h), integral_smul]

@[simp]
theorem erealIntervalIntegral_const_smul' (r : ℝ) (f : EReal → E) (c x : EReal) :
    erealIntervalIntegral (fun t ↦ r • f t) c x = r • erealIntervalIntegral f c x :=
  erealIntervalIntegral_const_smul r f c x

/-- Extended-real interval integrals agree when the integrands agree almost everywhere on
`(↑) ⁻¹' uIoo c x`. -/
theorem erealIntervalIntegral_congr_ae {f g : EReal → E} {c x : EReal}
    (h : (fun t : ℝ ↦ f t) =ᵐ[volume.restrict (((↑) : ℝ → EReal) ⁻¹' Set.uIoo c x)]
      (fun t : ℝ ↦ g t)) :
    erealIntervalIntegral f c x = erealIntervalIntegral g c x := by
  rcases le_total c x with hcx | hxc
  · rw [Set.uIoo_of_le hcx] at h
    rw [erealIntervalIntegral_of_le f hcx, erealIntervalIntegral_of_le g hcx]
    exact setIntegral_congr_ae (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
      (ae_imp_of_ae_restrict h)
  · rw [Set.uIoo_of_ge hxc] at h
    rw [erealIntervalIntegral_of_ge f hxc, erealIntervalIntegral_of_ge g hxc, neg_inj]
    exact setIntegral_congr_ae (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
      (ae_imp_of_ae_restrict h)

/-- Linearity of `erealIntervalIntegral` under addition for functions integrable on
`(↑) ⁻¹' uIoo c x`. -/
theorem erealIntervalIntegral_add {f g : EReal → E} {c x : EReal}
    (hf : IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.uIoo c x))
    (hg : IntegrableOn (fun t : ℝ ↦ g t) (((↑) : ℝ → EReal) ⁻¹' Set.uIoo c x)) :
    erealIntervalIntegral (f + g) c x =
      erealIntervalIntegral f c x + erealIntervalIntegral g c x := by
  rcases le_total c x with hcx | hxc
  · rw [Set.uIoo_of_le hcx] at hf hg
    simp only [erealIntervalIntegral_of_le _ hcx, Pi.add_apply]
    exact integral_add hf hg
  · rw [Set.uIoo_of_ge hxc] at hf hg
    simp only [erealIntervalIntegral_of_ge _ hxc, Pi.add_apply]
    rw [integral_add hf hg, neg_add]

/-- Linearity of `erealIntervalIntegral` under subtraction for functions integrable on
`(↑) ⁻¹' uIoo c x`. -/
theorem erealIntervalIntegral_sub {f g : EReal → E} {c x : EReal}
    (hf : IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.uIoo c x))
    (hg : IntegrableOn (fun t : ℝ ↦ g t) (((↑) : ℝ → EReal) ⁻¹' Set.uIoo c x)) :
    erealIntervalIntegral (f - g) c x =
      erealIntervalIntegral f c x - erealIntervalIntegral g c x := by
  rw [sub_eq_add_neg, erealIntervalIntegral_add hf hg.neg, erealIntervalIntegral_neg,
    sub_eq_add_neg]

end ERealIntervalIntegral

section LocallyIntegrableOnEReal

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `f : EReal → E` is locally integrable on `I : Set EReal` if `t ↦ f (t : EReal)` is
integrable on `((↑) : ℝ → EReal) ⁻¹' Icc a b` for all `a, b ∈ I` with `a ≤ b`. When `⊥ ∈ I` or
`⊤ ∈ I`, this includes integrability up to the corresponding infinite endpoint. -/
@[expose] def LocallyIntegrableOnEReal (f : EReal → E) (I : Set EReal) : Prop :=
  ∀ ⦃a b : EReal⦄, a ∈ I → b ∈ I → a ≤ b →
    IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.Icc a b)

theorem locallyIntegrableOnEReal_def (f : EReal → E) (I : Set EReal) :
    LocallyIntegrableOnEReal f I =
      ∀ ⦃a b : EReal⦄, a ∈ I → b ∈ I → a ≤ b →
        IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.Icc a b) :=
  rfl

theorem locallyIntegrableOnEReal_iff {f : EReal → E} {I : Set EReal} :
    LocallyIntegrableOnEReal f I ↔
      ∀ ⦃a b : EReal⦄, a ∈ I → b ∈ I → a ≤ b →
        IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.Icc a b) :=
  Iff.rfl

@[simp]
theorem locallyIntegrableOnEReal_empty (f : EReal → E) :
    LocallyIntegrableOnEReal f ∅ :=
  fun _ _ ha ↦ False.elim ha

/-- Negation preserves `LocallyIntegrableOnEReal`. -/
protected theorem LocallyIntegrableOnEReal.neg {f : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) :
    LocallyIntegrableOnEReal (-f) I :=
  fun _ _ ha hb hab ↦ (hf ha hb hab).neg

@[simp, grind =]
theorem locallyIntegrableOnEReal_neg_iff {f : EReal → E} {I : Set EReal} :
    LocallyIntegrableOnEReal (-f) I ↔ LocallyIntegrableOnEReal f I :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, LocallyIntegrableOnEReal.neg⟩

/-- Scalar multiplication preserves `LocallyIntegrableOnEReal`. -/
protected theorem LocallyIntegrableOnEReal.smul [NormedSpace ℝ E] {f : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) (r : ℝ) :
    LocallyIntegrableOnEReal (r • f) I :=
  fun _ _ ha hb hab ↦ (hf ha hb hab).smul r

/-- Addition preserves `LocallyIntegrableOnEReal`. -/
protected theorem LocallyIntegrableOnEReal.add {f g : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) (hg : LocallyIntegrableOnEReal g I) :
    LocallyIntegrableOnEReal (f + g) I :=
  fun _ _ ha hb hab ↦ (hf ha hb hab).add (hg ha hb hab)

/-- Subtraction preserves `LocallyIntegrableOnEReal`. -/
protected theorem LocallyIntegrableOnEReal.sub {f g : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) (hg : LocallyIntegrableOnEReal g I) :
    LocallyIntegrableOnEReal (f - g) I :=
  fun _ _ ha hb hab ↦ (hf ha hb hab).sub (hg ha hb hab)

/-- Monotonicity of `LocallyIntegrableOnEReal` in the domain set. -/
theorem LocallyIntegrableOnEReal.mono_set {f : EReal → E} {I J : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) (hJI : J ⊆ I) :
    LocallyIntegrableOnEReal f J :=
  fun _ _ ha hb hab ↦ hf (hJI ha) (hJI hb) hab

/-- Under `LocallyIntegrableOnEReal f I`, `f` is integrable on `(↑) ⁻¹' uIcc c x` for `c, x ∈ I`. -/
theorem LocallyIntegrableOnEReal.integrableOn_uIcc {f : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) {c x : EReal} (hc : c ∈ I) (hx : x ∈ I) :
    IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.uIcc c x) := by
  rcases le_total c x with hcx | hxc
  · exact Set.uIcc_of_le hcx ▸ hf hc hx hcx
  · exact Set.uIcc_of_ge hxc ▸ hf hx hc hxc

/-- Under `LocallyIntegrableOnEReal f I`, `f` is integrable on `(↑) ⁻¹' uIoo c x` for `c, x ∈ I`. -/
theorem LocallyIntegrableOnEReal.integrableOn_uIoo {f : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) {c x : EReal} (hc : c ∈ I) (hx : x ∈ I) :
    IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.uIoo c x) :=
  (hf.integrableOn_uIcc hc hx).mono_set (Set.preimage_mono Set.uIoo_subset_uIcc_self)

/-- On the image `Real.toEReal '' J` of an order-connected set `J ⊆ ℝ`,
`LocallyIntegrableOnEReal` is equivalent to `LocallyIntegrableOn` on `J`. -/
theorem locallyIntegrableOnEReal_image_coe_iff {f : EReal → E} {J : Set ℝ}
    (hJ : J.OrdConnected) :
    LocallyIntegrableOnEReal f (Real.toEReal '' J) ↔
      LocallyIntegrableOn (fun t : ℝ ↦ f t) J := by
  have hpre : ∀ a b : ℝ, ((↑) : ℝ → EReal) ⁻¹' Set.Icc (a : EReal) (b : EReal) = Set.Icc a b := by
    intro a b; ext t; simp
  constructor
  · intro hf x hx
    by_cases hL : ∃ a ∈ J, a < x
    · rcases hL with ⟨a, haJ, hax⟩
      by_cases hR : ∃ b ∈ J, x < b
      · rcases hR with ⟨b, hbJ, hxb⟩
        refine ⟨Set.Icc a b, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hax hxb), ?_⟩
        rw [← hpre]
        exact hf (Set.mem_image_of_mem _ haJ) (Set.mem_image_of_mem _ hbJ)
          (EReal.coe_le_coe_iff.mpr (hax.trans hxb).le)
      · push Not at hR
        refine ⟨Set.Icc a x, ?_, ?_⟩
        · rw [mem_nhdsWithin]
          exact ⟨Set.Ioi a, isOpen_Ioi, hax, fun y ⟨hy_gt, hyJ⟩ ↦ ⟨hy_gt.le, hR y hyJ⟩⟩
        · rw [← hpre]
          exact hf (Set.mem_image_of_mem _ haJ) (Set.mem_image_of_mem _ hx)
            (EReal.coe_le_coe_iff.mpr hax.le)
    · push Not at hL
      by_cases hR : ∃ b ∈ J, x < b
      · rcases hR with ⟨b, hbJ, hxb⟩
        refine ⟨Set.Icc x b, ?_, ?_⟩
        · rw [mem_nhdsWithin]
          exact ⟨Set.Iio b, isOpen_Iio, hxb, fun y ⟨hy_lt, hyJ⟩ ↦ ⟨hL y hyJ, hy_lt.le⟩⟩
        · rw [← hpre]
          exact hf (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hbJ)
            (EReal.coe_le_coe_iff.mpr hxb.le)
      · push Not at hR
        refine ⟨Set.Icc x x, ?_, ?_⟩
        · rw [mem_nhdsWithin]
          exact ⟨Set.univ, isOpen_univ, trivial, fun y ⟨_, hyJ⟩ ↦ ⟨hL y hyJ, hR y hyJ⟩⟩
        · rw [← hpre]
          exact hf (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hx) le_rfl
  · rintro hf _ _ ⟨a, haJ, rfl⟩ ⟨b, hbJ, rfl⟩ _
    rw [hpre]
    exact hf.integrableOn_compact_subset (hJ.out haJ hbJ) isCompact_Icc

end LocallyIntegrableOnEReal

section AENonzeroSignOn

/-- A real-valued function `g : EReal → ℝ` has almost-everywhere constant nonzero sign on
`I : Set EReal` if either `0 < g t` for almost every real `t` with `(t : EReal) ∈ I` or `g t < 0`
for almost every real `t` with `(t : EReal) ∈ I`. -/
@[expose] def AENonzeroSignOn (g : EReal → ℝ) (I : Set EReal) : Prop :=
  (∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), 0 < g t) ∨
    (∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), g t < 0)

theorem aeNonzeroSignOn_def (g : EReal → ℝ) (I : Set EReal) :
    AENonzeroSignOn g I =
      ((∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), 0 < g t) ∨
        (∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), g t < 0)) :=
  rfl

theorem aeNonzeroSignOn_iff {g : EReal → ℝ} {I : Set EReal} :
    AENonzeroSignOn g I ↔
      (∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), 0 < g t) ∨
        (∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), g t < 0) :=
  Iff.rfl

/-- Negating `g` preserves `AENonzeroSignOn`. -/
protected theorem AENonzeroSignOn.neg {g : EReal → ℝ} {I : Set EReal}
    (hg : AENonzeroSignOn g I) :
    AENonzeroSignOn (-g) I := by
  rcases hg with hpos | hneg
  · exact Or.inr (hpos.mono fun _ ht ↦ neg_lt_zero.mpr ht)
  · exact Or.inl (hneg.mono fun _ ht ↦ neg_pos.mpr ht)

@[simp, grind =]
theorem aeNonzeroSignOn_neg_iff {g : EReal → ℝ} {I : Set EReal} :
    AENonzeroSignOn (-g) I ↔ AENonzeroSignOn g I :=
  ⟨fun h ↦ neg_neg g ▸ h.neg, AENonzeroSignOn.neg⟩

/-- Monotonicity of `AENonzeroSignOn` in the domain set. -/
theorem AENonzeroSignOn.mono_set {g : EReal → ℝ} {I J : Set EReal}
    (hg : AENonzeroSignOn g I) (hJI : J ⊆ I) :
    AENonzeroSignOn g J := by
  have hpre : ((↑) : ℝ → EReal) ⁻¹' J ⊆ ((↑) : ℝ → EReal) ⁻¹' I := Set.preimage_mono hJI
  rcases hg with hpos | hneg
  · exact Or.inl (ae_restrict_of_ae_restrict_of_subset hpre hpos)
  · exact Or.inr (ae_restrict_of_ae_restrict_of_subset hpre hneg)

private lemma volume_preimage_Ioo_pos {a b : EReal} (hab : a < b) :
    0 < volume (((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b) := by
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hab
  lift m to ℝ using ⟨ne_top_of_lt hm₂, ne_bot_of_gt hm₁⟩
  obtain ⟨u, hu₁, hu₂⟩ := exists_between hm₁
  lift u to ℝ using ⟨ne_top_of_lt (hu₂.trans hm₂), ne_bot_of_gt hu₁⟩
  have hsub : Set.Ioo u m ⊆ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b := fun t ht ↦
    ⟨hu₁.trans (EReal.coe_lt_coe_iff.mpr ht.1), (EReal.coe_lt_coe_iff.mpr ht.2).trans hm₂⟩
  have hum : u < m := EReal.coe_lt_coe_iff.mp hu₂
  exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hum)).trans_le (measure_mono hsub)

/-- If `a < b` in `EReal` and `g : EReal → ℝ` is integrable and almost everywhere strictly positive
on `(↑) ⁻¹' Ioo a b`, then its integral over `(↑) ⁻¹' Ioo a b` is strictly positive. -/
theorem setIntegral_preimage_Ioo_pos {g : EReal → ℝ} {a b : EReal} (hab : a < b)
    (hg_int : IntegrableOn (fun t : ℝ ↦ g t) (((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b))
    (hg_pos : ∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b), 0 < g t) :
    0 < ∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b, g (t : EReal) := by
  set S := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b
  have hS_meas : MeasurableSet S := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hg_pos.mono fun _ ht ↦ ht.le) hg_int]
  have hae : (Function.support (fun t : ℝ ↦ g t) ∩ S : Set ℝ) =ᵐ[volume] S := by
    have h1 : ∀ᵐ t ∂volume, t ∈ S → g t ≠ 0 :=
      (ae_restrict_iff' hS_meas).mp (hg_pos.mono fun _ ht ↦ ht.ne')
    filter_upwards [h1] with t ht
    exact ⟨fun h ↦ h.2, fun hS ↦ ⟨ht hS, hS⟩⟩
  rw [measure_congr hae]
  exact volume_preimage_Ioo_pos hab

/-- If `g : EReal → ℝ` is locally integrable and almost everywhere strictly positive on an
order-connected set `I ⊆ EReal`, then `0 < erealIntervalIntegral g u v` whenever `u < v` in `I`. -/
theorem erealIntervalIntegral_pos_of_ae_pos {g : EReal → ℝ} {I : Set EReal}
    (hI : I.OrdConnected) (hg_int : LocallyIntegrableOnEReal g I)
    (hg_pos : ∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), 0 < g t)
    {u v : EReal} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
    0 < erealIntervalIntegral g u v := by
  rw [erealIntervalIntegral_of_le g huv.le]
  have hsub : ((↑) : ℝ → EReal) ⁻¹' Set.Ioo u v ⊆ ((↑) : ℝ → EReal) ⁻¹' I :=
    Set.preimage_mono (Set.Ioo_subset_Icc_self.trans (hI.out hu hv))
  have hint : IntegrableOn (fun t : ℝ ↦ g t) (((↑) : ℝ → EReal) ⁻¹' Set.Ioo u v) := by
    simpa [Set.uIoo_of_le huv.le] using hg_int.integrableOn_uIoo hu hv
  exact setIntegral_preimage_Ioo_pos huv hint (ae_restrict_of_ae_restrict_of_subset hsub hg_pos)

/-- If `g` is locally integrable with almost-everywhere nonzero constant sign on an order-connected
set `I ⊆ EReal`, then `erealIntervalIntegral g c x ≠ 0` for all distinct `c, x ∈ I`. -/
theorem AENonzeroSignOn.erealIntervalIntegral_ne_zero {g : EReal → ℝ} {I : Set EReal}
    (hI : I.OrdConnected) (hg_int : LocallyIntegrableOnEReal g I) (hg : AENonzeroSignOn g I)
    {c x : EReal} (hc : c ∈ I) (hx : x ∈ I) (hcx : c ≠ x) :
    erealIntervalIntegral g c x ≠ 0 := by
  rcases lt_or_gt_of_ne hcx with hlt | hgt
  · rcases hg with hpos | hneg
    · exact (erealIntervalIntegral_pos_of_ae_pos hI hg_int hpos hc hx hlt).ne'
    · rw [← neg_ne_zero, ← erealIntervalIntegral_neg]
      exact (erealIntervalIntegral_pos_of_ae_pos hI hg_int.neg
        (hneg.mono fun _ ht ↦ neg_pos.mpr ht) hc hx hlt).ne'
  · rw [erealIntervalIntegral_swap g x c, neg_ne_zero]
    rcases hg with hpos | hneg
    · exact (erealIntervalIntegral_pos_of_ae_pos hI hg_int hpos hx hc hgt).ne'
    · rw [← neg_ne_zero, ← erealIntervalIntegral_neg]
      exact (erealIntervalIntegral_pos_of_ae_pos hI hg_int.neg
        (hneg.mono fun _ ht ↦ neg_pos.mpr ht) hx hc hgt).ne'

end AENonzeroSignOn

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma setIntegral_preimage_Ioo_add_of_le {f : EReal → E} {a b c : EReal}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hac : IntegrableOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' Set.Ioo a c)) :
    (∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b, f (t : EReal)) +
      (∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo b c, f (t : EReal)) =
      ∫ t in ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a c, f (t : EReal) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  rcases eq_or_lt_of_le hbc with rfl | hbc_lt
  · simp
  lift b to ℝ using ⟨ne_top_of_lt hbc_lt, ne_bot_of_gt hab_lt⟩
  set S₁ := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b
  set S₂ := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo b c
  set S := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a c
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ lt_asymm ht₁.2 ht₂.1
  have hS₂_meas : MeasurableSet S₂ := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hS₁_sub : S₁ ⊆ S := Set.preimage_mono (Set.Ioo_subset_Ioo_right hbc_lt.le)
  have hS₂_sub : S₂ ⊆ S := Set.preimage_mono (Set.Ioo_subset_Ioo_left hab_lt.le)
  rw [← setIntegral_union hdisj hS₂_meas (hac.mono_set hS₁_sub) (hac.mono_set hS₂_sub)]
  refine setIntegral_congr_set ?_
  have hb_null : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff]
  filter_upwards [hb_null] with t htb
  simp only [S₁, S₂, S, Set.mem_union, Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, (EReal.coe_lt_coe_iff.mpr h2).trans hbc_lt⟩
    · exact ⟨hab_lt.trans (EReal.coe_lt_coe_iff.mpr h1), h2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne htb with hlt | hgt
    · exact Or.inl ⟨h1, hlt⟩
    · exact Or.inr ⟨hgt, h2⟩

/-- Interval additivity of `erealIntervalIntegral` across adjacent endpoints in `I` under
`LocallyIntegrableOnEReal`. -/
theorem erealIntervalIntegral_add_adjacent {f : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) {a b c : EReal}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    erealIntervalIntegral f a b + erealIntervalIntegral f b c =
      erealIntervalIntegral f a c := by
  have hm : min a (min b c) ∈ I := by
    rcases min_choice a (min b c) with h₁ | h₁ <;> rw [h₁]
    · exact ha
    · rcases min_choice b c with h₂ | h₂ <;> rw [h₂]
      · exact hb
      · exact hc
  have hM : max a (max b c) ∈ I := by
    rcases max_choice a (max b c) with h₁ | h₁ <;> rw [h₁]
    · exact ha
    · rcases max_choice b c with h₂ | h₂ <;> rw [h₂]
      · exact hb
      · exact hc
  have hint_all : IntegrableOn (fun t : ℝ ↦ f t)
      (((↑) : ℝ → EReal) ⁻¹' Set.Icc (min a (min b c)) (max a (max b c))) :=
    hf hm hM ((min_le_left a _).trans (le_max_left a _))
  have hord : ∀ {x y z : EReal},
      min a (min b c) ≤ x → x ≤ y → y ≤ z → z ≤ max a (max b c) →
      erealIntervalIntegral f x y + erealIntervalIntegral f y z =
        erealIntervalIntegral f x z := by
    intro x y z hxm hxy hyz hzM
    rw [erealIntervalIntegral_of_le f hxy, erealIntervalIntegral_of_le f hyz,
      erealIntervalIntegral_of_le f (hxy.trans hyz)]
    refine setIntegral_preimage_Ioo_add_of_le hxy hyz (hint_all.mono_set (Set.preimage_mono ?_))
    exact Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hxm hzM)
  have ha_min : min a (min b c) ≤ a := min_le_left _ _
  have hb_min : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hc_min : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have ha_max : a ≤ max a (max b c) := le_max_left _ _
  have hb_max : b ≤ max a (max b c) := (le_max_left _ _).trans (le_max_right _ _)
  have hc_max : c ≤ max a (max b c) := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · exact hord ha_min hab hbc hc_max
  · exact hord ha_min hab hbc hc_max
  · have h := hord ha_min hac hcb hb_max
    rw [erealIntervalIntegral_swap f c b, ← h]; abel
  · have h := hord hc_min hca hab hb_max
    rw [erealIntervalIntegral_swap f c b, erealIntervalIntegral_swap f c a, ← h]; abel
  · have h := hord hb_min hba hac hc_max
    rw [erealIntervalIntegral_swap f b a, ← h]; abel
  · have h := hord hb_min hbc hca ha_max
    rw [erealIntervalIntegral_swap f b a, erealIntervalIntegral_swap f c a, ← h]; abel
  · have h := hord hc_min hcb hba ha_max
    rw [erealIntervalIntegral_swap f b a, erealIntervalIntegral_swap f c b,
      erealIntervalIntegral_swap f c a, ← h]; abel
  · have h := hord hc_min hcb hba ha_max
    rw [erealIntervalIntegral_swap f b a, erealIntervalIntegral_swap f c b,
      erealIntervalIntegral_swap f c a, ← h]; abel

private lemma tendsto_erealIntervalIntegral_bot_zero (f : EReal → E) :
    Tendsto (erealIntervalIntegral f ⊥) (𝓝 (⊥ : EReal)) (𝓝 0) := by
  rw [← nhdsNE_sup_pure, tendsto_sup]
  refine ⟨?_, erealIntervalIntegral_self f ⊥ ▸ tendsto_pure_nhds (erealIntervalIntegral f ⊥) ⊥⟩
  have h0 : Tendsto (fun x : EReal ↦ ∫ t in Set.Iio x.toReal, f (t : EReal))
      (𝓝[≠] (⊥ : EReal)) (𝓝 0) :=
    tendsto_integral_Iio_zero EReal.tendsto_toReal_atBot
  refine h0.congr' ?_
  have hmem : Set.Iio (0 : EReal) \ {⊥} ∈ 𝓝[≠] (⊥ : EReal) :=
    sdiff_mem_nhdsWithin_compl (Iio_mem_nhds EReal.bot_lt_zero) {⊥}
  filter_upwards [hmem] with x ⟨hx_lt, hx_ne⟩
  have hx_bot : ⊥ < x := lt_of_le_of_ne bot_le (Ne.symm hx_ne)
  lift x to ℝ using ⟨ne_top_of_lt hx_lt, hx_bot.ne'⟩
  rw [erealIntervalIntegral_of_le f bot_le, EReal.toReal_coe]
  congr 1; ext t; simp

private lemma tendsto_erealIntervalIntegral_top_zero (f : EReal → E) :
    Tendsto (erealIntervalIntegral f ⊤) (𝓝 (⊤ : EReal)) (𝓝 0) := by
  rw [← nhdsNE_sup_pure, tendsto_sup]
  refine ⟨?_, erealIntervalIntegral_self f ⊤ ▸ tendsto_pure_nhds (erealIntervalIntegral f ⊤) ⊤⟩
  have h0 : Tendsto (fun x : EReal ↦ -∫ t in Set.Ioi x.toReal, f (t : EReal))
      (𝓝[≠] (⊤ : EReal)) (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (f := fun t : ℝ ↦ f (t : EReal)) (μ := volume)
      EReal.tendsto_toReal_atTop).neg
  refine h0.congr' ?_
  have hmem : Set.Ioi (0 : EReal) \ {⊤} ∈ 𝓝[≠] (⊤ : EReal) :=
    sdiff_mem_nhdsWithin_compl (Ioi_mem_nhds EReal.zero_lt_top) {⊤}
  filter_upwards [hmem] with x ⟨hx_gt, hx_ne⟩
  have hx_top : x < ⊤ := lt_of_le_of_ne le_top hx_ne
  lift x to ℝ using ⟨hx_top.ne, ne_bot_of_gt hx_gt⟩
  rw [erealIntervalIntegral_of_ge f le_top, EReal.toReal_coe]
  congr 2; ext t; simp

/-- If `f : EReal → E` is locally integrable on `I : Set EReal` and `c ∈ I`, then
`x ↦ erealIntervalIntegral f c x` is continuous on `I` (including at `⊥` and `⊤` when they belong
to `I`). -/
theorem continuousOn_erealIntervalIntegral {f : EReal → E} {I : Set EReal}
    (hf : LocallyIntegrableOnEReal f I) {c : EReal} (hc : c ∈ I) :
    ContinuousOn (erealIntervalIntegral f c) I := by
  intro x₀ hx₀
  have hdecomp : ∀ x ∈ I,
      erealIntervalIntegral f c x =
        erealIntervalIntegral f c x₀ + erealIntervalIntegral f x₀ x :=
    fun x hx ↦ (erealIntervalIntegral_add_adjacent hf hc hx₀ hx).symm
  suffices hzero : Tendsto (erealIntervalIntegral f x₀) (𝓝[I] x₀) (𝓝 0) by
    have hsum : Tendsto (fun x ↦ erealIntervalIntegral f c x₀ + erealIntervalIntegral f x₀ x)
        (𝓝[I] x₀) (𝓝 (erealIntervalIntegral f c x₀)) := by
      simpa using tendsto_const_nhds.add hzero
    exact hsum.congr' (eventuallyEq_nhdsWithin_iff.mpr <|
      Eventually.of_forall fun x hx ↦ (hdecomp x hx).symm)
  induction x₀ with
  | bot => exact (tendsto_erealIntervalIntegral_bot_zero f).mono_left nhdsWithin_le_nhds
  | top => exact (tendsto_erealIntervalIntegral_top_zero f).mono_left nhdsWithin_le_nhds
  | coe r =>
    have hcov : I = (I ∩ Set.Ici (r : EReal)) ∪ (I ∩ Set.Iic (r : EReal)) := by
      ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]
      exact ⟨fun hy ↦ (le_total (r : EReal) y).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [hcov, nhdsWithin_union, tendsto_sup]
    constructor
    · by_cases hR : ∃ b ∈ I, (r : EReal) < b
      · rcases hR with ⟨b, hbI, hrb⟩
        obtain ⟨m, hrm, hmb⟩ := exists_between hrb
        lift m to ℝ using ⟨ne_top_of_lt hmb, ne_bot_of_gt hrm⟩
        have hrm_real : r < m := EReal.coe_lt_coe_iff.mp hrm
        have hint : IntegrableOn (fun t : ℝ ↦ f t) (Set.uIcc r m) := by
          rw [Set.uIcc_of_le hrm_real.le]
          exact (hf hx₀ hbI hrb.le).mono_set fun t ht ↦
            ⟨EReal.coe_le_coe_iff.mpr ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans hmb.le⟩
        have hprim : ContinuousWithinAt (fun u : ℝ ↦ ∫ t in r..u, f (t : EReal))
            (Set.Icc r m) r := by
          have := intervalIntegral.continuousOn_primitive_interval hint r Set.left_mem_uIcc
          rwa [Set.uIcc_of_le hrm_real.le] at this
        have hcont_toReal : Tendsto EReal.toReal
            (𝓝[I ∩ Set.Ici (r : EReal)] (r : EReal)) (𝓝[Set.Icc r m] r) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(EReal.tendsto_toReal (EReal.coe_ne_top r) (EReal.coe_ne_bot r)).mono_left
            nhdsWithin_le_nhds, ?_⟩
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds hrm] with y hy ⟨_, hry⟩
          have hy_lt : y < (m : EReal) := hy
          lift y to ℝ using ⟨ne_top_of_lt hy_lt, ne_bot_of_gt (EReal.bot_lt_coe r |>.trans_le hry)⟩
          exact ⟨EReal.coe_le_coe_iff.mp hry, (EReal.coe_lt_coe_iff.mp hy_lt).le⟩
        have hlim : Tendsto ((fun u : ℝ ↦ ∫ t in r..u, f (t : EReal)) ∘ EReal.toReal)
            (𝓝[I ∩ Set.Ici (r : EReal)] (r : EReal)) (𝓝 0) := by
          simpa using hprim.tendsto.comp hcont_toReal
        refine hlim.congr' (eventuallyEq_nhdsWithin_iff.mpr ?_)
        filter_upwards [Iio_mem_nhds hrm] with y hy ⟨_, hry⟩
        have hy_lt : y < (m : EReal) := hy
        lift y to ℝ using ⟨ne_top_of_lt hy_lt, ne_bot_of_gt (EReal.bot_lt_coe r |>.trans_le hry)⟩
        simp [Function.comp_apply, erealIntervalIntegral_coe_coe]
      · push Not at hR
        refine tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr ?_)
        exact Eventually.of_forall fun y ⟨hyI, hry⟩ ↦ by
          rw [le_antisymm hry (hR y hyI), erealIntervalIntegral_self]
    · by_cases hL : ∃ a ∈ I, a < (r : EReal)
      · rcases hL with ⟨a, haI, har⟩
        obtain ⟨m, ham, hmr⟩ := exists_between har
        lift m to ℝ using ⟨ne_top_of_lt hmr, ne_bot_of_gt ham⟩
        have hmr_real : m < r := EReal.coe_lt_coe_iff.mp hmr
        have hint : IntegrableOn (fun t : ℝ ↦ f t) (Set.uIcc r m) := by
          rw [Set.uIcc_of_ge hmr_real.le]
          exact (hf haI hx₀ har.le).mono_set fun t ht ↦
            ⟨ham.le.trans (EReal.coe_le_coe_iff.mpr ht.1), EReal.coe_le_coe_iff.mpr ht.2⟩
        have hprim : ContinuousWithinAt (fun u : ℝ ↦ ∫ t in r..u, f (t : EReal))
            (Set.Icc m r) r := by
          have := intervalIntegral.continuousOn_primitive_interval hint r Set.left_mem_uIcc
          rwa [Set.uIcc_of_ge hmr_real.le] at this
        have hcont_toReal : Tendsto EReal.toReal
            (𝓝[I ∩ Set.Iic (r : EReal)] (r : EReal)) (𝓝[Set.Icc m r] r) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(EReal.tendsto_toReal (EReal.coe_ne_top r) (EReal.coe_ne_bot r)).mono_left
            nhdsWithin_le_nhds, ?_⟩
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Ioi_mem_nhds hmr] with y hy ⟨_, hyr⟩
          have hy_gt : (m : EReal) < y := hy
          lift y to ℝ using ⟨ne_top_of_lt (hyr.trans_lt (EReal.coe_lt_top r)), ne_bot_of_gt hy_gt⟩
          exact ⟨(EReal.coe_lt_coe_iff.mp hy_gt).le, EReal.coe_le_coe_iff.mp hyr⟩
        have hlim : Tendsto ((fun u : ℝ ↦ ∫ t in r..u, f (t : EReal)) ∘ EReal.toReal)
            (𝓝[I ∩ Set.Iic (r : EReal)] (r : EReal)) (𝓝 0) := by
          simpa using hprim.tendsto.comp hcont_toReal
        refine hlim.congr' (eventuallyEq_nhdsWithin_iff.mpr ?_)
        filter_upwards [Ioi_mem_nhds hmr] with y hy ⟨_, hyr⟩
        have hy_gt : (m : EReal) < y := hy
        lift y to ℝ using ⟨ne_top_of_lt (hyr.trans_lt (EReal.coe_lt_top r)), ne_bot_of_gt hy_gt⟩
        simp [Function.comp_apply, erealIntervalIntegral_coe_coe]
      · push Not at hL
        refine tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr ?_)
        exact Eventually.of_forall fun y ⟨hyI, hyr⟩ ↦ by
          rw [le_antisymm (hL y hyI) hyr, erealIntervalIntegral_self]

/-- **Fundamental Theorem of Calculus-1 on `EReal`**: if `I ⊆ EReal` is order-connected,
`f : EReal → E` (`E` a Banach space) is locally integrable on `I` and continuous on the finite
slice `(↑) ⁻¹' I`, and `c ∈ I`, then `t ↦ erealIntervalIntegral f c t` has derivative `f x`
within `(↑) ⁻¹' I` at every `x ∈ (↑) ⁻¹' I`. -/
theorem hasDerivWithinAt_erealIntervalIntegral_of_continuousOn [CompleteSpace E]
    {f : EReal → E} {I : Set EReal} (hI : I.OrdConnected)
    (hf_int : LocallyIntegrableOnEReal f I)
    (hf_cont : ContinuousOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' I))
    {c : EReal} (hc : c ∈ I) {x : ℝ} (hx : x ∈ ((↑) : ℝ → EReal) ⁻¹' I) :
    HasDerivWithinAt (fun t : ℝ ↦ erealIntervalIntegral f c t) (f x)
      (((↑) : ℝ → EReal) ⁻¹' I) x := by
  set J := ((↑) : ℝ → EReal) ⁻¹' I
  have hJ : J.OrdConnected := hI.preimage_mono EReal.coe_strictMono.monotone
  have hR : HasDerivWithinAt (fun u : ℝ ↦ ∫ t in x..u, f (t : EReal)) (f x)
      (J ∩ Set.Ici x) x := by
    by_cases hgt : ∃ b ∈ J, x < b
    · rcases hgt with ⟨b, hbJ, hxb⟩
      have hsub_Ioo : Set.Ioo x b ⊆ J := Set.Ioo_subset_Icc_self.trans (hJ.out hx hbJ)
      have hnhds : 𝓝[Set.Ioo x b] x = 𝓝[>] x := by
        refine le_antisymm (nhdsWithin_mono x fun _ hu ↦ hu.1) ?_
        rw [nhdsWithin_le_iff, mem_nhdsWithin]
        exact ⟨Set.Iio b, isOpen_Iio, hxb, fun u ⟨hub, hxu⟩ ↦ ⟨hxu, hub⟩⟩
      have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ f u) (𝓝[>] x) := by
        rw [← hnhds]
        exact (hf_cont.mono hsub_Ioo).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioo x
      have hc_right : ContinuousWithinAt (fun u : ℝ ↦ f u) (Set.Ioi x) x := by
        rw [ContinuousWithinAt, ← hnhds]
        exact (hf_cont x hx).mono hsub_Ioo
      exact (intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
        (s := Set.Ici x) (t := Set.Ioi x) hmeas hc_right).mono Set.inter_subset_right
    · push Not at hgt
      have hsing : J ∩ Set.Ici x = {x} := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff]
        exact ⟨fun ⟨huJ, hxu⟩ ↦ le_antisymm (hgt u huJ) hxu, fun h ↦ ⟨h ▸ hx, h.ge⟩⟩
      rw [hsing]
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ (u - x) • f x) (f x) {x} x := by
        simpa using (((hasDerivAt_id x).sub_const x).smul_const (f x)).hasDerivWithinAt
      exact hlin.congr (fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu]; simp) (by simp)
  have hL : HasDerivWithinAt (fun u : ℝ ↦ ∫ t in x..u, f (t : EReal)) (f x)
      (J ∩ Set.Iic x) x := by
    by_cases hlt : ∃ a ∈ J, a < x
    · rcases hlt with ⟨a, haJ, hax⟩
      have hsub_Ioc : Set.Ioc a x ⊆ J := Set.Ioc_subset_Icc_self.trans (hJ.out haJ hx)
      have hnhds : 𝓝[Set.Ioc a x] x = 𝓝[≤] x := by
        refine le_antisymm (nhdsWithin_mono x fun _ hu ↦ hu.2) ?_
        rw [nhdsWithin_le_iff, mem_nhdsWithin]
        exact ⟨Set.Ioi a, isOpen_Ioi, hax, fun u ⟨hau, hux⟩ ↦ ⟨hau, hux⟩⟩
      have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ f u) (𝓝[≤] x) := by
        rw [← hnhds]
        exact (hf_cont.mono hsub_Ioc).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc x
      have hc_left : ContinuousWithinAt (fun u : ℝ ↦ f u) (Set.Iic x) x := by
        rw [ContinuousWithinAt, ← hnhds]
        exact (hf_cont x hx).mono hsub_Ioc
      exact (intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
        (s := Set.Iic x) (t := Set.Iic x) hmeas hc_left).mono Set.inter_subset_right
    · push Not at hlt
      have hsing : J ∩ Set.Iic x = {x} := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff]
        exact ⟨fun ⟨huJ, hux⟩ ↦ le_antisymm hux (hlt u huJ), fun h ↦ ⟨h ▸ hx, h.le⟩⟩
      rw [hsing]
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ (u - x) • f x) (f x) {x} x := by
        simpa using (((hasDerivAt_id x).sub_const x).smul_const (f x)).hasDerivWithinAt
      exact hlin.congr (fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu]; simp) (by simp)
  have hunion : (J ∩ Set.Ici x) ∪ (J ∩ Set.Iic x) = J := by
    ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hu ↦ (le_total x u).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)⟩
  have hprim : HasDerivWithinAt (fun u : ℝ ↦ ∫ t in x..u, f (t : EReal)) (f x) J x :=
    hunion ▸ hR.union hL
  have hshift := (hasDerivWithinAt_const x J (erealIntervalIntegral f c x)).add hprim
  rw [zero_add] at hshift
  refine hshift.congr (fun u hu ↦ ?_) (by simp [Pi.add_apply])
  simp only [Pi.add_apply, ← erealIntervalIntegral_coe_coe,
    erealIntervalIntegral_add_adjacent hf_int hc hx hu]

private lemma volume_diff_interior_ordConnected_eq_zero {J : Set ℝ} (hJ : J.OrdConnected) :
    volume (J \ interior J) = 0 := by
  have hsub_union :
      J \ interior J ⊆ {x ∈ J | ∀ y ∈ J, x ≤ y} ∪ {x ∈ J | ∀ y ∈ J, y ≤ x} := by
    intro x ⟨hxJ, hx_not_int⟩
    by_contra hcontra
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcontra
    obtain ⟨h1, h2⟩ := hcontra
    push Not at h1 h2
    obtain ⟨a, haJ, hax⟩ := h1 hxJ
    obtain ⟨b, hbJ, hxb⟩ := h2 hxJ
    exact hx_not_int (mem_interior_iff_mem_nhds.mpr <|
      Filter.mem_of_superset (Ioo_mem_nhds hax hxb)
        (Set.Ioo_subset_Icc_self.trans (hJ.out haJ hbJ)))
  have hsub₁ : ({x ∈ J | ∀ y ∈ J, x ≤ y} : Set ℝ).Subsingleton :=
    fun _ hx _ hy ↦ le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)
  have hsub₂ : ({x ∈ J | ∀ y ∈ J, y ≤ x} : Set ℝ).Subsingleton :=
    fun _ hx _ hy ↦ le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
  exact measure_mono_null hsub_union ((hsub₁.finite.union hsub₂.finite).measure_zero volume)

/-- **Lebesgue Differentiation Theorem on `EReal`**: if `I ⊆ EReal` is order-connected,
`f : EReal → E` (`E` a Banach space) is locally integrable on `I`, and `c ∈ I`, then for almost
every `x` in `(↑) ⁻¹' I`, `t ↦ erealIntervalIntegral f c t` has derivative `f x` at `x`. -/
theorem ae_hasDerivAt_erealIntervalIntegral [CompleteSpace E] {f : EReal → E} {I : Set EReal}
    (hI : I.OrdConnected) (hf : LocallyIntegrableOnEReal f I) {c : EReal} (hc : c ∈ I) :
    ∀ᵐ (x : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I),
      HasDerivAt (fun t : ℝ ↦ erealIntervalIntegral f c t) (f x) x := by
  set J := ((↑) : ℝ → EReal) ⁻¹' I
  have hJ : J.OrdConnected := hI.preimage_mono EReal.coe_strictMono.monotone
  set Q : Set (ℚ × ℚ) := {p | (p.1 : ℝ) < p.2 ∧ Set.Icc (p.1 : ℝ) p.2 ⊆ J}
  have hcov : interior J = ⋃ p ∈ Q, Set.Ioo (p.1 : ℝ) p.2 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioo, Q, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
      obtain ⟨ε, hε, hball⟩ := hx
      rw [Real.ball_eq_Ioo] at hball
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      exact ⟨(q₁, q₂), ⟨hq₁_hi.trans hq₂_lo, (Set.Icc_subset_Ioo hq₁_lo hq₂_hi).trans hball⟩,
        hq₁_hi, hq₂_lo⟩
    · rintro ⟨p, ⟨_, hpJ⟩, hxp⟩
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (Ioo_mem_nhds hxp.1 hxp.2) (Set.Ioo_subset_Icc_self.trans hpJ))
  have hQ_ae : ∀ p ∈ Q, ∀ᵐ x ∂volume, x ∈ Set.Ioo (p.1 : ℝ) p.2 →
      HasDerivAt (fun t : ℝ ↦ erealIntervalIntegral f c t) (f x) x := by
    rintro ⟨q₁, q₂⟩ ⟨hq_lt, hq_sub⟩
    have hq₁_mem : ((q₁ : ℝ) : EReal) ∈ I := hq_sub (Set.left_mem_Icc.mpr hq_lt.le)
    have hq₂_mem : ((q₂ : ℝ) : EReal) ∈ I := hq_sub (Set.right_mem_Icc.mpr hq_lt.le)
    have hint : IntervalIntegrable (fun t : ℝ ↦ f t) volume (q₁ : ℝ) q₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hq_lt.le]
      exact (hf hq₁_mem hq₂_mem (EReal.coe_le_coe_iff.mpr hq_lt.le)).mono_set fun t ht ↦
        ⟨EReal.coe_le_coe_iff.mpr ht.1, EReal.coe_le_coe_iff.mpr ht.2⟩
    filter_upwards [hint.ae_hasDerivAt_integral] with x hx hx_mem
    have hd := hx (Set.uIcc_of_le hq_lt.le ▸ Set.Ioo_subset_Icc_self hx_mem)
      (q₁ : ℝ) Set.left_mem_uIcc
    have hshift := (hasDerivAt_const x (erealIntervalIntegral f c (q₁ : ℝ))).add hd
    rw [zero_add] at hshift
    refine hshift.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with t ht
    have htI : (t : EReal) ∈ I := hq_sub (Set.Ioo_subset_Icc_self ht)
    simp only [Pi.add_apply, ← erealIntervalIntegral_coe_coe,
      erealIntervalIntegral_add_adjacent hf hc hq₁_mem htI]
  have hint_ae : ∀ᵐ x ∂volume, x ∈ interior J →
      HasDerivAt (fun t : ℝ ↦ erealIntervalIntegral f c t) (f x) x := by
    rw [hcov]
    filter_upwards [(ae_ball_iff (Set.to_countable Q)).mpr hQ_ae] with x hx hx_mem
    rcases Set.mem_iUnion₂.mp hx_mem with ⟨p, hpQ, hxp⟩
    exact hx p hpQ hxp
  have hdiff_ae : ∀ᵐ x ∂volume, x ∉ J \ interior J :=
    compl_mem_ae_iff.mpr (volume_diff_interior_ordConnected_eq_zero hJ)
  rw [ae_restrict_iff' hJ.measurableSet]
  filter_upwards [hint_ae, hdiff_ae] with x hx₁ hx₂ hxJ
  exact hx₁ (by by_contra hni; exact hx₂ ⟨hxJ, hni⟩)

/-- **Fundamental Theorem of Calculus-2 on `EReal`**: if `I ⊆ EReal` is order-connected,
`f : EReal → E` (`E` a Banach space) is continuous on `I`, `t ↦ f (t : EReal)` has derivative
`f' t` within `(↑) ⁻¹' I` at every `t ∈ (↑) ⁻¹' I`, and `f'` is locally integrable on `I`, then
`erealIntervalIntegral f' c x = f x - f c` for all `c, x ∈ I` (including `⊥` and `⊤`). -/
theorem erealIntervalIntegral_eq_sub_of_hasDerivWithinAt [CompleteSpace E]
    {f f' : EReal → E} {I : Set EReal} (hI : I.OrdConnected)
    (hf_cont : ContinuousOn f I)
    (hf_deriv : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun s : ℝ ↦ f s) (f' t) (((↑) : ℝ → EReal) ⁻¹' I) t)
    (hf'_int : LocallyIntegrableOnEReal f' I)
    {c x : EReal} (hc : c ∈ I) (hx : x ∈ I) :
    erealIntervalIntegral f' c x = f x - f c := by
  by_cases hcx : c = x
  · subst hcx; simp
  have hfin_pair : ∀ {a b : ℝ}, (a : EReal) ∈ I → (b : EReal) ∈ I →
      erealIntervalIntegral f' (a : EReal) (b : EReal) = f b - f a := by
    intro a b haI hbI
    have hle_case : ∀ {u v : ℝ}, (u : EReal) ∈ I → (v : EReal) ∈ I → u ≤ v →
        ∫ t in u..v, f' (t : EReal) = f v - f u := by
      intro u v huI hvI huv
      have hsub : Set.Icc u v ⊆ ((↑) : ℝ → EReal) ⁻¹' I := fun t ht ↦
        hI.out huI hvI ⟨EReal.coe_le_coe_iff.mpr ht.1, EReal.coe_le_coe_iff.mpr ht.2⟩
      have hcont_uv : ContinuousOn (fun s : ℝ ↦ f s) (Set.Icc u v) :=
        (hf_cont.comp continuous_coe_real_ereal.continuousOn fun _ ht ↦ ht).mono hsub
      have hderiv_uv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun s : ℝ ↦ f s) (f' t) t := fun t ht ↦
        (hf_deriv t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Set.Ioo_subset_Icc_self.trans hsub))
      have hint_uv : IntervalIntegrable (fun s : ℝ ↦ f' s) volume u v := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
        exact (hf'_int huI hvI (EReal.coe_le_coe_iff.mpr huv)).mono_set fun t ht ↦
          ⟨EReal.coe_le_coe_iff.mpr ht.1, EReal.coe_le_coe_iff.mpr ht.2⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont_uv hderiv_uv hint_uv
    rw [erealIntervalIntegral_coe_coe]
    rcases le_total a b with hab | hba
    · exact hle_case haI hbI hab
    · rw [intervalIntegral.integral_symm, hle_case hbI haI hba, neg_sub]
  obtain ⟨m, hm₁, hm₂⟩ := exists_between (min_lt_max.mpr hcx)
  have hmI : m ∈ I := hI.uIcc_subset hc hx ⟨hm₁.le, hm₂.le⟩
  lift m to ℝ using ⟨ne_top_of_lt hm₂, ne_bot_of_gt hm₁⟩
  have hfrom_m : ∀ y ∈ I, erealIntervalIntegral f' (m : EReal) y = f y - f m := by
    intro y hyI
    induction y with
    | coe b => exact hfin_pair hmI hyI
    | top =>
      have htend : Tendsto Real.toEReal atTop (𝓝[I] (⊤ : EReal)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨EReal.tendsto_coe_atTop, ?_⟩
        filter_upwards [eventually_ge_atTop m] with t ht
        exact hI.out hmI hyI ⟨EReal.coe_le_coe_iff.mpr ht, le_top⟩
      have hL := (continuousOn_erealIntervalIntegral hf'_int hmI ⊤ hyI).tendsto.comp htend
      have hR := ((hf_cont ⊤ hyI).tendsto.comp htend).sub (tendsto_const_nhds (x := f m))
      have hev : ((erealIntervalIntegral f' (m : EReal)) ∘ Real.toEReal) =ᶠ[atTop]
          ((fun z ↦ f z - f m) ∘ Real.toEReal) := by
        filter_upwards [eventually_ge_atTop m] with t ht
        exact hfin_pair hmI (hI.out hmI hyI ⟨EReal.coe_le_coe_iff.mpr ht, le_top⟩)
      exact tendsto_nhds_unique hL ((by simpa [Function.comp_def] using hR :
        Tendsto ((fun z ↦ f z - f m) ∘ Real.toEReal) atTop (𝓝 (f ⊤ - f m))).congr' hev.symm)
    | bot =>
      have htend : Tendsto Real.toEReal atBot (𝓝[I] (⊥ : EReal)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨EReal.tendsto_coe_atBot, ?_⟩
        filter_upwards [eventually_le_atBot m] with t ht
        exact hI.out hyI hmI ⟨bot_le, EReal.coe_le_coe_iff.mpr ht⟩
      have hL := (continuousOn_erealIntervalIntegral hf'_int hmI ⊥ hyI).tendsto.comp htend
      have hR := ((hf_cont ⊥ hyI).tendsto.comp htend).sub (tendsto_const_nhds (x := f m))
      have hev : ((erealIntervalIntegral f' (m : EReal)) ∘ Real.toEReal) =ᶠ[atBot]
          ((fun z ↦ f z - f m) ∘ Real.toEReal) := by
        filter_upwards [eventually_le_atBot m] with t ht
        exact hfin_pair hmI (hI.out hyI hmI ⟨bot_le, EReal.coe_le_coe_iff.mpr ht⟩)
      exact tendsto_nhds_unique hL ((by simpa [Function.comp_def] using hR :
        Tendsto ((fun z ↦ f z - f m) ∘ Real.toEReal) atBot (𝓝 (f ⊥ - f m))).congr' hev.symm)
  have hadj := erealIntervalIntegral_add_adjacent hf'_int hc hmI hx
  rw [erealIntervalIntegral_swap f' (m : EReal) c, hfrom_m c hc, hfrom_m x hx] at hadj
  rw [← hadj]; abel

end Calculus

end PaperLib.MeasureTheory

/-! ### 2. Extended-real Rolle's theorem -/

namespace PaperLib.EReal

/-- **Rolle's theorem on `[a, b] ⊆ EReal` (`HasDerivAt` form)**: if `a < b` in `EReal`,
`f : EReal → ℝ` is continuous on `Icc a b`, `t ↦ f (t : EReal)` has derivative `f' t` at every
`t ∈ (↑) ⁻¹' Ioo a b`, and `f a = f b`, then `f' ξ = 0` for some `ξ ∈ (↑) ⁻¹' Ioo a b`. -/
theorem exists_hasDerivAt_eq_zero_Icc {a b : EReal} {f : EReal → ℝ} {f' : ℝ → ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b, HasDerivAt (fun s : ℝ ↦ f s) (f' t) t)
    (hfab : f a = f b) :
    ∃ ξ ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b, f' ξ = 0 := by
  obtain ⟨c, hc_mem, hc_extr⟩ := exists_isLocalExtr_Ioo hab hfc hfab
  lift c to ℝ using ⟨ne_top_of_lt hc_mem.2, ne_bot_of_gt hc_mem.1⟩
  have hc_real : IsLocalExtr (fun s : ℝ ↦ f s) c :=
    hc_extr.comp_continuous continuous_coe_real_ereal.continuousAt
  exact ⟨c, hc_mem, hc_real.hasDerivAt_eq_zero (hf' c hc_mem)⟩

/-- **Rolle's theorem on `[a, b] ⊆ EReal` (`HasDerivWithinAt` form)**. -/
theorem exists_hasDerivWithinAt_eq_zero_Icc {a b : EReal} {f : EReal → ℝ} {f' : ℝ → ℝ}
    {s : Set ℝ} (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hs : ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b ⊆ s)
    (hf' : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b,
      HasDerivWithinAt (fun u : ℝ ↦ f u) (f' t) s t)
    (hfab : f a = f b) :
    ∃ ξ ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b, f' ξ = 0 := by
  refine exists_hasDerivAt_eq_zero_Icc hab hfc (fun t ht ↦ ?_) hfab
  exact (hf' t ht).hasDerivAt
    (Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds ht) hs)

/-- **Rolle's theorem on `[a, b] ⊆ EReal` (`deriv` form)**: if `a < b` in `EReal`,
`f : EReal → ℝ` is continuous on `Icc a b`, `t ↦ f (t : EReal)` is differentiable on
`(↑) ⁻¹' Ioo a b`, and `f a = f b`, then `deriv (fun t : ℝ ↦ f t) ξ = 0` for some
`ξ ∈ (↑) ⁻¹' Ioo a b`. -/
theorem exists_deriv_eq_zero_Icc {a b : EReal} {f : EReal → ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : DifferentiableOn ℝ (fun s : ℝ ↦ f s) (((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b))
    (hfab : f a = f b) :
    ∃ ξ ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo a b, deriv (fun s : ℝ ↦ f s) ξ = 0 := by
  refine exists_hasDerivAt_eq_zero_Icc hab hfc (fun t ht ↦ ?_) hfab
  exact ((hfd t ht).differentiableAt
    ((isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds ht)).hasDerivAt

end PaperLib.EReal
