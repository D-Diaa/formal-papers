module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Open-Component Decomposition, Exponent Monotonicity, and `L¹`-Distributional Regularity

This module develops the structural foundations for interval Sobolev regularity on canonical
`TauCeti.W1p`, `TauCeti.Wkp`, and `TauCeti.Wkp0` spaces:

1. **Open-component decomposition on bounded intervals**: for any open subset `U ⊆ (a, b)`
   (`a < b`), the collection `Set.openIntervalComponents U` of maximal open interval
   components `(c, d)` of `U` satisfies endpoint localization (`a ≤ c < d ≤ b`, with interior
   endpoints lying in `(a, b) \ U`), uniqueness and pairwise disjointness, countability, the
   union representation `U = ⋃ p ∈ openIntervalComponents U, Ioo p.1 p.2`, and exact Lebesgue
   and Bochner integral summation over components.
2. **Finite-measure exponent monotonicity of `W^{k,p}`**: on an open set `Ω` of finite additive
   Haar measure `μ(Ω) < ∞` in a finite-dimensional real inner product space, for `1 ≤ p ≤ q ≤ ∞`
   and every `k : ℕ`, we construct the injective bounded linear inclusion operators
   `TauCeti.W1p.exponentInclusionL` and `TauCeti.Wkp.exponentInclusionL` preserving values and
   weak derivatives almost everywhere, with explicit norm bound `μ(Ω)^(1/p - 1/q)`, functoriality
   at `p = q` and under composition, specialization to bounded intervals `(a, b)`, and
   preservation of the zero-boundary subspaces `w1p0Submodule` and `wkp0Submodule`.
3. **First- and second-order `L¹`-distributional `W^{1,∞}(a, b)` and `W^{2,∞}(a, b)` regularity**:
   a locally integrable function `h` on `(a, b)` whose distributional derivative is bounded by
   `C ∫ |θ|` lifts to `W^{1,∞}(a, b)` with `‖h'‖_{L^∞} ≤ C` and a `C`-Lipschitz continuous
   representative on `[a, b]`; any `u ∈ W^{1,p}(a, b)` satisfying the corresponding second-order
   distributional bound lifts to `W^{2,∞}(a, b)` with `‖u''‖_{L^∞} ≤ C` and `C¹([a, b])`
   canonical representative having `C`-Lipschitz derivative.
4. **Weak elliptic regularity and free-endpoint Neumann condition on `(a, b)`**: for `k > 0`,
   `z ∈ L^∞(a, b)`, and `u ∈ W^{1,2}(a, b)` solving `∫ (k u' θ' + z θ) = 0` for all test
   functions `θ`, `u` lifts to `W^{2,∞}(a, b)` with `k u'' = z` a.e., `C¹([a, b])` representative
   whose derivative is a primitive of `z / k`, higher `C^{m+2}([a, b])` regularity when `z` agrees
   a.e. with a `C^m([a, b])` function `f`, and natural Neumann condition `u'(b) = 0` (resp.
   `u'(a) = 0`) whenever the weak equation holds against test functions vanishing only at `a`
   (resp. `b`).

## Main declarations

* `Set.openIntervalComponents`, `Set.openIntervalComponents_def`,
  `Set.mem_openIntervalComponents_iff`, `Set.openIntervalComponents_subset_Icc`,
  `Set.sSup_sInf_mem_openIntervalComponents`,
  `Set.openIntervalComponents_eq_of_inter_nonempty`,
  `Set.openIntervalComponents_countable`, `Set.eq_biUnion_openIntervalComponents`,
  `Set.setLIntegral_eq_tsum_openIntervalComponents`,
  `Set.volume_eq_tsum_openIntervalComponents`,
  `Set.hasSum_setIntegral_openIntervalComponents`,
  `Set.setIntegral_eq_tsum_openIntervalComponents`: open-component decomposition and
  integral summation on `(a, b)`.
* `TauCeti.W1p.exponentInclusionL`, `TauCeti.Wkp.exponentInclusionL`,
  `TauCeti.W1p.norm_exponentInclusionL_le`, `TauCeti.W1p.norm_exponentInclusionL_interval_le`,
  `TauCeti.Wkp.norm_exponentInclusionL_le`, `TauCeti.Wkp.norm_exponentInclusionL_interval_le`,
  `TauCeti.Wkp.exponentInclusionL_self`, `TauCeti.Wkp.exponentInclusionL_comp`,
  `TauCeti.W1p.exponentInclusionL_mem_w1p0Submodule`,
  `TauCeti.Wkp.exponentInclusionL_mem_wkp0Submodule`: finite-measure exponent monotonicity.
* `TauCeti.W1p.exists_top_of_abs_integral_mul_deriv_le`,
  `TauCeti.W1p.forall_abs_integral_gradient_mul_deriv_le_iff`,
  `TauCeti.Wkp.exists_two_top_of_abs_integral_gradient_mul_deriv_le`,
  `TauCeti.Wkp.exists_two_top_of_abs_integral_value_mul_deriv_deriv_le`:
  first- and second-order `L¹`-distributional `W^{1,∞}` and `W^{2,∞}` regularity.
* `TauCeti.Wkp.exists_two_top_of_weak_elliptic_Ioo`,
  `TauCeti.W1p.contDiffOn_add_two_of_weak_elliptic_Ioo`,
  `TauCeti.W1p.derivWithin_right_eq_zero_of_weak_elliptic_Ioo`,
  `TauCeti.W1p.derivWithin_left_eq_zero_of_weak_elliptic_Ioo`:
  weak elliptic regularity, higher classical smoothness, and free-endpoint Neumann conditions.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval NNReal Topology

/-! ### Section 1: Open-Component Decomposition on Bounded Intervals -/

namespace Set

section OpenIntervalComponents

/-- The collection of maximal open interval components `(c, d)` of a subset `U ⊆ ℝ`: pairs
`(c, d)` with `c < d`, `(c, d) ⊆ U`, and neither endpoint in `U`. -/
def openIntervalComponents (U : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U ∧ p.1 ∉ U ∧ p.2 ∉ U}

/-- Definitional formula for `Set.openIntervalComponents`. -/
theorem openIntervalComponents_def (U : Set ℝ) :
    openIntervalComponents U = {p | p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U ∧ p.1 ∉ U ∧ p.2 ∉ U} := by
  rfl

/-- Membership characterization for `Set.openIntervalComponents`. -/
@[simp, grind =]
theorem mem_openIntervalComponents_iff {U : Set ℝ} {p : ℝ × ℝ} :
    p ∈ openIntervalComponents U ↔ p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U ∧ p.1 ∉ U ∧ p.2 ∉ U := by
  rfl

/-- Non-vacuity positive witness: `(0, 1)` is a maximal component of `Ioo (0 : ℝ) 1`. -/
theorem mem_openIntervalComponents_Ioo_zero_one :
    ((0 : ℝ), (1 : ℝ)) ∈ openIntervalComponents (Ioo (0 : ℝ) 1) := by
  simp

/-- Non-vacuity negative witness: `(0, 1 / 2)` is not a maximal component of `Ioo (0 : ℝ) 1`. -/
theorem notMem_openIntervalComponents_Ioo_zero_one :
    ((0 : ℝ), (1 / 2 : ℝ)) ∉ openIntervalComponents (Ioo (0 : ℝ) 1) :=
  fun h ↦ h.2.2.2 ⟨by norm_num, by norm_num⟩

/-- Every maximal open interval component `(c, d)` of `U ⊆ (a, b)` satisfies `a ≤ c < d ≤ b`,
and any endpoint strictly inside `(a, b)` belongs to `(a, b) \ U`. -/
theorem openIntervalComponents_subset_Icc {a b : ℝ} {U : Set ℝ} (hU : U ⊆ Ioo a b)
    {p : ℝ × ℝ} (hp : p ∈ openIntervalComponents U) :
    a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
      (a < p.1 → p.1 ∈ Ioo a b \ U) ∧ (p.2 < b → p.2 ∈ Ioo a b \ U) := by
  have hsub : Ioo p.1 p.2 ⊆ Ioo a b := hp.2.1.trans hU
  have h1 : a ≤ p.1 := by
    by_contra hlt; push Not at hlt
    have hx : (p.1 + min a p.2) / 2 ∈ Ioo p.1 p.2 :=
      ⟨by linarith [lt_min hlt hp.1], by linarith [hp.1, min_le_right a p.2]⟩
    linarith [(hsub hx).1, min_le_left a p.2]
  have h2 : p.2 ≤ b := by
    by_contra hlt; push Not at hlt
    have hx : (max b p.1 + p.2) / 2 ∈ Ioo p.1 p.2 :=
      ⟨by linarith [hp.1, le_max_right b p.1], by linarith [max_lt hlt hp.1]⟩
    linarith [(hsub hx).2, le_max_left b p.1]
  exact ⟨h1, hp.1, h2, fun ha ↦ ⟨⟨ha, hp.1.trans_le h2⟩, hp.2.2.1⟩,
    fun hb ↦ ⟨⟨h1.trans_lt hp.1, hb⟩, hp.2.2.2⟩⟩

/-- For an open subset `U ⊆ (a, b)` and any `s ∈ U`, setting `K = [a, b] \ U`, the extremal
endpoints `c = sSup (K ∩ Iic s)` and `d = sInf (K ∩ Ici s)` lie in `K`, bracket `s` strictly
as `a ≤ c < s < d ≤ b`, and form a maximal component `(c, d) ∈ openIntervalComponents U`. -/
theorem sSup_sInf_mem_openIntervalComponents {a b : ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ioo a b) {s : ℝ} (hs : s ∈ U) :
    let K : Set ℝ := Icc a b \ U
    let c : ℝ := sSup (K ∩ Iic s)
    let d : ℝ := sInf (K ∩ Ici s)
    c ∈ K ∧ d ∈ K ∧ a ≤ c ∧ c < s ∧ s < d ∧ d ≤ b ∧
      (c, d) ∈ openIntervalComponents U := by
  intro K c d
  have hsIoo : s ∈ Ioo a b := hUsub hs
  have hKclosed : IsClosed K := isClosed_Icc.sdiff hUopen
  have hL_bdd : BddAbove (K ∩ Iic s) := ⟨s, fun _ hx ↦ hx.2⟩
  have hc_mem : c ∈ K ∩ Iic s :=
    (hKclosed.inter isClosed_Iic).csSup_mem
      ⟨a, ⟨⟨le_rfl, (hsIoo.1.trans hsIoo.2).le⟩, fun h ↦ (hUsub h).1.ne rfl⟩, hsIoo.1.le⟩ hL_bdd
  have hR_bdd : BddBelow (K ∩ Ici s) := ⟨s, fun _ hx ↦ hx.2⟩
  have hd_mem : d ∈ K ∩ Ici s :=
    (hKclosed.inter isClosed_Ici).csInf_mem
      ⟨b, ⟨⟨(hsIoo.1.trans hsIoo.2).le, le_rfl⟩, fun h ↦ (hUsub h).2.ne rfl⟩, hsIoo.2.le⟩ hR_bdd
  have hcs : c < s := lt_of_le_of_ne hc_mem.2 fun h ↦ hc_mem.1.2 (h ▸ hs)
  have hsd : s < d := lt_of_le_of_ne hd_mem.2 fun h ↦ hd_mem.1.2 (h.symm ▸ hs)
  have hsub : Ioo c d ⊆ U := by
    intro x hx
    by_contra hxU
    have hxK : x ∈ K := ⟨⟨hc_mem.1.1.1.trans hx.1.le, hx.2.le.trans hd_mem.1.1.2⟩, hxU⟩
    rcases le_total x s with hxs | hsx
    · exact hx.1.not_ge (le_csSup hL_bdd ⟨hxK, hxs⟩)
    · exact hx.2.not_ge (csInf_le hR_bdd ⟨hxK, hsx⟩)
  exact ⟨hc_mem.1, hd_mem.1, hc_mem.1.1.1, hcs, hsd, hd_mem.1.1.2, hcs.trans hsd, hsub,
    hc_mem.1.2, hd_mem.1.2⟩

/-- **Uniqueness of maximal interval components.** Two maximal components of `U` whose open
intervals intersect must coincide. -/
theorem openIntervalComponents_eq_of_inter_nonempty {U : Set ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ openIntervalComponents U) (hq : q ∈ openIntervalComponents U)
    (hinter : (Ioo p.1 p.2 ∩ Ioo q.1 q.2).Nonempty) : p = q := by
  obtain ⟨x, hxp, hxq⟩ := hinter
  apply Prod.ext
  · rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact absurd (hp.2.1 ⟨hlt, hxq.1.trans hxp.2⟩) hq.2.2.1
    · exact heq
    · exact absurd (hq.2.1 ⟨hgt, hxp.1.trans hxq.2⟩) hp.2.2.1
  · rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    · exact absurd (hq.2.1 ⟨hxq.1.trans hxp.2, hlt⟩) hp.2.2.2
    · exact heq
    · exact absurd (hp.2.1 ⟨hxp.1.trans hxq.2, hgt⟩) hq.2.2.2

/-- Distinct maximal open interval components of `U` are pairwise disjoint. -/
theorem pairwiseDisjoint_openIntervalComponents (U : Set ℝ) :
    (openIntervalComponents U).PairwiseDisjoint (fun p : ℝ × ℝ ↦ Ioo p.1 p.2) := by
  intro p hp q hq hpq
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact hpq (openIntervalComponents_eq_of_inter_nonempty hp hq
    (Set.nonempty_iff_ne_empty.mpr hne))

/-- If a maximal component `(c, d)` of an open subset `U ⊆ (a, b)` contains `s`, then `c` and `d`
are the extremal complement endpoints `sSup (K ∩ Iic s)` and `sInf (K ∩ Ici s)`. -/
theorem eq_sSup_sInf_of_mem_openIntervalComponents {a b : ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ioo a b) {p : ℝ × ℝ} (hp : p ∈ openIntervalComponents U)
    {s : ℝ} (hs : s ∈ Ioo p.1 p.2) :
    p.1 = sSup ((Icc a b \ U) ∩ Iic s) ∧ p.2 = sInf ((Icc a b \ U) ∩ Ici s) := by
  have hcomp := sSup_sInf_mem_openIntervalComponents hUopen hUsub (hp.2.1 hs)
  exact Prod.ext_iff.mp (openIntervalComponents_eq_of_inter_nonempty hp hcomp.2.2.2.2.2.2
    ⟨s, hs, hcomp.2.2.2.1, hcomp.2.2.2.2.1⟩)

/-- The collection of maximal open interval components of any subset `U ⊆ ℝ` is countable. -/
theorem openIntervalComponents_countable (U : Set ℝ) :
    (openIntervalComponents U).Countable := by
  choose f hf using fun p : openIntervalComponents U ↦ exists_rat_btwn p.2.1
  have hinj : Function.Injective f := fun p₁ p₂ h ↦ Subtype.ext <|
    openIntervalComponents_eq_of_inter_nonempty p₁.2 p₂.2 ⟨(f p₁ : ℝ), hf p₁, h ▸ hf p₂⟩
  exact Set.countable_coe_iff.mp hinj.countable

/-- Every open subset `U ⊆ (a, b)` is the union of its maximal open interval components. -/
theorem eq_biUnion_openIntervalComponents {a b : ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ioo a b) :
    U = ⋃ p ∈ openIntervalComponents U, Ioo p.1 p.2 := by
  ext s
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun hs ↦ ?_, fun ⟨p, hp, hsp⟩ ↦ hp.2.1 hsp⟩
  have hcomp := sSup_sInf_mem_openIntervalComponents hUopen hUsub hs
  exact ⟨_, hcomp.2.2.2.2.2.2, hcomp.2.2.2.1, hcomp.2.2.2.2.1⟩

/-- Lebesgue integral summation over maximal open interval components of an open subset
`U ⊆ (a, b)`. -/
theorem setLIntegral_eq_tsum_openIntervalComponents {a b : ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ioo a b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in U, g x = ∑' p : openIntervalComponents U, ∫⁻ x in Ioo p.1.1 p.1.2, g x := by
  have : Countable (openIntervalComponents U) :=
    Set.countable_coe_iff.mpr (openIntervalComponents_countable U)
  have hUeq : U = ⋃ p : openIntervalComponents U, Ioo p.1.1 p.1.2 := by
    conv_lhs => rw [eq_biUnion_openIntervalComponents hUopen hUsub]
    exact biUnion_eq_iUnion _ _
  have hdisj : Pairwise (Function.onFun Disjoint
      fun p : openIntervalComponents U ↦ Ioo p.1.1 p.1.2) :=
    fun p q hpq ↦ pairwiseDisjoint_openIntervalComponents U p.2 q.2 (Subtype.coe_ne_coe.mpr hpq)
  conv_lhs => rw [hUeq]
  exact lintegral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj g

/-- The Lebesgue measure of an open subset `U ⊆ (a, b)` equals the sum of the lengths of its
maximal open interval components. -/
theorem volume_eq_tsum_openIntervalComponents {a b : ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ioo a b) :
    volume U = ∑' p : openIntervalComponents U, ENNReal.ofReal (p.1.2 - p.1.1) := by
  simpa only [setLIntegral_one, Real.volume_Ioo] using
    setLIntegral_eq_tsum_openIntervalComponents hUopen hUsub (fun _ ↦ (1 : ℝ≥0∞))

/-- **Absolute and unconditional Bochner integral summation over maximal open components.**
For any real Banach space `E` and `f ∈ L¹(U; E)`, both the component norms `∫ c..d, ‖f‖` and
the component integrals `∫ c..d, f` are summable to `∫_U ‖f‖` and `∫_U f`, respectively. -/
theorem hasSum_setIntegral_openIntervalComponents {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ioo a b) {f : ℝ → E} (hf : IntegrableOn f U volume) :
    HasSum (fun p : openIntervalComponents U ↦ ∫ x in p.1.1..p.1.2, ‖f x‖)
        (∫ x in U, ‖f x‖) ∧
      HasSum (fun p : openIntervalComponents U ↦ ∫ x in p.1.1..p.1.2, f x)
        (∫ x in U, f x) := by
  have : Countable (openIntervalComponents U) :=
    Set.countable_coe_iff.mpr (openIntervalComponents_countable U)
  have hUeq : U = ⋃ p : openIntervalComponents U, Ioo p.1.1 p.1.2 := by
    conv_lhs => rw [eq_biUnion_openIntervalComponents hUopen hUsub]
    exact biUnion_eq_iUnion _ _
  have hdisj : Pairwise (Function.onFun Disjoint
      fun p : openIntervalComponents U ↦ Ioo p.1.1 p.1.2) :=
    fun p q hpq ↦ pairwiseDisjoint_openIntervalComponents U p.2 q.2 (Subtype.coe_ne_coe.mpr hpq)
  have hf_iU : IntegrableOn f (⋃ p : openIntervalComponents U, Ioo p.1.1 p.1.2) volume :=
    hUeq ▸ hf
  have hnorm_sum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj hf_iU.norm
  have hf_sum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj hf_iU
  rw [← hUeq] at hnorm_sum hf_sum
  have heq_norm : (fun p : openIntervalComponents U ↦ ∫ x in Ioo p.1.1 p.1.2, ‖f x‖) =
      fun p : openIntervalComponents U ↦ ∫ x in p.1.1..p.1.2, ‖f x‖ :=
    funext fun p ↦ by rw [intervalIntegral.integral_of_le p.2.1.le, integral_Ioc_eq_integral_Ioo]
  have heq_f : (fun p : openIntervalComponents U ↦ ∫ x in Ioo p.1.1 p.1.2, f x) =
      fun p : openIntervalComponents U ↦ ∫ x in p.1.1..p.1.2, f x :=
    funext fun p ↦ by rw [intervalIntegral.integral_of_le p.2.1.le, integral_Ioc_eq_integral_Ioo]
  rw [heq_norm] at hnorm_sum; rw [heq_f] at hf_sum
  exact ⟨hnorm_sum, hf_sum⟩

/-- `tsum` form of Bochner integral summation over maximal open interval components. -/
theorem setIntegral_eq_tsum_openIntervalComponents {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ioo a b) {f : ℝ → E} (hf : IntegrableOn f U volume) :
    ∫ x in U, f x = ∑' p : openIntervalComponents U, ∫ x in p.1.1..p.1.2, f x :=
  ((hasSum_setIntegral_openIntervalComponents hUopen hUsub hf).2.tsum_eq).symm

end OpenIntervalComponents

end Set

/-! ### Section 2: Finite-Measure Exponent Monotonicity of `W^{k,p}` -/

section ExponentMonotonicity

private lemma expDiff_nonneg {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  rw [sub_nonneg]
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp only [ENNReal.toReal_top, div_zero]; positivity
  · exact one_div_le_one_div_of_le
      (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top hq_top hpq)) (ENNReal.toReal_mono hq_top hpq)

/-- Bochner `L^p` finite-measure norm bound `‖f‖_{L^p} ≤ ν(univ)^(1/p - 1/q) ‖f‖_{L^q}` for
`1 ≤ p ≤ q ≤ ∞`. -/
private lemma lp_norm_antitone_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {ν : Measure α} [IsFiniteMeasure ν] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p ≤ q) (f : Lp F q ν) :
    ‖(⟨f.1, Lp.antitone hpq f.2⟩ : Lp F p ν)‖ ≤
      (ν Set.univ).toReal ^ (1 / p.toReal - 1 / q.toReal) * ‖f‖ := by
  let fp : Lp F p ν := ⟨f.1, Lp.antitone hpq f.2⟩
  have he : eLpNorm fp p ν ≤ eLpNorm f q ν * ν Set.univ ^ (1 / p.toReal - 1 / q.toReal) := by
    have hcongr : eLpNorm fp p ν = eLpNorm f p ν := eLpNorm_congr_ae (by rfl)
    rw [hcongr]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f)
  have hrhs_ne_top : eLpNorm f q ν * ν Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
      (ENNReal.rpow_ne_top_of_nonneg (expDiff_nonneg hpq) (measure_ne_top ν Set.univ))
  have hreal := ENNReal.toReal_mono hrhs_ne_top he
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def, ← Lp.norm_def, mul_comm] at hreal
  exact hreal

/-- Bounded linear inclusion `L^q(ν; F) →L[ℝ] L^p(ν; F)` on a finite measure space. -/
private def lpExponentInclusionL {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν : Measure α} [IsFiniteMeasure ν] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) : Lp F q ν →L[ℝ] Lp F p ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.1, Lp.antitone hpq f.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    ((ν Set.univ).toReal ^ (1 / p.toReal - 1 / q.toReal)) (lp_norm_antitone_le hpq)

private lemma lpExponentInclusionL_ae_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν : Measure α} [IsFiniteMeasure ν] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (f : Lp F q ν) :
    (lpExponentInclusionL hpq f : α → F) =ᵐ[ν] f :=
  EventuallyEq.rfl

private lemma norm_lpExponentInclusionL_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure α} [IsFiniteMeasure ν]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (f : Lp F q ν) :
    ‖lpExponentInclusionL hpq f‖ ≤
      (ν Set.univ).toReal ^ (1 / p.toReal - 1 / q.toReal) * ‖f‖ :=
  lp_norm_antitone_le hpq f

section W1pExponent

namespace TauCeti.W1p

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- **Finite-measure exponent inclusion on `W^{1,p}`.** For an open set `Ω` of finite measure
`μ(Ω) < ∞` and `1 ≤ p ≤ q ≤ ∞`, the canonical continuous linear embedding
`W^{1,q}(Ω, μ) →L[ℝ] W^{1,p}(Ω, μ)`. -/
def exponentInclusionL (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) :
    W1p mu Omega q →L[ℝ] W1p mu Omega p :=
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
  LinearMap.mkContinuous
    { toFun := W1p.ofExponentLE hpq
      map_add' := W1p.ofExponentLE_add hpq
      map_smul' := W1p.ofExponentLE_smul hpq }
    ((mu Omega).toReal ^ (1 / p.toReal - 1 / q.toReal)) fun u ↦ by
      change ‖W1p.ofExponentLE hpq u‖ ≤ _
      have h := lp_norm_antitone_le (ν := mu.restrict (Omega : Set E)) hpq
        (u : Sobolev1JetLp mu Omega q)
      rw [Measure.restrict_apply_univ, ← Lp.ofExponentLEL_apply (𝕜 := ℝ) hpq,
        ← W1p.coe_ofExponentLE hpq u] at h
      simpa only [Submodule.norm_coe] using h

/-- Definitional formula for `TauCeti.W1p.exponentInclusionL`. -/
theorem exponentInclusionL_def (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (u : W1p mu Omega q) :
    W1p.exponentInclusionL hfin hpq u =
      @W1p.ofExponentLE _ _ _ _ _ _ _ _ _ _ _ _ (isFiniteMeasure_restrict.mpr hfin) hpq u := by
  rfl

/-- `W1p.exponentInclusionL` preserves values almost everywhere on `Ω`. -/
theorem value_exponentInclusionL_ae (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q)
    (u : W1p mu Omega q) :
    (W1p.value (W1p.exponentInclusionL hfin hpq u) : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value u := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
  exact EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq u)

/-- `W1p.exponentInclusionL` preserves weak gradients almost everywhere on `Ω`. -/
theorem gradient_exponentInclusionL_ae (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q)
    (u : W1p mu Omega q) :
    (W1p.gradient (W1p.exponentInclusionL hfin hpq u) : E → E) =ᵐ[mu.restrict Omega]
      W1p.gradient u := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
  exact EventuallyEq.of_eq (W1p.coeFn_gradient_ofExponentLE hpq u)

/-- Explicit finite-measure norm bound for `TauCeti.W1p.exponentInclusionL`. -/
theorem norm_exponentInclusionL_le (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q)
    (u : W1p mu Omega q) :
    ‖W1p.exponentInclusionL hfin hpq u‖ ≤
      (mu Omega).toReal ^ (1 / p.toReal - 1 / q.toReal) * ‖u‖ := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
  rw [W1p.exponentInclusionL_def]
  have h := lp_norm_antitone_le (ν := mu.restrict (Omega : Set E)) hpq
    (u : Sobolev1JetLp mu Omega q)
  rw [Measure.restrict_apply_univ, ← Lp.ofExponentLEL_apply (𝕜 := ℝ) hpq,
    ← W1p.coe_ofExponentLE hpq u] at h
  simpa only [Submodule.norm_coe] using h

/-- Specialization of `TauCeti.W1p.norm_exponentInclusionL_le` to a bounded open interval
`(a, b)` with Lebesgue measure: `‖ι_{p,q} u‖ ≤ (b - a)^(1/p - 1/q) ‖u‖`. -/
theorem norm_exponentInclusionL_interval_le {a b : ℝ} (hab : a < b) (hpq : p ≤ q)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ q) :
    ‖W1p.exponentInclusionL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (by simp [Real.volume_Ioo]) hpq u‖ ≤
      (b - a) ^ (1 / p.toReal - 1 / q.toReal) * ‖u‖ := by
  simpa only [Opens.coe_mk, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le)] using
    W1p.norm_exponentInclusionL_le (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (by simp [Real.volume_Ioo]) hpq u

/-- `TauCeti.W1p.exponentInclusionL` is injective. -/
theorem exponentInclusionL_injective [FiniteDimensional ℝ E]
    (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) :
    Function.Injective (W1p.exponentInclusionL (mu := mu) (Omega := Omega) hfin hpq) := by
  intro u v huv
  apply W1p.ext_value; apply Lp.ext
  exact (W1p.value_exponentInclusionL_ae hfin hpq u).symm.trans
    (huv ▸ W1p.value_exponentInclusionL_ae hfin hpq v)

/-- `W1p.exponentInclusionL` at equal exponents is the identity operator. -/
@[simp]
theorem exponentInclusionL_self (hfin : mu Omega ≠ ⊤) :
    W1p.exponentInclusionL (mu := mu) (Omega := Omega) (p := p) hfin le_rfl =
      ContinuousLinearMap.id ℝ (W1p mu Omega p) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
  apply ContinuousLinearMap.ext; intro u
  exact W1p.ofExponentLE_self u

/-- `W1p.exponentInclusionL` composes functorially across `p ≤ q ≤ r`. -/
theorem exponentInclusionL_comp (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (hqr : q ≤ r) :
    (W1p.exponentInclusionL (mu := mu) (Omega := Omega) hfin hpq).comp
        (W1p.exponentInclusionL hfin hqr) =
      W1p.exponentInclusionL hfin (hpq.trans hqr) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
  apply ContinuousLinearMap.ext; intro u
  exact W1p.ofExponentLE_ofExponentLE hpq hqr u

/-- `W1p.exponentInclusionL` maps `W^{1,q}_0(Ω, μ)` into `W^{1,p}_0(Ω, μ)`. -/
theorem exponentInclusionL_mem_w1p0Submodule [FiniteDimensional ℝ E]
    (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q)
    {u : W1p mu Omega q} (hu : u ∈ w1p0Submodule mu Omega q) :
    W1p.exponentInclusionL hfin hpq u ∈ w1p0Submodule mu Omega p := by
  refine w1p0Submodule_subset_of_isClosed
    ((w1p0Submodule mu Omega p).isClosed.preimage
      (W1p.exponentInclusionL hfin hpq).continuous) (fun phi ↦ ?_) hu
  have heq : W1p.exponentInclusionL hfin hpq (W1p.ofTestFunctionₗ mu Omega q phi) =
      W1p.ofTestFunctionₗ mu Omega p phi := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [W1p.value_exponentInclusionL_ae hfin hpq (W1p.ofTestFunctionₗ mu Omega q phi),
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := q) phi,
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := p) phi] with x h1 h2 h3
    rw [h1, h2, h3]
  change W1p.exponentInclusionL hfin hpq (W1p.ofTestFunctionₗ mu Omega q phi) ∈
    w1p0Submodule mu Omega p
  rw [heq]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule phi

end TauCeti.W1p

end W1pExponent

section WkpExponent

private structure WkpExponentData {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (k : ℕ) where
  mapL : Wkp mu Omega q k →L[ℝ] Wkp mu Omega p k
  value_ae : ∀ u, (Wkp.value k (mapL u) : E → ℝ) =ᵐ[mu.restrict Omega] Wkp.value k u
  norm_le : ∀ u, ‖mapL u‖ ≤ (mu Omega).toReal ^ (1 / p.toReal - 1 / q.toReal) * ‖u‖

private structure WkpPosExponentData {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (j : ℕ) where
  mapL : Wkp mu Omega q (j + 1) →L[ℝ] Wkp mu Omega p (j + 1)
  value_ae : ∀ u, (Wkp.value (j + 1) (mapL u) : E → ℝ) =ᵐ[mu.restrict Omega] Wkp.value (j + 1) u
  grad_ae : ∀ u,
    (Wkp.iteratedGradient j (mapL u) : E → IteratedGradient E j) =ᵐ[mu.restrict Omega]
      Wkp.iteratedGradient j u
  norm_le : ∀ u, ‖mapL u‖ ≤ (mu Omega).toReal ^ (1 / p.toReal - 1 / q.toReal) * ‖u‖

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

private def wkpPosExponentData (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) :
    (j : ℕ) → WkpPosExponentData mu Omega p q j
  | 0 =>
      { mapL := W1p.exponentInclusionL hfin hpq
        value_ae := fun u ↦ by
          rw [Wkp.value_one, Wkp.value_one]
          exact W1p.value_exponentInclusionL_ae hfin hpq u
        grad_ae := fun u ↦ by
          rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero]
          exact W1p.gradient_exponentInclusionL_ae hfin hpq u
        norm_le := W1p.norm_exponentInclusionL_le hfin hpq }
  | j + 1 =>
      have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
      let prev := wkpPosExponentData hfin hpq j
      let C : ℝ := (mu Omega).toReal ^ (1 / p.toReal - 1 / q.toReal)
      let Dmap : Wkp mu Omega q (j + 2) →L[ℝ]
          Lp (IteratedGradient E (j + 1)) p (mu.restrict Omega) :=
        (lpExponentInclusionL (ν := mu.restrict (Omega : Set E)) hpq).comp
          (Wkp.iteratedGradientL (j + 1))
      have hDae : ∀ u : Wkp mu Omega q (j + 2),
          (Dmap u : E → IteratedGradient E (j + 1)) =ᵐ[mu.restrict Omega]
            Wkp.iteratedGradient (j + 1) u := fun u ↦ by
        rw [show Dmap u = lpExponentInclusionL (ν := mu.restrict (Omega : Set E)) hpq
            (Wkp.iteratedGradient (j + 1) u) from
          congrArg (lpExponentInclusionL (ν := mu.restrict (Omega : Set E)) hpq)
            (Wkp.iteratedGradientL_apply (j + 1) u)]
        exact lpExponentInclusionL_ae_eq (ν := mu.restrict (Omega : Set E)) hpq
          (Wkp.iteratedGradient (j + 1) u)
      have hweak : ∀ u : Wkp mu Omega q (j + 2),
          HasWeakFDerivOn mu Omega
            (Wkp.iteratedGradient j (prev.mapL (Wkp.lowerOrder (j + 1) u))) (Dmap u) := fun u ↦
        ((Wkp.hasWeakFDerivOn_iteratedGradient j u).congr_ae
          (prev.grad_ae (Wkp.lowerOrder (j + 1) u)).symm).congr_ae_deriv (hDae u).symm
      let toFun : Wkp mu Omega q (j + 2) → Wkp mu Omega p (j + 2) := fun u ↦
        Wkp.mk j (prev.mapL (Wkp.lowerOrder (j + 1) u)) (Dmap u) (hweak u)
      have hlo : ∀ w : Wkp mu Omega q (j + 2),
          Wkp.lowerOrder (j + 1) (toFun w) = prev.mapL (Wkp.lowerOrder (j + 1) w) :=
        fun w ↦ Wkp.lowerOrder_mk j _ _ _
      have hC0 : 0 ≤ C := Real.rpow_nonneg ENNReal.toReal_nonneg _
      have hnorm : ∀ u, ‖toFun u‖ ≤ C * ‖u‖ := fun u ↦ by
        have hsq : ‖toFun u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
          rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ j (toFun u),
            Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk, mul_pow,
            Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ j u, mul_add]
          have h1 : ‖prev.mapL (Wkp.lowerOrder (j + 1) u)‖ ^ 2 ≤
              C ^ 2 * ‖Wkp.lowerOrder (j + 1) u‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (prev.norm_le _) 2
          have h2 : ‖Dmap u‖ ^ 2 ≤ C ^ 2 * ‖Wkp.iteratedGradient (j + 1) u‖ ^ 2 := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [show Dmap u = lpExponentInclusionL (ν := mu.restrict (Omega : Set E)) hpq
                (Wkp.iteratedGradient (j + 1) u) from
              congrArg (lpExponentInclusionL (ν := mu.restrict (Omega : Set E)) hpq)
                (Wkp.iteratedGradientL_apply (j + 1) u)]
            have hD := norm_lpExponentInclusionL_le (ν := mu.restrict (Omega : Set E)) hpq
              (Wkp.iteratedGradient (j + 1) u)
            rwa [Measure.restrict_apply_univ] at hD
          linarith
        nlinarith [norm_nonneg (toFun u), mul_nonneg hC0 (norm_nonneg u)]
      { mapL := LinearMap.mkContinuous
          { toFun := toFun
            map_add' := fun u v ↦ by
              apply Wkp.ext_lowerOrder (j + 1)
              rw [hlo (u + v), ← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply,
                Wkp.lowerOrderL_apply, map_add, ← hlo u, ← hlo v, ← Wkp.lowerOrderL_apply,
                ← Wkp.lowerOrderL_apply, ← map_add, Wkp.lowerOrderL_apply]
            map_smul' := fun c u ↦ by
              apply Wkp.ext_lowerOrder (j + 1)
              rw [hlo (c • u), ← Wkp.lowerOrderL_apply, map_smul, Wkp.lowerOrderL_apply,
                map_smul, ← hlo u, ← Wkp.lowerOrderL_apply, ← map_smul, Wkp.lowerOrderL_apply]
              rfl }
          C hnorm
        value_ae := fun u ↦ by
          change (Wkp.value (j + 2) (toFun u) : E → ℝ) =ᵐ[mu.restrict Omega] _
          rw [Wkp.value_mk, Wkp.value_succ (j + 1) u]
          exact prev.value_ae (Wkp.lowerOrder (j + 1) u)
        grad_ae := fun u ↦ by
          change (Wkp.iteratedGradient (j + 1) (toFun u) : _) =ᵐ[mu.restrict Omega] _
          rw [Wkp.iteratedGradient_mk]
          exact hDae u
        norm_le := hnorm }

private def wkpExponentData (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) :
    (k : ℕ) → WkpExponentData mu Omega p q k
  | 0 =>
      have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.mpr hfin
      { mapL := lpExponentInclusionL (ν := mu.restrict (Omega : Set E)) hpq
        value_ae := fun u ↦ by
          rw [Wkp.value_zero, Wkp.value_zero]
          exact lpExponentInclusionL_ae_eq (ν := mu.restrict (Omega : Set E)) hpq u
        norm_le := fun u ↦ by
          simpa only [Measure.restrict_apply_univ] using
            norm_lpExponentInclusionL_le (ν := mu.restrict (Omega : Set E)) hpq u }
  | k + 1 =>
      let d := wkpPosExponentData hfin hpq k
      ⟨d.mapL, d.value_ae, d.norm_le⟩

namespace TauCeti.Wkp

/-- **Finite-measure exponent inclusion on `W^{k,p}`.** For an open set `Ω` of finite additive Haar
measure `μ(Ω) < ∞`, `1 ≤ p ≤ q ≤ ∞`, and every `k : ℕ`, the canonical continuous linear inclusion
`W^{k,q}(Ω, μ) →L[ℝ] W^{k,p}(Ω, μ)`. -/
def exponentInclusionL (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (k : ℕ) :
    Wkp mu Omega q k →L[ℝ] Wkp mu Omega p k :=
  (wkpExponentData hfin hpq k).mapL

/-- `Wkp.exponentInclusionL` preserves values almost everywhere on `Ω`. -/
theorem value_exponentInclusionL_ae (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (k : ℕ)
    (u : Wkp mu Omega q k) :
    (Wkp.value k (Wkp.exponentInclusionL hfin hpq k u) : E → ℝ) =ᵐ[mu.restrict Omega]
      Wkp.value k u := by
  exact (wkpExponentData hfin hpq k).value_ae u

/-- `Wkp.exponentInclusionL` preserves the highest weak derivative almost everywhere on `Ω`. -/
theorem iteratedGradient_exponentInclusionL_ae (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (k : ℕ)
    (u : Wkp mu Omega q (k + 1)) :
    (Wkp.iteratedGradient k (Wkp.exponentInclusionL hfin hpq (k + 1) u) :
        E → IteratedGradient E k) =ᵐ[mu.restrict Omega] Wkp.iteratedGradient k u := by
  exact (wkpPosExponentData hfin hpq k).grad_ae u

/-- `Wkp.exponentInclusionL` commutes with `Wkp.lowerOrder`. -/
theorem lowerOrder_exponentInclusionL (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (k : ℕ)
    (u : Wkp mu Omega q (k + 1)) :
    Wkp.lowerOrder k (Wkp.exponentInclusionL hfin hpq (k + 1) u) =
      Wkp.exponentInclusionL hfin hpq k (Wkp.lowerOrder k u) := by
  apply Wkp.ext k; apply Lp.ext
  have h1 := Wkp.value_exponentInclusionL_ae hfin hpq (k + 1) u
  rw [Wkp.value_succ, Wkp.value_succ] at h1
  exact h1.trans (Wkp.value_exponentInclusionL_ae hfin hpq k (Wkp.lowerOrder k u)).symm

/-- Explicit finite-measure norm bound for `TauCeti.Wkp.exponentInclusionL`:
`‖ι_{p,q}^{(k)} u‖ ≤ μ(Ω)^(1/p - 1/q) ‖u‖`. -/
theorem norm_exponentInclusionL_le (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (k : ℕ)
    (u : Wkp mu Omega q k) :
    ‖Wkp.exponentInclusionL hfin hpq k u‖ ≤
      (mu Omega).toReal ^ (1 / p.toReal - 1 / q.toReal) * ‖u‖ := by
  exact (wkpExponentData hfin hpq k).norm_le u

/-- Specialization of `TauCeti.Wkp.norm_exponentInclusionL_le` to a bounded open interval
`(a, b)` with Lebesgue measure: `‖ι_{p,q}^{(k)} u‖ ≤ (b - a)^(1/p - 1/q) ‖u‖`. -/
theorem norm_exponentInclusionL_interval_le {a b : ℝ} (hab : a < b) (hpq : p ≤ q) (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q k) :
    ‖Wkp.exponentInclusionL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (by simp [Real.volume_Ioo]) hpq k u‖ ≤
      (b - a) ^ (1 / p.toReal - 1 / q.toReal) * ‖u‖ := by
  simpa only [Opens.coe_mk, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le)] using
    Wkp.norm_exponentInclusionL_le (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (by simp [Real.volume_Ioo]) hpq k u

/-- `TauCeti.Wkp.exponentInclusionL` is injective for every order `k`. -/
theorem exponentInclusionL_injective (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (k : ℕ) :
    Function.Injective (Wkp.exponentInclusionL (mu := mu) (Omega := Omega) hfin hpq k) := by
  intro u v huv
  apply Wkp.ext k; apply Lp.ext
  exact (Wkp.value_exponentInclusionL_ae hfin hpq k u).symm.trans
    (huv ▸ Wkp.value_exponentInclusionL_ae hfin hpq k v)

/-- `Wkp.exponentInclusionL` at equal exponents is the identity operator. -/
@[simp]
theorem exponentInclusionL_self (hfin : mu Omega ≠ ⊤) (k : ℕ) :
    Wkp.exponentInclusionL (mu := mu) (Omega := Omega) (p := p) hfin le_rfl k =
      ContinuousLinearMap.id ℝ (Wkp mu Omega p k) := by
  apply ContinuousLinearMap.ext; intro u; apply Wkp.ext k; apply Lp.ext
  exact Wkp.value_exponentInclusionL_ae hfin le_rfl k u

/-- `Wkp.exponentInclusionL` composes functorially across `p ≤ q ≤ r`. -/
theorem exponentInclusionL_comp (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (hqr : q ≤ r) (k : ℕ) :
    (Wkp.exponentInclusionL (mu := mu) (Omega := Omega) hfin hpq k).comp
        (Wkp.exponentInclusionL hfin hqr k) =
      Wkp.exponentInclusionL hfin (hpq.trans hqr) k := by
  apply ContinuousLinearMap.ext; intro u; apply Wkp.ext k; apply Lp.ext
  exact ((Wkp.value_exponentInclusionL_ae hfin hpq k _).trans
    (Wkp.value_exponentInclusionL_ae hfin hqr k u)).trans
    (Wkp.value_exponentInclusionL_ae hfin (hpq.trans hqr) k u).symm

/-- `Wkp.exponentInclusionL` maps `W^{k,q}_0(Ω, μ)` continuously into `W^{k,p}_0(Ω, μ)`. -/
theorem exponentInclusionL_mem_wkp0Submodule (hfin : mu Omega ≠ ⊤) (hpq : p ≤ q) (k : ℕ)
    {u : Wkp mu Omega q k} (hu : u ∈ wkp0Submodule mu Omega q k) :
    Wkp.exponentInclusionL hfin hpq k u ∈ wkp0Submodule mu Omega p k := by
  refine wkp0Submodule_subset_of_isClosed k
    ((wkp0Submodule mu Omega p k).isClosed.preimage
      (Wkp.exponentInclusionL hfin hpq k).continuous) (fun phi ↦ ?_) hu
  have heq : Wkp.exponentInclusionL hfin hpq k (Wkp.ofTestFunctionₗ (mu := mu) (p := q) k phi) =
      Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi := by
    apply Wkp.ext k; apply Lp.ext
    have h1 := Wkp.value_exponentInclusionL_ae hfin hpq k
      (Wkp.ofTestFunctionₗ (mu := mu) (p := q) k phi)
    rw [Wkp.value_ofTestFunctionₗ] at h1
    rw [Wkp.value_ofTestFunctionₗ]
    filter_upwards [h1, testFunctionLp_apply_ae (mu := mu) (Omega := Omega) q phi,
      testFunctionLp_apply_ae (mu := mu) (Omega := Omega) p phi] with x hx1 hxq hxp
    rw [hx1, hxq, hxp]
  change Wkp.exponentInclusionL hfin hpq k (Wkp.ofTestFunctionₗ (mu := mu) (p := q) k phi) ∈
    wkp0Submodule mu Omega p k
  rw [heq]
  exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k phi

end TauCeti.Wkp

end WkpExponent

end ExponentMonotonicity

/-! ### Section 3: `L¹`-Distributional `W^{1,∞}` and `W^{2,∞}` Regularity -/

section L1DistributionalRegularity

/-- Helper: rewrite `∫ (∂_1 θ) • w` as `∫_{(a, b)} w * θ'`. -/
private lemma integral_lineDeriv_one_eq_setIntegral_mul_deriv {a b : ℝ} (w : ℝ → ℝ)
    (θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x, lineDeriv ℝ (θ : ℝ → ℝ) x 1 • w x ∂volume =
      ∫ x in Ioo a b, w x * deriv (θ : ℝ → ℝ) x := by
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) (w := w) θ 1]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [mul_comm]

/-- Helper: rewrite `∫ θ • w` as `∫_{(a, b)} w * θ`. -/
private lemma integral_smul_eq_setIntegral_mul {a b : ℝ} (w : ℝ → ℝ)
    (θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x, (θ : ℝ → ℝ) x • w x ∂volume = ∫ x in Ioo a b, w x * (θ : ℝ → ℝ) x := by
  rw [← setIntegral_smul_eq_integral_smul (w := w) θ]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [mul_comm]

/-- Helper: on `(a, b)`, a locally integrable function `h` satisfying
`|∫_{(a, b)} h θ'| ≤ C ∫_{(a, b)} |θ|` admits a weak line derivative `g ∈ L^∞(a, b)` with
`‖g‖ ≤ C`. -/
private lemma exists_Lp_top_hasWeakLineDerivOn_of_abs_integral_mul_deriv_le {a b C : ℝ}
    {h : ℝ → ℝ} (hh : LocallyIntegrableOn h (Ioo a b) volume) (hC : 0 ≤ C)
    (hbound : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      |∫ x in Ioo a b, h x * deriv (θ : ℝ → ℝ) x| ≤ C * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x|) :
    ∃ g : Lp ℝ ⊤ (volume.restrict (Ioo a b)), ‖g‖ ≤ C ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ h g 1 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hbound' : ∀ θ : 𝓓(Ω, ℝ),
      |∫ x, lineDeriv ℝ (θ : ℝ → ℝ) x 1 * h x ∂volume| ≤
        C * (eLpNorm (θ : ℝ → ℝ) 1 volume).toReal := fun θ ↦ by
    have hld : ∫ x, lineDeriv ℝ (θ : ℝ → ℝ) x 1 * h x ∂volume =
        ∫ x in Ioo a b, h x * deriv (θ : ℝ → ℝ) x := by
      simpa only [smul_eq_mul] using integral_lineDeriv_one_eq_setIntegral_mul_deriv h θ
    have hnorm : (eLpNorm (θ : ℝ → ℝ) 1 volume).toReal = ∫ x in Ioo a b, |(θ : ℝ → ℝ) x| := by
      rw [← enorm_testFunctionLp_eq_eLpNorm (mu := volume) (Omega := Ω) 1 θ, toReal_eNorm,
        L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 θ] with x hx
      rw [hx, Real.norm_eq_abs]
    rw [hld, hnorm]
    exact hbound θ
  obtain ⟨Λ, hΛnorm, hΛphi⟩ :=
    exists_dual_norm_le_of_abs_integral_lineDeriv_mul_le_eLpNorm (mu := volume) (Omega := Ω)
      (q := 1) hh (1 : ℝ) hC hbound'
  let g : Lp ℝ ⊤ (volume.restrict (Ioo a b)) :=
    (Lp.dualOneEquiv ℝ (volume.restrict (Ioo a b))).symm (-Λ)
  refine ⟨g, ?_, hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hh, Lp.locallyIntegrableOn g (by simp), fun θ ↦ ?_⟩⟩
  · rw [show ‖g‖ = ‖-Λ‖ from (Lp.dualOneEquiv ℝ (volume.restrict (Ioo a b))).symm.norm_map (-Λ),
      norm_neg]
    exact hΛnorm
  · have hdual : ∫ x in Ioo a b, g x * testFunctionLp (mu := volume) (Omega := Ω) 1 θ x =
        -Λ (testFunctionLp (mu := volume) (Omega := Ω) 1 θ) := by
      simpa [g] using
        Lp.integral_dualOneEquiv_symm_mul (μ := volume.restrict (Ioo a b)) (-Λ)
          (testFunctionLp (mu := volume) (Omega := Ω) 1 θ)
    have hθg : ∫ x, (θ : ℝ → ℝ) x • g x ∂volume =
        ∫ x in Ioo a b, g x * testFunctionLp (mu := volume) (Omega := Ω) 1 θ x := by
      rw [integral_smul_eq_setIntegral_mul]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 θ] with x hx
      rw [hx]
    rw [hθg, hdual, neg_neg, hΛphi]
    simp only [smul_eq_mul]

/-- Helper: if `u ∈ W^{1,∞}(a, b)` satisfies `‖W1p.gradient u‖ ≤ C` (`0 ≤ C`), then its canonical
continuous representative on `[a, b]` is `C`-Lipschitz. -/
private lemma lipschitzWith_intervalRepresentativeL_of_norm_gradient_le {a b C : ℝ} (hab : a < b)
    (hC : 0 ≤ C) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤) (hgrad : ‖W1p.gradient u‖ ≤ C) :
    LipschitzWith C.toNNReal (W1p.intervalRepresentativeL hab u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal C hC, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u y x]
  have hae : ∀ᵐ s ∂volume, s ∈ Ι y.1 x.1 → ‖W1p.gradient u s‖ ≤ C := by
    have htop := (ae_restrict_iff' measurableSet_Ioo).1 (Lp.ae_norm_le_norm_top (W1p.gradient u))
    filter_upwards [htop, volume.ae_ne b, volume.ae_ne a] with s hs hsb hsa hsI
    have hsIcc := (uIoc_subset_uIcc.trans (uIcc_subset_Icc y.2 x.2)) hsI
    exact (hs ⟨lt_of_le_of_ne hsIcc.1 hsa.symm, lt_of_le_of_ne hsIcc.2 hsb⟩).trans hgrad
  simpa only [Real.norm_eq_abs, abs_sub_comm x.1 y.1, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hae

/-- Helper: a locally integrable function on `(a, b)` with weak line derivative `g ∈ L^∞(a, b)`
is itself in `L^∞(a, b)` and defines an element of `W^{1,∞}(a, b)` with gradient `g`. -/
private lemma exists_w1p_top_of_hasWeakLineDerivOn_Ioo {a b : ℝ} {h : ℝ → ℝ}
    (g : Lp ℝ ⊤ (volume.restrict (Ioo a b)))
    (hweak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ h g 1) :
    ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤,
      W1p.value u =ᵐ[volume.restrict (Ioo a b)] h ∧
      W1p.gradient u = g := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  obtain ⟨v, hv_cont, hv_ae⟩ := hweak.exists_continuousOn_ae_eq ((Lp.memLp g).integrable le_top)
  have hh_memLp : MemLp h ⊤ (volume.restrict (Ioo a b)) :=
    (hv_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self ⊤).ae_eq hv_ae.symm
  let hLp : Lp ℝ ⊤ (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    hh_memLp.toLp h
  have hF : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ hLp
      (fun x ↦ innerSL ℝ (g x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := (hweak.congr_ae hh_memLp.coeFn_toLp.symm).smul_direction v
    have hv1 : v • (1 : ℝ) = v := mul_one v
    rw [hv1] at hsmul
    refine hsmul.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  let u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ := W1p.mk hLp g hF
  refine ⟨u, ?_, ?_⟩
  · have h1 : W1p.value u = hLp := W1p.value_mk hLp g hF
    rw [h1]
    exact hh_memLp.coeFn_toLp
  · exact W1p.gradient_mk hLp g hF

namespace TauCeti.W1p

/-- **First-order `L¹`-distributional `W^{1,∞}(a, b)` regularity.**
If `h ∈ L¹_loc(a, b)` satisfies `|∫_{(a, b)} h θ'| ≤ C ∫_{(a, b)} |θ|` for every test function
`θ ∈ C_c^∞(a, b)` (with `0 ≤ C`), then `h` represents an element `u ∈ W^{1,∞}(a, b)` with
`‖W1p.gradient u‖ ≤ C` and `C`-Lipschitz canonical representative on `[a, b]`. Moreover, any
`g ∈ L^∞(a, b)` satisfying `∫_{(a, b)} h θ' = -∫_{(a, b)} g θ` for all test functions `θ` agrees
almost everywhere on `(a, b)` with `W1p.gradient u`. -/
theorem exists_top_of_abs_integral_mul_deriv_le {a b C : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : LocallyIntegrableOn h (Ioo a b) volume) (hC : 0 ≤ C)
    (hbound : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      |∫ x in Ioo a b, h x * deriv (θ : ℝ → ℝ) x| ≤ C * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x|) :
    ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤,
      W1p.value u =ᵐ[volume.restrict (Ioo a b)] h ∧
      ‖W1p.gradient u‖ ≤ C ∧
      LipschitzWith C.toNNReal (W1p.intervalRepresentativeL hab u) ∧
      ∀ {g : ℝ → ℝ}, MemLp g ⊤ (volume.restrict (Ioo a b)) →
        (∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
          ∫ x in Ioo a b, h x * deriv (θ : ℝ → ℝ) x = -∫ x in Ioo a b, g x * θ x) →
        (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨g, hgnorm, hweak⟩ :=
    exists_Lp_top_hasWeakLineDerivOn_of_abs_integral_mul_deriv_le hh hC hbound
  obtain ⟨u, hu_val, hu_grad⟩ := exists_w1p_top_of_hasWeakLineDerivOn_Ioo g hweak
  have hu_gnorm : ‖W1p.gradient u‖ ≤ C := by rw [hu_grad]; exact hgnorm
  refine ⟨u, hu_val, hu_gnorm,
    lipschitzWith_intervalRepresentativeL_of_norm_gradient_le hab hC u hu_gnorm, ?_⟩
  intro g₁ hg₁ hg₁_id
  have hw₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ h g₁ 1 :=
    hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hh, IntegrableOn.locallyIntegrableOn (hg₁.integrable le_top), fun θ ↦ by
        rw [integral_lineDeriv_one_eq_setIntegral_mul_deriv, integral_smul_eq_setIntegral_mul]
        exact hg₁_id θ⟩
  rw [hu_grad]
  exact hweak.ae_eq hw₁

end TauCeti.W1p

/-- Helper: on `(a, b)`, a function `F : ℝ → ℝ` satisfying `F t = F a + ∫ s in a..t, G s` for all
`t ∈ [a, b]` with `G` continuous on `[a, b]` is `C¹([a, b])` with `derivWithin F (Icc a b) = G`
on `[a, b]`. -/
private lemma contDiffOn_one_Icc_and_derivWithin_of_primitive {a b : ℝ} (hab : a < b)
    {F G : ℝ → ℝ} (hG : ContinuousOn G (Icc a b))
    (hprim : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, G s) :
    ContDiffOn ℝ 1 F (Icc a b) ∧ EqOn (derivWithin F (Icc a b)) G (Icc a b) := by
  obtain ⟨H, _, hHderiv, hHinc⟩ := TauCeti.intervalIntegral.exists_continuous_primitive_Icc hG
  have hFH : EqOn F (fun t ↦ F a + (H t - H a)) (Icc a b) := fun t ht ↦ by
    rw [hprim t ht, ← hHinc a (left_mem_Icc.2 hab.le) t ht]
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt F (G t) (Icc a b) t := fun t ht ↦
    (by simpa using ((hHderiv t ht).sub_const (H a)).const_add (F a) :
      HasDerivAt (fun x ↦ F a + (H x - H a)) (G t) t).hasDerivWithinAt.congr hFH (hFH ht)
  have hEq : EqOn (derivWithin F (Icc a b)) G (Icc a b) := fun t ht ↦
    (hderiv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  refine ⟨?_, hEq⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, by simp,
    by rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]; exact hG.congr hEq⟩

namespace TauCeti.W1p

/-- Equivalence of the two second-order distributional pairings for `u ∈ W^{1,p}(a, b)` and
any test function `θ ∈ C_c^∞(a, b)`:
`∫_{(a, b)} u' θ' = -∫_{(a, b)} u θ''`. -/
theorem setIntegral_gradient_mul_deriv_eq_neg_value_mul_deriv_deriv {a b : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
    (θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x =
      -∫ x in Ioo a b, W1p.value u x * deriv (deriv (θ : ℝ → ℝ)) x := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let dθ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) θ
  have hdθ_coe : (dθ : ℝ → ℝ) = deriv (θ : ℝ → ℝ) := funext fun x ↦ by
    simp [dθ]
  have hw : HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.gradient u) 1 := by
    simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hid := hw.integral_lineDeriv_smul_eq_neg_integral_smul dθ
  rw [integral_lineDeriv_one_eq_setIntegral_mul_deriv, integral_smul_eq_setIntegral_mul,
    hdθ_coe] at hid
  linarith

/-- Equivalence of the first- and second-derivative `L¹`-distributional bounds on `(a, b)` for
any `u ∈ W^{1,p}(a, b)` (`1 ≤ p ≤ ∞`). -/
theorem forall_abs_integral_gradient_mul_deriv_le_iff {a b C : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      |∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x| ≤
        C * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x|) ↔
    (∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      |∫ x in Ioo a b, W1p.value u x * deriv (deriv (θ : ℝ → ℝ)) x| ≤
        C * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x|) := by
  constructor <;> intro h θ
  · have hθ := h θ
    rwa [W1p.setIntegral_gradient_mul_deriv_eq_neg_value_mul_deriv_deriv u θ, abs_neg] at hθ
  · rw [W1p.setIntegral_gradient_mul_deriv_eq_neg_value_mul_deriv_deriv u θ, abs_neg]
    exact h θ

end TauCeti.W1p

namespace TauCeti.Wkp

/-- **Second-order `L¹`-distributional `W^{2,∞}(a, b)` regularity.**
Let `1 ≤ p ≤ ∞` and `u ∈ W^{1,p}(a, b)`. If `|∫_{(a, b)} u' θ'| ≤ C ∫_{(a, b)} |θ|` for all test
functions `θ ∈ C_c^∞(a, b)` (`0 ≤ C`), then `u` lifts to an element `v ∈ W^{2,∞}(a, b)` having the
same value and weak first derivative almost everywhere on `(a, b)`, with `‖u''‖_{L^∞} ≤ C`.
Moreover, the canonical continuous representative `F` of `u` belongs to `C¹([a, b])` with
`C`-Lipschitz derivative on `[a, b]` agreeing a.e. on `(a, b)` with `W1p.gradient u`. -/
theorem exists_two_top_of_abs_integral_gradient_mul_deriv_le {a b C : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) (hC : 0 ≤ C)
    (hbound : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      |∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x| ≤
        C * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x|) :
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] W1p.value u ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        W1p.gradient u ∧
      ‖Wkp.iteratedGradient 1 v‖ ≤ C ∧
      ContDiffOn ℝ 1
        (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) (Icc a b) ∧
      LipschitzOnWith C.toNNReal
        (derivWithin (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x))
          (Icc a b)) (Icc a b) ∧
      derivWithin (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) (Icc a b)
        =ᵐ[volume.restrict (Ioo a b)] W1p.gradient u := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨w, hw_val, hw_gnorm, hw_lip, -⟩ := W1p.exists_top_of_abs_integral_mul_deriv_le hab
    (Lp.locallyIntegrableOn (W1p.gradient u) Fact.out) hC hbound
  let F : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  let G : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab w (projIcc a b hab.le x)
  have hFcont : ContinuousOn F (Icc a b) :=
    ((W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
  have hGcont : ContinuousOn G (Icc a b) :=
    ((W1p.intervalRepresentativeL hab w).continuous.comp continuous_projIcc).continuousOn
  have hu_memTop : MemLp (W1p.value u : ℝ → ℝ) ⊤ (volume.restrict (Ioo a b)) :=
    (hFcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self ⊤).ae_eq (W1p.value_ae_eq_intervalRepresentativeL hab u).symm
  have hgu_memTop : MemLp (W1p.gradient u : ℝ → ℝ) ⊤ (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.value w)).ae_eq hw_val
  have hF₁ : HasWeakFDerivOn volume Ω (hu_memTop.toLp (W1p.value u))
      (fun x ↦ innerSL ℝ (hgu_memTop.toLp (W1p.gradient u) x)) := by
    refine ((W1p.hasWeakFDerivOn u).congr_ae hu_memTop.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgu_memTop.coeFn_toLp] with x hx; rw [hx]
  let v₁ : W1p volume Ω ⊤ := W1p.mk (hu_memTop.toLp (W1p.value u))
    (hgu_memTop.toLp (W1p.gradient u)) hF₁
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hsmulOne_norm : ‖smulOne‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    change ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c‖ ≤ 1 * ‖c‖
    rw [ContinuousLinearMap.norm_smulRight_apply]; simp
  let D : Lp (ℝ →L[ℝ] ℝ) ⊤ (volume.restrict (Ioo a b)) :=
    smulOne.compLpL ⊤ (volume.restrict (Ioo a b)) (W1p.gradient w)
  have hDnorm : ‖D‖ ≤ C := by
    have h1 : ‖D‖ ≤ ‖smulOne.compLpL ⊤ (volume.restrict (Ioo a b))‖ * ‖W1p.gradient w‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖smulOne.compLpL ⊤ (volume.restrict (Ioo a b))‖ ≤ ‖smulOne‖ :=
      ContinuousLinearMap.norm_compLpL_le smulOne
    have h3 : ‖smulOne‖ * ‖W1p.gradient w‖ ≤ 1 * C :=
      mul_le_mul hsmulOne_norm hw_gnorm (norm_nonneg _) zero_le_one
    nlinarith [norm_nonneg (W1p.gradient w)]
  have hF₂ : HasWeakFDerivOn volume Ω (Wkp.iteratedGradient 0 (v₁ : Wkp volume Ω ⊤ 1)) D := by
    rw [Wkp.iteratedGradient_zero (v₁ : Wkp volume Ω ⊤ 1), W1p.gradient_mk]
    have hae_val := hw_val.trans hgu_memTop.coeFn_toLp.symm
    refine ((W1p.hasWeakFDerivOn w).congr_ae hae_val).congr_ae_deriv ?_
    filter_upwards [smulOne.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := ⊤)
      (W1p.gradient w)] with x hx
    rw [hx]; ext; simp [smulOne, innerSL_apply_apply, RCLike.inner_apply]
  let v : Wkp volume Ω ⊤ 2 := Wkp.mk 0 v₁ D hF₂
  have hGae : (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G :=
    hw_val.symm.trans (W1p.value_ae_eq_intervalRepresentativeL hab w)
  have hprim : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, G s := fun t ht ↦ by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    have hint : ∫ s in a..t, W1p.gradient u s = ∫ s in a..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hGae, volume.ae_ne b] with s hs hsb hsI
      rw [uIoc_of_le ht.1] at hsI
      exact hs ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans ht.2) hsb⟩
    simp only [F, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), projIcc_of_mem hab.le ht]
    linarith
  obtain ⟨hC1, hderivEq⟩ := contDiffOn_one_Icc_and_derivWithin_of_primitive hab hGcont hprim
  have hLip : LipschitzOnWith C.toNNReal (derivWithin F (Icc a b)) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hderivEq hx, hderivEq hy]
    dsimp only [G]
    rw [projIcc_of_mem hab.le hx, projIcc_of_mem hab.le hy]
    simpa [Subtype.dist_eq] using hw_lip.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hderiv_ae : derivWithin F (Icc a b) =ᵐ[volume.restrict (Ioo a b)] W1p.gradient u := by
    filter_upwards [hGae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hderivEq (Ioo_subset_Icc_self hxIoo), hx]
  refine ⟨v, ?_, ?_, ?_, hC1, hLip, hderiv_ae⟩
  · rw [Wkp.value_mk 0 v₁ D hF₂, Wkp.value_one v₁, W1p.value_mk]; exact hu_memTop.coeFn_toLp
  · rw [Wkp.lowerOrder_mk 0 v₁ D hF₂, W1p.gradient_mk]; exact hgu_memTop.coeFn_toLp
  · rw [Wkp.iteratedGradient_mk 0 v₁ D hF₂]; exact hDnorm

/-- Second-order `L¹`-distributional `W^{2,∞}(a, b)` regularity stated directly in terms of the
second derivative pairing `|∫_{(a, b)} u θ''| ≤ C ∫_{(a, b)} |θ|`. -/
theorem exists_two_top_of_abs_integral_value_mul_deriv_deriv_le {a b C : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) (hC : 0 ≤ C)
    (hbound : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      |∫ x in Ioo a b, W1p.value u x * deriv (deriv (θ : ℝ → ℝ)) x| ≤
        C * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x|) :
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] W1p.value u ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        W1p.gradient u ∧
      ‖Wkp.iteratedGradient 1 v‖ ≤ C ∧
      ContDiffOn ℝ 1
        (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) (Icc a b) ∧
      LipschitzOnWith C.toNNReal
        (derivWithin (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x))
          (Icc a b)) (Icc a b) ∧
      derivWithin (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) (Icc a b)
        =ᵐ[volume.restrict (Ioo a b)] W1p.gradient u := by
  refine Wkp.exists_two_top_of_abs_integral_gradient_mul_deriv_le hab u hC fun θ ↦ ?_
  rw [W1p.setIntegral_gradient_mul_deriv_eq_neg_value_mul_deriv_deriv u θ, abs_neg]
  exact hbound θ

end TauCeti.Wkp

end L1DistributionalRegularity

/-! ### Section 4: Weak Elliptic Regularity and Free-Endpoint Neumann Condition -/

section WeakEllipticRegularity

/-- Almost-everywhere `L^∞` bound for a function `z ∈ L^∞(a, b)`. -/
private lemma ae_abs_le_toReal_eLpNorm_top {a b : ℝ} {z : ℝ → ℝ}
    (hz : MemLp z ⊤ (volume.restrict (Ioo a b))) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ (eLpNorm z ⊤ (volume.restrict (Ioo a b))).toReal := by
  have hnorm : ‖hz.toLp z‖ = (eLpNorm z ⊤ (volume.restrict (Ioo a b))).toReal := Lp.norm_toLp z hz
  filter_upwards [Lp.ae_norm_le_norm_top (hz.toLp z), hz.coeFn_toLp] with x hx hzx
  rwa [hzx, Real.norm_eq_abs, hnorm] at hx

namespace TauCeti.Wkp

/-- **Weak elliptic `W^{2,∞}(a, b)` regularity.**
Let `a < b`, `k > 0`, `z ∈ L^∞(a, b)`, and `u ∈ W^{1,2}(a, b)` satisfy
`∫_{(a, b)} (k u' θ' + z θ) = 0` for all test functions `θ ∈ C_c^∞(a, b)`.
Then `u` lifts to `v ∈ W^{2,∞}(a, b)` with `k u'' = z` almost everywhere on `(a, b)`,
`‖u''‖_{L^∞} ≤ k⁻¹ ‖z‖_{L^∞}`, and canonical representative `F ∈ C¹([a, b])` whose derivative on
`[a, b]` satisfies `F'(x) - F'(t) = ∫ s in t..x, z s / k` for all `t, x ∈ [a, b]`. -/
theorem exists_two_top_of_weak_elliptic_Ioo {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (heq : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b, (k * W1p.gradient u x * deriv (θ : ℝ → ℝ) x + z x * θ x) = 0) :
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] W1p.value u ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        W1p.gradient u ∧
      (fun x ↦ k * Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)] z ∧
      ‖Wkp.iteratedGradient 1 v‖ ≤ k⁻¹ * (eLpNorm z ⊤ (volume.restrict (Ioo a b))).toReal ∧
      ContDiffOn ℝ 1
        (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) (Icc a b) ∧
      LipschitzOnWith (k⁻¹ * (eLpNorm z ⊤ (volume.restrict (Ioo a b))).toReal).toNNReal
        (derivWithin (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x))
          (Icc a b)) (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ Icc a b,
        derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s))
            (Icc a b) x -
          derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s))
            (Icc a b) t =
          ∫ s in t..x, z s / k := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  set M : ℝ := (eLpNorm z ⊤ (volume.restrict (Ioo a b))).toReal
  have hz_ae_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M := ae_abs_le_toReal_eLpNorm_top hz
  have hpair : ∀ θ : 𝓓(Ω, ℝ),
      ∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x =
        -∫ x in Ioo a b, (z x / k) * θ x := fun θ ↦ by
    have h1 : IntegrableOn (fun x ↦ k * W1p.gradient u x * deriv (θ : ℝ → ℝ) x) (Ioo a b)
        volume := by
      have hgu_int : IntegrableOn (W1p.gradient u : ℝ → ℝ) (Ioo a b) volume :=
        (Lp.memLp (W1p.gradient u)).integrable one_le_two
      have hc : Continuous (deriv (θ : ℝ → ℝ)) :=
        (θ.contDiff.of_le (by simp)).continuous_deriv le_rfl
      obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support θ.hasCompactSupport.deriv
      refine (hgu_int.norm.const_mul (|k| * max B 0)).mono'
        (((Lp.aestronglyMeasurable (W1p.gradient u)).const_mul k).mul hc.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, norm_mul, Real.norm_eq_abs]
      have hBx : ‖deriv (θ : ℝ → ℝ) x‖ ≤ max B 0 :=
        (by simpa [Real.norm_eq_abs] using hB x : ‖deriv (θ : ℝ → ℝ) x‖ ≤ B).trans (le_max_left B 0)
      calc |k| * ‖W1p.gradient u x‖ * ‖deriv (θ : ℝ → ℝ) x‖
          ≤ |k| * ‖W1p.gradient u x‖ * max B 0 := by gcongr
        _ = |k| * max B 0 * ‖W1p.gradient u x‖ := by ring
    have h2 : IntegrableOn (fun x ↦ z x * (θ : ℝ → ℝ) x) (Ioo a b) volume := by
      have hθ1 : IntegrableOn (θ : ℝ → ℝ) (Ioo a b) volume :=
        (memLp_testFunction (mu := volume) (Omega := Ω) 1 θ).integrable le_rfl
      refine (hθ1.norm.const_mul M).mono'
        (hz.aestronglyMeasurable.mul θ.continuous.aestronglyMeasurable) ?_
      filter_upwards [hz_ae_bound] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hsum := heq θ
    rw [integral_add h1 h2] at hsum
    have hmul : ∫ x in Ioo a b, k * W1p.gradient u x * deriv (θ : ℝ → ℝ) x =
        k * ∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    have hdiv : ∫ x in Ioo a b, (z x / k) * (θ : ℝ → ℝ) x =
        k⁻¹ * ∫ x in Ioo a b, z x * (θ : ℝ → ℝ) x := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    rw [hdiv]
    have h0 : k * ∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x =
        -∫ x in Ioo a b, z x * (θ : ℝ → ℝ) x := by linarith
    calc ∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x
        = k⁻¹ * (k * ∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x) := by
            rw [inv_mul_cancel_left₀ hk.ne']
      _ = -(k⁻¹ * ∫ x in Ioo a b, z x * (θ : ℝ → ℝ) x) := by rw [h0]; ring
  have hbound : ∀ θ : 𝓓(Ω, ℝ),
      |∫ x in Ioo a b, W1p.gradient u x * deriv (θ : ℝ → ℝ) x| ≤
        (k⁻¹ * M) * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x| := fun θ ↦ by
    rw [hpair θ, abs_neg]
    have hθ_int : IntegrableOn (fun x ↦ |(θ : ℝ → ℝ) x|) (Ioo a b) volume :=
      ((memLp_testFunction (mu := volume) (Omega := Ω) 1 θ).integrable le_rfl).abs
    have hpt : ∀ᵐ x ∂volume.restrict (Ioo a b),
        |(z x / k) * (θ : ℝ → ℝ) x| ≤ (k⁻¹ * M) * |(θ : ℝ → ℝ) x| := by
      filter_upwards [hz_ae_bound] with x hx
      rw [abs_mul, abs_div, abs_of_pos hk, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hk.le)) (abs_nonneg _)
    have hmeas_div : AEStronglyMeasurable (fun x ↦ z x / k) (volume.restrict (Ioo a b)) := by
      simpa only [div_eq_inv_mul] using hz.aestronglyMeasurable.const_mul k⁻¹
    have hint_abs : IntegrableOn (fun x ↦ |(z x / k) * (θ : ℝ → ℝ) x|) (Ioo a b) volume :=
      (hθ_int.const_mul (k⁻¹ * M)).mono'
        (continuous_abs.comp_aestronglyMeasurable
          (hmeas_div.mul θ.continuous.aestronglyMeasurable))
        (hpt.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_abs])
    calc |∫ x in Ioo a b, (z x / k) * (θ : ℝ → ℝ) x|
        ≤ ∫ x in Ioo a b, |(z x / k) * (θ : ℝ → ℝ) x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Ioo a b, (k⁻¹ * M) * |(θ : ℝ → ℝ) x| :=
          integral_mono_ae hint_abs (hθ_int.const_mul (k⁻¹ * M)) hpt
      _ = (k⁻¹ * M) * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x| := MeasureTheory.integral_const_mul _ _
  obtain ⟨v, hv_val, hv_grad, hv_gnorm, hC1, hLip, hderiv_ae⟩ :=
    Wkp.exists_two_top_of_abs_integral_gradient_mul_deriv_le hab u (by positivity) hbound
  have hzk_mem : MemLp (fun x ↦ z x / k) ⊤ (volume.restrict (Ioo a b)) := by
    simpa only [div_eq_inv_mul] using hz.const_mul k⁻¹
  have hw_zk : HasWeakLineDerivOn volume Ω (W1p.gradient u) (fun x ↦ z x / k) 1 :=
    hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn (W1p.gradient u) one_le_two,
        IntegrableOn.locallyIntegrableOn (hzk_mem.integrable le_top), fun θ ↦ by
          rw [integral_lineDeriv_one_eq_setIntegral_mul_deriv, integral_smul_eq_setIntegral_mul]
          exact hpair θ⟩
  have hv_d2_ae : (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ z x / k :=
    ((Wkp.hasWeakLineDerivOn_gradient_lowerOrder v).congr_ae hv_grad).ae_eq hw_zk
  have hkv_ae : (fun x ↦ k * Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)] z := by
    filter_upwards [hv_d2_ae] with x hx; rw [hx, mul_div_cancel₀ _ hk.ne']
  have hF'_prim : ∀ t ∈ Icc a b, ∀ x ∈ Icc a b,
      derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s)) (Icc a b) x -
        derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s))
          (Icc a b) t =
        ∫ s in t..x, z s / k := fun t ht x hx ↦
    (hw_zk.integral_eq_sub (hzk_mem.integrable le_top)
      (hC1.derivWithin (m := 0) (uniqueDiffOn_Icc hab) (by simp)).continuousOn
      hderiv_ae.symm ht hx).symm
  exact ⟨v, hv_val, hv_grad, hkv_ae, hv_gnorm, hC1, hLip, hF'_prim⟩

end TauCeti.Wkp

namespace TauCeti.W1p

/-- **Higher classical smoothness for the weak elliptic equation on `(a, b)`.**
If in addition `z =ᵐ[volume.restrict (Ioo a b)] f` with `f ∈ C^m([a, b])` (`m : ℕ`), then the
canonical continuous representative `F` of `u` belongs to `C^{m+2}([a, b])` and satisfies
`k * iteratedDerivWithin 2 F (Icc a b) x = f x` for every `x ∈ [a, b]`. -/
theorem contDiffOn_add_two_of_weak_elliptic_Ioo {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    {m : ℕ} {z f : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hf : ContDiffOn ℝ m f (Icc a b)) (hzf : z =ᵐ[volume.restrict (Ioo a b)] f)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (heq : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b, (k * W1p.gradient u x * deriv (θ : ℝ → ℝ) x + z x * θ x) = 0) :
    ContDiffOn ℝ (m + 2 : ℕ)
        (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) (Icc a b) ∧
      ∀ x ∈ Icc a b,
        k * iteratedDerivWithin 2
            (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s)) (Icc a b) x =
          f x := by
  obtain ⟨-, -, -, -, -, hC1, -, hF'_prim⟩ :=
    Wkp.exists_two_top_of_weak_elliptic_Ioo hab hk hz heq
  set F : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  set F' : ℝ → ℝ := derivWithin F (Icc a b)
  have hfdiv : ContDiffOn ℝ m (fun s ↦ f s / k) (Icc a b) := hf.div_const k
  have hF'_prim_f : ∀ x ∈ Icc a b, F' x = F' a + ∫ s in a..x, f s / k := fun x hx ↦ by
    have h1 := hF'_prim a (left_mem_Icc.2 hab.le) x hx
    have hint : ∫ s in a..x, z s / k = ∫ s in a..x, f s / k := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hzf, volume.ae_ne b] with s hs hsb hsI
      rw [uIoc_of_le hx.1] at hsI
      rw [hs ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans hx.2) hsb⟩]
    linarith
  obtain ⟨hF'_C1, hF'_deriv⟩ :=
    contDiffOn_one_Icc_and_derivWithin_of_primitive hab hfdiv.continuousOn hF'_prim_f
  have hF'_Cm1 : ContDiffOn ℝ (m + 1 : ℕ) F' (Icc a b) := by
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ) + 1 from by push_cast; rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun x hx ↦ (hF'_C1 x hx).differentiableWithinAt one_ne_zero, by simp,
      hfdiv.congr hF'_deriv⟩
  have hF_Cm2 : ContDiffOn ℝ (m + 2 : ℕ) F (Icc a b) := by
    rw [show ((m + 2 : ℕ) : ℕ∞ω) = ((m + 1 : ℕ) : ℕ∞ω) + 1 from by push_cast; rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun x hx ↦ (hC1 x hx).differentiableWithinAt one_ne_zero, by simp, hF'_Cm1⟩
  refine ⟨hF_Cm2, fun x hx ↦ ?_⟩
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  change k * derivWithin F' (Icc a b) x = f x
  rw [hF'_deriv hx, mul_div_cancel₀ _ hk.ne']

/-- Shared boundary integration-by-parts identity for a weak elliptic solution `u ∈ W^{1,2}(a, b)`
tested against an affine function `φ(x) = α * x + β`. -/
private lemma weak_elliptic_affine_ibp {a b k α β : ℝ} (hab : a < b) (hk : 0 < k)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (htest : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b, (k * W1p.gradient u x * deriv (θ : ℝ → ℝ) x + z x * θ x) = 0)
    (ξ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hξ_val : (W1p.value ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ α * x + β)
    (hξ_grad : (W1p.gradient ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ α)
    (haff : ∫ x in Ioo a b,
      (k * W1p.gradient u x * W1p.gradient ξ x + z x * W1p.value ξ x) = 0) :
    k * ((α * b + β) *
        derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s)) (Icc a b) b -
      (α * a + β) *
        derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s)) (Icc a b) a)
      = 0 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨v, -, hv_grad, hkv_ae, -, hC1, -, -⟩ :=
    Wkp.exists_two_top_of_weak_elliptic_Ioo hab hk hz htest
  set F' : ℝ → ℝ :=
    derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s)) (Icc a b)
  have hF'_cont : ContinuousOn F' (Icc a b) :=
    (hC1.derivWithin (m := 0) (uniqueDiffOn_Icc hab) (by simp)).continuousOn
  have hF'_ae : (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] F' := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2
        ((W1p.ae_hasDerivAt_intervalRepresentativeL hab u).mono fun x hx hxIoo ↦
          hx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxIoo)),
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hdx : F' x = W1p.gradient u x := by
      dsimp only [F']
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2)]
      exact hx.deriv
    exact hdx.symm
  have hrew : ∫ x in a..b, (k * (α * F' x) + z x * (α * x + β)) = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ← haff]
    refine integral_congr_ae ?_
    filter_upwards [hF'_ae, hξ_grad, hξ_val] with x hF'x hgx hvx
    rw [hF'x, hgx, hvx]; ring
  have hzk_int : IntegrableOn (fun x ↦ z x / k) (Ioo a b) volume := by
    have hzk : MemLp (fun x ↦ z x / k) ⊤ (volume.restrict (Ioo a b)) := by
      simpa only [div_eq_inv_mul] using hz.const_mul k⁻¹
    exact hzk.integrable le_top
  have hw_F' : HasWeakLineDerivOn volume Ω F' (fun x ↦ z x / k) 1 := by
    refine ((Wkp.hasWeakLineDerivOn_gradient_lowerOrder v).congr_ae
      (hv_grad.trans hF'_ae)).congr_ae_deriv ?_
    filter_upwards [hkv_ae] with x hx
    exact (eq_div_iff hk.ne').mpr (by linarith)
  have hibp := hw_F'.integral_deriv_smul_eq_sub hzk_int hF'_cont EventuallyEq.rfl hab.le
    (φ := fun x : ℝ ↦ α * x + β) ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hderiv_φ : ∀ x : ℝ, deriv (fun t : ℝ ↦ α * t + β) x = α := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ α * t + β) (α * 1) x :=
      ((hasDerivAt_id x).const_mul α).add_const β
    simpa only [mul_one] using hd.deriv
  simp only [hderiv_φ, smul_eq_mul] at hibp
  have hmul_ibp : ∫ x in a..b, k * (α * F' x) =
      k * ((α * b + β) * F' b - (α * a + β) * F' a) - ∫ x in a..b, z x * (α * x + β) := by
    rw [intervalIntegral.integral_const_mul, hibp, mul_sub, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    field_simp [hk.ne']
  have hlin_int : IntegrableOn (fun x ↦ z x * (α * x + β)) (Ioo a b) volume := by
    set M : ℝ := (eLpNorm z ⊤ (volume.restrict (Ioo a b))).toReal
    set B : ℝ := |α| * max |a| |b| + |β|
    have hconst : IntegrableOn (fun _ : ℝ ↦ M * B) (Ioo a b) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hmeas : AEStronglyMeasurable (fun x ↦ z x * (α * x + β)) (volume.restrict (Ioo a b)) :=
      hz.aestronglyMeasurable.mul
        ((continuous_const.mul continuous_id).add continuous_const).aestronglyMeasurable
    refine hconst.mono' hmeas ?_
    filter_upwards [ae_abs_le_toReal_eLpNorm_top hz, ae_restrict_mem measurableSet_Ioo]
      with x hx hxIoo
    have hx_le : |x| ≤ max |a| |b| :=
      abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hxIoo.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hxIoo.2]⟩
    have haff_le : |α * x + β| ≤ B := by
      have hmul : |α| * |x| ≤ |α| * max |a| |b| :=
        mul_le_mul_of_nonneg_left hx_le (abs_nonneg α)
      have htri : |α * x + β| ≤ |α| * |x| + |β| := by
        simpa only [abs_mul] using abs_add_le (α * x) β
      dsimp only [B]; linarith
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx haff_le (abs_nonneg _) ENNReal.toReal_nonneg
  have hsplit : ∫ x in a..b, (k * (α * F' x) + z x * (α * x + β)) =
      (∫ x in a..b, k * (α * F' x)) + ∫ x in a..b, z x * (α * x + β) :=
    intervalIntegral.integral_add
      (((hF'_cont.const_mul α).const_mul k).intervalIntegrable_of_Icc hab.le)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hlin_int)
  rw [hsplit, hmul_ibp] at hrew
  linarith

/-- Helper: passing from the weak elliptic identity on embedded test functions to the classical
test-function formulation on `(a, b)`. -/
private lemma weak_elliptic_test_of_ofTestFunction {a b k : ℝ} {z : ℝ → ℝ}
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (h : ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b,
        (k * W1p.gradient u x * W1p.gradient (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 θ)
            x +
          z x * W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 θ) x) = 0) :
    ∀ θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo a b, (k * W1p.gradient u x * deriv (θ : ℝ → ℝ) x + z x * θ x) = 0 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  intro θ
  rw [← h θ]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) θ,
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 θ] with x hv hg
  rw [W1p.gradient_ofTestFunctionₗ] at *
  rw [hv, hg, gradient_eq_deriv']

/-- **Free right-endpoint natural Neumann condition on `(a, b)`.**
If `u ∈ W^{1,2}(a, b)` satisfies `∫_{(a, b)} (k u' ξ' + z ξ) = 0` for every `ξ ∈ W^{1,2}(a, b)`
whose continuous representative vanishes at `a`, then `u'(b) = 0`. -/
theorem derivWithin_right_eq_zero_of_weak_elliptic_Ioo {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (heq : ∀ ξ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.intervalRepresentativeL hab ξ ⟨a, left_mem_Icc.2 hab.le⟩ = 0 →
      ∫ x in Ioo a b, (k * W1p.gradient u x * W1p.gradient ξ x + z x * W1p.value ξ x) = 0) :
    derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s))
      (Icc a b) b = 0 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have htest := weak_elliptic_test_of_ofTestFunction (u := u) (k := k) (z := z) fun θ ↦ by
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (Omega := Ω) (p := 2) θ)
    rw [W1p.intervalTraceL_apply] at htr
    exact heq _ (congrArg Prod.fst htr)
  let ξ : W1p volume Ω 2 := W1p.intervalCoord + W1p.const (-a)
  have hξa : W1p.intervalRepresentativeL hab ξ ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    simp only [ξ, map_add, ContinuousMap.add_apply,
      W1p.intervalRepresentativeL_intervalCoord, W1p.intervalRepresentativeL_const,
      ContinuousMap.const_apply, add_neg_cancel]
  have hξ_val : (W1p.value ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ 1 * x + (-a) := by
    filter_upwards [W1p.value_add_const_ae (W1p.intervalCoord (a := a) (b := b) (p := 2)) (-a),
      W1p.value_intervalCoord (a := a) (b := b) (p := 2)] with x hadd hc
    dsimp only [ξ]
    rw [hadd, hc, one_mul]
  have hξ_grad : (W1p.gradient ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ 1 := by
    have hgc : W1p.gradient ξ = W1p.gradient (W1p.intervalCoord (a := a) (b := b) (p := 2)) :=
      W1p.gradient_add_const _ (-a)
    rw [hgc]
    exact W1p.gradient_intervalCoord (a := a) (b := b) (p := 2)
  have h0 := weak_elliptic_affine_ibp (α := 1) (β := -a) hab hk hz htest ξ hξ_val hξ_grad
    (heq ξ hξa)
  have hkb : k * (b - a) ≠ 0 := mul_ne_zero hk.ne' (sub_pos.mpr hab).ne'
  have : (k * (b - a)) *
      derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s))
        (Icc a b) b = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hkb

/-- **Free left-endpoint natural Neumann condition on `(a, b)`.**
If `u ∈ W^{1,2}(a, b)` satisfies `∫_{(a, b)} (k u' ξ' + z ξ) = 0` for every `ξ ∈ W^{1,2}(a, b)`
whose continuous representative vanishes at `b`, then `u'(a) = 0`. -/
theorem derivWithin_left_eq_zero_of_weak_elliptic_Ioo {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (heq : ∀ ξ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.intervalRepresentativeL hab ξ ⟨b, right_mem_Icc.2 hab.le⟩ = 0 →
      ∫ x in Ioo a b, (k * W1p.gradient u x * W1p.gradient ξ x + z x * W1p.value ξ x) = 0) :
    derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s))
      (Icc a b) a = 0 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have htest := weak_elliptic_test_of_ofTestFunction (u := u) (k := k) (z := z) fun θ ↦ by
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (Omega := Ω) (p := 2) θ)
    rw [W1p.intervalTraceL_apply] at htr
    exact heq _ (congrArg Prod.snd htr)
  let ξ : W1p volume Ω 2 := (-1 : ℝ) • W1p.intervalCoord + W1p.const b
  have hξb : W1p.intervalRepresentativeL hab ξ ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
    simp only [ξ, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      W1p.intervalRepresentativeL_intervalCoord, W1p.intervalRepresentativeL_const,
      ContinuousMap.const_apply, smul_eq_mul, neg_mul, one_mul, neg_add_cancel]
  have hξ_val : (W1p.value ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ (-1) * x + b := by
    filter_upwards [W1p.value_add_const_ae ((-1 : ℝ) • W1p.intervalCoord (a := a) (b := b) (p := 2))
        b,
      W1p.value_smul_ae (-1 : ℝ) (W1p.intervalCoord (a := a) (b := b) (p := 2)),
      W1p.value_intervalCoord (a := a) (b := b) (p := 2)] with x hadd hsmul hc
    dsimp only [ξ]
    rw [hadd, hsmul, Pi.smul_apply, smul_eq_mul, hc]
  have hξ_grad : (W1p.gradient ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ -1 := by
    have hgc : W1p.gradient ξ =
        (-1 : ℝ) • W1p.gradient (W1p.intervalCoord (a := a) (b := b) (p := 2)) := by
      rw [show W1p.gradient ξ = W1p.gradient ((-1 : ℝ) • W1p.intervalCoord) from
        W1p.gradient_add_const _ b, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    filter_upwards [Lp.coeFn_smul (-1 : ℝ)
        (W1p.gradient (W1p.intervalCoord (a := a) (b := b) (p := 2))),
      W1p.gradient_intervalCoord (a := a) (b := b) (p := 2)] with x hsmul hc
    rw [hgc, hsmul, Pi.smul_apply, smul_eq_mul, hc, mul_one]
  have h0 := weak_elliptic_affine_ibp (α := -1) (β := b) hab hk hz htest ξ hξ_val hξ_grad
    (heq ξ hξb)
  have hkb : k * (b - a) ≠ 0 := mul_ne_zero hk.ne' (sub_pos.mpr hab).ne'
  have : (k * (b - a)) *
      derivWithin (fun s ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le s))
        (Icc a b) a = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hkb

end TauCeti.W1p

end WeakEllipticRegularity

end
