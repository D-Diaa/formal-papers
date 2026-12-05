module

public import PaperLib.ModelTheory.Saturation.NonstandardExtension
public import PaperLib.ModelTheory.Saturation.SIntegrability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Nonstandard Riemann Integration, S-Continuity, and Shadow Functions

Nonstandard Riemann and hyperfinite grid integration, uniform S-continuity, and scalar and
$\mathbb{R}^n$-valued shadow functions on hyperreal ultrapowers `Filter.Germ U.toFilter ℝ`.

## Main declarations

* `ODE.hyperRiemannSum`, `ODE.hyperGridSum`, `ODE.exists_pos_forall_abs_riemannSum_sub_lt`,
  `ODE.hyperRiemannSum_infinitesimallyClose_integral`, `ODE.st_hyperRiemannSum_eq_integral`,
  `ODE.hyperGridSum_infinitesimallyClose_integral`, `ODE.st_hyperGridSum_eq_integral`.
* `ODE.IsDenselyDefined`, `ODE.IsSContinuous`, `ODE.isSContinuous_iff_uniform`,
  `ODE.subset_closure_inter_range_rat_of_ordConnected`.
* `ODE.shadowLowerRatSet`, `ODE.shadowRatDom`, `ODE.shadowRatVal`, `ODE.shadowGraph`,
  `ODE.mem_shadowRatDom_iff`, `ODE.shadowRatVal_eq_st`, `ODE.mem_shadowGraph_iff`,
  `ODE.mem_shadowGraph_iff_of_isClosed`, `ODE.eq_of_mem_shadowGraph`, `ODE.shadowDom`,
  `ODE.shadowFun`, `ODE.uniformContinuousOn_shadowFun`.
* `ODE.shadowRatDomVec`, `ODE.shadowRatValVec`, `ODE.shadowGraphVec`,
  `ODE.mem_shadowRatDomVec_iff`, `ODE.shadowRatValVec_eq_st`, `ODE.mem_shadowGraphVec_iff`,
  `ODE.mem_shadowGraphVec_iff_of_isClosed`, `ODE.eq_of_mem_shadowGraphVec`.
* `ODE.st_hyperRiemannSum_sq_zero_one`, `ODE.shadowGraph_sq_Icc_zero_one`,
  `ODE.shadowGraphVec_pair_Icc_zero_one`, `ODE.not_isSContinuous_sq_univ`,
  `ODE.singleton_sqrt_two_inter_rat_eq_empty`,
  `ODE.exists_not_mem_shadowGraph_singleton_sqrt_two`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace ODE

section InfinitesimalHelpers

private lemma germ_coe_lt_const {I : Type*} {U : Ultrafilter I} {f : I → ℝ} {c : ℝ} :
    (f : Germ U.toFilter ℝ) < (c : Germ U.toFilter ℝ) ↔ ∀ᶠ i in U.toFilter, f i < c := Germ.coe_lt

private lemma germ_zero_lt_coe {I : Type*} {U : Ultrafilter I} {f : I → ℝ} :
    (0 : Germ U.toFilter ℝ) < (f : Germ U.toFilter ℝ) ↔ ∀ᶠ i in U.toFilter, 0 < f i := Germ.coe_lt

private lemma germ_const_le_coe {I : Type*} {U : Ultrafilter I} {c : ℝ} {f : I → ℝ} :
    (c : Germ U.toFilter ℝ) ≤ (f : Germ U.toFilter ℝ) ↔ ∀ᶠ i in U.toFilter, c ≤ f i := Germ.coe_le

private lemma germ_const_add {I : Type*} {l : Filter I} (a b : ℝ) :
    (a : Germ l ℝ) + (b : Germ l ℝ) = ((a + b : ℝ) : Germ l ℝ) := rfl

private lemma germ_const_abs_sub {I : Type*} {U : Ultrafilter I} (a b : ℝ) :
    |(a : Germ U.toFilter ℝ) - (b : Germ U.toFilter ℝ)| =
      ((|a - b| : ℝ) : Germ U.toFilter ℝ) := (Germ.const_abs (a - b)).symm

private lemma germ_map_norm_real {I : Type*} {U : Ultrafilter I} (z : Germ U.toFilter ℝ) :
    z.map norm = |z| := by
  rw [Germ.abs_def]
  exact Germ.inductionOn z fun _ ↦ Germ.coe_eq.mpr <|
    Eventually.of_forall fun _ ↦ Real.norm_eq_abs _

private lemma infinitesimallyClose_zero_normed_iff_lt {I : Type*} (U : Ultrafilter I)
    {E : Type*} [NormedAddCommGroup E] {z : Germ U.toFilter E} :
    U.InfinitesimallyClose z 0 ↔ ∀ ε : ℝ, 0 < ε → z.map norm < (ε : Germ U.toFilter ℝ) := by
  have hz₀ : ((0 : E) : Germ U.toFilter E) = 0 := rfl
  rw [← hz₀, Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet, Ultrafilter.mem_monadSet_iff]
  refine ⟨fun hz ε hε ↦ ?_, fun hε u hu h0u ↦ ?_⟩
  · have hmem := hz (Metric.ball (0 : E) ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    revert hmem; refine Germ.inductionOn z fun fz hfz ↦ germ_coe_lt_const.mpr ?_
    exact (U.coe_mem_starSet fz).mp hfz |>.mono fun i hi ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hi
  · obtain ⟨ε, hε₀, hball⟩ := Metric.isOpen_iff.mp hu 0 h0u
    have hlt := hε ε hε₀; revert hlt
    refine Germ.inductionOn z fun fz hfz ↦ (U.coe_mem_starSet fz).mpr ?_
    exact (germ_coe_lt_const.mp hfz).mono fun i hi ↦ hball <| by
      simpa [Metric.mem_ball, dist_zero_right] using hi

private lemma infinitesimallyClose_zero_real_iff_lt {I : Type*} {U : Ultrafilter I}
    {z : Germ U.toFilter ℝ} :
    U.InfinitesimallyClose z 0 ↔ ∀ ε : ℝ, 0 < ε → |z| < (ε : Germ U.toFilter ℝ) := by
  simpa [germ_map_norm_real] using infinitesimallyClose_zero_normed_iff_lt U (z := z)

private lemma infinitesimallyClose_const_iff_sub_zero {I : Type*} (U : Ultrafilter I)
    {E : Type*} [NormedAddCommGroup E] {x : Germ U.toFilter E} {g : E} :
    U.InfinitesimallyClose x (g : Germ U.toFilter E) ↔
      U.InfinitesimallyClose (x - (g : Germ U.toFilter E)) 0 := by
  have hz₀ : ((0 : E) : Germ U.toFilter E) = 0 := rfl
  rw [Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet, ← hz₀,
    Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet]
  exact ⟨fun hx ↦ by simpa using Ultrafilter.sub_mem_monadSet U hx (U.const_mem_monadSet g),
    fun hx ↦ by simpa using Ultrafilter.add_mem_monadSet U hx (U.const_mem_monadSet g)⟩

private lemma infinitesimallyClose_sub_zero_symm {I : Type*} {U : Ultrafilter I}
    {E : Type*} [NormedAddCommGroup E] {x y : Germ U.toFilter E}
    (hxy : U.InfinitesimallyClose (x - y) 0) : U.InfinitesimallyClose (y - x) 0 := by
  have hz₀ : ((0 : E) : Germ U.toFilter E) = 0 := rfl
  rw [← hz₀, Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet] at hxy ⊢
  simpa [neg_sub] using Ultrafilter.neg_mem_monadSet U hxy

private lemma infinitesimallyClose_sub_zero_trans {I : Type*} {U : Ultrafilter I}
    {E : Type*} [NormedAddCommGroup E] {x y z : Germ U.toFilter E}
    (hxy : U.InfinitesimallyClose (x - y) 0) (hyz : U.InfinitesimallyClose (y - z) 0) :
    U.InfinitesimallyClose (x - z) 0 := by
  have hz₀ : ((0 : E) : Germ U.toFilter E) = 0 := rfl
  rw [← hz₀, Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet] at hxy hyz ⊢
  simpa [sub_add_sub_cancel] using Ultrafilter.add_mem_monadSet U hxy hyz

private lemma infinitesimallyClose_sub_zero_of_infinitesimallyClose {I : Type*}
    {U : Ultrafilter I} {E : Type*} [NormedAddCommGroup E] {x y : Germ U.toFilter E}
    (hxy : U.InfinitesimallyClose x y) : U.InfinitesimallyClose (x - y) 0 := by
  obtain ⟨g, hxg, hyg⟩ := (Ultrafilter.infinitesimallyClose_iff U).mp hxy
  have hz₀ : ((0 : E) : Germ U.toFilter E) = 0 := rfl
  rw [← hz₀, Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet]
  simpa using Ultrafilter.sub_mem_monadSet U hxg hyg

private lemma infinitesimallyClose_pi_const_iff {I : Type*} (U : Ultrafilter I) {n : ℕ}
    {x : Germ U.toFilter (Fin n → ℝ)} {y : Fin n → ℝ} :
    U.InfinitesimallyClose x (y : Germ U.toFilter (Fin n → ℝ)) ↔
      ∀ j : Fin n, U.InfinitesimallyClose (x.map fun v ↦ v j) (y j : Germ U.toFilter ℝ) := by
  simp_rw [infinitesimallyClose_const_iff_sub_zero, infinitesimallyClose_zero_normed_iff_lt]
  refine Germ.inductionOn x fun fx ↦ ?_
  change (∀ ε : ℝ, 0 < ε →
      ((fun i ↦ ‖fx i - y‖) : Germ U.toFilter ℝ) < (ε : Germ U.toFilter ℝ)) ↔
    ∀ j : Fin n, ∀ ε : ℝ, 0 < ε →
      ((fun i ↦ ‖fx i j - y j‖) : Germ U.toFilter ℝ) < (ε : Germ U.toFilter ℝ)
  simp_rw [germ_coe_lt_const]
  exact ⟨fun h j ε hε ↦ (h ε hε).mono fun i hi ↦ ((pi_norm_lt_iff hε).mp hi) j,
    fun h ε hε ↦ (eventually_all.mpr fun j ↦ h j ε hε).mono fun i hi ↦ (pi_norm_lt_iff hε).mpr hi⟩

private lemma mem_nearstandard_real_of_infinitesimallyClose_sub {I : Type*} {U : Ultrafilter I}
    {z₁ z₂ : Germ U.toFilter ℝ} (hz : U.InfinitesimallyClose (z₁ - z₂) 0)
    (hz₁ : z₁ ∈ U.nearstandard ℝ) : z₂ ∈ U.nearstandard ℝ ∧ U.st z₁ = U.st z₂ := by
  have hz₀ : (0 : Germ U.toFilter ℝ) = ((0 : ℝ) : Germ U.toFilter ℝ) := rfl
  have h21 : z₂ - z₁ ∈ U.monadSet 0 :=
    (Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).mp
      (hz₀ ▸ infinitesimallyClose_sub_zero_symm hz)
  have hz₂_mon : z₂ ∈ U.monadSet (U.st z₁) := by
    simpa using Ultrafilter.add_mem_monadSet U (Ultrafilter.st_mem_monadSet U hz₁) h21
  exact ⟨Ultrafilter.mem_nearstandard_of_mem_monadSet U hz₂_mon,
    Ultrafilter.eq_st_of_mem_monadSet U hz₂_mon⟩

private lemma not_mem_nearstandard_real_cases {I : Type*} {U : Ultrafilter I}
    {z : Germ U.toFilter ℝ} (hz : z ∉ U.nearstandard ℝ) :
    (∀ r : ℝ, (r : Germ U.toFilter ℝ) < z) ∨ (∀ r : ℝ, z < (r : Germ U.toFilter ℝ)) := by
  rcases le_total (0 : Germ U.toFilter ℝ) z with hz0 | hz0
  · refine Or.inl fun r ↦ (Germ.const_le (le_max_left r 0)).trans_lt (lt_of_not_ge fun h ↦ hz ?_)
    exact PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U (abs_of_nonneg hz0 ▸ h)
  · refine Or.inr fun r ↦ ?_
    have hnot : ¬ |z| ≤ ((max (-r) 0 : ℝ) : Germ U.toFilter ℝ) :=
      fun h ↦ hz (PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U h)
    rw [abs_of_nonpos hz0] at hnot
    exact (by simpa using neg_lt_neg (lt_of_not_ge hnot) :
      z < ((-max (-r) 0 : ℝ) : Germ U.toFilter ℝ)).trans_le
        (Germ.const_le (by linarith [le_max_left (-r) 0]))

/-- Any nontrivial order-connected subset `I₀ ⊆ ℝ` has dense rational intersection
`I₀ ∩ Set.range ((↑) : ℚ → ℝ)` inside `I₀`. -/
theorem subset_closure_inter_range_rat_of_ordConnected {I₀ : Set ℝ}
    (hord : I₀.OrdConnected) (hnt : I₀.Nontrivial) :
    I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)) := fun x hx ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨z, hz, hzx⟩ := hnt.exists_ne x
    rcases hzx.lt_or_gt with hlt | hlt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (by linarith : x - ε < x))
      refine ⟨(q : ℝ), ⟨hord.out hz hx ⟨(le_max_left _ _).trans hq1.le, hq2.le⟩, q, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hq2], by linarith [(le_max_right z (x - ε)).trans_lt hq1]⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (by linarith : x < x + ε))
      refine ⟨(q : ℝ), ⟨hord.out hx hz ⟨hq1.le, (hq2.trans_le (min_le_left _ _)).le⟩, q, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hq2.trans_le (min_le_right _ _)], by linarith [hq1]⟩

end InfinitesimalHelpers

section HyperrealRiemannIntegral

/-- Nonstandard Riemann sum $\sum_{i = \lceil a / h_\omega \rceil}^{\lceil b / h_\omega \rceil - 1}
f(i \cdot h_\omega)\,h_\omega$ on `Germ U.toFilter ℝ`. -/
noncomputable def hyperRiemannSum {I : Type*} (U : Ultrafilter I) (f : ℝ → ℝ) (a b : ℝ)
    (h : Germ U.toFilter ℝ) : Germ U.toFilter ℝ :=
  h.map fun hᵢ ↦ ∑ i ∈ Finset.Icc (Int.ceil (a / hᵢ)) (Int.ceil (b / hᵢ) - 1), f ((i : ℝ) * hᵢ) * hᵢ

/-- Definitional equality for `ODE.hyperRiemannSum`. -/
lemma hyperRiemannSum_def {I : Type*} (U : Ultrafilter I) (f : ℝ → ℝ) (a b : ℝ)
    (h : Germ U.toFilter ℝ) : hyperRiemannSum U f a b h = h.map fun hᵢ ↦
      ∑ i ∈ Finset.Icc (Int.ceil (a / hᵢ)) (Int.ceil (b / hᵢ) - 1), f ((i : ℝ) * hᵢ) * hᵢ := rfl

/-- Coordinatewise evaluation of `ODE.hyperRiemannSum`. -/
@[simp, grind =]
lemma hyperRiemannSum_coe {I : Type*} (U : Ultrafilter I) (f : ℝ → ℝ) (a b : ℝ) (h : I → ℝ) :
    hyperRiemannSum U f a b (h : Germ U.toFilter ℝ) = ((fun j ↦ ∑ i ∈ Finset.Icc
      (Int.ceil (a / h j)) (Int.ceil (b / h j) - 1), f ((i : ℝ) * h j) * h j) :
      Germ U.toFilter ℝ) := rfl

/-- The nonstandard Riemann sum on $[a, a]$ vanishes identically. -/
@[simp] theorem hyperRiemannSum_self {I : Type*} (U : Ultrafilter I) (f : ℝ → ℝ) (a : ℝ)
    (h : Germ U.toFilter ℝ) : hyperRiemannSum U f a a h = 0 :=
  Germ.inductionOn h fun hᵢ ↦ Germ.coe_eq.mpr <| Eventually.of_forall fun j ↦ by
    change ∑ i ∈ Finset.Icc (Int.ceil (a / hᵢ j)) (Int.ceil (a / hᵢ j) - 1),
      f ((i : ℝ) * hᵢ j) * hᵢ j = 0
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Nonstandard grid sum $\sum_{i = k}^{\ell - 1} g(x_0 + i \cdot h)\,h$ for
$k, \ell \in {}^*\mathbb{N}$. -/
noncomputable def hyperGridSum {I : Type*} (U : Ultrafilter I) (g : ℝ → ℝ)
    (x₀ h : Germ U.toFilter ℝ) (k ℓ : Germ U.toFilter ℕ) : Germ U.toFilter ℝ :=
  Germ.map₂ (fun (p : ℝ × ℝ) (q : ℕ × ℕ) ↦ ∑ i ∈ Finset.Ico q.1 q.2, g (p.1 + (i : ℝ) * p.2) * p.2)
    (Germ.map₂ Prod.mk x₀ h) (Germ.map₂ Prod.mk k ℓ)

/-- Definitional equality for `ODE.hyperGridSum`. -/
lemma hyperGridSum_def {I : Type*} (U : Ultrafilter I) (g : ℝ → ℝ)
    (x₀ h : Germ U.toFilter ℝ) (k ℓ : Germ U.toFilter ℕ) :
    hyperGridSum U g x₀ h k ℓ = Germ.map₂
      (fun (p : ℝ × ℝ) (q : ℕ × ℕ) ↦ ∑ i ∈ Finset.Ico q.1 q.2, g (p.1 + (i : ℝ) * p.2) * p.2)
      (Germ.map₂ Prod.mk x₀ h) (Germ.map₂ Prod.mk k ℓ) := rfl

/-- Coordinatewise evaluation of `ODE.hyperGridSum`. -/
@[simp, grind =] lemma hyperGridSum_coe {I : Type*} (U : Ultrafilter I) (g : ℝ → ℝ)
    (x₀ h : I → ℝ) (k ℓ : I → ℕ) :
    hyperGridSum U g (x₀ : Germ U.toFilter ℝ) (h : Germ U.toFilter ℝ) (k : Germ U.toFilter ℕ)
      (ℓ : Germ U.toFilter ℕ) = ((fun j ↦ ∑ i ∈ Finset.Ico (k j) (ℓ j),
        g (x₀ j + (i : ℝ) * h j) * h j) : Germ U.toFilter ℝ) := rfl

/-- A hyperreal grid sum over $[k, k)$ vanishes identically. -/
@[simp] theorem hyperGridSum_self {I : Type*} (U : Ultrafilter I) (g : ℝ → ℝ)
    (x₀ h : Germ U.toFilter ℝ) (k : Germ U.toFilter ℕ) : hyperGridSum U g x₀ h k k = 0 :=
  Germ.inductionOn₃ x₀ h k fun _ _ _ ↦ Germ.coe_eq.mpr <| Eventually.of_forall fun _ ↦ by simp

private lemma mul_div_add_one_lt {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) :
    (ε / (2 * (d + 1))) * d < ε / 2 := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

private lemma abs_intervalIntegral_le_of_mem_Icc {g : ℝ → ℝ} {A B M u v : ℝ}
    (hbound : ∀ x ∈ Set.Icc A B, |g x| ≤ M) (hu : u ∈ Set.Icc A B) (hv : v ∈ Set.Icc A B) :
    |∫ x in u..v, g x| ≤ M * |u - v| := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
    (f := g) (C := M) fun x hx ↦ by
      rw [Set.mem_uIoc] at hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hbound x ⟨hu.1.trans h1.le, h2.trans hv.2⟩
      · exact hbound x ⟨hv.1.trans h1.le, h2.trans hu.2⟩
  simpa [Real.norm_eq_abs, abs_sub_comm] using h1

private lemma abs_intervalIntegral_sub_intervalIntegral_le {g : ℝ → ℝ} {A B M a b u v : ℝ}
    (hg : ContinuousOn g (Set.Icc A B)) (hbound : ∀ x ∈ Set.Icc A B, |g x| ≤ M)
    (ha : a ∈ Set.Icc A B) (hb : b ∈ Set.Icc A B)
    (hu : u ∈ Set.Icc A B) (hv : v ∈ Set.Icc A B) :
    |(∫ x in u..v, g x) - ∫ x in a..b, g x| ≤ M * |u - a| + M * |v - b| := by
  have hint : ∀ {p q : ℝ}, p ∈ Set.Icc A B → q ∈ Set.Icc A B →
      IntervalIntegrable g volume p q := fun hp hq ↦
    (hg.mono fun x hx ↦ by
      rw [Set.mem_uIcc] at hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hp.1.trans h1, h2.trans hq.2⟩
      · exact ⟨hq.1.trans h1, h2.trans hp.2⟩).intervalIntegrable
  have hdiff : (∫ x in u..v, g x) - ∫ x in a..b, g x = (∫ x in u..a, g x) + ∫ x in b..v, g x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint hu ha) (hint ha hv)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint ha hb) (hint hb hv)
    linarith
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add (abs_intervalIntegral_le_of_mem_Icc hbound hu ha) ?_)
  simpa [abs_sub_comm] using abs_intervalIntegral_le_of_mem_Icc hbound hb hv

private lemma abs_gridSum_sub_intervalIntegral_le {g : ℝ → ℝ} {A B ε' δ x₀ h : ℝ} {k ℓ : ℕ}
    (hg : ContinuousOn g (Set.Icc A B)) (hδ : h < δ) (hh : 0 < h)
    (hunif : ∀ x ∈ Set.Icc A B, ∀ y ∈ Set.Icc A B, |x - y| < δ → |g x - g y| < ε')
    (hkl : k ≤ ℓ) (hA : A ≤ x₀ + (k : ℝ) * h) (hB : x₀ + (ℓ : ℝ) * h ≤ B) :
    |(∑ i ∈ Finset.Ico k ℓ, g (x₀ + (i : ℝ) * h) * h) -
        ∫ x in (x₀ + (k : ℝ) * h)..(x₀ + (ℓ : ℝ) * h), g x| ≤ ε' * ((ℓ - k : ℕ) * h) := by
  let a : ℕ → ℝ := fun i ↦ x₀ + (i : ℝ) * h
  have ha_mono : ∀ {i j : ℕ}, i ≤ j → a i ≤ a j := fun {i j} hij ↦ by
    dsimp [a]; nlinarith [show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij]
  have hint : ∀ i ∈ Finset.Ico k ℓ, IntervalIntegrable g volume (a i) (a (i + 1)) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    exact ContinuousOn.intervalIntegrable_of_Icc (ha_mono (Nat.le_succ i))
      (hg.mono fun x hx ↦ ⟨hA.trans ((ha_mono hi.1).trans hx.1),
        hx.2.trans ((ha_mono (Nat.succ_le_of_lt hi.2)).trans hB)⟩)
  have hsum_int : ∑ i ∈ Finset.Ico k ℓ, ∫ x in a i..a (i + 1), g x = ∫ x in a k..a ℓ, g x :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hkl fun i hi ↦
      hint i (Finset.mem_Ico.mpr hi)
  have hterm : ∀ i ∈ Finset.Ico k ℓ,
      g (a i) * h - ∫ x in a i..a (i + 1), g x = ∫ x in a i..a (i + 1), (g (a i) - g x) := by
    intro i hi
    have hconst : ∫ _ in a i..a (i + 1), g (a i) = g (a i) * h := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]; congr 1
      dsimp [a]; push_cast; ring
    rw [← hconst, intervalIntegral.integral_sub intervalIntegrable_const (hint i hi)]
  rw [show (∑ i ∈ Finset.Ico k ℓ, g (a i) * h) - ∫ x in a k..a ℓ, g x =
      ∑ i ∈ Finset.Ico k ℓ, (g (a i) * h - ∫ x in a i..a (i + 1), g x) by
    rw [Finset.sum_sub_distrib, hsum_int]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.Ico k ℓ, |g (a i) * h - ∫ x in a i..a (i + 1), g x|
      = ∑ i ∈ Finset.Ico k ℓ, |∫ x in a i..a (i + 1), (g (a i) - g x)| :=
        Finset.sum_congr rfl fun i hi ↦ congrArg abs (hterm i hi)
    _ ≤ ∑ _ ∈ Finset.Ico k ℓ, ε' * h := Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        have hstep : a (i + 1) - a i = h := by dsimp [a]; push_cast; ring
        have hbound : ∀ x ∈ Set.uIoc (a i) (a (i + 1)), ‖g (a i) - g x‖ ≤ ε' := fun x hx ↦ by
          rw [Set.uIoc_of_le (ha_mono (Nat.le_succ i))] at hx
          refine (hunif (a i) ⟨hA.trans (ha_mono hi.1), (ha_mono (le_of_lt hi.2)).trans hB⟩
            x ⟨hA.trans ((ha_mono hi.1).trans hx.1.le),
              hx.2.trans ((ha_mono (Nat.succ_le_of_lt hi.2)).trans hB)⟩ ?_).le
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2, hstep]
        simpa [Real.norm_eq_abs, hstep, abs_of_pos hh] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε' * ((ℓ - k : ℕ) * h) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

/-- Uniform $\varepsilon$-$\delta$ Riemann-sum approximation for continuous functions on $[a, b]$.
-/
theorem exists_pos_forall_abs_riemannSum_sub_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      |(∑ i ∈ Finset.Icc (Int.ceil (a / h)) (Int.ceil (b / h) - 1), f ((i : ℝ) * h) * h) -
          ∫ x in a..b, f x| < ε := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M : ℝ := max M₀ 1; have hM_pos : 0 < M := by positivity
  have hf_bound : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx ↦
    (Real.norm_eq_abs (f x) ▸ hM₀ x hx).trans (le_max_left _ _)
  let ε' : ℝ := ε / (2 * (b - a + 1))
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε' (by positivity)
  refine ⟨min δ₀ (ε / (6 * M)), lt_min hδ₀ (by positivity), fun h hh_pos hh_lt ↦ ?_⟩
  have hh_M : 3 * M * h < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left (hh_lt.trans_le (min_le_right _ _))
      (by positivity : 0 < 3 * M)
    have h2 : 3 * M * (ε / (6 * M)) = ε / 2 := by field_simp; ring
    linarith
  let ia : ℤ := Int.ceil (a / h); let ib : ℤ := Int.ceil (b / h) - 1
  have hia_ge : a ≤ (ia : ℝ) * h := (div_le_iff₀ hh_pos).mp (Int.le_ceil (a / h))
  have hia_sub : (ia : ℝ) * h - a < h := by
    have h1 : (ia : ℝ) * h < (a / h + 1) * h := by nlinarith [Int.ceil_lt_add_one (a / h)]
    have h2 : (a / h + 1) * h = a + h := by field_simp
    linarith
  have hib_lt : (ib : ℝ) * h < b :=
    (lt_div_iff₀ hh_pos).mp (Int.lt_ceil.mp (by omega : (ib : ℤ) < Int.ceil (b / h)))
  have hib_sub : b - (ib : ℝ) * h ≤ h := by
    have h1 : b / h ≤ (ib : ℝ) + 1 := by
      rw [show (ib : ℝ) + 1 = (Int.ceil (b / h) : ℝ) by simp [ib]]; exact Int.le_ceil (b / h)
    linarith [(div_le_iff₀ hh_pos).mp h1]
  by_cases hle : ia ≤ ib
  · let n : ℕ := (ib - ia).toNat
    have hn_eq : (ia : ℝ) + (n : ℝ) = (ib : ℝ) := by
      have hcast : ((n : ℤ) : ℝ) = ((ib - ia : ℤ) : ℝ) :=
        congrArg Int.cast (Int.toNat_of_nonneg (sub_nonneg.mpr hle))
      push_cast at hcast; linarith
    have hsum_split : (∑ i ∈ Finset.Icc ia ib, f ((i : ℝ) * h) * h) =
        (∑ j ∈ Finset.Ico 0 n, f ((ia : ℝ) * h + (j : ℝ) * h) * h) + f ((ib : ℝ) * h) * h := by
      have hIcc : Finset.Icc ia ib = insert ib (Finset.Ico ia ib) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm (f ((ib : ℝ) * h) * h)]
      congr 1; refine Finset.sum_bij (fun i _ ↦ (i - ia).toNat)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨ia + (j : ℤ), Finset.mem_Ico.mpr
          ⟨by omega, by rw [Finset.mem_Ico] at hj; omega⟩,
          by rw [add_sub_cancel_left, Int.toNat_natCast]⟩) (fun i hi ↦ ?_)
      rw [Finset.mem_Ico] at hi
      have hcast : (((i - ia).toNat : ℤ) : ℝ) = (i : ℝ) - (ia : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; rfl
      change f ((i : ℝ) * h) * h = f ((ia : ℝ) * h + (((i - ia).toNat : ℤ) : ℝ) * h) * h
      rw [hcast]; congr 2; ring
    have hia_le_ib : (ia : ℝ) * h ≤ (ib : ℝ) * h := by
      nlinarith [show (ia : ℝ) ≤ (ib : ℝ) from Int.cast_le.mpr hle]
    have hx_ia : (ia : ℝ) * h ∈ Set.Icc a b := ⟨hia_ge, hia_le_ib.trans hib_lt.le⟩
    have hx_ib : (ib : ℝ) * h ∈ Set.Icc a b := ⟨hia_ge.trans hia_le_ib, hib_lt.le⟩
    have hxn : (ia : ℝ) * h + (n : ℝ) * h = (ib : ℝ) * h := by nlinarith [hn_eq]
    have hgrid := abs_gridSum_sub_intervalIntegral_le (g := f) (A := a) (B := b)
      (x₀ := (ia : ℝ) * h) (h := h) (k := 0) (ℓ := n) hf
      (hh_lt.trans_le (min_le_left _ _)) hh_pos (fun x hx y hy hxy ↦ by
        simpa [Real.dist_eq] using hunif x hx y hy (by simpa [Real.dist_eq] using hxy))
      (Nat.zero_le n) (by simp [hia_ge]) (by simpa [hxn] using hib_lt.le)
    simp only [Nat.cast_zero, zero_mul, add_zero, tsub_zero, hxn] at hgrid
    have hgrid_lt := hgrid.trans_lt ((mul_le_mul_of_nonneg_left (by nlinarith [hn_eq])
      (by positivity)).trans_lt (mul_div_add_one_lt hε (sub_nonneg.mpr hab)))
    have hint_diff : |(∫ x in (ia : ℝ) * h..(ib : ℝ) * h, f x) - ∫ x in a..b, f x| ≤
        M * h + M * h := by
      refine (abs_intervalIntegral_sub_intervalIntegral_le hf hf_bound ⟨le_rfl, hab⟩
        ⟨hab, le_rfl⟩ hx_ia hx_ib).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (sub_nonneg.mpr hia_ge)]
        exact mul_le_mul_of_nonneg_left hia_sub.le hM_pos.le
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hib_lt.le)]
        exact mul_le_mul_of_nonneg_left hib_sub hM_pos.le
    have hterm_ib : |f ((ib : ℝ) * h) * h| ≤ M * h := by
      rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_mul_of_nonneg_right (hf_bound _ hx_ib) hh_pos.le
    rw [hsum_split, show (∑ j ∈ Finset.Ico 0 n, f ((ia : ℝ) * h + (j : ℝ) * h) * h) +
        f ((ib : ℝ) * h) * h - ∫ x in a..b, f x =
        ((∑ j ∈ Finset.Ico 0 n, f ((ia : ℝ) * h + (j : ℝ) * h) * h) -
          ∫ x in (ia : ℝ) * h..(ib : ℝ) * h, f x) +
        (f ((ib : ℝ) * h) * h + ((∫ x in (ia : ℝ) * h..(ib : ℝ) * h, f x) - ∫ x in a..b, f x))
        by ring]
    have htri := (abs_add_le
      ((∑ j ∈ Finset.Ico 0 n, f ((ia : ℝ) * h + (j : ℝ) * h) * h) -
        ∫ x in (ia : ℝ) * h..(ib : ℝ) * h, f x)
      (f ((ib : ℝ) * h) * h +
        ((∫ x in (ia : ℝ) * h..(ib : ℝ) * h, f x) - ∫ x in a..b, f x))).trans
      (add_le_add_right (abs_add_le (f ((ib : ℝ) * h) * h)
        ((∫ x in (ia : ℝ) * h..(ib : ℝ) * h, f x) - ∫ x in a..b, f x)) _)
    linarith
  · have hceil_le : Int.ceil (a / h) ≤ Int.ceil (b / h) :=
      Int.ceil_mono ((div_le_div_iff_of_pos_right hh_pos).mpr hab)
    have hba_le : b - a ≤ h := by
      have h1 := Int.le_ceil (b / h)
      rw [show (Int.ceil (b / h) : ℝ) = (ia : ℝ) by
        exact_mod_cast (by omega : Int.ceil (b / h) = ia)] at h1
      linarith [(div_le_iff₀ hh_pos).mp h1]
    have hint_ab : |∫ x in a..b, f x| ≤ M * h :=
      (abs_intervalIntegral_le_of_mem_Icc hf_bound ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left
          (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hba_le) hM_pos.le)
    rw [Finset.Icc_eq_empty hle, Finset.sum_empty, zero_sub, abs_neg]; linarith

/-- `ODE.hyperRiemannSum U f a b h` is infinitesimally close to ${}^*(\int_a^b f(x)\,dx)$
for continuous $f$ on $[a, b]$ ($a \le b$) and $0 < h \approx 0$. -/
theorem hyperRiemannSum_infinitesimallyClose_integral {I : Type*} (U : Ultrafilter I)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    {h : Germ U.toFilter ℝ} (hh_pos : 0 < h) (hh_inf : U.InfinitesimallyClose h 0) :
    U.InfinitesimallyClose (hyperRiemannSum U f a b h)
      ((∫ x in a..b, f x : ℝ) : Germ U.toFilter ℝ) := by
  refine Germ.inductionOn h (fun hᵢ hh_pos' hh_inf' ↦ ?_) hh_pos hh_inf
  rw [hyperRiemannSum_coe, PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_forall_abs_riemannSum_sub_lt hab hf hε
  change ((fun j ↦ |(∑ i ∈ Finset.Icc (Int.ceil (a / hᵢ j)) (Int.ceil (b / hᵢ j) - 1),
      f ((i : ℝ) * hᵢ j) * hᵢ j) - ∫ x in a..b, f x|) : Germ U.toFilter ℝ) <
      (ε : Germ U.toFilter ℝ)
  rw [germ_coe_lt_const]
  exact ((germ_zero_lt_coe.mp hh_pos').and
    (germ_coe_lt_const.mp (infinitesimallyClose_zero_real_iff_lt.mp hh_inf' δ hδ))).mono
      fun j ⟨hj_pos, hj_abs⟩ ↦ hbound (hᵢ j) hj_pos ((le_abs_self (hᵢ j)).trans_lt hj_abs)

/-- The standard part of `ODE.hyperRiemannSum U f a b h` equals $\int_a^b f(x)\,dx$. -/
theorem st_hyperRiemannSum_eq_integral {I : Type*} (U : Ultrafilter I)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    {h : Germ U.toFilter ℝ} (hh_pos : 0 < h) (hh_inf : U.InfinitesimallyClose h 0) :
    U.st (hyperRiemannSum U f a b h) = ∫ x in a..b, f x :=
  Ultrafilter.st_of_mem_monadSet U <| (Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).mp
    (hyperRiemannSum_infinitesimallyClose_integral U hab hf hh_pos hh_inf)

private lemma exists_pos_forall_abs_gridSum_sub_lt {g : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 < r) (hg : ContinuousOn g (Set.Icc (a - r) (b + r))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ (x₀ h : ℝ) (k ℓ : ℕ), 0 < h → h < δ → k ≤ ℓ →
      |x₀ + (k : ℝ) * h - a| < η → |x₀ + (ℓ : ℝ) * h - b| < η →
      |(∑ i ∈ Finset.Ico k ℓ, g (x₀ + (i : ℝ) * h) * h) - ∫ x in a..b, g x| < ε := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M : ℝ := max M₀ 1; have hM_pos : 0 < M := by positivity
  have hg_bound : ∀ x ∈ Set.Icc (a - r) (b + r), |g x| ≤ M := fun x hx ↦
    (Real.norm_eq_abs (g x) ▸ hM₀ x hx).trans (le_max_left _ _)
  let ε' : ℝ := ε / (2 * (b - a + 2 * r + 1))
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε' (by positivity)
  refine ⟨δ, hδ, min r (ε / (4 * M)), lt_min hr (by positivity),
    fun x₀ h k ℓ hh_pos hh_lt hkℓ ha_lt hb_lt ↦ ?_⟩
  let aj : ℝ := x₀ + (k : ℝ) * h; let bj : ℝ := x₀ + (ℓ : ℝ) * h
  have haj_r := abs_lt.mp (ha_lt.trans_le (min_le_left _ _))
  have hbj_r := abs_lt.mp (hb_lt.trans_le (min_le_left _ _))
  have haj_mem : aj ∈ Set.Icc (a - r) (b + r) := ⟨by linarith [haj_r.1], by linarith [haj_r.2, hab]⟩
  have hbj_mem : bj ∈ Set.Icc (a - r) (b + r) := ⟨by linarith [hbj_r.1, hab], by linarith [hbj_r.2]⟩
  have hgrid := abs_gridSum_sub_intervalIntegral_le (g := g) (A := a - r) (B := b + r)
    (x₀ := x₀) (h := h) (k := k) (ℓ := ℓ) hg hh_lt hh_pos
    (fun x hx y hy hxy ↦ by
      simpa [Real.dist_eq] using hunif x hx y hy (by simpa [Real.dist_eq] using hxy))
    hkℓ haj_mem.1 hbj_mem.2
  have hlen : ((ℓ - k : ℕ) : ℝ) * h < b - a + 2 * r := by
    have h1 : ((ℓ - k : ℕ) : ℝ) * h = bj - aj := by rw [Nat.cast_sub hkℓ]; dsimp [aj, bj]; ring
    linarith [haj_r.1, hbj_r.2]
  have hgrid_lt : |(∑ i ∈ Finset.Ico k ℓ, g (x₀ + (i : ℝ) * h) * h) - ∫ x in aj..bj, g x| <
      ε / 2 :=
    hgrid.trans_lt ((mul_le_mul_of_nonneg_left hlen.le (by positivity)).trans_lt
      (mul_div_add_one_lt hε (by linarith)))
  have hint_diff := abs_intervalIntegral_sub_intervalIntegral_le (a := a) (b := b) hg hg_bound
    ⟨by linarith [hr], by linarith [hr, hab]⟩ ⟨by linarith [hr, hab], by linarith [hr]⟩
    haj_mem hbj_mem
  have hMa : M * |aj - a| < ε / 4 := by
    have h2 : M * (ε / (4 * M)) = ε / 4 := by field_simp
    linarith [mul_lt_mul_of_pos_left (ha_lt.trans_le (min_le_right _ _)) hM_pos]
  have hMb : M * |bj - b| < ε / 4 := by
    have h2 : M * (ε / (4 * M)) = ε / 4 := by field_simp
    linarith [mul_lt_mul_of_pos_left (hb_lt.trans_le (min_le_right _ _)) hM_pos]
  have htri := abs_add_le
    ((∑ i ∈ Finset.Ico k ℓ, g (x₀ + (i : ℝ) * h) * h) - ∫ x in aj..bj, g x)
    ((∫ x in aj..bj, g x) - ∫ x in a..b, g x)
  rw [show ((∑ i ∈ Finset.Ico k ℓ, g (x₀ + (i : ℝ) * h) * h) - ∫ x in aj..bj, g x) +
      ((∫ x in aj..bj, g x) - ∫ x in a..b, g x) =
      (∑ i ∈ Finset.Ico k ℓ, g (x₀ + (i : ℝ) * h) * h) - ∫ x in a..b, g x by ring] at htri
  linarith

/-- `ODE.hyperGridSum U g x₀ h k ℓ` is infinitesimally close to ${}^*(\int_a^b g(x)\,dx)$
when $0 < h \approx 0$, $k \le \ell$, $x_0 + k h \approx a$, and $x_0 + \ell h \approx b$. -/
theorem hyperGridSum_infinitesimallyClose_integral {I : Type*} (U : Ultrafilter I)
    {g : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hg : ContinuousOn g (Set.Icc (a - r) (b + r)))
    {x₀ h : Germ U.toFilter ℝ} {k ℓ : Germ U.toFilter ℕ}
    (hh_pos : 0 < h) (hh_inf : U.InfinitesimallyClose h 0) (hkℓ : k ≤ ℓ)
    (ha : U.InfinitesimallyClose (x₀ + k.map (Nat.cast : ℕ → ℝ) * h) (a : Germ U.toFilter ℝ))
    (hb : U.InfinitesimallyClose (x₀ + ℓ.map (Nat.cast : ℕ → ℝ) * h) (b : Germ U.toFilter ℝ)) :
    U.InfinitesimallyClose (hyperGridSum U g x₀ h k ℓ)
      ((∫ x in a..b, g x : ℝ) : Germ U.toFilter ℝ) := by
  refine Germ.inductionOn₃ x₀ h k (fun x₀ᵢ hᵢ kᵢ hh_pos' hh_inf' hkℓ' ha' hb' ↦ ?_)
    hh_pos hh_inf hkℓ ha hb
  revert hkℓ' ha' hb'; refine Germ.inductionOn ℓ (fun ℓᵢ hkℓ' ha' hb' ↦ ?_)
  rw [hyperGridSum_coe, PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt]
  intro ε hε
  obtain ⟨δ, hδ, η, hη, hbound⟩ := exists_pos_forall_abs_gridSum_sub_lt hab hr hg hε
  change ((fun j ↦ |(∑ i ∈ Finset.Ico (kᵢ j) (ℓᵢ j), g (x₀ᵢ j + (i : ℝ) * hᵢ j) * hᵢ j) -
      ∫ x in a..b, g x|) : Germ U.toFilter ℝ) < (ε : Germ U.toFilter ℝ)
  rw [germ_coe_lt_const]
  exact (((((germ_zero_lt_coe.mp hh_pos').and
      (germ_coe_lt_const.mp (infinitesimallyClose_zero_real_iff_lt.mp hh_inf' δ hδ))).and
      (Germ.coe_le.mp hkℓ')).and (germ_coe_lt_const.mp
        ((PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt U).mp ha' η hη))).and
      (germ_coe_lt_const.mp
        ((PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt U).mp hb' η hη))).mono
    fun j ⟨⟨⟨⟨hj_pos, hj_abs⟩, hj_kℓ⟩, hj_a⟩, hj_b⟩ ↦
      hbound (x₀ᵢ j) (hᵢ j) (kᵢ j) (ℓᵢ j) hj_pos ((le_abs_self _).trans_lt hj_abs)
        hj_kℓ hj_a hj_b

/-- The standard part of `ODE.hyperGridSum U g x₀ h k ℓ` equals $\int_a^b g(x)\,dx$. -/
theorem st_hyperGridSum_eq_integral {I : Type*} (U : Ultrafilter I)
    {g : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hg : ContinuousOn g (Set.Icc (a - r) (b + r)))
    {x₀ h : Germ U.toFilter ℝ} {k ℓ : Germ U.toFilter ℕ}
    (hh_pos : 0 < h) (hh_inf : U.InfinitesimallyClose h 0) (hkℓ : k ≤ ℓ)
    (ha : U.InfinitesimallyClose (x₀ + k.map (Nat.cast : ℕ → ℝ) * h) (a : Germ U.toFilter ℝ))
    (hb : U.InfinitesimallyClose (x₀ + ℓ.map (Nat.cast : ℕ → ℝ) * h) (b : Germ U.toFilter ℝ)) :
    U.st (hyperGridSum U g x₀ h k ℓ) = ∫ x in a..b, g x :=
  Ultrafilter.st_of_mem_monadSet U <| (Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).mp
    (hyperGridSum_infinitesimallyClose_integral U hab hr hg hh_pos hh_inf hkℓ ha hb)

end HyperrealRiemannIntegral

section DenselyDefinedAndSContinuous

/-- An internal subset `D` is **densely defined** on `I₀` if every $x \in I_0$ has
$\alpha \in_{\mathrm{int}} D$ with $\alpha \approx x$. -/
def IsDenselyDefined {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (I₀ : Set ℝ) : Prop :=
  ∀ x ∈ I₀, ∃ α : Germ U.toFilter ℝ,
    U.InternalMem α D ∧ U.InfinitesimallyClose α (x : Germ U.toFilter ℝ)

/-- Definitional equality for `ODE.IsDenselyDefined`. -/
lemma isDenselyDefined_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (I₀ : Set ℝ) :
    IsDenselyDefined U D I₀ = (∀ x ∈ I₀, ∃ α : Germ U.toFilter ℝ,
      U.InternalMem α D ∧ U.InfinitesimallyClose α (x : Germ U.toFilter ℝ)) := rfl

/-- Unfolding characterization of `ODE.IsDenselyDefined`. -/
@[grind =]
theorem isDenselyDefined_iff {I : Type*} {U : Ultrafilter I}
    {D : Ultrafilter.InternalSet U ℝ} {I₀ : Set ℝ} :
    IsDenselyDefined U D I₀ ↔ ∀ x ∈ I₀, ∃ α : Germ U.toFilter ℝ,
      U.InternalMem α D ∧ U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) := Iff.rfl

/-- An internal function `w : Germ U.toFilter (ℝ → E)` is **(uniformly) S-continuous** on `D` if
$\alpha - \beta \approx 0$ ($\alpha, \beta \in_{\mathrm{int}} D$) implies
$w(\alpha) - w(\beta) \approx 0$. -/
def IsSContinuous {I : Type*} (U : Ultrafilter I) {E : Type*} [NormedAddCommGroup E]
    (D : Ultrafilter.InternalSet U ℝ) (w : Germ U.toFilter (ℝ → E)) : Prop :=
  ∀ α β : Germ U.toFilter ℝ, U.InternalMem α D → U.InternalMem β D →
    U.InfinitesimallyClose (α - β) 0 →
    U.InfinitesimallyClose (U.internalApp w α - U.internalApp w β) 0

/-- Definitional equality for `ODE.IsSContinuous`. -/
lemma isSContinuous_def {I : Type*} (U : Ultrafilter I) {E : Type*} [NormedAddCommGroup E]
    (D : Ultrafilter.InternalSet U ℝ) (w : Germ U.toFilter (ℝ → E)) :
    IsSContinuous U D w = (∀ α β : Germ U.toFilter ℝ, U.InternalMem α D → U.InternalMem β D →
      U.InfinitesimallyClose (α - β) 0 →
      U.InfinitesimallyClose (U.internalApp w α - U.internalApp w β) 0) := rfl

/-- Unfolding characterization of `ODE.IsSContinuous`. -/
@[grind =]
theorem isSContinuous_iff {I : Type*} {U : Ultrafilter I} {E : Type*} [NormedAddCommGroup E]
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → E)} :
    IsSContinuous U D w ↔ ∀ α β : Germ U.toFilter ℝ, U.InternalMem α D → U.InternalMem β D →
      U.InfinitesimallyClose (α - β) 0 →
      U.InfinitesimallyClose (U.internalApp w α - U.internalApp w β) 0 := Iff.rfl

/-- Coordinatewise projection of an S-continuous internal map into `Fin n → ℝ` is S-continuous. -/
theorem IsSContinuous.proj {I : Type*} {U : Ultrafilter I} {D : Ultrafilter.InternalSet U ℝ}
    {n : ℕ} {w : Germ U.toFilter (ℝ → (Fin n → ℝ))} (hw : IsSContinuous U D w) (j : Fin n) :
    IsSContinuous U D (w.map fun f x ↦ f x j) := fun α β hα hβ hαβ ↦ by
  rw [infinitesimallyClose_zero_normed_iff_lt]; intro ε hε
  have hlt := (infinitesimallyClose_zero_normed_iff_lt U).mp (hw α β hα hβ hαβ) ε hε
  revert hlt; refine Germ.inductionOn₃ w α β (fun fw fα fβ hlt ↦ germ_coe_lt_const.mpr ?_)
  exact (germ_coe_lt_const.mp hlt).mono fun i hi ↦ ((pi_norm_lt_iff hε).mp hi) j

/-- Over any ultrafilter on $\mathbb{N}$ extending `Filter.cofinite`, `ODE.IsSContinuous` is
equivalent to the standard uniform $\varepsilon$-$\delta$ modulus condition on `D`. -/
theorem isSContinuous_iff_uniform {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {E : Type*} [NormedAddCommGroup E] {D : Ultrafilter.InternalSet U ℝ}
    {w : Germ U.toFilter (ℝ → E)} :
    IsSContinuous U D w ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ α β : Germ U.toFilter ℝ, U.InternalMem α D → U.InternalMem β D →
          |α - β| < (δ : Germ U.toFilter ℝ) →
          (U.internalApp w α - U.internalApp w β).map norm < (ε : Germ U.toFilter ℝ) := by
  constructor
  · intro hw ε hε; by_contra hnot; push Not at hnot
    revert hw hnot; refine Germ.inductionOn₂ D w (fun Dᵢ wᵢ hw hnot ↦ ?_)
    let A : ℕ → Ultrafilter.InternalSet U (ℝ × ℝ) := fun n ↦ Germ.ofFun fun i ↦
      {p : ℝ × ℝ | p.1 ∈ Dᵢ i ∧ p.2 ∈ Dᵢ i ∧ |p.1 - p.2| < 1 / ((n : ℝ) + 1) ∧
        ε ≤ ‖wᵢ i p.1 - wᵢ i p.2‖}
    have hFIP : Ultrafilter.HasInternalFIP U A := fun F ↦ by
      let N : ℕ := F.sup id
      obtain ⟨α, β, hαD, hβD, hlt, hge⟩ := hnot (1 / ((N : ℝ) + 1)) (by positivity)
      refine ⟨Germ.map₂ Prod.mk α β, fun n hn ↦ ?_⟩; revert hαD hβD hlt hge
      refine Germ.inductionOn₂ α β (fun fα fβ hαD hβD hlt hge ↦ ?_)
      rw [Germ.map₂_coe, Ultrafilter.internalMem_coe]
      change ((fun i ↦ |fα i - fβ i|) : Germ U.toFilter ℝ) <
        ((1 / ((N : ℝ) + 1) : ℝ) : Germ U.toFilter ℝ) at hlt
      change (ε : Germ U.toFilter ℝ) ≤
        ((fun i ↦ ‖wᵢ i (fα i) - wᵢ i (fβ i)‖) : Germ U.toFilter ℝ) at hge
      have hN_le : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr; exact Finset.le_sup (f := id) hn)
      exact (((Ultrafilter.internalMem_coe.mp hαD).and (Ultrafilter.internalMem_coe.mp hβD)).and
        (germ_coe_lt_const.mp hlt)).and (germ_const_le_coe.mp hge) |>.mono
          fun i ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3.trans_le hN_le, h4⟩
    obtain ⟨p, hp⟩ := Ultrafilter.isDirectedSaturated_nat_of_le_cofinite hU (ℝ × ℝ) A hFIP
    revert hp; refine Germ.inductionOn p (fun fp hp ↦ ?_)
    have hαD : U.InternalMem ((Prod.fst ∘ fp : ℕ → ℝ) : Germ U.toFilter ℝ)
        (Dᵢ : Ultrafilter.InternalSet U ℝ) := Ultrafilter.internalMem_coe.mpr
      ((Ultrafilter.internalMem_coe.mp (hp 0)).mono fun _ hi ↦ hi.1)
    have hβD : U.InternalMem ((Prod.snd ∘ fp : ℕ → ℝ) : Germ U.toFilter ℝ)
        (Dᵢ : Ultrafilter.InternalSet U ℝ) := Ultrafilter.internalMem_coe.mpr
      ((Ultrafilter.internalMem_coe.mp (hp 0)).mono fun _ hi ↦ hi.2.1)
    have hαβ_inf : U.InfinitesimallyClose (((Prod.fst ∘ fp : ℕ → ℝ) : Germ U.toFilter ℝ) -
        ((Prod.snd ∘ fp : ℕ → ℝ) : Germ U.toFilter ℝ)) 0 := by
      rw [infinitesimallyClose_zero_real_iff_lt]; intro η hη
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
      exact germ_coe_lt_const.mpr
        ((Ultrafilter.internalMem_coe.mp (hp n)).mono fun i hi ↦ hi.2.2.1.trans hn)
    have hlt_ε := (infinitesimallyClose_zero_normed_iff_lt U).mp (hw _ _ hαD hβD hαβ_inf) ε hε
    exact Ultrafilter.empty_notMem (((Ultrafilter.internalMem_coe.mp (hp 0)).and
      (germ_coe_lt_const.mp hlt_ε)).mono fun i ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2.2.2 h2)
  · intro hunif α β hα hβ hαβ; rw [infinitesimallyClose_zero_normed_iff_lt]; intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hunif ε hε
    exact hbound α β hα hβ (infinitesimallyClose_zero_real_iff_lt.mp hαβ δ hδ)

end DenselyDefinedAndSContinuous

section ShadowGraphUnified

private lemma abs_germ_sub_lt_of_tri {I : Type*} {U : Ultrafilter I}
    {a b c d : Germ U.toFilter ℝ} {p q : ℝ}
    (hab : |a - b| < (p : Germ U.toFilter ℝ)) (hbc : |b - c| < (q : Germ U.toFilter ℝ))
    (hcd : |c - d| < (p : Germ U.toFilter ℝ)) :
    |a - d| < ((p + q + p : ℝ) : Germ U.toFilter ℝ) :=
  ((abs_sub_le a b d).trans (add_le_add le_rfl (abs_sub_le b c d))).trans_lt
    ((add_lt_add hab (add_lt_add hbc hcd)).trans_eq (by
      rw [← add_assoc, germ_const_add, germ_const_add]))

private lemma abs_germ_sub_lt_of_infinitesimallyClose {I : Type*} {U : Ultrafilter I}
    {α₁ α₂ : Germ U.toFilter ℝ} {x₁ x₂ δ : ℝ} (hδ : 0 < δ)
    (h1 : U.InfinitesimallyClose α₁ (x₁ : Germ U.toFilter ℝ))
    (h2 : U.InfinitesimallyClose α₂ (x₂ : Germ U.toFilter ℝ)) (hx : |x₁ - x₂| < δ / 2) :
    |α₁ - α₂| < (δ : Germ U.toFilter ℝ) := by
  have h1_lt : |α₁ - (x₁ : Germ U.toFilter ℝ)| < ((δ / 4 : ℝ) : Germ U.toFilter ℝ) := by
    simpa using (PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt U).mp
      h1 (δ / 4) (by positivity)
  have h2_lt : |(x₂ : Germ U.toFilter ℝ) - α₂| < ((δ / 4 : ℝ) : Germ U.toFilter ℝ) := by
    simpa [abs_sub_comm] using
      (PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt U).mp
        h2 (δ / 4) (by positivity)
  exact (abs_germ_sub_lt_of_tri h1_lt (by rw [germ_const_abs_sub]; exact Germ.const_lt hx)
    h2_lt).trans_eq (congrArg Germ.const (by ring))

private lemma exists_internalMem_approx_of_forall_pos {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) {E : Type*} [NormedAddCommGroup E]
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → E)} {x : ℝ} {y : E}
    (happrox : ∀ m : ℕ, ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
      |α - (x : Germ U.toFilter ℝ)| < ((1 / ((m : ℝ) + 1) : ℝ) : Germ U.toFilter ℝ) ∧
      (U.internalApp w α - (y : Germ U.toFilter E)).map norm <
        ((1 / ((m : ℝ) + 1) : ℝ) : Germ U.toFilter ℝ)) :
    ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
      U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
      U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter E) := by
  revert happrox; refine Germ.inductionOn₂ D w (fun Dᵢ wᵢ happrox ↦ ?_)
  let A : ℕ → Ultrafilter.InternalSet U ℝ := fun m ↦ Germ.ofFun fun i ↦
    {α : ℝ | α ∈ Dᵢ i ∧ |α - x| < 1 / ((m : ℝ) + 1) ∧ ‖wᵢ i α - y‖ < 1 / ((m : ℝ) + 1)}
  have hFIP : Ultrafilter.HasInternalFIP U A := fun F ↦ by
    let N : ℕ := F.sup id; obtain ⟨α, hαD, hαx, hαy⟩ := happrox N
    refine ⟨α, fun m hm ↦ ?_⟩; revert hαD hαx hαy
    refine Germ.inductionOn α (fun fα hαD hαx hαy ↦ ?_)
    change ((fun i ↦ |fα i - x|) : Germ U.toFilter ℝ) <
      ((1 / ((N : ℝ) + 1) : ℝ) : Germ U.toFilter ℝ) at hαx
    have hN_le : 1 / ((N : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; exact Finset.le_sup (f := id) hm)
    rw [Ultrafilter.internalMem_coe]
    exact (((Ultrafilter.internalMem_coe.mp hαD).and (germ_coe_lt_const.mp hαx)).and
      (germ_coe_lt_const.mp hαy)).mono fun i ⟨⟨h1, h2⟩, h3⟩ ↦
        ⟨h1, h2.trans_le hN_le, h3.trans_le hN_le⟩
  obtain ⟨α, hα⟩ := Ultrafilter.isDirectedSaturated_nat_of_le_cofinite hU ℝ A hFIP
  revert hα; refine Germ.inductionOn α (fun fα hα ↦ ?_)
  refine ⟨(fα : Germ U.toFilter ℝ), Ultrafilter.internalMem_coe.mpr
    ((Ultrafilter.internalMem_coe.mp (hα 0)).mono fun _ hi ↦ hi.1), ?_, ?_⟩
  · rw [PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt]; intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact germ_coe_lt_const.mpr ((U.internalMem_coe.mp (hα m)).mono fun _ hi ↦ hi.2.1.trans hm)
  · rw [infinitesimallyClose_const_iff_sub_zero, infinitesimallyClose_zero_normed_iff_lt]
    intro ε hε; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact germ_coe_lt_const.mpr ((U.internalMem_coe.mp (hα m)).mono fun _ hi ↦ hi.2.2.trans hm)

private lemma exists_rat_approx_of_sContinuous {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) {E : Type*} [NormedAddCommGroup E]
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → E)} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)))
    {x : ℝ} (hx : x ∈ I₀) {y : E} {α : Germ U.toFilter ℝ}
    (hαD : U.InternalMem α D) (hαx : U.InfinitesimallyClose α (x : Germ U.toFilter ℝ))
    (hwαy : U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℚ) (β : Germ U.toFilter ℝ), (q : ℝ) ∈ I₀ ∧ |x - (q : ℝ)| < ε ∧
      U.InternalMem β D ∧ U.InfinitesimallyClose β ((q : ℝ) : Germ U.toFilter ℝ) ∧
      (U.internalApp w β - (y : Germ U.toFilter E)).map norm <
        ((3 * ε / 4 : ℝ) : Germ U.toFilter ℝ) := by
  obtain ⟨δ, hδ, hunif⟩ := (isSContinuous_iff_uniform hU).mp hcont (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨hqI₀, q, rfl⟩, hxq_dist⟩ :=
    Metric.mem_closure_iff.mp (hrat hx) (min (δ / 2) ε) (lt_min (half_pos hδ) hε)
  rw [Real.dist_eq] at hxq_dist; obtain ⟨β, hβD, hβq⟩ := hdense (q : ℝ) hqI₀
  have hw_diff := hunif α β hαD hβD
    (abs_germ_sub_lt_of_infinitesimallyClose hδ hαx hβq (hxq_dist.trans_le (min_le_left _ _)))
  have hwα_lt : (U.internalApp w α - (y : Germ U.toFilter E)).map norm <
      ((ε / 4 : ℝ) : Germ U.toFilter ℝ) := (infinitesimallyClose_zero_normed_iff_lt U).mp
    ((infinitesimallyClose_const_iff_sub_zero U).mp hwαy) (ε / 4) (by positivity)
  refine ⟨q, β, hqI₀, hxq_dist.trans_le (min_le_right _ _), hβD, hβq, ?_⟩
  refine ((Germ.inductionOn₃ (p := fun w α β ↦
      (U.internalApp w β - (y : Germ U.toFilter E)).map norm ≤
        (U.internalApp w α - U.internalApp w β).map norm +
        (U.internalApp w α - (y : Germ U.toFilter E)).map norm)
    w α β fun fw fα fβ ↦ Germ.coe_le.mpr (Eventually.of_forall fun i ↦ by
      change ‖fw i (fβ i) - y‖ ≤ ‖fw i (fα i) - fw i (fβ i)‖ + ‖fw i (fα i) - y‖
      rw [norm_sub_rev (fw i (fα i))]
      exact norm_sub_le_norm_sub_add_norm_sub (fw i (fβ i)) (fw i (fα i)) y)).trans_lt
      (add_lt_add hw_diff hwα_lt)).trans_eq (by rw [germ_const_add]; congr 1; ring)

private lemma nearstandard_real_and_st_dist_lt {I : Type*} {U : Ultrafilter I}
    {z : Germ U.toFilter ℝ} {y ε : ℝ}
    (hz : |z - (y : Germ U.toFilter ℝ)| < ((3 * ε / 4 : ℝ) : Germ U.toFilter ℝ)) :
    z ∈ U.nearstandard ℝ ∧ |y - U.st z| < ε := by
  have hε : 0 < ε := by
    have h0 : (0 : ℝ) < 3 * ε / 4 := Germ.const_lt_iff.mp ((abs_nonneg _).trans_lt hz); linarith
  have hns : z ∈ U.nearstandard ℝ := by
    refine PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U (C := |y| + 3 * ε / 4) ?_
    have h1 := abs_add_le (z - (y : Germ U.toFilter ℝ)) (y : Germ U.toFilter ℝ)
    rw [sub_add_cancel, ← Germ.const_abs y] at h1
    have h3 : ((3 * ε / 4 : ℝ) : Germ U.toFilter ℝ) + ((|y| : ℝ) : Germ U.toFilter ℝ) =
        ((|y| + 3 * ε / 4 : ℝ) : Germ U.toFilter ℝ) := by rw [germ_const_add]; congr 1; ring
    linarith
  have hst_eq : U.st (z - (y : Germ U.toFilter ℝ)) = U.st z - y := by
    rw [Ultrafilter.st_sub U hns (U.const_mem_nearstandard y), Ultrafilter.st_const]
  have h2 := PaperLib.Ultrafilter.abs_st_le_of_abs_le U hz.le; rw [hst_eq, abs_sub_comm] at h2
  exact ⟨hns, by linarith⟩

private lemma mem_closure_ratGraph_iff {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {E : Type*} [NormedAddCommGroup E] {D : Ultrafilter.InternalSet U ℝ}
    {w : Germ U.toFilter (ℝ → E)} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)))
    {ratDom : Set ℚ} {ratVal : ℚ → E}
    (hratDom_mp : ∀ {q : ℚ}, (q : ℝ) ∈ I₀ → q ∈ ratDom →
      ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
        U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ) ∧
        U.InfinitesimallyClose (U.internalApp w α) (ratVal q : Germ U.toFilter E))
    (hratDom_mpr : ∀ {q : ℚ} {y : E} {ε : ℝ}, 0 < ε → (q : ℝ) ∈ I₀ →
      ∀ β : Germ U.toFilter ℝ, U.InternalMem β D →
        U.InfinitesimallyClose β ((q : ℝ) : Germ U.toFilter ℝ) →
        (U.internalApp w β - (y : Germ U.toFilter E)).map norm <
          ((3 * ε / 4 : ℝ) : Germ U.toFilter ℝ) → q ∈ ratDom ∧ dist y (ratVal q) < ε)
    {x : ℝ} (hx : x ∈ I₀) (y : E) :
    (x, y) ∈ closure {p : ℝ × E | ∃ q : ℚ, q ∈ ratDom ∧ (q : ℝ) ∈ I₀ ∧ p = ((q : ℝ), ratVal q)} ↔
      ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
        U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
        U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter E) := by
  rw [Metric.mem_closure_iff]; constructor
  · intro hxy; refine exists_internalMem_approx_of_forall_pos hU fun m ↦ ?_
    let η : ℝ := 1 / (2 * ((m : ℝ) + 1)); have hη : 0 < η := by positivity
    obtain ⟨_, ⟨q, hq_dom, hqI₀, rfl⟩, hp_dist⟩ := hxy η hη
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hp_dist
    obtain ⟨α, hαD, hαq, hwα⟩ := hratDom_mp hqI₀ hq_dom
    have hα_close : |α - ((q : ℝ) : Germ U.toFilter ℝ)| < (η : Germ U.toFilter ℝ) := by
      simpa using (PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt U).mp hαq η hη
    have hqx : |((q : ℝ) : Germ U.toFilter ℝ) - (x : Germ U.toFilter ℝ)| <
        (η : Germ U.toFilter ℝ) := by
      rw [germ_const_abs_sub]; exact Germ.const_lt (by simpa [abs_sub_comm] using hp_dist.1)
    have hsum : (η : Germ U.toFilter ℝ) + (η : Germ U.toFilter ℝ) =
        ((1 / ((m : ℝ) + 1) : ℝ) : Germ U.toFilter ℝ) := by
      rw [germ_const_add]; exact congrArg Germ.const (by dsimp [η]; field_simp; ring)
    refine ⟨α, hαD, ((abs_sub_le _ _ _).trans_lt (add_lt_add hα_close hqx)).trans_eq hsum, ?_⟩
    have hwα_norm := (infinitesimallyClose_zero_normed_iff_lt U).mp
      ((infinitesimallyClose_const_iff_sub_zero U).mp hwα) η hη
    have hvy_norm : (((ratVal q : E) : Germ U.toFilter E) - (y : Germ U.toFilter E)).map norm <
        (η : Germ U.toFilter ℝ) := by
      change ((((fun _ ↦ ‖ratVal q - y‖) : ℕ → ℝ) : Germ U.toFilter ℝ)) < (η : Germ U.toFilter ℝ)
      exact Germ.const_lt (by simpa [dist_eq_norm_sub, norm_sub_rev] using hp_dist.2)
    refine ((Germ.inductionOn₂ (p := fun w α ↦ (U.internalApp w α - (y : Germ U.toFilter E)).map
        norm ≤ (U.internalApp w α - ((ratVal q : E) : Germ U.toFilter E)).map norm +
        (((ratVal q : E) : Germ U.toFilter E) - (y : Germ U.toFilter E)).map norm)
      w α fun fw fα ↦ Germ.coe_le.mpr (Eventually.of_forall fun i ↦
        norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans_lt
          (add_lt_add hwα_norm hvy_norm)).trans_eq hsum
  · rintro ⟨α, hαD, hαx, hwαy⟩ ε hε
    obtain ⟨q, β, hqI₀, hxq_dist, hβD, hβq, hwβ_y⟩ :=
      exists_rat_approx_of_sContinuous hU hdense hcont hrat hx hαD hαx hwαy hε
    obtain ⟨hq_dom, hdist_y⟩ := hratDom_mpr hε hqI₀ β hβD hβq hwβ_y
    refine ⟨((q : ℝ), ratVal q), ⟨q, hq_dom, hqI₀, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]; exact ⟨hxq_dist, hdist_y⟩

private lemma mem_closure_ratGraph_iff_of_isClosed {U : Ultrafilter ℕ}
    {E : Type*} [NormedAddCommGroup E] {D : Ultrafilter.InternalSet U ℝ}
    {w : Germ U.toFilter (ℝ → E)} {I₀ : Set ℝ} (hclosed : IsClosed I₀)
    (hDI : ∀ α : Germ U.toFilter ℝ, U.InternalMem α D → α ∈ U.starSet I₀)
    {ratDom : Set ℚ} {ratVal : ℚ → E} {x : ℝ} {y : E}
    (hiff : x ∈ I₀ →
      ((x, y) ∈ closure {p : ℝ × E | ∃ q : ℚ, q ∈ ratDom ∧ (q : ℝ) ∈ I₀ ∧
          p = ((q : ℝ), ratVal q)} ↔
        ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
          U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
          U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter E))) :
    (x, y) ∈ closure {p : ℝ × E | ∃ q : ℚ, q ∈ ratDom ∧ (q : ℝ) ∈ I₀ ∧
        p = ((q : ℝ), ratVal q)} ↔
      ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
        U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
        U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter E) :=
  ⟨fun hxy ↦ (hiff ((closure_minimal (by rintro _ ⟨q, _, hqI₀, rfl⟩; exact hqI₀)
      (hclosed.preimage continuous_fst)) hxy)).mp hxy,
   fun ⟨α, hαD, hαx, hwαy⟩ ↦ (hiff (hclosed.forall_starSet_inter_monadSet_nonempty U x
      ⟨α, hDI α hαD, (Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).mp hαx⟩)).mpr
      ⟨α, hαD, hαx, hwαy⟩⟩

private lemma eq_of_sContinuous_witnesses {I : Type*} {U : Ultrafilter I}
    {E : Type*} [NormedAddCommGroup E] {D : Ultrafilter.InternalSet U ℝ}
    {w : Germ U.toFilter (ℝ → E)} (hcont : IsSContinuous U D w)
    {x : ℝ} {y₁ y₂ : E} {α₁ α₂ : Germ U.toFilter ℝ}
    (hα₁D : U.InternalMem α₁ D) (hα₁x : U.InfinitesimallyClose α₁ (x : Germ U.toFilter ℝ))
    (hw₁ : U.InfinitesimallyClose (U.internalApp w α₁) (y₁ : Germ U.toFilter E))
    (hα₂D : U.InternalMem α₂ D) (hα₂x : U.InfinitesimallyClose α₂ (x : Germ U.toFilter ℝ))
    (hw₂ : U.InfinitesimallyClose (U.internalApp w α₂) (y₂ : Germ U.toFilter E)) :
    y₁ = y₂ := by
  have hα₁₂ := infinitesimallyClose_sub_zero_of_infinitesimallyClose
    (PaperLib.Ultrafilter.InfinitesimallyClose.trans hα₁x
      (Ultrafilter.infinitesimallyClose_symm U hα₂x))
  have hy₁₂ := infinitesimallyClose_sub_zero_trans
    (infinitesimallyClose_sub_zero_symm ((infinitesimallyClose_const_iff_sub_zero U).mp hw₁))
    (infinitesimallyClose_sub_zero_trans (hcont α₁ α₂ hα₁D hα₂D hα₁₂)
      ((infinitesimallyClose_const_iff_sub_zero U).mp hw₂))
  by_contra hne
  exact Ultrafilter.not_infinitesimallyClose_const_of_ne U hne
    ((infinitesimallyClose_const_iff_sub_zero U).mpr hy₁₂)

end ShadowGraphUnified

section ShadowGraphScalar

/-- Lower rational approximation set $Z_q \subseteq \mathbb{Q}$ for `w` on `D`. -/
def shadowLowerRatSet {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (q : ℚ) : Set ℚ :=
  {r : ℚ | ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
    U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ) ∧
    (U.InfinitesimallyClose (U.internalApp w α) ((r : ℝ) : Germ U.toFilter ℝ) ∨
      U.internalApp w α ≤ ((r : ℝ) : Germ U.toFilter ℝ))}

/-- Definitional equality for `ODE.shadowLowerRatSet`. -/
lemma shadowLowerRatSet_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (q : ℚ) :
    shadowLowerRatSet U D w q = {r : ℚ | ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
      U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ) ∧
      (U.InfinitesimallyClose (U.internalApp w α) ((r : ℝ) : Germ U.toFilter ℝ) ∨
        U.internalApp w α ≤ ((r : ℝ) : Germ U.toFilter ℝ))} := rfl

/-- Unfolding characterization of `ODE.shadowLowerRatSet`. -/
@[grind =]
theorem mem_shadowLowerRatSet_iff {I : Type*} {U : Ultrafilter I}
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → ℝ)} {q r : ℚ} :
    r ∈ shadowLowerRatSet U D w q ↔ ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
      U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ) ∧
      (U.InfinitesimallyClose (U.internalApp w α) ((r : ℝ) : Germ U.toFilter ℝ) ∨
        U.internalApp w α ≤ ((r : ℝ) : Germ U.toFilter ℝ)) := Iff.rfl

/-- Rational domain $\mathrm{dom}(W_0)$ where $Z_q$ is nonempty and bounded below. -/
def shadowRatDom {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) : Set ℚ :=
  {q : ℚ | (shadowLowerRatSet U D w q).Nonempty ∧ BddBelow (shadowLowerRatSet U D w q)}

/-- Definitional equality for `ODE.shadowRatDom`. -/
lemma shadowRatDom_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) :
    shadowRatDom U D w =
      {q : ℚ | (shadowLowerRatSet U D w q).Nonempty ∧ BddBelow (shadowLowerRatSet U D w q)} := rfl

/-- Rational shadow value $W_0(q) = \inf Z_q \in \mathbb{R}$. -/
noncomputable def shadowRatVal {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (q : ℚ) : ℝ :=
  sInf (((↑) : ℚ → ℝ) '' shadowLowerRatSet U D w q)

/-- Definitional equality for `ODE.shadowRatVal`. -/
lemma shadowRatVal_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (q : ℚ) :
    shadowRatVal U D w q = sInf (((↑) : ℚ → ℝ) '' shadowLowerRatSet U D w q) := rfl

private lemma shadowLowerRatSet_eq_of_nearstandard {I : Type*} {U : Ultrafilter I}
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → ℝ)}
    (hcont : IsSContinuous U D w) {q : ℚ} {α : Germ U.toFilter ℝ}
    (hαD : U.InternalMem α D)
    (hαq : U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ))
    (hwα : U.internalApp w α ∈ U.nearstandard ℝ) :
    shadowLowerRatSet U D w q = {r : ℚ | U.st (U.internalApp w α) ≤ (r : ℝ)} := by
  ext r; rw [mem_shadowLowerRatSet_iff]; constructor
  · rintro ⟨β, hβD, hβq, hbr⟩
    have hαβ := infinitesimallyClose_sub_zero_of_infinitesimallyClose
      (PaperLib.Ultrafilter.InfinitesimallyClose.trans hαq
        (Ultrafilter.infinitesimallyClose_symm U hβq))
    obtain ⟨hwβ, hst_eq⟩ := mem_nearstandard_real_of_infinitesimallyClose_sub
      (hcont α β hαD hβD hαβ) hwα
    change U.st (U.internalApp w α) ≤ (r : ℝ); rw [hst_eq]
    rcases hbr with hclose | hle
    · rw [Ultrafilter.st_of_mem_monadSet U
        ((Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).mp hclose)]
    · exact PaperLib.Ultrafilter.st_le_of_le_const U hle hwβ
  · intro hr; change U.st (U.internalApp w α) ≤ (r : ℝ) at hr; refine ⟨α, hαD, hαq, ?_⟩
    rcases eq_or_lt_of_le hr with heq | hlt
    · exact Or.inl ((Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).mpr
        (heq ▸ Ultrafilter.st_mem_monadSet U hwα))
    · refine Or.inr (le_of_lt ?_); rw [← Set.mem_Iio, ← Ultrafilter.starSet_Iio]
      exact isOpen_Iio.monadSet_subset_starSet U hlt (Ultrafilter.st_mem_monadSet U hwα)

/-- Standard-part characterization `ODE.shadowRatVal U D w q = U.st (U.internalApp w α)`. -/
theorem shadowRatVal_eq_st {I : Type*} {U : Ultrafilter I} {D : Ultrafilter.InternalSet U ℝ}
    {w : Germ U.toFilter (ℝ → ℝ)} (hcont : IsSContinuous U D w)
    {q : ℚ} {α : Germ U.toFilter ℝ} (hαD : U.InternalMem α D)
    (hαq : U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ))
    (hwα : U.internalApp w α ∈ U.nearstandard ℝ) :
    shadowRatVal U D w q = U.st (U.internalApp w α) := by
  rw [shadowRatVal_def, shadowLowerRatSet_eq_of_nearstandard hcont hαD hαq hwα]
  let y₀ : ℝ := U.st (U.internalApp w α)
  have hne : (((↑) : ℚ → ℝ) '' {r : ℚ | y₀ ≤ (r : ℝ)}).Nonempty :=
    ⟨(Int.ceil y₀ : ℝ), (Int.ceil y₀ : ℚ), by simp [Int.le_ceil], by simp⟩
  have hbdd : BddBelow (((↑) : ℚ → ℝ) '' {r : ℚ | y₀ ≤ (r : ℝ)}) :=
    ⟨y₀, by rintro _ ⟨r, hr, rfl⟩; exact hr⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf hne fun _ ⟨r, hr, hreq⟩ ↦ hreq ▸ hr)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : y₀ < y₀ + ε)
  exact (csInf_le hbdd ⟨r, hr1.le, rfl⟩).trans hr2.le

/-- Rational domain criterion (`Lemma~\ref{loccont}`): for $q \in I_0 \cap \mathbb{Q}$,
$q \in \mathrm{shadowRatDom}\;U\;D\;w$ iff some $\alpha \in_{\mathrm{int}} D$ with
$\alpha \approx q$ has $w(\alpha)$ nearstandard. -/
theorem mem_shadowRatDom_iff {I : Type*} {U : Ultrafilter I} {D : Ultrafilter.InternalSet U ℝ}
    {w : Germ U.toFilter (ℝ → ℝ)} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    {q : ℚ} (hq : (q : ℝ) ∈ I₀) :
    q ∈ shadowRatDom U D w ↔ ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
      U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ) ∧
      U.internalApp w α ∈ U.nearstandard ℝ := by
  constructor
  · rintro ⟨hne, hbdd⟩; obtain ⟨α, hαD, hαq⟩ := hdense (q : ℝ) hq
    by_cases hwα : U.internalApp w α ∈ U.nearstandard ℝ
    · exact ⟨α, hαD, hαq, hwα⟩
    · exfalso; rcases not_mem_nearstandard_real_cases hwα with hpos | hneg
      · obtain ⟨r, hr⟩ := hne; obtain ⟨β, hβD, hβq, hbr⟩ := mem_shadowLowerRatSet_iff.mp hr
        have hαβ := infinitesimallyClose_sub_zero_of_infinitesimallyClose
          (PaperLib.Ultrafilter.InfinitesimallyClose.trans hαq
            (Ultrafilter.infinitesimallyClose_symm U hβq))
        have hw_diff :=
          infinitesimallyClose_zero_real_iff_lt.mp (hcont α β hαD hβD hαβ) 1 zero_lt_one
        have hr1 : ((r : ℝ) : Germ U.toFilter ℝ) + ((1 : ℝ) : Germ U.toFilter ℝ) <
            U.internalApp w α := by simpa [germ_const_add] using hpos ((r : ℝ) + 1)
        rcases hbr with hclose | hle
        · exact hwα (mem_nearstandard_real_of_infinitesimallyClose_sub
            (infinitesimallyClose_sub_zero_symm (hcont α β hαD hβD hαβ))
            (Ultrafilter.mem_nearstandard_of_mem_monadSet U
              ((Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).mp hclose))).1
        · exact not_lt_of_ge hle (by linarith [hr1, (abs_lt.mp hw_diff).2])
      · obtain ⟨b, hb⟩ := hbdd
        exact absurd (hb (mem_shadowLowerRatSet_iff.mpr
          ⟨α, hαD, hαq, Or.inr (hneg ((b - 1 : ℚ) : ℝ)).le⟩)) (by linarith)
  · rintro ⟨α, hαD, hαq, hwα⟩
    rw [shadowRatDom_def, Set.mem_ofPred, shadowLowerRatSet_eq_of_nearstandard hcont hαD hαq hwα]
    exact ⟨⟨(Int.ceil (U.st (U.internalApp w α)) : ℚ), by simp [Int.le_ceil]⟩,
      ⟨(Int.floor (U.st (U.internalApp w α)) : ℚ), fun r hr ↦ by
        exact_mod_cast (Int.floor_le (U.st (U.internalApp w α))).trans hr⟩⟩

/-- Shadow graph $W \subseteq \mathbb{R} \times \mathbb{R}$ as the closure of the rational graph
restricted to $I_0$. -/
noncomputable def shadowGraph {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (I₀ : Set ℝ) : Set (ℝ × ℝ) :=
  closure {p : ℝ × ℝ | ∃ q : ℚ, q ∈ shadowRatDom U D w ∧ (q : ℝ) ∈ I₀ ∧
    p = ((q : ℝ), shadowRatVal U D w q)}

/-- Definitional equality for `ODE.shadowGraph`. -/
lemma shadowGraph_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (I₀ : Set ℝ) :
    shadowGraph U D w I₀ = closure {p : ℝ × ℝ | ∃ q : ℚ, q ∈ shadowRatDom U D w ∧
      (q : ℝ) ∈ I₀ ∧ p = ((q : ℝ), shadowRatVal U D w q)} := rfl

/-- `ODE.shadowGraph U D w I₀` is always closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_shadowGraph {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (I₀ : Set ℝ) : IsClosed (shadowGraph U D w I₀) :=
  isClosed_closure

/-- Over the empty set $\emptyset$, `ODE.shadowGraph` is empty. -/
@[simp] theorem shadowGraph_empty {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) : shadowGraph U D w ∅ = ∅ := by simp [shadowGraph]

/-- Characterization of the scalar shadow graph (`Proposition~\ref{propW}`): for $x \in I_0$,
$(x, y) \in \mathrm{shadowGraph}\;U\;D\;w\;I_0$ iff some $\alpha \in_{\mathrm{int}} D$ has
$\alpha \approx x$ and $w(\alpha) \approx y$. -/
theorem mem_shadowGraph_iff {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → ℝ)} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)))
    {x : ℝ} (hx : x ∈ I₀) (y : ℝ) :
    (x, y) ∈ shadowGraph U D w I₀ ↔
      ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
        U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
        U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter ℝ) := by
  rw [shadowGraph_def]
  refine mem_closure_ratGraph_iff hU hdense hcont hrat (fun hqI₀ hq_dom ↦ ?_)
    (fun {q y ε} _ hqI₀ β hβD hβq hwβ_y ↦ ?_) hx y
  · obtain ⟨α, hαD, hαq, hwα⟩ := (mem_shadowRatDom_iff hdense hcont hqI₀).mp hq_dom
    rw [shadowRatVal_eq_st hcont hαD hαq hwα]
    exact ⟨α, hαD, hαq, (PaperLib.Ultrafilter.infinitesimallyClose_st_iff U).mpr hwα⟩
  · rw [germ_map_norm_real] at hwβ_y
    obtain ⟨hwβ_ns, hdist⟩ := nearstandard_real_and_st_dist_lt hwβ_y
    refine ⟨(mem_shadowRatDom_iff hdense hcont hqI₀).mpr ⟨β, hβD, hβq, hwβ_ns⟩, ?_⟩
    rwa [Real.dist_eq, shadowRatVal_eq_st hcont hβD hβq hwβ_ns]

/-- Closed-domain version of `ODE.mem_shadowGraph_iff` when $I_0$ is closed and
$D \subseteq {}^*I_0$. -/
theorem mem_shadowGraph_iff_of_isClosed {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → ℝ)} {I₀ : Set ℝ}
    (hclosed : IsClosed I₀) (hDI : ∀ α : Germ U.toFilter ℝ, U.InternalMem α D → α ∈ U.starSet I₀)
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ))) (x y : ℝ) :
    (x, y) ∈ shadowGraph U D w I₀ ↔
      ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
        U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
        U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter ℝ) :=
  mem_closure_ratGraph_iff_of_isClosed hclosed hDI fun hx ↦
    mem_shadowGraph_iff hU hdense hcont hrat hx y

/-- Single-valuedness of `ODE.shadowGraph` on $I_0$. -/
theorem eq_of_mem_shadowGraph {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → ℝ)} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)))
    {x y₁ y₂ : ℝ} (hx : x ∈ I₀)
    (hy₁ : (x, y₁) ∈ shadowGraph U D w I₀) (hy₂ : (x, y₂) ∈ shadowGraph U D w I₀) :
    y₁ = y₂ := by
  obtain ⟨α₁, hα₁D, hα₁x, hw₁⟩ := (mem_shadowGraph_iff hU hdense hcont hrat hx y₁).mp hy₁
  obtain ⟨α₂, hα₂D, hα₂x, hw₂⟩ := (mem_shadowGraph_iff hU hdense hcont hrat hx y₂).mp hy₂
  exact eq_of_sContinuous_witnesses hcont hα₁D hα₁x hw₁ hα₂D hα₂x hw₂

/-- Effective domain $\{x \in I_0 \mid \exists y,\; (x, y) \in \mathrm{shadowGraph}\;U\;D\;w\;I_0\}$
of the shadow function. -/
def shadowDom {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (I₀ : Set ℝ) : Set ℝ :=
  {x ∈ I₀ | ∃ y : ℝ, (x, y) ∈ shadowGraph U D w I₀}

/-- Definitional equality for `ODE.shadowDom`. -/
lemma shadowDom_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (I₀ : Set ℝ) :
    shadowDom U D w I₀ = {x ∈ I₀ | ∃ y : ℝ, (x, y) ∈ shadowGraph U D w I₀} := rfl

/-- Membership characterization for `ODE.shadowDom`. -/
@[simp, grind =]
theorem mem_shadowDom_iff {I : Type*} {U : Ultrafilter I} {D : Ultrafilter.InternalSet U ℝ}
    {w : Germ U.toFilter (ℝ → ℝ)} {I₀ : Set ℝ} {x : ℝ} :
    x ∈ shadowDom U D w I₀ ↔ x ∈ I₀ ∧ ∃ y : ℝ, (x, y) ∈ shadowGraph U D w I₀ := Iff.rfl

/-- Standard shadow function $W : \mathbb{R} \to \mathbb{R}$ extracted from
`ODE.shadowGraph U D w I₀`. -/
noncomputable def shadowFun {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    (w : Germ U.toFilter (ℝ → ℝ)) (I₀ : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if hx : ∃ y : ℝ, (x, y) ∈ shadowGraph U D w I₀ then Classical.choose hx else 0

/-- Outside the projection of `ODE.shadowGraph U D w I₀`, `ODE.shadowFun` evaluates to `0`. -/
@[simp] theorem shadowFun_eq_zero_of_not_exists {I : Type*} (U : Ultrafilter I)
    (D : Ultrafilter.InternalSet U ℝ) (w : Germ U.toFilter (ℝ → ℝ)) (I₀ : Set ℝ) {x : ℝ}
    (hx : ¬ ∃ y : ℝ, (x, y) ∈ shadowGraph U D w I₀) : shadowFun U D w I₀ x = 0 := by
  classical
  simp [shadowFun, hx]

/-- On `ODE.shadowDom U D w I₀`, $(x, y) \in \mathrm{shadowGraph}\;U\;D\;w\;I_0$ iff
$y = \mathrm{shadowFun}\;U\;D\;w\;I_0\;x$. -/
theorem mem_shadowGraph_iff_shadowFun {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → ℝ)} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)))
    {x : ℝ} (hx : x ∈ shadowDom U D w I₀) (y : ℝ) :
    (x, y) ∈ shadowGraph U D w I₀ ↔ y = shadowFun U D w I₀ x := by
  classical
  have hex : ∃ y₀ : ℝ, (x, y₀) ∈ shadowGraph U D w I₀ := hx.2
  have hspec : (x, shadowFun U D w I₀ x) ∈ shadowGraph U D w I₀ := by
    dsimp [shadowFun]; split_ifs; exact Classical.choose_spec hex
  exact ⟨fun hy ↦ eq_of_mem_shadowGraph hU hdense hcont hrat hx.1 hy hspec, fun hy ↦ hy ▸ hspec⟩

/-- `ODE.shadowFun U D w I₀` is uniformly continuous on `ODE.shadowDom U D w I₀`. -/
theorem uniformContinuousOn_shadowFun {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {w : Germ U.toFilter (ℝ → ℝ)} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ))) :
    UniformContinuousOn (shadowFun U D w I₀) (shadowDom U D w I₀) := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := (isSContinuous_iff_uniform hU).mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun x₁ hx₁ x₂ hx₂ hx₁₂ ↦ ?_⟩
  rw [Real.dist_eq] at hx₁₂ ⊢
  obtain ⟨α₁, hα₁D, hα₁x, hw₁⟩ := (mem_shadowGraph_iff hU hdense hcont hrat hx₁.1 _).mp
    ((mem_shadowGraph_iff_shadowFun hU hdense hcont hrat hx₁ _).mpr rfl)
  obtain ⟨α₂, hα₂D, hα₂x, hw₂⟩ := (mem_shadowGraph_iff hU hdense hcont hrat hx₂.1 _).mp
    ((mem_shadowGraph_iff_shadowFun hU hdense hcont hrat hx₂ _).mpr rfl)
  have hw_lt : |U.internalApp w α₁ - U.internalApp w α₂| < ((ε / 2 : ℝ) : Germ U.toFilter ℝ) := by
    rw [← germ_map_norm_real]
    exact hunif α₁ α₂ hα₁D hα₂D (abs_germ_sub_lt_of_infinitesimallyClose hδ hα₁x hα₂x hx₁₂)
  have hw₁_lt : |(shadowFun U D w I₀ x₁ : Germ U.toFilter ℝ) - U.internalApp w α₁| <
      ((ε / 4 : ℝ) : Germ U.toFilter ℝ) := by
    simpa [abs_sub_comm] using
      (PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt U).mp hw₁ (ε / 4) (by positivity)
  have hw₂_lt : |U.internalApp w α₂ - (shadowFun U D w I₀ x₂ : Germ U.toFilter ℝ)| <
      ((ε / 4 : ℝ) : Germ U.toFilter ℝ) := by
    simpa using
      (PaperLib.Ultrafilter.infinitesimallyClose_const_real_iff_lt U).mp hw₂ (ε / 4) (by positivity)
  refine Germ.const_lt_iff.mp (by
    rw [← germ_const_abs_sub]
    simpa [show ε / 4 + ε / 2 + ε / 4 = ε by ring] using
      abs_germ_sub_lt_of_tri hw₁_lt hw_lt hw₂_lt)

end ShadowGraphScalar

section ShadowGraphVector

/-- Rational domain of the $\mathbb{R}^n$-valued shadow construction. -/
def shadowRatDomVec {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    {n : ℕ} (w : Germ U.toFilter (ℝ → (Fin n → ℝ))) : Set ℚ :=
  {q : ℚ | ∀ j : Fin n, q ∈ shadowRatDom U D (w.map fun f x ↦ f x j)}

/-- Definitional equality for `ODE.shadowRatDomVec`. -/
lemma shadowRatDomVec_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    {n : ℕ} (w : Germ U.toFilter (ℝ → (Fin n → ℝ))) :
    shadowRatDomVec U D w =
      {q : ℚ | ∀ j : Fin n, q ∈ shadowRatDom U D (w.map fun f x ↦ f x j)} := rfl

/-- Componentwise rational shadow value in $\mathbb{R}^n$ at $q \in \mathbb{Q}$. -/
noncomputable def shadowRatValVec {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    {n : ℕ} (w : Germ U.toFilter (ℝ → (Fin n → ℝ))) (q : ℚ) : Fin n → ℝ :=
  fun j ↦ shadowRatVal U D (w.map fun f x ↦ f x j) q

/-- Definitional equality for `ODE.shadowRatValVec`. -/
lemma shadowRatValVec_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    {n : ℕ} (w : Germ U.toFilter (ℝ → (Fin n → ℝ))) (q : ℚ) :
    shadowRatValVec U D w q = fun j ↦ shadowRatVal U D (w.map fun f x ↦ f x j) q := rfl

/-- The $\mathbb{R}^n$-valued shadow graph $W \subseteq \mathbb{R} \times \mathbb{R}^n$. -/
noncomputable def shadowGraphVec {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    {n : ℕ} (w : Germ U.toFilter (ℝ → (Fin n → ℝ))) (I₀ : Set ℝ) :
    Set (ℝ × (Fin n → ℝ)) :=
  closure {p : ℝ × (Fin n → ℝ) | ∃ q : ℚ, q ∈ shadowRatDomVec U D w ∧ (q : ℝ) ∈ I₀ ∧
    p = ((q : ℝ), shadowRatValVec U D w q)}

/-- Definitional equality for `ODE.shadowGraphVec`. -/
lemma shadowGraphVec_def {I : Type*} (U : Ultrafilter I) (D : Ultrafilter.InternalSet U ℝ)
    {n : ℕ} (w : Germ U.toFilter (ℝ → (Fin n → ℝ))) (I₀ : Set ℝ) :
    shadowGraphVec U D w I₀ = closure {p : ℝ × (Fin n → ℝ) |
      ∃ q : ℚ, q ∈ shadowRatDomVec U D w ∧ (q : ℝ) ∈ I₀ ∧
        p = ((q : ℝ), shadowRatValVec U D w q)} := rfl

/-- Over the empty set $\emptyset$, `ODE.shadowGraphVec` is empty. -/
@[simp] theorem shadowGraphVec_empty {I : Type*} (U : Ultrafilter I)
    (D : Ultrafilter.InternalSet U ℝ) {n : ℕ} (w : Germ U.toFilter (ℝ → (Fin n → ℝ))) :
    shadowGraphVec U D w ∅ = ∅ := by simp [shadowGraphVec]

/-- Rational domain characterization for `Fin n → ℝ`-valued internal functions. -/
theorem mem_shadowRatDomVec_iff {I : Type*} {U : Ultrafilter I} {D : Ultrafilter.InternalSet U ℝ}
    {n : ℕ} {w : Germ U.toFilter (ℝ → (Fin n → ℝ))} {I₀ : Set ℝ}
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    {q : ℚ} (hq : (q : ℝ) ∈ I₀) :
    q ∈ shadowRatDomVec U D w ↔ ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
      U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ) ∧
      ∀ j : Fin n, (U.internalApp w α).map (fun v ↦ v j) ∈ U.nearstandard ℝ := by
  have hmap_eq : ∀ (j : Fin n) (γ : Germ U.toFilter ℝ),
      U.internalApp (w.map fun f x ↦ f x j) γ = (U.internalApp w γ).map (fun v ↦ v j) :=
    fun j γ ↦ Germ.inductionOn₂ w γ fun _ _ ↦ rfl
  constructor
  · intro hq_dom; obtain ⟨α, hαD, hαq⟩ := hdense (q : ℝ) hq
    refine ⟨α, hαD, hαq, fun j ↦ ?_⟩
    obtain ⟨β, hβD, hβq, hwβ⟩ := (mem_shadowRatDom_iff hdense (hcont.proj j) hq).mp (hq_dom j)
    have hαβ := infinitesimallyClose_sub_zero_of_infinitesimallyClose
      (PaperLib.Ultrafilter.InfinitesimallyClose.trans hαq
        (Ultrafilter.infinitesimallyClose_symm U hβq))
    rw [← hmap_eq j α]
    exact (mem_nearstandard_real_of_infinitesimallyClose_sub
      (infinitesimallyClose_sub_zero_symm (hcont.proj j α β hαD hβD hαβ)) hwβ).1
  · rintro ⟨α, hαD, hαq, hwα⟩ j
    exact (mem_shadowRatDom_iff hdense (hcont.proj j) hq).mpr
      ⟨α, hαD, hαq, (hmap_eq j α).symm ▸ hwα j⟩

/-- Componentwise standard-part formula for `ODE.shadowRatValVec`. -/
theorem shadowRatValVec_eq_st {I : Type*} {U : Ultrafilter I} {D : Ultrafilter.InternalSet U ℝ}
    {n : ℕ} {w : Germ U.toFilter (ℝ → (Fin n → ℝ))} (hcont : IsSContinuous U D w)
    {q : ℚ} {α : Germ U.toFilter ℝ} (hαD : U.InternalMem α D)
    (hαq : U.InfinitesimallyClose α ((q : ℝ) : Germ U.toFilter ℝ))
    (hwα : ∀ j : Fin n, (U.internalApp w α).map (fun v ↦ v j) ∈ U.nearstandard ℝ) (j : Fin n) :
    shadowRatValVec U D w q j = U.st ((U.internalApp w α).map fun v ↦ v j) := by
  have hmap_eq : U.internalApp (w.map fun f x ↦ f x j) α =
      (U.internalApp w α).map (fun v ↦ v j) := Germ.inductionOn₂ w α fun _ _ ↦ rfl
  change shadowRatVal U D (w.map fun f x ↦ f x j) q = _
  rw [shadowRatVal_eq_st (hcont.proj j) hαD hαq (hmap_eq ▸ hwα j), hmap_eq]

/-- Characterization of the $\mathbb{R}^n$-valued shadow graph (`Section 4` of Hrbacek–Katz). -/
theorem mem_shadowGraphVec_iff {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {n : ℕ} {w : Germ U.toFilter (ℝ → (Fin n → ℝ))}
    {I₀ : Set ℝ} (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)))
    {x : ℝ} (hx : x ∈ I₀) (y : Fin n → ℝ) :
    (x, y) ∈ shadowGraphVec U D w I₀ ↔
      ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
        U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
        ∀ j : Fin n, U.InfinitesimallyClose ((U.internalApp w α).map fun v ↦ v j)
          (y j : Germ U.toFilter ℝ) := by
  have hpi : ∀ z : Germ U.toFilter (Fin n → ℝ),
      (∀ j : Fin n, U.InfinitesimallyClose (z.map fun v ↦ v j) (y j : Germ U.toFilter ℝ)) ↔
        U.InfinitesimallyClose z (y : Germ U.toFilter (Fin n → ℝ)) :=
    fun z ↦ (infinitesimallyClose_pi_const_iff U).symm
  rw [shadowGraphVec_def]
  refine (mem_closure_ratGraph_iff hU hdense hcont hrat (fun {q} hqI₀ hq_dom ↦ ?_)
    (fun {q y ε} hε hqI₀ β hβD hβq hwβ_y ↦ ?_) hx y).trans
    (exists_congr fun α ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ (hpi _).symm)
  · obtain ⟨α, hαD, hαq, hwα⟩ := (mem_shadowRatDomVec_iff hdense hcont hqI₀).mp hq_dom
    refine ⟨α, hαD, hαq, (infinitesimallyClose_pi_const_iff U).mpr fun j ↦ ?_⟩
    rw [shadowRatValVec_eq_st hcont hαD hαq hwα j]
    exact (PaperLib.Ultrafilter.infinitesimallyClose_st_iff U).mpr (hwα j)
  · have hns_dist : ∀ j : Fin n, (U.internalApp w β).map (fun v ↦ v j) ∈ U.nearstandard ℝ ∧
        |y j - U.st ((U.internalApp w β).map fun v ↦ v j)| < ε := fun j ↦ by
      refine nearstandard_real_and_st_dist_lt ?_
      revert hwβ_y; refine Germ.inductionOn₂ w β fun fw fβ hlt ↦ germ_coe_lt_const.mpr ?_
      exact (germ_coe_lt_const.mp hlt).mono fun i hi ↦
        ((pi_norm_lt_iff (by positivity : 0 < 3 * ε / 4)).mp hi) j
    refine ⟨(mem_shadowRatDomVec_iff hdense hcont hqI₀).mpr ⟨β, hβD, hβq, fun j ↦ (hns_dist j).1⟩,
      (dist_pi_lt_iff hε).mpr fun j ↦ ?_⟩
    rw [shadowRatValVec_eq_st hcont hβD hβq (fun j ↦ (hns_dist j).1) j, Real.dist_eq]
    exact (hns_dist j).2

/-- Closed-domain version of `ODE.mem_shadowGraphVec_iff` when $I_0$ is closed and
$D \subseteq {}^*I_0$. -/
theorem mem_shadowGraphVec_iff_of_isClosed {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {n : ℕ} {w : Germ U.toFilter (ℝ → (Fin n → ℝ))}
    {I₀ : Set ℝ} (hclosed : IsClosed I₀)
    (hDI : ∀ α : Germ U.toFilter ℝ, U.InternalMem α D → α ∈ U.starSet I₀)
    (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ))) (x : ℝ) (y : Fin n → ℝ) :
    (x, y) ∈ shadowGraphVec U D w I₀ ↔
      ∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
        U.InfinitesimallyClose α (x : Germ U.toFilter ℝ) ∧
        ∀ j : Fin n, U.InfinitesimallyClose ((U.internalApp w α).map fun v ↦ v j)
          (y j : Germ U.toFilter ℝ) := by
  have hpi : ∀ α : Germ U.toFilter ℝ,
      (∀ j : Fin n, U.InfinitesimallyClose ((U.internalApp w α).map fun v ↦ v j)
        (y j : Germ U.toFilter ℝ)) ↔
        U.InfinitesimallyClose (U.internalApp w α) (y : Germ U.toFilter (Fin n → ℝ)) :=
    fun α ↦ (infinitesimallyClose_pi_const_iff U).symm
  refine (mem_closure_ratGraph_iff_of_isClosed hclosed hDI fun hx ↦
    (mem_shadowGraphVec_iff hU hdense hcont hrat hx y).trans
      (exists_congr fun α ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ hpi α)).trans
    (exists_congr fun α ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ (hpi α).symm)

/-- Single-valuedness of `ODE.shadowGraphVec` on $I_0$. -/
theorem eq_of_mem_shadowGraphVec {U : Ultrafilter ℕ} (hU : U.toFilter ≤ Filter.cofinite)
    {D : Ultrafilter.InternalSet U ℝ} {n : ℕ} {w : Germ U.toFilter (ℝ → (Fin n → ℝ))}
    {I₀ : Set ℝ} (hdense : IsDenselyDefined U D I₀) (hcont : IsSContinuous U D w)
    (hrat : I₀ ⊆ closure (I₀ ∩ Set.range ((↑) : ℚ → ℝ)))
    {x : ℝ} {y₁ y₂ : Fin n → ℝ} (hx : x ∈ I₀)
    (hy₁ : (x, y₁) ∈ shadowGraphVec U D w I₀) (hy₂ : (x, y₂) ∈ shadowGraphVec U D w I₀) :
    y₁ = y₂ := by
  obtain ⟨α₁, hα₁D, hα₁x, hw₁⟩ := (mem_shadowGraphVec_iff hU hdense hcont hrat hx y₁).mp hy₁
  obtain ⟨α₂, hα₂D, hα₂x, hw₂⟩ := (mem_shadowGraphVec_iff hU hdense hcont hrat hx y₂).mp hy₂
  exact eq_of_sContinuous_witnesses hcont hα₁D hα₁x ((infinitesimallyClose_pi_const_iff U).mpr hw₁)
    hα₂D hα₂x ((infinitesimallyClose_pi_const_iff U).mpr hw₂)

end ShadowGraphVector

section NonVacuityAndSharpnessWitnesses

/-- Any standard subset $I_0 \subseteq \mathbb{R}$ has densely defined internal extension
${}^*I_0$ on $I_0$. -/
theorem isDenselyDefined_starSet {I : Type*} (U : Ultrafilter I) (I₀ : Set ℝ) :
    IsDenselyDefined U (I₀ : Ultrafilter.InternalSet U ℝ) I₀ := fun x hx ↦
  ⟨(x : Germ U.toFilter ℝ), Ultrafilter.const_internalMem_const_iff.mpr hx,
    Ultrafilter.infinitesimallyClose_const U x⟩

private lemma isSContinuous_of_lipschitzOn_Icc {I : Type*} (U : Ultrafilter I)
    {E : Type*} [NormedAddCommGroup E] {a b K : ℝ} (hK : 0 < K) {f : ℝ → E}
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖f x - f y‖ ≤ K * |x - y|) :
    IsSContinuous U ((Set.Icc a b : Set ℝ) : Ultrafilter.InternalSet U ℝ)
      (f : Germ U.toFilter (ℝ → E)) := fun α β hα hβ hαβ ↦ by
  rw [infinitesimallyClose_zero_normed_iff_lt]; intro ε hε
  have hlt := infinitesimallyClose_zero_real_iff_lt.mp hαβ (ε / K) (by positivity)
  revert hα hβ hlt; refine Germ.inductionOn₂ α β (fun fα fβ hα hβ hlt ↦ germ_coe_lt_const.mpr ?_)
  exact (((Ultrafilter.internalMem_coe.mp hα).and (U.internalMem_coe.mp hβ)).and
    (germ_coe_lt_const.mp hlt)).mono fun n ⟨⟨h1, h2⟩, h3⟩ ↦
      (hlip _ h1 _ h2).trans_lt (by rw [← lt_div_iff₀' hK]; exact h3)

private lemma internalMem_starSet_Icc_zero_one (α : Germ (hyperfilter ℕ).toFilter ℝ)
    (hα : (hyperfilter ℕ).InternalMem α
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)) :
    α ∈ (hyperfilter ℕ).starSet (Set.Icc 0 1) := by
  rwa [← Ultrafilter.InternalSet.toSet_const, Ultrafilter.InternalSet.mem_toSet_iff]

private lemma mem_closure_ratGraph_Icc_zero_one_of_continuous {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) {ratDom : Set ℚ} {ratVal : ℚ → E}
    (hiff : ∀ x y, (x, y) ∈ closure {p : ℝ × E | ∃ q : ℚ, q ∈ ratDom ∧
        (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ p = ((q : ℝ), ratVal q)} ↔
      ∃ α : Germ (hyperfilter ℕ).toFilter ℝ, (hyperfilter ℕ).InternalMem α
          ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ) ∧
        (hyperfilter ℕ).InfinitesimallyClose α (x : Germ (hyperfilter ℕ).toFilter ℝ) ∧
        (hyperfilter ℕ).InfinitesimallyClose
          ((hyperfilter ℕ).internalApp (f : Germ (hyperfilter ℕ).toFilter (ℝ → E)) α)
          (y : Germ (hyperfilter ℕ).toFilter E)) :
    closure {p : ℝ × E | ∃ q : ℚ, q ∈ ratDom ∧ (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        p = ((q : ℝ), ratVal q)} = {p : ℝ × E | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = f p.1} := by
  ext ⟨x, y⟩; rw [hiff x y]; constructor
  · rintro ⟨α, hαD, hαx, hwαy⟩
    have hm := (Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet (hyperfilter ℕ)).mp hαx
    exact ⟨isClosed_Icc.forall_starSet_inter_monadSet_nonempty (hyperfilter ℕ) x
        ⟨α, internalMem_starSet_Icc_zero_one α hαD, hm⟩,
      Ultrafilter.eq_of_mem_monadSet (hyperfilter ℕ)
        ((Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet (hyperfilter ℕ)).mp hwαy)
        (by rw [Ultrafilter.internalApp_const_left]
            exact hf.continuousAt.map_mem_monadSet (hyperfilter ℕ) hm)⟩
  · rintro ⟨hx, hy⟩; dsimp only at hx hy
    refine ⟨(x : Germ (hyperfilter ℕ).toFilter ℝ), Ultrafilter.const_internalMem_const_iff.mpr hx,
      Ultrafilter.infinitesimallyClose_const _ x, ?_⟩
    rw [Ultrafilter.internalApp_const, hy]; exact Ultrafilter.infinitesimallyClose_const _ (f x)

/-- Positive nonstandard Riemann sum witness: $\mathrm{st}(S_{\mathrm{R}}(x \mapsto x^2, 0, 1,
[1/(n+1)]_{\mathcal{U}})) = 1/3$. -/
theorem st_hyperRiemannSum_sq_zero_one :
    (hyperfilter ℕ).st
      (hyperRiemannSum (hyperfilter ℕ) (fun x : ℝ ↦ x ^ 2) 0 1
        ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) : Germ (hyperfilter ℕ).toFilter ℝ)) = 1 / 3 := by
  have hpos : (0 : Germ (hyperfilter ℕ).toFilter ℝ) <
      ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) : Germ (hyperfilter ℕ).toFilter ℝ) :=
    germ_zero_lt_coe.mpr (Eventually.of_forall fun n ↦ by positivity)
  have hinf : (hyperfilter ℕ).InfinitesimallyClose
      ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) : Germ (hyperfilter ℕ).toFilter ℝ) 0 :=
    (PaperLib.Ultrafilter.infinitesimallyClose_coe_const_iff_tendsto (hyperfilter ℕ)
      (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 0).mpr (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
        (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite))
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := fun x ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have heq : (fun t : ℝ ↦ (t ^ 2 + t * x + x ^ 2) / 3) =ᶠ[𝓝[≠] x]
        slope (fun t : ℝ ↦ t ^ 3 / 3) x :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        have htx : t - x ≠ 0 := sub_ne_zero.mpr ht; rw [slope_def_field]; field_simp; ring
    have hcont : Continuous fun t : ℝ ↦ (t ^ 2 + t * x + x ^ 2) / 3 := by fun_prop
    simpa [show (x ^ 2 + x * x + x ^ 2) / 3 = x ^ 2 by ring] using
      Filter.Tendsto.congr' heq (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hint : ∫ x in (0 : ℝ)..1, x ^ 2 = (1 : ℝ) ^ 3 / 3 - (0 : ℝ) ^ 3 / 3 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (continuous_pow 2).continuousOn.intervalIntegrable
  rw [st_hyperRiemannSum_eq_integral (hyperfilter ℕ) zero_le_one (continuous_pow 2).continuousOn
    hpos hinf, hint]; norm_num

/-- S-continuity witness: $x \mapsto x^2$ is S-continuous on ${}^*[0, 1]$ over `hyperfilter ℕ`. -/
theorem isSContinuous_sq_Icc_zero_one :
    IsSContinuous (hyperfilter ℕ)
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)
      ((fun x : ℝ ↦ x ^ 2) : Germ (hyperfilter ℕ).toFilter (ℝ → ℝ)) :=
  isSContinuous_of_lipschitzOn_Icc (hyperfilter ℕ) zero_lt_two fun x hx y hy ↦ by
    rw [Real.norm_eq_abs, show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul,
      abs_of_nonneg (by linarith [hx.1, hy.1])]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)

private lemma rat_dense_Icc_zero_one :
    Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) :=
  subset_closure_inter_range_rat_of_ordConnected Set.ordConnected_Icc
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩

/-- Positive shadow-graph witness: on $I_0 = [0, 1]$ with $w(x) = x^2$ over `hyperfilter ℕ`,
`ODE.shadowGraph` recovers $\{(x, x^2) \mid x \in [0, 1]\}$. -/
theorem shadowGraph_sq_Icc_zero_one :
    shadowGraph (hyperfilter ℕ)
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)
      ((fun x : ℝ ↦ x ^ 2) : Germ (hyperfilter ℕ).toFilter (ℝ → ℝ)) (Set.Icc (0 : ℝ) 1) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = p.1 ^ 2} := by
  rw [shadowGraph_def]
  exact mem_closure_ratGraph_Icc_zero_one_of_continuous (continuous_pow 2) fun x y ↦
    mem_shadowGraph_iff_of_isClosed hyperfilter_le_cofinite isClosed_Icc
      internalMem_starSet_Icc_zero_one (isDenselyDefined_starSet (hyperfilter ℕ) (Set.Icc 0 1))
      isSContinuous_sq_Icc_zero_one rat_dense_Icc_zero_one x y

/-- Positive vector shadow-graph witness: on $I_0 = [0, 1]$ with $w(x) = (x, x^2)$ over
`hyperfilter ℕ`, `ODE.shadowGraphVec` recovers $\{(x, ![x, x^2]) \mid x \in [0, 1]\}$. -/
theorem shadowGraphVec_pair_Icc_zero_one :
    shadowGraphVec (hyperfilter ℕ)
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)
      ((fun x : ℝ ↦ ![x, x ^ 2]) : Germ (hyperfilter ℕ).toFilter (ℝ → (Fin 2 → ℝ)))
      (Set.Icc (0 : ℝ) 1) =
      {p : ℝ × (Fin 2 → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = ![p.1, p.1 ^ 2]} := by
  have hcont : IsSContinuous (hyperfilter ℕ)
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)
      ((fun x : ℝ ↦ ![x, x ^ 2]) : Germ (hyperfilter ℕ).toFilter (ℝ → (Fin 2 → ℝ))) :=
    isSContinuous_of_lipschitzOn_Icc (hyperfilter ℕ) zero_lt_two fun x hx y hy ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; fin_cases j
      · simpa using le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)
      · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs]
        rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul,
          abs_of_nonneg (by linarith [hx.1, hy.1])]
        exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)
  rw [shadowGraphVec_def]
  exact mem_closure_ratGraph_Icc_zero_one_of_continuous
    (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_id; exact continuous_pow 2])
    fun x y ↦ (mem_shadowGraphVec_iff_of_isClosed hyperfilter_le_cofinite isClosed_Icc
      internalMem_starSet_Icc_zero_one (isDenselyDefined_starSet (hyperfilter ℕ) (Set.Icc 0 1))
      hcont rat_dense_Icc_zero_one x y).trans
        (exists_congr fun α ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          (infinitesimallyClose_pi_const_iff (hyperfilter ℕ)).symm)

/-- Negative S-continuity witness: $x \mapsto x^2$ is not uniformly S-continuous on
${}^*\mathbb{R}$. -/
theorem not_isSContinuous_sq_univ :
    ¬ IsSContinuous (hyperfilter ℕ) (⊤ : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)
      ((fun x : ℝ ↦ x ^ 2) : Germ (hyperfilter ℕ).toFilter (ℝ → ℝ)) := by
  intro hcont; let U := hyperfilter ℕ
  let α : Germ U.toFilter ℝ := ((fun n : ℕ ↦ (n : ℝ)) : Germ U.toFilter ℝ)
  let β : Germ U.toFilter ℝ := ((fun n : ℕ ↦ (n : ℝ) + 1 / ((n : ℝ) + 1)) : Germ U.toFilter ℝ)
  have hlarge : ∀ N : ℕ, ∀ᶠ n : ℕ in U.toFilter, N ≤ n := fun N ↦
    (eventually_atTop.mpr ⟨N, fun _ h ↦ h⟩).filter_mono
      (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
  have hαβ : U.InfinitesimallyClose (α - β) 0 := by
    rw [infinitesimallyClose_zero_real_iff_lt]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact germ_coe_lt_const.mpr ((hlarge N).mono fun n hn ↦ by
      change |(n : ℝ) - ((n : ℝ) + 1 / ((n : ℝ) + 1))| < ε
      rw [show (n : ℝ) - ((n : ℝ) + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring,
        abs_neg, abs_of_pos (by positivity)]
      exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hN)
  have hlt1 := (infinitesimallyClose_zero_normed_iff_lt U).mp
    (hcont α β (Ultrafilter.internalMem_top α) (Ultrafilter.internalMem_top β) hαβ) 1 zero_lt_one
  obtain ⟨n, hn2, hlt⟩ := ((hlarge 2).and (germ_coe_lt_const.mp hlt1)).exists
  change ‖(n : ℝ) ^ 2 - ((n : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2‖ < 1 at hlt
  rw [Real.norm_eq_abs, show (n : ℝ) ^ 2 - ((n : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2 =
      -(2 * (n : ℝ) / ((n : ℝ) + 1) + (1 / ((n : ℝ) + 1)) ^ 2) by ring, abs_neg,
    abs_of_pos (by positivity)] at hlt
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hfrac : 4 / 3 ≤ 2 * (n : ℝ) / ((n : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith [show (0 : ℝ) ≤ (1 / ((n : ℝ) + 1)) ^ 2 by positivity]

/-- Sharpness witness for rational density: $\{\sqrt{2}\} \cap \mathbb{Q} = \emptyset$. -/
theorem singleton_sqrt_two_inter_rat_eq_empty :
    ({Real.sqrt 2} : Set ℝ) ∩ Set.range ((↑) : ℚ → ℝ) = ∅ := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_range,
    Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  rintro rfl q hq; exact irrational_sqrt_two ⟨q, hq⟩

/-- Sharpness witness showing rational density in $I_0$ cannot be omitted in
`ODE.mem_shadowGraph_iff`: on $I_0 = \{\sqrt{2}\}$, $w = \mathrm{id}$ is densely defined and
S-continuous on ${}^*I_0$ with $(\sqrt{2}, \sqrt{2})$ witnessed by ${}^*\sqrt{2}$, yet
`ODE.shadowGraph` is empty. -/
theorem exists_not_mem_shadowGraph_singleton_sqrt_two :
    let U := hyperfilter ℕ
    let D : Ultrafilter.InternalSet U ℝ := ({Real.sqrt 2} : Set ℝ)
    let w : Germ U.toFilter (ℝ → ℝ) := (id : ℝ → ℝ)
    IsDenselyDefined U D {Real.sqrt 2} ∧ IsSContinuous U D w ∧
    (∃ α : Germ U.toFilter ℝ, U.InternalMem α D ∧
      U.InfinitesimallyClose α (Real.sqrt 2 : Germ U.toFilter ℝ) ∧
      U.InfinitesimallyClose (U.internalApp w α) (Real.sqrt 2 : Germ U.toFilter ℝ)) ∧
    (Real.sqrt 2, Real.sqrt 2) ∉ shadowGraph U D w {Real.sqrt 2} := by
  refine ⟨isDenselyDefined_starSet (hyperfilter ℕ) {Real.sqrt 2},
    fun α β _ _ hαβ ↦ by simpa [Ultrafilter.internalApp_const_left] using hαβ,
    ⟨(Real.sqrt 2 : Germ (hyperfilter ℕ).toFilter ℝ),
      Ultrafilter.const_internalMem_const_iff.mpr rfl,
      Ultrafilter.infinitesimallyClose_const _ _, by
        rw [Ultrafilter.internalApp_const]; exact Ultrafilter.infinitesimallyClose_const _ _⟩, ?_⟩
  have hemp : {p : ℝ × ℝ | ∃ q : ℚ, q ∈ shadowRatDom (hyperfilter ℕ)
      (({Real.sqrt 2} : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)
      ((id : ℝ → ℝ) : Germ (hyperfilter ℕ).toFilter (ℝ → ℝ)) ∧ (q : ℝ) ∈ ({Real.sqrt 2} : Set ℝ) ∧
      p = ((q : ℝ), shadowRatVal (hyperfilter ℕ)
        (({Real.sqrt 2} : Set ℝ) : Ultrafilter.InternalSet (hyperfilter ℕ) ℝ)
        ((id : ℝ → ℝ) : Germ (hyperfilter ℕ).toFilter (ℝ → ℝ)) q)} = ∅ := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro q _ hq _
    exact (singleton_sqrt_two_inter_rat_eq_empty.subset ⟨hq, q, rfl⟩).elim
  rw [shadowGraph_def, hemp, closure_empty]; exact Set.notMem_empty _

end NonVacuityAndSharpnessWitnesses

end ODE
