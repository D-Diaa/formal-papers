module

public import PaperLib.Analysis.Calculus.MonotoneFraction.ExtendedIntegral

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Convex Primitives, Gromov's Monotonicity Theorem, and L'Hôpital's Monotonicity Rule

Building on the extended-real interval calculus in
`PaperLib.Analysis.Calculus.MonotoneFraction.ExtendedIntegral`, this module proves:

1. Convexity and concavity of primitives `y ↦ ∫ s in y₀..y, φ s` of locally integrable functions
   that are monotone or antitone outside a Lebesgue-null set;
2. Gromov's monotonicity theorem for ratios of extended-real and real interval integrals under
   almost-everywhere constant strict sign of the denominator integrand;
3. L'Hôpital's monotonicity rule on extended-real and real intervals via differential calculus
   (Darboux's theorem, inverse-function differentiation of `f ∘ g⁻¹`, and convexity of secant
   slopes);
4. Concrete intended-domain witnesses on `[0, ⊤]` and sharpness counterexamples demonstrating the
   necessity of endpoint continuity at `⊤` and constant denominator sign.

## Main results

* `PaperLib.MonotoneFraction.convexOn_integral_of_ae_monotoneOn`,
  `PaperLib.MonotoneFraction.strictConvexOn_integral_of_ae_strictMonoOn`,
  `PaperLib.MonotoneFraction.concaveOn_integral_of_ae_antitoneOn`,
  `PaperLib.MonotoneFraction.strictConcaveOn_integral_of_ae_strictAntiOn`:
  convexity and concavity of primitives of almost-everywhere monotone or antitone functions.
* `PaperLib.MonotoneFraction.gromov_monotoneOn_ereal`,
  `PaperLib.MonotoneFraction.gromov_strictMonoOn_ereal`,
  `PaperLib.MonotoneFraction.gromov_antitoneOn_ereal`,
  `PaperLib.MonotoneFraction.gromov_strictAntiOn_ereal`:
  Gromov's monotonicity theorem on order-connected `I ⊆ EReal`.
* `PaperLib.MonotoneFraction.gromov_monotoneOn`,
  `PaperLib.MonotoneFraction.gromov_strictMonoOn`,
  `PaperLib.MonotoneFraction.gromov_antitoneOn`,
  `PaperLib.MonotoneFraction.gromov_strictAntiOn`:
  real-interval specializations of Gromov's monotonicity theorem.
* `PaperLib.MonotoneFraction.lhopital_deriv_neg_or_pos_ereal`,
  `PaperLib.MonotoneFraction.lhopital_sub_ne_zero_ereal`:
  Darboux constant-sign and nonvanishing-denominator lemmas on `EReal`.
* `PaperLib.MonotoneFraction.lhopital_monotoneOn_ereal`,
  `PaperLib.MonotoneFraction.lhopital_strictMonoOn_ereal`,
  `PaperLib.MonotoneFraction.lhopital_antitoneOn_ereal`,
  `PaperLib.MonotoneFraction.lhopital_strictAntiOn_ereal`:
  L'Hôpital's monotonicity rule on order-connected `I ⊆ EReal`.
* `PaperLib.MonotoneFraction.lhopital_monotoneOn`,
  `PaperLib.MonotoneFraction.lhopital_strictMonoOn`,
  `PaperLib.MonotoneFraction.lhopital_antitoneOn`,
  `PaperLib.MonotoneFraction.lhopital_strictAntiOn`:
  real-interval specializations of L'Hôpital's monotonicity rule.
* `PaperLib.MonotoneFraction.not_monotoneOn_lhopital_ereal_without_continuousOn_top`,
  `PaperLib.MonotoneFraction.not_monotoneOn_gromov_without_ae_sign`:
  hypothesis-sharpness counterexamples.

## References

* J. Cheeger, M. Gromov, and M. Taylor, *Finite propagation speed, kernel estimates for functions
  of the Laplace operator, and the geometry of complete Riemannian manifolds*, J. Differential
  Geom. 17 (1982), no. 1, 15–53, doi:10.4310/jdg/1214436699.
* I. Pinelis, *L'Hospital Rules for Monotonicity and the Wilker–Anglesio Inequality*,
  Amer. Math. Monthly 111 (2004), no. 10, 905–909, doi:10.1080/00029890.2004.11920156.
* G. D. Anderson, M. K. Vamanamurthy, and M. Vuorinen, *Monotonicity Rules in Calculus*,
  Amer. Math. Monthly 113 (2006), no. 9, 805–816, doi:10.1080/00029890.2006.11920367.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2018,
  doi:10.1007/978-3-319-78337-6.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, doi:10.1007/978-3-540-34514-5.
-/

public section

open Filter MeasureTheory Set Topology
open PaperLib PaperLib.MeasureTheory PaperLib.EReal

namespace PaperLib.MonotoneFraction

/-! ### 1. Convexity of primitives of almost-everywhere monotone functions -/

section ConvexPrimitive

private lemma setIntegral_Ioo_const_real {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Set.Ioo a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

/-- If `φ : ℝ → ℝ` is locally integrable on a convex set `I ⊆ ℝ` and monotone outside a
Lebesgue-null set `N`, then for any `y₀ ∈ I`, its primitive `y ↦ ∫ s in y₀..y, φ s` is convex
on `I`. -/
theorem convexOn_integral_of_ae_monotoneOn {I : Set ℝ} (hI : Convex ℝ I) {y₀ : ℝ} (hy₀ : y₀ ∈ I)
    {φ : ℝ → ℝ} (hφ_int : LocallyIntegrableOn φ I)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ MonotoneOn φ (I \ N)) :
    ConvexOn ℝ I (fun y ↦ ∫ s in y₀..y, φ s) := by
  rcases hmono with ⟨N, hN, hφ_mono⟩
  refine convexOn_of_slope_mono_adjacent hI fun {x y z} hx hz hxy hyz ↦ ?_
  have hI_ord := hI.ordConnected
  have hy : y ∈ I := hI_ord.out hx hz ⟨hxy.le, hyz.le⟩
  have hint_pair : ∀ {u v : ℝ}, u ∈ I → v ∈ I → IntervalIntegrable φ volume u v := fun hu hv ↦
    (hφ_int.integrableOn_compact_subset
      (hI_ord.uIcc_subset hu hv) isCompact_uIcc).intervalIntegrable
  have hdiff₁ : (∫ s in y₀..y, φ s) - ∫ s in y₀..x, φ s = ∫ s in Set.Ioo x y, φ s := by
    rw [sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hint_pair hy₀ hx) (hint_pair hx hy)).symm,
      intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
  have hdiff₂ : (∫ s in y₀..z, φ s) - ∫ s in y₀..y, φ s = ∫ t in Set.Ioo y z, φ t := by
    rw [sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hint_pair hy₀ hy) (hint_pair hy hz)).symm,
      intervalIntegral.integral_of_le hyz.le, integral_Ioc_eq_integral_Ioo]
  rw [hdiff₁, hdiff₂, div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have hint_xy : IntegrableOn φ (Set.Ioo x y) :=
    (hφ_int.integrableOn_compact_subset (hI_ord.out hx hy) isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hint_yz : IntegrableOn φ (Set.Ioo y z) :=
    (hφ_int.integrableOn_compact_subset (hI_ord.out hy hz) isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hN_ae : ∀ᵐ u ∂volume, u ∉ N := compl_mem_ae_iff.mpr hN
  set C₂ := ∫ t in Set.Ioo y z, φ t
  have hs_ineq : ∀ s ∈ Set.Ioo x y \ N, 0 ≤ C₂ - (z - y) * φ s := by
    rintro s ⟨hs_mem, hsN⟩
    have hs_I : s ∈ I \ N := ⟨hI_ord.out hx hy (Set.Ioo_subset_Icc_self hs_mem), hsN⟩
    have hconst_yz : IntegrableOn (fun _ : ℝ ↦ φ s) (Set.Ioo y z) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hae_yz : ∀ᵐ t ∂volume.restrict (Set.Ioo y z), 0 ≤ φ t - φ s := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hN_ae] with t htN ht_mem
      have ht_I : t ∈ I \ N := ⟨hI_ord.out hy hz (Set.Ioo_subset_Icc_self ht_mem), htN⟩
      exact sub_nonneg.mpr (hφ_mono hs_I ht_I (hs_mem.2.trans ht_mem.1).le)
    have hint_diff := setIntegral_nonneg_of_ae_restrict hae_yz
    rwa [integral_sub hint_yz hconst_yz, setIntegral_Ioo_const_real hyz.le] at hint_diff
  have hae_xy : ∀ᵐ s ∂volume.restrict (Set.Ioo x y), 0 ≤ C₂ - (z - y) * φ s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hN_ae] with s hsN hs_mem
    exact hs_ineq s ⟨hs_mem, hsN⟩
  have hconst_xy : IntegrableOn (fun _ : ℝ ↦ C₂) (Set.Ioo x y) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hmain := setIntegral_nonneg_of_ae_restrict hae_xy
  rw [integral_sub hconst_xy (hint_xy.const_mul (z - y)), setIntegral_Ioo_const_real hxy.le,
    integral_const_mul] at hmain
  linarith

/-- If `φ : ℝ → ℝ` is locally integrable on a convex set `I ⊆ ℝ` and strictly monotone outside a
Lebesgue-null set `N`, then for any `y₀ ∈ I`, its primitive `y ↦ ∫ s in y₀..y, φ s` is strictly
convex on `I`. -/
theorem strictConvexOn_integral_of_ae_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I)
    {y₀ : ℝ} (hy₀ : y₀ ∈ I) {φ : ℝ → ℝ} (hφ_int : LocallyIntegrableOn φ I)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ StrictMonoOn φ (I \ N)) :
    StrictConvexOn ℝ I (fun y ↦ ∫ s in y₀..y, φ s) := by
  rcases hmono with ⟨N, hN, hφ_mono⟩
  refine strictConvexOn_of_slope_strict_mono_adjacent hI fun {x y z} hx hz hxy hyz ↦ ?_
  have hI_ord := hI.ordConnected
  have hy : y ∈ I := hI_ord.out hx hz ⟨hxy.le, hyz.le⟩
  have hint_pair : ∀ {u v : ℝ}, u ∈ I → v ∈ I → IntervalIntegrable φ volume u v := fun hu hv ↦
    (hφ_int.integrableOn_compact_subset
      (hI_ord.uIcc_subset hu hv) isCompact_uIcc).intervalIntegrable
  have hdiff₁ : (∫ s in y₀..y, φ s) - ∫ s in y₀..x, φ s = ∫ s in Set.Ioo x y, φ s := by
    rw [sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hint_pair hy₀ hx) (hint_pair hx hy)).symm,
      intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
  have hdiff₂ : (∫ s in y₀..z, φ s) - ∫ s in y₀..y, φ s = ∫ t in Set.Ioo y z, φ t := by
    rw [sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hint_pair hy₀ hy) (hint_pair hy hz)).symm,
      intervalIntegral.integral_of_le hyz.le, integral_Ioc_eq_integral_Ioo]
  rw [hdiff₁, hdiff₂, div_lt_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have hint_xy : IntegrableOn φ (Set.Ioo x y) :=
    (hφ_int.integrableOn_compact_subset (hI_ord.out hx hy) isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hint_yz : IntegrableOn φ (Set.Ioo y z) :=
    (hφ_int.integrableOn_compact_subset (hI_ord.out hy hz) isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hN_ae : ∀ᵐ u ∂volume, u ∉ N := compl_mem_ae_iff.mpr hN
  set C₂ := ∫ t in Set.Ioo y z, φ t
  have hpos_Ioo : ∀ {a b : ℝ} {ψ : ℝ → ℝ}, a < b → IntegrableOn ψ (Set.Ioo a b) →
      (∀ᵐ t ∂volume.restrict (Set.Ioo a b), 0 < ψ t) → 0 < ∫ t in Set.Ioo a b, ψ t := by
    intro a b ψ hab hψ_int hψ_pos
    have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Ioo (a : EReal) (b : EReal) = Set.Ioo a b := by
      ext t; simp
    simpa [hpre] using setIntegral_preimage_Ioo_pos (g := fun z : EReal ↦ ψ z.toReal)
      (EReal.coe_lt_coe_iff.mpr hab) (by simpa [hpre] using hψ_int) (by simpa [hpre] using hψ_pos)
  have hs_ineq : ∀ s ∈ Set.Ioo x y \ N, 0 < C₂ - (z - y) * φ s := by
    rintro s ⟨hs_mem, hsN⟩
    have hs_I : s ∈ I \ N := ⟨hI_ord.out hx hy (Set.Ioo_subset_Icc_self hs_mem), hsN⟩
    have hconst_yz : IntegrableOn (fun _ : ℝ ↦ φ s) (Set.Ioo y z) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hae_yz : ∀ᵐ t ∂volume.restrict (Set.Ioo y z), 0 < φ t - φ s := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hN_ae] with t htN ht_mem
      have ht_I : t ∈ I \ N := ⟨hI_ord.out hy hz (Set.Ioo_subset_Icc_self ht_mem), htN⟩
      exact sub_pos.mpr (hφ_mono hs_I ht_I (hs_mem.2.trans ht_mem.1))
    have hint_diff := hpos_Ioo hyz (hint_yz.sub hconst_yz) hae_yz
    simp only [Pi.sub_apply] at hint_diff
    rwa [integral_sub hint_yz hconst_yz, setIntegral_Ioo_const_real hyz.le] at hint_diff
  have hae_xy : ∀ᵐ s ∂volume.restrict (Set.Ioo x y), 0 < C₂ - (z - y) * φ s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hN_ae] with s hsN hs_mem
    exact hs_ineq s ⟨hs_mem, hsN⟩
  have hconst_xy : IntegrableOn (fun _ : ℝ ↦ C₂) (Set.Ioo x y) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hmain := hpos_Ioo hxy (hconst_xy.sub (hint_xy.const_mul (z - y))) hae_xy
  simp only [Pi.sub_apply] at hmain
  rw [integral_sub hconst_xy (hint_xy.const_mul (z - y)), setIntegral_Ioo_const_real hxy.le,
    integral_const_mul] at hmain
  linarith

/-- If `φ : ℝ → ℝ` is locally integrable on a convex set `I ⊆ ℝ` and antitone outside a
Lebesgue-null set `N`, then for any `y₀ ∈ I`, its primitive `y ↦ ∫ s in y₀..y, φ s` is concave
on `I`. -/
theorem concaveOn_integral_of_ae_antitoneOn {I : Set ℝ} (hI : Convex ℝ I) {y₀ : ℝ} (hy₀ : y₀ ∈ I)
    {φ : ℝ → ℝ} (hφ_int : LocallyIntegrableOn φ I)
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ AntitoneOn φ (I \ N)) :
    ConcaveOn ℝ I (fun y ↦ ∫ s in y₀..y, φ s) := by
  rcases hanti with ⟨N, hN, hφ_anti⟩
  rw [← neg_convexOn_iff]
  refine (convexOn_integral_of_ae_monotoneOn hI hy₀ hφ_int.neg ⟨N, hN, hφ_anti.neg⟩).congr ?_
  intro y _; simp [intervalIntegral.integral_neg]

/-- If `φ : ℝ → ℝ` is locally integrable on a convex set `I ⊆ ℝ` and strictly antitone outside a
Lebesgue-null set `N`, then for any `y₀ ∈ I`, its primitive `y ↦ ∫ s in y₀..y, φ s` is strictly
concave on `I`. -/
theorem strictConcaveOn_integral_of_ae_strictAntiOn {I : Set ℝ} (hI : Convex ℝ I)
    {y₀ : ℝ} (hy₀ : y₀ ∈ I) {φ : ℝ → ℝ} (hφ_int : LocallyIntegrableOn φ I)
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ StrictAntiOn φ (I \ N)) :
    StrictConcaveOn ℝ I (fun y ↦ ∫ s in y₀..y, φ s) := by
  rcases hanti with ⟨N, hN, hφ_anti⟩
  rw [← neg_strictConvexOn_iff]
  refine (strictConvexOn_integral_of_ae_strictMonoOn hI hy₀ hφ_int.neg
    ⟨N, hN, hφ_anti.neg⟩).congr ?_
  intro y _; simp [intervalIntegral.integral_neg]

end ConvexPrimitive

/-! ### 2. Gromov's monotonicity theorem on extended-real and real intervals -/

section GromovMonotonicity

private lemma gromov_secant_le_of_adjacent {I : Set EReal} {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} (hf_int : LocallyIntegrableOnEReal f I)
    (hg_int : LocallyIntegrableOnEReal g I)
    (hg_pos : ∀ {u v : EReal}, u ∈ I → v ∈ I → u < v → 0 < erealIntervalIntegral g u v)
    (hadj : ∀ {u v w : EReal}, u ∈ I → v ∈ I → w ∈ I → u < v → v < w →
      erealIntervalIntegral f u v / erealIntervalIntegral g u v ≤
        erealIntervalIntegral f v w / erealIntervalIntegral g v w) :
    MonotoneOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  intro x ⟨hxI, hxc⟩ y ⟨hyI, hyc⟩ hxy_le
  rcases eq_or_lt_of_le hxy_le with rfl | hxy
  · exact le_rfl
  set F := erealIntervalIntegral f c
  set G := erealIntervalIntegral g c
  have hF_diff : F x + erealIntervalIntegral f x y = F y :=
    erealIntervalIntegral_add_adjacent hf_int hc hxI hyI
  have hG_diff : G x + erealIntervalIntegral g x y = G y :=
    erealIntervalIntegral_add_adjacent hg_int hc hxI hyI
  have hGxy_pos : 0 < erealIntervalIntegral g x y := hg_pos hxI hyI hxy
  rcases lt_or_gt_of_ne (Ne.symm hxc) with hcx | hxc_lt
  · have hGx_pos : 0 < G x := hg_pos hc hxI hcx
    have hGy_pos : 0 < G y := by linarith
    have h1 := hadj hc hxI hyI hcx hxy
    rw [div_le_div_iff₀ hGx_pos hGxy_pos,
      eq_sub_of_add_eq' hF_diff, eq_sub_of_add_eq' hG_diff] at h1
    dsimp only
    rw [div_le_div_iff₀ hGx_pos hGy_pos]; linarith
  · rcases lt_or_gt_of_ne (Ne.symm hyc) with hcy | hyc_lt
    · have h1 := hadj hxI hc hyI hxc_lt hcy
      rwa [erealIntervalIntegral_swap f c x, erealIntervalIntegral_swap g c x, neg_div_neg_eq] at h1
    · have hGy_neg : 0 < -G y := by
        simpa [G, erealIntervalIntegral_swap g c y] using hg_pos hyI hc hyc_lt
      have hGx_neg : 0 < -G x := by linarith
      have h1 := hadj hxI hyI hc hxy hyc_lt
      rw [erealIntervalIntegral_swap f c y, erealIntervalIntegral_swap g c y,
        div_le_div_iff₀ hGxy_pos hGy_neg,
        eq_sub_of_add_eq' hF_diff, eq_sub_of_add_eq' hG_diff] at h1
      have h2 : (-F x) / (-G x) ≤ (-F y) / (-G y) := by
        rw [div_le_div_iff₀ hGx_neg hGy_neg]; linarith
      simpa [neg_div_neg_eq] using h2

private lemma gromov_secant_lt_of_adjacent {I : Set EReal} {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} (hf_int : LocallyIntegrableOnEReal f I)
    (hg_int : LocallyIntegrableOnEReal g I)
    (hg_pos : ∀ {u v : EReal}, u ∈ I → v ∈ I → u < v → 0 < erealIntervalIntegral g u v)
    (hadj : ∀ {u v w : EReal}, u ∈ I → v ∈ I → w ∈ I → u < v → v < w →
      erealIntervalIntegral f u v / erealIntervalIntegral g u v <
        erealIntervalIntegral f v w / erealIntervalIntegral g v w) :
    StrictMonoOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  intro x ⟨hxI, hxc⟩ y ⟨hyI, hyc⟩ hxy
  set F := erealIntervalIntegral f c
  set G := erealIntervalIntegral g c
  have hF_diff : F x + erealIntervalIntegral f x y = F y :=
    erealIntervalIntegral_add_adjacent hf_int hc hxI hyI
  have hG_diff : G x + erealIntervalIntegral g x y = G y :=
    erealIntervalIntegral_add_adjacent hg_int hc hxI hyI
  have hGxy_pos : 0 < erealIntervalIntegral g x y := hg_pos hxI hyI hxy
  rcases lt_or_gt_of_ne (Ne.symm hxc) with hcx | hxc_lt
  · have hGx_pos : 0 < G x := hg_pos hc hxI hcx
    have hGy_pos : 0 < G y := by linarith
    have h1 := hadj hc hxI hyI hcx hxy
    rw [div_lt_div_iff₀ hGx_pos hGxy_pos,
      eq_sub_of_add_eq' hF_diff, eq_sub_of_add_eq' hG_diff] at h1
    dsimp only
    rw [div_lt_div_iff₀ hGx_pos hGy_pos]; linarith
  · rcases lt_or_gt_of_ne (Ne.symm hyc) with hcy | hyc_lt
    · have h1 := hadj hxI hc hyI hxc_lt hcy
      rwa [erealIntervalIntegral_swap f c x, erealIntervalIntegral_swap g c x, neg_div_neg_eq] at h1
    · have hGy_neg : 0 < -G y := by
        simpa [G, erealIntervalIntegral_swap g c y] using hg_pos hyI hc hyc_lt
      have hGx_neg : 0 < -G x := by linarith
      have h1 := hadj hxI hyI hc hxy hyc_lt
      rw [erealIntervalIntegral_swap f c y, erealIntervalIntegral_swap g c y,
        div_lt_div_iff₀ hGxy_pos hGy_neg,
        eq_sub_of_add_eq' hF_diff, eq_sub_of_add_eq' hG_diff] at h1
      have h2 : (-F x) / (-G x) < (-F y) / (-G y) := by
        rw [div_lt_div_iff₀ hGx_neg hGy_neg]; linarith
      simpa [neg_div_neg_eq] using h2

private lemma gromov_monotoneOn_ereal_of_ae_pos {I : Set EReal} (hI : I.OrdConnected)
    {c : EReal} (hc : c ∈ I) {f g : EReal → ℝ}
    (hf_int : LocallyIntegrableOnEReal f I) (hg_int : LocallyIntegrableOnEReal g I)
    (hg_pos : ∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), 0 < g t)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧
      MonotoneOn (fun t : ℝ ↦ (f t : EReal) / (g t : EReal)) ((((↑) : ℝ → EReal) ⁻¹' I) \ N)) :
    MonotoneOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  rcases hmono with ⟨N, hN, hfg_mono⟩
  have hJ_meas : MeasurableSet (((↑) : ℝ → EReal) ⁻¹' I) :=
    (hI.preimage_mono EReal.coe_strictMono.monotone).measurableSet
  have hg_ae : ∀ᵐ (t : ℝ) ∂volume, (t : EReal) ∈ I → 0 < g (t : EReal) :=
    (ae_restrict_iff' hJ_meas).mp hg_pos
  have hN_ae : ∀ᵐ t ∂volume, t ∉ N := compl_mem_ae_iff.mpr hN
  have hg_int_pos : ∀ {u v : EReal}, u ∈ I → v ∈ I → u < v → 0 < erealIntervalIntegral g u v :=
    fun hu hv huv ↦ erealIntervalIntegral_pos_of_ae_pos hI hg_int hg_pos hu hv huv
  refine gromov_secant_le_of_adjacent hc hf_int hg_int hg_int_pos fun {u v w} hu hv hw huv hvw ↦ ?_
  have hGu : 0 < erealIntervalIntegral g u v := hg_int_pos hu hv huv
  have hGv : 0 < erealIntervalIntegral g v w := hg_int_pos hv hw hvw
  rw [erealIntervalIntegral_of_le g huv.le] at hGu
  rw [erealIntervalIntegral_of_le g hvw.le] at hGv
  rw [erealIntervalIntegral_of_le f huv.le, erealIntervalIntegral_of_le g huv.le,
    erealIntervalIntegral_of_le f hvw.le, erealIntervalIntegral_of_le g hvw.le]
  set S₁ := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo u v
  set S₂ := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo v w
  have hS₁_meas : MeasurableSet S₁ := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hS₂_meas : MeasurableSet S₂ := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hS₁_sub : S₁ ⊆ ((↑) : ℝ → EReal) ⁻¹' I :=
    Set.preimage_mono (Set.Ioo_subset_Icc_self.trans (hI.out hu hv))
  have hS₂_sub : S₂ ⊆ ((↑) : ℝ → EReal) ⁻¹' I :=
    Set.preimage_mono (Set.Ioo_subset_Icc_self.trans (hI.out hv hw))
  have hf₁ : IntegrableOn (fun s : ℝ ↦ f s) S₁ := by
    simpa [S₁, Set.uIoo_of_le huv.le] using hf_int.integrableOn_uIoo hu hv
  have hg₁ : IntegrableOn (fun s : ℝ ↦ g s) S₁ := by
    simpa [S₁, Set.uIoo_of_le huv.le] using hg_int.integrableOn_uIoo hu hv
  have hf₂ : IntegrableOn (fun t : ℝ ↦ f t) S₂ := by
    simpa [S₂, Set.uIoo_of_le hvw.le] using hf_int.integrableOn_uIoo hv hw
  have hg₂ : IntegrableOn (fun t : ℝ ↦ g t) S₂ := by
    simpa [S₂, Set.uIoo_of_le hvw.le] using hg_int.integrableOn_uIoo hv hw
  set F₂ := ∫ t in S₂, f (t : EReal)
  set G₂ := ∫ t in S₂, g (t : EReal)
  have hae₁ : ∀ᵐ (s : ℝ) ∂volume.restrict S₁, 0 ≤ F₂ * g (s : EReal) - G₂ * f (s : EReal) := by
    rw [ae_restrict_iff' hS₁_meas]
    filter_upwards [hg_ae, hN_ae] with s hs_pos hsN hs_mem
    have hsI : s ∈ (((↑) : ℝ → EReal) ⁻¹' I) \ N := ⟨hS₁_sub hs_mem, hsN⟩
    have hgs : 0 < g s := hs_pos (hS₁_sub hs_mem)
    have hae₂ : ∀ᵐ (t : ℝ) ∂volume.restrict S₂,
        0 ≤ g (s : EReal) * f (t : EReal) - f (s : EReal) * g (t : EReal) := by
      rw [ae_restrict_iff' hS₂_meas]
      filter_upwards [hg_ae, hN_ae] with t ht_pos htN ht_mem
      have htI : t ∈ (((↑) : ℝ → EReal) ⁻¹' I) \ N := ⟨hS₂_sub ht_mem, htN⟩
      have hgt : 0 < g t := ht_pos (hS₂_sub ht_mem)
      have hst : s ≤ t := EReal.coe_le_coe_iff.mp (hs_mem.2.trans ht_mem.1).le
      have hdiv : f s / g s ≤ f t / g t :=
        EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_div] using hfg_mono hsI htI hst)
      rw [div_le_div_iff₀ hgs hgt] at hdiv; linarith
    have hint₂ := setIntegral_nonneg_of_ae_restrict hae₂
    rw [integral_sub (hf₂.const_mul (g s)) (hg₂.const_mul (f s)), integral_const_mul,
      integral_const_mul] at hint₂; linarith
  have hmain := setIntegral_nonneg_of_ae_restrict hae₁
  rw [integral_sub (hg₁.const_mul F₂) (hf₁.const_mul G₂), integral_const_mul,
    integral_const_mul] at hmain
  rw [div_le_div_iff₀ hGu hGv]; linarith

private lemma gromov_strictMonoOn_ereal_of_ae_pos {I : Set EReal} (hI : I.OrdConnected)
    {c : EReal} (hc : c ∈ I) {f g : EReal → ℝ}
    (hf_int : LocallyIntegrableOnEReal f I) (hg_int : LocallyIntegrableOnEReal g I)
    (hg_pos : ∀ᵐ (t : ℝ) ∂volume.restrict (((↑) : ℝ → EReal) ⁻¹' I), 0 < g t)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧
      StrictMonoOn (fun t : ℝ ↦ (f t : EReal) / (g t : EReal)) ((((↑) : ℝ → EReal) ⁻¹' I) \ N)) :
    StrictMonoOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  rcases hmono with ⟨N, hN, hfg_mono⟩
  have hJ_meas : MeasurableSet (((↑) : ℝ → EReal) ⁻¹' I) :=
    (hI.preimage_mono EReal.coe_strictMono.monotone).measurableSet
  have hg_ae : ∀ᵐ (t : ℝ) ∂volume, (t : EReal) ∈ I → 0 < g (t : EReal) :=
    (ae_restrict_iff' hJ_meas).mp hg_pos
  have hN_ae : ∀ᵐ t ∂volume, t ∉ N := compl_mem_ae_iff.mpr hN
  have hg_int_pos : ∀ {u v : EReal}, u ∈ I → v ∈ I → u < v → 0 < erealIntervalIntegral g u v :=
    fun hu hv huv ↦ erealIntervalIntegral_pos_of_ae_pos hI hg_int hg_pos hu hv huv
  refine gromov_secant_lt_of_adjacent hc hf_int hg_int hg_int_pos fun {u v w} hu hv hw huv hvw ↦ ?_
  have hGu : 0 < erealIntervalIntegral g u v := hg_int_pos hu hv huv
  have hGv : 0 < erealIntervalIntegral g v w := hg_int_pos hv hw hvw
  rw [erealIntervalIntegral_of_le g huv.le] at hGu
  rw [erealIntervalIntegral_of_le g hvw.le] at hGv
  rw [erealIntervalIntegral_of_le f huv.le, erealIntervalIntegral_of_le g huv.le,
    erealIntervalIntegral_of_le f hvw.le, erealIntervalIntegral_of_le g hvw.le]
  set S₁ := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo u v
  set S₂ := ((↑) : ℝ → EReal) ⁻¹' Set.Ioo v w
  have hS₁_meas : MeasurableSet S₁ := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hS₂_meas : MeasurableSet S₂ := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hS₁_sub : S₁ ⊆ ((↑) : ℝ → EReal) ⁻¹' I :=
    Set.preimage_mono (Set.Ioo_subset_Icc_self.trans (hI.out hu hv))
  have hS₂_sub : S₂ ⊆ ((↑) : ℝ → EReal) ⁻¹' I :=
    Set.preimage_mono (Set.Ioo_subset_Icc_self.trans (hI.out hv hw))
  have hf₁ : IntegrableOn (fun s : ℝ ↦ f s) S₁ := by
    simpa [S₁, Set.uIoo_of_le huv.le] using hf_int.integrableOn_uIoo hu hv
  have hg₁ : IntegrableOn (fun s : ℝ ↦ g s) S₁ := by
    simpa [S₁, Set.uIoo_of_le huv.le] using hg_int.integrableOn_uIoo hu hv
  have hf₂ : IntegrableOn (fun t : ℝ ↦ f t) S₂ := by
    simpa [S₂, Set.uIoo_of_le hvw.le] using hf_int.integrableOn_uIoo hv hw
  have hg₂ : IntegrableOn (fun t : ℝ ↦ g t) S₂ := by
    simpa [S₂, Set.uIoo_of_le hvw.le] using hg_int.integrableOn_uIoo hv hw
  set F₂ := ∫ t in S₂, f (t : EReal)
  set G₂ := ∫ t in S₂, g (t : EReal)
  have hae₁ : ∀ᵐ (s : ℝ) ∂volume.restrict S₁,
      0 < (fun z : EReal ↦ F₂ * g z - G₂ * f z) s := by
    rw [ae_restrict_iff' hS₁_meas]
    filter_upwards [hg_ae, hN_ae] with s hs_pos hsN hs_mem
    have hsI : s ∈ (((↑) : ℝ → EReal) ⁻¹' I) \ N := ⟨hS₁_sub hs_mem, hsN⟩
    have hgs : 0 < g s := hs_pos (hS₁_sub hs_mem)
    have hae₂ : ∀ᵐ (t : ℝ) ∂volume.restrict S₂,
        0 < (fun z : EReal ↦ g s * f z - f s * g z) t := by
      rw [ae_restrict_iff' hS₂_meas]
      filter_upwards [hg_ae, hN_ae] with t ht_pos htN ht_mem
      have htI : t ∈ (((↑) : ℝ → EReal) ⁻¹' I) \ N := ⟨hS₂_sub ht_mem, htN⟩
      have hgt : 0 < g t := ht_pos (hS₂_sub ht_mem)
      have hst : s < t := EReal.coe_lt_coe_iff.mp (hs_mem.2.trans ht_mem.1)
      have hdiv : f s / g s < f t / g t :=
        EReal.coe_lt_coe_iff.mp (by simpa [EReal.coe_div] using hfg_mono hsI htI hst)
      rw [div_lt_div_iff₀ hgs hgt] at hdiv; linarith
    have hint₂ := setIntegral_preimage_Ioo_pos
      (g := fun z : EReal ↦ g s * f z - f s * g z) hvw
      ((hf₂.const_mul (g s)).sub (hg₂.const_mul (f s))) hae₂
    rw [integral_sub (hf₂.const_mul (g s)) (hg₂.const_mul (f s)), integral_const_mul,
      integral_const_mul] at hint₂; linarith
  have hmain := setIntegral_preimage_Ioo_pos
    (g := fun z : EReal ↦ F₂ * g z - G₂ * f z) huv
    ((hg₁.const_mul F₂).sub (hf₁.const_mul G₂)) hae₁
  rw [integral_sub (hg₁.const_mul F₂) (hf₁.const_mul G₂), integral_const_mul,
    integral_const_mul] at hmain
  rw [div_lt_div_iff₀ hGu hGv]; linarith

/-- **Gromov's monotonicity theorem on `EReal` (`MonotoneOn`)**: if `I ⊆ EReal` is order-connected,
`c ∈ I`, `f, g : EReal → ℝ` are locally integrable on `I`, `g` has almost-everywhere constant
strict sign on `I`, and `t ↦ (f t : EReal) / (g t : EReal)` is monotone outside a Lebesgue-null
set, then `x ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x` is monotone on
`I \ {c}`. -/
theorem gromov_monotoneOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} (hf_int : LocallyIntegrableOnEReal f I)
    (hg_int : LocallyIntegrableOnEReal g I) (hg_sign : AENonzeroSignOn g I)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧
      MonotoneOn (fun t : ℝ ↦ (f t : EReal) / (g t : EReal)) ((((↑) : ℝ → EReal) ⁻¹' I) \ N)) :
    MonotoneOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  rcases aeNonzeroSignOn_iff.mp hg_sign with hpos | hneg
  · exact gromov_monotoneOn_ereal_of_ae_pos hI hc hf_int hg_int hpos hmono
  · rcases hmono with ⟨N, hN, hfg_mono⟩
    have hmono' : MonotoneOn (fun t : ℝ ↦ ((-f) t : EReal) / ((-g) t : EReal))
        ((((↑) : ℝ → EReal) ⁻¹' I) \ N) :=
      hfg_mono.congr fun t _ ↦ by simp only [Pi.neg_apply, ← EReal.coe_div, neg_div_neg_eq]
    have h := gromov_monotoneOn_ereal_of_ae_pos hI hc hf_int.neg hg_int.neg
      (hneg.mono fun _ ht ↦ neg_pos.mpr ht) ⟨N, hN, hmono'⟩
    exact h.congr fun x _ ↦ by simp [neg_div_neg_eq]

/-- **Gromov's monotonicity theorem on `EReal` (`StrictMonoOn`)**. -/
theorem gromov_strictMonoOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} (hf_int : LocallyIntegrableOnEReal f I)
    (hg_int : LocallyIntegrableOnEReal g I) (hg_sign : AENonzeroSignOn g I)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧
      StrictMonoOn (fun t : ℝ ↦ (f t : EReal) / (g t : EReal)) ((((↑) : ℝ → EReal) ⁻¹' I) \ N)) :
    StrictMonoOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  rcases aeNonzeroSignOn_iff.mp hg_sign with hpos | hneg
  · exact gromov_strictMonoOn_ereal_of_ae_pos hI hc hf_int hg_int hpos hmono
  · rcases hmono with ⟨N, hN, hfg_mono⟩
    have hmono' : StrictMonoOn (fun t : ℝ ↦ ((-f) t : EReal) / ((-g) t : EReal))
        ((((↑) : ℝ → EReal) ⁻¹' I) \ N) :=
      hfg_mono.congr fun t _ ↦ by simp only [Pi.neg_apply, ← EReal.coe_div, neg_div_neg_eq]
    have h := gromov_strictMonoOn_ereal_of_ae_pos hI hc hf_int.neg hg_int.neg
      (hneg.mono fun _ ht ↦ neg_pos.mpr ht) ⟨N, hN, hmono'⟩
    exact h.congr fun x _ ↦ by simp [neg_div_neg_eq]

/-- **Gromov's monotonicity theorem on `EReal` (`AntitoneOn`)**. -/
theorem gromov_antitoneOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} (hf_int : LocallyIntegrableOnEReal f I)
    (hg_int : LocallyIntegrableOnEReal g I) (hg_sign : AENonzeroSignOn g I)
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧
      AntitoneOn (fun t : ℝ ↦ (f t : EReal) / (g t : EReal)) ((((↑) : ℝ → EReal) ⁻¹' I) \ N)) :
    AntitoneOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  rcases hanti with ⟨N, hN, hfg_anti⟩
  have hmono : MonotoneOn (fun t : ℝ ↦ ((-f) t : EReal) / (g t : EReal))
      ((((↑) : ℝ → EReal) ⁻¹' I) \ N) := fun s hs t ht hst ↦ by
    dsimp only [Pi.neg_apply]
    rw [← EReal.coe_div, ← EReal.coe_div, EReal.coe_le_coe_iff, neg_div, neg_div,
      neg_le_neg_iff, ← EReal.coe_le_coe_iff, EReal.coe_div, EReal.coe_div]
    exact hfg_anti hs ht hst
  have h := gromov_monotoneOn_ereal hI hc hf_int.neg hg_int hg_sign ⟨N, hN, hmono⟩
  intro x hx y hy hxy
  have hle := h hx hy hxy
  simpa [erealIntervalIntegral_neg, neg_div] using hle

/-- **Gromov's monotonicity theorem on `EReal` (`StrictAntiOn`)**. -/
theorem gromov_strictAntiOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} (hf_int : LocallyIntegrableOnEReal f I)
    (hg_int : LocallyIntegrableOnEReal g I) (hg_sign : AENonzeroSignOn g I)
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧
      StrictAntiOn (fun t : ℝ ↦ (f t : EReal) / (g t : EReal)) ((((↑) : ℝ → EReal) ⁻¹' I) \ N)) :
    StrictAntiOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  rcases hanti with ⟨N, hN, hfg_anti⟩
  have hmono : StrictMonoOn (fun t : ℝ ↦ ((-f) t : EReal) / (g t : EReal))
      ((((↑) : ℝ → EReal) ⁻¹' I) \ N) := fun s hs t ht hst ↦ by
    dsimp only [Pi.neg_apply]
    rw [← EReal.coe_div, ← EReal.coe_div, EReal.coe_lt_coe_iff, neg_div, neg_div,
      neg_lt_neg_iff, ← EReal.coe_lt_coe_iff, EReal.coe_div, EReal.coe_div]
    exact hfg_anti hs ht hst
  have h := gromov_strictMonoOn_ereal hI hc hf_int.neg hg_int hg_sign ⟨N, hN, hmono⟩
  intro x hx y hy hxy
  have hlt := h hx hy hxy
  simpa [erealIntervalIntegral_neg, neg_div] using hlt

private lemma ordConnected_image_coe {I : Set ℝ} (hI : I.OrdConnected) :
    (Real.toEReal '' I).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
  lift z to ℝ using ⟨ne_top_of_le_ne_top (EReal.coe_ne_top b) hzb,
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) hza⟩
  exact Set.mem_image_of_mem _ (hI.out ha hb ⟨EReal.coe_le_coe_iff.mp hza,
    EReal.coe_le_coe_iff.mp hzb⟩)

/-- **Gromov's monotonicity theorem on `ℝ` (`MonotoneOn`)**: if `I ⊆ ℝ` is convex, `c ∈ I`,
`f, g : ℝ → ℝ` are locally integrable on `I`, `g` has almost-everywhere constant strict sign on
`I`, and `t ↦ f t / g t` is monotone outside a Lebesgue-null set, then
`x ↦ (∫ t in c..x, f t) / (∫ t in c..x, g t)` is monotone on `I \ {c}`. -/
theorem gromov_monotoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g : ℝ → ℝ} (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ MonotoneOn (fun t ↦ f t / g t) (I \ N)) :
    MonotoneOn (fun x ↦ (∫ t in c..x, f t) / (∫ t in c..x, g t)) (I \ {c}) := by
  set IE := Real.toEReal '' I
  have hpre : ((↑) : ℝ → EReal) ⁻¹' IE = I :=
    Function.Injective.preimage_image EReal.coe_injective I
  let F : EReal → ℝ := fun z ↦ f z.toReal
  let G : EReal → ℝ := fun z ↦ g z.toReal
  have hF_int : LocallyIntegrableOnEReal F IE :=
    (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr (by simpa [F] using hf_int)
  have hG_int : LocallyIntegrableOnEReal G IE :=
    (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr (by simpa [G] using hg_int)
  have hG_sign : AENonzeroSignOn G IE := by
    rw [aeNonzeroSignOn_iff, hpre]; simpa [G] using hg_sign
  rcases hmono with ⟨N, hN, hfg⟩
  have hmono_E : MonotoneOn (fun t : ℝ ↦ (F t : EReal) / (G t : EReal))
      ((((↑) : ℝ → EReal) ⁻¹' IE) \ N) := by
    rw [hpre]
    intro s hs t ht hst
    simpa [F, G, ← EReal.coe_div] using EReal.coe_le_coe_iff.mpr (hfg hs ht hst)
  have h := gromov_monotoneOn_ereal (ordConnected_image_coe hI.ordConnected)
    (Set.mem_image_of_mem _ hc) hF_int hG_int hG_sign ⟨N, hN, hmono_E⟩
  intro x ⟨hxI, hxc⟩ y ⟨hyI, hyc⟩ hxy
  simpa [F, G, erealIntervalIntegral_coe_coe] using
    h ⟨Set.mem_image_of_mem _ hxI, by simpa using hxc⟩
      ⟨Set.mem_image_of_mem _ hyI, by simpa using hyc⟩ (EReal.coe_le_coe_iff.mpr hxy)

/-- **Gromov's monotonicity theorem on `ℝ` (`StrictMonoOn`)**. -/
theorem gromov_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g : ℝ → ℝ} (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ StrictMonoOn (fun t ↦ f t / g t) (I \ N)) :
    StrictMonoOn (fun x ↦ (∫ t in c..x, f t) / (∫ t in c..x, g t)) (I \ {c}) := by
  set IE := Real.toEReal '' I
  have hpre : ((↑) : ℝ → EReal) ⁻¹' IE = I :=
    Function.Injective.preimage_image EReal.coe_injective I
  let F : EReal → ℝ := fun z ↦ f z.toReal
  let G : EReal → ℝ := fun z ↦ g z.toReal
  have hF_int : LocallyIntegrableOnEReal F IE :=
    (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr (by simpa [F] using hf_int)
  have hG_int : LocallyIntegrableOnEReal G IE :=
    (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr (by simpa [G] using hg_int)
  have hG_sign : AENonzeroSignOn G IE := by
    rw [aeNonzeroSignOn_iff, hpre]; simpa [G] using hg_sign
  rcases hmono with ⟨N, hN, hfg⟩
  have hmono_E : StrictMonoOn (fun t : ℝ ↦ (F t : EReal) / (G t : EReal))
      ((((↑) : ℝ → EReal) ⁻¹' IE) \ N) := by
    rw [hpre]
    intro s hs t ht hst
    simpa [F, G, ← EReal.coe_div] using EReal.coe_lt_coe_iff.mpr (hfg hs ht hst)
  have h := gromov_strictMonoOn_ereal (ordConnected_image_coe hI.ordConnected)
    (Set.mem_image_of_mem _ hc) hF_int hG_int hG_sign ⟨N, hN, hmono_E⟩
  intro x ⟨hxI, hxc⟩ y ⟨hyI, hyc⟩ hxy
  simpa [F, G, erealIntervalIntegral_coe_coe] using
    h ⟨Set.mem_image_of_mem _ hxI, by simpa using hxc⟩
      ⟨Set.mem_image_of_mem _ hyI, by simpa using hyc⟩ (EReal.coe_lt_coe_iff.mpr hxy)

/-- **Gromov's monotonicity theorem on `ℝ` (`AntitoneOn`)**. -/
theorem gromov_antitoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g : ℝ → ℝ} (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ AntitoneOn (fun t ↦ f t / g t) (I \ N)) :
    AntitoneOn (fun x ↦ (∫ t in c..x, f t) / (∫ t in c..x, g t)) (I \ {c}) := by
  rcases hanti with ⟨N, hN, hfg⟩
  have h := gromov_monotoneOn hI hc hf_int.neg hg_int hg_sign
    ⟨N, hN, fun s hs t ht hst ↦ by
      simp only [Pi.neg_apply, neg_div, neg_le_neg_iff]; exact hfg hs ht hst⟩
  intro x hx y hy hxy
  simpa [intervalIntegral.integral_neg, neg_div] using h hx hy hxy

/-- **Gromov's monotonicity theorem on `ℝ` (`StrictAntiOn`)**. -/
theorem gromov_strictAntiOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g : ℝ → ℝ} (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ StrictAntiOn (fun t ↦ f t / g t) (I \ N)) :
    StrictAntiOn (fun x ↦ (∫ t in c..x, f t) / (∫ t in c..x, g t)) (I \ {c}) := by
  rcases hanti with ⟨N, hN, hfg⟩
  have h := gromov_strictMonoOn hI hc hf_int.neg hg_int hg_sign
    ⟨N, hN, fun s hs t ht hst ↦ by
      simp only [Pi.neg_apply, neg_div, neg_lt_neg_iff]; exact hfg hs ht hst⟩
  intro x hx y hy hxy
  simpa [intervalIntegral.integral_neg, neg_div] using h hx hy hxy

end GromovMonotonicity

/-! ### 3. L'Hôpital's monotonicity rule via differential calculus -/

section LHopitalMonotonicity

/-- By Darboux's theorem, a nowhere-vanishing derivative `g'` within `(↑) ⁻¹' I` on an
order-connected set `I ⊆ EReal` has constant strict sign on `(↑) ⁻¹' I`. -/
theorem lhopital_deriv_neg_or_pos_ereal {I : Set EReal} (hI : I.OrdConnected)
    {g : EReal → ℝ} {g' : ℝ → ℝ}
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g' x ≠ 0) :
    (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g' x < 0) ∨
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, 0 < g' x) :=
  hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne
    (hI.preimage_mono EReal.coe_strictMono.monotone).convex hg' hg'_ne

private lemma strictMonoOn_ereal_of_deriv_pos {I : Set EReal} (hI : I.OrdConnected)
    {g : EReal → ℝ} {g' : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_pos : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, 0 < g' x) :
    StrictMonoOn g I := by
  set J := ((↑) : ℝ → EReal) ⁻¹' I
  have hJ_ord : J.OrdConnected := hI.preimage_mono EReal.coe_strictMono.monotone
  have hg_real_cont : ContinuousOn (fun t : ℝ ↦ g t) J :=
    hg_cont.comp continuous_coe_real_ereal.continuousOn fun _ hx ↦ hx
  have hg_real_mono : StrictMonoOn (fun t : ℝ ↦ g t) J :=
    strictMonoOn_of_hasDerivWithinAt_pos hJ_ord.convex hg_real_cont
      (fun x hx ↦ (hg' x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ hg'_pos x (interior_subset hx))
  intro x hxI y hyI hxy
  obtain ⟨m₂, hm₂_lo, hm₂_hi⟩ := exists_between hxy
  obtain ⟨m₁, hm₁_lo, hm₁_hi⟩ := exists_between hm₂_lo
  obtain ⟨m₃, hm₃_lo, hm₃_hi⟩ := exists_between hm₂_hi
  lift m₂ to ℝ using ⟨ne_top_of_lt hm₂_hi, ne_bot_of_gt hm₂_lo⟩
  lift m₁ to ℝ using ⟨ne_top_of_lt (hm₁_hi.trans hm₂_hi), ne_bot_of_gt hm₁_lo⟩
  lift m₃ to ℝ using ⟨ne_top_of_lt hm₃_hi, ne_bot_of_gt (hm₂_lo.trans hm₃_lo)⟩
  have hm₁J : m₁ ∈ J := hI.out hxI hyI ⟨hm₁_lo.le, (hm₁_hi.trans hm₂_hi).le⟩
  have hm₃J : m₃ ∈ J := hI.out hxI hyI ⟨(hm₂_lo.trans hm₃_lo).le, hm₃_hi.le⟩
  have hmid : g m₁ < g m₃ := hg_real_mono hm₁J hm₃J (EReal.coe_lt_coe_iff.mp (hm₁_hi.trans hm₃_lo))
  have hleft : g x ≤ g m₁ := by
    induction x with
    | top => exact absurd hm₁_lo (not_lt_of_ge le_top)
    | coe a => exact (hg_real_mono hxI hm₁J (EReal.coe_lt_coe_iff.mp hm₁_lo)).le
    | bot =>
      have htend : Tendsto Real.toEReal atBot (𝓝[I] (⊥ : EReal)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨EReal.tendsto_coe_atBot, ?_⟩
        filter_upwards [eventually_le_atBot m₁] with t ht
        exact hI.out hxI hm₁J ⟨bot_le, EReal.coe_le_coe_iff.mpr ht⟩
      refine le_of_tendsto ((hg_cont ⊥ hxI).tendsto.comp htend) ?_
      filter_upwards [eventually_le_atBot m₁] with t ht
      exact hg_real_mono.monotoneOn (hI.out hxI hm₁J ⟨bot_le, EReal.coe_le_coe_iff.mpr ht⟩)
        hm₁J ht
  have hright : g m₃ ≤ g y := by
    induction y with
    | bot => exact absurd hm₃_hi (not_lt_of_ge bot_le)
    | coe b => exact (hg_real_mono hm₃J hyI (EReal.coe_lt_coe_iff.mp hm₃_hi)).le
    | top =>
      have htend : Tendsto Real.toEReal atTop (𝓝[I] (⊤ : EReal)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨EReal.tendsto_coe_atTop, ?_⟩
        filter_upwards [eventually_ge_atTop m₃] with t ht
        exact hI.out hm₃J hyI ⟨EReal.coe_le_coe_iff.mpr ht, le_top⟩
      refine ge_of_tendsto ((hg_cont ⊤ hyI).tendsto.comp htend) ?_
      filter_upwards [eventually_ge_atTop m₃] with t ht
      exact hg_real_mono.monotoneOn hm₃J
        (hI.out hm₃J hyI ⟨EReal.coe_le_coe_iff.mpr ht, le_top⟩) ht
  exact (hleft.trans_lt hmid).trans_le hright

/-- If `g : EReal → ℝ` is continuous on an order-connected set `I ⊆ EReal` and its derivative
`g'` within `(↑) ⁻¹' I` is nowhere zero, then `g x - g c ≠ 0` for all `c ∈ I` and `x ∈ I \ {c}`. -/
theorem lhopital_sub_ne_zero_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {g : EReal → ℝ} {g' : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g' x ≠ 0)
    {x : EReal} (hx : x ∈ I \ {c}) :
    g x - g c ≠ 0 := by
  rcases lhopital_deriv_neg_or_pos_ereal hI hg' hg'_ne with hneg | hpos
  · have hanti : StrictAntiOn g I := fun a ha b hb hab ↦ neg_lt_neg_iff.mp <|
      strictMonoOn_ereal_of_deriv_pos hI hg_cont.neg
        (fun t ht ↦ (hg' t ht).neg) (fun t ht ↦ neg_pos.mpr (hneg t ht)) ha hb hab
    exact sub_ne_zero.mpr (hanti.injOn.ne hx.1 hc hx.2)
  · exact sub_ne_zero.mpr
      ((strictMonoOn_ereal_of_deriv_pos hI hg_cont hg' hpos).injOn.ne hx.1 hc hx.2)

private lemma lhopital_inv_comp_ereal {I : Set EReal} (hI : I.OrdConnected)
    {f g : EReal → ℝ} {f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (f' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_pos : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, 0 < g' x) :
    StrictMonoOn g I ∧ Convex ℝ (g '' I) ∧
      ∃ (h ψ : ℝ → ℝ),
        (∀ x ∈ I, h (g x) = f x) ∧
        ContinuousOn h (g '' I) ∧
        StrictMonoOn ψ (interior (g '' I)) ∧
        ∀ y ∈ interior (g '' I),
          ψ y ∈ ((↑) : ℝ → EReal) ⁻¹' I ∧ HasDerivAt h (f' (ψ y) / g' (ψ y)) y := by
  classical
  have hg_mono : StrictMonoOn g I := strictMonoOn_ereal_of_deriv_pos hI hg_cont hg' hg'_pos
  set K : Set ℝ := g '' I
  have hK_ord : K.OrdConnected := (hI.isPreconnected.image g hg_cont).ordConnected
  let e : I ≃o K := hg_mono.orderIso g I
  have he_symm_cont : Continuous e.symm :=
    @OrderIso.continuous K I _ _ _ _
      (orderTopology_of_ordConnected (ht := hK_ord))
      (orderTopology_of_ordConnected (ht := hI)) e.symm
  let h : ℝ → ℝ := fun y ↦ if hy : y ∈ K then f (e.symm ⟨y, hy⟩) else 0
  let ψ : ℝ → ℝ := fun y ↦ if hy : y ∈ K then (e.symm ⟨y, hy⟩ : EReal).toReal else 0
  have hh_eq : ∀ x ∈ I, h (g x) = f x := by
    intro x hx
    have hgx : g x ∈ K := Set.mem_image_of_mem g hx
    have hkey : e.symm ⟨g x, hgx⟩ = ⟨x, hx⟩ := e.symm_apply_apply ⟨x, hx⟩
    simp [h, hgx, hkey]
  have hh_cont : ContinuousOn h K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuousOn_iff_continuous_domRestrict.mp hf_cont).comp he_symm_cont).congr
      fun ⟨y, hy⟩ ↦ by simp [h, hy]
  have hint_K : ∀ y ∈ interior K,
      ψ y ∈ ((↑) : ℝ → EReal) ⁻¹' I ∧ g (ψ y) = y ∧
        HasDerivAt h (f' (ψ y) / g' (ψ y)) y := by
    intro y hy_int
    have hyK : y ∈ K := interior_subset hy_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy_int
    obtain ⟨ε, hε, hball⟩ := hy_int
    rw [Real.ball_eq_Ioo] at hball
    rcases (hball ⟨by linarith, by linarith⟩ : y - ε / 2 ∈ K) with ⟨x₁, hx₁I, hx₁_eq⟩
    rcases (hball ⟨by linarith, by linarith⟩ : y + ε / 2 ∈ K) with ⟨x₂, hx₂I, hx₂_eq⟩
    obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : EReal, (e.symm ⟨y, hyK⟩ : EReal) = x₀ := ⟨_, rfl⟩
    have hx₀I : x₀ ∈ I := hx₀_def ▸ (e.symm ⟨y, hyK⟩).2
    have hgx₀ : g x₀ = y := hx₀_def ▸ congr_arg Subtype.val (e.apply_symm_apply ⟨y, hyK⟩)
    have hx₁_lt : x₁ < x₀ := by
      by_contra hge
      exact absurd (hg_mono.monotoneOn hx₀I hx₁I (le_of_not_gt hge)) (by linarith)
    have hx₀_lt : x₀ < x₂ := by
      by_contra hge
      exact absurd (hg_mono.monotoneOn hx₂I hx₀I (le_of_not_gt hge)) (by linarith)
    obtain ⟨a, ha₁, ha₂⟩ := exists_between hx₁_lt
    obtain ⟨b, hb₁, hb₂⟩ := exists_between hx₀_lt
    lift x₀ to ℝ using ⟨ne_top_of_lt hx₀_lt, ne_bot_of_gt hx₁_lt⟩
    lift a to ℝ using ⟨ne_top_of_lt (ha₂.trans hx₀_lt), ne_bot_of_gt ha₁⟩
    lift b to ℝ using ⟨ne_top_of_lt hb₂, ne_bot_of_gt (hx₁_lt.trans hb₁)⟩
    have haI : (a : EReal) ∈ I := hI.out hx₁I hx₀I ⟨ha₁.le, ha₂.le⟩
    have hbI : (b : EReal) ∈ I := hI.out hx₀I hx₂I ⟨hb₁.le, hb₂.le⟩
    have hIoo_sub : Set.Ioo a b ⊆ ((↑) : ℝ → EReal) ⁻¹' I := fun t ht ↦
      hI.out haI hbI ⟨EReal.coe_le_coe_iff.mpr ht.1.le, EReal.coe_le_coe_iff.mpr ht.2.le⟩
    have hx₀_mem_Ioo : x₀ ∈ Set.Ioo a b :=
      ⟨EReal.coe_lt_coe_iff.mp ha₂, EReal.coe_lt_coe_iff.mp hb₁⟩
    have hψy : ψ y = x₀ := by simp [ψ, hyK, hx₀_def]
    have hU_nhds : Set.Ioo (g a) (g b) ∈ 𝓝 y :=
      Ioo_mem_nhds (hgx₀ ▸ hg_mono haI hx₀I ha₂) (hgx₀ ▸ hg_mono hx₀I hbI hb₁)
    have hU_sub : Set.Ioo (g a) (g b) ⊆ K :=
      Set.Ioo_subset_Icc_self.trans (hK_ord.out (Set.mem_image_of_mem g haI)
        (Set.mem_image_of_mem g hbI))
    have hψ_local : ∀ z ∈ Set.Ioo (g a) (g b),
        ψ z ∈ Set.Ioo a b ∧ g (ψ z) = z ∧ h z = f (ψ z) := by
      intro z hz
      have hzK : z ∈ K := hU_sub hz
      obtain ⟨xz, hxz_def⟩ : ∃ xz : EReal, (e.symm ⟨z, hzK⟩ : EReal) = xz := ⟨_, rfl⟩
      have hxzI : xz ∈ I := hxz_def ▸ (e.symm ⟨z, hzK⟩).2
      have hgxz : g xz = z := hxz_def ▸ congr_arg Subtype.val (e.apply_symm_apply ⟨z, hzK⟩)
      have ha_lt_xz : (a : EReal) < xz := by
        by_contra hge
        exact absurd (hg_mono.monotoneOn hxzI haI (le_of_not_gt hge)) (by linarith [hz.1, hgxz])
      have hxz_lt_b : xz < (b : EReal) := by
        by_contra hge
        exact absurd (hg_mono.monotoneOn hbI hxzI (le_of_not_gt hge)) (by linarith [hz.2, hgxz])
      lift xz to ℝ using ⟨ne_top_of_lt hxz_lt_b, ne_bot_of_gt ha_lt_xz⟩
      have hψz_eq : ψ z = xz := by simp [ψ, hzK, hxz_def]
      exact ⟨hψz_eq ▸ ⟨EReal.coe_lt_coe_iff.mp ha_lt_xz, EReal.coe_lt_coe_iff.mp hxz_lt_b⟩,
        by rw [hψz_eq, hgxz], by simp [h, hzK, hψz_eq, hxz_def]⟩
    have hψ_mono_U : StrictMonoOn ψ (Set.Ioo (g a) (g b)) := by
      intro z₁ hz₁ z₂ hz₂ hz_lt
      obtain ⟨h₁, hg₁, _⟩ := hψ_local z₁ hz₁
      obtain ⟨h₂, hg₂, _⟩ := hψ_local z₂ hz₂
      by_contra hge
      have := hg_mono.monotoneOn (hIoo_sub h₂) (hIoo_sub h₁)
        (EReal.coe_le_coe_iff.mpr (le_of_not_gt hge))
      linarith
    have himg_nhds : ψ '' Set.Ioo (g a) (g b) ∈ 𝓝 (ψ y) := by
      refine Filter.mem_of_superset
        (hψy ▸ Ioo_mem_nhds hx₀_mem_Ioo.1 hx₀_mem_Ioo.2) fun t ht ↦ ?_
      have htI : (t : EReal) ∈ I := hIoo_sub ht
      have hgt_U : g t ∈ Set.Ioo (g a) (g b) :=
        ⟨hg_mono haI htI (EReal.coe_lt_coe_iff.mpr ht.1),
          hg_mono htI hbI (EReal.coe_lt_coe_iff.mpr ht.2)⟩
      have hgtK : g t ∈ K := Set.mem_image_of_mem g htI
      have hkey : e.symm ⟨g t, hgtK⟩ = ⟨(t : EReal), htI⟩ := e.symm_apply_apply ⟨(t : EReal), htI⟩
      exact ⟨g t, hgt_U, by simp [ψ, hgtK, hkey]⟩
    have hψ_contAt : ContinuousAt ψ y :=
      hψ_mono_U.continuousAt_of_image_mem_nhds hU_nhds himg_nhds
    have hψy_J : ψ y ∈ ((↑) : ℝ → EReal) ⁻¹' I := hψy ▸ hIoo_sub hx₀_mem_Ioo
    have hnhds_J : ((↑) : ℝ → EReal) ⁻¹' I ∈ 𝓝 (ψ y) :=
      Filter.mem_of_superset (hψy ▸ Ioo_mem_nhds hx₀_mem_Ioo.1 hx₀_mem_Ioo.2) hIoo_sub
    have hg_at : HasDerivAt (fun s : ℝ ↦ g s) (g' (ψ y)) (ψ y) :=
      (hg' (ψ y) hψy_J).hasDerivAt hnhds_J
    have hf_at : HasDerivAt (fun s : ℝ ↦ f s) (f' (ψ y)) (ψ y) :=
      (hf' (ψ y) hψy_J).hasDerivAt hnhds_J
    have hψ_deriv : HasDerivAt ψ (g' (ψ y))⁻¹ y :=
      HasDerivAt.of_local_left_inverse hψ_contAt hg_at (hg'_pos (ψ y) hψy_J).ne'
        (Filter.mem_of_superset hU_nhds fun z hz ↦ (hψ_local z hz).2.1)
    have hh_deriv : HasDerivAt h (f' (ψ y) / g' (ψ y)) y := by
      rw [div_eq_mul_inv]
      exact (hf_at.comp y hψ_deriv).congr_of_eventuallyEq
        (Filter.mem_of_superset hU_nhds fun z hz ↦ (hψ_local z hz).2.2)
    exact ⟨hψy_J, hψy ▸ hgx₀, hh_deriv⟩
  have hψ_strict : StrictMonoOn ψ (interior K) := by
    intro y₁ hy₁ y₂ hy₂ hy_lt
    obtain ⟨h₁, hg₁, _⟩ := hint_K y₁ hy₁
    obtain ⟨h₂, hg₂, _⟩ := hint_K y₂ hy₂
    by_contra hge
    have := hg_mono.monotoneOn h₂ h₁ (EReal.coe_le_coe_iff.mpr (le_of_not_gt hge))
    linarith
  exact ⟨hg_mono, hK_ord.convex, h, ψ, hh_eq, hh_cont, hψ_strict,
    fun y hy ↦ ⟨(hint_K y hy).1, (hint_K y hy).2.2⟩⟩

/-- **L'Hôpital's monotonicity rule on `EReal` (`MonotoneOn`)**: if `I ⊆ EReal` is
order-connected, `c ∈ I`, `f, g : EReal → ℝ` are continuous on `I` with derivatives `f', g'`
within `(↑) ⁻¹' I`, `g'` never vanishes on `(↑) ⁻¹' I`, and `x ↦ f' x / g' x` is monotone on
`(↑) ⁻¹' I`, then `x ↦ (f x - f c) / (g x - g c)` is monotone on `I \ {c}`. -/
theorem lhopital_monotoneOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} {f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (f' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g' x ≠ 0)
    (hmono : MonotoneOn (fun x : ℝ ↦ f' x / g' x) (((↑) : ℝ → EReal) ⁻¹' I)) :
    MonotoneOn (fun x : EReal ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  have hpos_case : ∀ {F G : EReal → ℝ} {F' G' : ℝ → ℝ},
      ContinuousOn F I → ContinuousOn G I →
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
        HasDerivWithinAt (fun t : ℝ ↦ F t) (F' x) (((↑) : ℝ → EReal) ⁻¹' I) x) →
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
        HasDerivWithinAt (fun t : ℝ ↦ G t) (G' x) (((↑) : ℝ → EReal) ⁻¹' I) x) →
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, 0 < G' x) →
      MonotoneOn (fun x : ℝ ↦ F' x / G' x) (((↑) : ℝ → EReal) ⁻¹' I) →
      MonotoneOn (fun x : EReal ↦ (F x - F c) / (G x - G c)) (I \ {c}) := by
    intro F G F' G' hFc hGc hFd hGd hGpos hFGmono
    obtain ⟨hG_mono, hK_conv, h, ψ, hh_eq, hh_cont, hψ_mono, hh_deriv⟩ :=
      lhopital_inv_comp_ereal hI hFc hGc hFd hGd hGpos
    have hh_diff : DifferentiableOn ℝ h (interior (G '' I)) :=
      fun y hy ↦ (hh_deriv y hy).2.differentiableAt.differentiableWithinAt
    have hderiv_mono : MonotoneOn (deriv h) (interior (G '' I)) := by
      intro y₁ hy₁ y₂ hy₂ hy_le
      rw [(hh_deriv y₁ hy₁).2.deriv, (hh_deriv y₂ hy₂).2.deriv]
      exact hFGmono (hh_deriv y₁ hy₁).1 (hh_deriv y₂ hy₂).1 (hψ_mono.monotoneOn hy₁ hy₂ hy_le)
    have hh_conv : ConvexOn ℝ (G '' I) h :=
      hderiv_mono.convexOn_of_deriv hK_conv hh_cont hh_diff
    intro x₁ ⟨hx₁I, hx₁c⟩ x₂ ⟨hx₂I, hx₂c⟩ hx_le
    have hsec := hh_conv.secant_mono (Set.mem_image_of_mem G hc) (Set.mem_image_of_mem G hx₁I)
      (Set.mem_image_of_mem G hx₂I) (hG_mono.injOn.ne hx₁I hc hx₁c)
      (hG_mono.injOn.ne hx₂I hc hx₂c) (hG_mono.monotoneOn hx₁I hx₂I hx_le)
    rwa [hh_eq x₁ hx₁I, hh_eq x₂ hx₂I, hh_eq c hc] at hsec
  rcases lhopital_deriv_neg_or_pos_ereal hI hg' hg'_ne with hneg | hpos
  · have h := hpos_case hf_cont.neg hg_cont.neg (fun x hx ↦ (hf' x hx).neg)
      (fun x hx ↦ (hg' x hx).neg) (fun x hx ↦ neg_pos.mpr (hneg x hx))
      (hmono.congr fun x _ ↦ by simp [neg_div_neg_eq])
    refine h.congr fun x _ ↦ ?_
    simp only [Pi.neg_apply, ← neg_add', ← sub_eq_add_neg, neg_div_neg_eq]
  · exact hpos_case hf_cont hg_cont hf' hg' hpos hmono

/-- **L'Hôpital's monotonicity rule on `EReal` (`StrictMonoOn`)**. -/
theorem lhopital_strictMonoOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} {f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (f' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g' x ≠ 0)
    (hmono : StrictMonoOn (fun x : ℝ ↦ f' x / g' x) (((↑) : ℝ → EReal) ⁻¹' I)) :
    StrictMonoOn (fun x : EReal ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  have hpos_case : ∀ {F G : EReal → ℝ} {F' G' : ℝ → ℝ},
      ContinuousOn F I → ContinuousOn G I →
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
        HasDerivWithinAt (fun t : ℝ ↦ F t) (F' x) (((↑) : ℝ → EReal) ⁻¹' I) x) →
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
        HasDerivWithinAt (fun t : ℝ ↦ G t) (G' x) (((↑) : ℝ → EReal) ⁻¹' I) x) →
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, 0 < G' x) →
      StrictMonoOn (fun x : ℝ ↦ F' x / G' x) (((↑) : ℝ → EReal) ⁻¹' I) →
      StrictMonoOn (fun x : EReal ↦ (F x - F c) / (G x - G c)) (I \ {c}) := by
    intro F G F' G' hFc hGc hFd hGd hGpos hFGmono
    obtain ⟨hG_mono, hK_conv, h, ψ, hh_eq, hh_cont, hψ_mono, hh_deriv⟩ :=
      lhopital_inv_comp_ereal hI hFc hGc hFd hGd hGpos
    have hderiv_mono : StrictMonoOn (deriv h) (interior (G '' I)) := by
      intro y₁ hy₁ y₂ hy₂ hy_lt
      rw [(hh_deriv y₁ hy₁).2.deriv, (hh_deriv y₂ hy₂).2.deriv]
      exact hFGmono (hh_deriv y₁ hy₁).1 (hh_deriv y₂ hy₂).1 (hψ_mono hy₁ hy₂ hy_lt)
    have hh_conv : StrictConvexOn ℝ (G '' I) h :=
      hderiv_mono.strictConvexOn_of_deriv hK_conv hh_cont
    intro x₁ ⟨hx₁I, hx₁c⟩ x₂ ⟨hx₂I, hx₂c⟩ hx_lt
    have hsec := hh_conv.secant_strict_mono (Set.mem_image_of_mem G hc)
      (Set.mem_image_of_mem G hx₁I) (Set.mem_image_of_mem G hx₂I)
      (hG_mono.injOn.ne hx₁I hc hx₁c) (hG_mono.injOn.ne hx₂I hc hx₂c) (hG_mono hx₁I hx₂I hx_lt)
    rwa [hh_eq x₁ hx₁I, hh_eq x₂ hx₂I, hh_eq c hc] at hsec
  rcases lhopital_deriv_neg_or_pos_ereal hI hg' hg'_ne with hneg | hpos
  · have h := hpos_case hf_cont.neg hg_cont.neg (fun x hx ↦ (hf' x hx).neg)
      (fun x hx ↦ (hg' x hx).neg) (fun x hx ↦ neg_pos.mpr (hneg x hx))
      (hmono.congr fun x _ ↦ by simp [neg_div_neg_eq])
    refine h.congr fun x _ ↦ ?_
    simp only [Pi.neg_apply, ← neg_add', ← sub_eq_add_neg, neg_div_neg_eq]
  · exact hpos_case hf_cont hg_cont hf' hg' hpos hmono

/-- **L'Hôpital's monotonicity rule on `EReal` (`AntitoneOn`)**. -/
theorem lhopital_antitoneOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} {f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (f' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g' x ≠ 0)
    (hanti : AntitoneOn (fun x : ℝ ↦ f' x / g' x) (((↑) : ℝ → EReal) ⁻¹' I)) :
    AntitoneOn (fun x : EReal ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  have h := lhopital_monotoneOn_ereal hI hc hf_cont.neg hg_cont
    (fun x hx ↦ (hf' x hx).neg) hg' hg'_ne
    (fun s hs t ht hst ↦ by simp only [neg_div, neg_le_neg_iff]; exact hanti hs ht hst)
  intro x₁ hx₁ x₂ hx₂ hle
  have hstep := h hx₁ hx₂ hle
  simp only [Pi.neg_apply] at hstep
  have h1 : (-f x₁ - -f c) / (g x₁ - g c) = -((f x₁ - f c) / (g x₁ - g c)) := by ring
  have h2 : (-f x₂ - -f c) / (g x₂ - g c) = -((f x₂ - f c) / (g x₂ - g c)) := by ring
  linarith

/-- **L'Hôpital's monotonicity rule on `EReal` (`StrictAntiOn`)**. -/
theorem lhopital_strictAntiOn_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal} (hc : c ∈ I)
    {f g : EReal → ℝ} {f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (f' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (g' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hg'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g' x ≠ 0)
    (hanti : StrictAntiOn (fun x : ℝ ↦ f' x / g' x) (((↑) : ℝ → EReal) ⁻¹' I)) :
    StrictAntiOn (fun x : EReal ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  have h := lhopital_strictMonoOn_ereal hI hc hf_cont.neg hg_cont
    (fun x hx ↦ (hf' x hx).neg) hg' hg'_ne
    (fun s hs t ht hst ↦ by simp only [neg_div, neg_lt_neg_iff]; exact hanti hs ht hst)
  intro x₁ hx₁ x₂ hx₂ hlt
  have hstep := h hx₁ hx₂ hlt
  simp only [Pi.neg_apply] at hstep
  have h1 : (-f x₁ - -f c) / (g x₁ - g c) = -((f x₁ - f c) / (g x₁ - g c)) := by ring
  have h2 : (-f x₂ - -f c) / (g x₂ - g c) = -((f x₂ - f c) / (g x₂ - g c)) := by ring
  linarith

private lemma continuousOn_comp_toReal_image {I : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    ContinuousOn (fun z : EReal ↦ f z.toReal) (Real.toEReal '' I) := by
  refine hf.comp (EReal.continuousOn_toReal.mono ?_) ?_
  · rintro _ ⟨t, _, rfl⟩; simp
  · rintro _ ⟨t, ht, rfl⟩; simpa using ht

private lemma mem_image_toEReal_diff_singleton {I : Set ℝ} {c x : ℝ} (hx : x ∈ I \ {c}) :
    (x : EReal) ∈ Real.toEReal '' I \ {(c : EReal)} :=
  ⟨Set.mem_image_of_mem _ hx.1, by simpa using hx.2⟩

private lemma lhopital_toEReal_setup {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hg' : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hg'_ne : ∀ x ∈ I, g' x ≠ 0) :
    let IE := Real.toEReal '' I
    IE.OrdConnected ∧ (c : EReal) ∈ IE ∧
      ContinuousOn (fun z : EReal ↦ f z.toReal) IE ∧
      ContinuousOn (fun z : EReal ↦ g z.toReal) IE ∧
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' IE,
        HasDerivWithinAt (fun t : ℝ ↦ f (t : EReal).toReal) (f' x)
          (((↑) : ℝ → EReal) ⁻¹' IE) x) ∧
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' IE,
        HasDerivWithinAt (fun t : ℝ ↦ g (t : EReal).toReal) (g' x)
          (((↑) : ℝ → EReal) ⁻¹' IE) x) ∧
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' IE, g' x ≠ 0) ∧
      ((↑) : ℝ → EReal) ⁻¹' IE = I := by
  dsimp only
  have hpre : ((↑) : ℝ → EReal) ⁻¹' (Real.toEReal '' I) = I :=
    Function.Injective.preimage_image EReal.coe_injective I
  refine ⟨ordConnected_image_coe hI.ordConnected, Set.mem_image_of_mem _ hc,
    continuousOn_comp_toReal_image hf_cont, continuousOn_comp_toReal_image hg_cont,
    ?_, ?_, by rwa [hpre], hpre⟩
  · rw [hpre]; intro x hx; simpa using hf' x hx
  · rw [hpre]; intro x hx; simpa using hg' x hx

/-- **L'Hôpital's monotonicity rule on `ℝ` (`MonotoneOn`)**: if `I ⊆ ℝ` is convex, `c ∈ I`,
`f, g : ℝ → ℝ` are continuous on `I` with derivatives `f', g'` within `I`, `g'` never vanishes on
`I`, and `x ↦ f' x / g' x` is monotone on `I`, then `x ↦ (f x - f c) / (g x - g c)` is monotone on
`I \ {c}`. -/
theorem lhopital_monotoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hg' : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hg'_ne : ∀ x ∈ I, g' x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) I) :
    MonotoneOn (fun x ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  obtain ⟨hIE, hcE, hfE, hgE, hf'E, hg'E, hg'neE, hpre⟩ :=
    lhopital_toEReal_setup hI hc hf_cont hg_cont hf' hg' hg'_ne
  have h := lhopital_monotoneOn_ereal hIE hcE hfE hgE hf'E hg'E hg'neE (by rwa [hpre])
  intro x₁ hx₁ x₂ hx₂ hle
  simpa using h (mem_image_toEReal_diff_singleton hx₁) (mem_image_toEReal_diff_singleton hx₂)
    (EReal.coe_le_coe_iff.mpr hle)

/-- **L'Hôpital's monotonicity rule on `ℝ` (`StrictMonoOn`)**. -/
theorem lhopital_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hg' : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hg'_ne : ∀ x ∈ I, g' x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) I) :
    StrictMonoOn (fun x ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  obtain ⟨hIE, hcE, hfE, hgE, hf'E, hg'E, hg'neE, hpre⟩ :=
    lhopital_toEReal_setup hI hc hf_cont hg_cont hf' hg' hg'_ne
  have h := lhopital_strictMonoOn_ereal hIE hcE hfE hgE hf'E hg'E hg'neE (by rwa [hpre])
  intro x₁ hx₁ x₂ hx₂ hlt
  simpa using h (mem_image_toEReal_diff_singleton hx₁) (mem_image_toEReal_diff_singleton hx₂)
    (EReal.coe_lt_coe_iff.mpr hlt)

/-- **L'Hôpital's monotonicity rule on `ℝ` (`AntitoneOn`)**. -/
theorem lhopital_antitoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hg' : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hg'_ne : ∀ x ∈ I, g' x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) I) :
    AntitoneOn (fun x ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  obtain ⟨hIE, hcE, hfE, hgE, hf'E, hg'E, hg'neE, hpre⟩ :=
    lhopital_toEReal_setup hI hc hf_cont hg_cont hf' hg' hg'_ne
  have h := lhopital_antitoneOn_ereal hIE hcE hfE hgE hf'E hg'E hg'neE (by rwa [hpre])
  intro x₁ hx₁ x₂ hx₂ hle
  simpa using h (mem_image_toEReal_diff_singleton hx₁) (mem_image_toEReal_diff_singleton hx₂)
    (EReal.coe_le_coe_iff.mpr hle)

/-- **L'Hôpital's monotonicity rule on `ℝ` (`StrictAntiOn`)**. -/
theorem lhopital_strictAntiOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hf' : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hg' : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hg'_ne : ∀ x ∈ I, g' x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) I) :
    StrictAntiOn (fun x ↦ (f x - f c) / (g x - g c)) (I \ {c}) := by
  obtain ⟨hIE, hcE, hfE, hgE, hf'E, hg'E, hg'neE, hpre⟩ :=
    lhopital_toEReal_setup hI hc hf_cont hg_cont hf' hg' hg'_ne
  have h := lhopital_strictAntiOn_ereal hIE hcE hfE hgE hf'E hg'E hg'neE (by rwa [hpre])
  intro x₁ hx₁ x₂ hx₂ hlt
  simpa using h (mem_image_toEReal_diff_singleton hx₁) (mem_image_toEReal_diff_singleton hx₂)
    (EReal.coe_lt_coe_iff.mpr hlt)

end LHopitalMonotonicity

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private lemma locallyIntegrableOnEReal_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    LocallyIntegrableOnEReal (fun x : EReal ↦ Real.exp (-k * x.toReal))
      (Set.Icc (0 : EReal) ⊤) := by
  rw [locallyIntegrableOnEReal_iff]
  intro a b ha _ _
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-k * t)) (Set.Ioi (-1 : ℝ)) :=
    exp_neg_integrableOn_Ioi (-1 : ℝ) hk
  refine hIoi.mono_set fun t ht ↦ ?_
  have h0t : (0 : EReal) ≤ (t : EReal) := ha.1.trans ht.1
  have ht_nonneg : 0 ≤ t := EReal.coe_nonneg.mp h0t
  simp only [Set.mem_Ioi]; linarith

/-- **Intended-domain non-vacuity on `[0, ⊤]` for Gromov's theorem**: the exponential pair
`f(t) = e^{-t}`, `g(t) = e^{-2t}` satisfies all hypotheses of `gromov_strictMonoOn_ereal` on the
compactified half-line `[0, ⊤]` with basepoint `0`, yielding strict monotonicity of the integral
ratio up to and including `⊤`. -/
private theorem gromov_strictMonoOn_ereal_exp_witness :
    let f : EReal → ℝ := fun x ↦ Real.exp (-x.toReal)
    let g : EReal → ℝ := fun x ↦ Real.exp (-2 * x.toReal)
    LocallyIntegrableOnEReal f (Set.Icc (0 : EReal) ⊤) ∧
      LocallyIntegrableOnEReal g (Set.Icc (0 : EReal) ⊤) ∧
      AENonzeroSignOn g (Set.Icc (0 : EReal) ⊤) ∧
      StrictMonoOn (fun x : EReal ↦ erealIntervalIntegral f 0 x / erealIntervalIntegral g 0 x)
        (Set.Icc (0 : EReal) ⊤ \ {0}) := by
  dsimp only
  have hf_int : LocallyIntegrableOnEReal (fun x : EReal ↦ Real.exp (-x.toReal))
      (Set.Icc (0 : EReal) ⊤) := by
    simpa using locallyIntegrableOnEReal_exp_neg_mul zero_lt_one
  have hg_int : LocallyIntegrableOnEReal (fun x : EReal ↦ Real.exp (-2 * x.toReal))
      (Set.Icc (0 : EReal) ⊤) :=
    locallyIntegrableOnEReal_exp_neg_mul zero_lt_two
  have hg_sign : AENonzeroSignOn (fun x : EReal ↦ Real.exp (-2 * x.toReal))
      (Set.Icc (0 : EReal) ⊤) :=
    aeNonzeroSignOn_iff.mpr <| Or.inl <| Eventually.of_forall fun t ↦ Real.exp_pos _
  have hratio : StrictMonoOn
      (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : EReal) / ((Real.exp (-2 * t) : ℝ) : EReal))
      ((((↑) : ℝ → EReal) ⁻¹' Set.Icc (0 : EReal) ⊤) \ ∅) := by
    intro s _ t _ hst
    simp only [← EReal.coe_div, EReal.coe_lt_coe_iff, ← Real.exp_sub]
    exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨hf_int, hg_int, hg_sign, ?_⟩
  exact gromov_strictMonoOn_ereal Set.ordConnected_Icc ⟨le_rfl, le_top⟩
    hf_int hg_int hg_sign ⟨∅, measure_empty, by simpa using hratio⟩

private lemma continuousOn_exp_neg_ereal {k : ℝ} (hk : 0 < k) :
    ContinuousOn (fun x : EReal ↦ if x = ⊤ then (0 : ℝ) else Real.exp (-k * x.toReal))
      (Set.Icc (0 : EReal) ⊤) := by
  intro x hx
  rcases eq_or_ne x ⊤ with rfl | hx_top
  · change Tendsto (fun z : EReal ↦ if z = ⊤ then (0 : ℝ) else Real.exp (-k * z.toReal))
      (𝓝[Set.Icc (0 : EReal) ⊤] ⊤) (𝓝 (if (⊤ : EReal) = ⊤ then (0 : ℝ) else _))
    simp only [↓reduceIte]
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
    have hcomp : Tendsto (fun z : EReal ↦ Real.exp (-k * z.toReal)) (𝓝[≠] (⊤ : EReal)) (𝓝 0) :=
      hlim.comp EReal.tendsto_toReal_atTop
    have hall : Tendsto (fun z : EReal ↦ if z = ⊤ then (0 : ℝ) else Real.exp (-k * z.toReal))
        (𝓝 (⊤ : EReal)) (𝓝 0) := by
      rw [← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨hcomp.congr' ?_,
        by rw [tendsto_pure_left]; intro s hs; simpa using mem_of_mem_nhds hs⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [Set.mem_compl_singleton_iff.mp hz]
    exact hall.mono_left nhdsWithin_le_nhds
  · have hx_lt_top : x < ⊤ := lt_of_le_of_ne hx.2 hx_top
    have hx_ne_bot : x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hx.1
    have hcont_at : ContinuousAt (fun z : EReal ↦ Real.exp (-k * z.toReal)) x := by
      have h1 : Continuous fun u : ℝ ↦ Real.exp (-k * u) := by fun_prop
      exact h1.continuousAt.comp (EReal.tendsto_toReal hx_top hx_ne_bot)
    refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [hx_top])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx_lt_top)] with z hz
    simp [ne_top_of_lt (Set.mem_Iio.mp hz)]

/-- **Intended-domain non-vacuity on `[0, ⊤]` at `c = ⊤` for L'Hôpital's rule**: the pair
`f(x) = e^{-2x}`, `g(x) = e^{-x}` extended continuously by `0` at `⊤` satisfies all hypotheses of
`lhopital_strictAntiOn_ereal` at the infinite basepoint `c = ⊤`. -/
private theorem lhopital_strictAntiOn_ereal_exp_top_witness :
    let f : EReal → ℝ := fun x ↦ if x = ⊤ then 0 else Real.exp (-2 * x.toReal)
    let g : EReal → ℝ := fun x ↦ if x = ⊤ then 0 else Real.exp (-1 * x.toReal)
    ContinuousOn f (Set.Icc (0 : EReal) ⊤) ∧
      ContinuousOn g (Set.Icc (0 : EReal) ⊤) ∧
      StrictAntiOn (fun x : EReal ↦ (f x - f ⊤) / (g x - g ⊤))
        (Set.Icc (0 : EReal) ⊤ \ {⊤}) := by
  dsimp only
  set f : EReal → ℝ := fun x ↦ if x = ⊤ then 0 else Real.exp (-2 * x.toReal)
  set g : EReal → ℝ := fun x ↦ if x = ⊤ then 0 else Real.exp (-1 * x.toReal)
  have hf_cont : ContinuousOn f (Set.Icc (0 : EReal) ⊤) := continuousOn_exp_neg_ereal zero_lt_two
  have hg_cont : ContinuousOn g (Set.Icc (0 : EReal) ⊤) := continuousOn_exp_neg_ereal zero_lt_one
  have hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Icc (0 : EReal) ⊤,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (-2 * Real.exp (-2 * x))
        (((↑) : ℝ → EReal) ⁻¹' Set.Icc (0 : EReal) ⊤) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-2 : ℝ)).exp
    exact hd.hasDerivWithinAt.congr (fun t _ ↦ by simp [f]) (by simp [f])
  have hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Icc (0 : EReal) ⊤,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (-1 * Real.exp (-1 * x))
        (((↑) : ℝ → EReal) ⁻¹' Set.Icc (0 : EReal) ⊤) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-1 * t)) (-1 * Real.exp (-1 * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-1 : ℝ)).exp
    exact hd.hasDerivWithinAt.congr (fun t _ ↦ by simp [g]) (by simp [g])
  have hg'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Icc (0 : EReal) ⊤,
      -1 * Real.exp (-1 * x) ≠ 0 :=
    fun x _ ↦ mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
  have hanti : StrictAntiOn
      (fun x : ℝ ↦ (-2 * Real.exp (-2 * x)) / (-1 * Real.exp (-1 * x)))
      (((↑) : ℝ → EReal) ⁻¹' Set.Icc (0 : EReal) ⊤) := by
    intro s _ t _ hst
    have hsimp : ∀ u : ℝ, (-2 * Real.exp (-2 * u)) / (-1 * Real.exp (-1 * u)) =
        2 * Real.exp (-u) := fun u ↦ by
      have hexp : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-1 * u) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      have hne : Real.exp (-1 * u) ≠ 0 := Real.exp_ne_zero _
      field_simp [hne]
    dsimp only
    rw [hsimp s, hsimp t]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) zero_lt_two
  exact ⟨hf_cont, hg_cont, lhopital_strictAntiOn_ereal Set.ordConnected_Icc
    ⟨le_top, le_rfl⟩ hf_cont hg_cont hf' hg' hg'_ne hanti⟩

/-- **Hypothesis-sharpness counterexample**
(`ContinuousOn f I` at `⊤` in `lhopital_monotoneOn_ereal`):
modifying `f` only at `⊤` so that `f ⊤ = 2` while `f(t) = g(t) = e^{-t}` on `[0, ∞)` and `g ⊤ = 0`
preserves `ContinuousOn g I`, differentiability, `g' ≠ 0`, and monotonicity of `f' / g' = 1`, yet
`x ↦ (f x - f ⊤) / (g x - g ⊤)` fails to be monotone on `[0, ⊤] \ {⊤}`. -/
theorem not_monotoneOn_lhopital_ereal_without_continuousOn_top :
    let I : Set EReal := Set.Icc (0 : EReal) ⊤
    let f : EReal → ℝ := fun x ↦ if x = ⊤ then 2 else Real.exp (-1 * x.toReal)
    let g : EReal → ℝ := fun x ↦ if x = ⊤ then 0 else Real.exp (-1 * x.toReal)
    let d : ℝ → ℝ := fun x ↦ -1 * Real.exp (-1 * x)
    ContinuousOn g I ∧
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, HasDerivWithinAt (fun t : ℝ ↦ f t) (d x)
        (((↑) : ℝ → EReal) ⁻¹' I) x) ∧
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, HasDerivWithinAt (fun t : ℝ ↦ g t) (d x)
        (((↑) : ℝ → EReal) ⁻¹' I) x) ∧
      (∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, d x ≠ 0) ∧
      MonotoneOn (fun x : ℝ ↦ d x / d x) (((↑) : ℝ → EReal) ⁻¹' I) ∧
      ¬ MonotoneOn (fun x : EReal ↦ (f x - f ⊤) / (g x - g ⊤)) (I \ {⊤}) := by
  dsimp only
  set I : Set EReal := Set.Icc (0 : EReal) ⊤
  set f : EReal → ℝ := fun x ↦ if x = ⊤ then 2 else Real.exp (-1 * x.toReal)
  set g : EReal → ℝ := fun x ↦ if x = ⊤ then 0 else Real.exp (-1 * x.toReal)
  set d : ℝ → ℝ := fun x ↦ -1 * Real.exp (-1 * x)
  have hg_cont : ContinuousOn g I := continuousOn_exp_neg_ereal zero_lt_one
  have hd_at : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-1 * t)) (d x) x := fun x ↦ by
    simpa [d, mul_comm] using ((hasDerivAt_id x).const_mul (-1 : ℝ)).exp
  have hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (d x) (((↑) : ℝ → EReal) ⁻¹' I) x :=
    fun x _ ↦ (hd_at x).hasDerivWithinAt.congr (fun t _ ↦ by simp [f]) (by simp [f])
  have hg' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ g t) (d x) (((↑) : ℝ → EReal) ⁻¹' I) x :=
    fun x _ ↦ (hd_at x).hasDerivWithinAt.congr (fun t _ ↦ by simp [g]) (by simp [g])
  have hd_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, d x ≠ 0 :=
    fun x _ ↦ mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
  have hmono_d : MonotoneOn (fun x : ℝ ↦ d x / d x) (((↑) : ℝ → EReal) ⁻¹' I) := by
    intro s hs t ht _
    dsimp only
    rw [div_self (hd_ne s hs), div_self (hd_ne t ht)]
  refine ⟨hg_cont, hf', hg', hd_ne, hmono_d, fun hmono ↦ ?_⟩
  have h0_mem : (0 : EReal) ∈ I \ {⊤} := ⟨⟨le_rfl, le_top⟩, EReal.zero_ne_top⟩
  have h1_mem : (1 : EReal) ∈ I \ {⊤} :=
    ⟨⟨EReal.coe_nonneg.mpr zero_le_one, le_top⟩, EReal.coe_ne_top 1⟩
  have hineq := hmono h0_mem h1_mem (EReal.coe_le_coe_iff.mpr zero_le_one)
  have hval0 : (f 0 - f ⊤) / (g 0 - g ⊤) = -1 := by
    simp [f, g]
    norm_num
  have hval1 : (f (1 : EReal) - f ⊤) / (g (1 : EReal) - g ⊤) =
      (Real.exp (-1) - 2) / Real.exp (-1) := by
    simp [f, g, show (1 : EReal) ≠ ⊤ from EReal.coe_ne_top 1]
  change (f 0 - f ⊤) / (g 0 - g ⊤) ≤ (f (1 : EReal) - f ⊤) / (g (1 : EReal) - g ⊤) at hineq
  rw [hval0, hval1] at hineq
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [le_div_iff₀ hexp_pos] at hineq
  linarith

/-- **Hypothesis-sharpness counterexample (`AENonzeroSignOn` in `gromov_monotoneOn`)**: on
`I = [-1, 2]` with `c = -1`, the sign-changing denominator `g(t) = 2t` and numerator
`f(t) = 2t^2` satisfy `LocallyIntegrableOn` on `I`, `g(t) ≠ 0` on `I \ {0}` (`volume {0} = 0`),
and `StrictMonoOn (fun t ↦ f t / g t) (I \ {0})`, with nonzero integral denominators at `x = 0`
and `x = 1 / 2`, yet `x ↦ (∫ t in (-1)..x, f t) / (∫ t in (-1)..x, g t)` is not monotone on
`I \ {-1}`. -/
theorem not_monotoneOn_gromov_without_ae_sign :
    let I : Set ℝ := Set.Icc (-1) 2
    let f : ℝ → ℝ := fun t ↦ 2 * t ^ 2
    let g : ℝ → ℝ := fun t ↦ 2 * t
    LocallyIntegrableOn f I ∧
      LocallyIntegrableOn g I ∧
      volume ({0} : Set ℝ) = 0 ∧
      (∀ t ∈ I \ {0}, g t ≠ 0) ∧
      StrictMonoOn (fun t ↦ f t / g t) (I \ {0}) ∧
      ∫ t in (-1 : ℝ)..0, g t ≠ 0 ∧
      ∫ t in (-1 : ℝ)..(1 / 2 : ℝ), g t ≠ 0 ∧
      ¬ MonotoneOn (fun x ↦ (∫ t in (-1 : ℝ)..x, f t) / (∫ t in (-1 : ℝ)..x, g t))
        (I \ {-1}) := by
  dsimp only
  set I : Set ℝ := Set.Icc (-1) 2
  set f : ℝ → ℝ := fun t ↦ 2 * t ^ 2
  set g : ℝ → ℝ := fun t ↦ 2 * t
  have hf_cont : Continuous f := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hf_int : LocallyIntegrableOn f I := hf_cont.locallyIntegrable.locallyIntegrableOn I
  have hg_int : LocallyIntegrableOn g I := hg_cont.locallyIntegrable.locallyIntegrableOn I
  have hg_ne : ∀ t ∈ I \ ({0} : Set ℝ), g t ≠ 0 :=
    fun t ht ↦ mul_ne_zero two_ne_zero ht.2
  have hfg_mono : StrictMonoOn (fun t ↦ f t / g t) (I \ {0}) := by
    intro s hs t ht hst
    have hs0 : (s : ℝ) ≠ 0 := hs.2
    have ht0 : (t : ℝ) ≠ 0 := ht.2
    have h1 : f s / g s = s := by simp [f, g]; field_simp [hs0]
    have h2 : f t / g t = t := by simp [f, g]; field_simp [ht0]
    dsimp only
    rwa [h1, h2]
  have hint_g : ∀ x : ℝ, ∫ t in (-1 : ℝ)..x, g t = x ^ 2 - 1 := fun x ↦ by
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) x, HasDerivAt (fun u : ℝ ↦ u ^ 2) (g t) t := fun t _ ↦ by
      simpa [g] using hasDerivAt_pow 2 t
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable _ _)
  have hint_f : ∀ x : ℝ, ∫ t in (-1 : ℝ)..x, f t = (2 / 3 : ℝ) * x ^ 3 + 2 / 3 := fun x ↦ by
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) x, HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * u ^ 3) (f t) t :=
      fun t _ ↦ by
        have hp := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
        refine hp.congr_deriv ?_
        simp only [f]; ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf_cont.intervalIntegrable _ _)
    linarith [show (2 / 3 : ℝ) * (-1 : ℝ) ^ 3 = -2 / 3 by norm_num]
  refine ⟨hf_int, hg_int, measure_singleton 0, hg_ne, hfg_mono, ?_, ?_, fun hmono ↦ ?_⟩
  · rw [hint_g]; norm_num
  · rw [hint_g]; norm_num
  · have h0 : (0 : ℝ) ∈ I \ {-1} := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hhalf : (1 / 2 : ℝ) ∈ I \ {-1} := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hineq := hmono h0 hhalf (by norm_num)
    dsimp only at hineq
    rw [hint_f 0, hint_g 0, hint_f (1 / 2), hint_g (1 / 2)] at hineq
    norm_num at hineq

end Witnesses

end PaperLib.MonotoneFraction
