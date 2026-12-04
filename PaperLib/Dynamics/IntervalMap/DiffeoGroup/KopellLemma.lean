module

public import PaperLib.Dynamics.IntervalMap.DiffeoGroup.Distortion
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Kopell's Commutation Lemma and Abelian One-Dimensional Diffeomorphism Groups

This module proves Kopell's commutation lemma for orientation-preserving diffeomorphisms of
half-open intervals $[0, a)$ (and general $[p, q)$) in its sharp $C^{1+\mathrm{BV}}$ regularity
and its classical $C^2$ form, derives applications to abelian subgroups of one-dimensional
diffeomorphism groups (freeness on components of non-fixed points, canonical bi-invariant
Archimedean linear orders, and H\"older embeddings into $(\mathbb{R}, +)$), and establishes
explicit non-vacuity and regularity/fixed-point sharpness counterexamples.

## Main declarations

- `Dynamics.IntervalDiffeo.kopell_lemma_bv_of_contraction`: Kopell's lemma for a $C^{1+\mathrm{BV}}$
  contraction $f$ on $[0, a)$ commuting with a $C^1$ map $g$ having a fixed point in $(0, a)$.
- `Dynamics.IntervalDiffeo.kopell_lemma_bv`: Kopell's lemma in $C^{1+\mathrm{BV}}$ generality for
  any orientation-preserving $C^1$ diffeomorphism $f$ of $[0, a)$ onto $[0, a)$ with no interior
  fixed points and $\log f'$ of bounded variation on $(0, x_0]$.
- `Dynamics.IntervalDiffeo.kopell_lemma_c2`: classical $C^2$ Kopell lemma on $[0, a)$.
- `Dynamics.IntervalDiffeo.no_interior_fixedPoint_of_commute`: contrapositive statement that a
  nontrivial $C^1$ diffeomorphism commuting with a fixed-point-free $C^{1+\mathrm{BV}}$
  diffeomorphism has no fixed points in $(0, a)$.
- `Dynamics.IntervalDiffeo.kopell_lemma_bv_Ico` and `Dynamics.IntervalDiffeo.kopell_lemma_c2_Ico`:
  general interval $[p, q)$ formulations.
- `Dynamics.IntervalDiffeo.free_action_Ioo_of_commGroup_bv`,
  `Dynamics.IntervalDiffeo.free_action_Ioo_of_commGroup_c2`,
  `Dynamics.IntervalDiffeo.exists_archimedean_linearOrder_of_free_action`,
  `Dynamics.IntervalDiffeo.exists_orderEmbedding_real_of_free_action`, and
  `Dynamics.IntervalDiffeo.exists_orderEmbedding_real_of_commGroup_c2`: applications to abelian
  subgroups of orientation-preserving $C^2$ interval diffeomorphisms (freeness, canonical
  Archimedean order, and faithful H\"older embedding into $(\mathbb{R}, +)$).
- `Dynamics.IntervalDiffeo.interiorFixPolyMap`, `Dynamics.IntervalDiffeo.dyadicBumpHomeo`,
  `Dynamics.IntervalDiffeo.not_commute_parabolicPolyMap_interiorFixPolyMap`, and
  `Dynamics.IntervalDiffeo.dyadicBumpHomeo_commutes_half`: non-vacuity on parabolic $C^2$ maps
  and explicit sharpness counterexamples showing that $C^0$ regularity or interior fixed points
  for $f$ break Kopell's lemma.

## Source correspondence

References: A. Navas, *Groups of Circle Diffeomorphisms* (Univ. Chicago Press, 2011, Ch. 1 & 4.1);
N. Kopell, *Commuting diffeomorphisms* (Proc. Symp. Pure Math. 14, AMS, 1970, 165–184);
B. Deroin, A. Navas, and C. Rivas, *Groups, Orders, and Dynamics* (2016, Ch. 3).
-/

public section

namespace Dynamics.IntervalDiffeo

open Filter Set Topology

/-! ### Elementary calculus helpers on `[p, q)` -/

private lemma derivWithin_Ico_eq_deriv {p q x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Ioo p q) :
    derivWithin f (Ico p q) x = deriv f x :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Ico_self)

private lemma strictMonoOn_Ico_of_derivWithin_pos {p q : ℝ} {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico p q))
    (hf_pos : ∀ x ∈ Ico p q, 0 < derivWithin f (Ico p q) x) :
    StrictMonoOn f (Ico p q) := by
  intro x hx y hy hxy
  have hsub_icc : Icc x y ⊆ Ico p q := fun t ht ↦ ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩
  have hsub_ioo : Ioo x y ⊆ Ioo p q := fun t ht ↦ ⟨lt_of_le_of_lt hx.1 ht.1, lt_trans ht.2 hy.2⟩
  have hcont : ContinuousOn f (Icc x y) := hf_c1.continuousOn.mono hsub_icc
  have hdiff : DifferentiableOn ℝ f (Ioo x y) := fun t ht ↦
    ((hf_c1.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hsub_ioo ht)) Ioo_subset_Ico_self))
      |>.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hxy hcont hdiff
  have hc_pos : 0 < deriv f c := by
    rw [← derivWithin_Ico_eq_deriv (hsub_ioo hc)]
    exact hf_pos c (Ioo_subset_Ico_self (hsub_ioo hc))
  have hsub_pos : 0 < f y - f x :=
    (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp (hslope ▸ hc_pos)
  linarith

private lemma iterate_comm_eqOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : MapsTo f s s) (hcomm : EqOn (f ∘ g) (g ∘ f) s) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    f^[n] (g x) = g (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hc : f (g x) = g (f x) := hcomm hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hc, ih (hf hx)]

private lemma iterate_iterate_comm_eqOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : MapsTo f s s) (hg : MapsTo g s s) (hcomm : EqOn (f ∘ g) (g ∘ f) s)
    (n j : ℕ) {x : ℝ} (hx : x ∈ s) :
    f^[n] (g^[j] x) = g^[j] (f^[n] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (hg hx),
      iterate_comm_eqOn hf hcomm n hx]

private lemma g_fixes_orbit {a x₀ : ℝ} {f g : ℝ → ℝ}
    (hf : MapsTo f (Ico 0 a) (Ico 0 a)) (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico 0 a))
    (hx₀ : x₀ ∈ Ico 0 a) (hgx₀ : g x₀ = x₀) (n : ℕ) :
    g (f^[n] x₀) = f^[n] x₀ := by
  rw [← iterate_comm_eqOn hf hcomm n hx₀, hgx₀]

private lemma derivWithin_zero_eq_one_of_commute {a x₀ : ℝ} {f g : ℝ → ℝ}
    (hf : IsContractionOnHalfOpen a f) (hg_c1 : ContDiffOn ℝ 1 g (Ico 0 a))
    (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico 0 a)) (hx₀ : x₀ ∈ Ioo 0 a) (hgx₀ : g x₀ = x₀) :
    derivWithin g (Ico 0 a) 0 = 1 := by
  have hx₀_ico : x₀ ∈ Ico 0 a := Ioo_subset_Ico_self hx₀
  have hex : ∀ n : ℕ, ∃ ξ ∈ Ioo (f^[n + 1] x₀) (f^[n] x₀), deriv g ξ = 1 := by
    intro n
    have hlt : f^[n + 1] x₀ < f^[n] x₀ := hf.strictAnti_iterate hx₀ (Nat.lt_succ_self n)
    have hsub_icc : Icc (f^[n + 1] x₀) (f^[n] x₀) ⊆ Ioo 0 a := fun t ht ↦
      ⟨(hf.iterate_mem_Ioo (n + 1) hx₀).1.trans_le ht.1,
        ht.2.trans_lt (hf.iterate_mem_Ioo n hx₀).2⟩
    have hcont : ContinuousOn g (Icc (f^[n + 1] x₀) (f^[n] x₀)) :=
      hg_c1.continuousOn.mono (hsub_icc.trans Ioo_subset_Ico_self)
    have hdiff : DifferentiableOn ℝ g (Ioo (f^[n + 1] x₀) (f^[n] x₀)) := fun t ht ↦
      ((hg_c1.differentiableOn (by norm_num)).differentiableAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hsub_icc (Ioo_subset_Icc_self ht)))
          Ioo_subset_Ico_self)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
    refine ⟨ξ, hξ, ?_⟩
    rw [hslope, g_fixes_orbit hf.mapsTo hcomm hx₀_ico hgx₀ n,
      g_fixes_orbit hf.mapsTo hcomm hx₀_ico hgx₀ (n + 1), div_self (sub_ne_zero.mpr hlt.ne')]
  choose ξ hξ_mem hξ_deriv using hex
  have hξ_ioo : ∀ n, ξ n ∈ Ioo 0 a := fun n ↦
    ⟨(hf.iterate_mem_Ioo (n + 1) hx₀).1.trans (hξ_mem n).1,
      (hξ_mem n).2.trans (hf.iterate_mem_Ioo n hx₀).2⟩
  have hξ_lim : Tendsto ξ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hf.tendsto_iterate_zero hx₀ |>.comp
      (tendsto_add_atTop_nat 1)) (hf.tendsto_iterate_zero hx₀)
      (fun n ↦ (hξ_mem n).1.le) (fun n ↦ (hξ_mem n).2.le)
  have hξ_within : Tendsto ξ atTop (𝓝[Ico 0 a] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hξ_lim
      (Eventually.of_forall fun n ↦ Ioo_subset_Ico_self (hξ_ioo n))
  have hdg_cont : ContinuousOn (derivWithin g (Ico 0 a)) (Ico 0 a) :=
    (hg_c1.derivWithin (uniqueDiffOn_Ico (0 : ℝ) a) (m := 0) (by norm_num)).continuousOn
  have hlim_dg : Tendsto (fun n ↦ derivWithin g (Ico 0 a) (ξ n)) atTop
      (𝓝 (derivWithin g (Ico 0 a) 0)) :=
    (hdg_cont 0 ⟨le_rfl, hf.pos⟩).tendsto.comp hξ_within
  have hconst : (fun n ↦ derivWithin g (Ico 0 a) (ξ n)) = fun _ ↦ (1 : ℝ) := by
    funext n
    rw [derivWithin_Ico_eq_deriv (hξ_ioo n), hξ_deriv n]
  rw [hconst] at hlim_dg
  exact tendsto_nhds_unique hlim_dg tendsto_const_nhds

private lemma lower_bound_iterate_of_derivWithin_ge {a δ c : ℝ} {g : ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 g (Ico 0 a)) (hc : 0 ≤ c)
    (hge : ∀ t ∈ Ioo 0 δ, t < a → c ≤ derivWithin g (Ico 0 a) t)
    {u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hv₀ : v₀ < a) (hvδ : v₀ ≤ δ)
    (hmaps_J : MapsTo g (Icc u₀ v₀) (Icc u₀ v₀))
    (j : ℕ) {u v : ℝ} (hu : u ∈ Icc u₀ v₀) (hv : v ∈ Icc u₀ v₀) (huv : u ≤ v) :
    c ^ j * (v - u) ≤ g^[j] v - g^[j] u := by
  have hstep : ∀ s ∈ Icc u₀ v₀, ∀ t ∈ Icc u₀ v₀, s ≤ t → c * (t - s) ≤ g t - g s := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have hsub_icc : Icc s t ⊆ Ioo 0 a := fun z hz ↦
        ⟨hu₀.trans_le (hs.1.trans hz.1), (hz.2.trans ht.2).trans_lt hv₀⟩
      have hcont : ContinuousOn g (Icc s t) :=
        hg_c1.continuousOn.mono (hsub_icc.trans Ioo_subset_Ico_self)
      have hdiff : DifferentiableOn ℝ g (Ioo s t) := fun z hz ↦
        ((hg_c1.differentiableOn (by norm_num)).differentiableAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hsub_icc (Ioo_subset_Icc_self hz)))
            Ioo_subset_Ico_self)).differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
      have hξ_ioo : ξ ∈ Ioo 0 a := hsub_icc (Ioo_subset_Icc_self hξ)
      have hξ_lt_δ : ξ < δ := (hξ.2.trans_le ht.2).trans_le hvδ
      have hc_le : c ≤ deriv g ξ := by
        rw [← derivWithin_Ico_eq_deriv hξ_ioo]
        exact hge ξ ⟨hξ_ioo.1, hξ_lt_δ⟩ hξ_ioo.2
      rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hc_le
      exact hc_le
  induction j with
  | zero => simp
  | succ j ih =>
    have hgj_u : g^[j] u ∈ Icc u₀ v₀ := hmaps_J.iterate j hu
    have hgj_v : g^[j] v ∈ Icc u₀ v₀ := hmaps_J.iterate j hv
    have hgj_le : g^[j] u ≤ g^[j] v := by
      have h0 : 0 ≤ c ^ j * (v - u) := mul_nonneg (pow_nonneg hc j) (sub_nonneg.mpr huv)
      linarith
    have hnext := hstep _ hgj_u _ hgj_v hgj_le
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hc).trans hnext

/-! ### Kopell's Commutation Lemma ($C^{1+\mathrm{BV}}$ and $C^2$) -/

/-- **Kopell's lemma (contraction $C^{1+\mathrm{BV}}$ core)**: if `f` is an orientation-preserving
contraction on `[0, a)` that is differentiable with positive derivative on `(0, a)` and satisfies
`BoundedVariationOn (log ∘ deriv f) (Ioc 0 x₀)`, and `g` is a $C^1$ map of `[0, a)` into itself
with strictly positive derivative within `[0, a)` that commutes with `f` on `[0, a)` and fixes
`x₀ ∈ (0, a)`, then `g x = x` for every `x ∈ [0, a)`. -/
theorem kopell_lemma_bv_of_contraction {a x₀ : ℝ} {f g : ℝ → ℝ}
    (hf : IsContractionOnHalfOpen a f)
    (hf_diff : ∀ t ∈ Ioo 0 a, DifferentiableAt ℝ f t)
    (hf_pos : ∀ t ∈ Ioo 0 a, 0 < deriv f t)
    (hg_maps : MapsTo g (Ico 0 a) (Ico 0 a))
    (hg_c1 : ContDiffOn ℝ 1 g (Ico 0 a))
    (hg_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin g (Ico 0 a) x)
    (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico 0 a))
    (hx₀ : x₀ ∈ Ioo 0 a) (hgx₀ : g x₀ = x₀)
    (hbv : BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀)) :
    ∀ x ∈ Ico 0 a, g x = x := by
  have hx₀_ico : x₀ ∈ Ico 0 a := Ioo_subset_Ico_self hx₀
  have hfx₀ : f x₀ ∈ Ioo 0 a := hf.mapsTo_Ioo hx₀
  have hfx₀_lt : f x₀ < x₀ := hf.lt_self hx₀
  have hg_mono : StrictMonoOn g (Ico 0 a) := strictMonoOn_Ico_of_derivWithin_pos hg_c1 hg_pos
  have hdg0 : derivWithin g (Ico 0 a) 0 = 1 :=
    derivWithin_zero_eq_one_of_commute hf hg_c1 hcomm hx₀ hgx₀
  have hdg_cont : ContinuousWithinAt (derivWithin g (Ico 0 a)) (Ico 0 a) 0 :=
    ((hg_c1.derivWithin (uniqueDiffOn_Ico (0 : ℝ) a) (m := 0) (by norm_num)).continuousOn)
      0 ⟨le_rfl, hf.pos⟩
  have hsub_fund : Icc (f x₀) x₀ ⊆ Ico 0 a := Icc_subset_Ico hfx₀.1.le hx₀.2
  have hg_maps_fund : MapsTo g (Icc (f x₀) x₀) (Icc (f x₀) x₀) := by
    intro z hz
    have hgf : g (f x₀) = f x₀ := g_fixes_orbit hf.mapsTo hcomm hx₀_ico hgx₀ 1
    exact ⟨hgf ▸ hg_mono.monotoneOn (Ioo_subset_Ico_self hfx₀) (hsub_fund hz) hz.1,
      hgx₀ ▸ hg_mono.monotoneOn (hsub_fund hz) hx₀_ico hz.2⟩
  -- Step 1: g is the identity on the fundamental interval [f x₀, x₀]
  have hg_fund : ∀ y ∈ Icc (f x₀) x₀, g y = y := by
    intro y hy
    by_contra hne
    set V : ℝ := (eVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀)).toReal
    set C : ℝ := Real.exp V
    have hbound : ∀ m : ℕ, (m : ℝ) * ((1 / 2 : ℝ) * |g y - y|) ≤ C * (x₀ - f x₀) := by
      intro m
      let c : ℝ := 1 - 1 / (2 * ((m : ℝ) + 1))
      have hm1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      have hc_lt_one : c < 1 := by
        dsimp [c]
        have : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
        linarith
      have hfrac_le : (1 : ℝ) / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm1 (by norm_num : (0 : ℝ) < 2)]; linarith
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hpow_ge : (1 / 2 : ℝ) ≤ c ^ m := by
        have hber : 1 + (m : ℝ) * (-(1 / (2 * ((m : ℝ) + 1)))) ≤
            (1 + (-(1 / (2 * ((m : ℝ) + 1))))) ^ m :=
          one_add_mul_le_pow (by linarith) m
        have hceq : 1 + (-(1 / (2 * ((m : ℝ) + 1)))) = c := by dsimp [c]; ring
        rw [hceq] at hber
        have hfrac : (m : ℝ) / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm1 (by norm_num : (0 : ℝ) < 2)]; linarith
        have heq : 1 + (m : ℝ) * (-(1 / (2 * ((m : ℝ) + 1)))) =
            1 - (m : ℝ) / (2 * ((m : ℝ) + 1)) := by ring
        linarith
      have hdg_ev : ∀ᶠ t in 𝓝[Ico 0 a] 0, c < derivWithin g (Ico 0 a) t :=
        hdg_cont.tendsto.eventually (Ioi_mem_nhds (hdg0.symm ▸ hc_lt_one))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdg_ev
      obtain ⟨δ, hδ_pos, hδ⟩ := hdg_ev
      obtain ⟨N, hN⟩ := ((hf.tendsto_iterate_zero hx₀).eventually (Iio_mem_nhds hδ_pos)).exists
      have hmaps_JN : MapsTo g (Icc (f^[N + 1] x₀) (f^[N] x₀))
          (Icc (f^[N + 1] x₀) (f^[N] x₀)) := by
        intro z hz
        have hsub_N : Icc (f^[N + 1] x₀) (f^[N] x₀) ⊆ Ico 0 a := fun t ht ↦
          ⟨(hf.iterate_mem_Ioo (N + 1) hx₀).1.le.trans ht.1,
            ht.2.trans_lt (hf.iterate_mem_Ioo N hx₀).2⟩
        exact ⟨g_fixes_orbit hf.mapsTo hcomm hx₀_ico hgx₀ (N + 1) ▸
            hg_mono.monotoneOn (Ioo_subset_Ico_self (hf.iterate_mem_Ioo (N + 1) hx₀))
              (hsub_N hz) hz.1,
          g_fixes_orbit hf.mapsTo hcomm hx₀_ico hgx₀ N ▸
            hg_mono.monotoneOn (hsub_N hz) (Ioo_subset_Ico_self (hf.iterate_mem_Ioo N hx₀)) hz.2⟩
      have hge_c : ∀ t ∈ Ioo 0 δ, t < a → c ≤ derivWithin g (Ico 0 a) t := fun t ht hta ↦
        (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ⟨ht.1.le, hta⟩).le
      have hfN_diff : ∀ t ∈ Ioo 0 a, DifferentiableAt ℝ (f^[N]) t := fun t ht ↦
        (hasDerivAt_iterate_eq_prod hf.mapsTo_Ioo hf_diff N ht).differentiableAt
      have hfN_cont : ContinuousOn (f^[N]) (Icc (f x₀) x₀) := fun t ht ↦
        (hfN_diff t ⟨hfx₀.1.trans_le ht.1, ht.2.trans_lt hx₀.2⟩).continuousAt.continuousWithinAt
      have hfN_diffOn : DifferentiableOn ℝ (f^[N]) (Ioo (f x₀) x₀) := fun t ht ↦
        (hfN_diff t ⟨hfx₀.1.trans ht.1, ht.2.trans hx₀.2⟩).differentiableWithinAt
      obtain ⟨ξ, hξ, hslope_full⟩ := exists_deriv_eq_slope (f^[N]) hfx₀_lt hfN_cont hfN_diffOn
      have hξ_mem : ξ ∈ Icc (f x₀) x₀ := Ioo_subset_Icc_self hξ
      have hstep_ratio_rev : ∀ u v : ℝ, u ∈ Icc (f x₀) x₀ → v ∈ Icc (f x₀) x₀ → u < v →
          f^[N] x₀ - f^[N] (f x₀) ≤ C * (x₀ - f x₀) / (v - u) * (f^[N] v - f^[N] u) := by
        intro u v hu hv huv
        obtain ⟨η, hη, hslope_uv⟩ := exists_deriv_eq_slope (f^[N]) huv
          (hfN_cont.mono (Icc_subset_Icc hu.1 hv.2)) (hfN_diffOn.mono (Ioo_subset_Ioo hu.1 hv.2))
        have hη_mem : η ∈ Icc (f x₀) x₀ := Icc_subset_Icc hu.1 hv.2 (Ioo_subset_Icc_self hη)
        have hdη_pos : 0 < deriv (f^[N]) η :=
          deriv_iterate_pos hf.mapsTo_Ioo hf_diff hf_pos N
            ⟨hfx₀.1.trans_le hη_mem.1, hη_mem.2.trans_lt hx₀.2⟩
        have hder_le : deriv (f^[N]) ξ ≤ C * deriv (f^[N]) η := (div_le_iff₀ hdη_pos).mp
          (deriv_iterate_div_le_exp_eVariationOn hf hx₀ hf_diff hf_pos hbv N hξ_mem hη_mem)
        have huv_eq : f^[N] v - f^[N] u = deriv (f^[N]) η * (v - u) := by
          rw [hslope_uv, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
        have hfull_eq : f^[N] x₀ - f^[N] (f x₀) = deriv (f^[N]) ξ * (x₀ - f x₀) := by
          rw [hslope_full, div_mul_cancel₀ _ (sub_ne_zero.mpr hfx₀_lt.ne')]
        have hrhs : C * (x₀ - f x₀) / (v - u) * (f^[N] v - f^[N] u) =
            C * deriv (f^[N]) η * (x₀ - f x₀) := by
          rw [huv_eq]; field_simp [sub_ne_zero.mpr huv.ne']
        rw [hfull_eq, hrhs]
        exact mul_le_mul_of_nonneg_right hder_le (sub_nonneg.mpr hfx₀_lt.le)
      have hfN_mono := (hf.strictMonoOn_iterate N).monotoneOn
      have hfN_mem_J : ∀ z ∈ Icc (f x₀) x₀, f^[N] z ∈ Icc (f^[N + 1] x₀) (f^[N] x₀) := fun z hz ↦
        ⟨Function.iterate_succ_apply f N x₀ ▸
          hfN_mono (Ioo_subset_Ico_self hfx₀) (hsub_fund hz) hz.1,
          hfN_mono (hsub_fund hz) hx₀_ico hz.2⟩
      have hlow_half : ∀ (j : ℕ), j ≤ m → ∀ u v : ℝ, u ∈ Icc (f x₀) x₀ → v ∈ Icc (f x₀) x₀ →
          u ≤ v → (1 / 2 : ℝ) * (f^[N] v - f^[N] u) ≤ g^[j] (f^[N] v) - g^[j] (f^[N] u) := by
        intro j hjm u v hu hv huv
        have hpow : (1 / 2 : ℝ) ≤ c ^ j :=
          hpow_ge.trans (pow_le_pow_of_le_one hc_pos.le hc_lt_one.le hjm)
        have hle_N : f^[N] u ≤ f^[N] v := hfN_mono (hsub_fund hu) (hsub_fund hv) huv
        exact (mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hle_N)).trans
          (lower_bound_iterate_of_derivWithin_ge hg_c1 hc_pos.le hge_c
            (hf.iterate_mem_Ioo (N + 1) hx₀).1 (hf.iterate_mem_Ioo N hx₀).2 hN.le hmaps_JN
            j (hfN_mem_J _ hu) (hfN_mem_J _ hv) hle_N)
      have hfinish : ∀ u v : ℝ, u ∈ Icc (f x₀) x₀ → v ∈ Icc (f x₀) x₀ → u < v →
          (m : ℝ) * ((1 / 2 : ℝ) * (f^[N] v - f^[N] u)) ≤ f^[N] x₀ - f^[N] (f x₀) →
          (m : ℝ) * ((1 / 2 : ℝ) * (v - u)) ≤ C * (x₀ - f x₀) := by
        intro u v hu hv huv hsum_le
        have hpos_diff : 0 < f^[N] v - f^[N] u :=
          sub_pos.mpr (hf.strictMonoOn_iterate N (hsub_fund hu) (hsub_fund hv) huv)
        have hcomb := hsum_le.trans (hstep_ratio_rev u v hu hv huv)
        have hdiv : (m : ℝ) * (1 / 2 : ℝ) ≤ C * (x₀ - f x₀) / (v - u) :=
          le_of_mul_le_mul_right (by linarith) hpos_diff
        have hmul := (le_div_iff₀ (sub_pos.mpr huv)).mp hdiv
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have habs_eq : |g y - y| = y - g y := by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        rw [habs_eq]
        refine hfinish (g y) y (hg_maps_fund hy) hy hlt ?_
        calc (m : ℝ) * ((1 / 2 : ℝ) * (f^[N] y - f^[N] (g y)))
            = ∑ _j ∈ Finset.range m, ((1 / 2 : ℝ) * (f^[N] y - f^[N] (g y))) := by simp
          _ ≤ ∑ j ∈ Finset.range m, (f^[N] (g^[j] y) - f^[N] (g^[j + 1] y)) :=
              Finset.sum_le_sum fun j hj ↦ by
                rw [iterate_iterate_comm_eqOn hf.mapsTo hg_maps hcomm N j (hsub_fund hy),
                  Function.iterate_succ_apply,
                  iterate_iterate_comm_eqOn hf.mapsTo hg_maps hcomm N j
                    (hsub_fund (hg_maps_fund hy))]
                exact hlow_half j (Finset.mem_range.mp hj).le (g y) y (hg_maps_fund hy) hy hlt.le
          _ = f^[N] y - f^[N] (g^[m] y) := by
              rw [Finset.sum_range_sub' (fun j ↦ f^[N] (g^[j] y)) m, Function.iterate_zero_apply]
          _ ≤ f^[N] x₀ - f^[N] (f x₀) := by
              have h1 := (hfN_mem_J y hy).2
              have h2 := (hfN_mem_J _ (hg_maps_fund.iterate m hy)).1
              rw [Function.iterate_succ_apply] at h2
              linarith
      · have habs_eq : |g y - y| = g y - y := abs_of_pos (sub_pos.mpr hgt)
        rw [habs_eq]
        refine hfinish y (g y) hy (hg_maps_fund hy) hgt ?_
        calc (m : ℝ) * ((1 / 2 : ℝ) * (f^[N] (g y) - f^[N] y))
            = ∑ _j ∈ Finset.range m, ((1 / 2 : ℝ) * (f^[N] (g y) - f^[N] y)) := by simp
          _ ≤ ∑ j ∈ Finset.range m, (f^[N] (g^[j + 1] y) - f^[N] (g^[j] y)) :=
              Finset.sum_le_sum fun j hj ↦ by
                rw [Function.iterate_succ_apply,
                  iterate_iterate_comm_eqOn hf.mapsTo hg_maps hcomm N j
                    (hsub_fund (hg_maps_fund hy)),
                  iterate_iterate_comm_eqOn hf.mapsTo hg_maps hcomm N j (hsub_fund hy)]
                exact hlow_half j (Finset.mem_range.mp hj).le y (g y) hy (hg_maps_fund hy) hgt.le
          _ = f^[N] (g^[m] y) - f^[N] y := by
              rw [Finset.sum_range_sub (fun j ↦ f^[N] (g^[j] y)) m, Function.iterate_zero_apply]
          _ ≤ f^[N] x₀ - f^[N] (f x₀) := by
              have h1 := (hfN_mem_J _ (hg_maps_fund.iterate m hy)).2
              have h2 := (hfN_mem_J y hy).1
              rw [Function.iterate_succ_apply] at h2
              linarith
    have hpos_step : 0 < (1 / 2 : ℝ) * |g y - y| :=
      mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨m, hm⟩ := exists_nat_gt (C * (x₀ - f x₀) / ((1 / 2 : ℝ) * |g y - y|))
    have hlt := (div_lt_iff₀ hpos_step).mp hm
    linarith [hbound m]
  -- Step 2: Extend g = id from [f x₀, x₀] to (0, x₀]
  have hg_ioc : ∀ z ∈ Ioc 0 x₀, g z = z := by
    intro z hz
    classical
    have hex_k : ∃ k : ℕ, f^[k] x₀ < z :=
      ((hf.tendsto_iterate_zero hx₀).eventually (Iio_mem_nhds hz.1)).exists
    have hk_lt : f^[Nat.find hex_k] x₀ < z := Nat.find_spec hex_k
    have hk_pos : 0 < Nat.find hex_k := by
      by_contra h0
      have hk0 : Nat.find hex_k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, Function.iterate_zero_apply] at hk_lt
      linarith [hz.2]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hfn1_lt : f^[n + 1] x₀ < z := by rwa [hn] at hk_lt
    have hz_le : z ≤ f^[n] x₀ :=
      le_of_not_gt (Nat.find_min hex_k (by rw [hn]; exact Nat.lt_succ_self n))
    have hcont_fn : ContinuousOn (f^[n]) (Icc (f x₀) x₀) := fun t ht ↦
      (hasDerivAt_iterate_eq_prod hf.mapsTo_Ioo hf_diff n
        ⟨hfx₀.1.trans_le ht.1, ht.2.trans_lt hx₀.2⟩).continuousAt.continuousWithinAt
    have hmem_z : z ∈ Icc (f^[n] (f x₀)) (f^[n] x₀) := by
      rw [← Function.iterate_succ_apply f n x₀]
      exact ⟨hfn1_lt.le, hz_le⟩
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hfx₀_lt.le hcont_fn hmem_z
    rw [← hfw, ← iterate_comm_eqOn hf.mapsTo hcomm n (hsub_fund hw), hg_fund w hw]
  -- Step 3: Extend g = id from (0, x₀] to all of [0, a)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · have hlim_x : Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝[Ico 0 a] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hf.tendsto_iterate_zero hx₀)
        (Eventually.of_forall fun n ↦ Ioo_subset_Ico_self (hf.iterate_mem_Ioo n hx₀))
    have hlim_g : Tendsto (fun n : ℕ ↦ g (f^[n] x₀)) atTop (𝓝 (g 0)) :=
      (hg_c1.continuousOn 0 ⟨le_rfl, hf.pos⟩).tendsto.comp hlim_x
    have heq_seq : (fun n : ℕ ↦ g (f^[n] x₀)) = fun n : ℕ ↦ f^[n] x₀ := by
      funext n
      exact g_fixes_orbit hf.mapsTo hcomm hx₀_ico hgx₀ n
    rw [heq_seq] at hlim_g
    exact tendsto_nhds_unique hlim_g (hf.tendsto_iterate_zero hx₀)
  · obtain ⟨N, hN⟩ := ((hf.tendsto_iterate_zero ⟨hx_pos, hx.2⟩).eventually
      (Iio_mem_nhds hx₀.1)).exists
    have hfNx_mem : f^[N] x ∈ Ioc 0 x₀ :=
      ⟨(hf.iterate_mem_Ioo N ⟨hx_pos, hx.2⟩).1, hN.le⟩
    have hEq : f^[N] (g x) = f^[N] x := by
      rw [iterate_comm_eqOn hf.mapsTo hcomm N hx, hg_ioc _ hfNx_mem]
    exact (hf.strictMonoOn_iterate N).injOn (hg_maps hx) hx hEq

/-- **Kopell's lemma ($C^{1+\mathrm{BV}}$ full form)**: if `f` is an orientation-preserving $C^1$
diffeomorphism of `[0, a)` onto `[0, a)` (`a > 0`) with no fixed points in `(0, a)` and
`BoundedVariationOn (log ∘ deriv f) (Ioc 0 x₀)`, and `g` is an orientation-preserving $C^1$
self-map of `[0, a)` commuting with `f` on `[0, a)` and fixing `x₀ ∈ (0, a)`, then `g x = x` for
every `x ∈ [0, a)`. -/
theorem kopell_lemma_bv {a x₀ : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a)
    (hf_bij : BijOn f (Ico 0 a) (Ico 0 a))
    (hg_maps : MapsTo g (Ico 0 a) (Ico 0 a))
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 a))
    (hg_c1 : ContDiffOn ℝ 1 g (Ico 0 a))
    (hf_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin f (Ico 0 a) x)
    (hg_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin g (Ico 0 a) x)
    (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico 0 a))
    (hf_nofix : ∀ x ∈ Ioo 0 a, f x ≠ x)
    (hx₀ : x₀ ∈ Ioo 0 a) (hgx₀ : g x₀ = x₀)
    (hbv : BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀)) :
    ∀ x ∈ Ico 0 a, g x = x := by
  have hf_mono : StrictMonoOn f (Ico 0 a) := strictMonoOn_Ico_of_derivWithin_pos hf_c1 hf_pos
  have hf0 : f 0 = 0 := by
    obtain ⟨z, hz, hfz⟩ := hf_bij.surjOn ⟨le_rfl, ha⟩
    have hz0 : z = 0 := by
      by_contra hne
      have hlt : f 0 < f z := hf_mono ⟨le_rfl, ha⟩ hz (lt_of_le_of_ne hz.1 (Ne.symm hne))
      linarith [(hf_bij.mapsTo ⟨le_rfl, ha⟩).1]
    calc f 0 = f z := by rw [hz0]
      _ = 0 := hfz
  have hf_diff : ∀ t ∈ Ioo 0 a, DifferentiableAt ℝ f t := fun t ht ↦
    (hf_c1.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
  have hf_pos_ioo : ∀ t ∈ Ioo 0 a, 0 < deriv f t := fun t ht ↦ by
    rw [← derivWithin_Ico_eq_deriv ht]
    exact hf_pos t (Ioo_subset_Ico_self ht)
  have hno_cross : ∀ u ∈ Ioo 0 a, ∀ v ∈ Ioo 0 a, f u < u → v < f v → False := by
    intro u hu v hv hfu hfv
    have hconn : IsPreconnected ((fun t ↦ f t - t) '' Ioo 0 a) :=
      isPreconnected_Ioo.image _ ((hf_c1.continuousOn.mono Ioo_subset_Ico_self).sub continuousOn_id)
    obtain ⟨c, hc, hfc⟩ := hconn.Icc_subset ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (f u - u) (f v - v))
    exact hf_nofix c hc (sub_eq_zero.mp hfc)
  have hsign : (∀ x ∈ Ioo 0 a, f x < x) ∨ (∀ x ∈ Ioo 0 a, x < f x) := by
    rcases lt_or_gt_of_ne (hf_nofix x₀ hx₀) with hlt0 | hgt0
    · exact Or.inl fun x hx ↦ lt_of_not_ge fun hge ↦
        hno_cross x₀ hx₀ x hx hlt0 (lt_of_le_of_ne hge (hf_nofix x hx).symm)
    · exact Or.inr fun x hx ↦ lt_of_not_ge fun hle ↦
        hno_cross x hx x₀ hx₀ (lt_of_le_of_ne hle (hf_nofix x hx)) hgt0
  rcases hsign with hlt | hgt
  · have hcon : IsContractionOnHalfOpen a f :=
      (isContractionOnHalfOpen_iff a f).mpr
        ⟨ha, hf_bij.mapsTo, hf_c1.continuousOn, hf_mono, hf0, hlt⟩
    exact kopell_lemma_bv_of_contraction hcon hf_diff hf_pos_ioo hg_maps hg_c1 hg_pos
      hcomm hx₀ hgx₀ hbv
  · classical
    let fInv : ℝ → ℝ := Function.invFunOn f (Ico 0 a)
    have hinvOn : InvOn fInv f (Ico 0 a) (Ico 0 a) := hf_bij.invOn_invFunOn
    have hfInv_maps : MapsTo fInv (Ico 0 a) (Ico 0 a) :=
      fun y hy ↦ Function.invFunOn_mem (hf_bij.surjOn hy)
    have hfInv_mono : StrictMonoOn fInv (Ico 0 a) := by
      intro x hx y hy hxy
      by_contra hge
      push Not at hge
      have hle := hf_mono.monotoneOn (hfInv_maps hy) (hfInv_maps hx) hge
      rw [hinvOn.2 hx, hinvOn.2 hy] at hle
      linarith
    have hfInv_cont : ContinuousOn fInv (Ico 0 a) := by
      let iso : Ico (0 : ℝ) a ≃o Ico (0 : ℝ) a :=
        { toFun := fun x ↦ ⟨fInv x.1, hfInv_maps x.2⟩
          invFun := fun x ↦ ⟨f x.1, hf_bij.mapsTo x.2⟩
          left_inv := fun x ↦ Subtype.ext (hinvOn.2 x.2)
          right_inv := fun x ↦ Subtype.ext (hinvOn.1 x.2)
          map_rel_iff' := @fun x y ↦ hfInv_mono.le_iff_le x.2 y.2 }
      rw [continuousOn_iff_continuous_domRestrict]
      exact show Continuous (fun x : Ico (0 : ℝ) a ↦ (iso x).1) from
        continuous_subtype_val.comp iso.toHomeomorph.continuous
    have hfInv0 : fInv 0 = 0 := by
      calc fInv 0 = fInv (f 0) := by rw [hf0]
        _ = 0 := hinvOn.1 ⟨le_rfl, ha⟩
    have hfInv_lt : ∀ x ∈ Ioo 0 a, fInv x < x := by
      intro x hx
      have hx_mem : fInv x ∈ Ico 0 a := hfInv_maps (Ioo_subset_Ico_self hx)
      have hx_pos : 0 < fInv x := by
        by_contra hle
        push Not at hle
        have hfx : f (fInv x) = x := hinvOn.2 (Ioo_subset_Ico_self hx)
        rw [le_antisymm hle hx_mem.1, hf0] at hfx
        linarith [hx.1]
      have hlt_img := hgt (fInv x) ⟨hx_pos, hx_mem.2⟩
      rwa [hinvOn.2 (Ioo_subset_Ico_self hx)] at hlt_img
    have hcon_inv : IsContractionOnHalfOpen a fInv :=
      (isContractionOnHalfOpen_iff a fInv).mpr
        ⟨ha, hfInv_maps, hfInv_cont, hfInv_mono, hfInv0, hfInv_lt⟩
    have hfInv_deriv : ∀ y ∈ Ioo 0 a, HasDerivAt fInv (deriv f (fInv y))⁻¹ y := by
      intro y hy
      have hy_mem : fInv y ∈ Ioo 0 a := hcon_inv.mapsTo_Ioo hy
      have hcontAt : ContinuousAt fInv y := hfInv_cont.continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) Ioo_subset_Ico_self)
      refine HasDerivAt.of_local_left_inverse hcontAt (hf_diff _ hy_mem).hasDerivAt
        (hf_pos_ioo _ hy_mem).ne' ?_
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact hinvOn.2 (Ioo_subset_Ico_self ht)
    have hfInv_diff : ∀ y ∈ Ioo 0 a, DifferentiableAt ℝ fInv y := fun y hy ↦
      (hfInv_deriv y hy).differentiableAt
    have hfInv_pos : ∀ y ∈ Ioo 0 a, 0 < deriv fInv y := fun y hy ↦ by
      rw [(hfInv_deriv y hy).deriv]
      exact inv_pos.mpr (hf_pos_ioo _ (hcon_inv.mapsTo_Ioo hy))
    have hcomm_inv : EqOn (fInv ∘ g) (g ∘ fInv) (Ico 0 a) := by
      intro x hx
      dsimp only [Function.comp_apply]
      have hfg : f (fInv (g x)) = f (g (fInv x)) := by
        rw [hinvOn.2 (hg_maps hx), ← Function.comp_apply (f := f),
          hcomm (hfInv_maps hx), Function.comp_apply, hinvOn.2 hx]
      exact hf_bij.injOn (hfInv_maps (hg_maps hx)) (hg_maps (hfInv_maps hx)) hfg
    have hbv_inv : BoundedVariationOn (fun t ↦ Real.log (deriv fInv t)) (Ioc 0 x₀) := by
      have heq : EqOn (fun t ↦ Real.log (deriv fInv t))
          (fun t ↦ -Real.log (deriv f (fInv t))) (Ioc 0 x₀) := fun t ht ↦ by
        dsimp only
        rw [(hfInv_deriv t ⟨ht.1, ht.2.trans_lt hx₀.2⟩).deriv, Real.log_inv]
      have hmaps_ioc : MapsTo fInv (Ioc 0 x₀) (Ioc 0 x₀) := fun t ht ↦
        ⟨(hcon_inv.mapsTo_Ioo ⟨ht.1, ht.2.trans_lt hx₀.2⟩).1,
          (hfInv_lt t ⟨ht.1, ht.2.trans_lt hx₀.2⟩).le.trans ht.2⟩
      have hmono_ioc : MonotoneOn fInv (Ioc 0 x₀) :=
        hfInv_mono.monotoneOn.mono fun t ht ↦ ⟨ht.1.le, ht.2.trans_lt hx₀.2⟩
      have hneg_var : eVariationOn (fun t ↦ -Real.log (deriv f (fInv t))) (Ioc 0 x₀) ≤
          eVariationOn (fun t ↦ Real.log (deriv f (fInv t))) (Ioc 0 x₀) := by
        have hcomp : (fun t ↦ -Real.log (deriv f (fInv t))) =
            (Neg.neg : ℝ → ℝ) ∘ (fun t ↦ Real.log (deriv f (fInv t))) := rfl
        rw [hcomp]
        have hlip : LipschitzOnWith 1 (Neg.neg : ℝ → ℝ) univ := by
          intro x _ y _; simp [edist_dist, Real.dist_eq]
        simpa using hlip.comp_eVariationOn_le (mapsTo_univ _ _)
      have hcomp_var := eVariationOn.comp_le_of_monotoneOn
        (fun t ↦ Real.log (deriv f t)) fInv hmono_ioc hmaps_ioc
      change eVariationOn (fun t ↦ Real.log (deriv fInv t)) (Ioc 0 x₀) ≠ ⊤
      rw [eVariationOn.congr heq]
      exact ne_top_of_le_ne_top hbv (hneg_var.trans hcomp_var)
    exact kopell_lemma_bv_of_contraction hcon_inv hfInv_diff hfInv_pos hg_maps hg_c1 hg_pos
      hcomm_inv hx₀ hgx₀ hbv_inv

/-- **Kopell's lemma ($C^2$ classical form)**: if `f` is an orientation-preserving $C^2$
diffeomorphism of `[0, a)` onto `[0, a)` (`a > 0`) with no fixed points in `(0, a)`, and `g` is an
orientation-preserving $C^1$ self-map of `[0, a)` commuting with `f` on `[0, a)` and fixing some
`x₀ ∈ (0, a)`, then `g x = x` for every `x ∈ [0, a)`. -/
theorem kopell_lemma_c2 {a x₀ : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a)
    (hf_bij : BijOn f (Ico 0 a) (Ico 0 a))
    (hg_maps : MapsTo g (Ico 0 a) (Ico 0 a))
    (hf_c2 : ContDiffOn ℝ 2 f (Ico 0 a))
    (hg_c1 : ContDiffOn ℝ 1 g (Ico 0 a))
    (hf_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin f (Ico 0 a) x)
    (hg_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin g (Ico 0 a) x)
    (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico 0 a))
    (hf_nofix : ∀ x ∈ Ioo 0 a, f x ≠ x)
    (hx₀ : x₀ ∈ Ioo 0 a) (hgx₀ : g x₀ = x₀) :
    ∀ x ∈ Ico 0 a, g x = x :=
  kopell_lemma_bv ha hf_bij hg_maps (hf_c2.of_le (by norm_num)) hg_c1 hf_pos hg_pos
    hcomm hf_nofix hx₀ hgx₀ (boundedVariationOn_log_deriv_of_contDiffOn_two hx₀ hf_c2 hf_pos)

/-- Contrapositive of Kopell's lemma: if a nontrivial orientation-preserving $C^1$ self-map `g`
of `[0, a)` commutes with a fixed-point-free $C^{1+\mathrm{BV}}$ diffeomorphism `f` of `[0, a)`,
then `g` has no fixed points in `(0, a)`. -/
theorem no_interior_fixedPoint_of_commute {a : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a)
    (hf_bij : BijOn f (Ico 0 a) (Ico 0 a))
    (hg_maps : MapsTo g (Ico 0 a) (Ico 0 a))
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 a))
    (hg_c1 : ContDiffOn ℝ 1 g (Ico 0 a))
    (hf_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin f (Ico 0 a) x)
    (hg_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin g (Ico 0 a) x)
    (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico 0 a))
    (hf_nofix : ∀ x ∈ Ioo 0 a, f x ≠ x)
    (hbv : ∀ b ∈ Ioo 0 a, BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 b))
    (hg_nontriv : ∃ x ∈ Ico 0 a, g x ≠ x) :
    ∀ y ∈ Ioo 0 a, g y ≠ y := by
  intro y hy hgy
  obtain ⟨x, hx, hgx⟩ := hg_nontriv
  exact hgx (kopell_lemma_bv ha hf_bij hg_maps hf_c1 hg_c1 hf_pos hg_pos hcomm hf_nofix
    hy hgy (hbv y hy) x hx)

/-! ### General half-open interval `[p, q)` formulation -/

private lemma derivWithin_conj_add {p q t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Ico 0 (q - p))
    (hf_diff : DifferentiableWithinAt ℝ f (Ico p q) (t + p)) :
    derivWithin (fun u ↦ f (u + p) - p) (Ico 0 (q - p)) t =
      derivWithin f (Ico p q) (t + p) := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + p) (Ico 0 (q - p)) (Ico p q) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hadd : HasDerivWithinAt (fun u : ℝ ↦ u + p) 1 (Ico 0 (q - p)) t :=
    (hasDerivWithinAt_id t (Ico 0 (q - p))).add_const p
  have hcomp : HasDerivWithinAt (fun u ↦ f (u + p) - p)
      (derivWithin f (Ico p q) (t + p) * 1) (Ico 0 (q - p)) t :=
    (hf_diff.hasDerivWithinAt.comp t hadd hmaps).sub_const p
  simpa using hcomp.derivWithin (uniqueDiffOn_Ico (0 : ℝ) (q - p) t ht)

private lemma deriv_conj_add {p t : ℝ} {f : ℝ → ℝ} (hf_diff : DifferentiableAt ℝ f (t + p)) :
    deriv (fun u ↦ f (u + p) - p) t = deriv f (t + p) := by
  have hcomp : HasDerivAt (fun u ↦ f (u + p) - p) (deriv f (t + p) * 1) t :=
    (hf_diff.hasDerivAt.comp t ((hasDerivAt_id t).add_const p)).sub_const p
  simpa using hcomp.deriv

/-- **Kopell's lemma ($C^{1+\mathrm{BV}}$ on an arbitrary half-open interval `[p, q)`)**:
translation-invariant version on `[p, q)` (`p < q`). -/
theorem kopell_lemma_bv_Ico {p q x₀ : ℝ} {f g : ℝ → ℝ}
    (hpq : p < q)
    (hf_bij : BijOn f (Ico p q) (Ico p q))
    (hg_maps : MapsTo g (Ico p q) (Ico p q))
    (hf_c1 : ContDiffOn ℝ 1 f (Ico p q))
    (hg_c1 : ContDiffOn ℝ 1 g (Ico p q))
    (hf_pos : ∀ x ∈ Ico p q, 0 < derivWithin f (Ico p q) x)
    (hg_pos : ∀ x ∈ Ico p q, 0 < derivWithin g (Ico p q) x)
    (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico p q))
    (hf_nofix : ∀ x ∈ Ioo p q, f x ≠ x)
    (hx₀ : x₀ ∈ Ioo p q) (hgx₀ : g x₀ = x₀)
    (hbv : BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc p x₀)) :
    ∀ x ∈ Ico p q, g x = x := by
  let a := q - p
  have ha : 0 < a := sub_pos.mpr hpq
  let f' : ℝ → ℝ := fun u ↦ f (u + p) - p
  let g' : ℝ → ℝ := fun u ↦ g (u + p) - p
  have hshift_maps : MapsTo (fun u : ℝ ↦ u + p) (Ico 0 a) (Ico p q) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hf'_bij : BijOn f' (Ico 0 a) (Ico 0 a) := by
    refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ h ↦ ?_, fun v hv ↦ ?_⟩
    · have hmem := hf_bij.mapsTo (hshift_maps hu)
      exact ⟨by dsimp [f']; linarith [hmem.1], by dsimp [f', a]; linarith [hmem.2]⟩
    · have hinj := hf_bij.injOn (hshift_maps hu₁) (hshift_maps hu₂) (by dsimp [f'] at h; linarith)
      linarith
    · obtain ⟨z, hz, hfz⟩ := hf_bij.surjOn (hshift_maps hv)
      refine ⟨z - p, ⟨by linarith [hz.1], by dsimp [a]; linarith [hz.2]⟩, ?_⟩
      dsimp [f']; rw [sub_add_cancel, hfz, add_sub_cancel_right]
  have hg'_maps : MapsTo g' (Ico 0 a) (Ico 0 a) := fun u hu ↦ by
    have hmem := hg_maps (hshift_maps hu)
    exact ⟨by dsimp [g']; linarith [hmem.1], by dsimp [g', a]; linarith [hmem.2]⟩
  have hf'_c1 : ContDiffOn ℝ 1 f' (Ico 0 a) :=
    (hf_c1.comp (contDiffOn_id.add contDiffOn_const) hshift_maps).sub contDiffOn_const
  have hg'_c1 : ContDiffOn ℝ 1 g' (Ico 0 a) :=
    (hg_c1.comp (contDiffOn_id.add contDiffOn_const) hshift_maps).sub contDiffOn_const
  have hf'_pos : ∀ u ∈ Ico 0 a, 0 < derivWithin f' (Ico 0 a) u := fun u hu ↦ by
    rw [derivWithin_conj_add hu (hf_c1.differentiableOn (by norm_num) _ (hshift_maps hu))]
    exact hf_pos _ (hshift_maps hu)
  have hg'_pos : ∀ u ∈ Ico 0 a, 0 < derivWithin g' (Ico 0 a) u := fun u hu ↦ by
    rw [derivWithin_conj_add hu (hg_c1.differentiableOn (by norm_num) _ (hshift_maps hu))]
    exact hg_pos _ (hshift_maps hu)
  have hcomm' : EqOn (f' ∘ g') (g' ∘ f') (Ico 0 a) := fun u hu ↦ by
    simp only [Function.comp_apply, f', g', sub_add_cancel]
    have hc : f (g (u + p)) = g (f (u + p)) := hcomm (hshift_maps hu)
    rw [hc]
  have hf'_nofix : ∀ u ∈ Ioo 0 a, f' u ≠ u := fun u hu h ↦
    hf_nofix (u + p) ⟨by linarith [hu.1], by dsimp [a] at hu; linarith [hu.2]⟩
      (by dsimp [f'] at h; linarith)
  have hx₀' : x₀ - p ∈ Ioo 0 a := ⟨by linarith [hx₀.1], by dsimp [a]; linarith [hx₀.2]⟩
  have hgx₀' : g' (x₀ - p) = x₀ - p := by dsimp [g']; rw [sub_add_cancel, hgx₀]
  have hbv' : BoundedVariationOn (fun t ↦ Real.log (deriv f' t)) (Ioc 0 (x₀ - p)) := by
    have heq : EqOn (fun t ↦ Real.log (deriv f' t))
        (fun t ↦ Real.log (deriv f (t + p))) (Ioc 0 (x₀ - p)) := fun t ht ↦ by
      have htp : t + p ∈ Ioo p q := ⟨by linarith [ht.1], by linarith [ht.2, hx₀.2]⟩
      have hdiff : DifferentiableAt ℝ f (t + p) :=
        (hf_c1.differentiableOn (by norm_num)).differentiableAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds htp) Ioo_subset_Ico_self)
      dsimp only [f']
      rw [deriv_conj_add hdiff]
    change eVariationOn (fun t ↦ Real.log (deriv f' t)) (Ioc 0 (x₀ - p)) ≠ ⊤
    rw [eVariationOn.congr heq]
    refine ne_top_of_le_ne_top hbv
      (eVariationOn.comp_le_of_monotoneOn (fun s ↦ Real.log (deriv f s)) (fun t ↦ t + p)
        (fun _ _ _ _ h ↦ by linarith) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hres := kopell_lemma_bv ha hf'_bij hg'_maps hf'_c1 hg'_c1 hf'_pos hg'_pos
    hcomm' hf'_nofix hx₀' hgx₀' hbv'
  intro x hx
  have h := hres (x - p) ⟨by linarith [hx.1], by dsimp [a]; linarith [hx.2]⟩
  dsimp [g'] at h
  rw [sub_add_cancel] at h
  linarith

/-- **Kopell's lemma ($C^2$ on an arbitrary half-open interval `[p, q)`)**: translation-invariant
$C^2$ version on `[p, q)` (`p < q`). -/
theorem kopell_lemma_c2_Ico {p q x₀ : ℝ} {f g : ℝ → ℝ}
    (hpq : p < q)
    (hf_bij : BijOn f (Ico p q) (Ico p q))
    (hg_maps : MapsTo g (Ico p q) (Ico p q))
    (hf_c2 : ContDiffOn ℝ 2 f (Ico p q))
    (hg_c1 : ContDiffOn ℝ 1 g (Ico p q))
    (hf_pos : ∀ x ∈ Ico p q, 0 < derivWithin f (Ico p q) x)
    (hg_pos : ∀ x ∈ Ico p q, 0 < derivWithin g (Ico p q) x)
    (hcomm : EqOn (f ∘ g) (g ∘ f) (Ico p q))
    (hf_nofix : ∀ x ∈ Ioo p q, f x ≠ x)
    (hx₀ : x₀ ∈ Ioo p q) (hgx₀ : g x₀ = x₀) :
    ∀ x ∈ Ico p q, g x = x := by
  let a := q - p
  let f' : ℝ → ℝ := fun u ↦ f (u + p) - p
  have hshift_maps : MapsTo (fun u : ℝ ↦ u + p) (Ico 0 a) (Ico p q) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hf'_c2 : ContDiffOn ℝ 2 f' (Ico 0 a) :=
    (hf_c2.comp (contDiffOn_id.add contDiffOn_const) hshift_maps).sub contDiffOn_const
  have hf'_pos : ∀ u ∈ Ico 0 a, 0 < derivWithin f' (Ico 0 a) u := fun u hu ↦ by
    rw [derivWithin_conj_add hu (hf_c2.differentiableOn (by norm_num) _ (hshift_maps hu))]
    exact hf_pos _ (hshift_maps hu)
  have hx₀' : x₀ - p ∈ Ioo 0 a := ⟨by linarith [hx₀.1], by dsimp [a]; linarith [hx₀.2]⟩
  have hbv' := boundedVariationOn_log_deriv_of_contDiffOn_two hx₀' hf'_c2 hf'_pos
  have hbv : BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc p x₀) := by
    have heq : EqOn (fun t ↦ Real.log (deriv f t))
        (fun t ↦ Real.log (deriv f' (t - p))) (Ioc p x₀) := fun t ht ↦ by
      have ht_ioo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans_lt hx₀.2⟩
      have hdiff : DifferentiableAt ℝ f (t - p + p) := by
        rw [sub_add_cancel]
        exact (hf_c2.differentiableOn (by norm_num)).differentiableAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_ioo) Ioo_subset_Ico_self)
      dsimp only [f']
      rw [deriv_conj_add hdiff, sub_add_cancel]
    change eVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc p x₀) ≠ ⊤
    rw [eVariationOn.congr heq]
    refine ne_top_of_le_ne_top hbv'
      (eVariationOn.comp_le_of_monotoneOn (fun u ↦ Real.log (deriv f' u)) (fun t ↦ t - p)
        (fun _ _ _ _ h ↦ by linarith) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact kopell_lemma_bv_Ico hpq hf_bij hg_maps (hf_c2.of_le (by norm_num)) hg_c1
    hf_pos hg_pos hcomm hf_nofix hx₀ hgx₀ hbv

/-! ### Applications to abelian subgroups and H\"older--Archimedean ordering -/

/-- **Freeness of abelian $C^{1+\mathrm{BV}}$ interval actions**: if a commutative group `G`
acts faithfully on `[p, q)` (`p < q`) by orientation-preserving $C^1$ diffeomorphisms and some
element `f₀ ∈ G` has no fixed points in `(p, q)` with `log ∘ deriv (ρ f₀)` of bounded variation on
`(p, b]` for every `b ∈ (p, q)`, then `G` acts freely on `(p, q)`. -/
theorem free_action_Ioo_of_commGroup_bv {G : Type*} [CommGroup G] {p q : ℝ} (hpq : p < q)
    (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g : G, (∀ x ∈ Ico p q, ρ g x = x) → g = 1)
    (hbij : ∀ g : G, BijOn (ρ g) (Ico p q) (Ico p q))
    (hc1 : ∀ g : G, ContDiffOn ℝ 1 (ρ g) (Ico p q))
    (hpos : ∀ g : G, ∀ x ∈ Ico p q, 0 < derivWithin (ρ g) (Ico p q) x)
    {f₀ : G} (hf₀_nofix : ∀ x ∈ Ioo p q, ρ f₀ x ≠ x)
    (hf₀_bv : ∀ b ∈ Ioo p q, BoundedVariationOn (fun t ↦ Real.log (deriv (ρ f₀) t)) (Ioc p b)) :
    ∀ g : G, ∀ x ∈ Ioo p q, ρ g x = x → g = 1 := by
  intro g x hx hgx
  have hcomm : EqOn (⇑(ρ f₀) ∘ ⇑(ρ g)) (⇑(ρ g) ∘ ⇑(ρ f₀)) (Ico p q) := fun t _ ↦ by
    change (ρ f₀ * ρ g) t = (ρ g * ρ f₀) t
    rw [← map_mul, ← map_mul, mul_comm]
  exact hfaith g (kopell_lemma_bv_Ico hpq (hbij f₀) (hbij g).mapsTo (hc1 f₀) (hc1 g)
    (hpos f₀) (hpos g) hcomm hf₀_nofix hx hgx (hf₀_bv x hx))

/-- **Freeness of abelian $C^2$ interval actions**: any faithful abelian group action on `[p, q)`
by orientation-preserving $C^2$ diffeomorphisms in which at least one element has no interior fixed
point acts freely on `(p, q)`. -/
theorem free_action_Ioo_of_commGroup_c2 {G : Type*} [CommGroup G] {p q : ℝ} (hpq : p < q)
    (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g : G, (∀ x ∈ Ico p q, ρ g x = x) → g = 1)
    (hbij : ∀ g : G, BijOn (ρ g) (Ico p q) (Ico p q))
    (hc2 : ∀ g : G, ContDiffOn ℝ 2 (ρ g) (Ico p q))
    (hpos : ∀ g : G, ∀ x ∈ Ico p q, 0 < derivWithin (ρ g) (Ico p q) x)
    {f₀ : G} (hf₀_nofix : ∀ x ∈ Ioo p q, ρ f₀ x ≠ x) :
    ∀ g : G, ∀ x ∈ Ioo p q, ρ g x = x → g = 1 := by
  intro g x hx hgx
  have hcomm : EqOn (⇑(ρ f₀) ∘ ⇑(ρ g)) (⇑(ρ g) ∘ ⇑(ρ f₀)) (Ico p q) := fun t _ ↦ by
    change (ρ f₀ * ρ g) t = (ρ g * ρ f₀) t
    rw [← map_mul, ← map_mul, mul_comm]
  exact hfaith g (kopell_lemma_c2_Ico hpq (hbij f₀) (hbij g).mapsTo (hc2 f₀)
    ((hc2 g).of_le (by norm_num)) (hpos f₀) (hpos g) hcomm hf₀_nofix hx hgx)

private lemma free_action_order_independent {G : Type*} [Group G] {p q : ℝ}
    (ρ : G →* Equiv.Perm ℝ)
    (hcont : ∀ g : G, ContinuousOn (ρ g) (Ioo p q))
    (hfree : ∀ g : G, ∀ x ∈ Ioo p q, ρ g x = x → g = 1)
    {g h : G} {x y : ℝ} (hx : x ∈ Ioo p q) (hy : y ∈ Ioo p q) (hlt : ρ g x < ρ h x) :
    ρ g y < ρ h y := by
  have hne : g ≠ h := by rintro rfl; exact lt_irrefl _ hlt
  have hne_pt : ∀ z ∈ Ioo p q, ρ g z ≠ ρ h z := fun z hz heq ↦ by
    have hfix : ρ (h⁻¹ * g) z = z := by
      rw [map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply, heq, Equiv.Perm.inv_def]
      exact (ρ h).symm_apply_apply z
    exact hne (inv_mul_eq_one.mp (hfree (h⁻¹ * g) z hz hfix)).symm
  by_contra hge
  push Not at hge
  have hgt : ρ h y < ρ g y := lt_of_le_of_ne hge (hne_pt y hy).symm
  have hconn : IsPreconnected ((fun t ↦ ρ h t - ρ g t) '' Ioo p q) :=
    isPreconnected_Ioo.image _ ((hcont h).sub (hcont g))
  obtain ⟨c, hc, hfc⟩ := hconn.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (ρ h y - ρ g y) (ρ h x - ρ g x))
  exact hne_pt c hc (sub_eq_zero.mp hfc).symm

/-- **Canonical bi-invariant Archimedean linear order from a free interval action**:
any group `G` acting continuously, strictly monotonically, and freely on an open interval `(p, q)`
inherits a canonical bi-invariant Archimedean linear order characterized at any basepoint
`x₀ ∈ (p, q)` by `g ≤ h ↔ ρ g x₀ ≤ ρ h x₀`. -/
theorem exists_archimedean_linearOrder_of_free_action {G : Type*} [Group G] {p q x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo p q) (ρ : G →* Equiv.Perm ℝ)
    (hmaps : ∀ g : G, MapsTo (ρ g) (Ioo p q) (Ioo p q))
    (hcont : ∀ g : G, ContinuousOn (ρ g) (Ioo p q))
    (hmono : ∀ g : G, StrictMonoOn (ρ g) (Ioo p q))
    (hfree : ∀ g : G, ∀ x ∈ Ioo p q, ρ g x = x → g = 1) :
    ∃ inst : LinearOrder G,
      (∀ g h : G, @LE.le G inst.toLE g h ↔ ρ g x₀ ≤ ρ h x₀) ∧
      (@MulLeftMono G _ inst.toLE ∧ @MulRightMono G _ inst.toLE) ∧
      (∀ g h : G, @LT.lt G inst.toLT 1 g → ∃ n : ℕ, @LE.le G inst.toLE h (g ^ n)) := by
  classical
  have heq_of_pt : ∀ {g h : G} {y : ℝ}, y ∈ Ioo p q → ρ g y = ρ h y → g = h := by
    intro g h y hy heq
    have hfix : ρ (h⁻¹ * g) y = y := by
      rw [map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply, heq, Equiv.Perm.inv_def]
      exact (ρ h).symm_apply_apply y
    exact (inv_mul_eq_one.mp (hfree _ y hy hfix)).symm
  have hle_imp : ∀ {g h : G} {y z : ℝ}, y ∈ Ioo p q → z ∈ Ioo p q →
      ρ g y ≤ ρ h y → ρ g z ≤ ρ h z := by
    intro g h y z hy hz hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hgh := heq_of_pt hy heq
      subst hgh
      exact le_rfl
    · exact (free_action_order_independent ρ hcont hfree hy hz hlt).le
  have hinj : Function.Injective (fun g : G ↦ ρ g x₀) := fun _ _ heq ↦ heq_of_pt hx₀ heq
  let instLO : LinearOrder G := LinearOrder.lift' (fun g : G ↦ ρ g x₀) hinj
  refine ⟨instLO, fun g h ↦ Iff.rfl, ⟨⟨fun c a b hab ↦ ?_⟩, ⟨fun c a b hab ↦ ?_⟩⟩, ?_⟩
  · change ρ (c * a) x₀ ≤ ρ (c * b) x₀
    rw [map_mul, map_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Function.comp_apply]
    exact (hmono c).monotoneOn (hmaps a hx₀) (hmaps b hx₀) hab
  · change ρ (a * c) x₀ ≤ ρ (b * c) x₀
    rw [map_mul, map_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Function.comp_apply]
    exact hle_imp hx₀ (hmaps c hx₀) hab
  · intro g h h1g
    have h1g' : x₀ < ρ g x₀ := by change ρ 1 x₀ < ρ g x₀ at h1g; simpa using h1g
    have hiter_mem : ∀ n : ℕ, (⇑(ρ g))^[n] x₀ ∈ Ioo p q := fun n ↦ (hmaps g).iterate n hx₀
    have hstrict_mono_seq : StrictMono (fun n : ℕ ↦ (⇑(ρ g))^[n] x₀) :=
      strictMono_nat_of_lt_succ fun n ↦ by
        rw [Function.iterate_succ_apply']
        have hstep : ρ 1 ((⇑(ρ g))^[n] x₀) < ρ g ((⇑(ρ g))^[n] x₀) :=
          free_action_order_independent ρ hcont hfree hx₀ (hiter_mem n) (by simpa using h1g')
        simpa using hstep
    by_contra hnot
    push Not at hnot
    have hle_h : ∀ n : ℕ, (⇑(ρ g))^[n] x₀ ≤ ρ h x₀ := fun n ↦ by
      have hlt : ρ (g ^ n) x₀ < ρ h x₀ := hnot n
      rw [map_pow, Equiv.Perm.coe_pow] at hlt
      exact hlt.le
    have hbdd : BddAbove (range (fun n : ℕ ↦ (⇑(ρ g))^[n] x₀)) :=
      ⟨ρ h x₀, by rintro _ ⟨n, rfl⟩; exact hle_h n⟩
    set L : ℝ := ⨆ n : ℕ, (⇑(ρ g))^[n] x₀
    have hlim : Tendsto (fun n : ℕ ↦ (⇑(ρ g))^[n] x₀) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hstrict_mono_seq.monotone hbdd
    have hLx₀ : x₀ ≤ L := by simpa using le_ciSup hbdd 0
    have hL_mem : L ∈ Ioo p q := ⟨hx₀.1.trans_le hLx₀, (ciSup_le hle_h).trans_lt (hmaps h hx₀).2⟩
    have hglim : Tendsto (fun n : ℕ ↦ ρ g ((⇑(ρ g))^[n] x₀)) atTop (𝓝 (ρ g L)) :=
      (hcont g L hL_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall hiter_mem))
    have hshift : Tendsto (fun n : ℕ ↦ ρ g ((⇑(ρ g))^[n] x₀)) atTop (𝓝 L) := by
      have heq : (fun n : ℕ ↦ ρ g ((⇑(ρ g))^[n] x₀)) = fun n : ℕ ↦ (⇑(ρ g))^[n + 1] x₀ :=
        funext fun n ↦ (Function.iterate_succ_apply' (⇑(ρ g)) n x₀).symm
      rw [heq]
      exact hlim.comp (tendsto_add_atTop_nat 1)
    have hg1 : g = 1 := hfree g L hL_mem (tendsto_nhds_unique hglim hshift)
    subst hg1
    simp at h1g'

/-- **H\"older's embedding theorem for free commutative interval actions**: any commutative group
`G` acting continuously, strictly monotonically, and freely on an open interval `(p, q)` admits
a group homomorphism `φ : G →* Multiplicative ℝ` that is an order embedding with respect to the
orbit order at any basepoint `x₀ ∈ (p, q)` (and is therefore injective). -/
theorem exists_orderEmbedding_real_of_free_action {G : Type*} [CommGroup G] {p q x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo p q) (ρ : G →* Equiv.Perm ℝ)
    (hmaps : ∀ g : G, MapsTo (ρ g) (Ioo p q) (Ioo p q))
    (hcont : ∀ g : G, ContinuousOn (ρ g) (Ioo p q))
    (hmono : ∀ g : G, StrictMonoOn (ρ g) (Ioo p q))
    (hfree : ∀ g : G, ∀ x ∈ Ioo p q, ρ g x = x → g = 1) :
    ∃ φ : G →* Multiplicative ℝ, Function.Injective φ ∧
      ∀ g h : G, ρ g x₀ ≤ ρ h x₀ ↔
        Multiplicative.toAdd (φ g) ≤ Multiplicative.toAdd (φ h) := by
  obtain ⟨instLO, hle_iff, ⟨hleft, hright⟩, harch⟩ :=
    exists_archimedean_linearOrder_of_free_action hx₀ ρ hmaps hcont hmono hfree
  let _ : LinearOrder G := instLO
  have _ : IsOrderedMonoid G :=
    { mul_le_mul_left := fun _ _ hab c ↦ hright.elim c hab
      mul_le_mul_right := fun _ _ hab c ↦ hleft.elim c hab }
  by_cases htriv : ∀ g : G, g = 1
  · exact ⟨1, fun g h _ ↦ by rw [htriv g, htriv h], fun g h ↦ by rw [htriv g, htriv h]; simp⟩
  · push Not at htriv
    obtain ⟨g₀, hg₀⟩ := htriv
    obtain ⟨a, ha⟩ : ∃ a : G, (1 : G) < a := by
      rcases lt_or_gt_of_ne hg₀ with hlt | hgt
      · exact ⟨g₀⁻¹, one_lt_inv'.mpr hlt⟩
      · exact ⟨g₀, hgt⟩
    have hupper : ∀ g : G, ∃ m : ℤ, g ≤ a ^ m := fun g ↦ by
      obtain ⟨n, hn⟩ := harch a g ha
      exact ⟨(n : ℤ), by simpa using hn⟩
    have hlower : ∀ g : G, ∃ k : ℤ, a ^ k ≤ g := fun g ↦ by
      obtain ⟨n, hn⟩ := harch a g⁻¹ ha
      refine ⟨-(n : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      exact inv_le_of_inv_le' hn
    have ha_zpow_mono : StrictMono (fun m : ℤ ↦ a ^ m) := by
      intro m n hmn
      have hpos : (1 : G) < a ^ (n - m) := by
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn.le)
        have hk_pos : 0 < k := by omega
        rw [hk, zpow_natCast]; exact one_lt_pow' ha hk_pos.ne'
      have hmul : 1 * a ^ m < a ^ (n - m) * a ^ m := mul_lt_mul_left hpos (a ^ m)
      rwa [one_mul, ← zpow_add, sub_add_cancel] at hmul
    let S : G → Set ℝ := fun g ↦
      {r : ℝ | ∃ (m : ℤ) (n : ℕ), 0 < n ∧ a ^ m ≤ g ^ n ∧ r = (m : ℝ) / n}
    have hS_ne : ∀ g : G, (S g).Nonempty := fun g ↦ by
      obtain ⟨m, hm⟩ := hlower g
      exact ⟨(m : ℝ) / 1, m, 1, Nat.one_pos, by simpa using hm, by simp⟩
    have hS_bdd : ∀ g : G, BddAbove (S g) := fun g ↦ by
      obtain ⟨M, hM⟩ := hupper g
      refine ⟨(M : ℝ), ?_⟩
      rintro r ⟨m, n, hn, hle, rfl⟩
      have hgn : g ^ n ≤ a ^ (M * (n : ℤ)) := by
        rw [zpow_mul, zpow_natCast]
        exact pow_le_pow_left' hM n
      have hmM : m ≤ M * (n : ℤ) := ha_zpow_mono.le_iff_le.mp (hle.trans hgn)
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hmM)
    let ψ : G → ℝ := fun g ↦ sSup (S g)
    have hψ_upper : ∀ (g : G) (m : ℤ) (n : ℕ), 0 < n → g ^ n ≤ a ^ m → ψ g ≤ (m : ℝ) / n := by
      intro g m n hn hgn
      refine csSup_le (hS_ne g) ?_
      rintro r ⟨m', n', hn', hm', rfl⟩
      have hpow1 : a ^ (m' * (n : ℤ)) ≤ g ^ (n' * n) := by
        rw [zpow_mul, zpow_natCast, pow_mul]
        exact pow_le_pow_left' hm' n
      have hpow2 : g ^ (n' * n) ≤ a ^ (m * (n' : ℤ)) := by
        rw [zpow_mul, zpow_natCast, mul_comm n' n, pow_mul]
        exact pow_le_pow_left' hgn n'
      have hle_z : m' * (n : ℤ) ≤ m * (n' : ℤ) := ha_zpow_mono.le_iff_le.mp (hpow1.trans hpow2)
      exact (div_le_div_iff₀ (Nat.cast_pos.mpr hn') (Nat.cast_pos.mpr hn)).mpr
        (by exact_mod_cast hle_z)
    have hψ_add_le : ∀ g h : G, ψ g + ψ h ≤ ψ (g * h) := by
      intro g h
      have h1 : ∀ r₁ ∈ S g, ∀ r₂ ∈ S h, r₁ + r₂ ≤ ψ (g * h) := by
        rintro r₁ ⟨m₁, n₁, hn₁, hle₁, rfl⟩ r₂ ⟨m₂, n₂, hn₂, hle₂, rfl⟩
        have hmul_le : a ^ (m₁ * (n₂ : ℤ) + m₂ * (n₁ : ℤ)) ≤ (g * h) ^ (n₁ * n₂) := by
          rw [zpow_add, mul_pow, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          have p1 : (a ^ m₁) ^ n₂ ≤ g ^ (n₁ * n₂) := by
            rw [pow_mul]; exact pow_le_pow_left' hle₁ n₂
          have p2 : (a ^ m₂) ^ n₁ ≤ h ^ (n₁ * n₂) := by
            rw [mul_comm n₁ n₂, pow_mul]; exact pow_le_pow_left' hle₂ n₁
          exact mul_le_mul' p1 p2
        have hmem : ((m₁ * (n₂ : ℤ) + m₂ * (n₁ : ℤ) : ℤ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) ∈ S (g * h) :=
          ⟨m₁ * (n₂ : ℤ) + m₂ * (n₁ : ℤ), n₁ * n₂, Nat.mul_pos hn₁ hn₂, hmul_le, rfl⟩
        have heq : (m₁ : ℝ) / n₁ + (m₂ : ℝ) / n₂ =
            ((m₁ * (n₂ : ℤ) + m₂ * (n₁ : ℤ) : ℤ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ) := by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hn₁.ne', Nat.cast_ne_zero.mpr hn₂.ne']
        rw [heq]
        exact le_csSup (hS_bdd (g * h)) hmem
      have h2 : ∀ r₁ ∈ S g, r₁ + ψ h ≤ ψ (g * h) := fun r₁ hr₁ ↦ by
        have := csSup_le (hS_ne h) fun r₂ hr₂ ↦ le_sub_iff_add_le'.mpr (h1 r₁ hr₁ r₂ hr₂)
        linarith
      have := csSup_le (hS_ne g) fun r₁ hr₁ ↦ le_sub_iff_add_le.mpr (h2 r₁ hr₁)
      linarith
    have hψ_one : ψ 1 = 0 := le_antisymm (by simpa using hψ_upper 1 0 1 Nat.one_pos (by simp))
      (le_csSup (hS_bdd 1) ⟨0, 1, Nat.one_pos, by simp, by simp⟩)
    have hψ_neg_le : ∀ g : G, ψ g + ψ g⁻¹ ≤ 0 := fun g ↦ by
      have h := hψ_add_le g g⁻¹
      rwa [mul_inv_cancel, hψ_one] at h
    have hψ_neg_ge : ∀ g : G, 0 ≤ ψ g + ψ g⁻¹ := by
      intro g
      by_contra hlt
      push Not at hlt
      have hgap : 0 < -(ψ g + ψ g⁻¹) := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / -(ψ g + ψ g⁻¹))
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [hn0, Nat.cast_zero] at hn
        have : (0 : ℝ) < 2 / -(ψ g + ψ g⁻¹) := by positivity
        linarith
      obtain ⟨m, hm⟩ := hlower (g ^ n)
      obtain ⟨M, hM⟩ := hupper (g ^ n)
      obtain ⟨k, hk_le, hk_gt⟩ : ∃ k : ℤ, a ^ k ≤ g ^ n ∧ g ^ n < a ^ (k + 1) := by
        have hbdd_z : ∃ b : ℤ, ∀ k : ℤ, a ^ k ≤ g ^ n → k ≤ b :=
          ⟨M, fun k hk ↦ ha_zpow_mono.le_iff_le.mp (hk.trans hM)⟩
        obtain ⟨k, hk_mem, hk_max⟩ := Int.exists_greatest_of_bdd hbdd_z ⟨m, hm⟩
        refine ⟨k, hk_mem, ?_⟩
        by_contra hge
        push Not at hge
        have hle1 := hk_max (k + 1) hge
        omega
      have hψg_ge : (k : ℝ) / n ≤ ψ g := le_csSup (hS_bdd g) ⟨k, n, hn_pos, hk_le, rfl⟩
      have hinv_le : a ^ (-(k + 1)) ≤ (g⁻¹) ^ n := by
        rw [zpow_neg, inv_pow]; exact inv_le_inv' hk_gt.le
      have hψgi_ge : (-(k + 1) : ℝ) / n ≤ ψ g⁻¹ :=
        le_csSup (hS_bdd g⁻¹) ⟨-(k + 1), n, hn_pos, hinv_le, by push_cast; rfl⟩
      have hsum_ge : -(1 / (n : ℝ)) ≤ ψ g + ψ g⁻¹ := by
        have : (k : ℝ) / n + (-(k + 1) : ℝ) / n = -(1 / (n : ℝ)) := by ring
        linarith
      have hsmall : (2 : ℝ) / n < -(ψ g + ψ g⁻¹) :=
        (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr
          ((div_lt_iff₀ hgap).mp hn |> fun h ↦ by linarith)
      have h1_lt_2 : (1 : ℝ) / n < 2 / n :=
        div_lt_div_of_pos_right (by norm_num) (Nat.cast_pos.mpr hn_pos)
      linarith
    have hψ_inv : ∀ g : G, ψ g⁻¹ = -ψ g := fun g ↦ by linarith [hψ_neg_le g, hψ_neg_ge g]
    have hψ_mul : ∀ g h : G, ψ (g * h) = ψ g + ψ h := fun g h ↦ by
      refine le_antisymm ?_ (hψ_add_le g h)
      have h1 := hψ_add_le (g * h) h⁻¹
      rw [mul_inv_cancel_right, hψ_inv] at h1
      linarith
    have hψ_strictMono : StrictMono ψ := by
      intro g₁ g₂ hlt
      have hpos : (1 : G) < g₁⁻¹ * g₂ := by
        have := mul_lt_mul_left hlt g₁⁻¹
        rwa [mul_inv_cancel, mul_comm] at this
      obtain ⟨n, hn⟩ := harch (g₁⁻¹ * g₂) a hpos
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [hn0, pow_zero] at hn
        exact not_lt_of_ge hn ha
      have hge : (1 : ℝ) / n ≤ ψ (g₁⁻¹ * g₂) :=
        le_csSup (hS_bdd (g₁⁻¹ * g₂)) ⟨1, n, hn_pos, by simpa using hn, by simp⟩
      have hdiv_pos : (0 : ℝ) < 1 / n := by positivity
      rw [hψ_mul, hψ_inv] at hge
      linarith
    let φ : G →* Multiplicative ℝ :=
      { toFun := fun g ↦ Multiplicative.ofAdd (ψ g)
        map_one' := by change Multiplicative.ofAdd (ψ 1) = Multiplicative.ofAdd 0; rw [hψ_one]
        map_mul' := fun g h ↦ by
          change Multiplicative.ofAdd (ψ (g * h)) =
            Multiplicative.ofAdd (ψ g) * Multiplicative.ofAdd (ψ h)
          rw [hψ_mul]; rfl }
    exact ⟨φ, fun g h heq ↦ hψ_strictMono.injective (congrArg Multiplicative.toAdd heq),
      fun g h ↦ (hle_iff g h).symm.trans hψ_strictMono.le_iff_le.symm⟩

/-- **Kopell--H\"older embedding theorem for abelian subgroups of $\mathrm{Diff}_+^2([p, q))$**:
any abelian group `G` acting faithfully on `[p, q)` (`p < q`) by orientation-preserving $C^2$
diffeomorphisms such that some element `f₀ ∈ G` has no fixed points in `(p, q)` admits a
faithful order-preserving group embedding `φ : G →* Multiplicative ℝ`. -/
theorem exists_orderEmbedding_real_of_commGroup_c2 {G : Type*} [CommGroup G] {p q x₀ : ℝ}
    (hpq : p < q) (hx₀ : x₀ ∈ Ioo p q) (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g : G, (∀ x ∈ Ico p q, ρ g x = x) → g = 1)
    (hbij : ∀ g : G, BijOn (ρ g) (Ico p q) (Ico p q))
    (hc2 : ∀ g : G, ContDiffOn ℝ 2 (ρ g) (Ico p q))
    (hpos : ∀ g : G, ∀ x ∈ Ico p q, 0 < derivWithin (ρ g) (Ico p q) x)
    {f₀ : G} (hf₀_nofix : ∀ x ∈ Ioo p q, ρ f₀ x ≠ x) :
    ∃ φ : G →* Multiplicative ℝ, Function.Injective φ ∧
      ∀ g h : G, ρ g x₀ ≤ ρ h x₀ ↔
        Multiplicative.toAdd (φ g) ≤ Multiplicative.toAdd (φ h) := by
  have hfree := free_action_Ioo_of_commGroup_c2 hpq ρ hfaith hbij hc2 hpos hf₀_nofix
  have hmono : ∀ g : G, StrictMonoOn (ρ g) (Ico p q) := fun g ↦
    strictMonoOn_Ico_of_derivWithin_pos ((hc2 g).of_le (by norm_num)) (hpos g)
  have hfix_p : ∀ g : G, ρ g p = p := fun g ↦ by
    obtain ⟨z, hz, hgz⟩ := (hbij g).surjOn ⟨le_rfl, hpq⟩
    have hzp : z = p := by
      by_contra hne
      have himg := hmono g ⟨le_rfl, hpq⟩ hz (lt_of_le_of_ne hz.1 (Ne.symm hne))
      linarith [((hbij g).mapsTo ⟨le_rfl, hpq⟩).1]
    calc ρ g p = ρ g z := by rw [hzp]
      _ = p := hgz
  have hmaps_ioo : ∀ g : G, MapsTo (ρ g) (Ioo p q) (Ioo p q) := fun g x hx ↦
    ⟨hfix_p g ▸ hmono g ⟨le_rfl, hpq⟩ (Ioo_subset_Ico_self hx) hx.1,
      ((hbij g).mapsTo (Ioo_subset_Ico_self hx)).2⟩
  exact exists_orderEmbedding_real_of_free_action hx₀ ρ hmaps_ioo
    (fun g ↦ (hc2 g).continuousOn.mono Ioo_subset_Ico_self)
    (fun g ↦ (hmono g).mono Ioo_subset_Ico_self) hfree

/-! ### Non-vacuity and sharpness counterexamples -/

/-- Explicit $C^\infty$ diffeomorphism `x ↦ x + x(1 - x)(2x - 1) / 8` of `[0, 1)` onto `[0, 1)`
fixing `0`, `1/2`, and `1`, with `g(1/4) ≠ 1/4` and derivative `≥ 7/8 > 0` on `[0, 1]`. -/
noncomputable def interiorFixPolyMap (x : ℝ) : ℝ := x + x * (1 - x) * (2 * x - 1) / 8

lemma interiorFixPolyMap_def (x : ℝ) :
    interiorFixPolyMap x = x + x * (1 - x) * (2 * x - 1) / 8 := by rfl

@[simp, grind =]
lemma interiorFixPolyMap_zero : interiorFixPolyMap 0 = 0 := by simp [interiorFixPolyMap_def]

lemma interiorFixPolyMap_half : interiorFixPolyMap (1 / 2) = 1 / 2 := by
  rw [interiorFixPolyMap_def]; norm_num

@[simp, grind =]
lemma interiorFixPolyMap_one : interiorFixPolyMap 1 = 1 := by simp [interiorFixPolyMap_def]

lemma interiorFixPolyMap_quarter_ne : interiorFixPolyMap (1 / 4) ≠ 1 / 4 := by
  rw [interiorFixPolyMap_def]; norm_num

/-- `interiorFixPolyMap` has global derivative `1 + (-6 x² + 6 x - 1) / 8`. -/
theorem hasDerivAt_interiorFixPolyMap (x : ℝ) :
    HasDerivAt interiorFixPolyMap (1 + (-6 * x ^ 2 + 6 * x - 1) / 8) x := by
  have hpoly : interiorFixPolyMap = fun t : ℝ ↦ t + (-2 * t ^ 3 + 3 * t ^ 2 - t) / 8 := by
    funext t; rw [interiorFixPolyMap_def]; ring
  rw [hpoly]
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h3 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 3) (-6 * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (-2 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1; ring
  exact h1.add (((h3.add h2).sub h1).div_const (8 : ℝ))

/-- `interiorFixPolyMap` has strictly positive derivative on `[0, 1]`. -/
theorem deriv_interiorFixPolyMap_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < deriv interiorFixPolyMap x := by
  rw [(hasDerivAt_interiorFixPolyMap x).deriv]; nlinarith [hx.1, hx.2]

/-- `interiorFixPolyMap` is globally $C^2$ on `ℝ`. -/
theorem contDiff_two_interiorFixPolyMap : ContDiff ℝ 2 interiorFixPolyMap := by
  rw [show interiorFixPolyMap = fun t : ℝ ↦ t + t * (1 - t) * (2 * t - 1) / 8 from
    funext interiorFixPolyMap_def]
  fun_prop

private lemma derivWithin_interiorFixPolyMap_pos {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 < derivWithin interiorFixPolyMap (Ico 0 1) x := by
  rw [((hasDerivAt_interiorFixPolyMap x).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ico (0 : ℝ) 1 x hx), ← (hasDerivAt_interiorFixPolyMap x).deriv]
  exact deriv_interiorFixPolyMap_pos ⟨hx.1, hx.2.le⟩

/-- `interiorFixPolyMap` maps `[0, 1)` bijectively onto `[0, 1)`. -/
theorem bijOn_interiorFixPolyMap_Ico :
    BijOn interiorFixPolyMap (Ico 0 1) (Ico 0 1) := by
  have hmono : StrictMonoOn interiorFixPolyMap (Ico 0 1) :=
    strictMonoOn_Ico_of_derivWithin_pos
      (contDiff_two_interiorFixPolyMap.contDiffOn.of_le (by norm_num))
      fun _ hx ↦ derivWithin_interiorFixPolyMap_pos hx
  have hmaps : MapsTo interiorFixPolyMap (Ico 0 1) (Ico 0 1) := by
    intro x hx
    refine ⟨interiorFixPolyMap_zero ▸ hmono.monotoneOn ⟨le_rfl, zero_lt_one⟩ hx hx.1, ?_⟩
    have hlt1 : interiorFixPolyMap x < interiorFixPolyMap 1 := by
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope interiorFixPolyMap hx.2
        contDiff_two_interiorFixPolyMap.continuous.continuousOn
        (contDiff_two_interiorFixPolyMap.differentiable (by norm_num)).differentiableOn
      have hc_pos := deriv_interiorFixPolyMap_pos ⟨hx.1.trans hc.1.le, hc.2.le⟩
      linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hx.2)).mp (hslope ▸ hc_pos)]
    rwa [interiorFixPolyMap_one] at hlt1
  refine ⟨hmaps, hmono.injOn, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ Icc (interiorFixPolyMap 0) (interiorFixPolyMap 1) := by
    rw [interiorFixPolyMap_zero, interiorFixPolyMap_one]; exact ⟨hy.1, hy.2.le⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one
    contDiff_two_interiorFixPolyMap.continuous.continuousOn hy_mem
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun h1 ↦ by
    rw [h1, interiorFixPolyMap_one] at hfx; linarith [hy.2]
  exact ⟨x, ⟨hx.1, hx1⟩, hfx⟩

/-- `interiorFixPolyMap` maps `[0, 1)` into `[0, 1)`. -/
theorem mapsTo_interiorFixPolyMap_Ico :
    MapsTo interiorFixPolyMap (Ico 0 1) (Ico 0 1) :=
  bijOn_interiorFixPolyMap_Ico.mapsTo

/-- **Non-vacuity of `kopell_lemma_c2` on a parabolic $C^2$ diffeomorphism**: the parabolic
diffeomorphism `parabolicPolyMap` ($f'(0) = 1$) cannot commute on `[0, 1)` with
`interiorFixPolyMap` (which fixes `1/2` but is not the identity). -/
theorem not_commute_parabolicPolyMap_interiorFixPolyMap :
    ¬ EqOn (parabolicPolyMap ∘ interiorFixPolyMap)
        (interiorFixPolyMap ∘ parabolicPolyMap) (Ico 0 1) := by
  intro hcomm
  have hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < derivWithin parabolicPolyMap (Ico 0 1) x := fun x hx ↦ by
    rw [((hasDerivAt_parabolicPolyMap x).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ico (0 : ℝ) 1 x hx), ← (hasDerivAt_parabolicPolyMap x).deriv]
    exact deriv_parabolicPolyMap_pos x
  have hid := kopell_lemma_c2 zero_lt_one bijOn_parabolicPolyMap_Ico mapsTo_interiorFixPolyMap_Ico
    contDiff_two_parabolicPolyMap.contDiffOn
    (contDiff_two_interiorFixPolyMap.contDiffOn.of_le (by norm_num))
    hf_pos (fun _ hx ↦ derivWithin_interiorFixPolyMap_pos hx) hcomm
    (fun x hx ↦ (isContractionOnHalfOpen_parabolicPolyMap.lt_self hx).ne)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) interiorFixPolyMap_half
  exact interiorFixPolyMap_quarter_ne (hid (1 / 4) ⟨by norm_num, by norm_num⟩)

/-- Explicit dyadic orientation-preserving homeomorphism of `[0, 1)` onto `[0, 1)` commuting with
the linear contraction `x ↦ x / 2`, fixing `1 / 2`, and not equal to the identity (`g (3 / 4) =
5 / 8`). On each dyadic interval `[2^n, 2^(n+1))`, it conjugates `t ↦ 1 + (t - 1)²` on `[1, 2)`. -/
noncomputable def dyadicBumpHomeo (x : ℝ) : ℝ :=
  if 0 < x then
    (2 : ℝ) ^ (Int.floor (Real.logb 2 x)) *
      (1 + (x / (2 : ℝ) ^ (Int.floor (Real.logb 2 x)) - 1) ^ 2)
  else 0

lemma dyadicBumpHomeo_def (x : ℝ) :
    dyadicBumpHomeo x =
      if 0 < x then
        (2 : ℝ) ^ (Int.floor (Real.logb 2 x)) *
          (1 + (x / (2 : ℝ) ^ (Int.floor (Real.logb 2 x)) - 1) ^ 2)
      else 0 := by rfl

@[simp, grind =]
lemma dyadicBumpHomeo_zero : dyadicBumpHomeo 0 = 0 := by
  simp [dyadicBumpHomeo_def]

private lemma dyadicBumpHomeo_of_pos {x : ℝ} (hx : 0 < x) :
    dyadicBumpHomeo x = (2 : ℝ) ^ (Int.floor (Real.logb 2 x)) *
      (1 + (x / (2 : ℝ) ^ (Int.floor (Real.logb 2 x)) - 1) ^ 2) := by
  simp [dyadicBumpHomeo_def, hx]

lemma dyadicBumpHomeo_half : dyadicBumpHomeo (1 / 2) = 1 / 2 := by
  rw [dyadicBumpHomeo_of_pos (by norm_num)]
  have hlog : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rw [hlog]; norm_num

lemma dyadicBumpHomeo_three_quarters : dyadicBumpHomeo (3 / 4) = 5 / 8 := by
  rw [dyadicBumpHomeo_of_pos (by norm_num)]
  have hfloor : Int.floor (Real.logb 2 (3 / 4)) = -1 := by
    rw [Int.floor_eq_iff]
    constructor
    · norm_num
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num :
        (1 / 2 : ℝ) ≤ 3 / 4)
      have h2 : Real.logb 2 (1 / 2) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      linarith
    · norm_num
      simpa using Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (by norm_num : (3 / 4 : ℝ) < 1)
  rw [hfloor]; norm_num

/-- **Sharpness counterexample ($C^0$ fails Kopell's lemma)**: `dyadicBumpHomeo` commutes on
`[0, 1)` with the $C^\infty$ linear contraction `x ↦ x / 2`, fixes `1/2 ∈ (0, 1)`, yet satisfies
`dyadicBumpHomeo (3 / 4) = 5 / 8 ≠ 3 / 4`. -/
theorem dyadicBumpHomeo_commutes_half :
    EqOn ((fun x : ℝ ↦ x / 2) ∘ dyadicBumpHomeo)
      (dyadicBumpHomeo ∘ (fun x : ℝ ↦ x / 2)) (Ico 0 1) := by
  intro x hx
  simp only [Function.comp_apply]
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · rw [dyadicBumpHomeo_of_pos hx_pos, dyadicBumpHomeo_of_pos (half_pos hx_pos)]
    have hlog : Real.logb 2 (x / 2) = Real.logb 2 x - 1 := by
      rw [Real.logb_div hx_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    have hfl : Int.floor (Real.logb 2 (x / 2)) = Int.floor (Real.logb 2 x) - 1 := by
      have hsub : Real.logb 2 x - 1 = Real.logb 2 x + ((-1 : ℤ) : ℝ) := by push_cast; ring
      rw [hlog, hsub, Int.floor_add_intCast]; omega
    rw [hfl, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    have hne : (2 : ℝ) ^ (Int.floor (Real.logb 2 x)) ≠ 0 := by positivity
    field_simp [hne]

/-- `dyadicBumpHomeo` is a strictly increasing homeomorphism of `[0, 1)` onto `[0, 1)`. -/
theorem bijOn_strictMonoOn_continuousOn_dyadicBumpHomeo :
    BijOn dyadicBumpHomeo (Ico 0 1) (Ico 0 1) ∧
    StrictMonoOn dyadicBumpHomeo (Ico 0 1) ∧
    ContinuousOn dyadicBumpHomeo (Ico 0 1) := by
  have hlog_bounds : ∀ {x : ℝ}, 0 < x →
      (2 : ℝ) ^ Int.floor (Real.logb 2 x) ≤ x ∧
        x < (2 : ℝ) ^ (Int.floor (Real.logb 2 x) + 1) := by
    intro x hx
    have hrpow : (2 : ℝ) ^ Real.logb 2 x = x := Real.rpow_logb (by norm_num) (by norm_num) hx
    constructor
    · calc (2 : ℝ) ^ Int.floor (Real.logb 2 x)
          = (2 : ℝ) ^ (Int.floor (Real.logb 2 x) : ℝ) := (Real.rpow_intCast 2 _).symm
        _ ≤ (2 : ℝ) ^ Real.logb 2 x :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
        _ = x := hrpow
    · calc x = (2 : ℝ) ^ Real.logb 2 x := hrpow.symm
        _ < (2 : ℝ) ^ ((Int.floor (Real.logb 2 x) : ℝ) + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one _)
        _ = (2 : ℝ) ^ ((Int.floor (Real.logb 2 x) + 1 : ℤ) : ℝ) := by push_cast; rfl
        _ = (2 : ℝ) ^ (Int.floor (Real.logb 2 x) + 1) := Real.rpow_intCast 2 _
  have hfl_le_zero : ∀ {x : ℝ}, 0 < x → x < 1 → Int.floor (Real.logb 2 x) + 1 ≤ 0 := by
    intro x hx0 hx1
    have hneg : Real.logb 2 x < 0 := by
      simpa using Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hx0 hx1
    have : Int.floor (Real.logb 2 x) < 0 := Int.floor_lt.mpr (by simpa using hneg)
    omega
  have hrange_piece : ∀ {x : ℝ}, 0 < x →
      (2 : ℝ) ^ Int.floor (Real.logb 2 x) ≤ dyadicBumpHomeo x ∧
        dyadicBumpHomeo x < (2 : ℝ) ^ (Int.floor (Real.logb 2 x) + 1) := by
    intro x hx
    obtain ⟨hl, hu⟩ := hlog_bounds hx
    set n := Int.floor (Real.logb 2 x)
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have ht1 : 1 ≤ x / (2 : ℝ) ^ n := (one_le_div h2n).mpr hl
    have ht2 : x / (2 : ℝ) ^ n < 2 := by
      rw [div_lt_iff₀ h2n]
      have : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      linarith
    rw [dyadicBumpHomeo_of_pos hx]
    constructor
    · have : 1 ≤ 1 + (x / (2 : ℝ) ^ n - 1) ^ 2 := by nlinarith
      nlinarith
    · rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact mul_lt_mul_of_pos_left (by nlinarith) h2n
  have hmaps : MapsTo dyadicBumpHomeo (Ico 0 1) (Ico 0 1) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp
    · obtain ⟨hl, hu⟩ := hrange_piece hx_pos
      have hle1 : (2 : ℝ) ^ (Int.floor (Real.logb 2 x) + 1) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hfl_le_zero hx_pos hx.2)
      exact ⟨le_trans (by positivity) hl, hu.trans_le hle1⟩
  have hmono : StrictMonoOn dyadicBumpHomeo (Ico 0 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [dyadicBumpHomeo_zero]
      exact lt_of_lt_of_le (by positivity) (hrange_piece hxy).1
    · have hy_pos : 0 < y := hx_pos.trans hxy
      set nx := Int.floor (Real.logb 2 x)
      set ny := Int.floor (Real.logb 2 y)
      have hnx_le : nx ≤ ny :=
        Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) hx_pos hxy.le)
      rcases eq_or_lt_of_le hnx_le with heq | hlt
      · rw [dyadicBumpHomeo_of_pos hx_pos, dyadicBumpHomeo_of_pos hy_pos]
        change (2 : ℝ) ^ nx * (1 + (x / (2 : ℝ) ^ nx - 1) ^ 2) <
          (2 : ℝ) ^ ny * (1 + (y / (2 : ℝ) ^ ny - 1) ^ 2)
        rw [heq]
        have h2n : (0 : ℝ) < (2 : ℝ) ^ ny := by positivity
        have htx : 1 ≤ x / (2 : ℝ) ^ ny := (one_le_div h2n).mpr (heq ▸ (hlog_bounds hx_pos).1)
        have hlt_t : x / (2 : ℝ) ^ ny < y / (2 : ℝ) ^ ny := div_lt_div_of_pos_right hxy h2n
        exact mul_lt_mul_of_pos_left (by nlinarith) h2n
      · have hpow_le : (2 : ℝ) ^ (nx + 1) ≤ (2 : ℝ) ^ ny :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact ((hrange_piece hx_pos).2.trans_le hpow_le).trans_le (hrange_piece hy_pos).1
  have hsurj : SurjOn dyadicBumpHomeo (Ico 0 1) (Ico 0 1) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, dyadicBumpHomeo_zero⟩
    · set n := Int.floor (Real.logb 2 y)
      obtain ⟨hl, hu⟩ := hlog_bounds hy_pos
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hu1 : 1 ≤ y / (2 : ℝ) ^ n := (one_le_div h2n).mpr hl
      have hu2 : y / (2 : ℝ) ^ n < 2 := by
        rw [div_lt_iff₀ h2n]
        have : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
        linarith
      let x : ℝ := (2 : ℝ) ^ n * (1 + Real.sqrt (y / (2 : ℝ) ^ n - 1))
      have hsqrt_nonneg : 0 ≤ Real.sqrt (y / (2 : ℝ) ^ n - 1) := Real.sqrt_nonneg _
      have hsqrt_lt : Real.sqrt (y / (2 : ℝ) ^ n - 1) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; linarith
      have hx_pos : 0 < x := by dsimp [x]; positivity
      have hx_ge : (2 : ℝ) ^ n ≤ x := by dsimp [x]; nlinarith
      have hx_lt : x < (2 : ℝ) ^ (n + 1) := by
        dsimp [x]; rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; nlinarith
      have hx_lt1 : x < 1 := hx_lt.trans_le
        (by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hfl_le_zero hy_pos hy.2))
      have hfl_x : Int.floor (Real.logb 2 x) = n := by
        rw [Int.floor_eq_iff]
        constructor
        · have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2n hx_ge
          rwa [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at h1
        · have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hx_pos hx_lt
          rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num),
            Int.cast_add, Int.cast_one] at h2
          exact h2
      refine ⟨x, ⟨hx_pos.le, hx_lt1⟩, ?_⟩
      rw [dyadicBumpHomeo_of_pos hx_pos, hfl_x]
      have hx_div : x / (2 : ℝ) ^ n - 1 = Real.sqrt (y / (2 : ℝ) ^ n - 1) := by
        dsimp [x]; field_simp [h2n.ne']; ring
      rw [hx_div, Real.sq_sqrt (sub_nonneg.mpr hu1)]
      field_simp [h2n.ne']; ring
  have hbij : BijOn dyadicBumpHomeo (Ico 0 1) (Ico 0 1) := ⟨hmaps, hmono.injOn, hsurj⟩
  have hcont : ContinuousOn dyadicBumpHomeo (Ico 0 1) := by
    classical
    let inv := Function.invFunOn dyadicBumpHomeo (Ico 0 1)
    have hinvOn : InvOn inv dyadicBumpHomeo (Ico 0 1) (Ico 0 1) := hbij.invOn_invFunOn
    let iso : Ico (0 : ℝ) 1 ≃o Ico (0 : ℝ) 1 :=
      { toFun := fun x ↦ ⟨dyadicBumpHomeo x.1, hmaps x.2⟩
        invFun := fun y ↦ ⟨inv y.1, Function.invFunOn_mem (hsurj y.2)⟩
        left_inv := fun x ↦ Subtype.ext (hinvOn.1 x.2)
        right_inv := fun y ↦ Subtype.ext (hinvOn.2 y.2)
        map_rel_iff' := @fun x y ↦ hmono.le_iff_le x.2 y.2 }
    rw [continuousOn_iff_continuous_domRestrict]
    exact show Continuous (fun x : Ico (0 : ℝ) 1 ↦ (iso x).1) from
      continuous_subtype_val.comp iso.toHomeomorph.continuous
  exact ⟨hbij, hmono, hcont⟩

/-- Consequence of Kopell's lemma for `dyadicBumpHomeo`: although `dyadicBumpHomeo` is a
homeomorphism of `[0, 1)` commuting with `x ↦ x / 2` and fixing `1/2`, it cannot be a $C^1$
orientation-preserving diffeomorphism of `[0, 1)`. -/
theorem not_c1_diffeo_dyadicBumpHomeo :
    ¬ (ContDiffOn ℝ 1 dyadicBumpHomeo (Ico 0 1) ∧
        ∀ x ∈ Ico (0 : ℝ) 1, 0 < derivWithin dyadicBumpHomeo (Ico 0 1) x) := by
  rintro ⟨hc1, hpos⟩
  have hf_con : IsContractionOnHalfOpen 1 (fun x : ℝ ↦ x / 2) :=
    (isContractionOnHalfOpen_iff 1 (fun x : ℝ ↦ x / 2)).mpr
      ⟨zero_lt_one, fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        continuousOn_id.div_const 2, fun x _ y _ h ↦ by linarith, by norm_num,
        fun x hx ↦ by linarith [hx.1]⟩
  have hf_diff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun x : ℝ ↦ x / 2) t := fun t _ ↦
    ((hasDerivAt_id t).div_const 2).differentiableAt
  have hf_deriv : ∀ t : ℝ, deriv (fun x : ℝ ↦ x / 2) t = 1 / 2 := fun t ↦
    ((hasDerivAt_id t).div_const 2).deriv
  have hf_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun x : ℝ ↦ x / 2) t := fun t _ ↦ by
    rw [hf_deriv t]; norm_num
  have hbv : BoundedVariationOn (fun t ↦ Real.log (deriv (fun x : ℝ ↦ x / 2) t))
      (Ioc 0 (1 / 2)) := by
    have heq : EqOn (fun t ↦ Real.log (deriv (fun x : ℝ ↦ x / 2) t))
        (fun _ ↦ Real.log (1 / 2)) (Ioc 0 (1 / 2)) := fun t _ ↦ by dsimp only; rw [hf_deriv t]
    change eVariationOn (fun t ↦ Real.log (deriv (fun x : ℝ ↦ x / 2) t)) (Ioc 0 (1 / 2)) ≠ ⊤
    rw [eVariationOn.congr heq, eVariationOn.constant_on
      (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]
    exact ENNReal.zero_ne_top
  have hid := kopell_lemma_bv_of_contraction hf_con hf_diff hf_pos
    bijOn_strictMonoOn_continuousOn_dyadicBumpHomeo.1.mapsTo hc1 hpos
    dyadicBumpHomeo_commutes_half ⟨by norm_num, by norm_num⟩ dyadicBumpHomeo_half hbv
  have h34 := hid (3 / 4) ⟨by norm_num, by norm_num⟩
  rw [dyadicBumpHomeo_three_quarters] at h34; norm_num at h34

/-- **Sharpness of the fixed-point-free hypothesis on `f`**: dropping `∀ x ∈ Ioo 0 a, f x ≠ x`
allows commuting $C^\infty$ orientation-preserving diffeomorphisms on `[0, 1)` with interior fixed
points that are not the identity (witnessed by `interiorFixPolyMap` commuting with itself). -/
theorem sharpness_interior_fixedPoint_needed :
    ∃ f g : ℝ → ℝ,
      BijOn f (Ico 0 1) (Ico 0 1) ∧ BijOn g (Ico 0 1) (Ico 0 1) ∧
      ContDiffOn ℝ 2 f (Ico 0 1) ∧ ContDiffOn ℝ 2 g (Ico 0 1) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, 0 < derivWithin f (Ico 0 1) x) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, 0 < derivWithin g (Ico 0 1) x) ∧
      EqOn (f ∘ g) (g ∘ f) (Ico 0 1) ∧
      g (1 / 2) = 1 / 2 ∧ ∃ x ∈ Ico (0 : ℝ) 1, g x ≠ x :=
  ⟨interiorFixPolyMap, interiorFixPolyMap, bijOn_interiorFixPolyMap_Ico,
    bijOn_interiorFixPolyMap_Ico, contDiff_two_interiorFixPolyMap.contDiffOn,
    contDiff_two_interiorFixPolyMap.contDiffOn,
    fun _ hx ↦ derivWithin_interiorFixPolyMap_pos hx,
    fun _ hx ↦ derivWithin_interiorFixPolyMap_pos hx,
    fun _ _ ↦ rfl, interiorFixPolyMap_half, 1 / 4, ⟨by norm_num, by norm_num⟩,
    interiorFixPolyMap_quarter_ne⟩

end Dynamics.IntervalDiffeo

end
