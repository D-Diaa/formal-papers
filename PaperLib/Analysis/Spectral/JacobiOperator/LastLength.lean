module

public import PaperLib.Analysis.Spectral.JacobiOperator.BandStructure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Last (1994) Band-Length Estimates for Split Real Polynomials

Yoram Last's quantitative band-length and half-band-length estimates (Lemma 1 of Last 1994) for
real polynomials $P \in \mathbb{R}[X]$ of degree $q \ge 1$ such that $P - c$ splits over
$\mathbb{R}$ for every $c \in [-2, 2]$.

## Main declarations

- `concaveOn_log_abs_deriv_of_isBand`: concavity of $x \mapsto \log |P'(x)|$ on the interior
  $(\alpha, \beta)$ of any Floquet band of $P$.
- `two_mul_log_two_div_deriv_le_half_band`: lower bound $2 \log 2 / |P'(t_0)| \le t_0 - \alpha$
  and $2 \log 2 / |P'(t_0)| \le \beta - t_0$ on both half-bands around the band center root $t_0$.
- `half_band_le_eight_div_deriv`, `band_length_le_sixteen_div_deriv`: upper bounds
  $t_0 - \alpha \le 8 / |P'(t_0)|$, $\beta - t_0 \le 8 / |P'(t_0)|$, and
  $\beta - \alpha \le 16 / |P'(t_0)|$.
- `cutoff_interval_length_bounds`, `cutoff_interval_length_bounds_cos`: cut-off subinterval
  bounds $1 / |P'(t_0)| < b - a < 17 / |P'(t_0)|$ whenever $[a, b] \subseteq [\alpha, \beta]$
  covers $[-2, 0]$ (in particular whenever it covers $[-2, 2 \cos(\pi / 2^{K+1})]$ for $K > 0$).
- `tracePoly_band_length_bounds`, `last_length_bounds_X_sq_sub_two_witness`: specialization to
  the periodic discrete Schrödinger trace polynomial `tracePoly b q` and concrete active witness
  on $X^2 - 2$.
-/

public section

noncomputable section

namespace JacobiOperator

/-! ### Concavity of $\log |P'|$ on Band Interiors -/

private lemma splits_derivative_of_splits {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hP : P.Splits) : P.derivative.Splits := by
  have hd_deg : P.derivative.natDegree = P.natDegree - 1 := Polynomial.natDegree_derivative P
  have hle : P.derivative.roots.card ≤ P.natDegree - 1 :=
    hd_deg ▸ Polynomial.card_roots' P.derivative
  have hge : P.natDegree - 1 ≤ P.derivative.roots.card := by
    have hrolle := Polynomial.card_roots_le_derivative P
    rw [← hP.natDegree_eq_card_roots] at hrolle
    omega
  exact Polynomial.splits_iff_card_roots.mpr (by rw [hd_deg]; omega)

private lemma log_multiset_prod_pos (s : Multiset ℝ) (hs : ∀ r ∈ s, 0 < r) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, 0 < r := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    have ht_prod : 0 < t.prod := Multiset.prod_pos ht
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Real.log_mul ha.ne' ht_prod.ne', ih ht]

private lemma isBand_data {P : Polynomial ℝ} {α β : ℝ} (hband : IsBand P (Set.Icc α β)) :
    α < β ∧ (StrictMonoOn P.eval (Set.Icc α β) ∨ StrictAntiOn P.eval (Set.Icc α β)) ∧
      P.eval '' Set.Icc α β = Set.Icc (-2) 2 := by
  rw [isBand_iff] at hband
  rcases hband with ⟨α', β', hlt, hI, hmono, himg⟩
  have hne : (Set.Icc α β).Nonempty := hI ▸ ⟨α', Set.left_mem_Icc.mpr hlt.le⟩
  obtain ⟨z, hz⟩ := hne
  have hab : α ≤ β := hz.1.trans hz.2
  have h1 := csInf_Icc hab
  have h2 := csSup_Icc hab
  rw [hI, csInf_Icc hlt.le] at h1
  rw [hI, csSup_Icc hlt.le] at h2
  rw [h1, h2] at hlt
  exact ⟨hlt, hmono, himg⟩

private lemma deriv_ne_zero_on_band_Ioo {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β : ℝ} (hband : IsBand P (Set.Icc α β)) :
    ∀ x ∈ Set.Ioo α β, P.derivative.eval x ≠ 0 := fun _ hx ↦
  derivative_eval_ne_zero_of_abs_eval_lt_two hq hsplit (hband.abs_eval_lt_two_of_mem_Ioo hx)

private lemma band_endpoints_eval {P : Polynomial ℝ} {α β : ℝ}
    (hband : IsBand P (Set.Icc α β)) :
    (StrictMonoOn P.eval (Set.Icc α β) → P.eval α = -2 ∧ P.eval β = 2) ∧
      (StrictAntiOn P.eval (Set.Icc α β) → P.eval α = 2 ∧ P.eval β = -2) := by
  obtain ⟨hlt, _, himg⟩ := isBand_data hband
  have hα_mem : P.eval α ∈ Set.Icc (-2) 2 := by rw [← himg]; exact ⟨α, ⟨le_rfl, hlt.le⟩, rfl⟩
  have hβ_mem : P.eval β ∈ Set.Icc (-2) 2 := by rw [← himg]; exact ⟨β, ⟨hlt.le, le_rfl⟩, rfl⟩
  have hsub : Set.Icc (-2) 2 ⊆ P.eval '' Set.Icc α β := himg.symm.subset
  obtain ⟨xn, hxn, hxn_eq⟩ := hsub (show (-2 : ℝ) ∈ Set.Icc (-2) 2 by norm_num)
  obtain ⟨xp, hxp, hxp_eq⟩ := hsub (show (2 : ℝ) ∈ Set.Icc (-2) 2 by norm_num)
  refine ⟨fun hm ↦ ⟨le_antisymm ((lt_or_eq_of_le hxn.1).elim
        (fun h ↦ (hm ⟨le_rfl, hlt.le⟩ hxn h).le.trans_eq hxn_eq) (fun h ↦ h ▸ hxn_eq.le)) hα_mem.1,
      le_antisymm hβ_mem.2 ((lt_or_eq_of_le hxp.2).elim
        (fun h ↦ hxp_eq.ge.trans (hm hxp ⟨hlt.le, le_rfl⟩ h).le) (fun h ↦ h ▸ hxp_eq.ge))⟩,
    fun ha ↦ ⟨le_antisymm hα_mem.2 ((lt_or_eq_of_le hxp.1).elim
        (fun h ↦ hxp_eq.ge.trans (ha ⟨le_rfl, hlt.le⟩ hxp h).le) (fun h ↦ h ▸ hxp_eq.ge)),
      le_antisymm ((lt_or_eq_of_le hxn.2).elim
        (fun h ↦ (ha hxn ⟨hlt.le, le_rfl⟩ h).le.trans_eq hxn_eq) (fun h ↦ h ▸ hxn_eq.le))
        hβ_mem.1⟩⟩

private lemma band_deriv_integral_eq_two_of_mono {P : Polynomial ℝ} {α β t₀ : ℝ}
    (hlt : α < β) (hm : StrictMonoOn P.eval (Set.Icc α β))
    (hα : P.eval α = -2) (hβ : P.eval β = 2)
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0) :
    (∫ x in α..t₀, |P.derivative.eval x|) = 2 ∧
      (∫ x in t₀..β, |P.derivative.eval x|) = 2 := by
  have hderiv_at : ∀ x, HasDerivAt P.eval (P.derivative.eval x) x := fun x ↦ P.hasDerivAt x
  have hsign_Ioo : ∀ x ∈ Set.Ioo α β, 0 ≤ P.derivative.eval x := fun x hx ↦ by
    have hacc : AccPt x (Filter.principal (Set.Icc α β)) := accPt_iff_nhds.mpr fun U hU ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (isOpen_Ioo.mem_nhds hx))
      have hy : x + δ / 2 ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left,
          abs_of_pos (by linarith)]; linarith
      exact ⟨x + δ / 2, ⟨(hball hy).1, Set.Ioo_subset_Icc_self (hball hy).2⟩, by linarith⟩
    exact (hderiv_at x).hasDerivWithinAt.nonneg_of_monotoneOn hacc hm.monotoneOn
  have hsign_Icc : ∀ x ∈ Set.Icc α β, 0 ≤ P.derivative.eval x := by
    have hclosed : IsClosed {x : ℝ | 0 ≤ P.derivative.eval x} :=
      isClosed_le continuous_const P.derivative.continuous
    have hsub : Set.Icc α β ⊆ {x : ℝ | 0 ≤ P.derivative.eval x} := by
      rw [← closure_Ioo hlt.ne]; exact hclosed.closure_subset_iff.mpr hsign_Ioo
    exact fun x hx ↦ hsub hx
  have hint : ∀ u v, α ≤ u → u ≤ v → v ≤ β →
      (∫ x in u..v, |P.derivative.eval x|) = P.eval v - P.eval u := fun u v hau huv hvβ ↦ by
    have hcongr : (∫ x in u..v, |P.derivative.eval x|) = ∫ x in u..v, P.derivative.eval x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le huv] at hx
        exact abs_of_nonneg (hsign_Icc x ⟨hau.trans hx.1, hx.2.trans hvβ⟩)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_at x)
      (P.derivative.continuous.intervalIntegrable u v)]
  rw [hint α t₀ le_rfl ht₀.1.le ht₀.2.le, hint t₀ β ht₀.1.le ht₀.2.le le_rfl, hroot, hα, hβ]
  constructor <;> ring

private lemma band_deriv_integral_eq_two {P : Polynomial ℝ} {α β t₀ : ℝ}
    (hband : IsBand P (Set.Icc α β)) (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0) :
    (∫ x in α..t₀, |P.derivative.eval x|) = 2 ∧
      (∫ x in t₀..β, |P.derivative.eval x|) = 2 := by
  obtain ⟨hlt, hmono, _⟩ := isBand_data hband
  rcases hmono with hm | ha
  · exact band_deriv_integral_eq_two_of_mono hlt hm
      ((band_endpoints_eval hband).1 hm).1 ((band_endpoints_eval hband).1 hm).2 ht₀ hroot
  · have hm_neg : StrictMonoOn (-P).eval (Set.Icc α β) := fun x hx y hy hxy ↦ by
      simp only [Polynomial.eval_neg, neg_lt_neg_iff]; exact ha hx hy hxy
    have hev := (band_endpoints_eval hband).2 ha
    have hres := band_deriv_integral_eq_two_of_mono hlt hm_neg (by simp [hev.1]) (by simp [hev.2])
      ht₀ (by simp [hroot])
    simpa [Polynomial.derivative_neg, abs_neg] using hres

private lemma concaveOn_log_abs_sub_of_not_mem_Ioo {α β ξ : ℝ} (hξ : ξ ∉ Set.Ioo α β) :
    ConcaveOn ℝ (Set.Ioo α β) (fun x ↦ Real.log |x - ξ|) := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hξ
  rcases hξ with hle | hge
  · let A : ℝ →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ x - ξ, linear := LinearMap.id, map_vadd' := fun p v ↦ by simp; ring }
    have hmap : Set.Ioo α β ⊆ A ⁻¹' Set.Ioi 0 := fun x hx ↦ by
      change 0 < x - ξ; linarith [hx.1]
    refine ((strictConcaveOn_log_Ioi.concaveOn.comp_affineMap A).subset hmap
      (convex_Ioo α β)).congr fun x hx ↦ ?_
    change Real.log (x - ξ) = Real.log |x - ξ|
    rw [abs_of_pos (by linarith [hx.1])]
  · let A : ℝ →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ ξ - x, linear := -LinearMap.id, map_vadd' := fun p v ↦ by simp; ring }
    have hmap : Set.Ioo α β ⊆ A ⁻¹' Set.Ioi 0 := fun x hx ↦ by
      change 0 < ξ - x; linarith [hx.2]
    refine ((strictConcaveOn_log_Ioi.concaveOn.comp_affineMap A).subset hmap
      (convex_Ioo α β)).congr fun x hx ↦ ?_
    change Real.log (ξ - x) = Real.log |x - ξ|
    rw [abs_sub_comm, abs_of_pos (by linarith [hx.2])]

/-- For any split polynomial $P$ of positive degree and any Floquet band $[\alpha, \beta]$ of $P$,
the function $x \mapsto \log |P'(x)|$ is concave on the band interior $(\alpha, \beta)$. -/
theorem concaveOn_log_abs_deriv_of_isBand {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β : ℝ} (hband : IsBand P (Set.Icc α β)) :
    ConcaveOn ℝ (Set.Ioo α β) (fun x ↦ Real.log |P.derivative.eval x|) := by
  have hP_split : P.Splits := by simpa using hsplit 0 (by norm_num)
  have hd_split : P.derivative.Splits := splits_derivative_of_splits hq hP_split
  have hd_ne : P.derivative ≠ 0 := fun hd ↦ by
    have := Polynomial.derivative_eq_zero.mp hd; omega
  have hlc : 0 < |P.derivative.leadingCoeff| :=
    abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hd_ne)
  have hderiv_ne := deriv_ne_zero_on_band_Ioo hq hsplit hband
  have hroots_out : ∀ ξ ∈ P.derivative.roots, ξ ∉ Set.Ioo α β := fun ξ hξ hIoo ↦
    hderiv_ne ξ hIoo ((Polynomial.mem_roots hd_ne).mp hξ)
  have hformula : Set.EqOn (fun x ↦ Real.log |P.derivative.eval x|)
      (fun x ↦ Real.log |P.derivative.leadingCoeff| +
        (P.derivative.roots.map fun ξ ↦ Real.log |x - ξ|).sum) (Set.Ioo α β) := by
    intro x hx
    have hpos_fac : ∀ ξ ∈ P.derivative.roots, 0 < |x - ξ| := fun ξ hξ ↦
      abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hroots_out ξ hξ (heq ▸ hx))
    have hprod_pos : 0 < (P.derivative.roots.map fun ξ ↦ |x - ξ|).prod :=
      Multiset.prod_pos fun y hy ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.mp hy; exact hpos_fac ξ hξ
    have hmult_abs : |(P.derivative.roots.map (x - ·)).prod| =
        (P.derivative.roots.map fun ξ ↦ |x - ξ|).prod := by
      clear hpos_fac hprod_pos hroots_out
      induction P.derivative.roots using Multiset.induction_on with
      | empty => simp
      | @cons a s ih => simp [abs_mul, ih]
    dsimp only
    rw [hd_split.eval_eq_prod_roots, abs_mul, hmult_abs,
      Real.log_mul hlc.ne' hprod_pos.ne', log_multiset_prod_pos]
    · simp [Multiset.map_map]
    · intro y hy; obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.mp hy; exact hpos_fac ξ hξ
  refine ConcaveOn.congr ?_ hformula.symm
  have hsum : ConcaveOn ℝ (Set.Ioo α β)
      (fun x ↦ (P.derivative.roots.map fun ξ ↦ Real.log |x - ξ|).sum) := by
    have hgen : ∀ s : Multiset ℝ,
        (∀ ξ ∈ s, ConcaveOn ℝ (Set.Ioo α β) (fun x ↦ Real.log |x - ξ|)) →
        ConcaveOn ℝ (Set.Ioo α β) (fun x ↦ (s.map fun ξ ↦ Real.log |x - ξ|).sum) := by
      intro s hs
      refine ⟨convex_Ioo α β, fun x hx y hy a b ha hb hab ↦ ?_⟩
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons r t ih =>
        have h1 := (hs r (Multiset.mem_cons_self r t)).2 hx hy ha hb hab
        have h2 := ih fun ξ hξ ↦ hs ξ (Multiset.mem_cons_of_mem hξ)
        simp only [Multiset.map_cons, Multiset.sum_cons, smul_eq_mul] at h1 h2 ⊢
        linarith
    exact hgen P.derivative.roots fun ξ hξ ↦ concaveOn_log_abs_sub_of_not_mem_Ioo (hroots_out ξ hξ)
  refine ⟨convex_Ioo α β, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hsum.2 hx hy ha hb hab
  have h2 : a * Real.log |P.derivative.leadingCoeff| + b * Real.log |P.derivative.leadingCoeff| =
      Real.log |P.derivative.leadingCoeff| := by
    linear_combination Real.log |P.derivative.leadingCoeff| * hab
  simp only [smul_eq_mul] at h1 ⊢
  linarith

/-! ### Last (1994) Half-Band Lower Bounds -/

private lemma half_band_lower_of_deriv_log_nonneg {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β t₀ : ℝ} (hband : IsBand P (Set.Icc α β))
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0)
    (hκ : 0 ≤ deriv (fun x ↦ Real.log |P.derivative.eval x|) t₀) :
    2 * Real.log 2 / |P.derivative.eval t₀| ≤ t₀ - α ∧
      2 * Real.log 2 / |P.derivative.eval t₀| ≤ β - t₀ := by
  obtain ⟨hlt, _, _⟩ := isBand_data hband
  have hconc := concaveOn_log_abs_deriv_of_isBand hq hsplit hband
  have hconv : ConvexOn ℝ (Set.Ioo α β) (fun x ↦ -Real.log |P.derivative.eval x|) := hconc.neg
  have hdt₀ : P.derivative.eval t₀ ≠ 0 := deriv_ne_zero_on_band_Ioo hq hsplit hband t₀ ht₀
  have hdt₀_pos : 0 < |P.derivative.eval t₀| := abs_pos.mpr hdt₀
  let L : ℝ → ℝ := fun x ↦ Real.log |P.derivative.eval x|
  let κ : ℝ := deriv L t₀
  have hL_hasDeriv :
      HasDerivAt L ((P.derivative.derivative.eval t₀) / P.derivative.eval t₀) t₀ := by
    have hL_eq : L = fun x ↦ Real.log (P.derivative.eval x) := funext fun x ↦ Real.log_abs _
    rw [hL_eq]
    exact (P.derivative.hasDerivAt t₀).log hdt₀
  have hκ_eq : κ = P.derivative.derivative.eval t₀ / P.derivative.eval t₀ := hL_hasDeriv.deriv
  have hL_le : ∀ x ∈ Set.Ioo α β, L x ≤ L t₀ + κ * (x - t₀) := fun x hx ↦ by
    rcases lt_trichotomy x t₀ with hlt_x | rfl | hgt_x
    · have hslope := hconv.slope_le_of_hasDerivAt hx ht₀ hlt_x hL_hasDeriv.neg
      rw [slope_def_field] at hslope
      have hmul := (div_le_iff₀ (sub_pos.mpr hlt_x)).mp hslope
      rw [← hκ_eq] at hmul; dsimp [L, κ] at hmul ⊢; linarith
    · simp
    · have hslope := hconv.le_slope_of_hasDerivAt ht₀ hx hgt_x hL_hasDeriv.neg
      rw [slope_def_field] at hslope
      have hmul := (le_div_iff₀ (sub_pos.mpr hgt_x)).mp hslope
      rw [← hκ_eq] at hmul; dsimp [L, κ] at hmul ⊢; linarith
  have hexp_Ioo : ∀ x ∈ Set.Ioo α β,
      |P.derivative.eval x| ≤ |P.derivative.eval t₀| * Real.exp (κ * (x - t₀)) := fun x hx ↦ by
    have hdx_pos : 0 < |P.derivative.eval x| :=
      abs_pos.mpr (deriv_ne_zero_on_band_Ioo hq hsplit hband x hx)
    have hle := Real.exp_le_exp.mpr (hL_le x hx)
    dsimp [L] at hle
    rwa [Real.exp_log hdx_pos, Real.exp_add, Real.exp_log hdt₀_pos] at hle
  have hexp_Icc : ∀ x ∈ Set.Icc α β,
      |P.derivative.eval x| ≤ |P.derivative.eval t₀| * Real.exp (κ * (x - t₀)) := by
    have hclosed : IsClosed {x : ℝ |
        |P.derivative.eval x| ≤ |P.derivative.eval t₀| * Real.exp (κ * (x - t₀))} :=
      isClosed_le (continuous_abs.comp P.derivative.continuous)
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))))
    have hsub : Set.Icc α β ⊆ {x : ℝ |
        |P.derivative.eval x| ≤ |P.derivative.eval t₀| * Real.exp (κ * (x - t₀))} := by
      rw [← closure_Ioo hlt.ne]; exact hclosed.closure_subset_iff.mpr hexp_Ioo
    exact fun x hx ↦ hsub hx
  obtain ⟨hint_left, hint_right⟩ := band_deriv_integral_eq_two hband ht₀ hroot
  have hlog2_lt_one : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr Real.exp_one_gt_two
  have hleft : 2 * Real.log 2 / |P.derivative.eval t₀| ≤ t₀ - α := by
    have hmono : (∫ x in α..t₀, |P.derivative.eval x|) ≤ ∫ _ in α..t₀, |P.derivative.eval t₀| := by
      refine intervalIntegral.integral_mono_on ht₀.1.le
        ((continuous_abs.comp P.derivative.continuous).intervalIntegrable α t₀)
        intervalIntegrable_const fun x hx ↦ ?_
      have hx_le := hexp_Icc x ⟨hx.1, hx.2.trans ht₀.2.le⟩
      have hpow_le : Real.exp (κ * (x - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hκ (sub_nonpos.mpr hx.2))
      calc |P.derivative.eval x| ≤ |P.derivative.eval t₀| * Real.exp (κ * (x - t₀)) := hx_le
        _ ≤ |P.derivative.eval t₀| * 1 := mul_le_mul_of_nonneg_left hpow_le hdt₀_pos.le
        _ = |P.derivative.eval t₀| := mul_one _
    rw [hint_left, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h2_le : 2 / |P.derivative.eval t₀| ≤ t₀ - α := by
      rw [div_le_iff₀ hdt₀_pos]; linarith
    have hmul_le : 2 * Real.log 2 / |P.derivative.eval t₀| ≤ 2 / |P.derivative.eval t₀| := by
      gcongr; nlinarith
    exact hmul_le.trans h2_le
  have hright : 2 * Real.log 2 / |P.derivative.eval t₀| ≤ β - t₀ := by
    rcases eq_or_lt_of_le hκ with hκ0 | hκ_pos
    · have hmono : (∫ x in t₀..β, |P.derivative.eval x|) ≤
          ∫ _ in t₀..β, |P.derivative.eval t₀| := by
        refine intervalIntegral.integral_mono_on ht₀.2.le
          ((continuous_abs.comp P.derivative.continuous).intervalIntegrable t₀ β)
          intervalIntegrable_const fun x hx ↦ ?_
        have hx_le := hexp_Icc x ⟨ht₀.1.le.trans hx.1, hx.2⟩
        dsimp [κ] at hx_le
        rw [← hκ0, zero_mul, Real.exp_zero, mul_one] at hx_le
        exact hx_le
      rw [hint_right, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have h2_le : 2 / |P.derivative.eval t₀| ≤ β - t₀ := by
        rw [div_le_iff₀ hdt₀_pos]; linarith
      exact (div_le_div_of_nonneg_right (by linarith) hdt₀_pos.le).trans h2_le
    · have hexp_deriv : ∀ x, HasDerivAt (fun y ↦ |P.derivative.eval t₀| *
          Real.exp (κ * (y - t₀)) / κ) (|P.derivative.eval t₀| * Real.exp (κ * (x - t₀))) x :=
        fun x ↦ by
        have h1 : HasDerivAt (fun y ↦ κ * (y - t₀)) κ x := by
          simpa using ((hasDerivAt_id x).sub_const t₀).const_mul κ
        have h2 := ((h1.exp.const_mul |P.derivative.eval t₀|).div_const κ)
        convert h2 using 1
        field_simp [hκ_pos.ne']
        rw [div_self hκ_pos.ne']
      have hint_exp : ∀ u v : ℝ, u ≤ v →
          (∫ x in u..v, |P.derivative.eval t₀| * Real.exp (κ * (x - t₀))) =
            |P.derivative.eval t₀| * (Real.exp (κ * (v - t₀)) - Real.exp (κ * (u - t₀))) / κ :=
        fun u v _ ↦ by
        have hcont : Continuous fun x ↦ |P.derivative.eval t₀| * Real.exp (κ * (x - t₀)) := by
          fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hexp_deriv x)
          (hcont.intervalIntegrable u v)]
        ring
      have hL_bound : 2 ≤ |P.derivative.eval t₀| * (1 - Real.exp (κ * (α - t₀))) / κ := by
        have hmono : (∫ x in α..t₀, |P.derivative.eval x|) ≤
            ∫ x in α..t₀, |P.derivative.eval t₀| * Real.exp (κ * (x - t₀)) :=
          intervalIntegral.integral_mono_on ht₀.1.le
            ((continuous_abs.comp P.derivative.continuous).intervalIntegrable α t₀)
            (Continuous.intervalIntegrable (by fun_prop) α t₀) fun x hx ↦
              hexp_Icc x ⟨hx.1, hx.2.trans ht₀.2.le⟩
        rw [hint_left, hint_exp α t₀ ht₀.1.le, sub_self, mul_zero, Real.exp_zero] at hmono
        exact hmono
      have hR_bound : 2 ≤ |P.derivative.eval t₀| * (Real.exp (κ * (β - t₀)) - 1) / κ := by
        have hmono : (∫ x in t₀..β, |P.derivative.eval x|) ≤
            ∫ x in t₀..β, |P.derivative.eval t₀| * Real.exp (κ * (x - t₀)) :=
          intervalIntegral.integral_mono_on ht₀.2.le
            ((continuous_abs.comp P.derivative.continuous).intervalIntegrable t₀ β)
            (Continuous.intervalIntegrable (by fun_prop) t₀ β) fun x hx ↦
              hexp_Icc x ⟨ht₀.1.le.trans hx.1, hx.2⟩
        rw [hint_right, hint_exp t₀ β ht₀.2.le, sub_self, mul_zero, Real.exp_zero] at hmono
        exact hmono
      let u : ℝ := 2 * κ / |P.derivative.eval t₀|
      have hu_pos : 0 < u := by positivity
      have hu_lt : u < 1 := by
        have hpos_e : 0 < Real.exp (κ * (α - t₀)) := Real.exp_pos _
        have hmul : 2 * κ ≤ |P.derivative.eval t₀| * (1 - Real.exp (κ * (α - t₀))) := by
          rwa [le_div_iff₀ hκ_pos] at hL_bound
        have hlt2 : 2 * κ < |P.derivative.eval t₀| := by nlinarith
        exact (div_lt_one hdt₀_pos).mpr hlt2
      have hexp_u : 1 + u ≤ Real.exp (κ * (β - t₀)) := by
        have hmul : 2 * κ ≤ |P.derivative.eval t₀| * (Real.exp (κ * (β - t₀)) - 1) := by
          rwa [le_div_iff₀ hκ_pos] at hR_bound
        rw [← div_le_iff₀' hdt₀_pos] at hmul
        dsimp [u]; linarith
      have hlog_u : Real.log (1 + u) ≤ κ * (β - t₀) :=
        (Real.log_le_iff_le_exp (by linarith)).mpr hexp_u
      have hconc_log : u * Real.log 2 ≤ Real.log (1 + u) := by
        have h12 : 1 - u + u * 2 = 1 + u := by ring
        have hc := strictConcaveOn_log_Ioi.concaveOn.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
          (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by linarith : 0 ≤ 1 - u) hu_pos.le (by ring)
        simpa [smul_eq_mul, Real.log_one, h12] using hc
      have hfinal : u * Real.log 2 ≤ κ * (β - t₀) := hconc_log.trans hlog_u
      have hcancel : 2 * Real.log 2 / |P.derivative.eval t₀| * κ ≤ (β - t₀) * κ := by
        have heq_l : 2 * Real.log 2 / |P.derivative.eval t₀| * κ =
            2 * κ / |P.derivative.eval t₀| * Real.log 2 := by ring
        dsimp [u] at hfinal; rw [heq_l]; linarith
      exact le_of_mul_le_mul_right hcancel hκ_pos
  exact ⟨hleft, hright⟩

/-- **Last (1994) Lemma 1, Half-Band Lower Bound.** For any split polynomial $P$ of degree
$q \ge 1$, any band $[\alpha, \beta]$ of $P$, and its unique interior root $t_0 \in
(\alpha, \beta)$,
$$
  \frac{2 \log 2}{|P'(t_0)|} \le t_0 - \alpha
  \qquad\text{and}\qquad
  \frac{2 \log 2}{|P'(t_0)|} \le \beta - t_0.
$$ -/
theorem two_mul_log_two_div_deriv_le_half_band {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β t₀ : ℝ} (hband : IsBand P (Set.Icc α β))
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0) :
    2 * Real.log 2 / |P.derivative.eval t₀| ≤ t₀ - α ∧
      2 * Real.log 2 / |P.derivative.eval t₀| ≤ β - t₀ := by
  by_cases hκ : 0 ≤ deriv (fun x ↦ Real.log |P.derivative.eval x|) t₀
  · exact half_band_lower_of_deriv_log_nonneg hq hsplit hband ht₀ hroot hκ
  · let Q : Polynomial ℝ := P.comp (-Polynomial.X)
    have hQ_deg : Q.natDegree = P.natDegree := by
      dsimp [Q]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
        mul_one]
    have hQ_hq : 1 ≤ Q.natDegree := hQ_deg ▸ hq
    have hQ_split : ∀ c ∈ Set.Icc (-2) 2, (Q - Polynomial.C c).Splits := fun c hc ↦ by
      have heq : Q - Polynomial.C c = (P - Polynomial.C c).comp (-Polynomial.X) := by
        simp [Q, Polynomial.sub_comp]
      rw [heq]; exact (hsplit c hc).comp_neg_X
    have hQ_band : IsBand Q (Set.Icc (-β) (-α)) := by
      obtain ⟨hlt, hmono, himg⟩ := isBand_data hband
      rw [isBand_iff]
      refine ⟨-β, -α, by linarith, rfl, ?_, ?_⟩
      · rcases hmono with hm | ha
        · right; intro x hx y hy hxy
          simp only [Q, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
          exact hm ⟨by linarith [hy.2], by linarith [hy.1]⟩
            ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
        · left; intro x hx y hy hxy
          simp only [Q, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
          exact ha ⟨by linarith [hy.2], by linarith [hy.1]⟩
            ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
      · refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          rw [← himg]; exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp [Q]⟩
        · intro y hy
          rw [← himg] at hy; obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp [Q]⟩
    have hQ_t₀ : -t₀ ∈ Set.Ioo (-β) (-α) := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
    have hQ_root : Q.eval (-t₀) = 0 := by simpa [Q] using hroot
    have hQ_deriv : ∀ x, Q.derivative.eval x = -P.derivative.eval (-x) := fun x ↦ by
      simp [Q, Polynomial.derivative_comp]
    have hQ_log : (fun x ↦ Real.log |Q.derivative.eval x|) =
        fun x ↦ Real.log |P.derivative.eval (-x)| := funext fun x ↦ by
      rw [hQ_deriv x, abs_neg]
    have hdt₀ : P.derivative.eval t₀ ≠ 0 := deriv_ne_zero_on_band_Ioo hq hsplit hband t₀ ht₀
    have hL_diff : DifferentiableAt ℝ (fun y ↦ Real.log |P.derivative.eval y|) t₀ := by
      have heq : (fun y ↦ Real.log |P.derivative.eval y|) =
          fun y ↦ Real.log (P.derivative.eval y) := funext fun y ↦ Real.log_abs _
      rw [heq]; exact ((P.derivative.hasDerivAt t₀).log hdt₀).differentiableAt
    have hL_diff' : DifferentiableAt ℝ (fun y ↦ Real.log |P.derivative.eval y|) (- -t₀) := by
      simpa using hL_diff
    have hQ_κ : 0 ≤ deriv (fun x ↦ Real.log |Q.derivative.eval x|) (-t₀) := by
      rw [hQ_log]
      have hd : HasDerivAt (fun x ↦ Real.log |P.derivative.eval (-x)|)
          (-deriv (fun y ↦ Real.log |P.derivative.eval y|) t₀) (-t₀) := by
        have h1 := hL_diff'.hasDerivAt.comp (-t₀) (hasDerivAt_neg (-t₀))
        convert h1 using 1
        · ext x; simp [Real.log_abs]
        · simp only [neg_neg]; ring
      rw [hd.deriv]; linarith
    have hres := half_band_lower_of_deriv_log_nonneg hQ_hq hQ_split hQ_band hQ_t₀ hQ_root hQ_κ
    rw [hQ_deriv, neg_neg, abs_neg] at hres
    exact ⟨by linarith [hres.2], by linarith [hres.1]⟩

/-! ### Last (1994) Half-Band and Band-Length Upper Bounds -/

private lemma sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (a - b)]⟩

private lemma prod_abs_sub_mid_ge_sqrt_mul (s : Multiset ℝ) {α β u v : ℝ}
    (hu : u ∈ Set.Icc α β) (hv : v ∈ Set.Icc α β) (hs : ∀ r ∈ s, r ∉ Set.Icc α β) :
    Real.sqrt ((s.map fun r ↦ |u - r|).prod * (s.map fun r ↦ |v - r|).prod) ≤
      (s.map fun r ↦ |(u + v) / 2 - r|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r t ih =>
    have hr : r ∉ Set.Icc α β := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ r' ∈ t, r' ∉ Set.Icc α β := fun r' hr' ↦ hs r' (Multiset.mem_cons_of_mem hr')
    have hih := ih ht
    have hr_factor : Real.sqrt (|u - r| * |v - r|) ≤ |(u + v) / 2 - r| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
      have hm_eq : |(u + v) / 2 - r| = (|u - r| + |v - r|) / 2 := by
        rcases hr with hlt | hgt
        · rw [abs_of_pos (by linarith [hu.1, hv.1]), abs_of_pos (by linarith [hu.1]),
            abs_of_pos (by linarith [hv.1])]; ring
        · rw [abs_of_neg (by linarith [hu.2, hv.2]), abs_of_neg (by linarith [hu.2]),
            abs_of_neg (by linarith [hv.2])]; ring
      rw [hm_eq]; exact sqrt_mul_le_half_add (abs_nonneg _) (abs_nonneg _)
    have hprod_nonneg : 0 ≤ (t.map fun r' ↦ |u - r'|).prod * (t.map fun r' ↦ |v - r'|).prod :=
      mul_nonneg (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨r', _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _)
        (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨r', _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _)
    calc Real.sqrt (((r ::ₘ t).map fun r' ↦ |u - r'|).prod *
          ((r ::ₘ t).map fun r' ↦ |v - r'|).prod)
        = Real.sqrt ((|u - r| * |v - r|) *
            ((t.map fun r' ↦ |u - r'|).prod * (t.map fun r' ↦ |v - r'|).prod)) := by
          simp [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_left_comm]
      _ = Real.sqrt (|u - r| * |v - r|) *
            Real.sqrt ((t.map fun r' ↦ |u - r'|).prod * (t.map fun r' ↦ |v - r'|).prod) :=
          Real.sqrt_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _
      _ ≤ |(u + v) / 2 - r| * (t.map fun r' ↦ |(u + v) / 2 - r'|).prod :=
          mul_le_mul hr_factor hih (Real.sqrt_nonneg _) (abs_nonneg _)
      _ = ((r ::ₘ t).map fun r' ↦ |(u + v) / 2 - r'|).prod := by
          simp [Multiset.map_cons, Multiset.prod_cons]

private lemma abs_eval_mid_ge_sqrt_mul {Q : Polynomial ℝ} (hQ : Q.Splits) {α β u v : ℝ}
    (hu : u ∈ Set.Icc α β) (hv : v ∈ Set.Icc α β) (hroots : ∀ r ∈ Q.roots, r ∉ Set.Icc α β) :
    Real.sqrt (|Q.eval u| * |Q.eval v|) ≤ |Q.eval ((u + v) / 2)| := by
  have habs_prod : ∀ x : ℝ, |Q.eval x| = |Q.leadingCoeff| * (Q.roots.map fun r ↦ |x - r|).prod :=
    fun x ↦ by
    rw [hQ.eval_eq_prod_roots, abs_mul]
    congr 1
    clear hu hv hroots hQ
    induction Q.roots using Multiset.induction_on with
    | empty => simp
    | @cons r s ih => simp [abs_mul, ih]
  rw [habs_prod u, habs_prod v, habs_prod ((u + v) / 2)]
  have hmul_eq : (|Q.leadingCoeff| * (Q.roots.map fun r ↦ |u - r|).prod) *
        (|Q.leadingCoeff| * (Q.roots.map fun r ↦ |v - r|).prod) =
      (|Q.leadingCoeff| * |Q.leadingCoeff|) *
        ((Q.roots.map fun r ↦ |u - r|).prod * (Q.roots.map fun r ↦ |v - r|).prod) := by ring
  rw [hmul_eq, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (prod_abs_sub_mid_ge_sqrt_mul Q.roots hu hv hroots)
    (abs_nonneg _)

private lemma half_band_upper_from_mid {P Q : Polynomial ℝ} {α β t₀ e : ℝ}
    (hPQ : P = (Polynomial.X - Polynomial.C t₀) * Q) (hQ : Q.Splits)
    (hband : IsBand P (Set.Icc α β)) (ht₀ : t₀ ∈ Set.Ioo α β)
    (he_Icc : e ∈ Set.Icc α β) (he2 : |P.eval e| = 2) (hne : e ≠ t₀)
    (hmid_Ioo : (e + t₀) / 2 ∈ Set.Ioo α β)
    (hroots : ∀ r ∈ Q.roots, r ∉ Set.Icc α β)
    (hQt₀ : Q.eval t₀ = P.derivative.eval t₀) (hdt₀ : 0 < |P.derivative.eval t₀|) :
    |e - t₀| ≤ 8 / |P.derivative.eval t₀| := by
  have hlen_pos : 0 < |e - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hQe : |Q.eval e| = 2 / |e - t₀| := by
    have hPe : |Q.eval e| * |e - t₀| = 2 := by rw [← he2, hPQ]; simp [abs_mul, mul_comm]
    exact (eq_div_iff_mul_eq hlen_pos.ne').mpr hPe
  have hQmid := abs_eval_mid_ge_sqrt_mul hQ he_Icc (Set.Ioo_subset_Icc_self ht₀) hroots
  rw [hQe, hQt₀] at hQmid
  let m : ℝ := (e + t₀) / 2
  have hm_lt : |P.eval m| ≤ 2 := (hband.abs_eval_lt_two_of_mem_Ioo hmid_Ioo).le
  have hm_eq : |P.eval m| = (|e - t₀| / 2) * |Q.eval m| := by
    have h1 : m - t₀ = (e - t₀) / 2 := by dsimp [m]; ring
    rw [hPQ]; simp [abs_mul, h1, abs_div]
  have hcomb : (|e - t₀| / 2) * Real.sqrt (2 / |e - t₀| * |P.derivative.eval t₀|) ≤ 2 := by
    calc (|e - t₀| / 2) * Real.sqrt (2 / |e - t₀| * |P.derivative.eval t₀|)
        ≤ (|e - t₀| / 2) * |Q.eval m| := mul_le_mul_of_nonneg_left hQmid (by positivity)
      _ = |P.eval m| := hm_eq.symm
      _ ≤ 2 := hm_lt
  have hsq : ((|e - t₀| / 2) * Real.sqrt (2 / |e - t₀| * |P.derivative.eval t₀|)) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcomb 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hsimp : (|e - t₀| / 2) ^ 2 * (2 / |e - t₀| * |P.derivative.eval t₀|) =
      |e - t₀| * |P.derivative.eval t₀| / 2 := by field_simp [hlen_pos.ne']
  rw [hsimp] at hsq
  rw [le_div_iff₀ hdt₀]
  linarith

/-- **Last (1994) Lemma 1, Half-Band Upper Bound.** Under the hypotheses of
`two_mul_log_two_div_deriv_le_half_band`,
$$
  t_0 - \alpha \le \frac{8}{|P'(t_0)|}
  \qquad\text{and}\qquad
  \beta - t_0 \le \frac{8}{|P'(t_0)|}.
$$ -/
theorem half_band_le_eight_div_deriv {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β t₀ : ℝ} (hband : IsBand P (Set.Icc α β))
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0) :
    t₀ - α ≤ 8 / |P.derivative.eval t₀| ∧ β - t₀ ≤ 8 / |P.derivative.eval t₀| := by
  obtain ⟨hlt, hmono, _⟩ := isBand_data hband
  have hP_split : P.Splits := by simpa using hsplit 0 (by norm_num)
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hQ_split : Q.Splits := by
    rw [hPQ] at hP_split
    exact Polynomial.splits_X_sub_C_mul_iff.mp hP_split
  have hQt₀ : Q.eval t₀ = P.derivative.eval t₀ := by
    have hd : P.derivative.eval t₀ = ((Polynomial.X - Polynomial.C t₀) * Q).derivative.eval t₀ := by
      rw [hPQ]
    rw [Polynomial.derivative_mul] at hd
    simp only [Polynomial.eval_add, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd.symm
  have hdt₀ : P.derivative.eval t₀ ≠ 0 := deriv_ne_zero_on_band_Ioo hq hsplit hband t₀ ht₀
  have hdt₀_pos : 0 < |P.derivative.eval t₀| := abs_pos.mpr hdt₀
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hdt₀ (by rw [← hQt₀, h0, Polynomial.eval_zero])
  have hroots : ∀ r ∈ Q.roots, r ∉ Set.Icc α β := fun r hr hr_Icc ↦ by
    have hQr : Q.eval r = 0 := (Polynomial.mem_roots hQ_ne).mp hr
    have hPr : P.eval r = 0 := by rw [hPQ]; simp [hQr]
    have hreq : r = t₀ := by
      have ht₀_Icc := Set.Ioo_subset_Icc_self ht₀
      rcases hmono with hm | ha
      · exact hm.injOn hr_Icc ht₀_Icc (hPr.trans hroot.symm)
      · exact ha.injOn hr_Icc ht₀_Icc (hPr.trans hroot.symm)
    exact hdt₀ (by rw [← hQt₀, ← hreq, hQr])
  obtain ⟨hα2, hβ2, _⟩ := hband.abs_eval_endpoints
  have hL := half_band_upper_from_mid hPQ hQ_split hband ht₀ ⟨le_rfl, hlt.le⟩ hα2 ht₀.1.ne
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hroots hQt₀ hdt₀_pos
  have hR := half_band_upper_from_mid hPQ hQ_split hband ht₀ ⟨hlt.le, le_rfl⟩ hβ2 ht₀.2.ne'
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hroots hQt₀ hdt₀_pos
  rw [abs_of_neg (sub_neg.mpr ht₀.1), neg_sub] at hL
  rw [abs_of_pos (sub_pos.mpr ht₀.2)] at hR
  exact ⟨hL, hR⟩

/-- **Last (1994) Lemma 1, Full-Band Upper Bound.** Under the hypotheses of
`two_mul_log_two_div_deriv_le_half_band`,
$$
  \beta - \alpha \le \frac{16}{|P'(t_0)|}.
$$ -/
theorem band_length_le_sixteen_div_deriv {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β t₀ : ℝ} (hband : IsBand P (Set.Icc α β))
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0) :
    β - α ≤ 16 / |P.derivative.eval t₀| := by
  obtain ⟨hL, hR⟩ := half_band_le_eight_div_deriv hq hsplit hband ht₀ hroot
  linarith [show 8 / |P.derivative.eval t₀| + 8 / |P.derivative.eval t₀| =
    16 / |P.derivative.eval t₀| by ring]

/-! ### Cut-off Interval Corollary -/

/-- **Last (1994) Lemma 1, Cut-off Interval Corollary.** Let $[a, b] \subseteq [\alpha, \beta]$
be a subinterval of a Floquet band of $P$ whose image under $P$ covers $[-2, 0]$. Then
$$
  \frac{1}{|P'(t_0)|} < b - a < \frac{17}{|P'(t_0)|}.
$$ -/
theorem cutoff_interval_length_bounds {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β t₀ a b : ℝ} (hband : IsBand P (Set.Icc α β))
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc α β)
    (hcov : Set.Icc (-2) 0 ⊆ P.eval '' Set.Icc a b) :
    1 / |P.derivative.eval t₀| < b - a ∧ b - a < 17 / |P.derivative.eval t₀| := by
  obtain ⟨_, hmono, _⟩ := isBand_data hband
  have hdt₀_pos : 0 < |P.derivative.eval t₀| :=
    abs_pos.mpr (deriv_ne_zero_on_band_Ioo hq hsplit hband t₀ ht₀)
  have hupper : b - a < 17 / |P.derivative.eval t₀| := by
    have ha_ge : α ≤ a := (hsub ⟨le_rfl, hab⟩).1
    have hb_le : b ≤ β := (hsub ⟨hab, le_rfl⟩).2
    have hfull := band_length_le_sixteen_div_deriv hq hsplit hband ht₀ hroot
    have h16_17 : 16 / |P.derivative.eval t₀| < 17 / |P.derivative.eval t₀| :=
      div_lt_div_of_pos_right (by norm_num) hdt₀_pos
    linarith
  have hlower : 1 / |P.derivative.eval t₀| < b - a := by
    obtain ⟨u, hu, hu_eq⟩ := hcov (show (-2 : ℝ) ∈ Set.Icc (-2) 0 by norm_num)
    obtain ⟨v, hv, hv_eq⟩ := hcov (show (0 : ℝ) ∈ Set.Icc (-2) 0 by norm_num)
    have ht₀_Icc : t₀ ∈ Set.Icc α β := Set.Ioo_subset_Icc_self ht₀
    have hv_eq_t₀ : v = t₀ := by
      rcases hmono with hm | ha
      · exact hm.injOn (hsub hv) ht₀_Icc (hv_eq.trans hroot.symm)
      · exact ha.injOn (hsub hv) ht₀_Icc (hv_eq.trans hroot.symm)
    have ht₀_ab : t₀ ∈ Set.Icc a b := hv_eq_t₀ ▸ hv
    have hhalf_ge : min (t₀ - α) (β - t₀) ≤ b - a := by
      rcases hmono with hm | ha
      · have hα_eq : P.eval α = -2 := ((band_endpoints_eval hband).1 hm).1
        have hu_eq_α : u = α := hm.injOn (hsub hu) ⟨le_rfl, ht₀_Icc.1.trans ht₀_Icc.2⟩
          (hu_eq.trans hα_eq.symm)
        have hα_ab : α ∈ Set.Icc a b := hu_eq_α ▸ hu
        exact le_trans (min_le_left _ _) (by linarith [hα_ab.1, ht₀_ab.2])
      · have hβ_eq : P.eval β = -2 := ((band_endpoints_eval hband).2 ha).2
        have hu_eq_β : u = β := ha.injOn (hsub hu) ⟨ht₀_Icc.1.trans ht₀_Icc.2, le_rfl⟩
          (hu_eq.trans hβ_eq.symm)
        have hβ_ab : β ∈ Set.Icc a b := hu_eq_β ▸ hu
        exact le_trans (min_le_right _ _) (by linarith [ht₀_ab.1, hβ_ab.2])
    obtain ⟨hL, hR⟩ := two_mul_log_two_div_deriv_le_half_band hq hsplit hband ht₀ hroot
    have h2log2 : 1 < 2 * Real.log 2 := by
      have hexp4 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) :=
        lt_trans Real.exp_one_lt_three (by norm_num)
      have hlog4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
      rw [Real.log_pow] at hlog4
      simpa using hlog4
    have h1_lt : 1 / |P.derivative.eval t₀| < 2 * Real.log 2 / |P.derivative.eval t₀| :=
      div_lt_div_of_pos_right h2log2 hdt₀_pos
    exact lt_of_lt_of_le h1_lt (le_trans (le_min hL hR) hhalf_ge)
  exact ⟨hlower, hupper⟩

/-- Cut-off interval corollary specialized to the cosine threshold $[-2, 2 \cos(\pi / 2^{K+1})]$
for any integer $K > 0$. -/
theorem cutoff_interval_length_bounds_cos {P : Polynomial ℝ} (hq : 1 ≤ P.natDegree)
    (hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits)
    {α β t₀ a b : ℝ} (hband : IsBand P (Set.Icc α β))
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : P.eval t₀ = 0)
    {K : ℕ} (hK : 0 < K) (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc α β)
    (hcov : Set.Icc (-2) (2 * Real.cos (Real.pi / 2 ^ (K + 1))) ⊆ P.eval '' Set.Icc a b) :
    1 / |P.derivative.eval t₀| < b - a ∧ b - a < 17 / |P.derivative.eval t₀| := by
  have hcos_pos : 0 < 2 * Real.cos (Real.pi / 2 ^ (K + 1)) := by
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have harg_pos : 0 < Real.pi / 2 ^ (K + 1) := div_pos Real.pi_pos (by positivity)
    have harg_lt : Real.pi / 2 ^ (K + 1) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hpow)
    have hlt_cos := Real.strictAntiOn_cos
      ⟨harg_pos.le, harg_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_lt
    rw [Real.cos_pi_div_two] at hlt_cos
    linarith
  exact cutoff_interval_length_bounds hq hsplit hband ht₀ hroot hab hsub
    ((Set.Icc_subset_Icc_right hcos_pos.le).trans hcov)

/-! ### Specializations to Trace Polynomials and Concrete Witness -/

/-- Last (1994) Lemma 1 half-band and full-band bounds specialized to the $q$-step discrete
Schrödinger trace polynomial `tracePoly b q` ($q \ge 1$). -/
theorem tracePoly_band_length_bounds (b : ℤ → ℝ) {q : ℕ} (hq : 1 ≤ q)
    {α β t₀ : ℝ} (hband : IsBand (tracePoly b q) (Set.Icc α β))
    (ht₀ : t₀ ∈ Set.Ioo α β) (hroot : (tracePoly b q).eval t₀ = 0) :
    (2 * Real.log 2 / |(tracePoly b q).derivative.eval t₀| ≤ t₀ - α ∧
      2 * Real.log 2 / |(tracePoly b q).derivative.eval t₀| ≤ β - t₀) ∧
    (t₀ - α ≤ 8 / |(tracePoly b q).derivative.eval t₀| ∧
      β - t₀ ≤ 8 / |(tracePoly b q).derivative.eval t₀|) ∧
    β - α ≤ 16 / |(tracePoly b q).derivative.eval t₀| := by
  have hdeg : (tracePoly b q).natDegree = q := natDegree_tracePoly b hq
  have hq' : 1 ≤ (tracePoly b q).natDegree := by omega
  have hsp : ∀ c ∈ Set.Icc (-2) 2, (tracePoly b q - Polynomial.C c).Splits :=
    fun _ hc ↦ splits_tracePoly_sub_C b hq hc
  exact ⟨two_mul_log_two_div_deriv_le_half_band hq' hsp hband ht₀ hroot,
    half_band_le_eight_div_deriv hq' hsp hband ht₀ hroot,
    band_length_le_sixteen_div_deriv hq' hsp hband ht₀ hroot⟩

/-- Active concrete witness instantiating Last's band-length inequalities on the right band
$[0, 2]$ of $X^2 - 2$ with center root $t_0 = \sqrt{2}$. -/
theorem last_length_bounds_X_sq_sub_two_witness :
    let P : Polynomial ℝ := Polynomial.X ^ 2 - 2
    IsBand P (Set.Icc 0 2) ∧ Real.sqrt 2 ∈ Set.Ioo 0 2 ∧ P.eval (Real.sqrt 2) = 0 ∧
      2 * Real.log 2 / |P.derivative.eval (Real.sqrt 2)| ≤ Real.sqrt 2 - 0 ∧
      Real.sqrt 2 - 0 ≤ 8 / |P.derivative.eval (Real.sqrt 2)| ∧
      2 - Real.sqrt 2 ≤ 8 / |P.derivative.eval (Real.sqrt 2)| ∧
      (2 : ℝ) - 0 ≤ 16 / |P.derivative.eval (Real.sqrt 2)| := by
  let P : Polynomial ℝ := Polynomial.X ^ 2 - 2
  have hP_deg : P.natDegree = 2 := by
    dsimp [P]
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_X_pow]
  have hq : 1 ≤ P.natDegree := by omega
  have hsplit : ∀ c ∈ Set.Icc (-2) 2, (P - Polynomial.C c).Splits := fun c hc ↦ by
    have hroot : (P - Polynomial.C c).eval (Real.sqrt (2 + c)) = 0 := by
      dsimp [P]
      rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_C, Real.sq_sqrt (by linarith [hc.1])]
      ring
    have hdeg : (P - Polynomial.C c).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_C, hP_deg]
    exact Polynomial.Splits.of_natDegree_eq_two hdeg hroot
  have hband : IsBand P (Set.Icc 0 2) := isBand_X_sq_sub_two_right
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht₀ : Real.sqrt 2 ∈ Set.Ioo 0 2 := ⟨hsqrt_pos, hsqrt_lt⟩
  have hroot : P.eval (Real.sqrt 2) = 0 := by simp [P]
  have hlow := two_mul_log_two_div_deriv_le_half_band hq hsplit hband ht₀ hroot
  have hupp := half_band_le_eight_div_deriv hq hsplit hband ht₀ hroot
  have hfull := band_length_le_sixteen_div_deriv hq hsplit hband ht₀ hroot
  exact ⟨hband, ht₀, hroot, hlow.1, hupp.1, hupp.2, hfull⟩

end JacobiOperator
