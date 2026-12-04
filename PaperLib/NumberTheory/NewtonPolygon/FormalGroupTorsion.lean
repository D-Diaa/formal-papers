module

public import PaperLib.AlgebraicGeometry.Rigid.LocallyAnalyticHomogeneous
public import TauCeti.NumberTheory.NewtonPolygon.ActiveFace
public import TauCeti.NumberTheory.NewtonPolygon.Multiplicity

import TauCeti.Analysis.Normed.Group.NullFamily
import TauCeti.RingTheory.Valuation.NormNormalization

/-!
# Newton Polygons of Formal-Group Multiplication-by-$p$ Series and Subgroup Polynomials

Newton-polygon theory for height-$1$ and height-$2$ multiplication-by-$p$ series $[p](T) - c$ over
a complete ultrametric field with `v : AddValuation K (WithTop ℝ)` and
`‖x‖ = b ^ (-(v x).untop₀)` (`1 < b`), coordinate valuation invariance under $(T)$-fixing
automorphisms, and Fargues's subgroup-polynomial, logarithmic-derivative, and finite-sum identities.

## Main declarations

- `PowerSeries.isRestricted_of_forall_nonneg_addValuation`,
  `PowerSeries.norm_evalAt_eq_of_strict_dominant`,
  `PowerSeries.addValuation_evalAt_eq_of_unit_linear`,
  `Polynomial.addValuation_eval_eq_of_unit_linear`,
  `PowerSeries.exists_unitSlope_eq_neg_addValuation_of_evalAt_eq_zero`
- `PowerSeries.HasHeightTwoNewtonProfile`, `PowerSeries.HasHeightOneNewtonProfile`, their
  `isFiniteFace*`, `newtonPolygon*`, `addValuation_root*`, and `addValuation_preimage*` theorems,
  and $\mathbb{C}_p$ witnesses using `PaperLib.PadicComplex.addVal`
- `Polynomial.subgroupPolynomial`, `Polynomial.derivative_subgroupPolynomial_eval_zero`,
  `Polynomial.addValuation_derivative_subgroupPolynomial_eval_zero`,
  `Polynomial.derivative_pow_eq_natCast_mul`, `Polynomial.eval_derivative_pow_div_eval_pow`,
  `Polynomial.eval_derivative_X_pow_div_pow`, `Finset.fargues_weighted_sum_sdiff`
-/

@[expose] public section

open TauCeti
open scoped Polynomial

private lemma lt_addValuation_mul_pow_of_two_le {R : Type*} [Ring R]
    {v : AddValuation R (WithTop ℝ)} {a t : R} {n : ℕ} (hn : 2 ≤ n)
    (ha : (0 : WithTop ℝ) ≤ v a) (ht0 : (0 : WithTop ℝ) < v t) (ht_fin : v t ≠ ⊤) :
    v t < v (a * t ^ n) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ht_fin
  have hrpos : 0 < r := by rwa [← hr, ← WithTop.coe_zero, WithTop.coe_lt_coe] at ht0
  rw [AddValuation.map_mul, AddValuation.map_pow, ← hr]
  refine lt_of_lt_of_le ?_ (add_le_add_left ha (n • (r : WithTop ℝ)))
  rw [zero_add, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul]
  nlinarith [show (2 : ℝ) ≤ (n : ℕ) by exact_mod_cast hn]

namespace PowerSeries

section Analytic
variable {K : Type*} [NormedDivisionRing K] {v : AddValuation K (WithTop ℝ)} {b : ℝ}

private lemma hasGaussNorm_one_of_forall_nonneg (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧}
    (hf : ∀ n, (0 : WithTop ℝ) ≤ v (f.coeff n)) : f.HasGaussNorm norm (b ^ (0 : ℝ)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only; rw [Real.rpow_zero, one_pow, mul_one]
  rcases eq_or_ne (f.coeff n) 0 with h0 | hn0; · simp [h0]
  have h : (0 : ℝ) ≤ (v (f.coeff n)).untop₀ := by
    have := hf n; rwa [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hn0),
      ← WithTop.coe_zero, WithTop.coe_le_coe] at this
  exact (hv _ hn0).trans_le <|
    (Real.rpow_le_rpow_of_exponent_le hb.le (neg_nonpos.mpr h)).trans_eq (Real.rpow_zero b)

/-- An integral power series ($v(f_n) \ge 0$ for all $n$) is restricted at every $0 \le r < 1$. -/
theorem isRestricted_of_forall_nonneg_addValuation (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧}
    (hf : ∀ n, (0 : WithTop ℝ) ≤ v (f.coeff n)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    f.IsRestricted r :=
  (hasGaussNorm_one_of_forall_nonneg hb hv hf).isRestricted_of_abs_lt
    (by rwa [Real.rpow_zero, abs_of_nonneg hr0])

/-- An integral power series ($v(f_n) \ge 0$) is restricted at `‖t‖` when $v(t) > 0$. -/
theorem isRestricted_norm_of_forall_nonneg_addValuation (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧}
    (hf : ∀ n, (0 : WithTop ℝ) ≤ v (f.coeff n)) {t : K} (ht : (0 : WithTop ℝ) < v t) :
    f.IsRestricted ‖t‖ := by
  refine isRestricted_of_forall_nonneg_addValuation hb hv hf (norm_nonneg t) ?_
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr ht0), ← WithTop.coe_zero,
    WithTop.coe_lt_coe] at ht
  exact (hv t ht0).trans_lt <|
    (Real.rpow_lt_rpow_of_exponent_lt hb (neg_lt_zero.mpr ht)).trans_eq (Real.rpow_zero b)

end Analytic

section CompleteField
variable {K : Type*} [NormedField K] [CompleteSpace K] {v : AddValuation K (WithTop ℝ)} {b : ℝ}

/-- **Strict ultrametric dominance (norm form):** $\|f(t)\| = \|f_k t^k\|$ when degree $k$ strictly
dominates all $n \ne k$. -/
theorem norm_evalAt_eq_of_strict_dominant (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧} {t : K} (hf : f.IsRestricted ‖t‖) {k : ℕ}
    (hdom : ∀ n, n ≠ k → ‖f.coeff n * t ^ n‖ < ‖f.coeff k * t ^ k‖) :
    ‖f.evalAt t‖ = ‖f.coeff k * t ^ k‖ := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  exact (by simpa [smul_eq_mul] using hf.hasSum_evalAt (b := t) le_rfl :
    HasSum (fun n ↦ f.coeff n * t ^ n) (f.evalAt t)).norm_eq_of_forall_norm_lt k hdom

/-- **Strict ultrametric dominance (valuation form):** $v(f(t)) = v(f_k t^k)$ when
$v(f_k t^k) < v(f_n t^n)$ for all $n \ne k$. -/
theorem addValuation_evalAt_eq_of_strict_dominant (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧} {t : K} (hf : f.IsRestricted ‖t‖)
    {k : ℕ} (hdom : ∀ n, n ≠ k → v (f.coeff k * t ^ k) < v (f.coeff n * t ^ n)) :
    v (f.evalAt t) = v (f.coeff k * t ^ k) := by
  have hk_ne : f.coeff k * t ^ k ≠ 0 := fun h0 ↦ by
    simpa [h0] using hdom (k + 1) (Nat.succ_ne_self k)
  have hnorm := norm_evalAt_eq_of_strict_dominant hb hv hf fun n hn ↦ by
    rcases eq_or_ne (f.coeff n * t ^ n) 0 with h0 | hn_ne
    · rw [h0, norm_zero]; exact norm_pos_iff.mpr hk_ne
    · rw [hv _ hn_ne, hv _ hk_ne, Real.rpow_lt_rpow_left_iff hb, neg_lt_neg_iff,
        ← WithTop.coe_lt_coe, WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hk_ne),
        WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hn_ne)]
      exact hdom n hn
  have hev_ne : f.evalAt t ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr hk_ne)
  rw [hv _ hev_ne, hv _ hk_ne, Real.rpow_right_inj (zero_lt_one.trans hb) hb.ne', neg_inj] at hnorm
  rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hev_ne),
    ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hk_ne), hnorm]

/-- **Coordinate valuation invariance under $(T)$-fixing formal power series automorphisms.** -/
theorem addValuation_evalAt_eq_of_unit_linear (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧} (hf0 : f.coeff 0 = 0)
    (hf1 : v (f.coeff 1) = 0) (hfn : ∀ n, 2 ≤ n → (0 : WithTop ℝ) ≤ v (f.coeff n))
    {t : K} (ht0 : (0 : WithTop ℝ) < v t) (ht_fin : v t ≠ ⊤) :
    f.IsRestricted ‖t‖ ∧ v (f.evalAt t) = v t := by
  have hint : ∀ n, (0 : WithTop ℝ) ≤ v (f.coeff n) := fun n ↦ by
    rcases n with _ | _ | n; · simp [hf0]
    · simp [hf1]
    · exact hfn (n + 2) (by omega)
  have hres := isRestricted_norm_of_forall_nonneg_addValuation hb hv hint ht0
  have h1 : v (f.coeff 1 * t ^ 1) = v t := by rw [pow_one, AddValuation.map_mul, hf1, zero_add]
  refine ⟨hres, h1 ▸ addValuation_evalAt_eq_of_strict_dominant hb hv hres (k := 1) fun n hn ↦ ?_⟩
  rw [h1]; rcases n with _ | _ | n
  · rw [hf0, zero_mul, AddValuation.map_zero]; exact lt_top_iff_ne_top.mpr ht_fin
  · exact absurd rfl hn
  · exact lt_addValuation_mul_pow_of_two_le (by omega) (hfn (n + 2) (by omega)) ht0 ht_fin

end CompleteField

/-- **Root-slope theorem for integral power series:** if $f \ne 0$ has $v(f_n) \ge 0$ and
`f.evalAt x = 0` with $0 < v(x) < \infty$, then $-v(x)$ is a finite edge slope of
`f.newtonPolygon v`. -/
theorem exists_unitSlope_eq_neg_addValuation_of_evalAt_eq_zero
    {K : Type*} [NormedField K] [CompleteSpace K] (v : AddValuation K (WithTop ℝ)) {b : ℝ}
    (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧} (hf0 : f ≠ 0)
    (hf_int : ∀ n, (0 : WithTop ℝ) ≤ v (f.coeff n))
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : f.evalAt x = 0) :
    ∃ l ∈ finiteEdges (f.newtonPolygon v), unitSlope (f.newtonPolygon v) l = -(v x).untop₀ := by
  set σ : ℝ := -(v x).untop₀
  have hσ_neg : σ < 0 := neg_lt_zero.mpr <| by
    rwa [← WithTop.coe_untop₀_of_ne_top hx_fin, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx_pos
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon_of_hasGaussNorm f v hb hv
    (hasGaussNorm_one_of_forall_nonneg hb hv hf_int) hf0 hσ_neg
  have hres := isRestricted_norm_of_forall_nonneg_addValuation hb hv hf_int hx_pos
  have hxnorm : ‖x‖ = b ^ σ := hv x fun h ↦ hx_fin (by simp [h])
  obtain ⟨hl_dom, hu_dist⟩ := isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon
    f v hb hv (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hxnorm ▸ hres)) hface
  have hlu : l < u := by
    rcases lt_or_eq_of_le hface.left_le_right with hlt | rfl; · exact hlt
    have hval := norm_evalAt_eq_of_strict_dominant hb hv hres (k := l) fun n hn ↦ by
      rw [norm_mul, norm_pow, norm_mul, norm_pow, hxnorm, hl_dom.norm_coeff_mul_pow_eq]
      exact (lt_or_gt_of_ne hn).elim (hl_dom.norm_coeff_mul_pow_lt n)
        (hu_dist.norm_coeff_mul_pow_lt n)
    rw [hroot, norm_zero, norm_mul, norm_pow, hxnorm, hl_dom.norm_coeff_mul_pow_eq] at hval
    linarith [hl_dom.gaussNorm_pos]
  have hl := (Set.ext_iff.mp (hface.setOf_unitSlope_eq (f.isConvexSeq_newtonPolygon v)) l).mpr
    ⟨le_rfl, hlu⟩
  exact ⟨l, hl.1, hl.2⟩

section Profiles
variable {R : Type*} [Ring R] {p : ℕ} {v : AddValuation R (WithTop ℝ)} {h : ℝ} {f : R⟦X⟧}

/-- Height-$2$ Newton profile at prime $p$ and Hasse-invariant valuation $h \in \mathbb{R}$:
$f_0 = 0$, $v(f_1) = 1$, $v(f_p) = h$, $v(f_{p^2}) = 0$, $v(f_k) \ge 1$ ($1 \le k < p$),
$v(f_k) \ge h$ ($p \le k < p^2$), and $v(f_k) \ge 0$ for all $k$. -/
def HasHeightTwoNewtonProfile (p : ℕ) (v : AddValuation R (WithTop ℝ)) (h : ℝ)
    (f : R⟦X⟧) : Prop :=
  f.coeff 0 = 0 ∧ v (f.coeff 1) = 1 ∧ v (f.coeff p) = (h : WithTop ℝ) ∧ v (f.coeff (p ^ 2)) = 0 ∧
    (∀ k, 1 ≤ k → k < p → (1 : WithTop ℝ) ≤ v (f.coeff k)) ∧
    (∀ k, p ≤ k → k < p ^ 2 → (h : WithTop ℝ) ≤ v (f.coeff k)) ∧
    ∀ k, (0 : WithTop ℝ) ≤ v (f.coeff k)

theorem hasHeightTwoNewtonProfile_iff :
    HasHeightTwoNewtonProfile p v h f ↔ f.coeff 0 = 0 ∧ v (f.coeff 1) = 1 ∧
      v (f.coeff p) = (h : WithTop ℝ) ∧ v (f.coeff (p ^ 2)) = 0 ∧
      (∀ k, 1 ≤ k → k < p → (1 : WithTop ℝ) ≤ v (f.coeff k)) ∧
      (∀ k, p ≤ k → k < p ^ 2 → (h : WithTop ℝ) ≤ v (f.coeff k)) ∧
      ∀ k, (0 : WithTop ℝ) ≤ v (f.coeff k) := Iff.rfl

/-- Height-$1$ Newton profile at prime $p$: $f_0 = 0$, $v(f_1) = 1$, $v(f_p) = 0$,
$v(f_k) \ge 1$ ($1 \le k < p$), and $v(f_k) \ge 0$ for all $k$. -/
def HasHeightOneNewtonProfile (p : ℕ) (v : AddValuation R (WithTop ℝ)) (f : R⟦X⟧) : Prop :=
  f.coeff 0 = 0 ∧ v (f.coeff 1) = 1 ∧ v (f.coeff p) = 0 ∧
    (∀ k, 1 ≤ k → k < p → (1 : WithTop ℝ) ≤ v (f.coeff k)) ∧ ∀ k, (0 : WithTop ℝ) ≤ v (f.coeff k)

theorem hasHeightOneNewtonProfile_iff :
    HasHeightOneNewtonProfile p v f ↔ f.coeff 0 = 0 ∧ v (f.coeff 1) = 1 ∧ v (f.coeff p) = 0 ∧
      (∀ k, 1 ≤ k → k < p → (1 : WithTop ℝ) ≤ v (f.coeff k)) ∧
      ∀ k, (0 : WithTop ℝ) ≤ v (f.coeff k) := Iff.rfl

theorem HasHeightTwoNewtonProfile.ne_zero (hf : HasHeightTwoNewtonProfile p v h f) : f ≠ 0 := by
  rintro rfl; exact WithTop.top_ne_one (by simpa using hf.2.1 : (⊤ : WithTop ℝ) = 1)

theorem HasHeightOneNewtonProfile.ne_zero (hf : HasHeightOneNewtonProfile p v f) : f ≠ 0 := by
  rintro rfl; exact WithTop.top_ne_one (by simpa using hf.2.1 : (⊤ : WithTop ℝ) = 1)

theorem HasHeightTwoNewtonProfile.newtonPolygon_zero
    (hf : HasHeightTwoNewtonProfile p v h f) : f.newtonPolygon v 0 = ⊤ :=
  f.newtonPolygon_def v ▸ lowerConvexEnvelope_eq_top_of_forall_le fun i hi ↦ by
    rw [Nat.eq_zero_of_le_zero hi, hf.1, AddValuation.map_zero]

theorem HasHeightOneNewtonProfile.newtonPolygon_zero
    (hf : HasHeightOneNewtonProfile p v f) : f.newtonPolygon v 0 = ⊤ :=
  f.newtonPolygon_def v ▸ lowerConvexEnvelope_eq_top_of_forall_le fun i hi ↦ by
    rw [Nat.eq_zero_of_le_zero hi, hf.1, AddValuation.map_zero]

end Profiles

section SharedRingHelpers
variable {R : Type*} [Ring R] {v : AddValuation R (WithTop ℝ)} {g f : R⟦X⟧}

private lemma pos_of_newtonPolygon_zero_eq_top (h0 : g.newtonPolygon v 0 = ⊤) {l : ℕ}
    (hl : g.newtonPolygon v l ≠ ⊤) : 1 ≤ l := Nat.pos_of_ne_zero fun h ↦ hl (h ▸ h0)

private lemma isFiniteFace_newtonPolygon_of_supporting {σ c : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hsupp : IsSupportingLine (fun n ↦ v (g.coeff n)) σ c)
    (ha : v (g.coeff a) = ((c + σ * a : ℝ) : WithTop ℝ))
    (hb : v (g.coeff b) = ((c + σ * b : ℝ) : WithTop ℝ))
    (hleft : ∀ n < a, ((c + σ * n : ℝ) : WithTop ℝ) < g.newtonPolygon v n)
    (hright : ∀ n > b, ((c + σ * n : ℝ) : WithTop ℝ) < g.newtonPolygon v n) :
    IsFiniteFace (g.newtonPolygon v) σ a b ∧
      ∀ n ∈ Set.Icc a b, g.newtonPolygon v n = ((c + σ * n : ℝ) : WithTop ℝ) := by
  have henv := g.isLowerConvexEnvelope_newtonPolygon hsupp.isAdmissible
  have hsupp_np : IsSupportingLine (g.newtonPolygon v) σ c := henv.isSupportingLine_iff.mpr hsupp
  have hsf_eq : supportingFace (g.newtonPolygon v) σ c = Set.Icc a b :=
    Set.Subset.antisymm (fun n hn ↦ by
      rw [mem_supportingFace] at hn
      exact ⟨le_of_not_gt fun hlt ↦ (hleft n hlt).ne hn.symm,
        le_of_not_gt fun hgt ↦ (hright n hgt).ne hn.symm⟩)
      ((g.isConvexSeq_newtonPolygon v).ordConnected_supportingFace hsupp_np |>.out
        (henv.supportingFace_subset hsupp (mem_supportingFace.mpr ha))
        (henv.supportingFace_subset hsupp (mem_supportingFace.mpr hb)))
  exact ⟨isFiniteFace_iff.mpr ⟨hab, c, hsupp_np, hsf_eq⟩,
    fun n hn ↦ mem_supportingFace.mp (hsf_eq.symm.subset hn)⟩

private lemma nonneg_unitSlope_of_newtonPolygon_eq_zero
    (hg : ∀ n, (0 : WithTop ℝ) ≤ v (g.coeff n)) {b : ℕ} (hb : g.newtonPolygon v b = 0)
    {i : ℕ} (hi : i ∈ finiteEdges (g.newtonPolygon v)) (hbi : b ≤ i) :
    0 ≤ unitSlope (g.newtonPolygon v) i := by
  have hconv := g.isConvexSeq_newtonPolygon v
  have hbfin : g.newtonPolygon v b ≠ ⊤ := hb ▸ WithTop.zero_ne_top
  have hb1fin := hconv.ne_top_of_le_of_le hbfin (mem_finiteEdges.mp hi).2 (Nat.le_succ b) (by omega)
  have hge0 : ((0 : ℝ) : WithTop ℝ) ≤ g.newtonPolygon v (b + 1) := by
    simpa using PowerSeries.le_newtonPolygon (isConvexSeq_affine 0 0)
      (fun m ↦ by simpa using hg m) (b + 1)
  rw [← WithTop.coe_untop₀_of_ne_top hb1fin, WithTop.coe_le_coe] at hge0
  refine (?_ : 0 ≤ unitSlope (g.newtonPolygon v) b).trans
    (hconv.monotoneOn (mem_finiteEdges.mpr ⟨hbfin, hb1fin⟩) hi hbi)
  rw [unitSlope_def, hb, WithTop.untop₀_zero, sub_zero]; exact hge0

private lemma coeff_sub_C_zero (hf0 : f.coeff 0 = 0) (c : R) : (f - C c).coeff 0 = -c := by
  rw [map_sub, hf0, coeff_zero_C, zero_sub]

private lemma coeff_sub_C_of_pos (f : R⟦X⟧) (c : R) {n : ℕ} (hn : 1 ≤ n) :
    (f - C c).coeff n = f.coeff n := by simp [coeff_C, Nat.ne_of_gt hn]

private lemma sub_C_ne_zero_of_coeff_one_val_eq_one (hf1 : v (f.coeff 1) = 1) (c : R) :
    f - C c ≠ 0 := fun h0 ↦ WithTop.top_ne_one <| by
  rw [← hf1, ← coeff_sub_C_of_pos f c le_rfl, h0, map_zero, AddValuation.map_zero]

private lemma forall_nonneg_sub_C_of_coeff_zero {c : R} {γ : ℝ} (hf0 : f.coeff 0 = 0)
    (hf_int : ∀ n, (0 : WithTop ℝ) ≤ v (f.coeff n)) (hc : v c = (γ : WithTop ℝ))
    (hγ0 : 0 ≤ γ) (n : ℕ) : (0 : WithTop ℝ) ≤ v ((f - C c).coeff n) := by
  rcases n with _ | n
  · rw [coeff_sub_C_zero hf0, AddValuation.map_neg, hc, ← WithTop.coe_zero]; exact mod_cast hγ0
  · rw [coeff_sub_C_of_pos f c (Nat.succ_pos n)]; exact hf_int (n + 1)

private lemma line_lt_newtonPolygon_of_supp {σ c σ' c' : ℝ} {n : ℕ}
    (hsupp' : IsSupportingLine (fun k ↦ v (g.coeff k)) σ' c') (hlt : c + σ * n < c' + σ' * n) :
    ((c + σ * n : ℝ) : WithTop ℝ) < g.newtonPolygon v n :=
  (WithTop.coe_lt_coe.mpr hlt).trans_le <| isSupportingLine_iff_forall.mp
    ((g.isLowerConvexEnvelope_newtonPolygon hsupp'.isAdmissible).isSupportingLine_iff.mpr hsupp') n

private lemma isSupportingLine_of_three_step {a m d : ℕ} {y₀ h σ c : ℝ} (hσ : σ < 0)
    (hpre : ∀ n < a, g.coeff n = 0)
    (h1 : ∀ n, a ≤ n → n < m → (y₀ : WithTop ℝ) ≤ v (g.coeff n))
    (h2 : ∀ n, m ≤ n → n < d → (h : WithTop ℝ) ≤ v (g.coeff n))
    (h0 : ∀ n, (0 : WithTop ℝ) ≤ v (g.coeff n))
    (ha : c + σ * a ≤ y₀) (hm : c + σ * m ≤ h) (hd : c + σ * d ≤ 0) :
    IsSupportingLine (fun n ↦ v (g.coeff n)) σ c :=
  isSupportingLine_iff_forall.mpr fun n ↦ by
    by_cases hna : n < a; · rw [hpre n hna, AddValuation.map_zero]; exact le_top
    by_cases hnm : n < m
    · exact (WithTop.coe_le_coe.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr (not_lt.mp hna)])).trans
        (h1 n (not_lt.mp hna) hnm)
    by_cases hnd : n < d
    · exact (WithTop.coe_le_coe.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr (not_lt.mp hnm)])).trans
        (h2 n (not_lt.mp hnm) hnd)
    · exact (WithTop.coe_le_coe.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr (not_lt.mp hnd)])).trans
        (h0 n)

private lemma newtonPolygon_eq_top_of_lt_start {a n : ℕ}
    (hpre : ∀ k < a, g.coeff k = 0) (hn : n < a) : g.newtonPolygon v n = ⊤ :=
  g.newtonPolygon_def v ▸ lowerConvexEnvelope_eq_top_of_forall_le fun i hi ↦ by
    rw [hpre i (hi.trans_lt hn), AddValuation.map_zero]

private lemma isFiniteFace_of_single_step {a m d : ℕ} {y₀ h : ℝ}
    (had : a < d) (hy₀ : 0 < y₀) (hpre : ∀ n < a, g.coeff n = 0)
    (hga : v (g.coeff a) = (y₀ : WithTop ℝ)) (hgd : v (g.coeff d) = 0)
    (h1 : ∀ n, a ≤ n → n < m → (y₀ : WithTop ℝ) ≤ v (g.coeff n))
    (h2 : ∀ n, m ≤ n → n < d → (h : WithTop ℝ) ≤ v (g.coeff n))
    (h0 : ∀ n, (0 : WithTop ℝ) ≤ v (g.coeff n))
    (hmid : y₀ + (-y₀ / ((d : ℝ) - a)) * ((m : ℝ) - a) ≤ h) :
    IsFiniteFace (g.newtonPolygon v) (-y₀ / ((d : ℝ) - a)) a d ∧ g.newtonPolygon v d = 0 ∧
      ∀ n ∈ Set.Icc a d, g.newtonPolygon v n =
        ((y₀ - (y₀ / ((d : ℝ) - a)) * ((n : ℝ) - a) : ℝ) : WithTop ℝ) := by
  set σ : ℝ := -y₀ / ((d : ℝ) - a); set c : ℝ := y₀ - σ * a
  have hda : (0 : ℝ) < (d : ℝ) - a := sub_pos.mpr (by exact_mod_cast had)
  have hσ_neg : σ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hy₀) hda
  have hat_a : c + σ * a = y₀ := by simp [c]
  have hat_d : c + σ * d = 0 := by dsimp [c, σ]; field_simp; ring
  have hsupp := isSupportingLine_of_three_step hσ_neg hpre h1 h2 h0 hat_a.le
    (by linarith [show c + σ * m = y₀ + σ * ((m : ℝ) - a) by simp [c]; ring]) hat_d.le
  obtain ⟨hface, heq⟩ := isFiniteFace_newtonPolygon_of_supporting had.le hsupp
    (by rw [hga, hat_a]) (by rw [hgd, hat_d, WithTop.coe_zero])
    (fun n hn ↦ by rw [newtonPolygon_eq_top_of_lt_start hpre hn]; exact WithTop.coe_lt_top _)
    fun n hn ↦ line_lt_newtonPolygon_of_supp
      ((isSupportingLine_iff_forall (σ := 0) (c := 0)).mpr fun k ↦ by simpa using h0 k)
      (by nlinarith [Nat.cast_lt (α := ℝ).mpr hn])
  exact ⟨hface, by rw [heq d ⟨had.le, le_rfl⟩, hat_d, WithTop.coe_zero],
    fun n hn ↦ by rw [heq n hn, WithTop.coe_eq_coe]; simp only [c, σ]; ring⟩

private lemma isFiniteFace_of_two_step {a m d : ℕ} {y₀ h : ℝ}
    (ham : a < m) (hmd : m < d) (hh0 : 0 < h)
    (hslope : -(y₀ - h) / ((m : ℝ) - a) < -h / ((d : ℝ) - m))
    (hpre : ∀ n < a, g.coeff n = 0)
    (hga : v (g.coeff a) = (y₀ : WithTop ℝ)) (hgm : v (g.coeff m) = (h : WithTop ℝ))
    (hgd : v (g.coeff d) = 0)
    (h1 : ∀ n, a ≤ n → n < m → (y₀ : WithTop ℝ) ≤ v (g.coeff n))
    (h2 : ∀ n, m ≤ n → n < d → (h : WithTop ℝ) ≤ v (g.coeff n))
    (h0 : ∀ n, (0 : WithTop ℝ) ≤ v (g.coeff n)) :
    IsFiniteFace (g.newtonPolygon v) (-(y₀ - h) / ((m : ℝ) - a)) a m ∧
      IsFiniteFace (g.newtonPolygon v) (-h / ((d : ℝ) - m)) m d ∧ g.newtonPolygon v d = 0 ∧
      (∀ n ∈ Set.Icc a m, g.newtonPolygon v n =
        ((y₀ - ((y₀ - h) / ((m : ℝ) - a)) * ((n : ℝ) - a) : ℝ) : WithTop ℝ)) ∧
      (∀ n ∈ Set.Icc m d, g.newtonPolygon v n =
        ((h - (h / ((d : ℝ) - m)) * ((n : ℝ) - m) : ℝ) : WithTop ℝ)) := by
  set σ₁ : ℝ := -(y₀ - h) / ((m : ℝ) - a); set c₁ : ℝ := y₀ - σ₁ * a
  set σ₂ : ℝ := -h / ((d : ℝ) - m); set c₂ : ℝ := h - σ₂ * m
  have hma : (0 : ℝ) < (m : ℝ) - a := sub_pos.mpr (by exact_mod_cast ham)
  have hdm : (0 : ℝ) < (d : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmd)
  have hσ₂_neg : σ₂ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hh0) hdm
  have hc₁a : c₁ + σ₁ * a = y₀ := by simp [c₁]
  have hc₁m : c₁ + σ₁ * m = h := by dsimp [c₁, σ₁]; field_simp; ring
  have hc₂m : c₂ + σ₂ * m = h := by simp [c₂]
  have hc₂d : c₂ + σ₂ * d = 0 := by dsimp [c₂, σ₂]; field_simp; ring
  have hsupp₁ := isSupportingLine_of_three_step (hslope.trans hσ₂_neg) hpre h1 h2 h0 hc₁a.le
    hc₁m.le (by nlinarith)
  have hsupp₂ := isSupportingLine_of_three_step hσ₂_neg hpre h1 h2 h0 (by nlinarith) hc₂m.le hc₂d.le
  obtain ⟨hface₁, heq₁⟩ := isFiniteFace_newtonPolygon_of_supporting ham.le hsupp₁
    (by rw [hga, hc₁a]) (by rw [hgm, hc₁m])
    (fun n hn ↦ by rw [newtonPolygon_eq_top_of_lt_start hpre hn]; exact WithTop.coe_lt_top _)
    fun n hn ↦ line_lt_newtonPolygon_of_supp hsupp₂ (by nlinarith [Nat.cast_lt (α := ℝ).mpr hn])
  obtain ⟨hface₂, heq₂⟩ := isFiniteFace_newtonPolygon_of_supporting hmd.le hsupp₂
    (by rw [hgm, hc₂m]) (by rw [hgd, hc₂d, WithTop.coe_zero])
    (fun n hn ↦ line_lt_newtonPolygon_of_supp hsupp₁ (by nlinarith [Nat.cast_lt (α := ℝ).mpr hn]))
    fun n hn ↦ line_lt_newtonPolygon_of_supp
      ((isSupportingLine_iff_forall (σ := 0) (c := 0)).mpr fun k ↦ by simpa using h0 k)
      (by nlinarith [Nat.cast_lt (α := ℝ).mpr hn])
  exact ⟨hface₁, hface₂, by rw [heq₂ d ⟨hmd.le, le_rfl⟩, hc₂d, WithTop.coe_zero],
    fun n hn ↦ by rw [heq₁ n hn, WithTop.coe_eq_coe]; simp only [c₁, σ₁]; ring,
    fun n hn ↦ by rw [heq₂ n hn, WithTop.coe_eq_coe]; simp only [c₂, σ₂]; ring⟩

end SharedRingHelpers

section SharedRootHelpers
variable {K : Type*} [NormedField K] [CompleteSpace K] {v : AddValuation K (WithTop ℝ)} {b : ℝ}

private lemma evalAt_sub_C_eq_zero_iff (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧}
    (hf_int : ∀ n, (0 : WithTop ℝ) ≤ v (f.coeff n)) {c x : K}
    (hx_pos : (0 : WithTop ℝ) < v x) : (f - C c).evalAt x = 0 ↔ f.evalAt x = c := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  have hres_f := isRestricted_norm_of_forall_nonneg_addValuation hb hv hf_int hx_pos
  have hres_negC : (-C c : K⟦X⟧).IsRestricted ‖x‖ := by
    simpa using TauCeti.PowerSeries.isRestricted_polynomial (Polynomial.C (-c)) (c := ‖x‖)
  rw [sub_eq_add_neg, hres_f.evalAt_add hres_negC le_rfl, evalAt_neg, evalAt_C,
    Algebra.algebraMap_self_apply, ← sub_eq_add_neg, sub_eq_zero]

private lemma exists_edge_in_range_of_root (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {g : K⟦X⟧} (hg0 : g ≠ 0)
    (hg_int : ∀ n, (0 : WithTop ℝ) ≤ v (g.coeff n)) {a d : ℕ}
    (hd : g.newtonPolygon v d = 0) (hstart : ∀ l, g.newtonPolygon v l ≠ ⊤ → a ≤ l)
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : g.evalAt x = 0) :
    ∃ l, a ≤ l ∧ l < d ∧ unitSlope (g.newtonPolygon v) l = -(v x).untop₀ := by
  obtain ⟨l, hl_edge, hl_slope⟩ :=
    exists_unitSlope_eq_neg_addValuation_of_evalAt_eq_zero v hb hv hg0 hg_int hx_pos hx_fin hroot
  have hσ_neg : -(v x).untop₀ < 0 := neg_lt_zero.mpr <| by
    rwa [← WithTop.coe_untop₀_of_ne_top hx_fin, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx_pos
  exact ⟨l, hstart l (mem_finiteEdges.mp hl_edge).1, not_le.mp fun hge ↦ not_le_of_gt hσ_neg
    (hl_slope ▸ nonneg_unitSlope_of_newtonPolygon_eq_zero hg_int hd hl_edge hge), hl_slope⟩

private lemma addValuation_eq_of_single_face_root (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {g : K⟦X⟧} (hg0 : g ≠ 0)
    (hg_int : ∀ n, (0 : WithTop ℝ) ≤ v (g.coeff n)) {σ τ : ℝ} {a d : ℕ} (hτ : -σ = τ)
    (hface : IsFiniteFace (g.newtonPolygon v) σ a d) (hd : g.newtonPolygon v d = 0)
    (hstart : ∀ l, g.newtonPolygon v l ≠ ⊤ → a ≤ l)
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : g.evalAt x = 0) :
    v x = (τ : WithTop ℝ) := by
  obtain ⟨l, hla, hld, hl⟩ :=
    exists_edge_in_range_of_root hb hv hg0 hg_int hd hstart hx_pos hx_fin hroot
  rw [← WithTop.coe_untop₀_of_ne_top hx_fin, WithTop.coe_eq_coe]
  linarith [hl.symm.trans (hface.unitSlope_eq hla hld)]

private lemma addValuation_eq_of_two_face_root (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {g : K⟦X⟧} (hg0 : g ≠ 0)
    (hg_int : ∀ n, (0 : WithTop ℝ) ≤ v (g.coeff n)) {σ₁ σ₂ τ₁ τ₂ : ℝ} {a m d : ℕ}
    (hτ₁ : -σ₁ = τ₁) (hτ₂ : -σ₂ = τ₂) (hface₁ : IsFiniteFace (g.newtonPolygon v) σ₁ a m)
    (hface₂ : IsFiniteFace (g.newtonPolygon v) σ₂ m d) (hd : g.newtonPolygon v d = 0)
    (hstart : ∀ l, g.newtonPolygon v l ≠ ⊤ → a ≤ l)
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : g.evalAt x = 0) :
    v x = (τ₁ : WithTop ℝ) ∨ v x = (τ₂ : WithTop ℝ) := by
  obtain ⟨l, hla, hld, hl⟩ :=
    exists_edge_in_range_of_root hb hv hg0 hg_int hd hstart hx_pos hx_fin hroot
  rcases lt_or_ge l m with hlm | hml
  · left; rw [← WithTop.coe_untop₀_of_ne_top hx_fin, WithTop.coe_eq_coe]
    linarith [hl.symm.trans (hface₁.unitSlope_eq hla hlm)]
  · right; rw [← WithTop.coe_untop₀_of_ne_top hx_fin, WithTop.coe_eq_coe]
    linarith [hl.symm.trans (hface₂.unitSlope_eq hml hld)]

end SharedRootHelpers

namespace HasHeightTwoNewtonProfile

section Faces
variable {R : Type*} [Ring R] {p : ℕ} [hp : Fact p.Prime] {v : AddValuation R (WithTop ℝ)}
  {h γ : ℝ} {f : R⟦X⟧} {c : R}

private lemma profile_of_lt (hf : HasHeightTwoNewtonProfile p v h f)
    (hh0 : 0 < h) (hhp : h < (p : ℝ) / (p + 1)) :
    IsFiniteFace (f.newtonPolygon v) (-(1 - h) / ((p : ℝ) - 1)) 1 p ∧
      IsFiniteFace (f.newtonPolygon v) (-h / ((p : ℝ) * ((p : ℝ) - 1))) p (p ^ 2) ∧
      f.newtonPolygon v (p ^ 2) = 0 ∧
      (∀ n ∈ Set.Icc 1 p, f.newtonPolygon v n =
        ((1 - ((1 - h) / ((p : ℝ) - 1)) * ((n : ℝ) - 1) : ℝ) : WithTop ℝ)) ∧
      (∀ n ∈ Set.Icc p (p ^ 2), f.newtonPolygon v n =
        ((h - (h / ((p : ℝ) * ((p : ℝ) - 1))) * ((n : ℝ) - p) : ℝ) : WithTop ℝ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpp2 : p < p ^ 2 := by nlinarith [hp.out.one_lt]
  have e2 : (p : ℝ) ^ 2 - p = (p : ℝ) * ((p : ℝ) - 1) := by ring
  have hslope : -(1 - h) / ((p : ℝ) - (1 : ℕ)) < -h / (((p ^ 2 : ℕ) : ℝ) - p) := by
    push_cast; rw [e2, div_lt_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
    nlinarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) + 1)).mp hhp]
  obtain ⟨hf1, hf2, hd0, heq1, heq2⟩ := isFiniteFace_of_two_step hp.out.one_lt hpp2 hh0 hslope
    (fun n hn ↦ by obtain rfl := Nat.lt_one_iff.mp hn; exact hf.1) (by simpa using hf.2.1)
    hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.2.2
  exact ⟨by simpa using hf1, by simpa [e2] using hf2, hd0,
    fun n hn ↦ by simpa using heq1 n hn, fun n hn ↦ by simpa [e2] using heq2 n hn⟩

/-- First finite face $(1, 1) \to (p, h)$ of `f.newtonPolygon v` when $0 < h < p / (p + 1)$. -/
theorem isFiniteFace_first_of_lt (hf : HasHeightTwoNewtonProfile p v h f)
    (hh0 : 0 < h) (hhp : h < (p : ℝ) / (p + 1)) :
    IsFiniteFace (f.newtonPolygon v) (-(1 - h) / ((p : ℝ) - 1)) 1 p :=
  (hf.profile_of_lt hh0 hhp).1

/-- Second finite face $(p, h) \to (p^2, 0)$ of `f.newtonPolygon v` when $0 < h < p / (p + 1)$. -/
theorem isFiniteFace_second_of_lt (hf : HasHeightTwoNewtonProfile p v h f)
    (hh0 : 0 < h) (hhp : h < (p : ℝ) / (p + 1)) :
    IsFiniteFace (f.newtonPolygon v) (-h / ((p : ℝ) * ((p : ℝ) - 1))) p (p ^ 2) :=
  (hf.profile_of_lt hh0 hhp).2.1

/-- Height formula on $[1, p]$ for `f.newtonPolygon v` when $0 < h < p / (p + 1)$. -/
theorem newtonPolygon_eq_first_of_lt (hf : HasHeightTwoNewtonProfile p v h f)
    (hh0 : 0 < h) (hhp : h < (p : ℝ) / (p + 1)) {n : ℕ} (hn : n ∈ Set.Icc 1 p) :
    f.newtonPolygon v n =
      ((1 - ((1 - h) / ((p : ℝ) - 1)) * ((n : ℝ) - 1) : ℝ) : WithTop ℝ) :=
  (hf.profile_of_lt hh0 hhp).2.2.2.1 n hn

/-- Height formula on $[p, p^2]$ for `f.newtonPolygon v` when $0 < h < p / (p + 1)$. -/
theorem newtonPolygon_eq_second_of_lt (hf : HasHeightTwoNewtonProfile p v h f)
    (hh0 : 0 < h) (hhp : h < (p : ℝ) / (p + 1)) {n : ℕ} (hn : n ∈ Set.Icc p (p ^ 2)) :
    f.newtonPolygon v n =
      ((h - (h / ((p : ℝ) * ((p : ℝ) - 1))) * ((n : ℝ) - p) : ℝ) : WithTop ℝ) :=
  (hf.profile_of_lt hh0 hhp).2.2.2.2 n hn

private lemma profile_of_ge (hf : HasHeightTwoNewtonProfile p v h f)
    (hhp : (p : ℝ) / (p + 1) ≤ h) :
    IsFiniteFace (f.newtonPolygon v) (-1 / ((p : ℝ) ^ 2 - 1)) 1 (p ^ 2) ∧
      f.newtonPolygon v (p ^ 2) = 0 ∧
      ∀ n ∈ Set.Icc 1 (p ^ 2), f.newtonPolygon v n =
        ((1 - (1 / ((p : ℝ) ^ 2 - 1)) * ((n : ℝ) - 1) : ℝ) : WithTop ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpp2 : p < p ^ 2 := by nlinarith [hp.out.one_lt]
  have hmid : (1 : ℝ) + (-1 / (((p ^ 2 : ℕ) : ℝ) - (1 : ℕ))) * ((p : ℝ) - (1 : ℕ)) ≤ h := by
    convert hhp using 1; push_cast; have : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp; ring
  obtain ⟨hface, hd0, heq⟩ := isFiniteFace_of_single_step (hp.out.one_lt.trans hpp2) zero_lt_one
    (fun n hn ↦ by obtain rfl := Nat.lt_one_iff.mp hn; exact hf.1) (by simpa using hf.2.1)
    hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.2.2 hmid
  exact ⟨by simpa using hface, hd0, fun n hn ↦ by simpa using heq n hn⟩

/-- Single finite face $(1, 1) \to (p^2, 0)$ of `f.newtonPolygon v` when $h \ge p / (p + 1)$. -/
theorem isFiniteFace_of_ge (hf : HasHeightTwoNewtonProfile p v h f) (hhp : (p : ℝ) / (p + 1) ≤ h) :
    IsFiniteFace (f.newtonPolygon v) (-1 / ((p : ℝ) ^ 2 - 1)) 1 (p ^ 2) := (hf.profile_of_ge hhp).1

/-- Height formula on $[1, p^2]$ for `f.newtonPolygon v` when $h \ge p / (p + 1)$. -/
theorem newtonPolygon_eq_of_ge (hf : HasHeightTwoNewtonProfile p v h f)
    (hhp : (p : ℝ) / (p + 1) ≤ h) {n : ℕ} (hn : n ∈ Set.Icc 1 (p ^ 2)) :
    f.newtonPolygon v n = ((1 - (1 / ((p : ℝ) ^ 2 - 1)) * ((n : ℝ) - 1) : ℝ) : WithTop ℝ) :=
  (hf.profile_of_ge hhp).2.2 n hn

private lemma sub_C_lower_bounds (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hγ1 : γ ≤ 1) :
    (∀ n, 0 ≤ n → n < p → (γ : WithTop ℝ) ≤ v ((f - C c).coeff n)) ∧
      (∀ n, p ≤ n → n < p ^ 2 → (h : WithTop ℝ) ≤ v ((f - C c).coeff n)) :=
  ⟨fun n _ hnp ↦ by
    rcases n with _ | n; · rw [coeff_sub_C_zero hf.1, AddValuation.map_neg, hc]
    · rw [coeff_sub_C_of_pos f c (Nat.succ_pos n)]
      exact (WithTop.coe_le_coe.mpr hγ1).trans (hf.2.2.2.2.1 (n + 1) (by omega) hnp),
   fun n hpn hnp2 ↦ by
    rw [coeff_sub_C_of_pos f c (hp.out.pos.trans_le hpn)]; exact hf.2.2.2.2.2.1 n hpn hnp2⟩

private lemma profile_sub_C_of_gt (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hh0 : 0 < h) (hγ1 : γ ≤ 1)
    (hγ_gt : (p : ℝ) / ((p : ℝ) - 1) * h < γ) :
    IsFiniteFace ((f - C c).newtonPolygon v) (-(γ - h) / (p : ℝ)) 0 p ∧
      IsFiniteFace ((f - C c).newtonPolygon v) (-h / ((p : ℝ) * ((p : ℝ) - 1))) p (p ^ 2) ∧
      (f - C c).newtonPolygon v (p ^ 2) = 0 ∧
      (∀ n ∈ Set.Icc 0 p, (f - C c).newtonPolygon v n =
        ((γ - ((γ - h) / (p : ℝ)) * (n : ℝ) : ℝ) : WithTop ℝ)) ∧
      (∀ n ∈ Set.Icc p (p ^ 2), (f - C c).newtonPolygon v n =
        ((h - (h / ((p : ℝ) * ((p : ℝ) - 1))) * ((n : ℝ) - p) : ℝ) : WithTop ℝ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1; have hp0 : (0 : ℝ) < p := by linarith
  have hpp2 : p < p ^ 2 := by nlinarith [hp.out.one_lt]
  have e2 : (p : ℝ) ^ 2 - p = (p : ℝ) * ((p : ℝ) - 1) := by ring
  have hγ0 : 0 ≤ γ := by linarith [mul_pos (div_pos hp0 hpm1) hh0]
  have hslope : -(γ - h) / ((p : ℝ) - (0 : ℕ)) < -h / (((p ^ 2 : ℕ) : ℝ) - p) := by
    push_cast; rw [sub_zero, e2, div_lt_div_iff₀ hp0 (mul_pos hp0 hpm1)]
    rw [div_mul_eq_mul_div] at hγ_gt; nlinarith [(div_lt_iff₀ hpm1).mp hγ_gt]
  obtain ⟨h1, h2⟩ := hf.sub_C_lower_bounds hc hγ1
  obtain ⟨hf1, hf2, hd0, heq1, heq2⟩ := isFiniteFace_of_two_step hp.out.pos hpp2 hh0 hslope
    (fun _ hn ↦ absurd hn (Nat.not_lt_zero _))
    (by rw [coeff_sub_C_zero hf.1, AddValuation.map_neg, hc])
    (by rw [coeff_sub_C_of_pos f c hp.out.pos]; exact hf.2.2.1)
    (by rw [coeff_sub_C_of_pos f c (Nat.one_le_pow 2 p hp.out.pos)]; exact hf.2.2.2.1)
    h1 h2 (forall_nonneg_sub_C_of_coeff_zero hf.1 hf.2.2.2.2.2.2 hc hγ0)
  exact ⟨by simpa using hf1, by simpa [e2] using hf2, hd0,
    fun n hn ↦ by simpa using heq1 n hn, fun n hn ↦ by simpa [e2] using heq2 n hn⟩

/-- First face $(0, \gamma) \to (p, h)$ of `f - C c` when $\frac{p}{p-1}h < v(c) = \gamma \le 1$. -/
theorem isFiniteFace_sub_C_first_of_gt (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hh0 : 0 < h) (hγ1 : γ ≤ 1)
    (hγ_gt : (p : ℝ) / ((p : ℝ) - 1) * h < γ) :
    IsFiniteFace ((f - C c).newtonPolygon v) (-(γ - h) / (p : ℝ)) 0 p :=
  (hf.profile_sub_C_of_gt hc hh0 hγ1 hγ_gt).1

/-- Second face $(p, h) \to (p^2, 0)$ of `f - C c` when $\frac{p}{p-1}h < v(c) = \gamma \le 1$. -/
theorem isFiniteFace_sub_C_second_of_gt (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hh0 : 0 < h) (hγ1 : γ ≤ 1)
    (hγ_gt : (p : ℝ) / ((p : ℝ) - 1) * h < γ) :
    IsFiniteFace ((f - C c).newtonPolygon v) (-h / ((p : ℝ) * ((p : ℝ) - 1))) p (p ^ 2) :=
  (hf.profile_sub_C_of_gt hc hh0 hγ1 hγ_gt).2.1

/-- Height on $[0, p]$ for `f - C c` when $\frac{p}{p-1} h < v(c) = \gamma \le 1$. -/
theorem newtonPolygon_sub_C_eq_first_of_gt (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hh0 : 0 < h) (hγ1 : γ ≤ 1)
    (hγ_gt : (p : ℝ) / ((p : ℝ) - 1) * h < γ) {n : ℕ} (hn : n ∈ Set.Icc 0 p) :
    (f - C c).newtonPolygon v n = ((γ - ((γ - h) / (p : ℝ)) * (n : ℝ) : ℝ) : WithTop ℝ) :=
  (hf.profile_sub_C_of_gt hc hh0 hγ1 hγ_gt).2.2.2.1 n hn

/-- Height on $[p, p^2]$ for `f - C c` when $\frac{p}{p-1} h < v(c) = \gamma \le 1$. -/
theorem newtonPolygon_sub_C_eq_second_of_gt (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hh0 : 0 < h) (hγ1 : γ ≤ 1)
    (hγ_gt : (p : ℝ) / ((p : ℝ) - 1) * h < γ) {n : ℕ} (hn : n ∈ Set.Icc p (p ^ 2)) :
    (f - C c).newtonPolygon v n =
      ((h - (h / ((p : ℝ) * ((p : ℝ) - 1))) * ((n : ℝ) - p) : ℝ) : WithTop ℝ) :=
  (hf.profile_sub_C_of_gt hc hh0 hγ1 hγ_gt).2.2.2.2 n hn

private lemma profile_sub_C_of_le (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ_le : γ ≤ (p : ℝ) / ((p : ℝ) - 1) * h) :
    IsFiniteFace ((f - C c).newtonPolygon v) (-γ / (p : ℝ) ^ 2) 0 (p ^ 2) ∧
      (f - C c).newtonPolygon v (p ^ 2) = 0 ∧
      ∀ n ∈ Set.Icc 0 (p ^ 2), (f - C c).newtonPolygon v n =
        ((γ - (γ / (p : ℝ) ^ 2) * (n : ℝ) : ℝ) : WithTop ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1; have hp0 : (0 : ℝ) < p := by linarith
  have hpp2 : p < p ^ 2 := by nlinarith [hp.out.one_lt]
  have hmid : γ + (-γ / (((p ^ 2 : ℕ) : ℝ) - (0 : ℕ))) * ((p : ℝ) - (0 : ℕ)) ≤ h := by
    have heq : γ + (-γ / (((p ^ 2 : ℕ) : ℝ) - (0 : ℕ))) * ((p : ℝ) - (0 : ℕ)) =
        γ * ((p : ℝ) - 1) / (p : ℝ) := by push_cast; field_simp; ring
    rw [heq, div_le_iff₀ hp0]; rw [div_mul_eq_mul_div] at hγ_le
    linarith [(le_div_iff₀ hpm1).mp hγ_le]
  obtain ⟨h1, h2⟩ := hf.sub_C_lower_bounds hc hγ1
  obtain ⟨hface, hd0, heq⟩ := isFiniteFace_of_single_step (hp.out.pos.trans hpp2) hγ0
    (fun _ hn ↦ absurd hn (Nat.not_lt_zero _))
    (by rw [coeff_sub_C_zero hf.1, AddValuation.map_neg, hc])
    (by rw [coeff_sub_C_of_pos f c (Nat.one_le_pow 2 p hp.out.pos)]; exact hf.2.2.2.1)
    h1 h2 (forall_nonneg_sub_C_of_coeff_zero hf.1 hf.2.2.2.2.2.2 hc hγ0.le) hmid
  exact ⟨by simpa using hface, hd0, fun n hn ↦ by simpa using heq n hn⟩

/-- Single face $(0, \gamma) \to (p^2, 0)$ of `f - C c` ($0 < v(c) \le \min(1, \frac{p}{p-1}h)$). -/
theorem isFiniteFace_sub_C_of_le (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ_le : γ ≤ (p : ℝ) / ((p : ℝ) - 1) * h) :
    IsFiniteFace ((f - C c).newtonPolygon v) (-γ / (p : ℝ) ^ 2) 0 (p ^ 2) :=
  (hf.profile_sub_C_of_le hc hγ0 hγ1 hγ_le).1

/-- Height on $[0, p^2]$ for `f - C c` when $0 < v(c) = \gamma \le \min(1, \frac{p}{p-1} h)$. -/
theorem newtonPolygon_sub_C_eq_of_le (hf : HasHeightTwoNewtonProfile p v h f)
    (hc : v c = (γ : WithTop ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ_le : γ ≤ (p : ℝ) / ((p : ℝ) - 1) * h) {n : ℕ} (hn : n ∈ Set.Icc 0 (p ^ 2)) :
    (f - C c).newtonPolygon v n = ((γ - (γ / (p : ℝ) ^ 2) * (n : ℝ) : ℝ) : WithTop ℝ) :=
  (hf.profile_sub_C_of_le hc hγ0 hγ1 hγ_le).2.2 n hn

end Faces

section Roots
variable {K : Type*} [NormedField K] [CompleteSpace K] {p : ℕ} [hp : Fact p.Prime]
  {v : AddValuation K (WithTop ℝ)} {b h γ : ℝ} {f : K⟦X⟧} {c : K}

/-- **Height-$2$ root-valuation dichotomy ($c = 0$, break regime $0 < h < p / (p + 1)$).** -/
theorem addValuation_root_of_lt (hf : HasHeightTwoNewtonProfile p v h f)
    (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    (hh0 : 0 < h) (hhp : h < (p : ℝ) / (p + 1))
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : f.evalAt x = 0) :
    v x = (((1 - h) / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) ∨
      v x = ((h / ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : WithTop ℝ) := by
  obtain ⟨hf1, hf2, hd0, -⟩ := hf.profile_of_lt hh0 hhp
  exact addValuation_eq_of_two_face_root hb hv hf.ne_zero hf.2.2.2.2.2.2 (by ring) (by ring)
    hf1 hf2 hd0 (fun _ ↦ pos_of_newtonPolygon_zero_eq_top hf.newtonPolygon_zero)
    hx_pos hx_fin hroot

/-- **Height-$2$ root valuation ($c = 0$, single-segment regime $h \ge p / (p + 1)$).** -/
theorem addValuation_root_of_ge (hf : HasHeightTwoNewtonProfile p v h f)
    (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) (hhp : (p : ℝ) / (p + 1) ≤ h)
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : f.evalAt x = 0) :
    v x = ((1 / ((p : ℝ) ^ 2 - 1) : ℝ) : WithTop ℝ) := by
  obtain ⟨hface, hd0, -⟩ := hf.profile_of_ge hhp
  exact addValuation_eq_of_single_face_root hb hv hf.ne_zero hf.2.2.2.2.2.2 (by ring)
    hface hd0 (fun _ ↦ pos_of_newtonPolygon_zero_eq_top hf.newtonPolygon_zero) hx_pos hx_fin hroot

/-- **Height-$2$ preimage dichotomy ($v(c) = \gamma \in (\frac{p}{p-1} h, 1]$, $h > 0$).** -/
theorem addValuation_preimage_of_gt (hf : HasHeightTwoNewtonProfile p v h f)
    (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    (hc : v c = (γ : WithTop ℝ)) (hh0 : 0 < h) (hγ1 : γ ≤ 1)
    (hγ_gt : (p : ℝ) / ((p : ℝ) - 1) * h < γ)
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : f.evalAt x = c) :
    v x = (((γ - h) / (p : ℝ) : ℝ) : WithTop ℝ) ∨
      v x = ((h / ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : WithTop ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hγ0 : 0 ≤ γ := by
    linarith [mul_pos (div_pos (by linarith : (0 : ℝ) < p) (sub_pos.mpr hp1)) hh0]
  obtain ⟨hf1, hf2, hd0, -⟩ := hf.profile_sub_C_of_gt hc hh0 hγ1 hγ_gt
  exact addValuation_eq_of_two_face_root hb hv (sub_C_ne_zero_of_coeff_one_val_eq_one hf.2.1 c)
    (forall_nonneg_sub_C_of_coeff_zero hf.1 hf.2.2.2.2.2.2 hc hγ0) (by ring) (by ring)
    hf1 hf2 hd0 (fun l _ ↦ Nat.zero_le l) hx_pos hx_fin
    ((evalAt_sub_C_eq_zero_iff hb hv hf.2.2.2.2.2.2 hx_pos).mpr hroot)

/-- **Height-$2$ preimage valuation ($0 < v(c) = \gamma \le \min(1, \frac{p}{p-1} h)$).** -/
theorem addValuation_preimage_of_le (hf : HasHeightTwoNewtonProfile p v h f)
    (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    (hc : v c = (γ : WithTop ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ_le : γ ≤ (p : ℝ) / ((p : ℝ) - 1) * h)
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : f.evalAt x = c) :
    v x = ((γ / (p : ℝ) ^ 2 : ℝ) : WithTop ℝ) := by
  obtain ⟨hface, hd0, -⟩ := hf.profile_sub_C_of_le hc hγ0 hγ1 hγ_le
  exact addValuation_eq_of_single_face_root hb hv (sub_C_ne_zero_of_coeff_one_val_eq_one hf.2.1 c)
    (forall_nonneg_sub_C_of_coeff_zero hf.1 hf.2.2.2.2.2.2 hc hγ0.le) (by ring)
    hface hd0 (fun l _ ↦ Nat.zero_le l) hx_pos hx_fin
    ((evalAt_sub_C_eq_zero_iff hb hv hf.2.2.2.2.2.2 hx_pos).mpr hroot)

end Roots
end HasHeightTwoNewtonProfile

namespace HasHeightOneNewtonProfile

section Ring
variable {R : Type*} [Ring R] {p : ℕ} [hp : Fact p.Prime] {v : AddValuation R (WithTop ℝ)}
  {γ : ℝ} {f : R⟦X⟧} {c : R}

private lemma profile_zero (hf : HasHeightOneNewtonProfile p v f) :
    IsFiniteFace (f.newtonPolygon v) (-1 / ((p : ℝ) - 1)) 1 p ∧ f.newtonPolygon v p = 0 ∧
      ∀ n ∈ Set.Icc 1 p, f.newtonPolygon v n =
        ((1 - (1 / ((p : ℝ) - 1)) * ((n : ℝ) - 1) : ℝ) : WithTop ℝ) := by
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  have hmid : (1 : ℝ) + (-1 / ((p : ℝ) - (1 : ℕ))) * ((p : ℝ) - (1 : ℕ)) ≤ 0 := by
    push_cast; field_simp; linarith
  obtain ⟨hface, hd0, heq⟩ := isFiniteFace_of_single_step hp.out.one_lt zero_lt_one
    (fun n hn ↦ by obtain rfl := Nat.lt_one_iff.mp hn; exact hf.1) (by simpa using hf.2.1)
    hf.2.2.1 hf.2.2.2.1 (fun _ h1 h2 ↦ absurd h2 (not_lt.mpr h1)) hf.2.2.2.2 hmid
  exact ⟨by simpa using hface, hd0, fun n hn ↦ by simpa using heq n hn⟩

/-- Single finite face $(1, 1) \to (p, 0)$ of `f.newtonPolygon v` for a height-$1$ profile. -/
theorem isFiniteFace (hf : HasHeightOneNewtonProfile p v f) :
    IsFiniteFace (f.newtonPolygon v) (-1 / ((p : ℝ) - 1)) 1 p := hf.profile_zero.1

/-- Height formula on $[1, p]$ for `f.newtonPolygon v` in the height-$1$ case. -/
theorem newtonPolygon_eq (hf : HasHeightOneNewtonProfile p v f) {n : ℕ} (hn : n ∈ Set.Icc 1 p) :
    f.newtonPolygon v n = ((1 - (1 / ((p : ℝ) - 1)) * ((n : ℝ) - 1) : ℝ) : WithTop ℝ) :=
  hf.profile_zero.2.2 n hn

private lemma profile_sub_C (hf : HasHeightOneNewtonProfile p v f)
    (hc : v c = (γ : WithTop ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsFiniteFace ((f - C c).newtonPolygon v) (-γ / (p : ℝ)) 0 p ∧
      (f - C c).newtonPolygon v p = 0 ∧
      ∀ n ∈ Set.Icc 0 p, (f - C c).newtonPolygon v n =
        ((γ - (γ / (p : ℝ)) * (n : ℝ) : ℝ) : WithTop ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hmid : γ + (-γ / ((p : ℝ) - (0 : ℕ))) * ((p : ℝ) - (0 : ℕ)) ≤ 0 := by
    push_cast; field_simp; linarith
  have h1 : ∀ n, 0 ≤ n → n < p → (γ : WithTop ℝ) ≤ v ((f - C c).coeff n) := fun n _ hnp ↦ by
    rcases n with _ | n; · rw [coeff_sub_C_zero hf.1, AddValuation.map_neg, hc]
    · rw [coeff_sub_C_of_pos f c (Nat.succ_pos n)]
      exact (WithTop.coe_le_coe.mpr hγ1).trans (hf.2.2.2.1 (n + 1) (by omega) hnp)
  obtain ⟨hface, hd0, heq⟩ := isFiniteFace_of_single_step hp.out.pos hγ0
    (fun _ hn ↦ absurd hn (Nat.not_lt_zero _))
    (by rw [coeff_sub_C_zero hf.1, AddValuation.map_neg, hc])
    (by rw [coeff_sub_C_of_pos f c hp.out.pos]; exact hf.2.2.1)
    h1 (fun _ h1 h2 ↦ absurd h2 (not_lt.mpr h1))
    (forall_nonneg_sub_C_of_coeff_zero hf.1 hf.2.2.2.2 hc hγ0.le) hmid
  exact ⟨by simpa using hface, hd0, fun n hn ↦ by simpa using heq n hn⟩

/-- Single face $(0, \gamma) \to (p, 0)$ of `f - C c` in height $1$ ($0 < v(c) = \gamma \le 1$). -/
theorem isFiniteFace_sub_C (hf : HasHeightOneNewtonProfile p v f)
    (hc : v c = (γ : WithTop ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsFiniteFace ((f - C c).newtonPolygon v) (-γ / (p : ℝ)) 0 p := (hf.profile_sub_C hc hγ0 hγ1).1

/-- Height on $[0, p]$ for `f - C c` in height $1$ with $0 < v(c) = \gamma \le 1$. -/
theorem newtonPolygon_sub_C_eq (hf : HasHeightOneNewtonProfile p v f) (hc : v c = (γ : WithTop ℝ))
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {n : ℕ} (hn : n ∈ Set.Icc 0 p) :
    (f - C c).newtonPolygon v n = ((γ - (γ / (p : ℝ)) * (n : ℝ) : ℝ) : WithTop ℝ) :=
  (hf.profile_sub_C hc hγ0 hγ1).2.2 n hn

end Ring

section Roots
variable {K : Type*} [NormedField K] [CompleteSpace K] {p : ℕ} [Fact p.Prime]
  {v : AddValuation K (WithTop ℝ)} {b γ : ℝ} {f : K⟦X⟧} {c : K}

/-- **Height-$1$ root valuation ($c = 0$):** $v(x) = 1 / (p - 1)$ for $0 < v(x) < \infty$. -/
theorem addValuation_root (hf : HasHeightOneNewtonProfile p v f)
    (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : f.evalAt x = 0) :
    v x = ((1 / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) := by
  obtain ⟨hface, hd0, -⟩ := hf.profile_zero
  exact addValuation_eq_of_single_face_root hb hv hf.ne_zero hf.2.2.2.2 (by ring) hface hd0
    (fun _ ↦ pos_of_newtonPolygon_zero_eq_top hf.newtonPolygon_zero) hx_pos hx_fin hroot

/-- **Height-$1$ preimage valuation ($0 < v(c) = \gamma \le 1$):** $v(x) = \gamma / p$. -/
theorem addValuation_preimage (hf : HasHeightOneNewtonProfile p v f)
    (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    (hc : v c = (γ : WithTop ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {x : K} (hx_pos : (0 : WithTop ℝ) < v x) (hx_fin : v x ≠ ⊤) (hroot : f.evalAt x = c) :
    v x = ((γ / (p : ℝ) : ℝ) : WithTop ℝ) := by
  obtain ⟨hface, hd0, -⟩ := hf.profile_sub_C hc hγ0 hγ1
  exact addValuation_eq_of_single_face_root hb hv (sub_C_ne_zero_of_coeff_one_val_eq_one hf.2.1 c)
    (forall_nonneg_sub_C_of_coeff_zero hf.1 hf.2.2.2.2 hc hγ0.le) (by ring) hface hd0
    (fun l _ ↦ Nat.zero_le l) hx_pos hx_fin
    ((evalAt_sub_C_eq_zero_iff hb hv hf.2.2.2.2 hx_pos).mpr hroot)

end Roots
end HasHeightOneNewtonProfile

section PadicComplexWitnesses
variable {p : ℕ} [hp : Fact p.Prime]

/-- Explicit witness over $\mathbb{C}_p$: $p X + \pi X^p + X^{p^2}$ satisfies
`HasHeightTwoNewtonProfile` whenever $v_p(\pi) = h \ge 0$. -/
theorem hasHeightTwoNewtonProfile_padicComplex_witness {π : ℂ_[p]} {h : ℝ} (hh : 0 ≤ h)
    (hπ : PaperLib.PadicComplex.addVal p π = (h : WithTop ℝ)) :
    HasHeightTwoNewtonProfile p (PaperLib.PadicComplex.addVal p) h
      ((Polynomial.C (p : ℂ_[p]) * Polynomial.X + Polynomial.C π * Polynomial.X ^ p +
        Polynomial.X ^ (p ^ 2) : ℂ_[p][X]) : ℂ_[p]⟦X⟧) := by
  have hp1 : 1 < p := hp.out.one_lt; have hpp2 : p < p ^ 2 := by nlinarith
  have h1p2 : 1 < p ^ 2 := hp1.trans hpp2; have hp20 : p ^ 2 ≠ 0 := by omega
  set P : ℂ_[p][X] := Polynomial.C (p : ℂ_[p]) * Polynomial.X +
    Polynomial.C π * Polynomial.X ^ p + Polynomial.X ^ (p ^ 2)
  have hcoeff (k : ℕ) : ((P : ℂ_[p]⟦X⟧).coeff k) = (if k = 1 then (p : ℂ_[p]) else 0) +
      (if k = p then π else 0) + (if k = p ^ 2 then 1 else 0) := by
    rw [Polynomial.coeff_coe]; simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow, eq_comm]
  refine ⟨by rw [hcoeff 0]; simp [hp.out.ne_zero.symm, hp20.symm],
    by rw [hcoeff 1]; simp [hp1.ne, h1p2.ne], by rw [hcoeff p]; simp [hp1.ne', hpp2.ne, hπ],
    by rw [hcoeff (p ^ 2), ite_eq_right h1p2.ne', ite_eq_right hpp2.ne', ite_eq_left rfl]; simp,
    fun k _ hkp ↦ by
      rw [hcoeff k]; by_cases h1 : k = 1 <;> simp [*, hkp.ne, (hkp.trans hpp2).ne, hp1.ne, h1p2.ne],
    fun k hkp hkp2 ↦ by
      rw [hcoeff k]; by_cases hp' : k = p <;>
        simp [*, hp1.ne', hpp2.ne, (hp1.trans_le hkp).ne', hkp2.ne],
    fun k ↦ by
      rw [hcoeff k]; by_cases h1 : k = 1; · simp [h1, hp1.ne, h1p2.ne]
      by_cases hp' : k = p; · simp [hp', hp1.ne', hpp2.ne, hπ, ← WithTop.coe_zero, hh]
      rw [ite_eq_right h1, ite_eq_right hp']; by_cases hp2 : k = p ^ 2 <;> simp [hp2]⟩

/-- Active break-regime witness over $\mathbb{C}_p$ with $h = 1 / p \in (0, p / (p + 1))$. -/
theorem exists_hasHeightTwoNewtonProfile_padicComplex_break :
    ∃ π : ℂ_[p], PaperLib.PadicComplex.addVal p π = ((1 / (p : ℝ) : ℝ) : WithTop ℝ) ∧
      (0 : ℝ) < 1 / (p : ℝ) ∧ 1 / (p : ℝ) < (p : ℝ) / ((p : ℝ) + 1) ∧
      HasHeightTwoNewtonProfile p (PaperLib.PadicComplex.addVal p) (1 / (p : ℝ))
        ((Polynomial.C (p : ℂ_[p]) * Polynomial.X + Polynomial.C π * Polynomial.X ^ p +
          Polynomial.X ^ (p ^ 2) : ℂ_[p][X]) : ℂ_[p]⟦X⟧) := by
  obtain ⟨π, hπpow⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp.out.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hπ0 : π ≠ 0 := fun h0 ↦ (Nat.cast_ne_zero (R := ℂ_[p])).mpr hp.out.ne_zero <| by
    rw [← hπpow, h0, zero_pow hp.out.ne_zero]
  have hπval : PaperLib.PadicComplex.addVal p π = ((1 / (p : ℝ) : ℝ) : WithTop ℝ) := by
    have hfin := (PaperLib.PadicComplex.addVal p).ne_top_iff.mpr hπ0
    have hval := congrArg (PaperLib.PadicComplex.addVal p) hπpow
    rw [AddValuation.map_pow, PaperLib.PadicComplex.addVal_p,
      ← WithTop.coe_untop₀_of_ne_top hfin, ← WithTop.coe_nsmul, ← WithTop.coe_one,
      WithTop.coe_eq_coe, nsmul_eq_mul] at hval
    rw [← WithTop.coe_untop₀_of_ne_top hfin, eq_one_div_of_mul_eq_one_right hval]
  exact ⟨π, hπval, one_div_pos.mpr hp0, by rw [div_lt_div_iff₀ hp0 (by linarith)]; nlinarith,
    hasHeightTwoNewtonProfile_padicComplex_witness (one_div_nonneg.mpr hp0.le) hπval⟩

/-- Explicit witness over $\mathbb{C}_p$: $p X + X^p$ satisfies `HasHeightOneNewtonProfile`. -/
theorem hasHeightOneNewtonProfile_padicComplex_witness :
    HasHeightOneNewtonProfile p (PaperLib.PadicComplex.addVal p)
      ((Polynomial.C (p : ℂ_[p]) * Polynomial.X + Polynomial.X ^ p : ℂ_[p][X]) : ℂ_[p]⟦X⟧) := by
  have hp1 : 1 < p := hp.out.one_lt
  set P : ℂ_[p][X] := Polynomial.C (p : ℂ_[p]) * Polynomial.X + Polynomial.X ^ p
  have hcoeff (k : ℕ) : ((P : ℂ_[p]⟦X⟧).coeff k) =
      (if k = 1 then (p : ℂ_[p]) else 0) + (if k = p then 1 else 0) := by
    rw [Polynomial.coeff_coe]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, eq_comm]
  refine ⟨by rw [hcoeff 0]; simp [hp.out.ne_zero.symm], by rw [hcoeff 1]; simp [hp1.ne],
    by rw [hcoeff p]; simp [hp1.ne'],
    fun k _ hkp ↦ by rw [hcoeff k]; by_cases h1 : k = 1 <;> simp [*, hp1.ne, hkp.ne],
    fun k ↦ by rw [hcoeff k]; by_cases h1 : k = 1; · simp [h1, hp1.ne]
               · by_cases hp' : k = p <;> simp [*, hp1.ne']⟩

/-- Non-tautology witness over $\mathbb{C}_p$: $X$ fails `HasHeightTwoNewtonProfile`. -/
theorem not_hasHeightTwoNewtonProfile_X_padicComplex (h : ℝ) :
    ¬ HasHeightTwoNewtonProfile p (PaperLib.PadicComplex.addVal p) h
        (PowerSeries.X : ℂ_[p]⟦X⟧) := fun hf ↦
  zero_ne_one (α := WithTop ℝ) (by simpa using hf.2.1)

/-- Non-tautology witness over $\mathbb{C}_p$: $X$ fails `HasHeightOneNewtonProfile`. -/
theorem not_hasHeightOneNewtonProfile_X_padicComplex :
    ¬ HasHeightOneNewtonProfile p (PaperLib.PadicComplex.addVal p)
        (PowerSeries.X : ℂ_[p]⟦X⟧) := fun hf ↦
  zero_ne_one (α := WithTop ℝ) (by simpa using hf.2.1)

end PadicComplexWitnesses
end PowerSeries

namespace Polynomial

/-- **Polynomial coordinate valuation invariance** ($f_0 = 0$, $v(f_1) = 0$, $v(f_n) \ge 0$). -/
theorem addValuation_eval_eq_of_unit_linear {R : Type*} [CommRing R]
    {v : AddValuation R (WithTop ℝ)} {f : R[X]} (hf0 : f.coeff 0 = 0) (hf1 : v (f.coeff 1) = 0)
    (hfn : ∀ n, 2 ≤ n → (0 : WithTop ℝ) ≤ v (f.coeff n))
    {t : R} (ht0 : (0 : WithTop ℝ) < v t) (ht_fin : v t ≠ ⊤) : v (f.eval t) = v t := by
  have h1mem : 1 ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr <| not_le.mp fun hle ↦
    WithTop.top_ne_zero <| by
      rwa [coeff_eq_zero_of_natDegree_lt (by omega), AddValuation.map_zero] at hf1
  have h1val : v (f.coeff 1 * t) = v t := by rw [AddValuation.map_mul, hf1, zero_add]
  have htail : v (f.coeff 1 * t) <
      v (∑ n ∈ (Finset.range (f.natDegree + 1)).erase 1, f.coeff n * t ^ n) := by
    rw [h1val]; refine v.map_lt_sum ht_fin fun n hn ↦ ?_
    rcases n with _ | _ | n
    · rw [hf0, zero_mul, AddValuation.map_zero]; exact lt_top_iff_ne_top.mpr ht_fin
    · exact absurd rfl (Finset.ne_of_mem_erase hn)
    · exact lt_addValuation_mul_pow_of_two_le (by omega) (hfn (n + 2) (by omega)) ht0 ht_fin
  rw [eval_eq_sum_range, ← Finset.add_sum_erase _ _ h1mem, pow_one,
    v.map_add_eq_of_lt_left htail, h1val]

section SubgroupPolynomial
variable {R : Type*} [CommRing R]

/-- The monic subgroup polynomial $P_D(X) := \prod_{q \in D} (X - q) \in R[X]$. -/
noncomputable def subgroupPolynomial (D : Finset R) : R[X] := ∏ q ∈ D, (X - C q)

theorem subgroupPolynomial_def (D : Finset R) : subgroupPolynomial D = ∏ q ∈ D, (X - C q) := rfl

@[simp] theorem subgroupPolynomial_empty : subgroupPolynomial (∅ : Finset R) = 1 := by
  simp [subgroupPolynomial_def]

@[simp] theorem subgroupPolynomial_singleton (a : R) :
    subgroupPolynomial ({a} : Finset R) = X - C a := by simp [subgroupPolynomial_def]

theorem subgroupPolynomial_insert [DecidableEq R] {a : R} {D : Finset R} (ha : a ∉ D) :
    subgroupPolynomial (insert a D) = (X - C a) * subgroupPolynomial D := by
  simp [subgroupPolynomial_def, Finset.prod_insert ha]

/-- The subgroup polynomial $P_D(X)$ is monic. -/
theorem monic_subgroupPolynomial (D : Finset R) : (subgroupPolynomial D).Monic :=
  monic_prod_of_monic D _ fun q _ ↦ monic_X_sub_C q

/-- Over a nontrivial commutative ring, $\deg_{\mathrm{nat}}(P_D) = |D|$. -/
theorem natDegree_subgroupPolynomial [Nontrivial R] (D : Finset R) :
    (subgroupPolynomial D).natDegree = D.card := by
  classical rw [subgroupPolynomial_def, natDegree_prod_of_monic _ _ fun q _ ↦ monic_X_sub_C q]; simp

@[simp] theorem eval_subgroupPolynomial (D : Finset R) (x : R) :
    (subgroupPolynomial D).eval x = ∏ q ∈ D, (x - q) := by simp [subgroupPolynomial_def, eval_prod]

/-- Every element $q \in D$ is a root of $P_D(X)$. -/
theorem eval_subgroupPolynomial_eq_zero_of_mem {D : Finset R} {q : R} (hq : q ∈ D) :
    (subgroupPolynomial D).eval q = 0 :=
  eval_subgroupPolynomial D q ▸ Finset.prod_eq_zero hq (sub_self q)

/-- **Derivative of a subgroup polynomial:** $P_D'(a) = \prod_{q \in D \setminus \{a\}} (a - q)$. -/
theorem derivative_subgroupPolynomial_eval_of_mem [DecidableEq R] {D : Finset R} {a : R}
    (ha : a ∈ D) : (derivative (subgroupPolynomial D)).eval a = ∏ q ∈ D.erase a, (a - q) := by
  have hfac : subgroupPolynomial D = (X - C a) * subgroupPolynomial (D.erase a) := by
    rw [subgroupPolynomial_def, ← Finset.mul_prod_erase D _ ha, subgroupPolynomial_def]
  simp [hfac, derivative_mul]

/-- **Derivative at $0$:** $P_D'(0) = (-1)^{|D|-1} \prod_{q \in D \setminus \{0\}} q$. -/
theorem derivative_subgroupPolynomial_eval_zero [DecidableEq R] {D : Finset R} (h0 : (0 : R) ∈ D) :
    (derivative (subgroupPolynomial D)).eval 0 = (-1) ^ (D.card - 1) * ∏ q ∈ D.erase 0, q := by
  rw [derivative_subgroupPolynomial_eval_of_mem h0,
    Finset.prod_congr rfl fun q _ ↦ (show (0 : R) - q = (-1 : R) * q by ring),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem h0]

/-- **Valuation of $P_D'(0)$:** $v(P_D'(0)) = \sum_{q \in D \setminus \{0\}} v(q)$ for $0 \in D$. -/
theorem addValuation_derivative_subgroupPolynomial_eval_zero [DecidableEq R]
    (v : AddValuation R (WithTop ℝ)) {D : Finset R} (h0 : (0 : R) ∈ D) :
    v ((derivative (subgroupPolynomial D)).eval 0) = ∑ q ∈ D.erase 0, v q := by
  rw [derivative_subgroupPolynomial_eval_zero h0, AddValuation.map_mul, AddValuation.map_pow,
    AddValuation.map_neg, AddValuation.map_one, smul_zero, zero_add]
  induction (D.erase 0) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]

end SubgroupPolynomial

section LogDerivative

/-- Power rule for polynomial derivatives: $(f^l)' = l \cdot f^{l-1} \cdot f'$ in $R[X]$. -/
theorem derivative_pow_eq_natCast_mul {R : Type*} [CommRing R] (f : R[X]) (l : ℕ) :
    derivative (f ^ l) = (l : R[X]) * f ^ (l - 1) * derivative f := by
  rw [derivative_pow, map_natCast]

/-- **Logarithmic derivative power rule:** $(f^l)'(x) / f(x)^l = l \cdot f'(x) / f(x)$. -/
theorem eval_derivative_pow_div_eval_pow {K : Type*} [Field K] (f : K[X]) (l : ℕ) {x : K}
    (hfx : f.eval x ≠ 0) :
    (derivative (f ^ l)).eval x / (f ^ l).eval x =
      (l : K) * ((derivative f).eval x / f.eval x) := by
  rcases l with _ | l; · simp
  rw [derivative_pow_succ, eval_mul, eval_mul, eval_C, eval_pow, eval_pow, pow_succ,
    Nat.cast_add, Nat.cast_one]
  have hpow : f.eval x ^ l ≠ 0 := pow_ne_zero l hfx; field_simp

/-- **Monomial logarithmic derivative scaling:** $(X^l)'(x) / x^l = l / x$ for $x \ne 0$. -/
theorem eval_derivative_X_pow_div_pow {K : Type*} [DivisionRing K] (l : ℕ) {x : K} (hx : x ≠ 0) :
    (derivative (X ^ l : K[X])).eval x / x ^ l = (l : K) / x := by
  rcases l with _ | l; · simp
  rw [derivative_X_pow, Nat.add_one_sub_one, C_mul_X_pow_eq_monomial, eval_monomial,
    Nat.cast_add, Nat.cast_one, pow_succ', div_eq_mul_inv, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero l hx), ← div_eq_mul_inv]

end LogDerivative
end Polynomial

namespace Finset

/-- **Fargues's finite-sum rearrangement identity** for $H \subseteq G$ and $p \ne 1$. -/
theorem fargues_weighted_sum_sdiff {α K : Type*} [DecidableEq α] [Field K]
    {H G : Finset α} (hHG : H ⊆ G) (w : α → K) {p : K} (hp : p ≠ 1) :
    (p / (p - 1)) * ∑ x ∈ G, w x - (1 / (p - 1)) * ∑ x ∈ H, w x =
      (p / (p - 1)) * ∑ x ∈ G \ H, w x + ∑ x ∈ H, w x := by
  rw [← Finset.sum_sdiff hHG]; have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp; field_simp; ring

end Finset

end
