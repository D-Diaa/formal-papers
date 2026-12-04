/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.NumberTheory.Padics.LogGauge

import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.NumberTheory.NewtonPolygon.Roots

/-!
# Taylor Shifts, Hasse and Formal Derivatives, and Nonarchimedean Rolle Bounds

For a ring `R` equipped with an additive valuation `v`, ultrametric subadditivity ensures that
natural-number multiples never decrease valuation (`AddValuation.le_map_nsmul`). Specializing to
polynomials over a commutative ring `R` with a real-valued additive valuation
`v : AddValuation R (WithTop ℝ)`, this module develops the Newton-polygon geometry of Taylor
variable shifts `X ↦ X + c`, Hasse derivatives `hasseDeriv k f`, and formal derivatives
`derivative f`, culminating in the nonarchimedean Gauss–Lucas upper slope bound and the
mixed-characteristic $p$-adic Rolle slope shift with explicit sharpness witnesses over
$\mathbb{Q}_p$.

Geometrically, translating $X \mapsto X + c$ leaves every root in the exterior annulus of
valuation strictly smaller than $v(c)$ at the exact same valuation while redistributing interior
roots inside the closed ball of valuation at least $v(c)$. In Newton-polygon coordinates:
* whenever $-\sigma \le v(c)$, the supporting values of `taylor c f` and `f` coincide at every
  slope $\tau \ge \sigma$;
* whenever $-\sigma < v(c)$, the supporting faces, finite Newton-polygon faces at slope $\sigma$,
  all Newton-polygon heights from the left endpoint of the slope-$\sigma$ face onward, all finite
  slope multiplicities above $-v(c)$, and the cumulative count of roots in the open and closed
  interior balls are invariant under `taylor c`.

For differentiation:
* applying the $k$-th Hasse derivative `hasseDeriv k f` over a commutative ring shifts indices by
  $k$ without binomial denominators, forcing
  `f.newtonPolygon v (n + k) ≤ (hasseDeriv k f).newtonPolygon v n`;
* applying the formal derivative `derivative f` over any ring forces
  `f.newtonPolygon v (n + 1) ≤ (derivative f).newtonPolygon v n`;
* when only `0` has infinite valuation and multiplying the leading coefficient by `f.natDegree`
  preserves its valuation, `(derivative f).natDegree = f.natDegree - 1`, every finite slope of
  `derivative f` is bounded above by any upper bound on the finite slopes of `f` (the
  nonarchimedean Gauss–Lucas upper bound), and pure polynomials whose linear coefficient touches
  the purity line have pure derivatives of the same slope;
* over $\mathbb{Q}_p$, critical slopes shift upward by at most `padicValNat p f.natDegree`, and
  $R_p(X) = X^p - X \in \mathbb{Q}_p[X]$ realizes pure slope $0$ while $R_p'(X) = p X^{p-1} - 1$
  has pure slope $1 / (p - 1) > 0$, so no critical point lies in the closed unit ball of any
  normed field extension of $\mathbb{Q}_p$.

## Main declarations

* `AddValuation.le_map_nsmul`, `AddValuation.le_map_natCast_mul`,
  `AddValuation.le_map_mul_natCast`: natural-multiple valuation monotonicity over any ring.
* `Polynomial.supportingValue_addValuation_coeff_taylor`,
  `Polynomial.supportingValue_newtonPolygon_taylor`: supporting-value invariance of `taylor c f`
  at all slopes $\tau \ge \sigma$ when $-\sigma \le v(c)$.
* `Polynomial.supportingFace_addValuation_coeff_taylor`,
  `Polynomial.isFiniteFace_newtonPolygon_taylor_iff`,
  `Polynomial.newtonPolygon_taylor_eq_of_isFiniteFace`,
  `Polynomial.count_newtonSlopes_taylor`,
  `Polynomial.natTrailingDegree_add_card_filter_newtonSlopes_lt_taylor`,
  `Polynomial.natTrailingDegree_add_card_filter_newtonSlopes_le_taylor`: strict high-slope face,
  polygon-tail, slope-multiplicity, and cumulative low-slope invariance under Taylor shift.
* `Polynomial.newtonPolygon_le_newtonPolygon_hasseDeriv`,
  `Polynomial.newtonPolygon_le_newtonPolygon_derivative`: unconditional Newton-polygon lower
  bounds for Hasse derivatives and formal derivatives.
* `Polynomial.natDegree_derivative_eq_of_addValuation_eq`,
  `Polynomial.newtonPolygon_derivative_natDegree_sub_one`,
  `Polynomial.le_of_mem_newtonSlopes_derivative`,
  `Polynomial.le_of_mem_newtonSlopes_derivative_of_forall_eq`,
  `Polynomial.newtonSlopes_derivative_eq_replicate_of_forall_eq`: nonarchimedean Gauss–Lucas
  upper slope bound and pure-polynomial derivative theorem.
* `Polynomial.le_add_padicValNat_of_mem_newtonSlopes_derivative`,
  `Polynomial.newtonSlopes_X_pow_p_sub_X`,
  `Polynomial.newtonSlopes_derivative_X_pow_p_sub_X`,
  `Polynomial.norm_eq_rpow_and_one_lt_of_isRoot_derivative_X_pow_p_sub_X`: mixed-characteristic
  $p$-adic Rolle slope bound and sharpness witness on $X^p - X$.
* `Polynomial.newtonSlopes_X_sub_one_mul_X_padic`,
  `Polynomial.natTrailingDegree_X_sub_one_mul_X_padic`,
  `Polynomial.newtonSlopes_taylor_p_X_sub_one_mul_X_padic`,
  `Polynomial.natTrailingDegree_taylor_p_X_sub_one_mul_X_padic`: concrete $p$-adic Taylor-shift
  witness on $(X - 1) X$ shifted by $p \in \mathbb{Q}_p$.
-/

public section

open scoped Polynomial
open TauCeti

/-! ### 1. Natural-multiple valuation monotonicity -/

namespace AddValuation

section Ring

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]
  (v : AddValuation R Γ₀)

/-- Under an additive valuation on a ring, multiplying an element by a natural number `m` via
`•` never decreases its valuation: `v x ≤ v (m • x)`. -/
theorem le_map_nsmul (m : ℕ) (x : R) : v x ≤ v (m • x) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    exact v.map_le_add ih le_rfl

/-- Under an additive valuation on a ring, left multiplication by `(m : R)` never decreases
valuation: `v x ≤ v ((m : R) * x)`. -/
theorem le_map_natCast_mul (m : ℕ) (x : R) : v x ≤ v ((m : R) * x) := by
  simpa only [nsmul_eq_mul] using v.le_map_nsmul m x

/-- Under an additive valuation on a ring, right multiplication by `(m : R)` never decreases
valuation: `v x ≤ v (x * (m : R))`. -/
theorem le_map_mul_natCast (x : R) (m : ℕ) : v x ≤ v (x * (m : R)) := by
  rw [← (Nat.cast_commute m x).eq]
  exact v.le_map_natCast_mul m x

end Ring

end AddValuation

namespace Polynomial

/-! ### 2. High-slope invariance under Taylor shift -/

section Taylor

variable {R : Type*} [CommRing R] (v : AddValuation R (WithTop ℝ)) (f : R[X]) (c : R)
  {σ τ μ : ℝ}

private theorem supportingValue_addValuation_coeff_le_taylor
    (hc : ((-τ : ℝ) : WithTop ℝ) ≤ v c) :
    supportingValue (fun n ↦ v (f.coeff n)) τ ≤
      supportingValue (fun n ↦ v ((taylor c f).coeff n)) τ := by
  by_cases htop : supportingValue (fun n ↦ v (f.coeff n)) τ = ⊤
  · have htop' : (fun n ↦ v ((taylor c f).coeff n)) = ⊤ := by
      funext m
      rw [Pi.top_apply, coeff_taylor_eq_sum (Nat.lt_succ_self f.natDegree) c m]
      refine eq_top_iff.mpr (v.map_le_sum fun k _ ↦ ?_)
      have hfk : v (f.coeff (k + m)) = ⊤ :=
        congrFun (supportingValue_eq_top_iff.mp htop) (k + m)
      refine le_trans ?_ (v.le_map_nsmul ((k + m).choose m) _)
      rw [v.map_mul, hfk, top_add]
    rw [supportingValue_eq_top_iff.mpr htop']
    exact le_top
  · have hbot : supportingValue (fun n ↦ v (f.coeff n)) τ ≠ ⊥ :=
      supportingValue_ne_bot_of_finite (finite_setOf_addValuation_coeff_ne_top f v) τ
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) = supportingValue (fun n ↦ v (f.coeff n)) τ :=
      ⟨(supportingValue (fun n ↦ v (f.coeff n)) τ).toReal, EReal.coe_toReal htop hbot⟩
    rw [← hr, coe_le_supportingValue_iff]
    have hline := coe_le_supportingValue_iff.mp hr.le
    intro m
    rw [coeff_taylor_eq_sum (Nat.lt_succ_self f.natDegree) c m]
    refine v.map_le_sum fun k _ ↦ ?_
    refine le_trans ?_ (v.le_map_nsmul ((k + m).choose m) _)
    rw [v.map_mul, v.map_pow]
    have h1 := hline (k + m)
    have h2 : k • ((-τ : ℝ) : WithTop ℝ) ≤ k • v c := nsmul_le_nsmul_right hc k
    calc ((r + τ * m : ℝ) : WithTop ℝ)
      _ = ((r + τ * (k + m : ℕ) : ℝ) : WithTop ℝ) + k • ((-τ : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ v (f.coeff (k + m)) + k • v c := add_le_add h1 h2

/-- When `((-σ : ℝ) : WithTop ℝ) ≤ v c`, the coefficient height sequence of the Taylor shift
`taylor c f` has the same supporting value as that of `f` at every slope `τ ≥ σ`. -/
theorem supportingValue_addValuation_coeff_taylor (hc : ((-σ : ℝ) : WithTop ℝ) ≤ v c)
    (hστ : σ ≤ τ) :
    supportingValue (fun n ↦ v ((taylor c f).coeff n)) τ =
      supportingValue (fun n ↦ v (f.coeff n)) τ := by
  have hc' : ((-τ : ℝ) : WithTop ℝ) ≤ v c :=
    (WithTop.coe_le_coe.mpr (neg_le_neg hστ)).trans hc
  refine le_antisymm ?_ (supportingValue_addValuation_coeff_le_taylor v f c hc')
  have ht := supportingValue_addValuation_coeff_le_taylor v (taylor c f) (-c)
    (by rwa [v.map_neg])
  rwa [taylor_taylor, neg_add_cancel, taylor_zero] at ht

/-- When `((-σ : ℝ) : WithTop ℝ) ≤ v c`, the Newton polygon of the Taylor shift `taylor c f`
has the same supporting value as `f.newtonPolygon v` at every slope `τ ≥ σ`. -/
theorem supportingValue_newtonPolygon_taylor (hc : ((-σ : ℝ) : WithTop ℝ) ≤ v c)
    (hστ : σ ≤ τ) :
    supportingValue ((taylor c f).newtonPolygon v) τ =
      supportingValue (f.newtonPolygon v) τ := by
  rw [supportingValue_newtonPolygon, supportingValue_newtonPolygon,
    supportingValue_addValuation_coeff_taylor v f c hc hστ]

private theorem lt_addValuation_coeff_taylor_sub (g : R[X]) (a : R)
    (ha : ((-σ : ℝ) : WithTop ℝ) < v a)
    (hg : IsSupportingLine (fun n ↦ v (g.coeff n)) σ μ) (m : ℕ) :
    ((μ + σ * m : ℝ) : WithTop ℝ) < v ((taylor a g).coeff m - g.coeff m) := by
  have hsum : (taylor a g).coeff m - g.coeff m =
      ∑ k ∈ Finset.range g.natDegree,
        (k + 1 + m).choose m • (g.coeff (k + 1 + m) * a ^ (k + 1)) := by
    rw [coeff_taylor_eq_sum (Nat.lt_succ_self g.natDegree) a m, Finset.sum_range_succ']
    simp [add_sub_cancel_right]
  rw [hsum]
  refine v.map_lt_sum WithTop.coe_ne_top fun k _ ↦ ?_
  refine lt_of_lt_of_le ?_ (v.le_map_nsmul ((k + 1 + m).choose m) _)
  rw [v.map_mul, v.map_pow]
  have h1 : ((μ + σ * (k + 1 + m : ℕ) : ℝ) : WithTop ℝ) ≤ v (g.coeff (k + 1 + m)) :=
    isSupportingLine_iff_forall.mp hg (k + 1 + m)
  have h2 : (k + 1) • ((-σ : ℝ) : WithTop ℝ) < (k + 1) • v a := by
    induction a' : v a using WithTop.recTopCoe with
    | top =>
      rw [← WithTop.coe_nsmul, succ_nsmul (⊤ : WithTop ℝ) k, WithTop.add_top]
      exact WithTop.coe_lt_top _
    | coe r =>
      rw [a'] at ha
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_lt_coe]
      exact smul_lt_smul_of_pos_left (WithTop.coe_lt_coe.mp ha) (Nat.succ_pos k)
  calc ((μ + σ * m : ℝ) : WithTop ℝ)
    _ = ((μ + σ * (k + 1 + m : ℕ) : ℝ) : WithTop ℝ) + (k + 1) • ((-σ : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe, nsmul_eq_mul]
        push_cast
        ring
    _ < v (g.coeff (k + 1 + m)) + (k + 1) • v a :=
        WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top h1 h2

/-- Under the strict outer-slope condition `((-σ : ℝ) : WithTop ℝ) < v c`, any line of slope `σ`
supporting the coefficient heights of `f` cuts out the exact same supporting face on the
coefficient heights of `taylor c f`. -/
theorem supportingFace_addValuation_coeff_taylor (hc : ((-σ : ℝ) : WithTop ℝ) < v c)
    (hμ : IsSupportingLine (fun n ↦ v (f.coeff n)) σ μ) :
    supportingFace (fun n ↦ v ((taylor c f).coeff n)) σ μ =
      supportingFace (fun n ↦ v (f.coeff n)) σ μ := by
  ext m
  simp only [mem_supportingFace]
  have hd := lt_addValuation_coeff_taylor_sub v f c hc hμ m
  constructor
  · intro hm
    rw [← hm] at hd
    have heq : v (f.coeff m) = v ((taylor c f).coeff m) := by
      have hswap := v.map_eq_of_lt_sub (x := (taylor c f).coeff m) (y := f.coeff m)
      rw [v.map_sub_swap] at hswap
      exact hswap hd
    exact heq.trans hm
  · intro hm
    rw [← hm] at hd
    exact (v.map_eq_of_lt_sub hd).trans hm

private theorem isFiniteFace_newtonPolygon_taylor_of (hc : ((-σ : ℝ) : WithTop ℝ) < v c)
    {l u : ℕ} (hf : IsFiniteFace (f.newtonPolygon v) σ l u) :
    IsFiniteFace ((taylor c f).newtonPolygon v) σ l u := by
  have he_f := f.isLowerConvexEnvelope_newtonPolygon v
  have he_tc := (taylor c f).isLowerConvexEnvelope_newtonPolygon v
  obtain ⟨μ, hμ, hleast, hgreatest⟩ :=
    he_f.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hf
  have hface_eq := supportingFace_addValuation_coeff_taylor v f c hc hμ
  have hμ_tc : IsSupportingLine (fun n ↦ v ((taylor c f).coeff n)) σ μ := by
    rw [isSupportingLine_iff, supportingValue_addValuation_coeff_taylor v f c hc.le le_rfl,
      ← isSupportingLine_iff]
    exact hμ
  have hμ_np : IsSupportingLine ((taylor c f).newtonPolygon v) σ μ :=
    he_tc.isSupportingLine_iff.mpr hμ_tc
  have hl_tc : l ∈ supportingFace ((taylor c f).newtonPolygon v) σ μ :=
    he_tc.supportingFace_subset hμ_tc (hface_eq.symm ▸ hleast.1)
  have hne_tc : (taylor c f).newtonPolygon v ≠ ⊤ := fun htop ↦ by
    rw [mem_supportingFace, htop, Pi.top_apply] at hl_tc
    exact WithTop.top_ne_coe hl_tc
  obtain ⟨l', u', hf_tc⟩ := exists_isFiniteFace_newtonPolygon hne_tc σ
  obtain ⟨μ', hμ', hleast', hgreatest'⟩ :=
    he_tc.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hf_tc
  have hμμ' : μ = μ' := EReal.coe_injective
    ((supportingValue_eq_coe_of_mem_supportingFace hμ_np hl_tc).symm.trans
      (supportingValue_eq_coe_of_mem_supportingFace (he_tc.isSupportingLine_iff.mpr hμ')
        (he_tc.supportingFace_subset hμ' hleast'.1)))
  subst μ'
  rw [hface_eq] at hleast' hgreatest'
  obtain rfl := hleast.unique hleast'
  obtain rfl := hgreatest.unique hgreatest'
  exact hf_tc

/-- Under `((-σ : ℝ) : WithTop ℝ) < v c`, `[l, u]` is a finite face of slope `σ` of
`(taylor c f).newtonPolygon v` if and only if `[l, u]` is a finite face of slope `σ` of
`f.newtonPolygon v`. -/
theorem isFiniteFace_newtonPolygon_taylor_iff (hc : ((-σ : ℝ) : WithTop ℝ) < v c)
    {l u : ℕ} :
    IsFiniteFace ((taylor c f).newtonPolygon v) σ l u ↔
      IsFiniteFace (f.newtonPolygon v) σ l u := by
  refine ⟨fun h ↦ ?_, isFiniteFace_newtonPolygon_taylor_of v f c hc⟩
  have ht := isFiniteFace_newtonPolygon_taylor_of v (taylor c f) (-c) (by rwa [v.map_neg]) h
  rwa [taylor_taylor, neg_add_cancel, taylor_zero] at ht

private theorem toEReal_eq_iSup_supportingValue_ge_of_isFiniteFace {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) {l u n : ℕ} (hface : IsFiniteFace h σ l u) (hln : l ≤ n) :
    (h n).toEReal =
      ⨆ τ : {τ : ℝ // σ ≤ τ}, supportingValue h τ.1 + ((τ.1 * n : ℝ) : EReal) := by
  rw [← hh.iSup_supportingValue_add n]
  refine le_antisymm (iSup_le fun τ ↦ ?_)
    (iSup_le fun τ ↦ le_iSup (fun s : ℝ ↦ supportingValue h s + ((s * n : ℝ) : EReal)) τ.1)
  rcases le_or_gt σ τ with hστ | hτσ
  · exact le_iSup (fun s : {τ : ℝ // σ ≤ τ} ↦ supportingValue h s.1 + ((s.1 * n : ℝ) : EReal))
      ⟨τ, hστ⟩
  · obtain ⟨μ, hμ, hIcc⟩ := hface.exists_intercept
    have hl_mem : l ∈ supportingFace h σ μ := hIcc.symm.subset ⟨le_rfl, hface.left_le_right⟩
    have hμ_eq : supportingValue h σ = (μ : EReal) :=
      supportingValue_eq_coe_of_mem_supportingFace hμ hl_mem
    have hl_val : h l = ((μ + σ * l : ℝ) : WithTop ℝ) := mem_supportingFace.mp hl_mem
    have hle_σ : supportingValue h τ + ((τ * n : ℝ) : EReal) ≤
        supportingValue h σ + ((σ * n : ℝ) : EReal) := by
      have h1 : supportingValue h τ ≤ (h l).toEReal - ((τ * l : ℝ) : EReal) :=
        supportingValue_le h τ l
      calc supportingValue h τ + ((τ * n : ℝ) : EReal)
        _ ≤ ((h l).toEReal - ((τ * l : ℝ) : EReal)) + ((τ * n : ℝ) : EReal) :=
            add_le_add h1 le_rfl
        _ = ((μ + σ * l - τ * l + τ * n : ℝ) : EReal) := by
            rw [hl_val, WithTop.toEReal_coe, ← EReal.coe_sub, ← EReal.coe_add]
        _ ≤ ((μ + σ * n : ℝ) : EReal) := by
            rw [EReal.coe_le_coe_iff]
            have hln' : (0 : ℝ) ≤ (n : ℝ) - l := sub_nonneg.mpr (Nat.cast_le.mpr hln)
            nlinarith
        _ = supportingValue h σ + ((σ * n : ℝ) : EReal) := by
            rw [hμ_eq, EReal.coe_add]
    exact hle_σ.trans
      (le_iSup (fun s : {τ : ℝ // σ ≤ τ} ↦ supportingValue h s.1 + ((s.1 * n : ℝ) : EReal))
        ⟨σ, le_rfl⟩)

/-- Under `((-σ : ℝ) : WithTop ℝ) < v c`, if `[l, u]` is the finite face of `f.newtonPolygon v`
of slope `σ`, then `(taylor c f).newtonPolygon v` agrees with `f.newtonPolygon v` at every index
`n ≥ l`. -/
theorem newtonPolygon_taylor_eq_of_isFiniteFace (hc : ((-σ : ℝ) : WithTop ℝ) < v c)
    {l u : ℕ} (hface : IsFiniteFace (f.newtonPolygon v) σ l u) {n : ℕ} (hln : l ≤ n) :
    (taylor c f).newtonPolygon v n = f.newtonPolygon v n := by
  have hface_tc : IsFiniteFace ((taylor c f).newtonPolygon v) σ l u :=
    (isFiniteFace_newtonPolygon_taylor_iff v f c hc).mpr hface
  apply WithTop.toEReal_injective
  rw [toEReal_eq_iSup_supportingValue_ge_of_isFiniteFace
      ((taylor c f).isConvexSeq_newtonPolygon v) hface_tc hln,
    toEReal_eq_iSup_supportingValue_ge_of_isFiniteFace
      (f.isConvexSeq_newtonPolygon v) hface hln]
  refine iSup_congr fun τ ↦ ?_
  rw [supportingValue_newtonPolygon_taylor v f c hc.le τ.2]

/-- For every slope `τ : ℝ` satisfying `((-τ : ℝ) : WithTop ℝ) < v c`, the multiplicity of `τ` in
the finite slope multiset of `taylor c f` equals its multiplicity in `f.newtonSlopes v`. -/
theorem count_newtonSlopes_taylor (hτ : ((-τ : ℝ) : WithTop ℝ) < v c) :
    ((taylor c f).newtonSlopes v).count τ = (f.newtonSlopes v).count τ := by
  by_cases htop : f.newtonPolygon v = ⊤
  · have htop_tc : (taylor c f).newtonPolygon v = ⊤ := by
      have hs := supportingValue_newtonPolygon_taylor v f c hτ.le (le_rfl : τ ≤ τ)
      rwa [htop, supportingValue_top, supportingValue_eq_top_iff] at hs
    rw [newtonSlopes_congr (htop_tc.trans htop.symm)]
  · obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon htop τ
    have hface_tc := (isFiniteFace_newtonPolygon_taylor_iff v f c hτ).mpr hface
    rw [count_newtonSlopes_of_isFiniteFace hface_tc, count_newtonSlopes_of_isFiniteFace hface]

/-- When only zero has infinite valuation, `f ≠ 0`, and `((-σ : ℝ) : WithTop ℝ) < v c`, the sum
of the order of vanishing at `0` and the number of finite slopes strictly less than `σ` is
invariant under `taylor c`. -/
theorem natTrailingDegree_add_card_filter_newtonSlopes_lt_taylor
    (hv : ∀ x, v x = ⊤ → x = 0) (hf : f ≠ 0) (hc : ((-σ : ℝ) : WithTop ℝ) < v c) :
    (taylor c f).natTrailingDegree + (((taylor c f).newtonSlopes v).filter (· < σ)).card =
      f.natTrailingDegree + ((f.newtonSlopes v).filter (· < σ)).card := by
  obtain ⟨l, u, hface⟩ :=
    exists_isFiniteFace_newtonPolygon (newtonPolygon_ne_top_of_ne_zero hv hf) σ
  have hface_tc := (isFiniteFace_newtonPolygon_taylor_iff v f c hc).mpr hface
  rw [← left_eq_natTrailingDegree_add_card_filter_newtonSlopes_lt hv hface_tc,
    ← left_eq_natTrailingDegree_add_card_filter_newtonSlopes_lt hv hface]

/-- When only zero has infinite valuation, `f ≠ 0`, and `((-σ : ℝ) : WithTop ℝ) < v c`, the sum
of the order of vanishing at `0` and the number of finite slopes at most `σ` is invariant under
`taylor c`. -/
theorem natTrailingDegree_add_card_filter_newtonSlopes_le_taylor
    (hv : ∀ x, v x = ⊤ → x = 0) (hf : f ≠ 0) (hc : ((-σ : ℝ) : WithTop ℝ) < v c) :
    (taylor c f).natTrailingDegree + (((taylor c f).newtonSlopes v).filter (· ≤ σ)).card =
      f.natTrailingDegree + ((f.newtonSlopes v).filter (· ≤ σ)).card := by
  obtain ⟨l, u, hface⟩ :=
    exists_isFiniteFace_newtonPolygon (newtonPolygon_ne_top_of_ne_zero hv hf) σ
  have hface_tc := (isFiniteFace_newtonPolygon_taylor_iff v f c hc).mpr hface
  rw [← right_eq_natTrailingDegree_add_card_filter_newtonSlopes_le hv hface_tc,
    ← right_eq_natTrailingDegree_add_card_filter_newtonSlopes_le hv hface]

end Taylor

/-! ### 3. Hasse derivatives, formal derivatives, and the Gauss–Lucas upper slope bound -/

section HasseDeriv

variable {R : Type*} [CommRing R] (v : AddValuation R (WithTop ℝ)) (f : R[X])

/-- Over any commutative ring `R`, the Newton polygon of the `k`-th Hasse derivative
`hasseDeriv k f` lies on or above the `k`-shifted Newton polygon of `f`. -/
theorem newtonPolygon_le_newtonPolygon_hasseDeriv (k n : ℕ) :
    f.newtonPolygon v (n + k) ≤ (hasseDeriv k f).newtonPolygon v n := by
  refine le_newtonPolygon ((f.isConvexSeq_newtonPolygon v).comp_add_right k) (fun m ↦ ?_) n
  rw [hasseDeriv_coeff]
  exact (f.newtonPolygon_le v (m + k)).trans (v.le_map_natCast_mul _ _)

end HasseDeriv

section Derivative

variable {R : Type*} [Ring R] (v : AddValuation R (WithTop ℝ)) (f : R[X])

/-- Over any ring `R`, the Newton polygon of the formal derivative `derivative f` lies on or
above the `1`-shifted Newton polygon of `f`. -/
theorem newtonPolygon_le_newtonPolygon_derivative (n : ℕ) :
    f.newtonPolygon v (n + 1) ≤ (derivative f).newtonPolygon v n := by
  refine le_newtonPolygon ((f.isConvexSeq_newtonPolygon v).comp_add_right 1) (fun m ↦ ?_) n
  rw [coeff_derivative, ← Nat.cast_add_one]
  exact (f.newtonPolygon_le v (m + 1)).trans (v.le_map_mul_natCast _ _)

section GaussLucas

variable {v f}

/-- When only zero has infinite valuation, `1 ≤ f.natDegree`, and multiplying `f.leadingCoeff` on
the right by `(f.natDegree : R)` preserves its valuation, the formal derivative has exact natural
degree `f.natDegree - 1`. -/
theorem natDegree_derivative_eq_of_addValuation_eq (hv : ∀ x, v x = ⊤ → x = 0)
    (hd : 1 ≤ f.natDegree) (hlead : v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff) :
    (derivative f).natDegree = f.natDegree - 1 := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hd
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hderiv_coeff : (derivative f).coeff (f.natDegree - 1) =
      f.leadingCoeff * (f.natDegree : R) := by
    rw [coeff_derivative, Nat.sub_add_cancel hd, leadingCoeff, ← Nat.cast_add_one,
      Nat.sub_add_cancel hd]
  have hderiv_ne : (derivative f).coeff (f.natDegree - 1) ≠ 0 := fun h0 ↦
    hlc_ne (hv _ (by rw [← hlead, ← hderiv_coeff, h0, v.map_zero]))
  exact le_antisymm (natDegree_derivative_le f) (le_natDegree_of_ne_zero hderiv_ne)

/-- When only zero has infinite valuation, `1 ≤ f.natDegree`, and
`v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff`, the Newton polygon of `derivative f`
attains height `v f.leadingCoeff` at `f.natDegree - 1`. -/
theorem newtonPolygon_derivative_natDegree_sub_one (hv : ∀ x, v x = ⊤ → x = 0)
    (hd : 1 ≤ f.natDegree) (hlead : v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff) :
    (derivative f).newtonPolygon v (f.natDegree - 1) = v f.leadingCoeff := by
  have hdeg := natDegree_derivative_eq_of_addValuation_eq hv hd hlead
  rw [← hdeg, newtonPolygon_natDegree, leadingCoeff, hdeg, coeff_derivative,
    Nat.sub_add_cancel hd, ← leadingCoeff, ← Nat.cast_add_one, Nat.sub_add_cancel hd, hlead]

private theorem le_of_mem_newtonSlopes_derivative_of_top_le (hv : ∀ x, v x = ⊤ → x = 0)
    (hd : 1 ≤ f.natDegree) (hdeg : (derivative f).natDegree = f.natDegree - 1)
    {δ σ : ℝ} (hδ : 0 ≤ δ)
    (htop : ((derivative f).newtonPolygon v (f.natDegree - 1)).untop₀ ≤
      (f.newtonPolygon v f.natDegree).untop₀ + δ)
    (hσ : ∀ s ∈ f.newtonSlopes v, s ≤ σ)
    {μ : ℝ} (hμ : μ ∈ (derivative f).newtonSlopes v) : μ ≤ σ + δ := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨i, hi, rfl⟩ := (mem_newtonSlopes (derivative f) v).mp hμ
  rw [finiteEdges_newtonPolygon (derivative f) v hv, Set.mem_Ico, hdeg] at hi
  have hdf : derivative f ≠ 0 := by
    rintro h0
    rw [h0, natDegree_zero] at hdeg
    have hi2 := hi.2
    omega
  have hord : f.natTrailingDegree ≤ i + 1 := by
    have htr_le : f.natTrailingDegree ≤ (derivative f).natTrailingDegree + 1 := by
      by_contra hlt
      push Not at hlt
      have h0 : (derivative f).coeff (derivative f).natTrailingDegree = 0 := by
        rw [coeff_derivative, coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
      exact coeff_natTrailingDegree_ne_zero.mpr hdf h0
    omega
  have hi_lt_d : i + 1 < f.natDegree := by omega
  have hfin_df_d : (derivative f).newtonPolygon v (f.natDegree - 1) ≠ ⊤ :=
    (newtonPolygon_ne_top_iff v hv hdf).mpr ⟨hi.1.trans hi.2.le, hdeg.ge⟩
  have hfin_df_i : (derivative f).newtonPolygon v i ≠ ⊤ :=
    (newtonPolygon_ne_top_iff v hv hdf).mpr ⟨hi.1, hdeg ▸ hi.2.le⟩
  have hsec := ((derivative f).isConvexSeq_newtonPolygon v).mul_slope_le_sub
    hfin_df_d hfin_df_i hi.2.le le_rfl
  have hlow_real : (f.newtonPolygon v (i + 1)).untop₀ ≤
      ((derivative f).newtonPolygon v i).untop₀ :=
    WithTop.untop₀_le_untop₀ hfin_df_i (newtonPolygon_le_newtonPolygon_derivative v f i)
  have hfin_f_d : f.newtonPolygon v f.natDegree ≠ ⊤ :=
    (newtonPolygon_ne_top_iff v hv hf).mpr ⟨natTrailingDegree_le_natDegree f, le_rfl⟩
  have hsum_real : (f.newtonPolygon v f.natDegree).untop₀ -
      (f.newtonPolygon v (i + 1)).untop₀ =
      ∑ k ∈ Finset.Ico (i + 1) f.natDegree, unitSlope (f.newtonPolygon v) k := by
    rw [eq_coe_add_sum_unitSlope hfin_f_d hi_lt_d.le, WithTop.untop₀_coe]
    ring
  have hsum_le : ∑ k ∈ Finset.Ico (i + 1) f.natDegree, unitSlope (f.newtonPolygon v) k ≤
      ((f.natDegree - 1 - i : ℕ) : ℝ) * σ := by
    calc ∑ k ∈ Finset.Ico (i + 1) f.natDegree, unitSlope (f.newtonPolygon v) k
      _ ≤ ∑ _k ∈ Finset.Ico (i + 1) f.natDegree, σ := by
          refine Finset.sum_le_sum fun k hk ↦ hσ _ ((mem_newtonSlopes f v).mpr ⟨k, ?_, rfl⟩)
          rw [finiteEdges_newtonPolygon f v hv, Set.mem_Ico]
          have hk' := Finset.mem_Ico.mp hk
          exact ⟨hord.trans hk'.1, hk'.2⟩
      _ = ((f.natDegree - 1 - i : ℕ) : ℝ) * σ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 1
          exact_mod_cast (by omega : f.natDegree - (i + 1) = f.natDegree - 1 - i)
  set m_len : ℕ := f.natDegree - 1 - i
  have hm_one : (1 : ℝ) ≤ m_len := by
    exact_mod_cast (Nat.sub_pos_of_lt hi.2 : 1 ≤ m_len)
  have hm_pos : (0 : ℝ) < m_len := by linarith
  have hδ_mul : δ ≤ m_len * δ := by nlinarith
  exact le_of_mul_le_mul_left (by linarith) hm_pos

/-- **Nonarchimedean Gauss–Lucas upper slope bound.** When only zero has infinite valuation,
`1 ≤ f.natDegree`, and `v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff`, any real
upper bound `σ` on the finite slopes of `f` also bounds every finite slope of `derivative f`. -/
theorem le_of_mem_newtonSlopes_derivative (hv : ∀ x, v x = ⊤ → x = 0)
    (hd : 1 ≤ f.natDegree) (hlead : v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff)
    {σ : ℝ} (hσ : ∀ s ∈ f.newtonSlopes v, s ≤ σ)
    {μ : ℝ} (hμ : μ ∈ (derivative f).newtonSlopes v) : μ ≤ σ := by
  have hdeg := natDegree_derivative_eq_of_addValuation_eq hv hd hlead
  have htop : ((derivative f).newtonPolygon v (f.natDegree - 1)).untop₀ ≤
      (f.newtonPolygon v f.natDegree).untop₀ + 0 := by
    rw [newtonPolygon_derivative_natDegree_sub_one hv hd hlead, newtonPolygon_natDegree, add_zero]
  simpa only [add_zero] using
    le_of_mem_newtonSlopes_derivative_of_top_le hv hd hdeg le_rfl htop hσ hμ

/-- If `f` is pure of slope `m` and `v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff`,
then every finite slope of `derivative f` is at most `m`. -/
theorem le_of_mem_newtonSlopes_derivative_of_forall_eq (hv : ∀ x, v x = ⊤ → x = 0)
    (hd : 1 ≤ f.natDegree) (hlead : v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff)
    {m : ℝ} (hm : ∀ s ∈ f.newtonSlopes v, s = m)
    {μ : ℝ} (hμ : μ ∈ (derivative f).newtonSlopes v) : μ ≤ m :=
  le_of_mem_newtonSlopes_derivative hv hd hlead (fun s hs ↦ (hm s hs).le) hμ

/-- **Pure-polynomial derivative theorem.** If only zero has infinite valuation, `2 ≤ f.natDegree`,
`v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff`, `f.coeff 0 ≠ 0`, `f` is pure of
slope `m`, and the linear coefficient `f.coeff 1` lies on the purity line
`v (f.coeff 1) = (v (f.coeff 0)).untop₀ + m`, then `derivative f` is pure of slope `m` with
multiplicity `f.natDegree - 1`. -/
theorem newtonSlopes_derivative_eq_replicate_of_forall_eq (hv : ∀ x, v x = ⊤ → x = 0)
    (hd : 2 ≤ f.natDegree) (hlead : v (f.leadingCoeff * (f.natDegree : R)) = v f.leadingCoeff)
    (hc0 : f.coeff 0 ≠ 0) {m : ℝ} (hm : ∀ s ∈ f.newtonSlopes v, s = m)
    (hc1 : v (f.coeff 1) = (((v (f.coeff 0)).untop₀ + m : ℝ) : WithTop ℝ)) :
    (derivative f).newtonSlopes v = Multiset.replicate (f.natDegree - 1) m := by
  have hd1 : 1 ≤ f.natDegree := by omega
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hd
  have hdeg := natDegree_derivative_eq_of_addValuation_eq hv hd1 hlead
  have hdf0_val : v ((derivative f).coeff 0) =
      (((v (f.coeff 0)).untop₀ + m : ℝ) : WithTop ℝ) := by
    simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one] using hc1
  have hdf0_ne : (derivative f).coeff 0 ≠ 0 := fun h0 ↦ by
    rw [h0, v.map_zero] at hdf0_val
    exact WithTop.top_ne_coe hdf0_val
  have htr_df : (derivative f).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hdf0_ne
  have htr_f : f.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hc0
  have htr_f_fin : v f.trailingCoeff ≠ ⊤ := mt (hv _) (Polynomial.trailingCoeff_ne_zero.mpr hf)
  have hld_f_fin : v f.leadingCoeff ≠ ⊤ := mt (hv _) (leadingCoeff_ne_zero.mpr hf)
  have hdf_ne : derivative f ≠ 0 := fun h0 ↦ hdf0_ne (by simp [h0])
  have htr_df_fin : v (derivative f).trailingCoeff ≠ ⊤ :=
    mt (hv _) (Polynomial.trailingCoeff_ne_zero.mpr hdf_ne)
  have hld_df_fin : v (derivative f).leadingCoeff ≠ ⊤ :=
    mt (hv _) (leadingCoeff_ne_zero.mpr hdf_ne)
  obtain ⟨hf_lead, hf_bound⟩ := (forall_mem_newtonSlopes_eq_iff htr_f_fin hld_f_fin).mp hm
  rw [trailingCoeff, htr_f, Nat.cast_zero, sub_zero] at hf_lead
  have hf_bound' : ∀ k : ℕ, (((v (f.coeff 0)).untop₀ + m * k : ℝ) : WithTop ℝ) ≤ v (f.coeff k) := by
    intro k
    simpa only [trailingCoeff, htr_f, Nat.cast_zero, sub_zero] using hf_bound k
  refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
  · rw [card_newtonSlopes (derivative f) v hv, hdeg, htr_df, Nat.sub_zero]
  · refine (forall_mem_newtonSlopes_eq_iff htr_df_fin hld_df_fin).mpr ⟨?_, fun n ↦ ?_⟩
    · have hld_eq : v (derivative f).leadingCoeff = v f.leadingCoeff := by
        rw [← newtonPolygon_natDegree (derivative f) v, hdeg,
          newtonPolygon_derivative_natDegree_sub_one hv hd1 hlead]
      rw [hld_eq, trailingCoeff, htr_df, hdf0_val, WithTop.untop₀_coe, hdeg, Nat.cast_zero,
        sub_zero, hf_lead, Nat.cast_sub hd1, Nat.cast_one]
      ring
    · rw [trailingCoeff, htr_df, hdf0_val, WithTop.untop₀_coe, Nat.cast_zero, sub_zero]
      have hnp_low : (((v (f.coeff 0)).untop₀ + m * ((n + 1 : ℕ) : ℝ) : ℝ) : WithTop ℝ) ≤
          f.newtonPolygon v (n + 1) :=
        le_newtonPolygon (isConvexSeq_affine ((v (f.coeff 0)).untop₀) m) hf_bound' (n + 1)
      have hderiv_low := (newtonPolygon_le_newtonPolygon_derivative v f n).trans
        ((derivative f).newtonPolygon_le v n)
      refine le_trans ?_ (hnp_low.trans hderiv_low)
      rw [WithTop.coe_le_coe]
      push_cast
      linarith

end GaussLucas

end Derivative

/-! ### 4. Mixed-characteristic $p$-adic Rolle slope bound and sharpness witnesses -/

section PadicRolle

variable {p : ℕ} [Fact p.Prime]

private theorem padicRealValuation_natCast {d : ℕ} (hd : d ≠ 0) :
    padicRealValuation p (d : ℚ_[p]) = ((padicValNat p d : ℝ) : WithTop ℝ) := by
  have hd_cast : (d : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [padicRealValuation_eq_map, Padic.addValuation.apply hd_cast, WithTop.map_coe,
    Padic.valuation_natCast, ← Nat.padicValNat_def]
  norm_cast

/-- **Mixed-characteristic $p$-adic Rolle slope bound.** For a polynomial `f : ℚ_[p][X]` of natural
degree `d ≥ 1`, if every finite Newton slope of `f` with respect to `padicRealValuation p` is at
most `σ`, then every finite Newton slope of `derivative f` is at most `σ + padicValNat p d`. -/
theorem le_add_padicValNat_of_mem_newtonSlopes_derivative {f : ℚ_[p][X]}
    (hd : 1 ≤ f.natDegree) {σ : ℝ}
    (hσ : ∀ s ∈ f.newtonSlopes (padicRealValuation p), s ≤ σ)
    {μ : ℝ} (hμ : μ ∈ (derivative f).newtonSlopes (padicRealValuation p)) :
    μ ≤ σ + (padicValNat p f.natDegree : ℝ) := by
  set v := padicRealValuation p
  have hv : ∀ x : ℚ_[p], v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hd
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hd_ne : f.natDegree ≠ 0 := by omega
  have hderiv_coeff : (derivative f).coeff (f.natDegree - 1) =
      f.leadingCoeff * (f.natDegree : ℚ_[p]) := by
    rw [coeff_derivative, Nat.sub_add_cancel hd, leadingCoeff, ← Nat.cast_add_one,
      Nat.sub_add_cancel hd]
  have hderiv_ne : (derivative f).coeff (f.natDegree - 1) ≠ 0 := by
    rw [hderiv_coeff]
    exact mul_ne_zero hlc_ne (Nat.cast_ne_zero.mpr hd_ne)
  have hdeg : (derivative f).natDegree = f.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le f) (le_natDegree_of_ne_zero hderiv_ne)
  have htop : ((derivative f).newtonPolygon v (f.natDegree - 1)).untop₀ ≤
      (f.newtonPolygon v f.natDegree).untop₀ + (padicValNat p f.natDegree : ℝ) := by
    have hlc_fin : v f.leadingCoeff ≠ ⊤ := mt (hv _) hlc_ne
    rw [← hdeg, newtonPolygon_natDegree, leadingCoeff, hdeg, hderiv_coeff, v.map_mul,
      padicRealValuation_natCast hd_ne, newtonPolygon_natDegree,
      WithTop.untop₀_add hlc_fin WithTop.coe_ne_top, WithTop.untop₀_coe]
  exact le_of_mem_newtonSlopes_derivative_of_top_le hv hd hdeg (Nat.cast_nonneg _) htop hσ hμ

/-- Over `ℚ_[p]`, the polynomial `X ^ p - X` has finite Newton slope multiset
`Multiset.replicate (p - 1) 0` (all `p - 1` nonzero roots lie on the unit sphere). -/
theorem newtonSlopes_X_pow_p_sub_X :
    (X ^ p - X : ℚ_[p][X]).newtonSlopes (padicRealValuation p) =
      Multiset.replicate (p - 1) 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set v := padicRealValuation p
  have hv : ∀ x : ℚ_[p], v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  have hfac : (X ^ p - X : ℚ_[p][X]) = X ^ 1 * (X ^ (p - 1) - C 1) := by
    rw [pow_one, C_1, mul_sub, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le, mul_one]
  rw [hfac, newtonSlopes_X_pow_mul]
  set g : ℚ_[p][X] := X ^ (p - 1) - C 1
  have hg_deg : g.natDegree = p - 1 := natDegree_X_pow_sub_C (1 : ℚ_[p])
  have hg_c0 : g.coeff 0 = -1 := by
    dsimp [g]
    rw [coeff_X_pow, ite_eq_right (by omega : 0 ≠ p - 1), coeff_C_zero, zero_sub]
  have hg_c0_ne : g.coeff 0 ≠ 0 := by
    rw [hg_c0]
    exact neg_ne_zero.mpr one_ne_zero
  have hg_tr : g.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg_c0_ne
  have hg_lc : g.leadingCoeff = 1 :=
    (monic_X_pow_sub_C (1 : ℚ_[p]) (by omega : p - 1 ≠ 0)).leadingCoeff
  have hg_ne : g ≠ 0 := fun h0 ↦ hg_c0_ne (by simp [h0])
  have htr_fin : v g.trailingCoeff ≠ ⊤ := mt (hv _) (Polynomial.trailingCoeff_ne_zero.mpr hg_ne)
  have hld_fin : v g.leadingCoeff ≠ ⊤ := mt (hv _) (leadingCoeff_ne_zero.mpr hg_ne)
  refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
  · rw [card_newtonSlopes g v hv, hg_deg, hg_tr, Nat.sub_zero]
  · refine (forall_mem_newtonSlopes_eq_iff htr_fin hld_fin).mpr ⟨?_, fun n ↦ ?_⟩
    · simp [trailingCoeff, hg_tr, hg_c0, hg_lc]
    · simp only [trailingCoeff, hg_tr, hg_c0, v.map_neg, v.map_one, WithTop.untop₀_zero,
        zero_mul, add_zero, WithTop.coe_zero]
      dsimp [g]
      rw [coeff_X_pow, coeff_C]
      split_ifs <;> simp

/-- Over `ℚ_[p]`, the formal derivative `derivative (X ^ p - X) = p X ^ (p - 1) - 1` is pure of
positive Newton slope `1 / (p - 1)` with multiplicity `p - 1`. -/
theorem newtonSlopes_derivative_X_pow_p_sub_X :
    (derivative (X ^ p - X : ℚ_[p][X])).newtonSlopes (padicRealValuation p) =
      Multiset.replicate (p - 1) (1 / ((p : ℝ) - 1)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set v := padicRealValuation p
  have hv : ∀ x : ℚ_[p], v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  set h : ℚ_[p][X] := derivative (X ^ p - X : ℚ_[p][X])
  have hh_eq : h = C (p : ℚ_[p]) * X ^ (p - 1) - 1 := by
    dsimp [h]
    rw [map_sub, derivative_X_pow, derivative_X]
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hh_coeff (n : ℕ) : h.coeff n =
      (if n = p - 1 then (p : ℚ_[p]) else 0) - (if n = 0 then 1 else 0) := by
    rw [hh_eq, coeff_sub, coeff_C_mul, coeff_X_pow, ← C_1, coeff_C, mul_ite, mul_one, mul_zero]
  have hh_c0 : h.coeff 0 = -1 := by
    rw [hh_coeff 0, ite_eq_right (by omega : 0 ≠ p - 1), ite_eq_left rfl, zero_sub]
  have hh_c0_ne : h.coeff 0 ≠ 0 := by
    rw [hh_c0]
    exact neg_ne_zero.mpr one_ne_zero
  have hh_cp : h.coeff (p - 1) = (p : ℚ_[p]) := by
    rw [hh_coeff (p - 1), ite_eq_left rfl, ite_eq_right (by omega : p - 1 ≠ 0), sub_zero]
  have hh_deg : h.natDegree = p - 1 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
      (le_natDegree_of_ne_zero (hh_cp ▸ hp_ne))
    rw [hh_coeff n, ite_eq_right (by omega : n ≠ p - 1), ite_eq_right (by omega : n ≠ 0), sub_zero]
  have hh_tr : h.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hh_c0_ne
  have hh_lc : h.leadingCoeff = (p : ℚ_[p]) := by rw [leadingCoeff, hh_deg, hh_cp]
  have hh_ne : h ≠ 0 := fun h0 ↦ hh_c0_ne (by simp [h0])
  have htr_fin : v h.trailingCoeff ≠ ⊤ := mt (hv _) (Polynomial.trailingCoeff_ne_zero.mpr hh_ne)
  have hld_fin : v h.leadingCoeff ≠ ⊤ := mt (hv _) (leadingCoeff_ne_zero.mpr hh_ne)
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
  · rw [card_newtonSlopes h v hv, hh_deg, hh_tr, Nat.sub_zero]
  · refine (forall_mem_newtonSlopes_eq_iff htr_fin hld_fin).mpr ⟨?_, fun n ↦ ?_⟩
    · rw [hh_lc, trailingCoeff, hh_tr, hh_c0, v.map_neg, v.map_one, padicRealValuation_p,
        WithTop.untop₀_one, WithTop.untop₀_zero, hh_deg, Nat.cast_zero, sub_zero, zero_add,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one, one_div_mul_cancel hp1_ne]
    · rw [trailingCoeff, hh_tr, hh_c0, v.map_neg, v.map_one, WithTop.untop₀_zero, zero_add,
        Nat.cast_zero, sub_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [hh_c0, v.map_neg, v.map_one, Nat.cast_zero, mul_zero, WithTop.coe_zero]
      · rcases eq_or_ne n (p - 1) with rfl | hnp
        · rw [hh_cp, padicRealValuation_p, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
            one_div_mul_cancel hp1_ne, WithTop.coe_one]
        · rw [hh_coeff n, ite_eq_right hnp, ite_eq_right hn0, sub_zero, v.map_zero]
          exact le_top

/-- In any normed field extension `L` of `ℚ_[p]`, every root `β : L` of `derivative (X ^ p - X)`
has exact norm `p ^ (1 / (p - 1)) > 1`, witnessing failure of the archimedean Rolle theorem on
the closed unit ball of `ℚ_[p]`. -/
theorem norm_eq_rpow_and_one_lt_of_isRoot_derivative_X_pow_p_sub_X
    {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L] {β : L}
    (hroot : ((derivative (X ^ p - X : ℚ_[p][X])).map (algebraMap ℚ_[p] L)).IsRoot β) :
    ‖β‖ = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) ∧ 1 < ‖β‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set h : ℚ_[p][X] := derivative (X ^ p - X : ℚ_[p][X])
  have hh_eq : h = C (p : ℚ_[p]) * X ^ (p - 1) - 1 := by
    dsimp [h]
    rw [map_sub, derivative_X_pow, derivative_X]
  have hh_c0 : h.coeff 0 = -1 := by
    rw [hh_eq, coeff_sub, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by have := hp.two_le; omega : 0 ≠ p - 1), mul_zero, ← C_1, coeff_C_zero,
      zero_sub]
  have hh_ne : h ≠ 0 := fun h0 ↦ neg_ne_zero.mpr (one_ne_zero' ℚ_[p])
    (by simpa [h0] using hh_c0.symm)
  have haeval : aeval β h = 0 := by rwa [IsRoot.def, eval_map_algebraMap] at hroot
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [aeval_def, eval₂_at_zero, hh_c0, map_neg, map_one] at haeval
    exact neg_ne_zero.mpr (one_ne_zero' L) haeval
  have hpure : ∀ s ∈ h.newtonSlopes (padicRealValuation p), s = 1 / ((p : ℝ) - 1) := by
    intro s hs
    rw [newtonSlopes_derivative_X_pow_p_sub_X] at hs
    exact Multiset.eq_of_mem_replicate hs
  have hnorm : ‖β‖ = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) :=
    norm_eq_rpow_of_forall_mem_newtonSlopes_eq (padicRealValuation p) hp1
      (fun _ hx ↦ norm_eq_rpow_neg_padicRealValuation hx) hh_ne hpure hβ0 haeval
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  exact Real.one_lt_rpow hp1 (one_div_pos.mpr (sub_pos.mpr hp1))

/-! ### 5. Concrete $p$-adic Taylor-shift witness -/

/-- Over `ℚ_[p]`, the polynomial `(X - 1) * X` has single finite Newton slope `0` (corresponding
to the exterior unit root `1`, while the root `0` contributes to `natTrailingDegree`). -/
theorem newtonSlopes_X_sub_one_mul_X_padic :
    ((X - 1) * X : ℚ_[p][X]).newtonSlopes (padicRealValuation p) = {0} := by
  have hv1 : padicRealValuation p (1 : ℚ_[p]) ≠ ⊤ :=
    (padicRealValuation p).ne_top_iff.mpr one_ne_zero
  have hmul : ((X - 1) * X : ℚ_[p][X]) = X ^ 1 * (X - C 1) := by
    rw [pow_one, C_1, mul_comm]
  rw [hmul, newtonSlopes_X_pow_mul, newtonSlopes_X_sub_C (padicRealValuation p) hv1,
    (padicRealValuation p).map_one, WithTop.untop₀_zero, neg_zero]

/-- Over `ℚ_[p]`, `(X - 1) * X` has order of vanishing `1` at `0`. -/
theorem natTrailingDegree_X_sub_one_mul_X_padic :
    ((X - 1) * X : ℚ_[p][X]).natTrailingDegree = 1 := by
  have hne : (X - 1 : ℚ_[p][X]) ≠ 0 := X_sub_C_ne_zero 1
  have hc0 : (X - 1 : ℚ_[p][X]).coeff 0 ≠ 0 := by
    rw [coeff_sub, coeff_X_zero, ← C_1, coeff_C_zero, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hmul : ((X - 1) * X : ℚ_[p][X]) = (X - 1) * X ^ 1 := by rw [pow_one]
  rw [hmul, natTrailingDegree_mul_X_pow hne,
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hc0, zero_add]

/-- Shifting `(X - 1) * X` by `p : ℚ_[p]` (of valuation `1`) preserves the outer slope `0` (root
`1 - p` of valuation `0`) while moving the interior root `0` to `-p` of valuation `1` (producing
the new interior slope `-1`). -/
theorem newtonSlopes_taylor_p_X_sub_one_mul_X_padic :
    (taylor (p : ℚ_[p]) ((X - 1) * X : ℚ_[p][X])).newtonSlopes (padicRealValuation p) =
      {-1, 0} := by
  have hp : p.Prime := Fact.out
  set v := padicRealValuation p
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1_ne : (1 - (p : ℚ_[p])) ≠ 0 := by
    intro h0
    have h1p : (1 : ℚ_[p]) = (p : ℚ_[p]) := sub_eq_zero.mp h0
    have hv_eq := congrArg v h1p
    rw [v.map_one, padicRealValuation_p] at hv_eq
    exact zero_ne_one hv_eq
  have htaylor : taylor (p : ℚ_[p]) ((X - 1) * X : ℚ_[p][X]) =
      (X - C (1 - (p : ℚ_[p]))) * (X - C (-(p : ℚ_[p]))) := by
    rw [taylor_mul, map_sub, taylor_X, taylor_one]
    simp only [map_sub, map_neg, C_1]
    ring
  have hv_1_sub_p : v (1 - (p : ℚ_[p])) = 0 := by
    have hlt : v (1 : ℚ_[p]) < v (p : ℚ_[p]) := by
      rw [v.map_one, padicRealValuation_p]
      exact zero_lt_one
    rw [v.map_sub_eq_of_lt_left hlt, v.map_one]
  have hv_neg_p : v (-(p : ℚ_[p])) = 1 := by
    rw [v.map_neg, padicRealValuation_p]
  rw [htaylor, newtonSlopes_mul _ _ v ((monic_X_sub_C _).newtonPolygon_ne_top v)
      ((monic_X_sub_C _).newtonPolygon_ne_top v),
    newtonSlopes_X_sub_C v (v.ne_top_iff.mpr hp1_ne),
    newtonSlopes_X_sub_C v (v.ne_top_iff.mpr (neg_ne_zero.mpr hp_ne)),
    hv_1_sub_p, hv_neg_p, WithTop.untop₀_zero, neg_zero, WithTop.untop₀_one,
    Multiset.singleton_add]
  exact Multiset.pair_comm 0 (-1)

/-- After shifting `(X - 1) * X` by `p : ℚ_[p]`, the constant term `(p - 1) * p` is nonzero, so
`natTrailingDegree` drops from `1` to `0` while the total count `0 + 1 = 1 + 0` of slopes `< 0`
plus `natTrailingDegree` remains `1`. -/
theorem natTrailingDegree_taylor_p_X_sub_one_mul_X_padic :
    (taylor (p : ℚ_[p]) ((X - 1) * X : ℚ_[p][X])).natTrailingDegree = 0 := by
  have hp : p.Prime := Fact.out
  set v := padicRealValuation p
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1_ne : ((p : ℚ_[p]) - 1) ≠ 0 := by
    intro h0
    have hp1 : (p : ℚ_[p]) = 1 := sub_eq_zero.mp h0
    have hv_eq := congrArg v hp1
    rw [padicRealValuation_p, v.map_one] at hv_eq
    exact one_ne_zero hv_eq
  refine natTrailingDegree_eq_zero_of_constantCoeff_ne_zero ?_
  rw [constantCoeff_apply, taylor_coeff_zero, eval_mul, eval_sub, eval_X, eval_one]
  exact mul_ne_zero hp1_ne hp_ne

end PadicRolle

end Polynomial
