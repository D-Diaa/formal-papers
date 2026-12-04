module

public import PaperLib.ModelTheory.ValuedField.HFieldTheory
public import PaperLib.RingTheory.HahnSeries.TransseriesTower
public import Mathlib.FieldTheory.IsRealClosed.Basic

import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transseries $H$-Fields and Logarithmic-Exponential $H$-Fields

This module develops valued, order-convex, and logarithmic-exponential $H$-field foundations
for exponential and logarithmic-exponential transseries over `HFieldTheory` and `TransseriesTower`:

1. **Order-convexity, $H$-asymptotic laws, and Liouville-closure bridges**: order-convexity of
   `Differential.convexValuationSubring K`, unit valuation of nonzero constants, $H$-asymptotic
   logarithmic-derivative monotonicity `Differential.IsHField.asympDom_logDeriv` and
   well-definedness `Differential.IsHField.asympEquiv_logDeriv`, non-vanishing derivative off the
   valuation unit sphere, real-closedness `Differential.IsLiouvilleClosedHField.isRealClosed`,
   Liouville closure via first-order linear equations `y′ + f * y = g`, logarithmic-derivative
   uniqueness `Differential.logDeriv_eq_logDeriv_iff_deriv_div`, and groundedness predicate
   `Differential.IsGroundedHField`.
2. **$H$-field structure, non-groundedness, and logarithmic derivatives on transseries**:
   instantiations of `Differential.IsHField` on `HahnSeries.ExpTransseries` and
   `HahnSeries.LETransseries`, non-groundedness `HahnSeries.LETransseries.not_isGroundedHField` via
   the coinitial tower of iterated logarithms `iterLog k`, and logarithmic-derivative properties on
   `HahnSeries.LETransseries` (`logDeriv_iterLog_succ`, `logDeriv_iterLog_asympStrictDom`,
   `logDeriv_eq_zero_iff`, `logDeriv_eq_logDeriv_iff`, `logDeriv_inv_iterLog_prod`).
3. **Logarithmic-exponential $H$-fields (`Differential.IsLogExpHField`)**: axiomatization of
   global `exp` and `log` on an $H$-field, algebraic/order/differential API (`exp_pos`, `log_one`,
   `log_mul`, `log_inv`, `log_div`, `log_strictMonoOn`), logarithmic-derivative identity
   `logDeriv_exp`, iterated `iterExp` and `iterLog` with chain-rule derivatives, super-polynomial
   exponential growth `exp_gt_pow_of_gt_const`, general non-groundedness
   `not_isGroundedHField_of_isLogExpHField`, Liouville-closure criterion
   `IsLogExpHField.toIsLiouvilleClosedHField`, and the trivial-derivation real example
   `Differential.IsLogExpHField.realTrivial`.

## Main declarations

* `Differential.mem_convexValuationSubring_of_abs_le`,
  `Differential.mem_convexValuationSubring_of_between`,
  `Differential.valuation_le_of_abs_le_convexValuationSubring`,
  `Differential.IsHField.valuation_constant_eq_one`, `Differential.IsHField.asympDom_logDeriv`,
  `Differential.IsHField.asympEquiv_logDeriv`,
  `Differential.IsHField.deriv_ne_zero_of_not_asympEquiv_one`,
  `Differential.IsLiouvilleClosedHField.isRealClosed`,
  `Differential.isLiouvilleClosedHField_iff_forall_linear_eq`,
  `Differential.logDeriv_eq_logDeriv_iff_deriv_div`, `Differential.IsGroundedHField`
* `Differential.isHField_expTransseries`, `Differential.isHField_leTransseries`,
  `HahnSeries.LETransseries.logDeriv_iterLog_succ`,
  `HahnSeries.LETransseries.logDeriv_iterLog_asympStrictDom`,
  `HahnSeries.LETransseries.not_isGroundedHField`,
  `HahnSeries.LETransseries.logDeriv_eq_zero_iff`,
  `HahnSeries.LETransseries.logDeriv_eq_logDeriv_iff`,
  `HahnSeries.LETransseries.not_isGroundedHField_and_nontrivial`
* `Differential.IsLogExpHField`, `Differential.IsLogExpHField.exp_pos`,
  `Differential.IsLogExpHField.log_one`, `Differential.IsLogExpHField.log_mul`,
  `Differential.IsLogExpHField.log_inv`, `Differential.IsLogExpHField.log_strictMonoOn`,
  `Differential.IsLogExpHField.logDeriv_exp`, `Differential.IsLogExpHField.iterExp`,
  `Differential.IsLogExpHField.iterLog`, `Differential.IsLogExpHField.exp_gt_pow_of_gt_const`,
  `Differential.IsLogExpHField.not_isGroundedHField_of_isLogExpHField`,
  `Differential.IsLogExpHField.toIsLiouvilleClosedHField`,
  `Differential.IsLogExpHField.realTrivial`
-/

public section

open scoped Differential

/-! ### 1. Order-convexity, $H$-asymptotic laws, and Liouville-closure bridges -/

namespace Differential

section OrderConvexAndAsymptotic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Differential K]

/-- Order-convexity under absolute value: if `a ∈ convexValuationSubring K` and `|b| ≤ |a|`, then
`b ∈ convexValuationSubring K`. -/
theorem mem_convexValuationSubring_of_abs_le {a b : K} (ha : a ∈ convexValuationSubring K)
    (hba : |b| ≤ |a|) : b ∈ convexValuationSubring K := by
  rcases mem_convexValuationSubring_iff.mp ha with ⟨c, hc, hca⟩
  exact mem_convexValuationSubring_iff.mpr ⟨c, hc, hba.trans hca⟩

/-- Order-convexity of `Differential.convexValuationSubring K` on intervals `[a, b]`. -/
theorem mem_convexValuationSubring_of_between {a b x : K} (ha : a ∈ convexValuationSubring K)
    (hb : b ∈ convexValuationSubring K) (hax : a ≤ x) (hxb : x ≤ b) :
    x ∈ convexValuationSubring K := by
  rcases mem_convexValuationSubring_iff.mp ha with ⟨ca, hca, hca_le⟩
  rcases mem_convexValuationSubring_iff.mp hb with ⟨cb, hcb, hcb_le⟩
  refine mem_convexValuationSubring_iff.mpr
    ⟨ca + cb, (constantSubfield K).add_mem hca hcb, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hca_neg : -ca ≤ a := (abs_le.mp hca_le).1
    have hcb_nonneg : 0 ≤ cb := (abs_nonneg b).trans hcb_le
    linarith
  · have hcb_pos : b ≤ cb := (abs_le.mp hcb_le).2
    have hca_nonneg : 0 ≤ ca := (abs_nonneg a).trans hca_le
    linarith

/-- Compatibility of the convex valuation with the field order: `|a| ≤ |b|` implies `a ≼ b` in
`Differential.convexValuationSubring K`. -/
theorem valuation_le_of_abs_le_convexValuationSubring {a b : K} (hab : |a| ≤ |b|) :
    (convexValuationSubring K).AsympDom a b := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [abs_zero] at hab
    have ha0 : a = 0 := abs_nonpos_iff.mp hab
    subst ha0
    exact (convexValuationSubring K).asympDom_refl 0
  · rw [ValuationSubring.asympDom_iff_div_mem (hb := hb0)]
    refine mem_convexValuationSubring_iff.mpr ⟨1, (constantSubfield K).one_mem, ?_⟩
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hb0)).mpr hab

/-- Every infinitesimal element `a ≺ 1` in `Differential.convexValuationSubring K` satisfies
`|a| < 1`. -/
theorem abs_lt_one_of_asympStrictDom_one_convexValuationSubring {a : K}
    (ha : (convexValuationSubring K).AsympStrictDom a 1) : |a| < 1 :=
  asympStrictDom_one_convexValuationSubring_iff.mp ha 1 (constantSubfield K).one_mem zero_lt_one

/-- Every nonzero differential constant `c ∈ constantSubfield K` has valuation `1` in
`Differential.convexValuationSubring K`. -/
theorem IsHField.valuation_constant_eq_one (_ : IsHField K) {c : K}
    (hc : c ∈ constantSubfield K) (hc0 : c ≠ 0) :
    (convexValuationSubring K).valuation c = 1 := by
  have hmem : c ∈ convexValuationSubring K :=
    mem_convexValuationSubring_iff.mpr ⟨|c|, by
      rcases abs_cases c with ⟨heq, -⟩ | ⟨heq, -⟩
      · rwa [heq]
      · rw [heq]; exact (constantSubfield K).neg_mem hc, le_rfl⟩
  have hinv_mem : c⁻¹ ∈ convexValuationSubring K :=
    mem_convexValuationSubring_iff.mpr ⟨|c⁻¹|, by
      have hcinv := (constantSubfield K).inv_mem hc
      rcases abs_cases c⁻¹ with ⟨heq, -⟩ | ⟨heq, -⟩
      · rwa [heq]
      · rw [heq]; exact (constantSubfield K).neg_mem hcinv, le_rfl⟩
  have h1 : (convexValuationSubring K).valuation c ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff (convexValuationSubring K) c).mpr hmem
  have h2 : (convexValuationSubring K).valuation c⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff (convexValuationSubring K) c⁻¹).mpr hinv_mem
  have hpos : 0 < (convexValuationSubring K).valuation c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)
  rw [map_inv₀] at h2
  have hle : 1 ≤ (convexValuationSubring K).valuation c := by
    simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right h2 hpos.le
  exact le_antisymm h1 hle

/-- Every infinite element `u > C` has infinitesimal reciprocal `u⁻¹ ≺ 1`. -/
theorem asympStrictDom_one_inv_of_gt_const {u : K} (hu : ∀ c ∈ constantSubfield K, c < u) :
    (convexValuationSubring K).AsympStrictDom u⁻¹ 1 := by
  have hu_pos : 0 < u := hu 0 (constantSubfield K).zero_mem
  rw [asympStrictDom_one_convexValuationSubring_iff]
  intro c hc hc_pos
  have hlt : c⁻¹ < u := hu c⁻¹ ((constantSubfield K).inv_mem hc)
  rw [abs_of_pos (inv_pos.mpr hu_pos)]
  simpa using inv_strictAnti₀ (inv_pos.mpr hc_pos) hlt

/-- Every infinite element `u > C` has valuation strictly greater than `1`. -/
theorem one_lt_valuation_of_gt_const {u : K} (hu : ∀ c ∈ constantSubfield K, c < u) :
    1 < (convexValuationSubring K).valuation u := by
  have hu_pos : 0 < u := hu 0 (constantSubfield K).zero_mem
  have hpos : 0 < (convexValuationSubring K).valuation u :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu_pos.ne')
  have hinv := (ValuationSubring.asympStrictDom_iff_valuation_lt _).mp
    (asympStrictDom_one_inv_of_gt_const hu)
  rw [map_one, map_inv₀] at hinv
  rw [← inv_inv ((convexValuationSubring K).valuation u)]
  exact one_lt_inv_iff₀.mpr ⟨inv_pos.mpr hpos, hinv⟩

/-- Every positive element with valuation `> 1` is infinite (`> C`). -/
theorem IsHField.gt_const_of_pos_one_lt_valuation (_ : IsHField K) {f : K}
    (hf_pos : 0 < f) (hf_gt : 1 < (convexValuationSubring K).valuation f) :
    ∀ c ∈ constantSubfield K, c < f := by
  intro c hc
  by_contra! hle
  have hmem : f ∈ convexValuationSubring K :=
    mem_convexValuationSubring_iff.mpr ⟨c, hc, by rwa [abs_of_pos hf_pos]⟩
  have hval_le : (convexValuationSubring K).valuation f ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff (convexValuationSubring K) f).mpr hmem
  exact not_lt_of_ge hval_le hf_gt

private lemma logDeriv_abs_eq {z : K} : |z|′ / |z| = z′ / z := by
  rcases abs_cases z with ⟨heq, -⟩ | ⟨heq, -⟩
  · rw [heq]
  · rw [heq, map_neg, neg_div_neg_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma logDeriv_inv_eq {z : K} (hz : z ≠ 0) : (z⁻¹)′ / z⁻¹ = -(z′ / z) := by
  have hmul := congrArg (Differential.deriv (R := K)) (mul_inv_cancel₀ hz)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hmul
  have hdz : z * (z⁻¹)′ = -(z⁻¹ * z′) := eq_neg_of_add_eq_zero_left hmul
  calc
    (z⁻¹)′ / z⁻¹ = (z * (z⁻¹)′) / (z * z⁻¹) := (mul_div_mul_left _ _ hz).symm
    _ = -(z′ / z) := by rw [hdz, mul_inv_cancel₀ hz, div_one]; field_simp [hz]

/-- **$H$-asymptotic monotonicity law**: in any $H$-field `K`, if `0 ≠ f ≺ g ≺ 1` in
`Differential.convexValuationSubring K`, then `g′ / g ≼ f′ / f`. -/
theorem IsHField.asympDom_logDeriv (hH : IsHField K) {f g : K} (hf0 : f ≠ 0)
    (hfg : (convexValuationSubring K).AsympStrictDom f g)
    (hg1 : (convexValuationSubring K).AsympStrictDom g 1) :
    (convexValuationSubring K).AsympDom (g′ / g) (f′ / f) := by
  let 𝒪 := convexValuationSubring K
  have hg0 : g ≠ 0 := by rintro rfl; exact (ValuationSubring.not_asympStrictDom_zero_right 𝒪 f) hfg
  have hvf : 𝒪.valuation |f| = 𝒪.valuation f := by
    rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
  have hvg : 𝒪.valuation |g| = 𝒪.valuation g := by
    rcases abs_cases g with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
  have hf_pos : 0 < |f| := abs_pos.mpr hf0
  have hg_pos : 0 < |g| := abs_pos.mpr hg0
  have hfg' : 𝒪.AsympStrictDom |f| |g| := by
    rw [ValuationSubring.asympStrictDom_iff_valuation_lt, hvf, hvg]
    exact (ValuationSubring.asympStrictDom_iff_valuation_lt 𝒪).mp hfg
  have hg1' : 𝒪.AsympStrictDom |g| 1 := by
    rw [ValuationSubring.asympStrictDom_iff_valuation_lt, hvg]
    exact (ValuationSubring.asympStrictDom_iff_valuation_lt 𝒪).mp hg1
  have hquot_lt : 𝒪.AsympStrictDom (|f| / |g|) 1 := by
    rw [ValuationSubring.asympStrictDom_iff_valuation_lt, map_one, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff 𝒪.valuation).mpr hg_pos.ne'))).mpr
      ((ValuationSubring.asympStrictDom_iff_valuation_lt 𝒪).mp hfg')
  have hquot'_neg : (|f| / |g|)′ < 0 :=
    hH.deriv_neg_of_pos_infinitesimal (div_pos hf_pos hg_pos) hquot_lt
  have hquot_id : |g| * (|f| / |g|)′ + (|f| / |g|) * |g|′ = |f|′ := by
    have hmul := congrArg (Differential.deriv (R := K)) (div_mul_cancel₀ |f| hg_pos.ne')
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hmul
    linear_combination hmul
  have hd_diff_neg : |f|′ / |f| - |g|′ / |g| < 0 := by
    have h1 : (|f| / |g|) * (|f|′ / |f| - |g|′ / |g|) = (|f| / |g|)′ := by
      have hf_ne := hf_pos.ne'
      have hg_ne := hg_pos.ne'
      field_simp [hf_ne, hg_ne] at hquot_id ⊢
      linear_combination -hquot_id
    have hge_pos : 0 < |g| / |f| := div_pos hg_pos hf_pos
    have hm := mul_lt_mul_of_pos_left (h1 ▸ hquot'_neg) hge_pos
    have hcancel : (|g| / |f|) * (|f| / |g|) = 1 := by field_simp [hf_pos.ne', hg_pos.ne']
    rwa [mul_zero, ← mul_assoc, hcancel, one_mul] at hm
  have hdg_neg : |g|′ / |g| < 0 :=
    div_neg_of_neg_of_pos (hH.deriv_neg_of_pos_infinitesimal hg_pos hg1') hg_pos
  have hdf_neg : |f|′ / |f| < 0 := by linarith
  have habs_le : |g′ / g| ≤ |f′ / f| := by
    rw [← logDeriv_abs_eq (z := g), ← logDeriv_abs_eq (z := f),
      abs_of_neg hdg_neg, abs_of_neg hdf_neg]
    linarith
  exact valuation_le_of_abs_le_convexValuationSubring habs_le

/-- Well-definedness of the logarithmic-derivative valuation on non-units in any $H$-field `K`:
if `0 ≠ f ≍ g` and `¬ (f ≍ 1)` in `Differential.convexValuationSubring K`,
  then `f′ / f ≍ g′ / g`. -/
theorem IsHField.asympEquiv_logDeriv (hH : IsHField K) {f g : K} (hf0 : f ≠ 0)
    (hfg : (convexValuationSubring K).AsympEquiv f g)
    (hf1 : ¬ (convexValuationSubring K).AsympEquiv f 1) :
    (convexValuationSubring K).AsympEquiv (f′ / f) (g′ / g) := by
  let 𝒪 := convexValuationSubring K
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf0 (𝒪.asympEquiv_zero_right_iff.mp hfg)
  have hvfg : 𝒪.valuation f = 𝒪.valuation g :=
    (ValuationSubring.asympEquiv_iff_valuation_eq 𝒪).mp hfg
  rcases lt_trichotomy (𝒪.valuation f) 1 with hlt | heq | hgt
  · have hf_lt : 𝒪.AsympStrictDom f 1 := by
      rwa [ValuationSubring.asympStrictDom_iff_valuation_lt, map_one]
    have hg_lt : 𝒪.AsympStrictDom g 1 := by
      rw [ValuationSubring.asympStrictDom_iff_valuation_lt, ← hvfg, map_one]
      exact hlt
    have hf_dom_g : 𝒪.AsympDom f g :=
      (ValuationSubring.asympEquiv_iff_dom_and_dom 𝒪).mp hfg |>.1
    have hg_dom_f : 𝒪.AsympDom g f :=
      (ValuationSubring.asympEquiv_iff_dom_and_dom 𝒪).mp hfg |>.2
    have hd_eq : 𝒪.valuation (f′) = 𝒪.valuation (g′) :=
      le_antisymm
        ((ValuationSubring.asympDom_iff_valuation_le 𝒪).mp (hH.asympDom_deriv hf_dom_g hg_lt))
        ((ValuationSubring.asympDom_iff_valuation_le 𝒪).mp (hH.asympDom_deriv hg_dom_f hf_lt))
    rw [ValuationSubring.asympEquiv_iff_valuation_eq, map_div₀, map_div₀, hd_eq, hvfg]
  · exact (hf1 ((ValuationSubring.asympEquiv_iff_valuation_eq 𝒪).mpr (by simpa using heq))).elim
  · have hfinv_lt : 𝒪.AsympStrictDom f⁻¹ 1 := by
      rw [ValuationSubring.asympStrictDom_iff_valuation_lt, map_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have hginv_lt : 𝒪.AsympStrictDom g⁻¹ 1 := by
      rw [ValuationSubring.asympStrictDom_iff_valuation_lt, map_one, map_inv₀, ← hvfg]
      exact inv_lt_one_of_one_lt₀ hgt
    have hfg_inv : 𝒪.AsympEquiv f⁻¹ g⁻¹ := by
      rw [ValuationSubring.asympEquiv_iff_valuation_eq, map_inv₀, map_inv₀, hvfg]
    have h1 : 𝒪.AsympDom f⁻¹ g⁻¹ :=
      (ValuationSubring.asympEquiv_iff_dom_and_dom 𝒪).mp hfg_inv |>.1
    have h2 : 𝒪.AsympDom g⁻¹ f⁻¹ :=
      (ValuationSubring.asympEquiv_iff_dom_and_dom 𝒪).mp hfg_inv |>.2
    have hd_eq : 𝒪.valuation ((f⁻¹)′) = 𝒪.valuation ((g⁻¹)′) :=
      le_antisymm
        ((ValuationSubring.asympDom_iff_valuation_le 𝒪).mp (hH.asympDom_deriv h1 hginv_lt))
        ((ValuationSubring.asympDom_iff_valuation_le 𝒪).mp (hH.asympDom_deriv h2 hfinv_lt))
    have hinv_eq : 𝒪.valuation ((f⁻¹)′ / f⁻¹) = 𝒪.valuation ((g⁻¹)′ / g⁻¹) := by
      rw [map_div₀, map_div₀, hd_eq,
        (ValuationSubring.asympEquiv_iff_valuation_eq 𝒪).mp hfg_inv]
    rw [logDeriv_inv_eq hf0, logDeriv_inv_eq hg0, Valuation.map_neg, Valuation.map_neg] at hinv_eq
    exact (ValuationSubring.asympEquiv_iff_valuation_eq 𝒪).mpr hinv_eq

/-- Every nonzero non-unit element `f` of an $H$-field has nonzero derivative `f′ ≠ 0`. -/
theorem IsHField.deriv_ne_zero_of_not_asympEquiv_one (hH : IsHField K) {f : K} (hf0 : f ≠ 0)
    (hf1 : ¬ (convexValuationSubring K).AsympEquiv f 1) : f′ ≠ 0 := by
  let 𝒪 := convexValuationSubring K
  have hv_ne : 𝒪.valuation f ≠ 1 := fun heq ↦
    hf1 ((ValuationSubring.asympEquiv_iff_valuation_eq 𝒪).mpr (by simpa using heq))
  have hf_abs_pos : 0 < |f| := abs_pos.mpr hf0
  have hvf_abs : 𝒪.valuation |f| = 𝒪.valuation f := by
    rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
  intro hd0
  have hd_abs0 : |f|′ = 0 := by
    rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩
    · rw [heq, hd0]
    · rw [heq, map_neg, hd0, neg_zero]
  rcases lt_or_gt_of_ne hv_ne with hlt | hgt
  · have hinf : 𝒪.AsympStrictDom |f| 1 := by
      rw [ValuationSubring.asympStrictDom_iff_valuation_lt, hvf_abs, map_one]
      exact hlt
    exact (hH.deriv_neg_of_pos_infinitesimal hf_abs_pos hinf).ne hd_abs0
  · have hgt_abs : 1 < 𝒪.valuation |f| := by rwa [hvf_abs]
    have hgt_c := hH.gt_const_of_pos_one_lt_valuation hf_abs_pos hgt_abs
    exact (hH.deriv_pos_of_gt_const |f| hgt_c).ne' hd_abs0

end OrderConvexAndAsymptotic

/-- Every `Differential.IsLiouvilleClosedHField` is real closed in the sense of `IsRealClosed`. -/
theorem IsLiouvilleClosedHField.isRealClosed {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Differential K] (hLC : IsLiouvilleClosedHField K) :
    IsRealClosed K := by
  refine IsRealClosed.of_linearOrderedField (fun {a} ha ↦ ?_) (fun {P} hodd ↦ ?_)
  · obtain ⟨b, hb⟩ := hLC.exists_sq_eq_of_nonneg a ha
    exact ⟨b, by rw [← sq, hb]⟩
  · exact hLC.exists_root_of_odd_natDegree P hodd

/-- Characterization of `Differential.IsLiouvilleClosedHField K` via real closure of `K`, the
$H$-field axioms, and solvability in `Kˣ` of every first-order linear equation `y′ + f * y = g`. -/
theorem isLiouvilleClosedHField_iff_forall_linear_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Differential K] :
    IsLiouvilleClosedHField K ↔
      IsRealClosed K ∧ IsHField K ∧ ∀ f g : K, ∃ y : Kˣ, (y : K)′ + f * (y : K) = g := by
  constructor
  · intro hLC
    refine ⟨hLC.isRealClosed, hLC.toIsHField, fun f g ↦ ?_⟩
    obtain ⟨u, hu0, hu'⟩ := hLC.exists_exp_integral f
    obtain ⟨v, hv'⟩ := hLC.exists_antideriv (u * g)
    by_cases hv0 : v = 0
    · obtain ⟨w, hw0, hw'⟩ := hLC.exists_exp_integral (-f)
      refine ⟨Units.mk0 w hw0, ?_⟩
      simp only [Units.val_mk0]
      have hug : u * g = 0 := by rw [← hv', hv0, map_zero]
      have hg0 : g = 0 := (mul_eq_zero.mp hug).resolve_left hu0
      rw [hw', hg0]
      ring
    · refine ⟨Units.mk0 (u⁻¹ * v) (mul_ne_zero (inv_ne_zero hu0) hv0), ?_⟩
      simp only [Units.val_mk0]
      have hmul := congrArg (Differential.deriv (R := K)) (mul_inv_cancel₀ hu0)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero, hu'] at hmul
      have huinv' : (u⁻¹)′ = -u⁻¹ * f := by
        have h1 : u * (u⁻¹)′ = -(u⁻¹ * (f * u)) := eq_neg_of_add_eq_zero_left hmul
        calc
          (u⁻¹)′ = u⁻¹ * (u * (u⁻¹)′) := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
          _ = u⁻¹ * (-(u⁻¹ * (f * u))) := by rw [h1]
          _ = -u⁻¹ * f := by field_simp [hu0]
      have hleib := Derivation.leibniz (Differential.deriv (R := K)) u⁻¹ v
      change (u⁻¹ * v)′ = u⁻¹ • v′ + v • (u⁻¹)′ at hleib
      rw [hleib, smul_eq_mul, smul_eq_mul, hv', huinv']
      field_simp [hu0]
      ring
  · rintro ⟨hRC, hH, hlin⟩
    refine
      { toIsHField := hH
        exists_sq_eq_of_nonneg := fun a ha ↦ ?_
        exists_root_of_odd_natDegree := fun P hodd ↦ hRC.exists_isRoot_of_odd_natDegree hodd
        exists_antideriv := fun a ↦ ?_
        exists_exp_integral := fun a ↦ ?_ }
    · rcases hRC.isSquare_or_isSquare_neg a with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨b, by rw [sq, hb]⟩
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · exact ⟨0, by simp⟩
        · have hsq_nonneg : 0 ≤ b * b := mul_self_nonneg b
          rw [← hb] at hsq_nonneg
          exact False.elim (not_lt_of_ge hsq_nonneg (neg_neg_of_pos ha_pos))
    · obtain ⟨y, hy⟩ := hlin 0 a
      rw [zero_mul, add_zero] at hy
      exact ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := hlin (-a) 0
      refine ⟨y, y.ne_zero, ?_⟩
      linear_combination hy

/-- Two nonzero elements in a differential field have equal logarithmic derivatives if and only if
their ratio is a constant (`(u / v)′ = 0`). -/
theorem logDeriv_eq_logDeriv_iff_deriv_div {K : Type*} [Field K] [Differential K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    u′ / u = v′ / v ↔ (u / v)′ = 0 := by
  have hdiv := Derivation.leibniz_div (Differential.deriv (R := K)) u v
  change (u / v)′ = v⁻¹ ^ 2 • (v • u′ - u • v′) at hdiv
  rw [hdiv, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul, div_eq_zero_iff]
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  simp only [hv2, or_false, sub_eq_zero]
  constructor
  · intro h
    calc
      v * u′ = (u′ / u) * u * v := by rw [div_mul_cancel₀ _ hu, mul_comm]
      _ = (v′ / v) * u * v := by rw [h]
      _ = u * (v′ / v * v) := by ring
      _ = u * v′ := by rw [div_mul_cancel₀ _ hv]
  · intro h
    calc
      u′ / u = (v * u′) / (u * v) := by rw [mul_comm v u′]; exact (mul_div_mul_right _ _ hv).symm
      _ = (u * v′) / (u * v) := by rw [h]
      _ = v′ / v := mul_div_mul_left _ _ hu

/-- Multiplying by a nonzero constant preserves the logarithmic derivative in a differential field.
-/
theorem logDeriv_mul_const {K : Type*} [Field K] [Differential K]
    {u c : K} (hc0 : c ≠ 0) (hc : c ∈ constantSubfield K) :
    (c * u)′ / (c * u) = u′ / u := by
  have hleib := Derivation.leibniz (Differential.deriv (R := K)) c u
  change (c * u)′ = c • u′ + u • c′ at hleib
  rw [hleib, mem_constantSubfield_iff.mp hc, smul_zero, add_zero, smul_eq_mul,
    mul_div_mul_left _ _ hc0]

/-- Groundedness of an ordered differential field `K`: there exists a nonzero non-unit `f`
(w.r.t. `convexValuationSubring K`) whose logarithmic derivative has `AsympDom`-minimum valuation
among all nonzero non-units `g`. -/
@[expose] def IsGroundedHField (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Differential K] : Prop :=
  ∃ f : K, f ≠ 0 ∧ ¬ (convexValuationSubring K).AsympEquiv f 1 ∧
    ∀ g : K, g ≠ 0 → ¬ (convexValuationSubring K).AsympEquiv g 1 →
      (convexValuationSubring K).AsympDom (f′ / f) (g′ / g)

/-- Definitional equality for `Differential.IsGroundedHField`. -/
theorem isGroundedHField_def (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Differential K] :
    IsGroundedHField K =
      (∃ f : K, f ≠ 0 ∧ ¬ (convexValuationSubring K).AsympEquiv f 1 ∧
        ∀ g : K, g ≠ 0 → ¬ (convexValuationSubring K).AsympEquiv g 1 →
          (convexValuationSubring K).AsympDom (f′ / f) (g′ / g)) := rfl

/-- Unfolding equivalence for `Differential.IsGroundedHField`. -/
theorem isGroundedHField_iff (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Differential K] :
    IsGroundedHField K ↔
      ∃ f : K, f ≠ 0 ∧ ¬ (convexValuationSubring K).AsympEquiv f 1 ∧
        ∀ g : K, g ≠ 0 → ¬ (convexValuationSubring K).AsympEquiv g 1 →
          (convexValuationSubring K).AsympDom (f′ / f) (g′ / g) := Iff.rfl

end Differential

/-! ### 2. $H$-field structure and non-groundedness of `ExpTransseries` and `LETransseries` -/

namespace HahnSeries

namespace ExpTransseries

/-- The canonical real embedding `algebraMap ℝ ExpTransseries` is strictly order-preserving. -/
theorem algebraMap_strictMono : StrictMono (algebraMap ℝ ExpTransseries) := by
  intro a b hab
  have halg : StrictMono (algebraMap ℝ (LexHahnSeries (ExpStageGamma 0) ℝ)) := by
    intro u v huv
    rw [← sub_pos, ← map_sub, LexHahnSeries.pos_iff_leadingCoeff_pos,
      LexHahnSeries.toSeries_algebraMap, C_apply, leadingCoeff_of_single]
    exact sub_pos.mpr huv
  have hlt := expChain.of_strictMono 0 (halg hab)
  rwa [AlgHom.commutes, AlgHom.commutes] at hlt

end ExpTransseries

namespace LETransseries

/-- The canonical real embedding `algebraMap ℝ LETransseries` is strictly order-preserving. -/
theorem algebraMap_strictMono : StrictMono (algebraMap ℝ LETransseries) := by
  intro a b hab
  have hlt := leChain.of_strictMono 0 (ExpTransseries.algebraMap_strictMono hab)
  rwa [AlgHom.commutes, AlgHom.commutes] at hlt

end LETransseries

end HahnSeries

namespace Differential

/-- `HahnSeries.ExpTransseries` is an ordered differential $H$-field. -/
theorem isHField_expTransseries : IsHField HahnSeries.ExpTransseries where
  deriv_pos_of_gt_const f hf := by
    refine HahnSeries.ExpTransseries.deriv_pos_of_gt_real fun r ↦ hf _ ?_
    rw [mem_constantSubfield_iff]
    exact HahnSeries.ExpTransseries.deriv_eq_zero_iff.mpr ⟨r, rfl⟩
  exists_const_sub_infinitesimal f hf := by
    rcases mem_convexValuationSubring_iff.mp hf with ⟨b, hb_mem, hb_le⟩
    rw [mem_constantSubfield_iff] at hb_mem
    obtain ⟨B, rfl⟩ := HahnSeries.ExpTransseries.deriv_eq_zero_iff.mp hb_mem
    obtain ⟨c, hc⟩ := HahnSeries.ExpTransseries.exists_const_add_infinitesimal_of_bounded ⟨B, hb_le⟩
    refine ⟨algebraMap ℝ HahnSeries.ExpTransseries c,
      mem_constantSubfield_iff.mpr (HahnSeries.ExpTransseries.deriv_eq_zero_iff.mpr ⟨c, rfl⟩), ?_⟩
    rw [asympStrictDom_one_convexValuationSubring_iff]
    intro u hu hu_pos
    rw [mem_constantSubfield_iff] at hu
    obtain ⟨ε, rfl⟩ := HahnSeries.ExpTransseries.deriv_eq_zero_iff.mp hu
    have hε : 0 < ε := HahnSeries.ExpTransseries.algebraMap_strictMono.lt_iff_lt.mp
      (by simpa using hu_pos)
    exact hc ε hε

/-- `HahnSeries.LETransseries` is an ordered differential $H$-field. -/
theorem isHField_leTransseries : IsHField HahnSeries.LETransseries where
  deriv_pos_of_gt_const t ht := by
    refine HahnSeries.LETransseries.deriv_pos_of_gt_real fun r ↦ ht _ ?_
    rw [mem_constantSubfield_iff]
    exact HahnSeries.LETransseries.deriv_eq_zero_iff.mpr ⟨r, rfl⟩
  exists_const_sub_infinitesimal t ht := by
    rcases mem_convexValuationSubring_iff.mp ht with ⟨b, hb_mem, hb_le⟩
    rw [mem_constantSubfield_iff] at hb_mem
    obtain ⟨B, rfl⟩ := HahnSeries.LETransseries.deriv_eq_zero_iff.mp hb_mem
    obtain ⟨c, hc⟩ := HahnSeries.LETransseries.exists_const_add_infinitesimal_of_bounded ⟨B, hb_le⟩
    refine ⟨algebraMap ℝ HahnSeries.LETransseries c,
      mem_constantSubfield_iff.mpr (HahnSeries.LETransseries.deriv_eq_zero_iff.mpr ⟨c, rfl⟩), ?_⟩
    rw [asympStrictDom_one_convexValuationSubring_iff]
    intro u hu hu_pos
    rw [mem_constantSubfield_iff] at hu
    obtain ⟨ε, rfl⟩ := HahnSeries.LETransseries.deriv_eq_zero_iff.mp hu
    have hε : 0 < ε := HahnSeries.LETransseries.algebraMap_strictMono.lt_iff_lt.mp
      (by simpa using hu_pos)
    exact hc ε hε

end Differential

namespace HahnSeries

namespace LETransseries

/-- Logarithmic-derivative recurrence for iterated logarithms in `LETransseries`:
`deriv (iterLog (k + 1)) / iterLog (k + 1) = (deriv (iterLog k) / iterLog k) * (iterLog (k + 1))⁻¹`.
-/
theorem logDeriv_iterLog_succ (k : ℕ) :
    deriv (iterLog (k + 1)) / iterLog (k + 1) =
      (deriv (iterLog k) / iterLog k) * (iterLog (k + 1))⁻¹ := by
  rw [deriv_iterLog (k + 1), deriv_iterLog k, Finset.prod_range_succ, mul_inv]
  ring

private lemma gt_const_of_gt_real {u : LETransseries}
    (hu : ∀ c : ℝ, algebraMap ℝ LETransseries c < u) :
    ∀ c ∈ Differential.constantSubfield LETransseries, c < u := by
  intro c hc
  rw [Differential.mem_constantSubfield_iff] at hc
  obtain ⟨r, rfl⟩ := deriv_eq_zero_iff.mp hc
  exact hu r

private lemma inv_asympStrictDom_one_of_gt_real {u : LETransseries}
    (hu : ∀ c : ℝ, algebraMap ℝ LETransseries c < u) :
    (Differential.convexValuationSubring LETransseries).AsympStrictDom u⁻¹ 1 :=
  Differential.asympStrictDom_one_inv_of_gt_const (gt_const_of_gt_real hu)

private lemma one_lt_valuation_of_gt_real {u : LETransseries}
    (hu : ∀ c : ℝ, algebraMap ℝ LETransseries c < u) :
    1 < (Differential.convexValuationSubring LETransseries).valuation u :=
  Differential.one_lt_valuation_of_gt_const (gt_const_of_gt_real hu)

/-- Strictly decreasing logarithmic-derivative valuation along the iterated logarithm tower:
`(iterLog (k + 1))′ / iterLog (k + 1) ≺ (iterLog k)′ / iterLog k`. -/
theorem logDeriv_iterLog_asympStrictDom (k : ℕ) :
    (Differential.convexValuationSubring LETransseries).AsympStrictDom
      (deriv (iterLog (k + 1)) / iterLog (k + 1)) (deriv (iterLog k) / iterLog k) := by
  let 𝒪 := Differential.convexValuationSubring LETransseries
  have hld_ne : deriv (iterLog k) / iterLog k ≠ 0 := by
    rw [deriv_iterLog]
    exact div_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ (iterLog_pos m).ne'))
      (iterLog_pos k).ne'
  have hval_pos : 0 < 𝒪.valuation (deriv (iterLog k) / iterLog k) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff 𝒪.valuation).mpr hld_ne)
  have hinv_lt : 𝒪.valuation (iterLog (k + 1))⁻¹ < 1 := by
    simpa [ValuationSubring.asympStrictDom_iff_valuation_lt] using
      inv_asympStrictDom_one_of_gt_real (real_lt_iterLog (k + 1))
  rw [ValuationSubring.asympStrictDom_iff_valuation_lt, logDeriv_iterLog_succ, map_mul]
  simpa using mul_lt_mul_of_pos_left hinv_lt hval_pos

private lemma valuation_logDeriv_abs {z : LETransseries} :
    (Differential.convexValuationSubring LETransseries).valuation (deriv |z| / |z|) =
      (Differential.convexValuationSubring LETransseries).valuation (deriv z / z) := by
  rcases abs_cases z with ⟨heq, -⟩ | ⟨heq, -⟩
  · rw [heq]
  · rw [heq, map_neg, neg_div_neg_eq]

private lemma valuation_logDeriv_inv {z : LETransseries} (hz : z ≠ 0) :
    (Differential.convexValuationSubring LETransseries).valuation (deriv z⁻¹ / z⁻¹) =
      (Differential.convexValuationSubring LETransseries).valuation (deriv z / z) := by
  have hmul := congrArg deriv (mul_inv_cancel₀ hz)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv.map_one_eq_zero] at hmul
  have hdz : z * deriv z⁻¹ = -(z⁻¹ * deriv z) := eq_neg_of_add_eq_zero_left hmul
  have heq : deriv z⁻¹ / z⁻¹ = -(deriv z / z) := by
    calc
      deriv z⁻¹ / z⁻¹ = (z * deriv z⁻¹) / (z * z⁻¹) := (mul_div_mul_left _ _ hz).symm
      _ = -(deriv z / z) := by rw [hdz, mul_inv_cancel₀ hz, div_one]; field_simp [hz]
  rw [heq, Valuation.map_neg]

/-- Non-groundedness of $\mathbb{T} = \mathrm{LETransseries}$: no nonzero non-unit element has
$\preceq$-minimal logarithmic derivative. -/
theorem not_isGroundedHField : ¬ Differential.IsGroundedHField LETransseries := by
  intro hground
  rw [Differential.isGroundedHField_iff] at hground
  rcases hground with ⟨f, hf0, hf1, hmin⟩
  let 𝒪 := Differential.convexValuationSubring LETransseries
  have hH : Differential.IsHField LETransseries := Differential.isHField_leTransseries
  have hvf_ne : 𝒪.valuation f ≠ 1 := fun heq ↦ hf1 (by
    rwa [ValuationSubring.asympEquiv_iff_valuation_eq, map_one])
  let u : LETransseries := if 𝒪.valuation f < 1 then |f|⁻¹ else |f|
  have hu_pos : 0 < u := by
    dsimp only [u]
    split_ifs
    · exact inv_pos.mpr (abs_pos.mpr hf0)
    · exact abs_pos.mpr hf0
  have hu_gt : ∀ c : ℝ, algebraMap ℝ LETransseries c < u := by
    intro c
    by_contra! hle
    have hu_mem : u ∈ 𝒪 := Differential.mem_convexValuationSubring_iff.mpr
      ⟨algebraMap ℝ LETransseries c,
        Differential.mem_constantSubfield_iff.mpr (deriv_eq_zero_iff.mpr ⟨c, rfl⟩),
        by rwa [abs_of_pos hu_pos]⟩
    have hu_val : 𝒪.valuation u ≤ 1 := (ValuationSubring.valuation_le_one_iff 𝒪 u).mpr hu_mem
    dsimp only [u] at hu_val
    split_ifs at hu_val with hlt
    · have hvf_pos : 0 < 𝒪.valuation f :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff 𝒪.valuation).mpr hf0)
      have hfabs : 𝒪.valuation |f| = 𝒪.valuation f := by
        rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
      rw [map_inv₀, hfabs] at hu_val
      have : 1 ≤ 𝒪.valuation f := by
        simpa [inv_mul_cancel₀ hvf_pos.ne'] using mul_le_mul_of_nonneg_right hu_val hvf_pos.le
      exact not_lt_of_ge this hlt
    · have hgt : 1 < 𝒪.valuation f := lt_of_le_of_ne (not_lt.mp hlt) hvf_ne.symm
      have hfabs : 𝒪.valuation |f| = 𝒪.valuation f := by
        rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
      rw [hfabs] at hu_val
      exact not_lt_of_ge hu_val hgt
  have hu_log_eq : 𝒪.valuation (deriv u / u) = 𝒪.valuation (deriv f / f) := by
    dsimp only [u]
    split_ifs
    · rw [valuation_logDeriv_inv (abs_pos.mpr hf0).ne', valuation_logDeriv_abs]
    · exact valuation_logDeriv_abs
  obtain ⟨k, hk⟩ := exists_iterLog_lt_of_gt_real hu_gt
  have hinv_le : 𝒪.valuation u⁻¹ ≤ 𝒪.valuation (iterLog k)⁻¹ := by
    have h1 : 0 < u⁻¹ := inv_pos.mpr hu_pos
    have h2 : u⁻¹ ≤ (iterLog k)⁻¹ := inv_anti₀ (iterLog_pos k) hk.le
    exact (ValuationSubring.asympDom_iff_valuation_le 𝒪).mp <|
      Differential.valuation_le_of_abs_le_convexValuationSubring
        (by rwa [abs_of_pos h1, abs_of_pos (inv_pos.mpr (iterLog_pos k))])
  have hk_inv_lt : 𝒪.AsympStrictDom (iterLog k)⁻¹ 1 :=
    inv_asympStrictDom_one_of_gt_real (real_lt_iterLog k)
  have hlog_le : 𝒪.valuation (deriv (iterLog k) / iterLog k) ≤ 𝒪.valuation (deriv f / f) := by
    rw [← hu_log_eq, ← valuation_logDeriv_inv hu_pos.ne',
      ← valuation_logDeriv_inv (iterLog_pos k).ne']
    rcases lt_or_eq_of_le hinv_le with hlt | heq
    · exact (ValuationSubring.asympDom_iff_valuation_le 𝒪).mp
        (hH.asympDom_logDeriv (inv_ne_zero hu_pos.ne')
          ((ValuationSubring.asympStrictDom_iff_valuation_lt 𝒪).mpr hlt) hk_inv_lt)
    · exact ((ValuationSubring.asympEquiv_iff_valuation_eq 𝒪).mp
        (hH.asympEquiv_logDeriv (inv_ne_zero (iterLog_pos k).ne')
          ((ValuationSubring.asympEquiv_iff_valuation_eq 𝒪).mpr heq.symm)
          (by rw [ValuationSubring.asympEquiv_iff_valuation_eq]
              exact ((ValuationSubring.asympStrictDom_iff_valuation_lt 𝒪).mp hk_inv_lt).ne))).le
  have hstrict : 𝒪.valuation (deriv (iterLog (k + 1)) / iterLog (k + 1)) <
      𝒪.valuation (deriv f / f) :=
    lt_of_lt_of_le
      ((ValuationSubring.asympStrictDom_iff_valuation_lt 𝒪).mp (logDeriv_iterLog_asympStrictDom k))
      hlog_le
  have hk1_ne1 : ¬ 𝒪.AsympEquiv (iterLog (k + 1)) 1 := by
    rw [ValuationSubring.asympEquiv_iff_valuation_eq, map_one]
    exact (one_lt_valuation_of_gt_real (real_lt_iterLog (k + 1))).ne'
  have hmin_k1 : 𝒪.valuation (deriv f / f) ≤
      𝒪.valuation (deriv (iterLog (k + 1)) / iterLog (k + 1)) :=
    (ValuationSubring.asympDom_iff_valuation_le 𝒪).mp
      (hmin (iterLog (k + 1)) (iterLog_pos (k + 1)).ne' hk1_ne1)
  exact not_lt_of_ge hmin_k1 hstrict

/-- In `LETransseries`, `deriv f / f = 0` if and only if `f` is a real constant. -/
theorem logDeriv_eq_zero_iff {f : LETransseries} :
    deriv f / f = 0 ↔ ∃ c : ℝ, f = algebraMap ℝ LETransseries c := by
  rw [← deriv_eq_zero_iff]
  change Differential.logDeriv f = 0 ↔ f′ = 0
  exact Differential.logDeriv_eq_zero f

/-- Two nonzero elements in `LETransseries` have equal logarithmic derivatives if and only if their
ratio is a nonzero real constant. -/
theorem logDeriv_eq_logDeriv_iff {u v : LETransseries} (hu : u ≠ 0) (hv : v ≠ 0) :
    deriv u / u = deriv v / v ↔ ∃ c : ℝ, c ≠ 0 ∧ u = algebraMap ℝ LETransseries c * v := by
  have hbridge : deriv u / u = deriv v / v ↔ (u / v)′ = 0 :=
    Differential.logDeriv_eq_logDeriv_iff_deriv_div hu hv
  rw [hbridge]
  change deriv (u / v) = 0 ↔ ∃ c : ℝ, c ≠ 0 ∧ u = algebraMap ℝ LETransseries c * v
  rw [deriv_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, div_eq_zero_iff] at hc
      exact hu (hc.resolve_right hv)
    refine ⟨c, hc0, ?_⟩
    rw [← hc, div_mul_cancel₀ _ hv]
  · rintro ⟨c, -, rfl⟩
    exact ⟨c, mul_div_cancel_right₀ _ hv⟩

/-- Reciprocal of the product of iterated logarithms:
`deriv (iterLog (k + 1)) = (iterLog k)⁻¹ * deriv (iterLog k)`. -/
theorem logDeriv_inv_iterLog_prod (k : ℕ) :
    deriv (iterLog (k + 1)) =
      (iterLog k)⁻¹ * deriv (iterLog k) := by
  rw [deriv_iterLog (k + 1), deriv_iterLog k, Finset.prod_range_succ, mul_inv, mul_comm]

/-- Non-degenerate structural witness for `LETransseries`: its convex valuation subring is
proper (`≠ ⊤`), its derivation is nonzero (`deriv x = 1`), and it is not grounded. -/
theorem not_isGroundedHField_and_nontrivial :
    Differential.convexValuationSubring LETransseries ≠ ⊤ ∧
      deriv x = 1 ∧
      ¬ Differential.IsGroundedHField LETransseries := by
  refine ⟨fun htop ↦ ?_, deriv_x, not_isGroundedHField⟩
  have hx_mem : x ∈ Differential.convexValuationSubring LETransseries :=
    htop.symm ▸ ValuationSubring.mem_top x
  rcases Differential.mem_convexValuationSubring_iff.mp hx_mem with ⟨c, hc, hle⟩
  rw [Differential.mem_constantSubfield_iff] at hc
  obtain ⟨r, rfl⟩ := deriv_eq_zero_iff.mp hc
  rw [abs_of_pos x_pos] at hle
  exact not_lt_of_ge hle (by simpa [iterLog_zero] using real_lt_iterLog 0 r)

end LETransseries

end HahnSeries

/-! ### 3. Logarithmic-exponential $H$-fields (`Differential.IsLogExpHField`) -/

namespace Differential

/-- A logarithmic-exponential $H$-field (`log-exp $H$-field`): a linearly ordered differential
field `K` that is an $H$-field equipped with global exponential `exp : K → K` and logarithm
`log : K → K` satisfying the functional, monotonicity, inverse, and differential equations. -/
structure IsLogExpHField (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Differential K] extends IsHField K where
  /-- Global exponential map `exp : K → K`. -/
  exp : K → K
  /-- Global logarithm map `log : K → K` (governed on `{a : K | 0 < a}`). -/
  log : K → K
  /-- Normalization `exp 0 = 1`. -/
  exp_zero : exp 0 = 1
  /-- Multiplicative law `exp (a + b) = exp a * exp b`. -/
  exp_add : ∀ a b : K, exp (a + b) = exp a * exp b
  /-- Strict order preservation of `exp`. -/
  exp_strictMono : StrictMono exp
  /-- Differential equation `(exp a)′ = a′ * exp a`. -/
  exp_deriv : ∀ a : K, (exp a)′ = a′ * exp a
  /-- Left-inverse law `log (exp a) = a`. -/
  log_exp : ∀ a : K, log (exp a) = a
  /-- Right-inverse law `exp (log a) = a` on `0 < a`. -/
  exp_log : ∀ {a : K}, 0 < a → exp (log a) = a
  /-- Differential equation `(log a)′ = a′ / a` on `0 < a`. -/
  log_deriv : ∀ {a : K}, 0 < a → (log a)′ = a′ / a

namespace IsLogExpHField

section API

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Differential K]

@[simp]
theorem exp_zero_eq (hLE : IsLogExpHField K) : hLE.exp 0 = 1 :=
  hLE.exp_zero

@[simp]
theorem log_exp_eq (hLE : IsLogExpHField K) (a : K) : hLE.log (hLE.exp a) = a :=
  hLE.log_exp a

@[simp]
theorem exp_log_eq (hLE : IsLogExpHField K) {a : K} (ha : 0 < a) : hLE.exp (hLE.log a) = a :=
  hLE.exp_log ha

@[simp]
theorem exp_lt_exp_iff (hLE : IsLogExpHField K) {a b : K} : hLE.exp a < hLE.exp b ↔ a < b :=
  hLE.exp_strictMono.lt_iff_lt

@[simp]
theorem exp_le_exp_iff (hLE : IsLogExpHField K) {a b : K} : hLE.exp a ≤ hLE.exp b ↔ a ≤ b :=
  hLE.exp_strictMono.le_iff_le

theorem exp_injective (hLE : IsLogExpHField K) : Function.Injective hLE.exp :=
  hLE.exp_strictMono.injective

@[simp]
theorem exp_eq_exp_iff (hLE : IsLogExpHField K) {a b : K} : hLE.exp a = hLE.exp b ↔ a = b :=
  hLE.exp_strictMono.injective.eq_iff

/-- In any log-exp $H$-field, `0 < exp a` for all `a : K`. -/
theorem exp_pos (hLE : IsLogExpHField K) (a : K) : 0 < hLE.exp a := by
  have hmul : hLE.exp (a / 2) * hLE.exp (-(a / 2)) = 1 := by
    rw [← hLE.exp_add, add_neg_cancel, hLE.exp_zero]
  have hne : hLE.exp (a / 2) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hsq : hLE.exp a = hLE.exp (a / 2) * hLE.exp (a / 2) := by
    rw [← hLE.exp_add, add_halves]
  rw [hsq]
  exact mul_self_pos.mpr hne

theorem exp_ne_zero (hLE : IsLogExpHField K) (a : K) : hLE.exp a ≠ 0 :=
  (hLE.exp_pos a).ne'

theorem exp_neg (hLE : IsLogExpHField K) (a : K) : hLE.exp (-a) = (hLE.exp a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← hLE.exp_add, neg_add_cancel, hLE.exp_zero]

theorem exp_sub (hLE : IsLogExpHField K) (a b : K) :
    hLE.exp (a - b) = hLE.exp a / hLE.exp b := by
  rw [sub_eq_add_neg, hLE.exp_add, hLE.exp_neg, div_eq_mul_inv]

theorem exp_nsmul (hLE : IsLogExpHField K) (n : ℕ) (a : K) :
    hLE.exp (n • a) = hLE.exp a ^ n := by
  induction n with
  | zero => simp [hLE.exp_zero]
  | succ k ih => rw [succ_nsmul, hLE.exp_add, ih, pow_succ]

/-- Logarithmic derivative of `exp a` in a log-exp $H$-field: `(exp a)′ / exp a = a′`. -/
@[simp]
theorem logDeriv_exp (hLE : IsLogExpHField K) (a : K) :
    (hLE.exp a)′ / hLE.exp a = a′ := by
  rw [hLE.exp_deriv, mul_div_cancel_right₀ _ (hLE.exp_ne_zero a)]

/-- In any log-exp $H$-field, `log 1 = 0`. -/
@[simp]
theorem log_one (hLE : IsLogExpHField K) : hLE.log 1 = 0 := by
  rw [← hLE.exp_zero, hLE.log_exp]

/-- Logarithmic product rule `log (a * b) = log a + log b` for `0 < a` and `0 < b`. -/
theorem log_mul (hLE : IsLogExpHField K) {a b : K} (ha : 0 < a) (hb : 0 < b) :
    hLE.log (a * b) = hLE.log a + hLE.log b := by
  apply hLE.exp_injective
  rw [hLE.exp_log (mul_pos ha hb), hLE.exp_add, hLE.exp_log ha, hLE.exp_log hb]

/-- Logarithmic inversion rule `log a⁻¹ = -log a` for `0 < a`. -/
theorem log_inv (hLE : IsLogExpHField K) {a : K} (ha : 0 < a) :
    hLE.log a⁻¹ = -hLE.log a := by
  apply hLE.exp_injective
  rw [hLE.exp_log (inv_pos.mpr ha), hLE.exp_neg, hLE.exp_log ha]

/-- Logarithmic quotient rule `log (a / b) = log a - log b` for `0 < a` and `0 < b`. -/
theorem log_div (hLE : IsLogExpHField K) {a b : K} (ha : 0 < a) (hb : 0 < b) :
    hLE.log (a / b) = hLE.log a - hLE.log b := by
  rw [div_eq_mul_inv, hLE.log_mul ha (inv_pos.mpr hb), hLE.log_inv hb, sub_eq_add_neg]

/-- Strict monotonicity of `log` on `{a : K | 0 < a}`. -/
theorem log_strictMonoOn (hLE : IsLogExpHField K) : StrictMonoOn hLE.log (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [← hLE.exp_lt_exp_iff, hLE.exp_log ha, hLE.exp_log hb]
  exact hab

theorem log_lt_log_iff (hLE : IsLogExpHField K) {a b : K} (ha : 0 < a) (hb : 0 < b) :
    hLE.log a < hLE.log b ↔ a < b :=
  ⟨fun h ↦ by simpa [hLE.exp_log ha, hLE.exp_log hb] using hLE.exp_strictMono h,
   fun h ↦ hLE.log_strictMonoOn ha hb h⟩

theorem log_le_log_iff (hLE : IsLogExpHField K) {a b : K} (ha : 0 < a) (hb : 0 < b) :
    hLE.log a ≤ hLE.log b ↔ a ≤ b :=
  ⟨fun h ↦ by simpa [hLE.exp_log ha, hLE.exp_log hb] using hLE.exp_strictMono.monotone h,
   fun h ↦ hLE.log_strictMonoOn.monotoneOn ha hb h⟩

/-- The constant subfield of a log-exp $H$-field is closed under `exp`. -/
theorem mem_constantSubfield_exp (hLE : IsLogExpHField K) {c : K} (hc : c ∈ constantSubfield K) :
    hLE.exp c ∈ constantSubfield K := by
  rw [mem_constantSubfield_iff, hLE.exp_deriv, mem_constantSubfield_iff.mp hc, zero_mul]

/-- Positive constants in a log-exp $H$-field have constant logarithms. -/
theorem mem_constantSubfield_log (hLE : IsLogExpHField K) {c : K} (hc : c ∈ constantSubfield K)
    (hc_pos : 0 < c) : hLE.log c ∈ constantSubfield K := by
  rw [mem_constantSubfield_iff, hLE.log_deriv hc_pos, mem_constantSubfield_iff.mp hc, zero_div]

/-- If `u > C` is infinite in a log-exp $H$-field, then `log u > C` is also infinite. -/
theorem gt_const_log_of_gt_const (hLE : IsLogExpHField K) {u : K}
    (hu : ∀ c ∈ constantSubfield K, c < u) :
    ∀ c ∈ constantSubfield K, c < hLE.log u := by
  intro c hc
  have hu_pos : 0 < u := hu 0 (constantSubfield K).zero_mem
  rw [← hLE.exp_lt_exp_iff, hLE.exp_log hu_pos]
  exact hu (hLE.exp c) (hLE.mem_constantSubfield_exp hc)

/-- Iterated exponential `exp^[n] a` in a log-exp $H$-field. -/
@[expose]
def iterExp (hLE : IsLogExpHField K) : ℕ → K → K
  | 0, a => a
  | n + 1, a => hLE.exp (hLE.iterExp n a)

@[simp]
theorem iterExp_zero (hLE : IsLogExpHField K) (a : K) : hLE.iterExp 0 a = a :=
  rfl

@[simp]
theorem iterExp_succ (hLE : IsLogExpHField K) (n : ℕ) (a : K) :
    hLE.iterExp (n + 1) a = hLE.exp (hLE.iterExp n a) :=
  rfl

/-- Iterated logarithm `log^[n] a` in a log-exp $H$-field. -/
@[expose]
def iterLog (hLE : IsLogExpHField K) : ℕ → K → K
  | 0, a => a
  | n + 1, a => hLE.log (hLE.iterLog n a)

@[simp]
theorem iterLog_zero (hLE : IsLogExpHField K) (a : K) : hLE.iterLog 0 a = a :=
  rfl

@[simp]
theorem iterLog_succ (hLE : IsLogExpHField K) (n : ℕ) (a : K) :
    hLE.iterLog (n + 1) a = hLE.log (hLE.iterLog n a) :=
  rfl

/-- Chain-rule derivative of the iterated exponential `exp^[n] a`:
`(iterExp n a)′ = a′ * ∏ k ∈ Finset.range n, iterExp (k + 1) a`. -/
theorem iterExp_deriv (hLE : IsLogExpHField K) (a : K) :
    ∀ n : ℕ, (hLE.iterExp n a)′ = a′ * ∏ k ∈ Finset.range n, hLE.iterExp (k + 1) a
  | 0 => by simp
  | n + 1 => by
    rw [iterExp_succ, hLE.exp_deriv, iterExp_deriv hLE a n, Finset.prod_range_succ, iterExp_succ]
    ring

/-- If `u > C` is infinite in a log-exp $H$-field, every iterated logarithm `iterLog n u` is
infinite and strictly positive. -/
theorem gt_const_iterLog_of_gt_const (hLE : IsLogExpHField K) {u : K}
    (hu : ∀ c ∈ constantSubfield K, c < u) :
    ∀ n : ℕ, ∀ c ∈ constantSubfield K, c < hLE.iterLog n u
  | 0 => hu
  | n + 1 => fun c hc ↦ hLE.gt_const_log_of_gt_const (hLE.gt_const_iterLog_of_gt_const hu n) c hc

/-- Chain-rule derivative of the iterated logarithm `iterLog n u` for infinite `u > C`:
`(iterLog n u)′ = u′ * (∏ k ∈ Finset.range n, iterLog k u)⁻¹`. -/
theorem iterLog_deriv_of_gt_const (hLE : IsLogExpHField K) {u : K}
    (hu : ∀ c ∈ constantSubfield K, c < u) :
    ∀ n : ℕ, (hLE.iterLog n u)′ = u′ * (∏ k ∈ Finset.range n, hLE.iterLog k u)⁻¹
  | 0 => by simp
  | n + 1 => by
    have hn_pos : 0 < hLE.iterLog n u :=
      hLE.gt_const_iterLog_of_gt_const hu n 0 (constantSubfield K).zero_mem
    rw [iterLog_succ, hLE.log_deriv hn_pos, iterLog_deriv_of_gt_const hLE hu n,
      Finset.prod_range_succ, mul_inv]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma natCast_mem_constantSubfield (n : ℕ) : (n : K) ∈ constantSubfield K := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact (constantSubfield K).zero_mem
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (constantSubfield K).add_mem ih (constantSubfield K).one_mem

private lemma exp_neg_asympStrictDom_one_of_gt_const (hLE : IsLogExpHField K) {w : K}
    (hw : ∀ c ∈ constantSubfield K, c < w) :
    (convexValuationSubring K).AsympStrictDom (hLE.exp (-w)) 1 := by
  rw [asympStrictDom_one_convexValuationSubring_iff]
  intro c hc hc_pos
  have hneg_log : -hLE.log c ∈ constantSubfield K :=
    (constantSubfield K).neg_mem (hLE.mem_constantSubfield_log hc hc_pos)
  have hlt : -w < hLE.log c := neg_lt.mp (hw _ hneg_log)
  rw [abs_of_pos (hLE.exp_pos (-w))]
  simpa [hLE.exp_log hc_pos] using hLE.exp_strictMono hlt

private lemma pow_succ_lt_one {G : Type*} [LinearOrderedCommGroupWithZero G] {a : G} (ha : a < 1) :
    ∀ n : ℕ, a ^ (n + 1) < 1
  | 0 => by simp [ha]
  | n + 1 => by
    rw [pow_succ]
    calc
      a ^ (n + 1) * a ≤ 1 * a := mul_le_mul_of_nonneg_right (pow_succ_lt_one ha n).le zero_le
      _ = a := one_mul a
      _ < 1 := ha

private lemma mul_exp_neg_asympStrictDom_one_of_gt_const (hLE : IsLogExpHField K) {w : K}
    (hw : ∀ c ∈ constantSubfield K, c < w) :
    (convexValuationSubring K).AsympStrictDom (w * hLE.exp (-w)) 1 := by
  have hhalf_gt : ∀ c ∈ constantSubfield K, c < w / 2 := by
    intro c hc
    have h2 : (2 : K) ∈ constantSubfield K := natCast_mem_constantSubfield 2
    have h2c : 2 * c < w := hw (2 * c) ((constantSubfield K).mul_mem h2 hc)
    linarith
  have hdom_half : (convexValuationSubring K).AsympDom ((w / 2) * hLE.exp (-(w / 2))) 1 := by
    by_contra hnot
    rw [ValuationSubring.asympDom_iff_valuation_le, map_one, not_le] at hnot
    have hw2_pos : 0 < w / 2 := hhalf_gt 0 (constantSubfield K).zero_mem
    have hq_pos : 0 < (w / 2) * hLE.exp (-(w / 2)) := mul_pos hw2_pos (hLE.exp_pos _)
    have hq'_pos : 0 < ((w / 2) * hLE.exp (-(w / 2)))′ :=
      hLE.deriv_pos_of_gt_const _ (hLE.toIsHField.gt_const_of_pos_one_lt_valuation hq_pos hnot)
    have hleib := Derivation.leibniz (Differential.deriv (R := K)) (w / 2) (hLE.exp (-(w / 2)))
    change ((w / 2) * hLE.exp (-(w / 2)))′ =
      (w / 2) • (hLE.exp (-(w / 2)))′ + hLE.exp (-(w / 2)) • (w / 2)′ at hleib
    rw [hLE.exp_deriv, map_neg, smul_eq_mul, smul_eq_mul] at hleib
    have hq'_eq : ((w / 2) * hLE.exp (-(w / 2)))′ =
        (w / 2)′ * (1 - w / 2) * hLE.exp (-(w / 2)) := by
      rw [hleib]; ring
    have hw2'_pos : 0 < (w / 2)′ := hLE.deriv_pos_of_gt_const (w / 2) hhalf_gt
    have h1_lt : 1 < w / 2 := hhalf_gt 1 (constantSubfield K).one_mem
    have hq'_neg : ((w / 2) * hLE.exp (-(w / 2)))′ < 0 := by
      rw [hq'_eq]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw2'_pos (by linarith)) (hLE.exp_pos _)
    exact lt_asymm hq'_pos hq'_neg
  have hinf_half : (convexValuationSubring K).AsympStrictDom (hLE.exp (-(w / 2))) 1 :=
    hLE.exp_neg_asympStrictDom_one_of_gt_const hhalf_gt
  have hprod : (convexValuationSubring K).AsympStrictDom
      (((w / 2) * hLE.exp (-(w / 2))) * hLE.exp (-(w / 2))) 1 := by
    rw [ValuationSubring.asympStrictDom_iff_valuation_lt, map_one] at hinf_half ⊢
    rw [ValuationSubring.asympDom_iff_valuation_le, map_one] at hdom_half
    rw [map_mul]
    have hm := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hdom_half hinf_half zero_le zero_lt_one
    simpa using hm
  have heq_w : w * hLE.exp (-w) =
      (2 : K) * (((w / 2) * hLE.exp (-(w / 2))) * hLE.exp (-(w / 2))) := by
    have hexp2 : hLE.exp (-(w / 2)) * hLE.exp (-(w / 2)) = hLE.exp (-w) := by
      rw [← hLE.exp_add]; congr 1; ring
    rw [mul_assoc, hexp2]; ring
  have h2_mem : (2 : K) ∈ constantSubfield K := natCast_mem_constantSubfield 2
  have h2_val : (convexValuationSubring K).valuation (2 : K) = 1 :=
    hLE.toIsHField.valuation_constant_eq_one h2_mem two_ne_zero
  rw [ValuationSubring.asympStrictDom_iff_valuation_lt, heq_w, map_mul, h2_val, one_mul]
  exact (ValuationSubring.asympStrictDom_iff_valuation_lt _).mp hprod

/-- Super-polynomial asymptotic dominance `x ^ n ≺ exp x` for any infinite `x > C`. -/
theorem pow_asympStrictDom_exp_of_gt_const (hLE : IsLogExpHField K) {x : K}
    (hx : ∀ c ∈ constantSubfield K, c < x) (n : ℕ) :
    (convexValuationSubring K).AsympStrictDom (x ^ n) (hLE.exp x) := by
  suffices hmul_inf : (convexValuationSubring K).AsympStrictDom (x ^ n * hLE.exp (-x)) 1 by
    have hmul := ((convexValuationSubring K).asympStrictDom_mul_right_iff (hLE.exp_ne_zero x)).mpr
      hmul_inf
    have hsimp : (x ^ n * hLE.exp (-x)) * hLE.exp x = x ^ n := by
      rw [mul_assoc, ← hLE.exp_add, neg_add_cancel, hLE.exp_zero, mul_one]
    simpa [hsimp] using hmul
  cases n with
  | zero =>
    simp [hLE.exp_neg_asympStrictDom_one_of_gt_const hx]
  | succ m =>
    have hm1_mem : (m + 1 : K) ∈ constantSubfield K := by
      exact_mod_cast natCast_mem_constantSubfield (K := K) (m + 1)
    have hm1_pos : (0 : K) < m + 1 := Nat.cast_add_one_pos m
    have hw_gt : ∀ c ∈ constantSubfield K, c < x / (m + 1 : K) := fun c hc ↦ by
      have hprod := hx ((m + 1 : K) * c) ((constantSubfield K).mul_mem hm1_mem hc)
      exact (lt_div_iff₀' hm1_pos).mpr hprod
    have hinf_w := hLE.mul_exp_neg_asympStrictDom_one_of_gt_const hw_gt
    rw [ValuationSubring.asympStrictDom_iff_valuation_lt, map_one] at hinf_w
    have hpow_lt := pow_succ_lt_one hinf_w m
    have hexp_pow : hLE.exp (-(x / (m + 1 : K))) ^ (m + 1) = hLE.exp (-x) := by
      rw [← hLE.exp_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp [hm1_pos.ne']
    have hpow_eq : ((x / (m + 1 : K)) * hLE.exp (-(x / (m + 1 : K)))) ^ (m + 1) =
        ((m + 1 : K) ^ (m + 1))⁻¹ * (x ^ (m + 1) * hLE.exp (-x)) := by
      rw [mul_pow, div_pow, hexp_pow]
      ring
    have hconst_mem : (m + 1 : K) ^ (m + 1) ∈ constantSubfield K :=
      (constantSubfield K).pow_mem hm1_mem (m + 1)
    have hconst_val : (convexValuationSubring K).valuation ((m + 1 : K) ^ (m + 1)) = 1 :=
      hLE.toIsHField.valuation_constant_eq_one hconst_mem (pow_ne_zero (m + 1) hm1_pos.ne')
    rw [ValuationSubring.asympStrictDom_iff_valuation_lt, map_one]
    rw [← map_pow, hpow_eq, map_mul, map_inv₀, hconst_val, inv_one, one_mul] at hpow_lt
    exact hpow_lt

/-- Super-polynomial exponential growth `x ^ n < exp x` for every infinite `x > C` and `n : ℕ`. -/
theorem exp_gt_pow_of_gt_const (hLE : IsLogExpHField K) {x : K}
    (hx : ∀ c ∈ constantSubfield K, c < x) (n : ℕ) :
    x ^ n < hLE.exp x := by
  have hx_pos : 0 < x := hx 0 (constantSubfield K).zero_mem
  have hdom := hLE.pow_asympStrictDom_exp_of_gt_const hx n
  rw [ValuationSubring.asympStrictDom_iff_valuation_lt] at hdom
  by_contra! hle
  have hdiv_pos : 0 < hLE.exp x / x ^ n := div_pos (hLE.exp_pos x) (pow_pos hx_pos n)
  have hdiv_le : hLE.exp x / x ^ n ≤ 1 := (div_le_one (pow_pos hx_pos n)).mpr hle
  have hmem : hLE.exp x / x ^ n ∈ convexValuationSubring K := by
    refine mem_convexValuationSubring_of_between (convexValuationSubring K).zero_mem
      (convexValuationSubring K).one_mem hdiv_pos.le hdiv_le
  have hval_le : (convexValuationSubring K).valuation (hLE.exp x / x ^ n) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff (convexValuationSubring K) _).mpr hmem
  rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
    (pow_ne_zero n hx_pos.ne')))] at hval_le
  exact not_lt_of_ge hval_le hdom

/-- Every log-exp $H$-field is non-grounded. -/
theorem not_isGroundedHField (hLE : IsLogExpHField K) : ¬ IsGroundedHField K := by
  intro hground
  rw [isGroundedHField_iff] at hground
  rcases hground with ⟨f, hf0, hf1, hmin⟩
  let 𝒪 := convexValuationSubring K
  let d := Differential.deriv (R := K)
  have hvf_ne : 𝒪.valuation f ≠ 1 := fun heq ↦ hf1 (by
    rwa [ValuationSubring.asympEquiv_iff_valuation_eq, map_one])
  let u : K := if 𝒪.valuation f < 1 then |f|⁻¹ else |f|
  have hu_pos : 0 < u := by
    dsimp only [u]
    split_ifs
    · exact inv_pos.mpr (abs_pos.mpr hf0)
    · exact abs_pos.mpr hf0
  have hu_gt : ∀ c ∈ constantSubfield K, c < u := by
    intro c hc
    by_contra! hle
    have hu_mem : u ∈ 𝒪 := mem_convexValuationSubring_iff.mpr ⟨c, hc, by rwa [abs_of_pos hu_pos]⟩
    have hu_val : 𝒪.valuation u ≤ 1 := (ValuationSubring.valuation_le_one_iff 𝒪 u).mpr hu_mem
    dsimp only [u] at hu_val
    split_ifs at hu_val with hlt
    · have hvf_pos : 0 < 𝒪.valuation f :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff 𝒪.valuation).mpr hf0)
      have hfabs : 𝒪.valuation |f| = 𝒪.valuation f := by
        rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
      rw [map_inv₀, hfabs] at hu_val
      have : 1 ≤ 𝒪.valuation f := by
        simpa [inv_mul_cancel₀ hvf_pos.ne'] using mul_le_mul_of_nonneg_right hu_val hvf_pos.le
      exact not_lt_of_ge this hlt
    · have hgt : 1 < 𝒪.valuation f := lt_of_le_of_ne (not_lt.mp hlt) hvf_ne.symm
      have hfabs : 𝒪.valuation |f| = 𝒪.valuation f := by
        rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
      rw [hfabs] at hu_val
      exact not_lt_of_ge hu_val hgt
  let v : K := hLE.log u
  have hv_gt : ∀ c ∈ constantSubfield K, c < v := hLE.gt_const_log_of_gt_const hu_gt
  have hv_pos : 0 < v := hv_gt 0 (constantSubfield K).zero_mem
  have hv_not_mem : v ∉ 𝒪 := by
    intro hv_mem
    rcases mem_convexValuationSubring_iff.mp hv_mem with ⟨c, hc, hle⟩
    rw [abs_of_pos hv_pos] at hle
    exact not_lt_of_ge hle (hv_gt c hc)
  have hv_val_gt : 1 < 𝒪.valuation v := by
    by_contra! hle
    exact hv_not_mem ((ValuationSubring.valuation_le_one_iff 𝒪 v).mp hle)
  have hv_ne1 : ¬ 𝒪.AsympEquiv v 1 := by
    rw [ValuationSubring.asympEquiv_iff_valuation_eq, map_one]
    exact hv_val_gt.ne'
  have hdv_eq : d v / v = (d u / u) * v⁻¹ := by
    change (hLE.log u)′ / v = (u′ / u) * v⁻¹
    rw [hLE.log_deriv hu_pos, div_eq_mul_inv]
  have hu'_pos : 0 < u′ := hLE.deriv_pos_of_gt_const u hu_gt
  have hdu_ne : d u / u ≠ 0 := div_ne_zero hu'_pos.ne' hu_pos.ne'
  have hdu_val_pos : 0 < 𝒪.valuation (d u / u) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff 𝒪.valuation).mpr hdu_ne)
  have hvinv_lt : 𝒪.valuation v⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hv_val_gt
  have hdv_lt_du : 𝒪.valuation (d v / v) < 𝒪.valuation (d u / u) := by
    rw [hdv_eq, map_mul]
    simpa using mul_lt_mul_of_pos_left hvinv_lt hdu_val_pos
  have hdu_eq_df : 𝒪.valuation (d u / u) = 𝒪.valuation (d f / f) := by
    have habs_log : ∀ z : K, 𝒪.valuation (d |z| / |z|) = 𝒪.valuation (d z / z) := fun z ↦ by
      rcases abs_cases z with ⟨heq, -⟩ | ⟨heq, -⟩
      · rw [heq]
      · rw [heq, map_neg, neg_div_neg_eq]
    dsimp only [u]
    split_ifs
    · have hinv_log : ∀ z : K, z ≠ 0 → 𝒪.valuation (d z⁻¹ / z⁻¹) = 𝒪.valuation (d z / z) :=
        fun z hz ↦ by
        have hmul := congrArg d (mul_inv_cancel₀ hz)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.map_one_eq_zero] at hmul
        have hdz : z * d z⁻¹ = -(z⁻¹ * d z) := eq_neg_of_add_eq_zero_left hmul
        have heq : d z⁻¹ / z⁻¹ = -(d z / z) := by
          calc
            d z⁻¹ / z⁻¹ = (z * d z⁻¹) / (z * z⁻¹) := (mul_div_mul_left _ _ hz).symm
            _ = -(d z / z) := by rw [hdz, mul_inv_cancel₀ hz, div_one]; field_simp [hz]
        rw [heq, Valuation.map_neg]
      rw [hinv_log |f| (abs_pos.mpr hf0).ne', habs_log f]
    · exact habs_log f
  have hmin_v : 𝒪.valuation (d f / f) ≤ 𝒪.valuation (d v / v) :=
    (ValuationSubring.asympDom_iff_valuation_le 𝒪).mp (hmin v hv_pos.ne' hv_ne1)
  exact not_lt_of_ge (hdu_eq_df ▸ hmin_v) hdv_lt_du

/-- Every log-exp $H$-field containing an infinite element `x > C` has a nontrivial valuation ring
and is non-grounded. -/
theorem not_isGroundedHField_of_isLogExpHField (hLE : IsLogExpHField K) {x : K}
    (hx : ∀ c ∈ constantSubfield K, c < x) :
    convexValuationSubring K ≠ ⊤ ∧ ¬ IsGroundedHField K := by
  refine ⟨fun htop ↦ ?_, hLE.not_isGroundedHField⟩
  have hx_mem : x ∈ convexValuationSubring K := htop.symm ▸ ValuationSubring.mem_top x
  rcases mem_convexValuationSubring_iff.mp hx_mem with ⟨c, hc, hle⟩
  have hx_pos : 0 < x := hx 0 (constantSubfield K).zero_mem
  rw [abs_of_pos hx_pos] at hle
  exact not_lt_of_ge hle (hx c hc)

/-- A log-exp $H$-field that is real closed and closed under integration (`∀ a, ∃ y, y′ = a`)
is a Liouville-closed $H$-field (`exp` supplies exponential integrals `(exp y)′ = a * exp y`). -/
theorem toIsLiouvilleClosedHField (hLE : IsLogExpHField K)
    (hsq : ∀ a : K, 0 ≤ a → ∃ b : K, b ^ 2 = a)
    (hodd : ∀ P : Polynomial K, Odd P.natDegree → ∃ x : K, P.eval x = 0)
    (hant : ∀ a : K, ∃ y : K, y′ = a) :
    IsLiouvilleClosedHField K where
  toIsHField := hLE.toIsHField
  exists_sq_eq_of_nonneg := hsq
  exists_root_of_odd_natDegree := hodd
  exists_antideriv := hant
  exists_exp_integral a := by
    obtain ⟨y, hy⟩ := hant a
    exact ⟨hLE.exp y, hLE.exp_ne_zero y, by rw [hLE.exp_deriv, hy]⟩

end API

end IsLogExpHField

/-- Trivial zero derivation `x′ = 0` on a commutative ring `R`. -/
@[instance_reducible]
def trivial (R : Type*) [CommRing R] : Differential R where
  deriv := 0

/-- Concrete `0`-axiom witness of `Differential.IsLogExpHField` on `ℝ` equipped with the trivial
derivation, `Real.exp`, and `Real.log`. -/
noncomputable def IsLogExpHField.realTrivial :
    @IsLogExpHField ℝ _ _ _ (Differential.trivial ℝ) := by
  let _ : Differential ℝ := Differential.trivial ℝ
  exact
    { deriv_pos_of_gt_const := fun f hf ↦ by
        have hf_const : f ∈ constantSubfield ℝ := mem_constantSubfield_iff.mpr rfl
        exact False.elim ((lt_irrefl f) (hf f hf_const))
      exists_const_sub_infinitesimal := fun f _ ↦ by
        refine ⟨f, mem_constantSubfield_iff.mpr rfl, ?_⟩
        rw [sub_self]
        exact (ValuationSubring.asympStrictDom_zero_left_iff _).mpr one_ne_zero
      exp := Real.exp
      log := Real.log
      exp_zero := Real.exp_zero
      exp_add := Real.exp_add
      exp_strictMono := Real.exp_strictMono
      exp_deriv := fun a ↦ by
        change (0 : ℝ) = (0 : ℝ) * Real.exp a
        ring
      log_exp := Real.log_exp
      exp_log := fun ha ↦ Real.exp_log ha
      log_deriv := fun {a} _ ↦ by
        change (0 : ℝ) = (0 : ℝ) / a
        ring }

/-- Nontriviality of `Differential.IsLogExpHField.realTrivial`: `0 ≠ 1` and `exp 1 ≠ 1`. -/
theorem IsLogExpHField.realTrivial_nontrivial :
    (0 : ℝ) ≠ 1 ∧
      (@IsLogExpHField.exp ℝ _ _ _ (trivial ℝ) IsLogExpHField.realTrivial) 1 ≠ 1 := by
  refine ⟨zero_ne_one, ?_⟩
  change Real.exp 1 ≠ 1
  exact ne_of_gt (by simp)

end Differential
