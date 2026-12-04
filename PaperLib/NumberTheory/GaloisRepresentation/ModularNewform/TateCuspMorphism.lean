module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Homomorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne

import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Ring

/-!
# Formal Tate Curve Cusp Morphism into `Y₁(M)`

This module constructs the canonical classifying morphism from the formal Tate curve equipped with
a primitive `M`-th root of unity (`4 ≤ M`) into the fine moduli scheme `EllObj.yOne B M` under
standard Lean axioms:

1. **Complete ultrametric Tate curve morphism (`tateCurveToYOne`)**: over any complete ultrametric
   normed field `K` with parameter `q ∈ Kˣ` (`‖q‖ < 1`) and primitive `M`-th root of unity `ζ ∈ K`,
   the Tate uniformization sends `ζ` to a point `tateCurveRootPoint` of exact order `M` on
   `(tateCurveAt q hq).toEllipticCurveGeom`, yielding a unique classifying morphism into
   `EllObj.yOne B M` pulling back the universal point `(0, 0)` to `tateCurveRootPoint`.
2. **Formal Laurent series instantiation (`formalTateCurveToYOne`)**: equipping formal Laurent
   series `k⸨q⸩` with the `q`-adic absolute value `laurentSeriesAbs k` (`f ↦ 2^(-ord f)`) makes
   `WithAbs (laurentSeriesAbs k)` a complete ultrametric normed field in which
   `tateCurveAt (laurentSeriesParam k)` coincides identically with the formal Tate curve
   `tateCurve.map (formalLaurentIntHom k)`. When `IsUnit (M : R)` and `R →+* k` maps into a
   separably closed field `k`, a primitive `M`-th root of unity exists automatically and induces
   the formal cusp morphism into `EllObj.yOne (Spec R) M` compatibly with
   `tateCurve_canonical_differential_bridge R`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985), Ch. 2 and Ch. 4.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM **151**, Springer
  (1994), Ch. V.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory PowerSeries
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open scoped LaurentSeries WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback

universe u

section CompleteUltrametricTate

open MonObj

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- The elliptic curve `(tateCurveAt q hq).toEllipticCurveGeom` over `Spec K`, viewed as an
object of `Ell/B` via a base structure morphism `sB : Spec K ⟶ B`. -/
@[expose]
noncomputable def tateCurveEllObj {B : Scheme.{u}} (sB : Spec (.of K) ⟶ B)
    (q : Kˣ) (hq : ‖(q : K)‖ < 1) : EllObj B where
  base := Spec (.of K)
  structureMap := sB
  curve := (tateCurveAt q hq).toEllipticCurveGeom

/-- The `Spec K`-point on `(tateCurveAt q hq).toEllipticCurveGeom` corresponding under the Tate
uniformization to a primitive `M`-th root of unity `ζ : K`. -/
noncomputable def tateCurveRootPoint (q : Kˣ) (hq : ‖(q : K)‖ < 1) {M : ℕ} [NeZero M]
    (ζ : K) (hζ : IsPrimitiveRoot ζ M) :
    𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (tateCurveAt q hq).toEllipticCurveGeom.structureMap := by
  classical
  let ζu : Kˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne M))
  let P_aff : (tateCurveAt q hq).toAffine.Point :=
    tateUniformizationHom q hq (.ofMul (ζu : Kˣ ⧸ Subgroup.zpowers q))
  exact (tateCurveAt q hq).toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd P_aff)

/-- Over a complete ultrametric field `K`, the Tate curve point `tateCurveRootPoint q hq ζ hζ`
attached to a primitive `M`-th root of unity `ζ : K` has exact group order `M`. -/
theorem orderOf_tateCurveRootPoint (q : Kˣ) (hq : ‖(q : K)‖ < 1) {M : ℕ} [NeZero M]
    (ζ : K) (hζ : IsPrimitiveRoot ζ M) :
    orderOf (tateCurveRootPoint q hq ζ hζ) = M := by
  classical
  let ζu : Kˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne M))
  let qbar : Kˣ ⧸ Subgroup.zpowers q := (ζu : Kˣ ⧸ Subgroup.zpowers q)
  have hnorm_ζ : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ M = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (NeZero.ne M)).mp hpow
  have hord_qbar : orderOf qbar = M := by
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hpM ↦ ?_
    · change ((ζu ^ M : Kˣ) : Kˣ ⧸ Subgroup.zpowers q) = 1
      have h1 : ζu ^ M = 1 := Units.ext (by simp [ζu, hζ.pow_eq_one])
      rw [h1, QuotientGroup.mk_one]
    · intro hdiv
      have hmem : ζu ^ (M / p) ∈ Subgroup.zpowers q := (QuotientGroup.eq_one_iff _).mp hdiv
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hnorm_eq : ‖(q : K)‖ ^ a = 1 := by
        have hval := congrArg (fun u : Kˣ ↦ ‖(u : K)‖) ha
        simp only [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, norm_zpow, norm_pow,
          ζu, Units.val_mk0, hnorm_ζ, one_pow] at hval
        exact hval
      have hq_pos : 0 < ‖(q : K)‖ := norm_pos_iff.mpr q.ne_zero
      have ha0 : a = 0 := by
        rcases lt_trichotomy a 0 with hneg | rfl | hpos
        · have hgt : 1 < ‖(q : K)‖ ^ a := by
            obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 0 < k ∧ a = -(k : ℤ) :=
              ⟨(-a).toNat, by omega, by omega⟩
            rw [zpow_neg, zpow_natCast, one_lt_inv₀ (pow_pos hq_pos k)]
            exact pow_lt_one₀ hq_pos.le hq hk.ne'
          exact absurd hnorm_eq hgt.ne'
        · rfl
        · have hlt : ‖(q : K)‖ ^ a < 1 := by
            obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 0 < k ∧ a = (k : ℤ) :=
              ⟨a.toNat, by omega, by omega⟩
            rw [zpow_natCast]
            exact pow_lt_one₀ hq_pos.le hq hk.ne'
          exact absurd hnorm_eq hlt.ne
      subst ha0
      rw [zpow_zero] at ha
      have hpow1 : ζ ^ (M / p) = 1 := by
        have hval := congrArg Units.val ha
        simpa [ζu] using hval.symm
      have hdvd := hζ.dvd_of_pow_eq_one (M / p) hpow1
      have hlt : M / p < M := Nat.div_lt_self (NeZero.pos M) hp.one_lt
      exact not_le_of_gt hlt
        (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos) hdvd)
  have hinj_add : Function.Injective
      (tateUniformizationHom q hq : Additive (Kˣ ⧸ Subgroup.zpowers q) →+ _) :=
    tateUniformizationHom_injective q hq
  have hord_mul :
      orderOf (Multiplicative.ofAdd (tateUniformizationHom q hq (.ofMul qbar))) = M := by
    have hadd_inj : addOrderOf (tateUniformizationHom q hq (Additive.ofMul qbar)) =
        addOrderOf (Additive.ofMul qbar) :=
      @addOrderOf_injective (Additive (Kˣ ⧸ Subgroup.zpowers q)) _
        (tateCurveAt q hq).toAffine.Point _
        (tateUniformizationHom q hq) hinj_add (Additive.ofMul qbar)
    rw [orderOf_ofAdd_eq_addOrderOf, hadd_inj]
    simpa only [addOrderOf_ofMul_eq_orderOf] using hord_qbar
  have hord_eq := orderOf_injective
    (tateCurveAt q hq).toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
    (tateCurveAt q hq).toEllipticCurveGeomPointsMulEquiv.symm.injective
    (Multiplicative.ofAdd (tateUniformizationHom q hq (.ofMul qbar)))
  exact hord_eq.trans hord_mul

/-- The Tate curve torsion point `tateCurveRootPoint q hq ζ hζ` has naive exact order `M`. -/
theorem isOfNaiveExactOrder_tateCurveRootPoint (q : Kˣ) (hq : ‖(q : K)‖ < 1) {M : ℕ} [NeZero M]
    (ζ : K) (hζ : IsPrimitiveRoot ζ M) :
    (tateCurveAt q hq).toEllipticCurveGeom.IsOfNaiveExactOrder
      (tateCurveRootPoint q hq ζ hζ) M :=
  EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq.mpr
    (orderOf_tateCurveRootPoint q hq ζ hζ)

/-- **Canonical Tate Curve Cusp Morphism into `EllObj.yOne`**: for `4 ≤ M`, a complete ultrametric
field `K`, parameter `q : Kˣ` with `‖q‖ < 1`, and primitive `M`-th root of unity `ζ : K`, this is
the unique arrow `tateCurveEllObj sB q hq ⟶ EllObj.yOne B M` of `Ell/B` pulling back the universal
point `(0, 0)` on `Y₁(M)` to `tateCurveRootPoint q hq ζ hζ`. -/
noncomputable def tateCurveToYOne {B : Scheme.{u}} (sB : Spec (.of K) ⟶ B)
    (q : Kˣ) (hq : ‖(q : K)‖ < 1) {M : ℕ} [NeZero M] (h4 : 4 ≤ M)
    (ζ : K) (hζ : IsPrimitiveRoot ζ M) :
    tateCurveEllObj sB q hq ⟶ EllObj.yOne B M :=
  (EllObj.existsUnique_hom_yOne (B := B) (N := M) (X := tateCurveEllObj sB q hq) h4
    (isOfNaiveExactOrder_tateCurveRootPoint q hq ζ hζ)).choose

/-- `tateCurveToYOne` pulls the universal point `(0, 0)` of `Y₁(M)` back to `tateCurveRootPoint`. -/
theorem tateCurveToYOne_pullback_point {B : Scheme.{u}} (sB : Spec (.of K) ⟶ B)
    (q : Kˣ) (hq : ‖(q : K)‖ < 1) {M : ℕ} [NeZero M] (h4 : 4 ≤ M)
    (ζ : K) (hζ : IsPrimitiveRoot ζ M) :
    EllipticCurveGeom.pointsPullback
        (tateCurveToYOne sB q hq h4 ζ hζ ≫ EllObj.yOneι B M).isPullback
        (tateCurveToYOne sB q hq h4 ζ hζ ≫ EllObj.yOneι B M).zero_total
        (EllObj.universalTatePoint B) =
      tateCurveRootPoint q hq ζ hζ :=
  (EllObj.existsUnique_hom_yOne (B := B) (N := M) (X := tateCurveEllObj sB q hq) h4
    (isOfNaiveExactOrder_tateCurveRootPoint q hq ζ hζ)).choose_spec.1

/-- Uniqueness of `tateCurveToYOne` among arrows pulling `(0, 0)` back to `tateCurveRootPoint`. -/
theorem tateCurveToYOne_unique {B : Scheme.{u}} (sB : Spec (.of K) ⟶ B)
    (q : Kˣ) (hq : ‖(q : K)‖ < 1) {M : ℕ} [NeZero M] (h4 : 4 ≤ M)
    (ζ : K) (hζ : IsPrimitiveRoot ζ M) (k : tateCurveEllObj sB q hq ⟶ EllObj.yOne B M)
    (hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B M).isPullback
      (k ≫ EllObj.yOneι B M).zero_total (EllObj.universalTatePoint B) =
      tateCurveRootPoint q hq ζ hζ) :
    k = tateCurveToYOne sB q hq h4 ζ hζ :=
  (EllObj.existsUnique_hom_yOne (B := B) (N := M) (X := tateCurveEllObj sB q hq) h4
    (isOfNaiveExactOrder_tateCurveRootPoint q hq ζ hζ)).choose_spec.2 k hk

end CompleteUltrametricTate

section FormalLaurentTateCusp

private theorem laurentSeries_min_order_le_add {k : Type u} [Field k] {f g : k⸨X⸩}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min f.order g.order ≤ (f + g).order := by
  have htop : min f.orderTop g.orderTop ≤ (f + g).orderTop :=
    HahnSeries.min_orderTop_le_orderTop_add
  rw [HahnSeries.orderTop_of_ne_zero hf, HahnSeries.orderTop_of_ne_zero hg,
    HahnSeries.orderTop_of_ne_zero hfg, ← WithTop.coe_min] at htop
  rw [HahnSeries.order_of_ne hf, HahnSeries.order_of_ne hg, HahnSeries.order_of_ne hfg]
  exact WithTop.coe_le_coe.mp htop

/-- The `q`-adic real absolute value `f ↦ 2^(-ord f)` (`0 ↦ 0`) on formal Laurent series `k⸨X⸩`
over any field `k`. -/
noncomputable def laurentSeriesAbs (k : Type u) [Field k] : AbsoluteValue k⸨X⸩ ℝ where
  toFun f := by classical exact if f = 0 then 0 else (2 : ℝ) ^ (-f.order)
  map_mul' f g := by
    classical
    by_cases hf : f = 0
    · simp [hf]
    · by_cases hg : g = 0
      · simp [hg]
      · simp only [mul_ne_zero hf hg, hf, hg, ↓reduceIte, HahnSeries.order_mul hf hg, neg_add,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  nonneg' f := by
    classical
    split_ifs
    · exact le_rfl
    · positivity
  eq_zero' f := by
    classical
    split_ifs with hf
    · simp [hf]
    · refine ⟨fun h ↦ absurd h (zpow_ne_zero _ (by norm_num)), fun h ↦ absurd h hf⟩
  add_le' f g := by
    classical
    have hmax : (if f + g = 0 then (0 : ℝ) else (2 : ℝ) ^ (-(f + g).order)) ≤
        max (if f = 0 then 0 else (2 : ℝ) ^ (-f.order))
          (if g = 0 then 0 else (2 : ℝ) ^ (-g.order)) := by
      by_cases hfg : f + g = 0
      · simp only [hfg, ↓reduceIte]
        exact le_max_of_le_left (by split_ifs <;> positivity)
      · by_cases hf : f = 0
        · simp [hf]
        · by_cases hg : g = 0
          · simp [hg]
          · simp only [hfg, hf, hg, ↓reduceIte]
            have hord := laurentSeries_min_order_le_add hf hg hfg
            rcases le_total f.order g.order with hle | hle
            · rw [min_eq_left hle] at hord
              exact le_max_of_le_left (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord))
            · rw [min_eq_right hle] at hord
              exact le_max_of_le_right (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord))
    exact hmax.trans (max_le (le_add_of_nonneg_right (by split_ifs <;> positivity))
      (le_add_of_nonneg_left (by split_ifs <;> positivity)))

theorem laurentSeriesAbs_apply_of_ne_zero {k : Type u} [Field k] {f : k⸨X⸩} (hf : f ≠ 0) :
    laurentSeriesAbs k f = (2 : ℝ) ^ (-f.order) := by
  classical simp [laurentSeriesAbs, hf]

theorem laurentSeriesAbs_add_le_max {k : Type u} [Field k] (f g : k⸨X⸩) :
    laurentSeriesAbs k (f + g) ≤ max (laurentSeriesAbs k f) (laurentSeriesAbs k g) := by
  by_cases hfg : f + g = 0
  · simp [hfg]
  · by_cases hf : f = 0
    · simp [hf]
    · by_cases hg : g = 0
      · simp [hg]
      · rw [laurentSeriesAbs_apply_of_ne_zero hfg, laurentSeriesAbs_apply_of_ne_zero hf,
          laurentSeriesAbs_apply_of_ne_zero hg]
        have hord := laurentSeries_min_order_le_add hf hg hfg
        rcases le_total f.order g.order with hle | hle
        · rw [min_eq_left hle] at hord
          exact le_max_of_le_left (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord))
        · rw [min_eq_right hle] at hord
          exact le_max_of_le_right (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord))

/-- `WithAbs (laurentSeriesAbs k)` is ultrametric. -/
noncomputable instance instIsUltrametricDistWithAbsLaurentSeries (k : Type u) [Field k] :
    IsUltrametricDist (WithAbs (laurentSeriesAbs k)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g ↦ by
    simpa [WithAbs.norm_eq_apply_ofAbs] using
      laurentSeriesAbs_add_le_max (WithAbs.ofAbs f) (WithAbs.ofAbs g)

/-- `WithAbs (laurentSeriesAbs k)` is complete, inheriting completeness from Mathlib's
`X`-adic valuation uniformity on `k⸨X⸩`. -/
noncomputable instance instCompleteSpaceWithAbsLaurentSeries (k : Type u) [Field k] :
    CompleteSpace (WithAbs (laurentSeriesAbs k)) := by
  have huc_to : UniformContinuous (WithAbs.toAbs (laurentSeriesAbs k)) := by
    rw [UniformContinuous, (Valued.hasBasis_uniformity (R := k⸨X⸩) (Γ₀ := ℤᵐ⁰)).tendsto_iff
      Metric.uniformity_basis_dist]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    let xn : k⸨X⸩ := HahnSeries.single (n : ℤ) (1 : k)
    have hxn_ne : xn ≠ 0 := by
      intro h0; have hc := congrArg (fun f : k⸨X⸩ ↦ f.coeff n) h0; simp [xn] at hc
    have hvn_ne : (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰).restrict xn ≠ 0 := by
      intro h0
      have h1 := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h0
      rw [map_zero, Valuation.embedding_restrict] at h1
      exact hxn_ne ((Valuation.zero_iff _).mp h1)
    refine ⟨Units.mk0 ((Valued.v : Valuation k⸨X⸩ ℤᵐ⁰).restrict xn) hvn_ne, trivial, fun p hp ↦ ?_⟩
    change dist (WithAbs.toAbs (laurentSeriesAbs k) p.1)
      (WithAbs.toAbs (laurentSeriesAbs k) p.2) < ε
    rw [dist_comm, dist_eq_norm, ← WithAbs.toAbs_sub, WithAbs.norm_eq_apply_ofAbs,
      WithAbs.ofAbs_toAbs]
    by_cases hsub : p.2 - p.1 = 0
    · rw [hsub, map_zero]; exact hε
    · rw [laurentSeriesAbs_apply_of_ne_zero hsub]
      have hval : Valued.v (p.2 - p.1) < Valued.v xn := by
        have h1 : (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰).restrict (p.2 - p.1) <
            (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰).restrict xn := hp
        rwa [Valuation.restrict_lt_iff_lt_embedding, Valuation.embedding_restrict] at h1
      have hxn_val : Valued.v xn = WithZero.exp (-(n : ℤ)) := by
        rw [LaurentSeries.valuation_eq_exp_neg_order hxn_ne]
        dsimp only [xn]; rw [HahnSeries.order_single one_ne_zero]
      rw [LaurentSeries.valuation_eq_exp_neg_order hsub, hxn_val, WithZero.exp_lt_exp] at hval
      calc (2 : ℝ) ^ (-(p.2 - p.1).order) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = (1 / 2 : ℝ) ^ n := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        _ < ε := hn
  have huc_of : UniformContinuous (WithAbs.ofAbs (v := laurentSeriesAbs k)) := by
    rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_iff
      (Valued.hasBasis_uniformity (R := k⸨X⸩) (Γ₀ := ℤᵐ⁰))]
    intro γ _
    set eγ : ℤᵐ⁰ :=
      MonoidWithZeroHom.ValueGroup₀.embedding (γ : (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰).ValueGroup₀)
    have heγ_ne : eγ ≠ 0 := by simp [eγ]
    set m : ℤ := -(WithZero.log eγ)
    refine ⟨(2 : ℝ) ^ (-m), by positivity, fun p hp ↦ ?_⟩
    change (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰).restrict (WithAbs.ofAbs p.2 - WithAbs.ofAbs p.1) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    by_cases hsub : WithAbs.ofAbs p.2 - WithAbs.ofAbs p.1 = 0
    · rw [hsub, map_zero]; exact zero_lt_iff.mpr heγ_ne
    · rw [LaurentSeries.valuation_eq_exp_neg_order hsub]
      have hlt : (2 : ℝ) ^ (-(WithAbs.ofAbs p.2 - WithAbs.ofAbs p.1).order) < (2 : ℝ) ^ (-m) := by
        have h1 : ‖p.2 - p.1‖ < (2 : ℝ) ^ (-m) := by
          rw [← dist_eq_norm, dist_comm]; exact hp
        rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub,
          laurentSeriesAbs_apply_of_ne_zero hsub] at h1
        exact h1
      have hord : m < (WithAbs.ofAbs p.2 - WithAbs.ofAbs p.1).order := by
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      have hexp : WithZero.exp (-(WithAbs.ofAbs p.2 - WithAbs.ofAbs p.1).order) <
          WithZero.exp (-m) := WithZero.exp_lt_exp.mpr (by omega)
      have hγ : WithZero.exp (-m) = eγ := by
        dsimp only [m]; rw [neg_neg, WithZero.exp_log heγ_ne]
      exact hexp.trans_eq hγ
  let eU : k⸨X⸩ ≃ᵤ WithAbs (laurentSeriesAbs k) :=
    { toEquiv := (WithAbs.equiv (laurentSeriesAbs k)).symm.toEquiv
      uniformContinuous_toFun := huc_to
      uniformContinuous_invFun := huc_of }
  exact eU.completeSpace_iff.mp inferInstance

/-- The formal Tate parameter `q = X` as a unit in `WithAbs (laurentSeriesAbs k)`. -/
noncomputable def laurentSeriesParam (k : Type u) [Field k] :
    (WithAbs (laurentSeriesAbs k))ˣ :=
  Units.mk0 (WithAbs.toAbs (laurentSeriesAbs k) (HahnSeries.single 1 1))
    (by
      intro h0
      have h1 : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) = 0 :=
        (WithAbs.equiv (laurentSeriesAbs k)).symm.injective (h0.trans (map_zero _).symm)
      have hc := congrArg (fun f : k⸨X⸩ ↦ f.coeff 1) h1
      simp at hc)

@[simp]
theorem norm_laurentSeriesParam (k : Type u) [Field k] :
    ‖(laurentSeriesParam k : WithAbs (laurentSeriesAbs k))‖ = 1 / 2 := by
  change ‖WithAbs.toAbs (laurentSeriesAbs k) (HahnSeries.single (1 : ℤ) (1 : k))‖ = 1 / 2
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_toAbs]
  have hne : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) ≠ 0 := by
    intro h0; have hc := congrArg (fun f : k⸨X⸩ ↦ f.coeff 1) h0; simp at hc
  rw [laurentSeriesAbs_apply_of_ne_zero hne, HahnSeries.order_single one_ne_zero]
  norm_num

theorem norm_laurentSeriesParam_lt_one (k : Type u) [Field k] :
    ‖(laurentSeriesParam k : WithAbs (laurentSeriesAbs k))‖ < 1 := by
  rw [norm_laurentSeriesParam]; norm_num

/-- Canonical ring homomorphism `ℤ⟦X⟧ →+* WithAbs (laurentSeriesAbs k)` mapping a formal integer
power series to `k⸨X⸩`. -/
noncomputable def formalLaurentIntHom (k : Type u) [Field k] :
    ℤ⟦X⟧ →+* WithAbs (laurentSeriesAbs k) :=
  (WithAbs.equiv (laurentSeriesAbs k)).symm.toRingHom.comp
    ((HahnSeries.ofPowerSeries ℤ k).comp (PowerSeries.map (Int.castRingHom k)))

/-- Analytic `evalIntSeries` at `q = X` in `WithAbs (laurentSeriesAbs k)` coincides identically
with formal power-series inclusion `formalLaurentIntHom k`. -/
theorem evalIntSeries_laurentSeriesParam (k : Type u) [Field k] (P : ℤ⟦X⟧) :
    evalIntSeries (laurentSeriesParam k : WithAbs (laurentSeriesAbs k))
        (norm_laurentSeriesParam_lt_one k) P =
      formalLaurentIntHom k P := by
  rw [evalIntSeries_apply]
  have hsum : Summable (fun i : ℕ ↦ ((PowerSeries.coeff i P : ℤ) : WithAbs (laurentSeriesAbs k)) *
      (laurentSeriesParam k : WithAbs (laurentSeriesAbs k)) ^ i) := by
    refine .of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)) fun i ↦ ?_
    rw [norm_mul, norm_pow, norm_laurentSeriesParam]
    have hint_le : ‖((PowerSeries.coeff i P : ℤ) : WithAbs (laurentSeriesAbs k))‖ ≤ 1 := by
      have h := IsUltrametricDist.norm_zsmul_le (1 : WithAbs (laurentSeriesAbs k))
        (PowerSeries.coeff i P)
      simpa only [zsmul_eq_mul, mul_one, norm_one] using h
    exact (mul_le_mul_of_nonneg_right hint_le (by positivity)).trans (by rw [one_mul])
  refine HasSum.tsum_eq (hsum.hasSum_iff_tendsto_nat.mpr ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  let f_diff : k⸨X⸩ :=
    (∑ i ∈ Finset.range n, ((PowerSeries.coeff i P : ℤ) : k⸨X⸩) *
      (HahnSeries.single 1 1 : k⸨X⸩) ^ i) -
    (HahnSeries.ofPowerSeries ℤ k (PowerSeries.map (Int.castRingHom k) P))
  have hcast :
      (∑ i ∈ Finset.range n, ((PowerSeries.coeff i P : ℤ) : WithAbs (laurentSeriesAbs k)) *
        (laurentSeriesParam k : WithAbs (laurentSeriesAbs k)) ^ i) - formalLaurentIntHom k P =
      WithAbs.toAbs (laurentSeriesAbs k) f_diff := by
    let e := (WithAbs.equiv (laurentSeriesAbs k)).symm
    change _ = e f_diff
    dsimp only [f_diff]
    rw [map_sub, map_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [map_mul, map_intCast, map_pow]; rfl
  rw [hcast, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_toAbs]
  by_cases hd0 : f_diff = 0
  · rw [hd0, map_zero]; exact hε
  · rw [laurentSeriesAbs_apply_of_ne_zero hd0]
    have hzero_lt : ∀ m : ℤ, m < n → f_diff.coeff m = 0 := fun m hm ↦ by
      dsimp only [f_diff]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      have hsingle : ∀ i : ℕ, (((PowerSeries.coeff i P : ℤ) : k⸨X⸩) *
          (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) ^ i).coeff m =
          if m = (i : ℤ) then ((PowerSeries.coeff i P : ℤ) : k) else 0 := fun i ↦ by
        have hpow : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) ^ i =
            HahnSeries.single (i : ℤ) (1 : k) := by
          induction i with
          | zero => simp [HahnSeries.single_zero_one]
          | succ i ih =>
            rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]; congr 1
        rw [hpow, show ((PowerSeries.coeff i P : ℤ) : k⸨X⸩) =
            HahnSeries.C ((PowerSeries.coeff i P : ℤ) : k) by simp,
          HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
        split_ifs <;> simp
      simp_rw [hsingle]
      cases m with
      | ofNat j =>
        change (j : ℤ) < (n : ℤ) at hm
        have hjn : j < n := Int.ofNat_lt.mp hm
        have hsum_j : (∑ i ∈ Finset.range n,
            if (j : ℤ) = (i : ℤ) then ((PowerSeries.coeff i P : ℤ) : k) else 0) =
            ((PowerSeries.coeff j P : ℤ) : k) := by
          simp_rw [Int.ofNat_inj]
          rw [Finset.sum_ite_eq (Finset.range n) j]
          simp only [Finset.mem_range.mpr hjn, ↓reduceIte]
        change (∑ i ∈ Finset.range n,
            if (j : ℤ) = (i : ℤ) then ((PowerSeries.coeff i P : ℤ) : k) else 0) -
          (HahnSeries.ofPowerSeries ℤ k (PowerSeries.map (Int.castRingHom k) P)).coeff (j : ℤ) = 0
        rw [hsum_j, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
        simp
      | negSucc j =>
        have hsum0 : (∑ i ∈ Finset.range n,
            if Int.negSucc j = (i : ℤ) then ((PowerSeries.coeff i P : ℤ) : k) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
        have hps0 : (HahnSeries.ofPowerSeries ℤ k
            (PowerSeries.map (Int.castRingHom k) P)).coeff (Int.negSucc j) = 0 := by
          rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
          rintro ⟨a, ha⟩; exact (by omega : (a : ℤ) ≠ Int.negSucc j) ha
        rw [hsum0, hps0, sub_self]
    have hord_ge : (n : ℤ) ≤ f_diff.order := by
      by_contra hlt; push Not at hlt
      have hne : f_diff.coeff f_diff.order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hd0
      exact hne (hzero_lt f_diff.order hlt)
    calc (2 : ℝ) ^ (-f_diff.order) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = (1 / 2 : ℝ) ^ n := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < ε := hN

/-- Over `WithAbs (laurentSeriesAbs k)`, `tateCurveAt (laurentSeriesParam k)` is identically the
formal Tate curve `tateCurve.map (formalLaurentIntHom k)`. -/
theorem tateCurveAt_laurentSeriesParam_eq_map (k : Type u) [Field k] :
    tateCurveAt (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) =
      tateCurve.map (formalLaurentIntHom k) := by
  rw [tateCurveAt_def]
  congr 1
  ext P
  exact evalIntSeries_laurentSeriesParam k P

/-- Canonical base ring homomorphism `R →+* WithAbs (laurentSeriesAbs k)` induced by `fR : R →+* k`
via constant Laurent series. -/
noncomputable def constLaurentHom {R k : Type u} [CommRing R] [Field k] (fR : R →+* k) :
    R →+* WithAbs (laurentSeriesAbs k) :=
  (WithAbs.equiv (laurentSeriesAbs k)).symm.toRingHom.comp (HahnSeries.C.comp fR)

/-- Canonical embedding `k →+* WithAbs (laurentSeriesAbs k)` via constant Laurent series. -/
noncomputable def fieldConstLaurentHom (k : Type u) [Field k] :
    k →+* WithAbs (laurentSeriesAbs k) :=
  (WithAbs.equiv (laurentSeriesAbs k)).symm.toRingHom.comp HahnSeries.C

/-- **Formal Tate Curve Cusp Morphism into `EllObj.yOne (Spec R) M`**: given a commutative ring
`R`, a ring homomorphism `fR : R →+* k` into a field `k`, `4 ≤ M`, and a primitive `M`-th root of
unity `ζ : k`, constructs the unique classifying morphism `(Tate(q), ζ)` into
`EllObj.yOne (Spec R) M` over `Spec k⸨q⸩`. -/
noncomputable def formalTateCurveToYOne {R k : Type u} [CommRing R] [Field k] (fR : R →+* k)
    {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (ζ : k) (hζ : IsPrimitiveRoot ζ M) :
    tateCurveEllObj (Spec.map (CommRingCat.ofHom (constLaurentHom fR)))
      (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) ⟶
    EllObj.yOne (Spec (.of R)) M :=
  tateCurveToYOne (Spec.map (CommRingCat.ofHom (constLaurentHom fR)))
    (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) h4
    (fieldConstLaurentHom k ζ) (hζ.map_of_injective (RingHom.injective (fieldConstLaurentHom k)))

/-- `formalTateCurveToYOne` pulls the universal point `(0, 0)` on `Y₁(M)_R` back to the Tate
curve's `ζ`-torsion point, matches `tateCurve.map (formalLaurentIntHom k)`, and satisfies the
universal invariant differential bridge `tateCurve_canonical_differential_bridge R`. -/
theorem formalTateCurveToYOne_spec {R k : Type u} [CommRing R] [Field k] (fR : R →+* k)
    {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (ζ : k) (hζ : IsPrimitiveRoot ζ M) :
    let ζL := fieldConstLaurentHom k ζ
    let hζL := hζ.map_of_injective (RingHom.injective (fieldConstLaurentHom k))
    let fCusp := formalTateCurveToYOne fR h4 ζ hζ
    EllipticCurveGeom.pointsPullback (fCusp ≫ EllObj.yOneι (Spec (.of R)) M).isPullback
        (fCusp ≫ EllObj.yOneι (Spec (.of R)) M).zero_total
        (EllObj.universalTatePoint (Spec (.of R))) =
      tateCurveRootPoint (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) ζL hζL ∧
    tateCurveAt (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) =
      tateCurve.map (formalLaurentIntHom k) ∧
    (tateCurve.map (tateParamHom R)).toAffine.polynomialY.evalEval (tateFormalX R)
        (tateFormalY R) = eulerDiffDerivation R (tateFormalX R) ∧
    eulerDiffDerivation R (tateFormalX R) = 2 * tateFormalY R + tateFormalX R ∧
    (tateCurve.map (tateParamHom R)).toAffine.polynomialX.evalEval (tateFormalX R)
        (tateFormalY R) = -eulerDiffDerivation R (tateFormalY R) :=
  ⟨tateCurveToYOne_pullback_point _ _ _ h4 _ _, tateCurveAt_laurentSeriesParam_eq_map k,
    tateCurve_canonical_differential_bridge R⟩

/-- **Existence of the Formal Tate Curve Cusp Morphism When `IsUnit (M : R)`**: for any
commutative ring `R` with `IsUnit (M : R)` (`4 ≤ M`), any ring homomorphism `fR : R →+* k` into a
separably closed field `k`, there exist a primitive `M`-th root of unity `ζ : k` and a classifying
morphism `tateCurveEllObj ⟶ EllObj.yOne (Spec R) M` over `Spec k⸨q⸩` satisfying the pullback and
canonical differential identities (`tateCurve_canonical_differential_bridge R`). -/
theorem exists_formalTateCurveToYOne_of_isUnit {R k : Type u} [CommRing R] [Field k]
    [IsSepClosed k] (fR : R →+* k) {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (hM : IsUnit (M : R)) :
    ∃ (ζ : k) (hζ : IsPrimitiveRoot ζ M),
      let ζL := fieldConstLaurentHom k ζ
      let hζL := hζ.map_of_injective (RingHom.injective (fieldConstLaurentHom k))
      let fCusp := formalTateCurveToYOne fR h4 ζ hζ
      EllipticCurveGeom.pointsPullback (fCusp ≫ EllObj.yOneι (Spec (.of R)) M).isPullback
          (fCusp ≫ EllObj.yOneι (Spec (.of R)) M).zero_total
          (EllObj.universalTatePoint (Spec (.of R))) =
        tateCurveRootPoint (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) ζL hζL ∧
      tateCurveAt (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) =
        tateCurve.map (formalLaurentIntHom k) ∧
      (tateCurve.map (tateParamHom R)).toAffine.polynomialY.evalEval (tateFormalX R)
          (tateFormalY R) = eulerDiffDerivation R (tateFormalX R) ∧
      eulerDiffDerivation R (tateFormalX R) = 2 * tateFormalY R + tateFormalX R ∧
      (tateCurve.map (tateParamHom R)).toAffine.polynomialX.evalEval (tateFormalX R)
          (tateFormalY R) = -eulerDiffDerivation R (tateFormalY R) := by
  have hMk_unit : IsUnit (M : k) := by simpa only [map_natCast] using hM.map fR
  let _ : NeZero (M : k) := ⟨hMk_unit.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k M
  exact ⟨ζ, hζ, formalTateCurveToYOne_spec fR h4 ζ hζ⟩

end FormalLaurentTateCusp

end PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
