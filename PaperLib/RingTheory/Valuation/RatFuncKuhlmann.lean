module

public import PaperLib.RingTheory.Valuation.RatFuncAbhyankar
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.Algebra.Tropical.Valuation
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Algebraic Base-Field Invariance and Kuhlmann's Monomial Characterization

Proves that valuation-transcendentality for additive valuations on `RatFunc K` is preserved under
algebraic extensions of the base field `K`, and proves Kuhlmann's theorem (2004, Theorem 3.11):
every monomial valuation on `RatFunc K` is valuation transcendental, and over an algebraically
closed field `K`, every valuation-transcendental valuation on `RatFunc K` is a monomial valuation.

## Main declarations

* `AddValuation.isAlgebraic_ratFunc_baseMap`: `RatFunc L` is algebraic over `RatFunc K` when
  `L / K` is algebraic.
* `AddValuation.isValuationTranscendental_iff_of_algebraic`: invariance of
  `IsValuationTranscendental` under algebraic extensions of `K`.
* `AddValuation.isValuationTranscendental_monomialRatFunc`: every monomial valuation
  `monomialRatFunc v a γ` on `RatFunc K` is valuation transcendental over `K`.
* `AddValuation.isValuationTranscendental_iff_exists_monomialRatFunc`: Kuhlmann's characterization
  over algebraically closed base fields `K`.
* `AddValuation.ratFunc_abhyankar_witnesses`: examples over `ℚ` with the trivial `ℤ`-valued
  valuation showing `monomialRatFunc v 0 1` and `monomialRatFunc v 0 0` are valuation
  transcendental, with `monomialRatFunc v 0 1 RatFunc.X` non-torsion over the base value group.
-/

public section

open scoped Polynomial

universe u₁ u₂ u₃

namespace AddValuation

open PaperLib.AddValuation

section BaseFieldAlgebraic

/-- If `L / K` is algebraic, then `RatFunc L` is algebraic over `RatFunc K` via
`ratFuncBaseMap K L`. -/
theorem isAlgebraic_ratFunc_baseMap (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] :
    let _ := (ratFuncBaseMap K L).toAlgebra
    Algebra.IsAlgebraic (RatFunc K) (RatFunc L) := by
  let _ := (ratFuncBaseMap K L).toAlgebra
  have hC_alg : ∀ b : L, IsAlgebraic (RatFunc K) (RatFunc.C b) := fun b ↦ by
    obtain ⟨p, hp0, hpb⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) b
    refine ⟨p.map (RatFunc.C : K →+* RatFunc K), ?_, ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective _ (RingHom.injective (RatFunc.C : K →+* RatFunc K))
        (by simpa using h0))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ ((ratFuncBaseMap K L).comp (RatFunc.C : K →+* RatFunc K))
        (RatFunc.C b) p = 0
      have hcomp : ((ratFuncBaseMap K L).comp (RatFunc.C : K →+* RatFunc K)) =
          (RatFunc.C : L →+* RatFunc L).comp (algebraMap K L) := by
        ext c
        simp
      rw [hcomp, ← Polynomial.hom_eval₂]
      change RatFunc.C (Polynomial.aeval b p) = 0
      rw [hpb, _root_.map_zero]
  have hX : (RatFunc.X : RatFunc L) = algebraMap (RatFunc K) (RatFunc L) RatFunc.X := by
    change (RatFunc.X : RatFunc L) = ratFuncBaseMap K L RatFunc.X
    rw [ratFuncBaseMap_X]
  have hpoly_alg : ∀ f : L[X], IsAlgebraic (RatFunc K) (algebraMap L[X] (RatFunc L) f) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [_root_.map_add]; exact hp.add hq
    | monomial n b =>
      rw [RatFunc.algebraMap_monomial, ← RatFunc.algebraMap_eq_C]
      change IsAlgebraic (RatFunc K) (RatFunc.C b * RatFunc.X ^ n)
      rw [hX, ← _root_.map_pow]
      exact (hC_alg b).mul (isAlgebraic_algebraMap _)
  refine ⟨fun z ↦ ?_⟩
  rw [← RatFunc.num_div_denom z, div_eq_mul_inv]
  exact (hpoly_alg z.num).mul (hpoly_alg z.denom).inv

private lemma poly_min_coeff_normalize {A : Type*} {Γ : Type u₂} [Field A]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (wA : AddValuation A (WithTop Γ)) {f : A[X]} (hf0 : f ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ (∀ i, c⁻¹ * f.coeff i ∈ wA.valuationSubring) ∧
      ∃ i₀ ∈ f.support, c⁻¹ * f.coeff i₀ = 1 := by
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf0
  obtain ⟨i₀, hi₀, hmin⟩ := f.support.exists_min_image (fun i ↦ wA (f.coeff i)) hsupp
  let c : A := f.coeff i₀
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.mp hi₀
  refine ⟨c, hc0, fun i ↦ ?_, i₀, hi₀, inv_mul_cancel₀ hc0⟩
  by_cases hi : i ∈ f.support
  · rw [mem_valuationSubring_iff]
    have hmul : wA (c⁻¹ * f.coeff i) + wA c = wA (f.coeff i) := by
      rw [← wA.map_mul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    have hle := hmin i hi
    obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp (wA.ne_top_iff.mpr hc0)
    obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp
      (wA.ne_top_iff.mpr (Polynomial.mem_support_iff.mp hi))
    have hfin : wA (c⁻¹ * f.coeff i) ≠ ⊤ :=
      wA.ne_top_iff.mpr (mul_ne_zero (inv_ne_zero hc0) (Polynomial.mem_support_iff.mp hi))
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hα, ← hβ] at hle
    rw [← hγ, ← hα, ← hβ, ← WithTop.coe_add, WithTop.coe_inj] at hmul
    rw [WithTop.coe_le_coe] at hle
    rw [← hγ, ← WithTop.coe_zero, WithTop.coe_le_coe, ← add_le_add_iff_right α, zero_add, hmul]
    exact hle
  · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]; exact zero_mem _

private lemma isLocalHom_of_valuationSubring_comap {A B : Type*} [Field A] [Field B]
    (φ : A →+* B) (VA : ValuationSubring A) (VB : ValuationSubring B)
    (h : VB.comap φ = VA) (hsub : ∀ a : A, a ∈ VA → φ a ∈ VB) :
    IsLocalHom (φ.restrict VA VB hsub) := by
  refine ⟨fun ⟨a, ha⟩ hu ↦ ?_⟩
  rcases hu with ⟨⟨u, v, huv, _⟩, hua⟩
  have huv' : φ a * v.1 = 1 := by
    have h1 := congrArg Subtype.val huv
    have h2 : u.1 = φ a := congrArg Subtype.val hua
    rwa [MulMemClass.coe_mul, h2] at h1
  have hfa0 : φ a ≠ 0 := fun h0 ↦ by simp [h0] at huv'
  have ha0 : a ≠ 0 := fun h0 ↦ hfa0 (by simp [h0])
  have hveq : v.1 = φ a⁻¹ := by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right huv'
  have hainv : a⁻¹ ∈ VA := by rw [← h]; change φ a⁻¹ ∈ VB; rw [← hveq]; exact v.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨a⁻¹, hainv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

private lemma isAlgebraic_residueField_of_ringHom {A B : Type*} {Γ : Type u₂} [Field A] [Field B]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (φ : A →+* B) (halg : ∀ b : B, ∃ f : A[X], f ≠ 0 ∧ f.eval₂ φ b = 0)
    (wA : AddValuation A (WithTop Γ)) (wB : AddValuation B (WithTop Γ))
    (hcom : wB.comap φ = wA) :
    let φSub : wA.valuationSubring →+* wB.valuationSubring :=
      φ.restrict wA.valuationSubring wB.valuationSubring fun a ha ↦ by
        change 0 ≤ wB (φ a)
        rwa [← comap_apply φ wB a, hcom]
    have : IsLocalHom φSub :=
      isLocalHom_of_valuationSubring_comap φ wA.valuationSubring wB.valuationSubring
        (by rw [← valuationSubring_comap φ wB, hcom]) _
    let _ := (IsLocalRing.ResidueField.map φSub).toAlgebra
    Algebra.IsAlgebraic wA.ResidueField wB.ResidueField := by
  classical
  dsimp only
  let φSub : wA.valuationSubring →+* wB.valuationSubring :=
    φ.restrict wA.valuationSubring wB.valuationSubring fun a ha ↦ by
      change 0 ≤ wB (φ a)
      rwa [← comap_apply φ wB a, hcom]
  have : IsLocalHom φSub :=
    isLocalHom_of_valuationSubring_comap φ wA.valuationSubring wB.valuationSubring
      (by rw [← valuationSubring_comap φ wB, hcom]) _
  let φRes : wA.ResidueField →+* wB.ResidueField := IsLocalRing.ResidueField.map φSub
  let _ := φRes.toAlgebra
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨f, hf0, hfa⟩ := halg u
  obtain ⟨c, hc0, hmem, i₀, hi₀, hi₀_one⟩ := poly_min_coeff_normalize wA hf0
  let g : wA.ResidueField[X] :=
    ∑ i ∈ f.support, Polynomial.C
      (IsLocalRing.residue wA.valuationSubring ⟨c⁻¹ * f.coeff i, hmem i⟩) * Polynomial.X ^ i
  refine ⟨g, fun hg0 ↦ ?_, ?_⟩
  · have hcoeff := congrArg (Polynomial.lcoeff wA.ResidueField i₀) hg0
    rw [LinearMap.map_zero, _root_.map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single_of_mem i₀ hi₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      have h1 : (⟨c⁻¹ * f.coeff i₀, hmem i₀⟩ : wA.valuationSubring) = 1 := Subtype.ext hi₀_one
      rw [h1, _root_.map_one] at hcoeff
      exact one_ne_zero hcoeff
    · intro i _ hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi
  · let u_sub : wB.valuationSubring :=
      ∑ i ∈ f.support, φSub ⟨c⁻¹ * f.coeff i, hmem i⟩ * ⟨u, hu⟩ ^ i
    have hu0 : u_sub = 0 := by
      apply Subtype.ext
      change wB.valuationSubring.subtype u_sub = 0
      simp only [u_sub, _root_.map_sum, _root_.map_mul, _root_.map_pow]
      have hsum : (∑ i ∈ f.support, φ (c⁻¹ * f.coeff i) * u ^ i) = φ c⁻¹ * (f.eval₂ φ u) := by
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.map_mul, mul_assoc]
      change (∑ i ∈ f.support, φ (c⁻¹ * f.coeff i) * u ^ i) = 0
      rw [hsum, hfa, mul_zero]
    have hres_eq : @Polynomial.aeval wA.ResidueField wB.ResidueField _ _ φRes.toAlgebra
        (IsLocalRing.residue wB.valuationSubring ⟨u, hu⟩) g =
        IsLocalRing.residue wB.valuationSubring u_sub := by
      let _ := φRes.toAlgebra
      simp only [g, u_sub, _root_.map_sum, _root_.map_mul, _root_.map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RingHom.algebraMap_toAlgebra]
      dsimp only [φRes]
      rw [IsLocalRing.ResidueField.map_residue]
    rw [hres_eq, hu0, _root_.map_zero]

/-- Permanence of valuation-transcendentality under algebraic extensions of the base field `K`:
if `L / K` is algebraic and `wL` on `RatFunc L` restricts to `wK` on `RatFunc K`, then
`wL.IsValuationTranscendental ↔ wK.IsValuationTranscendental`. -/
theorem isValuationTranscendental_iff_of_algebraic
    {K : Type u₁} {L : Type u₃} {Γ : Type u₂} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {wK : AddValuation (RatFunc K) (WithTop Γ)}
    {wL : AddValuation (RatFunc L) (WithTop Γ)}
    (hcom : wL.comap (ratFuncBaseMap K L) = wK) :
    wL.IsValuationTranscendental ↔ wK.IsValuationTranscendental := by
  let vK := wK.comap (algebraMap K (RatFunc K))
  let vL := wL.comap (algebraMap L (RatFunc L))
  have hvcom : vL.comap (algebraMap K L) = vK := by
    ext c
    rw [comap_apply, comap_apply, comap_apply, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C,
      ← ratFuncBaseMap_C, ← comap_apply (ratFuncBaseMap K L) wL, hcom]
  have halg_rf : let _ := (ratFuncBaseMap K L).toAlgebra
      Algebra.IsAlgebraic (RatFunc K) (RatFunc L) :=
    isAlgebraic_ratFunc_baseMap K L
  let vSubHom : vK.valuationSubring →+* vL.valuationSubring :=
    (algebraMap K L).restrict vK.valuationSubring vL.valuationSubring fun c hc ↦ by
      change 0 ≤ vL (algebraMap K L c)
      rwa [← comap_apply (algebraMap K L) vL c, hvcom]
  have : IsLocalHom vSubHom :=
    isLocalHom_of_valuationSubring_comap (algebraMap K L) vK.valuationSubring vL.valuationSubring
      (by rw [← valuationSubring_comap (algebraMap K L) vL, hvcom]) _
  let vResHom : vK.ResidueField →+* vL.ResidueField := IsLocalRing.ResidueField.map vSubHom
  let wSubHom : wK.valuationSubring →+* wL.valuationSubring :=
    (ratFuncBaseMap K L).restrict wK.valuationSubring wL.valuationSubring fun x hx ↦ by
      change 0 ≤ wL (ratFuncBaseMap K L x)
      rwa [← comap_apply (ratFuncBaseMap K L) wL x, hcom]
  have : IsLocalHom wSubHom :=
    isLocalHom_of_valuationSubring_comap (ratFuncBaseMap K L) wK.valuationSubring
      wL.valuationSubring (by rw [← valuationSubring_comap (ratFuncBaseMap K L) wL, hcom]) _
  let wResHom : wK.ResidueField →+* wL.ResidueField := IsLocalRing.ResidueField.map wSubHom
  have hcomp_res : wResHom.comp (resHom wK) = (resHom wL).comp vResHom := by
    ext r
    obtain ⟨⟨c, hc⟩, rfl⟩ := IsLocalRing.residue_surjective r
    change wResHom (resHom wK (IsLocalRing.residue vK.valuationSubring ⟨c, hc⟩)) =
      resHom wL (vResHom (IsLocalRing.residue vK.valuationSubring ⟨c, hc⟩))
    rw [resHom_residue, IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue, resHom_residue]
    congr 1
    apply Subtype.ext
    change ratFuncBaseMap K L (wK.resSubringHom ⟨c, hc⟩ : RatFunc K) =
      (wL.resSubringHom (vSubHom ⟨c, hc⟩) : RatFunc L)
    rw [resSubringHom_coe, resSubringHom_coe]
    change ratFuncBaseMap K L (algebraMap K (RatFunc K) c) =
      algebraMap L (RatFunc L) (algebraMap K L c)
    rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, ratFuncBaseMap_C]
  have halg_vRes :
      let _ := vResHom.toAlgebra; Algebra.IsAlgebraic vK.ResidueField vL.ResidueField :=
    isAlgebraic_residueField_of_ringHom (algebraMap K L)
      (fun b ↦ Algebra.IsAlgebraic.isAlgebraic (R := K) b) vK vL hvcom
  have halg_wRes :
      let _ := wResHom.toAlgebra; Algebra.IsAlgebraic wK.ResidueField wL.ResidueField :=
    isAlgebraic_residueField_of_ringHom (ratFuncBaseMap K L)
      (fun b ↦ @Algebra.IsAlgebraic.isAlgebraic _ _ _ _ (ratFuncBaseMap K L).toAlgebra halg_rf b)
      wK wL hcom
  rw [isValuationTranscendental_iff_ratFunc wL, isValuationTranscendental_iff_ratFunc wK]
  constructor
  · rintro (⟨y, hy0, htors⟩ | ⟨r, htr⟩)
    · left
      let _ := (ratFuncBaseMap K L).toAlgebra
      obtain ⟨n, x, hn, hx⟩ :=
        exists_nsmul_eq_algebraMap_of_isAlgebraic (K := RatFunc K) wL (Units.mk0 y hy0)
      change n • wL y = wL (ratFuncBaseMap K L x.1) at hx
      rw [← comap_apply (ratFuncBaseMap K L) wL, hcom] at hx
      refine ⟨x.1, x.ne_zero, fun m hm ⟨c, hc⟩ ↦
        htors (m * n) (mul_pos hm hn) ⟨algebraMap K L c, ?_⟩⟩
      calc (m * n) • wL y = m • (n • wL y) := mul_nsmul' _ m n
        _ = m • wK x.1 := by rw [hx]
        _ = wK (algebraMap K (RatFunc K) c) := hc
        _ = wL (ratFuncBaseMap K L (algebraMap K (RatFunc K) c)) := by
            rw [← comap_apply (ratFuncBaseMap K L) wL, hcom]
        _ = wL (algebraMap L (RatFunc L) (algebraMap K L c)) := by
            rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, ratFuncBaseMap_C]
    · right
      let _ := wK.resAlgebra
      by_contra hnone
      dsimp only at hnone
      push Not at hnone
      have halg_Kw : Algebra.IsAlgebraic vK.ResidueField wK.ResidueField := ⟨fun z ↦ by
        by_contra hnot
        exact hnone z hnot⟩
      let _ := vResHom.toAlgebra
      let _ := wResHom.toAlgebra
      let _ := (wResHom.comp (resHom wK)).toAlgebra
      let _ := wL.resAlgebra
      have : IsScalarTower vK.ResidueField wK.ResidueField wL.ResidueField :=
        IsScalarTower.of_algebraMap_eq fun z ↦ by
          rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
            resAlgebra_algebraMap, RingHom.comp_apply]
      have halg_KL : Algebra.IsAlgebraic vK.ResidueField wL.ResidueField :=
        Algebra.IsAlgebraic.trans vK.ResidueField wK.ResidueField wL.ResidueField
      have : IsScalarTower vK.ResidueField vL.ResidueField wL.ResidueField :=
        IsScalarTower.of_algebraMap_eq fun z ↦ by
          rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
            resAlgebra_algebraMap]
          exact DFunLike.congr_fun hcomp_res z
      have htrK : @Transcendental vK.ResidueField wL.ResidueField _ _
          (wResHom.comp (resHom wK)).toAlgebra r :=
        (@Algebra.IsAlgebraic.transcendental_iff vK.ResidueField vL.ResidueField wL.ResidueField
          _ _ _ vResHom.toAlgebra (wResHom.comp (resHom wK)).toAlgebra wL.resAlgebra
          ‹IsScalarTower vK.ResidueField vL.ResidueField wL.ResidueField› _ _ r halg_vRes).mpr htr
      exact htrK (halg_KL.isAlgebraic r)
  · rintro (⟨x, hx0, htors⟩ | ⟨r, htr⟩)
    · left
      refine ⟨ratFuncBaseMap K L x, (map_ne_zero_iff _ ratFuncBaseMap_injective).mpr hx0,
        fun n hn ⟨d, hd⟩ ↦ ?_⟩
      by_cases hd0 : d = 0
      · rw [hd0, _root_.map_zero, wL.map_zero] at hd
        have hx_top : wK x ≠ ⊤ := wK.ne_top_iff.mpr hx0
        obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp hx_top
        have hwx : wL (ratFuncBaseMap K L x) = (γ : WithTop Γ) := by
          rw [← comap_apply (ratFuncBaseMap K L) wL, hcom, hγ]
        rw [hwx, ← WithTop.coe_nsmul] at hd
        exact WithTop.coe_ne_top hd
      · obtain ⟨m, c, hm, hc⟩ :=
          exists_nsmul_eq_algebraMap_of_isAlgebraic (K := K) vL (Units.mk0 d hd0)
        refine htors (m * n) (mul_pos hm hn) ⟨c.1, ?_⟩
        calc (m * n) • wK x = m • (n • wL (ratFuncBaseMap K L x)) := by
              rw [mul_nsmul', ← hcom, comap_apply]
          _ = m • vL d := by rw [hd]; rfl
          _ = vL (algebraMap K L c.1) := hc
          _ = vK c.1 := by rw [← comap_apply (algebraMap K L) vL, hvcom]
          _ = wK (algebraMap K (RatFunc K) c.1) := rfl
    · right
      let _ := vResHom.toAlgebra
      let _ := wResHom.toAlgebra
      let _ := (wResHom.comp (resHom wK)).toAlgebra
      let _ := wK.resAlgebra
      let _ := wL.resAlgebra
      have htrL : @Transcendental vK.ResidueField wL.ResidueField _ _
          (wResHom.comp (resHom wK)).toAlgebra (wResHom r) := by
        intro halg_r
        obtain ⟨p, hp0, hpa⟩ := halg_r
        refine htr ⟨p, hp0, ?_⟩
        apply wResHom.injective
        rw [_root_.map_zero, ← hpa, Polynomial.aeval_def, Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, _root_.map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.map_mul, _root_.map_pow]
        congr 1
        rw [RingHom.algebraMap_toAlgebra, resAlgebra_algebraMap, RingHom.comp_apply]
      have : IsScalarTower vK.ResidueField vL.ResidueField wL.ResidueField :=
        IsScalarTower.of_algebraMap_eq fun z ↦ by
          rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
            resAlgebra_algebraMap]
          exact DFunLike.congr_fun hcomp_res z
      refine ⟨wResHom r, ?_⟩
      exact (@Algebra.IsAlgebraic.transcendental_iff vK.ResidueField vL.ResidueField wL.ResidueField
        _ _ _ vResHom.toAlgebra (wResHom.comp (resHom wK)).toAlgebra wL.resAlgebra
        ‹IsScalarTower vK.ResidueField vL.ResidueField wL.ResidueField› _ _ (wResHom r)
        halg_vRes).mp htrL

end BaseFieldAlgebraic

section Kuhlmann

variable {K : Type u₁} {Γ : Type u₂} [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Every monomial valuation `monomialRatFunc v a γ` on `RatFunc K` is valuation
transcendental over `K`. -/
theorem isValuationTranscendental_monomialRatFunc (v : AddValuation K (WithTop Γ))
    (a : K) (γ : Γ) : (monomialRatFunc v a γ).IsValuationTranscendental := by
  classical
  let w := monomialRatFunc v a γ
  rw [isValuationTranscendental_iff_ratFunc]
  by_cases htor : ∃ n : ℕ, 0 < n ∧ ∃ c : K, n • (γ : WithTop Γ) = v c
  · right
    obtain ⟨n, hn, c, hc⟩ := htor
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, v.map_zero, ← WithTop.coe_nsmul] at hc
      exact WithTop.coe_ne_top hc
    let z : RatFunc K := RatFunc.C c⁻¹ * (RatFunc.X - RatFunc.C a) ^ n
    have hwz : w z = 0 := by
      have h0 : w (RatFunc.C c⁻¹) + w (RatFunc.C c) = 0 := by
        rw [monomialRatFunc_C, monomialRatFunc_C, ← v.map_mul, inv_mul_cancel₀ hc0, v.map_one]
      rw [w.map_mul, w.map_pow, monomialRatFunc_C, monomialRatFunc_X_sub_C, hc]
      have hvc_fin : v c ≠ ⊤ := v.ne_top_iff.mpr hc0
      have hvcinv_fin : v c⁻¹ ≠ ⊤ := v.ne_top_iff.mpr (inv_ne_zero hc0)
      obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp hvc_fin
      obtain ⟨α', hα'⟩ := WithTop.ne_top_iff_exists.mp hvcinv_fin
      rw [monomialRatFunc_C, monomialRatFunc_C, ← hα', ← hα, ← WithTop.coe_add,
        ← WithTop.coe_zero, WithTop.coe_inj] at h0
      rw [← hα', ← hα, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj]
      exact h0
    have hzmem : z ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr hwz.ge
    let _ := w.resAlgebra
    refine ⟨IsLocalRing.residue w.valuationSubring ⟨z, hzmem⟩, fun halg ↦ ?_⟩
    obtain ⟨P, hP0, hPa⟩ := halg
    let v' := w.comap (algebraMap K (RatFunc K))
    have hv'_eq : v' = v := comap_monomialRatFunc_algebraMap v a γ
    have hlift : ∀ i : ℕ, ∃ cᵢ : v'.valuationSubring,
        IsLocalRing.residue v'.valuationSubring cᵢ = P.coeff i ∧
          (P.coeff i = 0 → cᵢ = 0) := fun i ↦ by
      by_cases hi : P.coeff i = 0
      · exact ⟨0, by rw [hi, _root_.map_zero], fun _ ↦ rfl⟩
      · obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective (P.coeff i)
        exact ⟨u, hu, fun h0 ↦ absurd h0 hi⟩
    choose cOf hcOf_res hcOf_zero using hlift
    let f : K[X] := ∑ i ∈ P.support,
      Polynomial.C ((cOf i).1 * (c⁻¹) ^ i) * (Polynomial.X - Polynomial.C a) ^ (n * i)
    have hf_comp : f.comp (Polynomial.X + Polynomial.C a) = ∑ i ∈ P.support,
        Polynomial.C ((cOf i).1 * (c⁻¹) ^ i) * Polynomial.X ^ (n * i) := by
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      ring
    obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hP0
    have hres_nz : IsLocalRing.residue v'.valuationSubring (cOf i₀) ≠ 0 := by
      rw [hcOf_res i₀]
      exact Polynomial.mem_support_iff.mp hi₀
    have hv_ci0 : v (cOf i₀).1 = 0 := by
      rw [← hv'_eq]
      exact (v'.residue_ne_zero_iff (cOf i₀)).mp hres_nz
    have hlin_le : linearExtension v a (γ : WithTop Γ) f ≤ 0 := by
      rw [linearExtension_eq_inf_coeff]
      have hcoeff_val : (f.comp (Polynomial.X + Polynomial.C a)).coeff (n * i₀) =
          (cOf i₀).1 * (c⁻¹) ^ i₀ := by
        rw [hf_comp, ← Polynomial.lcoeff_apply, _root_.map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single_of_mem i₀ hi₀]
        · simp
        · intro i _ hne
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (Nat.mul_left_cancel hn heq).symm hne
      have hcoeff_ne : (f.comp (Polynomial.X + Polynomial.C a)).coeff (n * i₀) ≠ 0 := by
        rw [hcoeff_val]
        refine mul_ne_zero (fun h0 ↦ hres_nz ?_) (pow_ne_zero i₀ (inv_ne_zero hc0))
        have h0' : cOf i₀ = 0 := Subtype.ext h0
        rw [h0', _root_.map_zero]
      have hdeg_le : n * i₀ ≤ f.natDegree := by
        have hnd : (f.comp (Polynomial.X + Polynomial.C a)).natDegree = f.natDegree := by
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        rw [← hnd]
        exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne
      refine le_trans (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg_le))) ?_
      rw [hcoeff_val, v.map_mul, v.map_pow, hv_ci0, zero_add, mul_comm n i₀, mul_nsmul',
        ← nsmul_add, hc, ← v.map_mul, inv_mul_cancel₀ hc0, v.map_one, nsmul_zero]
    have hf_sub : algebraMap K[X] (RatFunc K) f =
        ∑ i ∈ P.support, (resSubringHom w (cOf i) : RatFunc K) * z ^ i := by
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [_root_.map_mul, _root_.map_pow, _root_.map_sub, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      rw [resSubringHom_coe]
      change RatFunc.C (cOf i).1 * (RatFunc.C c⁻¹) ^ i * (RatFunc.X - RatFunc.C a) ^ (n * i) =
        RatFunc.C (cOf i).1 * (RatFunc.C c⁻¹ * (RatFunc.X - RatFunc.C a) ^ n) ^ i
      rw [mul_pow, ← pow_mul, mul_comm n i]
      ring
    let u_sub : w.valuationSubring :=
      ∑ i ∈ P.support, resSubringHom w (cOf i) * ⟨z, hzmem⟩ ^ i
    have hu_val : (u_sub : RatFunc K) = algebraMap K[X] (RatFunc K) f := by
      rw [hf_sub]
      change w.valuationSubring.subtype u_sub = _
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.map_mul, _root_.map_pow]
      rfl
    have hres0 : IsLocalRing.residue w.valuationSubring u_sub = 0 := by
      have hres_eq : IsLocalRing.residue w.valuationSubring u_sub =
          Polynomial.aeval (IsLocalRing.residue w.valuationSubring ⟨z, hzmem⟩) P := by
        simp only [u_sub, _root_.map_sum, _root_.map_mul, _root_.map_pow]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        symm
        calc ∑ i ∈ Finset.range (P.natDegree + 1),
              (algebraMap v'.ResidueField w.ResidueField) (P.coeff i) *
                (IsLocalRing.residue w.valuationSubring ⟨z, hzmem⟩) ^ i
            = ∑ i ∈ P.support, (algebraMap v'.ResidueField w.ResidueField) (P.coeff i) *
                (IsLocalRing.residue w.valuationSubring ⟨z, hzmem⟩) ^ i :=
              (Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
                (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hi)))
                fun i _ hni ↦ by
                  rw [Polynomial.notMem_support_iff.mp hni, _root_.map_zero, zero_mul]).symm
          _ = ∑ i ∈ P.support, IsLocalRing.residue w.valuationSubring (resSubringHom w (cOf i)) *
                IsLocalRing.residue w.valuationSubring ⟨z, hzmem⟩ ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1
              rw [resAlgebra_algebraMap, ← hcOf_res i, resHom_residue]
      rw [hres_eq, hPa]
    have hw_pos : 0 < w (algebraMap K[X] (RatFunc K) f) := by
      rw [← hu_val, ← w.residue_eq_zero_iff]
      exact hres0
    have hw_eq : w (algebraMap K[X] (RatFunc K) f) = linearExtension v a (γ : WithTop Γ) f :=
      monomialRatFunc_algebraMap v a γ f
    exact not_le_of_gt hw_pos (hw_eq ▸ hlin_le)
  · left
    push Not at htor
    refine ⟨RatFunc.X - RatFunc.C a, ?_, fun n hn ⟨c, hc⟩ ↦ ?_⟩
    · rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← _root_.map_sub]
      exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
        (Polynomial.X_sub_C_ne_zero a)
    · rw [monomialRatFunc_X_sub_C, RatFunc.algebraMap_eq_C, monomialRatFunc_C] at hc
      exact htor n hn c hc

private lemma exists_ratFunc_unit_of_no_max_ball
    (w : AddValuation (RatFunc K) (WithTop Γ))
    (hnomax : ∀ a : K, ∃ b : K, w (RatFunc.X - RatFunc.C a) < w (RatFunc.X - RatFunc.C b))
    (m : Multiset K) :
    ∃ d : K, d ≠ 0 ∧
      w ((m.map fun z ↦ RatFunc.X - RatFunc.C z).prod / RatFunc.C d) = 0 ∧
      ∀ h : (m.map fun z ↦ RatFunc.X - RatFunc.C z).prod / RatFunc.C d ∈ w.valuationSubring,
        IsLocalRing.residue w.valuationSubring ⟨_, h⟩ = 1 := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, by simp, fun h ↦ ?_⟩
    have h1 : (⟨(Multiset.map (fun z ↦ RatFunc.X - RatFunc.C z) 0).prod / RatFunc.C (1 : K), h⟩ :
        w.valuationSubring) = 1 := Subtype.ext (by simp)
    rw [h1, _root_.map_one]
  | @cons z s ih =>
    obtain ⟨ds, hds0, hwds, hres_s⟩ := ih
    obtain ⟨b, hb⟩ := hnomax z
    have hdz0 : b - z ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0] at hb
      exact lt_irrefl _ hb
    have hCd0 : (RatFunc.C (b - z) : RatFunc K) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective (RatFunc.C : K →+* RatFunc K))).mpr hdz0
    have hdec : (RatFunc.X - RatFunc.C z) / RatFunc.C (b - z) =
        1 + (RatFunc.X - RatFunc.C b) / RatFunc.C (b - z) := by
      field_simp [hCd0]
      rw [_root_.map_sub (RatFunc.C : K →+* RatFunc K)]
      ring
    have hxb_pos : 0 < w ((RatFunc.X - RatFunc.C b) / RatFunc.C (b - z)) := by
      have hlt_b : w (RatFunc.C (b - z)) < w (RatFunc.X - RatFunc.C b) := by
        have heq : RatFunc.X - RatFunc.C z = (RatFunc.X - RatFunc.C b) + RatFunc.C (b - z) := by
          rw [_root_.map_sub (RatFunc.C : K →+* RatFunc K)]; ring
        have hle : min (w (RatFunc.X - RatFunc.C b)) (w (RatFunc.C (b - z))) ≤
            w (RatFunc.X - RatFunc.C z) := heq ▸ w.map_add _ _
        by_contra hnot
        rw [not_lt] at hnot
        have heq_lt : w (RatFunc.X - RatFunc.C b) = w (RatFunc.X - RatFunc.C z) := by
          rcases eq_or_lt_of_le hnot with h1 | h1
          · rw [← h1] at hle
            exact absurd hle (not_le_of_gt (by simpa using hb))
          · exact (heq ▸ w.map_add_eq_of_lt_left h1).symm
        exact hb.ne heq_lt.symm
      have hfin : w (RatFunc.C (b - z)) ≠ ⊤ := w.ne_top_iff.mpr hCd0
      obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hdiv : w ((RatFunc.X - RatFunc.C b) / RatFunc.C (b - z)) + w (RatFunc.C (b - z)) =
          w (RatFunc.X - RatFunc.C b) := by
        rw [← w.map_mul, div_mul_cancel₀ _ hCd0]
      rw [← hα] at hlt_b hdiv
      cases hw' : w ((RatFunc.X - RatFunc.C b) / RatFunc.C (b - z)) with
      | top => simp
      | coe β =>
        rw [hw', ← WithTop.coe_add] at hdiv
        rw [← hdiv, WithTop.coe_lt_coe] at hlt_b
        rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
        exact (add_lt_add_iff_right α).mp (by simpa [zero_add] using hlt_b)
    have hxz_val : w ((RatFunc.X - RatFunc.C z) / RatFunc.C (b - z)) = 0 := by
      rw [hdec, w.map_add_eq_of_lt_left (by simpa using hxb_pos), w.map_one]
    have hxz_mem : (RatFunc.X - RatFunc.C z) / RatFunc.C (b - z) ∈ w.valuationSubring :=
      (w.mem_valuationSubring_iff).mpr hxz_val.ge
    have hxb_mem : (RatFunc.X - RatFunc.C b) / RatFunc.C (b - z) ∈ w.valuationSubring :=
      (w.mem_valuationSubring_iff).mpr hxb_pos.le
    have hxz_res : IsLocalRing.residue w.valuationSubring ⟨_, hxz_mem⟩ = 1 := by
      have hsub_eq : (⟨(RatFunc.X - RatFunc.C z) / RatFunc.C (b - z), hxz_mem⟩ :
          w.valuationSubring) = 1 + ⟨_, hxb_mem⟩ := Subtype.ext hdec
      rw [hsub_eq, _root_.map_add, _root_.map_one, (w.residue_eq_zero_iff _).mpr hxb_pos, add_zero]
    refine ⟨(b - z) * ds, mul_ne_zero hdz0 hds0, ?_, fun h ↦ ?_⟩
    · have hprod : ((z ::ₘ s).map fun x ↦ RatFunc.X - RatFunc.C x).prod /
          RatFunc.C ((b - z) * ds) =
          ((RatFunc.X - RatFunc.C z) / RatFunc.C (b - z)) *
            ((s.map fun x ↦ RatFunc.X - RatFunc.C x).prod / RatFunc.C ds) := by
        rw [Multiset.map_cons, Multiset.prod_cons, _root_.map_mul (RatFunc.C : K →+* RatFunc K)]
        ring
      rw [hprod, w.map_mul, hxz_val, hwds, zero_add]
    · have hs_mem : (s.map fun x ↦ RatFunc.X - RatFunc.C x).prod / RatFunc.C ds ∈
          w.valuationSubring := (w.mem_valuationSubring_iff).mpr hwds.ge
      have hprod_sub : (⟨((z ::ₘ s).map fun x ↦ RatFunc.X - RatFunc.C x).prod /
          RatFunc.C ((b - z) * ds), h⟩ : w.valuationSubring) =
          ⟨_, hxz_mem⟩ * ⟨_, hs_mem⟩ := by
        apply Subtype.ext
        change ((z ::ₘ s).map fun x ↦ RatFunc.X - RatFunc.C x).prod / RatFunc.C ((b - z) * ds) = _
        rw [Multiset.map_cons, Multiset.prod_cons, _root_.map_mul (RatFunc.C : K →+* RatFunc K)]
        change _ = ((RatFunc.X - RatFunc.C z) / RatFunc.C (b - z)) *
          ((s.map fun x ↦ RatFunc.X - RatFunc.C x).prod / RatFunc.C ds)
        ring
      rw [hprod_sub, _root_.map_mul, hxz_res, hres_s hs_mem, mul_one]

private lemma factor_ratFunc_unit_of_no_max_ball [IsAlgClosed K]
    (w : AddValuation (RatFunc K) (WithTop Γ))
    (hnomax : ∀ a : K, ∃ b : K, w (RatFunc.X - RatFunc.C a) < w (RatFunc.X - RatFunc.C b))
    {u : RatFunc K} (hu0 : u ≠ 0) :
    ∃ (c : K) (e : RatFunc K) (he : e ∈ w.valuationSubring),
      c ≠ 0 ∧ u = RatFunc.C c * e ∧ w e = 0 ∧
        IsLocalRing.residue w.valuationSubring ⟨e, he⟩ = 1 := by
  obtain ⟨dn, hdn0, hwn, hres_n⟩ := exists_ratFunc_unit_of_no_max_ball w hnomax u.num.roots
  obtain ⟨dd, hdd0, hwd, hres_d⟩ := exists_ratFunc_unit_of_no_max_ball w hnomax u.denom.roots
  let c : K := u.num.leadingCoeff * dn / (u.denom.leadingCoeff * dd)
  let en := (u.num.roots.map fun z ↦ RatFunc.X - RatFunc.C z).prod / RatFunc.C dn
  let ed := (u.denom.roots.map fun z ↦ RatFunc.X - RatFunc.C z).prod / RatFunc.C dd
  have hwd' : w ed = 0 := hwd
  have hwn' : w en = 0 := hwn
  have hc0 : c ≠ 0 := by
    have hun0 : u.num ≠ 0 := RatFunc.num_ne_zero hu0
    exact div_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hun0) hdn0)
      (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr u.denom_ne_zero) hdd0)
  have hed0 : ed ≠ 0 := fun h0 ↦ by
    rw [h0, w.map_zero] at hwd'
    exact WithTop.top_ne_zero hwd'
  have hed_inv_val : w ed⁻¹ = 0 := by
    have hm : w ed + w ed⁻¹ = 0 := by rw [← w.map_mul, mul_inv_cancel₀ hed0, w.map_one]
    rw [hwd', zero_add] at hm
    exact hm
  have he_val : w (en / ed) = 0 := by
    rw [div_eq_mul_inv, w.map_mul, hwn', hed_inv_val, add_zero]
  have hu_fac : u = RatFunc.C c * (en / ed) := by
    have hnum_eq : algebraMap K[X] (RatFunc K) u.num =
        RatFunc.C u.num.leadingCoeff *
          (u.num.roots.map fun z ↦ RatFunc.X - RatFunc.C z).prod := by
      conv_lhs => rw [(IsAlgClosed.splits u.num).eq_prod_roots]
      rw [_root_.map_mul, RatFunc.algebraMap_C, _root_.map_multiset_prod, Multiset.map_map]
      congr 1; simp [Function.comp_def]
    have hden_eq : algebraMap K[X] (RatFunc K) u.denom =
        RatFunc.C u.denom.leadingCoeff *
          (u.denom.roots.map fun z ↦ RatFunc.X - RatFunc.C z).prod := by
      conv_lhs => rw [(IsAlgClosed.splits u.denom).eq_prod_roots]
      rw [_root_.map_mul, RatFunc.algebraMap_C, _root_.map_multiset_prod, Multiset.map_map]
      congr 1; simp [Function.comp_def]
    have hCdn : (RatFunc.C dn : RatFunc K) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective (RatFunc.C : K →+* RatFunc K))).mpr hdn0
    have hCdd : (RatFunc.C dd : RatFunc K) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective (RatFunc.C : K →+* RatFunc K))).mpr hdd0
    have hCdl : (RatFunc.C u.denom.leadingCoeff : RatFunc K) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective (RatFunc.C : K →+* RatFunc K))).mpr
        (Polynomial.leadingCoeff_ne_zero.mpr u.denom_ne_zero)
    have hCden_prod :
        (u.denom.roots.map fun z ↦ RatFunc.X - RatFunc.C z).prod ≠ (0 : RatFunc K) := by
      have h0 : algebraMap K[X] (RatFunc K) u.denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr u.denom_ne_zero
      rw [hden_eq] at h0
      exact right_ne_zero_of_mul h0
    conv_lhs => rw [← RatFunc.num_div_denom u]
    rw [hnum_eq, hden_eq]
    simp only [c, en, ed, _root_.map_div₀, _root_.map_mul]
    field_simp [hCdn, hCdd, hCdl, hCden_prod]
  have hen_mem : en ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr hwn'.ge
  have hed_mem : ed ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr hwd'.ge
  have hed_inv_mem : ed⁻¹ ∈ w.valuationSubring :=
    (w.mem_valuationSubring_iff).mpr hed_inv_val.ge
  have he_mem : en / ed ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr he_val.ge
  have he_res : IsLocalRing.residue w.valuationSubring ⟨en / ed, he_mem⟩ = 1 := by
    have hprod_sub : (⟨en / ed, he_mem⟩ : w.valuationSubring) =
        ⟨en, hen_mem⟩ * ⟨ed⁻¹, hed_inv_mem⟩ := Subtype.ext (div_eq_mul_inv en ed)
    have hed_inv_res : IsLocalRing.residue w.valuationSubring ⟨ed⁻¹, hed_inv_mem⟩ = 1 := by
      have h1 : (⟨ed, hed_mem⟩ : w.valuationSubring) * ⟨ed⁻¹, hed_inv_mem⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ hed0)
      have hres1 := congrArg (IsLocalRing.residue w.valuationSubring) h1
      rw [_root_.map_mul, _root_.map_one, hres_d hed_mem, one_mul] at hres1
      exact hres1
    rw [hprod_sub, _root_.map_mul, hres_n hen_mem, hed_inv_res, mul_one]
  exact ⟨c, en / ed, he_mem, hc0, hu_fac, he_val, he_res⟩

/-- **Kuhlmann (2004), Theorem 3.11**: Over an algebraically closed field `K`, an additive
valuation `w` on `RatFunc K` is valuation transcendental over `K` if and only if it is a monomial
valuation `monomialRatFunc (w.comap (algebraMap K (RatFunc K))) a γ` for some `a : K` and
`γ : Γ`. -/
theorem isValuationTranscendental_iff_exists_monomialRatFunc [IsAlgClosed K]
    (w : AddValuation (RatFunc K) (WithTop Γ)) :
    w.IsValuationTranscendental ↔
      ∃ (a : K) (γ : Γ), w = monomialRatFunc (w.comap (algebraMap K (RatFunc K))) a γ := by
  constructor
  · intro hw
    have hex_max : ∃ a : K, ∀ z : K,
        w (RatFunc.X - RatFunc.C z) ≤ w (RatFunc.X - RatFunc.C a) := by
      by_contra hnone
      push Not at hnone
      rw [isValuationTranscendental_iff_ratFunc] at hw
      rcases hw with ⟨u, hu0, htors⟩ | ⟨r, htr⟩
      · obtain ⟨c, e, _, _, hu_fac, hwe, _⟩ :=
          factor_ratFunc_unit_of_no_max_ball w hnone hu0
        have hw_u : w u = w (algebraMap K (RatFunc K) c) := by
          rw [hu_fac, w.map_mul, hwe, add_zero, RatFunc.algebraMap_eq_C]
        exact htors 1 Nat.one_pos ⟨c, by simpa using hw_u⟩
      · obtain ⟨⟨u, hu⟩, rfl⟩ := IsLocalRing.residue_surjective r
        let _ := w.resAlgebra
        by_cases hu0 : u = 0
        · have hz : (⟨u, hu⟩ : w.valuationSubring) = 0 := Subtype.ext hu0
          rw [hz, _root_.map_zero] at htr
          exact htr isAlgebraic_zero
        · obtain ⟨c, e, he_mem, _, hu_fac, hwe, he_res⟩ :=
            factor_ratFunc_unit_of_no_max_ball w hnone hu0
          have hc_mem : c ∈ (w.comap (algebraMap K (RatFunc K))).valuationSubring := by
            rw [mem_valuationSubring_iff, comap_apply, RatFunc.algebraMap_eq_C]
            have hwu : w u = w (RatFunc.C c) := by
              rw [hu_fac, w.map_mul, hwe, add_zero]
            rw [← hwu]
            exact (w.mem_valuationSubring_iff).mp hu
          have hu_res : IsLocalRing.residue w.valuationSubring ⟨u, hu⟩ =
              algebraMap (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField
                (IsLocalRing.residue _ ⟨c, hc_mem⟩) := by
            have hsub : (⟨u, hu⟩ : w.valuationSubring) =
                resSubringHom w ⟨c, hc_mem⟩ * ⟨e, he_mem⟩ := by
              apply Subtype.ext
              rw [MulMemClass.coe_mul, resSubringHom_coe]
              change u = algebraMap K (RatFunc K) c * e
              rw [RatFunc.algebraMap_eq_C]
              exact hu_fac
            rw [hsub, _root_.map_mul, he_res, mul_one, resAlgebra_algebraMap, ← resHom_residue]
          rw [hu_res] at htr
          exact htr (isAlgebraic_algebraMap _)
    obtain ⟨a, ha⟩ := hex_max
    have hXa0 : RatFunc.X - RatFunc.C a ≠ (0 : RatFunc K) := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← _root_.map_sub]
      exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
        (Polynomial.X_sub_C_ne_zero a)
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hXa0)
    refine ⟨a, γ, ?_⟩
    let v := w.comap (algebraMap K (RatFunc K))
    have hlin : ∀ z : K, w (RatFunc.X - RatFunc.C z) =
        monomialRatFunc v a γ (RatFunc.X - RatFunc.C z) := fun z ↦ by
      rw [monomialRatFunc_X_sub_C_eq_min]
      have hdec : RatFunc.X - RatFunc.C z = (RatFunc.X - RatFunc.C a) + RatFunc.C (a - z) := by
        rw [_root_.map_sub (RatFunc.C : K →+* RatFunc K)]; ring
      have hwa : w (RatFunc.X - RatFunc.C a) = (γ : WithTop Γ) := hγ.symm
      have hwc : w (RatFunc.C (a - z)) = v (a - z) := by
        rw [← RatFunc.algebraMap_eq_C]; rfl
      rcases lt_trichotomy (γ : WithTop Γ) (v (a - z)) with hlt | heq | hgt
      · rw [hdec, w.map_add_eq_of_lt_left (by rw [hwa, hwc]; exact hlt), hwa, min_eq_left hlt.le]
      · refine le_antisymm ?_ ?_
        · rw [min_eq_left heq.le, ← hwa]; exact ha z
        · rw [hdec, min_eq_left heq.le, ← hwa]
          calc w (RatFunc.X - RatFunc.C a)
              = min (w (RatFunc.X - RatFunc.C a)) (w (RatFunc.C (a - z))) := by
                  rw [hwa, hwc, ← heq, min_self]
            _ ≤ w ((RatFunc.X - RatFunc.C a) + RatFunc.C (a - z)) := w.map_add _ _
      · rw [hdec, w.map_add_eq_of_lt_right (by rw [hwa, hwc]; exact hgt), hwc, min_eq_right hgt.le]
    have hpoly : ∀ f : K[X], w (algebraMap K[X] (RatFunc K) f) =
        monomialRatFunc v a γ (algebraMap K[X] (RatFunc K) f) := fun f ↦ by
      conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
      conv_rhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
      rw [(algebraMap K[X] (RatFunc K)).map_mul, w.map_mul, (monomialRatFunc v a γ).map_mul,
        RatFunc.algebraMap_C, monomialRatFunc_C]
      have hC : w (RatFunc.C f.leadingCoeff) = v f.leadingCoeff := by
        rw [← RatFunc.algebraMap_eq_C]; rfl
      rw [hC]
      congr 1
      rw [_root_.map_multiset_prod, Multiset.map_map]
      clear hC
      induction f.roots using Multiset.induction_on with
      | empty => simp
      | cons z s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, w.map_mul, (monomialRatFunc v a γ).map_mul,
          Function.comp_apply, _root_.map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
          hlin z, ih]
    ext x
    rw [← RatFunc.num_div_denom x, w.map_div, (monomialRatFunc v a γ).map_div,
      hpoly x.num, hpoly x.denom]
  · rintro ⟨a, γ, hw⟩
    rw [hw]
    exact isValuationTranscendental_monomialRatFunc _ a γ

end Kuhlmann

section Witnesses

/-- For the trivial `ℤ`-valued additive valuation `v` on `ℚ`, both `monomialRatFunc v 0 1` and
`monomialRatFunc v 0 0` are valuation transcendental, and no positive integer multiple of
`monomialRatFunc v 0 1 RatFunc.X` lies in the value group of `ℚ`. -/
theorem ratFunc_abhyankar_witnesses :
    let v : AddValuation ℚ (WithTop ℤ) :=
      AddValuation.of (fun x : ℚ ↦ if x = 0 then (⊤ : WithTop ℤ) else (0 : WithTop ℤ))
        (by simp) (by simp) (fun x y ↦ by
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;>
            simp [hx, hy, hxy])
        (fun x y ↦ by
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, mul_eq_zero])
    (monomialRatFunc v 0 (1 : ℤ)).IsValuationTranscendental ∧
    (monomialRatFunc v 0 (0 : ℤ)).IsValuationTranscendental ∧
    (∀ n : ℕ, 0 < n → ¬ ∃ c : ℚ,
      n • monomialRatFunc v 0 (1 : ℤ) (RatFunc.X : RatFunc ℚ) =
        monomialRatFunc v 0 (1 : ℤ) (RatFunc.C c)) := by
  intro v
  refine ⟨isValuationTranscendental_monomialRatFunc v 0 1,
    isValuationTranscendental_monomialRatFunc v 0 0, fun n hn ⟨c, hc⟩ ↦ ?_⟩
  have hX : (RatFunc.X : RatFunc ℚ) = RatFunc.X - RatFunc.C 0 := by simp
  rw [hX, monomialRatFunc_X_sub_C, monomialRatFunc_C] at hc
  by_cases hc0 : c = 0
  · rw [hc0, v.map_zero] at hc
    change n • (1 : WithTop ℤ) = ⊤ at hc
    rw [← WithTop.coe_one, ← WithTop.coe_nsmul] at hc
    exact WithTop.coe_ne_top hc
  · have hvc0 : v c = (0 : WithTop ℤ) := by simp [v, hc0]
    rw [hvc0] at hc
    change n • ((1 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) at hc
    rw [← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul, mul_one] at hc
    omega

end Witnesses

end AddValuation
