module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LaurentSeries
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Free
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Hasse Invariant Criterion and Supersingular Legendre Curves

Over a field `K` of prime characteristic `p`, this module establishes:
1. **Hasse invariant criterion**: an elliptic curve `W` over `K` is supersingular if and only if
   `PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential = 0`.
2. **Legendre Hasse polynomial**: for the Legendre curve `E_λ = TauCeti.freyCurve 1 (-λ)`
   (`y² = x(x - 1)(x - λ)`) in odd prime characteristic `p`, the `(p - 1)`-th coefficient of its
   formal invariant differential equals `H_p(λ) = (-1)^m ∑_{i=0}^m C(m, i)^2 λ^i`
   (`m = (p - 1) / 2`), which has degree `m ≥ 1` and does not vanish at `0` or `1`.
3. **Existence & classification of supersingular Legendre models**: over an algebraically closed
   field `k` of odd prime characteristic `p`, a supersingular Legendre curve exists and every
   supersingular curve over `k` is isomorphic via a `VariableChange k` to `freyCurve 1 (-λ)` for
   a root `λ` of `H_p`.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Isogeny
open scoped PowerSeries LaurentSeries

namespace AlgebraicGeometry.SupersingularK3

/-! ### 1. Hasse Invariant Criterion for Supersingularity -/

section HasseCriterion

variable {K : Type*} [Field K]

/-- Coercion of a scalar `c : K` through `K⟦X⟧` into `K⸨X⸩` agrees with `algebraMap K K⸨X⸩`. -/
private theorem ofPowerSeries_algebraMap (c : K) :
    ((algebraMap K K⟦X⟧ c : K⟦X⟧) : K⸨X⸩) = algebraMap K K⸨X⸩ c := by
  rw [← LaurentSeries.coe_algebraMap, ← IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩]

/-- Coercion of `c • f` from `K⟦X⟧` to `K⸨X⸩` equals `algebraMap K K⸨X⸩ c * f`. -/
private theorem ofPowerSeries_smul (c : K) (f : K⟦X⟧) :
    ((c • f : K⟦X⟧) : K⸨X⸩) = algebraMap K K⸨X⸩ c * (f : K⸨X⸩) := by
  rw [Algebra.smul_def, PowerSeries.coe_mul, ofPowerSeries_algebraMap]

/-- Coefficient of `algebraMap K K⸨X⸩ c * s` in `K⸨X⸩`. -/
private theorem coeff_algebraMap_mul (c : K) (s : K⸨X⸩) (n : ℤ) :
    (algebraMap K K⸨X⸩ c * s).coeff n = c * s.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]

/-- Substituting a series with zero constant coefficient preserves `PowerSeries.constantCoeff`. -/
private theorem constantCoeff_subst_zero {a f : K⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst a f) = PowerSeries.constantCoeff f := by
  rw [PowerSeries.constantCoeff_eq]
  exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha f

/-- Coercion from `K⟦X⟧` to `K⸨X⸩` commutes with `wEquationRHS`. -/
private theorem ofPowerSeries_wEquationRHS (W : WeierstrassCurve K) (q v : K⟦X⟧) :
    ((wEquationRHS W q v : K⟦X⟧) : K⸨X⸩) = wEquationRHS W (q : K⸨X⸩) (v : K⸨X⸩) := by
  simp only [wEquationRHS_def, map_add, map_mul, map_pow, ofPowerSeries_algebraMap]

/-- The Laurent expansion of `genericY` equals `-w⁻¹`. -/
private theorem functionFieldLaurentExpansion_genericY_eq_neg_inv_formalW
    (W : WeierstrassCurve K) :
    W.functionFieldLaurentExpansion W.toAffine.genericY = -((W.formalW : K⸨X⸩))⁻¹ := by
  have h := W.functionFieldLaurentExpansion_neg_inv_genericY
  rw [map_neg, map_inv₀] at h
  have h1 : (W.functionFieldLaurentExpansion W.toAffine.genericY)⁻¹ = -(W.formalW : K⸨X⸩) :=
    neg_eq_iff_eq_neg.mp h
  rw [← inv_inv (W.functionFieldLaurentExpansion W.toAffine.genericY), h1, inv_neg]

/-- The Laurent expansion of `genericX` equals `X / w`. -/
private theorem functionFieldLaurentExpansion_genericX_eq_X_div_formalW
    (W : WeierstrassCurve K) :
    W.functionFieldLaurentExpansion W.toAffine.genericX =
      ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) / (W.formalW : K⸨X⸩) := by
  have h := W.functionFieldLaurentExpansion_neg_genericX_div_genericY
  rw [map_div₀, map_neg, functionFieldLaurentExpansion_genericY_eq_neg_inv_formalW, neg_div_neg_eq,
    div_inv_eq_mul] at h
  have hw0 : (W.formalW : K⸨X⸩) ≠ 0 := by
    rw [← W.functionFieldLaurentExpansion_neg_inv_genericY]
    exact (map_ne_zero _).mpr (neg_ne_zero.mpr (inv_ne_zero W.toAffine.genericY_ne_zero))
  exact (eq_div_iff hw0).mpr h

/-- The image of `X ∈ K⟦X⟧` in the `X`-adic completion ring `O_u` lies in the maximal ideal
`m_u`. -/
private theorem algebraMap_X_mem_maximalIdeal_adicCompletionIntegers :
    let u := PowerSeries.idealX K
    let O_u := u.adicCompletionIntegers K⸨X⸩
    algebraMap K⟦X⟧ O_u PowerSeries.X ∈ IsLocalRing.maximalIdeal O_u := by
  intro u O_u
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  have hval1 : Valued.v ((algebraMap K⟦X⟧ O_u PowerSeries.X : O_u) : u.adicCompletion K⸨X⸩) = 1 :=
    (Valuation.integer.integers
      (Valued.v : Valuation (u.adicCompletion K⸨X⸩) (WithZero (Multiplicative ℤ))))
      |>.isUnit_iff_valuation_eq_one.mp hunit
  have hvalX : Valued.v ((algebraMap K⟦X⟧ O_u PowerSeries.X : O_u) : u.adicCompletion K⸨X⸩) =
      WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hval :=
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K⸨X⸩) u
        (PowerSeries.X : K⟦X⟧)
    exact hval.trans PowerSeries.intValuation_X
  rw [hvalX] at hval1
  exact absurd hval1 (by decide)

/-- Evaluating `f.map (ι.comp PowerSeries.C)` at `ι X` in the `X`-adic completion `O_u` of `K⟦X⟧`
agrees with `ι f`. -/
private theorem powerSeries_eval₂_map_algebraMap_X_eq (f : K⟦X⟧) :
    let u := PowerSeries.idealX K
    let O_u := u.adicCompletionIntegers K⸨X⸩
    let ι : K⟦X⟧ →+* O_u := algebraMap K⟦X⟧ O_u
    PowerSeries.eval₂ (RingHom.id O_u) (ι PowerSeries.X) (f.map (ι.comp PowerSeries.C)) = ι f := by
  intro u O_u ι
  set m_u : Ideal O_u := IsLocalRing.maximalIdeal O_u
  have hAdic : IsAdic m_u := u.isAdic_maximalIdeal_adicCompletionIntegers (K := K⸨X⸩)
  let _ : IsLinearTopology O_u O_u := hAdic ▸ Ideal.isLinearTopology m_u
  have hXmem : ι PowerSeries.X ∈ m_u :=
    algebraMap_X_mem_maximalIdeal_adicCompletionIntegers (K := K)
  have hhas : PowerSeries.HasEval (ι PowerSeries.X) :=
    hAdic.isTopologicallyNilpotent_of_mem hXmem
  set ev : PowerSeries O_u →ₐ[O_u] O_u := PowerSeries.aeval (R := O_u) hhas
  have hev_eq : ∀ g : PowerSeries O_u,
      PowerSeries.eval₂ (RingHom.id O_u) (ι PowerSeries.X) g = ev g := fun g ↦ by
    change PowerSeries.eval₂ (RingHom.id O_u) (ι PowerSeries.X) g =
      PowerSeries.aeval (R := O_u) hhas g
    rw [PowerSeries.coe_aeval, Algebra.algebraMap_self]
  rw [hev_eq]
  -- Show equality via `m_u`-adic Hausdorffness: difference lies in every `m_u ^ n`.
  suffices hdiff : ∀ n : ℕ, ev (f.map (ι.comp PowerSeries.C)) - ι f ∈ m_u ^ n by
    have hlim : Filter.Tendsto (fun _ : ℕ ↦ ev (f.map (ι.comp PowerSeries.C)) - ι f)
        Filter.atTop (nhds 0) := by
      rw [hAdic.hasBasis_nhds_zero.tendsto_right_iff]
      intro n _
      exact Filter.Eventually.of_forall fun _ ↦ hdiff n
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
  intro n
  have hdvd : PowerSeries.X ^ n ∣ f - (f.trunc n : K⟦X⟧) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hd, sub_self]
  obtain ⟨g, hg⟩ := hdvd
  have hf_eq : f = (f.trunc n : K⟦X⟧) + PowerSeries.X ^ n * g := eq_add_of_sub_eq' hg
  have hev_X : ev PowerSeries.X = ι PowerSeries.X := by
    rw [← hev_eq, PowerSeries.eval₂_X]
  have hev_C : ∀ a : O_u, ev (PowerSeries.C a) = a := fun a ↦ by
    rw [← hev_eq, PowerSeries.eval₂_C]; rfl
  have hpoly : ev ((f.trunc n : K⟦X⟧).map (ι.comp PowerSeries.C)) = ι (f.trunc n : K⟦X⟧) := by
    induction (f.trunc n) using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.coe_add, map_add, hp, hq]
    | monomial k c =>
      simp only [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow,
        PowerSeries.map_C, PowerSeries.map_X, hev_C, hev_X]
      rfl
  have heval_add : ev (f.map (ι.comp PowerSeries.C)) =
      ι (f.trunc n : K⟦X⟧) + (ι PowerSeries.X) ^ n * ev (g.map (ι.comp PowerSeries.C)) := by
    conv_lhs => rw [hf_eq]
    rw [map_add, map_mul, map_pow, PowerSeries.map_X, map_add, map_mul, map_pow, hev_X, hpoly]
  have hmap_add : ι f = ι (f.trunc n : K⟦X⟧) + (ι PowerSeries.X) ^ n * ι g := by
    conv_lhs => rw [hf_eq]
    rw [map_add, map_mul, map_pow]
  rw [heval_add, hmap_add, add_sub_add_left_eq_sub, ← mul_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hXmem n)

/-- Embedding `K⟦X⟧` into the `X`-adic completion of `K⸨X⸩` agrees with coercion into `K⸨X⸩`
followed by the canonical map `K⸨X⸩ → K_u`. -/
private theorem coe_algebraMap_adicCompletionIntegers_powerSeries (f : K⟦X⟧) :
    ((algebraMap K⟦X⟧ ((PowerSeries.idealX K).adicCompletionIntegers K⸨X⸩) f :
        (PowerSeries.idealX K).adicCompletionIntegers K⸨X⸩) :
      (PowerSeries.idealX K).adicCompletion K⸨X⸩) =
      algebraMap K⸨X⸩ ((PowerSeries.idealX K).adicCompletion K⸨X⸩) (f : K⸨X⸩) := by
  rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply
    K⟦X⟧ K⸨X⸩ (PowerSeries.idealX K) f, LaurentSeries.coe_algebraMap]
  rfl

/-- On the `X`-adic completion `O_u` of `K⟦X⟧`, the formal-group point at `X` maps to the
generic point of `W` transported to `K_u`. -/
private theorem formalPoint_X_eq_map_genericPoint (W : WeierstrassCurve K) [W.IsElliptic]
    [DecidableEq ((PowerSeries.idealX K).adicCompletion K⸨X⸩)] :
    let u := PowerSeries.idealX K
    let O_u := u.adicCompletionIntegers K⸨X⸩
    let K_u := u.adicCompletion K⸨X⸩
    let m_u := IsLocalRing.maximalIdeal O_u
    let ι : K⟦X⟧ →+* O_u := algebraMap K⟦X⟧ O_u
    let φ : K →+* O_u := ι.comp PowerSeries.C
    let _ : Algebra K K_u := ((algebraMap K⸨X⸩ K_u).comp (algebraMap K K⸨X⸩)).toAlgebra
    let W_O : WeierstrassCurve O_u := W.map φ
    let hbc : W_O.baseChange K_u = W.baseChange K_u := by
      dsimp only [W_O]
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
    let _ : IsScalarTower K K⸨X⸩ K_u :=
      ⟨fun r x y ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← HahnSeries.C_mul_eq_smul,
          ← LaurentSeries.algebraMap_apply, map_mul, mul_assoc]
        rfl⟩
    let emb : W.toAffine.FunctionField →ₐ[K] K_u :=
      (IsScalarTower.toAlgHom K K⸨X⸩ K_u).comp W.functionFieldLaurentExpansion
    let castEquiv : (W.toAffine.baseChange K_u).Point ≃+ (W_O.baseChange K_u).toAffine.Point :=
      AddEquiv.cast (M := WeierstrassCurve.Affine.Point)
        (congrArg WeierstrassCurve.toAffine hbc.symm)
    let _ : Fact (IsAdic m_u) := ⟨u.isAdic_maximalIdeal_adicCompletionIntegers (K := K⸨X⸩)⟩
    let _ : IsLinearTopology O_u O_u :=
      u.isAdic_maximalIdeal_adicCompletionIntegers (K := K⸨X⸩) ▸ Ideal.isLinearTopology m_u
    let _ : (W_O.baseChange K_u).IsElliptic := by
      rw [hbc]; exact inferInstanceAs (W.map _).IsElliptic
    W_O.formalPointHomAdicCompletion u
        ⟨ι PowerSeries.X, algebraMap_X_mem_maximalIdeal_adicCompletionIntegers (K := K)⟩ =
      castEquiv (WeierstrassCurve.Affine.Point.map emb W.toAffine.genericPoint) := by
  classical
  intro u O_u K_u m_u ι φ _ W_O hbc _ emb castEquiv _ _ _
  set P₀ : FormalGroupPoint W_O m_u :=
    ⟨ι PowerSeries.X, algebraMap_X_mem_maximalIdeal_adicCompletionIntegers (K := K)⟩
  have hbc_aff : W.toAffine.baseChange K_u = (W_O.baseChange K_u).toAffine :=
    congrArg WeierstrassCurve.toAffine hbc.symm
  have hcast_x : ∀ (R : (W.toAffine.baseChange K_u).Point), (castEquiv R).xCoord = R.xCoord := by
    intro R; dsimp only [castEquiv]; generalize hbc_aff = h; cases h; rfl
  have hcast_y : ∀ (R : (W.toAffine.baseChange K_u).Point), (castEquiv R).yCoord = R.yCoord := by
    intro R; dsimp only [castEquiv]; generalize hbc_aff = h; cases h; rfl
  have hW_eval : W_O.formalWEval (ι PowerSeries.X) = ι W.formalW := by
    rw [WeierstrassCurve.formalWEval_def, WeierstrassCurve.map_formalW]
    exact powerSeries_eval₂_map_algebraMap_X_eq W.formalW
  have hX0 : (P₀ : O_u) ≠ 0 := by
    intro h0
    have h0' := congrArg (fun a : O_u ↦ (a : K_u)) h0
    rw [ZeroMemClass.coe_zero,
      coe_algebraMap_adicCompletionIntegers_powerSeries PowerSeries.X] at h0'
    have hX_laur : ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) = 0 :=
      RingHom.injective (algebraMap K⸨X⸩ K_u) (h0'.trans (map_zero _).symm)
    exact PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective
      (hX_laur.trans (map_zero _).symm))
  have hx_pt : (W_O.formalPointHomAdicCompletion u P₀).xCoord = emb W.toAffine.genericX := by
    rw [formalPointHomAdicCompletion_apply, W_O.xCoord_formalPoint _ P₀.property hX0, hW_eval]
    have hcoeX := coe_algebraMap_adicCompletionIntegers_powerSeries (K := K) PowerSeries.X
    have hcoeW := coe_algebraMap_adicCompletionIntegers_powerSeries (K := K) W.formalW
    simp only [emb, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    change ((ι PowerSeries.X : O_u) : K_u) / ((ι W.formalW : O_u) : K_u) = _
    rw [hcoeX, hcoeW, functionFieldLaurentExpansion_genericX_eq_X_div_formalW, map_div₀]
  have hy_pt : (W_O.formalPointHomAdicCompletion u P₀).yCoord = emb W.toAffine.genericY := by
    rw [formalPointHomAdicCompletion_apply, W_O.yCoord_formalPoint _ P₀.property hX0, hW_eval]
    have hcoeW := coe_algebraMap_adicCompletionIntegers_powerSeries (K := K) W.formalW
    simp only [emb, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    change -(((ι W.formalW : O_u) : K_u))⁻¹ = _
    rw [hcoeW, functionFieldLaurentExpansion_genericY_eq_neg_inv_formalW, map_neg, map_inv₀]
  have hne1 : W_O.formalPointHomAdicCompletion u P₀ ≠ 0 := by
    rw [formalPointHomAdicCompletion_apply, ne_eq, formalPoint_eq_zero_iff]
    exact hX0
  have hne2 : castEquiv (WeierstrassCurve.Affine.Point.map emb W.toAffine.genericPoint) ≠ 0 := by
    intro h0
    have h0' : WeierstrassCurve.Affine.Point.map emb W.toAffine.genericPoint = 0 :=
      castEquiv.injective (h0.trans (map_zero castEquiv).symm)
    rw [WeierstrassCurve.Affine.genericPoint_eq_some, WeierstrassCurve.Affine.Point.map_some] at h0'
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0'
  refine WeierstrassCurve.Affine.Point.eq_of_coords hne1 hne2 ?_ ?_
  · rw [hx_pt, hcast_x, WeierstrassCurve.Affine.Point.xCoord_map,
      WeierstrassCurve.Affine.xCoord_genericPoint]
  · rw [hy_pt, hcast_y, WeierstrassCurve.Affine.Point.yCoord_map,
      WeierstrassCurve.Affine.yCoord_genericPoint]

/-- Multiplication by a positive integer `n` on `W` has formal series equal to
`(formalGroup W).nsmulSeries n`. -/
theorem formalSeries_mulByIntIsogenyOfNeZero (W : WeierstrassCurve K) [W.IsElliptic]
    {n : ℕ} (hn : (n : ℤ) ≠ 0) :
    (mulByIntIsogenyOfNeZero W.toAffine hn).formalSeries =
      (formalGroup W).nsmulSeries n := by
  classical
  set u := PowerSeries.idealX K
  set O_u := u.adicCompletionIntegers K⸨X⸩
  set K_u := u.adicCompletion K⸨X⸩
  set m_u := IsLocalRing.maximalIdeal O_u
  set ι : K⟦X⟧ →+* O_u := algebraMap K⟦X⟧ O_u
  let φ : K →+* O_u := ι.comp PowerSeries.C
  let _ : Algebra K K_u := ((algebraMap K⸨X⸩ K_u).comp (algebraMap K K⸨X⸩)).toAlgebra
  have _ : IsScalarTower K K⸨X⸩ K_u :=
    ⟨fun r x y ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← HahnSeries.C_mul_eq_smul,
        ← LaurentSeries.algebraMap_apply, map_mul, mul_assoc]
      rfl⟩
  let _ : Fact (IsAdic m_u) := ⟨u.isAdic_maximalIdeal_adicCompletionIntegers (K := K⸨X⸩)⟩
  let _ : IsLinearTopology O_u O_u :=
    u.isAdic_maximalIdeal_adicCompletionIntegers (K := K⸨X⸩) ▸ Ideal.isLinearTopology m_u
  set W_O : WeierstrassCurve O_u := W.map φ
  have hbc : W_O.baseChange K_u = W.baseChange K_u := by
    dsimp only [W_O]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
  have _ : (W_O.baseChange K_u).IsElliptic := by
    rw [hbc]; exact inferInstanceAs (W.map _).IsElliptic
  set P₀ : FormalGroupPoint W_O m_u :=
    ⟨ι PowerSeries.X, algebraMap_X_mem_maximalIdeal_adicCompletionIntegers (K := K)⟩
  have hnsmul : ((n • P₀ : FormalGroupPoint W_O m_u) : O_u) =
      ι ((formalGroup W).nsmulSeries n) := by
    rw [FormalGroupPoint.coe_nsmul, WeierstrassCurve.map_formalGroup,
      ← FormalGroup.map_nsmulSeries]
    exact powerSeries_eval₂_map_algebraMap_X_eq ((formalGroup W).nsmulSeries n)
  let emb : W.toAffine.FunctionField →ₐ[K] K_u :=
    (IsScalarTower.toAlgHom K K⸨X⸩ K_u).comp W.functionFieldLaurentExpansion
  have hbc_aff : W.toAffine.baseChange K_u = (W_O.baseChange K_u).toAffine :=
    congrArg WeierstrassCurve.toAffine hbc.symm
  let castEquiv : (W.toAffine.baseChange K_u).Point ≃+ (W_O.baseChange K_u).toAffine.Point :=
    AddEquiv.cast (M := WeierstrassCurve.Affine.Point) hbc_aff
  let ptMap : (W.toAffine.baseChange W.toAffine.FunctionField).Point →+
      (W_O.baseChange K_u).toAffine.Point :=
    castEquiv.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.map emb)
  have hcast_x : ∀ (R : (W.toAffine.baseChange K_u).Point), (castEquiv R).xCoord = R.xCoord := by
    intro R; dsimp only [castEquiv]; generalize hbc_aff = h; cases h; rfl
  have hcast_y : ∀ (R : (W.toAffine.baseChange K_u).Point), (castEquiv R).yCoord = R.yCoord := by
    intro R; dsimp only [castEquiv]; generalize hbc_aff = h; cases h; rfl
  have hP0_eq : W_O.formalPointHomAdicCompletion u P₀ = ptMap W.toAffine.genericPoint :=
    formalPoint_X_eq_map_genericPoint W
  have hmul : W_O.formalPointHomAdicCompletion u (n • P₀) =
      ptMap (n • W.toAffine.genericPoint) := by
    rw [map_nsmul, map_nsmul, hP0_eq]
  have hratio := congrArg
    (fun P : (W_O.baseChange K_u).toAffine.Point ↦ -P.xCoord / P.yCoord) hmul
  rw [formalPointHomAdicCompletion_apply, W_O.neg_xCoord_div_yCoord_formalPoint,
    hnsmul] at hratio
  change ((ι ((formalGroup W).nsmulSeries n) : O_u) : K_u) = _ at hratio
  rw [coe_algebraMap_adicCompletionIntegers_powerSeries] at hratio
  set φn := mulByIntIsogenyOfNeZero W.toAffine hn
  have htaut : (n : ℤ) • W.toAffine.genericPoint = φn.pullback.tautologicalPoint := by
    rw [mulByIntIsogeny_pullback, TauCeti.Isogeny.tautologicalPoint_mulByIntPullback]
  have hrhs : -(ptMap (n • W.toAffine.genericPoint)).xCoord /
      (ptMap (n • W.toAffine.genericPoint)).yCoord =
      algebraMap K⸨X⸩ K_u (φn.formalSeries : K⸨X⸩) := by
    have hQ : n • W.toAffine.genericPoint =
        WeierstrassCurve.Affine.Point.map φn.fieldPullback W.toAffine.genericPoint := by
      rw [← natCast_zsmul, htaut]
      exact TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint φn
    have hx_eq : (n • W.toAffine.genericPoint).xCoord = φn.fieldPullback W.toAffine.genericX := by
      rw [hQ, WeierstrassCurve.Affine.Point.xCoord_map,
        WeierstrassCurve.Affine.xCoord_genericPoint]
    have hy_eq : (n • W.toAffine.genericPoint).yCoord = φn.fieldPullback W.toAffine.genericY := by
      rw [hQ, WeierstrassCurve.Affine.Point.yCoord_map,
        WeierstrassCurve.Affine.yCoord_genericPoint]
    have hptMap : ∀ Q, ptMap Q = castEquiv (WeierstrassCurve.Affine.Point.map emb Q) :=
      fun _ ↦ rfl
    rw [hptMap, hcast_x, hcast_y, WeierstrassCurve.Affine.Point.xCoord_map,
      WeierstrassCurve.Affine.Point.yCoord_map, hx_eq, hy_eq, ← map_neg, ← map_div₀,
      ← map_neg, ← map_div₀, coe_formalSeries]
    simp only [emb, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [hrhs] at hratio
  have hcoe_eq : (((formalGroup W).nsmulSeries n : K⟦X⟧) : K⸨X⸩) =
      ((mulByIntIsogenyOfNeZero W.toAffine hn).formalSeries : K⸨X⸩) :=
    (RingHom.injective (algebraMap K⸨X⸩ K_u)) hratio
  exact (HahnSeries.ofPowerSeries_injective hcoe_eq).symm

/-- The formal series of the relative Frobenius isogeny `F : W → W⁽ᵖ⁾` is `X^p`. -/
theorem formalSeries_relativeFrobeniusIsogeny (p : ℕ) [ExpChar K p] (W : WeierstrassCurve K) :
    (relativeFrobeniusIsogeny p W.toAffine).formalSeries = PowerSeries.X ^ p := by
  rw [formalSeries_eq_iff]
  have hx : (relativeFrobeniusIsogeny p W.toAffine).fieldPullback
      (W.map (frobenius K p)).toAffine.genericX = W.toAffine.genericX ^ p := by
    have := fieldPullback_relativeFrobeniusIsogeny_coordinateRingMap p W.toAffine
      (algebraMap (Polynomial K) W.toAffine.CoordinateRing Polynomial.X)
    simp [WeierstrassCurve.Affine.genericX_def]
  have hy : (relativeFrobeniusIsogeny p W.toAffine).fieldPullback
      (W.map (frobenius K p)).toAffine.genericY = W.toAffine.genericY ^ p := by
    simp [WeierstrassCurve.Affine.genericY_def]
  rw [map_div₀, map_neg, hx, hy]
  have hneg : -(W.toAffine.genericX ^ p) / W.toAffine.genericY ^ p =
      (-W.toAffine.genericX / W.toAffine.genericY) ^ p := by
    rcases (expChar_is_prime_or_one K p) with hp | rfl
    · rcases hp.eq_two_or_odd with rfl | hodd
      · have _ : CharP K 2 := (expChar_prime_iff K hp).mp inferInstance
        have h2 : (2 : W.toAffine.FunctionField) = 0 := by
          rw [show (2 : W.toAffine.FunctionField) = algebraMap K W.toAffine.FunctionField 2 from
              (map_ofNat _ 2).symm,
            show (2 : K) = ((2 : ℕ) : K) from Nat.cast_ofNat.symm,
            CharP.cast_eq_zero K 2, map_zero]
        have hneg1 : (-W.toAffine.genericX : W.toAffine.FunctionField) = W.toAffine.genericX := by
          linear_combination -W.toAffine.genericX * h2
        have hneg2 : -(W.toAffine.genericX ^ 2 : W.toAffine.FunctionField) =
            W.toAffine.genericX ^ 2 := by
          linear_combination -(W.toAffine.genericX ^ 2) * h2
        rw [hneg2, hneg1, div_pow]
      · rw [neg_div, div_pow, neg_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_mul,
          neg_div]
    · simp
  rw [hneg, PowerSeries.coe_pow, map_pow, W.functionFieldLaurentExpansion_neg_genericX_div_genericY]

/-- The `p`-th coefficient of `g(X^p)` (where `g` has constant coefficient `0`) is `coeff 1 g`. -/
private theorem coeff_p_subst_X_pow {p : ℕ} (hp : 0 < p) (g : K⟦X⟧)
    (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff p (PowerSeries.subst (PowerSeries.X ^ p) g) = PowerSeries.coeff 1 g := by
  have hsub : PowerSeries.HasSubst (PowerSeries.X ^ p : K⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hp.ne'])
  have h1 : g = PowerSeries.C (PowerSeries.coeff 1 g) * PowerSeries.X + PowerSeries.X ^ 2 *
      (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) g) := by
    ext n
    rcases n with _ | _ | n
    · simp [hg0]
    · simp [PowerSeries.coeff_X_pow_mul']
    · simp [PowerSeries.coeff_X_pow_mul']
  conv_lhs => rw [h1]
  rw [← PowerSeries.coe_substAlgHom hsub, map_add, map_mul, map_mul, map_pow,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_C, PowerSeries.subst_X hsub, map_add]
  have hfirst : PowerSeries.coeff p (MvPowerSeries.C (PowerSeries.coeff 1 g) *
      (PowerSeries.X : K⟦X⟧) ^ p) = PowerSeries.coeff 1 g := by
    change PowerSeries.coeff p (PowerSeries.C (PowerSeries.coeff 1 g) * PowerSeries.X ^ p) = _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
  have hsecond : PowerSeries.coeff p (((PowerSeries.X : K⟦X⟧) ^ p) ^ 2 *
      PowerSeries.subst ((PowerSeries.X : K⟦X⟧) ^ p)
        (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) g)) = 0 := by
    rw [← pow_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [hfirst, hsecond, add_zero]

/-- The Laurent series derivative of `PowerSeries.X` is `1`. -/
private theorem laurentSeriesDerivation_X :
    TauCeti.laurentSeriesDerivation K ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) = 1 := by
  rw [TauCeti.laurentSeriesDerivation_apply]
  ext n
  rw [LaurentSeries.coeff_derivative]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (n + 1 : ℤ) ≠ 1 := by omega
    simp [HahnSeries.coeff_one, hn, this]

/-- The Laurent series derivative of a coerced power series is the coerced power series
derivative. -/
private theorem laurentSeries_derivative_ofPowerSeries (f : K⟦X⟧) :
    LaurentSeries.derivative K (f : K⸨X⸩) = (PowerSeries.derivative f : K⸨X⸩) := by
  ext n
  rw [LaurentSeries.coeff_derivative, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast]
    have h1 : ¬ ((m : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg m)
    have h2 : ¬ ((m : ℤ) + 1 < 0) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    have habs1 : (m : ℤ).natAbs = m := Int.natAbs_natCast m
    have habs2 : ((m : ℤ) + 1).natAbs = m + 1 := by
      rw [← Int.natCast_succ]; exact Int.natAbs_natCast (m + 1)
    rw [habs1, habs2, PowerSeries.coeff_derivative]
    simp [zsmul_eq_mul, mul_comm]
  | negSucc m =>
    rw [ite_eq_left (Int.negSucc_lt_zero m)]
    cases m with
    | zero => simp
    | succ m =>
      have : (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m := rfl
      rw [this, ite_eq_left (Int.negSucc_lt_zero m), smul_zero]

/-- Explicit Laurent-series expansion of `W.formalInvariantDifferentialDenom`. -/
private theorem ofPowerSeries_formalInvariantDifferentialDenom (W : WeierstrassCurve K) :
    (W.formalInvariantDifferentialDenom : K⸨X⸩) =
      1 - algebraMap K K⸨X⸩ W.a₁ * ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) -
      algebraMap K K⸨X⸩ W.a₂ * ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2 -
      2 * algebraMap K K⸨X⸩ W.a₃ * (W.formalW : K⸨X⸩) -
      2 * algebraMap K K⸨X⸩ W.a₄ * (((PowerSeries.X : K⟦X⟧) : K⸨X⸩) * (W.formalW : K⸨X⸩)) -
      3 * algebraMap K K⸨X⸩ W.a₆ * (W.formalW : K⸨X⸩) ^ 2 := by
  rw [formalInvariantDifferentialDenom_def]
  simp only [map_sub, map_one, map_mul, map_pow, ofPowerSeries_smul, map_ofNat]

/-- Explicit Laurent-series expansion of `subst q W.formalInvariantDifferentialDenom`. -/
private theorem ofPowerSeries_subst_formalInvariantDifferentialDenom (W : WeierstrassCurve K)
    (q : K⟦X⟧) (hq : PowerSeries.HasSubst q) :
    ((PowerSeries.subst q W.formalInvariantDifferentialDenom : K⟦X⟧) : K⸨X⸩) =
      1 - algebraMap K K⸨X⸩ W.a₁ * (q : K⸨X⸩) -
      algebraMap K K⸨X⸩ W.a₂ * (q : K⸨X⸩) ^ 2 -
      2 * algebraMap K K⸨X⸩ W.a₃ * ((PowerSeries.subst q W.formalW : K⟦X⟧) : K⸨X⸩) -
      2 * algebraMap K K⸨X⸩ W.a₄ *
        ((q : K⸨X⸩) * ((PowerSeries.subst q W.formalW : K⟦X⟧) : K⸨X⸩)) -
      3 * algebraMap K K⸨X⸩ W.a₆ * ((PowerSeries.subst q W.formalW : K⟦X⟧) : K⸨X⸩) ^ 2 := by
  rw [W.subst_formalInvariantDifferentialDenom hq]
  simp only [map_sub, map_one, map_mul, map_pow, ofPowerSeries_smul, map_ofNat]

/-- Helper computation: `(2y + a₁ x + a₃)⁻¹ d(x)/dT` for `x = T / w`, `y = -1 / w` equals
`(formalGroup W).invariantDifferential` in `K⸨X⸩`. -/
private theorem inv_denom_mul_deriv_genericX (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.functionFieldLaurentExpansion
        (WeierstrassCurve.Affine.invariantDifferentialDenom W.toAffine))⁻¹ *
      LaurentSeries.derivative K (W.functionFieldLaurentExpansion W.toAffine.genericX) =
      ((formalGroup W).invariantDifferential : K⸨X⸩) := by
  set T : K⸨X⸩ := ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)
  set w : K⸨X⸩ := (W.formalW : K⸨X⸩)
  have hw : w = W.functionFieldLaurentExpansion (-W.toAffine.genericY⁻¹) :=
    W.functionFieldLaurentExpansion_neg_inv_genericY.symm
  have hx_eq : W.functionFieldLaurentExpansion W.toAffine.genericX = T / w :=
    functionFieldLaurentExpansion_genericX_eq_X_div_formalW W
  have hy_eq : W.functionFieldLaurentExpansion W.toAffine.genericY = -1 / w := by
    rw [functionFieldLaurentExpansion_genericY_eq_neg_inv_formalW W, neg_div, one_div]
  have hdenom_eq : W.functionFieldLaurentExpansion
      (WeierstrassCurve.Affine.invariantDifferentialDenom W.toAffine) =
      (W⁄K⸨X⸩).toAffine.polynomialY.evalEval (T / w) (-1 / w) := by
    rw [WeierstrassCurve.Affine.invariantDifferentialDenom_def, map_add, map_add, map_mul,
      map_mul, map_ofNat, AlgHom.commutes, AlgHom.commutes, hx_eq, hy_eq,
      WeierstrassCurve.Affine.evalEval_polynomialY]
    simp [WeierstrassCurve.baseChange]
  rw [hdenom_eq, hx_eq]
  have hGne : (W.formalInvariantDifferentialDenom : K⸨X⸩) ≠ 0 := by
    intro h0
    have := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    simp [PowerSeries.coeff_coe] at this
  have hune : (-2 + algebraMap K K⸨X⸩ W.a₁ * T + algebraMap K K⸨X⸩ W.a₃ * w : K⸨X⸩) ≠ 0 := by
    intro h0
    have hw0 : w ≠ 0 := by
      rw [hw]
      exact (map_ne_zero _).mpr (neg_ne_zero.mpr (inv_ne_zero W.toAffine.genericY_ne_zero))
    have hden0 : W.functionFieldLaurentExpansion
        (WeierstrassCurve.Affine.invariantDifferentialDenom W.toAffine) = 0 := by
      rw [hdenom_eq, WeierstrassCurve.Affine.evalEval_polynomialY]
      simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
      have : 2 * (-1 / w) + algebraMap K K⸨X⸩ W.a₁ * (T / w) + algebraMap K K⸨X⸩ W.a₃ =
          (-2 + algebraMap K K⸨X⸩ W.a₁ * T + algebraMap K K⸨X⸩ W.a₃ * w) / w := by
        field_simp
      rw [this, h0, zero_div]
    exact (map_ne_zero W.functionFieldLaurentExpansion).mpr
      (WeierstrassCurve.Affine.invariantDifferentialDenom_ne_zero W.toAffine) hden0
  have hweq : w = wEquationRHS W T w :=
    (congrArg (HahnSeries.ofPowerSeries ℤ K) W.formalW_wEquation).trans
      (ofPowerSeries_wEquationRHS W PowerSeries.X W.formalW)
  have hGne' : 1 - algebraMap K K⸨X⸩ W.a₁ * T - algebraMap K K⸨X⸩ W.a₂ * T ^ 2 -
      2 * algebraMap K K⸨X⸩ W.a₃ * w - 2 * algebraMap K K⸨X⸩ W.a₄ * (T * w) -
      3 * algebraMap K K⸨X⸩ W.a₆ * w ^ 2 ≠ 0 := by
    rwa [← ofPowerSeries_formalInvariantDifferentialDenom W]
  have hinv := W.inv_evalEval_polynomialY_smul_derivation_div (TauCeti.laurentSeriesDerivation K)
    hweq hGne' hune
  rw [← TauCeti.laurentSeriesDerivation_apply, ← smul_eq_mul, hinv, laurentSeriesDerivation_X,
    smul_eq_mul, mul_one, ← ofPowerSeries_formalInvariantDifferentialDenom W]
  have hmul1 : (((formalGroup W).invariantDifferential : K⸨X⸩) *
      (W.formalInvariantDifferentialDenom : K⸨X⸩)) = 1 := by
    rw [← PowerSeries.coe_mul,
      W.invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom,
      map_one]
  exact inv_eq_of_mul_eq_one_left hmul1

/-- Helper computation for the pullback of `ω₂` along an isogeny `φ : W₁ → W₂` in `K⸨X⸩`. -/
private theorem inv_denom_mul_deriv_pullback
    {W₁ W₂ : WeierstrassCurve K} [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (W₁.functionFieldLaurentExpansion
        ((W₂.toAffine⁄W₁.toAffine.FunctionField).toAffine.polynomialY.evalEval
          (WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint)
          (WeierstrassCurve.Affine.Point.yCoord φ.pullback.tautologicalPoint)))⁻¹ *
      LaurentSeries.derivative K
        (W₁.functionFieldLaurentExpansion
          (WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint)) =
      (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : K⸨X⸩)⁻¹ *
        (PowerSeries.derivative φ.formalSeries : K⸨X⸩) := by
  set q : K⟦X⟧ := φ.formalSeries
  set w : K⟦X⟧ := PowerSeries.subst q W₂.formalW
  have hq_sub : PowerSeries.HasSubst q :=
    PowerSeries.HasSubst.of_constantCoeff_zero' φ.constantCoeff_formalSeries
  have hw_coe : (w : K⸨X⸩) =
      W₁.functionFieldLaurentExpansion (φ.fieldPullback (-W₂.toAffine.genericY⁻¹)) :=
    φ.coe_subst_formalW_formalSeries
  have hx2 : WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint =
      φ.fieldPullback W₂.toAffine.genericX := by
    simp [WeierstrassCurve.Affine.genericX_def, fieldPullback_algebraMap]
  have hy2 : WeierstrassCurve.Affine.Point.yCoord φ.pullback.tautologicalPoint =
      φ.fieldPullback W₂.toAffine.genericY := by
    simp [WeierstrassCurve.Affine.genericY_def, fieldPullback_algebraMap]
  have hx_coe : W₁.functionFieldLaurentExpansion
      (WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint) =
      (q : K⸨X⸩) / (w : K⸨X⸩) := by
    rw [hx2, φ.functionFieldLaurentExpansion_fieldPullback,
      functionFieldLaurentExpansion_genericX_eq_X_div_formalW W₂, map_div₀,
      LaurentSeries.substAlgHom_coe, LaurentSeries.substAlgHom_coe,
      PowerSeries.subst_X hq_sub]
  have hy_coe : W₁.functionFieldLaurentExpansion
      (WeierstrassCurve.Affine.Point.yCoord φ.pullback.tautologicalPoint) =
      -1 / (w : K⸨X⸩) := by
    rw [hy2, φ.functionFieldLaurentExpansion_fieldPullback,
      functionFieldLaurentExpansion_genericY_eq_neg_inv_formalW W₂, map_neg, map_inv₀,
      LaurentSeries.substAlgHom_coe, neg_div, one_div]
  have hdenom2 : W₁.functionFieldLaurentExpansion
      ((W₂.toAffine⁄W₁.toAffine.FunctionField).toAffine.polynomialY.evalEval
        (WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint)
        (WeierstrassCurve.Affine.Point.yCoord φ.pullback.tautologicalPoint)) =
      (W₂⁄K⸨X⸩).toAffine.polynomialY.evalEval ((q : K⸨X⸩) / (w : K⸨X⸩)) (-1 / (w : K⸨X⸩)) := by
    rw [← fieldPullback_invariantDifferentialDenom,
      WeierstrassCurve.Affine.invariantDifferentialDenom_def,
      WeierstrassCurve.Affine.evalEval_polynomialY]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, ← hx2, ← hy2, hx_coe, hy_coe,
      WeierstrassCurve.baseChange, map_a₁, map_a₃]
  rw [hdenom2, hx_coe]
  have hG2ne : (PowerSeries.subst q W₂.formalInvariantDifferentialDenom : K⸨X⸩) ≠ 0 := by
    intro h0
    have := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_subst_zero φ.constantCoeff_formalSeries] at this
    simp at this
  have hG2ne' : 1 - algebraMap K K⸨X⸩ W₂.a₁ * (q : K⸨X⸩) -
      algebraMap K K⸨X⸩ W₂.a₂ * (q : K⸨X⸩) ^ 2 -
      2 * algebraMap K K⸨X⸩ W₂.a₃ * (w : K⸨X⸩) -
      2 * algebraMap K K⸨X⸩ W₂.a₄ * ((q : K⸨X⸩) * (w : K⸨X⸩)) -
      3 * algebraMap K K⸨X⸩ W₂.a₆ * (w : K⸨X⸩) ^ 2 ≠ 0 := by
    rwa [← ofPowerSeries_subst_formalInvariantDifferentialDenom W₂ q hq_sub]
  have hweq2 : (w : K⸨X⸩) = wEquationRHS W₂ (q : K⸨X⸩) (w : K⸨X⸩) := by
    have h' : w = wEquationRHS W₂ q w := by
      rw [wEquationRHS_def]
      have h := congrArg (PowerSeries.substAlgHom hq_sub) W₂.formalW_wEquation
      simp only [wEquationRHS_def, map_add, map_mul, map_pow, AlgHom.commutes,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hq_sub] at h
      exact h
    exact (congrArg (HahnSeries.ofPowerSeries ℤ K) h').trans (ofPowerSeries_wEquationRHS W₂ q w)
  have hu2ne : (-2 + algebraMap K K⸨X⸩ W₂.a₁ * (q : K⸨X⸩) +
      algebraMap K K⸨X⸩ W₂.a₃ * (w : K⸨X⸩) : K⸨X⸩) ≠ 0 := by
    intro h0
    have hw0 : (w : K⸨X⸩) ≠ 0 := by
      rw [hw_coe]
      exact (map_ne_zero _).mpr ((map_ne_zero _).mpr
        (neg_ne_zero.mpr (inv_ne_zero W₂.toAffine.genericY_ne_zero)))
    have hden0 : W₁.functionFieldLaurentExpansion
        ((W₂.toAffine⁄W₁.toAffine.FunctionField).toAffine.polynomialY.evalEval
          (WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint)
          (WeierstrassCurve.Affine.Point.yCoord φ.pullback.tautologicalPoint)) = 0 := by
      rw [hdenom2, WeierstrassCurve.Affine.evalEval_polynomialY]
      simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
      have : 2 * (-1 / (w : K⸨X⸩)) +
          algebraMap K K⸨X⸩ W₂.a₁ * ((q : K⸨X⸩) / (w : K⸨X⸩)) +
          algebraMap K K⸨X⸩ W₂.a₃ =
          (-2 + algebraMap K K⸨X⸩ W₂.a₁ * (q : K⸨X⸩) +
            algebraMap K K⸨X⸩ W₂.a₃ * (w : K⸨X⸩)) / (w : K⸨X⸩) := by
        field_simp
      rw [this, h0, zero_div]
    exact (map_ne_zero W₁.functionFieldLaurentExpansion).mpr
      (evalEval_polynomialY_tautologicalPoint_ne_zero φ) hden0
  have hinv2 := W₂.inv_evalEval_polynomialY_smul_derivation_div (TauCeti.laurentSeriesDerivation K)
    hweq2 hG2ne' hu2ne
  rw [← TauCeti.laurentSeriesDerivation_apply, ← smul_eq_mul, hinv2,
    ← ofPowerSeries_subst_formalInvariantDifferentialDenom W₂ q hq_sub, smul_eq_mul,
    TauCeti.laurentSeriesDerivation_apply, laurentSeries_derivative_ofPowerSeries]

/-- If an isogeny `φ : W₁ → W₂` pulls the invariant differential back as `φ^*ω₂ = c • ω₁`, then
the linear coefficient `coeff 1 φ.formalSeries` equals `c`. -/
theorem coeff_one_formalSeries_eq_of_pullbackDifferential_eq_smul
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) {c : K}
    (hc : φ.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential W₂.toAffine) =
      c • WeierstrassCurve.Affine.invariantDifferential W₁.toAffine) :
    PowerSeries.coeff 1 φ.formalSeries = c := by
  -- Transport `hc` to `K⸨X⸩` via the derivation `f ↦ d/dT (expansion₁ f)`.
  have hEq :
      (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : K⸨X⸩)⁻¹ *
        (PowerSeries.derivative φ.formalSeries : K⸨X⸩) =
      c • ((formalGroup W₁).invariantDifferential : K⸨X⸩) := by
    let _ : Algebra W₁.toAffine.FunctionField K⸨X⸩ :=
      W₁.functionFieldLaurentExpansion.toRingHom.toAlgebra
    have _ : IsScalarTower K W₁.toAffine.FunctionField K⸨X⸩ :=
      ⟨fun r a x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        change W₁.functionFieldLaurentExpansion (algebraMap K W₁.toAffine.FunctionField r * a) * x =
          r • (W₁.functionFieldLaurentExpansion a * x)
        rw [map_mul, AlgHom.commutes, mul_assoc, LaurentSeries.algebraMap_apply,
          HahnSeries.C_mul_eq_smul]⟩
    let D : Derivation K W₁.toAffine.FunctionField K⸨X⸩ :=
      { toFun := fun f ↦ TauCeti.laurentSeriesDerivation K (W₁.functionFieldLaurentExpansion f)
        map_add' := fun a b ↦ by
          rw [map_add, Derivation.map_add]
        map_smul' := fun r a ↦ by
          rw [TauCeti.laurentSeriesDerivation_apply, TauCeti.laurentSeriesDerivation_apply,
            Algebra.smul_def, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply,
            HahnSeries.C_mul_eq_smul, map_smul, RingHom.id_apply]
        map_one_eq_zero' := by
          change TauCeti.laurentSeriesDerivation K (W₁.functionFieldLaurentExpansion 1) = 0
          rw [map_one, Derivation.map_one_eq_zero]
        leibniz' := fun a b ↦ by
          change TauCeti.laurentSeriesDerivation K (W₁.functionFieldLaurentExpansion (a * b)) =
            a • TauCeti.laurentSeriesDerivation K (W₁.functionFieldLaurentExpansion b) +
              b • TauCeti.laurentSeriesDerivation K (W₁.functionFieldLaurentExpansion a)
          rw [map_mul, (TauCeti.laurentSeriesDerivation K).leibniz]
          simp only [Algebra.smul_def]
          rfl }
    let L : KaehlerDifferential K W₁.toAffine.FunctionField →ₗ[W₁.toAffine.FunctionField] K⸨X⸩ :=
      D.liftKaehlerDifferential
    have hD : ∀ f : W₁.toAffine.FunctionField,
        D f = LaurentSeries.derivative K (W₁.functionFieldLaurentExpansion f) :=
      fun f ↦ TauCeti.laurentSeriesDerivation_apply K (W₁.functionFieldLaurentExpansion f)
    have hL1 : L (WeierstrassCurve.Affine.invariantDifferential W₁.toAffine) =
        ((formalGroup W₁).invariantDifferential : K⸨X⸩) := by
      rw [WeierstrassCurve.Affine.invariantDifferential_def, L.map_smul,
        D.liftKaehlerDifferential_comp_D, Algebra.smul_def, hD]
      change W₁.functionFieldLaurentExpansion
          (WeierstrassCurve.Affine.invariantDifferentialDenom W₁.toAffine)⁻¹ *
        LaurentSeries.derivative K (W₁.functionFieldLaurentExpansion W₁.toAffine.genericX) = _
      rw [map_inv₀]
      exact inv_denom_mul_deriv_genericX W₁
    have hL2 :
        L (φ.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential W₂.toAffine)) =
        (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : K⸨X⸩)⁻¹ *
          (PowerSeries.derivative φ.formalSeries : K⸨X⸩) := by
      rw [pullbackDifferential_invariantDifferential, L.map_smul,
        D.liftKaehlerDifferential_comp_D, Algebra.smul_def, hD]
      change W₁.functionFieldLaurentExpansion
          (((W₂.toAffine⁄W₁.toAffine.FunctionField).toAffine.polynomialY.evalEval
            (WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint)
            (WeierstrassCurve.Affine.Point.yCoord φ.pullback.tautologicalPoint))⁻¹) *
        LaurentSeries.derivative K
          (W₁.functionFieldLaurentExpansion
            (WeierstrassCurve.Affine.Point.xCoord φ.pullback.tautologicalPoint)) = _
      rw [map_inv₀]
      exact inv_denom_mul_deriv_pullback φ
    have h := congrArg L hc
    rw [hL2, LinearMap.map_smul_of_tower, hL1] at h
    exact h
  have hG2_ne :
      (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : K⸨X⸩) ≠ 0 := by
    intro h0
    have := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_subst_zero φ.constantCoeff_formalSeries] at this
    simp at this
  have hmul : (PowerSeries.derivative φ.formalSeries : K⸨X⸩) =
      (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : K⸨X⸩) *
        (c • ((formalGroup W₁).invariantDifferential : K⸨X⸩)) := by
    rw [← hEq, mul_inv_cancel_left₀ hG2_ne]
  have h0 := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) hmul
  have hcoeffL : (PowerSeries.derivative φ.formalSeries : K⸨X⸩).coeff 0 =
      PowerSeries.coeff 1 φ.formalSeries := by
    simp [PowerSeries.coeff_coe]
  have hcoeffR : ((PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : K⸨X⸩) *
      (c • ((formalGroup W₁).invariantDifferential : K⸨X⸩))).coeff 0 = c := by
    have hsmul : c • ((formalGroup W₁).invariantDifferential : K⸨X⸩) =
        ((c • (formalGroup W₁).invariantDifferential : K⟦X⟧) : K⸨X⸩) := by
      rw [ofPowerSeries_smul, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    rw [hsmul, ← PowerSeries.coe_mul, PowerSeries.coeff_coe, ite_eq_right (by omega),
      Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_subst_zero φ.constantCoeff_formalSeries]
    simp [FormalGroup.constantCoeff_invariantDifferential]
  rw [hcoeffL, hcoeffR] at h0
  exact h0

/-- **Hasse invariant criterion for supersingularity**: over a field `K` of prime characteristic
`p`, an elliptic curve `W` is supersingular if and only if the `(p - 1)`-th coefficient of the
invariant differential of its formal group vanishes. -/
theorem isSupersingular_iff_coeff_invariantDifferential_eq_zero
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.IsSupersingular p ↔
      PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential = 0 := by
  let _ : ExpChar K p := ExpChar.prime hp.out
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set V := verschiebungIsogeny p W.toAffine
  set F := relativeFrobeniusIsogeny p W.toAffine
  obtain ⟨c, hc, -⟩ := V.existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  have hc_eq : PowerSeries.coeff 1 V.formalSeries = c :=
    coeff_one_formalSeries_eq_of_pullbackDifferential_eq_smul V hc
  have hVF : V.comp F = mulByIntIsogenyOfNeZero W.toAffine hp0 :=
    verschiebungIsogeny_comp_relativeFrobeniusIsogeny p W.toAffine
  have hser := congrArg TauCeti.Isogeny.formalSeries hVF
  rw [formalSeries_comp, formalSeries_relativeFrobeniusIsogeny,
    formalSeries_mulByIntIsogenyOfNeZero] at hser
  have hcoeff := congrArg (PowerSeries.coeff p) hser
  rw [coeff_p_subst_X_pow hp.out.pos V.formalSeries V.constantCoeff_formalSeries,
    hc_eq, W.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential hp.out] at hcoeff
  rw [← not_iff_not, WeierstrassCurve.not_isSupersingular,
    WeierstrassCurve.isOrdinary_iff_isSeparable_verschiebungIsogeny p W hp.out,
    isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul V hc, hcoeff]

end HasseCriterion

/-! ### 2. Legendre Hasse Polynomial and Supersingular Existence in Odd Characteristic -/

section LegendreHasse

variable {k : Type*} [Field k]

/-- The Legendre Hasse polynomial `H_p(λ) = (-1)^m ∑_{i=0}^m C(m, i)^2 λ^i` (`m = (p - 1)/2`). -/
noncomputable def hassePoly (p : ℕ) : Polynomial k :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
    Polynomial.C (((-1 : k) ^ ((p - 1) / 2)) * ((Nat.choose ((p - 1) / 2) i : k) ^ 2)) *
      Polynomial.X ^ i

private theorem two_mul_div_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) = p - 1 := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  omega

/-- The coefficient of `x^{p-1}` in `(x(x - 1)(x - l))^{(p-1)/2}` equals `(hassePoly p).eval l`. -/
private theorem coeff_legendre_cubic_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (l : k) :
    ((Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l)) ^ ((p - 1) / 2)).coeff
      (p - 1) = (hassePoly p (k := k)).eval l := by
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := two_mul_div_two_of_odd_prime hp hp2
  have hfac : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l)) ^ m =
      Polynomial.X ^ m * ((Polynomial.X - 1) ^ m * (Polynomial.X - Polynomial.C l) ^ m) := by
    rw [mul_pow, mul_pow, mul_assoc]
  rw [hfac, show p - 1 = m + m by omega, Polynomial.coeff_X_pow_mul, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hassePoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoeff_sub : ∀ (a : k) (j : ℕ), j ≤ m →
      ((Polynomial.X - Polynomial.C a) ^ m).coeff j = (-a) ^ (m - j) * (m.choose j : k) := by
    intro a j hjm
    rw [sub_eq_add_neg, add_pow]
    change (Polynomial.lcoeff k j) (∑ b ∈ Finset.range (m + 1), _) = _
    rw [map_sum, Finset.sum_eq_single j]
    · change (Polynomial.X ^ j * (-Polynomial.C a) ^ (m - j) *
          (m.choose j : Polynomial k)).coeff j = _
      rw [mul_assoc, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        ← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
        Polynomial.coeff_C_zero]
    · intro b _ hbj
      change (Polynomial.X ^ b * (-Polynomial.C a) ^ (m - b) *
          (m.choose b : Polynomial k)).coeff j = 0
      rw [mul_assoc, Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · have hdeg : ((-Polynomial.C a) ^ (m - b) * (m.choose b : Polynomial k)).natDegree = 0 := by
          rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
            ← Polynomial.C_mul, Polynomial.natDegree_C]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have h1 : ((Polynomial.X - 1 : Polynomial k) ^ m).coeff i =
      (-1 : k) ^ (m - i) * (m.choose i : k) := by
    simpa only [map_one] using hcoeff_sub 1 i him
  have h2 : ((Polynomial.X - Polynomial.C l) ^ m).coeff (m - i) =
      (-l) ^ i * (m.choose (m - i) : k) := by
    simpa only [Nat.sub_sub_self him] using hcoeff_sub l (m - i) (Nat.sub_le m i)
  rw [h1, h2, Nat.choose_symm him]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [neg_eq_neg_one_mul l, mul_pow]
  have hexp : (-1 : k) ^ (m - i) * (-1 : k) ^ i = (-1 : k) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel him]
  calc (-1 : k) ^ (m - i) * (m.choose i : k) * ((-1 : k) ^ i * l ^ i * (m.choose i : k))
      = ((-1 : k) ^ (m - i) * (-1 : k) ^ i) * (m.choose i : k) ^ 2 * l ^ i := by ring
    _ = (-1 : k) ^ m * (m.choose i : k) ^ 2 * l ^ i := by rw [hexp]

/-- For an odd prime `p` and `W = freyCurve 1 (-l)` over a field `k` of characteristic `p`,
the `(p - 1)`-th coefficient of `(formalGroup W).invariantDifferential` equals
`(hassePoly p).eval l`. -/
theorem coeff_invariantDifferential_freyCurve_eq_hassePoly
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) [CharP k p] (l : k) :
    PowerSeries.coeff (p - 1) (formalGroup (freyCurve (1 : k) (-l))).invariantDifferential =
      (hassePoly p (k := k)).eval l := by
  set W := freyCurve (1 : k) (-l)
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := two_mul_div_two_of_odd_prime hp.out hp2
  have hp_pos : 0 < p := hp.out.pos
  have h2ne : (2 : k) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)
  have h2eq : algebraMap k k⸨X⸩ (2 : k) = (2 : k⸨X⸩) := map_ofNat _ 2
  have h2_ne' : (2 : k⸨X⸩) ≠ 0 := by
    rw [← h2eq]
    exact (map_ne_zero (algebraMap k k⸨X⸩)).mpr h2ne
  -- Work in `k⸨X⸩` with `x = X / w`, `y = -1 / w`, where `w = W.formalW`.
  set T : k⸨X⸩ := ((PowerSeries.X : k⟦X⟧) : k⸨X⸩)
  set w : k⸨X⸩ := (W.formalW : k⸨X⸩)
  set x : k⸨X⸩ := T / w
  set y : k⸨X⸩ := -1 / w
  have hw_eq : W.formalW = PowerSeries.X ^ 3 * W.formalU := W.formalW_eq_X_pow_mul_formalU
  have hu0 : PowerSeries.constantCoeff W.formalU = 1 := W.constantCoeff_formalU
  have hu_ne : (W.formalU : k⸨X⸩) ≠ 0 := by
    intro h
    have h0 := congrArg (fun s : k⸨X⸩ ↦ s.coeff 0) h
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, hu0] at h0
    exact one_ne_zero h0
  have hT_ne : T ≠ 0 := by
    intro h
    have h' : (HahnSeries.ofPowerSeries ℤ k) PowerSeries.X = (HahnSeries.ofPowerSeries ℤ k) 0 := by
      rw [map_zero]
      exact h
    exact PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective h')
  have hw_ne : w ≠ 0 := by
    change (W.formalW : k⸨X⸩) ≠ 0
    rw [hw_eq, PowerSeries.coe_mul, PowerSeries.coe_pow]
    exact mul_ne_zero (pow_ne_zero 3 hT_ne) hu_ne
  have hx_eq_T : x = (T ^ 2 * (W.formalU : k⸨X⸩))⁻¹ := by
    have hw' : w = T ^ 3 * (W.formalU : k⸨X⸩) := by
      change (W.formalW : k⸨X⸩) = _
      rw [hw_eq, PowerSeries.coe_mul, PowerSeries.coe_pow]
    rw [show x = T / w from rfl, hw']
    field_simp
  have hx_ne : x ≠ 0 := by
    rw [hx_eq_T]
    exact inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hT_ne) hu_ne)
  have hweq : w = wEquationRHS W T w :=
    (congrArg (HahnSeries.ofPowerSeries ℤ k) W.formalW_wEquation).trans
      (ofPowerSeries_wEquationRHS W PowerSeries.X W.formalW)
  -- `y^2 = x(x - 1)(x - l)` in `k⸨X⸩`.
  set f : Polynomial k := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l)
  have hy2 : y ^ 2 = f.aeval x := by
    have hweq' : w = T ^ 3 + (-algebraMap k k⸨X⸩ l - 1) * T ^ 2 * w +
        algebraMap k k⸨X⸩ l * T * w ^ 2 := by
      have h := hweq
      rw [wEquationRHS_def] at h
      simp only [W, freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄, freyCurve_a₆,
        map_zero, zero_mul, add_zero, one_mul, neg_neg, map_sub, map_neg, map_one] at h
      exact h
    have hf_aeval : f.aeval x = x ^ 3 - (1 + algebraMap k k⸨X⸩ l) * x ^ 2 +
        algebraMap k k⸨X⸩ l * x := by
      simp only [f, map_mul, map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
      ring
    rw [hf_aeval, show y = -1 / w from rfl, show x = T / w from rfl]
    field_simp
    linear_combination hweq'
  -- On `W = freyCurve 1 (-l)`, `P(T) = (2y)⁻¹ * x'(T)`.
  have hP : ((formalGroup W).invariantDifferential : k⸨X⸩) =
      (2 * y)⁻¹ * LaurentSeries.derivative k x := by
    have hGne : (W.formalInvariantDifferentialDenom : k⸨X⸩) ≠ 0 := by
      intro h0
      have := congrArg (fun s : k⸨X⸩ ↦ s.coeff 0) h0
      simp [PowerSeries.coeff_coe] at this
    have hGne' : 1 - algebraMap k k⸨X⸩ W.a₁ * T - algebraMap k k⸨X⸩ W.a₂ * T ^ 2 -
        2 * algebraMap k k⸨X⸩ W.a₃ * w - 2 * algebraMap k k⸨X⸩ W.a₄ * (T * w) -
        3 * algebraMap k k⸨X⸩ W.a₆ * w ^ 2 ≠ 0 := by
      rwa [← ofPowerSeries_formalInvariantDifferentialDenom W]
    have hu2 : (-2 + algebraMap k k⸨X⸩ W.a₁ * T + algebraMap k k⸨X⸩ W.a₃ * w : k⸨X⸩) ≠ 0 := by
      simp only [W, freyCurve_a₁, freyCurve_a₃, map_zero, zero_mul, add_zero, neg_ne_zero]
      exact h2_ne'
    have hinv := W.inv_evalEval_polynomialY_smul_derivation_div (TauCeti.laurentSeriesDerivation k)
      hweq hGne' hu2
    have hpolyY : (W⁄k⸨X⸩).toAffine.polynomialY.evalEval (T / w) (-1 / w) = 2 * y := by
      rw [WeierstrassCurve.Affine.evalEval_polynomialY]
      simp [W, y, WeierstrassCurve.baseChange, freyCurve_a₁, freyCurve_a₃]
    rw [hpolyY, laurentSeriesDerivation_X, smul_eq_mul, smul_eq_mul, mul_one,
      TauCeti.laurentSeriesDerivation_apply,
      ← ofPowerSeries_formalInvariantDifferentialDenom W] at hinv
    have hmul1 : (((formalGroup W).invariantDifferential : k⸨X⸩) *
        (W.formalInvariantDifferentialDenom : k⸨X⸩)) = 1 := by
      rw [← PowerSeries.coe_mul,
        W.invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom, map_one]
    rw [← inv_eq_of_mul_eq_one_left hmul1, ← hinv]
  -- Key identity: `T^{-p} * P(T) = -(2 : k)⁻¹ * (f^m)(x) * x^{-p} * x'(T)`.
  have hkey : T⁻¹ ^ p * ((formalGroup W).invariantDifferential : k⸨X⸩) =
      -((algebraMap k k⸨X⸩ (2 : k))⁻¹) *
        ((f ^ m).aeval x * x⁻¹ ^ p * LaurentSeries.derivative k x) := by
    have hTy : T * y = -x := by
      rw [show x = T / w from rfl, show y = -1 / w from rfl]
      field_simp
    have hTy_p : T ^ p * y ^ p = -(x ^ p) := by
      rw [← mul_pow, hTy, neg_pow, Odd.neg_one_pow (hp.out.odd_of_ne_two hp2), neg_one_mul]
    have hy_pm1 : y ^ (p - 1) = (f ^ m).aeval x := by
      rw [← hm2, pow_mul, hy2, map_pow]
    have hy_ne : y ≠ 0 := by
      rw [show y = -1 / w from rfl]
      exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hw_ne
    have h1 : T⁻¹ ^ p * (2 * y)⁻¹ =
        -(algebraMap k k⸨X⸩ (2 : k))⁻¹ * ((f ^ m).aeval x * x⁻¹ ^ p) := by
      rw [h2eq, ← hy_pm1, inv_pow, inv_pow]
      have hyp : y ^ p = y * y ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ']
      have hdenom : T ^ p * (2 * y) * (2 * x ^ p) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero p hT_ne) (mul_ne_zero h2_ne' hy_ne))
          (mul_ne_zero h2_ne' (pow_ne_zero p hx_ne))
      apply mul_right_cancel₀ hdenom
      have hlhs : (T ^ p)⁻¹ * (2 * y)⁻¹ * (T ^ p * (2 * y) * (2 * x ^ p)) = 2 * x ^ p := by
        rw [← mul_assoc ((T ^ p)⁻¹ * (2 * y)⁻¹), ← mul_inv,
          inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero p hT_ne) (mul_ne_zero h2_ne' hy_ne)), one_mul]
      have hrhs : -(2 : k⸨X⸩)⁻¹ * (y ^ (p - 1) * (x ^ p)⁻¹) * (T ^ p * (2 * y) * (2 * x ^ p)) =
          -(2 * (T ^ p * y ^ p)) := by
        calc -(2 : k⸨X⸩)⁻¹ * (y ^ (p - 1) * (x ^ p)⁻¹) * (T ^ p * (2 * y) * (2 * x ^ p))
            = -((2 : k⸨X⸩)⁻¹ * 2) * ((x ^ p)⁻¹ * x ^ p) *
                (2 * (T ^ p * (y * y ^ (p - 1)))) := by ring
          _ = -(2 * (T ^ p * y ^ p)) := by
              rw [inv_mul_cancel₀ h2_ne', inv_mul_cancel₀ (pow_ne_zero p hx_ne), hyp]
              ring
      rw [hlhs, hrhs, hTy_p, mul_neg, neg_neg]
    rw [hP, ← mul_assoc, h1, mul_assoc, mul_assoc]
  -- Expand `(f ^ m).aeval x` as a finite sum `∑_{j=0}^{3m} c_j x^j`.
  have hdeg : (f ^ m).natDegree ≤ 3 * m := by
    have hf3 : f.natDegree ≤ 3 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (Polynomial.X * (Polynomial.X - 1 : Polynomial k)).natDegree ≤ 2 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have hsub : (Polynomial.X - 1 : Polynomial k).natDegree ≤ 1 := by
          simpa using (Polynomial.natDegree_X_sub_C (1 : k)).le
        simp only [Polynomial.natDegree_X]
        omega
      have h2 : (Polynomial.X - Polynomial.C l).natDegree ≤ 1 :=
        (Polynomial.natDegree_X_sub_C l).le
      omega
    exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left m hf3).trans (by omega))
  have hsum : (f ^ m).aeval x * x⁻¹ ^ p * LaurentSeries.derivative k x =
      ∑ j ∈ Finset.range (3 * m + 1),
        algebraMap k k⸨X⸩ ((f ^ m).coeff j) *
          (x ^ ((j : ℤ) - (p : ℤ)) * LaurentSeries.derivative k x) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, zpow_sub₀ hx_ne, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  -- Compute the residue `[T^{-1}]` of each summand `x^{j - p} x'(T)`.
  have hres_ne : ∀ j ∈ Finset.range (3 * m + 1), j ≠ p - 1 →
      (x ^ ((j : ℤ) - (p : ℤ)) * LaurentSeries.derivative k x).coeff (-1) = 0 := by
    intro j hj hjne
    have hjlt : j < 3 * m + 1 := Finset.mem_range.mp hj
    set e : ℤ := (j : ℤ) - (p : ℤ) + 1
    have he_ne : (e : k) ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := (CharP.intCast_eq_zero_iff k p e).mp h0
      have hbounds : -(p : ℤ) < e ∧ e < (p : ℤ) := by dsimp [e]; omega
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      dsimp [e] at hq
      omega
    have hderiv : LaurentSeries.derivative k (x ^ e) =
        algebraMap k k⸨X⸩ (e : k) * (x ^ ((j : ℤ) - (p : ℤ)) * LaurentSeries.derivative k x) := by
      have hD := (TauCeti.laurentSeriesDerivation k).leibniz_zpow x e
      rw [TauCeti.laurentSeriesDerivation_apply, TauCeti.laurentSeriesDerivation_apply] at hD
      rw [hD, show e - 1 = (j : ℤ) - (p : ℤ) by ring, zsmul_eq_mul, map_intCast]
      ring
    have hterm : x ^ ((j : ℤ) - (p : ℤ)) * LaurentSeries.derivative k x =
        algebraMap k k⸨X⸩ (e : k)⁻¹ * LaurentSeries.derivative k (x ^ e) := by
      rw [hderiv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ he_ne, map_one, one_mul]
    rw [hterm, coeff_algebraMap_mul, LaurentSeries.coeff_neg_one_derivative, mul_zero]
  have hTinv : T⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    apply inv_eq_of_mul_eq_one_right
    have hTs : T = HahnSeries.single (1 : ℤ) (1 : k) := by
      ext n
      rw [show T = ((PowerSeries.X : k⟦X⟧) : k⸨X⸩) from rfl, PowerSeries.coeff_coe,
        HahnSeries.coeff_single]
      cases n with
      | ofNat r =>
        rw [Int.ofNat_eq_natCast]
        have hnn : ¬ ((r : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg r)
        rw [ite_eq_right hnn]
        rcases eq_or_ne r 1 with rfl | hr
        · simp
        · have hr' : (r : ℤ) ≠ 1 := by omega
          rw [ite_eq_right hr', Int.natAbs_natCast, PowerSeries.coeff_X, ite_eq_right hr]
      | negSucc r =>
        rw [ite_eq_left (Int.negSucc_lt_zero r)]
        simp
    rw [hTs, HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  -- Compute `[T^{-1}] (x⁻¹ * x'(T)) = -2`.
  have hres_eq :
      (x ^ (((p - 1 : ℕ) : ℤ) - (p : ℤ)) * LaurentSeries.derivative k x).coeff (-1) = -2 := by
    rw [show (((p - 1 : ℕ) : ℤ) - (p : ℤ)) = -1 by omega, zpow_neg_one]
    have hu_unit : IsUnit W.formalU :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu0]; exact isUnit_one)
    obtain ⟨v, hv⟩ := hu_unit
    have hv_coe : (W.formalU : k⸨X⸩)⁻¹ = ((↑(v⁻¹) : k⟦X⟧) : k⸨X⸩) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← PowerSeries.coe_mul, ← hv, Units.mul_inv, map_one]
    have hT_deriv : LaurentSeries.derivative k (T ^ 2 * (W.formalU : k⸨X⸩)) =
        2 * T * (W.formalU : k⸨X⸩) + T ^ 2 * LaurentSeries.derivative k (W.formalU : k⸨X⸩) := by
      have hD := (TauCeti.laurentSeriesDerivation k).leibniz (T ^ 2) (W.formalU : k⸨X⸩)
      have hD2 := (TauCeti.laurentSeriesDerivation k).leibniz_pow T 2
      rw [hD2, laurentSeriesDerivation_X] at hD
      simp only [TauCeti.laurentSeriesDerivation_apply, smul_eq_mul, mul_one] at hD
      rw [hD]; ring
    have hx_inv_deriv : x⁻¹ * LaurentSeries.derivative k x =
        -2 * T⁻¹ - (W.formalU : k⸨X⸩)⁻¹ * LaurentSeries.derivative k (W.formalU : k⸨X⸩) := by
      have hxprod : x * (T ^ 2 * (W.formalU : k⸨X⸩)) = 1 := by
        rw [hx_eq_T, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hT_ne) hu_ne)]
      have hprodD := congrArg (TauCeti.laurentSeriesDerivation k) hxprod
      rw [(TauCeti.laurentSeriesDerivation k).leibniz, Derivation.map_one_eq_zero] at hprodD
      simp only [TauCeti.laurentSeriesDerivation_apply, smul_eq_mul] at hprodD
      rw [hT_deriv] at hprodD
      have hmul' : (T ^ 2 * (W.formalU : k⸨X⸩)) * LaurentSeries.derivative k x =
          -x * (2 * T * (W.formalU : k⸨X⸩) +
            T ^ 2 * LaurentSeries.derivative k (W.formalU : k⸨X⸩)) := by
        linear_combination hprodD
      have hxinv : x⁻¹ = T ^ 2 * (W.formalU : k⸨X⸩) := by rw [hx_eq_T, inv_inv]
      rw [hxinv, hmul', hx_eq_T]
      field_simp [hT_ne, hu_ne]
      ring
    rw [hx_inv_deriv, HahnSeries.coeff_sub, hv_coe, laurentSeries_derivative_ofPowerSeries,
      ← PowerSeries.coe_mul, PowerSeries.coeff_coe, ite_eq_left (by omega : (-1 : ℤ) < 0),
      sub_zero, hTinv, show (-2 : k⸨X⸩) = algebraMap k k⸨X⸩ (-2 : k) by rw [map_neg, map_ofNat],
      coeff_algebraMap_mul, HahnSeries.coeff_single_same, mul_one]
  -- Take `.coeff (-1)` of both sides of `hkey`.
  have hres := congrArg (fun s : k⸨X⸩ ↦ s.coeff (-1)) hkey
  have hL : (T⁻¹ ^ p * ((formalGroup W).invariantDifferential : k⸨X⸩)).coeff (-1) =
      PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential := by
    have hTinvp : T⁻¹ ^ p = HahnSeries.single (-(p : ℤ)) (1 : k) := by
      rw [hTinv, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]
    rw [hTinvp, HahnSeries.coeff_single_mul, one_mul,
      show (-1 : ℤ) - -(p : ℤ) = ((p - 1 : ℕ) : ℤ) by omega,
      LaurentSeries.coeff_coe_powerSeries]
  have hR : (-((algebraMap k k⸨X⸩ (2 : k))⁻¹) *
      ((f ^ m).aeval x * x⁻¹ ^ p * LaurentSeries.derivative k x)).coeff (-1) =
      (f ^ m).coeff (p - 1) := by
    rw [hsum, show -((algebraMap k k⸨X⸩ (2 : k))⁻¹) = algebraMap k k⸨X⸩ (-(2 : k)⁻¹) by
        rw [map_neg, map_inv₀],
      coeff_algebraMap_mul, HahnSeries.coeff_sum]
    have hmem : p - 1 ∈ Finset.range (3 * m + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (p - 1)]
    · rw [coeff_algebraMap_mul, hres_eq]
      field_simp [h2ne]
    · intro j hj hjne
      rw [coeff_algebraMap_mul, hres_ne j hj hjne, mul_zero]
    · intro h; exact absurd hmem h
  rw [hL, hR] at hres
  rw [hres, coeff_legendre_cubic_pow p hp.out hp2 l]

/-- `hassePoly p` does not vanish at `0`. -/
theorem hassePoly_eval_zero_ne_zero (p : ℕ) :
    (hassePoly p (k := k)).eval 0 ≠ 0 := by
  rw [hassePoly, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [zero_pow hi0]
  · intro h; simp at h

/-- `hassePoly p` does not vanish at `1` in odd prime characteristic `p`. -/
theorem hassePoly_eval_one_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) [CharP k p] :
    (hassePoly p (k := k)).eval 1 ≠ 0 := by
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := two_mul_div_two_of_odd_prime hp.out hp2
  rw [hassePoly, ← Polynomial.coe_evalRingHom, map_sum]
  have hsum : (∑ i ∈ Finset.range (m + 1),
      (Polynomial.evalRingHom (1 : k))
        (Polynomial.C ((-1 : k) ^ m * (m.choose i : k) ^ 2) * Polynomial.X ^ i)) =
      (-1 : k) ^ m * ((∑ i ∈ Finset.range (m + 1), m.choose i ^ 2 : ℕ) : k) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hsum]
  have hvand : ∑ i ∈ Finset.range (m + 1), m.choose i ^ 2 = (2 * m).choose m := by
    rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.choose_symm him, sq]
  rw [hvand, hm2]
  refine mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) ?_
  intro h0
  have hdvd : p ∣ (p - 1).choose m := (CharP.cast_eq_zero_iff k p _).mp h0
  have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ p - 1 by omega)
  have hdvd_fac : p ∣ (p - 1).factorial := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hnot : ¬ p ∣ (p - 1).factorial := by
    rw [Nat.Prime.dvd_factorial hp.out]
    have := hp.out.pos
    omega
  exact hnot hdvd_fac

/-- `hassePoly p` has degree `(p - 1) / 2`. -/
theorem natDegree_hassePoly (p : ℕ) :
    (hassePoly p (k := k)).natDegree = (p - 1) / 2 := by
  set m := (p - 1) / 2
  have hcoeff_m : (hassePoly p (k := k)).coeff m ≠ 0 := by
    rw [hassePoly]
    change (Polynomial.lcoeff k m) (∑ i ∈ Finset.range (m + 1), _) ≠ 0
    rw [map_sum, Finset.sum_eq_single m]
    · change (Polynomial.C ((-1 : k) ^ m * (m.choose m : k) ^ 2) * Polynomial.X ^ m).coeff m ≠ 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      simp
    · intro i _ him
      change (Polynomial.C ((-1 : k) ^ m * (m.choose i : k) ^ 2) * Polynomial.X ^ i).coeff m = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm him)]
    · intro h; simp at h
  have hle : (hassePoly p (k := k)).natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans him
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_m)

/-- Over an algebraically closed field `k` of odd prime characteristic `p`, there exists `l ∈ k`
with `l ≠ 0` and `l ≠ 1` such that `freyCurve 1 (-l)` is elliptic and supersingular. -/
theorem exists_supersingular_freyCurve
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) [IsAlgClosed k] [CharP k p] :
    ∃ (l : k) (_ : (freyCurve (1 : k) (-l)).IsElliptic),
      l ≠ 0 ∧ l ≠ 1 ∧ (freyCurve (1 : k) (-l)).IsSupersingular p := by
  have hm2 : 2 * ((p - 1) / 2) = p - 1 := two_mul_div_two_of_odd_prime hp.out hp2
  have h2le : 2 ≤ p := hp.out.two_le
  have hdeg : 0 < (hassePoly p (k := k)).natDegree := by
    rw [natDegree_hassePoly p]
    omega
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root (hassePoly p (k := k))
    (Polynomial.degree_ne_of_natDegree_ne hdeg.ne')
  have hl_eval : (hassePoly p (k := k)).eval l = 0 := hl
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hassePoly_eval_zero_ne_zero p (k := k) hl_eval
  have hl1 : l ≠ 1 := by
    rintro rfl
    exact hassePoly_eval_one_ne_zero p hp2 (k := k) hl_eval
  have h2 : (2 : k) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff k p 2).mp (by simpa using h)))
  have hell : (freyCurve (1 : k) (-l)).IsElliptic := by
    rw [TauCeti.isElliptic_freyCurve_one_neg_iff]
    exact (mul_ne_zero (mul_ne_zero h2 hl0) (sub_ne_zero.mpr hl1)).isUnit
  have hss : (freyCurve (1 : k) (-l)).IsSupersingular p := by
    rw [isSupersingular_iff_coeff_invariantDifferential_eq_zero p,
      coeff_invariantDifferential_freyCurve_eq_hassePoly p hp2 l]
    exact hl_eval
  exact ⟨l, hell, hl0, hl1, hss⟩

/-- Over an algebraically closed field `k` of odd prime characteristic `p`, every supersingular
elliptic curve `W` is isomorphic (via a `VariableChange k`) to `freyCurve 1 (-l)` for some root
`l` of `hassePoly p`. -/
theorem exists_variableChange_eq_freyCurve_root_hassePoly
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) [IsAlgClosed k] [CharP k p]
    (W : WeierstrassCurve k) [W.IsElliptic] (hss : W.IsSupersingular p) :
    ∃ (C : VariableChange k) (l : k),
      l ∈ (hassePoly p (k := k)).roots ∧ C • W = freyCurve (1 : k) (-l) := by
  have h2 : (2 : k) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff k p 2).mp (by simpa using h)))
  set P := W.twoTorsionPolynomial
  have hPa : P.a = 4 := rfl
  have ha : P.a ≠ 0 := by
    rw [hPa, show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hsplit : (Polynomial.map (RingHom.id k) P.toPoly).Splits := by
    rw [Polynomial.map_id]; exact IsAlgClosed.splits P.toPoly
  obtain ⟨e₁, e₂, e₃, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hsplit
  have hdisc : P.discr ≠ 0 := by
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]
    exact mul_ne_zero (by rw [show (16 : k) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2)
      W.isUnit_Δ.ne_zero
  obtain ⟨h12, -, -⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hdisc
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e₂ - e₁) (by norm_num : 0 < 2)
  have h3' : W.twoTorsionPolynomial.toPoly =
      Polynomial.C 4 * (Polynomial.X - Polynomial.C e₁) * (Polynomial.X - Polynomial.C e₂) *
        (Polynomial.X - Polynomial.C e₃) := by
    have hprod := Cubic.eq_prod_three_roots ha h3
    rw [Cubic.map_toPoly, Polynomial.map_id] at hprod
    simpa [P, hPa] using hprod
  obtain ⟨C, hC⟩ :=
    WeierstrassCurve.exists_variableChange_smul_eq_freyCurve_one h2 h3' h12.symm hu
  set l : k := -((e₁ - e₃) / (e₂ - e₁))
  have hCl : C • W = freyCurve (1 : k) (-l) := by simpa [l] using hC
  have hss' : (freyCurve (1 : k) (-l)).IsSupersingular p := by
    rw [← hCl, WeierstrassCurve.isSupersingular_variableChange_iff]
    exact hss
  have : (freyCurve (1 : k) (-l)).IsElliptic := by
    rw [← hCl]; infer_instance
  have hroot : (hassePoly p (k := k)).eval l = 0 := by
    rw [← coeff_invariantDifferential_freyCurve_eq_hassePoly p hp2 l,
      ← isSupersingular_iff_coeff_invariantDifferential_eq_zero p]
    exact hss'
  have hne : (hassePoly p (k := k)) ≠ 0 := fun h0 ↦
    hassePoly_eval_zero_ne_zero p (k := k) (by simp [h0])
  exact ⟨C, l, (Polynomial.mem_roots hne).mpr hroot, hCl⟩

end LegendreHasse

end AlgebraicGeometry.SupersingularK3
