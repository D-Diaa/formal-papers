module

public import PaperLib.FieldTheory.FunctionField.Cartier
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.Wilson

/-!
# Kernel, Fixed Points, and Monomial Formulas for the Cartier Operator

Let $k$ be a perfect field of prime characteristic $p$ and $F / k$ an algebraic function field
of one variable with $k$ integrally closed in $F$. This module establishes:

1. **Exactness characterization of the Cartier kernel**: $C(\omega) = 0$ on Kähler differentials
   $\Omega^1_{F/k}$ (resp. Weil differentials $\Omega_F$) iff $\omega = dh$ for some $h \in F$,
   identifying the $a$-number $a(F)$ with $\dim_k(\Omega_F(0) \cap dF)$.
2. **Integer-exponent monomial formulas**: $C(x^j \, dx) = x^{(j+1)/p - 1} \, dx$ if
   $p \mid j + 1$ and $0$ otherwise, for every separating $x \in F$ and $j \in \mathbb{Z}$.
3. **Logarithmic characterization of Cartier fixed points**: $C(\omega) = \omega$ on
   $\Omega^1_{F/k}$ (resp. $\Omega_F$) iff $\omega = h^{-1} \, dh$ for some $h \in F^\times$,
   proved over any perfect ground field $k$ via the Jacobson–Cartier identity
   $(\delta + g)^p = \delta^p + \delta^{p-1}(g) + g^p$ and exponential Bell polynomials.
4. **Concrete witness over $\mathbb{F}_5(X)$**: verifying that $C$ annihilates exact differentials
   and fixes the logarithmic differential $X^{-1} \, dX$.

## Main declarations

* `FunctionField.Cartier.regularWeilToKaehler`,
  `FunctionField.Cartier.kaehlerCartier_eq_zero_iff_exists_D`,
  `FunctionField.Cartier.weilCartier_eq_zero_iff_exists_derivativeOfSeparating`,
  `FunctionField.Cartier.ker_regularCartier_eq_comap_range_D`,
  `FunctionField.Cartier.aNumber_eq_finrank_exactRegular`
* `FunctionField.Cartier.weilCartier_zpow_weilDifferentialOfSeparating`,
  `FunctionField.Cartier.kaehlerCartier_zpow_smul_D`,
  `FunctionField.Cartier.kaehlerCartier_zpow_smul_D_eq_of_eq_mul`,
  `FunctionField.Cartier.kaehlerCartier_pow_nat_smul_D`
* `FunctionField.Cartier.kaehlerCartier_eq_self_iff_exists_inv_smul_D`,
  `FunctionField.Cartier.weilCartier_eq_self_iff_exists_inv_mul_derivativeOfSeparating`
* `FunctionField.Cartier.kaehlerCartier_ratFunc_zmod5_witness`

## Literature references

* P. Cartier, *Une nouvelle opération sur les formes différentielles*, C. R. Acad. Sci. Paris
  244 (1957), 426–428.
* N. Jacobson, *Abstract derivation and Lie algebras*, Trans. Amer. Math. Soc. 42 (1937),
  206–224.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009.
-/

public section

noncomputable section

namespace FunctionField.Cartier

open TauCeti PaperLib.FunctionField Module KaehlerDifferential
open scoped _root_.IntermediateField

private lemma weilDifferentialSpaceModule_smul_eq {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (f : F) (ω : ↥(weilDifferentialSpace k F)) :
    let _ := weilDifferentialSpaceModule hF
    f • ω = weilDifferentialSpaceMul hF f ω := by
  let _ := weilDifferentialSpaceModule hF
  exact Subtype.ext ((coe_weilDifferentialSpaceModule_smul hF f ω).trans
    (coe_weilDifferentialSpaceMul_apply hF f ω).symm)

section CartierKernel

section RegularEmbedding

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The `k`-linear embedding from regular Weil differentials `Ω_F(0)` into Kähler differentials
`Ω[F⁄k]` induced by the Kähler–Weil comparison. -/
def regularWeilToKaehler (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    ↥(weilDifferentialFiltration (0 : Divisor k F)) →ₗ[k] Ω[F⁄k] :=
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
  (e.symm.toLinearMap.restrictScalars k).comp
    (Submodule.inclusion (weilDifferentialFiltration_le_weilDifferentialSpace 0))

/-- Evaluation of `regularWeilToKaehler`. -/
@[simp]
theorem regularWeilToKaehler_apply (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    regularWeilToKaehler hF hex hx ω =
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).symm
        ⟨ω.1, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.2⟩ :=
  (rfl)

/-- `regularWeilToKaehler` is injective. -/
theorem regularWeilToKaehler_injective (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] :
    Function.Injective (regularWeilToKaehler hF hex hx) := by
  let _ := weilDifferentialSpaceModule hF
  intro ω₁ ω₂ h
  rw [regularWeilToKaehler_apply, regularWeilToKaehler_apply] at h
  exact Subtype.ext (Subtype.mk.inj
    ((kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).symm.injective h))

end RegularEmbedding

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

/-- **Kernel of the Kähler Cartier operator**: `kaehlerCartier hF hex p ω = 0` if and only if `ω`
is an exact differential `D k F h` for some `h : F`. -/
theorem kaehlerCartier_eq_zero_iff_exists_D (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p] (ω : Ω[F⁄k]) :
    kaehlerCartier hF hex p ω = 0 ↔ ∃ h : F, ω = D k F h := by
  refine ⟨fun hker ↦ ?_, fun ⟨h, hh⟩ ↦ hh ▸ kaehlerCartier_D_eq_zero hF hex p h⟩
  have : CharP F p := charP_of_injective_algebraMap' k p
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  let f : F := (kaehlerBasisOfSeparating hx).coord () ω
  have hω : f • D k F x = ω := by
    have h := (kaehlerBasisOfSeparating hx).sum_repr ω
    rwa [Fintype.sum_unique, kaehlerBasisOfSeparating_apply] at h
  have hC := hker
  rw [← hω, kaehlerCartier_smul_D_ofSeparating hF hex p hx f] at hC
  have hsmax : separatingPBasisCoeff hF p (x := x) f
      ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ = 0 :=
    (smul_eq_zero.mp hC).resolve_right (D_ne_zero_of_separating hx)
  let h : F := ∑ s : Fin (p - 1),
    ((s.1 + 1 : ℕ) : F)⁻¹ *
      (separatingPBasisCoeff hF p (x := x) f ⟨s.1, by omega⟩) ^ p * x ^ (s.1 + 1)
  refine ⟨h, ?_⟩
  have hterm (s : Fin (p - 1)) :
      let hs : s.1 < p := lt_trans s.isLt (Nat.sub_lt (Fact.out : p.Prime).pos one_pos)
      D k F (((s.1 + 1 : ℕ) : F)⁻¹ *
        (separatingPBasisCoeff hF p (x := x) f ⟨s.1, hs⟩) ^ p * x ^ (s.1 + 1)) =
      ((separatingPBasisCoeff hF p (x := x) f ⟨s.1, hs⟩) ^ p * x ^ s.1) • D k F x := by
    intro hs
    have hne0 : ((s.1 + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos s.1) (by omega)
    have hDpow : D k F ((separatingPBasisCoeff hF p (x := x) f ⟨s.1, hs⟩) ^ p) = 0 := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
    have hDinv : D k F (((s.1 + 1 : ℕ) : F)⁻¹) = 0 := by
      rw [← map_natCast (algebraMap k F) (s.1 + 1),
        ← map_inv₀ (algebraMap k F) ((s.1 + 1 : ℕ) : k), Derivation.map_algebraMap]
    rw [mul_assoc, (D k F).leibniz, hDinv, smul_zero, add_zero, (D k F).leibniz,
      hDpow, smul_zero, add_zero, Derivation.leibniz_pow, Nat.add_sub_cancel]
    simp only [← Nat.cast_smul_eq_nsmul F, smul_smul]
    exact congrArg (· • D k F x) (by field_simp [hne0])
  have hDh : D k F h =
      (∑ s : Fin (p - 1),
        (separatingPBasisCoeff hF p (x := x) f ⟨s.1, by omega⟩) ^ p * x ^ s.1) • D k F x := by
    dsimp only [h]; rw [map_sum, Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_smul]
  have hsum_eq : (∑ s : Fin (p - 1),
      (separatingPBasisCoeff hF p (x := x) f ⟨s.1, by omega⟩) ^ p * x ^ s.1) = f := by
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
    have hfull := sum_separatingPBasisCoeff_pow_mul_eq hF p (x := x) f
    let g : Fin (p - 1 + 1) → F := fun i ↦
      (separatingPBasisCoeff hF p (x := x) f ⟨i.1, by omega⟩) ^ p * x ^ i.1
    have hsplit : ∑ s : Fin p, (separatingPBasisCoeff hF p (x := x) f s) ^ p * x ^ (s : ℕ) =
        ∑ i : Fin (p - 1 + 1), g i :=
      Finset.sum_equiv (finCongr hp_eq) (fun _ ↦ by simp) fun s _ ↦ rfl
    rw [hsplit, Fin.sum_univ_castSucc] at hfull
    have hlast : g (Fin.last (p - 1)) = 0 := by
      have hs : separatingPBasisCoeff hF p (x := x) f ⟨(Fin.last (p - 1)).1, by omega⟩ = 0 := by
        simpa [Fin.val_last] using hsmax
      dsimp only [g]
      rw [hs, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    rw [hlast, add_zero] at hfull
    exact hfull
  rw [← hω, ← hsum_eq, hDh]

/-- **Kernel of the Weil Cartier operator**: `weilCartier p ω = 0` if and only if `ω` is an exact
differential `(dh/dx) · dx` for some `h : F`. -/
theorem weilCartier_eq_zero_iff_exists_derivativeOfSeparating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (ω : ↥(weilDifferentialSpace k F)) :
    weilCartier p ω = 0 ↔
      ∃ h : F, ω = weilDifferentialSpaceMul hF (derivativeOfSeparating hx h)
        (weilDifferentialOfSeparating hF hx) := by
  let _ := weilDifferentialSpaceModule hF
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
  have he : weilCartier p ω = 0 ↔ kaehlerCartier hF hex p (e.symm ω) = 0 := by
    have hcomm := kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier
      hF hex p hx (e.symm ω)
    rw [LinearEquiv.apply_symm_apply] at hcomm
    rw [← hcomm, map_eq_zero_iff e e.injective]
  rw [he, kaehlerCartier_eq_zero_iff_exists_D hF hex p]
  refine exists_congr fun h ↦ ⟨fun hh ↦ ?_, fun hω ↦ ?_⟩
  · have := congrArg e hh
    rwa [LinearEquiv.apply_symm_apply, kaehlerDifferentialEquivWeilDifferentialOfSeparating_D,
      weilDifferentialSpaceModule_smul_eq hF] at this
  · apply e.injective
    rw [LinearEquiv.apply_symm_apply, kaehlerDifferentialEquivWeilDifferentialOfSeparating_D,
      weilDifferentialSpaceModule_smul_eq hF, hω]

/-- The kernel of the regular Cartier operator is the preimage under `regularWeilToKaehler` of
the space of exact Kähler differentials `dF`. -/
theorem ker_regularCartier_eq_comap_range_D (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    LinearMap.ker (regularCartier (k := k) (F := F) p) =
      (LinearMap.range (D k F).toLinearMap).comap (regularWeilToKaehler hF hex hx) := by
  let _ := weilDifferentialSpaceModule hF
  ext ω
  rw [LinearMap.mem_ker, Submodule.mem_comap, regularWeilToKaehler_apply, LinearMap.mem_range]
  have hrange (η : Ω[F⁄k]) : (∃ y : F, (D k F).toLinearMap y = η) ↔ ∃ y : F, η = D k F y :=
    exists_congr fun _ ↦ eq_comm
  rw [hrange, ← kaehlerCartier_eq_zero_iff_exists_D hF hex p]
  have he := kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier hF hex p hx
    ((kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).symm
      ⟨ω.1, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.2⟩)
  rw [LinearEquiv.apply_symm_apply] at he
  constructor
  · intro h0
    apply (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).injective
    rw [he, map_zero]
    exact Subtype.ext ((coe_weilCartier_of_mem_zero p ω).trans (congrArg Subtype.val h0))
  · intro h0
    have hval := congrArg (fun η ↦ ((kaehlerDifferentialEquivWeilDifferentialOfSeparating
      hF hex hx η : ↥(weilDifferentialSpace k F)) :
      Module.Dual k ↥(repartitionSpace k F))) h0
    rw [he, map_zero, ZeroMemClass.coe_zero, coe_weilCartier_of_mem_zero] at hval
    exact Subtype.ext hval

/-- **`a`-number via exact regular differentials**: `a(F) = dim_k (Ω_F(0) ∩ dF)`. -/
theorem aNumber_eq_finrank_exactRegular (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    aNumber k F p = Module.finrank k
      ↥(LinearMap.range (regularWeilToKaehler hF hex hx) ⊓
        LinearMap.range (D k F).toLinearMap) := by
  rw [aNumber_def, ker_regularCartier_eq_comap_range_D hF hex p hx,
    ← Submodule.map_comap_eq (regularWeilToKaehler hF hex hx)]
  exact (Submodule.equivMapOfInjective (regularWeilToKaehler hF hex hx)
    (regularWeilToKaehler_injective hF hex hx) _).finrank_eq

end CartierKernel

section ZPowFormula

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

/-- **Cartier's monomial formula for `ℤ` exponents on Weil differentials**. -/
theorem weilCartier_zpow_weilDifferentialOfSeparating (hF : IsFunctionField k F) (p : ℕ)
    [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (j : ℤ) :
    weilCartier p
        (weilDifferentialSpaceMul hF (x ^ j) (weilDifferentialOfSeparating hF hx)) =
      if (p : ℤ) ∣ j + 1 then
        weilDifferentialSpaceMul hF (x ^ ((j + 1) / (p : ℤ) - 1))
          (weilDifferentialOfSeparating hF hx)
      else 0 := by
  let _ := weilDifferentialSpaceModule hF
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let q : ℤ := j / (p : ℤ)
  let m : ℕ := (j % (p : ℤ)).toNat
  have hm_eq : (m : ℤ) = j % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hp_pos.ne')
  have hm_lt : m < p := by have := Int.emod_lt_of_pos j hp_pos; omega
  have hj_eq : j = q * p + m := by
    have := Int.mul_ediv_add_emod j p; dsimp only [q] at *; linarith
  have hxpow : x ^ j = (x ^ q) ^ p * x ^ (m : ℕ) := by
    rw [hj_eq, zpow_add₀ hx.ne_zero, zpow_mul, zpow_natCast, zpow_natCast]
  rw [← weilDifferentialSpaceModule_smul_eq hF, hxpow, mul_smul,
    weilDifferentialSpaceModule_smul_eq hF, weilCartier_weilDifferentialSpaceMul_pow]
  conv_lhs => arg 2; rw [show (m : ℕ) = ((⟨m, hm_lt⟩ : Fin p) : ℕ) from rfl,
    weilDifferentialSpaceModule_smul_eq hF]
  rw [weilCartier_pow_weilDifferentialOfSeparating hF p hx ⟨m, hm_lt⟩]
  dsimp only [Fin.val_mk]
  have hiff : m = p - 1 ↔ (p : ℤ) ∣ j + 1 := by
    refine ⟨fun hm1 ↦ ⟨q + 1, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · have : (m : ℤ) + 1 = p := by omega
      linarith
    · have hsub : (p : ℤ) * (t - q) = (m : ℤ) + 1 := by linarith
      have hpos : 0 < t - q := by nlinarith [show (0 : ℤ) < (m : ℤ) + 1 by omega]
      have hlt2 : t - q < 2 := by nlinarith [show (m : ℤ) + 1 ≤ p by omega]
      have h1 : t - q = 1 := by omega
      rw [h1, mul_one] at hsub; omega
  split_ifs with hm1 hdvd hdvd
  · have hqp : (j + 1) / (p : ℤ) - 1 = q := by
      have : j + 1 = (q + 1) * (p : ℤ) := by
        have : (m : ℤ) + 1 = p := by omega
        linarith
      rw [this, Int.mul_ediv_cancel _ hp_pos.ne', add_sub_cancel_right]
    rw [hqp, ← weilDifferentialSpaceModule_smul_eq hF]
  · exact (hdvd (hiff.mp hm1)).elim
  · exact (hm1 (hiff.mpr hdvd)).elim
  · simp

/-- **Cartier's monomial formula for `ℤ` exponents on Kähler differentials**. -/
theorem kaehlerCartier_zpow_smul_D (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (j : ℤ) :
    kaehlerCartier hF hex p (x ^ j • D k F x) =
      if (p : ℤ) ∣ j + 1 then x ^ ((j + 1) / (p : ℤ) - 1) • D k F x else 0 := by
  let _ := weilDifferentialSpaceModule hF
  apply (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).injective
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier, LinearEquiv.map_smul,
    kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self,
    weilDifferentialSpaceModule_smul_eq hF,
    weilCartier_zpow_weilDifferentialOfSeparating hF p hx j]
  split_ifs <;> simp [weilDifferentialSpaceModule_smul_eq hF]

/-- Explicit form of `kaehlerCartier_zpow_smul_D` when `j + 1 = p * s`. -/
theorem kaehlerCartier_zpow_smul_D_eq_of_eq_mul (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p] {x : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] {j s : ℤ}
    (hjs : j + 1 = (p : ℤ) * s) :
    kaehlerCartier hF hex p (x ^ j • D k F x) = x ^ (s - 1) • D k F x := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [kaehlerCartier_zpow_smul_D hF hex p hx j,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨s, hjs⟩).elim, hjs,
    Int.mul_ediv_cancel_left s hp_pos.ne']

/-- Natural-number exponent specialization of `kaehlerCartier_zpow_smul_D`. -/
theorem kaehlerCartier_pow_nat_smul_D (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p] {x : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (m : ℕ) :
    kaehlerCartier hF hex p (x ^ m • D k F x) =
      if m % p = p - 1 then x ^ ((m + 1) / p - 1) • D k F x else 0 := by
  let _ := weilDifferentialSpaceModule hF
  apply (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).injective
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier, LinearEquiv.map_smul,
    kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self,
    weilDifferentialSpaceModule_smul_eq hF,
    weilCartier_pow_nat_weilDifferentialOfSeparating hF p hx m]
  split_ifs <;> simp [weilDifferentialSpaceModule_smul_eq hF]

end ZPowFormula

section CartierFixedPoints

private def bellPoly : ℕ → MvPolynomial ℕ ℤ
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℕ) : MvPolynomial ℕ ℤ) * MvPolynomial.X k * bellPoly (n - k)

private lemma bellPoly_zero : bellPoly 0 = 1 := by rw [bellPoly]

private lemma bellPoly_succ (n : ℕ) :
    bellPoly (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℕ) : MvPolynomial ℕ ℤ) * MvPolynomial.X k * bellPoly (n - k) := by
  rw [bellPoly]

private lemma bellPoly_prime_congr (p : ℕ) [Fact p.Prime] :
    ∃ W : MvPolynomial ℕ ℤ,
      (((p - 1).factorial ^ p : ℕ) : MvPolynomial ℕ ℤ) * bellPoly p =
        (((p - 1).factorial ^ p : ℕ) : MvPolynomial ℕ ℤ) *
            (MvPolynomial.X (p - 1) + MvPolynomial.X 0 ^ p) +
          (p : MvPolynomial ℕ ℤ) * W := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_one_le : 1 ≤ p := (Fact.out : p.Prime).one_le
  let A := MvPolynomial ℕ ℚ
  let φ : MvPolynomial ℕ ℤ →+* A := MvPolynomial.map (Int.castRingHom ℚ)
  have hφ_inj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
  let Q : ℕ → A := fun n ↦ φ (bellPoly n)
  let c : ℕ := (p - 1).factorial
  let G₀ : Polynomial A := ∑ n ∈ Finset.range (p + 1),
    Polynomial.C (MvPolynomial.C ((n.factorial : ℚ)⁻¹) * Q n) * Polynomial.X ^ n
  let L : Polynomial A := ∑ k ∈ Finset.range p,
    Polynomial.C (MvPolynomial.C ((k.factorial : ℚ)⁻¹) * MvPolynomial.X k) * Polynomial.X ^ k
  let Ht : Polynomial A := ∑ k ∈ Finset.range p,
    Polynomial.C (MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹) * MvPolynomial.X k) * Polynomial.X ^ k
  let H : Polynomial A := Polynomial.X * Ht
  let G₁ : Polynomial A := ∑ m ∈ Finset.range (p + 1),
    Polynomial.C (MvPolynomial.C ((m.factorial : ℚ)⁻¹)) * H ^ m
  have hG₀_coeff (n : ℕ) :
      G₀.coeff n = if n < p + 1 then MvPolynomial.C ((n.factorial : ℚ)⁻¹) * Q n else 0 := by
    dsimp only [G₀]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < p + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, Finset.sum_eq_single n]
      · simp
      · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h.symm).elim
      · exact fun h ↦ (h (Finset.mem_range.mpr hn)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
      exact Finset.sum_eq_zero fun b hb ↦
        ite_eq_right_iff.mpr fun h ↦ (hn (h ▸ Finset.mem_range.mp hb)).elim
  have hL_coeff (k : ℕ) :
      L.coeff k = if k < p then MvPolynomial.C ((k.factorial : ℚ)⁻¹) * MvPolynomial.X k else 0 := by
    dsimp only [L]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < p
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, Finset.sum_eq_single k]
      · simp
      · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h.symm).elim
      · exact fun h ↦ (h (Finset.mem_range.mpr hk)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      exact Finset.sum_eq_zero fun b hb ↦
        ite_eq_right_iff.mpr fun h ↦ (hk (h ▸ Finset.mem_range.mp hb)).elim
  have hHt_coeff (k : ℕ) :
      Ht.coeff k =
        if k < p then MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹) * MvPolynomial.X k else 0 := by
    dsimp only [Ht]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < p
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, Finset.sum_eq_single k]
      · simp
      · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h.symm).elim
      · exact fun h ↦ (h (Finset.mem_range.mpr hk)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      exact Finset.sum_eq_zero fun b hb ↦
        ite_eq_right_iff.mpr fun h ↦ (hk (h ▸ Finset.mem_range.mp hb)).elim
  have hH_sum : H = ∑ k ∈ Finset.range p,
      Polynomial.C (MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹) * MvPolynomial.X k) *
        Polynomial.X ^ (k + 1) := by
    dsimp only [H, Ht]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']; ring
  have hH_deriv : Polynomial.derivative H = L := by
    rw [hH_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    have hfac : (((k + 1).factorial : ℚ)⁻¹) * ((k + 1 : ℕ) : ℚ) = (k.factorial : ℚ)⁻¹ := by
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk1, hkf]
    have hC : MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹) * MvPolynomial.X k *
          ((k + 1 : ℕ) : A) =
        MvPolynomial.C (k.factorial : ℚ)⁻¹ * MvPolynomial.X k := by
      rw [mul_right_comm, ← MvPolynomial.C_eq_natCast, ← map_mul, hfac]
    rw [hC]
  have hG₁_deriv : Polynomial.derivative G₁ =
      L * (G₁ - Polynomial.C (MvPolynomial.C ((p.factorial : ℚ)⁻¹)) * H ^ p) := by
    dsimp only [G₁]
    conv_lhs => rw [Finset.sum_range_succ', map_add]
    conv_rhs => rw [Finset.sum_range_succ, add_sub_cancel_right]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
      Polynomial.derivative_one, add_zero, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, hH_deriv]
    have hfac : (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hm1, hmf]
    have hC : Polynomial.C (MvPolynomial.C (((m + 1).factorial : ℚ)⁻¹)) *
          ((m + 1 : ℕ) : Polynomial A) =
        Polynomial.C (MvPolynomial.C ((m.factorial : ℚ)⁻¹)) := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
        show ((m + 1 : ℕ) : A) = MvPolynomial.C ((m + 1 : ℕ) : ℚ) by simp, ← map_mul, hfac]
    calc Polynomial.C (MvPolynomial.C (((m + 1).factorial : ℚ)⁻¹)) *
            (((m + 1 : ℕ) : Polynomial A) * H ^ m * L)
        = (Polynomial.C (MvPolynomial.C (((m + 1).factorial : ℚ)⁻¹)) *
            ((m + 1 : ℕ) : Polynomial A)) * H ^ m * L := by ring
      _ = Polynomial.C (MvPolynomial.C ((m.factorial : ℚ)⁻¹)) * H ^ m * L := by rw [hC]
      _ = L * (Polynomial.C (MvPolynomial.C ((m.factorial : ℚ)⁻¹)) * H ^ m) := by ring
  have hG₁_rec (n : ℕ) (hn : n < p) :
      G₁.coeff (n + 1) * ((n + 1 : ℕ) : A) = (L * G₁).coeff n := by
    rw [Nat.cast_add, Nat.cast_one, ← Polynomial.coeff_derivative, hG₁_deriv, mul_sub,
      Polynomial.coeff_sub]
    have hvan : (L * (Polynomial.C (MvPolynomial.C ((p.factorial : ℚ)⁻¹)) * H ^ p)).coeff n =
        0 := by
      have hHp : H ^ p = Ht ^ p * Polynomial.X ^ p := by
        dsimp only [H]; rw [mul_pow, mul_comm]
      rw [hHp, show L * (Polynomial.C (MvPolynomial.C ((p.factorial : ℚ)⁻¹)) *
            (Ht ^ p * Polynomial.X ^ p)) =
          (L * Polynomial.C (MvPolynomial.C ((p.factorial : ℚ)⁻¹)) * Ht ^ p) *
            Polynomial.X ^ p by ring,
        Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ by omega]
    rw [hvan, sub_zero]
  have hG₀_rec (n : ℕ) (hn : n < p) :
      G₀.coeff (n + 1) * ((n + 1 : ℕ) : A) = (L * G₀).coeff n := by
    rw [hG₀_coeff (n + 1), ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k j ↦ L.coeff k * G₀.coeff j) n]
    have hQsucc : Q (n + 1) = ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℕ) : A) * MvPolynomial.X k * Q (n - k) := by
      dsimp only [Q]
      rw [bellPoly_succ, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [φ]
      rw [map_mul, map_mul, map_natCast, MvPolynomial.map_X]
    have hfac_step : MvPolynomial.C (((n + 1).factorial : ℚ)⁻¹) * Q (n + 1) * ((n + 1 : ℕ) : A) =
        MvPolynomial.C ((n.factorial : ℚ)⁻¹) * Q (n + 1) := by
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [mul_right_comm, show ((n + 1 : ℕ) : A) = MvPolynomial.C ((n + 1 : ℕ) : ℚ) by simp,
        ← map_mul, Nat.factorial_succ, Nat.cast_mul]
      congr 1; congr 1; field_simp [hn1, hnf]
    rw [hfac_step, hQsucc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hL_coeff k, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
      hG₀_coeff (n - k), ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
    have hchoose : (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) =
        (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
      have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h3 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hmul : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
      field_simp [h1, h2, h3]; linarith
    have hC : MvPolynomial.C ((n.factorial : ℚ)⁻¹) * ((n.choose k : ℕ) : A) =
        MvPolynomial.C ((k.factorial : ℚ)⁻¹) * MvPolynomial.C (((n - k).factorial : ℚ)⁻¹) := by
      rw [show ((n.choose k : ℕ) : A) = MvPolynomial.C (n.choose k : ℚ) by simp, ← map_mul,
        ← map_mul, hchoose]
    calc MvPolynomial.C ((n.factorial : ℚ)⁻¹) *
            (((n.choose k : ℕ) : A) * MvPolynomial.X k * Q (n - k))
        = (MvPolynomial.C ((n.factorial : ℚ)⁻¹) * ((n.choose k : ℕ) : A)) *
            MvPolynomial.X k * Q (n - k) := by ring
      _ = MvPolynomial.C ((k.factorial : ℚ)⁻¹) * MvPolynomial.C (((n - k).factorial : ℚ)⁻¹) *
            MvPolynomial.X k * Q (n - k) := by rw [hC]
      _ = MvPolynomial.C ((k.factorial : ℚ)⁻¹) * MvPolynomial.X k *
            (MvPolynomial.C (((n - k).factorial : ℚ)⁻¹) * Q (n - k)) := by ring
  have hG_coeff_eq : ∀ n, n ≤ p → G₀.coeff n = G₁.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases n with _ | n
      · rw [hG₀_coeff 0, ite_eq_left_iff.mpr fun h ↦ (h (Nat.succ_pos p)).elim]
        dsimp only [Q, G₁]
        rw [bellPoly_zero, map_one, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul,
          ← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ']
        have hzero : ∀ m, (Polynomial.lcoeff A 0)
            (Polynomial.C (MvPolynomial.C (((m + 1).factorial : ℚ)⁻¹)) * H ^ (m + 1)) = 0 :=
          fun m ↦ by
            rw [Polynomial.lcoeff_apply]
            dsimp only [H]
            rw [mul_pow, pow_succ', show Polynomial.C (MvPolynomial.C (((m + 1).factorial : ℚ)⁻¹)) *
                (Polynomial.X * Polynomial.X ^ m * Ht ^ (m + 1)) =
              Polynomial.X * (Polynomial.C (MvPolynomial.C (((m + 1).factorial : ℚ)⁻¹)) *
                Polynomial.X ^ m * Ht ^ (m + 1)) by ring, Polynomial.coeff_X_mul_zero]
        simp [hzero]
      · have hn_lt : n < p := Nat.lt_of_succ_le hn
        have hmul_eq : (L * G₀).coeff n = (L * G₁).coeff n := by
          rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun xy hxy ↦ ?_
          have hle : xy.2 ≤ n := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; omega
          rw [ih xy.2 (by omega) (by omega)]
        have hstep : G₀.coeff (n + 1) * ((n + 1 : ℕ) : A) =
            G₁.coeff (n + 1) * ((n + 1 : ℕ) : A) := by
          rw [hG₀_rec n hn_lt, hmul_eq, ← hG₁_rec n hn_lt]
        have hinv := congrArg (· * MvPolynomial.C (((n + 1 : ℕ) : ℚ)⁻¹)) hstep
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hcancel : ((n + 1 : ℕ) : A) * MvPolynomial.C (((n + 1 : ℕ) : ℚ)⁻¹) = 1 := by
          rw [show ((n + 1 : ℕ) : A) = MvPolynomial.C ((n + 1 : ℕ) : ℚ) by simp, ← map_mul,
            mul_inv_cancel₀ hn1, map_one]
        simpa only [mul_assoc, hcancel, mul_one] using hinv
  have hGp : MvPolynomial.C ((p.factorial : ℚ)⁻¹) * Q p =
      ∑ m ∈ Finset.range (p + 1), MvPolynomial.C ((m.factorial : ℚ)⁻¹) * (H ^ m).coeff p := by
    have h := hG_coeff_eq p le_rfl
    rw [hG₀_coeff p, ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_self p)).elim] at h
    rw [h]
    dsimp only [G₁]
    rw [← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Polynomial.coeff_C_mul _
  have hH_pow_coeff (m : ℕ) (hm : m ≤ p) : (H ^ m).coeff p = (Ht ^ m).coeff (p - m) := by
    dsimp only [H]
    rw [mul_pow, mul_comm, Polynomial.coeff_mul_X_pow',
      ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
  have hterm0 : MvPolynomial.C (((0 : ℕ).factorial : ℚ)⁻¹) * (H ^ 0).coeff p = 0 := by
    rw [pow_zero, Polynomial.coeff_one, ite_eq_right (fun h ↦ (hp_pos.ne' h).elim), mul_zero]
  have hterm1 : MvPolynomial.C (((1 : ℕ).factorial : ℚ)⁻¹) * (H ^ 1).coeff p =
      MvPolynomial.C ((p.factorial : ℚ)⁻¹) * MvPolynomial.X (p - 1) := by
    rw [hH_pow_coeff 1 hp_one_le, pow_one, hHt_coeff (p - 1),
      ite_eq_left_iff.mpr fun h ↦ (h (Nat.sub_lt hp_pos one_pos)).elim,
      Nat.sub_add_cancel hp_one_le, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul]
  have htermp : MvPolynomial.C ((p.factorial : ℚ)⁻¹) * (H ^ p).coeff p =
      MvPolynomial.C ((p.factorial : ℚ)⁻¹) * MvPolynomial.X 0 ^ p := by
    rw [hH_pow_coeff p le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hHt_coeff 0,
      ite_eq_left_iff.mpr fun h ↦ (h hp_pos).elim, zero_add, Nat.factorial_one, Nat.cast_one,
      inv_one, map_one, one_mul]
  let Hlt : Polynomial A := ∑ k ∈ Finset.range (p - 1),
    Polynomial.C (MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹) * MvPolynomial.X k) * Polynomial.X ^ k
  have hHt_split : Ht = Hlt + Polynomial.C (MvPolynomial.C ((p.factorial : ℚ)⁻¹) *
      MvPolynomial.X (p - 1)) * Polynomial.X ^ (p - 1) := by
    dsimp only [Ht, Hlt]
    conv_lhs => rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp_one_le).symm,
      Finset.sum_range_succ, Nat.sub_add_cancel hp_one_le]
  let HZ : Polynomial (MvPolynomial ℕ ℤ) := ∑ k ∈ Finset.range (p - 1),
    Polynomial.C (((c / (k + 1).factorial : ℕ) : MvPolynomial ℕ ℤ) * MvPolynomial.X k) *
      Polynomial.X ^ k
  have hHZ_map : Polynomial.map φ HZ = Polynomial.C (MvPolynomial.C (c : ℚ)) * Hlt := by
    dsimp only [HZ, Hlt]
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    have hdvd : (k + 1).factorial ∣ c := Nat.factorial_dvd_factorial (by omega)
    have hdiv : ((c / (k + 1).factorial : ℕ) : ℚ) =
        (c : ℚ) * (((k + 1).factorial : ℚ)⁻¹) := by
      have hkf : ((k + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hmul : ((c / (k + 1).factorial : ℕ) : ℚ) * ((k + 1).factorial : ℚ) = (c : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      field_simp [hkf]; linarith
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ← mul_assoc,
      ← Polynomial.C_mul]
    congr 1; congr 1
    dsimp only [φ]
    rw [map_mul, map_natCast, MvPolynomial.map_X, ← MvPolynomial.C_eq_natCast, hdiv, map_mul,
      mul_assoc]
  have hHt_pow_eq (m : ℕ) (hm2 : 2 ≤ m) (hmp : m < p) :
      (Ht ^ m).coeff (p - m) = (Hlt ^ m).coeff (p - m) := by
    rw [hHt_split]
    have haux : ∀ r j, j < p - 1 →
        ((Hlt + Polynomial.C (MvPolynomial.C ((p.factorial : ℚ)⁻¹) * MvPolynomial.X (p - 1)) *
          Polynomial.X ^ (p - 1)) ^ r).coeff j = (Hlt ^ r).coeff j := by
      intro r
      induction r with
      | zero => intro _ _; simp
      | succ r ih =>
        intro j hj
        rw [pow_succ, pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc,
          Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ by omega, add_zero,
          Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
        rw [ih xy.1 (by omega)]
    exact haux m (p - m) (by omega)
  have hmid_split :
      ∑ m ∈ Finset.range (p + 1), MvPolynomial.C ((m.factorial : ℚ)⁻¹) * (H ^ m).coeff p =
        MvPolynomial.C ((p.factorial : ℚ)⁻¹) * (MvPolynomial.X (p - 1) + MvPolynomial.X 0 ^ p) +
          ∑ m ∈ Finset.Ico 2 p, MvPolynomial.C ((m.factorial : ℚ)⁻¹) * (Hlt ^ m).coeff (p - m) := by
    rw [Finset.sum_range_succ, htermp]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hrange_eq : Finset.range p = insert 0 (insert 1 (Finset.Ico 2 p)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hterm0, hterm1,
      zero_add]
    have hmid : ∑ m ∈ Finset.Ico 2 p, MvPolynomial.C ((m.factorial : ℚ)⁻¹) * (H ^ m).coeff p =
        ∑ m ∈ Finset.Ico 2 p, MvPolynomial.C ((m.factorial : ℚ)⁻¹) * (Hlt ^ m).coeff (p - m) :=
      Finset.sum_congr rfl fun m hm ↦ by
        obtain ⟨hm2, hmp⟩ := Finset.mem_Ico.mp hm
        rw [hH_pow_coeff m (le_of_lt hmp), hHt_pow_eq m hm2 hmp]
    rw [hmid]; ring
  rw [hmid_split] at hGp
  let W : MvPolynomial ℕ ℤ := ∑ m ∈ Finset.Ico 2 p,
    (((c / m.factorial * c ^ (p - m) : ℕ) : MvPolynomial ℕ ℤ) * (HZ ^ m).coeff (p - m))
  refine ⟨W, hφ_inj ?_⟩
  have hscaled := congrArg (fun z ↦ MvPolynomial.C ((p.factorial : ℚ) * (c : ℚ) ^ p) * z) hGp
  have hp_fac_ne : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hcancel_p : (MvPolynomial.C ((p.factorial : ℚ) * (c : ℚ) ^ p) : A) *
      MvPolynomial.C ((p.factorial : ℚ)⁻¹) = MvPolynomial.C ((c : ℚ) ^ p) := by
    rw [← map_mul, mul_right_comm, mul_inv_cancel₀ hp_fac_ne, one_mul]
  rw [← mul_assoc, hcancel_p, mul_add, ← mul_assoc, hcancel_p, Finset.mul_sum] at hscaled
  have hLHS : φ ((((p - 1).factorial ^ p : ℕ) : MvPolynomial ℕ ℤ) * bellPoly p) =
      MvPolynomial.C ((c : ℚ) ^ p) * Q p := by
    change φ (((c ^ p : ℕ) : MvPolynomial ℕ ℤ) * bellPoly p) = _
    dsimp only [φ, Q]
    rw [map_mul, map_natCast, Nat.cast_pow, ← MvPolynomial.C_eq_natCast, ← map_pow]
  have hRHS1 : φ ((((p - 1).factorial ^ p : ℕ) : MvPolynomial ℕ ℤ) *
        (MvPolynomial.X (p - 1) + MvPolynomial.X 0 ^ p)) =
      MvPolynomial.C ((c : ℚ) ^ p) * (MvPolynomial.X (p - 1) + MvPolynomial.X 0 ^ p) := by
    change φ (((c ^ p : ℕ) : MvPolynomial ℕ ℤ) *
        (MvPolynomial.X (p - 1) + MvPolynomial.X 0 ^ p)) = _
    dsimp only [φ]
    rw [map_mul, map_add, map_pow, map_natCast, MvPolynomial.map_X, MvPolynomial.map_X,
      Nat.cast_pow, ← MvPolynomial.C_eq_natCast, ← map_pow]
  have hRHS2 : φ ((p : MvPolynomial ℕ ℤ) * W) =
      ∑ m ∈ Finset.Ico 2 p,
        MvPolynomial.C ((p.factorial : ℚ) * (c : ℚ) ^ p) *
          (MvPolynomial.C ((m.factorial : ℚ)⁻¹) * (Hlt ^ m).coeff (p - m)) := by
    dsimp only [W]
    rw [map_mul, map_natCast, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, hmp⟩ := Finset.mem_Ico.mp hm
    have hcoeff_map : φ ((HZ ^ m).coeff (p - m)) =
        MvPolynomial.C ((c : ℚ) ^ m) * (Hlt ^ m).coeff (p - m) := by
      rw [← Polynomial.coeff_map, Polynomial.map_pow, hHZ_map, mul_pow, ← Polynomial.C_pow,
        Polynomial.coeff_C_mul, ← map_pow]
    have hdvd : m.factorial ∣ c := Nat.factorial_dvd_factorial (by omega)
    have hmf_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpfac : (p.factorial : ℚ) = (p : ℚ) * (c : ℚ) := by
      dsimp only [c]
      conv_lhs => rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp_one_le).symm,
        Nat.factorial_succ, Nat.sub_add_cancel hp_one_le]
      push_cast; ring
    have hq_eq : (p : ℚ) * ((c / m.factorial * c ^ (p - m) : ℕ) : ℚ) * (c : ℚ) ^ m =
        (p.factorial : ℚ) * (c : ℚ) ^ p * (m.factorial : ℚ)⁻¹ := by
      have hdiv : ((c / m.factorial : ℕ) : ℚ) * (m.factorial : ℚ) = (c : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hcp : (c : ℚ) ^ (p - m) * (c : ℚ) ^ m = (c : ℚ) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmp)]
      push_cast
      rw [hpfac]
      field_simp [hmf_ne]
      calc ((c / m.factorial : ℕ) : ℚ) * (c : ℚ) ^ (p - m) * (c : ℚ) ^ m * (m.factorial : ℚ)
          = (((c / m.factorial : ℕ) : ℚ) * (m.factorial : ℚ)) *
              ((c : ℚ) ^ (p - m) * (c : ℚ) ^ m) := by ring
        _ = (c : ℚ) * (c : ℚ) ^ p := by rw [hdiv, hcp]
    rw [map_mul, map_natCast, hcoeff_map, ← mul_assoc, ← mul_assoc]
    have hC_lhs : (p : A) * ((c / m.factorial * c ^ (p - m) : ℕ) : A) *
        MvPolynomial.C ((c : ℚ) ^ m) =
        MvPolynomial.C ((p.factorial : ℚ) * (c : ℚ) ^ p) *
          MvPolynomial.C ((m.factorial : ℚ)⁻¹) := by
      rw [← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_eq_natCast, ← map_mul, ← map_mul,
        ← map_mul, hq_eq]
    rw [hC_lhs, mul_assoc]
  rw [RingHom.map_add, hLHS, hRHS1, hRHS2]
  exact hscaled

private lemma iterate_derivation_pow_char_mul {k F : Type*} [CommRing k] [CommRing F]
    [Algebra k F] (p : ℕ) [CharP F p] (δ : Derivation k F F) (n : ℕ) (c y : F) :
    δ^[n] (c ^ p * y) = c ^ p * δ^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, δ.leibniz,
      Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul,
      smul_zero, add_zero, smul_eq_mul]

private lemma iterate_derivativeOfSeparating_pow {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (n s : ℕ) :
    (derivativeOfSeparating hx)^[n] (x ^ s) = (s.descFactorial n : F) * x ^ (s - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hnat : (derivativeOfSeparating hx) ((s.descFactorial n : F) * x ^ (s - n)) =
        (s.descFactorial n : F) * (derivativeOfSeparating hx) (x ^ (s - n)) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hnat]
    by_cases hle : s ≤ n
    · have hsub : s - n = 0 := Nat.sub_eq_zero_of_le hle
      have hdesc : s.descFactorial (n + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hsub, pow_zero, (derivativeOfSeparating hx).map_one_eq_zero, mul_zero, hdesc,
        Nat.cast_zero, zero_mul]
    · have hlt : n < s := Nat.lt_of_not_ge hle
      rw [Derivation.leibniz_pow, derivativeOfSeparating_self, smul_eq_mul, mul_one]
      simp only [nsmul_eq_mul]
      rw [Nat.sub_sub, Nat.descFactorial_succ, Nat.cast_mul]
      ring

private lemma iterate_derivativeOfSeparating_pred_eq {k F : Type*} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (f : F) :
    (derivativeOfSeparating hx)^[p - 1] f =
      -(separatingPBasisCoeff hF p (x := x) f
        ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩) ^ p := by
  have : CharP F p := charP_of_injective_algebraMap' k p
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hadd : ∀ m (u v : F), (derivativeOfSeparating hx)^[m] (u + v) =
      (derivativeOfSeparating hx)^[m] u + (derivativeOfSeparating hx)^[m] v := fun m ↦ by
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro u v
      rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  have hsum : ∀ (s : Finset (Fin p)) (g : Fin p → F),
      (derivativeOfSeparating hx)^[p - 1] (∑ i ∈ s, g i) =
        ∑ i ∈ s, (derivativeOfSeparating hx)^[p - 1] (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : ∀ m, (derivativeOfSeparating hx)^[m] 0 = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
      exact h0 (p - 1)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_lhs => rw [← sum_separatingPBasisCoeff_pow_mul_eq hF p (x := x) f]
  have hsum_univ := hsum Finset.univ
    (fun s : Fin p ↦ separatingPBasisCoeff hF p (x := x) f s ^ p * x ^ (s : ℕ))
  rw [hsum_univ]
  let smax : Fin p := ⟨p - 1, Nat.sub_lt hp_pos one_pos⟩
  rw [Finset.sum_eq_single smax]
  · rw [iterate_derivation_pow_char_mul p, iterate_derivativeOfSeparating_pow hx,
      Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    have hwilson : (((p - 1).factorial : ℕ) : F) = -1 := by
      simpa only [map_natCast, map_neg, map_one] using
        congrArg (ZMod.castHom (dvd_refl p) F) (ZMod.wilsons_lemma p)
    rw [hwilson, mul_neg_one]
  · intro s _ hs
    have hlt : (s : ℕ) < p - 1 :=
      lt_of_le_of_ne (Nat.le_sub_one_of_lt s.isLt) fun h ↦ hs (Fin.ext h)
    rw [iterate_derivation_pow_char_mul p, iterate_derivativeOfSeparating_pow hx,
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ smax)).elim

private lemma iterate_add_mul_leibniz {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (δ : Derivation k F F) (g : F) :
    let L : F → F := fun u ↦ δ u + g * u
    ∀ (n : ℕ) (u : F),
      L^[n] u = ∑ i ∈ Finset.range (n + 1), (n.choose i : F) * δ^[i] u * L^[n - i] 1 := by
  intro L n
  induction n with
  | zero => intro u; simp
  | succ n ih =>
    intro u
    have hL_add : ∀ a b : F, L (a + b) = L a + L b := fun a b ↦ by
      dsimp only [L]; rw [map_add, mul_add]; ring
    have hL_sum : ∀ (s : Finset ℕ) (f : ℕ → F),
        L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [L]
      | insert a s ha ihs => rw [Finset.sum_insert ha, hL_add, ihs, Finset.sum_insert ha]
    have hstep (i : ℕ) :
        L ((n.choose i : F) * δ^[i] u * L^[n - i] 1) =
          (n.choose i : F) * δ^[i + 1] u * L^[n - i] 1 +
            (n.choose i : F) * δ^[i] u * L^[n - i + 1] 1 := by
      dsimp only [L]
      rw [mul_assoc, ← nsmul_eq_mul (n.choose i), map_nsmul, nsmul_eq_mul, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, ← Function.iterate_succ_apply' δ i u,
        Function.iterate_succ_apply' L (n - i) 1]
      dsimp only [L]; ring
    have hL_step := hL_sum (Finset.range (n + 1))
      (fun i ↦ (n.choose i : F) * δ^[i] u * L^[n - i] 1)
    rw [Function.iterate_succ_apply', ih u, hL_step,
      Finset.sum_congr rfl fun i _ ↦ hstep i, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i ↦ (n.choose i : F) * δ^[i + 1] u * L^[n - i] 1) n,
      Finset.sum_range_succ' (fun i ↦ (n.choose i : F) * δ^[i] u * L^[n - i + 1] 1) n]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
      Nat.sub_self, Function.iterate_zero, id_eq]
    rw [show ∀ a b c d : F, (a + b) + (c + d) = ((a + c) + d) + b from fun _ _ _ _ ↦ by ring,
      ← Finset.sum_add_distrib]
    refine congrArg (fun s ↦ (s + u * L^[n + 1] 1) + δ^[n + 1] u * 1)
      (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hi' : i < n := Finset.mem_range.mp hi
    rw [show n - (i + 1) + 1 = n - i by omega, show n + 1 - (i + 1) = n - i by omega,
      Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma aeval_bellPoly_eq_iterate {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (δ : Derivation k F F) (g : F) (n : ℕ) :
    MvPolynomial.aeval (fun i ↦ δ^[i] g) (bellPoly n) = (fun u ↦ δ u + g * u)^[n] 1 := by
  let L : F → F := fun u ↦ δ u + g * u
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [bellPoly_zero]
    · rw [bellPoly_succ, map_sum]
      have hL1 : L 1 = g := by dsimp only [L]; rw [δ.map_one_eq_zero, mul_one, zero_add]
      rw [Function.iterate_succ_apply, iterate_add_mul_leibniz δ g n (L 1), hL1]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_mul, map_natCast, MvPolynomial.aeval_X, ih (n - i) (by omega)]

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

/-- **Fixed points of the Kähler Cartier operator**: `kaehlerCartier hF hex p ω = ω` if and only
if `ω` is a logarithmic differential `h⁻¹ • D k F h` for some nonzero `h : F`. -/
theorem kaehlerCartier_eq_self_iff_exists_inv_smul_D (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p] (ω : Ω[F⁄k]) :
    kaehlerCartier hF hex p ω = ω ↔ ∃ h : F, h ≠ 0 ∧ ω = h⁻¹ • D k F h := by
  have : CharP F p := charP_of_injective_algebraMap' k p
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_one_le : 1 ≤ p := (Fact.out : p.Prime).one_le
  constructor
  · intro hfix
    obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    let _ := hsep
    let δ := derivativeOfSeparating hx
    let f : F := (kaehlerBasisOfSeparating hx).coord () ω
    have hω : f • D k F x = ω := by
      have h := (kaehlerBasisOfSeparating hx).sum_repr ω
      rwa [Fintype.sum_unique, kaehlerBasisOfSeparating_apply] at h
    have hC := hfix
    rw [← hω, kaehlerCartier_smul_D_ofSeparating hF hex p hx f] at hC
    have hsmax : separatingPBasisCoeff hF p (x := x) f
        ⟨p - 1, Nat.sub_lt hp_pos one_pos⟩ = f := by
      have hsub : (separatingPBasisCoeff hF p (x := x) f
          ⟨p - 1, Nat.sub_lt hp_pos one_pos⟩ - f) • D k F x = 0 := by
        rw [sub_smul, hC, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (D_ne_zero_of_separating hx))
    have hδf : δ^[p - 1] f = -(f ^ p) := by
      rw [iterate_derivativeOfSeparating_pred_eq hF p hx f, hsmax]
    let g : F := -f
    let L : F → F := fun u ↦ δ u + g * u
    have hδneg : ∀ m (u : F), δ^[m] (-u) = -(δ^[m] u) := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro u
        rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']
    have hLp : L^[p] 1 = 0 := by
      obtain ⟨W, hW⟩ := bellPoly_prime_congr p
      have hev := congrArg (MvPolynomial.aeval (fun i ↦ δ^[i] g)) hW
      simp only [map_mul, map_add, map_pow, map_natCast, MvPolynomial.aeval_X,
        aeval_bellPoly_eq_iterate δ g p, CharP.cast_eq_zero F p, zero_mul, add_zero,
        Function.iterate_zero, id_eq] at hev
      have hwilson : (((p - 1).factorial : ℕ) : F) = -1 := by
        simpa only [map_natCast, map_neg, map_one] using
          congrArg (ZMod.castHom (dvd_refl p) F) (ZMod.wilsons_lemma p)
      have hc_ne : (((p - 1).factorial ^ p : ℕ) : F) ≠ 0 := by
        rw [Nat.cast_pow, hwilson]
        exact pow_ne_zero p (neg_ne_zero.mpr one_ne_zero)
      have hP_eq : L^[p] 1 = δ^[p - 1] g + g ^ p := mul_left_cancel₀ hc_ne hev
      have hneg_pow : (-f) ^ p = -(f ^ p) := by
        have h := sub_pow_char (0 : F) f (p := p)
        simpa [zero_pow (Fact.out : p.Prime).ne_zero] using h
      rw [hP_eq]
      dsimp only [g]
      rw [hδneg, hδf, hneg_pow, neg_neg, add_neg_cancel]
    have hex_m : ∃ m : ℕ, 0 < m ∧ L^[m] 1 = 0 := ⟨p, hp_pos, hLp⟩
    classical
    let m : ℕ := Nat.find hex_m
    have hm_pos : 0 < m := (Nat.find_spec hex_m).1
    have hm_zero : L^[m] 1 = 0 := (Nat.find_spec hex_m).2
    let h : F := L^[m - 1] 1
    have hh_ne : h ≠ 0 := by
      by_cases hm1 : m = 1
      · simp [h, hm1]
      · exact fun h0 ↦ Nat.find_min hex_m (Nat.sub_lt hm_pos one_pos) ⟨by omega, h0⟩
    have hLh : L h = 0 := by
      dsimp only [h]
      rw [← Function.iterate_succ_apply' L (m - 1) 1, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm_pos]
      exact hm_zero
    have hδh : δ h = f * h := by
      dsimp only [L, g] at hLh
      rw [neg_mul] at hLh
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hLh)
    refine ⟨h, hh_ne, ?_⟩
    rw [← hω, ← derivativeOfSeparating_smul_D hx h, smul_smul]
    congr 1
    change f = h⁻¹ * δ h
    rw [hδh, mul_left_comm, inv_mul_cancel₀ hh_ne, mul_one]
  · rintro ⟨h, hh, rfl⟩
    have hinv : h⁻¹ = (h⁻¹) ^ p * h ^ (p - 1) := by
      conv_rhs => arg 1; rw [← Nat.sub_add_cancel hp_one_le, pow_succ']
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hh, one_pow, mul_one]
    conv_lhs => rw [hinv, mul_smul]
    rw [kaehlerCartier_pow_smul, kaehlerCartier_pow_pred_smul_D]

/-- **Fixed points of the Weil Cartier operator**: `weilCartier p ω = ω` if and only if `ω` is a
logarithmic differential `(h⁻¹ * dh/dx) · dx` for some nonzero `h : F`. -/
theorem weilCartier_eq_self_iff_exists_inv_mul_derivativeOfSeparating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (ω : ↥(weilDifferentialSpace k F)) :
    weilCartier p ω = ω ↔
      ∃ h : F, h ≠ 0 ∧
        ω = weilDifferentialSpaceMul hF (h⁻¹ * derivativeOfSeparating hx h)
          (weilDifferentialOfSeparating hF hx) := by
  let _ := weilDifferentialSpaceModule hF
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
  have he : weilCartier p ω = ω ↔ kaehlerCartier hF hex p (e.symm ω) = e.symm ω := by
    have hcomm := kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier
      hF hex p hx (e.symm ω)
    rw [LinearEquiv.apply_symm_apply] at hcomm
    constructor
    · intro h
      apply e.injective
      rw [hcomm, h, LinearEquiv.apply_symm_apply]
    · intro h
      rw [← hcomm, h, LinearEquiv.apply_symm_apply]
  rw [he, kaehlerCartier_eq_self_iff_exists_inv_smul_D hF hex p]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ⟨fun hh ↦ ?_, fun hω ↦ ?_⟩
  · have := congrArg e hh
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
      kaehlerDifferentialEquivWeilDifferentialOfSeparating_D, smul_smul,
      weilDifferentialSpaceModule_smul_eq hF] at this
    exact this
  · apply e.injective
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
      kaehlerDifferentialEquivWeilDifferentialOfSeparating_D, smul_smul,
      weilDifferentialSpaceModule_smul_eq hF, hω]

end CartierFixedPoints

section Witnesses

/-- **Concrete `RatFunc (ZMod 5)` witness**: the Kähler Cartier operator in characteristic `5`
annihilates `D (ZMod 5) (RatFunc (ZMod 5)) X` and fixes `X⁻¹ • D (ZMod 5) (RatFunc (ZMod 5)) X`. -/
theorem kaehlerCartier_ratFunc_zmod5_witness :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let k := ZMod 5
    let F := RatFunc k
    let hF := IsFunctionField.ratFunc k
    let hex := isIntegrallyClosedIn_ratFunc (k := k)
    let x : F := RatFunc.X
    kaehlerCartier hF hex 5 (D k F x) = 0 ∧
      kaehlerCartier hF hex 5 (x⁻¹ • D k F x) = x⁻¹ • D k F x := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let k := ZMod 5
  let F := RatFunc k
  let hF := IsFunctionField.ratFunc k
  let hex := isIntegrallyClosedIn_ratFunc (k := k)
  let x : F := RatFunc.X
  refine ⟨kaehlerCartier_D_eq_zero hF hex 5 x, ?_⟩
  exact (kaehlerCartier_eq_self_iff_exists_inv_smul_D hF hex 5 (x⁻¹ • D k F x)).mpr
    ⟨x, RatFunc.X_ne_zero, rfl⟩

end Witnesses

end FunctionField.Cartier
