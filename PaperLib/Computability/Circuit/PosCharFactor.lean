/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Perfect
public import PaperLib.Computability.Circuit.ParameterizedRootPoly

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Constant-Depth Closure Under Factorization

This module establishes positive-characteristic constant-depth and formula closure under
multivariate polynomial factorization over algebraically closed extensions inside
`namespace PaperLib.Computability.Circuit`, proved under standard Lean axioms. For any perfect
field `F` of prime characteristic `p` (including all finite fields) and any algebraically closed
extension `L` of `F`:

1. If `g ∈ F[X_1, ..., X_n]` is an irreducible factor of `f` (`f ≠ 0`, `deg(f) ≤ d`) of exact
   multiplicity `p ^ ℓ * e` (`1 ≤ e`, `Nat.Coprime p e`, `f = g ^ (p ^ ℓ * e) * q`, `¬ g ∣ q`),
   then `g ^ (p ^ ℓ)` is computed over `L` by unbounded-fan-in formulas, unbounded-fan-in circuits,
   and binary arithmetic formulas of constant additive depth overhead and size `poly(d, n) * s`.
2. For an arbitrary divisor `g ∣ f`, there exists `ℓ ≤ Nat.log p d` such that `g ^ (p ^ ℓ)` is
   computed over `L` within the same complexity bounds.

## Main definitions

* `PaperLib.Computability.Circuit.charPFormulaCost`: polynomial size factor for
  positive-characteristic formula factor closure.
* `PaperLib.Computability.Circuit.charPCircuitCost`: polynomial wire-size factor for
  positive-characteristic constant-depth circuit factor closure.

## Main results

* `PaperLib.Computability.Circuit.exists_pderiv_ne_zero_of_irreducible_perfectField`: every
  irreducible multivariate polynomial over a perfect field has a nonzero partial derivative.
* `PaperLib.Computability.Circuit.exists_spFormula_pow_charP_isAlgClosed`,
  `PaperLib.Computability.Circuit.exists_spCircuit_pow_charP_isAlgClosed`: positive-characteristic
  closure for irreducible factors over an algebraically closed field.
* `PaperLib.Computability.Circuit.exists_spFormula_pow_charP_of_irreducible_dvd`,
  `PaperLib.Computability.Circuit.exists_spCircuit_pow_charP_of_irreducible_dvd`,
  `PaperLib.Computability.Circuit.exists_arithFormula_pow_charP_of_irreducible_dvd`:
  positive-characteristic closure for irreducible factors over a perfect base field `F` via an
  algebraically closed extension `L`.
* `PaperLib.Computability.Circuit.exists_spCircuit_pow_charP_of_dvd_log`: positive-characteristic
  closure for arbitrary divisors `g ∣ f` up to a `p ^ ℓ`-th power with `ℓ ≤ Nat.log p d`.

## References

* H. Furstenberg, *Algebraic functions over finite fields*, Journal of Algebra **7** (1967),
  271--277. `doi:10.1016/0021-8693(67)90061-0`.
* P. Sinha, *Factoring multivariate polynomials in small characteristic*, PhD thesis,
  Rutgers University, 2022.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial PaperLib.PowerSeries Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Nonvanishing partial derivatives and generic preprocessing over perfect fields -/

section PerfectFieldPreprocessing

/-- Polynomial node-count factor for positive-characteristic formula factor closure. -/
def charPFormulaCost (d : ℕ) : ℕ :=
  (d + 5) ^ 30

/-- Polynomial wire-size factor for positive-characteristic constant-depth circuit factor
closure. -/
def charPCircuitCost (d n : ℕ) : ℕ :=
  (d + n + 6) ^ 40

/-- Over any perfect field `F`, every irreducible multivariate polynomial `g` has at least one
nonzero partial derivative. -/
theorem exists_pderiv_ne_zero_of_irreducible_perfectField {F : Type*} [Field F] [PerfectField F]
    {n : ℕ} {g : MvPolynomial (Fin n) F} (hg : Irreducible g) :
    ∃ i₀ : Fin n, MvPolynomial.pderiv i₀ g ≠ 0 := by
  classical
  have hm1 : 1 ≤ g.totalDegree := by
    have hnu := hg.not_isUnit
    rw [isUnit_iff_totalDegree_eq_zero hg.ne_zero] at hnu
    omega
  obtain ⟨p, _instChar⟩ := CharP.exists F
  rcases eq_or_ne p 0 with rfl | hp0
  · have : CharZero F := CharP.charP_to_charZero F
    exact exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun k hk1 _ =>
      Nat.cast_ne_zero.mpr (by omega)
  · have _ : NeZero p := ⟨hp0⟩
    have _ : Fact p.Prime := CharP.char_is_prime_of_pos (R := F) p
    have hp_prime : p.Prime := Fact.out
    have _ : ExpChar F p := ExpChar.prime hp_prime
    have _ : PerfectRing F p := PerfectField.toPerfectRing p
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hdvd_exp : ∀ s ∈ g.support, ∀ i : Fin n, p ∣ s i := by
      intro s hs i
      rcases eq_or_ne (s i) 0 with hsi0 | hsi0
      · rw [hsi0]; exact dvd_zero p
      · have hsub : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
          ext j
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hji
          · subst hji; omega
          · omega
        have hc : (MvPolynomial.pderiv i g).coeff (s - Finsupp.single i 1) = 0 := by
          rw [hall i]; rfl
        have hd_i : (DFunLike.coe (s - Finsupp.single i 1) i : ℕ) = s i - 1 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hsi_eq : ((DFunLike.coe (s - Finsupp.single i 1) i : ℕ) : F) + 1 = (s i : F) := by
          rw [hd_i, ← Nat.cast_one (R := F), ← Nat.cast_add,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hsi0)]
        rw [coeff_pderiv, hsub, hsi_eq] at hc
        have hcast0 : ((s i : ℕ) : F) = 0 :=
          (mul_eq_zero.mp hc).resolve_left (mem_support_iff.mp hs)
        exact (CharP.cast_eq_zero_iff F p (s i)).mp hcast0
    let g_root : MvPolynomial (Fin n) F :=
      ∑ s ∈ g.support,
        monomial (s.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv F p).symm (g.coeff s))
    have hg_pow : g_root ^ p = g := by
      rw [← MvPolynomial.map_frobenius_expand p]
      dsimp only [g_root]
      rw [map_sum, map_sum]
      conv_rhs => rw [← g.support_sum_monomial_coeff]
      refine sum_congr rfl fun s hs => ?_
      rw [expand_monomial, map_monomial, frobenius_apply_frobeniusEquiv_symm]
      refine congrArg (fun u => monomial u _) ?_
      ext i
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply,
        Nat.mul_div_cancel' (hdvd_exp s hs i)]
    rw [← hg_pow] at hg
    exact not_irreducible_pow hp_prime.ne_one hg

private theorem perfectField_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L] :
    PerfectField L :=
  ⟨fun {f} hf => by
    have hndeg1 : f.natDegree = 1 := (IsAlgClosed.splits f).natDegree_eq_one_of_irreducible hf
    have hder_deg : f.derivative.natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_derivative_le f).trans (by omega))
    have hder_c0 : f.derivative.coeff 0 = f.leadingCoeff := by
      rw [Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one,
        Polynomial.leadingCoeff, hndeg1]
    have hder_eq : f.derivative = Polynomial.C f.leadingCoeff := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hder_deg, hder_c0]
    have hunit : IsUnit f.derivative := by
      rw [hder_eq]
      exact Polynomial.isUnit_C.mpr ((Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero).isUnit)
    obtain ⟨u, hu⟩ := hunit
    exact ⟨0, ↑u⁻¹, by rw [zero_mul, zero_add, ← hu, Units.inv_mul]⟩⟩

private theorem totalDegree_map_eq_of_injective {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  apply le_antisymm (totalDegree_map_le f p)
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  refine le_totalDegree (mem_support_iff.mpr ?_)
  rw [coeff_map]
  exact fun h0 => mem_support_iff.mp hs (hf (by simpa using h0))

/-- Over any perfect field `F` and algebraically closed extension `L / F`, any positive-degree
irreducible polynomial `g ∈ F[X]` and nonzero `q ∈ F[X]` with `¬ g ∣ q` admit valid affine
preprocessing vectors `a, b : Fin n → L` over `L`. -/
private theorem exists_valid_preproc_perfectField_ext {F L : Type*} [Field F] [PerfectField F]
    [Field L] [IsAlgClosed L] [Algebra F L] {n : ℕ}
    {g q : MvPolynomial (Fin n) F} (hg_irr : Irreducible g) (hm1 : 1 ≤ g.totalDegree)
    (hq0 : q ≠ 0) (hndvd : ¬ g ∣ q) :
    ∃ (a b : Fin n → L) (c_m : L),
      let g_L := MvPolynomial.map (algebraMap F L) g
      let q_L := MvPolynomial.map (algebraMap F L) q
      let P_g := C c_m⁻¹ * preprocPoly a b g_L
      let P_q := preprocPoly a b q_L
      c_m ≠ 0 ∧
      (lastVariableEquiv L n P_g).Monic ∧
      (lastVariableEquiv L n P_g).natDegree = g.totalDegree ∧
      (specZeroPoly P_g).Monic ∧
      (specZeroPoly P_g).natDegree = g.totalDegree ∧
      (specZeroPoly P_g).Separable ∧
      IsCoprime (specZeroPoly P_g) (specZeroPoly P_q) := by
  classical
  let ι : F →+* L := algebraMap F L
  set g_L := MvPolynomial.map ι g
  set q_L := MvPolynomial.map ι q
  set m := g.totalDegree
  have hgL_deg : g_L.totalDegree = m := totalDegree_map_eq_of_injective ι.injective g
  have hgL_ne : g_L ≠ 0 := fun h0 =>
    hg_irr.ne_zero (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
  have hqL_ne : q_L ≠ 0 := fun h0 =>
    hq0 (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_irreducible_perfectField hg_irr
  let σ_big := Option (Fin n ⊕ Fin n)
  let R_AX := MvPolynomial (Fin n ⊕ Fin n) F
  let K_AX := FractionRing R_AX
  let _ : NormalizedGCDMonoid R_AX := Classical.arbitrary (NormalizedGCDMonoid R_AX)
  let embVar : Fin n → σ_big := fun i => some (Sum.inr i)
  have hemb_inj : Function.Injective embVar :=
    (Option.some_injective _).comp Sum.inr_injective
  let S_inr : Set σ_big := Set.range embVar
  let eqS : Fin n ≃ S_inr := Equiv.ofInjective embVar hemb_inj
  have hren_eq (f₀ : MvPolynomial (Fin n) F) :
      MvPolynomial.rename embVar f₀ =
        MvPolynomial.rename ((↑) : S_inr → σ_big) (MvPolynomial.rename eqS f₀) := by
    rw [MvPolynomial.rename_rename]; rfl
  have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hgS_prime : Prime (MvPolynomial.rename eqS g) :=
    (MulEquiv.prime_iff (MvPolynomial.renameEquiv F eqS).toMulEquiv).mpr hg_prime
  have hg_emb_irr : Irreducible (MvPolynomial.rename embVar g) := by
    rw [hren_eq]
    exact ((MvPolynomial.prime_rename_iff S_inr).mpr hgS_prime).irreducible
  let retractHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial (Fin n) F :=
    aeval fun v => Option.elim v 0 (Sum.elim 0 X)
  have hretract (f₀ : MvPolynomial (Fin n) F) :
      retractHom (MvPolynomial.rename embVar f₀) = f₀ := by
    have hhom : retractHom.comp (MvPolynomial.rename embVar) = AlgHom.id F _ :=
      algHom_ext fun i => by simp [retractHom, embVar]
    exact AlgHom.congr_fun hhom f₀
  have hndvd_emb : ¬ (MvPolynomial.rename embVar g ∣ MvPolynomial.rename embVar q) := by
    rintro ⟨u, hu⟩
    have h1 := congrArg retractHom hu
    rw [map_mul, hretract, hretract] at h1
    exact hndvd ⟨retractHom u, h1⟩
  let shearHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial σ_big F :=
    aeval fun v => Option.elim v (X none) (Sum.elim (fun i => X (some (Sum.inl i)))
      fun i => X (some (Sum.inr i)) + X (some (Sum.inl i)) * X none)
  let unshearHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial σ_big F :=
    aeval fun v => Option.elim v (X none) (Sum.elim (fun i => X (some (Sum.inl i)))
      fun i => X (some (Sum.inr i)) - X (some (Sum.inl i)) * X none)
  let shearEquiv : MvPolynomial σ_big F ≃ₐ[F] MvPolynomial σ_big F :=
    AlgEquiv.ofAlgHom shearHom unshearHom
      (algHom_ext fun v => by cases v with
        | none => simp [shearHom, unshearHom]
        | some s => cases s <;> simp [shearHom, unshearHom])
      (algHom_ext fun v => by cases v with
        | none => simp [shearHom, unshearHom]
        | some s => cases s <;> simp [shearHom, unshearHom])
  let toPolyEquiv : MvPolynomial σ_big F ≃ₐ[F] Polynomial R_AX :=
    shearEquiv.trans (MvPolynomial.optionEquivLeft F (Fin n ⊕ Fin n))
  let P_G : Polynomial R_AX := toPolyEquiv (MvPolynomial.rename embVar g)
  let P_Q : Polynomial R_AX := toPolyEquiv (MvPolynomial.rename embVar q)
  have hPG_irr : Irreducible P_G :=
    (MulEquiv.irreducible_iff toPolyEquiv.toMulEquiv).mpr hg_emb_irr
  have hPQ_ne : P_Q ≠ 0 := fun h0 => by
    have hq_emb0 : MvPolynomial.rename embVar q = 0 :=
      toPolyEquiv.injective (h0.trans (map_zero toPolyEquiv).symm)
    exact hq0 (by rw [← hretract q, hq_emb0, map_zero])
  have hndvd_PQ : ¬ (P_G ∣ P_Q) := by
    rintro ⟨u, hu⟩
    apply hndvd_emb
    exact ⟨toPolyEquiv.symm u, toPolyEquiv.injective (by simp [P_Q, P_G, hu, map_mul])⟩
  have htoPoly_aeval (f₀ : MvPolynomial (Fin n) F) :
      toPolyEquiv (MvPolynomial.rename embVar f₀) =
        aeval (fun i => Polynomial.C (X (Sum.inr i) : R_AX) +
          Polynomial.C (X (Sum.inl i) : R_AX) * Polynomial.X) f₀ := by
    have hhom : (toPolyEquiv.toAlgHom.comp (MvPolynomial.rename embVar)) =
        aeval (fun i => Polynomial.C (X (Sum.inr i) : R_AX) +
          Polynomial.C (X (Sum.inl i) : R_AX) * Polynomial.X) :=
      algHom_ext fun i => by
        simp only [toPolyEquiv, shearEquiv, shearHom, embVar, AlgHom.coe_comp,
          AlgEquiv.coe_toAlgHom, Function.comp_apply, rename_X, AlgEquiv.trans_apply,
          AlgEquiv.ofAlgHom_apply, aeval_X, Option.elim_some, Sum.elim_inr, map_add, map_mul]
        rw [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_some,
          MvPolynomial.optionEquivLeft_X_none]
    exact AlgHom.congr_fun hhom f₀
  let φ_ab (a b : Fin n → L) : R_AX →+* L :=
    (eval (Sum.elim a b)).comp (MvPolynomial.map ι)
  have hmap_spec (a b : Fin n → L) (f₀ : MvPolynomial (Fin n) F) :
      (toPolyEquiv (MvPolynomial.rename embVar f₀)).map (φ_ab a b) =
        specZeroPoly (preprocPoly a b (MvPolynomial.map ι f₀)) := by
    rw [htoPoly_aeval, specZeroPoly_preprocPoly]
    let Λ₁ : MvPolynomial (Fin n) F →+* Polynomial L :=
      (Polynomial.mapRingHom (φ_ab a b)).comp
        (aeval (fun i => Polynomial.C (X (Sum.inr i) : R_AX) +
          Polynomial.C (X (Sum.inl i) : R_AX) * Polynomial.X)).toRingHom
    let Λ₂ : MvPolynomial (Fin n) F →+* Polynomial L :=
      (aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) :
        MvPolynomial (Fin n) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map ι)
    have hΛ : Λ₁ = Λ₂ :=
      ringHom_ext (fun c => by
          dsimp only [Λ₁, Λ₂, φ_ab, R_AX]
          simp [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq])
        fun i => by
          dsimp only [Λ₁, Λ₂, φ_ab]
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, aeval_X, MvPolynomial.map_X]
          change Polynomial.map ((eval (Sum.elim a b)).comp (MvPolynomial.map ι))
              (Polynomial.C (X (Sum.inr i)) + Polynomial.C (X (Sum.inl i)) * Polynomial.X) =
            Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)
          simp [add_comm]
    exact RingHom.congr_fun hΛ f₀
  have hPG_deg_le : P_G.natDegree ≤ m := by
    change (toPolyEquiv (MvPolynomial.rename embVar g)).natDegree ≤ m
    rw [htoPoly_aeval]
    conv_lhs => rw [← g.support_sum_monomial_coeff, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    rw [aeval_monomial]
    have hC : algebraMap F (Polynomial R_AX) (g.coeff s) =
        Polynomial.C (MvPolynomial.C (g.coeff s)) := by
      rw [IsScalarTower.algebraMap_apply F R_AX (Polynomial R_AX), Polynomial.algebraMap_eq]
      rfl
    rw [hC]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hprod : (s.prod fun i e =>
        (Polynomial.C (X (Sum.inr i) : R_AX) +
          Polynomial.C (X (Sum.inl i) : R_AX) * Polynomial.X) ^ e).natDegree ≤ s.degree := by
      rw [Finsupp.prod, Finsupp.degree_apply]
      refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine Polynomial.natDegree_pow_le.trans ?_
      have h1 : (Polynomial.C (X (Sum.inr i) : R_AX) +
          Polynomial.C (X (Sum.inl i) : R_AX) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      exact (Nat.mul_le_mul_left (s i) h1).trans (Nat.mul_one (s i)).le
    exact hprod.trans (le_totalDegree hs)
  have hPG_cm_ne : P_G.coeff m ≠ 0 := by
    let P_hom : MvPolynomial (Fin n) L := homogeneousComponent m g_L
    have hPhom_ne : P_hom ≠ 0 := by
      obtain ⟨u, hu, hu_sup⟩ := exists_mem_eq_sup g_L.support (support_nonempty.mpr hgL_ne)
        fun v => v.sum fun _ e => e
      intro h0
      have hc : P_hom.coeff u = 0 := by simp [h0]
      rw [coeff_homogeneousComponent,
        ite_eq_left (show u.degree = m from hu_sup.symm.trans hgL_deg)] at hc
      exact mem_support_iff.mp hu hc
    obtain ⟨a₀, -, ha₀⟩ := exists_eval_ne_zero_of_totalDegree_lt_card
      (S := (range (P_hom.totalDegree + 1)).map (Infinite.natEmbedding L)) hPhom_ne
      (by rw [card_map, card_range]; exact Nat.lt_succ_self _)
    intro hcm0
    have hmap_cm := congrArg (fun P => P.coeff m) (hmap_spec a₀ 0 g)
    rw [Polynomial.coeff_map, show (toPolyEquiv (MvPolynomial.rename embVar g)).coeff m =
      P_G.coeff m from rfl, hcm0, map_zero] at hmap_cm
    have hrhs_cm : (specZeroPoly (preprocPoly a₀ 0 g_L)).coeff m = eval a₀ P_hom := by
      have hc := coeff_last_preprocPoly_of_totalDegree_le a₀ 0 (hgL_deg.le)
      have hspec_c : (specZeroPoly (preprocPoly a₀ 0 g_L)).coeff m =
          constantCoeff ((lastVariableEquiv L n (preprocPoly a₀ 0 g_L)).coeff m) :=
        coeff_specZeroPoly _ m
      rw [hspec_c, hc, constantCoeff_C]
    rw [hrhs_cm] at hmap_cm
    exact ha₀ hmap_cm.symm
  have hPG_deg : P_G.natDegree = m :=
    le_antisymm hPG_deg_le (Polynomial.le_natDegree_of_ne_zero hPG_cm_ne)
  have hPG_prim : P_G.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨u, hu⟩
    rcases hPG_irr.isUnit_or_isUnit hu with hr | hu_unit
    · exact Polynomial.isUnit_C.mp hr
    · exfalso
      have hC_ne : (Polynomial.C r : Polynomial R_AX) ≠ 0 :=
        fun h0 => hPG_irr.ne_zero (by rw [h0, zero_mul] at hu; exact hu)
      have hdeg := congrArg Polynomial.natDegree hu
      rw [hPG_deg, Polynomial.natDegree_mul hC_ne hu_unit.ne_zero, Polynomial.natDegree_C,
        Polynomial.natDegree_eq_zero_of_isUnit hu_unit] at hdeg
      omega
  have hPG_K_irr : Irreducible (P_G.map (algebraMap R_AX K_AX)) :=
    (hPG_prim.irreducible_iff_irreducible_map_fraction_map).mp hPG_irr
  have hPG_der_ne : P_G.derivative ≠ 0 := by
    have hpdL_ne : MvPolynomial.pderiv i₀ g_L ≠ 0 := by
      have hp_map (Q : MvPolynomial (Fin n) F) :
          MvPolynomial.map ι (MvPolynomial.pderiv i₀ Q) =
            MvPolynomial.pderiv i₀ (MvPolynomial.map ι Q) := by
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X p₁ k ih =>
          simp [map_mul, Derivation.leibniz, ih, pderiv_X, Pi.single_apply]; split_ifs <;> simp
      rw [← hp_map]
      exact fun h0 => hi₀ (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
    obtain ⟨b₀, -, hb₀⟩ := exists_eval_ne_zero_of_totalDegree_lt_card
      (S := (range ((MvPolynomial.pderiv i₀ g_L).totalDegree + 1)).map (Infinite.natEmbedding L))
      hpdL_ne (by rw [card_map, card_range]; exact Nat.lt_succ_self _)
    let a₁ : Fin n → L := Pi.single i₀ 1
    intro hder0
    have hc0 := congrArg (fun P => (P.map (φ_ab a₁ b₀)).coeff 0) hder0
    rw [Polynomial.map_zero, Polynomial.coeff_zero, ← Polynomial.derivative_map] at hc0
    have hmap_g : P_G.map (φ_ab a₁ b₀) = specZeroPoly (preprocPoly a₁ b₀ g_L) := hmap_spec a₁ b₀ g
    rw [hmap_g, Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one] at hc0
    have hc1_eq : (specZeroPoly (preprocPoly a₁ b₀ g_L)).coeff 1 =
        eval b₀ (MvPolynomial.pderiv i₀ g_L) := by
      have hspec1 : (specZeroPoly (preprocPoly a₁ b₀ g_L)).coeff 1 =
          constantCoeff ((lastVariableEquiv L n
            (MvPolynomial.pderiv (Fin.last n) (preprocPoly a₁ b₀ g_L))).coeff 0) := by
        rw [← polyHasseDerivLast_one, lastVariableEquiv_polyHasseDerivLast,
          Polynomial.hasseDeriv_one, coeff_specZeroPoly, Polynomial.coeff_derivative]
        simp
      rw [hspec1]
      let Φ : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin (n + 1)) L := preprocPoly a₁ b₀
      have hchain (f₁ : MvPolynomial (Fin n) L) :
          MvPolynomial.pderiv (Fin.last n) (Φ f₁) = Φ (MvPolynomial.pderiv i₀ f₁) := by
        induction f₁ using MvPolynomial.induction_on with
        | C c => simp [Φ]
        | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X u₁ j ih =>
          have hXj : MvPolynomial.pderiv (Fin.last n) (Φ (X j)) = C (a₁ j) := by
            simp only [Φ, preprocPoly_X, map_add, pderiv_C, add_zero,
              pderiv_X, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), zero_add,
              Derivation.leibniz, smul_eq_mul, mul_zero, Pi.single_eq_same, mul_one]
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hXj, ih, pderiv_X]
          by_cases hji : j = i₀
          · subst hji; simp [a₁]
          · have ha0 : a₁ j = 0 := by simp [a₁, Pi.single_eq_of_ne hji]
            have hp0 : (Pi.single i₀ (1 : MvPolynomial (Fin n) L) : Fin n → _) j = 0 := by
              simp [Pi.single_eq_of_ne hji]
            simp [ha0, hp0]
      rw [show preprocPoly a₁ b₀ g_L = Φ g_L from rfl, hchain]
      have hev0 : MvPolynomial.constantCoeff.comp
          ((Polynomial.evalRingHom 0).comp
            ((lastVariableEquiv L n).toRingHom.comp Φ.toRingHom)) = eval b₀ :=
        ringHom_ext (fun c => by simp [Φ, lastVariableEquiv_C])
          fun i => by simp [Φ, lastVariableEquiv_X_castSucc, lastVariableEquiv_X_last]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using
        RingHom.congr_fun hev0 (MvPolynomial.pderiv i₀ g_L)
    rw [hc1_eq] at hc0
    exact hb₀ hc0
  have hnot_dvd_K : ¬ (P_G.map (algebraMap R_AX K_AX) ∣ P_Q.map (algebraMap R_AX K_AX)) := by
    intro hdvdK
    have hQ_eq := P_Q.eq_C_content_mul_primPart
    have hcont_ne : P_Q.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hPQ_ne
    have hmap_ne : algebraMap R_AX K_AX P_Q.content ≠ 0 :=
      fun h0 => hcont_ne (IsFractionRing.injective R_AX K_AX (by rw [map_zero]; exact h0))
    have hunitK : IsUnit (Polynomial.C (algebraMap R_AX K_AX P_Q.content)) :=
      Polynomial.isUnit_C.mpr hmap_ne.isUnit
    rw [hQ_eq, Polynomial.map_mul, Polynomial.map_C] at hdvdK
    obtain ⟨u_c, hu_c⟩ := hunitK
    have hdvd_primK : P_G.map (algebraMap R_AX K_AX) ∣ P_Q.primPart.map (algebraMap R_AX K_AX) := by
      obtain ⟨w, hw⟩ := hdvdK
      exact ⟨↑u_c⁻¹ * w, by
        calc P_Q.primPart.map (algebraMap R_AX K_AX)
            = ↑u_c⁻¹ * (↑u_c * P_Q.primPart.map (algebraMap R_AX K_AX)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ↑u_c⁻¹ * (P_G.map (algebraMap R_AX K_AX) * w) := by rw [hu_c, hw]
          _ = P_G.map (algebraMap R_AX K_AX) * (↑u_c⁻¹ * w) := by ring⟩
    have hdvd_prim : P_G ∣ P_Q.primPart :=
      (hPG_prim.dvd_iff_fraction_map_dvd_fraction_map K_AX).mpr hdvd_primK
    exact hndvd_PQ (hQ_eq ▸ dvd_mul_of_dvd_right hdvd_prim _)
  have hcop_derK : IsCoprime (P_G.map (algebraMap R_AX K_AX))
      (P_G.map (algebraMap R_AX K_AX)).derivative := by
    refine (Irreducible.coprime_iff_not_dvd hPG_K_irr).mpr fun hdvd => ?_
    rw [Polynomial.derivative_map] at hdvd
    have hderK_ne : P_G.derivative.map (algebraMap R_AX K_AX) ≠ 0 := fun h0 =>
      hPG_der_ne (Polynomial.map_injective _ (IsFractionRing.injective R_AX K_AX)
        (by simpa using h0))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hderK_ne
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_AX K_AX),
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_AX K_AX)] at hle
    have hlt := Polynomial.natDegree_derivative_lt (by rw [hPG_deg]; omega : P_G.natDegree ≠ 0)
    omega
  have hcop_QK : IsCoprime (P_G.map (algebraMap R_AX K_AX)) (P_Q.map (algebraMap R_AX K_AX)) :=
    (Irreducible.coprime_iff_not_dvd hPG_K_irr).mpr hnot_dvd_K
  let R₁ : R_AX := Polynomial.resultant P_G P_G.derivative
  let R₂ : R_AX := Polynomial.resultant P_G P_Q
  let L₀ : R_AX := P_G.leadingCoeff
  let L₁ : R_AX := P_G.derivative.leadingCoeff
  let L₂ : R_AX := P_Q.leadingCoeff
  have hR₁_ne : R₁ ≠ 0 := fun h0 => (Polynomial.resultant_eq_zero_iff.mp (by
    rw [Polynomial.derivative_map,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_AX K_AX),
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_AX K_AX),
      Polynomial.resultant_map_map, show Polynomial.resultant P_G P_G.derivative = R₁ from rfl,
      h0, map_zero])).2 hcop_derK
  have hR₂_ne : R₂ ≠ 0 := fun h0 => (Polynomial.resultant_eq_zero_iff.mp (by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_AX K_AX),
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_AX K_AX),
      Polynomial.resultant_map_map, show Polynomial.resultant P_G P_Q = R₂ from rfl,
      h0, map_zero])).2 hcop_QK
  have hL₀_ne : L₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPG_irr.ne_zero
  have hL₁_ne : L₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPG_der_ne
  have hL₂_ne : L₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPQ_ne
  let Bad : R_AX := R₁ * R₂ * L₀ * L₁ * L₂
  have hBad_ne : Bad ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hR₁_ne hR₂_ne) hL₀_ne) hL₁_ne) hL₂_ne
  let Bad_L : MvPolynomial (Fin n ⊕ Fin n) L := MvPolynomial.map ι Bad
  have hBadL_ne : Bad_L ≠ 0 := fun h0 =>
    hBad_ne (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
  obtain ⟨ab, -, hab_ne⟩ := exists_eval_ne_zero_of_totalDegree_lt_card
    (S := (range (Bad_L.totalDegree + 1)).map (Infinite.natEmbedding L)) hBadL_ne
    (by rw [card_map, card_range]; exact Nat.lt_succ_self _)
  let a : Fin n → L := fun i => ab (Sum.inl i)
  let b : Fin n → L := fun i => ab (Sum.inr i)
  have hab_eq : Sum.elim a b = ab := by ext x; cases x <;> rfl
  have hφ_Bad : φ_ab a b Bad ≠ 0 := by
    change eval (Sum.elim a b) Bad_L ≠ 0
    rwa [hab_eq]
  simp only [Bad, map_mul] at hφ_Bad
  have hφR₁ : φ_ab a b R₁ ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hφ_Bad)))
  have hφR₂ : φ_ab a b R₂ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hφ_Bad)))
  have hφL₀ : φ_ab a b L₀ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hφ_Bad))
  have hφL₁ : φ_ab a b L₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hφ_Bad)
  have hφL₂ : φ_ab a b L₂ ≠ 0 := right_ne_zero_of_mul hφ_Bad
  set c_m : L := eval a (homogeneousComponent m g_L)
  have hc_m_eq_L₀ : c_m = φ_ab a b L₀ := by
    have h1 := congrArg (fun P => P.coeff m) (hmap_spec a b g)
    rw [Polynomial.coeff_map, show (toPolyEquiv (MvPolynomial.rename embVar g)).coeff m =
      L₀ by rw [← hPG_deg]; rfl] at h1
    have h2 : (specZeroPoly (preprocPoly a b g_L)).coeff m = c_m := by
      have hc := coeff_last_preprocPoly_of_totalDegree_le a b hgL_deg.le
      have hs : (specZeroPoly (preprocPoly a b g_L)).coeff m =
          constantCoeff ((lastVariableEquiv L n (preprocPoly a b g_L)).coeff m) :=
        coeff_specZeroPoly _ m
      rw [hs, hc, constantCoeff_C]
    exact h2.symm.trans h1.symm
  have hc_m_ne : c_m ≠ 0 := hc_m_eq_L₀ ▸ hφL₀
  refine ⟨a, b, c_m, hc_m_ne, ?_⟩
  set P_g := C c_m⁻¹ * preprocPoly a b g_L
  set P_q := preprocPoly a b q_L
  have hPg_deg_le : (lastVariableEquiv L n P_g).natDegree ≤ m := by
    rw [natDegree_lastVariableEquiv]
    refine (degreeOf_le_totalDegree _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    exact (totalDegree_preprocPoly_le a b g_L).trans hgL_deg.le
  have hPg_top : (lastVariableEquiv L n P_g).coeff m = 1 := by
    dsimp only [P_g]
    rw [map_mul, lastVariableEquiv_C, Polynomial.coeff_C_mul,
      coeff_last_preprocPoly_of_totalDegree_le a b hgL_deg.le, ← map_mul C,
      inv_mul_cancel₀ hc_m_ne, map_one]
  have hPg_deg : (lastVariableEquiv L n P_g).natDegree = m :=
    le_antisymm hPg_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hPg_top]; exact one_ne_zero))
  have hPg_mon : (lastVariableEquiv L n P_g).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPg_deg, hPg_top]
  have hspec_Pg_eq : specZeroPoly P_g = Polynomial.C c_m⁻¹ * P_G.map (φ_ab a b) := by
    rw [show P_g = C c_m⁻¹ * preprocPoly a b g_L from rfl, specZeroPoly_mul, specZeroPoly_C,
      ← hmap_spec a b g]
  have hspec_Pq_eq : specZeroPoly P_q = P_Q.map (φ_ab a b) := (hmap_spec a b q).symm
  have hmapPG_deg : (P_G.map (φ_ab a b)).natDegree = P_G.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hφL₀)
  have hmapDer_deg : (P_G.derivative.map (φ_ab a b)).natDegree = P_G.derivative.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hφL₁)
  have hmapPQ_deg : (P_Q.map (φ_ab a b)).natDegree = P_Q.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hφL₂)
  have hspec_mon : (specZeroPoly P_g).Monic := by
    have hdeg_eq : (specZeroPoly P_g).natDegree = m := by
      rw [hspec_Pg_eq, Polynomial.natDegree_C_mul (inv_ne_zero hc_m_ne), hmapPG_deg, hPG_deg]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hspec_Pg_eq, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, show P_G.coeff m = L₀ by rw [← hPG_deg]; rfl, ← hc_m_eq_L₀,
      inv_mul_cancel₀ hc_m_ne]
  have hspec_deg : (specZeroPoly P_g).natDegree = m := by
    rw [hspec_Pg_eq, Polynomial.natDegree_C_mul (inv_ne_zero hc_m_ne), hmapPG_deg, hPG_deg]
  have hPG_ab_sep : (P_G.map (φ_ab a b)).Separable := by
    by_contra hnot_sep
    have hres0 : (P_G.map (φ_ab a b)).resultant (P_G.map (φ_ab a b)).derivative = 0 :=
      Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl fun h0 => by
        rw [h0, Polynomial.natDegree_zero, hPG_deg] at hmapPG_deg; omega, hnot_sep⟩
    rw [Polynomial.derivative_map, hmapPG_deg, hmapDer_deg, Polynomial.resultant_map_map] at hres0
    exact hφR₁ hres0
  have hspec_sep : (specZeroPoly P_g).Separable := by
    rw [hspec_Pg_eq, Polynomial.Separable, Polynomial.derivative_C_mul]
    obtain ⟨u, v, huv⟩ := hPG_ab_sep
    exact ⟨Polynomial.C c_m * u, Polynomial.C c_m * v, by
      calc Polynomial.C c_m * u * (Polynomial.C c_m⁻¹ * P_G.map (φ_ab a b)) +
            Polynomial.C c_m * v * (Polynomial.C c_m⁻¹ * (P_G.map (φ_ab a b)).derivative)
          = (Polynomial.C c_m * Polynomial.C c_m⁻¹) *
              (u * P_G.map (φ_ab a b) + v * (P_G.map (φ_ab a b)).derivative) := by ring
        _ = 1 := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_m_ne, Polynomial.C_1, one_mul, huv]⟩
  have hPG_ab_cop : IsCoprime (P_G.map (φ_ab a b)) (P_Q.map (φ_ab a b)) := by
    by_contra hnot_cop
    have hres0 : (P_G.map (φ_ab a b)).resultant (P_Q.map (φ_ab a b)) = 0 :=
      Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl fun h0 => by
        rw [h0, Polynomial.natDegree_zero, hPG_deg] at hmapPG_deg; omega, hnot_cop⟩
    rw [hmapPG_deg, hmapPQ_deg, Polynomial.resultant_map_map] at hres0
    exact hφR₂ hres0
  have hspec_cop : IsCoprime (specZeroPoly P_g) (specZeroPoly P_q) := by
    rw [hspec_Pg_eq, hspec_Pq_eq]
    obtain ⟨u, v, huv⟩ := hPG_ab_cop
    exact ⟨Polynomial.C c_m * u, v, by
      calc Polynomial.C c_m * u * (Polynomial.C c_m⁻¹ * P_G.map (φ_ab a b)) +
            v * P_Q.map (φ_ab a b)
          = (Polynomial.C c_m * Polynomial.C c_m⁻¹) * (u * P_G.map (φ_ab a b)) +
              v * P_Q.map (φ_ab a b) := by ring
        _ = 1 := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_m_ne, Polynomial.C_1, one_mul, huv]⟩
  exact ⟨hPg_mon, hPg_deg, hspec_mon, hspec_deg, hspec_sep, hspec_cop⟩

end PerfectFieldPreprocessing

/-! ### Positive-characteristic constant-depth factor closure -/

section CharPClosure

private theorem truncTotal_charP_pow_recovery {L : Type*} [Field L] [DecidableEq L] {p : ℕ}
    [CharP L p] [Fact p.Prime] [IsAlgClosed L] {n d m ℓ : ℕ} {g_L : MvPolynomial (Fin n) L}
    (hpow_deg : p ^ ℓ * m ≤ d) (hgL_deg : g_L.totalDegree = m)
    {a b : Fin n → L} {c_m : L} (hc_m : c_m ≠ 0)
    (hPg_mon : (lastVariableEquiv L n (C c_m⁻¹ * preprocPoly a b g_L)).Monic)
    (_hspec_mon : (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).Monic)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).natDegree = m)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).Separable)
    {α : Fin m → L}
    (heqZ : ∏ i : Fin m, mvHenselRoot (C c_m⁻¹ * preprocPoly a b g_L) (α i) =
      ∏ x ∈ (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).roots.toFinset,
        mvHenselRoot (C c_m⁻¹ * preprocPoly a b g_L) x) :
    let P_g := C c_m⁻¹ * preprocPoly a b g_L
    let ψ := fun i : Fin m => mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)
    (∀ i : Fin m,
      MvPowerSeries.truncTotal (d + 1) (ψ i ^ (p ^ ℓ)) + MvPolynomial.C (α i ^ (p ^ ℓ)) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) ∧
    MvPolynomial.shift (-b)
      (MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
        truncateTotalDegree d
          (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1)
            (mvHenselRoot P_g (α i) ^ (p ^ ℓ)))) = g_L ^ (p ^ ℓ) := by
  intro P_g ψ
  have _ : CharP (MvPowerSeries (Fin n) L) p :=
    charP_of_injective_ringHom (f := MvPowerSeries.C)
      (fun x y h => by simpa using congrArg MvPowerSeries.constantCoeff h) p
  refine ⟨fun i => ?_, ?_⟩
  · have hφ_eq : mvHenselRoot P_g (α i) = ψ i + MvPowerSeries.C (α i) := by
      simp [ψ]
    rw [hφ_eq, add_pow_char_pow, map_add, ← map_pow MvPowerSeries.C]
    congr 1
    have hC_deg : (MvPolynomial.C (α i ^ (p ^ ℓ)) : MvPolynomial (Fin n) L).totalDegree ≤ d :=
      (totalDegree_C _).trans_le (Nat.zero_le d)
    simpa using (truncTotal_coe_of_totalDegree_le hC_deg).symm
  · have hprod_hensel := prod_X_sub_C_mvHenselRoot (L := L) hPg_mon hspec_sep
    have hmap_id : (specZeroPoly P_g).map (algebraMap L L) = specZeroPoly P_g := by
      rw [Algebra.algebraMap_self, Polynomial.map_id]
    have hZ_card : #(specZeroPoly P_g).roots.toFinset = m := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep),
        ← (IsAlgClosed.splits (specZeroPoly P_g)).natDegree_eq_card_roots, hspec_deg]
    have hcoeff0 := congrArg (fun P => P.coeff 0) hprod_hensel
    rw [hmap_id] at hcoeff0
    have hlhs0 : (mvPolyToPowerSeriesPoly (L := L) P_g).coeff 0 =
        (((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
          MvPolynomial.shift b g_L) : MvPowerSeries (Fin n) L) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_mvPolyToPowerSeriesPoly_eq_aeval,
        Algebra.algebraMap_self, MvPolynomial.map_id]
      have hPg_split : P_g = C c_m⁻¹ * preprocPoly a b g_L := rfl
      rw [hPg_split, map_mul, aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, MvPolynomial.coe_C]
      congr 1
      let Ω₁ : MvPolynomial (Fin n) L →+* MvPowerSeries (Fin n) L :=
        (aeval (Fin.lastCases (0 : MvPowerSeries (Fin n) L) MvPowerSeries.X) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp (preprocPoly a b).toRingHom
      let Ω₂ : MvPolynomial (Fin n) L →+* MvPowerSeries (Fin n) L :=
        MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.shift b).toRingHom
      have hΩ : Ω₁ = Ω₂ :=
        ringHom_ext (fun c => by simp [Ω₁, Ω₂, MvPolynomial.shift,
            MvPowerSeries.algebraMap_apply])
          fun i => by
            simp [Ω₁, Ω₂, MvPolynomial.shift, MvPowerSeries.algebraMap_apply]
      exact RingHom.congr_fun hΩ g_L
    have hrhs0 : (∏ x ∈ (specZeroPoly P_g).roots.toFinset,
        (Polynomial.X - Polynomial.C (mvHenselRoot P_g x) :
          Polynomial (MvPowerSeries (Fin n) L))).coeff 0 =
        (-1) ^ m * ∏ i : Fin m, mvHenselRoot P_g (α i) := by
      rw [coeff_zero_prod_X_sub_C, hZ_card, heqZ]
    have hcoeff0' : (mvPolyToPowerSeriesPoly (L := L) P_g).coeff 0 =
        (∏ x ∈ (specZeroPoly P_g).roots.toFinset,
          (Polynomial.X - Polynomial.C (mvHenselRoot P_g x) :
            Polynomial (MvPowerSeries (Fin n) L))).coeff 0 := by
      convert hcoeff0
    have hpow_eq : (((((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
          MvPolynomial.shift b g_L) ^ (p ^ ℓ) : MvPolynomial (Fin n) L)) :
          MvPowerSeries (Fin n) L) =
        ((-1 : MvPowerSeries (Fin n) L) ^ m) ^ (p ^ ℓ) *
          ∏ i : Fin m, mvHenselRoot P_g (α i) ^ (p ^ ℓ) := by
      rw [MvPolynomial.coe_pow, MvPolynomial.coe_mul, prod_pow, ← mul_pow]
      exact congrArg (fun s => s ^ (p ^ ℓ)) (hlhs0.symm.trans (hcoeff0'.trans hrhs0))
    have htrunc_eq := congrArg (MvPowerSeries.truncTotal (d + 1)) hpow_eq
    have hdeg_lhs : (((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
        MvPolynomial.shift b g_L) ^ (p ^ ℓ)).totalDegree ≤ d := by
      refine (totalDegree_pow _ _).trans ?_
      have h1 : ((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
          MvPolynomial.shift b g_L).totalDegree ≤ m := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_aeval_le (fun i => ?_) _).trans hgL_deg.le
        exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _)
          ((totalDegree_C _).trans_le (Nat.zero_le 1)))
      exact (Nat.mul_le_mul_left (p ^ ℓ) h1).trans hpow_deg
    have htr_scalar : MvPowerSeries.truncTotal (d + 1)
        (((-1 : MvPowerSeries (Fin n) L) ^ m) ^ (p ^ ℓ) *
          ∏ i : Fin m, mvHenselRoot P_g (α i) ^ (p ^ ℓ)) =
        MvPolynomial.C (((-1 : L) ^ m) ^ (p ^ ℓ)) *
          MvPowerSeries.truncTotal (d + 1)
            (∏ i : Fin m, mvHenselRoot P_g (α i) ^ (p ^ ℓ)) := by
      have hc1 : ((-1 : MvPowerSeries (Fin n) L) ^ m) ^ (p ^ ℓ) =
          MvPowerSeries.C (((-1 : L) ^ m) ^ (p ^ ℓ)) := by simp
      rw [hc1]; ext u
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_C_mul, coeff_C_mul,
        MvPowerSeries.coeff_truncTotal_eq_ite]
      split_ifs <;> ring
    rw [truncTotal_coe_of_totalDegree_le hdeg_lhs, htr_scalar,
      truncTotal_prod_eq_truncateTotalDegree] at htrunc_eq
    have hcancel_lhs : MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
        truncateTotalDegree d
          (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) =
        (MvPolynomial.shift b g_L) ^ (p ^ ℓ) := by
      calc MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
            truncateTotalDegree d (∏ i : Fin m,
              MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ)))
          = MvPolynomial.C (c_m ^ (p ^ ℓ)) *
              (MvPolynomial.C (((-1 : L) ^ m) ^ (p ^ ℓ)) *
                truncateTotalDegree d (∏ i : Fin m,
                  MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ)))) := by
              rw [mul_pow, C_mul, mul_comm (MvPolynomial.C (((-1 : L) ^ m) ^ (p ^ ℓ))), mul_assoc]
        _ = MvPolynomial.C (c_m ^ (p ^ ℓ)) *
              ((MvPolynomial.C c_m⁻¹ * MvPolynomial.shift b g_L) ^ (p ^ ℓ)) := by
              rw [← htrunc_eq]
        _ = (MvPolynomial.shift b g_L) ^ (p ^ ℓ) := by
              rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← mul_pow,
                mul_inv_cancel₀ hc_m, one_pow, map_one, one_mul]
    rw [hcancel_lhs, ← map_pow]
    have hhom : (MvPolynomial.shift (-b)).comp (MvPolynomial.shift b) = AlgHom.id L _ :=
      algHom_ext fun i => by simp [MvPolynomial.shift]
    exact AlgHom.congr_fun hhom (g_L ^ (p ^ ℓ))

private theorem totalDegree_pow_eq_mul_of_ne_zero {R σ : Type*} [CommRing R] [IsDomain R]
    {g : MvPolynomial σ R} (hg0 : g ≠ 0) : ∀ k : ℕ, (g ^ k).totalDegree = k * g.totalDegree
  | 0 => by simp
  | k + 1 => by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero k hg0) hg0,
        totalDegree_pow_eq_mul_of_ne_zero hg0 k]; ring

private theorem charP_size_poly_bounds (d n q e : ℕ) (hqe : q * e ≤ d) (hq : q ≤ d) (he : e ≤ d) :
    let M := d + 5
    let R := d + n + 6
    (d + q * e + 1) * (2 * e * (d + q) + 1) + 2 ≤ 8 * M ^ 3 ∧
    3 * (d ^ 2 + 1) ≤ 3 * M ^ 2 ∧
    n * (4 * n + 9) + (n + 1) ≤ 5 * R ^ 2 ∧
    (n + 1) * (3 * n + 7) + (n + 1) ≤ 5 * R ^ 2 ∧
    (d + q * e + 1) * (2 * e * (d + q) + 1) + n + 3 ≤ 8 * R ^ 3 ∧
    d ^ 2 + 1 ≤ R ^ 2 ∧
    (n + 1) ^ 2 ≤ R ^ 2 ∧
    (d ^ 2 + 1) + n + 1 ≤ 2 * R ^ 2 ∧
    n * (3 * n + 4) + n ≤ 4 * R ^ 2 := by
  dsimp only
  have hM2 : (d + 5) ^ 2 = d ^ 2 + 10 * d + 25 := by ring
  have hM3 : 8 * (d + 5) ^ 3 = 8 * d ^ 3 + 120 * d ^ 2 + 600 * d + 1000 := by ring
  have hR2 : (d + n + 6) ^ 2 = d ^ 2 + 2 * d * n + n ^ 2 + 12 * d + 12 * n + 36 := by ring
  have hR3 : 8 * (d + n + 6) ^ 3 =
      8 * (d + n) ^ 3 + 144 * (d + n) ^ 2 + 864 * (d + n) + 1728 := by ring
  have h1 : d + q * e + 1 ≤ 2 * d + 1 := by omega
  have h2 : 2 * e * (d + q) + 1 ≤ 4 * d ^ 2 + 1 := by
    have : e * (d + q) ≤ d * (2 * d) := Nat.mul_le_mul he (by omega)
    linarith [show d * (2 * d) = 2 * d ^ 2 by ring]
  have hmul : (d + q * e + 1) * (2 * e * (d + q) + 1) ≤ 8 * d ^ 3 + 4 * d ^ 2 + 2 * d + 1 :=
    (Nat.mul_le_mul h1 h2).trans_eq (by ring)
  have hd_dn : d ≤ d + n := Nat.le_add_right d n
  have hd2_dn : d ^ 2 ≤ (d + n) ^ 2 := Nat.pow_le_pow_left hd_dn 2
  have hd3_dn : d ^ 3 ≤ (d + n) ^ 3 := Nat.pow_le_pow_left hd_dn 3
  have e1 : n * (4 * n + 9) + (n + 1) = 4 * n ^ 2 + 10 * n + 1 := by ring
  have e2 : (n + 1) * (3 * n + 7) + (n + 1) = 3 * n ^ 2 + 11 * n + 8 := by ring
  have e3 : n * (3 * n + 4) + n = 3 * n ^ 2 + 5 * n := by ring
  refine ⟨by rw [hM3]; omega, by rw [hM2]; omega, by rw [e1, hR2]; omega, by rw [e2, hR2]; omega,
    by rw [hR3]; omega, by rw [hR2]; omega, Nat.pow_le_pow_left (by omega) 2,
    by rw [hR2]; omega, by rw [e3, hR2]; omega⟩

private theorem subsetDegree_univ_prod_truncTotal_le {L : Type*} [Field L] {n m d q : ℕ}
    (hm_le : m ≤ d) (P : MvPolynomial (Fin (n + 1)) L) (α : Fin m → L)
    (F_poly : MvPolynomial (Fin n) L)
    (hF_poly : F_poly = ∏ i : Fin m, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P (α i) ^ q)) :
    ∀ s ∈ F_poly.support, subsetDegree univ s ≤ d ^ 2 := by
  intro s hs
  rw [subsetDegree_univ]
  refine (le_totalDegree hs).trans ?_
  rw [hF_poly]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin m, (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P (α i) ^ q)).totalDegree
      ≤ ∑ _i : Fin m, d := sum_le_sum fun i _ => by
        have heq_tr : MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P (α i) ^ q) =
            truncateTotalDegree d
              (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P (α i) ^ q)) := by
          ext u; rw [coeff_truncateTotalDegree, MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs <;> first | rfl | omega
        rw [heq_tr]; exact totalDegree_truncateTotalDegree_le _ _
    _ = m * d := by rw [sum_const, card_fin, smul_eq_mul]
    _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d hm_le

private theorem exists_charP_irreducible_root_setup {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L]
    {n d ℓ e : ℕ} (he1 : 1 ≤ e) {f g q : MvPolynomial (Fin n) F}
    (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q)
    (hf_eq : f = g ^ (p ^ ℓ * e) * q) :
    ∃ (a b : Fin n → L) (c_m : L) (α : Fin g.totalDegree → L),
      let ι := algebraMap F L
      let g_L := MvPolynomial.map ι g
      let f_L := MvPolynomial.map ι f
      let P_g := C c_m⁻¹ * preprocPoly a b g_L
      let P_f := preprocPoly a b f_L
      g.totalDegree ≤ d ∧ p ^ ℓ * e ≤ d ∧ p ^ ℓ ≤ d ∧ e ≤ d ∧ c_m ≠ 0 ∧
      (∀ i, (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
          P_f).totalDegree ≤ d) ∧
      (∀ i, ∃ Q_i : MvPowerSeries (Fin (n + 1)) L,
        MvPowerSeries.constantCoeff (mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)) = 0 ∧
        MvPowerSeries.constantCoeff Q_i ≠ 0 ∧
        ((MvPolynomial.map (algebraMap L L)
          (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f)) :
            MvPowerSeries (Fin (n + 1)) L) =
          (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc
            (mvHenselRoot P_g (α i) - MvPowerSeries.C (α i))) ^ (p ^ ℓ * e) * Q_i) ∧
      (∀ i, MvPowerSeries.truncTotal (d + 1)
          ((mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)) ^ (p ^ ℓ)) +
          MvPolynomial.C (α i ^ (p ^ ℓ)) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C (((-1 : L) ^ g.totalDegree * c_m) ^ (p ^ ℓ)) *
          truncateTotalDegree d
            (∏ i, MvPowerSeries.truncTotal (d + 1)
              (mvHenselRoot P_g (α i) ^ (p ^ ℓ)))) = g_L ^ (p ^ ℓ) := by
  classical
  have hp_prime : p.Prime := Fact.out
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hf_eq; exact hf0 hf_eq
  set m := g.totalDegree
  have hm1 : 1 ≤ m := by
    have hnu := hg_irr.not_isUnit; rw [isUnit_iff_totalDegree_eq_zero hg_irr.ne_zero] at hnu; omega
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp_prime.pos
  have hdeg_fac : p ^ ℓ * e * m ≤ d := by
    have htot := hf_eq ▸ hd
    rw [MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hg_irr.ne_zero) hq0,
      totalDegree_pow_eq_mul_of_ne_zero hg_irr.ne_zero] at htot; linarith
  have hpow_m_le : p ^ ℓ * m ≤ d :=
    (Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right (p ^ ℓ) he1)).trans hdeg_fac
  have hm_le : m ≤ d := (Nat.le_mul_of_pos_left m hpℓ_pos).trans hpow_m_le
  have hpℓe_le : p ^ ℓ * e ≤ d := (Nat.le_mul_of_pos_right _ hm1).trans hdeg_fac
  have hpℓ_le : p ^ ℓ ≤ d := (Nat.le_mul_of_pos_right _ he1).trans hpℓe_le
  have he_le : e ≤ d := (Nat.le_mul_of_pos_left _ hpℓ_pos).trans hpℓe_le
  obtain ⟨a, b, c_m, hc_m, hPg_mon, _, hspec_mon, hspec_deg, hspec_sep, hspec_cop⟩ :=
    exists_valid_preproc_perfectField_ext (L := L) hg_irr hm1 hq0 hndvd
  set g_L := MvPolynomial.map ι g; set q_L := MvPolynomial.map ι q; set f_L := MvPolynomial.map ι f
  set P_g := C c_m⁻¹ * preprocPoly a b g_L
  set P_q' := C (c_m ^ (p ^ ℓ * e)) * preprocPoly a b q_L
  set P_f := preprocPoly a b f_L
  have hPf_fac : P_f = P_g ^ (p ^ ℓ * e) * P_q' := by
    have hPg_mul : C c_m * P_g = preprocPoly a b g_L := by
      simp [P_g, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_m]
    dsimp only [P_f, P_q', f_L, g_L, q_L]
    rw [hf_eq, map_mul, map_pow, map_mul, map_pow, ← hPg_mul, mul_pow, ← C_pow]; ring
  have hcop0 : IsCoprime (specZeroPoly P_g) (specZeroPoly (preprocPoly a b q_L)) := hspec_cop
  have hcop' : IsCoprime (specZeroPoly P_g) (specZeroPoly P_q') := by
    rcases hcop0 with ⟨u, v, huv⟩
    have hPq'_spec : specZeroPoly P_q' =
        Polynomial.C (c_m ^ (p ^ ℓ * e)) * specZeroPoly (preprocPoly a b q_L) := by
      dsimp only [P_q']; rw [specZeroPoly_mul, specZeroPoly_C]
    refine ⟨u, Polynomial.C (c_m ^ (p ^ ℓ * e))⁻¹ * v, ?_⟩
    rw [hPq'_spec, show Polynomial.C (c_m ^ (p ^ ℓ * e))⁻¹ * v *
        (Polynomial.C (c_m ^ (p ^ ℓ * e)) * specZeroPoly (preprocPoly a b q_L)) =
      (Polynomial.C (c_m ^ (p ^ ℓ * e))⁻¹ * Polynomial.C (c_m ^ (p ^ ℓ * e))) *
        (v * specZeroPoly (preprocPoly a b q_L)) by ring,
      ← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero _ hc_m), Polynomial.C_1, one_mul]
    exact huv
  set Z := (specZeroPoly P_g).roots.toFinset
  have hZ_card : #Z = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep),
      ← (IsAlgClosed.splits (specZeroPoly P_g)).natDegree_eq_card_roots, hspec_deg]
  let eqZ : Fin m ≃ Z := Fintype.equivOfCardEq (by simp [hZ_card])
  let α : Fin m → L := fun i => (eqZ i).1
  have hα_root (i : Fin m) : ((specZeroPoly P_g).map (algebraMap L L)).eval (α i) = 0 := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact (Polynomial.mem_roots hspec_mon.ne_zero).mp (Multiset.mem_toFinset.mp (eqZ i).2)
  have hgL_deg : g_L.totalDegree = m := totalDegree_map_eq_of_injective ι.injective g
  have hsh_deg (i : Fin m) :
      (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f).totalDegree ≤
        d := by
    refine (totalDegree_aeval_le (fun k => ?_) P_f).trans
      ((totalDegree_preprocPoly_le a b f_L).trans ((totalDegree_map_le ι f).trans hd))
    refine Fin.lastCases ?_ (fun j => by rw [Fin.lastCases_castSucc]; exact totalDegree_X_le _) k
    rw [Fin.lastCases_last]
    exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _)
      ((totalDegree_C _).trans_le (Nat.zero_le 1)))
  obtain ⟨hadd_φ, hrec_g⟩ := truncTotal_charP_pow_recovery hpow_m_le hgL_deg hc_m
    hPg_mon hspec_mon hspec_deg hspec_sep
    (by rw [← prod_coe_sort Z]; exact eqZ.prod_comp fun x : Z => mvHenselRoot P_g x.1)
  refine ⟨a, b, c_m, α, hm_le, hpℓe_le, hpℓ_le, he_le, hc_m, hsh_deg, fun i => ?_, hadd_φ, hrec_g⟩
  obtain ⟨Q_i, hψ0, _, hQ0_ne, hfac_ps⟩ :=
    mvPoly_taylor_factor_pow (L := L) hPf_fac hspec_sep hcop' (hα_root i)
  rw [Algebra.algebraMap_self, MvPolynomial.map_id] at hfac_ps ⊢
  exact ⟨Q_i, hψ0, hQ0_ne, hfac_ps⟩

/-- **Positive-characteristic `SPFormula` factor closure over PerfectField → IsAlgClosed** for an
irreducible divisor `g ∣ f` of exact multiplicity `p ^ ℓ * e` (`Nat.Coprime p e`). -/
theorem exists_spFormula_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L] {n d ℓ e : ℕ}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (F_in : SPFormula F n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula L n,
      F_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      F_out.productDepth ≤ F_in.productDepth + 5 ∧
      F_out.nodeCount ≤ charPFormulaCost d * F_in.nodeCount := by
  classical
  have hp_prime : p.Prime := Fact.out
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  set m := g.totalDegree
  obtain ⟨a, b, c_m, α, hm_le, hpℓe_le, hpℓ_le, he_le, _hc_m, hsh_deg, htaylor, hadd_φ, hrec_g⟩ :=
    exists_charP_irreducible_root_setup (L := L) he1 hf0 hd hg_irr hndvd hf_eq
  set g_L := MvPolynomial.map ι g; set f_L := MvPolynomial.map ι f
  set P_g := C c_m⁻¹ * preprocPoly a b g_L; set P_f := preprocPoly a b f_L
  let F_Pf : SPFormula L (n + 1) :=
    SPFormula.substFormula (preprocInputFormula a b) (mapSPFormula ι F_in)
  have hFPf_poly : F_Pf.polynomial = P_f := by
    rw [SPFormula.polynomial_substFormula, polynomial_mapSPFormula, hF_in]
    exact congrArg (fun u => aeval u f_L) (funext fun i => polynomial_preprocInputFormula a b i)
  have hroot_step : ∀ i : Fin m, ∃ F_φi : SPFormula L n,
      F_φi.polynomial = MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ)) ∧
      F_φi.productDepth ≤ F_in.productDepth + 3 ∧
      F_φi.nodeCount ≤ (d + 5) ^ 25 * F_in.nodeCount := by
    intro i
    obtain ⟨Q_i, hψ0, hQ0_ne, hfac_ps⟩ := htaylor i
    let F_sh : SPFormula L (n + 1) := SPFormula.substFormula (shiftLastInputFormula (α i)) F_Pf
    have hFsh_poly : F_sh.polynomial =
        aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f := by
      rw [SPFormula.polynomial_substFormula, hFPf_poly]
      exact congrArg (fun u => aeval u P_f)
        (funext fun k => polynomial_shiftLastInputFormula (α i) k)
    obtain ⟨F_ψi, hFψ_poly, hFψ_pd, hFψ_nc⟩ :=
      exists_spFormula_implicit_root_charP (F := L) (L := L) hp_prime.pos he1 hpe
        F_sh (hFsh_poly ▸ hsh_deg i) hψ0 rfl hQ0_ne (by rw [hFsh_poly]; exact hfac_ps)
    let F_φi : SPFormula L n := SPFormula.add ![1, α i ^ (p ^ ℓ)] ![F_ψi, SPFormula.const 1]
    refine ⟨F_φi, ?_, ?_, ?_⟩
    · simp only [F_φi, SPFormula.polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hFψ_poly, SPFormula.polynomial_const, map_one, one_mul, mul_one]
      exact hadd_φ i
    · rw [show F_φi = _ from rfl, SPFormula.productDepth_add]
      refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => by simp⟩)
      dsimp only [Matrix.cons_val_zero]
      refine hFψ_pd.trans (Nat.add_le_add_right ?_ 3)
      refine (SPFormula.productDepth_substFormula_le (B := 0)
        (fun k => (productDepth_shiftLastInputFormula (α i) k).le) _).trans ?_
      refine (SPFormula.productDepth_substFormula_le (B := 0)
        (fun j => (productDepth_preprocInputFormula a b j).le) _).trans (by simp)
    · have hbase_M3 := (charP_size_poly_bounds d n (p ^ ℓ) e hpℓe_le hpℓ_le he_le).1
      generalize hM_def : d + 5 = M at hbase_M3 ⊢
      have hM5 : 5 ≤ M := by omega
      have hM1 : 1 ≤ M := by omega
      clear hM_def
      have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
      have hFsh_nc : F_sh.nodeCount ≤ 12 * F_in.nodeCount := by
        have h1 := SPFormula.nodeCount_substFormula_le (S := 4)
          (fun j => (nodeCount_preprocInputFormula a b j).le) (by omega) (mapSPFormula ι F_in)
        rw [nodeCount_mapSPFormula] at h1
        have h2 := SPFormula.nodeCount_substFormula_le (S := 3)
          (fun k => nodeCount_shiftLastInputFormula_le (α i) k) (by omega) F_Pf
        linarith
      have hpow5 :
          ((d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + 2) ^ 5 ≤ 32768 * M ^ 15 :=
        (Nat.pow_le_pow_left hbase_M3 5).trans_eq (by ring)
      have hψ_bound : F_ψi.nodeCount ≤ 9437184 * M ^ 15 * F_in.nodeCount := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 24 hpow5) hFsh_nc
        linarith [show 24 * (32768 * M ^ 15) * (12 * F_in.nodeCount) =
          9437184 * M ^ 15 * F_in.nodeCount by ring]
      have hφ_eq_nc : F_φi.nodeCount = F_ψi.nodeCount + 2 := by
        simp [F_φi, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
      rw [hφ_eq_nc]
      have h_m25 : 9437186 * M ^ 15 ≤ M ^ 25 := by
        have h10 : 9437186 ≤ M ^ 10 :=
          le_trans (by norm_num : 9437186 ≤ 5 ^ 10) (Nat.pow_le_pow_left hM5 10)
        calc 9437186 * M ^ 15 ≤ M ^ 10 * M ^ 15 := Nat.mul_le_mul_right (M ^ 15) h10
          _ = M ^ 25 := by rw [← pow_add]
      have h2 : 2 ≤ 2 * (M ^ 15 * F_in.nodeCount) :=
        Nat.le_mul_of_pos_right 2 (Nat.mul_pos (Nat.pow_pos (by omega)) hFin1)
      linarith [Nat.mul_le_mul_right F_in.nodeCount h_m25,
        show 2 * (M ^ 15 * F_in.nodeCount) = 2 * M ^ 15 * F_in.nodeCount by ring]
  choose F_φ hFφ_poly hFφ_pd hFφ_nc using hroot_step
  let F_prod : SPFormula L n := SPFormula.prodOn univ F_φ
  let nodes_d2 : Fin (d ^ 2 + 1) ↪ L := Fin.valEmbedding.trans (Infinite.natEmbedding L)
  let F_tr : SPFormula L n := subsetLowPartNodesFormula nodes_d2 univ d F_prod
  let F_sc : SPFormula L n := SPFormula.add ![((-1 : L) ^ m * c_m) ^ (p ^ ℓ)] ![F_tr]
  let F_out : SPFormula L n :=
    SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) (-b)) F_sc
  refine ⟨F_out, ?_, ?_, ?_⟩
  · have hprod_deg := subsetDegree_univ_prod_truncTotal_le (q :=
    p ^ ℓ) hm_le P_g α F_prod.polynomial
      (by simp [F_prod, SPFormula.polynomial_prodOn, hFφ_poly]; rfl)
    rw [SPFormula.polynomial_substFormula]
    have hsc_poly : F_sc.polynomial =
        MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
          truncateTotalDegree d
            (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) := by
      simp [F_sc, F_tr, F_prod, polynomial_subsetLowPartNodesFormula nodes_d2 univ hprod_deg d,
        subsetLowPart_univ, SPFormula.polynomial_prodOn, hFφ_poly]
    rw [hsc_poly, _root_.map_pow (MvPolynomial.map (algebraMap F L)) g (p ^ ℓ), ← hrec_g,
      MvPolynomial.shift]
    exact congrArg (fun u => aeval u _)
      (funext fun i => by simp [SPFormula.polynomial_affineInput])
  · refine (SPFormula.productDepth_substFormula_le (B := 0)
      (fun i => (SPFormula.productDepth_affineInput _ _ _ i).le) _).trans ?_
    rw [add_zero, show F_sc = _ from rfl, SPFormula.productDepth_add]
    refine Finset.sup_le fun idx _ => ?_
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    refine (productDepth_subsetLowPartNodesFormula_le _ _ _ _).trans ?_
    exact (SPFormula.productDepth_prodOn_le (p := F_in.productDepth + 3)
      fun i _ => hFφ_pd i).trans (by omega)
  · rw [charPFormulaCost]
    have hd2_M := (charP_size_poly_bounds d n (p ^ ℓ) e hpℓe_le hpℓ_le he_le).2.1
    generalize hM_def : d + 5 = M at hFφ_nc hd2_M ⊢
    have hM5 : 5 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    have hd1_M : d + 1 ≤ M := by omega
    clear hM_def
    have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
    have hprod_nc : F_prod.nodeCount ≤ M ^ 26 * F_in.nodeCount := by
      rw [SPFormula.nodeCount_prodOn]
      have hs : ∑ i : Fin m, (F_φ i).nodeCount ≤ d * (M ^ 25 * F_in.nodeCount) := by
        calc _ ≤ ∑ _i : Fin m, (M ^ 25 * F_in.nodeCount) := sum_le_sum fun i _ => hFφ_nc i
          _ = m * (M ^ 25 * F_in.nodeCount) := by rw [sum_const, card_fin, smul_eq_mul]
          _ ≤ d * (M ^ 25 * F_in.nodeCount) := Nat.mul_le_mul_right _ hm_le
      have h1 : 1 ≤ M ^ 25 * F_in.nodeCount :=
        (Nat.one_le_pow 25 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
      calc (∑ i : Fin m, (F_φ i).nodeCount) + 1
          ≤ (d + 1) * (M ^ 25 * F_in.nodeCount) := by linarith
        _ ≤ M * (M ^ 25 * F_in.nodeCount) := Nat.mul_le_mul_right _ hd1_M
        _ = M ^ 26 * F_in.nodeCount := by rw [← mul_assoc, ← pow_succ']
    have htr_nc : F_tr.nodeCount ≤ 4 * M ^ 28 * F_in.nodeCount := by
      refine (nodeCount_subsetLowPartNodesFormula_le nodes_d2 univ d F_prod).trans ?_
      have hmul := Nat.mul_le_mul hd2_M hprod_nc
      have h1_28 : 1 ≤ M ^ 28 * F_in.nodeCount :=
        (Nat.one_le_pow 28 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
      linarith [show (3 * M ^ 2) * (M ^ 26 * F_in.nodeCount) = 3 * M ^ 28 * F_in.nodeCount by ring]
    have hsc_nc : F_sc.nodeCount ≤ 5 * M ^ 28 * F_in.nodeCount := by
      have h1 : F_sc.nodeCount = F_tr.nodeCount + 1 := by
        simp [F_sc, SPFormula.add, Formula.nodeCount_gate]
      have h1_28 : 1 ≤ M ^ 28 * F_in.nodeCount :=
        (Nat.one_le_pow 28 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
      linarith
    refine (SPFormula.nodeCount_substFormula_le (S := 3)
      (fun i => (SPFormula.nodeCount_affineInput _ _ _ i).le) (by omega) F_sc).trans ?_
    have h15 : 15 * M ^ 28 ≤ M ^ 30 := by
      have h2 : 15 ≤ M ^ 2 :=
        le_trans (by norm_num : 15 ≤ 5 ^ 2) (Nat.pow_le_pow_left hM5 2)
      exact (Nat.mul_le_mul_right _ h2).trans_eq (by rw [← pow_add])
    calc F_sc.nodeCount * 3 ≤ (5 * M ^ 28 * F_in.nodeCount) * 3 :=
          Nat.mul_le_mul_right 3 hsc_nc
      _ = 15 * M ^ 28 * F_in.nodeCount := by ring
      _ ≤ M ^ 30 * F_in.nodeCount := Nat.mul_le_mul_right _ h15

/-- **Positive-characteristic `SPCircuit` factor closure over PerfectField → IsAlgClosed** for an
irreducible divisor `g ∣ f` of exact multiplicity `p ^ ℓ * e` (`Nat.Coprime p e`). -/
theorem exists_spCircuit_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L] {n d ℓ e : ℕ}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ C_out : SPCircuit L n,
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 5 ∧
      C_out.depth ≤ C_in.depth + 23 ∧
      wireSize C_out ≤ (d + n + 6) ^ 36 * wireSize C_in := by
  classical
  have hp_prime : p.Prime := Fact.out
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  set m := g.totalDegree
  obtain ⟨a, b, c_m, α, hm_le, hpℓe_le, hpℓ_le, he_le, _hc_m, hsh_deg, htaylor, hadd_φ, hrec_g⟩ :=
    exists_charP_irreducible_root_setup (L := L) he1 hf0 hd hg_irr hndvd hf_eq
  set g_L := MvPolynomial.map ι g; set f_L := MvPolynomial.map ι f
  set P_g := C c_m⁻¹ * preprocPoly a b g_L; set P_f := preprocPoly a b f_L
  let C_Pf : SPCircuit L (n + 1) :=
    substCircuit (preprocInputCircuit a b) (mapSPCircuit ι C_in)
  have hCPf_poly : C_Pf.polynomial = P_f := by
    rw [polynomial_substCircuit, polynomial_mapSPCircuit, hC_in]
    exact congrArg (fun u => aeval u f_L) (funext fun i => polynomial_preprocInputCircuit a b i)
  have hroot_step : ∀ i : Fin m, ∃ C_φi : SPCircuit L n,
      C_φi.polynomial = MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ)) ∧
      C_φi.productDepth ≤ C_in.productDepth + 3 ∧
      C_φi.depth ≤ C_in.depth + 16 ∧
      wireSize C_φi ≤ (d + n + 6) ^ 31 * wireSize C_in := by
    intro i
    obtain ⟨Q_i, hψ0, hQ0_ne, hfac_ps⟩ := htaylor i
    let C_sh : SPCircuit L (n + 1) := substCircuit (shiftLastInputCircuit (α i)) C_Pf
    have hCsh_poly : C_sh.polynomial =
        aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f := by
      rw [polynomial_substCircuit, hCPf_poly]
      exact congrArg (fun u => aeval u P_f)
        (funext fun k => polynomial_shiftLastInputCircuit (α i) k)
    obtain ⟨C_ψi, hCψ_poly, hCψ_pd, hCψ_d, hCψ_ws⟩ :=
      exists_spCircuit_implicit_root_charP (F := L) (L := L) hp_prime.pos he1 hpe
        C_sh (hCsh_poly ▸ hsh_deg i) hψ0 rfl hQ0_ne (by rw [hCsh_poly]; exact hfac_ps)
    let C_φi : SPCircuit L n := addCircuit ![1, α i ^ (p ^ ℓ)] ![C_ψi, constCircuit 1]
    refine ⟨C_φi, ?_, ?_, ?_, ?_⟩
    · simp only [C_φi, polynomial_addCircuit, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hCψ_poly, polynomial_constCircuit, map_one, one_mul, mul_one]
      exact hadd_φ i
    · refine productDepth_addCircuit_le _ _
        (Fin.forall_fin_two.mpr ⟨?_, by simp [productDepth_constCircuit]⟩)
      dsimp only [Matrix.cons_val_zero]
      refine hCψ_pd.trans (Nat.add_le_add_right ?_ 3)
      refine (productDepth_substCircuit_le (B := 0)
        (fun k => (productDepth_shiftLastInputCircuit (α i) k).le) _).trans ?_
      refine (productDepth_substCircuit_le (B := 0)
        (fun j => (productDepth_preprocInputCircuit a b j).le) _).trans (by simp)
    · have hsh_d : C_sh.depth ≤ C_in.depth + 4 := by
        refine (depth_substCircuit_le (fun k => depth_shiftLastInputCircuit_le (α i) k) _).trans ?_
        have hpf_d : C_Pf.depth ≤ (mapSPCircuit ι C_in).depth + 2 :=
          depth_substCircuit_le (fun j => depth_preprocInputCircuit_le a b j) (mapSPCircuit ι C_in)
        rw [depth_mapSPCircuit] at hpf_d; omega
      refine depth_addCircuit_le (D := C_in.depth + 15) _ _
        (Fin.forall_fin_two.mpr ⟨?_, by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, depth_constCircuit]; omega⟩)
      dsimp only [Matrix.cons_val_zero]; exact hCψ_d.trans (by omega)
    · have hb := charP_size_poly_bounds d n (p ^ ℓ) e hpℓe_le hpℓ_le he_le
      have hnR1 := hb.2.2.1; have hnR2 := hb.2.2.2.1; have hbase_R3 := hb.2.2.2.2.1
      clear hb
      generalize hR_def : d + n + 6 = R at hnR1 hnR2 hbase_R3 ⊢
      have ⟨hR6, hR1, h2n4_R⟩ : 6 ≤ R ∧ 1 ≤ R ∧ 2 * n + 4 ≤ 2 * R := by omega
      clear hR_def
      have hW1 : 1 ≤ wireSize C_in := wireSize_pos C_in
      have hCPf_ws : wireSize C_Pf ≤ 6 * R ^ 2 * wireSize C_in := by
        have h1 := wireSize_substCircuit_le (preprocInputCircuit a b) (mapSPCircuit ι C_in)
        rw [wireSize_mapSPCircuit] at h1
        have hs : ∑ j : Fin n, wireSize (preprocInputCircuit a b j) ≤ n * (4 * n + 9) :=
          (sum_le_sum fun j _ => wireSize_preprocInputCircuit_le a b j).trans_eq
            (by rw [sum_const, card_fin, smul_eq_mul])
        have h5R2 := ((Nat.add_le_add_right hs (n + 1)).trans hnR1).trans
          (Nat.le_mul_of_pos_right _ hW1)
        have h1R2 : wireSize C_in ≤ R ^ 2 * wireSize C_in := by
          simpa using Nat.mul_le_mul_right (wireSize C_in) (Nat.one_le_pow 2 R hR1)
        exact (h1.trans_eq (by ring)).trans
          ((Nat.add_le_add h1R2 h5R2).trans_eq (by ring))
      have hCsh_ws : wireSize C_sh ≤ 11 * R ^ 2 * wireSize C_in := by
        have h1 := wireSize_substCircuit_le (shiftLastInputCircuit (α i)) C_Pf
        have hs : ∑ k : Fin (n + 1), wireSize (shiftLastInputCircuit (α i) k) ≤
            (n + 1) * (3 * n + 7) :=
          (sum_le_sum fun k _ => wireSize_shiftLastInputCircuit_le (α i) k).trans_eq
            (by rw [sum_const, card_fin, smul_eq_mul])
        have h5R2 := ((Nat.add_le_add_right hs (n + 1)).trans hnR2).trans
          (Nat.le_mul_of_pos_right _ hW1)
        exact (h1.trans_eq (by ring)).trans
          ((Nat.add_le_add hCPf_ws h5R2).trans_eq (by ring))
      have hpow6 :
          ((d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + n + 3) ^ 6 ≤ 262144 * R ^ 18 :=
        (Nat.pow_le_pow_left hbase_R3 6).trans_eq (by ring)
      have hψ_ws : wireSize C_ψi ≤ 69206016 * R ^ 20 * wireSize C_in :=
        hCψ_ws.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 24 hpow6) hCsh_ws).trans_eq (by ring))
      have hφ_ws := wireSize_addCircuit_le ![1, α i ^ (p ^ ℓ)] ![C_ψi, constCircuit 1]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        wireSize_constCircuit] at hφ_ws
      change wireSize C_φi ≤ _ at hφ_ws
      have htail : 2 * n + 4 ≤ 4 * R ^ 20 * wireSize C_in :=
        ((h2n4_R.trans (Nat.mul_le_mul_right R (by omega : 2 ≤ 4))).trans
          (Nat.mul_le_mul_left 4
            (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 20)))).trans
              (Nat.le_mul_of_pos_right _ hW1)
      have h_r31 : 69206020 * R ^ 20 ≤ R ^ 31 := by
        have h11 : 69206020 ≤ R ^ 11 :=
          le_trans (by norm_num : 69206020 ≤ 6 ^ 11) (Nat.pow_le_pow_left hR6 11)
        exact (Nat.mul_le_mul_right (R ^ 20) h11).trans_eq (by rw [← pow_add])
      exact (hφ_ws.trans_eq (by ring)).trans
        (((Nat.add_le_add hψ_ws htail).trans_eq (by ring)).trans
          (Nat.mul_le_mul_right (wireSize C_in) h_r31))
  choose C_φ hCφ_poly hCφ_pd hCφ_d hCφ_ws using hroot_step
  let C_prod : SPCircuit L n := prodOnCircuit univ C_φ
  let nodes_d2 : Fin (d ^ 2 + 1) ↪ L := Fin.valEmbedding.trans (Infinite.natEmbedding L)
  let C_tr : SPCircuit L n := subsetLowPartNodesCircuit nodes_d2 univ d C_prod
  let C_sc : SPCircuit L n := addCircuit ![((-1 : L) ^ m * c_m) ^ (p ^ ℓ)] ![C_tr]
  let C_out : SPCircuit L n :=
    substCircuit (affineInputCircuit id (fun _ => 1) (-b)) C_sc
  refine ⟨C_out, ?_, ?_, ?_, ?_⟩
  · have hprod_deg := subsetDegree_univ_prod_truncTotal_le (q :=
    p ^ ℓ) hm_le P_g α C_prod.polynomial
      (by simp [C_prod, polynomial_prodOnCircuit, hCφ_poly]; rfl)
    rw [polynomial_substCircuit]
    have hsc_poly : C_sc.polynomial =
        MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
          truncateTotalDegree d
            (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) := by
      simp [C_sc, C_tr, C_prod, polynomial_subsetLowPartNodesCircuit nodes_d2 univ hprod_deg d,
        subsetLowPart_univ, polynomial_prodOnCircuit, hCφ_poly]
    rw [hsc_poly, _root_.map_pow (MvPolynomial.map (algebraMap F L)) g (p ^ ℓ), ← hrec_g,
      MvPolynomial.shift]
    exact congrArg (fun u => aeval u _)
      (funext fun i => by simp [polynomial_affineInputCircuit])
  · refine (productDepth_substCircuit_le (B := 0)
      (fun i => (productDepth_affineInputCircuit _ _ _ i).le) _).trans ?_
    rw [add_zero]
    refine productDepth_addCircuit_le _ _ fun idx => ?_
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    refine (productDepth_subsetLowPartNodesCircuit_le _ _ _ _).trans ?_
    exact (productDepth_prodOnCircuit_le (Δ := C_in.productDepth + 3)
      fun i _ => hCφ_pd i).trans (by omega)
  · have hprod_d : C_prod.depth ≤ C_in.depth + 17 :=
      depth_prodOnCircuit_le (D := C_in.depth + 16) fun i _ => hCφ_d i
    have htr_d : C_tr.depth ≤ C_in.depth + 20 :=
      (depth_subsetLowPartNodesCircuit_le _ _ _ _).trans (by omega)
    have hsc_d : C_sc.depth ≤ C_in.depth + 21 :=
      depth_addCircuit_le (D := C_in.depth + 20) _ _ fun idx => by fin_cases idx; exact htr_d
    exact (depth_substCircuit_le (fun i => depth_affineInputCircuit_le _ _ _ i) C_sc).trans
      (by omega)
  · obtain ⟨hd2_R2, hn1_sq_R2, hd2n_R2, haff_R2⟩ :=
      (charP_size_poly_bounds d n (p ^ ℓ) e hpℓe_le hpℓ_le he_le).2.2.2.2.2
    generalize hR_def : d + n + 6 = R at hCφ_ws hd2_R2 hn1_sq_R2 hd2n_R2 haff_R2 ⊢
    have ⟨hR6, hR1, hd_R, hmn1_R, hn2_R⟩ :
        6 ≤ R ∧ 1 ≤ R ∧ d ≤ R ∧ m + n + 1 ≤ R ∧ n + 2 ≤ R := by omega
    clear hR_def
    have hW1 : 1 ≤ wireSize C_in := wireSize_pos C_in
    have hprod_ws : wireSize C_prod ≤ 2 * R ^ 32 * wireSize C_in := by
      refine (wireSize_prodOnCircuit_le univ C_φ).trans ?_
      have hs : ∑ i ∈ (univ : Finset (Fin m)), wireSize (C_φ i) ≤
          R ^ 32 * wireSize C_in := by
        have h1 : ∑ i ∈ (univ : Finset (Fin m)), wireSize (C_φ i) ≤
            d * (R ^ 31 * wireSize C_in) :=
          ((sum_le_sum fun i _ => hCφ_ws i).trans_eq
            (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])).trans
              (Nat.mul_le_mul_right _ hm_le)
        exact h1.trans ((Nat.mul_le_mul_right _ hd_R).trans_eq
          (by rw [← mul_assoc, ← pow_succ']))
      rw [card_univ, Fintype.card_fin]
      have htail : m + n + 1 ≤ R ^ 32 * wireSize C_in :=
        (hmn1_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 32))).trans
          (Nat.le_mul_of_pos_right _ hW1)
      exact (le_of_eq (by ring)).trans ((Nat.add_le_add hs htail).trans_eq (by ring))
    have htr_ws : wireSize C_tr ≤ 4 * R ^ 34 * wireSize C_in := by
      refine (wireSize_subsetLowPartNodesCircuit_le nodes_d2 univ d C_prod).trans ?_
      have h4_3 : 4 * R ^ 2 ≤ R ^ 3 :=
        (Nat.mul_le_mul_right _ (by omega : 4 ≤ R)).trans_eq (by rw [← pow_succ'])
      have hn2 : 4 * (n + 1) ^ 2 ≤ R ^ 32 * wireSize C_in :=
        (((Nat.mul_le_mul_left 4 hn1_sq_R2).trans h4_3).trans
          (Nat.pow_le_pow_right hR1 (by omega))).trans (Nat.le_mul_of_pos_right _ hW1)
      have hmul : (d ^ 2 + 1) * (wireSize C_prod + 4 * (n + 1) ^ 2) ≤
          3 * R ^ 34 * wireSize C_in :=
        (Nat.mul_le_mul hd2_R2 (Nat.add_le_add hprod_ws hn2)).trans_eq (by ring)
      have h2_3 : 2 * R ^ 2 ≤ R ^ 3 :=
        (Nat.mul_le_mul_right _ (by omega : 2 ≤ R)).trans_eq (by rw [← pow_succ'])
      have htail : (d ^ 2 + 1) + n + 1 ≤ R ^ 34 * wireSize C_in :=
        ((hd2n_R2.trans h2_3).trans (Nat.pow_le_pow_right hR1 (by omega))).trans
          (Nat.le_mul_of_pos_right _ hW1)
      exact ((le_of_eq (by ring)).trans (Nat.add_le_add hmul htail)).trans_eq (by ring)
    have hsc_ws : wireSize C_sc ≤ 5 * R ^ 34 * wireSize C_in := by
      have h1 := wireSize_addCircuit_le ![((-1 : L) ^ m * c_m) ^ (p ^ ℓ)] ![C_tr]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
      change wireSize C_sc ≤ _ at h1
      have hn2_34 : n + 2 ≤ R ^ 34 * wireSize C_in :=
        (hn2_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 34))).trans
          (Nat.le_mul_of_pos_right _ hW1)
      exact (h1.trans_eq (by ring)).trans ((Nat.add_le_add htr_ws hn2_34).trans_eq (by ring))
    refine (wireSize_substCircuit_le _ C_sc).trans ?_
    have haff : (∑ i : Fin n, wireSize (affineInputCircuit id (fun _ => (1 : L)) (-b) i)) + n ≤
        R ^ 34 * wireSize C_in := by
      have hs : ∑ i : Fin n, wireSize (affineInputCircuit id (fun _ => (1 : L)) (-b) i) ≤
          n * (3 * n + 4) :=
        (sum_le_sum fun i _ => wireSize_affineInputCircuit_le _ _ _ i).trans_eq
          (by rw [sum_const, card_fin, smul_eq_mul])
      have h4_3 : 4 * R ^ 2 ≤ R ^ 3 :=
        (Nat.mul_le_mul_right (R ^ 2) (by omega : 4 ≤ R)).trans_eq (by rw [← pow_succ'])
      exact ((Nat.add_le_add_right hs n).trans haff_R2).trans
        ((h4_3.trans (Nat.pow_le_pow_right hR1 (by omega))).trans (Nat.le_mul_of_pos_right _ hW1))
    have h6_36 : 6 * R ^ 34 ≤ R ^ 36 :=
      ((Nat.mul_le_mul_right (R ^ 34) hR6).trans_eq (by rw [← pow_succ'])).trans
        (Nat.pow_le_pow_right hR1 (by omega))
    exact (le_of_eq (by ring)).trans
      (((Nat.add_le_add hsc_ws haff).trans_eq (by ring)).trans
        (Nat.mul_le_mul_right (wireSize C_in) h6_36))

/-- **Positive-characteristic `SPFormula` factor closure over an algebraically closed field** for an
irreducible divisor `g ∣ f` of exact multiplicity `p ^ ℓ * e`. -/
theorem exists_spFormula_pow_charP_isAlgClosed {L : Type*} [Field L] {p : ℕ} [CharP L p]
    [Fact p.Prime] [IsAlgClosed L] {n d ℓ e : ℕ}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) L} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (F_in : SPFormula L n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula L n,
      F_out.polynomial = g ^ (p ^ ℓ) ∧
      F_out.productDepth ≤ F_in.productDepth + 5 ∧
      F_out.nodeCount ≤ charPFormulaCost d * F_in.nodeCount := by
  have _ : PerfectField L := perfectField_of_isAlgClosed
  obtain ⟨F_out, hpoly, hpd, hnc⟩ :=
    exists_spFormula_pow_charP_of_irreducible_dvd (F := L) (L := L)
      he1 hpe hf0 hd hg_irr hndvd hf_eq F_in hF_in
  rw [Algebra.algebraMap_self, MvPolynomial.map_id] at hpoly
  exact ⟨F_out, hpoly, hpd, hnc⟩

/-- **Positive-characteristic `SPCircuit` factor closure over an algebraically closed field** for an
irreducible divisor `g ∣ f` of exact multiplicity `p ^ ℓ * e`. -/
theorem exists_spCircuit_pow_charP_isAlgClosed {L : Type*} [Field L] {p : ℕ} [CharP L p]
    [Fact p.Prime] [IsAlgClosed L] {n d ℓ e : ℕ}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) L} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (C_in : SPCircuit L n) (hC_in : C_in.polynomial = f) :
    ∃ C_out : SPCircuit L n,
      C_out.polynomial = g ^ (p ^ ℓ) ∧
      C_out.productDepth ≤ C_in.productDepth + 5 ∧
      C_out.depth ≤ C_in.depth + 23 ∧
      wireSize C_out ≤ (d + n + 6) ^ 36 * wireSize C_in := by
  have _ : PerfectField L := perfectField_of_isAlgClosed
  obtain ⟨C_out, hpoly, hpd, hd_out, hws⟩ :=
    exists_spCircuit_pow_charP_of_irreducible_dvd (F := L) (L := L)
      he1 hpe hf0 hd hg_irr hndvd hf_eq C_in hC_in
  rw [Algebra.algebraMap_self, MvPolynomial.map_id] at hpoly
  exact ⟨C_out, hpoly, hpd, hd_out, hws⟩

/-- **Positive-characteristic binary `Formula` factor closure** for an irreducible divisor `g ∣ f`
of exact multiplicity `p ^ ℓ * e` over `PerfectField F` via `IsAlgClosed L`. -/
theorem exists_arithFormula_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L]
    {n d ℓ e : ℕ} (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (F_in : Formula (arithSignature F) n) (hF_in : arithFormulaPoly F_in = f) :
    ∃ F_out : Formula (arithSignature L) n,
      arithFormulaPoly F_out = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      F_out.nodeCount ≤ 5 * charPFormulaCost d * F_in.nodeCount := by
  obtain ⟨F_sp, hpoly, -, hnc⟩ :=
    exists_spFormula_pow_charP_of_irreducible_dvd (L := L) he1 hpe hf0 hd hg_irr hndvd hf_eq
      (arithFormulaToSPFormula F_in)
      ((polynomial_arithFormulaToSPFormula F_in).trans hF_in)
  refine ⟨spFormulaToArithFormula F_sp,
    (arithFormulaPoly_spFormulaToArithFormula F_sp).trans hpoly, ?_⟩
  rw [nodeCount_arithFormulaToSPFormula] at hnc
  exact (nodeCount_spFormulaToArithFormula_le F_sp).trans
    ((Nat.mul_le_mul_left 5 hnc).trans_eq (by ring))

private theorem exists_pow_prime_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ M : ℕ, 1 ≤ M → ∃ ℓ e : ℕ, 1 ≤ e ∧ Nat.Coprime p e ∧ M = p ^ ℓ * e := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM1
    by_cases hdvd : p ∣ M
    · obtain ⟨M', rfl⟩ := hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hM'1 : 1 ≤ M' := by
        rcases eq_or_ne M' 0 with rfl | h0
        · simp at hM1
        · omega
      obtain ⟨ℓ', e, he1, hcop, rfl⟩ := ih M' (by nlinarith) hM'1
      exact ⟨ℓ' + 1, e, he1, hcop, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, M, hM1, hp.coprime_iff_not_dvd.mpr hdvd, by simp⟩

/-- **Positive-characteristic constant-depth `SPCircuit` closure for arbitrary divisors `g ∣ f`**:
for any divisor `g ∣ f` (`f ≠ 0`, `f.totalDegree ≤ d`), there exists `ℓ ≤ Nat.log p d` such that
`g ^ (p ^ ℓ)` is computed over `L` within constant additive depth and `poly(d, n)` wire-size
overhead. -/
theorem exists_spCircuit_pow_charP_of_dvd_log {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L] {n d : ℕ}
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ (ℓ : ℕ) (C_out : SPCircuit L n),
      ℓ ≤ Nat.log p d ∧
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 8 ∧
      C_out.depth ≤ C_in.depth + 26 ∧
      wireSize C_out ≤ charPCircuitCost d n * wireSize C_in := by
  classical
  have hp_prime : p.Prime := Fact.out
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  set f_L := MvPolynomial.map ι f; set g_L := MvPolynomial.map ι g
  have hfL0 : f_L ≠ 0 :=
    fun h0 => hf0 (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
  have hgL0 : g_L ≠ 0 :=
    fun h0 => hg0 (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
  have hfL_deg : f_L.totalDegree ≤ d := (totalDegree_map_le ι f).trans hd
  have hdvd_L : g_L ∣ f_L := map_dvd (MvPolynomial.map ι) hdvd
  have hgL_deg : g_L.totalDegree ≤ d := by
    obtain ⟨u, hu⟩ := hdvd_L; have htot := hu ▸ hfL_deg
    rw [MvPolynomial.totalDegree_mul_of_isDomain hgL0 (right_ne_zero_of_mul (hu ▸ hfL0))] at htot
    omega
  obtain ⟨c_g, k_irr, hs, _, hk_le, hgL_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hgL0
  let C_fL : SPCircuit L n := mapSPCircuit ι C_in
  have hCfL_poly : C_fL.polynomial = f_L :=
    (polynomial_mapSPCircuit ι C_in).trans (congrArg (MvPolynomial.map ι) hC_in)
  have hirr_data : ∀ j : Fin k_irr, ∃ (ℓ_j : ℕ) (C_j : SPCircuit L n),
      p ^ ℓ_j ≤ d ∧ ℓ_j ≤ Nat.log p d ∧ C_j.polynomial = (hs j) ^ (p ^ ℓ_j) ∧
      C_j.productDepth ≤ C_in.productDepth + 5 ∧ C_j.depth ≤ C_in.depth + 23 ∧
      wireSize C_j ≤ (d + n + 6) ^ 36 * wireSize C_in := by
    intro j
    obtain ⟨hh_irr, hm1, hh_dvd_gL⟩ := hhs j
    obtain ⟨M_j, u_j, hM1, hMd_mul, _, hndvd_u, hfL_fac⟩ :=
      exists_pow_mul_not_dvd_of_irreducible hh_irr hfL0 (hh_dvd_gL.trans hdvd_L)
    have hM_le : M_j ≤ d := (Nat.le_mul_of_pos_right M_j hm1).trans (hMd_mul.trans hfL_deg)
    obtain ⟨ℓ_j, e_j, he1, hpe, hM_eq⟩ := exists_pow_prime_mul_coprime hp_prime M_j hM1
    rw [hM_eq] at hfL_fac hM_le
    have hpℓ_le_d : p ^ ℓ_j ≤ d := (Nat.le_mul_of_pos_right _ he1).trans hM_le
    have hℓ_log : ℓ_j ≤ Nat.log p d := Nat.le_log_of_pow_le hp_prime.one_lt hpℓ_le_d
    obtain ⟨C_j, hCj_poly, hCj_pd, hCj_d, hCj_ws⟩ :=
      exists_spCircuit_pow_charP_isAlgClosed he1 hpe hfL0 hfL_deg hh_irr hndvd_u hfL_fac
        C_fL hCfL_poly
    rw [productDepth_mapSPCircuit] at hCj_pd; rw [depth_mapSPCircuit] at hCj_d
    rw [wireSize_mapSPCircuit] at hCj_ws
    exact ⟨ℓ_j, C_j, hpℓ_le_d, hℓ_log, hCj_poly, hCj_pd, hCj_d, hCj_ws⟩
  choose ℓ_fn C_fn hpℓ_fn hℓ_log_fn hC_poly_fn hC_pd_fn hC_d_fn hC_ws_fn using hirr_data
  let ℓ : ℕ := (univ : Finset (Fin k_irr)).sup ℓ_fn
  have hℓ_le_log : ℓ ≤ Nat.log p d := Finset.sup_le fun j _ => hℓ_log_fn j
  have hℓ_ge (j : Fin k_irr) : ℓ_fn j ≤ ℓ := Finset.le_sup (mem_univ j)
  have hpℓ_max_le : p ^ ℓ ≤ d + 1 := by
    rcases eq_or_ne k_irr 0 with hk0 | hk0
    · subst hk0; simp [ℓ]
    · have hne : (univ : Finset (Fin k_irr)).Nonempty :=
        univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk0))
      obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup univ hne ℓ_fn
      change ℓ = ℓ_fn j₀ at hj₀; rw [hj₀]; exact (hpℓ_fn j₀).trans (Nat.le_succ d)
  let C_raised (j : Fin k_irr) : SPCircuit L n :=
    prodOnCircuit (range (p ^ (ℓ - ℓ_fn j))) fun _ => C_fn j
  let C_prod : SPCircuit L n := prodOnCircuit univ C_raised
  let C_out : SPCircuit L n := addCircuit ![c_g ^ (p ^ ℓ)] ![C_prod]
  refine ⟨ℓ, C_out, hℓ_le_log, ?_, ?_, ?_, ?_⟩
  · have hraised_poly (j : Fin k_irr) : (C_raised j).polynomial = (hs j) ^ (p ^ ℓ) := by
      simp only [C_raised, polynomial_prodOnCircuit, prod_const, card_range, hC_poly_fn,
        ← pow_mul, ← pow_add, Nat.add_sub_of_le (hℓ_ge j)]
    simp only [C_out, C_prod, polynomial_addCircuit, Fin.sum_univ_one, Matrix.cons_val_zero,
      polynomial_prodOnCircuit, hraised_poly]
    rw [_root_.map_pow (MvPolynomial.map ι) g (p ^ ℓ)]
    change _ = g_L ^ (p ^ ℓ)
    rw [hgL_eq, mul_pow, ← C_pow, prod_pow]
  · refine productDepth_addCircuit_le _ _ fun idx => ?_
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    refine (productDepth_prodOnCircuit_le (Δ := C_in.productDepth + 6) fun j _ => ?_).trans
      (by omega)
    exact (productDepth_prodOnCircuit_le (Δ := C_in.productDepth + 5)
      fun _ _ => hC_pd_fn j).trans (by omega)
  · refine (depth_addCircuit_le (D := C_in.depth + 25) _ _ fun idx => ?_).trans (by omega)
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    refine depth_prodOnCircuit_le (D := C_in.depth + 24) fun j _ => ?_
    exact depth_prodOnCircuit_le (D := C_in.depth + 23) fun _ _ => hC_d_fn j
  · rw [charPCircuitCost]
    have hk_d : k_irr ≤ d := hk_le.trans hgL_deg
    have hp_sub_all (j : Fin k_irr) : p ^ (ℓ - ℓ_fn j) ≤ d + 1 :=
      (Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le _ _)).trans hpℓ_max_le
    generalize hR_def : d + n + 6 = R at hC_ws_fn ⊢
    have ⟨hR6, hR1, hd1_R, hd_R, htail2_R, hn2_R⟩ :
        6 ≤ R ∧ 1 ≤ R ∧ d + 1 ≤ R ∧ d ≤ R ∧ k_irr + n + 1 ≤ R ∧ n + 2 ≤ R := by omega
    have htail1_R (j : Fin k_irr) : p ^ (ℓ - ℓ_fn j) + n + 1 ≤ 2 * R := by
      have := hp_sub_all j; omega
    clear hR_def
    have hW1 : 1 ≤ wireSize C_in := wireSize_pos C_in
    have hraised_ws (j : Fin k_irr) : wireSize (C_raised j) ≤ 2 * R ^ 37 * wireSize C_in := by
      refine (wireSize_prodOnCircuit_le _ _).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
      have hmul := (Nat.mul_le_mul ((hp_sub_all j).trans hd1_R) (hC_ws_fn j)).trans_eq
        (by rw [← mul_assoc, ← pow_succ'])
      have h2_2 : 2 * R ≤ R ^ 2 :=
        (Nat.mul_le_mul_right R (by omega : 2 ≤ R)).trans_eq (by rw [← sq])
      have htail : p ^ (ℓ - ℓ_fn j) + n + 1 ≤ R ^ 37 * wireSize C_in :=
        (((htail1_R j).trans h2_2).trans
          (Nat.pow_le_pow_right hR1 (by omega))).trans (Nat.le_mul_of_pos_right _ hW1)
      exact (le_of_eq (by ring)).trans ((Nat.add_le_add hmul htail).trans_eq (by ring))
    have hprod_ws : wireSize C_prod ≤ 3 * R ^ 38 * wireSize C_in := by
      refine (wireSize_prodOnCircuit_le univ C_raised).trans ?_
      have hs_sum : ∑ j ∈ (univ : Finset (Fin k_irr)), wireSize (C_raised j) ≤
          2 * R ^ 38 * wireSize C_in :=
        (((sum_le_sum fun j _ => hraised_ws j).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])).trans
            (Nat.mul_le_mul_right _ hk_d)).trans
              ((Nat.mul_le_mul_right _ hd_R).trans_eq (by ring))
      rw [card_univ, Fintype.card_fin]
      have htail : k_irr + n + 1 ≤ R ^ 38 * wireSize C_in :=
        (htail2_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 38))).trans
          (Nat.le_mul_of_pos_right _ hW1)
      exact (le_of_eq (by ring)).trans ((Nat.add_le_add hs_sum htail).trans_eq (by ring))
    have h1 := wireSize_addCircuit_le ![c_g ^ (p ^ ℓ)] ![C_prod]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
    change wireSize C_out ≤ _ at h1
    have htail : n + 2 ≤ R ^ 38 * wireSize C_in :=
      (hn2_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 38))).trans
        (Nat.le_mul_of_pos_right _ hW1)
    have h4_40 : 4 * R ^ 38 ≤ R ^ 40 :=
      ((Nat.mul_le_mul_right _ (by omega : 4 ≤ R)).trans_eq (by rw [← pow_succ'])).trans
        (Nat.pow_le_pow_right hR1 (by omega))
    exact (h1.trans_eq (by ring)).trans
      (((Nat.add_le_add hprod_ws htail).trans_eq (by ring)).trans
        (Nat.mul_le_mul_right (wireSize C_in) h4_40))

end CharPClosure

end PaperLib.Computability.Circuit
