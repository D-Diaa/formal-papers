/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence.CyclotomicBernoulliValuation
public import PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence.CuspidalEigenformLifting

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Complete-DVR Cyclotomic Klingen--Eisenstein Congruence Lower Bounds and Realizations

Standalone textbook extension of `CongruenceLowerBound` and `CuspidalEigenformLifting` from
$\mathbb{Z}_\ell$ to finite-free complete DVR extensions $\mathcal{O}' / \mathbb{Z}_\ell$ of
residue degree $f$ and arbitrary-order Dirichlet characters $\chi$ valued in cyclotomic fields
$K_\chi = \mathbb{Q}(\zeta_d)$ (Skinner--Urban 2014; Hsieh 2014; Washington 1997).

## Main results

* **Base-change length**: `isLocalHom_of_finite_injective`,
  `length_restrictScalars_eq_residueDeg_mul`, `length_dvr_quotient_pow_uniformizer`,
  `length_restrictScalars_dvr_quotient_pow_uniformizer`.
* **Complete-DVR bounds**: `dvr_klingen_eisenstein_congruence_lower_bound`,
  `carlitz_dvr_klingen_eisenstein_congruence_lower_bound`,
  `dvr_definite_eisenstein_congruence_lower_bound`.
* **Multi-prime & multi-character**: `galoisOrbit_klingen_eisenstein_congruence_lower_bound`,
  `multiChar_cyclotomic_eisenstein_congruence_lower_bound`.
* **Universal model & witnesses**: `dvrTwoRank_eisenstein_and_splitting`,
  `dvrTwoRankRealization_of_dvr`, `EisensteinPadicTwo` ($\cong \mathbb{Z}_2[\zeta_3]$, $f = 2$),
  `chiFourModFive` ($\ell = 293$), and `chiThreeModSeven` ($\ell = 79, 2$).

## References

* L. Carlitz, J. Reine Angew. Math. **202** (1959), 174--182, doi:10.1515/crll.1959.202.174.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997.
* C. Skinner and E. Urban, Invent. Math. **195** (2014), 1--277, doi:10.1007/s00222-013-0448-1.
* M.-L. Hsieh, J. Amer. Math. Soc. **27** (2014), 753--862, doi:10.1090/S0894-0347-2014-00786-4.
-/

public noncomputable section

universe u

open scoped BigOperators NumberField
open IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal (dvr_length_quotient_pow_uniformizer)

namespace PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence

/-! ### 1. Base-Change Length Formula over Local and DVR Extensions -/

/-- Any injective finite algebra map $\mathcal{O} \to \mathcal{O}'$ into a commutative ring is a
local homomorphism (`IsLocalHom`). -/
theorem isLocalHom_of_finite_injective {𝒪 𝒪' : Type*} [CommRing 𝒪] [CommRing 𝒪']
    [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪'] (hinj : Function.Injective (algebraMap 𝒪 𝒪')) :
    IsLocalHom (algebraMap 𝒪 𝒪') := by
  constructor; rintro r ⟨u, hu⟩; let s : 𝒪' := (u⁻¹ : 𝒪'ˣ)
  have hrs : algebraMap 𝒪 𝒪' r * s = 1 := by rw [← hu]; exact Units.mul_inv u
  obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := 𝒪) s
  let n : ℕ := p.natDegree
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp_monic.coeff_natDegree, map_one,
    one_mul, add_comm] at hp_eval
  have hmul := congrArg (algebraMap 𝒪 𝒪' r ^ n * ·) hp_eval
  rw [mul_add, mul_zero, ← mul_pow, hrs, one_pow, Finset.mul_sum] at hmul
  have hterm : ∀ i ∈ Finset.range n,
      algebraMap 𝒪 𝒪' r ^ n * (algebraMap 𝒪 𝒪' (p.coeff i) * s ^ i) =
        algebraMap 𝒪 𝒪' r * algebraMap 𝒪 𝒪' (p.coeff i * r ^ (n - 1 - i)) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [show algebraMap 𝒪 𝒪' r ^ n = algebraMap 𝒪 𝒪' r * algebraMap 𝒪 𝒪' r ^ (n - 1 - i) *
      algebraMap 𝒪 𝒪' r ^ i by rw [← pow_succ', ← pow_add]; congr 1; omega, map_mul, map_pow]
    calc _ = algebraMap 𝒪 𝒪' r * (algebraMap 𝒪 𝒪' (p.coeff i) *
            algebraMap 𝒪 𝒪' r ^ (n - 1 - i)) * (algebraMap 𝒪 𝒪' r * s) ^ i := by rw [mul_pow]; ring
      _ = _ := by rw [hrs, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hmul
  refine IsUnit.of_mul_eq_one (-∑ i ∈ Finset.range n, p.coeff i * r ^ (n - 1 - i)) (hinj ?_)
  rw [map_mul, map_neg, map_sum, map_one]; linear_combination -hmul

private lemma length_restrictScalars_of_isSimpleModule {𝒪 𝒪' : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [CommRing 𝒪'] [IsLocalRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪']
    [IsLocalHom (algebraMap 𝒪 𝒪')] {Q : Type*} [AddCommGroup Q] [Module 𝒪' Q] [Module 𝒪 Q]
    [IsScalarTower 𝒪 𝒪' Q] (hQ : IsSimpleModule 𝒪' Q) :
    Module.length 𝒪 Q = (Module.finrank (ResidueField 𝒪) (ResidueField 𝒪') : ℕ∞) := by
  obtain ⟨I, hImax, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hQ
  let e' : Q ≃ₗ[𝒪'] ResidueField 𝒪' :=
    e.trans (Submodule.quotEquivOfEq I (maximalIdeal 𝒪') (eq_maximalIdeal hImax))
  rw [(e'.restrictScalars 𝒪).length_eq,
    Module.length_eq_of_surjective (R := ResidueField 𝒪) (S := 𝒪) residue_surjective,
    Module.length_eq_finrank]

/-- **Base-change length formula**: for a finite local homomorphism $\mathcal{O} \to \mathcal{O}'$
of local rings with residue degree $f$, $\mathrm{length}_{\mathcal{O}}(Q) = f \cdot
\mathrm{length}_{\mathcal{O}'}(Q)$. -/
theorem length_restrictScalars_eq_residueDeg_mul (𝒪 𝒪' : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    [CommRing 𝒪'] [IsLocalRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪']
    [IsLocalHom (algebraMap 𝒪 𝒪')] (Q : Type u) [AddCommGroup Q] [Module 𝒪' Q] [Module 𝒪 Q]
    [IsScalarTower 𝒪 𝒪' Q] :
    Module.length 𝒪 Q =
      (Module.finrank (ResidueField 𝒪) (ResidueField 𝒪') : ℕ∞) * Module.length 𝒪' Q := by
  set f : ℕ := Module.finrank (ResidueField 𝒪) (ResidueField 𝒪')
  by_cases htop : Module.length 𝒪' Q = ⊤
  · rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ResidueField 𝒪)
      (M := ResidueField 𝒪')).ne')]
    have hle := Submodule.length_le_length_restrictScalars 𝒪 (⊤ : Submodule 𝒪' Q)
    rw [Module.length_top, htop, Submodule.restrictScalars_top,
      (Submodule.topEquiv (R := 𝒪) (M := Q)).length_eq] at hle; exact top_le_iff.mp hle
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop; rw [← hn]
    suffices H : ∀ (m : ℕ) (M : Type u) [AddCommGroup M] [Module 𝒪' M] [Module 𝒪 M]
        [IsScalarTower 𝒪 𝒪' M], Module.length 𝒪' M = (m : ℕ∞) →
        Module.length 𝒪 M = (f : ℕ∞) * (m : ℕ∞) from H n Q hn.symm
    intro m; induction m with
    | zero =>
      intro M _ _ _ _ hm; have : Subsingleton M := Module.length_eq_zero_iff.mp hm
      rw [Nat.cast_zero, mul_zero, Module.length_eq_zero]
    | succ m ih =>
      intro M _ _ _ _ hm
      obtain ⟨s, hs_head, hs_last⟩ := isFiniteLength_iff_exists_compositionSeries.mp
        (Module.length_ne_top_iff.mp (by rw [hm]; exact ENat.natCast_ne_top _))
      have hslen : s.length = m + 1 :=
        Nat.cast_injective (hm ▸ Module.length_compositionSeries s hs_head hs_last)
      let N : Submodule 𝒪' M := s ⟨m, by omega⟩
      have hsimp : IsSimpleModule 𝒪' (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr
        (covBy_top_iff.mp (hs_last ▸ (show s ⟨m + 1, by omega⟩ = s.last from
          congrArg s (Fin.ext (by change m + 1 = s.length; omega))) ▸ s.step ⟨m, by omega⟩))
      have hex_O' := Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective
        N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      rw [hm, Module.length_eq_one_iff.mpr hsimp] at hex_O'
      have hN_len : Module.length 𝒪' N = (m : ℕ∞) := by
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (show Module.length 𝒪' N ≠ ⊤ from fun h ↦ by
          rw [h, top_add] at hex_O'; exact ENat.natCast_ne_top _ hex_O')
        rw [← hk] at hex_O' ⊢; exact congrArg Nat.cast (by
          have : m + 1 = k + 1 := Nat.cast_injective (by push_cast; exact hex_O'); omega)
      rw [Module.length_eq_add_of_exact (N.subtype.restrictScalars 𝒪) (N.mkQ.restrictScalars 𝒪)
        N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N), ih N hN_len,
        length_restrictScalars_of_isSimpleModule hsimp, Nat.cast_succ, mul_add, mul_one]

/-- Exact DVR length $\mathrm{length}_{\mathcal{O}'}(\mathcal{O}' / (\varpi^m)) = m$ for any
uniformizer $\varpi$ of a discrete valuation ring $\mathcal{O}'$. -/
theorem length_dvr_quotient_pow_uniformizer {𝒪' : Type*} [CommRing 𝒪'] [IsDomain 𝒪']
    [IsDiscreteValuationRing 𝒪'] {ϖ : 𝒪'} (hϖ : Irreducible ϖ) (m : ℕ) :
    Module.length 𝒪' (𝒪' ⧸ Ideal.span {ϖ ^ m}) = (m : ℕ∞) :=
  dvr_length_quotient_pow_uniformizer hϖ m

/-- **Base-change length of cyclic DVR quotients**: for a finite local DVR extension
$\mathcal{O}' / \mathcal{O}$ of residue degree $f$ and uniformizer $\varpi$,
$\mathrm{length}_{\mathcal{O}}(\mathcal{O}' / (\varpi^m)) = f \cdot m$. -/
theorem length_restrictScalars_dvr_quotient_pow_uniformizer (𝒪 : Type*) {𝒪' : Type*}
    [CommRing 𝒪] [IsLocalRing 𝒪] [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪']
    [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪'] [IsLocalHom (algebraMap 𝒪 𝒪')] {ϖ : 𝒪'}
    (hϖ : Irreducible ϖ) (m : ℕ) :
    Module.length 𝒪 (𝒪' ⧸ Ideal.span {ϖ ^ m}) =
      ((Module.finrank (ResidueField 𝒪) (ResidueField 𝒪') * m : ℕ) : ℕ∞) := by
  rw [length_restrictScalars_eq_residueDeg_mul 𝒪 𝒪', dvr_length_quotient_pow_uniformizer hϖ m,
    Nat.cast_mul]

/-! ### 2. Complete-DVR Klingen--Eisenstein & Definite Unitary Congruence Lower Bounds -/

/-- Transparent conclusion bundle for the Complete-DVR Klingen--Eisenstein congruence lower bound:
$\mathcal{O}'$- and $\mathbb{Z}_\ell$-length bounds, mod-$\varpi^m$ quotient lengths and character,
Deligne--Serre DVR lift, and split-branch primitive cuspidal eigenform mod $\varpi^m$. -/
@[expose] def DvrKlingenCongruenceConclusion {ℓ : ℕ} [Fact ℓ.Prime] {𝒪' E : Type*} [CommRing 𝒪']
    [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪'] [Algebra ℤ_[ℓ] 𝒪']
    [IsLocalHom (algebraMap ℤ_[ℓ] 𝒪')] [Field E] [Algebra ℚ E] [Algebra 𝒪' E] {N : ℕ} [NeZero N]
    (k : ℕ) (χ : DirichletCharacter E N)
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)) (ϖ : 𝒪')
    {M : Type u} {B ι : Type*} [AddCommGroup M] [Module 𝒪' M] [AddCommGroup B] [Module 𝒪' B]
    (ct : M →ₗ[𝒪'] B) (T_op : ι → (M →ₗ[𝒪'] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op) (hcomm : Congruence.IsCommutingFamily T_op)
    (eig : ι → 𝒪') : Prop :=
  let 𝕋 := CuspidalHeckeRing ct T_op hpres hcomm
  let I := cuspidalEisensteinIdeal ct T_op hpres hcomm eig
  let f := Module.finrank (ResidueField ℤ_[ℓ]) (ResidueField 𝒪')
  let _ : Module ℤ_[ℓ] (𝕋 ⧸ I) := Module.restrictScalars ℤ_[ℓ] 𝒪' (𝕋 ⧸ I)
  padicValLValueDvr 𝒪' k χ hint ≤ Module.length 𝒪' (𝕋 ⧸ I) ∧
    (f : ℕ∞) * padicValLValueDvr 𝒪' k χ hint ≤ Module.length ℤ_[ℓ] (𝕋 ⧸ I) ∧
    (∀ (m : ℕ), 1 ≤ m → (m : ℕ∞) ≤ padicValLValueDvr 𝒪' k χ hint →
      let Qm := 𝕋 ⧸ (Ideal.span {algebraMap 𝒪' 𝕋 (ϖ ^ m)} ⊔ I)
      let _ : Module ℤ_[ℓ] Qm := Module.restrictScalars ℤ_[ℓ] 𝒪' Qm
      Nontrivial Qm ∧ Module.length 𝒪' Qm = (m : ℕ∞) ∧
        Module.length ℤ_[ℓ] Qm = ((f * m : ℕ) : ℕ∞) ∧
        ∃ φ : 𝕋 →ₐ[𝒪'] (𝒪' ⧸ Ideal.span {ϖ ^ m}), Function.Surjective φ ∧
          ∀ i : ι, φ (cuspidalHeckeRingGen ct T_op hpres hcomm i) =
            Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (eig i)) ∧
    ((1 : ℕ∞) ≤ padicValLValueDvr 𝒪' k χ hint →
      ∃ (𝒪'' : Type u) (_ : CommRing 𝒪'') (_ : IsDomain 𝒪'') (_ : IsDiscreteValuationRing 𝒪'')
        (_ : Algebra 𝒪' 𝒪'') (lam : 𝕋 →ₐ[𝒪'] 𝒪''),
        Function.Injective (algebraMap 𝒪' 𝒪'') ∧
        (∀ r ∈ maximalIdeal 𝒪', algebraMap 𝒪' 𝒪'' r ∈ maximalIdeal 𝒪'') ∧
        (∀ i : ι, lam (cuspidalHeckeRingGen ct T_op hpres hcomm i) -
          algebraMap 𝒪' 𝒪'' (eig i) ∈ maximalIdeal 𝒪'')) ∧
    (∀ (r : ℕ) (_ : 𝕋 ≃ₐ[𝒪'] (Fin r → 𝒪')) (m : ℕ),
      1 ≤ m → (m : ℕ∞) ≤ padicValLValueDvr 𝒪' k χ hint →
      ∃ (lam : 𝕋 →ₐ[𝒪'] 𝒪') (f_cusp : Congruence.cuspidalSubmodule ct),
        f_cusp ≠ 0 ∧ (∀ y : Congruence.cuspidalSubmodule ct, f_cusp ≠ ϖ • y) ∧
        (∀ t : 𝕋, t • f_cusp = lam t • f_cusp) ∧
        (∀ i : ι, ϖ ^ m ∣ (lam (cuspidalHeckeRingGen ct T_op hpres hcomm i) - eig i)))

/-- **Master Complete-DVR Klingen--Eisenstein Congruence Lower Bound**: over a char-$0$ finite
local DVR $\mathcal{O}' / \mathbb{Z}_\ell$ with uniformizer $\varpi$, proves all five parts of
`DvrKlingenCongruenceConclusion` from an Eisenstein eigenform with constant term
$(u \cdot L_{\mathcal{O}'}(1 - k, \chi)) \cdot b_0$ and unit interior functional value. -/
theorem dvr_klingen_eisenstein_congruence_lower_bound {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪' E : Type*} [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪'] [CharZero 𝒪']
    [Algebra ℤ_[ℓ] 𝒪'] [Module.Finite ℤ_[ℓ] 𝒪'] [IsLocalHom (algebraMap ℤ_[ℓ] 𝒪')]
    [Field E] [Algebra ℚ E] [Algebra 𝒪' E] {N k : ℕ} [NeZero N] {χ : DirichletCharacter E N}
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E))
    {ϖ : 𝒪'} (hϖ : Irreducible ϖ)
    {M : Type u} {B Idx : Type*} [AddCommGroup M] [Module 𝒪' M] [AddCommGroup B] [Module 𝒪' B]
    {ct : M →ₗ[𝒪'] B} {ι : Type*} {T_op : ι → (M →ₗ[𝒪'] M)}
    {hpres : Congruence.IsCuspidalPreserving ct T_op} {hcomm : Congruence.IsCommutingFamily T_op}
    [Module.Finite 𝒪' (Congruence.cuspidalSubmodule ct)]
    [Module.Free 𝒪' (Congruence.cuspidalSubmodule ct)]
    (coeffPair : M →ₗ[𝒪'] (Idx → 𝒪')) {eig : ι → 𝒪'} {u : 𝒪'} (hu : IsUnit u)
    {E_eis E_lift : M} {b₀ : B} (hE_eig : Congruence.IsHeckeEigenform T_op eig E_eis)
    (hE_ct : ct E_eis = (u * padicLValueIntDvr 𝒪' k χ hint) • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀)
    {β : Idx} (hunit : IsUnit (coeffPair E_eis β)) :
    DvrKlingenCongruenceConclusion (ℓ := ℓ) k χ hint ϖ ct T_op hpres hcomm eig := by
  delta DvrKlingenCongruenceConclusion; intro 𝕋 I f _
  have _ : IsScalarTower ℤ_[ℓ] 𝒪' (𝕋 ⧸ I) := IsScalarTower.restrictScalars ℤ_[ℓ] 𝒪' (𝕋 ⧸ I)
  obtain ⟨hle_u, hlen_u⟩ := addVal_le_length_cuspidalHeckeQuot_of_constTerm (hcomm := hcomm)
    coeffPair hE_eig hE_ct hlift_ct hbdry_eig hunit
  have hval_u : addVal 𝒪' (u * padicLValueIntDvr 𝒪' k χ hint) = padicValLValueDvr 𝒪' k χ hint := by
    rw [addVal_mul, addVal_eq_zero_iff.mpr hu, zero_add]; rfl
  rw [hval_u] at hlen_u
  have _ : Module.Finite 𝒪' (Congruence.cuspidalHeckeAlgebra ct T_op hpres) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian
      (Congruence.cuspidalHeckeAlgebra ct T_op hpres).toSubmodule)
  have _ : Module.Finite 𝒪' 𝕋 := Module.Finite.equiv (cuspidalHeckeRingEquivAlgebra (ct := ct)
    (T_op := T_op) (hpres := hpres) (hcomm := hcomm)).symm.toLinearEquiv
  have _ : Module.IsTorsionFree 𝒪' 𝕋 := Module.isTorsionFree_iff_smul_eq_zero.mpr fun {r t} hrt ↦
    (em (r = 0)).imp_right fun hr ↦ eq_of_smul_eq_smul (α := Congruence.cuspidalSubmodule ct)
      fun s ↦ by rw [zero_smul]; exact (smul_eq_zero.mp (by rw [← smul_assoc, hrt,
        zero_smul])).resolve_left hr
  refine ⟨hlen_u, by rw [length_restrictScalars_eq_residueDeg_mul ℤ_[ℓ] 𝒪' (𝕋 ⧸ I)]; exact
      mul_le_mul_right hlen_u (f : ℕ∞), fun m hm1 hm_le ↦ ?_, fun h1 ↦ ?_, fun r e m hm1 hm_le ↦
      exists_split_primitive_cuspidal_eigenform_mod_pow e hϖ hm1
        (hle_u.trans (Ideal.span_singleton_le_span_singleton.mpr (by
          rw [← addVal_le_iff_dvd, hϖ.addVal_pow, hval_u]; exact hm_le)))⟩
  · intro Qm _
    have _ : IsScalarTower ℤ_[ℓ] 𝒪' Qm := IsScalarTower.restrictScalars ℤ_[ℓ] 𝒪' Qm
    obtain ⟨_, hlen_Qm, hφ, hnt⟩ := nontrivial_cuspidalHeckeQuot_pow_eisenstein (hcomm := hcomm)
      hϖ hle_u (by rwa [hval_u])
    exact ⟨(hnt hm1).1, hlen_Qm, by
      rw [length_restrictScalars_eq_residueDeg_mul ℤ_[ℓ] 𝒪' Qm, hlen_Qm, Nat.cast_mul], hφ⟩
  · obtain ⟨_, _, ⟨φ, _, hφ_gen⟩, _⟩ := nontrivial_cuspidalHeckeQuot_pow_eisenstein
      (hcomm := hcomm) hϖ hle_u (by simpa [hval_u] using h1 : ((1 : ℕ) : ℕ∞) ≤ _)
    let φMax : 𝕋 →ₐ[𝒪'] (𝒪' ⧸ maximalIdeal 𝒪') :=
      (Ideal.quotientEquivAlgOfEq 𝒪' (by rw [pow_one, hϖ.maximalIdeal_eq])).toAlgHom.comp φ
    obtain ⟨𝒪'', hR, hD, hDVR, hA, lam, hinj, hloc, hlam_I⟩ :=
      exists_dvr_extension_cuspidal_eigencharacter (I := I) φMax (fun t ht ↦ by
        rw [show I = Ideal.span _ from cuspidalEisensteinIdeal_def eig] at ht
        refine Submodule.span_induction ?_ (map_zero φMax)
          (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
          (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ht
        rintro _ ⟨i, rfl⟩; dsimp only [φMax, AlgHom.comp_apply]; rw [map_sub, hφ_gen i, φ.commutes]
        change (Ideal.quotientEquivAlgOfEq 𝒪' _) (Ideal.Quotient.mk _ (eig i) -
          Ideal.Quotient.mk _ (eig i)) = 0; rw [sub_self, map_zero])
    refine ⟨𝒪'', hR, hD, hDVR, hA, lam, hinj, hloc, fun i ↦ ?_⟩
    rw [← lam.commutes (eig i), ← map_sub]
    exact hlam_I _ (by rw [show I = Ideal.span _ from cuspidalEisensteinIdeal_def eig]
                       exact Ideal.subset_span ⟨i, rfl⟩)

/-- **Carlitz--Kummer-discharged Complete-DVR Klingen--Eisenstein Congruence Lower Bound**:
discharges $L(1 - k, \chi) \in \mathcal{O}'$ via `carlitz_kummer_dirichletLValueNegInt_mem_dvr`. -/
theorem carlitz_dvr_klingen_eisenstein_congruence_lower_bound {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪' E : Type*} [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪'] [CharZero 𝒪']
    [Algebra ℤ_[ℓ] 𝒪'] [Module.Finite ℤ_[ℓ] 𝒪'] [IsLocalHom (algebraMap ℤ_[ℓ] 𝒪')]
    [Field E] [Algebra ℚ E] [Algebra 𝒪' E] {N k : ℕ} [NeZero N] (hℓN : ¬ ℓ ∣ N) (hk : 2 ≤ k)
    (χ : DirichletCharacter E N) (hχO : ∀ a, χ a ∈ Set.range (algebraMap 𝒪' E))
    (hnonpole : χ ≠ 1 ∨ ¬ (ℓ - 1) ∣ k) {ϖ : 𝒪'} (hϖ : Irreducible ϖ)
    {M : Type u} {B Idx : Type*} [AddCommGroup M] [Module 𝒪' M] [AddCommGroup B] [Module 𝒪' B]
    {ct : M →ₗ[𝒪'] B} {ι : Type*} {T_op : ι → (M →ₗ[𝒪'] M)}
    {hpres : Congruence.IsCuspidalPreserving ct T_op} {hcomm : Congruence.IsCommutingFamily T_op}
    [Module.Finite 𝒪' (Congruence.cuspidalSubmodule ct)]
    [Module.Free 𝒪' (Congruence.cuspidalSubmodule ct)]
    (coeffPair : M →ₗ[𝒪'] (Idx → 𝒪')) {eig : ι → 𝒪'} {u : 𝒪'} (hu : IsUnit u)
    {E_eis E_lift : M} {b₀ : B} (hE_eig : Congruence.IsHeckeEigenform T_op eig E_eis)
    (hE_ct : ct E_eis = (u * padicLValueIntDvr 𝒪' k χ
      (carlitz_kummer_dirichletLValueNegInt_mem_dvr hℓN hk χ hχO hnonpole)) • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀)
    {β : Idx} (hunit : IsUnit (coeffPair E_eis β)) :
    DvrKlingenCongruenceConclusion (ℓ := ℓ) k χ
      (carlitz_kummer_dirichletLValueNegInt_mem_dvr hℓN hk χ hχO hnonpole) ϖ ct T_op hpres hcomm
      eig :=
  dvr_klingen_eisenstein_congruence_lower_bound (ℓ := ℓ) _ hϖ coeffPair hu hE_eig hE_ct hlift_ct
    hbdry_eig hunit

/-- **Mechanism B — Complete-DVR Definite Unitary Congruence Lower Bound**: on an $\mathcal{O}'$-
lattice $L$ with pairing $B$, $B(E_{\mathrm{Eis}}, E_{\mathrm{Eis}}) = u L(1 - k, \chi)$,
$B(E_{\mathrm{Eis}}, E_{\mathrm{dual}}) \in \mathcal{O}'^\times$, and $\psi(E_{\mathrm{Eis}}) \in
\mathcal{O}'^\times$, proves `DvrKlingenCongruenceConclusion`. -/
theorem dvr_definite_eisenstein_congruence_lower_bound {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪' E : Type*} [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪'] [CharZero 𝒪']
    [Algebra ℤ_[ℓ] 𝒪'] [Module.Finite ℤ_[ℓ] 𝒪'] [IsLocalHom (algebraMap ℤ_[ℓ] 𝒪')]
    [Field E] [Algebra ℚ E] [Algebra 𝒪' E] {N k : ℕ} [NeZero N] {χ : DirichletCharacter E N}
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E))
    {ϖ : 𝒪'} (hϖ : Irreducible ϖ) {L : Type u} [AddCommGroup L] [Module 𝒪' L]
    (B : L →ₗ[𝒪'] L →ₗ[𝒪'] 𝒪') {ι : Type*} {T_op : ι → (L →ₗ[𝒪'] L)}
    (hcomm : Congruence.IsCommutingFamily T_op) {eig : ι → 𝒪'} {u : 𝒪'} (hu : IsUnit u)
    {E_eis E_dual : L} (hE_eig : Congruence.IsHeckeEigenform T_op eig E_eis)
    (hB_eig : ∀ i : ι, ∀ x : L, B E_eis (T_op i x) = eig i * B E_eis x)
    (hB_self : B E_eis E_eis = u * padicLValueIntDvr 𝒪' k χ hint)
    (hdual : IsUnit (B E_eis E_dual)) (ψ : L →ₗ[𝒪'] 𝒪') (hψ : IsUnit (ψ E_eis))
    [Module.Finite 𝒪' (Congruence.cuspidalSubmodule (B E_eis))]
    [Module.Free 𝒪' (Congruence.cuspidalSubmodule (B E_eis))] :
    DvrKlingenCongruenceConclusion (ℓ := ℓ) k χ hint ϖ (B E_eis) T_op
      (isCuspidalPreserving_of_bilinear_eig B hB_eig) hcomm eig := by
  obtain ⟨uD, huD⟩ := hdual; let E_lift : L := ((uD⁻¹ : 𝒪'ˣ) : 𝒪') • E_dual
  have hlift_ct : B E_eis E_lift = 1 := by
    dsimp only [E_lift]; rw [map_smul, smul_eq_mul, ← huD, Units.inv_mul]
  exact dvr_klingen_eisenstein_congruence_lower_bound (ℓ := ℓ) (hcomm := hcomm)
    (hpres := isCuspidalPreserving_of_bilinear_eig B hB_eig) hint hϖ
    ({ toFun := fun x _ ↦ ψ x, map_add' := fun x y ↦ funext fun _ ↦ map_add ψ x y,
       map_smul' := fun r x ↦ funext fun _ ↦ map_smul ψ r x } : L →ₗ[𝒪'] (PUnit.{1} → 𝒪')) hu
    hE_eig (by rw [smul_eq_mul, mul_one, hB_self]) hlift_ct
    (fun i ↦ by rw [hB_eig i E_lift, hlift_ct, smul_eq_mul]) (β := PUnit.unit) hψ

/-! ### 3. Multi-Prime Galois-Orbit Sum and Multi-Character Finite-Order Sum -/

/-- **Multi-prime Galois-orbit Klingen--Eisenstein congruence lower bound**: sums local bounds
$v_{\mathfrak{q}}(L(1 - k, \chi)) \le \mathrm{length}_{\mathcal{O}'_{\mathfrak{q}}}
(Q_{\mathfrak{q}})$ over all $\mathfrak{q} \mid (\ell)$ to yield
$v_\ell(\mathrm{Nm}_{K/\mathbb{Q}}(L(1 - k, \chi))) \le
\mathrm{length}_{\mathbb{Z}_\ell}(\prod_{\mathfrak{q} \mid (\ell)} Q_{\mathfrak{q}})$. -/
theorem galoisOrbit_klingen_eisenstein_congruence_lower_bound {K : Type*} [Field K] [NumberField K]
    {ℓ N k : ℕ} [hℓ : Fact ℓ.Prime] [NeZero N] (hℓN : ¬ ℓ ∣ N) (hk : 2 ≤ k)
    (χ : DirichletCharacter K N) (hnonpole : χ ≠ 1 ∨ ¬ (ℓ - 1) ∣ k)
    (hne : dirichletLValueNegInt k χ ≠ 0)
    (𝒪' : {q : Ideal (𝓞 K) // q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K)} → Type*)
    [∀ q, CommRing (𝒪' q)] [∀ q, IsLocalRing (𝒪' q)] [∀ q, Algebra ℤ_[ℓ] (𝒪' q)]
    [∀ q, Module.Finite ℤ_[ℓ] (𝒪' q)] [∀ q, IsLocalHom (algebraMap ℤ_[ℓ] (𝒪' q))]
    (Q : {q : Ideal (𝓞 K) // q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K)} → Type*)
    [∀ q, AddCommGroup (Q q)] [∀ q, Module (𝒪' q) (Q q)] [∀ q, Module ℤ_[ℓ] (Q q)]
    [∀ q, IsScalarTower ℤ_[ℓ] (𝒪' q) (Q q)]
    (hresDeg : ∀ q, Module.finrank (ResidueField ℤ_[ℓ]) (ResidueField (𝒪' q)) = q.1.inertiaDeg ℤ)
    (hlocal : ∀ (q : {q : Ideal (𝓞 K) // q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K)})
      (v : HeightOneSpectrum (𝓞 K)), v.asIdeal = q.1 →
      ∀ hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap (v.valuation K).integer K),
        padicValLValueDvr (v.valuation K).integer k χ hint ≤ Module.length (𝒪' q) (Q q)) :
    let normL : ℚ := Algebra.norm ℚ (dirichletLValueNegInt k χ)
    ∃ hden : ¬ ℓ ∣ normL.den, normL ≠ 0 ∧
      addVal ℤ_[ℓ] (padicIntOfRat ℓ normL hden) ≤ Module.length ℤ_[ℓ]
        (∀ q : {q : Ideal (𝓞 K) // q ∈ primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K)}, Q q) := by
  classical
  intro normL
  obtain ⟨hden, hval, hnorm_ne0, hsum_eq⟩ :=
    galoisOrbit_norm_valuation_dirichletLValueNegInt (K := K) (ℓ := ℓ) hℓN hk χ hnonpole hne
  refine ⟨hden, hnorm_ne0, ?_⟩
  rw [hsum_eq, Module.length_pi_of_fintype, ← Finset.sum_congr (s₁ := (primesOverFinset
    (Ideal.span {(ℓ : ℤ)}) (𝓞 K)).attach) (by ext x; simp) fun _ _ ↦ rfl]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [length_restrictScalars_eq_residueDeg_mul ℤ_[ℓ] (𝒪' q) (Q q), hresDeg q]
  exact mul_le_mul_right (hlocal q (hval q.1 q.2).choose (hval q.1 q.2).choose_spec.1
    (hval q.1 q.2).choose_spec.2.choose) (q.1.inertiaDeg ℤ : ℕ∞)

/-- **Multi-character cyclotomic Klingen--Eisenstein congruence lower bound**: for a finite family
of characters $\chi_j \pmod{M_j}$ ($\ell \nmid M_j$, $k_j \ge 2$) valued in
$\{0\} \cup \langle \zeta_j \rangle$ for primitive $d_j$-th roots $\zeta_j \in E_j =
\mathrm{Frac}(\mathcal{O}'_j)$ ($d_j \ge 1$), derives $\zeta_j \in \mathcal{O}'_j$,
$\mathrm{ord}(\chi_j) \mid d_j$ ($\le d_j$), Carlitz--Kummer integrality of $L(1 - k_j, \chi_j)$,
the $\mathbb{Z}_\ell$-length sum lower bound, and split-branch cuspidal eigenform lifts. -/
theorem multiChar_cyclotomic_eisenstein_congruence_lower_bound {ℓ : ℕ} [Fact ℓ.Prime]
    {J : Type*} [Fintype J] (𝒪' E : J → Type*) [∀ j, CommRing (𝒪' j)] [∀ j, IsDomain (𝒪' j)]
    [∀ j, IsDiscreteValuationRing (𝒪' j)] [∀ j, CharZero (𝒪' j)] [∀ j, Algebra ℤ_[ℓ] (𝒪' j)]
    [∀ j, Module.Finite ℤ_[ℓ] (𝒪' j)] [∀ j, IsLocalHom (algebraMap ℤ_[ℓ] (𝒪' j))]
    [∀ j, Field (E j)] [∀ j, Algebra ℚ (E j)] [∀ j, Algebra (𝒪' j) (E j)]
    [∀ j, IsFractionRing (𝒪' j) (E j)] (M k d : J → ℕ) [∀ j, NeZero (M j)]
    (hℓM : ∀ j, ¬ ℓ ∣ M j) (hk : ∀ j, 2 ≤ k j) (hd : ∀ j, 0 < d j)
    (ζ : ∀ j, E j) (hζ : ∀ j, IsPrimitiveRoot (ζ j) (d j))
    (χ : ∀ j, DirichletCharacter (E j) (M j))
    (hχ_val : ∀ j a, χ j a = 0 ∨ ∃ r : ℕ, χ j a = (ζ j) ^ r)
    (hnonpole : ∀ j, χ j ≠ 1 ∨ ¬ (ℓ - 1) ∣ k j) (ϖ : ∀ j, 𝒪' j) (hϖ : ∀ j, Irreducible (ϖ j))
    (Mod : J → Type u) (Bdry Idx ι : J → Type*)
    [∀ j, AddCommGroup (Mod j)] [∀ j, Module (𝒪' j) (Mod j)]
    [∀ j, AddCommGroup (Bdry j)] [∀ j, Module (𝒪' j) (Bdry j)]
    (ct : ∀ j, Mod j →ₗ[𝒪' j] Bdry j) (T_op : ∀ j, ι j → (Mod j →ₗ[𝒪' j] Mod j))
    (hpres : ∀ j, Congruence.IsCuspidalPreserving (ct j) (T_op j))
    (hcomm : ∀ j, Congruence.IsCommutingFamily (T_op j))
    [∀ j, Module.Finite (𝒪' j) (Congruence.cuspidalSubmodule (ct j))]
    [∀ j, Module.Free (𝒪' j) (Congruence.cuspidalSubmodule (ct j))]
    (coeffPair : ∀ j, Mod j →ₗ[𝒪' j] (Idx j → 𝒪' j)) (eig : ∀ j, ι j → 𝒪' j)
    (u : ∀ j, 𝒪' j) (hu : ∀ j, IsUnit (u j)) (E_eis E_lift : ∀ j, Mod j) (b₀ : ∀ j, Bdry j)
    (hE_eig : ∀ j, Congruence.IsHeckeEigenform (T_op j) (eig j) (E_eis j))
    (hE_ct : ∀ j (hint : dirichletLValueNegInt (k j) (χ j) ∈ Set.range (algebraMap (𝒪' j) (E j))),
      ct j (E_eis j) = (u j * padicLValueIntDvr (𝒪' j) (k j) (χ j) hint) • b₀ j)
    (hlift_ct : ∀ j, ct j (E_lift j) = b₀ j)
    (hbdry_eig : ∀ j (i : ι j), ct j (T_op j i (E_lift j)) = eig j i • b₀ j)
    (β : ∀ j, Idx j) (hunit : ∀ j, IsUnit (coeffPair j (E_eis j) (β j))) :
    let 𝕋 := fun j ↦ CuspidalHeckeRing (ct j) (T_op j) (hpres j) (hcomm j)
    let I := fun j ↦ cuspidalEisensteinIdeal (ct j) (T_op j) (hpres j) (hcomm j) (eig j)
    let f := fun j ↦ Module.finrank (ResidueField ℤ_[ℓ]) (ResidueField (𝒪' j))
    let _ : ∀ j, Module ℤ_[ℓ] (𝕋 j ⧸ I j) := fun j ↦ Module.restrictScalars ℤ_[ℓ] (𝒪' j) (𝕋 j ⧸ I j)
    ∃ hint : ∀ j, dirichletLValueNegInt (k j) (χ j) ∈ Set.range (algebraMap (𝒪' j) (E j)),
      (∀ j, (∃ ζ₀ : 𝒪' j, algebraMap (𝒪' j) (E j) ζ₀ = ζ j ∧ IsPrimitiveRoot ζ₀ (d j)) ∧
        orderOf (χ j) ∣ d j ∧ orderOf (χ j) ≤ d j) ∧
      (∑ j : J, (f j : ℕ∞) * padicValLValueDvr (𝒪' j) (k j) (χ j) (hint j)) ≤
        Module.length ℤ_[ℓ] (∀ j : J, 𝕋 j ⧸ I j) ∧
      (∀ (j : J) (r : ℕ) (_ : 𝕋 j ≃ₐ[𝒪' j] (Fin r → 𝒪' j)) (m : ℕ),
        1 ≤ m → (m : ℕ∞) ≤ padicValLValueDvr (𝒪' j) (k j) (χ j) (hint j) →
        ∃ (lam : 𝕋 j →ₐ[𝒪' j] 𝒪' j) (f_cusp : Congruence.cuspidalSubmodule (ct j)),
          f_cusp ≠ 0 ∧ (∀ y : Congruence.cuspidalSubmodule (ct j), f_cusp ≠ ϖ j • y) ∧
          (∀ t : 𝕋 j, t • f_cusp = lam t • f_cusp) ∧ (∀ i : ι j, (ϖ j) ^ m ∣
            (lam (cuspidalHeckeRingGen (ct j) (T_op j) (hpres j) (hcomm j) i) - eig j i))) := by
  intro 𝕋 I f _
  have hζ_mem : ∀ j, ∃ ζ₀ : 𝒪' j, algebraMap (𝒪' j) (E j) ζ₀ = ζ j ∧
      IsPrimitiveRoot ζ₀ (d j) := fun j ↦ by
    obtain ⟨ζ₀, hζ₀⟩ := (IsIntegrallyClosed.isIntegral_iff (R := 𝒪' j) (K := E j) (x := ζ j)).mp
      ⟨Polynomial.X ^ d j - 1, Polynomial.monic_X_pow_sub_C 1 (hd j).ne',
        by simp [(hζ j).pow_eq_one]⟩
    exact ⟨ζ₀, hζ₀, (IsPrimitiveRoot.iff_def ζ₀ (d j)).mpr
      ⟨IsFractionRing.injective (𝒪' j) (E j) (by rw [map_pow, hζ₀, (hζ j).pow_eq_one, map_one]),
       fun l hl ↦ (hζ j).dvd_of_pow_eq_one l (by rw [← hζ₀, ← map_pow, hl, map_one])⟩⟩
  have hint := fun j ↦ carlitz_kummer_dirichletLValueNegInt_mem_dvr (ℓ := ℓ) (hℓM j) (hk j) (χ j)
    (fun a ↦ by obtain ⟨ζ₀, hζ₀, _⟩ := hζ_mem j
                exact (hχ_val j a).elim (fun h0 ↦ ⟨0, h0 ▸ map_zero (algebraMap (𝒪' j) (E j))⟩)
                  fun ⟨r, hr⟩ ↦ ⟨ζ₀ ^ r, by rw [map_pow, hζ₀, hr]⟩) (hnonpole j)
  have hord : ∀ j, orderOf (χ j) ∣ d j ∧ orderOf (χ j) ≤ d j := fun j ↦ by
    have hdvd : orderOf (χ j) ∣ d j := orderOf_dvd_of_pow_eq_one (by
      ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
      rcases hχ_val j (u : ZMod (M j)) with h0 | ⟨r, hr⟩
      · have hm : χ j (u : ZMod (M j)) * χ j ((u⁻¹ : (ZMod (M j))ˣ) : ZMod (M j)) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [h0, zero_mul] at hm; exact absurd hm zero_ne_one
      · rw [hr, ← pow_mul, mul_comm, pow_mul, (hζ j).pow_eq_one, one_pow])
    exact ⟨hdvd, Nat.le_of_dvd (hd j) hdvd⟩
  have h := fun j ↦ dvr_klingen_eisenstein_congruence_lower_bound (ℓ := ℓ) (hcomm := hcomm j)
    (hpres := hpres j) (hint j) (hϖ j) (coeffPair j) (hu j) (hE_eig j) (hE_ct j (hint j))
    (hlift_ct j) (hbdry_eig j) (hunit j)
  exact ⟨hint, fun j ↦ ⟨hζ_mem j, hord j⟩, by
      rw [Module.length_pi_of_fintype]; exact Finset.sum_le_sum fun j _ ↦ (h j).2.1,
    fun j r e m hm1 hm_le ↦ (h j).2.2.2.2 r e m hm1 hm_le⟩

/-! ### 4. Concrete Complete $f = 2$ DVR $\mathbb{Z}_2[\zeta_3]$ and Universal Two-Class Model -/

private lemma padicInt_two_maxIdeal : maximalIdeal ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
  simpa using (PadicInt.maximalIdeal_eq_span_p (p := 2))

private lemma padicInt_prime_irr {p : ℕ} [Fact p.Prime] : Irreducible (p : ℤ_[p]) := by
  rw [irreducible_iff_uniformizer]; exact PadicInt.maximalIdeal_eq_span_p

/-- Concrete unramified quadratic extension $\mathbb{Z}_2[\zeta_3] =
\mathrm{QuadraticAlgebra}\;\mathbb{Z}_2\;(-1)\;(-1)$ ($\omega^2 + \omega + 1 = 0$), a closed
$0$-binder complete DVR of residue degree $f = 2$ over $\mathbb{Z}_2$. -/
abbrev EisensteinPadicTwo : Type := QuadraticAlgebra ℤ_[2] (-1) (-1)

private lemma eisensteinPadicTwo_two_pow_eq (n : ℕ) :
    (2 : EisensteinPadicTwo) ^ n = algebraMap ℤ_[2] EisensteinPadicTwo ((2 : ℤ_[2]) ^ n) := by
  rw [map_pow, map_ofNat]

private lemma eisensteinPadicTwo_algebraMap_mul (c : ℤ_[2]) (w : EisensteinPadicTwo) :
    (algebraMap ℤ_[2] EisensteinPadicTwo c * w).re = c * w.re ∧
      (algebraMap ℤ_[2] EisensteinPadicTwo c * w).im = c * w.im := by
  change (⟨c, 0⟩ * w : QuadraticAlgebra ℤ_[2] (-1) (-1)).re = _ ∧
    (⟨c, 0⟩ * w : QuadraticAlgebra ℤ_[2] (-1) (-1)).im = _; constructor <;> simp

private lemma eisensteinPadicTwo_isUnit_iff (z : EisensteinPadicTwo) :
    IsUnit z ↔ ¬ ((2 : ℤ_[2]) ∣ z.re ∧ (2 : ℤ_[2]) ∣ z.im) := by
  have h2z : ∀ x : ℤ_[2], (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZMod x = 0 := fun x ↦ by
    rw [← Ideal.mem_span_singleton, ← padicInt_two_maxIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  have hq0 : ∀ a b : ZMod 2, a * a + (-1) * a * b - (-1) * b * b = 0 ↔ a = 0 ∧ b = 0 := by decide
  have hdvd : (2 : ℤ_[2]) ∣ z.norm ↔ (2 : ℤ_[2]) ∣ z.re ∧ (2 : ℤ_[2]) ∣ z.im := by
    rw [h2z, h2z, h2z, QuadraticAlgebra.norm_def, map_sub, map_add, map_mul, map_mul, map_mul,
      map_mul, map_mul, map_neg, map_one, hq0]
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← hdvd, ← Ideal.mem_span_singleton,
    ← padicInt_two_maxIdeal, mem_maximalIdeal, mem_nonunits_iff, not_not]

private lemma eisensteinPadicTwo_two_pow_dvd_iff (n : ℕ) (z : EisensteinPadicTwo) :
    (2 : EisensteinPadicTwo) ^ n ∣ z ↔ (2 : ℤ_[2]) ^ n ∣ z.re ∧ (2 : ℤ_[2]) ^ n ∣ z.im := by
  rw [eisensteinPadicTwo_two_pow_eq]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨⟨w.re, (eisensteinPadicTwo_algebraMap_mul _ w).1⟩,
      ⟨w.im, (eisensteinPadicTwo_algebraMap_mul _ w).2⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨⟨a, b⟩, QuadraticAlgebra.ext
      (ha.trans (eisensteinPadicTwo_algebraMap_mul _ ⟨a, b⟩).1.symm)
      (hb.trans (eisensteinPadicTwo_algebraMap_mul _ ⟨a, b⟩).2.symm)⟩⟩

private lemma eisensteinPadicTwo_eq_unit_mul_two_pow {z : EisensteinPadicTwo} (hz : z ≠ 0) :
    ∃ (n : ℕ) (u : EisensteinPadicTwo), IsUnit u ∧ z = u * (2 : EisensteinPadicTwo) ^ n := by
  have h2_irr : Irreducible (2 : ℤ_[2]) := by simpa using padicInt_prime_irr (p := 2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (show min (addVal ℤ_[2] z.re) (addVal ℤ_[2] z.im) ≠ ⊤
    from fun h ↦ by rw [min_eq_top, addVal_eq_top_iff, addVal_eq_top_iff] at h
                    exact hz (QuadraticAlgebra.ext h.1 h.2))
  obtain ⟨a, ha⟩ : (2 : ℤ_[2]) ^ n ∣ z.re :=
    addVal_le_iff_dvd.mp (by rw [h2_irr.addVal_pow, hn]; exact min_le_left _ _)
  obtain ⟨b, hb⟩ : (2 : ℤ_[2]) ^ n ∣ z.im :=
    addVal_le_iff_dvd.mp (by rw [h2_irr.addVal_pow, hn]; exact min_le_right _ _)
  refine ⟨n, ⟨a, b⟩, ?_, by
    rw [mul_comm, eisensteinPadicTwo_two_pow_eq]
    exact QuadraticAlgebra.ext (ha.trans (eisensteinPadicTwo_algebraMap_mul _ ⟨a, b⟩).1.symm)
      (hb.trans (eisensteinPadicTwo_algebraMap_mul _ ⟨a, b⟩).2.symm)⟩
  rw [eisensteinPadicTwo_isUnit_iff]; rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
  have hd : ∀ {x c c' : ℤ_[2]}, x = (2 : ℤ_[2]) ^ n * c → c = 2 * c' →
      ((n + 1 : ℕ) : ℕ∞) ≤ addVal ℤ_[2] x := fun {_ _ c'} hx hc ↦ by
    rw [← h2_irr.addVal_pow, addVal_le_iff_dvd]; exact ⟨c', by rw [hx, hc, pow_succ]; ring⟩
  have hle := le_min (hd ha ha') (hd hb hb'); rw [← hn] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

instance instIsDomainEisensteinPadicTwo : IsDomain EisensteinPadicTwo := by
  have _ : NoZeroDivisors EisensteinPadicTwo := ⟨fun {x y} hxy ↦ by
    by_contra h; push Not at h
    obtain ⟨nx, ux, hux, rfl⟩ := eisensteinPadicTwo_eq_unit_mul_two_pow h.1
    obtain ⟨ny, uy, huy, rfl⟩ := eisensteinPadicTwo_eq_unit_mul_two_pow h.2
    obtain ⟨w, hw⟩ := hux.mul huy
    have h2pow : (2 : EisensteinPadicTwo) ^ (nx + ny) = 0 := by
      have h0 : (w : EisensteinPadicTwo) * (2 : EisensteinPadicTwo) ^ (nx + ny) = 0 := by
        rw [hw, pow_add]; linear_combination hxy
      simpa [← mul_assoc] using congrArg (((w⁻¹ : EisensteinPadicTwoˣ) : EisensteinPadicTwo) * ·) h0
    have hre := congrArg QuadraticAlgebra.re h2pow; rw [eisensteinPadicTwo_two_pow_eq] at hre
    exact pow_ne_zero (nx + ny) (by norm_num : (2 : ℤ_[2]) ≠ 0) hre⟩
  exact NoZeroDivisors.to_isDomain _

instance instCharZeroEisensteinPadicTwo : CharZero EisensteinPadicTwo :=
  ⟨fun _ _ h ↦ Nat.cast_injective (R := ℤ_[2]) (congrArg QuadraticAlgebra.re h)⟩

instance instIsLocalRingEisensteinPadicTwo : IsLocalRing EisensteinPadicTwo :=
  IsLocalRing.of_nonunits_add fun {x y} hx hy hxy ↦ by
    rw [mem_nonunits_iff, eisensteinPadicTwo_isUnit_iff, not_not] at hx hy
    exact (eisensteinPadicTwo_isUnit_iff _).mp hxy ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩

instance instIsPrincipalIdealRingEisensteinPadicTwo : IsPrincipalIdealRing EisensteinPadicTwo := by
  classical
  refine ⟨fun I ↦ (em (I = ⊥)).elim (fun hbot ↦ ⟨0, by rw [hbot]; simp⟩) fun hbot ↦ ?_⟩
  have hex : ∃ n : ℕ, (2 : EisensteinPadicTwo) ^ n ∈ I := by
    obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨n, _, ⟨u', rfl⟩, rfl⟩ := eisensteinPadicTwo_eq_unit_mul_two_pow hz0
    exact ⟨n, by simpa [← mul_assoc] using I.mul_mem_left (u'⁻¹ : EisensteinPadicTwoˣ) hzI⟩
  let n := Nat.find hex
  refine ⟨(2 : EisensteinPadicTwo) ^ n, le_antisymm (fun z hzI ↦ (em (z = 0)).elim
    (fun h ↦ h ▸ Ideal.zero_mem _) fun hz0 ↦ ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Nat.find_spec hex)))⟩
  obtain ⟨m, _, ⟨u', rfl⟩, rfl⟩ := eisensteinPadicTwo_eq_unit_mul_two_pow hz0
  have hnm : n ≤ m := Nat.find_min' hex
    (by simpa [← mul_assoc] using I.mul_mem_left (u'⁻¹ : EisensteinPadicTwoˣ) hzI)
  exact Ideal.mem_span_singleton.mpr ⟨(u' : EisensteinPadicTwo) *
    (2 : EisensteinPadicTwo) ^ (m - n), by rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hnm]⟩

instance instIsDiscreteValuationRingEisensteinPadicTwo :
    IsDiscreteValuationRing EisensteinPadicTwo where
  not_a_field' hbot := (by norm_num : (2 : EisensteinPadicTwo) ≠ 0) (Ideal.mem_bot.mp (hbot ▸ by
    rw [mem_maximalIdeal, mem_nonunits_iff, eisensteinPadicTwo_isUnit_iff, not_not]
    exact ⟨dvd_rfl, dvd_zero _⟩))

/-- `2` is a uniformizer of `EisensteinPadicTwo`, generating its maximal ideal. -/
theorem eisensteinPadicTwo_two_irreducible : Irreducible (2 : EisensteinPadicTwo) := by
  rw [irreducible_iff_uniformizer]; ext z
  rw [mem_maximalIdeal, mem_nonunits_iff, eisensteinPadicTwo_isUnit_iff, not_not,
    Ideal.mem_span_singleton]
  simpa [pow_one] using (eisensteinPadicTwo_two_pow_dvd_iff 1 z).symm

/-- `EisensteinPadicTwo` is $\mathfrak{m}$-adically complete. -/
instance instIsAdicCompleteEisensteinPadicTwo :
    IsAdicComplete (maximalIdeal EisensteinPadicTwo) EisensteinPadicTwo := by
  have hE : ∀ (n : ℕ) (x y : EisensteinPadicTwo),
      x ≡ y [SMOD (maximalIdeal EisensteinPadicTwo ^ n • ⊤ :
        Submodule EisensteinPadicTwo EisensteinPadicTwo)] ↔
      (2 : ℤ_[2]) ^ n ∣ (x - y).re ∧ (2 : ℤ_[2]) ^ n ∣ (x - y).im := fun n x y ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
      eisensteinPadicTwo_two_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, eisensteinPadicTwo_two_pow_dvd_iff]
  have hZ : ∀ (n : ℕ) (a b : ℤ_[2]),
      a ≡ b [SMOD (maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] ℤ_[2])] ↔
      (2 : ℤ_[2]) ^ n ∣ (a - b) := fun n a b ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, padicInt_two_maxIdeal,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have _ : IsHausdorff (maximalIdeal EisensteinPadicTwo) EisensteinPadicTwo :=
    ⟨fun z hz ↦ QuadraticAlgebra.ext
      (IsHausdorff.haus' (I := maximalIdeal ℤ_[2]) z.re
        fun n ↦ (hZ n z.re 0).mpr (by simpa using ((hE n z 0).mp (hz n)).1))
      (IsHausdorff.haus' (I := maximalIdeal ℤ_[2]) z.im
        fun n ↦ (hZ n z.im 0).mpr (by simpa using ((hE n z 0).mp (hz n)).2))⟩
  have _ : IsPrecomplete (maximalIdeal EisensteinPadicTwo) EisensteinPadicTwo := ⟨fun f hf ↦ by
    obtain ⟨Lre, hLre⟩ := IsPrecomplete.prec' (I := maximalIdeal ℤ_[2]) (fun n ↦ (f n).re)
      fun hmn ↦ (hZ _ _ _).mpr ((hE _ _ _).mp (hf hmn)).1
    obtain ⟨Lim, hLim⟩ := IsPrecomplete.prec' (I := maximalIdeal ℤ_[2]) (fun n ↦ (f n).im)
      fun hmn ↦ (hZ _ _ _).mpr ((hE _ _ _).mp (hf hmn)).2
    exact ⟨⟨Lre, Lim⟩, fun n ↦ (hE n _ _).mpr ⟨(hZ n _ _).mp (hLre n), (hZ n _ _).mp (hLim n)⟩⟩⟩
  exact {}

instance instModuleFiniteEisensteinPadicTwo : Module.Finite ℤ_[2] EisensteinPadicTwo :=
  Module.Finite.of_basis (QuadraticAlgebra.basis (-1 : ℤ_[2]) (-1 : ℤ_[2]))

instance instModuleFreeEisensteinPadicTwo : Module.Free ℤ_[2] EisensteinPadicTwo :=
  Module.Free.of_basis (QuadraticAlgebra.basis (-1 : ℤ_[2]) (-1 : ℤ_[2]))

/-- The residue degree of `EisensteinPadicTwo` ($\mathbb{Z}_2[\zeta_3]$) over $\mathbb{Z}_2$
equals $f = 2$. -/
theorem eisensteinPadicTwo_residueDeg :
    Module.finrank (ResidueField ℤ_[2]) (ResidueField EisensteinPadicTwo) = 2 := by
  let k₂ := ResidueField ℤ_[2]; let kE := ResidueField EisensteinPadicTwo
  let ωbar : kE := residue EisensteinPadicTwo QuadraticAlgebra.omega
  have hsmul : ∀ (r : ℤ_[2]) (y : kE), (residue ℤ_[2] r : k₂) • y =
      residue EisensteinPadicTwo (algebraMap ℤ_[2] EisensteinPadicTwo r) * y := fun r y ↦ by
    rw [Algebra.smul_def]; change algebraMap k₂ kE (algebraMap ℤ_[2] k₂ r) * y = _
    rw [← IsScalarTower.algebraMap_apply ℤ_[2] k₂ kE,
      IsScalarTower.algebraMap_apply ℤ_[2] EisensteinPadicTwo kE]; rfl
  let e : (Fin 2 → k₂) →ₗ[k₂] kE :=
    { toFun := fun v ↦ v 0 • (1 : kE) + v 1 • ωbar
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul]; ring
      map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_add, smul_assoc, RingHom.id_apply] }
  have hbij : Function.Bijective e := ⟨fun v w hvw ↦ by
    obtain ⟨a, ha⟩ := residue_surjective (v 0 - w 0)
    obtain ⟨b, hb⟩ := residue_surjective (v 1 - w 1)
    have hres : residue EisensteinPadicTwo ⟨a, b⟩ = 0 := by
      have h1 : (residue ℤ_[2] a : k₂) • (1 : kE) + (residue ℤ_[2] b : k₂) • ωbar = 0 := by
        simpa only [e, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, ha, hb] using
          (by rw [map_sub, hvw, sub_self] : e (v - w) = 0)
      rw [hsmul, hsmul, mul_one, ← map_mul, ← map_add] at h1
      simpa [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def] using h1
    rw [residue_eq_zero_iff, eisensteinPadicTwo_two_irreducible.maximalIdeal_eq,
      Ideal.mem_span_singleton] at hres
    have hdvd : (2 : ℤ_[2]) ∣ a ∧ (2 : ℤ_[2]) ∣ b := by
      simpa [pow_one] using (eisensteinPadicTwo_two_pow_dvd_iff 1 ⟨a, b⟩).mp (by simpa using hres)
    have h2z : ∀ {x : ℤ_[2]}, (2 : ℤ_[2]) ∣ x → residue ℤ_[2] x = 0 := fun hx ↦ by
      rw [residue_eq_zero_iff, padicInt_two_maxIdeal, Ideal.mem_span_singleton]; exact hx
    funext i; fin_cases i
    · exact sub_eq_zero.mp (ha ▸ h2z hdvd.1)
    · exact sub_eq_zero.mp (hb ▸ h2z hdvd.2), fun x ↦ by
    obtain ⟨z, rfl⟩ := residue_surjective x; refine ⟨![residue ℤ_[2] z.re, residue ℤ_[2] z.im], ?_⟩
    change (residue ℤ_[2] z.re : k₂) • (1 : kE) + (residue ℤ_[2] z.im : k₂) • ωbar = _
    rw [hsmul, hsmul, mul_one, ← map_mul, ← map_add]; congr 1; ext <;> simp [EisensteinPadicTwo]⟩
  rw [← (LinearEquiv.ofBijective e hbij).finrank_eq, Module.finrank_fin_fun]

/-- The generator $\omega \in \mathbb{Z}_2[\zeta_3]$ satisfies $\omega^2 + \omega + 1 = 0$ and is
a primitive $3$-rd root of unity. -/
theorem eisensteinPadicTwo_omega_spec :
    let ω : EisensteinPadicTwo := QuadraticAlgebra.omega
    ω ^ 2 + ω + 1 = 0 ∧ IsPrimitiveRoot ω 3 := by
  intro ω; have hsq : ω ^ 2 + ω + 1 = 0 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_add]; simp [ω, neg_smul]
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hsq
  refine ⟨hsq, (IsPrimitiveRoot.iff_def ω 3).mpr ⟨h3, fun l hl ↦ Nat.dvd_of_mod_eq_zero ?_⟩⟩
  have hmod : ω ^ (l % 3) = 1 := by
    rw [← Nat.div_add_mod l 3, pow_add, pow_mul, h3, one_pow, one_mul] at hl; exact hl
  have : l % 3 < 3 := Nat.mod_lt l (by norm_num); interval_cases l % 3
  · rfl
  · rw [pow_one] at hmod; exact absurd (congrArg QuadraticAlgebra.im hmod) one_ne_zero
  · rw [show ω ^ 2 = -1 - ω by linear_combination hsq] at hmod
    have him : (-0 - 1 : ℤ_[2]) = 0 := congrArg QuadraticAlgebra.im hmod; norm_num at him

/-- Universal two-rank DVR constant-term functional $\mathrm{ct}(x_0, x_1) = x_0 + a x_1$. -/
@[expose] def dvrTwoRankConstTerm {𝒪' : Type*} [CommRing 𝒪'] (a : 𝒪') : (Fin 2 → 𝒪') →ₗ[𝒪'] 𝒪' where
  toFun x := x 0 + a * x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Evaluation of `dvrTwoRankConstTerm`. -/
@[simp] theorem dvrTwoRankConstTerm_apply {𝒪' : Type*} [CommRing 𝒪'] (a : 𝒪') (x : Fin 2 → 𝒪') :
    dvrTwoRankConstTerm a x = x 0 + a * x 1 := rfl

/-- Single-generator Hecke operator $T(x_0, x_1) = (a x_1, x_0 + (a - 1) x_1)$ on $(\mathcal{O}')^2$
with Eisenstein eigenform $(1, 1)$ of eigenvalue $a$ and cuspidal eigenvalue $-1$. -/
@[expose] def dvrTwoRankHeckeOp {𝒪' : Type*} [CommRing 𝒪'] (a : 𝒪') :
    PUnit.{1} → ((Fin 2 → 𝒪') →ₗ[𝒪'] (Fin 2 → 𝒪')) := fun _ ↦
  { toFun := fun x ↦ ![a * x 1, x 0 + (a - 1) * x 1]
    map_add' := fun x y ↦ by funext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r x ↦ by funext i; fin_cases i <;> simp <;> ring }

/-- Evaluation of `dvrTwoRankHeckeOp`. -/
@[simp] theorem dvrTwoRankHeckeOp_apply {𝒪' : Type*} [CommRing 𝒪'] (a : 𝒪') (u : PUnit.{1})
    (x : Fin 2 → 𝒪') : dvrTwoRankHeckeOp a u x = ![a * x 1, x 0 + (a - 1) * x 1] := rfl

/-- Cuspidal preservation of `dvrTwoRankHeckeOp a` for `dvrTwoRankConstTerm a`. -/
theorem dvrTwoRankHeckeOp_isCuspidalPreserving {𝒪' : Type*} [CommRing 𝒪'] (a : 𝒪') :
    Congruence.IsCuspidalPreserving (dvrTwoRankConstTerm a) (dvrTwoRankHeckeOp a) := by
  intro _ x hx; change a * x 1 + a * (x 0 + (a - 1) * x 1) = 0
  have hx' : x 0 + a * x 1 = 0 := hx; linear_combination a * hx'

/-- Pairwise commutativity of `dvrTwoRankHeckeOp a`. -/
theorem dvrTwoRankHeckeOp_isCommutingFamily {𝒪' : Type*} [CommRing 𝒪'] (a : 𝒪') :
    Congruence.IsCommutingFamily (dvrTwoRankHeckeOp a) := fun _ _ ↦ rfl

/-- Transparent two-rank DVR Klingen--Eisenstein congruence realization predicate at depth $m$:
states exact valuation $v_{\mathcal{O}'}(L(1 - k, \chi)) = m$, $\mathcal{O}'$-length and
$\mathbb{Z}_\ell$-length lower bounds, nontriviality and exact lengths of the mod-$\varpi^m$
quotient, and existence of a nonzero primitive cuspidal eigenform congruent modulo $\varpi^m$. -/
@[expose] def DvrTwoRankRealization {ℓ : ℕ} [Fact ℓ.Prime] {𝒪' E : Type*} [CommRing 𝒪']
    [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪'] [Algebra ℤ_[ℓ] 𝒪']
    [IsLocalHom (algebraMap ℤ_[ℓ] 𝒪')] [Field E] [Algebra ℚ E] [Algebra 𝒪' E]
    {N : ℕ} [NeZero N] (k m : ℕ) (χ : DirichletCharacter E N)
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E)) (ϖ : 𝒪') : Prop :=
  let a : 𝒪' := padicLValueIntDvr 𝒪' k χ hint - 1
  let ct := dvrTwoRankConstTerm a; let T_op := dvrTwoRankHeckeOp a
  let hpres := dvrTwoRankHeckeOp_isCuspidalPreserving a
  let hcomm := dvrTwoRankHeckeOp_isCommutingFamily a
  let 𝕋 := CuspidalHeckeRing ct T_op hpres hcomm
  let I := cuspidalEisensteinIdeal ct T_op hpres hcomm (fun _ ↦ a)
  let Qm := 𝕋 ⧸ (Ideal.span {algebraMap 𝒪' 𝕋 (ϖ ^ m)} ⊔ I)
  let f := Module.finrank (ResidueField ℤ_[ℓ]) (ResidueField 𝒪')
  let _ : Module ℤ_[ℓ] (𝕋 ⧸ I) := Module.restrictScalars ℤ_[ℓ] 𝒪' (𝕋 ⧸ I)
  let _ : Module ℤ_[ℓ] Qm := Module.restrictScalars ℤ_[ℓ] 𝒪' Qm
  padicValLValueDvr 𝒪' k χ hint = (m : ℕ∞) ∧
    padicValLValueDvr 𝒪' k χ hint ≤ Module.length 𝒪' (𝕋 ⧸ I) ∧
    (f : ℕ∞) * padicValLValueDvr 𝒪' k χ hint ≤ Module.length ℤ_[ℓ] (𝕋 ⧸ I) ∧
    Nontrivial Qm ∧ Module.length 𝒪' Qm = (m : ℕ∞) ∧ Module.length ℤ_[ℓ] Qm = ((f * m : ℕ) : ℕ∞) ∧
    ∃ (lam : 𝕋 →ₐ[𝒪'] 𝒪') (f_cusp : Congruence.cuspidalSubmodule ct),
      f_cusp ≠ 0 ∧ (∀ y : Congruence.cuspidalSubmodule ct, f_cusp ≠ ϖ • y) ∧
      (∀ t : 𝕋, t • f_cusp = lam t • f_cusp) ∧
      ϖ ^ m ∣ (lam (cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit) - a)

/-- For any commutative ring $\mathcal{O}'$ and parameter $a \in \mathcal{O}'$, $(1, 1)$ is an
Eisenstein eigenform for `dvrTwoRankHeckeOp a` of eigenvalue $a$ and constant term $1 + a$, and
the cuspidal Hecke ring splits as $\mathbb{T} \cong \mathcal{O}'$ sending the Hecke generator
to $-1$. -/
theorem dvrTwoRank_eisenstein_and_splitting {𝒪' : Type*} [CommRing 𝒪'] (a : 𝒪') :
    let ct := dvrTwoRankConstTerm a; let T_op := dvrTwoRankHeckeOp a
    let hpres := dvrTwoRankHeckeOp_isCuspidalPreserving a
    let hcomm := dvrTwoRankHeckeOp_isCommutingFamily a
    Congruence.IsHeckeEigenform T_op (fun _ ↦ a) (fun _ ↦ 1) ∧ ct (fun _ ↦ 1) = 1 + a ∧
      ∃ e : CuspidalHeckeRing ct T_op hpres hcomm ≃ₐ[𝒪'] 𝒪',
        e (cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit) = -1 := by
  intro ct T_op hpres hcomm; let 𝕋 := CuspidalHeckeRing ct T_op hpres hcomm
  let f₀ : Congruence.cuspidalSubmodule ct := ⟨![a, -1], by change a + a * (-1) = 0; ring⟩
  have hT_neg : Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit =
      (-1 : 𝒪') • (LinearMap.id : Module.End 𝒪' (Congruence.cuspidalSubmodule ct)) := by
    apply LinearMap.ext; rintro ⟨g, hg⟩; apply Subtype.ext; funext i
    have hg0 : g 0 = -a * g 1 := by have h0 : g 0 + a * g 1 = 0 := hg; linear_combination h0
    change ((Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit ⟨g, hg⟩ :
        Congruence.cuspidalSubmodule ct) : Fin 2 → 𝒪') i = (-1 : 𝒪') * g i
    rw [congrFun (Congruence.coe_cuspidalHeckeOp_apply ct T_op hpres PUnit.unit ⟨g, hg⟩) i]
    fin_cases i
    · change a * g 1 = (-1 : 𝒪') * g 0; rw [hg0]; ring
    · change g 0 + (a - 1) * g 1 = (-1 : 𝒪') * g 1; rw [hg0]; ring
  have hgen : algebraMap 𝒪' 𝕋 (-1) = cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit :=
    eq_of_smul_eq_smul (α := Congruence.cuspidalSubmodule ct) fun s ↦ by
      rw [algebraMap_smul, cuspidalHeckeRingGen_smul, hT_neg]; rfl
  have hbij : Function.Bijective (Algebra.ofId 𝒪' 𝕋) :=
    ⟨(injective_iff_map_eq_zero _).mpr fun r hr ↦ by
        have hf : r * (-1 : 𝒪') = 0 := congrArg (fun (t : 𝕋) ↦ (t • f₀).1 1) hr
        linear_combination -hf,
      fun t ↦ Algebra.adjoin_induction (R := 𝒪')
        (p := fun Φ hΦ ↦ ∃ r : 𝒪', algebraMap 𝒪' 𝕋 r = ⟨⟨Φ, hΦ⟩⟩)
        (by rintro _ ⟨u, rfl⟩; cases u; refine ⟨-1, CuspidalHeckeRing.ext (Subtype.ext ?_)⟩
            change algebraMap 𝒪' (Module.End 𝒪' (Congruence.cuspidalSubmodule ct)) (-1) =
              Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit
            rw [Algebra.algebraMap_eq_smul_one, hT_neg]; rfl) (fun r ↦ ⟨r, rfl⟩)
        (fun _ _ _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ + r₂, by rw [map_add, h₁, h₂]; rfl⟩)
        (fun _ _ _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ * r₂, by rw [map_mul, h₁, h₂]; rfl⟩) t.val.2⟩
  let e : 𝕋 ≃ₐ[𝒪'] 𝒪' := (AlgEquiv.ofBijective (Algebra.ofId 𝒪' 𝕋) hbij).symm
  exact ⟨fun _ ↦ by funext i; fin_cases i <;> simp [T_op], by simp [ct], e,
    by rw [← hgen, e.commutes]; rfl⟩

/-- **Universal two-rank DVR realization theorem**: for any characteristic-zero DVR $\mathcal{O}'$
finite and local over $\mathbb{Z}_\ell$ with uniformizer $\varpi$ and any integral $L$-value
$L(1 - k, \chi) \in \mathcal{O}'$ of exact valuation $m \ge 1$, the two-rank Hecke module
$(\mathcal{O}')^2$ with parameter $a = L_{\mathcal{O}'}(1 - k, \chi) - 1$ satisfies
`DvrTwoRankRealization` at depth $m$. -/
theorem dvrTwoRankRealization_of_dvr {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪' E : Type*} [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪'] [CharZero 𝒪']
    [Algebra ℤ_[ℓ] 𝒪'] [Module.Finite ℤ_[ℓ] 𝒪'] [IsLocalHom (algebraMap ℤ_[ℓ] 𝒪')]
    [Field E] [Algebra ℚ E] [Algebra 𝒪' E] {N k m : ℕ} [NeZero N] {χ : DirichletCharacter E N}
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap 𝒪' E))
    {ϖ : 𝒪'} (hϖ : Irreducible ϖ) (hm1 : 1 ≤ m)
    (hval : padicValLValueDvr 𝒪' k χ hint = (m : ℕ∞)) :
    DvrTwoRankRealization (ℓ := ℓ) k m χ hint ϖ := by
  delta DvrTwoRankRealization; intro a ct T_op hpres hcomm 𝕋 I Qm f _ _
  have _ : Module.Finite 𝒪' (Congruence.cuspidalSubmodule ct) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (Congruence.cuspidalSubmodule ct))
  have _ : Module.Free 𝒪' (Congruence.cuspidalSubmodule ct) :=
    Module.free_of_finite_type_torsion_free'
  obtain ⟨hE_eig, hE_ct, e, _⟩ := dvrTwoRank_eisenstein_and_splitting a
  let hsplit : 𝕋 ≃ₐ[𝒪'] (Fin 1 → 𝒪') := e.trans
    { toFun := fun r _ ↦ r, invFun := fun v ↦ v 0, left_inv := fun _ ↦ rfl,
      right_inv := fun v ↦ funext fun i ↦ by fin_cases i; rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  obtain ⟨h1, h2, h3, _, h5⟩ := dvr_klingen_eisenstein_congruence_lower_bound (ℓ := ℓ)
    (hcomm := hcomm) (hpres := hpres) hint hϖ
    ({ toFun := fun x _ ↦ x 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin 2 → 𝒪') →ₗ[𝒪'] (PUnit.{1} → 𝒪')) (eig := fun _ ↦ a) isUnit_one (E_eis := fun _ ↦ 1)
    (E_lift := ![1, 0]) (b₀ := (1 : 𝒪')) hE_eig (by rw [hE_ct]; simp [a]) (by simp)
    (fun _ ↦ by simp) (β := PUnit.unit) isUnit_one
  obtain ⟨hnt, hlen_O', hlen_Zℓ, _⟩ := h3 m hm1 (by rw [hval])
  obtain ⟨lam, f_cusp, hf0, hf_prim, hf_eig, hcong⟩ := h5 1 hsplit m hm1 (by rw [hval])
  exact ⟨hval, h1, h2, hnt, hlen_O', hlen_Zℓ, lam, f_cusp, hf0, hf_prim, hf_eig, hcong PUnit.unit⟩

/-! ### 5. Closed `0`-Binder Non-Quadratic Cyclotomic Witnesses ($\chi_4$ and $\chi_3$) -/

/-! #### 5.1 Polymorphic characters $\chi_4 \pmod 5$, $\chi_3 \pmod 7$, and arithmetic helpers -/

/-- Polymorphic order-$4$ odd Dirichlet character $\chi_4 \pmod 5$ over any commutative ring $A$
equipped with a square root $i$ of $-1$ ($\chi_4(2) = i$). -/
@[expose] def chiFourModFiveGen {A : Type*} [CommRing A] (i : A) (hi : i ^ 2 = -1) :
    DirichletCharacter A 5 where
  toFun a := match a.val with | 1 => 1 | 2 => i | 3 => -i | 4 => -1 | _ => 0
  map_one' := rfl
  map_mul' a b := by
    rw [ZMod.val_mul]; have ha := a.val_lt; have hb := b.val_lt
    generalize a.val = m at ha ⊢; generalize b.val = n at hb ⊢
    interval_cases m <;> interval_cases n <;> simp only [Nat.reduceMul, Nat.reduceMod] <;>
      first | (ring; done) | linear_combination hi | linear_combination -hi
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (em (a = 0)).elim (fun h ↦ h ▸ rfl) fun h ↦ absurd (isUnit_iff_ne_zero.mpr h) ha

/-- Polymorphic order-$3$ even Dirichlet character $\chi_3 \pmod 7$ over any commutative ring $A$
equipped with a root $\omega$ of $\omega^2 + \omega + 1 = 0$ ($\chi_3(3) = \omega$). -/
@[expose] def chiThreeModSevenGen {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 + ω + 1 = 0) :
    DirichletCharacter A 7 where
  toFun a := match a.val with | 1 | 6 => 1 | 3 | 4 => ω | 2 | 5 => -1 - ω | _ => 0
  map_one' := rfl
  map_mul' a b := by
    rw [ZMod.val_mul]; have ha := a.val_lt; have hb := b.val_lt
    generalize a.val = m at ha ⊢; generalize b.val = n at hb ⊢
    interval_cases m <;> interval_cases n <;> simp only [Nat.reduceMul, Nat.reduceMod] <;>
      first | (ring; done) | linear_combination hω | linear_combination -hω
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact (em (a = 0)).elim (fun h ↦ h ▸ rfl) fun h ↦ absurd (isUnit_iff_ne_zero.mpr h) ha

private lemma orderOf_chiFourModFiveGen {A : Type*} [Field A] [CharZero A] (i : A)
    (hi : i ^ 2 = -1) : orderOf (chiFourModFiveGen i hi) = 4 := by
  have : Fact (1 < 5) := ⟨by decide⟩
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hpdvd ↦ ?_
  · ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    have h4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
    have hu := u.isUnit; generalize (u : ZMod 5) = a at hu ⊢
    fin_cases a <;> first | exact absurd hu not_isUnit_zero | (change (1 : A) ^ 4 = 1; ring) |
      (change (-1 : A) ^ 4 = 1; ring) | (change i ^ 4 = 1; exact h4) |
      (change (-i) ^ 4 = 1; linear_combination h4)
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (by simpa [sq] using hpdvd : p ∣ 2 ^ 2))
    subst hp2; intro h2; have hval := congrFun (congrArg DFunLike.coe h2) (2 : ZMod 5)
    change ((chiFourModFiveGen i hi ^ 2) : DirichletCharacter A 5) 2 =
      (1 : DirichletCharacter A 5) 2 at hval
    rw [sq, MulChar.mul_apply, MulChar.one_apply (IsUnit.of_mul_eq_one (3 : ZMod 5) rfl)] at hval
    change i * i = 1 at hval; rw [← sq, hi] at hval; norm_num at hval

private lemma orderOf_chiThreeModSevenGen {A : Type*} [Field A] [CharZero A] (ω : A)
    (hω : ω ^ 2 + ω + 1 = 0) : orderOf (chiThreeModSevenGen ω hω) = 3 := by
  have : Fact (1 < 7) := ⟨by decide⟩
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hpdvd ↦ ?_
  · ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have h3' : (-1 - ω) ^ 3 = 1 := by linear_combination (-ω - 2) * hω
    have hu := u.isUnit; generalize (u : ZMod 7) = a at hu ⊢
    fin_cases a <;> first | exact absurd hu not_isUnit_zero | (change (1 : A) ^ 3 = 1; ring) |
      (change ω ^ 3 = 1; exact h3) | (change (-1 - ω) ^ 3 = 1; exact h3')
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hpdvd
    subst hp3; intro h1; have hval := congrFun (congrArg DFunLike.coe h1) (3 : ZMod 7)
    rw [pow_one, MulChar.one_apply (IsUnit.of_mul_eq_one (5 : ZMod 7) rfl)] at hval
    change ω = 1 at hval; rw [hval] at hω; norm_num at hω

private lemma eval_bernoulli_small (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 ∧
      (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x ∧
      (Polynomial.bernoulli 4).eval x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 ∧
      (Polynomial.bernoulli 5).eval x = x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x := by
  have hev : ∀ n : ℕ, (Polynomial.bernoulli n).eval x =
      ∑ i ∈ Finset.range (n + 1), bernoulli (n - i) * (n.choose i : ℚ) * x ^ i := fun n ↦ by
    rw [Polynomial.bernoulli_def]; change Polynomial.evalRingHom x _ = _
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.eval_monomial]
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [hev]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb3, hb4, hb5]
     norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, Nat.choose]; ring)

private lemma dirichletLValueNegInt_chiFourModFiveGen_values {A : Type*} [Field A] [CharZero A]
    (i : A) (hi : i ^ 2 = -1) :
    dirichletLValueNegInt 1 (chiFourModFiveGen i hi) = (3 / 5 : A) + (1 / 5 : A) * i ∧
      dirichletLValueNegInt 3 (chiFourModFiveGen i hi) = (-4 / 5 : A) + (-2 / 5 : A) * i ∧
      dirichletLValueNegInt 5 (chiFourModFiveGen i hi) = (148 / 25 : A) + (86 / 25 : A) * i := by
  have hsum5 : ∀ f : ZMod 5 → A, (∑ a : ZMod 5, f a) = f 0 + f 1 + f 2 + f 3 + f 4 :=
    fun f ↦ Fin.sum_univ_five (f := fun a : Fin 5 ↦ f a)
  have hv : (0 : ZMod 5).val = 0 ∧ (1 : ZMod 5).val = 1 ∧ (2 : ZMod 5).val = 2 ∧
      (3 : ZMod 5).val = 3 ∧ (4 : ZMod 5).val = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dirichletLValueNegInt_eq_neg_div, DirichletCharacter.generalizedBernoulli_def]
    simp only [Nat.cast_one, sub_self, zpow_zero, map_one, one_mul, Polynomial.bernoulli_one,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hsum5]
    have hne : (1 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 0 ∧ (3 : ZMod 5) ≠ 0 ∧ (4 : ZMod 5) ≠ 0 := by
      decide
    rw [show chiFourModFiveGen i hi 0 = 0 from rfl, show chiFourModFiveGen i hi 2 = i from rfl,
      show chiFourModFiveGen i hi 3 = -i from rfl, show chiFourModFiveGen i hi 4 = -1 from rfl]
    simp only [hne, ite_false, hv, eq_ratCast]; push_cast; ring
  · rw [dirichletLValueNegInt_eq_neg_div,
      DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide), hsum5]
    simp only [(eval_bernoulli_small _).2.1, hv, eq_ratCast]
    change -((5 : A) ^ 2 * (0 * _ + 1 * _ + i * _ + (-i) * _ + (-1) * _)) / 3 = _; push_cast; ring
  · rw [dirichletLValueNegInt_eq_neg_div,
      DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide), hsum5]
    simp only [(eval_bernoulli_small _).2.2.2, hv, eq_ratCast]
    change -((5 : A) ^ 4 * (0 * _ + 1 * _ + i * _ + (-i) * _ + (-1) * _)) / 5 = _; push_cast; ring

private lemma dirichletLValueNegInt_chiThreeModSevenGen_values {A : Type*} [Field A] [CharZero A]
    (ω : A) (hω : ω ^ 2 + ω + 1 = 0) :
    dirichletLValueNegInt 2 (chiThreeModSevenGen ω hω) = (-4 / 7 : A) + (2 / 7 : A) * ω ∧
      dirichletLValueNegInt 4 (chiThreeModSevenGen ω hω) = (32 / 7 : A) + (-22 / 7 : A) * ω := by
  have hsum7 : ∀ f : ZMod 7 → A, (∑ a : ZMod 7, f a) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
    fun f ↦ Fin.sum_univ_seven (f := fun a : Fin 7 ↦ f a)
  have hv : (0 : ZMod 7).val = 0 ∧ (1 : ZMod 7).val = 1 ∧ (2 : ZMod 7).val = 2 ∧
      (3 : ZMod 7).val = 3 ∧ (4 : ZMod 7).val = 4 ∧ (5 : ZMod 7).val = 5 ∧
      (6 : ZMod 7).val = 6 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [dirichletLValueNegInt_eq_neg_div,
      DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide), hsum7]
    simp only [(eval_bernoulli_small _).1, hv, eq_ratCast]
    change -((7 : A) ^ 1 * (0 * _ + 1 * _ + (-1 - ω) * _ + ω * _ + ω * _ + (-1 - ω) * _ + 1 * _)) /
      2 = _; push_cast; ring
  · rw [dirichletLValueNegInt_eq_neg_div,
      DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide), hsum7]
    simp only [(eval_bernoulli_small _).2.2.1, hv, eq_ratCast]
    change -((7 : A) ^ 3 * (0 * _ + 1 * _ + (-1 - ω) * _ + ω * _ + ω * _ + (-1 - ω) * _ + 1 * _)) /
      4 = _; push_cast; ring

private lemma not_mem_prime_of_bezout {R : Type*} [CommRing R] {q : Ideal R} (hq : q.IsPrime)
    (x : R) {y a b : R} (hy : y ∈ q) (h1 : a * x + b * y = 1) : x ∉ q := fun hx ↦
  hq.ne_top (Ideal.eq_top_of_isUnit_mem q
    (h1 ▸ q.add_mem (q.mul_mem_left a hx) (q.mul_mem_left b hy)) isUnit_one)

private lemma inertiaDeg_of_absNorm_prime_pow {K : Type*} [Field K] [NumberField K]
    {q : Ideal (𝓞 K)} (hq : q.IsPrime) {p f : ℕ} (hp : p.Prime) (hpmem : (p : 𝓞 K) ∈ q)
    (habs : Ideal.absNorm q = p ^ f) : q.inertiaDeg ℤ = f := by
  have : q.IsPrime := hq
  have : q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨(PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp hp).irreducible).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      rw [SetLike.mem_coe, Ideal.under_def, Ideal.mem_comap]; simpa using hpmem)))⟩
  have hpow := Ideal.pow_inertiaDeg p q; rw [habs] at hpow
  exact Nat.pow_right_injective hp.one_lt hpow

private lemma split_prime_spec {K : Type*} [Field K] [NumberField K] {π : 𝓞 K} {p : ℕ}
    (hp : p.Prime) (hN : Ideal.absNorm (Ideal.span {π}) = p) :
    let q := Ideal.span {π}; q.IsPrime ∧ q ≠ ⊥ ∧ (p : 𝓞 K) ∈ q ∧ q.inertiaDeg ℤ = 1 := by
  intro q; have hq : q.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (hN ▸ (Nat.prime_iff.mp hp).irreducible)
  have hpmem : (p : 𝓞 K) ∈ q := hN ▸ Ideal.absNorm_mem q
  exact ⟨hq, fun hb ↦ hp.ne_zero (hN.symm.trans (by rw [show Ideal.span {π} = ⊥ from hb]; simp)),
    hpmem, inertiaDeg_of_absNorm_prime_pow hq hp hpmem (by rw [pow_one]; exact hN)⟩

private lemma padicValLValueDvr_valuationInteger_of_mul_eq {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {M k : ℕ} [NeZero M] (χ : DirichletCharacter K M)
    (hint : dirichletLValueNegInt k χ ∈ Set.range (algebraMap (v.valuation K).integer K))
    {d : ℕ} (hd : (d : 𝓞 K) ∉ v.asIdeal) {r : 𝓞 K} (hr0 : r ≠ 0)
    (hrel : (d : K) * dirichletLValueNegInt k χ = algebraMap (𝓞 K) K r) :
    padicValLValueDvr (v.valuation K).integer k χ hint =
      (multiplicity v.asIdeal (Ideal.span {r}) : ℕ∞) := by
  have hdu : IsUnit (d : (v.valuation K).integer) := by
    rw [Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)]
    change v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff]; exact hd
  have hadd := congrArg (addVal (v.valuation K).integer) (Subtype.ext (by
    change (d : K) * algebraMap (v.valuation K).integer K _ = _
    rw [algebraMap_padicLValueIntDvr, hrel]) :
      (d : (v.valuation K).integer) * padicLValueIntDvr (v.valuation K).integer k χ hint =
        ⟨algebraMap (𝓞 K) K r, by
          change v.valuation K (algebraMap (𝓞 K) K r) ≤ 1
          rw [HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one r⟩)
  rwa [addVal_mul, addVal_eq_zero_iff.mpr hdu, zero_add,
    addVal_valuationInteger_eq_multiplicity v hr0] at hadd

private lemma finiteMultiplicity_ideal {K : Type*} [Field K] [NumberField K]
    {q I : Ideal (𝓞 K)} (hq : q.IsPrime) (hq0 : q ≠ ⊥) (hI0 : I ≠ ⊥) : FiniteMultiplicity q I := by
  have hq2 : 2 ≤ q.absNorm := by
    have : q.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hq0
    have : q.absNorm ≠ 1 := fun h ↦ hq.ne_top (Ideal.absNorm_eq_one_iff.mp h); omega
  refine ⟨I.absNorm, fun hd ↦ ?_⟩
  have hle : 2 ^ (I.absNorm + 1) ≤ I.absNorm := (Nat.pow_le_pow_left hq2 _).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI0)) (by
      rw [← map_pow Ideal.absNorm]; exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)))
  have := Nat.lt_two_pow_self (n := I.absNorm)
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ I.absNorm); omega

private lemma multiplicity_prime_span_eq_one_of_mul {K : Type*} [Field K] [NumberField K]
    {q : Ideal (𝓞 K)} (hq : q.IsPrime) (hq0 : q ≠ ⊥) {π c r : 𝓞 K}
    (hq_eq : q = Ideal.span {π}) (hfac : r = π * c) (hr0 : r ≠ 0) (hc : c ∉ q) :
    multiplicity q (Ideal.span {r}) = 1 := by
  have hfin := finiteMultiplicity_ideal hq hq0 (mt Ideal.span_singleton_eq_bot.mp hr0)
  rw [hfac, ← Ideal.span_singleton_mul_span_singleton,
    multiplicity_mul (Ideal.prime_of_isPrime hq0 hq) (by
      rwa [Ideal.span_singleton_mul_span_singleton, ← hfac]),
    show multiplicity q (Ideal.span {π}) = 1 by
      rw [← hq_eq]; exact multiplicity_self (finiteMultiplicity_ideal hq hq0 hq0),
    multiplicity_eq_zero_of_not_dvd (by
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]; exact hc), add_zero]

private lemma norm_quadratic_cyclotomic {n : ℕ} [NeZero n] (hφ : n.totient = 2) (c₁ c₀ : ℚ)
    (hmin : let _ : NeZero ((n : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
      let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
        CyclotomicField.isCyclotomicExtension n ℚ
      IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ) ^ 2 =
        algebraMap ℚ _ c₁ * IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ) +
          algebraMap ℚ _ c₀) (a b : ℚ) :
    let _ : NeZero ((n : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
    let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    Algebra.norm ℚ (algebraMap ℚ (CyclotomicField n ℚ) a + algebraMap ℚ _ b *
      IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) = a * (a + b * c₁) - b * (b * c₀) := by
  intro _ _; let K := CyclotomicField n ℚ; let ζ := IsCyclotomicExtension.zeta n ℚ K
  let pb := (IsCyclotomicExtension.zeta_spec n ℚ K).powerBasis ℚ
  have hdim : pb.dim = 2 := by
    have hfr := IsCyclotomicExtension.finrank (L := K)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)); rwa [pb.finrank, hφ] at hfr
  let b2 : Module.Basis (Fin 2) ℚ K := pb.basis.reindex (Fin.castOrderIso hdim.symm).toEquiv.symm
  have hb : b2 0 = 1 ∧ b2 1 = ζ := ⟨by simp [b2, pb], by simp [b2, pb, ζ]⟩
  have hlin : ∀ (u v : ℚ) (i : Fin 2), b2.repr (algebraMap ℚ K u + algebraMap ℚ K v * ζ) i =
      (![u, v] : Fin 2 → ℚ) i := fun u v i ↦ by
    have heq : b2.equivFun (algebraMap ℚ K u + algebraMap ℚ K v * ζ) = ![u, v] :=
      b2.equivFun.symm.injective (by
        rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
        simp [hb.1, hb.2, Algebra.smul_def])
    simpa [Module.Basis.equivFun_apply] using congrFun heq i
  rw [Algebra.norm_eq_matrix_det b2, show Algebra.leftMulMatrix b2
      (algebraMap ℚ K a + algebraMap ℚ K b * ζ) = !![a, b * c₀; b, a + b * c₁] by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul]; fin_cases j
    · change b2.repr (_ * b2 0) i = _; rw [hb.1, mul_one, hlin]; fin_cases i <;> rfl
    · change b2.repr (_ * b2 1) i = _
      rw [hb.2, show (algebraMap ℚ K a + algebraMap ℚ K b * ζ) * ζ =
          algebraMap ℚ K (b * c₀) + algebraMap ℚ K (a + b * c₁) * ζ by
        rw [map_mul, map_add, map_mul]; linear_combination algebraMap ℚ K b * hmin, hlin]
      fin_cases i <;> rfl]
  simp [Matrix.det_fin_two]; ring

/-! #### 5.2 Witness 1: Order-$4$ character $\chi_4 \pmod 5$ over $\mathbb{Q}(i)$, $\ell = 293$ -/

/-- Canonical primitive $4$-th root of unity $\zeta_4 \in \mathbb{Q}(\zeta_4)$. -/
@[expose] def zetaFour : CyclotomicField 4 ℚ :=
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)

/-- $\zeta_4^2 = -1$ in `CyclotomicField 4 ℚ`. -/
theorem zetaFour_sq : zetaFour ^ 2 = -1 := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : NeZero ((4 : ℕ) : CyclotomicField 4 ℚ) := ⟨by norm_num⟩
  have h := IsCyclotomicExtension.aeval_zeta 4 ℚ (CyclotomicField 4 ℚ)
  rw [show Polynomial.cyclotomic 4 ℚ = Polynomial.X ^ 2 + 1 by
    simpa [Finset.sum_range_succ, add_comm] using
      Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) Nat.prime_two (n := 1)] at h
  simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at h
  change zetaFour ^ 2 + 1 = 0 at h; linear_combination h

/-- Integral primitive $4$-th root of unity $\eta_4 \in \mathcal{O}_{\mathbb{Q}(\zeta_4)}$. -/
@[expose] def etaFour : 𝓞 (CyclotomicField 4 ℚ) :=
  ⟨zetaFour, ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by decide),
    by simp [zetaFour_sq]⟩⟩

/-- Order-$4$ odd Dirichlet character $\chi_4 \pmod 5$ valued in `CyclotomicField 4 ℚ`. -/
@[expose] def chiFourModFive : DirichletCharacter (CyclotomicField 4 ℚ) 5 :=
  chiFourModFiveGen zetaFour zetaFour_sq

/-- $\chi_4$ is odd ($\chi_4(-1) = -1$) and has exact multiplicative order $4$. -/
theorem chiFourModFive_odd_and_orderOf :
    chiFourModFive (-1 : ZMod 5) = -1 ∧ orderOf chiFourModFive = 4 :=
  ⟨rfl, orderOf_chiFourModFiveGen zetaFour zetaFour_sq⟩

/-- Explicit exact $L$-values of $\chi_4 \pmod 5$ at $s = 0, -2, -4$ in `CyclotomicField 4 ℚ`. -/
theorem dirichletLValueNegInt_chiFourModFive_values :
    dirichletLValueNegInt 1 chiFourModFive = (3 / 5 : CyclotomicField 4 ℚ) + (1 / 5) * zetaFour ∧
      dirichletLValueNegInt 3 chiFourModFive =
        (-4 / 5 : CyclotomicField 4 ℚ) + (-2 / 5) * zetaFour ∧
      dirichletLValueNegInt 5 chiFourModFive =
        (148 / 25 : CyclotomicField 4 ℚ) + (86 / 25) * zetaFour :=
  dirichletLValueNegInt_chiFourModFiveGen_values zetaFour zetaFour_sq

private lemma norm_cyclotomicFour (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (CyclotomicField 4 ℚ) a +
      algebraMap ℚ (CyclotomicField 4 ℚ) b * zetaFour) = a ^ 2 + b ^ 2 := by
  have h := norm_quadratic_cyclotomic (n := 4) (by decide) 0 (-1)
    (by simp only [map_zero, zero_mul, zero_add, map_neg, map_one]; exact zetaFour_sq) a b
  change Algebra.norm ℚ (algebraMap ℚ _ a + _ * zetaFour) = _ at h; linear_combination h

private lemma norm_int_cycFour (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 (CyclotomicField 4 ℚ)) + (b : 𝓞 _) * etaFour) = a ^ 2 + b ^ 2 := by
  let K := CyclotomicField 4 ℚ
  exact_mod_cast (by
    rw [Algebra.coe_norm_int, show (((a : 𝓞 K) + (b : 𝓞 K) * etaFour : 𝓞 K) : K) =
      algebraMap ℚ K (a : ℚ) + algebraMap ℚ K (b : ℚ) * zetaFour by push_cast; rfl,
      norm_cyclotomicFour] :
    (Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * etaFour) : ℚ) = (a : ℚ) ^ 2 + (b : ℚ) ^ 2)

/-- Explicit norm and split-prime valuations of $L(-4, \chi_4) = (148 + 86 \zeta_4) / 25$ at
$\mathfrak{q}_{293} = (17 - 2 \eta_4)$ and $\bar{\mathfrak{q}}_{293} = (17 + 2 \eta_4)$ above
$\ell = 293$ in $\mathbb{Q}(\zeta_4)$. -/
theorem chiFourModFive_293_norm_and_prime_valuations :
    let K := CyclotomicField 4 ℚ
    Algebra.norm ℚ (dirichletLValueNegInt 5 chiFourModFive) = 1172 / 25 ∧
      let q₁ : Ideal (𝓞 K) := Ideal.span {17 - 2 * etaFour}
      let q₂ : Ideal (𝓞 K) := Ideal.span {17 + 2 * etaFour}
      ∃ (hq₁ : q₁.IsPrime) (hq₂ : q₂.IsPrime) (hq₁0 : q₁ ≠ ⊥) (hq₂0 : q₂ ≠ ⊥),
        let v₁ : HeightOneSpectrum (𝓞 K) := ⟨q₁, hq₁, hq₁0⟩
        let v₂ : HeightOneSpectrum (𝓞 K) := ⟨q₂, hq₂, hq₂0⟩
        q₁.inertiaDeg ℤ = 1 ∧ q₂.inertiaDeg ℤ = 1 ∧
        ∃ (h₁ : dirichletLValueNegInt 5 chiFourModFive ∈
            Set.range (algebraMap (v₁.valuation K).integer K))
          (h₂ : dirichletLValueNegInt 5 chiFourModFive ∈
            Set.range (algebraMap (v₂.valuation K).integer K)),
          padicValLValueDvr (v₁.valuation K).integer 5 chiFourModFive h₁ = 1 ∧
          padicValLValueDvr (v₂.valuation K).integer 5 chiFourModFive h₂ = 0 := by
  intro K; have hL := dirichletLValueNegInt_chiFourModFive_values.2.2
  refine ⟨by rw [hL, show (148 / 25 : K) + (86 / 25) * zetaFour =
      algebraMap ℚ _ (148 / 25) + algebraMap ℚ _ (86 / 25) * zetaFour by simp,
      norm_cyclotomicFour]; norm_num, ?_⟩
  intro q₁ q₂; have h293 : Nat.Prime 293 := by norm_num
  have hN : ∀ (a b : ℤ), Ideal.absNorm (Ideal.span {((a : 𝓞 K) + (b : 𝓞 K) * etaFour)}) =
      (a ^ 2 + b ^ 2).natAbs := fun a b ↦ by rw [Ideal.absNorm_span_singleton, norm_int_cycFour]
  obtain ⟨hq₁, hq₁0, h293_1, hf₁⟩ := split_prime_spec h293 (π := (17 - 2 * etaFour : 𝓞 K))
    (by simpa [sub_eq_add_neg, neg_mul] using hN 17 (-2))
  obtain ⟨hq₂, hq₂0, h293_2, hf₂⟩ := split_prime_spec h293 (π := (17 + 2 * etaFour : 𝓞 K))
    (by simpa using hN 17 2)
  let v₁ : HeightOneSpectrum (𝓞 K) := ⟨q₁, hq₁, hq₁0⟩
  let v₂ : HeightOneSpectrum (𝓞 K) := ⟨q₂, hq₂, hq₂0⟩
  have h₁ := carlitz_kummer_dirichletLValueNegInt_mem_valuationInteger (k := 5) h293 v₁ h293_1
    (by decide) (by decide) chiFourModFive (Or.inr (by decide))
  have h₂ := carlitz_kummer_dirichletLValueNegInt_mem_valuationInteger (k := 5) h293 v₂ h293_2
    (by decide) (by decide) chiFourModFive (Or.inr (by decide))
  have hrel : (25 : K) * dirichletLValueNegInt 5 chiFourModFive =
      algebraMap (𝓞 K) K (148 + 86 * etaFour) := by
    rw [hL, map_add, map_mul, map_ofNat, map_ofNat]; change _ = 148 + 86 * zetaFour; ring
  have hr0 : (148 + 86 * etaFour : 𝓞 K) ≠ 0 := fun h0 ↦ by
    have hZ := norm_int_cycFour 148 86; rw [show ((148 : ℤ) : 𝓞 K) + ((86 : ℤ) : 𝓞 K) * etaFour = 0
      by simpa using h0, Algebra.norm_zero] at hZ; norm_num at hZ
  have h25not : ∀ {q : Ideal (𝓞 K)}, q.IsPrime → (293 : 𝓞 K) ∈ q → (25 : 𝓞 K) ∉ q :=
    fun hq hm ↦ not_mem_prime_of_bezout hq 25 hm (a := -82) (b := 7) (by norm_num)
  refine ⟨hq₁, hq₂, hq₁0, hq₂0, hf₁, hf₂, h₁, h₂, ?_, ?_⟩
  · rw [padicValLValueDvr_valuationInteger_of_mul_eq v₁ chiFourModFive h₁ (h25not hq₁ h293_1) hr0
      hrel, multiplicity_prime_span_eq_one_of_mul hq₁ hq₁0 rfl (c := 8 + 6 * etaFour) (Subtype.ext
        (by change (148 + 86 * zetaFour : K) = (17 - 2 * zetaFour) * (8 + 6 * zetaFour)
            linear_combination 12 * zetaFour_sq)) hr0
      (not_mem_prime_of_bezout hq₁ _ h293_1 (a := 126 * (8 - 6 * etaFour)) (b := -43) (Subtype.ext
        (by change (126 * (8 - 6 * zetaFour) * (8 + 6 * zetaFour) + (-43) * 293 : K) = 1
            linear_combination -126 * 36 * zetaFour_sq)))]; rfl
  · rw [padicValLValueDvr_valuationInteger_of_mul_eq v₂ chiFourModFive h₂ (h25not hq₂ h293_2) hr0
      hrel, multiplicity_eq_zero_of_not_dvd (by
        rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]; intro hm
        exact not_mem_prime_of_bezout hq₂ 3 h293_2 (a := 98) (b := -1) (by norm_num) (by
          rw [show (3 : 𝓞 K) = (148 + 86 * etaFour) - 43 * (17 + 2 * etaFour) + 2 * 293 by ring]
          exact q₂.add_mem (q₂.sub_mem hm (q₂.mul_mem_left 43 (Ideal.mem_span_singleton_self _)))
            (q₂.mul_mem_left 2 h293_2)))]; rfl

/-- **Closed $0$-binder order-$4$ Klingen--Eisenstein realization ($\ell = 293, k = 5$)**:
via Hensel's lemma, $i_{293} \in \mathbb{Z}_{293}$ ($i_{293} \equiv 155 \pmod{293}$) yields an
order-$4$ character $\chi_{4, 293} : (\mathbb{Z}/5\mathbb{Z}) \to \mathbb{Q}_{293}$ satisfying
`DvrTwoRankRealization` at depth $1$. -/
theorem chiFourModFive_293_klingen_congruence_realization :
    let _ : Fact (Nat.Prime 293) := ⟨by norm_num⟩
    ∃ (i293 : ℤ_[293]) (hi293 : i293 ^ 2 = -1),
      let χ : DirichletCharacter ℚ_[293] 5 :=
        chiFourModFiveGen (i293 : ℚ_[293]) (by
          simpa using congrArg (algebraMap ℤ_[293] ℚ_[293]) hi293)
      orderOf χ = 4 ∧
      ∃ hint : dirichletLValueNegInt 5 χ ∈ Set.range (algebraMap ℤ_[293] ℚ_[293]),
        DvrTwoRankRealization (ℓ := 293) 5 1 χ hint (293 : ℤ_[293]) := by
  intro _; let F : Polynomial ℤ_[293] := Polynomial.X ^ 2 + 1
  have hFd : F.derivative.aeval (155 : ℤ_[293]) = (310 : ℤ_[293]) := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      add_zero, map_mul]; norm_num
  have hdu : IsUnit (310 : ℤ_[293]) := PadicInt.isUnit_natCast_iff.mpr (by decide)
  obtain ⟨i293, hi_root, hi_near, _, _⟩ := hensels_lemma (F := F) (a := (155 : ℤ_[293])) (by
    rw [hFd, PadicInt.isUnit_iff.mp hdu, one_pow,
      show F.aeval (155 : ℤ_[293]) = ((293 : ℕ) : ℤ_[293]) * 82 by
        simp only [F, map_add, map_pow, Polynomial.aeval_X, map_one]; norm_num, norm_mul]
    exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)).trans_lt
      (by rw [mul_one, PadicInt.norm_p]; norm_num))
  have hi_sq : i293 ^ 2 = -1 := by
    simp only [F, map_add, map_pow, Polynomial.aeval_X, map_one] at hi_root
    linear_combination hi_root
  have hiQ : (i293 : ℚ_[293]) ^ 2 = -1 := by simpa using congrArg (algebraMap ℤ_[293] ℚ_[293]) hi_sq
  let χ : DirichletCharacter ℚ_[293] 5 := chiFourModFiveGen (i293 : ℚ_[293]) hiQ
  have hχO : ∀ a, χ a ∈ Set.range (algebraMap ℤ_[293] ℚ_[293]) := fun a ↦ by
    fin_cases a <;>
      first | exact ⟨(0 : ℤ_[293]), map_zero _⟩ | exact ⟨(1 : ℤ_[293]), map_one _⟩ |
        exact ⟨i293, rfl⟩ | exact ⟨-i293, map_neg _ _⟩ | exact ⟨(-1 : ℤ_[293]), map_neg _ _⟩
  have hint := carlitz_kummer_dirichletLValueNegInt_mem_dvr (ℓ := 293) (k := 5) (by decide)
    (by decide) χ hχO (Or.inr (by decide))
  have h293_irr : Irreducible (293 : ℤ_[293]) := by simpa using padicInt_prime_irr (p := 293)
  have hLval : padicValLValueDvr ℤ_[293] 5 χ hint = 1 := by
    have hconj_u : IsUnit (148 - 86 * i293 : ℤ_[293]) := by
      by_contra hnu; rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at hnu
      obtain ⟨k, hk⟩ : ((293 : ℕ) : ℤ_[293]) ∣ (i293 - 155) :=
        (PadicInt.norm_lt_one_iff_dvd _).mp (by rwa [hFd, PadicInt.isUnit_iff.mp hdu] at hi_near)
      exact ((PadicInt.norm_lt_one_iff_dvd _).mpr (show ((293 : ℕ) : ℤ_[293]) ∣ (3 : ℤ_[293]) by
        rw [show (3 : ℤ_[293]) = (148 - 86 * i293) + 86 * (i293 - 155) + 45 * ((293 : ℕ) : ℤ_[293])
          by norm_num; ring, hk]; exact dvd_add (dvd_add hnu ⟨86 * k, by ring⟩) ⟨45, by ring⟩)).ne
        (PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_iff.mpr (by decide)))
    have hrel : (25 : ℤ_[293]) * padicLValueIntDvr ℤ_[293] 5 χ hint = 148 + 86 * i293 :=
      PadicInt.ext (by
        rw [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_mul,
          show (padicLValueIntDvr ℤ_[293] 5 χ hint : ℚ_[293]) = dirichletLValueNegInt 5 χ from
            algebraMap_padicLValueIntDvr ℤ_[293] 5 χ hint,
          (dirichletLValueNegInt_chiFourModFiveGen_values (i293 : ℚ_[293]) hiQ).2.2]
        change 25 * ((148 / 25 : ℚ_[293]) + 86 / 25 * _) = 148 + 86 * _; ring)
    have hadd := congrArg (addVal ℤ_[293]) (by linear_combination -86 ^ 2 * hi_sq :
      (148 + 86 * i293) * (148 - 86 * i293) = (293 : ℤ_[293]) * 100)
    have hu_n : ∀ {n : ℕ}, ¬ 293 ∣ n → IsUnit (n : ℤ_[293]) := fun hn ↦
      PadicInt.isUnit_natCast_iff.mpr hn
    rwa [addVal_mul, addVal_mul, addVal_eq_zero_iff.mpr hconj_u, add_zero,
      addVal_eq_zero_iff.mpr (by simpa using hu_n (n := 100) (by decide) : IsUnit (100 : ℤ_[293])),
      add_zero, show addVal ℤ_[293] (293 : ℤ_[293]) = 1 by
        simpa [pow_one] using h293_irr.addVal_pow 1, ← hrel, addVal_mul,
      addVal_eq_zero_iff.mpr (by simpa using hu_n (n := 25) (by decide) : IsUnit (25 : ℤ_[293])),
      zero_add] at hadd
  exact ⟨i293, hi_sq, orderOf_chiFourModFiveGen _ _, hint,
    dvrTwoRankRealization_of_dvr (ℓ := 293) hint h293_irr le_rfl hLval⟩

/-! #### 5.3 Witness 2: Order-$3$ $\chi_3 \pmod 7$ over $\mathbb{Q}(\zeta_3)$, $\ell = 79, 2$ -/

/-- Canonical primitive $3$-rd root of unity $\zeta_3 \in \mathbb{Q}(\zeta_3)$. -/
@[expose] def zetaThree : CyclotomicField 3 ℚ :=
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)

/-- $\zeta_3^2 + \zeta_3 + 1 = 0$ in `CyclotomicField 3 ℚ`. -/
theorem zetaThree_sq_add_add_one : zetaThree ^ 2 + zetaThree + 1 = 0 := by
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have : NeZero ((3 : ℕ) : CyclotomicField 3 ℚ) := ⟨by norm_num⟩
  have h := IsCyclotomicExtension.aeval_zeta 3 ℚ (CyclotomicField 3 ℚ)
  rw [Polynomial.cyclotomic_three] at h
  change Polynomial.aeval zetaThree (Polynomial.X ^ 2 + Polynomial.X + 1) = 0 at h
  simpa only [map_add, map_pow, Polynomial.aeval_X, map_one] using h

/-- Integral primitive $3$-rd root of unity $\eta_3 \in \mathcal{O}_{\mathbb{Q}(\zeta_3)}$. -/
@[expose] def etaThree : 𝓞 (CyclotomicField 3 ℚ) :=
  ⟨zetaThree, ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by
    simpa [Polynomial.cyclotomic_three] using Polynomial.cyclotomic.monic 3 ℤ,
    by simp [zetaThree_sq_add_add_one]⟩⟩

/-- Order-$3$ even Dirichlet character $\chi_3 \pmod 7$ valued in `CyclotomicField 3 ℚ`. -/
@[expose] def chiThreeModSeven : DirichletCharacter (CyclotomicField 3 ℚ) 7 :=
  chiThreeModSevenGen zetaThree zetaThree_sq_add_add_one

/-- $\chi_3$ is even ($\chi_3(-1) = 1$) and has exact multiplicative order $3$. -/
theorem chiThreeModSeven_even_and_orderOf :
    chiThreeModSeven (-1 : ZMod 7) = 1 ∧ orderOf chiThreeModSeven = 3 :=
  ⟨rfl, orderOf_chiThreeModSevenGen zetaThree zetaThree_sq_add_add_one⟩

/-- Explicit exact $L$-values of $\chi_3 \pmod 7$ at $s = -1, -3$ in `CyclotomicField 3 ℚ`. -/
theorem dirichletLValueNegInt_chiThreeModSeven_values :
    dirichletLValueNegInt 2 chiThreeModSeven =
        (-4 / 7 : CyclotomicField 3 ℚ) + (2 / 7) * zetaThree ∧
      dirichletLValueNegInt 4 chiThreeModSeven =
        (32 / 7 : CyclotomicField 3 ℚ) + (-22 / 7) * zetaThree :=
  dirichletLValueNegInt_chiThreeModSevenGen_values zetaThree zetaThree_sq_add_add_one

private lemma norm_cyclotomicThree (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (CyclotomicField 3 ℚ) a +
      algebraMap ℚ (CyclotomicField 3 ℚ) b * zetaThree) = a ^ 2 - a * b + b ^ 2 := by
  have h := norm_quadratic_cyclotomic (n := 3) (by decide) (-1) (-1)
    (by simp only [map_neg, map_one]; change zetaThree ^ 2 = -1 * zetaThree + -1
        linear_combination zetaThree_sq_add_add_one) a b
  change Algebra.norm ℚ (algebraMap ℚ _ a + _ * zetaThree) = _ at h; linear_combination h

private lemma norm_int_cycThree (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 (CyclotomicField 3 ℚ)) + (b : 𝓞 _) * etaThree) =
      a ^ 2 - a * b + b ^ 2 := by
  let K := CyclotomicField 3 ℚ
  exact_mod_cast (by
    rw [Algebra.coe_norm_int, show (((a : 𝓞 K) + (b : 𝓞 K) * etaThree : 𝓞 K) : K) =
      algebraMap ℚ K (a : ℚ) + algebraMap ℚ K (b : ℚ) * zetaThree by push_cast; rfl,
      norm_cyclotomicThree] :
    (Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * etaThree) : ℚ) =
      (a : ℚ) ^ 2 - (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2)

private lemma isPrime_span_two_cyclotomicThree :
    (Ideal.span {(2 : 𝓞 (CyclotomicField 3 ℚ))}).IsPrime := by
  classical
  let R := 𝓞 (CyclotomicField 3 ℚ); set q₂ : Ideal R := Ideal.span {2}
  have hN2 : Ideal.absNorm q₂ = 4 := by
    rw [Ideal.absNorm_span_singleton, show (2 : R) = ((2 : ℤ) : R) + ((0 : ℤ) : R) * etaThree by
      push_cast; ring, norm_int_cycThree]; decide
  refine (Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ by
      rw [(Ideal.eq_top_iff_one q₂).mpr h1, Ideal.absNorm_top] at hN2; norm_num at hN2,
    fun J x hqJ hxq hxJ ↦ ?_⟩).isPrime
  by_contra h1J
  obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J (mt (Ideal.eq_top_iff_one J).mp h1J)
  have hM1 : M.absNorm ≠ 1 := fun h1 ↦ hMmax.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hM4 : M.absNorm ≠ 4 := fun h4 ↦ by
    obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr (hqJ.trans hJM)
    have hc1 : C.absNorm = 1 := by
      have := congrArg Ideal.absNorm hC; rw [map_mul, hN2, h4] at this; omega
    rw [Ideal.absNorm_eq_one_iff.mp hc1, Ideal.mul_top] at hC; exact hxq (hC ▸ hJM hxJ)
  have hcard : Nat.card (R ⧸ M) = 2 := by
    rw [← Ideal.absNorm_eq_natCard]
    have hdvd : M.absNorm ∣ 4 := hN2 ▸ Ideal.absNorm_dvd_absNorm_of_le (hqJ.trans hJM)
    have := Nat.le_of_dvd (by decide) hdvd; interval_cases M.absNorm <;> simp_all
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  let _ : Finite (R ⧸ M) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (R ⧸ M)
  have hft : Fintype.card (R ⧸ M) = 2 := by rwa [Nat.card_eq_fintype_card] at hcard
  have h2zero : (2 : R ⧸ M) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((hqJ.trans hJM) (Ideal.mem_span_singleton_self _))
  let y : R ⧸ M := Ideal.Quotient.mk M etaThree
  have hy_eq : y ^ 2 + y + 1 = 0 := by
    rw [show y ^ 2 + y + 1 = Ideal.Quotient.mk M (etaThree ^ 2 + etaThree + 1) by simp [y],
      show etaThree ^ 2 + etaThree + 1 = 0 from Subtype.ext zetaThree_sq_add_add_one, map_zero]
  have h01 : y = 0 ∨ y = 1 := by
    have hmem : y ∈ ({0, 1} : Finset (R ⧸ M)) := by
      rw [Finset.eq_univ_of_card ({0, 1} : Finset _) (by rw [Finset.card_pair zero_ne_one, hft])]
      exact Finset.mem_univ y
    simpa using hmem
  rcases h01 with hy | hy
  · rw [hy] at hy_eq; simp at hy_eq
  · rw [hy] at hy_eq; exact one_ne_zero (by linear_combination hy_eq - h2zero : (1 : R ⧸ M) = 0)

/-- Explicit norms and prime valuations of $L(-1, \chi_3)$ at the inert prime $(2)$ ($f = 2$,
$v_{(2)} = 1$) and $L(-3, \chi_3)$ at the split primes $\mathfrak{q}_{79} = (10 + 3 \eta_3)$ and
$\bar{\mathfrak{q}}_{79} = (7 - 3 \eta_3)$ ($f = 1$, $v_{\mathfrak{q}_{79}} = 1$,
$v_{\bar{\mathfrak{q}}_{79}} = 0$) in $\mathbb{Q}(\zeta_3)$. -/
theorem chiThreeModSeven_norms_and_prime_valuations :
    let K := CyclotomicField 3 ℚ
    Algebra.norm ℚ (dirichletLValueNegInt 2 chiThreeModSeven) = 4 / 7 ∧
      Algebra.norm ℚ (dirichletLValueNegInt 4 chiThreeModSeven) = 316 / 7 ∧
      let q₂ : Ideal (𝓞 K) := Ideal.span {2}
      let q₇₉ : Ideal (𝓞 K) := Ideal.span {10 + 3 * etaThree}
      let q₇₉' : Ideal (𝓞 K) := Ideal.span {7 - 3 * etaThree}
      ∃ (hq₂ : q₂.IsPrime) (hq₇₉ : q₇₉.IsPrime) (hq₇₉' : q₇₉'.IsPrime)
        (hq₂0 : q₂ ≠ ⊥) (hq₇₉0 : q₇₉ ≠ ⊥) (hq₇₉'0 : q₇₉' ≠ ⊥),
        let v₂ : HeightOneSpectrum (𝓞 K) := ⟨q₂, hq₂, hq₂0⟩
        let v₇₉ : HeightOneSpectrum (𝓞 K) := ⟨q₇₉, hq₇₉, hq₇₉0⟩
        let v₇₉' : HeightOneSpectrum (𝓞 K) := ⟨q₇₉', hq₇₉', hq₇₉'0⟩
        q₂.inertiaDeg ℤ = 2 ∧ q₇₉.inertiaDeg ℤ = 1 ∧ q₇₉'.inertiaDeg ℤ = 1 ∧
        ∃ (h₂ : dirichletLValueNegInt 2 chiThreeModSeven ∈
            Set.range (algebraMap (v₂.valuation K).integer K))
          (h₇₉ : dirichletLValueNegInt 4 chiThreeModSeven ∈
            Set.range (algebraMap (v₇₉.valuation K).integer K))
          (h₇₉' : dirichletLValueNegInt 4 chiThreeModSeven ∈
            Set.range (algebraMap (v₇₉'.valuation K).integer K)),
          padicValLValueDvr (v₂.valuation K).integer 2 chiThreeModSeven h₂ = 1 ∧
          padicValLValueDvr (v₇₉.valuation K).integer 4 chiThreeModSeven h₇₉ = 1 ∧
          padicValLValueDvr (v₇₉'.valuation K).integer 4 chiThreeModSeven h₇₉' = 0 := by
  intro K; obtain ⟨hL2, hL4⟩ := dirichletLValueNegInt_chiThreeModSeven_values
  refine ⟨by rw [hL2, show (-4 / 7 : K) + (2 / 7) * zetaThree =
      algebraMap ℚ _ (-4 / 7) + algebraMap ℚ _ (2 / 7) * zetaThree by simp,
      norm_cyclotomicThree]; norm_num,
    by rw [hL4, show (32 / 7 : K) + (-22 / 7) * zetaThree =
      algebraMap ℚ _ (32 / 7) + algebraMap ℚ _ (-22 / 7) * zetaThree by simp,
      norm_cyclotomicThree]; norm_num, ?_⟩
  intro q₂ q₇₉ q₇₉'; have h79 : Nat.Prime 79 := by norm_num
  have hN : ∀ (a b : ℤ), Ideal.absNorm (Ideal.span {((a : 𝓞 K) + (b : 𝓞 K) * etaThree)}) =
      (a ^ 2 - a * b + b ^ 2).natAbs := fun a b ↦ by
    rw [Ideal.absNorm_span_singleton, norm_int_cycThree]
  have hN2 : Ideal.absNorm q₂ = 4 := by
    have h := hN 2 0; simp only [Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at h; exact h
  have hq₂ : q₂.IsPrime := isPrime_span_two_cyclotomicThree
  have hq₂0 : q₂ ≠ ⊥ := fun hb ↦ by rw [hb, Ideal.absNorm_bot] at hN2; norm_num at hN2
  obtain ⟨hq₇₉, hq₇₉0, h79_mem, hf₇₉⟩ := split_prime_spec h79 (π := (10 + 3 * etaThree : 𝓞 K))
    (by simpa using hN 10 3)
  obtain ⟨hq₇₉', hq₇₉'0, h79_mem', hf₇₉'⟩ := split_prime_spec h79 (π := (7 - 3 * etaThree : 𝓞 K))
    (by simpa [sub_eq_add_neg, neg_mul] using hN 7 (-3))
  let v₂ : HeightOneSpectrum (𝓞 K) := ⟨q₂, hq₂, hq₂0⟩
  let v₇₉ : HeightOneSpectrum (𝓞 K) := ⟨q₇₉, hq₇₉, hq₇₉0⟩
  let v₇₉' : HeightOneSpectrum (𝓞 K) := ⟨q₇₉', hq₇₉', hq₇₉'0⟩
  have h2_mem : (2 : 𝓞 K) ∈ q₂ := Ideal.mem_span_singleton_self _
  have h₂ := carlitz_kummer_dirichletLValueNegInt_mem_valuationInteger (k := 2) Nat.prime_two v₂
    h2_mem (by decide) (by decide) chiThreeModSeven (Or.inl fun h ↦ by
      have := chiThreeModSeven_even_and_orderOf.2; rw [h, orderOf_one] at this; norm_num at this)
  have hck79 : ∀ (v : HeightOneSpectrum (𝓞 K)), (79 : 𝓞 K) ∈ v.asIdeal →
      dirichletLValueNegInt 4 chiThreeModSeven ∈ Set.range (algebraMap (v.valuation K).integer K) :=
    fun v hm ↦ carlitz_kummer_dirichletLValueNegInt_mem_valuationInteger (k := 4) h79 v hm
      (by decide) (by decide) chiThreeModSeven (Or.inr (by decide))
  have h₇₉ := hck79 v₇₉ h79_mem; have h₇₉' := hck79 v₇₉' h79_mem'
  have h7not79 : ∀ {q : Ideal (𝓞 K)}, q.IsPrime → (79 : 𝓞 K) ∈ q → (7 : 𝓞 K) ∉ q :=
    fun hq hm ↦ not_mem_prime_of_bezout hq 7 hm (a := 34) (b := -3) (by norm_num)
  have hrel2 : (7 : K) * dirichletLValueNegInt 2 chiThreeModSeven =
      algebraMap (𝓞 K) K (-4 + 2 * etaThree) := by
    rw [hL2, map_add, map_neg, map_mul, map_ofNat, map_ofNat]; change _ = -4 + 2 * zetaThree; ring
  have hrel4 : (7 : K) * dirichletLValueNegInt 4 chiThreeModSeven =
      algebraMap (𝓞 K) K (32 - 22 * etaThree) := by
    rw [hL4, map_sub, map_mul, map_ofNat, map_ofNat]; change _ = 32 - 22 * zetaThree; ring
  have hne0 : ∀ (a b : ℤ), a ^ 2 - a * b + b ^ 2 ≠ 0 →
      (a : 𝓞 K) + (b : 𝓞 K) * etaThree ≠ 0 := fun a b hnz h0 ↦ hnz (by
    have hZ := norm_int_cycThree a b; rw [h0, Algebra.norm_zero] at hZ; exact hZ.symm)
  have hr20 : (-4 + 2 * etaThree : 𝓞 K) ≠ 0 := by simpa using hne0 (-4) 2 (by norm_num)
  have hr40 : (32 - 22 * etaThree : 𝓞 K) ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using hne0 32 (-22) (by norm_num)
  refine ⟨hq₂, hq₇₉, hq₇₉', hq₂0, hq₇₉0, hq₇₉'0,
    inertiaDeg_of_absNorm_prime_pow hq₂ Nat.prime_two h2_mem (by rw [hN2]; decide), hf₇₉, hf₇₉',
    h₂, h₇₉, h₇₉', ?_, ?_, ?_⟩
  · rw [padicValLValueDvr_valuationInteger_of_mul_eq v₂ chiThreeModSeven h₂
      (not_mem_prime_of_bezout hq₂ 7 h2_mem (a := 1) (b := -3) (by norm_num)) hr20 hrel2,
      multiplicity_prime_span_eq_one_of_mul hq₂ hq₂0 rfl (c := -2 + etaThree)
        (by ring : (-4 + 2 * etaThree : 𝓞 K) = 2 * (-2 + etaThree)) hr20
        (not_mem_prime_of_bezout hq₂ _ h2_mem (a := -3 - etaThree) (b := -3) (Subtype.ext (by
          change ((-3 - zetaThree) * (-2 + zetaThree) + (-3) * 2 : K) = 1
          linear_combination -zetaThree_sq_add_add_one)))]; rfl
  · rw [padicValLValueDvr_valuationInteger_of_mul_eq v₇₉ chiThreeModSeven h₇₉ (h7not79 hq₇₉ h79_mem)
      hr40 hrel4, multiplicity_prime_span_eq_one_of_mul hq₇₉ hq₇₉0 rfl (c := 2 - 4 * etaThree)
      (Subtype.ext (by
        change (32 - 22 * zetaThree : K) = (10 + 3 * zetaThree) * (2 - 4 * zetaThree)
        linear_combination 12 * zetaThree_sq_add_add_one)) hr40
      (not_mem_prime_of_bezout hq₇₉ _ h79_mem (a := -31 * (6 + 4 * etaThree)) (b := 11)
        (Subtype.ext (by
          change (-31 * (6 + 4 * zetaThree) * (2 - 4 * zetaThree) + 11 * 79 : K) = 1
          linear_combination 31 * 16 * zetaThree_sq_add_add_one)))]; rfl
  · rw [padicValLValueDvr_valuationInteger_of_mul_eq v₇₉' chiThreeModSeven h₇₉'
      (h7not79 hq₇₉' h79_mem') hr40 hrel4, multiplicity_eq_zero_of_not_dvd (by
        rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]; intro hm
        exact not_mem_prime_of_bezout hq₇₉' 21 h79_mem' (a := -15) (b := 4) (by norm_num) (by
          rw [show (21 : 𝓞 K) = 3 * (32 - 22 * etaThree) - 22 * (7 - 3 * etaThree) + 79 by ring]
          exact q₇₉'.add_mem (q₇₉'.sub_mem (q₇₉'.mul_mem_left 3 hm)
            (q₇₉'.mul_mem_left 22 (Ideal.mem_span_singleton_self _))) h79_mem'))]; rfl

/-- **Closed $0$-binder order-$3$ complete $f = 2$ DVR Klingen--Eisenstein realization
($\mathcal{O}' = \mathbb{Z}_2[\zeta_3]$, $k = 2$, inert $\ell = 2$)**: over `EisensteinPadicTwo`
(complete DVR of residue degree $f = 2$ over $\mathbb{Z}_2$ with uniformizer $2$), $\chi_{3, 2}
\pmod 7$ satisfies `DvrTwoRankRealization` at depth $1$ ($\mathrm{length}_{\mathcal{O}'} \ge 1$,
$\mathrm{length}_{\mathbb{Z}_2} \ge 2$). -/
theorem chiThreeModSeven_eisensteinPadicTwo_klingen_congruence_realization :
    let E := FractionRing EisensteinPadicTwo
    let ωE : E := algebraMap EisensteinPadicTwo E QuadraticAlgebra.omega
    have hωE : ωE ^ 2 + ωE + 1 = 0 := by
      simpa only [ωE, map_add, map_pow, map_one, map_zero] using
        congrArg (algebraMap EisensteinPadicTwo E) eisensteinPadicTwo_omega_spec.1
    let χ : DirichletCharacter E 7 := chiThreeModSevenGen ωE hωE
    IsDiscreteValuationRing EisensteinPadicTwo ∧
      IsAdicComplete (maximalIdeal EisensteinPadicTwo) EisensteinPadicTwo ∧
      Module.finrank (ResidueField ℤ_[2]) (ResidueField EisensteinPadicTwo) = 2 ∧
      orderOf χ = 3 ∧
      ∃ hint : dirichletLValueNegInt 2 χ ∈ Set.range (algebraMap EisensteinPadicTwo E),
        DvrTwoRankRealization (ℓ := 2) 2 1 χ hint (2 : EisensteinPadicTwo) := by
  intro E ωE hωE χ; have : CharZero E := IsFractionRing.charZero EisensteinPadicTwo
  have hord : orderOf χ = 3 := orderOf_chiThreeModSevenGen ωE hωE
  have hχO : ∀ a, χ a ∈ Set.range (algebraMap EisensteinPadicTwo E) := fun a ↦ by
    have hm1 : (-1 - ωE) ∈ Set.range (algebraMap EisensteinPadicTwo E) :=
      ⟨-1 - QuadraticAlgebra.omega, by simp [ωE]⟩
    fin_cases a <;> first | exact ⟨(0 : EisensteinPadicTwo), map_zero _⟩ |
      exact ⟨(1 : EisensteinPadicTwo), map_one _⟩ | exact ⟨QuadraticAlgebra.omega, rfl⟩ | exact hm1
  have hint := carlitz_kummer_dirichletLValueNegInt_mem_dvr (ℓ := 2) (k := 2) (by decide)
    (by decide) χ hχO (Or.inl fun h ↦ by rw [h, orderOf_one] at hord; norm_num at hord)
  have hLval : padicValLValueDvr EisensteinPadicTwo 2 χ hint = 1 := by
    have h7u : IsUnit (7 : EisensteinPadicTwo) := (eisensteinPadicTwo_isUnit_iff _).mpr
      fun ⟨h7, _⟩ ↦ ((PadicInt.norm_lt_one_iff_dvd _).mpr (by exact h7 : ((2 : ℕ) : ℤ_[2]) ∣ 7)).ne
        (PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_iff.mpr (by decide)))
    have hfac_u : IsUnit (-2 + QuadraticAlgebra.omega : EisensteinPadicTwo) :=
      (eisensteinPadicTwo_isUnit_iff _).mpr fun ⟨_, h1⟩ ↦ by
        change ((2 : ℕ) : ℤ_[2]) ∣ (-0 + 1 : ℤ_[2]) at h1; rw [neg_zero, zero_add] at h1
        exact ((PadicInt.norm_lt_one_iff_dvd 1).mpr h1).ne (by simp)
    have hadd := congrArg (addVal EisensteinPadicTwo) (IsFractionRing.injective EisensteinPadicTwo E
      (by rw [map_mul, map_ofNat, algebraMap_padicLValueIntDvr,
            (dirichletLValueNegInt_chiThreeModSevenGen_values ωE hωE).1, map_mul, map_add, map_neg,
            map_ofNat]; change (7 : E) * ((-4 / 7 : E) + (2 / 7 : E) * ωE) = 2 * (-2 + ωE); ring) :
        (7 : EisensteinPadicTwo) * padicLValueIntDvr EisensteinPadicTwo 2 χ hint =
          (2 : EisensteinPadicTwo) * (-2 + QuadraticAlgebra.omega))
    rwa [addVal_mul, addVal_mul, addVal_eq_zero_iff.mpr h7u, zero_add,
      addVal_eq_zero_iff.mpr hfac_u, add_zero, show addVal EisensteinPadicTwo
        (2 : EisensteinPadicTwo) = 1 by
        simpa [pow_one] using eisensteinPadicTwo_two_irreducible.addVal_pow 1] at hadd
  exact ⟨inferInstance, inferInstance, eisensteinPadicTwo_residueDeg, hord, hint,
    dvrTwoRankRealization_of_dvr (ℓ := 2) hint eisensteinPadicTwo_two_irreducible le_rfl hLval⟩

end PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence
