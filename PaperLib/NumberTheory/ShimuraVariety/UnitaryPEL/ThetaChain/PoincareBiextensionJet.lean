/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVarieties.PelThetaMatrix
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.BargmannGramDet
public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.TorusThetaIdentity
public import PaperLib.RingTheory.DividedPowerAlgebra.Basis
public import PaperLib.RingTheory.DividedPowerAlgebra.Filtration
public import PaperLib.RingTheory.Ideal.DividedPowers.Envelope
public import PaperLib.RingTheory.Ideal.DividedPowers.Nilpotent
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Divided-Power Jet Rings, Poincaré Biextension Integrality, and Bargmann–Fock Norms

Formalization (standard Lean axioms) of: (1) `DpJetRing` and all-prime biextension integrality;
(2) origin determinant jets, height-2 Cartier odd-Legendre bounds, and Frobenius-orbit LP duality;
(3) Bargmann–Fock norms, adjoint/reproducing identities on `exp(⟨Z_L, Z_R⟩)`, and Stirling bounds;
(4) ground realizations and sharpness (`p = 5` CM sigma, height-1 ordinary, meromorphic pole).
-/
public section
open Finset
namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.ThetaChain
/-! ### Section 1A. Truncated Multivariate Divided-Power Jet Rings -/
section DpJetRingSection
open DividedPowerAlgebra (dp dpMonomial augmentationIdeal homogeneousBasis dp_mul dp_zero
  mem_augmentationIdeal dpMonomial_mem_homogeneousSubmodule coe_homogeneousBasis_apply dpFiltration
  homogeneousSubmodule_le_dpFiltration dpFiltration_one dpFiltration_antitone dpFiltration_mul_le
  dpow_mem_dpFiltration isSubDPIdeal_dpFiltration)
/-- Bounded-degree multi-indices `{ν : I → ℕ // ∑ i, ν i ≤ n}` indexing `DpJetRing R I n`. -/
abbrev DpJetIdx (I : Type*) [Fintype I] (n : ℕ) : Type _ := {ν : I → ℕ // ∑ i : I, ν i ≤ n}
/-- Truncated multivariate divided-power jet algebra `DpJetRing R I n` of total degree `≤ n`. -/
@[expose] def DpJetRing (R : Type*) [CommRing R] (I : Type*) (n : ℕ) : Type _ :=
  DividedPowerAlgebra R (I → R) ⧸ dpFiltration R (I → R) (n + 1)
namespace DpJetRing
/-- Commutative ring structure on `DpJetRing R I n`. -/
noncomputable instance instCommRing {R : Type*} [CommRing R] {I : Type*} {n : ℕ} :
    CommRing (DpJetRing R I n) := Ideal.Quotient.commRing (dpFiltration R (I → R) (n + 1))
/-- Canonical `R`-algebra structure on `DpJetRing R I n`. -/
noncomputable instance instAlgebra {R : Type*} [CommRing R] {I : Type*} {n : ℕ} :
    Algebra R (DpJetRing R I n) := Ideal.Quotient.algebra R
/-- Quotient projection `DividedPowerAlgebra R (I → R) →ₐ[R] DpJetRing R I n`. -/
@[expose] noncomputable def mk (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    DividedPowerAlgebra R (I → R) →ₐ[R] DpJetRing R I n :=
  Ideal.Quotient.mkₐ R (dpFiltration R (I → R) (n + 1))
/-- Basis element `b ν` of `DpJetRing R I n`, represented by `∏ i, dp R (ν i) (Pi.single i 1)`. -/
@[expose] noncomputable def basis {R I : Type*} [CommRing R] {n : ℕ} [Fintype I] [DecidableEq I]
    (ν : DpJetIdx I n) : DpJetRing R I n := mk R I n (∏ i : I, dp R (ν.1 i) (Pi.single i (1 : R)))
theorem mk_surjective (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    Function.Surjective (mk R I n).toRingHom := Ideal.Quotient.mk_surjective
theorem ker_mk (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    RingHom.ker (mk R I n).toRingHom = dpFiltration R (I → R) (n + 1) := Ideal.mk_ker
private theorem dpMonomial_eq_prod_dp {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (k : I →₀ ℕ) : dpMonomial (Pi.basisFun R I) k = ∏ i : I, dp R (k i) (Pi.single i (1 : R)) := by
  rw [DividedPowerAlgebra.dpMonomial_def, Finsupp.prod]; simp only [Pi.basisFun_apply]
  exact prod_subset (subset_univ _) fun _ _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, dp_zero]
private theorem prod_dp_mem_filt {R I : Type*} [CommRing R] {n : ℕ} [Fintype I] [DecidableEq I]
    (μ : I → ℕ) (hgt : n < ∑ i : I, μ i) :
    (∏ i : I, dp R (μ i) (Pi.single i (1 : R))) ∈ dpFiltration R (I → R) (n + 1) := by
  let k := Finsupp.equivFunOnFinite.symm μ
  have hd : k.degree = ∑ i : I, μ i := Finsupp.sum_fintype k (fun _ m ↦ m) (fun _ ↦ rfl)
  exact (dpMonomial_eq_prod_dp (R := R) k) ▸
    homogeneousSubmodule_le_dpFiltration (by omega) (dpMonomial_mem_homogeneousSubmodule _ k)
private theorem prod_dp_mul_eq {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (μ μ' : I → ℕ) : (∏ i : I, dp R (μ i) (Pi.single i (1 : R))) *
      (∏ i : I, dp R (μ' i) (Pi.single i (1 : R))) = (∏ i : I, ((μ i + μ' i).choose (μ i) : R)) •
        (∏ i : I, dp R (μ i + μ' i) (Pi.single i (1 : R))) := by
  rw [← prod_mul_distrib, Algebra.smul_def, map_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ by rw [dp_mul, nsmul_eq_mul, map_natCast]
theorem basis_mul_of_le {R I : Type*} [CommRing R] {n : ℕ} [Fintype I] [DecidableEq I]
    (ν ν' : DpJetIdx I n) (hle : ∑ i : I, (ν.1 i + ν'.1 i) ≤ n) :
    (basis ν : DpJetRing R I n) * basis ν' =
      (∏ i : I, ((ν.1 i + ν'.1 i).choose (ν.1 i) : R)) • basis ⟨fun i ↦ ν.1 i + ν'.1 i, hle⟩ := by
  rw [basis, basis, basis, ← map_mul, prod_dp_mul_eq, AlgHom.map_smul_of_tower]
theorem basis_mul_of_gt {R I : Type*} [CommRing R] {n : ℕ} [Fintype I] [DecidableEq I]
    (ν ν' : DpJetIdx I n) (hgt : n < ∑ i : I, (ν.1 i + ν'.1 i)) :
    (basis ν : DpJetRing R I n) * basis ν' = 0 := by
  rw [basis, basis, ← map_mul, prod_dp_mul_eq, AlgHom.map_smul_of_tower,
    show mk R I n (∏ i : I, dp R (ν.1 i + ν'.1 i) (Pi.single i (1 : R))) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (prod_dp_mem_filt _ hgt), smul_zero]
/-- Canonical augmentation ring homomorphism `π : DpJetRing R I n →+* R`. -/
@[expose] noncomputable def augment (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    DpJetRing R I n →+* R := Ideal.Quotient.lift (dpFiltration R (I → R) (n + 1))
  (DividedPowerAlgebra.augmentation R (I → R)).toRingHom fun _ hz ↦ mem_augmentationIdeal.mp
    (dpFiltration_one R (I → R) ▸ dpFiltration_antitone R (I → R)
      (Nat.succ_le_succ (Nat.zero_le n)) hz)
theorem ker_augment_eq_map_augmentationIdeal (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    RingHom.ker (augment R I n) = Ideal.map (mk R I n).toRingHom (augmentationIdeal R (I → R)) := by
  ext x; obtain ⟨z, rfl⟩ := mk_surjective R I n x
  rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _ (mk_surjective R I n)]
  exact ⟨fun hx ↦ ⟨z, mem_augmentationIdeal.mpr
    ((Ideal.Quotient.lift_mk _ _ _).symm.trans hx), rfl⟩, fun ⟨_, hy, hyz⟩ ↦
      hyz ▸ (Ideal.Quotient.lift_mk _ _ _).trans (mem_augmentationIdeal.mp hy)⟩
/-- Genuine divided-power structure on `ker (DpJetRing.augment R I n)`. -/
@[expose] noncomputable def dividedPowers (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    DividedPowers (RingHom.ker (augment R I n)) :=
  DividedPowers.Quotient.OfSurjective.dividedPowers (DividedPowerAlgebra.dividedPowers R (I → R))
    (mk_surjective R I n) (ker_augment_eq_map_augmentationIdeal R I n) (by
      rw [ker_mk, inf_eq_left.mpr (dpFiltration_one R (I → R) ▸
        dpFiltration_antitone R (I → R) (Nat.succ_le_succ (Nat.zero_le n)))]
      exact isSubDPIdeal_dpFiltration (Nat.succ_ne_zero n))
theorem filtration_succ_eq_bot (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    PaperLib.DividedPowers.filtration (dividedPowers R I n) (n + 1) = ⊥ := by
  have hle : PaperLib.DividedPowers.filtration (DividedPowerAlgebra.dividedPowers R (I → R))
      (n + 1) ≤ dpFiltration R (I → R) (n + 1) := by
    rw [PaperLib.DividedPowers.filtration_def, Ideal.span_le]; rintro _ ⟨l, hl, hsum, rfl⟩
    refine dpFiltration_antitone R (I → R) hsum ?_; clear hsum; induction l with
    | nil => simp
    | cons nx tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact dpFiltration_mul_le R (I → R) _ _ (Ideal.mul_mem_mul (by
        simpa only [mul_one] using dpow_mem_dpFiltration one_ne_zero nx.1
          (dpFiltration_one R (I → R) ▸ hl nx List.mem_cons_self))
        (ih fun ny hy ↦ hl ny (List.mem_cons_of_mem _ hy)))
  rw [dividedPowers, ← PaperLib.DividedPowers.IsDPMorphism.map_filtration_eq
      (DividedPowers.Quotient.OfSurjective.isDPMorphism _ (mk_surjective R I n)
        (ker_augment_eq_map_augmentationIdeal R I n) _) (mk_surjective R I n)
      (ker_augment_eq_map_augmentationIdeal R I n) (n + 1), eq_bot_iff, Ideal.map_le_iff_le_comap]
  exact fun _ hx ↦ Ideal.mem_bot.mpr (by rw [← RingHom.mem_ker, ker_mk]; exact hle hx)
theorem isNilpotent_dividedPowers (R : Type*) [CommRing R] (I : Type*) (n : ℕ) :
    PaperLib.DividedPowers.IsNilpotent (dividedPowers R I n) :=
  ⟨⟨n + 1, Nat.succ_ne_zero n, filtration_succ_eq_bot R I n⟩⟩
theorem exists_dpow_pow_eq_zero_of_mem_ker {R I : Type*} [CommRing R] {n p : ℕ} (hp : p.Prime)
    (hp_nil : IsNilpotent (p : DpJetRing R I n)) {x : DpJetRing R I n}
    (hx : x ∈ RingHom.ker (augment R I n)) : ∃ k : ℕ, (dividedPowers R I n).dpow (p ^ k) x = 0 :=
  (PaperLib.DividedPowers.isDPNilpotentElem_iff_exists_dpow_pow_eq_zero
      (dividedPowers R I n) hp hp_nil hx).mp
    ((PaperLib.DividedPowers.isDPNilpotentElem_iff _).mpr ⟨hx, n + 1, Nat.succ_ne_zero n,
      fun _ hm ↦ by
        have h := PaperLib.DividedPowers.dpow_mem_filtration (dividedPowers R I n) hm hx
        rwa [filtration_succ_eq_bot, Ideal.mem_bot] at h⟩)
theorem basis_span_top {R I : Type*} [CommRing R] {n : ℕ} [Fintype I] [DecidableEq I] :
    Submodule.span R (Set.range (basis (R := R) (I := I) (n := n))) = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨z, rfl⟩ := mk_surjective R I n x
  let B := DividedPowerAlgebra.basis (Pi.basisFun R I)
  rw [show z = ∑ k ∈ (B.repr z).support, B.repr z k • B k by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr z).symm,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, DividedPowerAlgebra.basis_apply, dpMonomial_eq_prod_dp]
  refine Submodule.smul_mem _ _ ?_; by_cases hle : ∑ i : I, k i ≤ n
  · exact Submodule.subset_span ⟨⟨fun i ↦ k i, hle⟩, rfl⟩
  · rw [show mk R I n (∏ i : I, dp R (k i) (Pi.single i (1 : R))) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (prod_dp_mem_filt _ (not_le.mp hle))]
    exact Submodule.zero_mem _
theorem basis_linearIndependent {R I : Type*} [CommRing R] {n : ℕ} [Fintype I] [DecidableEq I] :
    LinearIndependent R (basis (R := R) (I := I) (n := n)) := by
  classical
  let B := DividedPowerAlgebra.basis (Pi.basisFun R I)
  let e : DpJetIdx I n → (I →₀ ℕ) := fun μ ↦ Finsupp.equivFunOnFinite.symm μ.1
  have hker : ∀ μ : DpJetIdx I n, ∀ z ∈ dpFiltration R (I → R) (n + 1), B.repr z (e μ) = 0 := by
    intro μ; change (dpFiltration R (I → R) (n + 1)).restrictScalars R ≤
      LinearMap.ker ((Finsupp.lapply (R := R) (e μ)).comp B.repr.toLinearMap)
    rw [DividedPowerAlgebra.toSubmodule_dpFiltration]
    refine iSup₂_le fun d hd x hx ↦ ?_; let hb := homogeneousBasis (Pi.basisFun R I) d
    have hsum : x = ∑ k ∈ (hb.repr ⟨x, hx⟩).support, hb.repr ⟨x, hx⟩ k • B k.1 := by
      simpa [hb, B, Finsupp.linearCombination_apply, Finsupp.sum, coe_homogeneousBasis_apply,
        DividedPowerAlgebra.basis_apply] using
        congrArg Subtype.val (hb.linearCombination_repr ⟨x, hx⟩).symm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsum, map_sum,
      map_sum]; refine sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, map_smul, B.repr_self, Finsupp.lapply_apply, smul_eq_mul, Finsupp.single_apply,
      ite_eq_right (fun h ↦ by
        have h1 : (e μ).degree = ∑ i, μ.1 i := Finsupp.sum_fintype (e μ) (fun _ m ↦ m) (fun _ ↦ rfl)
        have hk := k.2; have hμ := μ.2; rw [h] at hk; omega), mul_zero]
  intro g₁ g₂ h12; apply sub_eq_zero.mp; set g := g₁ - g₂; ext ν; change g ν = 0
  let z : DividedPowerAlgebra R (I → R) := ∑ μ ∈ g.support, g μ • B (e μ)
  have hz : mk R I n z = 0 := by
    have hg : ∑ μ ∈ g.support, g μ • (basis μ : DpJetRing R I n) = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        (show Finsupp.linearCombination R (basis (R := R) (I := I) (n := n)) g = 0 by
          rw [map_sub, h12, sub_self])
    rw [← hg]; simp only [z, map_sum, AlgHom.map_smul_of_tower]
    exact sum_congr rfl fun _ _ ↦ congrArg _ (by
      rw [DividedPowerAlgebra.basis_apply, dpMonomial_eq_prod_dp]; rfl)
  have h0 : Finsupp.lapply (R := R) (e ν) (B.repr z) = 0 :=
    hker ν z (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  simp only [z, map_sum, map_smul, B.repr_self, Finsupp.lapply_apply, smul_eq_mul,
    Finsupp.single_apply] at h0
  rw [sum_eq_single ν (fun μ _ hμ ↦ by
      rw [ite_eq_right fun h ↦ hμ (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)),
        mul_zero]) (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h]),
    ite_eq_left rfl, mul_one] at h0; exact h0
/-- Canonical `R`-module basis of `DpJetRing R I n` indexed by `DpJetIdx I n`. -/
@[expose] noncomputable def moduleBasis (R : Type*) [CommRing R] (I : Type*) [Fintype I]
    [DecidableEq I] (n : ℕ) : Module.Basis (DpJetIdx I n) R (DpJetRing R I n) :=
  Module.Basis.mk basis_linearIndependent basis_span_top.ge
end DpJetRing
end DpJetRingSection
/-! ### Section 1B. Multivariate Formal Exponential and All-Prime Biextension Integrality -/
section BiextensionIntegrality
open MvPowerSeries (coeff constantCoeff expand rename truncTotal X monomial coeff_map coeff_monomial
  coeff_mul coeff_expand_smul coeff_expand_of_not_dvd constantCoeff_map constantCoeff_expand
  constantCoeff_smul coeff_zero_eq_constantCoeff_apply monomial_mul_monomial monomial_pow X_def
  rename_map rename_X coeff_truncTotal coeff_truncTotal_eq_zero)
open PowerSeries (HasSubst subst coeff_exp coeff_mk coeff_C_mul coeff_X coeff_X_pow
  coeff_expand_mul coeff_one coeff_rescale)
/-- Multivariate formal exponential `mvExp h = PowerSeries.subst h (PowerSeries.exp K)`. -/
@[expose] noncomputable def mvExp {σ K : Type*} [CommRing K] [Algebra ℚ K]
    (h : MvPowerSeries σ K) : MvPowerSeries σ K := subst h (PowerSeries.exp K)
private theorem finsupp_eq_zero_of_deg0 {σ : Type*} {m : σ →₀ ℕ} (hm : m.degree = 0) : m = 0 :=
  Finsupp.ext fun _ ↦ by_contra fun hi ↦ Nat.lt_irrefl 0 <| hm ▸
    (Nat.pos_of_ne_zero hi).trans_le (single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi))
private theorem finsupp_dvd_or_not {σ : Type*} (k : ℕ) (d : σ →₀ ℕ) :
    (∃ q : σ →₀ ℕ, k • q = d) ∨ ∃ i : σ, ¬ k ∣ d i := by
  classical
  by_cases h : ∀ i : σ, k ∣ d i
  · exact .inl ⟨d.mapRange (· / k) (Nat.zero_div _), Finsupp.ext fun i ↦ Nat.mul_div_cancel' (h i)⟩
  · exact .inr (not_forall.mp h)
@[simp] theorem constantCoeff_mvExp {σ K : Type*} [CommRing K] [Algebra ℚ K]
    {h : MvPowerSeries σ K} (h0 : constantCoeff h = 0) : constantCoeff (mvExp h) = 1 := by
  rw [mvExp, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
    PowerSeries.constantCoeff_exp, map_one]
theorem mvExp_add {σ K : Type*} [CommRing K] [Algebra ℚ K] {h₁ h₂ : MvPowerSeries σ K}
    (h₁0 : constantCoeff h₁ = 0) (h₂0 : constantCoeff h₂ = 0) :
    mvExp (h₁ + h₂) = mvExp h₁ * mvExp h₂ := by
  have huniv : mvExp (X (0 : Fin 2) + X (1 : Fin 2) : MvPowerSeries (Fin 2) K) =
      mvExp (X (0 : Fin 2)) * mvExp (X (1 : Fin 2)) := by
    ext e; rw [mvExp, mvExp, mvExp, PowerSeries.coeff_subst_X_zero_add_X_one,
      PowerSeries.coeff_subst_X_zero_subst_mul_X_one, coeff_exp, coeff_exp, coeff_exp,
      ← map_natCast (algebraMap ℚ K), ← map_mul, ← map_mul]; congr 1
    have hc : ((e 0).factorial : ℚ) * ((e 1).factorial : ℚ) * ((e 0 + e 1).choose (e 0) : ℚ) =
        ((e 0 + e 1).factorial : ℚ) := by
      have hn := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1))
      rw [Nat.add_sub_cancel_left] at hn; exact_mod_cast (by linarith : _ = (e 0 + e 1).factorial)
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith
  have hf : MvPowerSeries.HasSubst (Fin.cases h₁ fun _ ↦ h₂ : Fin 2 → MvPowerSeries σ K) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> assumption
  have hs := congrArg (MvPowerSeries.substAlgHom hf) huniv
  simp only [map_mul, MvPowerSeries.coe_substAlgHom, mvExp, subst] at hs
  rwa [MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero (by simp)).const hf,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X _).const hf,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X _).const hf,
    MvPowerSeries.subst_add hf, MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf] at hs
theorem exists_p_mul_eq_p_pow_div_factorial {𝒪_v K : Type*} [CommRing 𝒪_v] [CommRing K]
    [Algebra ℚ K] (ι : 𝒪_v →+* K) {p : ℕ} (hp : p.Prime)
    (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : 𝒪_v)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ a : 𝒪_v, ι ((p : 𝒪_v) * a) = algebraMap ℚ K ((p : ℚ) ^ k / (k.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩; set v := multiplicity p k.factorial
  have hlt : v < k := multiplicity_factorial_lt_of_ne_zero p (by omega)
  let m := k.factorial / p ^ v
  have hm : p ^ v * m = k.factorial := Nat.mul_div_cancel' (pow_multiplicity_dvd p k.factorial)
  have hnd : ¬ p ∣ m := fun hpm ↦ absurd ((Nat.finiteMultiplicity_iff.mpr
    ⟨hp.ne_one, Nat.factorial_pos k⟩).pow_dvd_iff_le_multiplicity.mp
      (by rw [← hm, pow_succ]; exact mul_dvd_mul_left _ hpm)) (Nat.not_succ_le_self v)
  obtain ⟨u, hu⟩ := hunit m hnd; refine ⟨(p : 𝒪_v) ^ (k - v - 1) * (u⁻¹ : 𝒪_vˣ), ?_⟩
  have hmn : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦
    Nat.factorial_ne_zero k (by rw [← hm, h0, mul_zero])
  have hq : ((p : ℚ) ^ k / (k.factorial : ℚ)) * (m : ℚ) = (p : ℚ) ^ (k - v) := by
    rw [show (k.factorial : ℚ) = (p : ℚ) ^ v * (m : ℚ) by exact_mod_cast hm.symm,
      show (p : ℚ) ^ k = (p : ℚ) ^ (k - v) * (p : ℚ) ^ v by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]]
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hmn]
  exact ((hunit m hnd).map ι).mul_right_cancel (by
    rw [← hu, map_mul, map_mul, map_pow, map_natCast, mul_assoc, mul_assoc,
      show ι (u⁻¹ : 𝒪_vˣ) * ι (u : 𝒪_vˣ) = 1 by rw [← map_mul, Units.inv_mul, map_one], mul_one,
      ← pow_succ', show k - v - 1 + 1 = k - v by omega, hu, map_natCast,
      ← map_natCast (algebraMap ℚ K) m, ← map_mul, hq, map_pow, map_natCast])
private theorem mvExp_p_mul_integral {σ 𝒪_v K : Type*} [CommRing 𝒪_v] [CommRing K] [Algebra ℚ K]
    (ι : 𝒪_v →+* K) {p : ℕ} (hp : p.Prime) (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : 𝒪_v))
    {u : MvPowerSeries σ 𝒪_v} (hu0 : constantCoeff u = 0) :
    ∃ W : MvPowerSeries σ 𝒪_v, constantCoeff W = 0 ∧
      mvExp ((p : K) • MvPowerSeries.map ι u) = 1 + (p : K) • MvPowerSeries.map ι W := by
  choose a ha using fun k : ℕ ↦ exists_p_mul_eq_p_pow_div_factorial ι hp hunit (Nat.succ_pos k)
  let W0 : PowerSeries 𝒪_v := PowerSeries.mk fun k ↦ match k with | 0 => 0 | k + 1 => a k
  have h1d : PowerSeries.rescale (p : K) (PowerSeries.exp K) =
      1 + PowerSeries.C (p : K) * PowerSeries.map ι W0 := by
    ext k; rw [coeff_rescale, coeff_exp, map_add, coeff_C_mul, PowerSeries.coeff_map]
    rcases k with _ | k
    · simp [W0]
    · rw [coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_add, coeff_mk, ← map_natCast ι p,
        ← map_mul, ha k, show ((p : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) =
          (p : ℚ) ^ (k + 1) * (1 / ((k + 1).factorial : ℚ)) by ring]
      simp only [map_mul, map_pow, map_natCast]
  have hu := HasSubst.of_constantCoeff_zero hu0
  have huK : HasSubst (MvPowerSeries.map ι u) := HasSubst.of_constantCoeff_zero (by simp [hu0])
  refine ⟨subst u W0, by simp [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu0, W0], ?_⟩
  rw [mvExp, show (p : K) • MvPowerSeries.map ι u =
      subst (MvPowerSeries.map ι u) ((p : K) • (PowerSeries.X : PowerSeries K)) by
        rw [PowerSeries.subst_smul huK, PowerSeries.subst_X huK],
    ← PowerSeries.subst_comp_subst_apply (HasSubst.smul_X' (p : K)) huK,
    ← PowerSeries.rescale_eq_subst, h1d, PowerSeries.subst_add huK, PowerSeries.subst_mul huK,
    PowerSeries.subst_C, ← PowerSeries.map_subst hu W0, ← PowerSeries.coe_substAlgHom huK, map_one,
    Algebra.smul_def]; rfl
private theorem pow_prime_mod_p_coeff {σ 𝒪_v : Type*} [CommRing 𝒪_v] {p : ℕ} (hp : p.Prime)
    (σ_frob : 𝒪_v →+* 𝒪_v) (hσ : ∀ a : 𝒪_v, σ_frob a - a ^ p ∈ Ideal.span {(p : 𝒪_v)})
    (F : MvPolynomial σ 𝒪_v) (m : σ →₀ ℕ) :
    coeff m (expand p hp.ne_zero (MvPowerSeries.map σ_frob (F : MvPowerSeries σ 𝒪_v))) -
      coeff m ((F : MvPowerSeries σ 𝒪_v) ^ p) ∈ Ideal.span {(p : 𝒪_v)} := by
  let I := Ideal.span {(p : 𝒪_v)}; let q := Ideal.Quotient.mk I
  have hp0 : (p : MvPowerSeries σ (𝒪_v ⧸ I)) = 0 := by
    rw [← map_natCast MvPowerSeries.C p, ← map_natCast q p,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
  have hadd : ∀ x y : MvPowerSeries σ (𝒪_v ⧸ I), (x + y) ^ p = x ^ p + y ^ p := fun x y ↦ by
    rw [add_pow, sum_range_succ, ← Nat.sub_add_cancel hp.one_le, sum_range_succ',
      Nat.sub_add_cancel hp.one_le, sum_eq_zero fun k hk ↦ by
        obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero k)
          (by have := mem_range.mp hk; omega)
        rw [hc, Nat.cast_mul, hp0, zero_mul, mul_zero]]; simp [add_comm]
  have hq : MvPowerSeries.map q (expand p hp.ne_zero
      (MvPowerSeries.map σ_frob (F : MvPowerSeries σ 𝒪_v))) =
      MvPowerSeries.map q ((F : MvPowerSeries σ 𝒪_v) ^ p) := by
    induction F using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.coe_C, MvPowerSeries.map_C, MvPowerSeries.expand_C, ← map_pow]
      exact congrArg MvPowerSeries.C (sub_eq_zero.mp
        (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hσ a)))
    | add _ _ ihP ihQ => simp [ihP, ihQ, hadd]
    | mul_X _ _ ihP => simp [ihP, mul_pow]
  have hc := congrArg (coeff m) hq; rw [coeff_map, coeff_map] at hc
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hc, sub_self])
/-- Fiber-degree-0 rigidification: vanishing along both coordinate axes `T_L = 0`, `T_R = 0`. -/
@[expose] def IsFiberDegZeroRigidified {K : Type*} [Semiring K] (h : MvPowerSeries Bool K) : Prop :=
  ∀ m : Bool →₀ ℕ, (m false = 0 ∨ m true = 0) → coeff m h = 0
/-- Bivariate symmetry `h(T_L, T_R) = h(T_R, T_L)` under swapping `false ↔ true`. -/
@[expose] def IsBivariateSymmetric {K : Type*} [CommRing K] (h : MvPowerSeries Bool K) : Prop :=
  rename Bool.not h = h
private theorem coeff_rename_not {K : Type*} [CommRing K] (f : MvPowerSeries Bool K)
    (u : Bool →₀ ℕ) : coeff u (rename Bool.not f) = coeff (Finsupp.mapDomain Bool.not u) f := by
  let e : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have h := MvPowerSeries.coeff_embDomain_rename e.toEmbedding f (Finsupp.mapDomain Bool.not u)
  rwa [show Finsupp.embDomain e.toEmbedding (Finsupp.mapDomain Bool.not u) = u by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    exact (Finsupp.mapDomain_congr fun b _ ↦ Bool.not_not b).trans Finsupp.mapDomain_id] at h
private theorem coeff_mul_trunc_eq {σ K : Type*} [CommRing K] [Finite σ]
    (f g : MvPowerSeries σ K) (d : ℕ) (m : σ →₀ ℕ) (hm : m.degree = d) (hg0 : constantCoeff g = 0) :
    coeff m (f * g) = coeff m ((truncTotal d f : MvPowerSeries σ K) * g) := by
  classical
  rw [coeff_mul, coeff_mul]; refine sum_congr rfl fun ab hab ↦ ?_
  have hd : ab.1.degree + ab.2.degree = d := by rw [← map_add, mem_antidiagonal.mp hab, hm]
  rcases eq_or_ne ab.2.degree 0 with h2 | h2
  · rw [finsupp_eq_zero_of_deg0 h2, coeff_zero_eq_constantCoeff_apply, hg0, mul_zero, mul_zero]
  · rw [MvPolynomial.coeff_coe, coeff_truncTotal f (by omega)]
private theorem coeff_pow_split_top {σ K : Type*} [CommRing K] [Finite σ] (k : ℕ)
    (F : MvPowerSeries σ K) (hF0 : constantCoeff F = 1) {d : ℕ} (hd : 1 ≤ d) (m : σ →₀ ℕ)
    (hm : m.degree = d) :
    coeff m (F ^ k) = coeff m ((truncTotal d F : MvPowerSeries σ K) ^ k) + (k : K) * coeff m F := by
  classical
  set P : MvPowerSeries σ K := (truncTotal d F : MvPowerSeries σ K)
  have hP0 : constantCoeff P = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      coeff_truncTotal F (by simp; omega), coeff_zero_eq_constantCoeff_apply, hF0]
  induction k with
  | zero => simp
  | succ k ih =>
    have hR : coeff m (F ^ k * (F - P)) = coeff m F := by
      rw [coeff_mul, sum_eq_single (0, m) (fun ab hab hne ↦ by
        have habm := mem_antidiagonal.mp hab
        have hdeg : ab.1.degree + ab.2.degree = d := by rw [← map_add, habm, hm]
        by_cases h1 : ab.1 = 0
        · exact absurd (Prod.ext h1 (by simpa [h1] using habm)) hne
        · have := Nat.pos_of_ne_zero fun h ↦ h1 (finsupp_eq_zero_of_deg0 h)
          rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal F (by omega), sub_self, mul_zero])
        (fun h ↦ absurd (mem_antidiagonal.mpr (zero_add m)) h), coeff_zero_eq_constantCoeff_apply,
        map_pow, hF0, one_pow, one_mul, map_sub, MvPolynomial.coeff_coe,
        coeff_truncTotal_eq_zero F hm.ge, sub_zero]
    have h0 : constantCoeff (P - 1) = 0 := by rw [map_sub, hP0, map_one, sub_self]
    rw [show F ^ (k + 1) = F ^ k + F ^ k * (P - 1) + F ^ k * (F - P) by ring, map_add, map_add,
      ih, hR, coeff_mul_trunc_eq (F ^ k) _ d m hm h0,
      MvPowerSeries.truncTotal_pow_eq_truncTotal_truncTotal_pow,
      ← coeff_mul_trunc_eq (P ^ k) _ d m hm h0, pow_succ,
      show P ^ k * P = P ^ k + P ^ k * (P - 1) by ring, map_add, Nat.cast_succ]; ring
/-- Frobenius-orbit biextension logarithm `h_w = ∑_{m≥0} w(T_L^{p^m}, T_R^{p^m}) / p^m`. -/
@[expose] noncomputable def frobBiextLog {𝒪_v K : Type*} [CommRing 𝒪_v] [CommRing K] [Algebra ℚ K]
    (ι : 𝒪_v →+* K) (p : ℕ) (hp : p ≠ 0) (w : MvPowerSeries Bool 𝒪_v) : MvPowerSeries Bool K :=
  fun d ↦ ∑ m ∈ range (d.degree + 1), algebraMap ℚ K (1 / ((p ^ m : ℕ) : ℚ)) *
    coeff d (expand (p ^ m) (pow_ne_zero m hp) (MvPowerSeries.map ι w))
/-- Leading degree-`p^2` symmetric Honda formal-group cocycle seed. -/
@[expose] noncomputable def hondaSeed (p : ℕ) (R : Type*) [CommRing R] : MvPowerSeries Bool R :=
  X false * X true + ∑ k ∈ Ioo 0 (p ^ 2), (((p ^ 2).choose k / p : ℕ) : R) •
    (X false ^ k * X true ^ (p ^ 2 - k))
section FrobeniusIntegralityTheorems
variable {𝒪_v K : Type*} [CommRing 𝒪_v] [CommRing K] [Algebra ℚ K]
  (ι : 𝒪_v →+* K) (hι : Function.Injective ι) {p : ℕ} (hp : p.Prime)
  (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : 𝒪_v)) (σ_frob : 𝒪_v →+* 𝒪_v) (σK : K →+* K)
  (hcomm : σK.comp ι = ι.comp σ_frob) (hσ : ∀ a : 𝒪_v, σ_frob a - a ^ p ∈ Ideal.span {(p : 𝒪_v)})
include hι hunit hcomm hσ
/-- **All-Prime Multivariate Dwork–Hazewinkel–Mazur–Messing Integrality Theorem**. -/
theorem mvExp_integral_of_frobenius_compat {σ : Type*} [Finite σ] {h : MvPowerSeries σ K}
    (h0 : constantCoeff h = 0) (hfrob : ∃ u : MvPowerSeries σ 𝒪_v,
      expand p hp.ne_zero (MvPowerSeries.map σK h) - (p : K) • h =
        (p : K) • MvPowerSeries.map ι u) :
    ∃ P₀ : MvPowerSeries σ 𝒪_v, MvPowerSeries.map ι P₀ = mvExp h := by
  classical
  obtain ⟨u, hu⟩ := hfrob
  have hcancel : ∀ x : K, algebraMap ℚ K (1 / (p : ℚ)) * ((p : K) * x) = x := fun x ↦ by
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ K) p, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hp.ne_zero), map_one, one_mul]
  have hu0 : constantCoeff u = 0 := hι <| by
    have hc := congrArg constantCoeff hu
    simp only [map_sub, constantCoeff_expand, constantCoeff_map, h0, map_zero, constantCoeff_smul,
      smul_eq_mul, mul_zero, sub_self] at hc; rw [map_zero, ← hcancel (ι _), ← hc, mul_zero]
  obtain ⟨W, hW0, hW⟩ := mvExp_p_mul_integral ι hp hunit hu0
  set F : MvPowerSeries σ K := mvExp h; have hF0 : constantCoeff F = 1 := constantCoeff_mvExp h0
  have hh := HasSubst.of_constantCoeff_zero h0
  have hFrob : expand p hp.ne_zero (MvPowerSeries.map σK F) =
      F ^ p * (1 + (p : K) • MvPowerSeries.map ι W) := by
    rw [← hW, ← show mvExp ((p : K) • h) = F ^ p by
        dsimp only [F, mvExp]; rw [← PowerSeries.subst_pow hh, PowerSeries.exp_pow_eq_rescale_exp,
          PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
            (HasSubst.smul_X' (p : K)) hh, PowerSeries.subst_smul hh, PowerSeries.subst_X hh],
      ← mvExp_add (by simp [h0]) (by simp [hu0]), ← eq_add_of_sub_eq' hu, mvExp,
      PowerSeries.subst, ← MvPowerSeries.expand_subst p hp.ne_zero (HasSubst.of_constantCoeff_zero
        (by simp [h0])).const, ← PowerSeries.subst, ← PowerSeries.map_exp σK,
      ← PowerSeries.map_subst hh]; rfl
  suffices hall : ∀ d, ∀ m : σ →₀ ℕ, m.degree = d → ∃ c : 𝒪_v, ι c = coeff m F by
    choose c hc using fun m : σ →₀ ℕ ↦ hall m.degree m rfl; let P₀ : MvPowerSeries σ 𝒪_v := c
    exact ⟨P₀, MvPowerSeries.ext fun m ↦ (coeff_map ι m P₀).trans (hc m)⟩
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hm; rcases eq_or_ne d 0 with rfl | hd0
    · exact ⟨1, by rw [map_one, finsupp_eq_zero_of_deg0 hm, coeff_zero_eq_constantCoeff_apply, hF0]⟩
    · choose c_lt hc_lt using (fun u : σ →₀ ℕ ↦
        if hu' : u.degree < d then let ⟨c, hc⟩ := ih u.degree hu' u rfl; ⟨c, fun _ ↦ hc⟩
        else ⟨0, fun h ↦ absurd h hu'⟩ : ∀ u : σ →₀ ℕ, ∃ c : 𝒪_v, u.degree < d → ι c = coeff u F)
      let Q : MvPolynomial σ 𝒪_v := ∑ u ∈ (truncTotal d F).support, MvPolynomial.monomial u (c_lt u)
      let Qs : MvPowerSeries σ 𝒪_v := (Q : MvPowerSeries σ 𝒪_v)
      have hQ : MvPowerSeries.map ι Qs = (truncTotal d F : MvPowerSeries σ K) := by
        rw [show MvPowerSeries.map ι Qs = ((MvPolynomial.map ι Q : MvPolynomial σ K) : _) from
          MvPowerSeries.ext fun u ↦ by simp [Qs, coeff_map, MvPolynomial.coeff_map]]
        congr 1; simp only [Q, map_sum, MvPolynomial.map_monomial]
        conv_rhs => rw [(truncTotal d F).as_sum]
        exact sum_congr rfl fun u hu' ↦ congrArg _ (by
          have hud : u.degree < d := by_contra fun hge ↦
            (MvPolynomial.mem_support_iff.mp hu') (coeff_truncTotal_eq_zero F (not_lt.mp hge))
          rw [hc_lt u hud, coeff_truncTotal F hud])
      have hcm := congrArg (coeff m) hFrob
      have hW0K : constantCoeff (MvPowerSeries.map ι W) = 0 := by simp [hW0]
      rw [mul_add, mul_one, map_add, coeff_pow_split_top p F hF0 (Nat.pos_of_ne_zero hd0) m hm,
        ← hQ, ← map_pow, coeff_map, show coeff m (F ^ p * ((p : K) • MvPowerSeries.map ι W)) =
          (p : K) * ι (coeff m (Qs ^ p * W)) by
          rw [mul_smul_comm, map_smul, smul_eq_mul, coeff_mul_trunc_eq _ _ d m hm hW0K,
            MvPowerSeries.truncTotal_pow_eq_truncTotal_truncTotal_pow, ← hQ, ← map_pow,
            ← coeff_mul_trunc_eq _ _ d m hm hW0K, ← map_mul, coeff_map],
        show coeff m (expand p hp.ne_zero (MvPowerSeries.map σK F)) =
          ι (coeff m (expand p hp.ne_zero (MvPowerSeries.map σ_frob Qs))) by
          rcases finsupp_dvd_or_not p m with ⟨qm, hmq⟩ | ⟨_, hi⟩
          · have hqlt : qm.degree < d := by
              have : p * qm.degree = d := by rw [← hm, ← hmq, map_nsmul, smul_eq_mul]
              nlinarith [hp.two_le, Nat.pos_of_ne_zero hd0]
            rw [← hmq, coeff_expand_smul, coeff_expand_smul, coeff_map, coeff_map,
              show coeff qm F = ι (coeff qm Qs) by
                rw [← coeff_map, hQ, MvPolynomial.coeff_coe, coeff_truncTotal F hqlt]]
            exact RingHom.congr_fun hcomm _
          · simp [coeff_expand_of_not_dvd p hp.ne_zero _ hi]] at hcm
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (pow_prime_mod_p_coeff hp σ_frob hσ Q m)
      refine ⟨r - coeff m (Qs ^ p * W), ?_⟩
      have hrK : ι (coeff m (expand p hp.ne_zero (MvPowerSeries.map σ_frob Qs))) -
          ι (coeff m (Qs ^ p)) = (p : K) * ι r := by rw [← map_sub, hr, map_mul, map_natCast]
      have hinv := congrArg (algebraMap ℚ K (1 / (p : ℚ)) * ·) (show (p : K) *
        ι (r - coeff m (Qs ^ p * W)) = (p : K) * coeff m F by
          rw [map_sub, mul_sub]; linear_combination -hrK + hcm)
      rwa [hcancel, hcancel] at hinv
/-- Rigidification and symmetry preservation for the integral Poincaré biextension `mvExp h`. -/
theorem mvExp_biextension_integral_symm_rigidified {h : MvPowerSeries Bool K}
    (hrig : IsFiberDegZeroRigidified h) (hsym : IsBivariateSymmetric h)
    (hfrob : ∃ u : MvPowerSeries Bool 𝒪_v, expand p hp.ne_zero (MvPowerSeries.map σK h) -
      (p : K) • h = (p : K) • MvPowerSeries.map ι u) :
    ∃ P₀ : MvPowerSeries Bool 𝒪_v, MvPowerSeries.map ι P₀ = mvExp h ∧ IsBivariateSymmetric P₀ ∧
      constantCoeff P₀ = 1 ∧
      ∀ m : Bool →₀ ℕ, m ≠ 0 → (m false = 0 ∨ m true = 0) → coeff m P₀ = 0 := by
  have h0 : constantCoeff h = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hrig 0 (.inl rfl)
  obtain ⟨P₀, hP₀⟩ := mvExp_integral_of_frobenius_compat ι hι hp hunit σ_frob σK hcomm hσ h0 hfrob
  refine ⟨P₀, hP₀, MvPowerSeries.ext fun m ↦ hι ?_,
    hι (by rw [← constantCoeff_map, hP₀, constantCoeff_mvExp h0, map_one]), fun m hm0 hax ↦ hι ?_⟩
  · have hm : MvPowerSeries.map ι (rename Bool.not P₀) = MvPowerSeries.map ι P₀ := by
      rw [← rename_map, hP₀, mvExp, MvPowerSeries.rename_eq_subst, subst,
        MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero h0).const
          (MvPowerSeries.HasSubst.X_comp Bool.not),
        show MvPowerSeries.subst (X ∘ Bool.not) h = h by
          rw [← MvPowerSeries.rename_eq_subst]; exact hsym]
    simpa [coeff_map] using congrArg (coeff m) hm
  · rw [← coeff_map, hP₀, map_zero, mvExp,
      PowerSeries.coeff_subst (HasSubst.of_constantCoeff_zero h0)]
    refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_; rcases k with _ | k
    · simp [MvPowerSeries.coeff_one, hm0]
    · rw [pow_succ, coeff_mul, sum_eq_zero fun ab hab ↦ by
        have habm := mem_antidiagonal.mp hab
        rw [hrig ab.2 (hax.imp (fun h ↦ by have := congrArg (· false) habm; simp at this; omega)
          (fun h ↦ by have := congrArg (· true) habm; simp at this; omega)), mul_zero], smul_zero]
/-- General Frobenius-orbit biextension integrality for any `σ`-fixed rigidified symmetric seed. -/
theorem frobBiext_integral (w : MvPowerSeries Bool 𝒪_v) (hw_rig : IsFiberDegZeroRigidified w)
    (hw_sym : IsBivariateSymmetric w) (hw_fix : MvPowerSeries.map σ_frob w = w) :
    IsFiberDegZeroRigidified (frobBiextLog ι p hp.ne_zero w) ∧
      IsBivariateSymmetric (frobBiextLog ι p hp.ne_zero w) ∧ ∃ P₀ : MvPowerSeries Bool 𝒪_v,
        MvPowerSeries.map ι P₀ = mvExp (frobBiextLog ι p hp.ne_zero w) := by
  set h := frobBiextLog ι p hp.ne_zero w
  let Ew (m : ℕ) := expand (p ^ m) (pow_ne_zero m hp.ne_zero) (MvPowerSeries.map ι w)
  have hcf : ∀ d, coeff d h = ∑ m ∈ range (d.degree + 1),
      algebraMap ℚ K (1 / ((p ^ m : ℕ) : ℚ)) * coeff d (Ew m) := fun _ ↦ rfl
  have hrig : IsFiberDegZeroRigidified h := fun d hd ↦ by
    rw [hcf]; refine sum_eq_zero fun m _ ↦ ?_
    rcases finsupp_dvd_or_not (p ^ m) d with ⟨qd, hdq⟩ | ⟨_, hb⟩
    · have h0 : ∀ b, d b = 0 → qd b = 0 := fun b h ↦
        (mul_eq_zero.mp (by simpa [h] using congrArg (· b) hdq)).resolve_left
          (pow_ne_zero m hp.ne_zero)
      rw [← hdq, coeff_expand_smul, coeff_map, hw_rig qd (hd.imp (h0 false) (h0 true)),
        map_zero, mul_zero]
    · rw [coeff_expand_of_not_dvd _ _ _ hb, mul_zero]
  have hsym : IsBivariateSymmetric h := by
    ext d; rw [coeff_rename_not, hcf, hcf, show (Finsupp.mapDomain Bool.not d).degree = d.degree
      from Finsupp.sum_mapDomain_index (f := Bool.not) (h := fun _ k ↦ k) (fun _ ↦ rfl)
        (fun _ _ _ ↦ rfl)]; refine sum_congr rfl fun m _ ↦ congrArg _ ?_
    rcases finsupp_dvd_or_not (p ^ m) d with ⟨qd, hdq⟩ | ⟨b, hb⟩
    · rw [show Finsupp.mapDomain Bool.not d = p ^ m • Finsupp.mapDomain Bool.not qd by
        rw [← hdq, Finsupp.mapDomain_smul], coeff_expand_smul, ← hdq, coeff_expand_smul,
        ← coeff_rename_not, rename_map, hw_sym]
    · have hb' : ¬ p ^ m ∣ (Finsupp.mapDomain Bool.not d) (Bool.not b) := by
        rwa [Finsupp.mapDomain_apply_of_injective (Function.Involutive.injective Bool.not_not)]
      rw [coeff_expand_of_not_dvd _ _ _ hb', coeff_expand_of_not_dvd _ _ _ hb]
  have ht0 : ∀ (m : ℕ) (d : Bool →₀ ℕ), d.degree < m → coeff d (Ew m) = 0 := fun m d hdm ↦ by
    rcases finsupp_dvd_or_not (p ^ m) d with ⟨qd, hdq⟩ | ⟨_, hb⟩
    · rcases eq_or_ne qd.degree 0 with hq0 | hq0
      · rw [← hdq, coeff_expand_smul, finsupp_eq_zero_of_deg0 hq0, coeff_map, hw_rig 0 (.inl rfl),
          map_zero]
      · have : d.degree = p ^ m * qd.degree := by rw [← hdq, map_nsmul, smul_eq_mul]
        have := Nat.lt_pow_self hp.one_lt (n := m)
        have := Nat.le_mul_of_pos_right (p ^ m) (Nat.pos_of_ne_zero hq0); omega
    · exact coeff_expand_of_not_dvd _ _ _ hb
  have hfrob : expand p hp.ne_zero (MvPowerSeries.map σK h) - (p : K) • h =
      (p : K) • MvPowerSeries.map ι (-w) := by
    rw [show MvPowerSeries.map σK h = h from MvPowerSeries.ext fun d ↦ by
      rw [coeff_map, hcf, map_sum]; exact sum_congr rfl fun m _ ↦ by
        rw [map_mul, RingHom.map_rat_algebraMap, ← coeff_map,
          MvPowerSeries.map_expand (p ^ m) (pow_ne_zero m hp.ne_zero),
          MvPowerSeries.map_map, hcomm, ← MvPowerSeries.map_map, hw_fix]]
    ext d; rw [map_sub, map_smul, map_smul, coeff_map, map_neg, smul_eq_mul, smul_eq_mul,
      show coeff d h = ∑ m ∈ range (d.degree + 2),
          algebraMap ℚ K (1 / ((p ^ m : ℕ) : ℚ)) * coeff d (Ew m) by
        rw [sum_range_succ, ht0 (d.degree + 1) d (Nat.lt_succ_self _), mul_zero, add_zero, hcf],
      sum_range_succ', show algebraMap ℚ K (1 / ((p ^ 0 : ℕ) : ℚ)) * coeff d (Ew 0) = ι (coeff d w)
        by rw [show Ew 0 = MvPowerSeries.map ι w from MvPowerSeries.expand_one_apply _]
           simp [coeff_map], mul_add, mul_sum]
    suffices hs : coeff d (expand p hp.ne_zero h) = ∑ m ∈ range (d.degree + 1),
        (p : K) * (algebraMap ℚ K (1 / ((p ^ (m + 1) : ℕ) : ℚ)) * coeff d (Ew (m + 1))) by
      rw [hs, map_neg]; ring
    rcases finsupp_dvd_or_not p d with ⟨qd, hdq⟩ | ⟨_, hb⟩
    · have hdl : qd.degree ≤ d.degree := by
        rw [← hdq, map_nsmul, smul_eq_mul]; exact Nat.le_mul_of_pos_left _ hp.pos
      rw [← hdq, coeff_expand_smul, hcf, hdq,
        sum_subset (range_mono (Nat.succ_le_succ hdl)) fun m _ hnot ↦ by
          rw [ht0 m qd (by simp only [mem_range] at hnot; omega), mul_zero]]
      exact sum_congr rfl fun m _ ↦ by
        rw [← mul_assoc, ← map_natCast (algebraMap ℚ K) p, ← map_mul,
          show (p : ℚ) * (1 / ((p ^ (m + 1) : ℕ) : ℚ)) = 1 / ((p ^ m : ℕ) : ℚ) by
            push_cast; rw [pow_succ']; field_simp [Nat.cast_ne_zero.mpr hp.ne_zero],
          ← coeff_expand_smul p hp.ne_zero, ← MvPowerSeries.expand_mul,
          show expand (p * p ^ m) (mul_ne_zero hp.ne_zero (pow_ne_zero m hp.ne_zero))
            (MvPowerSeries.map ι w) = Ew (m + 1) by simp only [Ew, pow_succ'], hdq]
    · rw [coeff_expand_of_not_dvd p hp.ne_zero _ hb]
      exact (sum_eq_zero fun m _ ↦ by
        simp [Ew, coeff_expand_of_not_dvd _ _ _
          (fun h ↦ hb ((dvd_pow_self p (Nat.succ_ne_zero m)).trans h))]).symm
  obtain ⟨P₀, hP₀, _⟩ := mvExp_biextension_integral_symm_rigidified ι hι hp hunit
    σ_frob σK hcomm hσ hrig hsym ⟨-w, hfrob⟩; exact ⟨hrig, hsym, P₀, hP₀⟩
/-- Unconditional height-1 formal multiplicative (Artin–Hasse) biextension instantiation. -/
theorem artinHasseBiext_integral : let w : MvPowerSeries Bool 𝒪_v := X false * X true
    IsFiberDegZeroRigidified (frobBiextLog ι p hp.ne_zero w) ∧
      IsBivariateSymmetric (frobBiextLog ι p hp.ne_zero w) ∧ ∃ P₀ : MvPowerSeries Bool 𝒪_v,
        MvPowerSeries.map ι P₀ = mvExp (frobBiextLog ι p hp.ne_zero w) :=
  frobBiext_integral ι hι hp hunit σ_frob σK hcomm hσ _ (fun m hm ↦ by
    rw [X_def, X_def, monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
    rintro rfl; simp at hm) (by simp [IsBivariateSymmetric, rename_X, mul_comm]) (by simp)
/-- Unconditional height-2 Honda formal-group biextension integrality over any `(𝒪_v, K, σ)`. -/
theorem hondaBiext_integral :
    IsFiberDegZeroRigidified (frobBiextLog ι p hp.ne_zero (hondaSeed p 𝒪_v)) ∧
      IsBivariateSymmetric (frobBiextLog ι p hp.ne_zero (hondaSeed p 𝒪_v)) ∧
      ∃ P₀ : MvPowerSeries Bool 𝒪_v,
        MvPowerSeries.map ι P₀ = mvExp (frobBiextLog ι p hp.ne_zero (hondaSeed p 𝒪_v)) := by
  refine frobBiext_integral ι hι hp hunit σ_frob σK hcomm hσ (hondaSeed p 𝒪_v) ?_ ?_ (by
    simp [hondaSeed, Algebra.smul_def])
  · intro m hm
    have hmon : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
        coeff m (X false ^ a * X true ^ b : MvPowerSeries Bool 𝒪_v) = 0 := fun ha hb ↦ by
      rw [X_def, X_def, monomial_pow, monomial_pow, one_pow, one_pow, monomial_mul_monomial,
        mul_one, coeff_monomial, ite_eq_right]; rintro rfl; simp at hm; omega
    simp only [hondaSeed, map_add, map_sum, map_smul, smul_eq_mul]
    rw [show coeff m (X false * X true : MvPowerSeries Bool 𝒪_v) = 0 by
      simpa using hmon le_rfl le_rfl, zero_add]
    exact sum_eq_zero fun k hk ↦ by have := mem_Ioo.mp hk; rw [hmon (by omega) (by omega), mul_zero]
  · simp only [IsBivariateSymmetric, hondaSeed, map_add, map_sum, map_mul, map_pow, rename_X,
      Bool.not_false, Bool.not_true, map_smul]; rw [mul_comm (X true) (X false)]; congr 1
    refine sum_bij (fun k _ ↦ p ^ 2 - k) (fun k hk ↦ by simp [mem_Ioo] at hk ⊢; omega)
      (fun _ h1 _ h2 _ ↦ by simp [mem_Ioo] at h1 h2; omega)
      (fun k hk ↦ ⟨p ^ 2 - k, by simp [mem_Ioo] at hk ⊢; omega, by simp [mem_Ioo] at hk; omega⟩)
      (fun k hk ↦ by have hle := (mem_Ioo.mp hk).2.le
                     rw [Nat.choose_symm hle, Nat.sub_sub_self hle, mul_comm (X true ^ k)])
end FrobeniusIntegralityTheorems
theorem mvExp_integral_of_dvr {σ 𝒪_v K : Type*} [Finite σ] [CommRing 𝒪_v] [IsDomain 𝒪_v]
    [IsDiscreteValuationRing 𝒪_v] {p : ℕ} (hp : p.Prime)
    [CharP (IsLocalRing.ResidueField 𝒪_v) p] [Field K] [Algebra 𝒪_v K] [IsFractionRing 𝒪_v K]
    [Algebra ℚ K] (σ_frob : 𝒪_v →+* 𝒪_v) (σK : K →+* K) (hcomm : σK.comp (algebraMap 𝒪_v K) =
      (algebraMap 𝒪_v K).comp σ_frob) (hσ : ∀ a : 𝒪_v, σ_frob a - a ^ p ∈ Ideal.span {(p : 𝒪_v)})
    {h : MvPowerSeries σ K} (h0 : constantCoeff h = 0) (hfrob : ∃ u : MvPowerSeries σ 𝒪_v,
      expand p hp.ne_zero (MvPowerSeries.map σK h) - (p : K) • h =
        (p : K) • MvPowerSeries.map (algebraMap 𝒪_v K) u) :
    ∃ P₀ : MvPowerSeries σ 𝒪_v, MvPowerSeries.map (algebraMap 𝒪_v K) P₀ = mvExp h :=
  mvExp_integral_of_frobenius_compat (algebraMap 𝒪_v K) (IsFractionRing.injective 𝒪_v K) hp
    (fun m hm ↦ by rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
                   exact mt (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField 𝒪_v) p m).mp hm)
    σ_frob σK hcomm hσ h0 hfrob
theorem mulBiext_mvExp_eq (K : Type*) [CommRing K] [Algebra ℚ K] :
    mvExp (subst (X false * X true : MvPowerSeries Bool K) (PowerSeries.log K)) =
      1 + X false * X true := by
  have hXY : HasSubst (X false * X true : MvPowerSeries Bool K) :=
    HasSubst.of_constantCoeff_zero (by simp)
  rw [mvExp, ← PowerSeries.subst_comp_subst_apply HasSubst.log hXY, PowerSeries.subst_exp_log,
    PowerSeries.subst_add hXY, PowerSeries.subst_X hXY, ← PowerSeries.coe_substAlgHom hXY, map_one]
/-- Height-2 Lubin–Tate / Honda formal group logarithm `log_G(T) = ∑_{m≥0} T^{p^{2m}} / p^m`. -/
@[expose] noncomputable def hondaLog (p : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    PowerSeries K := PowerSeries.mk fun k ↦ if k = p ^ (2 * Nat.log (p ^ 2) k) then
  algebraMap ℚ K (1 / ((p ^ (Nat.log (p ^ 2) k) : ℕ) : ℚ)) else 0
theorem coeff_hondaLog_pow {p : ℕ} (hp : 2 ≤ p) (K : Type*) [CommRing K] [Algebra ℚ K] (m : ℕ) :
    PowerSeries.coeff (p ^ (2 * m)) (hondaLog p K) = algebraMap ℚ K (1 / ((p ^ m : ℕ) : ℚ)) := by
  rw [hondaLog, coeff_mk, show Nat.log (p ^ 2) (p ^ (2 * m)) = m by
    rw [pow_mul, Nat.log_pow (by nlinarith)], ite_eq_left rfl]
/-- **Honda Functional Equation (Height 2)**: `log_G(T^{p^2}) - p · log_G(T) = -p · T`. -/
theorem hondaLog_functional_eq {p : ℕ} (hp : 2 ≤ p) (K : Type*) [CommRing K] [Algebra ℚ K] :
    PowerSeries.expand (p ^ 2) (pow_ne_zero 2 (by omega)) (hondaLog p K) -
        (p : K) • hondaLog p K = -(p : K) • PowerSeries.X := by
  have hp2 : 1 < p ^ 2 := by nlinarith
  ext k; rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, coeff_X]; by_cases hk1 : k = 1
  · subst hk1; rw [ite_eq_left rfl, mul_one, PowerSeries.coeff_expand_of_not_dvd (p ^ 2) _ _
      (Nat.not_dvd_of_pos_of_lt zero_lt_one hp2), zero_sub,
      show (1 : ℕ) = p ^ (2 * 0) by simp, coeff_hondaLog_pow hp]; simp
  · rw [ite_eq_right hk1, mul_zero]; by_cases hdvd : p ^ 2 ∣ k
    · obtain ⟨q, rfl⟩ := hdvd; rw [coeff_expand_mul, hondaLog, coeff_mk, coeff_mk]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · have hlog : Nat.log (p ^ 2) (p ^ 2 * q) = Nat.log (p ^ 2) q + 1 :=
          mul_comm (p ^ 2) q ▸ Nat.log_mul_base hp2 hq0
        have heq : p ^ 2 * q = p ^ (2 * (Nat.log (p ^ 2) q + 1)) ↔
            q = p ^ (2 * Nat.log (p ^ 2) q) := by
          rw [show 2 * (Nat.log (p ^ 2) q + 1) = 2 + 2 * Nat.log (p ^ 2) q by ring, pow_add]
          exact Nat.mul_right_inj (by positivity)
        simp only [hlog, heq]; by_cases hq : q = p ^ (2 * Nat.log (p ^ 2) q)
        · rw [ite_eq_left hq, ite_eq_left hq, ← map_natCast (algebraMap ℚ K) p, ← map_mul,
            ← map_sub, show (1 / ((p ^ Nat.log (p ^ 2) q : ℕ) : ℚ)) -
              (p : ℚ) * (1 / ((p ^ (Nat.log (p ^ 2) q + 1) : ℕ) : ℚ)) = 0 by
              push_cast; rw [pow_succ']; field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]; ring,
            map_zero]
        · rw [ite_eq_right hq, ite_eq_right hq, mul_zero, sub_self]
    · rw [PowerSeries.coeff_expand_of_not_dvd (p ^ 2) _ _ hdvd, hondaLog, coeff_mk, ite_eq_right
        fun h ↦ by rcases hm : Nat.log (p ^ 2) k with _ | m
                   · exact hk1 (by simpa [hm] using h)
                   · exact hdvd ⟨p ^ (2 * m), by rw [h, hm, ← pow_add]; congr 1; ring⟩]; simp
/-- Unconditional `ℤ_[p] → ℚ_[p]` instantiation for height-1 Artin–Hasse and height-2 Honda. -/
theorem padicInt_biextension_instantiations (p : ℕ) [Fact p.Prime] :
    (∃ P₁ : MvPowerSeries Bool ℤ_[p], MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) P₁ =
      mvExp (frobBiextLog (algebraMap ℤ_[p] ℚ_[p]) p (Fact.out : p.Prime).ne_zero
        (X false * X true))) ∧
    (∃ P₂ : MvPowerSeries Bool ℤ_[p], MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) P₂ =
      mvExp (frobBiextLog (algebraMap ℤ_[p] ℚ_[p]) p (Fact.out : p.Prime).ne_zero
        (hondaSeed p ℤ_[p]))) := by
  have hk : RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) = Ideal.span {(p : ℤ_[p])} :=
    PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p
  have hu : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : ℤ_[p]) := fun m hm ↦ by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ne_eq, IsLocalRing.residue_eq_zero_iff,
      PadicInt.maximalIdeal_eq_span_p, ← hk, RingHom.mem_ker, map_natCast,
      ZMod.natCast_eq_zero_iff]; exact hm
  have hσ : ∀ a : ℤ_[p], RingHom.id ℤ_[p] a - a ^ p ∈ Ideal.span {(p : ℤ_[p])} := fun a ↦ by
    rw [← hk, RingHom.mem_ker, RingHom.id_apply, map_sub, map_pow, ZMod.pow_card, sub_self]
  exact ⟨(artinHasseBiext_integral _ (IsFractionRing.injective ℤ_[p] ℚ_[p]) Fact.out hu
      (RingHom.id _) (RingHom.id _) rfl hσ).2.2,
    (hondaBiext_integral _ (IsFractionRing.injective ℤ_[p] ℚ_[p]) Fact.out hu
      (RingHom.id _) (RingHom.id _) rfl hσ).2.2⟩
end BiextensionIntegrality
/-! ### Section 2. Supersingular Height-2 Cartier Recursion, Matrix Determinant Jets, & Orbit LP -/
section OriginJetsAndDeterminant
open MvPowerSeries (coeff constantCoeff expand)
/-- Multivariate origin jet evaluation `∑ m, coeff m P * (∏ i, (m i)!) * coeff m g`. -/
@[expose] noncomputable def jetEvalAtZero {σ R : Type*} [CommRing R] (P : MvPolynomial σ R)
    (g : MvPowerSeries σ R) : R :=
  ∑ m ∈ P.support, P.coeff m * ((∏ i ∈ m.support, (m i).factorial : ℕ) : R) * coeff m g
theorem jetEvalAtZero_monomial {σ R : Type*} [CommRing R] (m : σ →₀ ℕ) (c : R)
    (g : MvPowerSeries σ R) : jetEvalAtZero (MvPolynomial.monomial m c) g =
      c * ((∏ i ∈ m.support, (m i).factorial : ℕ) : R) * coeff m g := by
  classical
  by_cases hc : c = 0 <;> simp [jetEvalAtZero, MvPolynomial.support_monomial, hc]
theorem jetEvalAtZero_map {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial σ R) (g : MvPowerSeries σ R) :
    φ (jetEvalAtZero P g) = jetEvalAtZero (MvPolynomial.map φ P) (MvPowerSeries.map φ g) := by
  classical
  simp only [jetEvalAtZero, map_sum, map_mul, map_natCast, MvPowerSeries.coeff_map,
    MvPolynomial.coeff_map]
  exact (sum_subset (MvPolynomial.support_map_subset φ P) fun _ _ h ↦ by
    rw [← MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp h, zero_mul, zero_mul]).symm
/-- Index set `(Fin n₀ × Fin n₀) ⊕ (Fin n₀ × Fin n₀)` for bilinear `n₀ × n₀` matrix variables. -/
abbrev BiextMatIdx (n₀ : ℕ) : Type := (Fin n₀ × Fin n₀) ⊕ (Fin n₀ × Fin n₀)
/-- Bilinear matrix-determinant jet polynomial `(det Z_L)^{p^i · y} · (det Z_R)^y`. -/
@[expose] noncomputable def biextDetPoly (n₀ p i y : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (BiextMatIdx n₀) R :=
  (Matrix.of fun r c ↦ MvPolynomial.X (Sum.inl (r, c))).det ^ (p ^ i * y) *
    (Matrix.of fun r c ↦ MvPolynomial.X (Sum.inr (r, c))).det ^ y
/-- Bilinear `n₀ × n₀` matrix-determinant biextension jet operator against `mvExp h`. -/
@[expose] noncomputable def biextDetJetEval (n₀ p i y : ℕ) {K : Type*} [CommRing K] [Algebra ℚ K]
    (h : MvPowerSeries (BiextMatIdx n₀) K) : K := jetEvalAtZero (biextDetPoly n₀ p i y K) (mvExp h)
/-- Base-change integrality of `biextDetJetEval` under multivariate Frobenius compatibility. -/
theorem biextDetJetEval_integral {𝒪_v K : Type*} [CommRing 𝒪_v] [CommRing K] [Algebra ℚ K]
    (ι : 𝒪_v →+* K) (hι : Function.Injective ι) {p : ℕ} (hp : p.Prime)
    (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : 𝒪_v)) (σ_frob : 𝒪_v →+* 𝒪_v) (σK : K →+* K)
    (hcomm : σK.comp ι = ι.comp σ_frob) (hσ : ∀ a : 𝒪_v, σ_frob a - a ^ p ∈ Ideal.span {(p : 𝒪_v)})
    (n₀ i y : ℕ) {h : MvPowerSeries (BiextMatIdx n₀) K} (h0 : constantCoeff h = 0)
    (hfrob : ∃ u : MvPowerSeries (BiextMatIdx n₀) 𝒪_v, expand p hp.ne_zero (MvPowerSeries.map σK h)
      - (p : K) • h = (p : K) • MvPowerSeries.map ι u) :
    ∃ c : 𝒪_v, ι c = biextDetJetEval n₀ p i y h := by
  obtain ⟨P₀, hP₀⟩ := mvExp_integral_of_frobenius_compat ι hι hp hunit σ_frob σK hcomm hσ h0 hfrob
  refine ⟨jetEvalAtZero (biextDetPoly n₀ p i y 𝒪_v) P₀, ?_⟩
  rw [jetEvalAtZero_map, hP₀, biextDetJetEval]; congr 1
  simp only [biextDetPoly, map_mul, map_pow, RingHom.map_det]; congr 3 <;> (ext r c; simp)
end OriginJetsAndDeterminant
section HeightTwoCartierRecursion
/-- Odd-power Legendre `p`-adic valuation sum `∑_{j ≥ 0} ⌊a / p^{2j+1}⌋`. -/
@[expose] def oddLegendreSum (p a : ℕ) : ℕ := ∑ j ∈ range (a + 1), a / p ^ (2 * j + 1)
/-- Truncated hinge odd-power Legendre sum `∑_{j ≥ 0} max(0, ⌊a / p^{2j+1}⌋ - w)`. -/
@[expose] def oddLegendreHingeSum (p a w : ℕ) : ℕ := ∑ j ∈ range (a + 1), (a / p ^ (2 * j + 1) - w)
private theorem lt_pow_odd_log {p a : ℕ} (hp : 2 ≤ p) : a < p ^ (2 * (Nat.log p a / 2 + 1) + 1) :=
  (Nat.lt_pow_succ_log_self (by omega : 1 < p) a).trans_le
    (Nat.pow_le_pow_right (by omega) (by omega))
theorem oddLegendreSum_eq_sum_range {p a N : ℕ} (hp : 2 ≤ p) (hN : a + 1 ≤ N) :
    oddLegendreSum p a = ∑ j ∈ range N, a / p ^ (2 * j + 1) :=
  sum_subset (range_mono hN) fun j _ hnot ↦ Nat.div_eq_of_lt
    ((show a < 2 * j + 1 by simp only [mem_range] at hnot; omega).trans
      (Nat.lt_pow_self (by omega : 1 < p)))
theorem oddLegendreSum_rec {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    oddLegendreSum p a = a / p + oddLegendreSum p (a / p ^ 2) := by
  rw [oddLegendreSum_eq_sum_range hp (Nat.le_succ (a + 1)), sum_range_succ',
    oddLegendreSum_eq_sum_range hp (Nat.succ_le_succ (Nat.div_le_self a _)), add_comm]
  exact congrArg₂ (· + ·) (by simp) (sum_congr rfl fun _ _ ↦ by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring)
private theorem sum_Ico_odd_even (f : ℕ → ℕ) (b : ℕ) :
    ∑ i ∈ Ico 1 (2 * b + 1), f i = ∑ j ∈ range b, f (2 * j + 1) + ∑ j ∈ range b, f (2 * j + 2) := by
  induction b with
  | zero => simp
  | succ b ih => rw [show 2 * (b + 1) + 1 = (2 * b + 2) + 1 by omega, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, sum_range_succ, sum_range_succ]; omega
/-- **Supersingular Height-2 Cartier Recursion**: `p^(oddLegendreSum p a) ∣ D^a`. -/
theorem heightTwo_cartier_pow_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    {D Δ R : A} (c : A) (h1 : D ^ p = (p : A) * Δ) (h2 : Δ ^ p = c * D + (p : A) * R) :
    ∀ a : ℕ, ∃ Q : A, D ^ a = (p : A) ^ oddLegendreSum p a * Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hbin : ∀ {q k : ℕ}, k ≤ q →
      oddLegendreSum p q ≤ multiplicity p (q.choose k) + (q - k) + oddLegendreSum p k := by
    intro q k hkq; have hsp : ∀ m ≤ q, multiplicity p m.factorial =
        oddLegendreSum p m + ∑ j ∈ range (q + 1), m / p ^ (2 * j + 2) := fun m hm ↦ by
      have hlog : Nat.log p m < 2 * (q + 1) + 1 := by have := Nat.log_le_self p m; omega
      rw [multiplicity_factorial hlog, sum_Ico_odd_even,
        oddLegendreSum_eq_sum_range (N := q + 1) hp.two_le (by omega)]
    have hev : ∑ j ∈ range (q + 1), k / p ^ (2 * j + 2) ≤
        ∑ j ∈ range (q + 1), q / p ^ (2 * j + 2) := sum_le_sum fun _ _ ↦ Nat.div_le_div_right hkq
    have hmu : multiplicity p (q.choose k) + multiplicity p k.factorial +
        multiplicity p (q - k).factorial = multiplicity p q.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hkq,
        Nat.multiplicity_mul (mul_ne_zero (Nat.choose_pos hkq).ne' (Nat.factorial_ne_zero k))
          (Nat.factorial_ne_zero _), Nat.multiplicity_mul (Nat.choose_pos hkq).ne'
          (Nat.factorial_ne_zero _)]
    have hs := multiplicity_factorial_le p (q - k); rw [hsp q le_rfl, hsp k hkq] at hmu; omega
  intro a; induction a using Nat.strong_induction_on with
  | ind a ih =>
    let q := a / p ^ 2; let r₁ := (a % p ^ 2) / p; let r₀ := (a % p ^ 2) % p
    have ha : a = p ^ 2 * q + (p * r₁ + r₀) := by
      have h1' : p ^ 2 * q + a % p ^ 2 = a := Nat.div_add_mod a (p ^ 2)
      have h2' : p * r₁ + r₀ = a % p ^ 2 := Nat.div_add_mod (a % p ^ 2) p; omega
    have hodd : oddLegendreSum p a = p * q + r₁ + oddLegendreSum p q := by
      rw [oddLegendreSum_rec hp.two_le a, show a / p = p * q + r₁ by
        rw [ha, show p ^ 2 * q + (p * r₁ + r₀) = r₀ + p * (p * q + r₁) by ring,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (Nat.mod_lt _ hp.pos), zero_add]]
    have hDa : D ^ a = (p : A) ^ (p * q + r₁) * ((c * D + (p : A) * R) ^ q * Δ ^ r₁ * D ^ r₀) := by
      conv_lhs => rw [ha]
      rw [pow_add, pow_add, pow_mul, pow_mul, show D ^ (p ^ 2) = (p : A) ^ p * (c * D + (p : A) * R)
        by rw [sq, pow_mul, h1, mul_pow, h2], h1, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
    rcases eq_or_ne q 0 with hq0 | hq0
    · exact ⟨(c * D + (p : A) * R) ^ q * Δ ^ r₁ * D ^ r₀, by
        rw [hDa, hodd, hq0, show oddLegendreSum p 0 = 0 by simp [oddLegendreSum], add_zero]⟩
    · have hq_lt : q < a := by
        have h1' : p ^ 2 * q ≤ a := Nat.mul_div_le a (p ^ 2)
        have h2' : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
        have h3' : 1 ≤ q := Nat.pos_of_ne_zero hq0; nlinarith
      have ht : ∀ k, ∃ Qk : A, k ≤ q → (c * D) ^ k * ((p : A) * R) ^ (q - k) *
          (q.choose k : A) = (p : A) ^ oddLegendreSum p q * Qk := fun k ↦ by
        by_cases hkq : k ≤ q
        · obtain ⟨Qk, hQk⟩ := ih k (hkq.trans_lt hq_lt)
          obtain ⟨m, hm⟩ := pow_multiplicity_dvd p (q.choose k)
          let v := multiplicity p (q.choose k)
          have hpw : (p : A) ^ oddLegendreSum p q *
              (p : A) ^ (v + (q - k) + oddLegendreSum p k - oddLegendreSum p q) =
              (p : A) ^ v * (p : A) ^ (q - k) * (p : A) ^ oddLegendreSum p k := by
            rw [← pow_add, Nat.add_sub_of_le (hbin hkq), pow_add, pow_add]
          refine ⟨(p : A) ^ (v + (q - k) + oddLegendreSum p k - oddLegendreSum p q) *
            (c ^ k * Qk * R ^ (q - k) * (m : A)), fun _ ↦ by
              rw [mul_pow, mul_pow, hQk, show (q.choose k : A) = (p : A) ^ v * (m : A) by
                rw [hm, Nat.cast_mul, Nat.cast_pow]]
              linear_combination (c ^ k * Qk * R ^ (q - k) * (m : A)) * hpw.symm⟩
        · exact ⟨0, fun h ↦ absurd h hkq⟩
      choose Qk hQk using ht; refine ⟨(∑ k ∈ range (q + 1), Qk k) * (Δ ^ r₁ * D ^ r₀), ?_⟩
      rw [hDa, hodd, add_pow, show ∑ k ∈ range (q + 1), (c * D) ^ k * ((p : A) * R) ^ (q - k) *
        (q.choose k : A) = (p : A) ^ oddLegendreSum p q * ∑ k ∈ range (q + 1), Qk k by
        rw [mul_sum]; exact sum_congr rfl fun k hk ↦ hQk k (Nat.lt_succ_iff.mp (mem_range.mp hk)),
        pow_add]; ring
theorem padicValInt_ge_oddLegendreSum {p a : ℕ} [Fact p.Prime] {y : ℤ} (hy : y ≠ 0)
    (hdvd : ((p : ℤ) ^ oddLegendreSum p a) ∣ y) : oddLegendreSum p a ≤ padicValInt p y :=
  ((padicValInt_dvd_iff_of_ne_one (Fact.out : p.Prime).ne_one (oddLegendreSum p a) y).mp
    hdvd).resolve_left hy
private theorem oddLegendreSum_eq_sum_log {p a : ℕ} (hp : 2 ≤ p) :
    oddLegendreSum p a = ∑ j ∈ range (Nat.log p a / 2 + 1), a / p ^ (2 * j + 1) := by
  let M := Nat.log p a / 2 + 1; by_cases hle : M ≤ a + 1
  · symm; exact sum_subset (range_mono hle) fun j _ hnot ↦ Nat.div_eq_of_lt
      ((lt_pow_odd_log hp).trans_le (Nat.pow_le_pow_right (by omega)
        (by simp only [mem_range] at hnot; omega)))
  · exact oddLegendreSum_eq_sum_range hp (by omega)
theorem oddLegendreSum_asymptotic_bounds {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * (a : ℝ) -
        (Real.log (a : ℝ) / (2 * Real.log (p : ℝ)) + 3) ≤ (oddLegendreSum p a : ℝ) ∧
      (oddLegendreSum p a : ℝ) ≤ ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * (a : ℝ) := by
  let M := Nat.log p a / 2 + 1; let α : ℝ := (p : ℝ) / ((p : ℝ) ^ 2 - 1)
  have hP2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hP2s : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hg : ∑ j ∈ range M, (1 : ℝ) / (p : ℝ) ^ (2 * j + 1) = α * (1 - 1 / (p : ℝ) ^ (2 * M)) := by
    rw [show ∑ j ∈ range M, (1 : ℝ) / (p : ℝ) ^ (2 * j + 1) =
          (1 / (p : ℝ)) * ∑ j ∈ range M, (1 / (p : ℝ) ^ 2) ^ j by
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_; rw [div_pow, one_pow, ← pow_mul, pow_succ]
        ring, geom_sum_eq (by rw [ne_eq, div_eq_one_iff_eq (by positivity)]; linarith),
      div_pow, one_pow, ← pow_mul]; simp only [α]
    field_simp [(by positivity : (p : ℝ) ≠ 0), hP2s.ne', (by linarith : 1 - (p : ℝ) ^ 2 ≠ 0)]; ring
  refine ⟨?_, ?_⟩
  · have hlo : α * (a : ℝ) * (1 - 1 / (p : ℝ) ^ (2 * M)) - (M : ℝ) ≤ (oddLegendreSum p a : ℝ) := by
      rw [oddLegendreSum_eq_sum_log hp, Nat.cast_sum,
        show α * (a : ℝ) * (1 - 1 / (p : ℝ) ^ (2 * M)) - (M : ℝ) =
            ∑ j ∈ range M, ((a : ℝ) / (p : ℝ) ^ (2 * j + 1) - 1) by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
            show ∑ j ∈ range M, (a : ℝ) / (p : ℝ) ^ (2 * j + 1) =
                (a : ℝ) * ∑ j ∈ range M, (1 : ℝ) / (p : ℝ) ^ (2 * j + 1) by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hg]; ring]
      refine sum_le_sum fun j _ ↦ ?_; rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have hr : (a : ℝ) < (p : ℝ) ^ (2 * j + 1) * (((a / p ^ (2 * j + 1) : ℕ) : ℝ) + 1) := by
        exact_mod_cast (show a < p ^ (2 * j + 1) * (a / p ^ (2 * j + 1) + 1) by
          rw [mul_add, mul_one]; have := Nat.div_add_mod a (p ^ (2 * j + 1))
          have := Nat.mod_lt a (pow_pos (by omega : 0 < p) (2 * j + 1)); omega)
      linarith
    have htl : α * ((a : ℝ) / (p : ℝ) ^ (2 * M)) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ (by positivity), ← pow_succ']
                                     exact_mod_cast (lt_pow_odd_log hp).le) (by positivity)).trans
        ((show α * (p : ℝ) = (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) by simp only [α]; ring).trans_le
          (by rw [div_le_iff₀ hP2s]; nlinarith))
    have h1 : ((Nat.log p a : ℕ) : ℝ) ≤ Real.log (a : ℝ) / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlp, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p (by omega))
    have h2 : ((Nat.log p a / 2 : ℕ) : ℝ) ≤ ((Nat.log p a : ℕ) : ℝ) / 2 := by
      rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self (Nat.log p a) 2
    have hMl : (M : ℝ) ≤ Real.log (a : ℝ) / (2 * Real.log (p : ℝ)) + 1 := by
      rw [show (M : ℝ) = ((Nat.log p a / 2 : ℕ) : ℝ) + 1 by simp [M],
        show Real.log (a : ℝ) / (2 * Real.log (p : ℝ)) =
          (Real.log (a : ℝ) / Real.log (p : ℝ)) / 2 by ring]; linarith
    change α * (a : ℝ) - (Real.log (a : ℝ) / (2 * Real.log (p : ℝ)) + 3) ≤ _
    linarith [show α * (a : ℝ) * (1 - 1 / (p : ℝ) ^ (2 * M)) =
      α * (a : ℝ) - α * ((a : ℝ) / (p : ℝ) ^ (2 * M)) by ring]
  · rw [oddLegendreSum_eq_sum_log hp, Nat.cast_sum]
    have hup : ∑ j ∈ range M, ((a / p ^ (2 * j + 1) : ℕ) : ℝ) ≤
        (a : ℝ) * ∑ j ∈ range M, (1 : ℝ) / (p : ℝ) ^ (2 * j + 1) := by
      rw [mul_sum]; exact sum_le_sum fun j _ ↦ by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self a (p ^ (2 * j + 1))
    rw [hg] at hup; change _ ≤ α * (a : ℝ)
    nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ (2 * M) by positivity,
      show (0 : ℝ) ≤ α * (a : ℝ) by positivity]
theorem oddLegendreHingeSum_bounds {p a w : ℕ} (hp : 2 ≤ p) :
    oddLegendreHingeSum p a w ≤ oddLegendreSum p a ∧
      oddLegendreSum p a ≤ oddLegendreHingeSum p a w + (Nat.log p a / 2 + 1) * w := by
  let M := Nat.log p a / 2 + 1; refine ⟨sum_le_sum fun _ _ ↦ Nat.sub_le _ _, ?_⟩
  have h2 : oddLegendreHingeSum p a w = ∑ j ∈ range M, (a / p ^ (2 * j + 1) - w) := by
    by_cases hle : M ≤ a + 1
    · symm; exact sum_subset (range_mono hle) fun j _ hnot ↦ by
        rw [Nat.div_eq_of_lt ((lt_pow_odd_log hp).trans_le (Nat.pow_le_pow_right (by omega)
          (by simp only [mem_range] at hnot; omega))), Nat.zero_sub]
    · exact sum_subset (range_mono (by omega)) fun j _ hnot ↦ by
        rw [Nat.div_eq_of_lt ((show a < 2 * j + 1 by simp only [mem_range] at hnot; omega).trans
          (Nat.lt_pow_self (by omega : 1 < p))), Nat.zero_sub]
  rw [oddLegendreSum_eq_sum_log hp, h2, show M * w = ∑ _j ∈ range M, w by simp, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ by omega
end HeightTwoCartierRecursion
section FrobeniusOrbitLP
/-- Primal feasibility for the cyclic Frobenius-orbit Cartier linear program on `ZMod d`. -/
@[expose] def IsCartierOrbitPrimalFeasible (d : ℕ) (p : ℝ) (D u v : ZMod d → ℝ) : Prop :=
  ∀ i : ZMod d, 0 ≤ u i ∧ 0 ≤ v i ∧ D i ≤ p * u i - v (i + 1) ∧ 0 ≤ p * v i - u (i + 1)
/-- Dual feasibility for the cyclic Frobenius-orbit Cartier linear program on `ZMod d`. -/
@[expose] def IsCartierOrbitDualFeasible (d : ℕ) (p : ℝ) (w_u w_v lam mu : ZMod d → ℝ) : Prop :=
  ∀ i : ZMod d, 0 ≤ lam i ∧ 0 ≤ mu i ∧
    p * lam i - mu (i - 1) ≤ w_u i ∧ p * mu i - lam (i - 1) ≤ w_v i
/-- **Weak Duality** for the Frobenius-orbit Cartier LP on `ZMod d`. -/
theorem cartierOrbit_weak_duality {d : ℕ} [NeZero d] {p : ℝ} {D u v w_u w_v lam mu : ZMod d → ℝ}
    (hp : IsCartierOrbitPrimalFeasible d p D u v)
    (hd : IsCartierOrbitDualFeasible d p w_u w_v lam mu) :
    ∑ i : ZMod d, lam i * D i ≤ ∑ i : ZMod d, (w_u i * u i + w_v i * v i) := by
  have h1 := sum_le_sum fun i (_ : i ∈ univ) ↦ mul_le_mul_of_nonneg_left (hp i).2.2.1 (hd i).1
  have h2 : 0 ≤ ∑ i : ZMod d, mu i * (p * v i - u (i + 1)) :=
    sum_nonneg fun i _ ↦ mul_nonneg (hd i).2.1 (hp i).2.2.2
  have hc : ∑ i : ZMod d, lam i * (p * u i - v (i + 1)) +
      ∑ i : ZMod d, mu i * (p * v i - u (i + 1)) =
      ∑ i : ZMod d, ((p * lam i - mu (i - 1)) * u i + (p * mu i - lam (i - 1)) * v i) := by
    simp only [mul_sub, sub_mul, sum_add_distrib, sum_sub_distrib,
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) (fun i ↦ lam i * v (i + 1))
        (fun i ↦ lam (i - 1) * v i) (fun i ↦ by simp),
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) (fun i ↦ mu i * u (i + 1))
        (fun i ↦ mu (i - 1) * u i) (fun i ↦ by simp)]
    rw [show (∑ i, lam i * (p * u i)) = ∑ i, p * lam i * u i from sum_congr rfl fun _ _ ↦ by ring,
      show (∑ i, mu i * (p * v i)) = ∑ i, p * mu i * v i from sum_congr rfl fun _ _ ↦ by ring]; ring
  have h3 := sum_le_sum fun i (_ : i ∈ univ) ↦ add_le_add
    (mul_le_mul_of_nonneg_right (hd i).2.2.1 (hp i).1)
    (mul_le_mul_of_nonneg_right (hd i).2.2.2 (hp i).2.1); linarith
/-- First block `u*` of the closed-form primal optimizer on `ZMod d` (`Even d`, `2 ≤ d`). -/
@[expose] noncomputable def cartierOrbitOptU (d : ℕ) (p : ℝ) (D : ZMod d → ℝ) (i : ZMod d) : ℝ :=
  (p / (p ^ d - 1)) * ∑ k ∈ range (d / 2), p ^ (2 * (d / 2 - 1 - k)) * D (i + (2 * k : ℕ))
/-- Second block `v*` of the closed-form primal optimizer on `ZMod d` (`Even d`, `2 ≤ d`). -/
@[expose] noncomputable def cartierOrbitOptV (d : ℕ) (p : ℝ) (D : ZMod d → ℝ) (i : ZMod d) : ℝ :=
  (1 / (p ^ d - 1)) * ∑ k ∈ range (d / 2), p ^ (2 * (d / 2 - 1 - k)) * D (i + (2 * k + 1 : ℕ))
/-- **Frobenius-Orbit Cartier LP Strong Duality** on `ZMod d`, attaining both extremal values. -/
theorem cartierOrbit_strong_duality {d : ℕ} [NeZero d] (heven : Even d) (hd2 : 2 ≤ d)
    {p : ℝ} (hp : 2 ≤ p) {D : ZMod d → ℝ} (hD : ∀ i : ZMod d, 0 ≤ D i) :
    let uStar := cartierOrbitOptU d p D; let vStar := cartierOrbitOptV d p D
    IsCartierOrbitPrimalFeasible d p D uStar vStar ∧
    IsCartierOrbitDualFeasible d p (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1 / (p ^ 2 - 1))
      (fun _ ↦ p / (p ^ 2 - 1)) ∧ IsCartierOrbitDualFeasible d p (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ p / (p ^ 2 - 1)) (fun _ ↦ 1 / (p ^ 2 - 1)) ∧
    (∑ i : ZMod d, vStar i = (1 / (p ^ 2 - 1)) * ∑ i : ZMod d, D i) ∧
    (∑ i : ZMod d, uStar i = (p / (p ^ 2 - 1)) * ∑ i : ZMod d, D i) ∧
    (∀ u v, IsCartierOrbitPrimalFeasible d p D u v →
      (1 / (p ^ 2 - 1)) * ∑ i : ZMod d, D i ≤ ∑ i : ZMod d, v i ∧
      (p / (p ^ 2 - 1)) * ∑ i : ZMod d, D i ≤ ∑ i : ZMod d, u i) := by
  intro uStar vStar; obtain ⟨m, hm⟩ := heven; have hdm : d / 2 = m := by omega
  have hp_pos : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hpd : 0 < p ^ d - 1 := sub_pos.mpr (one_lt_pow₀ (by linarith) (by omega))
  have hpv : ∀ i : ZMod d, p * vStar i = uStar (i + 1) := fun i ↦ by
    simp only [uStar, vStar, cartierOrbitOptU, cartierOrbitOptV]; rw [← mul_assoc, mul_one_div]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ by congr 2; push_cast; ring)
  have hpu : ∀ i : ZMod d, p * uStar i - vStar (i + 1) = D i := fun i ↦ by
    let f (k : ℕ) := p ^ (2 * (m - k)) * D (i + (2 * k : ℕ))
    have htel : ∑ k ∈ range m, (f k - f (k + 1)) = (p ^ d - 1) * D i := by
      rw [sum_range_sub']; simp only [f, Nat.sub_zero, Nat.sub_self, mul_zero, pow_zero,
        Nat.cast_zero, add_zero, one_mul, show 2 * m = d by omega, ZMod.natCast_self]; ring
    simp only [uStar, vStar, cartierOrbitOptU, cartierOrbitOptV, hdm]
    suffices h : p * (p / (p ^ d - 1) * ∑ k ∈ range m, p ^ (2 * (m - 1 - k)) * D (i + (2 * k : ℕ)))
        - 1 / (p ^ d - 1) * ∑ k ∈ range m, p ^ (2 * (m - 1 - k)) * D (i + 1 + (2 * k + 1 : ℕ)) =
        (1 / (p ^ d - 1)) * ∑ k ∈ range m, (f k - f (k + 1)) by
      rw [h, htel, ← mul_assoc, one_div_mul_cancel hpd.ne', one_mul]
    rw [sum_sub_distrib, mul_sub]; congr 1
    · rw [← mul_assoc, show p * (p / (p ^ d - 1)) = (1 / (p ^ d - 1)) * p ^ 2 by ring,
        mul_assoc, mul_sum]; refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
      have := mem_range.mp hk; simp only [f]; rw [← mul_assoc, ← pow_add]; congr 2; omega
    · refine congrArg _ (sum_congr rfl fun k _ ↦ ?_); simp only [f]
      rw [show m - 1 - k = m - (k + 1) by omega]; congr 2; push_cast; ring
  have hdV : IsCartierOrbitDualFeasible d p (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1 / (p ^ 2 - 1))
      (fun _ ↦ p / (p ^ 2 - 1)) := fun _ ↦
    ⟨by positivity, div_nonneg hp_pos.le hp2.le, le_of_eq (by ring),
      le_of_eq (by field_simp [hp2.ne'])⟩
  have hdU : IsCartierOrbitDualFeasible d p (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ p / (p ^ 2 - 1))
      (fun _ ↦ 1 / (p ^ 2 - 1)) := fun _ ↦
    ⟨div_nonneg hp_pos.le hp2.le, by positivity, le_of_eq (by field_simp [hp2.ne']),
      le_of_eq (by ring)⟩
  have hs1 : p * ∑ i : ZMod d, uStar i - ∑ i : ZMod d, vStar i = ∑ i : ZMod d, D i := by
    rw [mul_sum, ← Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) (fun i ↦ vStar (i + 1)) vStar
      (fun _ ↦ rfl), ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ hpu i
  have hs2 : p * ∑ i : ZMod d, vStar i = ∑ i : ZMod d, uStar i := by
    rw [mul_sum, ← Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) (fun i ↦ uStar (i + 1)) uStar
      (fun _ ↦ rfl)]; exact sum_congr rfl fun i _ ↦ hpv i
  have hsV : ∑ i : ZMod d, vStar i = (1 / (p ^ 2 - 1)) * ∑ i : ZMod d, D i := by
    have hf : (p ^ 2 - 1) * ∑ i : ZMod d, vStar i = ∑ i : ZMod d, D i := by
      rw [← hs2] at hs1; linarith
    rw [← hf, ← mul_assoc, one_div_mul_cancel hp2.ne', one_mul]
  exact ⟨fun i ↦
    ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hD _)),
     mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hD _)),
     (hpu i).ge, by rw [hpv i, sub_self]⟩, hdV, hdU, hsV, by rw [← hs2, hsV]; ring, fun u v huv ↦
    ⟨by simpa [← mul_sum] using cartierOrbit_weak_duality huv hdV,
     by simpa [← mul_sum] using cartierOrbit_weak_duality huv hdU⟩⟩
end FrobeniusOrbitLP
/-! ### Section 3. Bargmann–Fock Bilinear Gaussian Differential Norms and Stirling Bounds -/
section BargmannFockNorm
open AlgebraicGeometry.Arakelov.AmpleAsymptotics
  (multinomialFactorialProd multinomialFactorialProd_pos multinomialFactorialProd_mul_multinomial
   multinomialFactorialProd_mul_multinomial_of_sum_eq
   multinomialFactorialProd_le_factorial_of_sum_eq)
open MvPolynomial (support_monomial coeff_monomial pderiv coeff_pderiv eval eval_eq' coeff_sum
  coeff_monomial_mul' mem_support_iff notMem_support_iff)
open Real (log pi)
private theorem finsupp_deg_eq_sum {ι : Type*} [Fintype ι] (α : ι →₀ ℕ) :
    α.degree = ∑ i : ι, α i := Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)
/-- Multivariate Bargmann–Fock inner product on `ℂ[Z_0, …, Z_d]` for weight `exp(-lam ‖Z‖²)`. -/
@[expose] noncomputable def fockInner (d : ℕ) (lam : ℝ) (P Q : MvPolynomial (Fin (d + 1)) ℂ) : ℂ :=
  ∑ α ∈ P.support, P.coeff α * star (Q.coeff α) *
    ((multinomialFactorialProd d α : ℂ) / (lam : ℂ) ^ α.degree)
/-- Bipartite Bargmann–Fock inner product on `(Z_L, Z_R)` against `exp(-lam(‖Z_L‖²+‖Z_R‖²))`. -/
@[expose] noncomputable def fockInnerPair (d : ℕ) (lam : ℝ)
    (P Q : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℂ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * star (Q.coeff m) *
    ((∏ i : Fin (d + 1) ⊕ Fin (d + 1), ((m i).factorial : ℂ)) / (lam : ℂ) ^ m.degree)
private theorem fockInner_subset (d : ℕ) (lam : ℝ) (P Q : MvPolynomial (Fin (d + 1)) ℂ)
    {s : Finset (Fin (d + 1) →₀ ℕ)} (hs : P.support ⊆ s) : fockInner d lam P Q = ∑ α ∈ s,
      P.coeff α * star (Q.coeff α) * ((multinomialFactorialProd d α : ℂ) / (lam : ℂ) ^ α.degree) :=
  sum_subset hs fun α _ hnot ↦ by rw [notMem_support_iff.mp hnot, zero_mul, zero_mul]
theorem fockInner_monomial (d : ℕ) (lam : ℝ) (α β : Fin (d + 1) →₀ ℕ) :
    fockInner d lam (MvPolynomial.monomial α 1) (MvPolynomial.monomial β 1) =
      if α = β then (multinomialFactorialProd d α : ℂ) / (lam : ℂ) ^ α.degree else 0 := by
  rw [fockInner, support_monomial, ite_eq_right one_ne_zero, sum_singleton, coeff_monomial,
    ite_eq_left rfl, one_mul, coeff_monomial]; by_cases h : α = β <;> simp [h, eq_comm]
theorem fockInner_hermitian (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (P Q : MvPolynomial (Fin (d + 1)) ℂ) :
    star (fockInner d lam P Q) = fockInner d lam Q P ∧ 0 ≤ (fockInner d lam P P).re :=
  ⟨by rw [fockInner_subset d lam P Q subset_union_left,
        fockInner_subset d lam Q P subset_union_right, star_sum]
      exact sum_congr rfl fun _ _ ↦ by
        simp only [star_mul, star_div₀, star_pow, Complex.star_def, starRingEnd_self_apply,
          Complex.conj_ofReal, Complex.conj_natCast]; ring,
   by rw [fockInner, Complex.re_sum]; refine sum_nonneg fun α _ ↦ ?_
      rw [show ((multinomialFactorialProd d α : ℂ) / (lam : ℂ) ^ α.degree) =
          (((multinomialFactorialProd d α : ℝ) / lam ^ α.degree : ℝ) : ℂ) by push_cast; rfl,
        Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (Complex.normSq_nonneg _) (by positivity)⟩
/-- **Bargmann Adjoint Identity** (`∂_i* = lam · Z_i`): `⟨∂_i P, Q⟩ = lam · ⟨P, Z_i Q⟩`. -/
theorem fockInner_pderiv_eq_mul_X (d : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (i : Fin (d + 1))
    (P Q : MvPolynomial (Fin (d + 1)) ℂ) :
    fockInner d lam (pderiv i P) Q = (lam : ℂ) * fockInner d lam P (MvPolynomial.X i * Q) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hmf : ∀ γ, multinomialFactorialProd d γ = ∏ j : Fin (d + 1), (γ j).factorial := fun _ ↦ rfl
  have hadd : ∀ R P₁ P₂, fockInner d lam (P₁ + P₂) R =
      fockInner d lam P₁ R + fockInner d lam P₂ R := fun R P₁ P₂ ↦ by
    rw [fockInner_subset d lam (P₁ + P₂) R MvPolynomial.support_add,
      fockInner_subset d lam P₁ R subset_union_left, fockInner_subset d lam P₂ R subset_union_right,
      ← sum_add_distrib]
    exact sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_add]; change (P₁.coeff α + P₂.coeff α) * _ * _ = _; ring
  have hmon : ∀ R α c, fockInner d lam (MvPolynomial.monomial α c) R =
      c * star (R.coeff α) * ((multinomialFactorialProd d α : ℂ) / (lam : ℂ) ^ α.degree) :=
    fun R α c ↦ by rw [fockInner_subset d lam _ R (s := {α}) MvPolynomial.support_monomial_subset,
      sum_singleton, coeff_monomial, ite_eq_left rfl]
  induction P using MvPolynomial.induction_on' with
  | add _ _ ih1 ih2 => rw [map_add, hadd, ih1, ih2, hadd, mul_add]
  | monomial α c =>
    rw [MvPolynomial.pderiv_monomial, hmon, hmon, MvPolynomial.X, coeff_monomial_mul']
    by_cases h0 : α i = 0
    · rw [h0, Nat.cast_zero, mul_zero, zero_mul, zero_mul, ite_eq_right
        fun h ↦ by have := h i; simp [h0] at this, star_zero, mul_zero, zero_mul, mul_zero]
    · have hle : Finsupp.single i 1 ≤ α := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      let β := α - Finsupp.single i 1; have hα := tsub_add_cancel_of_le hle
      have hfac : (multinomialFactorialProd d α : ℂ) =
          ((α i : ℕ) : ℂ) * (multinomialFactorialProd d β : ℂ) := by
        exact_mod_cast (show multinomialFactorialProd d α = α i * multinomialFactorialProd d β by
          rw [← hα, hmf, hmf, ← mul_prod_erase univ _ (mem_univ i),
            ← mul_prod_erase univ _ (mem_univ i), Finsupp.add_apply, Finsupp.single_eq_same,
            Nat.factorial_succ, mul_assoc]; congr 2; exact prod_congr rfl fun j hj ↦ by
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero])
      rw [ite_eq_left hle, one_mul, hfac, show α.degree = β.degree + 1 by
        rw [← hα, map_add, Finsupp.degree_single], pow_succ]
      field_simp [hlamC, pow_ne_zero _ hlamC]; ring
/-- Bilinear exponential Gaussian kernel `Θ(Z_L, Z_R) = exp(∑_i Z_{L,i} Z_{R,i})`. -/
@[expose] noncomputable def bargmannKernel (d : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    MvPowerSeries (Fin (d + 1) ⊕ Fin (d + 1)) K :=
  mvExp (∑ i : Fin (d + 1), MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i))
/-- Degree-`N` truncated reproducing polynomial `K_{N, lam, w}(Z)` for `fockInner d lam`. -/
@[expose] noncomputable def bargmannReproPoly (d N : ℕ) (lam : ℝ) (w : Fin (d + 1) → ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  ∑ α ∈ (range (N + 1)).biUnion (fun k ↦ (univ : Finset (Fin (d + 1))).finsuppAntidiag k),
    MvPolynomial.monomial α (((lam : ℂ) ^ α.degree / (multinomialFactorialProd d α : ℂ)) *
      ∏ i : Fin (d + 1), star (w i) ^ α i)
/-- **Reproducing Kernel Identity**: `⟨P, K_{N, lam, w}⟩_{Fock, lam} = P(w)` for `deg P ≤ N`. -/
theorem fockInner_bargmannReproPoly (d N : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (w : Fin (d + 1) → ℂ)
    (P : MvPolynomial (Fin (d + 1)) ℂ) (hdeg : ∀ α ∈ P.support, α.degree ≤ N) :
    fockInner d lam P (bargmannReproPoly d N lam w) = eval w P := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  rw [fockInner, eval_eq']; refine sum_congr rfl fun α hα ↦ ?_
  have hαS := mem_biUnion.mpr ⟨α.degree, mem_range.mpr (Nat.lt_succ_of_le (hdeg α hα)),
    mem_finsuppAntidiag.mpr ⟨(finsupp_deg_eq_sum α).symm, subset_univ _⟩⟩
  rw [show (bargmannReproPoly d N lam w).coeff α =
      ((lam : ℂ) ^ α.degree / (multinomialFactorialProd d α : ℂ)) * ∏ i, star (w i) ^ α i by
      simp only [bargmannReproPoly, coeff_sum, coeff_monomial]
      rw [sum_eq_single α (fun _ _ h ↦ ite_eq_right h) (fun h ↦ absurd hαS h), ite_eq_left rfl],
    star_mul, star_div₀, star_pow, star_prod]
  simp only [star_pow, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
    Complex.conj_natCast]
  rw [show (∏ i : Fin (d + 1), w i ^ α i) = α.prod fun i k ↦ w i ^ k from
    (prod_subset (subset_univ _) fun _ _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm]
  field_simp [Nat.cast_ne_zero.mpr (multinomialFactorialProd_pos d α).ne', pow_ne_zero _ hlamC]
theorem coeff_bargmannKernel (d : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K]
    (α β : Fin (d + 1) →₀ ℕ) : MvPowerSeries.coeff (Finsupp.sumElim α β) (bargmannKernel d K) =
      if α = β then algebraMap ℚ K (1 / (multinomialFactorialProd d α : ℚ)) else 0 := by
  let xy (i : Fin (d + 1)) : MvPowerSeries (Fin (d + 1) ⊕ Fin (d + 1)) K :=
    MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr i)
  let eS (s : Finset (Fin (d + 1))) (γ : Fin (d + 1) → ℕ) : Fin (d + 1) ⊕ Fin (d + 1) →₀ ℕ :=
    ∑ i ∈ s, Finsupp.single (Sum.inl i) (γ i) + ∑ i ∈ s, Finsupp.single (Sum.inr i) (γ i)
  have hpm : ∀ s γ, ∏ i ∈ s, xy i ^ γ i = MvPowerSeries.monomial (eS s γ) 1 := fun s γ ↦ by
    induction s using Finset.induction with
    | empty => simp [eS]
    | insert a s ha ih =>
      rw [prod_insert ha, ih]; simp only [xy, eS, MvPowerSeries.X_def, MvPowerSeries.monomial_pow,
        one_pow, MvPowerSeries.monomial_mul_monomial, mul_one, sum_insert ha, smul_add,
        Finsupp.smul_single, smul_eq_mul, add_assoc, add_left_comm]
  have hev : ∀ γ x, (eS univ γ) x = Sum.elim γ γ x := fun γ x ↦ by
    simp only [eS, ← Finsupp.lapply_apply (R := ℕ) x, map_add, map_sum]
    rcases x with j | j <;> simp [Finsupp.single_apply]
  have huniq : ∀ {k γ}, γ ∈ (univ : Finset (Fin (d + 1))).piAntidiag k →
      eS univ γ = Finsupp.sumElim α β → α = β ∧ γ = (fun i ↦ α i) ∧ k = α.degree :=
    fun {_ γ} hγ he ↦ by
    have hL : ∀ j, γ j = α j := fun j ↦ by simpa [hev] using congrArg (· (Sum.inl j)) he
    have hR : ∀ j, γ j = β j := fun j ↦ by simpa [hev] using congrArg (· (Sum.inr j)) he
    exact ⟨Finsupp.ext fun j ↦ (hL j).symm.trans (hR j), funext hL, by
      rw [finsupp_deg_eq_sum, ← (mem_piAntidiag.mp hγ).1]; exact sum_congr rfl fun j _ ↦ hL j⟩
  have hpw : ∀ k, MvPowerSeries.coeff (Finsupp.sumElim α β) ((∑ i, xy i) ^ k) =
      ∑ γ ∈ (univ : Finset (Fin (d + 1))).piAntidiag k,
        (Nat.multinomial univ γ : K) * if eS univ γ = Finsupp.sumElim α β then 1 else 0 := fun k ↦
    by rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]; exact sum_congr rfl fun γ _ ↦ by
        rw [← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_C_mul, hpm,
          MvPowerSeries.coeff_monomial]; simp only [eq_comm]
  change MvPowerSeries.coeff (Finsupp.sumElim α β) (mvExp (∑ i, xy i)) = _
  rw [mvExp, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero
    (by simp [xy, map_sum]))]; by_cases hαβ : α = β
  · subst hαβ; rw [ite_eq_left rfl, finsum_eq_single _ α.degree]
    · rw [PowerSeries.coeff_exp, hpw, smul_eq_mul, sum_eq_single (fun i ↦ α i)]
      · rw [ite_eq_left (Finsupp.ext fun x ↦ by rw [hev]; rcases x with j | j <;> simp),
          mul_one, ← map_natCast (algebraMap ℚ K), ← map_mul]; congr 1
        have hn : (multinomialFactorialProd d α : ℚ) *
            (Nat.multinomial (univ : Finset (Fin (d + 1))) α : ℚ) = (α.degree.factorial : ℚ) := by
          exact_mod_cast (finsupp_deg_eq_sum α ▸ multinomialFactorialProd_mul_multinomial d α)
        field_simp [Nat.cast_ne_zero.mpr (multinomialFactorialProd_pos d α).ne',
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith
      · exact fun _ hγ hne ↦ by rw [ite_eq_right fun h ↦ hne (huniq hγ h).2.1, mul_zero]
      · exact fun h ↦ absurd (mem_piAntidiag.mpr
          ⟨(finsupp_deg_eq_sum α).symm, fun _ _ ↦ mem_univ _⟩) h
    · exact fun _ hk ↦ by rw [hpw, sum_eq_zero fun _ hγ ↦ by
        rw [ite_eq_right fun h ↦ hk (huniq hγ h).2.2, mul_zero], smul_zero]
  · rw [ite_eq_right hαβ]; exact finsum_eq_zero_of_forall_eq_zero fun _ ↦ by
      rw [hpw, sum_eq_zero fun _ hγ ↦ by rw [ite_eq_right fun h ↦ hαβ (huniq hγ h).1, mul_zero],
        smul_zero]
/-- **Bargmann–Fock Bilinear Gaussian Norm Identity** on `Θ(Z_L, Z_R) = exp(⟨Z_L, Z_R⟩)`. -/
theorem bargmannKernel_jetEval_eq_fockInner (d : ℕ) (α β : Fin (d + 1) →₀ ℕ) :
    jetEvalAtZero (MvPolynomial.monomial (Finsupp.sumElim α β) (1 : ℂ)) (bargmannKernel d ℂ) =
      (if α = β then (multinomialFactorialProd d α : ℂ) else 0) ∧
    fockInner d 1 (MvPolynomial.monomial α 1) (MvPolynomial.monomial β 1) =
      (if α = β then (multinomialFactorialProd d α : ℂ) else 0) ∧
    fockInnerPair d pi (MvPolynomial.monomial (Finsupp.sumElim α 0) 1)
        (MvPolynomial.monomial (Finsupp.sumElim β 0) 1) =
      (if α = β then (multinomialFactorialProd d α : ℂ) / (pi : ℂ) ^ α.degree else 0) := by
  have hmf : ∀ γ, multinomialFactorialProd d γ = ∏ i : Fin (d + 1), (γ i).factorial := fun _ ↦ rfl
  refine ⟨?_, by rw [fockInner_monomial]; simp, ?_⟩
  · rw [jetEvalAtZero_monomial, one_mul, coeff_bargmannKernel]; split_ifs with h
    · subst h; rw [show (∏ x ∈ (Finsupp.sumElim α α).support, ((Finsupp.sumElim α α) x).factorial) =
            multinomialFactorialProd d α * multinomialFactorialProd d α by
          rw [prod_subset (subset_univ _) fun _ _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero], Fintype.prod_sum_type, hmf]
          simp, Nat.cast_mul, ← map_natCast (algebraMap ℚ ℂ), ← map_mul, ← map_mul]; congr 1
      field_simp [Nat.cast_ne_zero.mpr (multinomialFactorialProd_pos d α).ne']
    · simp
  · rw [fockInnerPair, support_monomial, ite_eq_right one_ne_zero, sum_singleton, coeff_monomial,
      ite_eq_left rfl, one_mul, coeff_monomial]
    have hd : (Finsupp.sumElim α (0 : Fin (d + 1) →₀ ℕ)).degree = α.degree := by
      rw [finsupp_deg_eq_sum, finsupp_deg_eq_sum, Fintype.sum_sum_type]; simp
    have hf : (∏ i : Fin (d + 1) ⊕ Fin (d + 1),
        ((Finsupp.sumElim α (0 : Fin (d + 1) →₀ ℕ) i).factorial : ℂ)) =
        (multinomialFactorialProd d α : ℂ) := by
      rw [Fintype.prod_sum_type, hmf, Nat.cast_prod]; simp
    split_ifs with h1 h2 h2
    · rw [star_one, one_mul, hf, hd]
    · exact absurd (Finsupp.ext fun i ↦ by simpa using congrArg (· (Sum.inl i)) h1.symm) h2
    · subst h2; exact absurd rfl h1
    · simp
theorem log_factorial_stirling_bounds {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * log (a : ℝ) - (a : ℝ) + log (a : ℝ) / 2 + log (2 * pi) / 2 ≤ log (a.factorial : ℝ) ∧
      log (a.factorial : ℝ) ≤ (a : ℝ) * log (a : ℝ) - (a : ℝ) + log (a : ℝ) / 2 + 1 := by
  refine ⟨Stirling.le_log_factorial_stirling (by omega), ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨m, rfl⟩
  have hant : log (Stirling.stirlingSeq (m + 1)) ≤ log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hant; linarith
theorem log_multinomialFactorialProd_bounds {d a : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (ha : 1 ≤ a) (hα : ∑ i : Fin (d + 1), α i = a) :
    (a : ℝ) * log (a : ℝ) - (a : ℝ) + log (a : ℝ) / 2 + log (2 * pi) / 2 -
        (a : ℝ) * log ((d + 1 : ℕ) : ℝ) ≤ log (multinomialFactorialProd d α : ℝ) ∧
      log (multinomialFactorialProd d α : ℝ) ≤
        (a : ℝ) * log (a : ℝ) - (a : ℝ) + log (a : ℝ) / 2 + 1 := by
  obtain ⟨hlo, hup⟩ := log_factorial_stirling_bounds ha
  have hp : (0 : ℝ) < (multinomialFactorialProd d α : ℝ) := by
    exact_mod_cast multinomialFactorialProd_pos d α
  refine ⟨?_, (Real.log_le_log hp
    (by exact_mod_cast multinomialFactorialProd_le_factorial_of_sum_eq hα)).trans hup⟩
  have hm : Nat.multinomial (univ : Finset (Fin (d + 1))) α ≤ (d + 1) ^ a := by
    have hpw := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin (d + 1))) (fun _ ↦ (1 : ℕ)) a
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, one_pow,
      prod_const_one] at hpw
    rw [hpw]; exact single_le_sum (f := fun k ↦ Nat.multinomial univ k) (fun _ _ ↦ Nat.zero_le _)
      (mem_piAntidiag.mpr ⟨hα, fun _ _ ↦ mem_univ _⟩)
  have hl := Real.log_le_log (by positivity) (show (a.factorial : ℝ) ≤
    (multinomialFactorialProd d α : ℝ) * ((d + 1 : ℕ) : ℝ) ^ a by
      exact_mod_cast (by rw [← multinomialFactorialProd_mul_multinomial_of_sum_eq hα]
                         exact Nat.mul_le_mul_left _ hm))
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow] at hl; linarith
/-- Multi-place period-rescaled average of `log ((∏ i, (α i)!) / (π · Ω v)^|α|)`. -/
@[expose] noncomputable def avgPlaceLogFockNorm {ι : Type*} (S : Finset ι) (Ω : ι → ℝ) (d : ℕ)
    (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ v ∈ S, log ((multinomialFactorialProd d α : ℝ) / (pi * Ω v) ^ α.degree)
theorem avgPlaceLogFockNorm_bounds {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {Ω : ι → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hΩ : ∀ v ∈ S, c₁ ≤ Ω v ∧ Ω v ≤ c₂)
    {d a : ℕ} {α : Fin (d + 1) →₀ ℕ} (ha : 1 ≤ a) (hα : ∑ i : Fin (d + 1), α i = a) :
    avgPlaceLogFockNorm S Ω d α = log (multinomialFactorialProd d α : ℝ) -
        (a : ℝ) * (log pi + (1 / (S.card : ℝ)) * ∑ v ∈ S, log (Ω v)) ∧
      (a : ℝ) * log (a : ℝ) - (a : ℝ) + log (a : ℝ) / 2 + log (2 * pi) / 2 -
        (a : ℝ) * log ((d + 1 : ℕ) : ℝ) - (a : ℝ) * log (pi * c₂) ≤ avgPlaceLogFockNorm S Ω d α ∧
      avgPlaceLogFockNorm S Ω d α ≤
        (a : ℝ) * log (a : ℝ) - (a : ℝ) + log (a : ℝ) / 2 + 1 - (a : ℝ) * log (pi * c₁) := by
  have hc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < (multinomialFactorialProd d α : ℝ) := by
    exact_mod_cast multinomialFactorialProd_pos d α
  have hπ := Real.pi_pos; have hΩp : ∀ v ∈ S, 0 < Ω v := fun v hv ↦ hc₁.trans_le (hΩ v hv).1
  have hc₂ : 0 < c₂ :=
    hc₁.trans_le ((hΩ hS.choose hS.choose_spec).1.trans (hΩ hS.choose hS.choose_spec).2)
  have heq : avgPlaceLogFockNorm S Ω d α = log (multinomialFactorialProd d α : ℝ) -
      (a : ℝ) * (log pi + (1 / (S.card : ℝ)) * ∑ v ∈ S, log (Ω v)) := by
    rw [avgPlaceLogFockNorm, sum_congr rfl fun v hv ↦ by
      have hOv := hΩp v hv
      rw [(finsupp_deg_eq_sum α).trans hα, Real.log_div hp.ne' (by positivity), Real.log_pow,
        Real.log_mul hπ.ne' hOv.ne'], sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      sum_add_distrib, sum_const, nsmul_eq_mul]; field_simp [hc.ne']
  obtain ⟨hlow, hup⟩ := log_multinomialFactorialProd_bounds ha hα
  have hlo : log c₁ ≤ (1 / (S.card : ℝ)) * ∑ v ∈ S, log (Ω v) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hc, show log c₁ * (S.card : ℝ) = ∑ _v ∈ S, log c₁ by
      simp [mul_comm]]; exact sum_le_sum fun v hv ↦ Real.log_le_log hc₁ (hΩ v hv).1
  have hhi : (1 / (S.card : ℝ)) * ∑ v ∈ S, log (Ω v) ≤ log c₂ := by
    rw [one_div_mul_eq_div, div_le_iff₀ hc, show log c₂ * (S.card : ℝ) = ∑ _v ∈ S, log c₂ by
      simp [mul_comm]]; exact sum_le_sum fun v hv ↦ Real.log_le_log (hΩp v hv) (hΩ v hv).2
  rw [Real.log_mul hπ.ne' hc₂.ne', Real.log_mul hπ.ne' hc₁.ne']
  exact ⟨heq, by nlinarith [show (0 : ℝ) ≤ (a : ℝ) by positivity],
    by nlinarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]⟩
end BargmannFockNorm
/-! ### Section 4. Ground Realizations and Sharpness Counterexamples -/
section GroundRealizationsAndSharpness
open AlgebraicGeometry.Arakelov.AmpleAsymptotics (multinomialFactorialProd
  multinomialFactorialProd_pos multinomialFactorialProd_le_factorial_of_sum_eq)
open PaperLib.SerreTate (torusTheta serreTateQ serreTateQ_def iterate_torusTheta_serreTateQ_pow
  coeff_iterate_derivative)
open AlgebraicGeometry.AbelianVarieties (serreTateDeriv katzTheta_deriv_serreTateQ
  pelQExp_serreTateQ_eq)
open PowerSeries (coeff X C exp subst coeff_mk coeff_X coeff_X_pow coeff_C_mul coeff_exp
  coeff_mul coeff_one coeff_succ_X_mul coeff_zero_eq_constantCoeff_apply coeff_subst')
/-- Leading Weierstrass sigma series `σ(z) = z · exp(-z⁶ / 210)` on `y² = 4x³ - 4`. -/
@[expose] noncomputable def weierstrassSigmaCM (K : Type*) [CommRing K] [Algebra ℚ K] :
    PowerSeries K := X * subst (C (algebraMap ℚ K (-1 / 210 : ℚ)) * X ^ 6) (exp K)
private theorem coeff_pow_eq_of_le {K : Type*} [CommRing K] {g : PowerSeries K} (N : ℕ)
    (hg : ∀ j ≤ N, coeff j g = coeff j X) : ∀ k j, j ≤ N → coeff j (g ^ k) = coeff j (X ^ k) :=
  fun k ↦ by
    induction k with
    | zero => intro _ _; simp
    | succ k ih => intro j hj; rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
                   exact sum_congr rfl fun ab hab ↦ by
                     have := mem_antidiagonal.mp hab; rw [ih ab.1 (by omega), hg ab.2 (by omega)]
/-- **(4a) Concrete `p = 5` Non-Integrality of CM Weierstrass Sigma vs Height-2 Biextension**. -/
theorem weierstrassSigmaCM_nonintegral_vs_hondaBiext_p5 :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    coeff 7 (subst (hondaLog 5 ℚ) (weierstrassSigmaCM ℚ)) = (-1 / 210 : ℚ) ∧
    padicValRat 5 (-1 / 210 : ℚ) = -1 ∧
    (¬ ∃ z : ℤ_[5], algebraMap ℤ_[5] ℚ_[5] z = ((-1 / 210 : ℚ) : ℚ_[5])) ∧
    (∃ P₂ : MvPowerSeries Bool ℤ_[5], MvPowerSeries.map (algebraMap ℤ_[5] ℚ_[5]) P₂ = mvExp
      (frobBiextLog (algebraMap ℤ_[5] ℚ_[5]) 5 (by norm_num) (hondaSeed 5 ℤ_[5]))) ∧
    oddLegendreSum 5 25 = 5 ∧ oddLegendreSum 5 125 = 26 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hlog7 : ∀ j ≤ 7, coeff j (hondaLog 5 ℚ) = coeff j X := fun j hj ↦ by
    rw [hondaLog, coeff_mk, Nat.log_eq_zero_iff.mpr (.inl (by omega) : j < 5 ^ 2 ∨ _), coeff_X]
    simp
  have hsig7 : coeff 7 (weierstrassSigmaCM ℚ) = (-1 / 210 : ℚ) := by
    rw [weierstrassSigmaCM, coeff_succ_X_mul]; set g : PowerSeries ℚ := C (-1 / 210 : ℚ) * X ^ 6
    have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
    rw [show C (algebraMap ℚ ℚ (-1 / 210 : ℚ)) * X ^ 6 = g from rfl,
      coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hg0), finsum_eq_single _ 1
      fun k hk ↦ by rcases k with _ | k
                    · simp
                    · rw [show g ^ (k + 1) = C ((-1 / 210 : ℚ) ^ (k + 1)) * X ^ (6 * (k + 1)) by
                        rw [mul_pow, ← map_pow, ← pow_mul], coeff_C_mul, coeff_X_pow,
                        ite_eq_right (by omega), mul_zero, smul_zero]]
    simp [g, coeff_exp, coeff_C_mul, coeff_X_pow]
  have hcomp7 : coeff 7 (subst (hondaLog 5 ℚ) (weierstrassSigmaCM ℚ)) = (-1 / 210 : ℚ) := by
    have h0 : PowerSeries.constantCoeff (hondaLog 5 ℚ) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hlog7 0 (by omega)]; simp
    rw [coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero h0), finsum_eq_single _ 7
      fun k hk ↦ by rw [coeff_pow_eq_of_le 7 hlog7 k 7 le_rfl, coeff_X_pow, ite_eq_right hk.symm,
        smul_zero], coeff_pow_eq_of_le 7 hlog7 7 7 le_rfl, coeff_X_pow, ite_eq_left rfl,
      smul_eq_mul, mul_one, hsig7]
  have hval : padicValRat 5 (-1 / 210 : ℚ) = -1 := by
    rw [show (-1 / 210 : ℚ) = -((((5 : ℕ) : ℚ) * ((42 : ℕ) : ℚ))⁻¹) by norm_num, padicValRat.neg,
      padicValRat.inv, padicValRat.mul (by norm_num) (by norm_num), padicValRat.self (by norm_num),
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by norm_num)]; norm_num
  refine ⟨hcomp7, hval, fun ⟨z, hz⟩ ↦ ?_, (padicInt_biextension_instantiations 5).2,
    by rw [oddLegendreSum_rec (by omega), oddLegendreSum_rec (by omega)]; norm_num [oddLegendreSum],
    by rw [oddLegendreSum_rec (by omega), oddLegendreSum_rec (by omega)]; norm_num [oddLegendreSum]⟩
  have h0 : 0 ≤ (z : ℚ_[5]).valuation := PadicInt.valuation_coe_nonneg
  rw [show (z : ℚ_[5]) = ((-1 / 210 : ℚ) : ℚ_[5]) from hz, Padic.valuation_ratCast, hval] at h0
  omega
/-- **(4b) Ordinary Height-1 Sharpness (`F^2 ≢ 0 (mod p)`)** via `torusTheta` & `serreTateDeriv`. -/
theorem ordinary_heightOne_sharpness {p a : ℕ} [Fact p.Prime] (ha : p ≤ a) :
    PowerSeries.constantCoeff ((torusTheta ℤ)^[a] (serreTateQ ℤ)) = 1 ∧
    ¬ ((p : ℤ) ^ oddLegendreSum p a ∣
      PowerSeries.constantCoeff ((torusTheta ℤ)^[a] (serreTateQ ℤ))) ∧
    (torusTheta (ZMod p))^[p ^ 2] (serreTateQ (ZMod p)) ≠ 0 ∧
    MvPowerSeries.constantCoeff ((serreTateDeriv (0, 0))^[a]
      (AlgebraicGeometry.AbelianVarieties.serreTateQ (I := Fin 1) (J := Fin 1) ℤ (0, 0))) = 1 := by
  have hp : p.Prime := Fact.out
  have htor : ∀ (R : Type) [CommSemiring R] (k : ℕ), (torusTheta R)^[k] (serreTateQ R) =
      serreTateQ R := fun R _ k ↦ by simpa [pow_one] using iterate_torusTheta_serreTateQ_pow k 1
  have hodd : 1 ≤ oddLegendreSum p a := by
    rw [oddLegendreSum_rec hp.two_le a]; exact Nat.le_add_right_of_le (Nat.div_pos ha hp.pos)
  have hpel : ∀ k, (serreTateDeriv (0, 0))^[k]
      (AlgebraicGeometry.AbelianVarieties.serreTateQ (I := Fin 1) (J := Fin 1) ℤ (0, 0)) =
      AlgebraicGeometry.AbelianVarieties.serreTateQ ℤ (0, 0) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, katzTheta_deriv_serreTateQ, ite_eq_left rfl]
  refine ⟨by rw [htor ℤ a, serreTateQ_def]; simp, fun hd ↦ ?_, fun h0 ↦ ?_,
    by rw [hpel a, pelQExp_serreTateQ_eq]; simp⟩
  · rw [htor ℤ a, show PowerSeries.constantCoeff (serreTateQ ℤ) = 1 by rw [serreTateQ_def]; simp]
      at hd
    have hle := Int.le_of_dvd zero_lt_one hd
    have hge : (2 : ℤ) ≤ (p : ℤ) ^ oddLegendreSum p a :=
      (show (2 : ℤ) ≤ (p : ℤ) ^ 1 by rw [pow_one]; exact_mod_cast hp.two_le).trans
        (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hodd); omega
  · rw [htor (ZMod p) (p ^ 2)] at h0
    have h1 := congrArg PowerSeries.constantCoeff h0; simp [serreTateQ_def] at h1
/-- Fixed-radius meromorphic geometric-pole series `f(z) = (1 - z)⁻¹ = ∑_{k≥0} z^k`. -/
@[expose] noncomputable def geomPoleSeries : PowerSeries ℝ := PowerSeries.mk fun _ ↦ (1 : ℝ)
theorem geomPoleSeries_mul_one_sub : (1 - X) * geomPoleSeries = 1 := by
  ext n; rw [sub_mul, one_mul, map_sub, coeff_one]; rcases n with _ | n <;>
    simp [coeff_succ_X_mul, geomPoleSeries]
/-- **(4c) Meromorphic Pole Sharpness**: `log |f^{(a)}(0)|² = 2 log(a!) > log(∏ i, (α i)!)`. -/
theorem meromorphic_pole_beats_fock_rate {d a : ℕ} (ha : 2 ≤ a) {α : Fin (d + 1) →₀ ℕ}
    (hα : ∑ i : Fin (d + 1), α i = a) :
    PowerSeries.constantCoeff ((PowerSeries.derivative)^[a] geomPoleSeries) = (a.factorial : ℝ) ∧
    Real.log ((PowerSeries.constantCoeff ((PowerSeries.derivative)^[a] geomPoleSeries)) ^ 2) =
      2 * Real.log (a.factorial : ℝ) ∧ Real.log (multinomialFactorialProd d α : ℝ) <
      Real.log ((PowerSeries.constantCoeff ((PowerSeries.derivative)^[a] geomPoleSeries)) ^ 2) := by
  have hd : PowerSeries.constantCoeff ((PowerSeries.derivative)^[a] geomPoleSeries) =
      (a.factorial : ℝ) := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, geomPoleSeries, coeff_mk, mul_one]
  have hf2 : (2 : ℝ) ≤ (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_le ha
  have hlp : 0 < Real.log (a.factorial : ℝ) := Real.log_pos (by linarith)
  have hle : Real.log (multinomialFactorialProd d α : ℝ) ≤ Real.log (a.factorial : ℝ) :=
    Real.log_le_log (by exact_mod_cast multinomialFactorialProd_pos d α)
      (by exact_mod_cast multinomialFactorialProd_le_factorial_of_sum_eq hα)
  refine ⟨hd, by rw [hd, Real.log_pow]; norm_num, ?_⟩
  rw [hd, Real.log_pow]; norm_num; linarith
end GroundRealizationsAndSharpness
end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.ThetaChain
