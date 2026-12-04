/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence.CongruenceLowerBound

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Cuspidal Eigenform Lifting, Master Unitary Congruence Bounds, Realizations, and Sharpness

Deligne--Serre / Going-Up cuspidal eigencharacter lifting, split mod-$\varpi^m$ primitive
cuspidal eigenform lifting, Cayley--Hamilton norm-sum congruence depth bounds, end-to-end
unitary $U(3)$ Eisenstein congruence lower bounds, concrete $0$-binder arithmetic realizations,
and drop-one-hypothesis sharpness counterexamples, all proved under standard Lean axioms.

## Main results

* **Eigencharacter & eigenform lifting**: `exists_minimal_prime_le_of_dvr_torsionFree`,
  `exists_dvr_extension_cuspidal_eigencharacter`,
  `exists_split_cuspidal_eigencharacter_mod_pow`,
  `exists_split_primitive_cuspidal_eigenform_mod_pow`,
  `length_quot_le_sum_addVal_of_injective_pi`, `single_branch_mod_pow_of_injective_pi`.
* **Master Klingen & definite unitary congruence lower bounds**:
  `unitary_klingen_eisenstein_congruence_lower_bound`,
  `unitary_definite_eisenstein_congruence_lower_bound`.
* **Closed $0$-binder realizations**: `ramanujan_691_unitary_congruence_lower_bound`,
  `kummer_37_unitary_congruence_lower_bound`,
  `kronecker_five_prime_power_unitary_congruence_lower_bound`.
* **Drop-one-hypothesis sharpness counterexamples**: `sharpness_nonunit_interior_depth_loss`,
  `sharpness_split_product_zero_congruence_length`, `sharpness_kummer_pole_nonintegral`,
  `sharpness_nonsplit_depth_two_splits_one_plus_one`.

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/BF01403065.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids $1$*, Ann. Sci. École Norm. Sup. (4)
  **7** (1974), 507--530, doi:10.24033/asens.1277.
* J. Bellaïche and G. Chenevier, *Formes non tempérées pour $\mathrm{U}(3)$ et conjectures de
  Bloch--Kato*, Ann. Sci. École Norm. Sup. (4) **37** (2004), 611--662,
  doi:10.1016/j.ansens.2004.04.001.
* M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. **27** (2014), no. 3, 753--862,
  doi:10.1090/S0894-0347-2014-00786-4.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1986, Chapter 9.
-/

public noncomputable section

universe u v

open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
  (hidaCongruenceIdeal length_quot_hidaCongruenceIdeal_fst_prod_eq_zero addVal_finset_prod
    dvr_length_quotient_uniformizer dvr_length_quotient_pow_uniformizer)
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra

namespace PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence

/-! ### 1. Minimal-Prime and Finite-DVR-Extension Deligne--Serre Eigencharacter Lifting -/

section MinimalPrimeAndGoingUp

/-- **Minimal-prime lifting over a torsion-free DVR algebra**:
if $\mathbb{T}$ is a commutative $\mathcal{O}$-torsion-free algebra over an integral domain
$\mathcal{O}$ and $\mathfrak{m} \trianglelefteq \mathbb{T}$ is any prime ideal, then there exists
a prime ideal $\mathfrak{q} \subseteq \mathfrak{m}$ with $\mathfrak{q} \cap \mathcal{O} = (0)$
(equivalently, $\mathcal{O} \to \mathbb{T} / \mathfrak{q}$ is injective). -/
theorem exists_minimal_prime_le_of_dvr_torsionFree {𝒪 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.IsTorsionFree 𝒪 𝕋]
    (𝔪 : Ideal 𝕋) [𝔪.IsPrime] :
    ∃ 𝔮 : Ideal 𝕋, 𝔮.IsPrime ∧ 𝔮 ≤ 𝔪 ∧
      𝔮.comap (algebraMap 𝒪 𝕋) = ⊥ ∧
      Function.Injective (algebraMap 𝒪 (𝕋 ⧸ 𝔮)) := by
  let S : Submonoid 𝕋 :=
    { carrier := {t : 𝕋 | ∃ r ∈ nonZeroDivisors 𝒪, ∃ u ∈ 𝔪.primeCompl, t = algebraMap 𝒪 𝕋 r * u}
      mul_mem' := by
        rintro _ _ ⟨r₁, hr₁, u₁, hu₁, rfl⟩ ⟨r₂, hr₂, u₂, hu₂, rfl⟩
        refine ⟨r₁ * r₂, Submonoid.mul_mem _ hr₁ hr₂, u₁ * u₂, Submonoid.mul_mem _ hu₁ hu₂, ?_⟩
        rw [map_mul]
        ring
      one_mem' := ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, by rw [map_one, mul_one]⟩ }
  have hdisj : Disjoint ((⊥ : Ideal 𝕋) : Set 𝕋) (S : Set 𝕋) := Set.disjoint_left.mpr fun t ht ↦ by
    rintro ⟨r, hr, u, hu, rfl⟩
    have h0 : r • u = 0 := by rw [Algebra.smul_def]; exact Ideal.mem_bot.mp ht
    exact hu ((smul_eq_zero.mp h0).resolve_left (nonZeroDivisors.ne_zero hr) ▸ 𝔪.zero_mem)
  obtain ⟨𝔮, h𝔮_prime, _, h𝔮_disj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal 𝕋) S hdisj
  have h𝔮_le : 𝔮 ≤ 𝔪 := fun x hx ↦ by
    by_contra hx𝔪
    exact Set.disjoint_left.mp h𝔮_disj hx
      ⟨1, Submonoid.one_mem _, x, hx𝔪, by rw [map_one, one_mul]⟩
  have h𝔮_comap : 𝔮.comap (algebraMap 𝒪 𝕋) = ⊥ := eq_bot_iff.mpr fun r hr ↦ by
    by_contra hr0
    exact Set.disjoint_left.mp h𝔮_disj hr
      ⟨r, mem_nonZeroDivisors_of_ne_zero hr0, 1, Submonoid.one_mem _, by rw [mul_one]⟩
  have hinj : Function.Injective (algebraMap 𝒪 (𝕋 ⧸ 𝔮)) := (injective_iff_map_eq_zero _).mpr
    fun r hr ↦ Ideal.mem_bot.mp (h𝔮_comap ▸ (Ideal.Quotient.eq_zero_iff_mem.mp hr :
      algebraMap 𝒪 𝕋 r ∈ 𝔮))
  exact ⟨𝔮, h𝔮_prime, h𝔮_le, h𝔮_comap, hinj⟩

private lemma finiteDimensional_fractionRing_of_finite {𝒪 D : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [CommRing D] [IsDomain D] [Algebra 𝒪 D] [Module.Finite 𝒪 D]
    (hinj : Function.Injective (algebraMap 𝒪 D)) :
    let K := FractionRing 𝒪
    let L := FractionRing D
    let fKL : K →+* L :=
      IsLocalization.map (M := nonZeroDivisors 𝒪) (T := nonZeroDivisors D) L (algebraMap 𝒪 D)
        (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero
          ((map_ne_zero_iff (algebraMap 𝒪 D) hinj).mpr (nonZeroDivisors.ne_zero hx)))
    let _ : Algebra K L := fKL.toAlgebra
    Module.Finite K L := by
  intro K L fKL _
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪) (M := D)
  let sL : Finset L := s.image (algebraMap D L)
  have hcomm_map : ∀ r : 𝒪, fKL (algebraMap 𝒪 K r) = algebraMap D L (algebraMap 𝒪 D r) :=
    fun r ↦ IsLocalization.map_eq _ r
  have hmem_span_D : ∀ d : D, algebraMap D L d ∈ Submodule.span K (sL : Set L) := fun d ↦ by
    refine Submodule.span_induction
      (fun x hx ↦ Submodule.subset_span (Finset.mem_image_of_mem _ hx))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by
        rw [Algebra.smul_def, map_mul, ← hcomm_map]
        exact Submodule.smul_mem _ (algebraMap 𝒪 K r) hx)
      (hs ▸ Submodule.mem_top : d ∈ Submodule.span 𝒪 (s : Set D))
  have hinv_mem : ∀ d : D, d ≠ 0 → (algebraMap D L d)⁻¹ ∈ Submodule.span K (sL : Set L) := by
    intro d hd
    have hpoly : ∀ n : ℕ, ∀ p : Polynomial 𝒪, p.natDegree = n → p ≠ 0 → Polynomial.aeval d p = 0 →
        ∃ q : Polynomial 𝒪, q.coeff 0 ≠ 0 ∧ Polynomial.aeval d q = 0 := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro p hdeg hp0 hpe
        by_cases h0 : p.coeff 0 = 0
        · have hsp : p = Polynomial.X * Polynomial.divX p := by
            simpa [h0] using (Polynomial.X_mul_divX_add p).symm
          have hdiv0 : Polynomial.divX p ≠ 0 := fun h ↦ hp0 (by rw [hsp, h, mul_zero])
          have hlt : (Polynomial.divX p).natDegree < n := by
            have hdeg' := congrArg Polynomial.natDegree hsp
            rw [hdeg, Polynomial.natDegree_X_mul hdiv0] at hdeg'
            omega
          have hde : Polynomial.aeval d (Polynomial.divX p) = 0 := by
            rw [hsp, map_mul, Polynomial.aeval_X] at hpe; exact (mul_eq_zero.mp hpe).resolve_left hd
          exact ih _ hlt _ rfl hdiv0 hde
        · exact ⟨p, h0, hpe⟩
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := 𝒪) d
    obtain ⟨q, hq0, hq_eval⟩ := hpoly p.natDegree p rfl hp_monic.ne_zero hp_eval
    rw [show q = Polynomial.C (q.coeff 0) + Polynomial.X * Polynomial.divX q from by
      rw [add_comm, Polynomial.X_mul_divX_add], map_add, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X] at hq_eval
    let y : D := Polynomial.aeval d (Polynomial.divX q)
    have hdyL : fKL (algebraMap 𝒪 K (q.coeff 0)) + algebraMap D L d * algebraMap D L y = 0 := by
      have h1 := congrArg (algebraMap D L) hq_eval
      rw [map_add, map_mul, (algebraMap D L).map_zero, ← hcomm_map] at h1
      exact h1
    have hq0L : fKL (algebraMap 𝒪 K (q.coeff 0)) ≠ 0 :=
      (map_ne_zero_iff fKL fKL.injective).mpr
        ((map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hq0)
    have hdL : algebraMap D L d ≠ 0 :=
      (map_ne_zero_iff (algebraMap D L) (IsFractionRing.injective D L)).mpr hd
    have hinv_eq : (algebraMap D L d)⁻¹ =
        (-(algebraMap 𝒪 K (q.coeff 0))⁻¹) • algebraMap D L y := by
      change (algebraMap D L d)⁻¹ = fKL (-(algebraMap 𝒪 K (q.coeff 0))⁻¹) * algebraMap D L y
      rw [map_neg, map_inv₀]
      apply mul_left_cancel₀ hdL
      rw [mul_inv_cancel₀ hdL]
      have hmul := eq_neg_of_add_eq_zero_right hdyL
      calc (1 : L) = -(fKL (algebraMap 𝒪 K (q.coeff 0)))⁻¹ * (-fKL (algebraMap 𝒪 K (q.coeff 0))) :=
            by rw [neg_mul_neg, inv_mul_cancel₀ hq0L]
        _ = algebraMap D L d * (-(fKL (algebraMap 𝒪 K (q.coeff 0)))⁻¹ * algebraMap D L y) := by
            rw [← hmul]; ring
    rw [hinv_eq]
    exact Submodule.smul_mem _ _ (hmem_span_D y)
  refine Module.Finite.of_fg_top ⟨sL, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
  rw [div_eq_mul_inv]
  refine Submodule.span_induction (fun _ hx ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      rw [← map_mul]; exact hmem_span_D (a * c))
    (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁)
    (hinv_mem b (nonZeroDivisors.ne_zero hb))

/-- **Deligne--Serre / Going-Up finite-DVR-extension eigencharacter lifting**:
let $\mathcal{O}$ be a characteristic-zero discrete valuation ring (such as $\mathbb{Z}_\ell$),
let $\mathbb{T}$ be a commutative finite $\mathcal{O}$-torsion-free algebra, and let
$I \trianglelefteq \mathbb{T}$ be an ideal annihilated by an $\mathcal{O}$-algebra character
$\varphi : \mathbb{T} \to_{\mathcal{O}} \mathcal{O} / \mathfrak{m}_{\mathcal{O}}$ (in
particular whenever $1 \le \mathrm{length}_{\mathcal{O}}(\mathbb{T} / I)$ for a surjective
quotient $\mathcal{O} \twoheadrightarrow \mathbb{T} / I$). Then there exist a discrete valuation
ring $\mathcal{O}'$ (in the same universe as $\mathbb{T}$), an injective local
$\mathcal{O}$-algebra structure on $\mathcal{O}'$, and a genuine Hecke eigencharacter
$\lambda_f : \mathbb{T} \to_{\mathcal{O}} \mathcal{O}'$ mapping every $t \in I$ into
$\mathfrak{m}_{\mathcal{O}'}$. -/
theorem exists_dvr_extension_cuspidal_eigencharacter {𝒪 : Type u} {𝕋 : Type v} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    [Module.Finite 𝒪 𝕋] [Module.IsTorsionFree 𝒪 𝕋]
    {I : Ideal 𝕋} (φ : 𝕋 →ₐ[𝒪] (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪))
    (hI : ∀ t ∈ I, φ t = 0) :
    ∃ (𝒪' : Type v) (_ : CommRing 𝒪') (_ : IsDomain 𝒪') (_ : IsDiscreteValuationRing 𝒪')
      (_ : Algebra 𝒪 𝒪') (lam : 𝕋 →ₐ[𝒪] 𝒪'),
      Function.Injective (algebraMap 𝒪 𝒪') ∧
      (∀ r ∈ IsLocalRing.maximalIdeal 𝒪, algebraMap 𝒪 𝒪' r ∈ IsLocalRing.maximalIdeal 𝒪') ∧
      (∀ t ∈ I, lam t ∈ IsLocalRing.maximalIdeal 𝒪') := by
  classical
  let _ : Field (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal 𝒪)
  let 𝔪 : Ideal 𝕋 := RingHom.ker φ.toRingHom
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨algebraMap 𝒪 𝕋 r, by rw [φ.commutes]; rfl⟩
  have _ : 𝔪.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔪 <|
    (Ideal.quotientKerAlgEquivOfSurjective (f := φ) hφ_surj).toRingEquiv.toMulEquiv.isField
      (Field.toIsField (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪))
  have hI_le : I ≤ 𝔪 := fun t ht ↦ hI t ht
  obtain ⟨𝔮, h𝔮_prime, h𝔮_le, _, hinjD⟩ := exists_minimal_prime_le_of_dvr_torsionFree (𝒪 := 𝒪) 𝔪
  have _ : 𝔮.IsPrime := h𝔮_prime
  let D := 𝕋 ⧸ 𝔮
  let _ : IsDomain D := Ideal.Quotient.isDomain 𝔮
  have _ : Module.Finite 𝒪 D := Module.Finite.of_surjective (Ideal.Quotient.mkₐ 𝒪 𝔮).toLinearMap
    Ideal.Quotient.mk_surjective
  have _ : Algebra.IsIntegral 𝒪 D := Algebra.IsIntegral.of_finite 𝒪 D
  let K := FractionRing 𝒪
  let L := FractionRing D
  let fKL : K →+* L :=
    IsLocalization.map (M := nonZeroDivisors 𝒪) (T := nonZeroDivisors D) L (algebraMap 𝒪 D)
      (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff (algebraMap 𝒪 D) hinjD).mpr (nonZeroDivisors.ne_zero hx)))
  let _ : Algebra K L := fKL.toAlgebra
  have _ : IsScalarTower 𝒪 K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap 𝒪 L r = fKL (algebraMap 𝒪 K r)
    rw [IsScalarTower.algebraMap_apply 𝒪 D L]
    exact (IsLocalization.map_eq (M := nonZeroDivisors 𝒪) (T := nonZeroDivisors D) _ r).symm
  have _ : Module.Finite K L := finiteDimensional_fractionRing_of_finite hinjD
  have _ : CharZero K := IsFractionRing.charZero 𝒪
  have _ : Algebra.IsSeparable K L := inferInstance
  let C := integralClosure 𝒪 L
  have _ : IsDedekindDomain C := integralClosure.isDedekindDomain 𝒪 K L
  let ιDC : D →ₐ[𝒪] C :=
    { toFun := fun d ↦ ⟨algebraMap D L d,
        IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := 𝒪) d)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _),
      commutes' := fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply 𝒪 D L r).symm }
  have hιDC_inj : Function.Injective ιDC := fun _ _ h ↦
    IsFractionRing.injective D L (congrArg Subtype.val h)
  let _ : Algebra D C := ιDC.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral D C := ⟨fun c ↦
    IsIntegral.tower_top (R := 𝒪) (A := D) (B := C) (IsIntegralClosure.isIntegral 𝒪 L c)⟩
  let φD : D →ₐ[𝒪] (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) :=
    Ideal.Quotient.liftₐ 𝔮 φ fun t ht ↦ h𝔮_le ht
  have hφD_surj : Function.Surjective φD := fun q ↦ by
    obtain ⟨t, rfl⟩ := hφ_surj q
    exact ⟨Ideal.Quotient.mk 𝔮 t, rfl⟩
  let 𝔪D : Ideal D := RingHom.ker φD.toRingHom
  have _ : 𝔪D.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔪D <|
    (Ideal.quotientKerAlgEquivOfSurjective (f := φD) hφD_surj).toRingEquiv.toMulEquiv.isField
      (Field.toIsField (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪))
  have hker_le : RingHom.ker (algebraMap D C) ≤ 𝔪D := by
    change RingHom.ker ιDC.toRingHom ≤ 𝔪D
    rw [(RingHom.injective_iff_ker_eq_bot ιDC.toRingHom).mp hιDC_inj]
    exact bot_le
  obtain ⟨𝔓, h𝔓_max, h𝔓_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (R := D) (S := C)
    𝔪D hker_le
  have _ : 𝔓.IsMaximal := h𝔓_max
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hϖ_mem_𝔪D : algebraMap 𝒪 D ϖ ∈ 𝔪D := by
    change φD (Ideal.Quotient.mk 𝔮 (algebraMap 𝒪 𝕋 ϖ)) = 0
    change φ (algebraMap 𝒪 𝕋 ϖ) = 0
    rw [φ.commutes]
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) ϖ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self ϖ
  have hunder_mem : ∀ x : D, x ∈ 𝔪D → ιDC x ∈ 𝔓 := fun x hx ↦
    Ideal.mem_comap.mp (h𝔓_under.symm ▸ hx : x ∈ Ideal.under D 𝔓)
  have h𝔓_ne_bot : 𝔓 ≠ ⊥ := fun hbot ↦ by
    have hmem : ιDC (algebraMap 𝒪 D ϖ) ∈ 𝔓 := hunder_mem _ hϖ_mem_𝔪D
    rw [hbot, Ideal.mem_bot] at hmem
    exact hϖ.ne_zero ((injective_iff_map_eq_zero (algebraMap 𝒪 D)).mp hinjD ϖ
      (hιDC_inj (by rwa [map_zero])))
  let 𝒪' := Localization.AtPrime 𝔓
  have _ : IsDiscreteValuationRing 𝒪' :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C h𝔓_ne_bot 𝒪'
  let lam : 𝕋 →ₐ[𝒪] 𝒪' :=
    ((IsScalarTower.toAlgHom 𝒪 C 𝒪').comp ιDC).comp (Ideal.Quotient.mkₐ 𝒪 𝔮)
  have hinj_𝒪' : Function.Injective (algebraMap 𝒪 𝒪') := by
    have heq : algebraMap 𝒪 𝒪' = (algebraMap C 𝒪').comp (ιDC.toRingHom.comp (algebraMap 𝒪 D)) := by
      ext r
      change algebraMap 𝒪 𝒪' r = algebraMap C 𝒪' (ιDC (algebraMap 𝒪 D r))
      rw [ιDC.commutes, ← IsScalarTower.algebraMap_apply 𝒪 C 𝒪']
    rw [heq]
    exact (IsLocalization.injective 𝒪' 𝔓.primeCompl_le_nonZeroDivisors).comp
      (hιDC_inj.comp hinjD)
  refine ⟨𝒪', inferInstance, inferInstance, inferInstance, inferInstance, lam, hinj_𝒪', ?_, ?_⟩
  · intro r hr
    have hr_𝔪D : algebraMap 𝒪 D r ∈ 𝔪D := by
      change φ (algebraMap 𝒪 𝕋 r) = 0
      rw [φ.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
    have hr_C : algebraMap 𝒪 C r ∈ 𝔓 := by
      simpa only [ιDC.commutes] using hunder_mem _ hr_𝔪D
    rw [IsScalarTower.algebraMap_apply 𝒪 C 𝒪']
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff 𝒪' 𝔓 _).mpr hr_C
  · intro t ht
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff 𝒪' 𝔓 _).mpr
      (hunder_mem _ (hI_le ht))

end MinimalPrimeAndGoingUp

/-! ### 2. Split Mod-`ϖ^m` Lifting, Primitive Eigenforms, and Norm-Sum Congruence Depth -/

section SplitAndNormSumLifting

variable {𝒪 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable [CommRing 𝕋] [Algebra 𝒪 𝕋]

/-- **Split / diagonalizable mod-$\varpi^m$ cuspidal eigencharacter lifting**:
if $\mathbb{T} \simeq_{\mathcal{O}} \mathcal{O}^r$ splits over a DVR $\mathcal{O}$ with
uniformizer $\varpi$, and $I \trianglelefteq \mathbb{T}$ satisfies surjectivity of
$\mathcal{O} \twoheadrightarrow \mathbb{T} / I$ together with
$I \cap \mathcal{O} \subseteq (\varpi^m)$ ($m \ge 1$), then there exists a unique coordinate
eigencharacter $\lambda_f : \mathbb{T} \to_{\mathcal{O}} \mathcal{O}$ mapping every $t \in I$
into $(\varpi^m)$. -/
theorem exists_split_cuspidal_eigencharacter_mod_pow {r : ℕ}
    (e : 𝕋 ≃ₐ[𝒪] (Fin r → 𝒪)) {I : Ideal 𝕋} {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (hsurj : Function.Surjective (algebraMap 𝒪 (𝕋 ⧸ I)))
    {m : ℕ} (hm : 1 ≤ m) (hle : I.comap (algebraMap 𝒪 𝕋) ≤ Ideal.span {ϖ ^ m}) :
    ∃! j : Fin r,
      ∀ t ∈ I, ϖ ^ m ∣ ((Pi.evalAlgHom 𝒪 (fun _ : Fin r ↦ 𝒪) j).comp e.toAlgHom) t := by
  classical
  let proj (j : Fin r) : 𝕋 →ₐ[𝒪] 𝒪 := (Pi.evalAlgHom 𝒪 (fun _ : Fin r ↦ 𝒪) j).comp e.toAlgHom
  let Ij (j : Fin r) : Ideal 𝒪 := Ideal.map (proj j).toRingHom I
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝒪) ∈ Ideal.span {ϖ ^ m} := hle (by rw [htop]; exact Submodule.mem_top)
    rw [Ideal.mem_span_singleton] at h1
    exact hϖ.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self ϖ (by omega)) h1))
  have hex : ∃ j : Fin r, Ij j ≠ ⊤ := by
    by_contra hall
    push Not at hall
    have h1 : (1 : 𝕋) ∈ I := by
      have he1 : ∀ j : Fin r, ∃ t ∈ I, e t j = 1 := fun j ↦ by
        have hmem : (1 : 𝒪) ∈ Ij j := hall j ▸ Submodule.mem_top
        have hpsurj : Function.Surjective (proj j).toRingHom := fun x ↦
          ⟨e.symm (fun _ ↦ x), by simp [proj]⟩
        rw [Ideal.mem_map_iff_of_surjective _ hpsurj] at hmem
        exact hmem
      choose t ht_mem ht_eq using he1
      have hsum : (∑ j : Fin r, e.symm (Pi.single j 1) * t j) = 1 := by
        apply e.injective
        ext k
        simp only [map_sum, map_mul, map_one, AlgEquiv.apply_symm_apply, Finset.sum_apply,
          Pi.mul_apply, Pi.one_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ht_eq k]
      rw [← hsum]
      exact I.sum_mem fun j _ ↦ I.mul_mem_left _ (ht_mem j)
    exact hI_ne_top ((Ideal.eq_top_iff_one I).mpr h1)
  have huniq : ∀ j₁ j₂ : Fin r, Ij j₁ ≠ ⊤ → Ij j₂ ≠ ⊤ → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂
    by_contra hne
    have hle₁ : Ij j₁ ≤ IsLocalRing.maximalIdeal 𝒪 := IsLocalRing.le_maximalIdeal h₁
    have hle₂ : Ij j₂ ≤ IsLocalRing.maximalIdeal 𝒪 := IsLocalRing.le_maximalIdeal h₂
    let k := 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪
    let mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪)
    let f : 𝕋 →+* (k × k) := (mk.comp (proj j₁).toRingHom).prod (mk.comp (proj j₂).toRingHom)
    have hf_I : ∀ t ∈ I, f t = 0 := fun t ht ↦ Prod.ext
      (Ideal.Quotient.eq_zero_iff_mem.mpr (hle₁ (Ideal.mem_map_of_mem _ ht)))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (hle₂ (Ideal.mem_map_of_mem _ ht)))
    let t₀ : 𝕋 := e.symm (Pi.single j₁ 1)
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk I t₀)
    have hdiff : algebraMap 𝒪 𝕋 c - t₀ ∈ I := Ideal.Quotient.eq.mp hc
    have hf0 := hf_I _ hdiff
    have h1 := congrArg Prod.fst hf0
    have h2 := congrArg Prod.snd hf0
    have hp1 : proj j₁ t₀ = 1 := by
      change e (e.symm (Pi.single j₁ 1)) j₁ = 1
      rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
    have hp2 : proj j₂ t₀ = 0 := by
      change e (e.symm (Pi.single j₁ 1)) j₂ = 0
      rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hne)]
    change mk (proj j₁ (algebraMap 𝒪 𝕋 c - t₀)) = 0 at h1
    change mk (proj j₂ (algebraMap 𝒪 𝕋 c - t₀)) = 0 at h2
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hp1, map_sub,
      map_one, sub_eq_zero] at h1
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hp2, sub_zero] at h2
    exact zero_ne_one (h2.symm.trans h1)
  obtain ⟨j₀, hj₀⟩ := hex
  have hother : ∀ j : Fin r, j ≠ j₀ → Ij j = ⊤ := fun j hne ↦ by
    by_contra hnt
    exact hne (huniq j j₀ hnt hj₀)
  have hIj₀_le : Ij j₀ ≤ Ideal.span {ϖ ^ m} := by
    intro y hy
    have hpsurj : Function.Surjective (proj j₀).toRingHom := fun x ↦
      ⟨e.symm (fun _ ↦ x), by simp [proj]⟩
    rw [Ideal.mem_map_iff_of_surjective _ hpsurj] at hy
    obtain ⟨t, htI, rfl⟩ := hy
    have hother_one : ∀ j : Fin r, j ≠ j₀ → ∃ u ∈ I, e u j = 1 := fun j hne ↦ by
      have hmem : (1 : 𝒪) ∈ Ij j := hother j hne ▸ Submodule.mem_top
      have hps : Function.Surjective (proj j).toRingHom := fun x ↦
        ⟨e.symm (fun _ ↦ x), by simp [proj]⟩
      rw [Ideal.mem_map_iff_of_surjective _ hps] at hmem
      exact hmem
    let w : 𝕋 := e.symm (Pi.single j₀ 1) * t +
      ∑ j ∈ Finset.univ.erase j₀, e.symm (Pi.single j (e t j₀)) *
        (if hne : j = j₀ then 0 else (hother_one j hne).choose)
    have hwI : w ∈ I := by
      refine I.add_mem (I.mul_mem_left _ htI) (I.sum_mem fun j hj ↦ ?_)
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      split_ifs with h
      · exact absurd h hne
      · exact I.mul_mem_left _ (hother_one j hne).choose_spec.1
    have hw_eq : w = algebraMap 𝒪 𝕋 (proj j₀ t) := by
      apply e.injective
      ext k
      simp only [w, map_add, map_sum, map_mul, AlgEquiv.apply_symm_apply, Pi.add_apply,
        Finset.sum_apply, Pi.mul_apply, AlgEquiv.commutes]
      by_cases hk : k = j₀
      · subst hk
        rw [Pi.single_eq_same, one_mul, Finset.sum_eq_zero, add_zero]
        · rfl
        · intro j hj; rw [Pi.single_eq_of_ne (Ne.symm (Finset.mem_erase.mp hj).1), zero_mul]
      · rw [Pi.single_eq_of_ne hk, zero_mul, zero_add, Finset.sum_eq_single k]
        · rw [Pi.single_eq_same]; split_ifs
          rw [(hother_one k hk).choose_spec.2, mul_one]; rfl
        · intro j _ hjk; rw [Pi.single_eq_of_ne (Ne.symm hjk), zero_mul]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hnot
    rw [hw_eq] at hwI
    exact hle hwI
  refine ⟨j₀, fun t ht ↦ Ideal.mem_span_singleton.mp (hIj₀_le (Ideal.mem_map_of_mem _ ht)), ?_⟩
  intro j hj
  have hle_j : Ij j ≤ Ideal.span {ϖ ^ m} := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    exact Ideal.mem_span_singleton.mpr (hj t ht)
  have hj_ne_top : Ij j ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : 𝒪) ∈ Ideal.span {ϖ ^ m} := hle_j (htop ▸ Submodule.mem_top)
    rw [Ideal.mem_span_singleton] at h1
    exact hϖ.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self ϖ (by omega)) h1))
  exact huniq j j₀ hj_ne_top hj₀

/-- **Split mod-$\varpi^m$ primitive cuspidal eigenform lifting**:
on a finite free cuspidal lattice $S = \ker(\mathrm{ct})$ whose Hecke ring splits as
$\mathbb{T}_{\mathrm{cusp}} \simeq_{\mathcal{O}} \mathcal{O}^r$, whenever
$\eta_{\mathrm{Eis}} \subseteq (\varpi^m)$ ($m \ge 1$), there exist a genuine cuspidal
eigencharacter $\lambda_f : \mathbb{T}_{\mathrm{cusp}} \to_{\mathcal{O}} \mathcal{O}$ and a
nonzero primitive cuspidal Hecke eigenform $f \in S$ ($f \neq 0$, $\varpi \nmid f$,
$T_i|_S f = \lambda_f(T_i|_S) f$) satisfying
$$\varpi^m \mid (\lambda_f(T_i|_S) - \lambda_{\mathrm{Eis}}(i)) \qquad \forall i \in \iota.$$ -/
theorem exists_split_primitive_cuspidal_eigenform_mod_pow
    {M B : Type*} [AddCommGroup M] [Module 𝒪 M] [AddCommGroup B] [Module 𝒪 B]
    {ct : M →ₗ[𝒪] B} {ι : Type*} {T_op : ι → (M →ₗ[𝒪] M)}
    {hpres : Congruence.IsCuspidalPreserving ct T_op}
    {hcomm : Congruence.IsCommutingFamily T_op}
    [Module.Finite 𝒪 (Congruence.cuspidalSubmodule ct)]
    [Module.Free 𝒪 (Congruence.cuspidalSubmodule ct)]
    {r : ℕ} (e : CuspidalHeckeRing ct T_op hpres hcomm ≃ₐ[𝒪] (Fin r → 𝒪))
    {eig : ι → 𝒪} {ϖ : 𝒪} (hϖ : Irreducible ϖ) {m : ℕ} (hm : 1 ≤ m)
    (hle : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {ϖ ^ m}) :
    ∃ (lam : CuspidalHeckeRing ct T_op hpres hcomm →ₐ[𝒪] 𝒪)
      (f : Congruence.cuspidalSubmodule ct),
      f ≠ 0 ∧ (∀ y : Congruence.cuspidalSubmodule ct, f ≠ ϖ • y) ∧
      (∀ t : CuspidalHeckeRing ct T_op hpres hcomm, t • f = lam t • f) ∧
      (∀ i : ι, ϖ ^ m ∣ (lam (cuspidalHeckeRingGen ct T_op hpres hcomm i) - eig i)) := by
  let 𝕋 := CuspidalHeckeRing ct T_op hpres hcomm
  let I := cuspidalEisensteinIdeal ct T_op hpres hcomm eig
  have _ : Module.Finite 𝒪 𝕋 := Module.Finite.equiv e.symm.toLinearEquiv
  have hcomap : I.comap (algebraMap 𝒪 𝕋) ≤ Ideal.span {ϖ ^ m} := by
    rwa [comap_cuspidalEisensteinIdeal]
  obtain ⟨j₀, hj₀, _⟩ := exists_split_cuspidal_eigencharacter_mod_pow e hϖ
    (algebraMap_quotient_cuspidalEisensteinIdeal_surjective (hcomm := hcomm) eig) hm hcomap
  let lam : 𝕋 →ₐ[𝒪] 𝒪 := (Pi.evalAlgHom 𝒪 (fun _ : Fin r ↦ 𝒪) j₀).comp e.toAlgHom
  obtain ⟨f, hf_ne, hf_prim, hf_eig⟩ :=
    dvr_algHom_exists_primitive_eigenform (𝒪 := 𝒪) (𝕋 := 𝕋) (M := Congruence.cuspidalSubmodule ct)
      hϖ lam
  refine ⟨lam, f, hf_ne, hf_prim, hf_eig, fun i ↦ ?_⟩
  have hgen : cuspidalHeckeRingGen ct T_op hpres hcomm i - algebraMap 𝒪 𝕋 (eig i) ∈ I := by
    rw [show I = Ideal.span _ from cuspidalEisensteinIdeal_def eig]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hdvd : ϖ ^ m ∣ lam (cuspidalHeckeRingGen ct T_op hpres hcomm i - algebraMap 𝒪 𝕋 (eig i)) :=
    hj₀ _ hgen
  simpa only [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply] using hdvd

/-- **Cayley--Hamilton / norm-sum congruence depth bound**:
for any injective $\mathcal{O}$-algebra spectral embedding
$\Phi : \mathbb{T} \hookrightarrow \mathcal{O}^r$ and any ideal $I \trianglelefteq \mathbb{T}$,
every $t \in I$ satisfies $\prod_{j} \Phi(t)_j \in I \cap \mathcal{O}$, and therefore
$$\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (I \cap \mathcal{O})) \le
    \sum_{j : \mathrm{Fin}\,r} v_{\mathcal{O}}(\Phi(t)_j).$$ -/
theorem length_quot_le_sum_addVal_of_injective_pi {r : ℕ}
    (Φ : 𝕋 →ₐ[𝒪] (Fin r → 𝒪)) (hΦ : Function.Injective Φ)
    (I : Ideal 𝕋) {t : 𝕋} (ht : t ∈ I) :
    (∏ j : Fin r, Φ t j) ∈ I.comap (algebraMap 𝒪 𝕋) ∧
      Module.length 𝒪 (𝒪 ⧸ I.comap (algebraMap 𝒪 𝕋)) ≤
        ∑ j : Fin r, IsDiscreteValuationRing.addVal 𝒪 (Φ t j) := by
  have hprod_zero : (∏ j : Fin r, (t - algebraMap 𝒪 𝕋 (Φ t j))) = 0 := by
    apply hΦ
    ext k
    rw [map_prod, map_zero, Finset.prod_apply, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [map_sub, Φ.commutes, Pi.sub_apply]
    exact sub_self _
  have hmod : Ideal.Quotient.mk I (∏ j : Fin r, (t - algebraMap 𝒪 𝕋 (Φ t j))) =
      Ideal.Quotient.mk I (∏ j : Fin r, (-algebraMap 𝒪 𝕋 (Φ t j))) := by
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_sub, map_neg]
  rw [hprod_zero, map_zero] at hmod
  have hmem_neg : (∏ j : Fin r, (-algebraMap 𝒪 𝕋 (Φ t j))) ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hmod.symm
  have hneg_pull : (∏ j : Fin r, (-algebraMap 𝒪 𝕋 (Φ t j))) =
      (-1 : 𝕋) ^ r * algebraMap 𝒪 𝕋 (∏ j : Fin r, Φ t j) := by
    rw [Finset.prod_neg, map_prod, Finset.card_univ, Fintype.card_fin]
  rw [hneg_pull] at hmem_neg
  have hmem_prod : algebraMap 𝒪 𝕋 (∏ j : Fin r, Φ t j) ∈ I := by
    have hmul := I.mul_mem_left ((-1 : 𝕋) ^ r) hmem_neg
    rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  refine ⟨hmem_prod, ?_⟩
  have hle : Ideal.span {∏ j : Fin r, Φ t j} ≤ I.comap (algebraMap 𝒪 𝕋) :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr hmem_prod
  calc Module.length 𝒪 (𝒪 ⧸ I.comap (algebraMap 𝒪 𝕋))
      ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {∏ j : Fin r, Φ t j}) :=
        Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
    _ = IsDiscreteValuationRing.addVal 𝒪 (∏ j : Fin r, Φ t j) :=
        dvr_length_quotient_span_eq_addVal_all _
    _ = ∑ j : Fin r, IsDiscreteValuationRing.addVal 𝒪 (Φ t j) :=
        addVal_finset_prod Finset.univ _

/-- Single-branch ($r = 1$) corollary of `length_quot_le_sum_addVal_of_injective_pi`:
if $\Phi : \mathbb{T} \hookrightarrow \mathcal{O}^1$ is injective and
$I \cap \mathcal{O} \subseteq (\varpi^m)$, then $\varpi^m \mid \Phi(t)_0$ for every $t \in I$. -/
theorem single_branch_mod_pow_of_injective_pi (Φ : 𝕋 →ₐ[𝒪] (Fin 1 → 𝒪))
    (hΦ : Function.Injective Φ) (I : Ideal 𝕋) {ϖ : 𝒪} {m : ℕ}
    (hle : I.comap (algebraMap 𝒪 𝕋) ≤ Ideal.span {ϖ ^ m}) {t : 𝕋} (ht : t ∈ I) :
    ϖ ^ m ∣ Φ t 0 := by
  have hmem := (length_quot_le_sum_addVal_of_injective_pi Φ hΦ I ht).1
  rw [Fin.prod_univ_one] at hmem
  exact Ideal.mem_span_singleton.mp (hle hmem)

end SplitAndNormSumLifting

/-! ### 3. Master Unconditional Unitary $U(3)$ Eisenstein Congruence Lower-Bound Theorems -/

section MasterCongruenceTheorems

/-- **Master Klingen / Borel Unitary Eisenstein Congruence Lower Bound**:
over $\mathbb{Z}_\ell$, given an Eisenstein eigenform $E$ with Klingen constant term
$\mathrm{ct}(E) = (u \cdot L(1 - k, \chi)) \cdot b_0$ ($u \in \mathbb{Z}_\ell^\times$), boundary
lift $E_{\mathrm{lift}}$, and unit interior coefficient $c_\beta(E) \in \mathbb{Z}_\ell^\times$:
1. $v_\ell(L(1 - k, \chi)) \le
     \mathrm{length}_{\mathbb{Z}_\ell}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$;
2. for every $1 \le m \le v_\ell(L(1 - k, \chi))$, the quotient
   $\mathbb{T}_{\mathrm{cusp}} / (\ell^m, I_{\mathrm{Eis}})$ is nontrivial of exact length $m$ and
   admits a surjective mod-$\ell^m$ Hecke character matching $\lambda_{\mathrm{Eis}}$;
3. whenever the cuspidal lattice $S = \ker(\mathrm{ct})$ is finite free over $\mathbb{Z}_\ell$ and
   $1 \le v_\ell(L(1 - k, \chi))$, there exist a finite-type DVR extension
   $\mathcal{O}' / \mathbb{Z}_\ell$ and a genuine cuspidal eigencharacter
   $\lambda_f : \mathbb{T}_{\mathrm{cusp}} \to_{\mathbb{Z}_\ell} \mathcal{O}'$ congruent to
   $\lambda_{\mathrm{Eis}}$ modulo $\mathfrak{m}_{\mathcal{O}'}$;
4. if moreover $\mathbb{T}_{\mathrm{cusp}} \simeq_{\mathbb{Z}_\ell} \mathbb{Z}_\ell^r$ splits,
   then for every $1 \le m \le v_\ell(L(1 - k, \chi))$ there exist a cuspidal eigencharacter
   $\lambda_f : \mathbb{T}_{\mathrm{cusp}} \to_{\mathbb{Z}_\ell} \mathbb{Z}_\ell$ and a nonzero
   primitive cuspidal eigenform $f \in S$ agreeing with $\lambda_{\mathrm{Eis}}$ modulo $\ell^m$.
-/
theorem unitary_klingen_eisenstein_congruence_lower_bound {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} [NeZero N]
    {k : ℕ} {χ : DirichletCharacter ℚ N}
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den)
    {M : Type u} {B Idx : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup B] [Module ℤ_[ℓ] B]
    {ct : M →ₗ[ℤ_[ℓ]] B} {ι : Type*} {T_op : ι → (M →ₗ[ℤ_[ℓ]] M)}
    {hpres : Congruence.IsCuspidalPreserving ct T_op}
    {hcomm : Congruence.IsCommutingFamily T_op}
    [Module.Finite ℤ_[ℓ] (Congruence.cuspidalSubmodule ct)]
    [Module.Free ℤ_[ℓ] (Congruence.cuspidalSubmodule ct)]
    (coeffPair : M →ₗ[ℤ_[ℓ]] (Idx → ℤ_[ℓ])) {eig : ι → ℤ_[ℓ]} {u : ℤ_[ℓ]} (hu : IsUnit u)
    {E E_lift : M} {b₀ : B}
    (hE_eig : Congruence.IsHeckeEigenform T_op eig E)
    (hE_ct : ct E = (u * padicLValueInt ℓ k χ hint) • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀)
    {β : Idx} (hunit : IsUnit (coeffPair E β)) :
    let 𝕋 := CuspidalHeckeRing ct T_op hpres hcomm
    let I := cuspidalEisensteinIdeal ct T_op hpres hcomm eig
    padicValLValue ℓ k χ hint ≤ Module.length ℤ_[ℓ] (𝕋 ⧸ I) ∧
      (∀ (m : ℕ), 1 ≤ m → (m : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        let Qm := 𝕋 ⧸ (Ideal.span {algebraMap ℤ_[ℓ] 𝕋 ((ℓ : ℤ_[ℓ]) ^ m)} ⊔ I)
        Nontrivial Qm ∧ Module.length ℤ_[ℓ] Qm = (m : ℕ∞)) ∧
      ((1 : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        ∃ (𝒪' : Type u) (_ : CommRing 𝒪') (_ : IsDomain 𝒪') (_ : IsDiscreteValuationRing 𝒪')
          (_ : Algebra ℤ_[ℓ] 𝒪') (lam : 𝕋 →ₐ[ℤ_[ℓ]] 𝒪'),
          Function.Injective (algebraMap ℤ_[ℓ] 𝒪') ∧
          (∀ r ∈ IsLocalRing.maximalIdeal ℤ_[ℓ],
            algebraMap ℤ_[ℓ] 𝒪' r ∈ IsLocalRing.maximalIdeal 𝒪') ∧
          (∀ i : ι, lam (cuspidalHeckeRingGen ct T_op hpres hcomm i) -
            algebraMap ℤ_[ℓ] 𝒪' (eig i) ∈ IsLocalRing.maximalIdeal 𝒪')) ∧
      (∀ (r : ℕ) (_ : 𝕋 ≃ₐ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ])) (m : ℕ),
        1 ≤ m → (m : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        ∃ (lam : 𝕋 →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) (f : Congruence.cuspidalSubmodule ct),
          f ≠ 0 ∧ (∀ y : Congruence.cuspidalSubmodule ct, f ≠ (ℓ : ℤ_[ℓ]) • y) ∧
          (∀ t : 𝕋, t • f = lam t • f) ∧
          (∀ i : ι, (ℓ : ℤ_[ℓ]) ^ m ∣
            (lam (cuspidalHeckeRingGen ct T_op hpres hcomm i) - eig i))) := by
  intro 𝕋 I
  obtain ⟨hlen, hmod⟩ := padicValLValue_le_length_cuspidalHeckeQuot (hcomm' := hcomm) hint coeffPair
    hu hE_eig hE_ct hlift_ct hbdry_eig hunit
  have hle_u : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤
      Ideal.span {u * padicLValueInt ℓ k χ hint} :=
    Congruence.eisensteinCongruenceIdeal_le_span_of_isUnit hpres coeffPair hE_eig hE_ct hlift_ct
      hbdry_eig hunit
  have hπ : Irreducible (ℓ : ℤ_[ℓ]) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    exact PadicInt.maximalIdeal_eq_span_p
  have hval_u : IsDiscreteValuationRing.addVal ℤ_[ℓ] (u * padicLValueInt ℓ k χ hint) =
      padicValLValue ℓ k χ hint := by
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu,
      zero_add, padicValLValue_def]
  have _ : Module.Finite ℤ_[ℓ] (Congruence.cuspidalHeckeAlgebra ct T_op hpres) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian
      (Congruence.cuspidalHeckeAlgebra ct T_op hpres).toSubmodule)
  have _ : Module.Finite ℤ_[ℓ] 𝕋 :=
    Module.Finite.equiv (cuspidalHeckeRingEquivAlgebra (ct := ct) (T_op := T_op) (hpres := hpres)
      (hcomm := hcomm)).symm.toLinearEquiv
  have _ : Module.IsTorsionFree ℤ_[ℓ] 𝕋 :=
    (Module.isTorsionFree_iff_smul_eq_zero).mpr fun {r} {t} hrt ↦ by
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        apply eq_of_smul_eq_smul (α := Congruence.cuspidalSubmodule ct)
        intro s
        have hs : r • (t • s) = 0 := by rw [← smul_assoc, hrt, zero_smul]
        rw [zero_smul]
        exact (smul_eq_zero.mp hs).resolve_left hr
  refine ⟨hlen, fun m hm1 hm_le ↦ ⟨(hmod m hm1 hm_le).1, (hmod m hm1 hm_le).2.1⟩, fun h1 ↦ ?_,
    fun r e m hm1 hm_le ↦ ?_⟩
  · have h1' : ((1 : ℕ) : ℕ∞) ≤ padicValLValue ℓ k χ hint := by simpa using h1
    obtain ⟨_, _, φ, _, hφ_gen⟩ := hmod 1 le_rfl h1'
    let eMax : (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1}) ≃ₐ[ℤ_[ℓ]]
        (ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ]) :=
      Ideal.quotientEquivAlgOfEq ℤ_[ℓ] (by rw [pow_one, PadicInt.maximalIdeal_eq_span_p])
    let φMax : 𝕋 →ₐ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ]) := eMax.toAlgHom.comp φ
    have hI_zero : ∀ t ∈ I, φMax t = 0 := by
      intro t ht
      rw [show I = Ideal.span _ from cuspidalEisensteinIdeal_def eig] at ht
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
      · rintro _ ⟨i, rfl⟩
        dsimp only [φMax, AlgHom.comp_apply]
        rw [map_sub, hφ_gen i, φ.commutes]
        change eMax (Ideal.Quotient.mk _ (eig i) - Ideal.Quotient.mk _ (eig i)) = 0
        rw [sub_self, map_zero]
      · exact map_zero φMax
      · intro x y _ _ hx hy
        rw [map_add, hx, hy, add_zero]
      · intro a x _ hx
        rw [smul_eq_mul, map_mul, hx, mul_zero]
    obtain ⟨𝒪', hR, hD, hDVR, hA, lam, hinj, hloc, hlam_I⟩ :=
      exists_dvr_extension_cuspidal_eigencharacter φMax hI_zero
    refine ⟨𝒪', hR, hD, hDVR, hA, lam, hinj, hloc, fun i ↦ ?_⟩
    have hgen : cuspidalHeckeRingGen ct T_op hpres hcomm i - algebraMap ℤ_[ℓ] 𝕋 (eig i) ∈ I := by
      rw [show I = Ideal.span _ from cuspidalEisensteinIdeal_def eig]
      exact Ideal.subset_span ⟨i, rfl⟩
    simpa only [map_sub, lam.commutes] using hlam_I _ hgen
  · have hdvd : (ℓ : ℤ_[ℓ]) ^ m ∣ u * padicLValueInt ℓ k χ hint := by
      rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow, hval_u]
      exact hm_le
    have hle_pow : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤
        Ideal.span {(ℓ : ℤ_[ℓ]) ^ m} :=
      hle_u.trans (Ideal.span_singleton_le_span_singleton.mpr hdvd)
    exact exists_split_primitive_cuspidal_eigenform_mod_pow e hπ hm1 hle_pow

/-- **Master Definite Unitary $U(3)$ Algebraic Modular Form Congruence Lower Bound**:
for any nonempty finite class set $(I, \Gamma)$ with stabilizer common multiple $M$ ($\ell \nmid M$)
whose rational mass satisfies `classSetMassRat I Γ = c * dirichletLValueNegInt k χ` for an
$\ell$-adic unit $c \in \mathbb{Q}^\times$, and any commuting family of mass-balanced
$\mathbb{Z}_\ell$-Hecke kernels $K_h$ with constant row sums $\lambda_{\mathrm{Eis}}(h)$, the
cuspidal Hecke ring $\mathbb{T}_{\mathrm{cusp}}$ acting on the Petersson-orthogonal lattice
$S = \mathbf{1}^\perp$ satisfies ALL four conclusions unconditionally (with automatic
finite-freeness of $S$ over $\mathbb{Z}_\ell$). -/
theorem unitary_definite_eisenstein_congruence_lower_bound {I : Type u} [Fintype I] [Nonempty I]
    {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} [NeZero N] {k : ℕ} {χ : DirichletCharacter ℚ N}
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den)
    {M : ℕ} (hM : ∀ i : I, Fintype.card (Γ i) ∣ M) (hM_ndvd : ¬ ℓ ∣ M)
    {c : ℚ} (hc_den : ¬ ℓ ∣ c.den) (hc_num : ¬ ℓ ∣ c.num.natAbs)
    (hmass_L : classSetMassRat I Γ = c * dirichletLValueNegInt k χ)
    {ℋ : Type*} (K : ℋ → I → I → ℤ_[ℓ]) (eig : ℋ → ℤ_[ℓ])
    (hbal : ∀ (h : ℋ) (i j : I),
      ((M / Fintype.card (Γ i) : ℕ) : ℤ_[ℓ]) * K h i j =
        ((M / Fintype.card (Γ j) : ℕ) : ℤ_[ℓ]) * K h j i)
    (hrow : ∀ (h : ℋ) (i : I), ∑ j : I, K h i j = eig h)
    (hcomm : Congruence.IsCommutingFamily (fun h : ℋ ↦ integralHeckeCorrOp (K h))) :
    let B := scaledPeterssonBilinear ℤ_[ℓ] I Γ M
    let E : I → ℤ_[ℓ] := fun _ ↦ 1
    let T_op : ℋ → ((I → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (I → ℤ_[ℓ])) := fun h ↦ integralHeckeCorrOp (K h)
    have hE_eig : Congruence.IsHeckeEigenform T_op eig E := fun h ↦
      funext fun i ↦ by simp only [T_op, E, integralHeckeCorrOp_apply, mul_one, Pi.smul_apply,
        smul_eq_mul, hrow h i]
    have hB_eig : ∀ h x, B E (T_op h x) = eig h * B E x :=
      bilinear_eig_of_adjoint B (fun h x y ↦ scaledPeterssonBilinear_integralHeckeCorrOp_symm
        (hbal h) x y) hE_eig
    let hpres := isCuspidalPreserving_of_bilinear_eig B hB_eig
    let 𝕋 := CuspidalHeckeRing (B E) T_op hpres hcomm
    let I_Eis := cuspidalEisensteinIdeal (B E) T_op hpres hcomm eig
    padicValLValue ℓ k χ hint ≤ Module.length ℤ_[ℓ] (𝕋 ⧸ I_Eis) ∧
      (∀ (m : ℕ), 1 ≤ m → (m : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        let Qm := 𝕋 ⧸ (Ideal.span {algebraMap ℤ_[ℓ] 𝕋 ((ℓ : ℤ_[ℓ]) ^ m)} ⊔ I_Eis)
        Nontrivial Qm ∧ Module.length ℤ_[ℓ] Qm = (m : ℕ∞)) ∧
      ((1 : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        ∃ (𝒪' : Type u) (_ : CommRing 𝒪') (_ : IsDomain 𝒪') (_ : IsDiscreteValuationRing 𝒪')
          (_ : Algebra ℤ_[ℓ] 𝒪') (lam : 𝕋 →ₐ[ℤ_[ℓ]] 𝒪'),
          Function.Injective (algebraMap ℤ_[ℓ] 𝒪') ∧
          (∀ r ∈ IsLocalRing.maximalIdeal ℤ_[ℓ],
            algebraMap ℤ_[ℓ] 𝒪' r ∈ IsLocalRing.maximalIdeal 𝒪') ∧
          (∀ h : ℋ, lam (cuspidalHeckeRingGen (B E) T_op hpres hcomm h) -
            algebraMap ℤ_[ℓ] 𝒪' (eig h) ∈ IsLocalRing.maximalIdeal 𝒪')) ∧
      (∀ (r : ℕ) (_ : 𝕋 ≃ₐ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ])) (m : ℕ),
        1 ≤ m → (m : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        ∃ (lam : 𝕋 →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) (f : Congruence.cuspidalSubmodule (B E)),
          f ≠ 0 ∧ (∀ y : Congruence.cuspidalSubmodule (B E), f ≠ (ℓ : ℤ_[ℓ]) • y) ∧
          (∀ t : 𝕋, t • f = lam t • f) ∧
          (∀ h : ℋ, (ℓ : ℤ_[ℓ]) ^ m ∣
            (lam (cuspidalHeckeRingGen (B E) T_op hpres hcomm h) - eig h))) := by
  intro B E T_op hE_eig hB_eig hpres 𝕋 I_Eis
  classical
  obtain ⟨hmass_int, hB_mass⟩ := scaledPeterssonBilinear_one_one_eq_mass (ℓ := ℓ) hM hM_ndvd
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let E_dual : I → ℤ_[ℓ] := fun i ↦ if i = i₀ then 1 else 0
  have hdual_val : B E E_dual = ((M / Fintype.card (Γ i₀) : ℕ) : ℤ_[ℓ]) := by
    simp only [B, E, E_dual, scaledPeterssonBilinear_apply, mul_one, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiv_ndvd : ¬ ℓ ∣ (M / Fintype.card (Γ i₀)) := fun hd ↦
    hM_ndvd (dvd_trans hd (Nat.div_dvd_of_dvd (hM i₀)))
  have hdual_unit : IsUnit (B E E_dual) := by
    rw [hdual_val]
    exact PadicInt.isUnit_natCast_iff.mpr hdiv_ndvd
  obtain ⟨uD, huD⟩ := hdual_unit
  let E_lift : I → ℤ_[ℓ] := ((uD⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • E_dual
  have hlift_ct : B E E_lift = 1 := by
    dsimp only [E_lift]
    rw [map_smul, smul_eq_mul, ← huD, Units.inv_mul]
  have hbdry : ∀ h : ℋ, B E (T_op h E_lift) = eig h • (1 : ℤ_[ℓ]) := fun h ↦ by
    rw [hB_eig h E_lift, hlift_ct, smul_eq_mul]
  have hmass_prod :
      padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int =
        padicIntOfRat ℓ c hc_den * padicLValueInt ℓ k χ hint := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, coe_padicIntOfRat, coe_padicIntOfRat, coe_padicLValueInt, hmass_L,
      Rat.cast_mul]
  let u : ℤ_[ℓ] := (M : ℤ_[ℓ]) * padicIntOfRat ℓ c hc_den
  have hu : IsUnit u :=
    (PadicInt.isUnit_natCast_iff.mpr hM_ndvd).mul (isUnit_padicIntOfRat_of_not_dvd hc_den hc_num)
  have hE_ct : B E E = (u * padicLValueInt ℓ k χ hint) • (1 : ℤ_[ℓ]) := by
    rw [smul_eq_mul, mul_one, hB_mass, hmass_prod]
    dsimp only [u]
    ring
  let coeffPair : (I → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (PUnit.{1} → ℤ_[ℓ]) :=
    { toFun := fun f _ ↦ f i₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hunit : IsUnit (coeffPair E PUnit.unit) := isUnit_one
  have _ : Module.Finite ℤ_[ℓ] (Congruence.cuspidalSubmodule (B E)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (Congruence.cuspidalSubmodule (B E)))
  have _ : Module.Free ℤ_[ℓ] (Congruence.cuspidalSubmodule (B E)) :=
    Module.free_of_finite_type_torsion_free'
  exact unitary_klingen_eisenstein_congruence_lower_bound (hcomm := hcomm) hint coeffPair hu hE_eig
    hE_ct hlift_ct hbdry (β := PUnit.unit) hunit

end MasterCongruenceTheorems

/-! ### 4. Closed `0`-Binder Arithmetic Realizations and Sharpness Counterexamples -/

section RealizationsAndSharpness

/-- Stabilizer family on `Fin 2` with $|\Gamma_0| = n$ and $|\Gamma_1| = 1$, giving rational
class-set mass $(n + 1) / n$. -/
def twoClassStab (n : ℕ) : Fin 2 → Type
  | 0 => Multiplicative (ZMod n)
  | 1 => PUnit

instance instGroupTwoClassStab (n : ℕ) : ∀ i : Fin 2, Group (twoClassStab n i)
  | 0 => inferInstanceAs (Group (Multiplicative (ZMod n)))
  | 1 => inferInstanceAs (Group PUnit)

instance instFintypeTwoClassStab (n : ℕ) [NeZero n] : ∀ i : Fin 2, Fintype (twoClassStab n i)
  | 0 => inferInstanceAs (Fintype (Multiplicative (ZMod n)))
  | 1 => inferInstanceAs (Fintype PUnit)

private lemma twoClassStab_card_zero (n : ℕ) [NeZero n] :
    Fintype.card (twoClassStab n 0) = n := by
  change Fintype.card (Multiplicative (ZMod n)) = n
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card n]

private lemma twoClassStab_card_one (n : ℕ) [NeZero n] :
    Fintype.card (twoClassStab n 1) = 1 :=
  Fintype.card_punit

/-- Rational class-set mass of `twoClassStab n` equals $(n + 1) / n$. -/
theorem classSetMassRat_twoClassStab (n : ℕ) [NeZero n] :
    classSetMassRat (Fin 2) (twoClassStab n) = ((n : ℚ) + 1) / (n : ℚ) := by
  rw [classSetMassRat_def, Fin.sum_univ_two, twoClassStab_card_zero, twoClassStab_card_one]
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]
  ring

/-- Mass-balanced two-class Hecke correspondence kernel `!![0, n; 1, n - 1]` with constant row
sum `n` (Eisenstein eigenvalue `n`) and cuspidal eigenvalue `-1`. -/
def twoClassHeckeKernel (R : Type*) [CommRing R] (n : ℕ) : Fin 2 → Fin 2 → R
  | 0, 0 => 0
  | 0, 1 => (n : R)
  | 1, 0 => 1
  | 1, 1 => (n : R) - 1

/-- Scaled Petersson pairing on the two-class definite unitary lattice `(Fin 2, twoClassStab n)`. -/
def twoClassBilinear (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] :
    (Fin 2 → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  scaledPeterssonBilinear ℤ_[ℓ] (Fin 2) (twoClassStab n) n

/-- Explicit evaluation formula for `twoClassBilinear`: $B(f, g) = f(0) g(0) + n f(1) g(1)$. -/
@[simp]
theorem twoClassBilinear_apply (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] (f g : Fin 2 → ℤ_[ℓ]) :
    twoClassBilinear ℓ n f g = f 0 * g 0 + (n : ℤ_[ℓ]) * f 1 * g 1 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [twoClassBilinear, scaledPeterssonBilinear_apply, Fin.sum_univ_two,
    twoClassStab_card_zero, twoClassStab_card_one, Nat.div_self hn_pos, Nat.div_one, Nat.cast_one,
    one_mul]

/-- Single-generator Hecke family on the two-class definite unitary lattice. -/
def twoClassHeckeOp (ℓ n : ℕ) [Fact ℓ.Prime] :
    PUnit.{1} → ((Fin 2 → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ])) :=
  fun _ ↦ integralHeckeCorrOp (twoClassHeckeKernel ℤ_[ℓ] n)

/-- Pointwise evaluation formula for `twoClassHeckeOp`. -/
@[simp]
theorem twoClassHeckeOp_apply (ℓ n : ℕ) [Fact ℓ.Prime] (u : PUnit.{1}) (f : Fin 2 → ℤ_[ℓ])
    (i : Fin 2) :
    twoClassHeckeOp ℓ n u f i = ∑ j : Fin 2, twoClassHeckeKernel ℤ_[ℓ] n i j * f j :=
  integralHeckeCorrOp_apply (twoClassHeckeKernel ℤ_[ℓ] n) f i

/-- Pairwise commutativity of the single-generator two-class Hecke family. -/
theorem twoClassHeckeOp_isCommutingFamily (ℓ n : ℕ) [Fact ℓ.Prime] :
    Congruence.IsCommutingFamily (twoClassHeckeOp ℓ n) :=
  fun _ _ ↦ rfl

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma twoClassHecke_setup {ℓ n : ℕ} [Fact ℓ.Prime] [NeZero n] :
    (∀ i : Fin 2, Fintype.card (twoClassStab n i) ∣ n) ∧
    (∀ (_ : PUnit.{1}) (i j : Fin 2),
      ((n / Fintype.card (twoClassStab n i) : ℕ) : ℤ_[ℓ]) * twoClassHeckeKernel ℤ_[ℓ] n i j =
        ((n / Fintype.card (twoClassStab n j) : ℕ) : ℤ_[ℓ]) *
          twoClassHeckeKernel ℤ_[ℓ] n j i) ∧
    (∀ (_ : PUnit.{1}) (i : Fin 2),
      ∑ j : Fin 2, twoClassHeckeKernel ℤ_[ℓ] n i j = (n : ℤ_[ℓ])) := by
  have hM : ∀ i : Fin 2, Fintype.card (twoClassStab n i) ∣ n := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [twoClassStab_card_zero]
    · rw [twoClassStab_card_one]; exact one_dvd n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨hM, fun _ i j ↦ ?_, fun _ i ↦ ?_⟩
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl
    · rfl
    · simp only [twoClassStab_card_zero, twoClassStab_card_one, Nat.div_self hn_pos, Nat.div_one,
        twoClassHeckeKernel, Nat.cast_one, one_mul, mul_one]
    · simp only [twoClassStab_card_zero, twoClassStab_card_one, Nat.div_self hn_pos, Nat.div_one,
        twoClassHeckeKernel, Nat.cast_one, one_mul, mul_one]
    · rfl
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      simp only [Fin.sum_univ_two, twoClassHeckeKernel, zero_add, add_sub_cancel]

/-- Cuspidal preservation of `twoClassHeckeOp ℓ n` on the orthogonal complement of `1`. -/
theorem twoClassHeckeOp_isCuspidalPreserving (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] :
    Congruence.IsCuspidalPreserving (twoClassBilinear ℓ n (fun _ ↦ 1)) (twoClassHeckeOp ℓ n) := by
  have hsetup := twoClassHecke_setup (ℓ := ℓ) (n := n)
  have hE_eig : Congruence.IsHeckeEigenform (twoClassHeckeOp ℓ n) (fun _ ↦ (n : ℤ_[ℓ]))
      (fun _ ↦ 1) := fun h ↦ funext fun i ↦ by
    simp only [twoClassHeckeOp, integralHeckeCorrOp_apply, mul_one, Pi.smul_apply, smul_eq_mul,
      hsetup.2.2 h i]
  exact isCuspidalPreserving_of_bilinear_eig (twoClassBilinear ℓ n)
    (bilinear_eig_of_adjoint (twoClassBilinear ℓ n)
      (fun h x y ↦ scaledPeterssonBilinear_integralHeckeCorrOp_symm (hsetup.2.1 h) x y) hE_eig)

/-- Commutative cuspidal Hecke ring of the two-class definite unitary lattice. -/
abbrev TwoClassHeckeRing (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] : Type :=
  CuspidalHeckeRing (twoClassBilinear ℓ n (fun _ ↦ 1)) (twoClassHeckeOp ℓ n)
    (twoClassHeckeOp_isCuspidalPreserving ℓ n) (twoClassHeckeOp_isCommutingFamily ℓ n)

/-- Eisenstein ideal of `TwoClassHeckeRing ℓ n` at eigenvalue `n`. -/
abbrev twoClassEisensteinIdeal (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] :
    Ideal (TwoClassHeckeRing ℓ n) :=
  cuspidalEisensteinIdeal (twoClassBilinear ℓ n (fun _ ↦ 1)) (twoClassHeckeOp ℓ n)
    (twoClassHeckeOp_isCuspidalPreserving ℓ n) (twoClassHeckeOp_isCommutingFamily ℓ n)
    (fun _ ↦ (n : ℤ_[ℓ]))

private lemma algebraMap_surjective_of_single_scalar_gen {R M B : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup B] [Module R B]
    {ct : M →ₗ[R] B} {T_op : PUnit.{1} → (M →ₗ[R] M)}
    {hpres : Congruence.IsCuspidalPreserving ct T_op}
    {hcomm : Congruence.IsCommutingFamily T_op} {c : R}
    (hc : Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit =
      c • (LinearMap.id : Module.End R (Congruence.cuspidalSubmodule ct))) :
    Function.Surjective (algebraMap R (CuspidalHeckeRing ct T_op hpres hcomm)) := by
  intro t
  suffices h : ∀ (Φ : Module.End R (Congruence.cuspidalSubmodule ct))
      (hΦ : Φ ∈ Congruence.cuspidalHeckeAlgebra ct T_op hpres),
      ∃ r : R, algebraMap R (CuspidalHeckeRing ct T_op hpres hcomm) r = ⟨⟨Φ, hΦ⟩⟩ from
    h t.val.1 t.val.2
  intro Φ hΦ
  refine Algebra.adjoin_induction (R := R)
    (p := fun Φ hΦ ↦ ∃ r : R, algebraMap R (CuspidalHeckeRing ct T_op hpres hcomm) r = ⟨⟨Φ, hΦ⟩⟩)
    ?_ (fun r ↦ ⟨r, rfl⟩)
    (fun _ _ _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ + r₂, by rw [map_add, h₁, h₂]; rfl⟩)
    (fun _ _ _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ * r₂, by rw [map_mul, h₁, h₂]; rfl⟩) hΦ
  rintro _ ⟨u, rfl⟩
  cases u
  refine ⟨c, CuspidalHeckeRing.ext (Subtype.ext ?_)⟩
  change algebraMap R (Module.End R (Congruence.cuspidalSubmodule ct)) c =
    Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit
  rw [Algebra.algebraMap_eq_smul_one]
  exact hc.symm

/-- Canonical $\mathbb{Z}_\ell$-algebra splitting equivalence identifying the rank-$1$ cuspidal
Hecke ring `TwoClassHeckeRing ℓ n` with `Fin 1 → ℤ_[ℓ]`. -/
def twoClassCuspidalRingSplit (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] :
    TwoClassHeckeRing ℓ n ≃ₐ[ℤ_[ℓ]] (Fin 1 → ℤ_[ℓ]) := by
  let B := twoClassBilinear ℓ n
  let E : Fin 2 → ℤ_[ℓ] := fun _ ↦ 1
  let hpres := twoClassHeckeOp_isCuspidalPreserving ℓ n
  let f₀ : Congruence.cuspidalSubmodule (B E) :=
    ⟨fun i ↦ if i = 0 then (n : ℤ_[ℓ]) else -1, by
      change twoClassBilinear ℓ n E (fun i ↦ if i = 0 then (n : ℤ_[ℓ]) else -1) = 0
      simp only [twoClassBilinear_apply, E, one_mul, mul_one, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, mul_neg, add_neg_cancel]⟩
  have hT_neg : Congruence.cuspidalHeckeOp (B E) (twoClassHeckeOp ℓ n) hpres PUnit.unit =
      (-1 : ℤ_[ℓ]) • (LinearMap.id : Module.End ℤ_[ℓ] (Congruence.cuspidalSubmodule (B E))) := by
    apply LinearMap.ext; rintro ⟨g, hg⟩; apply Subtype.ext; funext i
    have hB0 : g 0 + (n : ℤ_[ℓ]) * g 1 = 0 := by
      have h0 : twoClassBilinear ℓ n E g = 0 := hg
      simpa only [twoClassBilinear_apply, E, one_mul, mul_one] using h0
    have hg0 : g 0 = -(n : ℤ_[ℓ]) * g 1 := by linear_combination hB0
    have hco := congrFun (Congruence.coe_cuspidalHeckeOp_apply (B E) (twoClassHeckeOp ℓ n) hpres
      PUnit.unit ⟨g, hg⟩) i
    change ((Congruence.cuspidalHeckeOp (B E) (twoClassHeckeOp ℓ n) hpres PUnit.unit ⟨g, hg⟩ :
        Congruence.cuspidalSubmodule (B E)) : Fin 2 → ℤ_[ℓ]) i = (-1 : ℤ_[ℓ]) * g i
    rw [hco, twoClassHeckeOp_apply]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [Fin.sum_univ_two, twoClassHeckeKernel, zero_mul, zero_add, hg0]; ring
    · simp only [Fin.sum_univ_two, twoClassHeckeKernel, one_mul, hg0]; ring
  have hsurj : Function.Surjective (algebraMap ℤ_[ℓ] (TwoClassHeckeRing ℓ n)) :=
    algebraMap_surjective_of_single_scalar_gen hT_neg
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] (TwoClassHeckeRing ℓ n)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hf := congrArg (fun (t : TwoClassHeckeRing ℓ n) ↦ (t • f₀).1 1) hr
    change r * (-1 : ℤ_[ℓ]) = 0 at hf
    linear_combination -hf
  let e1 : ℤ_[ℓ] ≃ₐ[ℤ_[ℓ]] TwoClassHeckeRing ℓ n :=
    AlgEquiv.ofBijective (Algebra.ofId ℤ_[ℓ] _) ⟨hinj, hsurj⟩
  let e2 : ℤ_[ℓ] ≃ₐ[ℤ_[ℓ]] (Fin 1 → ℤ_[ℓ]) :=
    { toFun := fun r _ ↦ r, invFun := fun v ↦ v 0, left_inv := fun _ ↦ rfl,
      right_inv := fun v ↦ funext fun i ↦ by fin_cases i; rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  exact e1.symm.trans e2

private lemma twoClass_realization_of_mass_ratio {ℓ n N k m : ℕ} [Fact ℓ.Prime] [NeZero n]
    [NeZero N] (hn_ndvd : ¬ ℓ ∣ n) (hm1 : 1 ≤ m) {χ : DirichletCharacter ℚ N}
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den)
    (hval : padicValLValue ℓ k χ hint = (m : ℕ∞))
    {c : ℚ} (hc_den : ¬ ℓ ∣ c.den) (hc_num : ¬ ℓ ∣ c.num.natAbs)
    (hmass_L : classSetMassRat (Fin 2) (twoClassStab n) = c * dirichletLValueNegInt k χ) :
    padicValLValue ℓ k χ hint ≤
        Module.length ℤ_[ℓ] (TwoClassHeckeRing ℓ n ⧸ twoClassEisensteinIdeal ℓ n) ∧
      Nontrivial (TwoClassHeckeRing ℓ n ⧸
        (Ideal.span {algebraMap ℤ_[ℓ] (TwoClassHeckeRing ℓ n) ((ℓ : ℤ_[ℓ]) ^ m)} ⊔
          twoClassEisensteinIdeal ℓ n)) ∧
      Module.length ℤ_[ℓ] (TwoClassHeckeRing ℓ n ⧸
        (Ideal.span {algebraMap ℤ_[ℓ] (TwoClassHeckeRing ℓ n) ((ℓ : ℤ_[ℓ]) ^ m)} ⊔
          twoClassEisensteinIdeal ℓ n)) = (m : ℕ∞) ∧
      ∃ (lam : TwoClassHeckeRing ℓ n →ₐ[ℤ_[ℓ]] ℤ_[ℓ])
        (f : Congruence.cuspidalSubmodule (twoClassBilinear ℓ n (fun _ ↦ 1))),
        f ≠ 0 ∧ (∀ y, f ≠ (ℓ : ℤ_[ℓ]) • y) ∧ (∀ t, t • f = lam t • f) ∧
        ((ℓ : ℤ_[ℓ]) ^ m) ∣
          (lam (cuspidalHeckeRingGen (twoClassBilinear ℓ n (fun _ ↦ 1)) (twoClassHeckeOp ℓ n)
            (twoClassHeckeOp_isCuspidalPreserving ℓ n)
            (twoClassHeckeOp_isCommutingFamily ℓ n) PUnit.unit) - (n : ℤ_[ℓ])) := by
  have hsetup := twoClassHecke_setup (ℓ := ℓ) (n := n)
  obtain ⟨hlen, hmod, _, hsplit⟩ :=
    unitary_definite_eisenstein_congruence_lower_bound (ℓ := ℓ) hint hsetup.1 hn_ndvd
      hc_den hc_num hmass_L (fun _ ↦ twoClassHeckeKernel ℤ_[ℓ] n) (fun _ ↦ (n : ℤ_[ℓ]))
      hsetup.2.1 hsetup.2.2 (twoClassHeckeOp_isCommutingFamily ℓ n)
  have hm_le : (m : ℕ∞) ≤ padicValLValue ℓ k χ hint := by rw [hval]
  obtain ⟨hnt, hlen_m⟩ := hmod m hm1 hm_le
  obtain ⟨lam, f, hf0, hf_prim, hf_eig, hcong⟩ :=
    hsplit 1 (twoClassCuspidalRingSplit ℓ n) m hm1 hm_le
  exact ⟨hlen, hnt, hlen_m, lam, f, hf0, hf_prim, hf_eig, hcong PUnit.unit⟩

/-- **Closed $0$-binder Ramanujan prime realization ($\ell = 691, k = 12, \chi = 1$)**:
on `TwoClassHeckeRing 691 690`, $v_{691}(L(-11, 1)) = 1 \le
\mathrm{length}_{\mathbb{Z}_{691}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$,
$\mathbb{T}_{\mathrm{cusp}} / (691, I_{\mathrm{Eis}})$ is nontrivial of length $1$, and there
exists a nonzero primitive cuspidal Hecke eigenform congruent to $\lambda_{\mathrm{Eis}}$ modulo
$691$. -/
theorem ramanujan_691_unitary_congruence_lower_bound :
    let _ : Fact (Nat.Prime 691) := ⟨by norm_num⟩
    ∃ hint : ¬ 691 ∣ (dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1)).den,
      padicValLValue 691 12 (1 : DirichletCharacter ℚ 1) hint = 1 ∧
      padicValLValue 691 12 (1 : DirichletCharacter ℚ 1) hint ≤
        Module.length ℤ_[691] (TwoClassHeckeRing 691 690 ⧸ twoClassEisensteinIdeal 691 690) ∧
      Nontrivial (TwoClassHeckeRing 691 690 ⧸
        (Ideal.span {algebraMap ℤ_[691] (TwoClassHeckeRing 691 690) ((691 : ℤ_[691]) ^ 1)} ⊔
          twoClassEisensteinIdeal 691 690)) ∧
      ∃ (lam : TwoClassHeckeRing 691 690 →ₐ[ℤ_[691]] ℤ_[691])
        (f : Congruence.cuspidalSubmodule (twoClassBilinear 691 690 (fun _ ↦ 1))),
        f ≠ 0 ∧ (∀ y, f ≠ (691 : ℤ_[691]) • y) ∧ (∀ t, t • f = lam t • f) ∧
        (691 : ℤ_[691]) ∣
          (lam (cuspidalHeckeRingGen (twoClassBilinear 691 690 (fun _ ↦ 1))
            (twoClassHeckeOp 691 690) (twoClassHeckeOp_isCuspidalPreserving 691 690)
            (twoClassHeckeOp_isCommutingFamily 691 690) PUnit.unit) - (690 : ℤ_[691])) := by
  intro _
  obtain ⟨hint, hval⟩ := padicValLValue_ramanujan_691
  have hmass_L : classSetMassRat (Fin 2) (twoClassStab 690) =
      (1092 / 23 : ℚ) * dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1) := by
    rw [classSetMassRat_twoClassStab, dirichletLValueNegInt_twelve_modOne]
    norm_num
  obtain ⟨hlen, hnt, _, lam, f, hf0, hf_prim, hf_eig, hcong⟩ :=
    twoClass_realization_of_mass_ratio (ℓ := 691) (n := 690) (m := 1) (by norm_num) le_rfl hint
      (by simpa using hval) (by norm_num) (by norm_num) hmass_L
  exact ⟨hint, hval, hlen, hnt, lam, f, hf0, hf_prim, hf_eig,
    by simpa only [pow_one, Nat.cast_ofNat] using hcong⟩

private lemma not_dvd_ratio_of_padicInt_addVal_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {a b : ℚ}
    (ha : ¬ ℓ ∣ a.den) (hb : ¬ ℓ ∣ b.den) (hb0 : b ≠ 0)
    (heq : IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ a ha) =
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ b hb)) :
    ¬ ℓ ∣ (a / b).den ∧ ¬ ℓ ∣ (a / b).num.natAbs := by
  obtain ⟨u, hu⟩ := (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mp heq
  have h1 : (a : ℚ_[ℓ]) * ((u : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) = (b : ℚ_[ℓ]) := by
    have h' := congrArg (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) hu
    rw [PadicInt.coe_mul, coe_padicIntOfRat, coe_padicIntOfRat] at h'
    exact h'
  have hcQ : ((a / b : ℚ) : ℚ_[ℓ]) = ((u⁻¹ : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) := by
    have hbQ : (b : ℚ_[ℓ]) ≠ 0 := Rat.cast_ne_zero.mpr hb0
    have hinv : ((u⁻¹ : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) * ((u : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) = 1 := by
      have h' := congrArg (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) (Units.inv_mul u)
      simpa only [PadicInt.coe_mul, PadicInt.coe_one] using h'
    rw [Rat.cast_div]
    apply mul_right_cancel₀ hbQ
    rw [div_mul_cancel₀ _ hbQ, ← h1]
    calc (a : ℚ_[ℓ]) = (a : ℚ_[ℓ]) * (((u⁻¹ : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) * ((u : ℤ_[ℓ]ˣ) : ℚ_[ℓ])) := by
            rw [hinv, mul_one]
      _ = ((u⁻¹ : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) * ((a : ℚ_[ℓ]) * ((u : ℤ_[ℓ]ˣ) : ℚ_[ℓ])) := by ring
  have hnd_eq : ((a / b).num : ℤ_[ℓ]) = ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ((a / b).den : ℤ_[ℓ]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul]
    change (((a / b).num : ℤ) : ℚ_[ℓ]) = ((u⁻¹ : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) * ((a / b).den : ℚ_[ℓ])
    have hdenQ : ((a / b).den : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (a / b).den_nz
    rw [← hcQ, Rat.cast_def, div_mul_cancel₀ _ hdenQ]
  have hu_iff : IsUnit ((a / b).num : ℤ_[ℓ]) ↔ IsUnit ((a / b).den : ℤ_[ℓ]) := by
    rw [hnd_eq, IsUnit.mul_iff]
    exact and_iff_right (u⁻¹).isUnit
  have hnum_u : IsUnit ((a / b).num : ℤ_[ℓ]) ↔ ¬ ℓ ∣ (a / b).num.natAbs := by
    rw [← PadicInt.isUnit_natCast_iff]
    rcases Int.natAbs_eq (a / b).num with hpos | hneg
    · conv_lhs => rw [hpos, Int.cast_natCast]
    · conv_lhs => rw [hneg, Int.cast_neg, Int.cast_natCast]
      exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩
  have hequiv : (¬ ℓ ∣ (a / b).num.natAbs) ↔ (¬ ℓ ∣ (a / b).den) := by
    rw [← hnum_u, hu_iff, PadicInt.isUnit_natCast_iff]
  have hcop : ¬ (ℓ ∣ (a / b).num.natAbs ∧ ℓ ∣ (a / b).den) := fun ⟨h1, h2⟩ ↦
    hℓ.out.not_dvd_one ((a / b).reduced ▸ Nat.dvd_gcd h1 h2)
  exact ⟨fun hd ↦ hcop ⟨not_not.mp (mt hequiv.mp (not_not.mpr hd)), hd⟩,
    fun hn ↦ hcop ⟨hn, not_not.mp (mt hequiv.mpr (not_not.mpr hn))⟩⟩

/-- **Closed $0$-binder Kummer irregular prime realization ($\ell = 37, k = 32, \chi = 1$)**:
on `TwoClassHeckeRing 37 36`, matching the genuine Kummer special value $L(-31, 1) = -B_{32} / 32$
of exact $37$-adic valuation $1$, we obtain $1 = v_{37}(L(-31, 1)) \le
\mathrm{length}_{\mathbb{Z}_{37}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$, nontriviality
of $\mathbb{T}_{\mathrm{cusp}} / (37, I_{\mathrm{Eis}})$, and a genuine nonzero primitive cuspidal
eigenform congruent to $\lambda_{\mathrm{Eis}}$ modulo $37$. -/
theorem kummer_37_unitary_congruence_lower_bound :
    let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    ∃ hint : ¬ 37 ∣ (dirichletLValueNegInt 32 (1 : DirichletCharacter ℚ 1)).den,
      padicValLValue 37 32 (1 : DirichletCharacter ℚ 1) hint = 1 ∧
      padicValLValue 37 32 (1 : DirichletCharacter ℚ 1) hint ≤
        Module.length ℤ_[37] (TwoClassHeckeRing 37 36 ⧸ twoClassEisensteinIdeal 37 36) ∧
      Nontrivial (TwoClassHeckeRing 37 36 ⧸
        (Ideal.span {algebraMap ℤ_[37] (TwoClassHeckeRing 37 36) ((37 : ℤ_[37]) ^ 1)} ⊔
          twoClassEisensteinIdeal 37 36)) ∧
      ∃ (lam : TwoClassHeckeRing 37 36 →ₐ[ℤ_[37]] ℤ_[37])
        (f : Congruence.cuspidalSubmodule (twoClassBilinear 37 36 (fun _ ↦ 1))),
        f ≠ 0 ∧ (∀ y, f ≠ (37 : ℤ_[37]) • y) ∧ (∀ t, t • f = lam t • f) ∧
        (37 : ℤ_[37]) ∣
          (lam (cuspidalHeckeRingGen (twoClassBilinear 37 36 (fun _ ↦ 1))
            (twoClassHeckeOp 37 36) (twoClassHeckeOp_isCuspidalPreserving 37 36)
            (twoClassHeckeOp_isCommutingFamily 37 36) PUnit.unit) - (36 : ℤ_[37])) := by
  intro _
  obtain ⟨hint, hval⟩ := padicValLValue_kummer_37
  have hL_ne : dirichletLValueNegInt 32 (1 : DirichletCharacter ℚ 1) ≠ 0 := fun h0 ↦ by
    have hv := hval
    rw [padicValLValue_def] at hv
    have hzero : padicLValueInt 37 32 (1 : DirichletCharacter ℚ 1) hint = 0 :=
      PadicInt.ext (by rw [coe_padicLValueInt, h0, Rat.cast_zero, PadicInt.coe_zero])
    rw [hzero, IsDiscreteValuationRing.addVal_zero] at hv
    exact ENat.top_ne_natCast 1 hv
  have hmass_eq : classSetMassRat (Fin 2) (twoClassStab 36) = 37 / 36 := by
    rw [classSetMassRat_twoClassStab]; norm_num
  have hmass_int : ¬ 37 ∣ (classSetMassRat (Fin 2) (twoClassStab 36)).den := by
    rw [hmass_eq]; norm_num
  have hmass_val : IsDiscreteValuationRing.addVal ℤ_[37]
      (padicIntOfRat 37 (classSetMassRat (Fin 2) (twoClassStab 36)) hmass_int) = 1 := by
    rw [addVal_padicIntOfRat_eq_padicValNat (by rw [hmass_eq]; norm_num) hmass_int,
      show (classSetMassRat (Fin 2) (twoClassStab 36)).num = 37 by rw [hmass_eq]; norm_num]
    change (padicValNat 37 37 : ℕ∞) = 1
    rw [Nat.padicValNat_def, Nat.multiplicity_self (by norm_num)]; norm_cast
  have hpadic_eq : IsDiscreteValuationRing.addVal ℤ_[37]
      (padicIntOfRat 37 (dirichletLValueNegInt 32 (1 : DirichletCharacter ℚ 1)) hint) = 1 := by
    rw [show padicIntOfRat 37 (dirichletLValueNegInt 32 (1 : DirichletCharacter ℚ 1)) hint =
        padicLValueInt 37 32 (1 : DirichletCharacter ℚ 1) hint from
      PadicInt.ext (by rw [coe_padicIntOfRat, coe_padicLValueInt]), ← padicValLValue_def, hval]
  obtain ⟨hc_den, hc_num⟩ := not_dvd_ratio_of_padicInt_addVal_eq hmass_int hint hL_ne
    (hmass_val.trans hpadic_eq.symm)
  obtain ⟨hlen, hnt, _, lam, f, hf0, hf_prim, hf_eig, hcong⟩ :=
    twoClass_realization_of_mass_ratio (ℓ := 37) (n := 36) (m := 1) (by norm_num) le_rfl hint
      (by simpa using hval) hc_den hc_num (div_mul_cancel₀ _ hL_ne).symm
  exact ⟨hint, hval, hlen, hnt, lam, f, hf0, hf_prim, hf_eig,
    by simpa only [pow_one, Nat.cast_ofNat] using hcong⟩

/-- **Closed $0$-binder prime-power ($m = 2$) realization ($\ell = 19, k = 8, \chi = \chi_5$)**:
using $L(-7, \chi_5) = 722 = 2 \cdot 19^2$ ($v_{19}(L(-7, \chi_5)) = 2$) on
`TwoClassHeckeRing 19 721`, we obtain $2 = v_{19}(L(-7, \chi_5)) \le
\mathrm{length}_{\mathbb{Z}_{19}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$, nontriviality
and exact length $2$ of $\mathbb{T}_{\mathrm{cusp}} / (19^2, I_{\mathrm{Eis}})$, and a genuine
nonzero primitive cuspidal Hecke eigenform congruent to $\lambda_{\mathrm{Eis}}$ modulo $19^2$.
-/
theorem kronecker_five_prime_power_unitary_congruence_lower_bound :
    let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    ∃ hint : ¬ 19 ∣ (dirichletLValueNegInt 8 kroneckerCharFive).den,
      padicValLValue 19 8 kroneckerCharFive hint = 2 ∧
      padicValLValue 19 8 kroneckerCharFive hint ≤
        Module.length ℤ_[19] (TwoClassHeckeRing 19 721 ⧸ twoClassEisensteinIdeal 19 721) ∧
      Nontrivial (TwoClassHeckeRing 19 721 ⧸
        (Ideal.span {algebraMap ℤ_[19] (TwoClassHeckeRing 19 721) ((19 : ℤ_[19]) ^ 2)} ⊔
          twoClassEisensteinIdeal 19 721)) ∧
      Module.length ℤ_[19] (TwoClassHeckeRing 19 721 ⧸
        (Ideal.span {algebraMap ℤ_[19] (TwoClassHeckeRing 19 721) ((19 : ℤ_[19]) ^ 2)} ⊔
          twoClassEisensteinIdeal 19 721)) = 2 ∧
      ∃ (lam : TwoClassHeckeRing 19 721 →ₐ[ℤ_[19]] ℤ_[19])
        (f : Congruence.cuspidalSubmodule (twoClassBilinear 19 721 (fun _ ↦ 1))),
        f ≠ 0 ∧ (∀ y, f ≠ (19 : ℤ_[19]) • y) ∧ (∀ t, t • f = lam t • f) ∧
        ((19 : ℤ_[19]) ^ 2) ∣
          (lam (cuspidalHeckeRingGen (twoClassBilinear 19 721 (fun _ ↦ 1))
            (twoClassHeckeOp 19 721) (twoClassHeckeOp_isCuspidalPreserving 19 721)
            (twoClassHeckeOp_isCommutingFamily 19 721) PUnit.unit) - (721 : ℤ_[19])) := by
  intro _
  obtain ⟨hint, hval⟩ := padicValLValue_kroneckerCharFive_19
  have hmass_L : classSetMassRat (Fin 2) (twoClassStab 721) =
      (1 / 721 : ℚ) * dirichletLValueNegInt 8 kroneckerCharFive := by
    rw [classSetMassRat_twoClassStab, dirichletLValueNegInt_kroneckerCharFive_eight]
    norm_num
  obtain ⟨hlen, hnt, hlen2, lam, f, hf0, hf_prim, hf_eig, hcong⟩ :=
    twoClass_realization_of_mass_ratio (ℓ := 19) (n := 721) (m := 2) (by norm_num) (by omega) hint
      (by simpa using hval) (by norm_num) (by norm_num) hmass_L
  exact ⟨hint, hval, hlen, hnt, hlen2, lam, f, hf0, hf_prim, hf_eig, hcong⟩

/-- **Sharpness counterexample 1 (dropping unit interior coefficient)**:
on $\mathbb{Z}_5 \times \mathbb{Z}_5$ with $\mathrm{ct} = \mathrm{pr}_1$, Hecke operator
$T(x, y) = (6x, x + y)$, Eisenstein eigenform $E = (25, 5)$ ($T E = 6 E$,
$\mathrm{ct}(E) = 5^2$, $v_5(L_{\mathrm{val}}) = 2$), and boundary lift $E_{\mathrm{lift}} = (1, 0)$
($\mathrm{ct}(T E_{\mathrm{lift}}) = 6$), every hypothesis of
`addVal_le_length_cuspidalHeckeQuot_of_constTerm` holds EXCEPT that the interior coordinate
$5 \in \mathbb{Z}_5$ is a non-unit. Consequently the congruence length strictly drops from $2$ to
$1$: $\mathrm{length}_{\mathbb{Z}_5}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}) = 1 < 2$.
-/
theorem sharpness_nonunit_interior_depth_loss :
    let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let ct : (ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] ℤ_[5] := LinearMap.fst ℤ_[5] ℤ_[5] ℤ_[5]
    let T_lin : (ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5]) :=
      { toFun := fun p ↦ (6 * p.1, p.1 + p.2)
        map_add' := fun p q ↦ Prod.ext (by change 6 * (p.1 + q.1) = 6 * p.1 + 6 * q.1; ring)
          (by change p.1 + q.1 + (p.2 + q.2) = p.1 + p.2 + (q.1 + q.2); ring)
        map_smul' := fun r p ↦ Prod.ext (by change 6 * (r * p.1) = r * (6 * p.1); ring)
          (by change r * p.1 + r * p.2 = r * (p.1 + p.2); ring) }
    let T_op : PUnit.{1} → ((ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5])) := fun _ ↦ T_lin
    let eig : PUnit.{1} → ℤ_[5] := fun _ ↦ 6
    let E : ℤ_[5] × ℤ_[5] := (25, 5)
    let E_lift : ℤ_[5] × ℤ_[5] := (1, 0)
    have hpres : Congruence.IsCuspidalPreserving ct T_op := by
      intro _ p hp
      change 6 * p.1 = 0
      rw [show p.1 = 0 from hp, mul_zero]
    have hcomm : Congruence.IsCommutingFamily T_op := fun _ _ ↦ rfl
    Congruence.IsHeckeEigenform T_op eig E ∧
      ct E = (25 : ℤ_[5]) • (1 : ℤ_[5]) ∧
      ct E_lift = (1 : ℤ_[5]) ∧
      (∀ i : PUnit.{1}, ct (T_op i E_lift) = eig i • (1 : ℤ_[5])) ∧
      ¬ IsUnit E.2 ∧
      IsDiscreteValuationRing.addVal ℤ_[5] (25 : ℤ_[5]) = 2 ∧
      Module.length ℤ_[5]
          (CuspidalHeckeRing ct T_op hpres hcomm ⧸
            cuspidalEisensteinIdeal ct T_op hpres hcomm eig) = 1 := by
  intro _ ct T_lin T_op eig E E_lift hpres hcomm
  have hπ : Irreducible (5 : ℤ_[5]) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    exact PadicInt.maximalIdeal_eq_span_p
  have hE_eig : Congruence.IsHeckeEigenform T_op eig E := fun _ ↦
    Prod.ext (by change 6 * (25 : ℤ_[5]) = 6 * 25; rfl) (by change (25 : ℤ_[5]) + 5 = 6 * 5; ring)
  have hT_id : Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit =
      (1 : ℤ_[5]) • (LinearMap.id : Module.End ℤ_[5] (Congruence.cuspidalSubmodule ct)) := by
    apply LinearMap.ext; rintro ⟨⟨x, y⟩, hx⟩; apply Subtype.ext; apply Prod.ext
    · have hco := congrArg Prod.fst
        (Congruence.coe_cuspidalHeckeOp_apply ct T_op hpres PUnit.unit ⟨(x, y), hx⟩)
      change ((Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit ⟨(x, y), hx⟩ :
        Congruence.cuspidalSubmodule ct) : ℤ_[5] × ℤ_[5]).1 = (1 : ℤ_[5]) * x
      rw [hco]; change 6 * x = (1 : ℤ_[5]) * x; rw [show x = 0 from hx, mul_zero, mul_zero]
    · have hco := congrArg Prod.snd
        (Congruence.coe_cuspidalHeckeOp_apply ct T_op hpres PUnit.unit ⟨(x, y), hx⟩)
      change ((Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit ⟨(x, y), hx⟩ :
        Congruence.cuspidalSubmodule ct) : ℤ_[5] × ℤ_[5]).2 = (1 : ℤ_[5]) * y
      rw [hco]; change x + y = (1 : ℤ_[5]) * y; rw [show x = 0 from hx, zero_add, one_mul]
  have hη : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig = Ideal.span {(5 : ℤ_[5])} := by
    ext r
    rw [← comap_cuspidalEisensteinIdeal (hcomm := hcomm) eig, Ideal.mem_comap,
      cuspidalEisensteinIdeal_def, Ideal.mem_span_singleton]
    have hgen_one : cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit =
        algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm) 1 := by
      apply eq_of_smul_eq_smul (α := Congruence.cuspidalSubmodule ct)
      intro s
      rw [cuspidalHeckeRingGen_smul, algebraMap_smul, hT_id, one_smul, one_smul, LinearMap.id_apply]
    have hgen_eq : cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit -
        algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm) (eig PUnit.unit) =
        algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm) (-5 : ℤ_[5]) := by
      rw [hgen_one, ← map_sub]; congr 1; norm_num
    have hrange : (Set.range fun i : PUnit.{1} ↦
        cuspidalHeckeRingGen ct T_op hpres hcomm i -
          algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm) (eig i)) =
        {algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm) (-5 : ℤ_[5])} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ by cases u; rw [← hu, hgen_eq], fun hx ↦ ⟨PUnit.unit, hx ▸ hgen_eq⟩⟩
    rw [hrange, Ideal.mem_span_singleton]
    have hsurj_alg := algebraMap_surjective_of_single_scalar_gen (hcomm := hcomm) hT_id
    have hinj_alg : Function.Injective
        (algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm)) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let s0 : Congruence.cuspidalSubmodule ct := ⟨(0, 1), rfl⟩
      have hs := congrArg (fun (t : CuspidalHeckeRing ct T_op hpres hcomm) ↦ (t • s0).1.2) hc
      change c * 1 = 0 at hs
      rwa [mul_one] at hs
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨c, rfl⟩ := hsurj_alg t
      rw [← map_mul] at ht
      exact ⟨-c, by linear_combination hinj_alg ht⟩
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap ℤ_[5] _ (-c), by rw [← map_mul]; congr 1; ring⟩
  refine ⟨hE_eig, by simp [ct, E], rfl, fun _ ↦ by simp [ct, T_op, T_lin, E_lift, eig],
    hπ.not_isUnit, ?_, ?_⟩
  · rw [show (25 : ℤ_[5]) = (5 : ℤ_[5]) ^ 2 by norm_num, hπ.addVal_pow]
    norm_cast
  · rw [← (cuspidalHeckeQuotEisensteinEquiv ct T_op hpres hcomm eig).toLinearEquiv.length_eq, hη]
    exact dvr_length_quotient_uniformizer hπ

/-- **Sharpness counterexample 2 (split direct product gives congruence length zero)**:
over $\mathbb{Z}_5$, the split product $\mathbb{Z}_5 \times \mathbb{Z}_5$ has Hida congruence
quotient length $0$, and a split Eisenstein-plus-cuspidal operator $T(x, y) = (2x, y)$ with
$E = (1, 0)$ ($\mathrm{ct}(E) = 1$, $v_5(L_{\mathrm{val}}) = 0$) gives trivial cuspidal quotient
$\mathrm{length}_{\mathbb{Z}_5}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}) = 0$. -/
theorem sharpness_split_product_zero_congruence_length :
    let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    Module.length ℤ_[5]
        (ℤ_[5] ⧸ hidaCongruenceIdeal ℤ_[5] (ℤ_[5] × ℤ_[5]) (AlgHom.fst ℤ_[5] ℤ_[5] ℤ_[5])) = 0 ∧
      let ct : (ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] ℤ_[5] := LinearMap.fst ℤ_[5] ℤ_[5] ℤ_[5]
      let T_lin : (ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5]) :=
        { toFun := fun p ↦ (2 * p.1, p.2)
          map_add' := fun p q ↦ Prod.ext (by change 2 * (p.1 + q.1) = 2 * p.1 + 2 * q.1; ring)
            (by change p.2 + q.2 = p.2 + q.2; rfl)
          map_smul' := fun r p ↦ Prod.ext (by change 2 * (r * p.1) = r * (2 * p.1); ring)
            (by change r * p.2 = r * p.2; rfl) }
      let T_op : PUnit.{1} → ((ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5])) := fun _ ↦ T_lin
      let eig : PUnit.{1} → ℤ_[5] := fun _ ↦ 2
      have hpres : Congruence.IsCuspidalPreserving ct T_op := by
        intro _ p hp
        change 2 * p.1 = 0
        rw [show p.1 = 0 from hp, mul_zero]
      have hcomm : Congruence.IsCommutingFamily T_op := fun _ _ ↦ rfl
      Module.length ℤ_[5]
          (CuspidalHeckeRing ct T_op hpres hcomm ⧸
            cuspidalEisensteinIdeal ct T_op hpres hcomm eig) = 0 := by
  intro _
  refine ⟨length_quot_hidaCongruenceIdeal_fst_prod_eq_zero ℤ_[5], ?_⟩
  intro ct T_lin T_op eig hpres hcomm
  have hT_id : Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit =
      (1 : Module.End ℤ_[5] (Congruence.cuspidalSubmodule ct)) := by
    apply LinearMap.ext; rintro ⟨⟨x, y⟩, hx⟩; apply Subtype.ext; apply Prod.ext
    · have hco := congrArg Prod.fst
        (Congruence.coe_cuspidalHeckeOp_apply ct T_op hpres PUnit.unit ⟨(x, y), hx⟩)
      change ((Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit ⟨(x, y), hx⟩ :
        Congruence.cuspidalSubmodule ct) : ℤ_[5] × ℤ_[5]).1 = x
      rw [hco]; change 2 * x = x; rw [show x = 0 from hx, mul_zero]
    · have hco := congrArg Prod.snd
        (Congruence.coe_cuspidalHeckeOp_apply ct T_op hpres PUnit.unit ⟨(x, y), hx⟩)
      change ((Congruence.cuspidalHeckeOp ct T_op hpres PUnit.unit ⟨(x, y), hx⟩ :
        Congruence.cuspidalSubmodule ct) : ℤ_[5] × ℤ_[5]).2 = y
      rw [hco]; rfl
  have h1_mem : (1 : CuspidalHeckeRing ct T_op hpres hcomm) ∈
      cuspidalEisensteinIdeal ct T_op hpres hcomm eig := by
    have hgen : cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit -
        algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm) (eig PUnit.unit) ∈
        cuspidalEisensteinIdeal ct T_op hpres hcomm eig := by
      rw [cuspidalEisensteinIdeal_def]
      exact Ideal.subset_span ⟨PUnit.unit, rfl⟩
    have hgen_one : cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit = 1 := by
      apply eq_of_smul_eq_smul (α := Congruence.cuspidalSubmodule ct)
      intro s
      rw [cuspidalHeckeRingGen_smul, hT_id, one_smul]
      rfl
    have heq : cuspidalHeckeRingGen ct T_op hpres hcomm PUnit.unit -
        algebraMap ℤ_[5] (CuspidalHeckeRing ct T_op hpres hcomm) (eig PUnit.unit) = -1 := by
      rw [hgen_one, show eig PUnit.unit = 2 from rfl, map_ofNat]
      ring
    rw [heq] at hgen
    simpa only [neg_neg] using (cuspidalEisensteinIdeal ct T_op hpres hcomm eig).neg_mem hgen
  exact Module.length_eq_zero_iff.mpr
    (Ideal.Quotient.subsingleton_iff.mpr ((Ideal.eq_top_iff_one _).mpr h1_mem))

/-- **Sharpness counterexample 3 (von Staudt--Clausen Kummer pole when $(\ell - 1) \mid k$)**:
at $\ell = 5, k = 4$ where $(5 - 1) \mid 4$, $L(-3, 1) = -B_4 / 4$ has a genuine $5$-adic pole:
$5 \le \|L(-3, 1)\|_{\mathbb{C}_5}$ and $5 \mid \mathrm{den}(L(-3, 1))$, so $L(-3, 1)$ is not
$5$-integral. -/
theorem sharpness_kummer_pole_nonintegral :
    let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    (5 : ℝ) ≤ ‖((dirichletLValueNegInt 4 (1 : DirichletCharacter ℚ 1) : ℚ) : ℂ_[5])‖ ∧
      5 ∣ (dirichletLValueNegInt 4 (1 : DirichletCharacter ℚ 1)).den := by
  intro _
  exact dvd_dirichletLValueNegInt_modOne_den_of_kummerPole (ℓ := 5) (r := 2) (by omega) (by omega)

/-- **Sharpness counterexample 4 (non-maximal Hecke order splitting depth $2 = 1 + 1$)**:
on the fiber-product order $\mathbb{T} = \{(a, b) \in \mathbb{Z}_3 \times \mathbb{Z}_3 \mid
3 \mid (a - b)\}$ with Eisenstein ideal $I = (t)$ generated by $t = (3, -3)$, the quotient
$\mathbb{T} / I \simeq \mathbb{Z}_3 / (9)$ has exact $\mathbb{Z}_3$-length $2$, yet NEITHER
eigencharacter $\mathrm{pr}_1$ nor $\mathrm{pr}_2$ vanishes on $t$ modulo $9$ (each has valuation
$1$, showing that the maximal-order splitting hypothesis in
`exists_split_cuspidal_eigencharacter_mod_pow` is sharp and the norm-sum bound $2 \le 1 + 1$ is
tight). -/
theorem sharpness_nonsplit_depth_two_splits_one_plus_one :
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let 𝕋 : Subalgebra ℤ_[3] (ℤ_[3] × ℤ_[3]) :=
      { carrier := {p : ℤ_[3] × ℤ_[3] | (3 : ℤ_[3]) ∣ (p.1 - p.2)}
        mul_mem' := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨a₁ * c₂ + b₂ * c₁, ?_⟩
          change a₁ * a₂ - b₁ * b₂ = 3 * (a₁ * c₂ + b₂ * c₁)
          linear_combination a₁ * h₂ + b₂ * h₁
        add_mem' := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ + c₂, ?_⟩
          change a₁ + a₂ - (b₁ + b₂) = 3 * (c₁ + c₂)
          linear_combination h₁ + h₂
        algebraMap_mem' := fun r ↦ ⟨0, by change r - r = 3 * 0; ring⟩ }
    let t : 𝕋 := ⟨(3, -3), ⟨2, by change (3 : ℤ_[3]) - (-3) = 3 * 2; ring⟩⟩
    let I : Ideal 𝕋 := Ideal.span {t}
    Module.length ℤ_[3] (𝕋 ⧸ I) = 2 ∧
      ¬ ((3 : ℤ_[3]) ^ 2 ∣ (t : ℤ_[3] × ℤ_[3]).1) ∧
      ¬ ((3 : ℤ_[3]) ^ 2 ∣ (t : ℤ_[3] × ℤ_[3]).2) ∧
      IsDiscreteValuationRing.addVal ℤ_[3] (t : ℤ_[3] × ℤ_[3]).1 +
        IsDiscreteValuationRing.addVal ℤ_[3] (t : ℤ_[3] × ℤ_[3]).2 = 2 := by
  intro _ 𝕋 t I
  have hπ : Irreducible (3 : ℤ_[3]) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    exact PadicInt.maximalIdeal_eq_span_p
  have h2u : IsUnit (2 : ℤ_[3]) := PadicInt.isUnit_natCast_iff.mpr (by norm_num)
  obtain ⟨u2, hu2⟩ := h2u
  have hinv2 : (2 : ℤ_[3]) * ((u2⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) = 1 := by
    rw [← hu2]; exact Units.mul_inv u2
  have h2ne : (2 : ℤ_[3]) ≠ 0 := by rw [← hu2]; exact u2.ne_zero
  have hsurj : Function.Surjective (algebraMap ℤ_[3] (𝕋 ⧸ I)) := by
    intro q
    obtain ⟨⟨⟨a, b⟩, ⟨c, hc⟩⟩, rfl⟩ := Ideal.Quotient.mk_surjective q
    let inv2 : ℤ_[3] := ((u2⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
    refine ⟨inv2 * (a + b), Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨⟨(-(inv2 * c), -(inv2 * c)), ⟨0, by simp⟩⟩, Subtype.ext (Prod.ext ?_ ?_)⟩)⟩
    · apply mul_left_cancel₀ h2ne
      change (2 : ℤ_[3]) * (inv2 * (a + b) - a) = (2 : ℤ_[3]) * (3 * -(inv2 * c))
      linear_combination (a + b + 3 * c) * hinv2 - hc
    · apply mul_left_cancel₀ h2ne
      change (2 : ℤ_[3]) * (inv2 * (a + b) - b) = (2 : ℤ_[3]) * ((-3) * -(inv2 * c))
      linear_combination (a + b - 3 * c) * hinv2 + hc
  have hker : RingHom.ker (Algebra.ofId ℤ_[3] (𝕋 ⧸ I)).toRingHom =
      Ideal.span {(3 : ℤ_[3]) ^ 2} := by
    ext r
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk I (algebraMap ℤ_[3] 𝕋 r) = 0 ↔ (3 : ℤ_[3]) ^ 2 ∣ r
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨⟨⟨u, v⟩, ⟨w, hw⟩⟩, hr⟩
      have h1 : r = 3 * u := congrArg (fun x : 𝕋 ↦ x.1.1) hr
      have h2 : r = (-3) * v := congrArg (fun x : 𝕋 ↦ x.1.2) hr
      have huv : u + v = 0 := (mul_eq_zero.mp (by linear_combination h2 - h1 :
        (3 : ℤ_[3]) * (u + v) = 0)).resolve_left hπ.ne_zero
      refine ⟨((u2⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * w, ?_⟩
      linear_combination h1 - 3 * u * hinv2 + 3 * ((u2⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * (hw + huv)
    · rintro ⟨c, rfl⟩
      exact ⟨⟨(3 * c, -(3 * c)), ⟨2 * c, by change 3 * c - -(3 * c) = 3 * (2 * c); ring⟩⟩,
        Subtype.ext (Prod.ext (by change (3 : ℤ_[3]) ^ 2 * c = 3 * (3 * c); ring)
          (by change (3 : ℤ_[3]) ^ 2 * c = (-3) * (-(3 * c)); ring))⟩
  have heq : (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ 2}) ≃ₐ[ℤ_[3]] (𝕋 ⧸ I) :=
    (Ideal.quotientEquivAlgOfEq ℤ_[3] hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId ℤ_[3] (𝕋 ⧸ I)) hsurj)
  have hval1 : IsDiscreteValuationRing.addVal ℤ_[3] (t : ℤ_[3] × ℤ_[3]).1 = 1 := by
    change IsDiscreteValuationRing.addVal ℤ_[3] (3 : ℤ_[3]) = 1
    simpa only [pow_one, Nat.cast_one] using hπ.addVal_pow 1
  have hval2 : IsDiscreteValuationRing.addVal ℤ_[3] (t : ℤ_[3] × ℤ_[3]).2 = 1 := by
    change IsDiscreteValuationRing.addVal ℤ_[3] (-3 : ℤ_[3]) = 1
    rw [show (-3 : ℤ_[3]) = (-1 : ℤ_[3]) * (3 : ℤ_[3]) by ring, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr isUnit_one.neg, zero_add]
    simpa only [pow_one, Nat.cast_one] using hπ.addVal_pow 1
  refine ⟨by rw [← heq.toLinearEquiv.length_eq]; exact dvr_length_quotient_pow_uniformizer hπ 2,
    fun hd ↦ by
      have hle := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
      rw [hπ.addVal_pow 2, hval1] at hle; norm_cast at hle,
    fun hd ↦ by
      have hle := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
      rw [hπ.addVal_pow 2, hval2] at hle; norm_cast at hle,
    by rw [hval1, hval2]; rfl⟩

end RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence
