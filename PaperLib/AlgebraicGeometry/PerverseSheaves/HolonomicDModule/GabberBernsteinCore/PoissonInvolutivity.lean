module

public import PaperLib.AlgebraicGeometry.HolonomicDModule.DiffOpFiltered
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.MicrolocalTrace
import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.ReesMicrolocalization
import PaperLib.RingTheory.Poisson.Localization
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Submodule

/-!
# Gabber's Involutivity Theorem

This module proves Gabber's involutivity theorem under standard Lean axioms.
For any almost commutative filtered `R`-algebra `A` (`Algebra ℚ R`) with commutator degree `d ≥ 1`
and Noetherian associated graded ring `AssociatedGraded F`, the characteristic radical
`characteristicRadical F Γ` of any good filtration `Γ` on an `A`-module `M` (and hence the
characteristic ideal `characteristicIdeal F M` of any finitely generated `A`-module `M`) is a
coisotropic ideal for the semiclassical Poisson bracket on `AssociatedGraded F`.

The proof reduces coisotropy of a radical ideal to its minimal primes and rules out any
non-coisotropic minimal prime `𝔭` via Rees microlocalization (`ReesMicrolocalization`),
handling `(d = 1, L = 1)` directly and general `2 ≤ d * L` via the truncated root extension and
Gabber–Kaledin trace argument from `MicrolocalTrace`.

## Main definitions
None (this module establishes coisotropy theorems for `Algebra.Filtration.characteristicRadical`
and `Algebra.Filtration.characteristicIdeal`, together with Weyl algebra applications).

## Main results
- `PaperLib.Algebra.Filtration.isCoisotropicIdeal_sInf`,
  `PaperLib.Algebra.Filtration.isCoisotropicIdeal_iInf`: arbitrary and indexed intersections of
  coisotropic ideals are coisotropic.
- `PaperLib.Algebra.Filtration.isCoisotropicIdeal_of_forall_minimalPrimes`,
  `PaperLib.Algebra.Filtration.isCoisotropicIdeal_of_isRadical`: reduction of coisotropy for
  radical ideals to minimal primes.
- `PaperLib.Algebra.Filtration.isCoisotropicIdeal_characteristicRadical`: Gabber's involutivity
  theorem for good module filtrations.
- `PaperLib.Algebra.Filtration.isCoisotropicIdeal_characteristicIdeal`: Gabber's involutivity
  theorem for finitely generated modules.
- `PaperLib.WeylAlgebra.isCoisotropicIdeal_characteristicIdeal_order_proved`,
  `PaperLib.WeylAlgebra.isCoisotropicIdeal_characteristicIdeal_bernstein_proved`: Gabber
  involutivity for the order and Bernstein filtrations on `WeylAlgebra`.
- `PaperLib.WeylAlgebra.not_isCoisotropicIdeal_characteristicIdeal_charP_contrast`:
  characteristic-`p` sharpness contrast showing that characteristic `0` cannot be omitted.

## References
* O. Gabber, *The integrability of the characteristic variety*, Amer. J. Math. **103** (1981),
  445–468.
* O. Gabber and D. Kaledin, *Gabber's proof of the integrability of the characteristic variety*
  (simplified trace-obstruction formulation).
* J.-E. Björk, *Rings of Differential Operators*, North-Holland Math. Library **21**,
  North-Holland, 1979.
-/

section
open Algebra.Filtration

namespace PaperLib.Algebra.Filtration

section CoisotropicReduction

public section

/-- An arbitrary intersection of coisotropic ideals is coisotropic. -/
theorem isCoisotropicIdeal_sInf {R P : Type*} [CommRing R] [CommRing P] [_root_.Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} {𝒮 : Set (Ideal P)}
    (h𝒮 : ∀ I ∈ 𝒮, B.IsCoisotropicIdeal I) : B.IsCoisotropicIdeal (sInf 𝒮) := by
  rw [LinearMap.isCoisotropicIdeal_iff]; intro f hf g hg; rw [Ideal.mem_sInf]; intro I hI
  exact (LinearMap.isCoisotropicIdeal_iff B I).mp (h𝒮 I hI) f
    (Ideal.mem_sInf.mp hf hI) g (Ideal.mem_sInf.mp hg hI)

/-- An indexed infimum of coisotropic ideals is coisotropic. -/
theorem isCoisotropicIdeal_iInf {R P : Type*} {ι : Sort*} [CommRing R] [CommRing P]
    [_root_.Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} {I : ι → Ideal P}
    (hI : ∀ i, B.IsCoisotropicIdeal (I i)) : B.IsCoisotropicIdeal (⨅ i, I i) := by
  simpa only [iInf] using isCoisotropicIdeal_sInf (B := B) (Set.forall_mem_range.mpr hI)

/-- If every minimal prime of an ideal `J` is coisotropic, then `J.radical` is coisotropic. -/
theorem isCoisotropicIdeal_of_forall_minimalPrimes {R P : Type*} [CommRing R] [CommRing P]
    [_root_.Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} {J : Ideal P}
    (hmin : ∀ p ∈ J.minimalPrimes, B.IsCoisotropicIdeal p) :
    B.IsCoisotropicIdeal J.radical := by
  rw [← Ideal.sInf_minimalPrimes]; exact isCoisotropicIdeal_sInf hmin

/-- A radical ideal is coisotropic if all of its minimal primes are coisotropic. -/
theorem isCoisotropicIdeal_of_isRadical {R P : Type*} [CommRing R] [CommRing P]
    [_root_.Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} {J : Ideal P} (hJ : J.IsRadical)
    (hmin : ∀ p ∈ J.minimalPrimes, B.IsCoisotropicIdeal p) : B.IsCoisotropicIdeal J := by
  simpa only [hJ.radical] using isCoisotropicIdeal_of_forall_minimalPrimes hmin

end

end CoisotropicReduction

section Helpers

private theorem ideal_smul_ideal_smul {A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
    (I J : Ideal A) (N : Submodule A V) : I • (J • N) = (I * J) • N :=
  le_antisymm (Submodule.smul_le.mpr fun r hr _ hy ↦ Submodule.smul_induction_on
    (p := fun y ↦ r • y ∈ (I * J) • N) hy (fun _ hs _ hn ↦ by
      rw [← mul_smul]; exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) hn)
    fun _ _ hx hy ↦ by rw [smul_add]; exact Submodule.add_mem _ hx hy)
    (Submodule.smul_le.mpr fun _ hx n hn ↦ Submodule.mul_induction_on
      (C := fun x ↦ x • n ∈ I • (J • N)) hx (fun _ ha _ hb ↦ by
        rw [mul_smul]; exact Submodule.smul_mem_smul ha (Submodule.smul_mem_smul hb hn))
      fun _ _ hx' hy' ↦ by rw [add_smul]; exact Submodule.add_mem _ hx' hy')

private theorem mem_span_singleton_left {A : Type*} [Ring A] {t r : A}
    (hr : r ∈ Ideal.span ({t} : Set A)) : ∃ s : A, r = s * t :=
  Submodule.span_induction
    (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, (one_mul t).symm⟩)
    ⟨0, (zero_mul t).symm⟩ (fun _ _ _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦ ⟨s₁ + s₂, by rw [h₁, h₂, add_mul]⟩)
    (fun c _ _ ⟨s, hs⟩ ↦ ⟨c * s, by rw [smul_eq_mul, hs, mul_assoc]⟩) hr

end Helpers

section LocalizationSetup

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsAlmostCommutative F]

private theorem localizedModule_nontrivial_of_mem_minimalPrimes {M : Type*} [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] (Γ : ℕ → Submodule R M)
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (hgood : IsGoodModuleFiltration F Γ)
    {𝔭 : Ideal (AssociatedGraded F)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ∈ (characteristicRadical F Γ).minimalPrimes) :
    Nontrivial (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)) := by
  classical
  rw [← not_subsingleton_iff_nontrivial]; intro hsub
  obtain ⟨s, hs⟩ := (Module.finite_def (R := AssociatedGraded F)
    (M := AssociatedGradedModule Γ)).mp ((isGoodModuleFiltration_iff F Γ).mp hgood).2
  have hzero : ∀ g ∈ s, ∃ u : 𝔭.primeCompl, (u : AssociatedGraded F) • g = 0 := fun g _ ↦ by
    have hmk : LocalizedModule.mk g (1 : 𝔭.primeCompl) = 0 := @Subsingleton.elim _ hsub _ _
    rw [← LocalizedModule.zero_mk (1 : 𝔭.primeCompl), LocalizedModule.mk_eq] at hmk
    rcases hmk with ⟨u, hu⟩
    exact ⟨u, by simpa only [Submonoid.smul_def, one_smul, smul_zero] using hu⟩
  choose u hu using hzero; let U : 𝔭.primeCompl := ∏ g ∈ s.attach, u g.1 g.2
  have hU_ann : (U : AssociatedGraded F) ∈
      Module.annihilator (AssociatedGraded F) (AssociatedGradedModule Γ) := by
    rw [Module.mem_annihilator]; intro x
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp only [smul_zero])
      (fun _ _ _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [smul_comm, ha, smul_zero])
      (hs ▸ Submodule.mem_top : x ∈ Submodule.span (AssociatedGraded F) (s : Set _))
    rw [show (U : AssociatedGraded F) =
      (∏ k ∈ s.attach.erase ⟨g, hg⟩, (u k.1 k.2 : AssociatedGraded F)) * (u g hg : _) by
      change 𝔭.primeCompl.subtype (∏ k ∈ s.attach, u k.1 k.2) = _
      rw [map_prod, ← Finset.mul_prod_erase s.attach
        (fun k ↦ (𝔭.primeCompl.subtype (u k.1 k.2) : AssociatedGraded F))
        (Finset.mem_attach s ⟨g, hg⟩), mul_comm]; rfl, mul_smul, hu g hg, smul_zero]
  exact U.2 ((le_trans Ideal.le_radical
    (by rw [← characteristicRadical_def F Γ]; exact h𝔭.le)) hU_ann)

private theorem exists_pow_maximalIdeal_le_annihilator [IsNoetherianRing (AssociatedGraded F)]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (Γ : ℕ → Submodule R M) [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    {𝔭 : Ideal (AssociatedGraded F)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ∈ (characteristicRadical F Γ).minimalPrimes) :
    ∃ L : ℕ, 1 ≤ L ∧ (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) ^ L ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)) := by
  have h𝔭_ann : 𝔭 ∈ (Module.annihilator (AssociatedGraded F)
      (AssociatedGradedModule Γ)).minimalPrimes := by
    rwa [characteristicRadical_def F Γ, Ideal.radical_minimalPrimes] at h𝔭
  let P_p := Localization.AtPrime 𝔭
  let E := LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)
  have _ : IsNoetherianRing P_p :=
    @IsLocalization.isNoetherianRing (AssociatedGraded F) _ 𝔭.primeCompl P_p _ _ _ inferInstance
  have hmap_le : Ideal.map (algebraMap (AssociatedGraded F) P_p)
      (Module.annihilator (AssociatedGraded F) (AssociatedGradedModule Γ)) ≤
      Module.annihilator P_p E := by
    rw [Ideal.map_le_iff_le_comap]; intro a ha; rw [Ideal.mem_comap, Module.mem_annihilator]
    intro e; induction e using LocalizedModule.induction_on with | h m s =>
      rw [algebraMap_smul P_p, LocalizedModule.smul'_mk, Module.mem_annihilator.mp ha m,
        LocalizedModule.zero_mk]
  have hrad : IsLocalRing.maximalIdeal P_p ≤ (Module.annihilator P_p E).radical := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := 𝔭),
      ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes P_p 𝔭 _ h𝔭_ann]
    exact Ideal.radical_mono hmap_le
  obtain ⟨L₀, hL₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact ⟨max L₀ 1, le_max_right L₀ 1, le_trans (Ideal.pow_le_pow_right (le_max_left L₀ 1)) hL₀⟩

private theorem charZero_residueField_localization [_root_.Algebra ℚ R]
    (𝔭 : Ideal (AssociatedGraded F)) [𝔭.IsPrime] :
    CharZero (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) :=
  let P_p := Localization.AtPrime 𝔭
  let f : ℚ →+* IsLocalRing.ResidueField P_p := (IsLocalRing.residue P_p).comp
    ((algebraMap (AssociatedGraded F) P_p).comp ((algebraMap R _).comp (algebraMap ℚ R)))
  let _ : _root_.Algebra ℚ (IsLocalRing.ResidueField P_p) := RingHom.toAlgebra f
  charZero_of_injective_algebraMap f.injective

private theorem case_one_one {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (Γ : ℕ → Submodule R M)
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] {𝔭 : Ideal (AssociatedGraded F)} [𝔭.IsPrime]
    (hE_nontriv : Nontrivial (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hL1 : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    {X Y Z : ReesMicroCompletion F 𝔭.primeCompl}
    (hX : microModParamHom F 𝔭.primeCompl X ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
    (hY : microModParamHom F 𝔭.primeCompl Y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
    (hZ : IsUnit (microModParamHom F 𝔭.primeCompl Z))
    (hcomm : X * Y - Y * X = microParam F 𝔭.primeCompl ^ 1 * Z) : False := by
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭
  let E := LocalizedModule S (AssociatedGradedModule Γ)
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
  let R_hat := ReesMicroCompletion F S; let M_hat := ReesModuleMicroCompletion F Γ S
  let t_hat : R_hat := microParam F S; let σ_R := microModParamHom F S
  let σ_M := microModuleModParamHom F Γ S
  have hX_lift : ∀ m : M_hat, ∃ y : M_hat, X • m = t_hat • y := fun m ↦ by
    rw [← microModuleModParamHom_eq_zero_iff, microModuleModParamHom_smul]
    exact (Module.mem_annihilator.mp (hL1 hX)) (σ_M m)
  have hY_lift : ∀ m : M_hat, ∃ y : M_hat, Y • m = t_hat • y := fun m ↦ by
    rw [← microModuleModParamHom_eq_zero_iff, microModuleModParamHom_smul]
    exact (Module.mem_annihilator.mp (hL1 hY)) (σ_M m)
  have ht_cancel : ∀ {m₁ m₂ : M_hat}, t_hat • m₁ = t_hat • m₂ → m₁ = m₂ := fun {m₁ m₂} hm ↦
    sub_eq_zero.mp ((microParam_smul_eq_zero_iff F Γ S (m₁ - m₂)).mp
      (by rw [smul_sub, hm, sub_self]))
  let A_fun := fun m ↦ Classical.choose (hX_lift m)
  have hA_spec : ∀ m, t_hat • A_fun m = X • m := fun m ↦ (Classical.choose_spec (hX_lift m)).symm
  let A_map : M_hat →ₗ[R] M_hat :=
    { toFun := A_fun
      map_add' := fun _ _ ↦ ht_cancel (by rw [smul_add, hA_spec, hA_spec, hA_spec, smul_add])
      map_smul' := fun r m ↦ ht_cancel <| by
        dsimp only [RingHom.id_apply]; rw [show t_hat • (r • A_fun m) = r • (t_hat • A_fun m) by
          rw [← algebraMap_smul R_hat r (A_fun m), ← algebraMap_smul R_hat r (t_hat • A_fun m),
            ← mul_smul, ← mul_smul, Subring.mem_center_iff.mp (microParam_mem_center F S)]]
        rw [hA_spec, hA_spec, ← algebraMap_smul R_hat r m, ← algebraMap_smul R_hat r (X • m),
          ← mul_smul, ← mul_smul]; exact congrArg (· • m) (Algebra.commutes r X).symm }
  have hA_t : ∀ m : M_hat, A_map (t_hat • m) = t_hat • A_map m := fun m ↦ ht_cancel <| by
    change t_hat • A_fun (t_hat • m) = t_hat • (t_hat • A_fun m); rw [hA_spec, ← mul_smul,
      Subring.mem_center_iff.mp (microParam_mem_center F S) X, mul_smul, hA_spec]
  have hAY : ∀ m : M_hat, A_map (Y • m) - Y • A_map m = Z • m := fun m ↦ ht_cancel <| by
    rw [smul_sub]; change t_hat • A_fun (Y • m) - t_hat • (Y • A_fun m) = _
    rw [hA_spec, ← mul_smul, ← mul_smul t_hat Y, ← Subring.mem_center_iff.mp
      (microParam_mem_center F S) Y, mul_smul Y t_hat, hA_spec, ← mul_smul, ← sub_smul,
      hcomm, pow_one, mul_smul]
  have hσ_t : σ_R t_hat = 0 := (microModParamHom_eq_zero_iff F S t_hat).mpr ⟨1, (mul_one _).symm⟩
  have hZ_ann : ∀ e : E, σ_R Z • e = 0 := fun e ↦ by
    obtain ⟨m, rfl⟩ := microModuleModParamHom_surjective F Γ S e; obtain ⟨w, hw⟩ := hY_lift m
    rw [← microModuleModParamHom_smul, ← hAY m, LinearMap.map_sub, show σ_M (A_map (Y • m)) = 0 by
      rw [hw, hA_t w, microModuleModParamHom_smul, hσ_t, zero_smul], show σ_M (Y • A_map m) = 0 by
      rw [microModuleModParamHom_smul]; exact (Module.mem_annihilator.mp (hL1 hY)) _, sub_zero]
  obtain ⟨e₁, e₂, he⟩ := hE_nontriv.exists_pair_ne; obtain ⟨u, hu⟩ := hZ
  have hz : ∀ e : E, e = 0 := fun e ↦ by
    have hue : u • e = 0 := by change (u : P_p) • e = 0; rw [hu]; exact hZ_ann e
    rw [← inv_smul_smul u e, hue, smul_zero]
  exact he ((hz e₁).trans (hz e₂).symm)

end LocalizationSetup

section AdjoinRootPureHelpers

private theorem adjoinRoot_coeff_mul_natCast {k₀ : Type*} [Field k₀] (K : ℕ) (z₀ : k₀) (r : ℕ) :
    (algebraMap k₀ (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) z₀ *
      AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ (K - 1)) * (r : AdjoinRoot _) =
      AdjoinRoot.mk (Polynomial.X ^ K) (Polynomial.C (z₀ * (r : k₀)) * Polynomial.X ^ (K - 1)) := by
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul,
    ← map_natCast (algebraMap k₀ _)]
  change (algebraMap k₀ _ z₀ * AdjoinRoot.root _ ^ (K - 1)) * algebraMap k₀ _ (r : k₀) =
    algebraMap k₀ _ z₀ * algebraMap k₀ _ (r : k₀) * AdjoinRoot.root _ ^ (K - 1)
  ring

private theorem adjoinRoot_pow_repr_sum {k₀ : Type*} [Field k₀] (K : ℕ)
    (a : AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) :
    a = ∑ i : Fin (Polynomial.X ^ K : Polynomial k₀).natDegree,
      algebraMap k₀ _ ((AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr a i) *
        AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ i.1 := by
  let polyK : Polynomial k₀ := Polynomial.X ^ K
  let pb := AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K : polyK.Monic)
  have hsymm := AdjoinRoot.powerBasisAux'_repr_symm_apply (Polynomial.monic_X_pow K : polyK.Monic)
    (pb.repr a)
  rw [pb.repr.symm_apply_apply] at hsymm; conv_lhs => rw [hsymm, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

private theorem adjoinRoot_pow_mul_split {k₀ : Type*} [Field k₀] (K t : ℕ)
    (a : AdjoinRoot (Polynomial.X ^ K : Polynomial k₀))
    (ha : ∀ i : Fin (Polynomial.X ^ K : Polynomial k₀).natDegree, i.1 < t →
      (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr a i = 0) :
    a = AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ t *
      ∑ i : Fin (Polynomial.X ^ K : Polynomial k₀).natDegree, if t ≤ i.1 then
        algebraMap k₀ _ ((AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr a i) *
          AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ (i.1 - t) else 0 := by
  let polyK : Polynomial k₀ := Polynomial.X ^ K
  let pb := AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K : polyK.Monic)
  let root₀ := AdjoinRoot.root polyK
  (conv_lhs => rw [adjoinRoot_pow_repr_sum K a]); rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi
  · rw [← mul_assoc, ← Algebra.commutes (pb.repr a i) (root₀ ^ t), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hi]
  · rw [ha i (not_le.mp hi), map_zero, zero_mul, mul_zero]

private theorem module_smul_finset_sum_eq {S' N' : Type*} [Semiring S'] [AddCommMonoid N']
    [Module S' N'] {n : ℕ} (a : S') (f g : Fin n → S') (e : Fin n → N')
    (h : ∀ j, f j = a * g j) (hsum : ∑ j, f j • e j = 0) :
    a • ∑ j, g j • e j = 0 := by
  rw [Finset.smul_sum]; simpa only [← mul_smul, ← h] using hsum

private theorem module_smul_sub_finset_sum {C' V' : Type*} [CommRing C'] [AddCommGroup V']
    [Module C' V'] {r : ℕ} (u : C') (a : V') (v : Fin r → V') :
    u • (a - ∑ j, v j) = u • a - ∑ j, u • v j := by
  rw [smul_sub, Finset.smul_sum]

private theorem adjoinRoot_tail_split_smul {k₀ V₀ : Type*} [Field k₀] [AddCommGroup V₀]
    {K t : ℕ} (ht_lt : t < (Polynomial.X ^ K : Polynomial k₀).natDegree)
    [Module (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) V₀]
    (a : AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) (v : V₀) :
    (∑ i : Fin (Polynomial.X ^ K : Polynomial k₀).natDegree,
      if t ≤ i.1 then algebraMap k₀ (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀))
        ((AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr a i) *
        AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ (i.1 - t) else 0) • v -
      (algebraMap k₀ (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀))
        ((AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr a ⟨t, ht_lt⟩)) • v =
    AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) •
      ∑ i ∈ Finset.univ.erase ⟨t, ht_lt⟩, (if t ≤ i.1 then
        algebraMap k₀ (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀))
          ((AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr a i) *
          AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ (i.1 - t - 1) else 0) • v := by
  let polyK : Polynomial k₀ := Polynomial.X ^ K
  let pb := AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K : polyK.Monic)
  let root₀ := AdjoinRoot.root polyK
  rw [Finset.sum_smul]
  have hsplit : (∑ i : Fin polyK.natDegree, (if t ≤ i.1 then
      algebraMap k₀ _ (pb.repr a i) * root₀ ^ (i.1 - t) else 0) • v) =
      (algebraMap k₀ (AdjoinRoot polyK) (pb.repr a ⟨t, ht_lt⟩)) • v + root₀ •
        ∑ i ∈ Finset.univ.erase ⟨t, ht_lt⟩,
          (if t ≤ i.1 then algebraMap k₀ _ (pb.repr a i) * root₀ ^ (i.1 - t - 1) else 0) • v := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨t, ht_lt⟩), Finset.smul_sum]
    congr 1
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne := (Finset.mem_erase.mp hi).1; split_ifs with hti
      · have hlt : t < i.1 := lt_of_le_of_ne hti fun h ↦ hne (Fin.ext h.symm)
        (conv_lhs =>
          rw [show i.1 - t = (i.1 - t - 1) + 1 by omega, pow_succ, ← mul_assoc, mul_comm _ root₀])
        rw [mul_smul]
      · simp only [zero_smul, smul_zero]
  rw [hsplit, add_sub_cancel_left]

private theorem finite_of_surj_quot_map {k₀ M' W Q : Type*} [Field k₀]
    [AddCommGroup M'] [AddCommGroup W] [Module k₀ W] [AddCommGroup Q] [Module k₀ Q]
    [Module.Finite k₀ Q] (π : M' → W) (hsurj : Function.Surjective π)
    (hπ_add : ∀ m₁ m₂, π (m₁ + m₂) = π m₁ + π m₂)
    (Φ : M' → Q) (hΦ_add : ∀ m₁ m₂, Φ (m₁ + m₂) = Φ m₁ + Φ m₂)
    (hΦ_sub : ∀ m₁ m₂, Φ (m₁ - m₂) = Φ m₁ - Φ m₂)
    (hwd : ∀ m₁ m₂, π m₁ = π m₂ → Φ m₁ = Φ m₂)
    (hΦ_smul : ∀ (c : k₀) (m : M'), ∃ m', π m' = c • π m ∧ Φ m' = c • Φ m)
    (hker : ∀ m₁ m₂, Φ (m₁ - m₂) = 0 → π m₁ = π m₂) :
    Module.Finite k₀ W := by
  classical
  let pick : W → M' := fun w ↦ Classical.choose (hsurj w)
  have hpick : ∀ w, π (pick w) = w := fun w ↦ Classical.choose_spec (hsurj w)
  let Φ_W : W →ₗ[k₀] Q :=
    { toFun := fun w ↦ Φ (pick w)
      map_add' := fun w₁ w₂ ↦ by
        have hadd : π (pick (w₁ + w₂)) = π (pick w₁ + pick w₂) := by
          rw [hpick, hπ_add, hpick, hpick]
        exact (hwd _ _ hadd).trans (hΦ_add (pick w₁) (pick w₂))
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply]
        obtain ⟨m', hmπ, hmΦ⟩ := hΦ_smul c (pick w)
        exact (hwd _ m' (by rw [hpick, hmπ, hpick])).trans hmΦ }
  have hΦ_inj : Function.Injective Φ_W := fun w₁ w₂ h ↦ by
    obtain ⟨m₁, rfl⟩ := hsurj w₁; obtain ⟨m₂, rfl⟩ := hsurj w₂
    have h0 : Φ (m₁ - m₂) = 0 := (hΦ_sub m₁ m₂).trans (sub_eq_zero.mpr (by
      rw [← hwd _ m₁ (hpick _), ← hwd _ m₂ (hpick _)]; exact h))
    exact hker m₁ m₂ h0
  exact Module.Finite.of_injective Φ_W hΦ_inj

private theorem finite_of_surj_pi_quot_map {k₀ M' W ι : Type*} [Field k₀] [Finite ι]
    (Q : ι → Type*) [AddCommGroup M'] [AddCommGroup W] [Module k₀ W]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module k₀ (Q i)] [∀ i, Module.Finite k₀ (Q i)]
    (π : M' → W) (hsurj : Function.Surjective π)
    (hπ_add : ∀ m₁ m₂, π (m₁ + m₂) = π m₁ + π m₂)
    (Φ : M' → ∀ i, Q i) (hΦ_add : ∀ m₁ m₂, Φ (m₁ + m₂) = Φ m₁ + Φ m₂)
    (hΦ_sub : ∀ m₁ m₂, Φ (m₁ - m₂) = Φ m₁ - Φ m₂)
    (hwd : ∀ m₁ m₂, π m₁ = π m₂ → Φ m₁ = Φ m₂)
    (hΦ_smul : ∀ (c : k₀) (m : M'), ∃ m', π m' = c • π m ∧ ∀ i, Φ m' i = c • Φ m i)
    (hker : ∀ m₁ m₂, Φ (m₁ - m₂) = 0 → π m₁ = π m₂) :
    Module.Finite k₀ W :=
  finite_of_surj_quot_map π hsurj hπ_add Φ hΦ_add hΦ_sub hwd
    (fun c m ↦ let ⟨m', hmπ, hmΦ⟩ := hΦ_smul c m; ⟨m', hmπ, funext hmΦ⟩) hker

private theorem trace_lie_smul_id_eq_zero {R₀ V₀ : Type*} [CommRing R₀] [Nontrivial R₀]
    [AddCommGroup V₀] [Module R₀ V₀] {r : ℕ} (b : Module.Basis (Fin r) R₀ V₀)
    (A B : V₀ →ₗ[R₀] V₀) (z : R₀) (h : A * B - B * A = z • LinearMap.id) :
    z * (r : R₀) = 0 := by
  let _ : Module.Free R₀ V₀ := Module.Free.of_basis b
  let _ : Module.Finite R₀ V₀ := Module.Finite.of_basis b
  have htr := LinearMap.trace_lie A B
  rw [Ring.lie_def, h, LinearMap.map_smul, LinearMap.trace_id,
    Module.finrank_eq_card_basis b, Fintype.card_fin, smul_eq_mul] at htr
  exact htr

end AdjoinRootPureHelpers

section GabberTraceArgument

variable {R A M : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (Γ : ℕ → Submodule R M) [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
  (𝔭 : Ideal (AssociatedGraded F)) [𝔭.IsPrime]

private noncomputable abbrev microSubK (L' K : ℕ) :
    Submodule (MicroExtRing F 𝔭.primeCompl (L' + 1)) (MicroExtMod F Γ 𝔭 L') :=
  Ideal.span ({microExtParam F 𝔭.primeCompl (L' + 1) ^ K} :
    Set (MicroExtRing F 𝔭.primeCompl (L' + 1))) •
    (⊤ : Submodule (MicroExtRing F 𝔭.primeCompl (L' + 1)) (MicroExtMod F Γ 𝔭 L'))

private noncomputable abbrev MicroQuotV (L' K : ℕ) : Type _ :=
  MicroExtMod F Γ 𝔭 L' ⧸ microSubK F Γ 𝔭 L' K

private theorem mem_microSubK_iff (L' K : ℕ) (v : MicroExtMod F Γ 𝔭 L') :
    v ∈ microSubK F Γ 𝔭 L' K ↔ ∃ w : MicroExtMod F Γ 𝔭 L',
      v = microExtParam F 𝔭.primeCompl (L' + 1) ^ K • w := by
  let S := 𝔭.primeCompl; let u := microExtParam F S (L' + 1)
  refine ⟨fun hv ↦ Submodule.smul_induction_on hv (fun r hr m _ ↦ ?_)
    fun _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ + w₂, by rw [smul_add, h₁, h₂]⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top⟩
  rcases mem_span_singleton_left hr with ⟨q, rfl⟩
  exact ⟨q • m, by rw [mul_smul, ← mul_smul q (u ^ K), Subring.mem_center_iff.mp
    (Subring.pow_mem (Subring.center _) (microExtParam_mem_center F S (L' + 1)) K) q, mul_smul]⟩

private theorem microQuotIdeal_le_annihilator_microQuotV {d : ℕ} (hd : HasCommutatorDegree F d)
    {L' K : ℕ} (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) :
    microQuotIdeal F 𝔭 L' K ≤
      Module.annihilator (MicroExtRing F 𝔭.primeCompl (L' + 1)) (MicroQuotV F Γ 𝔭 L' K) := by
  have _ := hd; have _ := hK
  rw [microQuotIdeal_def, Ideal.span_le]; rintro r (rfl | ⟨c, hc, rfl⟩) <;>
    rw [SetLike.mem_coe, Module.mem_annihilator] <;> intro v <;>
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  · exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_microSubK_iff F Γ 𝔭 L' K _).mpr ⟨m, rfl⟩)
  · change (microSubK F Γ 𝔭 L' K).mkQ (microExtIncl F 𝔭.primeCompl (L' + 1) c • m) = 0
    rw [microExtIncl_smul]
    obtain ⟨w, hw⟩ := exists_microExtParam_pow_smul_eq_of_mem_comap_pow F Γ 𝔭 L' hL' K hc m
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_microSubK_iff F Γ 𝔭 L' K _).mpr ⟨w, hw.symm⟩)

private theorem mem_span_smul_top_singleton_iff {C V : Type*} [CommRing C] [AddCommGroup V]
    [Module C V] (u : C) (v : V) :
    v ∈ Ideal.span ({u} : Set C) • (⊤ : Submodule C V) ↔ ∃ v' : V, v = u • v' := by
  refine ⟨fun hv ↦ Submodule.smul_induction_on hv (fun r hr m _ ↦ ?_)
    fun _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ ↦ ⟨v₁ + v₂, by rw [h₁, h₂, smul_add]⟩,
    fun ⟨v', hv'⟩ ↦ hv' ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top⟩
  rcases Ideal.mem_span_singleton.mp hr with ⟨q, rfl⟩
  exact ⟨q • m, mul_smul u q m⟩

private theorem microQuot_ker_smul_mem {d : ℕ} (hd : HasCommutatorDegree F d) {L' K : ℕ}
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    {x : MicroQuotRing F 𝔭 L' K} (hx : sec.projC x = 0) (v : MicroQuotV F Γ 𝔭 L' K) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    ∃ v' : MicroQuotV F Γ 𝔭 L' K, x • v =
      microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1)) • v' := by
  let _ := microQuotCommRing F 𝔭 hd hK
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  let _ := microQuotModule F 𝔭 hd hK hJ
  let S := 𝔭.primeCompl; let u := microExtParam F S (L' + 1)
  let π_V := (microSubK F Γ 𝔭 L' K).mkQ
  obtain ⟨a, ha, w, rfl⟩ := sec.ker_decomp x hx
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  dsimp only
  change ∃ v', microQuotMk F 𝔭 hd hK (microExtIncl F 𝔭.primeCompl (L' + 1) a + u * w) • π_V m = _
  rw [microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ), ← π_V.map_smul, add_smul,
    microExtIncl_smul, mul_smul]
  obtain ⟨w₁, hw₁⟩ := exists_microExtParam_smul_eq_of_mem_maximalIdeal F Γ 𝔭 L' hL' ha m
  rw [← hw₁, ← smul_add, π_V.map_smul]
  exact ⟨π_V (w₁ + w • m), by
    rw [microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ)]⟩

private theorem microQuotW_nontrivial {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hE_nontriv : Nontrivial (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK1 : 1 ≤ K)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let u_C := microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1))
    Nontrivial (MicroQuotV F Γ 𝔭 L' K ⧸
      (Ideal.span ({u_C} : Set (MicroQuotRing F 𝔭 L' K)) •
        (⊤ : Submodule (MicroQuotRing F 𝔭 L' K) (MicroQuotV F Γ 𝔭 L' K)))) := by
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭; let 𝔪 := IsLocalRing.maximalIdeal P_p
  let E := LocalizedModule S (AssociatedGradedModule Γ); let u := microExtParam F S (L' + 1)
  let M' := MicroExtMod F Γ 𝔭 L'; let V := MicroQuotV F Γ 𝔭 L' K
  let π_V : M' →ₗ[MicroExtRing F S (L' + 1)] V := (microSubK F Γ 𝔭 L' K).mkQ
  let _ := microQuotCommRing F 𝔭 hd hK
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  let _ := microQuotModule F 𝔭 hd hK hJ
  let C := MicroQuotRing F 𝔭 L' K; let u_C : C := microQuotMk F 𝔭 hd hK u
  let U₁_V : Submodule C V := Ideal.span ({u_C} : Set C) • (⊤ : Submodule C V)
  have hU₁_V_mem : ∀ v : V, v ∈ U₁_V ↔ ∃ v' : V, v = u_C • v' :=
    mem_span_smul_top_singleton_iff u_C
  rw [← not_subsingleton_iff_nontrivial]; intro hsub
  have h1 : ∀ m₀ : ReesModuleMicroCompletion F Γ S, m₀ ∈ microFilteredSubmodule F Γ 𝔭 1 := by
    intro m₀; let m : M' := ⟨fun i ↦ if i.1 = L' then m₀ else 0, fun i ↦ by
      split_ifs with hi
      · rw [hi, Nat.sub_self, microFilteredSubmodule_zero]; exact Submodule.mem_top
      · exact Submodule.zero_mem _⟩
    obtain ⟨v', hv'⟩ := (hU₁_V_mem _).mp
      ((Submodule.Quotient.mk_eq_zero U₁_V).mp (@Subsingleton.elim _ hsub _ _))
    obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    have hv'' : π_V m = π_V (u • w₁) := by
      rw [π_V.map_smul, ← microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ)]; exact hv'
    obtain ⟨w₂, hw₂⟩ := (mem_microSubK_iff F Γ 𝔭 L' K _).mp ((Submodule.Quotient.eq _).mp hv'')
    let w : M' := w₁ + u ^ (K - 1) • w₂
    have hw : m = u • w := by
      rw [smul_add, ← mul_smul, ← pow_succ', show K - 1 + 1 = K by omega, ← hw₂]; abel
    have hmL := congrArg (fun x : M' ↦ x.val ⟨L', Nat.lt_succ_self L'⟩) hw
    dsimp only [m] at hmL; simp only [↓reduceIte] at hmL
    rw [microExtParam_smul_eq_shift, microExtShift_val] at hmL; split_ifs at hmL with hL0
    · exact hmL ▸ microParam_smul_mem_microFilteredSubmodule F Γ 𝔭 1 _
    · simpa only [hmL, show L' - (L' - 1) = 1 by omega] using w.prop ⟨L' - 1, by omega⟩
  let N : ℕ → Submodule P_p E := fun k ↦ 𝔪 ^ k • (⊤ : Submodule P_p E)
  have htop_le : (⊤ : Submodule P_p E) ≤ N 1 := fun e _ ↦ by
    obtain ⟨m₀, rfl⟩ := microModuleModParamHom_surjective F Γ S e
    simpa only [N, pow_one] using (mem_microFilteredSubmodule_iff F Γ 𝔭 1 m₀).mp (h1 m₀)
  have hpow_le : ∀ k : ℕ, (⊤ : Submodule P_p E) ≤ N k := Nat.rec
    (by dsimp only [N]; rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]) fun k ih ↦ le_trans
      htop_le (by dsimp only [N]; rw [pow_one, pow_succ', ← ideal_smul_ideal_smul]; exact
        Submodule.smul_mono le_rfl ih)
  have hbot : (⊤ : Submodule P_p E) ≤ ⊥ := le_trans (hpow_le (L' + 1)) (Submodule.smul_le.mpr
    fun _ hb e _ ↦ (Submodule.mem_bot _).mpr ((Module.mem_annihilator.mp (hL' hb)) e))
  have hz : ∀ e : E, e = 0 := fun e ↦
    (Submodule.mem_bot P_p).mp (hbot (Submodule.mem_top : e ∈ (⊤ : Submodule P_p E)))
  exact (not_subsingleton_iff_nontrivial.mpr hE_nontriv) ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

private theorem microQuot_u_mem_iff {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK1 : 1 ≤ K)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (m : MicroExtMod F Γ 𝔭 L') :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let u_C := microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1))
    (microSubK F Γ 𝔭 L' K).mkQ m ∈
      (Ideal.span ({u_C} : Set (MicroQuotRing F 𝔭 L' K)) •
        (⊤ : Submodule (MicroQuotRing F 𝔭 L' K) (MicroQuotV F Γ 𝔭 L' K))) ↔
      ∃ w : MicroExtMod F Γ 𝔭 L', m = microExtParam F 𝔭.primeCompl (L' + 1) • w := by
  let _ := microQuotCommRing F 𝔭 hd hK
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  let _ := microQuotModule F 𝔭 hd hK hJ
  let u := microExtParam F 𝔭.primeCompl (L' + 1)
  let u_C := microQuotMk F 𝔭 hd hK u
  let π_V := (microSubK F Γ 𝔭 L' K).mkQ
  dsimp only
  rw [mem_span_smul_top_singleton_iff u_C]
  refine ⟨fun ⟨v', hv'⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    have hv'' : π_V m = π_V (u • w₁) := by
      rw [π_V.map_smul, ← microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ)]; exact hv'
    obtain ⟨w₂, hw₂⟩ := (mem_microSubK_iff F Γ 𝔭 L' K _).mp ((Submodule.Quotient.eq _).mp hv'')
    exact ⟨w₁ + u ^ (K - 1) • w₂, by rw [smul_add, ← mul_smul, ← pow_succ',
      show K - 1 + 1 = K by omega, ← hw₂]; abel⟩
  · rw [hw, π_V.map_smul, ← microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ)]
    exact ⟨π_V w, rfl⟩

private theorem microExtMod_exists_param_smul_of_mem {L' : ℕ}
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (v : MicroExtMod F Γ 𝔭 L')
    (hv_i : let P_p := Localization.AtPrime 𝔭
      let 𝔪 := IsLocalRing.maximalIdeal P_p
      let _ : AddCommGroup (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)) :=
        Module.addCommMonoidToAddCommGroup P_p
      ∀ i : Fin (L' + 1), microModuleModParamHom F Γ 𝔭.primeCompl (v.val i) ∈
        𝔪 ^ (L' - i.1 + 1) • (⊤ : Submodule P_p
          (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))) :
    ∃ w : MicroExtMod F Γ 𝔭 L', v = microExtParam F 𝔭.primeCompl (L' + 1) • w := by
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭; let 𝔪 := IsLocalRing.maximalIdeal P_p
  let E := LocalizedModule S (AssociatedGradedModule Γ)
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
  let σ_M := microModuleModParamHom F Γ S
  have hv0 : σ_M (v.val ⟨0, Nat.zero_lt_succ L'⟩) = 0 := Submodule.smul_induction_on
    (p := fun e ↦ e = 0)
    (by simpa only [Nat.sub_zero] using hv_i ⟨0, Nat.zero_lt_succ L'⟩)
    (fun _ hb e _ ↦ (Module.mem_annihilator.mp (hL' hb)) e) fun _ _ h₁ h₂ ↦ by
      rw [h₁, h₂, add_zero]
  obtain ⟨y, hy⟩ := (microModuleModParamHom_eq_zero_iff F Γ S (v.val ⟨0, _⟩)).mp hv0
  let w_fun : Fin (L' + 1) → _ :=
    fun i ↦ if hi : i.1 < L' then v.val ⟨i.1 + 1, by omega⟩ else y
  refine ⟨⟨w_fun, fun i ↦ ?_⟩, MicroExtMod.ext F Γ 𝔭 (funext fun i ↦ ?_)⟩
  · dsimp only [w_fun]; split_ifs with hi
    · exact (mem_microFilteredSubmodule_iff F Γ 𝔭 (L' - i.1) _).mpr
        (by simpa only [show L' - (i.1 + 1) + 1 = L' - i.1 by omega] using
          hv_i ⟨i.1 + 1, by omega⟩)
    · rw [show L' - i.1 = 0 by omega, microFilteredSubmodule_zero]; exact Submodule.mem_top
  · rw [microExtParam_smul_eq_shift, microExtShift_val]; by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, Nat.zero_lt_succ L'⟩ := Fin.ext hi
      simp only [hi, ↓reduceDIte, ↓reduceIte, w_fun, Nat.lt_irrefl]
      rw [hi0]; exact hy
    · have hi_lt : i.1 < L' + 1 := i.isLt
      simp only [hi, ↓reduceIte, w_fun, show i.1 - 1 < L' by omega, ↓reduceDIte]
      exact congrArg v.val (Fin.ext (by dsimp only; omega))

private theorem microExtMod_param_smul_mem {L' : ℕ} (w : MicroExtMod F Γ 𝔭 L')
    (i : Fin (L' + 1)) :
    let P_p := Localization.AtPrime 𝔭
    let 𝔪 := IsLocalRing.maximalIdeal P_p
    let _ : AddCommGroup (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)) :=
      Module.addCommMonoidToAddCommGroup P_p
    microModuleModParamHom F Γ 𝔭.primeCompl
        ((microExtParam F 𝔭.primeCompl (L' + 1) • w).val i) ∈
      𝔪 ^ (L' - i.1 + 1) • (⊤ : Submodule P_p
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ))) := by
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭; let 𝔪 := IsLocalRing.maximalIdeal P_p
  let E := LocalizedModule S (AssociatedGradedModule Γ)
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
  let σ_M := microModuleModParamHom F Γ S
  change σ_M ((microExtParam F S (L' + 1) • w).val i) ∈ 𝔪 ^ (L' - i.1 + 1) • (⊤ : Submodule P_p E)
  rw [microExtParam_smul_eq_shift, microExtShift_val]; split_ifs with hi
  · rw [microModuleModParamHom_smul, (microModParamHom_eq_zero_iff F S _).mpr
      ⟨1, (mul_one _).symm⟩, zero_smul]; exact Submodule.zero_mem _
  · have hi_lt : i.1 < L' + 1 := i.isLt
    have hw_prop := (mem_microFilteredSubmodule_iff F Γ 𝔭 (L' - (i.1 - 1)) _).mp
      (w.prop ⟨i.1 - 1, by omega⟩)
    rwa [show L' - (i.1 - 1) = L' - i.1 + 1 by omega] at hw_prop

private theorem microQuotW_smul_eq {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (a : ReesMicroCompletion F 𝔭.primeCompl) (m : MicroExtMod F Γ 𝔭 L') :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let P_p := Localization.AtPrime 𝔭; let k₀ := IsLocalRing.ResidueField P_p
    let u_C := microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1))
    let _ : _root_.Algebra k₀ (MicroQuotRing F 𝔭 L' K) := RingHom.toAlgebra sec.s₀
    let _ : Module k₀ (MicroQuotV F Γ 𝔭 L' K) := Module.compHom _ sec.s₀
    let U₁_V : Submodule (MicroQuotRing F 𝔭 L' K) (MicroQuotV F Γ 𝔭 L' K) :=
      Ideal.span ({u_C} : Set _) • ⊤
    let _ : IsScalarTower k₀ (MicroQuotRing F 𝔭 L' K) (MicroQuotV F Γ 𝔭 L' K) :=
      ⟨fun c x v ↦ mul_smul (sec.s₀ c) x v⟩
    let q_W : MicroQuotV F Γ 𝔭 L' K →ₗ[k₀] (MicroQuotV F Γ 𝔭 L' K ⧸ U₁_V) :=
      (U₁_V.restrictScalars k₀).mkQ
    q_W ((microSubK F Γ 𝔭 L' K).mkQ (a • m)) =
      IsLocalRing.residue P_p (microModParamHom F 𝔭.primeCompl a) •
        q_W ((microSubK F Γ 𝔭 L' K).mkQ m) := by
  intro _ _ P_p k₀ u_C _ _ U₁_V _ q_W
  let S := 𝔭.primeCompl
  let σ_R := microModParamHom F S; let ι_ext := microExtIncl F S (L' + 1)
  let π_V := (microSubK F Γ 𝔭 L' K).mkQ; let mkC := microQuotMk F 𝔭 hd hK
  let res := IsLocalRing.residue P_p
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  have hker : sec.projC (sec.s₀ (res (σ_R a)) - mkC (ι_ext a)) = 0 := by
    rw [map_sub, sec.π_s₀, sec.π_incl, sub_self]
  rw [eq_comm]; change q_W (sec.s₀ (res (σ_R a)) • π_V m) = _
  rw [← sub_eq_zero, ← q_W.map_sub, ← microExtIncl_smul F Γ 𝔭 L' a m,
    π_V.map_smul, ← microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ), ← sub_smul]
  obtain ⟨v', hv'⟩ := microQuot_ker_smul_mem F Γ 𝔭 hd hL' hK sec hker (π_V m)
  rw [hv']
  exact (Submodule.Quotient.mk_eq_zero (U₁_V.restrictScalars k₀)).mpr
    ((mem_span_smul_top_singleton_iff u_C _).mpr ⟨v', rfl⟩)

private theorem microQuotW_finite [IsNoetherianRing (AssociatedGraded F)]
    {d L' K : ℕ} (hd : HasCommutatorDegree F d) (hgood : IsGoodModuleFiltration F Γ)
    (hK1 : 1 ≤ K)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
    let C := MicroQuotRing F 𝔭 L' K
    let u_C : C := microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1))
    let _ : _root_.Algebra k₀ C := RingHom.toAlgebra sec.s₀
    let _ : Module k₀ (MicroQuotV F Γ 𝔭 L' K) := Module.compHom _ sec.s₀
    let _ : IsScalarTower k₀ C (MicroQuotV F Γ 𝔭 L' K) :=
      ⟨fun c x v ↦ mul_smul (sec.s₀ c) x v⟩
    let U₁_V : Submodule C (MicroQuotV F Γ 𝔭 L' K) := Ideal.span ({u_C} : Set C) • ⊤
    Module.Finite k₀ (MicroQuotV F Γ 𝔭 L' K ⧸ U₁_V) := by
  intro _ _ k₀ C u_C _ _ _ U₁_V
  classical
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭
  let 𝔪 := IsLocalRing.maximalIdeal P_p; let E := LocalizedModule S (AssociatedGradedModule Γ)
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup P_p
  let σ_R := microModParamHom F S; let σ_M := microModuleModParamHom F Γ S
  let u := microExtParam F S (L' + 1)
  let M' := MicroExtMod F Γ 𝔭 L'; let V := MicroQuotV F Γ 𝔭 L' K
  let π_V : M' →ₗ[MicroExtRing F S (L' + 1)] V := (microSubK F Γ 𝔭 L' K).mkQ
  let res := IsLocalRing.residue P_p
  let W := V ⧸ U₁_V
  let q_W : V →ₗ[k₀] W := (U₁_V.restrictScalars k₀).mkQ
  let q_W' : V →ₗ[k₀] W := U₁_V.mkQ.restrictScalars k₀
  have hqW_eq : ∀ v : V, q_W' v = q_W v := fun _ ↦ rfl
  have hU₁_M_mem : ∀ m : M', π_V m ∈ U₁_V ↔ ∃ w : M', m = u • w :=
    microQuot_u_mem_iff F Γ 𝔭 hd hK1 hL' hK
  let N : ℕ → Submodule P_p E := fun k ↦ 𝔪 ^ k • (⊤ : Submodule P_p E)
  let Q : ℕ → Type _ := fun k ↦ N k ⧸ (N (k + 1)).comap (N k).subtype
  have hQ_ann : ∀ k : ℕ, 𝔪 ≤ Module.annihilator P_p (Q k) := microGradedQuot_ann F Γ 𝔭
  let instQ : ∀ k : ℕ, Module k₀ (Q k) := fun k ↦ moduleQuotientOfLeAnnihilator 𝔪 (hQ_ann k)
  let _ := instQ
  have hfin_Q : ∀ k : ℕ, Module.Finite k₀ (Q k) := microGradedQuot_finite F Γ 𝔭 hgood
  let Φ_fun : M' → (∀ i : Fin (L' + 1), Q (L' - i.1)) := fun v i ↦ Submodule.Quotient.mk
    ⟨σ_M (v.val i), (mem_microFilteredSubmodule_iff F Γ 𝔭 (L' - i.1) (v.val i)).mp (v.prop i)⟩
  have hΦ_add : ∀ v₁ v₂ : M', Φ_fun (v₁ + v₂) = Φ_fun v₁ + Φ_fun v₂ := fun v₁ v₂ ↦
    funext fun i ↦ microGradedQuot_mk_add F Γ 𝔭 (L' - i.1) _ _ _ (map_add σ_M (v₁.val i) (v₂.val i))
  have hΦ_smul : ∀ (a : ReesMicroCompletion F S) (v : M') (i : Fin (L' + 1)),
      Φ_fun (a • v) i = res (σ_R a) • Φ_fun v i := fun a v i ↦
    microGradedQuot_mk_smul F Γ 𝔭 (L' - i.1) (σ_R a) _ _
      (microModuleModParamHom_smul F Γ S a (v.val i))
  have hΦ_sub : ∀ m₁ m₂ : M', Φ_fun (m₁ - m₂) = Φ_fun m₁ - Φ_fun m₂ := fun m₁ m₂ ↦
    funext fun i ↦ by
      rw [Pi.sub_apply]
      refine eq_sub_of_add_eq (by
        refine (microGradedQuot_mk_add F Γ 𝔭 (L' - i.1) _ _ _ ?_).symm
        rw [← map_add]
        exact congrArg σ_M (congrFun (congrArg MicroExtMod.val (sub_add_cancel m₁ m₂).symm) i))
  have hΦ_zero : ∀ v : M', Φ_fun v = 0 ↔ ∃ w : M', v = u • w := fun v ↦
    ⟨fun hv ↦ microExtMod_exists_param_smul_of_mem F Γ 𝔭 hL' v fun i ↦
        Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero
          ((N (L' - i.1 + 1)).comap (N (L' - i.1)).subtype)).mp (congrFun hv i)),
     fun ⟨w, hw⟩ ↦ hw ▸ funext fun i ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_comap.mpr (microExtMod_param_smul_mem F Γ 𝔭 w i))⟩
  have hqM_surj : Function.Surjective (fun m : M' ↦ q_W' (π_V m)) := fun w ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v; exact ⟨m, rfl⟩
  have hΦ_wd : ∀ m₁ m₂ : M', q_W' (π_V m₁) = q_W' (π_V m₂) → Φ_fun m₁ = Φ_fun m₂ := fun m₁ m₂ h ↦
    sub_eq_zero.mp ((hΦ_sub m₁ m₂).symm.trans ((hΦ_zero _).mpr ((hU₁_M_mem _).mp
      ((Submodule.Quotient.mk_eq_zero U₁_V).mp (by
        change q_W' (π_V m₁ - π_V m₂) = 0; rw [q_W'.map_sub, h, sub_self])))))
  have hΦ_smul' : ∀ (c : k₀) (m : M'),
      ∃ m' : M', q_W' (π_V m') = c • q_W' (π_V m) ∧
        ∀ i : Fin (L' + 1), Φ_fun m' i = c • Φ_fun m i := fun c m ↦ by
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (R := P_p) c
    obtain ⟨a, ha⟩ := microModParamHom_surjective F S y
    have hc : res (σ_R a) = c := (congrArg res ha).trans hy
    have hsm := (microQuotW_smul_eq F Γ 𝔭 hd hL' hK sec a m).trans (by rw [hc])
    refine ⟨a • m, ?_, fun i ↦ ?_⟩
    · simpa only [hqW_eq] using hsm
    · rw [← hc]; exact hΦ_smul a m i
  have hΦ_ker : ∀ m₁ m₂ : M', Φ_fun (m₁ - m₂) = 0 →
      q_W' (π_V m₁) = q_W' (π_V m₂) := fun m₁ m₂ h ↦ by
    rw [← sub_eq_zero, ← q_W'.map_sub, ← π_V.map_sub]
    exact (Submodule.Quotient.mk_eq_zero U₁_V).mpr
      ((hU₁_M_mem _).mpr ((hΦ_zero (m₁ - m₂)).mp h))
  exact @finite_of_surj_pi_quot_map k₀ M' W (Fin (L' + 1)) _ _ (fun i ↦ Q (L' - i.1)) _ _
    (Submodule.Quotient.module' U₁_V) (fun i ↦ inferInstance) (fun i ↦ instQ (L' - i.1))
    (fun i ↦ hfin_Q (L' - i.1)) (fun m : M' ↦ q_W' (π_V m)) hqM_surj
    (fun m₁ m₂ ↦ by rw [π_V.map_add, q_W'.map_add]) Φ_fun hΦ_add hΦ_sub hΦ_wd hΦ_smul' hΦ_ker

private theorem exists_microV_k0_lifting [IsNoetherianRing (AssociatedGraded F)]
    {d : ℕ} (hd : HasCommutatorDegree F d) (hgood : IsGoodModuleFiltration F Γ)
    (hE_nontriv : Nontrivial (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    {L' K : ℕ} (hK1 : 1 ≤ K)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
    let π_V := (microSubK F Γ 𝔭 L' K).mkQ
    let u_C := microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1))
    ∃ (r : ℕ) (e_M : Fin r → MicroExtMod F Γ 𝔭 L'), 0 < r ∧
      (∀ v : MicroQuotV F Γ 𝔭 L' K, ∃ (c : Fin r → k₀) (v' : MicroQuotV F Γ 𝔭 L' K),
        v = (∑ j : Fin r, sec.s₀ (c j) • π_V (e_M j)) + u_C • v') ∧
      (∀ c : Fin r → k₀, (∃ v' : MicroQuotV F Γ 𝔭 L' K,
        (∑ j : Fin r, sec.s₀ (c j) • π_V (e_M j)) = u_C • v') → ∀ j, c j = 0) := by
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭; let k₀ := IsLocalRing.ResidueField P_p
  let M' := MicroExtMod F Γ 𝔭 L'; let V := MicroQuotV F Γ 𝔭 L' K
  let π_V : M' →ₗ[MicroExtRing F S (L' + 1)] V := (microSubK F Γ 𝔭 L' K).mkQ
  let _ := microQuotCommRing F 𝔭 hd hK
  let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
  let C := MicroQuotRing F 𝔭 L' K; let u_C : C := microQuotMk F 𝔭 hd hK (microExtParam F S (L' + 1))
  let _ : _root_.Algebra k₀ C := RingHom.toAlgebra sec.s₀
  let _ : Module k₀ V := Module.compHom V sec.s₀
  let _ : IsScalarTower k₀ C V := ⟨fun c x v ↦ mul_smul (sec.s₀ c) x v⟩
  let U₁_V : Submodule C V := Ideal.span ({u_C} : Set C) • (⊤ : Submodule C V)
  let W := V ⧸ U₁_V; let q_W : V →ₗ[k₀] W := (U₁_V.restrictScalars k₀).mkQ
  have hU₁_V_mem : ∀ v : V, v ∈ U₁_V ↔ ∃ v' : V, v = u_C • v' :=
    mem_span_smul_top_singleton_iff u_C
  have _ : Nontrivial W := microQuotW_nontrivial F Γ 𝔭 hd hE_nontriv hK1 hL' hK
  have _ : Module.Finite k₀ W := microQuotW_finite F Γ 𝔭 hd hgood hK1 hL' hK sec
  have hqM_surj : Function.Surjective (fun m : M' ↦ q_W (π_V m)) := fun w ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v; exact ⟨m, rfl⟩
  let r := Module.finrank k₀ W; have hr_pos : 0 < r := Module.finrank_pos
  let b_W : Module.Basis (Fin r) k₀ W := Module.finBasis k₀ W
  let e_M := fun j ↦ Classical.choose (hqM_surj (b_W j))
  have he_W : ∀ j : Fin r, q_W (π_V (e_M j)) = b_W j :=
    fun j ↦ Classical.choose_spec (hqM_surj (b_W j))
  refine ⟨r, e_M, hr_pos, fun v ↦ ?_, fun c ⟨v', hv'⟩ ↦ ?_⟩
  · let c := b_W.repr (q_W v); let s' : V := ∑ j : Fin r, sec.s₀ (c j) • π_V (e_M j)
    have hq0 : q_W (v - s') = 0 := by
      dsimp only [s']; rw [q_W.map_sub, map_sum]
      have hc : ∀ j : Fin r, q_W (sec.s₀ (c j) • π_V (e_M j)) = c j • b_W j :=
        fun j ↦ by change q_W (c j • π_V (e_M j)) = _; rw [q_W.map_smul, he_W j]
      rw [Finset.sum_congr rfl fun j _ ↦ hc j]
      change q_W v - ∑ j : Fin r, (b_W.repr (q_W v)) j • b_W j = 0
      rw [b_W.sum_repr, sub_self]
    obtain ⟨v', hv'⟩ := (hU₁_V_mem _).mp
      ((Submodule.Quotient.mk_eq_zero (U₁_V.restrictScalars k₀)).mp hq0)
    exact ⟨c, v', by rw [← hv']; abel⟩
  · have hq0 : ∑ j : Fin r, c j • b_W j = 0 := by
      have hq' := congrArg q_W hv'; rw [map_sum] at hq'
      have hc : ∀ j : Fin r, q_W (sec.s₀ (c j) • (microSubK F Γ 𝔭 L' K).mkQ (e_M j)) =
          c j • b_W j :=
        fun j ↦ by change q_W (c j • π_V (e_M j)) = _; rw [q_W.map_smul, he_W j]
      rw [Finset.sum_congr rfl fun j _ ↦ hc j] at hq'; rw [hq']
      exact (Submodule.Quotient.mk_eq_zero (U₁_V.restrictScalars k₀)).mpr
        ((hU₁_V_mem _).mpr ⟨v', rfl⟩)
    exact (Fintype.linearIndependent_iff.mp b_W.linearIndependent) c hq0

private theorem microAdjoinHom_eval₂ {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK) :
    let _ := microQuotCommRing F 𝔭 hd hK
    Polynomial.eval₂ sec.s₀ (microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1)))
      (Polynomial.X ^ K) = 0 := by
  let _ := microQuotCommRing F 𝔭 hd hK
  dsimp only; rw [Polynomial.eval₂_X_pow, ← RingHom.map_pow]
  exact (microQuotMk_eq_zero_iff F 𝔭 hd hK _).mpr (Ideal.subset_span (Set.mem_union_left _ rfl))

private noncomputable def microAdjoinHom {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK) :
    let _ := microQuotCommRing F 𝔭 hd hK
    AdjoinRoot (Polynomial.X ^ K :
      Polynomial (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))) →+*
      MicroQuotRing F 𝔭 L' K :=
  let _ := microQuotCommRing F 𝔭 hd hK
  AdjoinRoot.lift sec.s₀ (microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1)))
    (microAdjoinHom_eval₂ F 𝔭 hd hK sec)

private theorem microAdjoinHom_of {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (c : IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) :
    let _ := microQuotCommRing F 𝔭 hd hK
    microAdjoinHom F 𝔭 hd hK sec (algebraMap _ _ c) = sec.s₀ c :=
  let _ := microQuotCommRing F 𝔭 hd hK
  AdjoinRoot.lift_of (microAdjoinHom_eval₂ F 𝔭 hd hK sec)

private theorem microAdjoinHom_root {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK) :
    let _ := microQuotCommRing F 𝔭 hd hK
    microAdjoinHom F 𝔭 hd hK sec (AdjoinRoot.root _) =
      microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1)) :=
  let _ := microQuotCommRing F 𝔭 hd hK
  AdjoinRoot.lift_root (microAdjoinHom_eval₂ F 𝔭 hd hK sec)

private theorem microQuotV_pow_sub_smul {d L' K t : ℕ} (hd : HasCommutatorDegree F d)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (ht : t < K) (w : MicroExtMod F Γ 𝔭 L') :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let u := microExtParam F 𝔭.primeCompl (L' + 1)
    let mkC := microQuotMk F 𝔭 hd hK
    (microSubK F Γ 𝔭 L' K).mkQ (u ^ (K - t) • w) =
      mkC u • (mkC (u ^ (K - t - 1)) • (microSubK F Γ 𝔭 L' K).mkQ w) := by
  intro _ _ u mkC
  let π_V := (microSubK F Γ 𝔭 L' K).mkQ
  let V := MicroQuotV F Γ 𝔭 L' K
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  have hu_split : u ^ (K - t) = u * u ^ (K - t - 1) := by
    conv_lhs => rw [show K - t = (K - t - 1) + 1 by omega, pow_succ']
  have h1 : mkC u • (mkC (u ^ (K - t - 1)) • π_V w) =
      u • (mkC (u ^ (K - t - 1)) • π_V w) :=
    microQuotMk_smul F 𝔭 (hd := hd) (hK := hK) (V := V) (hJ := hJ)
      u (mkC (u ^ (K - t - 1)) • π_V w)
  have h2 : mkC (u ^ (K - t - 1)) • π_V w = u ^ (K - t - 1) • π_V w :=
    microQuotMk_smul F 𝔭 (hd := hd) (hK := hK) (V := V) (hJ := hJ)
      (u ^ (K - t - 1)) (π_V w)
  have h3 : u • (u ^ (K - t - 1) • π_V w) = π_V (u ^ (K - t) • w) := by
    have ha := congrArg (u • ·) (π_V.map_smul (u ^ (K - t - 1)) w).symm
    have hb := (π_V.map_smul u (u ^ (K - t - 1) • w)).symm
    have hc : π_V (u • (u ^ (K - t - 1) • w)) = π_V ((u * u ^ (K - t - 1)) • w) :=
      congrArg π_V (mul_smul u (u ^ (K - t - 1)) w).symm
    have hd' : π_V ((u * u ^ (K - t - 1)) • w) = π_V (u ^ (K - t) • w) := by rw [← hu_split]
    exact ((ha.trans hb).trans hc).trans hd'
  exact ((h1.trans (congrArg (u • ·) h2)).trans h3).symm

private theorem microV_adjoinRoot_lift_cancel {d L' K r : ℕ} (hd : HasCommutatorDegree F d)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (e_M : Fin r → MicroExtMod F Γ 𝔭 L')
    (f g : Fin r → AdjoinRoot (Polynomial.X ^ K :
      Polynomial (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))))
    {t : ℕ} (ht : t ≤ K) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let _ : Module (AdjoinRoot (Polynomial.X ^ K :
        Polynomial (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))))
        (MicroQuotV F Γ 𝔭 L' K) :=
      Module.compHom (MicroQuotV F Γ 𝔭 L' K) (microAdjoinHom F 𝔭 hd hK sec)
    (∀ j : Fin r, f j = AdjoinRoot.root (Polynomial.X ^ K :
      Polynomial (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))) ^ t * g j) →
    (∑ i : Fin r, f i • (microSubK F Γ 𝔭 L' K).mkQ (e_M i) = 0) →
    ∃ w : MicroExtMod F Γ 𝔭 L',
      ∑ j : Fin r, g j • (microSubK F Γ 𝔭 L' K).mkQ (e_M j) =
        (microSubK F Γ 𝔭 L' K).mkQ (microExtParam F 𝔭.primeCompl (L' + 1) ^ (K - t) • w) := by
  intro _ _ _ hfg hsum
  classical
  let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
  let polyK : Polynomial k₀ := Polynomial.X ^ K
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  let u := microExtParam F 𝔭.primeCompl (L' + 1)
  let mkC := microQuotMk F 𝔭 hd hK; let u_C := mkC u
  let π_V := (microSubK F Γ 𝔭 L' K).mkQ; let V := MicroQuotV F Γ 𝔭 L' K
  let R₀ := AdjoinRoot polyK; let root₀ : R₀ := AdjoinRoot.root polyK
  let r₀ : R₀ →+* MicroQuotRing F 𝔭 L' K := microAdjoinHom F 𝔭 hd hK sec
  have hsmul_r₀ : ∀ (a : R₀) (v : V), r₀ a • v = a • v := fun _ _ ↦ rfl
  have hr₀_root : r₀ root₀ = u_C := microAdjoinHom_root F 𝔭 hd hK sec
  let e_V : Fin r → V := fun j ↦ π_V (e_M j)
  choose G hG_spec using fun j ↦ microQuotMk_surjective F 𝔭 hd hK (r₀ (g j))
  have hGe : ∀ j : Fin r, π_V (G j • e_M j) = g j • e_V j := fun j ↦ by
    have h1 : mkC (G j) • e_V j = G j • e_V j :=
      microQuotMk_smul F 𝔭 (hd := hd) (hK := hK) (V := V) (hJ := hJ) (G j) (e_V j)
    have h2 : r₀ (g j) • e_V j = mkC (G j) • e_V j := by rw [← hG_spec j]
    exact ((π_V.map_smul (G j) (e_M j)).trans h1.symm).trans
      (h2.symm.trans (hsmul_r₀ (g j) (e_V j)))
  have hπ_zero : π_V (u ^ t • ∑ j : Fin r, G j • e_M j) = 0 := by
    have h1 : π_V (u ^ t • ∑ j : Fin r, G j • e_M j) =
        r₀ (root₀ ^ t) • ∑ j : Fin r, g j • e_V j := by
      have hr : r₀ (root₀ ^ t) = mkC (u ^ t) := by rw [RingHom.map_pow, map_pow, hr₀_root]
      have hs : mkC (u ^ t) • ∑ j : Fin r, g j • e_V j =
          u ^ t • ∑ j : Fin r, g j • e_V j :=
        microQuotMk_smul F 𝔭 (hd := hd) (hK := hK) (V := V) (hJ := hJ) (u ^ t)
          (∑ j : Fin r, g j • e_V j)
      rw [π_V.map_smul, map_sum, Finset.sum_congr rfl fun j _ ↦ hGe j, ← hs, hr]
    rw [h1, hsmul_r₀]
    exact module_smul_finset_sum_eq (root₀ ^ t) f g e_V hfg hsum
  obtain ⟨w, hw⟩ := (mem_microSubK_iff F Γ 𝔭 L' K _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hπ_zero)
  have hcancel_sub : u ^ t • (∑ j : Fin r, G j • e_M j - u ^ (K - t) • w) = 0 := by
    rw [smul_sub, hw, ← mul_smul, ← pow_add, Nat.add_sub_cancel' ht, sub_self]
  have hcancel : ∑ j : Fin r, G j • e_M j = u ^ (K - t) • w := sub_eq_zero.mp
    ((microExtParam_pow_smul_eq_zero_iff F Γ 𝔭 L' t _).mp hcancel_sub)
  refine ⟨w, ?_⟩
  exact (Finset.sum_congr rfl fun j _ ↦ (hGe j).symm).trans
    ((map_sum π_V _ _).symm.trans (congrArg π_V hcancel))

private theorem microV_adjoinRoot_ind_step {d L' K r : ℕ} (hd : HasCommutatorDegree F d)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (e_M : Fin r → MicroExtMod F Γ 𝔭 L')
    (f : Fin r → AdjoinRoot (Polynomial.X ^ K :
      Polynomial (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))))
    {t : ℕ} (ht : t.succ ≤ K)
    (ih : ∀ i : Fin (Polynomial.X ^ K :
        Polynomial (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))).natDegree,
      i.1 < t → ∀ j : Fin r,
      (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr (f j) i = 0)
    (j_0 : Fin r) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
    let polyK : Polynomial k₀ := Polynomial.X ^ K
    let _ : Module (AdjoinRoot polyK) (MicroQuotV F Γ 𝔭 L' K) :=
      Module.compHom (MicroQuotV F Γ 𝔭 L' K) (microAdjoinHom F 𝔭 hd hK sec)
    (∀ c : Fin r → k₀,
      (∃ v' : MicroQuotV F Γ 𝔭 L' K,
        (∑ j : Fin r, sec.s₀ (c j) • (microSubK F Γ 𝔭 L' K).mkQ (e_M j)) =
          microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1)) • v') →
      ∀ j, c j = 0) →
    (∑ i : Fin r, f i • (microSubK F Γ 𝔭 L' K).mkQ (e_M i) = 0) →
    (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K)).repr (f j_0)
      ⟨t, by rw [Polynomial.natDegree_X_pow]; omega⟩ = 0 := by
  intro _ _ k₀ polyK _ he_indep hsum
  classical
  let u := microExtParam F 𝔭.primeCompl (L' + 1)
  let mkC := microQuotMk F 𝔭 hd hK; let u_C := mkC u
  let π_V := (microSubK F Γ 𝔭 L' K).mkQ; let V := MicroQuotV F Γ 𝔭 L' K
  have hdeg_polyK : polyK.natDegree = K := Polynomial.natDegree_X_pow K
  let R₀ := AdjoinRoot polyK; let root₀ : R₀ := AdjoinRoot.root polyK
  let r₀ : R₀ →+* MicroQuotRing F 𝔭 L' K := microAdjoinHom F 𝔭 hd hK sec
  have hsmul_r₀ : ∀ (a : R₀) (v : V), r₀ a • v = a • v := fun _ _ ↦ rfl
  have hr₀_of : ∀ c : k₀, r₀ (algebraMap k₀ R₀ c) = sec.s₀ c := microAdjoinHom_of F 𝔭 hd hK sec
  have hr₀_root : r₀ root₀ = u_C := microAdjoinHom_root F 𝔭 hd hK sec
  have hsec_alg : ∀ (c : k₀) (v : V), sec.s₀ c • v = algebraMap k₀ R₀ c • v := fun c v ↦ by
    rw [← hr₀_of c, hsmul_r₀]
  have hroot_smul : ∀ v : V, root₀ • v = u_C • v := fun v ↦ congrArg (· • v) hr₀_root
  let pb := AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow K : polyK.Monic)
  let e_V : Fin r → V := fun j ↦ π_V (e_M j)
  have ht_lt : t < polyK.natDegree := by rw [hdeg_polyK]; omega
  let g : Fin r → R₀ := fun j ↦ ∑ i : Fin polyK.natDegree,
    if t ≤ i.1 then algebraMap k₀ R₀ (pb.repr (f j) i) * root₀ ^ (i.1 - t) else 0
  have hfg : ∀ j : Fin r, f j = root₀ ^ t * g j := fun j ↦
    adjoinRoot_pow_mul_split K t (f j) fun i hi ↦ ih i hi j
  obtain ⟨w, hw⟩ :=
    microV_adjoinRoot_lift_cancel F Γ 𝔭 hd hL' hK sec e_M f g (by omega) hfg hsum
  have hπ_rhs := microQuotV_pow_sub_smul F Γ 𝔭 hd hL' hK (by omega : t < K) w
  have hπ_eq : ∑ j : Fin r, g j • e_V j = u_C • (mkC (u ^ (K - t - 1)) • π_V w) :=
    hw.trans hπ_rhs
  have hrem : ∀ j : Fin r, ∃ v_j : V,
      g j • e_V j - sec.s₀ (pb.repr (f j) ⟨t, ht_lt⟩) • e_V j = u_C • v_j := fun j ↦ by
    refine ⟨∑ i ∈ Finset.univ.erase ⟨t, ht_lt⟩, (if t ≤ i.1 then
      algebraMap k₀ R₀ (pb.repr (f j) i) * root₀ ^ (i.1 - t - 1) else 0) • e_V j, ?_⟩
    rw [hsec_alg, ← hroot_smul]
    exact adjoinRoot_tail_split_smul ht_lt (f j) (e_V j)
  choose v_j hv_j using hrem
  have hdecomp : ∃ v' : V, (∑ j : Fin r, sec.s₀ (pb.repr (f j) ⟨t, ht_lt⟩) • e_V j) =
      u_C • v' := by
    refine ⟨mkC (u ^ (K - t - 1)) • π_V w - ∑ j : Fin r, v_j j, ?_⟩
    rw [module_smul_sub_finset_sum u_C (mkC (u ^ (K - t - 1)) • π_V w) v_j,
      ← hπ_eq, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hv_j j, add_sub_cancel]
  exact he_indep _ hdecomp j_0

private theorem exists_microV_adjoinRoot_basis {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK1 : 1 ≤ K)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    {r : ℕ} (e_M : Fin r → MicroExtMod F Γ 𝔭 L')
    (he_gen : let _ := microQuotCommRing F 𝔭 hd hK
      let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
      ∀ v : MicroQuotV F Γ 𝔭 L' K,
        ∃ (c : Fin r → IsLocalRing.ResidueField (Localization.AtPrime 𝔭))
          (v' : MicroQuotV F Γ 𝔭 L' K),
          v = (∑ j : Fin r, sec.s₀ (c j) • (microSubK F Γ 𝔭 L' K).mkQ (e_M j)) +
            microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1)) • v')
    (he_indep : let _ := microQuotCommRing F 𝔭 hd hK
      let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
      ∀ c : Fin r → IsLocalRing.ResidueField (Localization.AtPrime 𝔭),
        (∃ v' : MicroQuotV F Γ 𝔭 L' K,
          (∑ j : Fin r, sec.s₀ (c j) • (microSubK F Γ 𝔭 L' K).mkQ (e_M j)) =
            microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1)) • v') →
        ∀ j, c j = 0) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
    let polyK : Polynomial k₀ := Polynomial.X ^ K
    let _ : Module (AdjoinRoot polyK) (MicroQuotV F Γ 𝔭 L' K) :=
      Module.compHom (MicroQuotV F Γ 𝔭 L' K) (microAdjoinHom F 𝔭 hd hK sec)
    Nonempty (Module.Basis (Fin r) (AdjoinRoot polyK) (MicroQuotV F Γ 𝔭 L' K)) := by
  intro _ _ k₀ polyK _
  classical
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭
  let u := microExtParam F S (L' + 1); let mkC := microQuotMk F 𝔭 hd hK; let u_C := mkC u
  let π_V := (microSubK F Γ 𝔭 L' K).mkQ; let V := MicroQuotV F Γ 𝔭 L' K
  have hpolyK : polyK.Monic := Polynomial.monic_X_pow K
  have hdeg_polyK : polyK.natDegree = K := Polynomial.natDegree_X_pow K
  let R₀ := AdjoinRoot polyK; let root₀ : R₀ := AdjoinRoot.root polyK
  let r₀ : R₀ →+* MicroQuotRing F 𝔭 L' K := microAdjoinHom F 𝔭 hd hK sec
  have hsmul_r₀ : ∀ (a : R₀) (v : V), r₀ a • v = a • v := fun _ _ ↦ rfl
  have hr₀_of : ∀ c : k₀, r₀ (algebraMap k₀ R₀ c) = sec.s₀ c := microAdjoinHom_of F 𝔭 hd hK sec
  have hr₀_root : r₀ root₀ = u_C := microAdjoinHom_root F 𝔭 hd hK sec
  have hsec_alg : ∀ (c : k₀) (v : V), sec.s₀ c • v = algebraMap k₀ R₀ c • v := fun c v ↦ by
    rw [← hr₀_of c, hsmul_r₀]
  have hroot_smul : ∀ v : V, root₀ • v = u_C • v := fun v ↦ congrArg (· • v) hr₀_root
  have hroot_pow : root₀ ^ K = 0 := by
    dsimp only [root₀]; rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self
  have _ : Nontrivial R₀ := ⟨⟨1, 0, fun h ↦ AdjoinRoot.mk_ne_zero_of_natDegree_lt hpolyK
    one_ne_zero (by rw [Polynomial.natDegree_one, hdeg_polyK]; exact hK1)
    (by simpa only [map_one] using h)⟩⟩
  let e_V : Fin r → V := fun j ↦ π_V (e_M j)
  have he_span : Submodule.span R₀ (Set.range e_V) = ⊤ := by
    let Sp := Submodule.span R₀ (Set.range e_V)
    have hstep : ∀ k : ℕ, ∀ v : V, ∃ s ∈ Sp, ∃ v' : V, v = s + root₀ ^ k • v' := Nat.rec
      (fun v ↦ ⟨0, Sp.zero_mem, v, by rw [pow_zero, one_smul, zero_add]⟩) fun k ih v ↦ by
        obtain ⟨s, hs, v', rfl⟩ := ih v; obtain ⟨c, v'', hv''⟩ := he_gen v'
        refine ⟨s + root₀ ^ k • ∑ j : Fin r, (algebraMap k₀ R₀ (c j)) • e_V j,
          Sp.add_mem hs (Sp.smul_mem _ (Sp.sum_mem fun j _ ↦
            Sp.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))), v'', ?_⟩
        have hs' : (∑ j : Fin r, (algebraMap k₀ R₀ (c j)) • e_V j) =
            ∑ j : Fin r, sec.s₀ (c j) • e_V j :=
          Finset.sum_congr rfl fun j _ ↦ (hsec_alg (c j) (e_V j)).symm
        rw [hv'', smul_add, add_assoc, ← hs', ← hroot_smul, ← mul_smul, ← pow_succ]
    refine top_unique fun v _ ↦ ?_; obtain ⟨s, hs, _, rfl⟩ := hstep K v
    rwa [hroot_pow, zero_smul, add_zero]
  let pb := AdjoinRoot.powerBasisAux' hpolyK
  have ha_eq : ∀ a : R₀, a = ∑ i : Fin polyK.natDegree,
      algebraMap k₀ R₀ (pb.repr a i) * root₀ ^ i.1 := adjoinRoot_pow_repr_sum K
  have he_li : LinearIndependent R₀ e_V := by
    rw [Fintype.linearIndependent_iff]; intro f hsum
    have hind : ∀ t : ℕ, t ≤ K → ∀ i : Fin polyK.natDegree, i.1 < t → ∀ j : Fin r,
        pb.repr (f j) i = 0 := Nat.rec (fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _))
      fun t ih ht i_0 hi_0 j_0 ↦ by
        by_cases hi_lt : i_0.1 < t
        · exact ih (Nat.le_of_succ_le ht) i_0 hi_lt j_0
        · have ht_lt : t < polyK.natDegree := by rw [hdeg_polyK]; omega
          have hi_eq : i_0 = ⟨t, ht_lt⟩ := Fin.ext (show i_0.1 = t by omega); subst hi_eq
          exact microV_adjoinRoot_ind_step F Γ 𝔭 hd hL' hK sec e_M f ht
            (fun i hi j ↦ ih (Nat.le_of_succ_le ht) i hi j) j_0 he_indep hsum
    intro j; rw [ha_eq (f j)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hind K le_rfl i (by omega) j, map_zero, zero_mul]
  exact ⟨Module.Basis.mk he_li he_span.ge⟩

private noncomputable def microDescendOp {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (T_op : MicroExtMod F Γ 𝔭 L' →ₗ[R] MicroExtMod F Γ 𝔭 L')
    (hT_mod : ∀ (s : MicroExtRing F 𝔭.primeCompl (L' + 1)) m,
      T_op (s • m) - s • T_op m ∈ microSubK F Γ 𝔭 L' K) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
    let _ : Module (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) (MicroQuotV F Γ 𝔭 L' K) :=
      Module.compHom _ (microAdjoinHom F 𝔭 hd hK sec)
    MicroQuotV F Γ 𝔭 L' K →ₗ[AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)]
      MicroQuotV F Γ 𝔭 L' K :=
  let _ := microQuotCommRing F 𝔭 hd hK
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  let _ := microQuotModule F 𝔭 hd hK hJ
  let S := 𝔭.primeCompl; let u := microExtParam F S (L' + 1)
  let π_V : MicroExtMod F Γ 𝔭 L' →ₗ[MicroExtRing F S (L' + 1)] MicroQuotV F Γ 𝔭 L' K :=
    (microSubK F Γ 𝔭 L' K).mkQ
  let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
  let mkC := microQuotMk F 𝔭 hd hK; let r₀ := microAdjoinHom F 𝔭 hd hK sec
  let _ : Module (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) (MicroQuotV F Γ 𝔭 L' K) :=
    Module.compHom _ r₀
  let T_V : MicroQuotV F Γ 𝔭 L' K →ₗ[R] MicroQuotV F Γ 𝔭 L' K :=
    Submodule.liftQ ((microSubK F Γ 𝔭 L' K).restrictScalars R)
      ((π_V.restrictScalars R).comp T_op) fun v hv ↦ by
        obtain ⟨w, rfl⟩ := (mem_microSubK_iff F Γ 𝔭 L' K v).mp hv
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          show T_op (u ^ K • w) = (T_op (u ^ K • w) - u ^ K • T_op w) + u ^ K • T_op w by abel,
          π_V.map_add]
        change Submodule.Quotient.mk (T_op (u ^ K • w) - u ^ K • T_op w) + π_V (u ^ K • T_op w) = 0
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (hT_mod (u ^ K) w), zero_add, π_V.map_smul]
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          ((mem_microSubK_iff F Γ 𝔭 L' K _).mpr ⟨T_op w, rfl⟩)
  { toFun := T_V, map_add' := T_V.map_add, map_smul' := fun x v ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      obtain ⟨s, hs⟩ := microQuotMk_surjective F 𝔭 hd hK (r₀ x)
      change T_V (r₀ x • π_V m) = r₀ x • T_V (π_V m)
      rw [← hs, microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ), ← π_V.map_smul]
      change Submodule.Quotient.mk (T_op (s • m)) = mkC s • Submodule.Quotient.mk (T_op m)
      rw [microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ), ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq]
      exact hT_mod s m }

private theorem microDescendOp_mk {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (T_op : MicroExtMod F Γ 𝔭 L' →ₗ[R] MicroExtMod F Γ 𝔭 L')
    (hT_mod : ∀ (s : MicroExtRing F 𝔭.primeCompl (L' + 1)) m,
      T_op (s • m) - s • T_op m ∈ microSubK F Γ 𝔭 L' K)
    (m : MicroExtMod F Γ 𝔭 L') :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    microDescendOp F Γ 𝔭 hd hL' hK sec T_op hT_mod ((microSubK F Γ 𝔭 L' K).mkQ m) =
      (microSubK F Γ 𝔭 L' K).mkQ (T_op m) := rfl

private theorem case_two_or_more_ab_M {L' K d : ℕ} (hK1 : 1 ≤ K)
    (hK : K + 1 = d * (L' + 1)) {X Y Z : ReesMicroCompletion F 𝔭.primeCompl}
    (hcomm : X * Y - Y * X = microParam F 𝔭.primeCompl ^ d * Z)
    (A_op B_op : MicroExtMod F Γ 𝔭 L' →ₗ[R] MicroExtMod F Γ 𝔭 L')
    (hA_spec : ∀ m, microExtParam F 𝔭.primeCompl (L' + 1) • A_op m = X • m)
    (hB_spec : ∀ m, microExtParam F 𝔭.primeCompl (L' + 1) • B_op m = Y • m)
    (m : MicroExtMod F Γ 𝔭 L') :
    let S := 𝔭.primeCompl; let u := microExtParam F S (L' + 1)
    let ι_ext := microExtIncl F S (L' + 1)
    A_op (B_op m) - B_op (A_op m) = u ^ (K - 1) • (ι_ext Z • m) := by
  let S := 𝔭.primeCompl; let u := microExtParam F S (L' + 1); let ι_ext := microExtIncl F S (L' + 1)
  have hcomp : ∀ (T₁ T₂ : MicroExtMod F Γ 𝔭 L' →ₗ[R] MicroExtMod F Γ 𝔭 L')
      {X₁ X₂ : ReesMicroCompletion F S}, (∀ m, u • T₁ m = X₁ • m) → (∀ m, u • T₂ m = X₂ • m) →
      ∀ m, u ^ 2 • T₁ (T₂ m) = (ι_ext X₁ * ι_ext X₂) • m := fun T₁ T₂ {X₁ X₂} h₁ h₂ n ↦ by
    rw [pow_two, mul_smul, h₁, ← microExtIncl_smul F Γ 𝔭 L', ← mul_smul,
      (Subring.mem_center_iff.mp (microExtParam_mem_center F S (L' + 1)) (ι_ext _)).symm,
      mul_smul, h₂, ← microExtIncl_smul F Γ 𝔭 L', ← mul_smul]
  refine sub_eq_zero.mp ((microExtParam_pow_smul_eq_zero_iff F Γ 𝔭 L' 2 _).mp ?_)
  rw [smul_sub, sub_eq_zero, smul_sub, hcomp A_op B_op hA_spec hB_spec m,
    hcomp B_op A_op hB_spec hA_spec m, ← sub_smul, ← map_mul, ← map_mul, ← map_sub, hcomm,
    map_mul, map_pow, ← microExtParam_pow F S (L' + 1), ← pow_mul, mul_comm (L' + 1) d, ← hK,
    show K + 1 = 2 + (K - 1) by omega, pow_add, mul_assoc, mul_smul, mul_smul]

private theorem case_two_or_more_ab_V_pt {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK1 : 1 ≤ K)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (A_op B_op : MicroExtMod F Γ 𝔭 L' →ₗ[R] MicroExtMod F Γ 𝔭 L')
    (Z : ReesMicroCompletion F 𝔭.primeCompl)
    (hAB_M : ∀ m : MicroExtMod F Γ 𝔭 L', A_op (B_op m) - B_op (A_op m) =
      microExtParam F 𝔭.primeCompl (L' + 1) ^ (K - 1) •
        (microExtIncl F 𝔭.primeCompl (L' + 1) Z • m))
    (m : MicroExtMod F Γ 𝔭 L') :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let P_p := Localization.AtPrime 𝔭
    let π_V := (microSubK F Γ 𝔭 L' K).mkQ
    let u_C := microQuotMk F 𝔭 hd hK (microExtParam F 𝔭.primeCompl (L' + 1))
    let z₀ := IsLocalRing.residue P_p (microModParamHom F 𝔭.primeCompl Z)
    π_V (A_op (B_op m)) - π_V (B_op (A_op m)) = sec.s₀ z₀ • (u_C ^ (K - 1) • π_V m) := by
  intro _ _ P_p π_V u_C z₀
  let S := 𝔭.primeCompl
  let u := microExtParam F S (L' + 1); let ι_ext := microExtIncl F S (L' + 1)
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  let mkC := microQuotMk F 𝔭 hd hK
  rw [← π_V.map_sub, hAB_M, π_V.map_smul, π_V.map_smul,
    ← microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ),
    ← microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ), RingHom.map_pow]
  have hker_Z : sec.projC (mkC (ι_ext Z) - sec.s₀ z₀) = 0 := by
    rw [map_sub, sec.π_incl, sec.π_s₀, sub_self]
  obtain ⟨v', hv'⟩ := microQuot_ker_smul_mem F Γ 𝔭 hd hL' hK sec hker_Z (π_V m)
  have hZ_eq : u_C ^ (K - 1) • (mkC (ι_ext Z) • π_V m) =
      u_C ^ (K - 1) • (sec.s₀ z₀ • π_V m) := sub_eq_zero.mp (by
    rw [← smul_sub, ← sub_smul, hv', ← mul_smul]
    change (u_C ^ (K - 1) * u_C) • v' = 0
    rw [← pow_succ, show K - 1 + 1 = K by omega]
    change mkC u ^ K • v' = 0
    rw [← RingHom.map_pow, microQuotMk_smul (hd := hd) (hK := hK) (hJ := hJ)]
    obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    change u ^ K • π_V m' = 0
    rw [← π_V.map_smul]; exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_microSubK_iff F Γ 𝔭 L' K _).mpr ⟨m', rfl⟩))
  rw [hZ_eq, ← mul_smul, mul_comm, mul_smul]

private theorem case_two_or_more_ab_V {d L' K : ℕ} (hd : HasCommutatorDegree F d)
    (hK1 : 1 ≤ K)
    (hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hK : K + 1 = d * (L' + 1)) (sec : MicroQuotSection F 𝔭 hd hK)
    (A_op B_op : MicroExtMod F Γ 𝔭 L' →ₗ[R] MicroExtMod F Γ 𝔭 L')
    (Z : ReesMicroCompletion F 𝔭.primeCompl)
    (hAB_M : ∀ m : MicroExtMod F Γ 𝔭 L', A_op (B_op m) - B_op (A_op m) =
      microExtParam F 𝔭.primeCompl (L' + 1) ^ (K - 1) •
        (microExtIncl F 𝔭.primeCompl (L' + 1) Z • m)) :
    let _ := microQuotCommRing F 𝔭 hd hK
    let _ := microQuotModule F 𝔭 hd hK (microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK)
    let k₀ := IsLocalRing.ResidueField (Localization.AtPrime 𝔭)
    let R₀ := AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)
    let _ : Module R₀ (MicroQuotV F Γ 𝔭 L' K) :=
      Module.compHom _ (microAdjoinHom F 𝔭 hd hK sec)
    ∀ (A_R B_R : MicroQuotV F Γ 𝔭 L' K →ₗ[R₀] MicroQuotV F Γ 𝔭 L' K),
      (∀ m, A_R ((microSubK F Γ 𝔭 L' K).mkQ m) = (microSubK F Γ 𝔭 L' K).mkQ (A_op m)) →
      (∀ m, B_R ((microSubK F Γ 𝔭 L' K).mkQ m) = (microSubK F Γ 𝔭 L' K).mkQ (B_op m)) →
      let z₀ := IsLocalRing.residue (Localization.AtPrime 𝔭) (microModParamHom F 𝔭.primeCompl Z)
      A_R * B_R - B_R * A_R =
        (algebraMap k₀ R₀ z₀ * AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ (K - 1)) •
          (LinearMap.id : MicroQuotV F Γ 𝔭 L' K →ₗ[R₀] MicroQuotV F Γ 𝔭 L' K) := by
  intro _ _ k₀ R₀ _ A_R B_R hA_R hB_R z₀
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change A_R (B_R ((microSubK F Γ 𝔭 L' K).mkQ m)) -
      B_R (A_R ((microSubK F Γ 𝔭 L' K).mkQ m)) =
    microAdjoinHom F 𝔭 hd hK sec
      (algebraMap k₀ R₀ z₀ * AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ (K - 1)) •
      (microSubK F Γ 𝔭 L' K).mkQ m
  rw [hB_R, hA_R, hA_R, hB_R, map_mul, microAdjoinHom_of F 𝔭 hd hK sec, map_pow,
    microAdjoinHom_root F 𝔭 hd hK sec, mul_smul]
  exact case_two_or_more_ab_V_pt F Γ 𝔭 hd hK1 hL' hK sec A_op B_op Z hAB_M m

private theorem case_two_or_more_trace_false {k₀ V₀ : Type*} [Field k₀] [CharZero k₀]
    (r K : ℕ) (hr_pos : 0 < r) (hK1 : 1 ≤ K) [AddCommGroup V₀]
    [Module (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) V₀]
    (e_basis : Module.Basis (Fin r) (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) V₀)
    (A_R B_R : V₀ →ₗ[AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)] V₀) (z₀ : k₀) (hz₀ : z₀ ≠ 0)
    (hAB_V : A_R * B_R - B_R * A_R =
      (algebraMap k₀ (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) z₀ *
        AdjoinRoot.root (Polynomial.X ^ K : Polynomial k₀) ^ (K - 1)) • LinearMap.id) :
    False := by
  let polyK : Polynomial k₀ := Polynomial.X ^ K
  have hpolyK : polyK.Monic := Polynomial.monic_X_pow K
  have hdeg_polyK : polyK.natDegree = K := Polynomial.natDegree_X_pow K
  have _ : Nontrivial (AdjoinRoot polyK) := ⟨⟨1, 0, fun h ↦ AdjoinRoot.mk_ne_zero_of_natDegree_lt
    hpolyK one_ne_zero (by rw [Polynomial.natDegree_one, hdeg_polyK]; exact hK1)
    (by simpa only [map_one] using h)⟩⟩
  have htr0 := trace_lie_smul_id_eq_zero e_basis A_R B_R _ hAB_V
  have hzr : z₀ * (r : k₀) ≠ 0 := mul_ne_zero hz₀ (Nat.cast_ne_zero.mpr hr_pos.ne')
  rw [adjoinRoot_coeff_mul_natCast K z₀ r] at htr0
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hpolyK (mul_ne_zero (Polynomial.C_ne_zero.mpr hzr)
    (pow_ne_zero _ Polynomial.X_ne_zero))
    (by rw [Polynomial.natDegree_C_mul_X_pow (K - 1) _ hzr, hdeg_polyK]; omega) htr0

private theorem case_two_or_more [_root_.Algebra ℚ R] [IsNoetherianRing (AssociatedGraded F)]
    {d : ℕ} (hd : HasCommutatorDegree F d) (hgood : IsGoodModuleFiltration F Γ)
    (hE_nontriv : Nontrivial (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    {L : ℕ} (hL1 : 1 ≤ L)
    (hL : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ L ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)))
    (hdL : 2 ≤ d * L) {X Y Z : ReesMicroCompletion F 𝔭.primeCompl}
    (hX : microModParamHom F 𝔭.primeCompl X ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
    (hY : microModParamHom F 𝔭.primeCompl Y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
    (hZ : IsUnit (microModParamHom F 𝔭.primeCompl Z))
    (hcomm : X * Y - Y * X = microParam F 𝔭.primeCompl ^ d * Z) : False := by
  let L' := L - 1; let K := d * (L' + 1) - 1; have hL'_eq : L' + 1 = L := Nat.sub_add_cancel hL1
  have hL' : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ (L' + 1) ≤
      Module.annihilator (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (AssociatedGradedModule Γ)) := hL'_eq ▸ hL
  have hK : K + 1 = d * (L' + 1) := by dsimp only [K]; rw [hL'_eq]; omega
  have hK1 : 1 ≤ K := by dsimp only [K]; rw [hL'_eq]; omega
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭; let k₀ := IsLocalRing.ResidueField P_p
  let σ_R := microModParamHom F S
  let _ := microQuotCommRing F 𝔭 hd hK
  let hJ := microQuotIdeal_le_annihilator_microQuotV F Γ 𝔭 hd hL' hK
  let _ := microQuotModule F 𝔭 hd hK hJ
  obtain ⟨sec⟩ := exists_microQuot_section F 𝔭 hd hK1 hK
  obtain ⟨r, e_M, hr_pos, he_gen, he_indep⟩ :=
    exists_microV_k0_lifting F Γ 𝔭 hd hgood hE_nontriv hK1 hL' hK sec
  obtain ⟨e_basis⟩ := exists_microV_adjoinRoot_basis F Γ 𝔭 hd hK1 hL' hK sec e_M he_gen he_indep
  let _ : Module (AdjoinRoot (Polynomial.X ^ K : Polynomial k₀)) (MicroQuotV F Γ 𝔭 L' K) :=
    Module.compHom _ (microAdjoinHom F 𝔭 hd hK sec)
  obtain ⟨A_op, hA_spec, hA_mod⟩ := exists_lift_microOp F Γ 𝔭 hd hL' hK hX
  obtain ⟨B_op, hB_spec, hB_mod⟩ := exists_lift_microOp F Γ 𝔭 hd hL' hK hY
  let A_R := microDescendOp F Γ 𝔭 hd hL' hK sec A_op hA_mod
  let B_R := microDescendOp F Γ 𝔭 hd hL' hK sec B_op hB_mod
  have hAB_M := case_two_or_more_ab_M F Γ 𝔭 hK1 hK hcomm A_op B_op hA_spec hB_spec
  let z₀ : k₀ := IsLocalRing.residue P_p (σ_R Z)
  have hz₀ : z₀ ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit (σ_R Z)).mpr hZ
  have hAB_V := case_two_or_more_ab_V F Γ 𝔭 hd hK1 hL' hK sec A_op B_op Z hAB_M A_R B_R
    (microDescendOp_mk F Γ 𝔭 hd hL' hK sec A_op hA_mod)
    (microDescendOp_mk F Γ 𝔭 hd hL' hK sec B_op hB_mod)
  have _ : CharZero k₀ := charZero_residueField_localization F 𝔭
  exact case_two_or_more_trace_false r K hr_pos hK1 e_basis A_R B_R z₀ hz₀ hAB_V

end GabberTraceArgument

section PublicTheorems

public section

/-- **Gabber's involutivity theorem for good filtrations**: the characteristic radical of any good
filtration on an `A`-module over an almost commutative `ℚ`-filtered algebra with Noetherian
associated graded ring is coisotropic under standard Lean axioms. -/
theorem isCoisotropicIdeal_characteristicRadical {R A M : Type*} [CommRing R] [_root_.Algebra ℚ R]
    [Ring A] [_root_.Algebra R A] (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {d : ℕ} (hd : HasCommutatorDegree F d) [IsAlmostCommutative F]
    [IsNoetherianRing (AssociatedGraded F)] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (Γ : ℕ → Submodule R M)
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (hgood : IsGoodModuleFiltration F Γ) :
    LinearMap.IsCoisotropicIdeal (R := R) (semiclassicalBracket hd)
      (characteristicRadical F Γ) := by
  refine isCoisotropicIdeal_of_isRadical (by
    rw [characteristicRadical_def F Γ]; exact Ideal.radical_isRadical _) fun 𝔭 h𝔭 ↦ ?_
  have _ : 𝔭.IsPrime := h𝔭.1.1; rw [LinearMap.isCoisotropicIdeal_iff]; by_contra hnot
  push Not at hnot; rcases hnot with ⟨f₀, hf₀, g₀, hg₀, hbr⟩
  let S := 𝔭.primeCompl; let P_p := Localization.AtPrime 𝔭; let σ_R := microModParamHom F S
  obtain ⟨X, hX_eq⟩ := microModParamHom_surjective F S (algebraMap (AssociatedGraded F) P_p f₀)
  obtain ⟨Y, hY_eq⟩ := microModParamHom_surjective F S (algebraMap (AssociatedGraded F) P_p g₀)
  have hX : σ_R X ∈ IsLocalRing.maximalIdeal P_p := by
    rw [hX_eq]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff P_p 𝔭 f₀).mpr hf₀
  have hY : σ_R Y ∈ IsLocalRing.maximalIdeal P_p := by
    rw [hY_eq]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff P_p 𝔭 g₀).mpr hg₀
  obtain ⟨Z, hcomm, hZ_eq⟩ := exists_commutator_eq_microParam_pow_mul hd S X Y
  have hZ : IsUnit (σ_R Z) := by
    change IsUnit (microModParamHom F S Z)
    rw [hZ_eq, hX_eq, hY_eq, LinearMap.IsPoissonBracket.localization_algebraMap]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff P_p 𝔭 (semiclassicalBracket hd f₀ g₀)).mpr hbr
  have hE_nontriv := localizedModule_nontrivial_of_mem_minimalPrimes F Γ hgood h𝔭
  obtain ⟨L, hL1, hL⟩ := exists_pow_maximalIdeal_le_annihilator F Γ h𝔭
  by_cases hdL : 2 ≤ d * L
  · exact case_two_or_more F Γ 𝔭 hd hgood hE_nontriv hL1 hL hdL hX hY hZ hcomm
  · have hdL1 : d * L = 1 := by have hpos : 1 ≤ d * L := Nat.mul_pos hd.one_le hL1; omega
    obtain ⟨rfl, rfl⟩ : d = 1 ∧ L = 1 :=
      ⟨Nat.eq_one_of_mul_eq_one_right hdL1, Nat.eq_one_of_mul_eq_one_left hdL1⟩
    rw [pow_one] at hL; exact case_one_one F Γ hE_nontriv hL hX hY hZ hcomm

/-- **Gabber's involutivity theorem** under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): `characteristicIdeal F M` is coisotropic for any finitely generated module over an
almost commutative `ℚ`-filtered algebra with Noetherian associated graded ring. -/
theorem isCoisotropicIdeal_characteristicIdeal {R A M : Type*} [CommRing R] [_root_.Algebra ℚ R]
    [Ring A] [_root_.Algebra R A] (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    [IsExhaustive F] {d : ℕ} (hd : HasCommutatorDegree F d) [IsAlmostCommutative F]
    [IsNoetherianRing (AssociatedGraded F)] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Finite A M] :
    LinearMap.IsCoisotropicIdeal (R := R) (semiclassicalBracket hd)
      (characteristicIdeal F M) := by
  obtain ⟨Γ, hmod, hgood⟩ := (exists_isGoodModuleFiltration_iff_moduleFinite (M := M) F).mpr ‹_›
  let _ : IsModuleFiltration F (prev F) Γ (modulePrev Γ) := hmod
  rw [characteristicIdeal_eq_characteristicRadical F Γ hgood]
  exact isCoisotropicIdeal_characteristicRadical F hd Γ hgood

end

end PublicTheorems

end PaperLib.Algebra.Filtration

end

section
open WeylAlgebra

namespace PaperLib.WeylAlgebra

section ProvedGabberWitnesses

public section

/-- **Gabber involutivity for the geometric order filtration on `WeylAlgebra`** proved purely
under standard Lean axioms. -/
theorem isCoisotropicIdeal_characteristicIdeal_order_proved {K σ M : Type*} [Field K] [CharZero K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Module.Finite (WeylAlgebra K σ) M] :
    LinearMap.IsCoisotropicIdeal (R := K)
      (Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_orderFiltration K σ))
      (Algebra.Filtration.characteristicIdeal (orderFiltration K σ) M) := by
  let _ : IsNoetherianRing (Algebra.Filtration.AssociatedGraded (orderFiltration K σ)) :=
    isNoetherianRing_of_surjective _ _ (associatedGradedOrderEquiv K σ).toRingEquiv.toRingHom
      (associatedGradedOrderEquiv K σ).surjective
  exact PaperLib.Algebra.Filtration.isCoisotropicIdeal_characteristicIdeal _ _

/-- **Gabber involutivity for the Bernstein filtration on `WeylAlgebra`** proved purely under
standard Lean axioms. -/
theorem isCoisotropicIdeal_characteristicIdeal_bernstein_proved {K σ M : Type*} [Field K]
    [CharZero K] [Finite σ] [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Module.Finite (WeylAlgebra K σ) M] :
    LinearMap.IsCoisotropicIdeal (R := K)
      (Algebra.Filtration.semiclassicalBracket
        (hasCommutatorDegree_bernsteinFiltration (k := K) (σ := σ)))
      (Algebra.Filtration.characteristicIdeal (bernsteinFiltration K σ) M) :=
  PaperLib.Algebra.Filtration.isCoisotropicIdeal_characteristicIdeal _ _

/-- **Non-degenerate rank-2 polynomial module witness** for Gabber involutivity over `ℚ`. -/
example :
    Nontrivial (MvPolynomial (Fin 2) ℚ) ∧ LinearMap.IsCoisotropicIdeal (R := ℚ)
      (Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_orderFiltration ℚ (Fin 2)))
      (Algebra.Filtration.characteristicIdeal (orderFiltration ℚ (Fin 2))
        (MvPolynomial (Fin 2) ℚ)) :=
  ⟨inferInstance, isCoisotropicIdeal_characteristicIdeal_order_proved⟩

/-- **Characteristic-`p` sharpness contrast** showing that characteristic `0` cannot be omitted. -/
theorem not_isCoisotropicIdeal_characteristicIdeal_charP_contrast (p : ℕ) [Fact p.Prime] :
    ¬ LinearMap.IsCoisotropicIdeal (R := ZMod p)
      (Algebra.Filtration.semiclassicalBracket
        (hasCommutatorDegree_bernsteinFiltration (k := ZMod p) (σ := Fin 1)))
      (Algebra.Filtration.characteristicIdeal
        (bernsteinFiltration (ZMod p) (Fin 1)) (CharPTruncatedPoly p)) :=
  not_isCoisotropicIdeal_characteristicIdeal_charP p

end

end ProvedGabberWitnesses

end PaperLib.WeylAlgebra

end
