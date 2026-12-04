/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.ClassGroupTower
public import PaperLib.NumberTheory.Iwasawa.CyclotomicRelativeClass
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.Summary
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.Multiquadratic.MinusFive.ClassNumber

import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-! # Iwasawa's Theorem on $\mathbb{Q}_n$ and the Ferrero–Washington $\mu = 0$ Theorem
Iwasawa's theorem on $\mathbb{Q}_{n, p}$ (Iwasawa 1956; Washington Thm. 10.4, Prop. 13.22),
Ferrero–Washington $\mu_p(K) = 0$ (1979; Washington Thm. 7.15), and ground witnesses. -/
public section
noncomputable section
open Additive Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Iwasawa
  Iwasawa.DigitMuVanishing Multiplicative NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.IsCMField PaperLib.NumberTheory.Iwasawa ClassGroup IsGalois PadicAlgCl PowerSeries
  PaperLib.NumberTheory.Iwasawa.CyclotomicRelativeClass Submodule.Quotient TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.Iwasawa ValuativeRel
open DirichletCharacter (changeLevel_primitiveCharacter changeLevel_trans)
open IntermediateField (fixedField mem_fixedField_iff finrank_fixedField_eq_card inclusion)
open Module (finrank finrank_mul_finrank)
open Module.Finite (of_restrictScalars_finite)
open MonoidHom (comp_apply mem_ker)
open Nat (mul_le_mul_right padicValNat_def le_add_left ordCompl_pos not_dvd_ordCompl
  pow_le_pow_right totient_prime_pow totient_dvd_of_dvd prime_dvd_prime_iff_eq exists_eq_add_of_le
  Coprime card_congr lt_pow_self le_mul_of_pos_left ordCompl_dvd ordCompl_mul)
open Submodule (mkQ_surjective factor factor_surjective mem_smul_pointwise_iff_exists)
open Units (val_pow_eq_pow_val val_one)
open ZMod (unitOfCoprime coe_unitOfCoprime isUnit_iff_coprime natCast_zmod_val cast_eq_val
  card_units_eq_totient val_natCast_of_lt unitsMap_val cast_natCast)
open scoped NumberField Pointwise Polynomial PowerSeries ValuativeRel
namespace PaperLib.NumberTheory.Iwasawa.FerreroWashington
/-! ### 1. Bundled Cyclotomic $\mathbb{Z}_p$-Extension, Finite Layers, and Invariants -/
section CyclotomicZpTower
variable (p : ℕ) [hp : Fact p.Prime]
/-- Cyclotomic $\mathbb{Z}_p$-extension $K_{\infty, p}/K$, fixed field of the cyclotomic kernel. -/
@[expose] def cyclotomicZpExtension (K : Type*) [Field K] : IntermediateField K
  (AlgebraicClosure K) := fixedField ((absCyclotomicZpChar p K).ker : Subgroup
  Gal(AlgebraicClosure K/K))
/-- The fixing subgroup of `cyclotomicZpExtension p K` is `(absCyclotomicZpChar p K).ker`. -/
@[simp] theorem fixingSubgroup_cyclotomicZpExtension (K : Type*) [Field K] [NumberField K] :
  (cyclotomicZpExtension p K).fixingSubgroup = ((absCyclotomicZpChar p K).ker : Subgroup
  Gal(AlgebraicClosure K/K)) := InfiniteGalois.fixingSubgroup_fixedField ⟨_, (absCyclotomicZpChar p
  K).isClosed_ker⟩
/-- Character-kernel description of `(cyclotomicZpExtension p K).fixingSubgroup`. -/
theorem fixingSubgroup_cyclotomicZpExtension_iff {K : Type*} [Field K] [NumberField K] (σ :
  Gal(AlgebraicClosure K/K)) : σ ∈ (cyclotomicZpExtension p K).fixingSubgroup ↔
  (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 = 1 := by
  rw [fixingSubgroup_cyclotomicZpExtension]; let σA : Field.absoluteGaloisGroup K := σ; change
   absCyclotomicZpChar p K σA = 1 ↔ _; rw [absCyclotomicZpChar_apply]
private abbrev hfZp := @fixingSubgroup_cyclotomicZpExtension_iff
section TowerOps
variable (K : Type*) [Field K] [NumberField K]
/-- `cyclotomicZpExtension p K` is a $\mathbb{Z}_p$-extension of $K$. -/
@[expose] instance instIsZpExtensionCyclotomicZpExtension : IsZpExtension p K (cyclotomicZpExtension
  p K) := by
  have hfix := fixingSubgroup_cyclotomicZpExtension p K; let φ := absCyclotomicZpChar p K; have hgal
   : IsGalois K (cyclotomicZpExtension p K) := (InfiniteGalois.normal_iff_isGalois _).mp (hfix ▸
   φ.toMonoidHom.normal_ker); have : Normal K (cyclotomicZpExtension p K) := hgal.to_normal; have
   hne : φ.range ≠ ⊥ := (fun hbot ↦ by
    let ACQ := AlgebraicClosure ℚ; let ACK := AlgebraicClosure K; let jAlg : ACQ →ₐ[ℚ] ACK :=
     IsAlgClosed.lift; let : Algebra ACQ ACK := jAlg.toRingHom.toAlgebra; have : IsScalarTower ℚ ACQ
     ACK := IsScalarTower.of_algebraMap_eq fun q ↦ (jAlg.commutes q).symm; have hmemK (x :
     ratCyclotomicZpExtension p) : ∃ y : K, algebraMap K ACK y = jAlg x.1 := (by
  have hfix' : jAlg x.1 ∈ fixedField (⊤ : Subgroup Gal(ACK/K)) := (by
  rw [mem_fixedField_iff]; intro σ _; let σA : Field.absoluteGaloisGroup K := σ; have hQ :
   ratCyclotomicZpChar p (Field.absoluteGaloisGroup.mapOfAlgebra ℚ K σA) = 1 := (by
  rw [ratCyclotomicZpChar_apply, localCyclotomicCharacter_mapOfAlgebra, ← absCyclotomicZpChar_apply
   p K σA]; exact Subgroup.mem_bot.mp (hbot ▸ ⟨σA, rfl⟩)); exact
   (absoluteGaloisGroup_mapOfAlgebra_commutes ℚ K σA x.1).symm.trans (congrArg jAlg
   ((mem_ratCyclotomicZpExtension_iff p).mp x.2 _ hQ))); have hb : fixedField (⊤ : Subgroup
   Gal(ACK/K)) = ⊥ := (by
  simpa [IntermediateField.fixingSubgroup_bot] using InfiniteGalois.fixedField_fixingSubgroup (⊥ :
   IntermediateField K ACK)); rwa [hb, IntermediateField.mem_bot] at hfix')
    have hi := (algebraMap K ACK).injective; have hm (x) := (hmemK x).choose_spec; let fK :
     ratCyclotomicZpExtension p →ₐ[ℚ] K := ⟨⟨⟨⟨fun x ↦ (hmemK x).choose, hi
     (by rw [map_one, hm 1]; exact map_one jAlg)⟩, fun x y ↦ hi
     (by rw [map_mul, hm, hm, hm]; simp)⟩, hi (by rw [map_zero, hm 0]; exact map_zero jAlg), fun x y
     ↦ hi (by rw [map_add, hm, hm, hm]; simp)⟩, fun q ↦ hi
     (by rw [hm, ← IsScalarTower.algebraMap_apply ℚ K ACK]; exact jAlg.commutes q)⟩; exact
     not_finiteDimensional_of_isZpExtension p ℚ (ratCyclotomicZpExtension p)
     (Module.Finite.of_injective fK.toLinearMap fK.injective)); obtain ⟨mK, hmK, _⟩ :=
   (closedSubgroup_padicInt_eq_bot_or_existsUnique p ⟨φ.range, (isCompact_range
   φ.continuous).isClosed⟩).resolve_left fun h ↦ hne (congrArg ClosedSubgroup.toSubgroup h); have hr
   := congrArg ClosedSubgroup.toSubgroup hmK; let ψb := QuotientGroup.quotientKerEquivRange
   φ.toMonoidHom; have hc : Continuous ψb := (QuotientGroup.isQuotientMap_mk
   φ.ker).continuous_iff.mpr (φ.continuous.subtype_mk _); exact
   ⟨⟨(absoluteGaloisGroupQuotientEquivOfEq (K := K) (M := cyclotomicZpExtension p K)
   hfix.symm).symm.trans ((ContinuousMulEquiv.mk ψb hc (hc.continuous_symm_of_equiv_compact_to_t2 (f
   := ψb.toEquiv))).trans ((ContinuousMulEquiv.mk (MulEquiv.subgroupCongr hr)
   (continuous_id.subtype_map fun _ hx ↦ hr ▸ hx) (continuous_id.subtype_map fun _ hx ↦ hr.symm ▸
   hx)).trans (padicIntClosedLevelEquiv p mK).symm))⟩⟩
/-- The $n$-th finite layer $K_{n, p}$ of the cyclotomic $\mathbb{Z}_p$-extension of $K$. -/
@[expose] def cyclotomicZpLayer (n : ℕ) : IntermediateField K (cyclotomicZpExtension p K) := zpLayer
  p K (cyclotomicZpExtension p K) n
/-- Every finite layer `cyclotomicZpLayer p K n` is a number field. -/
@[expose] instance instNumberFieldCyclotomicZpLayer (n : ℕ) : NumberField (cyclotomicZpLayer p K n)
  := instNumberFieldZpLayer ..
/-- Every finite layer `cyclotomicZpLayer p K n` is Galois over $K$. -/
@[expose] instance instIsGaloisCyclotomicZpLayer (n : ℕ) : IsGalois K (cyclotomicZpLayer p K n) :=
  isGalois_zpLayer ..
/-- `cyclotomicZpExtension p K` is a $\mathbb{Z}_p$-extension over every layer $K_{e, p}$. -/
@[expose] instance instIsZpExtensionCyclotomicZpLayer (e : ℕ) : IsZpExtension p (cyclotomicZpLayer p
  K e) (cyclotomicZpExtension p K) := instIsZpExtensionZpLayer ..
/-- Exact degree $[K_{n, p} : K] = p^n$. -/
@[simp] theorem finrank_cyclotomicZpLayer (n : ℕ) : finrank K (cyclotomicZpLayer p K n) = p ^ n :=
  finrank_zpLayer ..
/-- The zeroth layer $K_{0, p}$ is $K$-algebra isomorphic to $K$. -/
@[expose] def cyclotomicZpLayerZeroEquiv : cyclotomicZpLayer p K 0 ≃ₐ[K] K :=
  (IntermediateField.equivOfEq (zpLayer_zero ..)).trans (IntermediateField.botEquiv K _)
/-- Canonical tower inclusion $K_{m, p} \to_K K_{n, p}$ for $m \le n$. -/
@[expose] def cyclotomicZpLayerInclusion {m n : ℕ} (h : m ≤ n) : cyclotomicZpLayer p K m →ₐ[K]
  cyclotomicZpLayer p K n := inclusion ((zpLayer_le_zpLayer_iff ..).mpr h)
/-- Canonical one-step tower inclusion $K_{n, p} \to_K K_{n + 1, p}$. -/
@[expose] def cyclotomicZpLayerStepInclusion (n : ℕ) : cyclotomicZpLayer p K n →ₐ[K]
  cyclotomicZpLayer p K (n + 1) := cyclotomicZpLayerInclusion p K (Nat.le_succ n)
/-- $\mathrm{Gal}(K_{n, p} / K) \simeq \mathbb{Z}/p^n\mathbb{Z}$. -/
theorem nonempty_galoisCyclotomicZpLayerMulEquiv (n : ℕ) : Nonempty (Gal(cyclotomicZpLayer p K n /
  K) ≃* Multiplicative (ZMod (p ^ n))) := nonempty_galoisZpLayerMulEquiv ..
/-- Every layer $K_{n, p} / K$ is unramified at all finite primes not dividing $p$. -/
theorem isUnramifiedAway_prime_cyclotomicZpLayer_of_prime (n : ℕ) (w : HeightOneSpectrum (𝓞
  (cyclotomicZpLayer p K n))) (hpw : (p : 𝓞 (cyclotomicZpLayer p K n)) ∉ w.asIdeal) :
  Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  isUnramifiedAway_prime_cyclotomicZpLayer p (hfZp p) n w hpw
/-- Every layer $K_{n, p} / K$ is unramified at all infinite places. -/
theorem isUnramifiedAtInfinitePlaces_cyclotomicZpLayer_of_prime (n : ℕ) :
  IsUnramifiedAtInfinitePlaces K (cyclotomicZpLayer p K n) :=
  isUnramifiedAtInfinitePlaces_cyclotomicZpLayer p (hfZp p) n
/-- Minimal layer $e$ above which every ramified prime divides $p$ and is totally ramified. -/
@[expose] def cyclotomicIwasawaBaseLayer : ℕ := @Nat.find _ (Classical.decPred _)
  (exists_layer_totallyRamified_primesAbove_prime _ _ _
  (isUnramifiedAway_prime_cyclotomicZpLayer_of_prime p K)
  (isUnramifiedAtInfinitePlaces_cyclotomicZpLayer_of_prime p K))
/-- Canonical Iwasawa module $X_{\mathrm{Iw}}(K)$ over $\mathbb{Z}_p\llbracket X\rrbracket$. -/
abbrev cyclotomicIwasawaClassModule : Type _ := iwasawaClassModule p K (cyclotomicZpExtension p K)
  (IsZpExtension.nonempty_galoisEquiv (L := cyclotomicZpExtension p K)).some
/-- Classical Iwasawa $\mu$-invariant of the cyclotomic $\mathbb{Z}_p$-extension of $K$. -/
@[expose] def cyclotomicMuInvariant : ℕ := muInvariant ℤ_[p] (cyclotomicIwasawaClassModule p K)
/-- Classical Iwasawa $\lambda$-invariant of the cyclotomic $\mathbb{Z}_p$-extension of $K$. -/
@[expose] def cyclotomicLambdaInvariant : ℕ := lambdaInvariant ℤ_[p] (cyclotomicIwasawaClassModule p
  K)
end TowerOps
/-- Over $\mathbb{Q}$, `cyclotomicZpExtension p ℚ` coincides with `ratCyclotomicZpExtension p`. -/
theorem cyclotomicZpExtension_rat : cyclotomicZpExtension p ℚ = ratCyclotomicZpExtension p := by
  ext x; rw [cyclotomicZpExtension]; let H : Subgroup Gal(AlgebraicClosure ℚ / ℚ) :=
   (absCyclotomicZpChar p ℚ).ker; change x ∈ fixedField H ↔ _; rw [mem_fixedField_iff,
   mem_ratCyclotomicZpExtension_iff]; exact forall_congr' fun σ ↦ imp_congr (by
  let σA : Field.absoluteGaloisGroup ℚ := σ; change absCyclotomicZpChar p ℚ σA = 1 ↔
   ratCyclotomicZpChar p σA = 1; rw [absCyclotomicZpChar_apply, ratCyclotomicZpChar_apply]) Iff.rfl
private def shE (e : ℕ) : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ := substAlgHom
  (HasSubst.of_constantCoeff_zero' (constantCoeff_omegaSeries p ℤ_[p] e))
private theorem shE_1X (e : ℕ) : shE p e (1 + X) = (1 + X) ^ (p ^ e) := by
  rw [map_add, map_one, shE, substAlgHom_X, omegaSeries_eq_one_add_X_pow_sub_one, add_sub_cancel]
private theorem qSM_sub {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (S : Submodule R M)
  (r : R) [Finite (M ⧸ (r • S : Submodule R M))] : Finite (QuotSMulTop r M) ∧ Nat.card (QuotSMulTop
  r M) ≤ Nat.card (M ⧸ (r • S : Submodule R M)) ∧ Nat.card (M ⧸ (r • S : Submodule R M)) ≤ Nat.card
  (QuotSMulTop r M) * Nat.card (M ⧸ S) := by
  let U : Submodule R M := r • S; let T : Submodule R M := r • ⊤; have hUT : U ≤ T := fun _ ⟨y, _,
   h⟩ ↦ ⟨y, Submodule.mem_top, h⟩; have hUS : U ≤ S := fun _ ⟨y, hy, h⟩ ↦ h ▸ S.smul_mem r hy; have
   hFT : Finite (M ⧸ T) := Finite.of_surjective _ (factor_surjective hUT); have : Finite (M ⧸ S) :=
   Finite.of_surjective _ (factor_surjective hUS); let q := factor hUT; let P := LinearMap.ker q;
   have hlg := (AddSubgroup.index_mul_card P.toAddSubgroup).symm; rw [AddSubgroup.index_eq_card]
   at hlg; have hcd := hlg.trans (congrArg (· * Nat.card ↥P) (card_congr (q.quotKerEquivOfSurjective
   (factor_surjective hUT)).toEquiv)); let φ : M →ₗ[R] ↥P := ⟨⟨fun x ↦ ⟨U.mkQ (r • x),
   LinearMap.mem_ker.mpr ((mk_eq_zero T).mpr ⟨x, Submodule.mem_top, rfl⟩)⟩, fun _ _ ↦ Subtype.ext
   (by change U.mkQ _ = U.mkQ _ + U.mkQ _; rw [smul_add, map_add])⟩, fun _ _ ↦ Subtype.ext
   (by change U.mkQ _ = _ • U.mkQ _; rw [smul_comm, map_smul]; rfl)⟩; have hSl : S ≤ LinearMap.ker φ
   := fun x hx ↦ LinearMap.mem_ker.mpr (Subtype.ext ((mk_eq_zero U).mpr ⟨x, hx, rfl⟩)); exact ⟨hFT,
   Nat.card_le_card_of_surjective _ (factor_surjective hUT), hcd ▸ Nat.mul_le_mul_left _
   (Nat.card_le_card_of_surjective (S.liftQ φ hSl) fun ⟨z, hz⟩ ↦ by
    obtain ⟨y, rfl⟩ := mkQ_surjective U z; obtain ⟨x, _, hxy⟩ := (mk_eq_zero T).mp hz; exact ⟨S.mkQ
     x, Subtype.ext (congrArg U.mkQ hxy)⟩)⟩
private theorem muLamCmp (e e₀ mu₀ lam₀ n₀ : ℕ) (nu₀ : ℤ) {M₁ M₂ : Type*} [AddCommGroup M₁] [Module
  ℤ_[p]⟦X⟧ M₁] [AddCommGroup M₂] [Module ℤ_[p]⟦X⟧ M₂] [hfg₂ : Module.Finite ℤ_[p]⟦X⟧ M₂] (hM₂ :
  Module.IsTorsion ℤ_[p]⟦X⟧ M₂) (Ψ : M₁ ≃+ M₂) (hΨ : ∀ (r : ℤ_[p]⟦X⟧) (x : M₁), Ψ (shE p e r • x) =
  r • Ψ x) (Y : Submodule ℤ_[p]⟦X⟧ M₂) {v : ℕ → ℕ} (hYm : ∀ m, Finite (M₂ ⧸ (nuSeries p ℤ_[p] 0 m •
  Y : Submodule ℤ_[p]⟦X⟧ M₂)) ∧ Nat.card (M₂ ⧸ (nuSeries p ℤ_[p] 0 m • Y : Submodule ℤ_[p]⟦X⟧ M₂)) =
  p ^ v (e + m)) (hform : ∀ n, n₀ ≤ n → (v n : ℤ) = (mu₀ : ℤ) * (p : ℤ) ^ (n - e₀) + (lam₀ : ℤ) * n
  + nu₀) : mu₀ = p ^ e₀ * muInvariant ℤ_[p] M₁ ∧ lam₀ = lambdaInvariant ℤ_[p] M₁ := by
  classical
  let R := ℤ_[p]⟦X⟧; let φe := shE p e; let ν := nuSeries p ℤ_[p]; let Q1 (r : R) := QuotSMulTop r
   M₁; have hinj : Function.Injective φe := (injective_iff_map_eq_zero φe.toRingHom).mpr (fun F hF
   ↦ by
    by_contra hne; have hω : omegaSeries p ℤ_[p] e ≠ 0 := fun h0 ↦ one_ne_zero (by
  have hc := congrArg (coeff (p ^ e)) h0; rwa [omegaSeries_def, Polynomial.coeff_coe, ←
   natDegree_omegaPoly p ℤ_[p] e, (monic_omegaPoly p ℤ_[p] e).coeff_natDegree, map_zero] at hc)
    have hF' : shE p e F = 0 := hF; rw [← X_pow_order_mul_divXPowOrder (f := F), map_mul, map_pow,
     shE, substAlgHom_X] at hF'; have h2 := (mul_eq_zero.mp hF').resolve_left (pow_ne_zero _ hω);
     have hω0 := constantCoeff_omegaSeries p ℤ_[p] e; have hcc :=
     constantCoeff_subst_of_constantCoeff_zero hω0 (divXPowOrder F); rw [Algebra.algebraMap_self,
     RingHom.id_apply, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hω0)] at hcc; exact hne
     (constantCoeff_divXPowOrder_eq_zero_iff.mp (hcc.symm.trans (congrArg constantCoeff h2)))); have
   hnu (m : ℕ) : φe (ν 0 m) = ν e (e + m) := (by
  dsimp only [ν]; rw [nuSeries_eq_sum_one_add_X_pow p ℤ_[p] (Nat.zero_le m),
   nuSeries_eq_sum_one_add_X_pow p ℤ_[p] (Nat.le_add_right e m), Nat.add_sub_cancel_left,
   Nat.sub_zero, map_sum]
  exact sum_congr rfl fun j _ ↦ by rw [map_pow, shE_1X, ← pow_mul, pow_zero, mul_one, mul_comm])
  have : Module.Finite R M₁ := (by
  obtain ⟨⟨s, hs⟩⟩ := hfg₂; let T := Submodule.span R ((s.image Ψ.symm : Finset M₁) : Set M₁);
   refine ⟨⟨s.image Ψ.symm, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  rw [← Ψ.symm_apply_apply x]; refine Submodule.span_induction (p := fun y _ ↦ Ψ.symm y ∈ T)
    (fun _ hy ↦ Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ hy))) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem T h₁ h₂) (fun r y _ hy ↦ by
      rw [show Ψ.symm (r • y) = φe r • Ψ.symm y from Ψ.injective (by rw [Ψ.apply_symm_apply, hΨ,
       Ψ.apply_symm_apply])]; exact Submodule.smul_mem T _ hy)
    (hs ▸ Submodule.mem_top)); have hM₁ : Module.IsTorsion R M₁ := (fun x ↦ by
    obtain ⟨⟨s, hs⟩, hsx⟩ := @hM₂ (Ψ x); exact ⟨⟨φe s, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
     nonZeroDivisors.ne_zero hs (hinj (h0.trans (map_zero φe).symm))⟩, Ψ.injective ((hΨ s x).trans
     (hsx.trans (map_zero Ψ).symm))⟩); have hq (m : ℕ) : Q1 (ν e (e + m)) ≃+ QuotSMulTop (ν 0 m) M₂
   := (by
  have hΨ' (x : M₁) : Ψ.toAddMonoidHom (ν e (e + m) • x) = ν 0 m • Ψ x := hnu m ▸ hΨ (ν 0 m) x
  refine QuotientAddGroup.congr (ν e (e + m) • (⊤ : Submodule R M₁)).toAddSubgroup (ν 0 m • (⊤ :
   Submodule R M₂)).toAddSubgroup Ψ (AddSubgroup.ext fun z ↦ by
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, mem_smul_pointwise_iff_exists,
     Submodule.mem_top, true_and]; exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨Ψ x, (hΨ' x).symm.trans hx⟩, fun
     ⟨y, hy⟩ ↦ ⟨ν e (e + m) • Ψ.symm y, ⟨Ψ.symm y, rfl⟩, (hΨ' (Ψ.symm y)).trans
     (by rw [Ψ.apply_symm_apply, hy])⟩⟩)); obtain ⟨n₂, N₂, _, hKg⟩ :=
   exists_natCard_quotSMulTop_nuSeries (p := p) (O := ℤ_[p]) hM₁; let mS := max e n₂; let K₀ := max
   (max N₂ n₀) (max e mS); let μK := muInvariant ℤ_[p] M₁; let lK := lambdaInvariant ℤ_[p] M₁; let
   C₀ := Nat.card (M₂ ⧸ Y); let C₂ := Nat.card (Q1 (ν n₂ N₂)); let B₁ := Nat.card (Q1 (ν e mS)); let
   B₂ := Nat.card (Q1 (ν n₂ mS)); have hC₂ := @Nat.card_pos _ ⟨0⟩ (hKg N₂ le_rfl).1; have hsm (a b :
   R) : (b • (a • ⊤ : Submodule R M₁)) = (a * b) • ⊤ := (by rw [smul_smul, mul_comm]); let D : ℕ :=
   C₀ * B₁ * C₂ + B₂ + μK * p ^ N₂ + lK * (e₀ + N₂) + lam₀ * e₀ + nu₀.natAbs + 1; let α : ℤ := (mu₀
   : ℤ) - (p ^ e₀ * μK : ℕ); let β : ℤ := (lam₀ : ℤ) - lK; have hΔ (k : ℕ) (hk : K₀ ≤ k) : |α * (p :
   ℤ) ^ k + β * k| ≤ D := (by
  let n := e₀ + k; let m := n - e; have hne : e + m = n := (by omega); have hY1 := @qSM_sub _ _ _ _
   _ Y (ν 0 m) (hYm m).1; have hY2 := (hYm m).2; rw [hne] at hY2; have : Finite (QuotSMulTop (ν 0 m)
   M₂) := hY1.1; have hq1 := card_congr (hq m).toEquiv; rw [hne] at hq1; have hmn : mS ≤ n :=
   (by omega); have hm1 := nuSeries_mul_nuSeries p ℤ_[p] (le_max_left e n₂) hmn; have hm2 :=
   nuSeries_mul_nuSeries p ℤ_[p] (le_max_right e n₂) hmn; have hf1 : Finite (M₁ ⧸ (ν mS n • (ν e mS
   • ⊤ : Submodule R M₁))) := (by rw [hsm, hm1]; exact hne ▸ Finite.of_equiv _ (hq m).symm.toEquiv);
   have hf2 : Finite (M₁ ⧸ (ν mS n • (ν n₂ mS • ⊤ : Submodule R M₁))) :=
   (by rw [hsm, hm2]; exact (hKg n (by omega)).1); obtain ⟨_, h1l, h1h⟩ := @qSM_sub _ _ _ _ _ (ν e
   mS • ⊤) (ν mS n) hf1; obtain ⟨_, h2l, h2h⟩ := @qSM_sub _ _ _ _ _ (ν n₂ mS • ⊤) (ν mS n) hf2; rw
   [hsm, hm1] at h1l h1h; rw [hsm, hm2] at h2l h2h; have hKm := (hKg n (by omega)).2; rw
   [PadicInt.card_residueField p, ramificationIndex_padicInt p, one_mul] at hKm; have hle
   {a b b₁ c d x y : ℕ} (ha : 1 ≤ a) (h1 : x = a * p ^ c) (h2 : y = b * p ^ d) (h3 : x ≤ y * b₁) : c
   ≤ b₁ * b + d := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (by
  rw [pow_add p (b₁ * b)]; exact (le_mul_of_pos_left _ ha).trans (h1.symm.trans_le (h3.trans
   ((show y * b₁ = b₁ * b * p ^ d by rw [h2]; ring).trans_le (mul_le_mul_right _ (lt_pow_self
   hp.out.one_lt).le))))); let qn := Nat.card (Q1 (ν n₂ n)); have hup : p ^ v n ≤ qn * (C₀ * B₁) :=
   hY2.symm.trans_le (hY1.2.2.trans ((hq1 ▸ h1h |> Nat.mul_le_mul_right C₀).trans
   ((Nat.mul_le_mul_right C₀ (Nat.mul_le_mul_right B₁ h2l)).trans
   (by rw [mul_assoc, mul_comm B₁])))); have hlo : qn ≤ p ^ v n * B₂ := h2h.trans
   ((Nat.mul_le_mul_right B₂ h1l).trans (hq1.symm ▸ Nat.mul_le_mul_right B₂ (hY2 ▸ hY1.2.1))); have
   hz1 := Nat.cast_le (α := ℤ).mpr (hle le_rfl (one_mul _).symm hKm hup); have hz2 := Nat.cast_le (α
   := ℤ).mpr (hle hC₂ hKm (one_mul _).symm hlo); have hvf := hform n (by omega); have hne0 : n - e₀
   = k := (by omega); have hp2 := pow_le_pow_right hp.out.pos (show N₂ ≤ n by omega); have hN2' : N₂
   ≤ n := (by omega); rw [hne0] at hvf; push_cast [hp2, hN2'] at hz1 hz2; rw [hvf] at hz1 hz2; have
   hpn : (p : ℤ) ^ n = (p : ℤ) ^ e₀ * (p : ℤ) ^ k := (by dsimp only [n]; rw [pow_add]); rw [hpn]
   at hz1 hz2; dsimp only [n] at hz1 hz2; push_cast at hz1 hz2; dsimp only [D, α, β]; push_cast;
   change _ ≤ (C₀ : ℤ) * B₁ * C₂ + (μK * ((p : ℤ) ^ e₀ * (p : ℤ) ^ k - (p : ℤ) ^ N₂) + lK * (↑e₀ +
   ↑k - ↑N₂)) at hz1; change (μK : ℤ) * ((p : ℤ) ^ e₀ * (p : ℤ) ^ k - (p : ℤ) ^ N₂) + lK * (↑e₀ + ↑k
   - ↑N₂) ≤ _ at hz2; have : (0 : ℤ) ≤ (μK : ℤ) * (p : ℤ) ^ N₂ + (lK : ℤ) * N₂ + (lam₀ : ℤ) * e₀ :=
   (by positivity); have : (0 : ℤ) ≤ (lK : ℤ) * e₀ := (by positivity); have : (0 : ℤ) ≤ (C₀ : ℤ) *
   B₁ * C₂ := (by positivity); have : (0 : ℤ) ≤ (B₂ : ℤ) := (by positivity); have := neg_abs_le nu₀;
   have := le_abs_self nu₀; have : (nu₀.natAbs : ℤ) = |nu₀| := Int.natCast_natAbs nu₀; rw [mul_add,
   mul_sub, mul_sub, mul_add] at hz1 hz2; exact abs_le.mpr ⟨by linarith, by linarith⟩); have hbd
   {x M B : ℤ} (hM : B < M) (hB : 0 ≤ B) (hx : |x * M| ≤ B) : x = 0 := (by
  by_contra h; have := le_mul_of_one_le_left (show 0 ≤ M by linarith) (Int.one_le_abs h); rw
   [abs_mul, abs_of_pos (show 0 < M by linarith)] at hx; linarith); have hα : α = 0 := (by
  let k := max K₀ (4 * D + 1); let M : ℤ := (p : ℤ) ^ k * ((p : ℤ) - 1) ^ 2; have h0 := abs_le.mp
   (hΔ k (le_max_left _ _)); have h1 := abs_le.mp (hΔ (k + 1) (by omega)); have h2 := abs_le.mp (hΔ
   (k + 2) (by omega)); have hd : α * M = (α * (p : ℤ) ^ (k + 2) + β * ↑(k + 2)) - 2 * (α * (p : ℤ)
   ^ (k + 1) + β * ↑(k + 1)) + (α * (p : ℤ) ^ k + β * ↑k) :=
   (by dsimp only [M]; push_cast; rw [pow_succ, pow_succ]; ring)
  exact hbd (M := M) ((by exact_mod_cast (show 4 * D < k by omega).trans (lt_pow_self
    hp.out.one_lt) : (4 * D : ℤ) < (p : ℤ) ^ k).trans_le (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by have := hp.out.two_le; omega : (1 : ℤ) ≤ (p : ℤ) - 1)))) (by positivity)
    (abs_le.mpr ⟨by linarith, by linarith⟩)); have hβ : β = 0 := hbd (B := D) (M := max K₀ (D + 1))
   (by exact_mod_cast (by omega : D < max K₀ (D + 1))) (by positivity)
   (by simpa [hα] using hΔ (max K₀ (D + 1)) (le_max_left _ _)); dsimp only [α, β, μK, lK] at hα hβ;
   exact ⟨by omega, by omega⟩
private theorem clRN {F₁ E₁ F₂ E₂ : Type*} [Field F₁] [NumberField F₁] [Field E₁] [NumberField E₁]
  [Algebra F₁ E₁] [Field F₂] [NumberField F₂] [Field E₂] [NumberField E₂] [Algebra F₂ E₂] (eF : F₁
  ≃+* F₂) (eE : E₁ ≃+* E₂) (hc : ∀ x : F₁, eE (algebraMap F₁ E₁ x) = algebraMap F₂ E₂ (eF x)) (c :
  ClassGroup (𝓞 E₁)) : eF.classGroupEquiv (ClassGroup.relNorm (𝓞 F₁) c) = ClassGroup.relNorm (𝓞 F₂)
  (eE.classGroupEquiv c) := by
  have : Module.Finite (𝓞 F₁) (𝓞 E₁) := of_restrictScalars_finite ℤ _ _; have : Module.Finite (𝓞 F₂)
   (𝓞 E₂) := of_restrictScalars_finite ℤ _ _; let fF := RingOfIntegers.mapRingEquiv eF; let fE :=
   RingOfIntegers.mapRingEquiv eE; have hint (x : 𝓞 E₁) : fF (Algebra.intNorm (𝓞 F₁) (𝓞 E₁) x) =
   Algebra.intNorm (𝓞 F₂) (𝓞 E₂) (fE x) := RingOfIntegers.coe_injective (by
  change eF (algebraMap (𝓞 F₁) F₁ _) = algebraMap (𝓞 F₂) F₂ _; rw [Algebra.algebraMap_intNorm (B :=
   𝓞 E₁) (L := E₁), Algebra.algebraMap_intNorm (B := 𝓞 E₂) (L := E₂), Algebra.norm_eq_of_equiv_equiv
   eF eE (RingHom.ext fun a ↦ (hc a).symm), RingEquiv.apply_symm_apply]; rfl); obtain ⟨I, rfl⟩ :=
   ClassGroup.mk0_surjective c; rw [ClassGroup.relNorm_mk0, RingEquiv.classGroupEquiv_mk0,
   RingEquiv.classGroupEquiv_mk0, ClassGroup.relNorm_mk0]; refine congrArg ClassGroup.mk0
   (Subtype.ext ?_); change Ideal.map fF.toRingHom (Ideal.relNorm0 (𝓞 F₁) I).1 = (Ideal.relNorm0 (𝓞
   F₂) ⟨Ideal.map fE.toRingHom I.1, _⟩).1; rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0,
   Ideal.map_relNorm (R := 𝓞 F₁) I.1 fF.toRingHom, Ideal.relNorm_apply]; congr 1; ext y; simp only
   [Set.mem_image, Function.comp_apply, SetLike.mem_coe]; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨fE x,
   Ideal.mem_map_of_mem _ hx, (hint x).symm.trans h⟩, fun ⟨_, hz, h⟩ ↦ (by
  obtain ⟨x, hx, hxz⟩ := (Ideal.mem_map_iff_of_surjective fE.toRingHom fE.surjective).mp hz; exact
   ⟨x, hx, (hint x).trans (hxz ▸ h)⟩)⟩
private theorem om_smul0 {E L' : Type*} [Field E] [NumberField E] [Field L'] [Algebra E L']
  [IsZpExtension p E L'] (κ : Gal(L'/E) ≃ₜ* Multiplicative ℤ_[p]) (n : ℕ) (u : zpLayerPClassGroup p
  E L' κ n) : omegaSeries p ℤ_[p] n • u = 0 := by
  rw [omegaSeries_eq_one_add_X_pow_sub_one, sub_smul, one_smul,
    one_add_X_pow_smul_zpLayerPClassGroup, ← orderOf_zpLayerCanonicalGen p E L' κ n,
    pow_orderOf_eq_one]; exact sub_eq_zero.mpr (zpLayerPClassGroup.ext (toMul.injective (Subtype.ext
    (by rw [toMul_ofMul, classGroupGalAct_coe]; exact congrFun (congrArg DFunLike.coe
      (RingEquiv.classGroupEquiv_refl (K := zpLayer p E L' n))) _))))
section ShiftComp
variable (K L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L] [IsZpExtension p K L]
  (e : ℕ)
private def shGal (κ : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]) : Gal(L/zpLayer p K L e) ≃ₜ*
  Multiplicative ℤ_[p] := by
  let F := zpLayer p K L e; let sc (y : Multiplicative ℤ_[p]) := ofAdd ((p : ℤ_[p]) ^ e * y.toAdd);
   let gK := κ.symm; have hfix := fixingSubgroup_zpLayer p K L e; have hpre (y : Multiplicative
   ℤ_[p]) : gK (sc y) ∈ F.fixingSubgroup := hfix ▸ (mem_zpGaloisLevel_iff_of_equiv p K L κ).mpr
   (by rw [κ.apply_symm_apply]; exact ⟨y.toAdd, rfl⟩); have hmap (g : Gal(L/F)) : ∃ z : ℤ_[p], (κ
   (g.restrictScalars K)).toAdd = (p : ℤ_[p]) ^ e * z := (mem_zpGaloisLevel_iff_of_equiv p K L κ).mp
   ((SetLike.ext_iff.mp hfix _).mp fun x ↦ g.commutes x)
  let toF (y : Multiplicative ℤ_[p]) : Gal(L/F) :=
    { (gK (sc y)).toRingEquiv with commutes' := fun x ↦ hpre y x }
  let eG : Multiplicative ℤ_[p] ≃* Gal(L/F) := ⟨⟨toF, fun g ↦ ofAdd (hmap g).choose,
    fun y ↦ toAdd.injective (mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    ((hmap (toF y)).choose_spec.symm.trans (by
  rw [show (toF y).restrictScalars K = gK (sc y) from AlgEquiv.ext fun _ ↦ rfl, κ.apply_symm_apply];
   rfl))), fun g ↦ AlgEquiv.ext fun x ↦ (by
      change (gK (sc (ofAdd (hmap g).choose))) x = g x
      rw [show sc (ofAdd (hmap g).choose) = κ (g.restrictScalars K) from
        toAdd.injective (by simpa [sc] using (hmap g).choose_spec.symm)]
      exact congrArg (fun f : Gal(L/K) ↦ f x) (κ.symm_apply_apply (g.restrictScalars K)))⟩,
    fun y₁ y₂ ↦ AlgEquiv.ext fun x ↦ (by
  change (gK (sc (y₁ * y₂))) x = (gK (sc y₁)) ((gK (sc y₂)) x); rw [show sc (y₁ * y₂) = sc y₁ * sc
   y₂ from toAdd.injective (by simp [sc, mul_add]), map_mul]; rfl)⟩
  have hct : Continuous eG := continuous_of_continuousAt_one eG.toMonoidHom (continuousAt_def.mpr
   fun U hU ↦ by
    rw [map_one] at hU; obtain ⟨MF, hMF, hU'⟩ := (krullTopology_mem_nhds_one_iff F L U).mp hU; have
     : FiniteDimensional F MF := hMF; let MK := MF.restrictScalars K; have : FiniteDimensional K MK
     := FiniteDimensional.trans K F MF; let ψ : Multiplicative ℤ_[p] → Gal(L/K) := fun y ↦ gK (sc
     y); have hψc : Continuous ψ := gK.continuous.comp (continuous_ofAdd.comp (continuous_const.mul
     continuous_toAdd)); have hnhd : (MK.fixingSubgroup : Set Gal(L/K)) ∈ nhds (ψ 1) :=
     (show ψ 1 = 1 by simp [ψ, sc]) ▸ (IntermediateField.fixingSubgroup_isOpen MK).mem_nhds
     MK.fixingSubgroup.one_mem; exact Filter.mem_of_superset (hψc.continuousAt.preimage_mem_nhds
     hnhd) fun y (hy : ψ y ∈ MK.fixingSubgroup) ↦ hU' fun ⟨x, hx⟩ ↦ hy ⟨x, hx⟩); have : T2Space
   Gal(L/F) := krullTopology_t2; exact (ContinuousMulEquiv.mk eG hct
   (hct.continuous_symm_of_equiv_compact_to_t2 (f := eG.toEquiv))).symm
private def zpShE (m : ℕ) : zpLayer p (zpLayer p K L e) L m ≃ₐ[K] zpLayer p K L (e + m) := by
  let F := zpLayer p K L e; let Fm := zpLayer p F L m; refine IntermediateField.equivOfEq (show
   Fm.restrictScalars K = zpLayer p K L (e + m) from by
    have : FiniteDimensional K (Fm.restrictScalars K) := FiniteDimensional.trans K F Fm; obtain ⟨k,
     hk, _⟩ := (eq_top_or_existsUnique_eq_zpLayer p K L (Fm.restrictScalars K)).resolve_left
     ((finiteDimensional_iff_ne_top p K L _).mp inferInstance); have h1 := hk ▸ finrank_zpLayer p K
     L k; have h2 : finrank K (Fm.restrictScalars K) = p ^ (e + m) := (by
  change finrank K Fm = _; rw [← finrank_mul_finrank K F Fm, finrank_zpLayer, finrank_zpLayer, ←
   pow_add])
    exact hk.trans (congrArg (zpLayer p K L) (Nat.pow_right_injective hp.out.one_lt (h1.symm.trans
     h2))))
variable (κK : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p])
  (κF : Gal(L/zpLayer p K L e) ≃ₜ* Multiplicative ℤ_[p])
private def zpShCl (m : ℕ) : zpLayerPClassGroup p (zpLayer p K L e) L κF m ≃+ zpLayerPClassGroup p K
  L κK (e + m) := by
  let eCl := (zpShE p K L e m).toRingEquiv.classGroupEquiv; let pP := pPrimaryClassProj p; have h1
   (d : pPrimaryClassSubgroup p (zpLayer p (zpLayer p K L e) L m)) : (pP _ (eCl d.1)).1 = eCl d.1 :=
   (pPrimaryClassProj_commutes_monoidHom p eCl.toMonoidHom d.1).trans
   (by rw [pPrimaryClassProj_coe]; rfl); have h2 (d : pPrimaryClassSubgroup p (zpLayer p K L (e +
   m))) : (pP _ (eCl.symm d.1)).1 = eCl.symm d.1 := (pPrimaryClassProj_commutes_monoidHom p
   eCl.symm.toMonoidHom d.1).trans (by rw [pPrimaryClassProj_coe]; rfl); exact ⟨⟨fun a ↦ ⟨ofMul (pP
   _ (eCl (toMul a.toClass).1))⟩, fun b ↦ ⟨ofMul (pP _ (eCl.symm (toMul b.toClass).1))⟩, fun a ↦
   zpLayerPClassGroup.ext (toMul.injective (Subtype.ext
   (by change (pP _ (eCl.symm (pP _ _).1)).1 = _; rw [h2, h1, eCl.symm_apply_apply]))), fun b ↦
   zpLayerPClassGroup.ext (toMul.injective (Subtype.ext
   (by change (pP _ (eCl (pP _ _).1)).1 = _; rw [h1, h2, eCl.apply_symm_apply])))⟩, fun _ _ ↦
   zpLayerPClassGroup.ext (toMul.injective (Subtype.ext
   (by simp only [zpLayerPClassGroup.toClass_add, toMul_add, toMul_ofMul, Subgroup.coe_mul,
   map_mul])))⟩
private theorem zpShCl_coe (m : ℕ) (a : zpLayerPClassGroup p (zpLayer p K L e) L κF m) : (toMul
  (zpShCl p K L e κK κF m a).toClass).1 = (zpShE p K L e m).toRingEquiv.classGroupEquiv (toMul
  a.toClass).1 := (pPrimaryClassProj_commutes_monoidHom p (zpShE p K L e
  m).toRingEquiv.classGroupEquiv.toMonoidHom _).trans (by rw [pPrimaryClassProj_coe]; rfl)
private theorem zpShSm (hκ : ∀ x : L, κF.symm (ofAdd 1) x = ((κK.symm (ofAdd 1)) ^ (p ^ e)) x) (m :
  ℕ) (r : ℤ_[p]⟦X⟧) (a : zpLayerPClassGroup p (zpLayer p K L e) L κF m) : zpShCl p K L e κK κF m (r
  • a) = shE p e r • zpShCl p K L e κK κF m a := by
  let R := ℤ_[p]⟦X⟧; let F := zpLayer p K L e; let Fm := zpLayer p F L m; let Km := zpLayer p K L (e
   + m); let φe := shE p e; let eL := zpShE p K L e m; let AF := zpLayerPClassGroup p F L κF m; let
   AK := zpLayerPClassGroup p K L κK (e + m); let sC := zpShCl p K L e κK κF m; let gF :=
   zpLayerCanonicalGen p F L κF m; let gK := zpLayerCanonicalGen p K L κK (e + m); let ωm :=
   omegaPoly p ℤ_[p] m; have hC (z : ℤ_[p]) (x : AF) : sC (C z • x) = C z • sC x := (by
  have : Finite AF := finite_zpLayerPClassGroup p F L κF m; have : Finite AK :=
   finite_zpLayerPClassGroup p K L κK _; let k := padicValNat p (classNumber Fm); have hcF :
   Nat.card AF = p ^ k := natCard_zpLayerPClassGroup ..; have hcK : Nat.card AK = p ^ k :=
   (card_congr sC.symm.toEquiv).trans hcF; let n := (z.toZModPow k).val
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (show z - (n : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k}
    from by rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, natCast_zmod_val,
     sub_self])
  have hz : C z = ((n : ℕ) : R) + ((p ^ k : ℕ) : R) * C d := (by rw [show z = (n : ℤ_[p]) + (p :
   ℤ_[p]) ^ k * d from eq_add_of_sub_eq' hd, map_add, map_mul, map_natCast, map_pow, map_natCast,
   Nat.cast_pow]); have h0 {A : Type _} [AddCommGroup A] [Module R A] [Finite A] (hc : Nat.card A =
   p ^ k) (u : A) : ((p ^ k : ℕ) : R) • u = 0 :=
   (by rw [Nat.cast_smul_eq_nsmul, ← hc]; exact card_nsmul_eq_zero'); rw [hz, add_smul, add_smul,
   mul_smul, mul_smul, h0 hcF, h0 hcK, add_zero, add_zero, Nat.cast_smul_eq_nsmul,
   Nat.cast_smul_eq_nsmul, map_nsmul]); have h1X (x : AF) : sC ((1 + X : R) • x) = ((1 + X : R) ^ (p
   ^ e)) • sC x := (by
  have h1 := one_add_X_pow_smul_zpLayerPClassGroup p F L κF m 1 x; rw [pow_one] at h1; rw [h1,
   one_add_X_pow_smul_zpLayerPClassGroup]; apply zpLayerPClassGroup.ext; apply toMul.injective;
   apply Subtype.ext; rw [zpShCl_coe, toMul_ofMul, toMul_ofMul, classGroupGalAct_coe,
   classGroupGalAct_coe, zpShCl_coe]; have hr : (gF ^ 1).toRingEquiv.trans eL.toRingEquiv =
   eL.toRingEquiv.trans (gK ^ (p ^ e)).toRingEquiv := RingEquiv.ext fun z ↦ Subtype.ext (by
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply]; dsimp only [gF, gK]; rw [pow_one,
   zpLayerCanonicalGen_def, zpLayerCanonicalGen_def, ← map_pow]; exact
   (AlgEquiv.restrictNormal_commutes (κF.symm (ofAdd 1)) _ z).trans ((hκ (z : L)).trans
   (AlgEquiv.restrictNormal_commutes ((κK.symm (ofAdd 1)) ^ (p ^ e)) _ (eL z)).symm)); simpa only
   [RingEquiv.classGroupEquiv_trans, MulEquiv.trans_apply] using congrArg (fun g : Fm ≃+* Km ↦
   g.classGroupEquiv (toMul x.toClass).1) hr); have hX (x : AF) : sC ((X : R) • x) = φe X • sC x :=
   (by rw [show (X : R) = (1 + X) - 1 by ring, sub_smul, one_smul, map_sub, h1X, map_sub, map_one,
   shE_1X, sub_smul, one_smul]); have hP (P : ℤ_[p][X]) (x : AF) : sC ((P : R) • x) = φe (P : R) •
   sC x := P.induction_on'
   (fun p₁ p₂ h₁ h₂ ↦ by rw [Polynomial.coe_add, add_smul, map_add, map_add, add_smul, h₁, h₂]) (fun
   k c ↦ by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
     Polynomial.coe_pow, Polynomial.coe_X, mul_smul, map_mul, show φe (C c) = C c from
     AlgHom.commutes φe c, mul_smul, hC]; congr 1; exact Nat.rec (by simp)
     (fun _ ih ↦ by rw [pow_succ', mul_smul, hX, ih, map_mul, mul_smul]) k); obtain ⟨-, hr⟩ :=
   (isDistinguishedAt_omegaPoly p ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p)))
   m).isWeierstrassDivisorAt'.isWeierstrassDivisionAt_div_mod r; have hωF : ((ωm : ℤ_[p][X]) : R) •
   a = 0 := omegaSeries_def p ℤ_[p] m ▸ om_smul0 p κF m a; have hωK : φe ((ωm : ℤ_[p][X]) : R) • sC
   a = 0 := (by
  rw [← omegaSeries_def, omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_pow, map_one, shE_1X, ←
   pow_mul, ← pow_add, ← omegaSeries_eq_one_add_X_pow_sub_one]; exact om_smul0 p κK _ _); rw [hr,
   add_smul, mul_comm ((ωm : ℤ_[p][X]) : R), mul_smul, hωF, smul_zero, zero_add, map_add, map_mul,
   add_smul, mul_smul, hωK, smul_zero, zero_add, hP]
private theorem exIwSh (hκ : ∀ x : L, κF.symm (ofAdd 1) x = ((κK.symm (ofAdd 1)) ^ (p ^ e)) x) : ∃ Ψ
  : iwasawaClassModule p K L κK ≃+ iwasawaClassModule p (zpLayer p K L e) L κF, ∀ (r : ℤ_[p]⟦X⟧) (x
  : iwasawaClassModule p K L κK), Ψ (shE p e r • x) = r • Ψ x := by
  let F := zpLayer p K L e; let XK := iwasawaClassModule p K L κK; let XF := iwasawaClassModule p F
   L κF; let sC (m : ℕ) := zpShCl p K L e κK κF m; let nF := @zpLayerPClassNorm p _ F L _ _ _ _ _
   κF; let nK := @zpLayerPClassNorm p _ K L _ _ _ _ _ κK; let Fm := zpLayer p F L; let Km := zpLayer
   p K L; let eL := zpShE p K L e; have hnm {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (a : zpLayerPClassGroup p F L
   κF m₂) : nK (Nat.add_le_add_left hm e) (sC m₂ a) = sC m₁ (nF hm a) := (by
  apply zpLayerPClassGroup.ext; apply toMul.injective; apply Subtype.ext; rw
   [zpLayerPClassNorm_toClass, toMul_ofMul, classGroupRelNormPPrimary_coe, zpShCl_coe, zpShCl_coe,
   zpLayerPClassNorm_toClass, toMul_ofMul, classGroupRelNormPPrimary_coe]; let _ : Algebra (Fm m₁)
   (Fm m₂) := (inclusion ((zpLayer_le_zpLayer_iff p F L).mpr hm)).toRingHom.toAlgebra; let _ :
   Algebra (Km (e + m₁)) (Km (e + m₂)) := (inclusion ((zpLayer_le_zpLayer_iff p K L).mpr
   (Nat.add_le_add_left hm e))).toRingHom.toAlgebra; exact (clRN (eL m₁).toRingEquiv (eL
   m₂).toRingEquiv (fun _ ↦ Subtype.ext rfl) _).symm); let sAt {m n : ℕ} (h : e + m = n) := h ▸ sC
   m; let vAt (y : XF) (n : ℕ) : zpLayerPClassGroup p K L κK n := if h : e ≤ n then sAt
   (Nat.add_sub_of_le h) (y.1 (n - e)) else nK (Nat.le_of_not_ge h) (sC 0 (y.1 0)); have hadd (y :
   XF) (m : ℕ) : vAt y (e + m) = sC m (y.1 m) := (by
  have h0 {m' : ℕ} (h : e + m' = e + m) : sAt h (y.1 m') = sC m (y.1 m) :=
   (by rcases Nat.add_left_cancel h with rfl; rfl); dsimp only [vAt]; rw [dite_eq_left_of_eq_true
   (eq_true (Nat.le_add_right e m))]; exact h0 _); have hlt (y : XF) {n : ℕ} (hn : ¬ e ≤ n) : vAt y
   n = nK (Nat.le_of_not_ge hn) (sC 0 (y.1 0)) :=
   (by dsimp only [vAt]; rw [dite_eq_right_of_eq_false (eq_false hn)]); have hmem (y : XF) : vAt y ∈
   XK := (mem_iwasawaClassModule_iff p K L κK _).mpr fun m n hmn ↦ by
    by_cases hm : e ≤ m
    · obtain ⟨m₁, rfl⟩ := exists_eq_add_of_le hm; obtain ⟨n₁, rfl⟩ := exists_eq_add_of_le (hm.trans
       hmn); rw [hadd, hadd, hnm (by omega), zpLayerPClassNorm_coe_iwasawaClassModule]
    · by_cases hn : e ≤ n
      · obtain ⟨n₁, rfl⟩ := exists_eq_add_of_le hn; rw [hlt y hm, hadd, ← zpLayerPClassNorm_comp p K
         L κK (Nat.le_of_not_ge hm) (Nat.le_add_right e n₁), hnm (Nat.zero_le n₁),
         zpLayerPClassNorm_coe_iwasawaClassModule]
      · rw [hlt y hm, hlt y hn, zpLayerPClassNorm_comp]
  let Ψ : XK ≃+ XF := ⟨⟨fun x ↦ ⟨fun m ↦ (sC m).symm (x.1 (e + m)),
    (mem_iwasawaClassModule_iff p F L κF _).mpr fun m₁ m₂ hm ↦ (sC m₁).injective (by rw [(sC
    m₁).apply_symm_apply, ← hnm hm, (sC m₂).apply_symm_apply,
    zpLayerPClassNorm_coe_iwasawaClassModule])⟩, fun y ↦ ⟨vAt y, hmem y⟩, fun x ↦ Subtype.ext
    (funext fun n ↦ by
      change vAt ⟨fun m ↦ (sC m).symm (x.1 (e + m)), _⟩ n = x.1 n; by_cases hn : e ≤ n
      · obtain ⟨m, rfl⟩ := exists_eq_add_of_le hn; rw [hadd]; exact (sC m).apply_symm_apply _
      · rw [hlt _ hn]; change nK _ (sC 0 ((sC 0).symm (x.1 (e + 0)))) = _; rw [(sC
         0).apply_symm_apply, zpLayerPClassNorm_coe_iwasawaClassModule]),
    fun y ↦ Subtype.ext (funext fun m ↦
    (by change (sC m).symm (vAt y (e + m)) = y.1 m; rw [hadd]; exact (sC m).symm_apply_apply _))⟩,
    fun _ _ ↦ Subtype.ext (funext fun m ↦ map_add (sC m).symm _ _)⟩
  exact ⟨Ψ, fun r x ↦ Subtype.ext (funext fun m ↦ (sC m).injective (by
  change sC m ((sC m).symm _) = sC m (r • (sC m).symm _); rw [(sC m).apply_symm_apply, zpShSm p K L
   e κK κF hκ, (sC m).apply_symm_apply]; rfl))⟩
end ShiftComp
/-- Iwasawa formula (Washington Thm. 13.13): $v_p(h(K_{n, p})) = \mu p^n + \lambda n + \nu$. -/
theorem exists_padicValNat_classNumber_cyclotomicZpLayer_invariants (K : Type*) [Field K]
  [NumberField K] : ∃ (nu : ℤ) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → (padicValNat p (classNumber
  (cyclotomicZpLayer p K n)) : ℤ) = (cyclotomicMuInvariant p K : ℤ) * (p : ℤ) ^ n +
  (cyclotomicLambdaInvariant p K : ℤ) * (n : ℤ) + nu := by
  obtain ⟨e₀, mu₀, lam₀, n₀, nu₀, he₀, hform⟩ :=
   exists_padicValNat_classNumber_cyclotomicZpLayer_formula p (K := K) (hfZp p); let e :=
   cyclotomicIwasawaBaseLayer p K; let L := cyclotomicZpExtension p K; let F := zpLayer p K L e; let
   κK := (IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)).some; let κF := shGal p K L
   e κK; have : IsZpExtension p F L := instIsZpExtensionZpLayer p K L e; obtain ⟨S, hS, _, hinf,
   htot, hur⟩ := @Nat.find_spec _ (Classical.decPred _)
   (exists_layer_totallyRamified_primesAbove_prime _ _ _
   (isUnramifiedAway_prime_cyclotomicZpLayer_of_prime p K)
   (isUnramifiedAtInfinitePlaces_cyclotomicZpLayer_of_prime p K)); obtain ⟨hfgF, hFt, Y, _, hAm⟩ :=
   @fg_and_isTorsion_iwasawaClassModule p _ F L _ _ _ _ (instIsZpExtensionZpLayer p K L e) κF S hS
   hinf hur htot; let XF := iwasawaClassModule p F L κF; let : AddCommGroup ↥XF :=
   Submodule.addCommGroup XF; have : Module.Finite ℤ_[p]⟦X⟧ ↥XF := hfgF; obtain ⟨Ψ, hΨ⟩ := exIwSh p
   K L e κK κF fun x ↦ by
    change κK.symm (ofAdd ((p : ℤ_[p]) ^ e * 1)) x = _; rw [show ofAdd ((p : ℤ_[p]) ^ e * 1) =
     (ofAdd (1 : ℤ_[p])) ^ (p ^ e) from toAdd.injective (by simp), map_pow]
  have hYm (m : ℕ) : Finite (↥XF ⧸ (nuSeries p ℤ_[p] 0 m • Y : Submodule ℤ_[p]⟦X⟧ ↥XF)) ∧ Nat.card
   (↥XF ⧸ (nuSeries p ℤ_[p] 0 m • Y : Submodule ℤ_[p]⟦X⟧ ↥XF)) = p ^ padicValNat p (classNumber
   (cyclotomicZpLayer p K (e + m))) := (by
  let _ : NumberField (zpLayer p F L m) := instNumberFieldZpLayer p F L m; have : Finite
   (zpLayerPClassGroup p F L κF m) := finite_zpLayerPClassGroup p F L κF m; obtain ⟨em⟩ := hAm m;
   have hcl := @RingEquiv.classNumber_eq (zpLayer p F L m) (cyclotomicZpLayer p K (e + m)) _ _
   (instNumberFieldZpLayer p F L m) (instNumberFieldCyclotomicZpLayer p K (e + m))
   (zpLayerShiftEquiv p K L e m).toRingEquiv; exact ⟨Finite.of_equiv _ em.symm.toEquiv, (card_congr
   em.toEquiv).trans ((natCard_zpLayerPClassGroup p F L κF m).trans (by rw [hcl]))⟩); obtain ⟨hμ,
   hl⟩ := muLamCmp p e e₀ mu₀ lam₀ n₀ nu₀ (M₁ := ↥(iwasawaClassModule p K L κK)) (M₂ := ↥XF) hFt Ψ
   hΨ Y hYm hform; refine ⟨nu₀, n₀, fun n hn ↦ (hform n hn).trans ?_⟩; rw [hμ, hl]; push_cast; rw
   [mul_comm ((p : ℤ) ^ e₀), mul_assoc, ← pow_add, Nat.add_sub_of_le (he₀.trans hn)]; rfl
private theorem mu0Lin {K : Type*} [Field K] [NumberField K] {lam : ℕ} {nu : ℤ} {n₀ : ℕ} (h : ∀ n :
  ℕ, n₀ ≤ n → (padicValNat p (classNumber (cyclotomicZpLayer p K n)) : ℤ) = (lam : ℤ) * (n : ℤ) +
  nu) : cyclotomicMuInvariant p K = 0 := by
  obtain ⟨nu', n₁, hf⟩ := exists_padicValNat_classNumber_cyclotomicZpLayer_invariants p K
  exact_mod_cast (eq_of_forall_ge_pow_mul_add_mul_add_eq hp.out.two_le (N := max n₀ n₁) (μ₁ :=
    cyclotomicMuInvariant p K) (μ₂ := 0) (l₁ := cyclotomicLambdaInvariant p K) (l₂ := lam) (ν₁ :=
    nu') (ν₂ := nu) fun n hn ↦ by
    have h1 := hf n (by omega); have h2 := h n (by omega); linear_combination -h1 + h2).1
end CyclotomicZpTower
/-! ### 2. Iwasawa's Theorem on $\mathbb{Q}_n$ (Iwasawa 1956; Washington Thm. 10.4, Prop. 13.22) -/
section IwasawaRat
variable (p : ℕ) [hp : Fact p.Prime]
private theorem isMax_pQ : (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := by
  let e := Rat.ringOfIntegersEquiv; have : (Ideal.span {(p : ℤ)}).IsMaximal :=
   PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.mpr
   (by simpa using hp.out)).irreducible; have hc : (Ideal.span {(p : ℤ)}).comap e.toRingHom =
   Ideal.span {(p : 𝓞 ℚ)} := Ideal.ext fun x ↦ by
    simp only [Ideal.mem_comap, Ideal.mem_span_singleton]; exact ⟨fun ⟨z, hz⟩ ↦ ⟨e.symm z,
     e.injective (by simpa using hz)⟩, fun ⟨y, hy⟩ ↦ ⟨e y, by simp [hy]⟩⟩
  rw [← hc]; exact Ideal.comap_isMaximal_of_surjective _ e.surjective
private theorem galPHR {E M : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
  [IsUnramifiedAtInfinitePlaces ℚ E] [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M]
  [IsUnramifiedAtInfinitePlaces E M] {artin : pPrimaryClassSubgroup p E ≃* Gal(M/E)} (hM :
  IsPHilbertField p E M artin) : IsGalois ℚ M ∧ IsUnramifiedAtInfinitePlaces ℚ M := by
  have : IsTotallyReal E := IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := ℚ) (K := E); have :
   IsTotallyReal M := IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := E) (K := M); have hinfM :
   IsUnramifiedAtInfinitePlaces ℚ M := ⟨fun w ↦ InfinitePlace.isUnramified_iff.mpr (.inl
   (IsTotallyReal.isReal w))⟩; let S := SeparableClosure ℚ; let ιE : E →ₐ[ℚ] S := IsSepClosed.lift;
   let : Algebra E S := ιE.toRingHom.toAlgebra; have : IsScalarTower ℚ E S :=
   IsScalarTower.of_algebraMap_eq fun f ↦ (ιE.commutes f).symm; have : Algebra.IsSeparable E S :=
   Algebra.isSeparable_tower_top_of_isSeparable ℚ E S; let ιME : M →ₐ[E] S := IsSepClosed.lift; let
   ιM : M →ₐ[ℚ] S := ιME.restrictScalars ℚ; let iR := ιM.fieldRange; let iRE := ιME.fieldRange; let
   rM := ιM.equivFieldRange; let rME := ιME.equivFieldRange; have : FiniteDimensional ℚ M :=
   of_restrictScalars_finite ℚ ℚ M; let : FiniteDimensional ℚ iR := Module.Finite.equiv
   rM.toLinearEquiv; have : Normal E iRE := rME.transfer_normal.mp inferInstance; have hnorm :
   iR.fixingSubgroup.Normal := ⟨fun g hg σ ↦ by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢; rintro _ ⟨y, rfl⟩; let τ := σ⁻¹; let τE :
     Gal(E/ℚ) := ιE.restrictNormalHom τ; let rE := τE.toRingEquiv; let N0 : IntermediateField ℚ S :=
     iR.map τ.toAlgHom; have hEN (a : E) : ιE a ∈ N0 := ⟨ιM (algebraMap E M (τE.symm a)), ⟨_, rfl⟩,
     (by
  change τ (ιME (algebraMap E M (τE.symm a))) = ιE a; rw [ιME.commutes]; exact
   (ιE.restrictNormalHom_commutes τ (τE.symm a)).symm.trans (congrArg ιE (τE.apply_symm_apply a)))⟩
    let : Algebra E N0 := (RingHom.mk ⟨⟨fun a ↦ ⟨ιE a, hEN a⟩, Subtype.ext ιE.map_one⟩, fun a b ↦
     Subtype.ext (ιE.map_mul a b)⟩ (Subtype.ext ιE.map_zero) fun a b ↦ Subtype.ext (ιE.map_add a
     b)).toAlgebra; let : FiniteDimensional ℚ N0 := Module.Finite.equiv (iR.equivMap
     τ.toAlgHom).toLinearEquiv; have : NumberField N0 := NumberField.of_module_finite ℚ N0; let eMN
     : M ≃+* N0 := (rM.trans (iR.equivMap τ.toAlgHom)).toRingEquiv; have hcm (a : E) : eMN
     (algebraMap E M a) = algebraMap E N0 (τE a) := Subtype.ext (by
  change τ (ιME (algebraMap E M a)) = ιE (τE a); rw [ιME.commutes]; exact
   (ιE.restrictNormalHom_commutes τ a).symm)
    obtain ⟨hgalN, hurN⟩ := isGalois_and_isUnramifiedAt_of_ringEquiv rE eMN hcm hM.isUnramifiedAt;
     have : IsAbelianGalois E N0 := @isAbelianGalois_of_ringEquiv E E M N0 _ _ _ _ _ _ _ hgalN rE
     eMN hcm; have hcp : (algebraMap E N0).comp rE.toRingHom = eMN.toRingHom.comp (algebraMap E M)
     := RingHom.ext fun a ↦ (hcm a).symm; have hdeg := Algebra.finrank_eq_of_equiv_equiv rE eMN hcp;
     obtain ⟨jN⟩ := nonempty_algHom_of_isPHilbertField p hM ⟨_, hdeg.symm.trans hM.finrank_eq⟩ hurN
     (NumberField.isUnramifiedAtInfinitePlaces_of_ringEquiv rE eMN hcp); have : FiniteDimensional E
     M := of_restrictScalars_finite ℚ E M; have : FiniteDimensional E N0 :=
     of_restrictScalars_finite ℚ E N0; let eNM : N0 ≃ₐ[E] M := AlgEquiv.ofBijective jN
     ⟨jN.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := jN.toLinearMap)
     hdeg.symm).mp jN.injective⟩; let vEN : N0 →ₐ[E] S := { N0.val with commutes' := fun _ ↦ rfl };
     let fR : iRE →ₐ[E] S := vEN.comp (eNM.symm.toAlgHom.comp rME.symm.toAlgHom); have hmr : τ (ιM
     y) ∈ iR := (by
  let z0 : iRE := rME (eNM (eMN y)); obtain ⟨u, hu⟩ := (fR.restrictNormal iRE z0).2; exact ⟨u,
   hu.trans ((AlgHom.restrictNormal_commutes fR iRE z0).trans
   (by change vEN (eNM.symm (rME.symm z0)) = τ (ιM y); simp [z0, vEN, eMN, rM, rME]))⟩)
    change σ (g (τ (ιM y))) = ιM y; rw [hg (τ (ιM y)) hmr]; exact σ.apply_symm_apply _⟩; have :
   IsGalois ℚ iR := (InfiniteGalois.normal_iff_isGalois _).mp hnorm; exact ⟨rM.transfer_galois.mpr
   inferInstance, hinfM⟩
private theorem cardInRam {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra
  F L] [IsGalois F L] (Q : HeightOneSpectrum (𝓞 L)) : Nat.card (Q.asIdeal.inertia Gal(L/F)) =
  Q.asIdeal.ramificationIdx (𝓞 F) ∧ (Q.asIdeal.ramificationIdx (𝓞 F) = 1 ↔ Algebra.IsUnramifiedAt (𝓞
  F) Q.asIdeal) := by
  have : Q.asIdeal.IsMaximal := Q.isMaximal; have : Module.Finite (𝓞 F) (𝓞 L) :=
   of_restrictScalars_finite ℤ _ _; have : IsGaloisGroup Gal(L/F) (𝓞 F) (𝓞 L) :=
   IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ F L _ _; let : Field (𝓞 F ⧸ Q.asIdeal.under (𝓞 F))
   := Ideal.Quotient.field _; have : Finite (𝓞 F ⧸ Q.asIdeal.under (𝓞 F)) :=
   Ring.HasFiniteQuotients.finiteQuotient (Q.under (𝓞 F)).ne_bot; let : Field (𝓞 L ⧸ Q.asIdeal) :=
   Ideal.Quotient.field _; have hc := Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞
   F) (G := Gal(L/F)) Q.asIdeal; exact ⟨hc, hc ▸ Ideal.card_inertia_eq_one_iff_isUnramifiedAt (G :=
   Gal(L/F)) Q.asIdeal⟩
private theorem frFix1 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hinf :
  IsUnramifiedAtInfinitePlaces ℚ L) (hur : ∀ Q : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∉ Q.asIdeal →
  Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal) {Q₀ : HeightOneSpectrum (𝓞 L)} (hpQ₀ : (p : 𝓞 L) ∈
  Q₀.asIdeal) (N : Subgroup Gal(L/ℚ)) [hN : N.Normal] (hI : Q₀.asIdeal.inertia Gal(L/ℚ) ≤ N) (hc :
  IsMulCommutative Gal(↥(fixedField N) / ℚ)) : finrank ℚ (fixedField N) = 1 := by
  have : IsGaloisGroup Gal(L/ℚ) (𝓞 ℚ) (𝓞 L) := IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ ℚ L _
   _; have : Module.Finite (𝓞 ℚ) (𝓞 L) := of_restrictScalars_finite ℤ _ _; let E : IntermediateField
   ℚ L := fixedField N; have : NumberField E := NumberField.of_module_finite ℚ E; have : IsGalois ℚ
   E := IsGalois.of_fixedField_normal_subgroup N; have : IsAbelianGalois ℚ E := {}; have hEi :
   IsUnramifiedAtInfinitePlaces ℚ E := ⟨fun v ↦ by
    obtain ⟨u, rfl⟩ := InfinitePlace.comap_surjective (k := E) (K := L) v; exact (hinf.1
     u).comap_algHom (IsScalarTower.toAlgHom ℚ E L)⟩; have hEu : ∀ v : HeightOneSpectrum (𝓞 E),
   Algebra.IsUnramifiedAt (𝓞 ℚ) v.asIdeal := (fun v ↦ by
    obtain ⟨Q, hQp, hQo⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L))); have :
     Q.IsPrime := hQp; have : Q.LiesOver v.asIdeal := hQo; let Qs : HeightOneSpectrum (𝓞 L) := ⟨Q,
     hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩; have hv : Qs.under (𝓞 E) = v :=
     HeightOneSpectrum.ext (Q.over_def v.asIdeal).symm; by_cases hpQ : (p : 𝓞 L) ∈ Q
    · let Pℚ := Ideal.span {(p : 𝓞 ℚ)}; have hQo' (J : Ideal (𝓞 L)) [J.IsPrime] (hpJ : (p : 𝓞 L) ∈
       J) : J.LiesOver Pℚ := ⟨(isMax_pQ p).eq_of_le (Ideal.comap_isPrime _ J).ne_top
       (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr
       (by simpa using hpJ))))⟩; have : Q.LiesOver Pℚ := hQo' Q hpQ; have : Q₀.asIdeal.LiesOver Pℚ
       := hQo' Q₀.asIdeal hpQ₀; obtain ⟨g, hgw⟩ := Ideal.exists_smul_eq_of_isGaloisGroup Pℚ
       Q₀.asIdeal Q Gal(L/ℚ); exact hv ▸ (isUnramifiedAt_under_iff_inertia_le_fixingSubgroup E
       Qs).mpr (by
  dsimp only [Qs]; rw [← hgw, IntermediateField.fixingSubgroup_fixedField]; intro σ hσ; rw
   [Ideal.mem_inertia_pointwise_smul_iff] at hσ; simpa [mul_assoc] using hN.conj_mem _ (hI hσ) g)
    · have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := hur Qs hpQ; exact Algebra.IsUnramifiedAt.of_liesOver
       (𝓞 ℚ) v.asIdeal Q); let ιE : E →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift; let H :=
   hilbertClassField ℚ; have hle := (fieldRange_le_hilbertClassField_iff ιE).mpr ⟨hEu, hEi⟩; let :
   Algebra ιE.fieldRange H := (inclusion hle).toRingHom.toAlgebra; have : IsScalarTower ℚ
   ιE.fieldRange H := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl; have hm :=
   finrank_mul_finrank ℚ ιE.fieldRange H; rw [← ιE.equivFieldRange.toLinearEquiv.finrank_eq,
   finrank_hilbertClassField ℚ, Rat.classNumber_eq] at hm; exact Nat.dvd_one.mp ⟨_, hm.symm⟩
private theorem fr_mul_eq {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (I : Subgroup
  Gal(K/ℚ)) : finrank ℚ (fixedField I) * Nat.card I = finrank ℚ K := by
  rw [← finrank_fixedField_eq_card I, finrank_mul_finrank]
/-- Total ramification of $p$ in $\mathbb{Q}_{n, p}/\mathbb{Q}$: ramification index is $p^n$. -/
theorem ramificationIdx_cyclotomicZpLayer_rat (n : ℕ) (w : HeightOneSpectrum (𝓞 (cyclotomicZpLayer p
  ℚ n))) (hpw : (p : 𝓞 (cyclotomicZpLayer p ℚ n)) ∈ w.asIdeal) : w.asIdeal.ramificationIdx (𝓞 ℚ) = p
  ^ n := by
  let K : Type := cyclotomicZpLayer p ℚ n; obtain ⟨e⟩ := nonempty_galoisCyclotomicZpLayerMulEquiv p
   ℚ n; have : IsMulCommutative Gal(K/ℚ) := ⟨⟨fun a b ↦ e.injective
   (by rw [map_mul, map_mul, mul_comm])⟩⟩; let I : Subgroup Gal(K/ℚ) := w.asIdeal.inertia Gal(K/ℚ);
   have : I.Normal := ⟨fun _ h g ↦ by rwa [IsMulCommutative.is_comm.comm g, mul_inv_cancel_right]⟩;
   have : IsGalois ℚ (fixedField I) := IsGalois.of_fixedField_normal_subgroup I; have hcm :
   IsMulCommutative Gal(fixedField I / ℚ) := ⟨⟨fun a b ↦ by
    obtain ⟨ga, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (E := K) a; obtain ⟨gb, rfl⟩
     := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (E := K) b; rw [← map_mul, ← map_mul,
     IsMulCommutative.is_comm.comm ga gb]⟩⟩; have h2 := fr_mul_eq I; rwa [frFix1 p
   (isUnramifiedAtInfinitePlaces_cyclotomicZpLayer_of_prime p ℚ n)
   (isUnramifiedAway_prime_cyclotomicZpLayer_of_prime p ℚ n) hpw I le_rfl hcm, one_mul, (cardInRam
   (F := ℚ) w).1, finrank_cyclotomicZpLayer] at h2
/-- Iwasawa's theorem (1956; Washington Thm. 10.4, Prop. 13.22): $p \nmid h(\mathbb{Q}_{n, p})$. -/
theorem not_dvd_classNumber_cyclotomicZpLayer_rat (n : ℕ) : ¬ (p ∣ classNumber (cyclotomicZpLayer p
  ℚ n)) := by
  intro hdvd; let K : Type := cyclotomicZpLayer p ℚ n; have : IsUnramifiedAtInfinitePlaces ℚ K :=
   isUnramifiedAtInfinitePlaces_cyclotomicZpLayer_of_prime p ℚ n; obtain ⟨M, _, _, _, _, _, artin,
   hM⟩ := exists_isPHilbertField p K; obtain ⟨hMg, hMi⟩ := galPHR p hM; have : FiniteDimensional K M
   := of_restrictScalars_finite ℚ K M; let m := n + padicValNat p (classNumber K); have hGc :
   Nat.card Gal(M/ℚ) = p ^ m := (by rw [card_aut_eq_finrank, ← finrank_mul_finrank ℚ K M,
   finrank_cyclotomicZpLayer p ℚ n, hM.finrank_eq, pow_add]); let Pℚ := Ideal.span {(p : 𝓞 ℚ)}; have
   hp_ne : Pℚ ≠ ⊥ := (by simp [Pℚ, hp.out.ne_zero]); have : Pℚ.IsPrime := (isMax_pQ p).isPrime;
   obtain ⟨Q, hQp, hQo⟩ := (inferInstance : Nonempty (Pℚ.primesOver (𝓞 M))); have : Q.IsPrime :=
   hQp; have : Q.LiesOver Pℚ := hQo; let Qs : HeightOneSpectrum (𝓞 M) := ⟨Q, hQp,
   Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne Q⟩; have hpQ : (p : 𝓞 M) ∈ Qs.asIdeal := (by
  simpa using Ideal.mem_comap.mp (show (p : 𝓞 ℚ) ∈ Q.under (𝓞 ℚ) from (Q.over_def Pℚ).symm ▸
   Ideal.subset_span rfl)); let I : Subgroup Gal(M/ℚ) := Qs.asIdeal.inertia Gal(M/ℚ); have hIc :
   Nat.card I = p ^ n := (by
  let QK := Qs.under (𝓞 K); have : Q.LiesOver QK.asIdeal := ⟨rfl⟩; rw [(cardInRam (F := ℚ) Qs).1,
   Ideal.ramificationIdx_tower (R := 𝓞 ℚ) QK.asIdeal Q, ramificationIdx_cyclotomicZpLayer_rat p n QK
   (Ideal.mem_comap.mpr (by simpa using hpQ)), (cardInRam (F := K) Qs).2.mpr (hM.isUnramifiedAt Qs),
   mul_one]); have hvp : 1 ≤ padicValNat p (classNumber K) := padicValNat_def ▸
   (multiplicity_dvd_iff_le (classNumber_pos K).ne').mp (by simpa using hdvd); obtain ⟨N, hNc, hIN⟩
   := Sylow.exists_subgroup_card_pow_prime_ge p (hGc ▸ pow_dvd_pow p (Nat.sub_le m 1)) I hIc
   (by omega); have hNi := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (m - 1)) ((hNc ▸ hGc ▸
   Subgroup.index_mul_card N).trans (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])); have hpr
   := Nat.minFac_prime (hGc ▸ (one_lt_pow₀ hp.out.one_lt (by omega : m ≠ 0)).ne'); have : N.Normal
   := Subgroup.normal_of_index_eq_minFac_card (hNi.trans ((hp.out.eq_one_or_self_of_dvd _
   (hpr.dvd_of_dvd_pow ((Nat.minFac_dvd _).trans (dvd_of_eq hGc)))).resolve_left hpr.ne_one).symm);
   let F : IntermediateField ℚ M := fixedField N; have : IsGalois ℚ F :=
   IsGalois.of_fixedField_normal_subgroup N; have hFd : finrank ℚ F = p :=
   Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N)) (by
  have hm := fr_mul_eq N; rw [← card_aut_eq_finrank ℚ M, ← Subgroup.index_mul_card N, hNi] at hm;
   exact hm); have : IsCyclic Gal(F/ℚ) := isCyclic_of_prime_card ((card_aut_eq_finrank ℚ F).trans
   hFd); have hMu (Q' : HeightOneSpectrum (𝓞 M)) (hpQ' : (p : 𝓞 M) ∉ Q'.asIdeal) :
   Algebra.IsUnramifiedAt (𝓞 ℚ) Q'.asIdeal := (by
  let QK := Q'.under (𝓞 K); have : Q'.asIdeal.LiesOver QK.asIdeal := ⟨rfl⟩; rw [← (cardInRam (F :=
   ℚ) Q').2, Ideal.ramificationIdx_tower (R := 𝓞 ℚ) QK.asIdeal Q'.asIdeal, (cardInRam (F := ℚ)
   QK).2.mpr (isUnramifiedAway_prime_cyclotomicZpLayer_of_prime p ℚ n QK fun hm ↦ hpQ'
   (by simpa using Ideal.mem_comap.mp hm)), (cardInRam (F := K) Q').2.mpr (hM.isUnramifiedAt Q'),
   one_mul]); exact hp.out.ne_one (hFd.symm.trans (frFix1 p hMi hMu (Q₀ := Qs) hpQ N hIN
   inferInstance))
/-- Every layer $\mathbb{Q}_{n, p}$ satisfies $v_p(h(\mathbb{Q}_{n, p})) = 0$. -/
@[simp] theorem padicValNat_classNumber_cyclotomicZpLayer_rat (n : ℕ) : padicValNat p (classNumber
  (cyclotomicZpLayer p ℚ n)) = 0 := padicValNat_def ▸ multiplicity_eq_zero_of_not_dvd
  (not_dvd_classNumber_cyclotomicZpLayer_rat p n)
/-- Vanishing of the rational cyclotomic $\mu$-invariant: $\mu_p(\mathbb{Q}) = 0$. -/
@[simp] theorem cyclotomicMuInvariant_rat : cyclotomicMuInvariant p ℚ = 0 :=
  mu0Lin p (lam := 0) (nu := 0) (n₀ := 0) fun n _ ↦ by simp
/-- Vanishing of the rational cyclotomic $\lambda$-invariant: $\lambda_p(\mathbb{Q}) = 0$. -/
@[simp] theorem cyclotomicLambdaInvariant_rat : cyclotomicLambdaInvariant p ℚ = 0 := by
  obtain ⟨nu, n₀, hf⟩ := exists_padicValNat_classNumber_cyclotomicZpLayer_invariants p ℚ; have h0 :=
   hf n₀ le_rfl; have h1 := hf (n₀ + 1) (Nat.le_succ n₀); simp only
   [padicValNat_classNumber_cyclotomicZpLayer_rat, cyclotomicMuInvariant_rat, Nat.cast_zero,
   zero_mul, zero_add, Nat.cast_add, Nat.cast_one] at h0 h1; exact_mod_cast
   (show (cyclotomicLambdaInvariant p ℚ : ℤ) = 0 from by linarith)
end IwasawaRat
/-! ### 3. Ferrero–Washington Theorem ($\mu_p(K) = 0$ for Finite Abelian $K / \mathbb{Q}$) -/
section FerreroWashingtonTheorem
private abbrev Cp (p : ℕ) [Fact p.Prime] := PadicAlgCl p
private abbrev MZ (p n : ℕ) := Multiplicative (ZMod (p ^ n))
private abbrev ZCh (p : ℕ) [Fact p.Prime] (n : ℕ) := MZ p n →* (Cp p)ˣ
private abbrev DChar (p N : ℕ) [Fact p.Prime] := DirichletCharacter (Cp p) N
private abbrev OChar (p N : ℕ) [Fact p.Prime] := {χ : DChar p N // χ.Odd}
private abbrev chLvl := @DirichletCharacter.changeLevel
private abbrev uMap := @ZMod.unitsMap
private abbrev evL := @evalLevelRingHom
private abbrev pB {p N : ℕ} [Fact p.Prime] [NeZero N] (χ : DChar p N) : Cp p :=
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; χ.primitiveCharacter.generalizedBernoulli 1
private abbrev ιM {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra ℚ_[p] M] [ValuativeRel M] (j
  : M →ₐ[ℚ_[p]] Cp p) : 𝒪[M] →+* Cp p := j.toRingHom.comp (algebraMap 𝒪[M] M)
private theorem cond_dvd_of_fac {N M} [NeZero N] {R : Type*} [CommRing R] (χ : DirichletCharacter R
  N) (h : χ.FactorsThrough M) : χ.conductor ∣ M :=
  DirichletCharacter.conductor_dvd_of_mem_conductorSet χ ((DirichletCharacter.mem_conductorSet_iff
  χ).mpr h)
private theorem uMap_comp {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) : (uMap h1).comp (uMap h2) = uMap
  (h1.trans h2) := ZMod.unitsMap_comp h1 h2
private theorem uMap_neg1 {M N : ℕ} (h : M ∣ N) : uMap h (-1) = -1 := Units.ext (by
  change ZMod.castHom h (ZMod M) (-1) = -1; rw [map_neg, map_one])
private theorem chLvl_unit {M N : ℕ} (h : M ∣ N) {R : Type*} [CommRing R] (χ : DirichletCharacter R
    M) (u : (ZMod N)ˣ) : chLvl h χ u = χ (uMap h u) := by simp [chLvl,
     DirichletCharacter.changeLevel]
private theorem chLvl_eq_nat {R : Type*} [CommMonoidWithZero R] {m n : ℕ} (hmn : m = n) (χ :
  DirichletCharacter R m) (k : ℕ) : chLvl (dvd_of_eq hmn) χ (k : ZMod n) = χ (k : ZMod m) := by
  subst hmn; simp [chLvl]
private theorem ordCompl_dvd_of_dvd {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (h : a ∣ b) :
  ordCompl[p] a ∣ ordCompl[p] b := ((hp.coprime_iff_not_dvd.mpr (not_dvd_ordCompl hp
  ha)).symm.pow_right _).dvd_of_dvd_mul_left ((ordCompl_dvd a p).trans (h.trans
  (Nat.ordProj_mul_ordCompl_eq_self b p).symm.dvd))
private theorem uFac_aux {a b : ℕ} [NeZero a] [NeZero b] (hab : Coprime a b) {u : (ZMod (a * b))ˣ}
    (ha : uMap (dvd_mul_right a b) u = 1) (hb : uMap (dvd_mul_left b a) u = 1) : u = 1 :=
  Units.ext (by
  rw [val_one, ← natCast_zmod_val (u : ZMod (a * b)), ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, ←
   Nat.modEq_and_modEq_iff_modEq_mul hab]; have h {M : ℕ} (hM : M ∣ a * b) (h1 : uMap hM u = 1) : (u
   : ZMod (a * b)).val ≡ 1 [MOD M] := (by
  have := congrArg Units.val h1; rwa [unitsMap_val, val_one, cast_eq_val, ← Nat.cast_one,
   ZMod.natCast_eq_natCast_iff] at this); exact ⟨h _ ha, h _ hb⟩)
private theorem dchar_zero_not_odd {d₀ n : ℕ} [NeZero (d₀ * 2 ^ (n + 2))] (η₀ : DChar 2 (d₀ * 2 ^ (n
  + 2))) {a : ZMod (d₀ * 2 ^ (n + 2))} (hne : ¬ Odd a.val) : η₀ a = 0 := MulChar.map_nonunit _ fun
  hu ↦ hne (Nat.coprime_two_right.mp (((isUnit_iff_coprime a.val _).mp
  (by rwa [natCast_zmod_val])).coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 2
  (Nat.succ_ne_zero _)) d₀)))
private theorem sOdd2 (d₀ n : ℕ) [NeZero (d₀ * 2 ^ (n + 2))] {f : ZMod (d₀ * 2 ^ (n + 2)) → Cp 2}
  (hf : ∀ a : ZMod (d₀ * 2 ^ (n + 2)), ¬ Odd a.val → f a = 0) : ∑ a : ZMod (d₀ * 2 ^ (n + 2)), f a =
  ∑ k ∈ range (2 ^ (n + 1)), ∑ j0 ∈ range d₀, f (((2 * k + 1) + j0 * 2 ^ (n + 2) : ℕ) : ZMod (d₀ * 2
  ^ (n + 2))) := by
  let H := 2 ^ (n + 1); let Q := 2 ^ (n + 2); let N := d₀ * Q; have h2p : Q = 2 * H :=
   (by dsimp [Q, H]; ring); have hQp : 0 < Q := pow_pos two_pos _; have hlt (k j0 : ℕ) (hk : k < H)
   (hj : j0 < d₀) : 2 * k + 1 + j0 * Q < N :=
   (by have := mul_le_mul_right Q hj; dsimp only [N]; nlinarith)
  rw [← sum_product']; symm; refine (sum_nbij' (t := univ.filter fun a : ZMod N ↦ Odd a.val)
    (fun p0 ↦ ((2 * p0.1 + 1 + p0.2 * Q : ℕ) : ZMod N)) (fun a ↦ ((a.val % Q) / 2, a.val / Q)) (fun
    p0 hp0 ↦ mem_filter.mpr ⟨mem_univ _, (by
  rw [val_natCast_of_lt (hlt _ _ (mem_range.mp (mem_product.mp hp0).1) (mem_range.mp (mem_product.mp
   hp0).2))]; exact ⟨p0.1 + p0.2 * H, by dsimp [Q, H]; ring⟩)⟩) (fun a _ ↦ mem_product.mpr
   ⟨mem_range.mpr (by have := Nat.mod_lt a.val hQp; omega), mem_range.mpr ((Nat.div_lt_iff_lt_mul
   hQp).mpr a.val_lt)⟩) (fun p0 hp0 ↦ (by
  have hk := mem_range.mp (mem_product.mp hp0).1; have hj := mem_range.mp (mem_product.mp hp0).2;
   have h1 : 2 * p0.1 + 1 < Q := (by omega); rw [val_natCast_of_lt (hlt _ _ hk hj),
   Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.add_mul_div_right _ _ hQp, Nat.div_eq_of_lt
   h1, zero_add]; exact Prod.ext (by dsimp; omega) rfl))
    (fun a ha ↦ (by
  obtain ⟨m, hm⟩ := (mem_filter.mp ha).2; have := Nat.div_add_mod a.val Q; have hmod : a.val % Q % 2
   = 1 := (by rw [Nat.mod_mod_of_dvd a.val (dvd_pow_self 2 (Nat.succ_ne_zero _))]; omega)
  rw [show 2 * (a.val % Q / 2) + 1 + a.val / Q * Q = a.val by rw [mul_comm (a.val / Q)]; omega,
    natCast_zmod_val])) (fun _ _ ↦ rfl)).trans
    (sum_subset (filter_subset _ _) fun a _ hna ↦ hf a fun h ↦ hna (mem_filter.mpr ⟨mem_univ _, h⟩))
private theorem lin_of_ge {f : ℕ → ℕ} {lam n₀ : ℕ} {nu : ℤ} (h : ∀ n, n₀ ≤ n → (f n : ℤ) = (lam : ℤ)
  * n + nu) : ∃ B, ∀ n, f n ≤ lam * n + B := by
  refine ⟨max nu.toNat (sup (range n₀) f), fun n ↦ ?_⟩; by_cases hn : n₀ ≤ n
  · have h1 := h n hn; have := Int.self_le_toNat nu; rw [← Nat.cast_mul lam n] at h1; omega
  · have := le_sup (f := f) (mem_range.mpr (Nat.lt_of_not_ge hn)); omega
section FW
variable {p : ℕ} [hp : Fact p.Prime]
private theorem neZ_mp {d k : ℕ} [NeZero d] : NeZero (d * p ^ k) := ⟨mul_ne_zero (NeZero.ne d)
  (pow_ne_zero k hp.out.ne_zero)⟩
private theorem neZ_pow {k : ℕ} : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
private theorem ne1_odd {N : ℕ} {χ : DChar p N} (h : χ.Odd) : χ ≠ 1 := fun h1 ↦
  DirichletCharacter.Odd.not_even 1 (h1 ▸ h) DirichletCharacter.even_one
private theorem finprod_zmod_le {n : ℕ} {f g : {ψ : ZCh p n // ψ ≠ 1} → ℝ} (hf : ∀ ψ, 0 ≤ f ψ) (hfg
  : ∀ ψ, f ψ ≤ g ψ) : ∏ᶠ ψ, f ψ ≤ ∏ᶠ ψ, g ψ := by
  have : Finite (ZCh p n) := finite_hom_zmodPow_padicAlgCl p n; let : Fintype {ψ : ZCh p n // ψ ≠ 1}
   := Fintype.ofFinite _; rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]; exact
   prod_le_prod₀ (fun ψ _ ↦ hf ψ) fun ψ _ ↦ hfg ψ
private theorem norm_nat_le1 (k : ℕ) : ‖(k : Cp p)‖ ≤ 1 := by
  rw [show (k : Cp p) = algebraMap ℚ_[p] (Cp p) ((k : ℤ) : ℚ_[p]) from (by simp), norm_extends];
   exact Padic.norm_int_le_one k
section LocalM2
variable {M : Type} [Field M] [Algebra ℚ_[2] M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] (j : M →ₐ[ℚ_[2]] PadicAlgCl 2)
private theorem nbDyGe [Module.Finite ℚ_[2] M] [ValuativeExtension ℚ_[2] M] [IsAdicComplete
  (maximalIdeal 𝒪[M]) 𝒪[M]] (hpO : (2 : 𝒪[M]) ∈ maximalIdeal 𝒪[M]) (n : ℕ) (ψ : ZCh 2 n) (θO :
  MulChar (ZMod (4 * 1)) 𝒪[M]) (hθo : θO (-1) = -1) (η₀ : DChar 2 (1 * 2 ^ (n + 2))) (hηo : η₀.Odd)
  (hηa : ∀ k < 2 ^ (n + 1), η₀ ((2 * k + 1 : ℕ) : ZMod (1 * 2 ^ (n + 2))) = ιM j (θO ((2 * k + 1 :
  ℕ) : ZMod (4 * 1))) * (ψ (dyadicDiamondProj n (dyadicOddIndexUnit n k)) : Cp 2)) : 1 ≤ ‖-(1 / 2 :
  Cp 2) * η₀.generalizedBernoulli 1‖ := by
  let O := 𝒪[M]; let N : ℕ := 1 * 2 ^ (n + 2); have : NeZero N := neZ_mp; have hN := NeZero.ne N;
   let H := dyadicHalfStickelbergerLevel O 1 θO 1 n; let c3 : Cp 2 := ((3 : ℕ) : Cp 2); let η3 :=
   (η₀ ((3 : ℕ) : ZMod N))⁻¹; have huh := norm_evalLevelRingHom_levelCoordinate_eq_one_of_isUnit j
   hpO n ψ (isUnit_dyadicStickelbergerSeries_conductor_four O hpO θO hθo); rw
   [levelCoordinate_dyadicStickelbergerSeries] at huh; have hfe := congrArg (evL j n ψ)
   (dyadicFullStickelbergerLevel_eq_two_mul_half O odd_one hθo (m := 1) (by norm_num) n); rw
   [map_mul, map_ofNat] at hfe
  have h3c : Coprime 3 N := by dsimp only [N]; rw [one_mul]; exact Coprime.pow_right _ (by norm_num)
  have hev : evL j n ψ (dyadicFullStickelbergerLevel O 1 θO 1 n) = (η3 - c3) *
   η₀.generalizedBernoulli 1 := (by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN : (N : Cp 2) ≠ 0); rw
   [dyadicFullStickelbergerLevel_def, map_sum, mul_sum, ← mul_assoc, mul_comm (N : Cp 2), mul_assoc,
   ← sum_reg_linear_eq_generalizedBernoulli h3c (ne1_odd hηo) (N : Cp 2), sOdd2 1 n
   (fun a hne ↦ by rw [dchar_zero_not_odd η₀ hne, zero_mul]), one_mul]; refine sum_congr rfl fun k
   hk ↦ ?_; let t := 2 * k + 1; rw [sum_range_one, zero_mul, add_zero, evalLevelRingHom_single,
   map_mul, map_mul, dyadicRegWeight_def, hηa k (mem_range.mp hk), val_natCast_of_lt
   (by have := mem_range.mp hk; dsimp only [N]; rw [one_mul, pow_succ]; omega)]; have hd : (N : Cp
   2) * (((3 * t) / N : ℕ) : Cp 2) + (((3 * t) % N : ℕ) : Cp 2) = 3 * (t : Cp 2) :=
   (by exact_mod_cast Nat.div_add_mod (3 * t) N)
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, map_add, map_neg, map_natCast,
    show (2 * 1 + 1 : ℕ) = 3 from by norm_num, Nat.cast_ofNat]
  linear_combination -(ιM j (θO (t : ZMod (4 * 1))) * (ψ (dyadicDiamondProj n (dyadicOddIndexUnit n
   k)) : Cp 2)) * hd); have hrel : evL j n ψ H = (c3 - η3) * (-(1 / 2 : Cp 2) *
   η₀.generalizedBernoulli 1) := mul_left_cancel₀ (two_ne_zero : (2 : Cp 2) ≠ 0)
   (by rw [← hfe, hev]; ring); have hnf : ‖c3 - η3‖ ≤ 1 := (by
  rw [sub_eq_add_neg]; exact (isNonarchimedean 2 _ _).trans (max_le (norm_nat_le1 3)
   (by rw [norm_neg, norm_inv, norm_dirichletChar_unit_eq_one h3c η₀, inv_one]))); rw [← huh, hrel,
   norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hnf
private theorem evDyL (hpO : (2 : 𝒪[M]) ∈ maximalIdeal 𝒪[M]) (n : ℕ) (ψ : ZCh 2 n) (d₀ : ℕ) (hd₀ :
  Odd d₀) (θO : MulChar (ZMod (4 * d₀)) 𝒪[M]) (hθo : θO (-1) = -1) (hθd : dyadicCharOddPart d₀ hd₀
  θO ≠ 1) (η₀ : DChar 2 (d₀ * 2 ^ (n + 2))) (hηo : η₀.Odd) [NeZero (d₀ * 2 ^ (n + 2))] (hηa : ∀ k
  j0, k < 2 ^ (n + 1) → j0 < d₀ → η₀ (((2 * k + 1) + j0 * 2 ^ (n + 2) : ℕ) : ZMod (d₀ * 2 ^ (n +
  2))) = ιM j (θO (((2 * k + 1) + j0 * 2 ^ (n + 2) : ℕ) : ZMod (4 * d₀))) * (ψ (dyadicDiamondProj n
  (dyadicOddIndexUnit n k)) : Cp 2)) : evL j n ψ (dyadicUnregStickelbergerLevel 𝒪[M] hpO d₀ hd₀ θO
  n) = (1 / 2 : Cp 2) * η₀.generalizedBernoulli 1 := by
  let O := 𝒪[M]; let Q := 2 ^ (n + 2); let N := d₀ * Q; let dp := dyadicDiamondProj n; let du :=
   dyadicOddIndexUnit n; let duw := dyadicUnregWeight O hpO d₀ hd₀ θO n; let S :=
   dyadicUnregStickelbergerLevel O hpO d₀ hd₀ θO n; have hN := NeZero.ne N; apply mul_left_cancel₀
   (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN) : (2 : Cp 2) * N ≠ 0); have hunf : (2 : Cp 2)
   * evL j n ψ S = ∑ k ∈ range (2 ^ (n + 1)), ιM j (duw (2 * k + 1)) * (ψ (dp (du k)) : Cp 2) := (by
  dsimp only [S]; rw [dyadicUnregStickelbergerLevel_def, map_sum, two_mul,
    sum_congr rfl fun _ _ ↦ evalLevelRingHom_single .., show 2 ^ (n + 1) = 2 ^ n + 2 ^ n from by
      ring, sum_range_add, ← sum_range_reflect
    (fun k ↦ ιM j (duw (2 * (2 ^ n + k) + 1)) * (ψ (dp (du (2 ^ n + k))) : Cp 2)) (2 ^ n)]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_; have hk_lt := mem_range.mp hk; have h4 : Q = 4 * 2 ^
   n := (by dsimp [Q]; ring); have harg : 2 * (2 ^ n + (2 ^ n - 1 - k)) + 1 = Q - (2 * k + 1) :=
   (by omega); have hs_lt : 2 * k + 1 < Q := (by omega); have hu_neg : du (2 ^ n + (2 ^ n - 1 - k))
   = -du k := Units.ext (by
  simp only [du, coe_dyadicOddIndexUnit, Units.val_neg]; rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
   harg, Nat.sub_add_cancel hs_lt.le, ZMod.natCast_self]); dsimp only [duw]; rw [harg, hu_neg,
   dyadicDiamondProj_neg, dyadicUnregWeight_sub_two_pow hpO hd₀ hθo hθd n (2 * k + 1) hs_lt]; rfl)
  let du1 : O := ((dyadicOddUnit O hpO d₀ hd₀)⁻¹ : Oˣ); have hdi : (d₀ : Cp 2) * ιM j du1 = 1 := (by
  have h := congrArg (ιM j) (inv_mul_dyadicOddUnit O hpO d₀ hd₀); rwa [map_mul, map_natCast,
   map_one, mul_comm] at h); have hNm : (N : Cp 2) * ((2 : Cp 2) * evL j n ψ S) = (N : Cp 2) *
   η₀.generalizedBernoulli 1 := (by
  rw [hunf, mul_sum, DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one (ne1_odd
   hηo), sOdd2 d₀ n (f := fun a ↦ η₀ a * (a.val : Cp 2)) fun a hne ↦
   (by rw [dchar_zero_not_odd η₀ hne, zero_mul])]; refine sum_congr rfl fun k hk ↦ ?_; dsimp only
   [duw]; let b (j0 : ℕ) := (2 * k + 1) + j0 * Q
  rw [dyadicUnregWeight_def, map_mul, map_sum, show (N : Cp 2) * (ιM j _ * _ * _) =
    ((d₀ : Cp 2) * ιM j du1) * ((Q : Cp 2) * (ψ (dp (du k)) : Cp 2) * ∑ j0 ∈ range d₀,
      ιM j ((j0 : O) * θO (b j0 : ZMod (4 * d₀)))) by dsimp only [N, Q, du1, b]; push_cast; ring,
    hdi, one_mul, mul_sum]
  have hz : ((2 * k + 1 : ℕ) : Cp 2) * (ψ (dp (du k)) : Cp 2) * ∑ j0 ∈ range d₀, ιM j (θO (b j0 :
   ZMod (4 * d₀))) = 0 := (by rw [← map_sum, sum_arithProg_eq_zero_of_oddPart_ne_one hd₀ hθd n (2 *
   k + 1), map_zero, mul_zero]); rw [← add_zero (∑ j0 ∈ range d₀, _), ← hz, mul_sum, ←
   sum_add_distrib]; refine sum_congr rfl fun j0 hj0 ↦ ?_; rw [hηa k j0 (mem_range.mp hk)
   (mem_range.mp hj0), map_mul, map_natCast, val_natCast_of_lt (by
  have := mem_range.mp hk; have h2 := mul_le_mul_right Q (mem_range.mp hj0); have h1 : 2 * k + 1 < Q
   := (by dsimp [Q]; rw [pow_succ]; omega); dsimp only [Q] at h1 h2; nlinarith)]; dsimp only [Q, dp,
   du, b]; push_cast; ring); linear_combination hNm
end LocalM2
private theorem ordCompl_and_cond {d k : ℕ} [NeZero d] [NeZero (d * p ^ k)] (hpd : ¬ p ∣ d)
  {R : Type*} [CommMonoidWithZero R] (χ : DirichletCharacter R (d * p ^ k)) : ordCompl[p]
  χ.conductor ∣ d ∧ χ.conductor ∣ ordCompl[p] χ.conductor * p ^ k := by
  have h1 := ordCompl_dvd_of_dvd hp.out χ.conductor_ne_zero χ.conductor_dvd_level; rw [ordCompl_mul,
   Nat.factorization_eq_zero_of_not_dvd hpd, pow_zero, Nat.div_one, Nat.ordCompl_self_pow hp.out,
   mul_one] at h1; refine ⟨h1, ?_⟩; refine (Nat.ordProj_mul_ordCompl_eq_self χ.conductor
   p).symm.dvd.trans ((mul_comm _ _).dvd.trans (mul_dvd_mul_left _ ?_)); have h2 : ordProj[p]
   χ.conductor ∣ ordProj[p] (d * p ^ k) := pow_dvd_pow p ((Nat.factorization_le_iff_dvd
   χ.conductor_ne_zero (NeZero.ne _)).mpr χ.conductor_dvd_level p); rwa [Nat.factorization_mul
   (NeZero.ne d) (pow_ne_zero k hp.out.ne_zero), Finsupp.add_apply,
   Nat.factorization_eq_zero_of_not_dvd hpd, zero_add, hp.out.factorization_pow,
   Finsupp.single_eq_same] at h2
private def uFacE {d q₀ qn n} [NeZero d] [NeZero q₀] [NeZero qn] (hc : Coprime d qn) (hq : q₀ ∣ qn)
  (pr : (ZMod qn)ˣ →* MZ p n) (hk : ∀ u : (ZMod qn)ˣ, uMap hq u = 1 → pr u = 1 → u = 1) (ht :
  qn.totient = q₀.totient * p ^ n) : (ZMod (d * qn))ˣ ≃* (ZMod (d * q₀))ˣ × MZ p n := by
  have : NeZero (d * qn) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne qn)⟩; have : NeZero (d * q₀) :=
   ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne q₀)⟩; have : NeZero (p ^ n) := neZ_pow; let φ :=
   MonoidHom.prod (uMap (mul_dvd_mul_left d hq)) (pr.comp (uMap (dvd_mul_left qn d)))
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨(injective_iff_map_eq_one φ).mpr fun u hu ↦ (by
      have hfst : uMap (mul_dvd_mul_left d hq) u = 1 := congrArg Prod.fst hu
      exact uFac_aux hc (by rw [← uMap_comp (dvd_mul_right d q₀) (mul_dvd_mul_left d hq),
       comp_apply, hfst, map_one]) (hk _ (by rw [← comp_apply, uMap_comp, ← uMap_comp (dvd_mul_left
       q₀ d) (mul_dvd_mul_left d hq), comp_apply, hfst, map_one]) (congrArg Prod.snd hu))),
       (by rw [Fintype.card_prod, card_units_eq_totient, card_units_eq_totient, Fintype.card_congr
       toAdd, ZMod.card, Nat.totient_mul hc, Nat.totient_mul (hc.coprime_dvd_right hq), ht,
       mul_assoc])⟩)
section CombChar
variable {d q₀ qn n : ℕ}
private def cCh (hq0_qn : q₀ ∣ qn) (proj : (ZMod qn)ˣ →* MZ p n) (θ : DChar p (d * q₀)) (ψ : ZCh p
  n) : DChar p (d * qn) := MulChar.ofUnitHom ((θ.toUnitHom.comp (uMap (mul_dvd_mul_left d hq0_qn)))
  * (ψ.comp (proj.comp (uMap (dvd_mul_left qn d)))))
private theorem cCh_unit (hq0_qn : q₀ ∣ qn) (proj : (ZMod qn)ˣ →* MZ p n) (θ : DChar p (d * q₀)) (ψ
  : ZCh p n) (u : (ZMod (d * qn))ˣ) : cCh hq0_qn proj θ ψ u = θ (uMap (mul_dvd_mul_left d hq0_qn) u)
  * (ψ (proj (uMap (dvd_mul_left qn d) u)) : Cp p) := by simp [cCh]
private theorem cCh_odd (hq0_qn : q₀ ∣ qn) (proj : (ZMod qn)ˣ →* MZ p n) (θ : DChar p (d * q₀)) (ψ :
  ZCh p n) (hproj_neg : proj (-1) = 1) : (cCh hq0_qn proj θ ψ).Odd ↔ θ.Odd := by
  rw [DirichletCharacter.Odd, DirichletCharacter.Odd]; have h1 := cCh_unit hq0_qn proj θ ψ (-1); rw
   [uMap_neg1, uMap_neg1, hproj_neg, map_one, val_one, mul_one] at h1; simpa using h1 ▸ Iff.rfl
end CombChar
private theorem cChRB {d d₀ a n : ℕ} [NeZero d₀] [NeZero (d * p ^ (n + a))] [NeZero (d₀ *
  p ^ (n + a))] (hgt2 : 2 < p ^ a) (hd₀d : d₀ ∣ d) (hd₀n : ¬ p ∣ d₀) (proj : (ZMod (p ^ (n + a)))ˣ
  →* MZ p n) (hpn : proj (-1) = 1) (hker : ∀ u : (ZMod (p ^ (n + a)))ˣ, uMap (pow_dvd_pow p
  (le_add_left a n)) u = 1 → proj u = 1 → u = 1) (htot : (p ^ (n + a)).totient = (p ^ a).totient * p
  ^ n) {θ : DChar p (d * p ^ a)} {θ₀ : DChar p (d₀ * p ^ a)} (hθe : chLvl (mul_dvd_mul_right hd₀d (p
  ^ a)) θ₀ = θ) (hθo : θ₀.Odd) (hd₀e : d₀ = ordCompl[p] θ₀.conductor) (ψ : ZCh p n) (hψ : ψ ≠ 1) :
  pB (cCh (pow_dvd_pow p (le_add_left a n)) proj θ ψ) = (cCh (pow_dvd_pow p (le_add_left a n)) proj
  θ₀ ψ).generalizedBernoulli 1 ∧ (cCh (pow_dvd_pow p (le_add_left a n)) proj θ₀
  ψ).generalizedBernoulli 1 ≠ 0 := by
  let hpa : p ^ a ∣ p ^ (n + a) := pow_dvd_pow p (le_add_left a n); let χ := cCh hpa proj θ ψ; let
   η₀ := cCh hpa proj θ₀ ψ; let P₀ := p ^ a; let P := p ^ (n + a); have : NeZero P₀ := neZ_pow; have
   : NeZero P := neZ_pow; have : NeZero (d₀ * P₀) := neZ_mp; have : NeZero (p ^ n) := neZ_pow; have
   hdc := (hp.out.coprime_iff_not_dvd.mpr hd₀n).symm; let m1 := mul_dvd_mul_left d₀ hpa; let m3 :=
   dvd_mul_left P d₀; have hχe : χ = chLvl (mul_dvd_mul_right hd₀d P) η₀ := MulChar.ext fun u ↦ by
    rw [cCh_unit, chLvl_unit, cCh_unit, ← hθe, chLvl_unit]; exact congrArg₂ (· * ·) (congrArg θ₀
     (by rw [← comp_apply, ← comp_apply, uMap_comp, uMap_comp])) (congrArg (fun x ↦ (ψ (proj x) : Cp
     p)) (by rw [← comp_apply, uMap_comp]))
  have hpe := hχe ▸ primitiveCharacter_generalizedBernoulli_changeLevel (mul_dvd_mul_right hd₀d P)
   η₀; let e0 := uFacE (d := d₀) (hdc.pow_right (n + a)) hpa proj hker htot; have hfm {M : ℕ} (h1 :
   η₀.conductor ∣ M) (h2 : M ∣ d₀ * P) : η₀.FactorsThrough M := ⟨h2, chLvl h1 η₀.primitiveCharacter,
   (by rw [← changeLevel_trans _ h1 h2, changeLevel_primitiveCharacter])⟩; have hfk {M : ℕ} (hM : M
   ∣ d₀ * P) (hf : η₀.FactorsThrough M) {u} (hu : uMap hM u = 1) : η₀ u = 1 := (by
  have := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hM).mp hf hu; simpa [mem_ker,
   Units.ext_iff] using this); have hsupp : ∀ r : ℕ, r.Prime → r ∣ d₀ * P → r ∣ η₀.conductor := (fun
   r hr hrd ↦ by
    by_cases hrp : r = p
    · subst r; by_contra hnd; have hfac := hfm (((hr.coprime_iff_not_dvd.mpr hnd).symm.pow_right (n
       + a)).dvd_of_dvd_mul_right η₀.conductor_dvd_level) (dvd_mul_right d₀ _); let u := e0.symm (1,
       .ofAdd 1); have he0 := e0.apply_symm_apply (1, .ofAdd 1); have hf : uMap m1 u = 1 := congrArg
       Prod.fst he0; have hs : proj (uMap m3 u) = .ofAdd 1 := congrArg Prod.snd he0; have hη1 : η₀ u
       = 1 := hfk (dvd_mul_right d₀ _) hfac (by rw [← uMap_comp (dvd_mul_right d₀ P₀) m1,
       comp_apply, hf, map_one])
      have hψ1 : ψ (.ofAdd 1) = 1 := Units.ext ((show η₀ u = (ψ (.ofAdd 1) : Cp p) from by
        rw [cCh_unit, hf, hs, val_one, map_one, one_mul]).symm.trans hη1)
      exact hψ (MonoidHom.ext fun g ↦ by
        rw [show g = (ofAdd (1 : ZMod (p ^ n))) ^ g.toAdd.val from toAdd.injective (by simp),
         map_pow, hψ1, one_pow]; rfl)
    · have hrd0 : r ∣ d₀ := (hr.dvd_mul.mp hrd).resolve_right fun h ↦ hrp ((prime_dvd_prime_iff_eq
       hr hp.out).mp (hr.dvd_of_dvd_pow h)); let f := ordCompl[p] η₀.conductor; have : NeZero f :=
       ⟨(ordCompl_pos p η₀.conductor_ne_zero).ne'⟩; obtain ⟨hfd, hcf⟩ := ordCompl_and_cond hd₀n η₀;
       let m2 := mul_dvd_mul_right hfd P₀; have hθf : θ₀.FactorsThrough (f * P₀) :=
       (DirichletCharacter.factorsThrough_iff_ker_unitsMap m2).mpr fun v hv ↦ by
        let u := e0.symm (v, 1); have he0 := e0.apply_symm_apply (v, 1); have hf : uMap m1 u = v :=
         congrArg Prod.fst he0; have hs : proj (uMap m3 u) = 1 := congrArg Prod.snd he0; have hqn :
         uMap m3 u = 1 := hker _ (by rw [← comp_apply, uMap_comp, ← uMap_comp (dvd_mul_left P₀ d₀)
         m1, comp_apply, hf, ← uMap_comp (dvd_mul_left P₀ f) m2, comp_apply, mem_ker.mp hv,
         map_one]) hs; have huf : uMap (hfd.trans (dvd_mul_right d₀ P)) u = 1 := (by rw [← uMap_comp
         (hfd.trans (dvd_mul_right d₀ P₀)) m1, comp_apply, hf, ← uMap_comp (dvd_mul_right f P₀) m2,
         comp_apply, mem_ker.mp hv, map_one]); let m4 := mul_dvd_mul_right hfd P; have hfq : uMap m4
         u = 1 := uFac_aux ((hdc.coprime_dvd_left hfd).pow_right (n + a))
         (by rw [← comp_apply, uMap_comp, huf]) (by rw [← comp_apply, uMap_comp, hqn])
        rw [mem_ker]; exact Units.ext ((show η₀ u = θ₀ v from by
          rw [cCh_unit, hf, hs, map_one, val_one, mul_one]).symm.trans (hfk m4 (hfm hcf m4) hfq))
      have hd0f : d₀ ∣ f := (by
  have h2 := ordCompl_dvd_of_dvd hp.out θ₀.conductor_ne_zero (cond_dvd_of_fac θ₀ hθf); have hfn : ¬
   p ∣ f := fun h ↦ hd₀n (h.trans hfd); rwa [ordCompl_mul, Nat.factorization_eq_zero_of_not_dvd hfn,
   pow_zero, Nat.div_one, Nat.ordCompl_self_pow hp.out, mul_one, ← hd₀e] at h2)
      exact hrd0.trans (hd0f.trans (ordCompl_dvd _ _))); have ho := (cCh_odd hpa proj θ₀ ψ hpn).mpr
   hθo; have he := generalizedBernoulli_one_eq_primitiveCharacter_of_prime_support (ne1_odd ho)
   hsupp; exact ⟨hpe.trans he.symm, he ▸ odd_primitiveCharacter_generalizedBernoulli_ne_zero p _ (by
  have := pos_of_ne_zero (NeZero.ne d₀); have := pow_le_pow_right hp.out.pos (le_add_left a n);
   nlinarith) η₀ ho⟩
private theorem pvRClP (d a : ℕ) [NeZero d] (hpd : ¬ p ∣ d) (hgt2 : 2 < p ^ a) (proj : ∀ n : ℕ,
  (ZMod (p ^ (n + a)))ˣ →* MZ p n) (hpn : ∀ n : ℕ, proj n (-1) = 1) (hker : ∀ (n : ℕ) (u : (ZMod (p
  ^ (n + a)))ˣ), uMap (pow_dvd_pow p (le_add_left a n)) u = 1 → proj n u = 1 → u = 1) (htot : ∀ n :
  ℕ, (p ^ (n + a)).totient = (p ^ a).totient * p ^ n) (hθb : ∀ (θ : DChar p (d * p ^ a)), θ.Odd → ∃
  lam C : ℕ, ∀ n : ℕ,
      have : NeZero (d * p ^ (n + a)) := neZ_mp; ((p : ℝ)⁻¹) ^ (lam * n + C) ≤ ∏ᶠ ψ : {ψ : ZCh p n
        // ψ ≠ 1}, ‖-(1 / 2 : Cp p) * pB (cCh (pow_dvd_pow p (le_add_left a n)) (proj n) θ ψ.1)‖) :
    ∃ C : ℕ, ∀ (n : ℕ) (Kn : Type) [Field Kn] [NumberField Kn]
      [IsCyclotomicExtension {d * p ^ (n + a)} ℚ Kn] [IsCMField Kn],
      padicValNat p (relativeClassNumber Kn) ≤ C * n + C := by
  classical
  have : NeZero (p ^ a) := neZ_pow; let N₀ := d * p ^ a; have : NeZero N₀ := neZ_mp; have hdc :=
   (hp.out.coprime_iff_not_dvd.mpr hpd).symm; let wB {M : ℕ} [NeZero M] (χ : DChar p M) : ℝ := ‖-(1
   / 2 : Cp p) * pB χ‖; let lT := ∑ θ : OChar p N₀, (hθb θ.1 θ.2).choose; let CP := ∑ θ : OChar p
   N₀, (hθb θ.1 θ.2).choose_spec.choose; let pi : ℝ := (p : ℝ)⁻¹; have h1p : 0 < ∏ θ : OChar p N₀,
   wB θ.1 := prod_pos fun θ _ ↦ norm_pos_iff.mpr (mul_ne_zero (by norm_num)
   (odd_primitiveCharacter_generalizedBernoulli_ne_zero p N₀
   (by have := pos_of_ne_zero (NeZero.ne d); dsimp only [N₀]; nlinarith) θ.1 θ.2)); have hpi : pi <
   1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt); obtain ⟨C₀, hC₀⟩ :=
   exists_pow_lt_of_lt_one h1p hpi; refine ⟨max (lT + 1) (CP + C₀ + N₀ + 2), fun n Kn _ _ _ _ ↦ ?_⟩;
   let Nn := d * p ^ (n + a); have : NeZero (p ^ (n + a)) := neZ_pow; have : NeZero Nn := neZ_mp;
   have hpa := pow_dvd_pow p (le_add_left a n); let cc := cCh (d := d) hpa (proj n); have hrp : 0 <
   relativeClassNumber Kn := Nat.div_pos (Nat.le_of_dvd (classNumber_pos Kn)
   (classNumber_maximalRealSubfield_dvd_classNumber Kn)) (classNumber_pos _); have hQ : pi ^ 1 ≤
   ‖(indexRealUnits Kn : Cp p)‖ := (by
  have hq : 0 < indexRealUnits Kn ∧ indexRealUnits Kn ≤ 2 :=
   (by rcases indexRealUnits_eq_one_or_two Kn with h | h <;> omega); rw [norm_natCast_padicAlgCl p
   hq.1.ne']; exact pow_le_pow_of_le_one (by positivity) hpi.le (not_lt.mp fun h ↦ not_lt.mpr
   (Nat.le_of_dvd hq.1 ((pow_dvd_pow p h).trans (padicValNat_def ▸ pow_multiplicity_dvd p _)))
   (by have := hp.out.two_le; nlinarith))); have hw : pi ^ (n + N₀ + 1) ≤ ‖(torsionOrder Kn : Cp p)‖
   := (by
  let w := torsionOrder Kn; have hwp := torsionOrder_pos Kn; rw [norm_natCast_padicAlgCl p hwp.ne'];
   refine pow_le_pow_of_le_one (by positivity) hpi.le ?_; set k := padicValNat p w; by_contra hk;
   push Not at hk; have hk0 : 0 < k := (by omega); have htl : (p ^ k).totient ≤ finrank ℚ Kn :=
   (Nat.le_of_dvd (Nat.totient_pos.mpr hwp) (totient_dvd_of_dvd
   (by dsimp only [k]; rw [padicValNat_def]; exact pow_multiplicity_dvd p w))).trans
   (TauCeti.NumberField.Units.totient_torsionOrder_le_finrank (K := Kn)); have hfl : finrank ℚ Kn ≤
   N₀ * p ^ n := (by
  rw [IsCyclotomicExtension.finrank Kn (Polynomial.cyclotomic.irreducible_rat (pos_of_ne_zero
    (NeZero.ne Nn))), show Nn = N₀ * p ^ n from by dsimp only [Nn, N₀]; rw [pow_add]; ring]
  exact Nat.totient_le _); have hk1 : k - 1 ≤ N₀ + n := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
   (by
  rw [pow_add]; exact ((totient_prime_pow hp.out hk0).symm ▸ Nat.le_mul_of_pos_right _
   (by have := hp.out.two_le; omega)).trans (htl.trans (hfl.trans (mul_le_mul_right _
   ((Nat.lt_two_pow_self (n := N₀)).le.trans (Nat.pow_le_pow_left hp.out.two_le N₀)))))); omega)
  have : Finite (ZCh p n) := finite_hom_zmodPow_padicAlgCl p n; let : Fintype (ZCh p n) :=
   Fintype.ofFinite _; let e := uFacE (d := d) (hdc.pow_right (n + a)) hpa (proj n) (hker n) (htot
   n); let eU := e.symm.toMonoidHom; have hf (x y) : uMap (mul_dvd_mul_left d hpa) (e.symm (x, y)) =
   x := congrArg Prod.fst (e.apply_symm_apply (x, y)); have hs (x y) : proj n (uMap (dvd_mul_left _
   d) (e.symm (x, y))) = y := congrArg Prod.snd (e.apply_symm_apply (x, y))
  let eC : OChar p N₀ × ZCh p n ≃ OChar p Nn :=
    ⟨fun x ↦ ⟨cc x.1.1 x.2, (cCh_odd hpa (proj n) x.1.1 x.2 (hpn n)).mpr x.1.2⟩, fun χ ↦
    ⟨⟨MulChar.ofUnitHom (χ.1.toUnitHom.comp (eU.comp (MonoidHom.inl _ _))), by
      rw [DirichletCharacter.Odd]; have hneg : e.symm (-1, 1) = -1 := e.injective (by
  rw [e.apply_symm_apply]; exact Prod.ext (uMap_neg1 _).symm
   (by change (1 : MZ p n) = proj n (uMap (dvd_mul_left _ d) (-1)); rw [uMap_neg1, hpn n]))
      change MulChar.ofUnitHom _ ((-1 : (ZMod N₀)ˣ) : ZMod N₀) = -1; rw [MulChar.ofUnitHom_coe];
       change χ.1 (e.symm (-1, 1)) = -1; rw [hneg]; exact χ.2⟩,
      χ.1.toUnitHom.comp (eU.comp (MonoidHom.inr _ _))⟩, fun ⟨⟨θ, _⟩, ψ⟩ ↦ Prod.ext (Subtype.ext
      (MulChar.ext fun u ↦ by
      dsimp only; rw [MulChar.ofUnitHom_coe]; change cc θ ψ (e.symm (u, 1)) = θ u; rw [cCh_unit, hf,
       hs, map_one, val_one, mul_one])) (MonoidHom.ext fun g ↦ Units.ext (by
        change cc θ ψ (e.symm (1, g)) = (ψ g : Cp p)
        rw [cCh_unit, hf, hs, val_one, map_one, one_mul])),
    fun ⟨χ, _⟩ ↦ Subtype.ext (MulChar.ext fun u ↦ by
      dsimp only; rw [cCh_unit, MulChar.ofUnitHom_coe]; change χ (e.symm ((e u).1, 1)) * χ (e.symm
       (1, (e u).2)) = χ u; rw [← map_mul, ← Units.val_mul, ← map_mul, Prod.mk_mul_mk, mul_one,
       one_mul, Prod.mk.eta, e.symm_apply_apply])⟩
  have hpg : pi ^ (lT * n + CP + C₀) ≤ ∏ᶠ χ : OChar p Nn, wB χ.1 := (by
  rw [finprod_eq_prod_of_fintype, ← Fintype.prod_equiv eC _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
  have hsp (θ : OChar p N₀) : (∏ ψ : ZCh p n, wB (eC (θ, ψ)).1) = wB θ.1 * ∏ᶠ ψ :
   {ψ : ZCh p n // ψ ≠ 1}, wB (cc θ.1 ψ.1) := (by
  rw [← mul_prod_erase univ _ (mem_univ (1 : _))]; congr 1
  · have h1e : (eC (θ, 1)).1 = chLvl (mul_dvd_mul_left d hpa) θ.1 := MulChar.ext fun u ↦ by
      rw [chLvl_unit]; simpa [eC] using cCh_unit hpa (proj n) θ.1 1 u
    dsimp only [wB]; rw [h1e]; exact congrArg (fun x ↦ ‖-(1 / 2 : Cp p) * x‖)
     (primitiveCharacter_generalizedBernoulli_changeLevel _ _)
  · rw [finprod_eq_prod_of_fintype, ← prod_subtype (univ.erase (1 : _)) (fun _ ↦ by simp) (fun ψ :
     ZCh p n ↦ wB (cc θ.1 ψ))]; exact prod_congr rfl fun _ _ ↦ rfl); simp_rw [hsp]; rw
   [prod_mul_distrib, pow_add, mul_comm (pi ^ (lT * n + CP))]; refine mul_le_mul hC₀.le ?_
   (by positivity) (by positivity); rw [show pi ^ (lT * n + CP) = ∏ θ : OChar p N₀, pi ^ ((hθb θ.1
   θ.2).choose * n + (hθb θ.1 θ.2).choose_spec.choose) by
    dsimp only [lT, CP]; rw [sum_mul, ← sum_add_distrib, prod_pow_eq_pow_sum]]; exact prod_le_prod₀
   (fun _ _ ↦ by positivity) fun θ _ ↦ (hθb θ.1 θ.2).choose_spec.choose_spec n); have hle :
   padicValNat p (relativeClassNumber Kn) ≤ (lT + 1) * n + (CP + C₀ + N₀ + 2) := not_lt.mp fun hgt
   ↦ (by
  have ha : pi ^ ((lT + 1) * n + (CP + C₀ + N₀ + 2)) ≤ pi ^ padicValNat p (relativeClassNumber Kn)
   := (by
  rw [← norm_natCast_padicAlgCl p hrp.ne',
   norm_relativeClassNumber_padicAlgCl_of_isCyclotomicExtension p Nn Kn]; exact (le_of_eq
   (by rw [← pow_add, ← pow_add]; congr 1; ring)).trans (mul_le_mul (mul_le_mul hQ hw
   (by positivity) (norm_nonneg _)) hpg (by positivity) (by positivity))); have :=
   pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) hpi hgt; linarith); exact
   hle.trans (Nat.add_le_add (mul_le_mul_right n (le_max_left _ _)) (le_max_right _ _))
section LocalM
variable {M : Type} [Field M] [Algebra ℚ_[p] M] [ValuativeRel M] (j : M →ₐ[ℚ_[p]] PadicAlgCl p)
private theorem cCh_nat_lift {d₀ a n K_mod} (hK : d₀ * p ^ a = K_mod) (proj : (ZMod (p ^ (n + a)))ˣ
  →* MZ p n) {θ₀ : DChar p (d₀ * p ^ a)} {θO : MulChar (ZMod K_mod) 𝒪[M]} (hθO : ∀ x : ZMod K_mod,
  ιM j (θO x) = chLvl (dvd_of_eq hK) θ₀ x) (ψ : ZCh p n) (b) (hp' : Coprime b p) : cCh (pow_dvd_pow
  p (le_add_left a n)) proj θ₀ ψ (b : ZMod (d₀ * p ^ (n + a))) = ιM j (θO (b : ZMod K_mod)) * (ψ
  (proj (unitOfCoprime b (hp'.pow_right (n + a)))) : Cp p) := by
  by_cases hd' : Coprime b d₀
  · let ub := unitOfCoprime b (hd'.mul_right (hp'.pow_right (n + a))); have hub : (ub : ZMod (d₀ * p
     ^ (n + a))) = (b : ZMod (d₀ * p ^ (n + a))) := coe_unitOfCoprime b _; rw [← hub, cCh_unit, hθO,
     chLvl_eq_nat hK]; exact congrArg₂ (· * ·) (congrArg θ₀ (by rw [unitsMap_val, hub, cast_natCast
     (mul_dvd_mul_left d₀ (pow_dvd_pow p (le_add_left a n)))])) (congrArg (fun x ↦ (ψ (proj x) : Cp
     p)) (Units.ext (by rw [unitsMap_val, hub, coe_unitOfCoprime, cast_natCast (dvd_mul_left _
     d₀)])))
  · rw [MulChar.map_nonunit _ fun hu ↦ hd' (((isUnit_iff_coprime b _).mp hu).coprime_dvd_right
     (dvd_mul_right d₀ _)), MulChar.map_nonunit _ fun hu ↦ hd' (((isUnit_iff_coprime b _).mp
     hu).coprime_dvd_right (hK ▸ dvd_mul_right d₀ _)), map_zero, zero_mul]
private theorem redCL (d a d₀ K_mod : ℕ) [NeZero d] [NeZero d₀] [NeZero K_mod] (hpd : ¬ p ∣ d) (θ :
  DChar p (d * p ^ a)) (hθo : θ.Odd) (hd₀e : d₀ = ordCompl[p] θ.conductor) (hKe : d₀ * p ^ a =
  K_mod) [Module.Finite ℚ_[p] M] [ValuativeExtension ℚ_[p] M] [IsCyclotomicExtension
  {Fintype.card (ZMod (d * p ^ a))ˣ} ℚ_[p] M] : ∃ (hd₀d : d₀ ∣ d) (θ₀ : DChar p (d₀ * p ^ a)) (θO :
  MulChar (ZMod K_mod) 𝒪[M]), ¬ p ∣ d₀ ∧ chLvl (mul_dvd_mul_right hd₀d (p ^ a)) θ₀ = θ ∧ θ₀.Odd ∧
  θ₀.conductor = θ.conductor ∧ (∀ x : ZMod K_mod, ιM j (θO x) = chLvl (dvd_of_eq hKe) θ₀ x) ∧ θO
  (-1) = -1 := by
  have : NeZero (d * p ^ a) := neZ_mp; have : NeZero (Fintype.card (ZMod (d * p ^ a))ˣ) :=
   ⟨Fintype.card_ne_zero⟩; have : NeZero θ.conductor := ⟨θ.conductor_ne_zero⟩; have hd₀n : ¬ p ∣ d₀
   := hd₀e ▸ not_dvd_ordCompl hp.out θ.conductor_ne_zero; obtain ⟨hd₀d, hcd⟩ := hd₀e ▸
   ordCompl_and_cond hpd θ; have : NeZero (d₀ * p ^ a) := neZ_mp; let m := mul_dvd_mul_right hd₀d (p
   ^ a); let θ₀ := chLvl hcd θ.primitiveCharacter; have hθe : chLvl m θ₀ = θ :=
   (by dsimp only [θ₀]; rw [← changeLevel_trans _ hcd _, changeLevel_primitiveCharacter]); have hcm1
   {M₁ M₂ : ℕ} (h : M₁ ∣ M₂) (χ : DChar p M₁) : chLvl h χ (-1) = χ (-1) :=
   (by have h1 := chLvl_unit h χ (-1); rw [uMap_neg1] at h1; simpa using h1); have hθ₀o : θ₀.Odd :=
   (by rw [DirichletCharacter.Odd, ← hcm1 m, hθe]; exact hθo); have hθ₀c : θ₀.conductor =
   θ.conductor := Nat.dvd_antisymm (cond_dvd_of_fac θ₀ ⟨hcd, ⟨θ.primitiveCharacter, rfl⟩⟩)
   (cond_dvd_of_fac θ ⟨θ₀.conductor_dvd_level.trans m, ⟨θ₀.primitiveCharacter,
   (by rw [changeLevel_trans _ θ₀.conductor_dvd_level m, changeLevel_primitiveCharacter, hθe])⟩⟩);
   have hmd : Fintype.card (ZMod K_mod)ˣ ∣ Fintype.card (ZMod (d * p ^ a))ˣ :=
   (by rw [card_units_eq_totient, card_units_eq_totient, ← hKe]; exact totient_dvd_of_dvd m); obtain
   ⟨θO, hθO⟩ := exists_mulChar_lift_to_localInt p _ K_mod hmd j (chLvl (dvd_of_eq hKe) θ₀); have
   hθOo : θO (-1) = -1 := (j.injective.comp Subtype.val_injective) (by
  change j (algebraMap 𝒪[M] M (θO (-1))) = j (algebraMap 𝒪[M] M (-1)); rw [hθO (-1), hcm1, hθ₀o,
   map_neg, map_one, map_neg, map_one]); exact ⟨hd₀d, θ₀, θO, hd₀n, hθe, hθ₀o, hθ₀c, hθO, hθOo⟩
private theorem d0_eq1 {a d₀ K_mod : ℕ} [NeZero d₀] (hd₀n : ¬ p ∣ d₀) {θ₀ : DChar p (d₀ * p ^ a)}
  (hd₀e : d₀ = ordCompl[p] θ₀.conductor) (hKe : d₀ * p ^ a = K_mod) {θO : MulChar (ZMod K_mod) 𝒪[M]}
  (hθO : ∀ x : ZMod K_mod, ιM j (θO x) = chLvl (dvd_of_eq hKe) θ₀ x) (h1 : ∀ n : ℕ, (n : ZMod (p ^
  a)) = 1 → Coprime n d₀ → θO (n : ZMod K_mod) = 1) : d₀ = 1 := by
  have : NeZero (d₀ * p ^ a) := neZ_mp; have hfac : θ₀.FactorsThrough (p ^ a) :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_mul_left _ d₀)).mpr fun v hv ↦ by
    rw [mem_ker]; apply Units.ext; rw [val_one]; have h2 : ((v : ZMod (d₀ * p ^ a)).val : ZMod (p ^
     a)) = 1 := (by
  have := congrArg Units.val (mem_ker.mp hv); rwa [unitsMap_val, val_one, cast_eq_val] at this)
    have h3 : Coprime (v : ZMod (d₀ * p ^ a)).val d₀ := ((isUnit_iff_coprime _ _).mp
     (by rw [natCast_zmod_val]; exact v.isUnit)).coprime_dvd_right (dvd_mul_right d₀ _); have h4 :=
     congrArg (ιM j) (h1 _ h2 h3); rwa [hθO, chLvl_eq_nat hKe, natCast_zmod_val, map_one] at h4
  have hdp : d₀ ∣ p ^ a := hd₀e ▸ (ordCompl_dvd θ₀.conductor p).trans (cond_dvd_of_fac θ₀ hfac);
   exact Nat.dvd_one.mp (((hp.out.coprime_iff_not_dvd.mpr hd₀n).symm.pow_right
   a).dvd_of_dvd_mul_left (show d₀ ∣ p ^ a * 1 from by simpa using hdp))
private theorem evStL [TopologicalSpace M] [IsNonarchimedeanLocalField M] (d₀ n : ℕ) [NeZero d₀]
  (hp2 : p ≠ 2) (hpO : (p : 𝒪[M]) ∈ maximalIdeal 𝒪[M]) (θO : MulChar (ZMod (d₀ * p)) 𝒪[M]) (ψ : ZCh
  p n) (η₀ : DChar p (d₀ * p ^ (n + 1))) (hη₀ : η₀ ≠ 1) [NeZero (d₀ * p ^ (n + 1))] (hηa : ∀ (z :
  ZMod (d₀ * p ^ (n + 1))) (hz : z.val.Coprime p), η₀ z = ιM j (θO (z.val : ZMod (d₀ * p))) * (ψ
  (diamondProj hp2 n (unitOfCoprime z.val (hz.pow_right (n + 1)))) : Cp p)) : evL j n ψ
  (stickelbergerLevel hp2 hpO θO (coprime_one_add_mul_prime d₀ p) n) = (1 - ((1 + d₀ * p : ℕ) : Cp
  p) * η₀ (1 + d₀ * p : ℕ)) * η₀.generalizedBernoulli 1 := by
  let c : ℕ := 1 + d₀ * p; let hc := coprime_one_add_mul_prime d₀ p; let P := p ^ (n + 1); let N :=
   d₀ * P; have hN := NeZero.ne N; have hcN : Coprime c N := Coprime.mul_right
   (by rw [Nat.coprime_comm]; simp [c, mul_comm d₀ p]) (hc.pow_right (n + 1)); have hηc : η₀ c ≠ 0
   := (by rw [← coe_unitOfCoprime c hcN]; exact (η₀.toUnitHom _).ne_zero); apply mul_left_cancel₀
   (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN) : (2 : Cp p) * N ≠ 0); rw
   [stickelbergerLevel_def, map_sum, mul_sum]; let dP := diamondProj hp2 n; let mU := mulUnitModPow
   (d := d₀) hc n; let pN := dvd_pow_self p (Nat.succ_ne_zero n); let W (z : ZMod N) : Cp p := (((c
   * z.val) % N : ℕ) : Cp p) - (c : Cp p) * z.val + (N : Cp p) * ((c : Cp p) - 1) / 2; have htm (z :
   {z : ZMod N // z.val.Coprime p}) : (2 : Cp p) * N * evL j n ψ (MonoidAlgebra.single (dP (mU z.1
   z.2)) (θO ((c * z.1.val : ℕ) : ZMod (d₀ * p)) * regBernoulliWeight 𝒪[M]
   (isUnit_two_of_mem_maximalIdeal hp2 hpO) N c z.1)) = 2 * η₀ c * (η₀ z.1 * W z.1) := (by
  rw [evalLevelRingHom_single, map_mul, map_mul]; let cz := c * z.1.val; let wt := ιM j (θO (cz :
   ZMod (d₀ * p))) * (ψ (dP (mU z.1 z.2)) : Cp p); have hcz : η₀ c * η₀ z.1 = wt := (by
  have hcm : ((c * z.1 : ZMod N).val).Coprime p := (by
  rw [show (c * z.1 : ZMod N).val = cz % N from by
    rw [← ZMod.val_natCast, Nat.cast_mul, natCast_zmod_val], Nat.Coprime, Nat.gcd_comm,
    Nat.gcd_rec, Nat.mod_mod_of_dvd cz (dvd_mul_of_dvd_right pN d₀), ← Nat.gcd_rec, Nat.gcd_comm];
    exact hc.mul_left z.2); rw [← map_mul, hηa (c * z.1) hcm]; have hcast {K : ℕ} (hKN : K ∣ N) :
   ((c * z.1 : ZMod N).val : ZMod K) = (cz : ℕ) := (by
  have h1 := ZMod.castHom_apply (h := hKN) (R := ZMod K) (c * z.1); rw [cast_eq_val] at h1; rw [←
   h1, map_mul, map_natCast, Nat.cast_mul, ZMod.castHom_apply, cast_eq_val]); rw [hcast
   (mul_dvd_mul_left d₀ pN), show unitOfCoprime (c * z.1 : ZMod N).val (hcm.pow_right (n + 1)) = mU
   z.1 z.2 from Units.ext (by rw [coe_unitOfCoprime, coe_mulUnitModPow, hcast (dvd_mul_left P d₀),
   Nat.cast_mul])]); have h2w := congrArg (ιM j) (two_mul_regBernoulliWeight
   (isUnit_two_of_mem_maximalIdeal hp2 hpO) N c z.1); simp only [map_mul, map_add, map_neg, map_sub,
   map_one, map_ofNat, map_natCast] at h2w; have hd : (N : Cp p) * ((cz / N : ℕ) : Cp p) + ((cz % N
   : ℕ) : Cp p) = (c : Cp p) * z.1.val := (by exact_mod_cast Nat.div_add_mod cz N); rw [mul_assoc (2
   : Cp p) (η₀ c), ← mul_assoc (η₀ c), hcz]; change (2 : Cp p) * N * (ιM j _ * ιM j _ * _) = _;
   dsimp only [W]; linear_combination (N : Cp p) * wt * h2w - 2 * wt * hd)
  rw [sum_congr rfl fun z _ ↦ htm z, ← mul_sum, ← sum_subtype (univ.filter fun z : ZMod N ↦
    z.val.Coprime p) (fun _ ↦ by simp) (fun z ↦ η₀ z * W z), sum_subset (filter_subset _ _)
    (fun z _ hnz ↦ by
      rw [show η₀ z = 0 from MulChar.map_nonunit _ fun hu ↦ hnz (mem_filter.mpr ⟨mem_univ _,
       ((isUnit_iff_coprime z.val N).mp (by rwa [natCast_zmod_val])).coprime_dvd_right
       (dvd_mul_of_dvd_right pN d₀)⟩), zero_mul]), sum_reg_linear_eq_generalizedBernoulli hcN hη₀];
       field_simp [hηc]; ring
end LocalM
private theorem tot_pp {a} (ha : 0 < a) (n) : (p ^ (n + a)).totient = (p ^ a).totient * p ^ n := by
  rw [totient_prime_pow hp.out (by omega), totient_prime_pow hp.out ha,
    show n + a - 1 = (a - 1) + n from by omega, pow_add]; ring
private theorem pvRClC (d : ℕ) (hd : d ≠ 0) (hpd : ¬ p ∣ d) : ∃ C : ℕ, ∀ (n : ℕ) (Kn : Type) [Field
  Kn] [NumberField Kn] [IsCyclotomicExtension {d * (if p = 2 then 4 else p) * p ^ n} ℚ Kn]
  [IsCMField Kn], padicValNat p (relativeClassNumber Kn) ≤ C * n + C := by
  have : NeZero d := ⟨hd⟩; let a : ℕ := if p = 2 then 2 else 1; have : NeZero (d * p ^ a) := neZ_mp;
   let m : ℕ := Fintype.card (ZMod (d * p ^ a))ˣ; have : NeZero m := ⟨Fintype.card_ne_zero⟩; let M :
   Type := CyclotomicField m ℚ_[p]; have : IsCyclotomicExtension {m} ℚ_[p] M :=
   CyclotomicField.isCyclotomicExtension m ℚ_[p]; have : Module.Finite ℚ_[p] M :=
   IsCyclotomicExtension.finiteDimensional {m} ℚ_[p] M; let _ : NormedField M :=
   algebraicExtensionNormedField ℚ_[p] M; let _ : ValuativeRel M := algebraicExtensionValuativeRel
   ℚ_[p] M; have : ValuativeExtension ℚ_[p] M := algebraicExtension_valuativeExtension ℚ_[p] M; have
   : IsValuativeTopology M := algebraicExtension_isValuativeTopology ℚ_[p] M; have : CompleteSpace M
   := algebraicExtensionNormedField_completeSpace ℚ_[p] M; have : IsNonarchimedeanLocalField M :=
   finiteExtension_isNonarchimedeanLocalField ℚ_[p] M; let O := 𝒪[M]; have : IsAdicComplete
   (maximalIdeal O) O := isAdicComplete_maximalIdeal M; let j : M →ₐ[ℚ_[p]] Cp p := IsAlgClosed.lift
  have hpO : (p : O) ∈ maximalIdeal O := (padicAlgCl_mem_maximalIdeal_iff_norm_lt_one p j (p :
   O)).mpr
    (by change ‖ιM j (p : O)‖ < 1; rw [map_natCast, show (p : Cp p) = algebraMap ℚ_[p] (Cp p) (p :
      ℚ_[p]) from by simp, norm_extends, Padic.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  by_cases hp2 : p = 2
  · subst hp2; let dp := dyadicDiamondProj; let dp1 := dyadicDiamondProj_neg_one; let Q (n : ℕ) := 2
     ^ (n + 2); let hpa2 (n : ℕ) := pow_dvd_pow 2 (le_add_left 2 n); have hm : m = Fintype.card
     (ZMod (d * 2 ^ 2))ˣ := (by simp [m, a]); have : IsCyclotomicExtension
     {Fintype.card (ZMod (d * 2 ^ 2))ˣ} ℚ_[2] M := hm ▸ ‹_›; have hk2 (n : ℕ) (u : (ZMod (Q n))ˣ)
     (h4 : uMap (hpa2 n) u = 1) (hd : dp n u = 1) : u = 1 := (by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ker_dyadicDiamondProj n ▸ mem_ker.mpr hd)
  exact (Int.even_or_odd k).elim (fun ⟨r, hr⟩ ↦ by rw [← hk, hr, ← two_mul, zpow_mul]; norm_num)
    (fun ⟨r, hr⟩ ↦ False.elim (by
  have hm1 : u = -1 := (by rw [← hk, hr, zpow_add, zpow_mul]; norm_num); rw [hm1, uMap_neg1] at h4;
   have hv := congrArg (fun x : (ZMod (2 ^ 2))ˣ ↦ (x : ZMod (2 ^ 2)).val) h4; have : Fact (1 < 2 ^
   2) := ⟨by norm_num⟩; rw [Units.val_neg, val_one, ZMod.val_one] at hv; norm_num at hv)))
    obtain ⟨C, hC⟩ := pvRClP (p := 2) d 2 hpd (by norm_num) dp dp1 hk2 (tot_pp (by norm_num)) fun θ
     hθo ↦ by
      have : NeZero θ.conductor := ⟨θ.conductor_ne_zero⟩; generalize hd₀e : ordCompl[2] θ.conductor
       = d₀; have hd₀n' := hd₀e ▸ (ordCompl_pos 2 θ.conductor_ne_zero).ne'; have : NeZero d₀ :=
       ⟨hd₀n'⟩; have : NeZero (4 * d₀) := ⟨mul_ne_zero (by norm_num) hd₀n'⟩; obtain ⟨hd₀d, θ₀, θO,
       hd₀n, hθe, hθ₀o, hθ₀c, hθO, hθOo⟩ := redCL j d 2 d₀ (4 * d₀) hpd θ hθo hd₀e.symm (by ring);
       have hd₀o : Odd d₀ := Nat.odd_iff.mpr (by omega); let c2 (n : ℕ) := cCh (hpa2 n) (dp n) θ₀;
       have hOd (n : ℕ) (ψ : ZCh 2 n) := (cCh_odd (hpa2 n) (dp n) θ₀ ψ (dp1 n)).mpr hθ₀o; have hηa
       (n : ℕ) (ψ : ZCh 2 n) (k j0 : ℕ) (_ : k < 2 ^ (n + 1)) (_ : j0 < d₀) : c2 n ψ (((2 * k + 1) +
       j0 * Q n : ℕ) : ZMod (d₀ * Q n)) = ιM j (θO (((2 * k + 1) + j0 * Q n : ℕ) : ZMod (4 * d₀))) *
       (ψ (dp n (dyadicOddIndexUnit n k)) : Cp 2) := (by
  have hbc : Coprime ((2 * k + 1) + j0 * Q n) 2 := Nat.coprime_two_right.mpr
   ⟨k + j0 * 2 ^ (n + 1), by dsimp only [Q]; ring⟩; rw [cCh_nat_lift j
   (by ring : d₀ * 2 ^ 2 = 4 * d₀) (dp n) hθO ψ _ hbc, show unitOfCoprime ((2 * k + 1) + j0 * Q n)
   (hbc.pow_right (n + 2)) = dyadicOddIndexUnit n k from Units.ext
   (by rw [coe_unitOfCoprime, coe_dyadicOddIndexUnit]; simp [Q])])
      have hrd (n : ℕ) [NeZero (d * Q n)] [NeZero (d₀ * Q n)] (ψ : ZCh 2 n) (hψ : ψ ≠ 1) := cChRB
       (by norm_num) hd₀d hd₀n (dp n) (dp1 n) (hk2 n) (tot_pp (by norm_num) n) hθe hθ₀o
       (by rw [hθ₀c, hd₀e]) ψ hψ; by_cases hd1 : d₀ = 1
      · subst hd1; refine ⟨0, 0, fun n ↦ ?_⟩; dsimp only; have : NeZero (d * Q n) := neZ_mp; have :
         NeZero (1 * Q n) := neZ_mp; rw [zero_mul, add_zero, pow_zero, ← finprod_one (α :=
         {ψ : ZCh 2 n // ψ ≠ 1})]; exact finprod_zmod_le (p := 2) (n := n) (fun _ ↦ zero_le_one)
         (fun ψ ↦ by
          rw [(hrd n ψ.1 ψ.2).1]; exact nbDyGe j hpO n ψ.1 θO hθOo _ (hOd n ψ.1)
           (fun k hk ↦ by simpa using hηa n ψ.1 k 0 hk one_pos))
      · have hθd : dyadicCharOddPart d₀ hd₀o θO ≠ 1 := fun h1 ↦ hd1 (d0_eq1 j hd₀n
         (by rw [hθ₀c, hd₀e]) (by ring) hθO (fun k hk4 hkc ↦ (by rw [dyadicChar_natCast_eq_mul d₀
         hd₀o θO k, h1, MulChar.one_apply ((isUnit_iff_coprime k d₀).mpr hkc), show (k : ZMod 4) = 1
         from hk4, map_one, mul_one]))); let F := dyadicUnregStickelbergerSeries O hpO d₀ hd₀o θO
         hθOo hθd; obtain ⟨C1, hC1⟩ := exists_prod_norm_evalLevelRingHom_levelCoordinate_ge 2 j hpO
         F (muInvariant_dyadicUnregStickelbergerSeries O hpO d₀ hd₀o θO hθOo hθd); refine
         ⟨F.lambdaInvariant, C1, fun n ↦ ?_⟩; dsimp only; have : NeZero (d * Q n) := neZ_mp; have :
         NeZero (d₀ * Q n) := neZ_mp; have hev (ψ : ZCh 2 n) (hψ : ψ ≠ 1) := (congrArg (evL j n ψ)
         (levelCoordinate_dyadicUnregStickelbergerSeries O hpO d₀ hd₀o θO hθOo hθd n)).trans ((evDyL
         j hpO n ψ d₀ hd₀o θO hθOo hθd _ (hOd n ψ) (hηa n ψ)).trans (congrArg ((1 / 2 : Cp 2) * ·)
         (hrd n ψ hψ).1.symm)); refine (hC1 n (fun ψ hψ ↦ by
          rw [hev ψ hψ]; exact mul_ne_zero (by norm_num) ((hrd n ψ hψ).1 ▸ (hrd n ψ hψ).2))).trans
          (finprod_zmod_le (fun _ ↦ norm_nonneg _) (fun ψ ↦ le_of_eq
           (by rw [hev ψ.1 ψ.2, neg_mul, norm_neg])))
    exact ⟨C, fun n Kn _ _ h _ ↦ @hC n Kn _ _
     ((show d * (if (2 : ℕ) = 2 then 4 else 2) * 2 ^ n = d * 2 ^ (n + 2) from by simp; ring) ▸ h) _⟩
  · let dP := diamondProj hp2; let dP1 := diamondProj_neg_one hp2; let Q (n : ℕ) := p ^ (n + 1); let
     hpa1 (n : ℕ) := pow_dvd_pow p (le_add_left 1 n); let c1 (n : ℕ) {d' : ℕ} := cCh (d := d') (hpa1
     n) (dP n); have hm : m = Fintype.card (ZMod (d * p ^ 1))ˣ := (by simp [m, a, hp2]); have :
     IsCyclotomicExtension {Fintype.card (ZMod (d * p ^ 1))ˣ} ℚ_[p] M := hm ▸ ‹_›; have hp2' : 2 < p
     ^ 1 := (by rw [pow_one]; have := hp.out.two_le; omega)
    have hkp (n : ℕ) (u : (ZMod (Q n))ˣ) (hp1 : uMap (hpa1 n) u = 1) (hd : dP n u = 1) : u = 1 :=
      (zmodPowUnitsEquivProd hp2 n).injective ((Prod.ext (by
  rw [zmodPowUnitsEquivProd_apply_fst, show uMap (dvd_pow_self p (Nat.succ_ne_zero n)) u =
    uMap (by rw [pow_one]) (uMap (hpa1 n) u) from by rw [← comp_apply, uMap_comp], hp1,
    map_one]; rfl) hd).trans (map_one _).symm)
    obtain ⟨C, hC⟩ := pvRClP d 1 hpd hp2' dP dP1 hkp (tot_pp one_pos) fun θ hθo ↦ by
      have : NeZero θ.conductor := ⟨θ.conductor_ne_zero⟩; generalize hd₀e : ordCompl[p] θ.conductor
       = d₀; have hd₀n' := hd₀e ▸ (ordCompl_pos p θ.conductor_ne_zero).ne'; have : NeZero d₀ :=
       ⟨hd₀n'⟩; have : NeZero (d₀ * p) := ⟨mul_ne_zero hd₀n' hp.out.ne_zero⟩; obtain ⟨hd₀d, θ₀, θO,
       hd₀n, hθe, hθ₀o, hθ₀c, hθO, hθOo⟩ := redCL j d 1 d₀ (d₀ * p) hpd θ hθo hd₀e.symm
       (by rw [pow_one]); have hdc := (hp.out.coprime_iff_not_dvd.mpr hd₀n).symm; let F :=
       stickelbergerSeries hp2 hpO θO (coprime_one_add_mul_prime d₀ p); have hμ : F.muInvariant = 0
       := (by
  by_cases hd1 : d₀ = 1
  · subst hd1; exact muInvariant_stickelbergerSeries_conductor_prime_one_add_mul hp2 hpO hθOo
  · refine muInvariant_stickelbergerSeries_one_add_mul_prime_eq_zero hp2 hdc hpO hθOo fun h1 ↦ hd1
     (d0_eq1 j hd₀n (by rw [hθ₀c, hd₀e]) (by rw [pow_one]) hθO fun k hkp hkc ↦ ?_); have hk1 : (k :
     ZMod p) = 1 :=
     (by simpa using congrArg (ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p)) hkp); rw
     [mulChar_natCast_eq_charModD_mul_charModP hdc θO k, h1, hk1, MulChar.one_apply
     ((isUnit_iff_coprime k d₀).mpr hkc), map_one, mul_one])
      obtain ⟨C1, hC1⟩ := exists_prod_norm_evalLevelRingHom_levelCoordinate_ge p j hpO F hμ; have
       hrd (n : ℕ) [NeZero (d * Q n)] [NeZero (d₀ * Q n)] (ψ : ZCh p n) (hψ : ψ ≠ 1) := cChRB hp2'
       hd₀d hd₀n (dP n) (dP1 n) (hkp n) (tot_pp one_pos n) hθe hθ₀o (by rw [hθ₀c, hd₀e]) ψ hψ; let c
       : ℕ := 1 + d₀ * p; let u (n : ℕ) (ψ : ZCh p n) := 1 - (c : Cp p) * c1 n θ₀ ψ c; have hηe (n :
       ℕ) [NeZero (d * Q n)] [NeZero (d₀ * Q n)] (ψ : ZCh p n) (hψ : ψ ≠ 1) : evL j n ψ
       (TauCeti.Iwasawa.levelCoordinate hpO n F) = u n ψ * pB (c1 n θ ψ) ∧ ‖u n ψ‖ ≤ 1 ∧ u n ψ ≠ 0
       := (by
  let η₀ := c1 n θ₀ ψ; let k := Fintype.card (ZMod (d₀ * Q n))ˣ; have hηo := (cCh_odd (hpa1 n) (dP
   n) θ₀ ψ (dP1 n)).mpr hθ₀o; have hev := evStL j d₀ n hp2 hpO θO ψ η₀ (ne1_odd hηo) (fun z hz ↦ by
    simpa only [natCast_zmod_val] using cCh_nat_lift j (by rw [pow_one]) (dP n) hθO ψ z.val hz)
  have hcc : Coprime c (d₀ * Q n) := Coprime.mul_right
   (by rw [Nat.coprime_comm]; simp [c, mul_comm d₀ p]) ((coprime_one_add_mul_prime d₀ p).pow_right
   (n + 1)); have hle1 : ‖u n ψ‖ ≤ 1 := (by
  dsimp only [u]; rw [sub_eq_add_neg]; exact (isNonarchimedean p _ _).trans (max_le (by simp) (by
  rw [norm_neg, norm_mul, norm_dirichletChar_unit_eq_one hcc η₀, mul_one]; exact norm_nat_le1 _)))
  have hne0 : u n ψ ≠ 0 := (fun h0 ↦ by
    have hp1 := congrArg (· ^ k) (sub_eq_zero.mp h0).symm
    rw [mul_pow, show (η₀ c) ^ k = 1 from by rw [← coe_unitOfCoprime c hcc, ← map_pow,
      ← val_pow_eq_pow_val, pow_card_eq_one, val_one, map_one], mul_one, one_pow] at hp1
    have hg2 : 1 < c :=
     (by have := pos_of_ne_zero hd₀n'; have := hp.out.two_le; dsimp [c]; nlinarith); exact
     (one_lt_pow₀ hg2 (Fintype.card_pos (α := (ZMod (d₀ * Q n))ˣ)).ne').ne' (by exact_mod_cast hp1))
  exact ⟨by dsimp only [u, c, η₀]; rw [levelCoordinate_stickelbergerSeries, hev, (hrd n ψ hψ).1],
    hle1, hne0⟩)
      have h2n : ‖-(1 / 2 : Cp p)‖ = 1 := (by rw [norm_neg, one_div, norm_inv, show (2 : Cp p) = ((2
       : ℕ) : Cp p) from by norm_num, norm_natCast_padicAlgCl p two_ne_zero, padicValNat_def,
       multiplicity_eq_zero_of_not_dvd fun h ↦ hp2 ((prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
       h), pow_zero, inv_one]); refine ⟨F.lambdaInvariant, C1, fun n ↦ ?_⟩; dsimp only; have :
       NeZero (d * Q n) := neZ_mp; have : NeZero (d₀ * Q n) := neZ_mp; refine (hC1 n (fun ψ hψ ↦ by
        obtain ⟨hev, _, hne⟩ := hηe n ψ hψ; rw [hev]; exact mul_ne_zero hne ((hrd n ψ hψ).1 ▸ (hrd n
         ψ hψ).2))).trans
        (finprod_zmod_le (fun _ ↦ norm_nonneg _) (fun ψ ↦ by
          obtain ⟨hev, hle, _⟩ := hηe n ψ.1 ψ.2; rw [hev, norm_mul, norm_mul, h2n, one_mul]; exact
           mul_le_of_le_one_left (norm_nonneg _) hle))
    exact ⟨C, fun n Kn _ _ hcyc _ ↦ @hC n Kn _ _ ((show d * (if p = 2 then 4 else p) * p ^ n =
      d * Q n from by dsimp only [Q]; simp only [hp2, ↓reduceIte]; ring) ▸ hcyc) _⟩
private abbrev Tor (p : ℕ) (E : Type*) [Field E] := {c : ClassGroup (𝓞 E) // c ^ p = 1}
private theorem pvCyc (d) (hd : d ≠ 0) (hpd : ¬ p ∣ d) : ∃ C, ∀ n, padicValNat p (classNumber
  (cyclotomicZpLayer p (CyclotomicField (d * (if p = 2 then 4 else p)) ℚ) n)) ≤ C * n + C := by
  let q₀ : ℕ := if p = 2 then 4 else p; have hq2 : 2 < q₀ :=
   (by have := hp.out.two_le; dsimp only [q₀]; split_ifs <;> omega); have hqn : q₀ ≠ 0 :=
   (by omega); let L : Type := CyclotomicField (d * q₀) ℚ; let cL n := zpLayer p L
   (cyclotomicZpExtension p L) n; obtain ⟨C₀, hC₀⟩ := pvRClC (p := p) d hd hpd; have htor (n : ℕ) :
   padicValNat p (Nat.card (Tor p (cL n))) ≤ (2 * C₀ + 1) * n + (2 * C₀ + 1) := (by
  let Nn := d * q₀ * p ^ n; let Kn : Type := CyclotomicField Nn ℚ; have : NeZero Nn := ⟨mul_ne_zero
   (mul_ne_zero hd hqn) (pow_ne_zero n hp.out.ne_zero)⟩; have : IsCyclotomicExtension {Nn} ℚ Kn :=
   CyclotomicField.isCyclotomicExtension _ ℚ; have hg2 : 2 < Nn := (by
  have := le_mul_of_pos_left q₀ (pos_of_ne_zero hd); have := Nat.le_mul_of_pos_right (d * q₀)
   (pow_pos hp.out.pos n); omega); have : IsCMField Kn := IsCyclotomicExtension.Rat.isCMField Kn ⟨_,
   Set.mem_singleton _, hg2⟩; let e := (cyclotomicZpLayerCyclotomicFieldEquiv p hd hpd (hfZp p)
   n).toRingEquiv.classGroupEquiv; rw [card_congr
   (Equiv.subtypeEquiv e.toEquiv fun _ ↦ by simp [← map_pow] : Tor p (cL n) ≃ Tor p Kn)]; by_cases
   hp2 : p = 2
  · subst hp2; exact (padicValNat_card_two_torsion_le_of_isCMField Kn).trans
     (by have := hC₀ n Kn; nlinarith)
  · have hζ : IsPrimitiveRoot ((IsCyclotomicExtension.zeta Nn ℚ Kn) ^ (d * p ^ n)) p := (by
  have hs : IsPrimitiveRoot (IsCyclotomicExtension.zeta Nn ℚ Kn) (p * (d * p ^ n)) :=
   (show Nn = p * (d * p ^ n) from by dsimp only [Nn, q₀]; simp only [hp2, ↓reduceIte]; ring) ▸
   IsCyclotomicExtension.zeta_spec _ ℚ Kn; have hne := mul_ne_zero hd (pow_ne_zero n
   hp.out.ne_zero); simpa [Nat.mul_div_cancel _ (pos_of_ne_zero hne)] using hs.pow_of_dvd hne
   (dvd_mul_left _ p))
    exact (padicValNat_card_p_torsion_le_of_isCMField_of_zeta p hp2 Kn _ hζ).trans
     (by have := hC₀ n Kn; nlinarith)); obtain ⟨lam, nu, n₀, hlin⟩ :=
   cyclotomic_mu_zero_of_subexponential_p_torsion p (hfZp p) htor; obtain ⟨B, hB⟩ := lin_of_ge hlin;
   exact ⟨max lam B, fun n ↦ (hB n).trans (Nat.add_le_add (mul_le_mul_right n (le_max_left _ _))
   (le_max_right _ _))⟩
end FW
/-- Ferrero–Washington (1979; Washington Thm. 7.15): $v_p(h(K_{n, p})) = \lambda n + \nu$. -/
theorem exists_padicValNat_classNumber_cyclotomicZpLayer_linear_of_abelian (p : ℕ) [hp : Fact
  p.Prime] {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [IsMulCommutative Gal(K/ℚ)] : ∃ (lam
  : ℕ) (nu : ℤ) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → (padicValNat p (classNumber (cyclotomicZpLayer p K n)) :
  ℤ) = (lam : ℤ) * (n : ℤ) + nu := by
  let jK : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift; let K0 : Type := ↥jK.fieldRange; let eK :
   K ≃ₐ[ℚ] K0 := jK.equivFieldRange; have : FiniteDimensional ℚ K0 := Module.Finite.equiv
   eK.toLinearEquiv; have : NumberField K0 := ⟨⟩; have : IsGalois ℚ K0 := IsGalois.of_algEquiv eK
  have : IsMulCommutative Gal(K0/ℚ) := ⟨⟨fun a b ↦ by
    let c := eK.autCongr; simpa using congrArg c (IsMulCommutative.is_comm.comm (c.symm a) (c.symm
     b))⟩⟩; have : IsAbelianGalois ℚ K0 := ⟨⟩; let fc : ℕ := Ideal.absNorm (abelianConductor ℚ
   K0).finitePart; have hfn := Ideal.absNorm_eq_zero_iff.not.mpr (abelianConductor ℚ
   K0).finitePart_ne_bot; let d : ℕ := ordCompl[p] fc; let r : ℕ := fc.factorization p; let q₀ : ℕ
   := if p = 2 then 4 else p; have hdn := (ordCompl_pos p hfn).ne'; have hpd := not_dvd_ordCompl
   hp.out hfn; have hqn : q₀ ≠ 0 := (by by_cases hp2 : p = 2 <;> simp [q₀, hp2, hp.out.ne_zero]);
   have : NeZero (d * q₀ * p ^ r) := ⟨mul_ne_zero (mul_ne_zero hdn hqn) (pow_ne_zero r
   hp.out.ne_zero)⟩; let ι₀ : K0 →ₐ[ℚ] CyclotomicField (d * q₀ * p ^ r) ℚ :=
    ((nonempty_algHom_cyclotomicField_iff K0 (d * q₀ * p ^ r)).mpr (by
  change fc ∣ d * q₀ * p ^ r; rw [← Nat.ordProj_mul_ordCompl_eq_self fc p]; exact
   ⟨q₀, by dsimp only [d, r]; ring⟩)).some
  let L : Type := CyclotomicField (d * q₀) ℚ; let cL := cyclotomicZpLayer p L; let zL := zpLayer p L
   (cyclotomicZpExtension p L) r; let f : K0 →ₐ[ℚ] cL r := (cyclotomicZpLayerCyclotomicFieldEquiv p
   hdn hpd (hfZp p) r).symm.toAlgHom.comp ι₀; let _ : Algebra K0 (cL r) := f.toRingHom.toAlgebra;
   have : IsScalarTower ℚ K0 (cL r) := IsScalarTower.of_algebraMap_eq fun q ↦ (f.commutes q).symm;
   have : Module.Finite K0 (cL r) := of_restrictScalars_finite ℚ _ _; let deg := finrank K0 (cL r);
   have hdp : 0 < deg := Module.finrank_pos; obtain ⟨C₁, hC₁⟩ := pvCyc (p := p) d hdn hpd; let C₂ :=
   C₁ + C₁ * r + padicValNat p deg; refine cyclotomic_mu_zero_of_subexponential_p_torsion p (hfZp p)
   (C := C₂) fun n ↦ ?_; let Kn := cyclotomicZpLayer p K n; have hce := RingEquiv.classNumber_eq
   (ringEquivCyclotomicZpLayer p eK.toRingEquiv (hfZp p) (hfZp p) n); have htd : Nat.card (Tor p Kn)
   ∣ classNumber Kn := (by
  let H : Subgroup (ClassGroup (𝓞 Kn)) := ⟨⟨⟨{c | c ^ p = 1}, fun ha hb ↦ by
    change (_ * _) ^ p = 1; rw [mul_pow, ha, hb, mul_one]⟩, one_pow p⟩, fun ha ↦ by
    change _⁻¹ ^ p = 1; rw [inv_pow, ha, inv_one]⟩
  simpa [Tor, classNumber, Nat.card_eq_fintype_card, H] using Subgroup.card_subgroup_dvd_card H)
  have hds : classNumber (cyclotomicZpLayer p K0 n) ∣ classNumber (cL (r + n)) * deg := (by
  let f' : K0 →ₐ[ℚ] zL := f; have hd1 := (nonempty_algHom_cyclotomicZpLayer_of_algHom p f' (hfZp p)
   (hfZp p (K := zL)) n).choose_spec.2; rwa [RingEquiv.classNumber_eq (cyclotomicZpLayerShiftEquiv p
   (hfZp p) r (hfZp p (K := zL)) n).toRingEquiv] at hd1); have hdt := htd.trans (hce.symm ▸ hds);
   have htp : 0 < Nat.card (Tor p Kn) := @Nat.card_pos _ ⟨⟨1, one_pow p⟩⟩ inferInstance; have hvl :
   padicValNat p (Nat.card (Tor p Kn)) ≤ padicValNat p (classNumber (cL (r + n))) + padicValNat p
   deg := (by
  simp only [padicValNat_def, ← Nat.factorization_def _ hp.out]; rw [← Finsupp.add_apply, ←
   Nat.factorization_mul (classNumber_pos _).ne' hdp.ne']; exact (Nat.factorization_le_iff_dvd
   htp.ne' (mul_ne_zero (classNumber_pos _).ne' hdp.ne')).mpr hdt p); have hCn := mul_le_mul_right n
   (show C₁ ≤ C₂ by dsimp only [C₂]; omega); exact (hvl.trans (Nat.add_le_add_right (hC₁ (r + n))
   _)).trans (by dsimp only [C₂] at hCn ⊢; rw [mul_add]; omega)
/-- Ferrero–Washington $\mu = 0$ (1979; Washington Thm. 7.15) for abelian $K / \mathbb{Q}$. -/
theorem cyclotomic_muInvariant_eq_zero_of_abelian (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
  [NumberField K] [IsGalois ℚ K] [IsMulCommutative Gal(K/ℚ)] : cyclotomicMuInvariant p K = 0 :=
  mu0Lin p (exists_padicValNat_classNumber_cyclotomicZpLayer_linear_of_abelian p (K :=
  K)).choose_spec.choose_spec.choose_spec
/-- Linear $p$-class bound for abelian $K/\mathbb{Q}$: $v_p(h(K_{n, p})) \le \lambda n + \nu$. -/
theorem exists_padicValNat_classNumber_cyclotomicZpLayer_le_linear_of_abelian (p : ℕ) [Fact p.Prime]
  {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [IsMulCommutative Gal(K/ℚ)] : ∃ (lam nu : ℕ),
  ∀ n : ℕ, padicValNat p (classNumber (cyclotomicZpLayer p K n)) ≤ lam * n + nu := by
  obtain ⟨lam, _, _, hlin⟩ := exists_padicValNat_classNumber_cyclotomicZpLayer_linear_of_abelian p
   (K := K); exact ⟨lam, lin_of_ge hlin⟩
end FerreroWashingtonTheorem
/-! ### 4. Closed Ground Witnesses and Sharpness Counterexamples -/
section WitnessesAndSharpness
/-- Every cyclotomic field $\mathbb{Q}(\zeta_m)$ satisfies $\mu_p(\mathbb{Q}(\zeta_m)) = 0$. -/
@[simp] theorem cyclotomicMuInvariant_cyclotomicField_eq_zero (p m : ℕ) [Fact p.Prime] [NeZero m] :
  cyclotomicMuInvariant p (CyclotomicField m ℚ) = 0 := by
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension
   m ℚ; have : IsGalois ℚ (CyclotomicField m ℚ) := IsCyclotomicExtension.isGalois {m} ℚ _; let e :=
   IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ) (Polynomial.cyclotomic.irreducible_rat
   (pos_of_ne_zero (NeZero.ne m))); have : IsMulCommutative Gal(CyclotomicField m ℚ / ℚ) := ⟨⟨fun a
   b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩; exact
   cyclotomic_muInvariant_eq_zero_of_abelian p
/-- Closed ground witnesses at $p = 2, 3, 5$ for $\mathbb{Q}$ and $\mathbb{Q}(\zeta_m)$. -/
theorem cyclotomic_ground_witnesses_two_three_five (n : ℕ) : let _ : Fact (Nat.Prime 5) :=
    ⟨Nat.prime_five⟩; (¬ 2 ∣ classNumber (cyclotomicZpLayer 2 ℚ n) ∧ cyclotomicMuInvariant 2 ℚ = 0 ∧
    cyclotomicLambdaInvariant 2 ℚ = 0 ∧ cyclotomicMuInvariant 2 (CyclotomicField 4 ℚ) = 0 ∧
    cyclotomicMuInvariant 2 (CyclotomicField 8 ℚ) = 0) ∧ (¬ 3 ∣ classNumber (cyclotomicZpLayer 3 ℚ
    n) ∧ cyclotomicMuInvariant 3 ℚ = 0 ∧ cyclotomicLambdaInvariant 3 ℚ = 0 ∧ cyclotomicMuInvariant 3
    (CyclotomicField 4 ℚ) = 0 ∧ cyclotomicMuInvariant 3 (CyclotomicField 3 ℚ) = 0) ∧ (¬ 5 ∣
    classNumber (cyclotomicZpLayer 5 ℚ n) ∧ cyclotomicMuInvariant 5 ℚ = 0 ∧
    cyclotomicLambdaInvariant 5 ℚ = 0 ∧ cyclotomicMuInvariant 5 (CyclotomicField 4 ℚ) = 0 ∧
    cyclotomicMuInvariant 5 (CyclotomicField 5 ℚ) = 0) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; simp [not_dvd_classNumber_cyclotomicZpLayer_rat]
/-- Sharpness counterexample: $2 \mid h(\mathbb{Q}(\sqrt{-5}))$ (ramified at $5$). -/
theorem two_dvd_classNumber_adjoinRoot_sqrt_neg_five : 2 ∣ classNumber (AdjoinRoot (Polynomial.X ^ 2
    - Polynomial.C (-5 : ℚ))) := by rw
     [TauCeti.NumberField.classNumber_adjoinRoot_sqrt_neg_five_eq_two]
/-- Sharpness: $\mathrm{Gal}(\mathbb{Q}(\zeta_8)/\mathbb{Q})$ is not cyclic. -/
theorem not_isCyclic_gal_cyclotomicField_eight : ¬ IsCyclic Gal(CyclotomicField 8 ℚ / ℚ) := by
  intro hcyc; have : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
   CyclotomicField.isCyclotomicExtension 8 ℚ; let e : Gal(CyclotomicField 8 ℚ / ℚ) ≃* (ZMod 8)ˣ :=
   IsCyclotomicExtension.autEquivPow _ (Polynomial.cyclotomic.irreducible_rat (by norm_num)); obtain
   ⟨g, hg⟩ := (isCyclic_of_surjective e.toMonoidHom e.surjective).exists_generator; have hg2 : g ^ 2
   = 1 := Units.ext (by
  rw [val_pow_eq_pow_val, val_one]; obtain ⟨k, hk⟩ := Nat.coprime_two_right.mp (((isUnit_iff_coprime
   _ 8).mp (by rw [natCast_zmod_val]; exact g.isUnit)).coprime_dvd_right (by norm_num : 2 ∣ 8));
   have h8 : (8 : ZMod 8) = 0 := ZMod.natCast_self 8; obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  rw [← natCast_zmod_val (g : ZMod 8), hk, ← Nat.cast_pow, show (2 * k + 1) ^ 2 = 1 + 4 * (k * (k +
    1)) from by ring, ht, show 1 + 4 * (t + t) = 1 + 8 * t from by ring]; push_cast; simp [h8]);
   have hc : Fintype.card (ZMod 8)ˣ ≤ 2 := (by
  rw [← Nat.card_eq_fintype_card, ← orderOf_eq_card_of_forall_mem_zpowers hg]; exact Nat.le_of_dvd
   (by norm_num) (orderOf_dvd_of_pow_eq_one hg2)); rw [card_units_eq_totient, show (8 : ℕ) = 2 ^ 3
   from by norm_num, totient_prime_pow Nat.prime_two (by norm_num)] at hc; norm_num at hc
end WitnessesAndSharpness
end PaperLib.NumberTheory.Iwasawa.FerreroWashington
