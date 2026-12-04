module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.IdelicPigeonhole
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.ShafarevichSplitting

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Kummer.LocalUnit
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.Kummer.Unramified
import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import TauCeti.RingTheory.Henselian.Basic

/-!
# Homocyclic Rank-Two Realization Helpers for Sonn's Proof

This module provides the auxiliary lemmas for `exists_homocyclic_rankTwo_realization`:

1. **Coprime $H^2$ vanishing and homocyclic group embeddings**:
   `fundamentalClassPushforward_eq_zero_of_coprime` proves automatic vanishing of
   `fundamentalClassPushforward Φ` when `Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p` and `M` has
   exponent dividing `p ^ k`; `homocyclicEmb₁`, `homocyclicEmb₂`, and local Henselian power
   criteria convert non-`p`-th powers in completions into unit coordinates in `ZMod (p ^ k)`.
2. **`S`-idele evaluation**:
   `eval_sIdeles_eq_prod_primesAbove` evaluates any continuous idele-class homomorphism killing
   infinite ideles, places above `S`, and integral units outside `S ∪ T` on an arbitrary `S`-idele.
3. **Two-prime base realization and completion helpers**:
   `exists_base_surjective_hom` builds `Φ₀ = Φ₁ * Φ₂` surjective onto
   `Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))`, and `stabilizer_eq_bot_of_splitCompletely_rat`,
   `coindOfStabilizerBot`, `natPrime_notMem_of_under_ne`, and
   `exists_pow_eq_in_adicCompletion_of_tower_finrank_one` provide the local splitting and
   Frobenius-Kummer transfer tools.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.homocyclicActionOfMulAut`,
  `TauCeti.Algebra.SchacherSonnProof.toMulAut_homocyclicActionOfMulAut`
- `TauCeti.Algebra.SchacherSonnProof.fundamentalClassPushforward_eq_zero_of_coprime`
- `TauCeti.Algebra.SchacherSonnProof.homocyclicEmb₁`,
  `TauCeti.Algebra.SchacherSonnProof.homocyclicEmb₂`,
  `TauCeti.Algebra.SchacherSonnProof.eq_homocyclicEmb₁_mul_homocyclicEmb₂`
- `TauCeti.Algebra.SchacherSonnProof.isUnit_zmod_primePow_iff`,
  `TauCeti.Algebra.SchacherSonnProof.isUnit_add_of_not_isUnit_left`,
  `TauCeti.Algebra.SchacherSonnProof.surjective_of_homocyclicEmb₁_and_isUnit_snd`,
  `TauCeti.Algebra.SchacherSonnProof.isUnit_of_surjective_of_not_isPow_prime`,
  `TauCeti.Algebra.SchacherSonnProof.not_isPow_residue_of_not_isPow_adicCompletion`
- `TauCeti.Algebra.SchacherSonnProof.eval_sIdeles_eq_prod_primesAbove`
- `TauCeti.Algebra.SchacherSonnProof.stabilizer_eq_bot_of_splitCompletely_rat`,
  `TauCeti.Algebra.SchacherSonnProof.coindOfStabilizerBot`,
  `TauCeti.Algebra.SchacherSonnProof.BaseSurjectiveHomWitness`,
  `TauCeti.Algebra.SchacherSonnProof.exists_base_surjective_hom`,
  `TauCeti.Algebra.SchacherSonnProof.natPrime_notMem_of_under_ne`,
  `TauCeti.Algebra.SchacherSonnProof.exists_pow_eq_in_adicCompletion_of_tower_finrank_one`
-/

public section
noncomputable section

open CategoryTheory IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Module NumberField
open scoped NumberField AdeleGaloisAction AdicCompletionExtension Pointwise ValuativeRel

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

section GroupAndCohomologyHelpers

/-- `MulDistribMulAction` induced by a homomorphism `ψ : G →* MulAut M`. -/
@[instance_reducible]
def homocyclicActionOfMulAut {G M : Type*} [Group G] [CommGroup M] (ψ : G →* MulAut M) :
    MulDistribMulAction G M where
  smul g m := ψ g m
  one_smul m := by change ψ 1 m = m; rw [map_one, MulAut.one_apply]
  mul_smul g₁ g₂ m := by change ψ (g₁ * g₂) m = ψ g₁ (ψ g₂ m); rw [map_mul, MulAut.mul_apply]
  smul_mul g m₁ m₂ := map_mul (ψ g) m₁ m₂
  smul_one g := map_one (ψ g)

/-- Recovering `ψ` from `MulDistribMulAction.toMulAut` of `homocyclicActionOfMulAut ψ`. -/
theorem toMulAut_homocyclicActionOfMulAut {G M : Type*} [Group G] [CommGroup M]
    (ψ : G →* MulAut M) :
    @MulDistribMulAction.toMulAut G M _ _ (homocyclicActionOfMulAut ψ) = ψ := by
  ext g m
  rfl

/-- If `Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p` and every element of `M` is killed by `p ^ k`,
then `fundamentalClassPushforward Φ = 0` for every `Φ : EquivariantIdeleClassHom K M`. -/
theorem fundamentalClassPushforward_eq_zero_of_coprime
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {p k : ℕ} (hcop : Nat.Coprime (Nat.card (K ≃ₐ[ℚ] K)) p)
    (hm_pow : ∀ m : M, m ^ (p ^ k) = 1) (Φ : EquivariantIdeleClassHom K M) :
    fundamentalClassPushforward Φ = 0 := by
  let A := Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M
  let x : groupCohomology A 2 := fundamentalClassPushforward Φ
  have hxG : Nat.card (K ≃ₐ[ℚ] K) • x = 0 :=
    groupCohomology.natCard_nsmul_eq_zero x
  have hid : (p ^ k : ℕ) • (𝟙 A : A ⟶ A) = 0 := by
    apply Rep.hom_ext
    ext (a : Additive M)
    change (p ^ k : ℕ) • a = 0
    exact Additive.toMul.injective (by simpa using hm_pow a.toMul)
  have hxP : (p ^ k : ℕ) • x = 0 := by
    let F := groupCohomology.functor ℤ (K ≃ₐ[ℚ] K) 2
    have hidZ : ((p ^ k : ℕ) : ℤ) • (𝟙 A : A ⟶ A) = 0 := by
      rw [natCast_zsmul]; exact hid
    have hmap : F.map (((p ^ k : ℕ) : ℤ) • (𝟙 A : A ⟶ A)) =
        ((p ^ k : ℕ) : ℤ) • F.map (𝟙 A : A ⟶ A) := by
      let C := groupCohomology.cochainsFunctor ℤ (K ≃ₐ[ℚ] K)
      let H := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2
      have hC : C.map (((p ^ k : ℕ) : ℤ) • (𝟙 A : A ⟶ A)) =
          ((p ^ k : ℕ) : ℤ) • C.map (𝟙 A : A ⟶ A) := Functor.map_zsmul C
      have hH : H.map (((p ^ k : ℕ) : ℤ) • C.map (𝟙 A : A ⟶ A)) =
          ((p ^ k : ℕ) : ℤ) • H.map (C.map (𝟙 A : A ⟶ A)) := Functor.map_zsmul H
      change H.map (C.map (((p ^ k : ℕ) : ℤ) • (𝟙 A : A ⟶ A))) =
        ((p ^ k : ℕ) : ℤ) • H.map (C.map (𝟙 A : A ⟶ A))
      rw [hC, hH]
    have h0 : (F.map (((p ^ k : ℕ) : ℤ) • (𝟙 A : A ⟶ A))) x = 0 := by
      rw [hidZ, Functor.map_zero]; rfl
    rw [hmap, F.map_id] at h0
    have h1 : (((p ^ k : ℕ) : ℤ) • (𝟙 (F.obj A) : F.obj A ⟶ F.obj A)) x =
        ((p ^ k : ℕ) : ℤ) • x := rfl
    rwa [h1, natCast_zsmul] at h0
  have hdvdG : addOrderOf x ∣ Nat.card (K ≃ₐ[ℚ] K) := addOrderOf_dvd_of_nsmul_eq_zero hxG
  have hdvdP : addOrderOf x ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hxP
  have hord1 : addOrderOf x = 1 := Nat.eq_one_of_dvd_one <| by
    rw [← (hcop.pow_right k).gcd_eq_one]
    exact Nat.dvd_gcd hdvdG hdvdP
  change x = 0
  rw [← one_smul ℕ x, ← hord1, addOrderOf_nsmul_eq_zero]

/-- First coordinate embedding into `Multiplicative (ZMod N × ZMod N)`. -/
@[expose] def homocyclicEmb₁ (N : ℕ) :
    Multiplicative (ZMod N) →* Multiplicative (ZMod N × ZMod N) where
  toFun a := Multiplicative.ofAdd (a.toAdd, 0)
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp

/-- Second coordinate embedding into `Multiplicative (ZMod N × ZMod N)`. -/
@[expose] def homocyclicEmb₂ (N : ℕ) :
    Multiplicative (ZMod N) →* Multiplicative (ZMod N × ZMod N) where
  toFun a := Multiplicative.ofAdd (0, a.toAdd)
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp

@[simp]
theorem homocyclicEmb₁_apply (N : ℕ) (a : Multiplicative (ZMod N)) :
    homocyclicEmb₁ N a = Multiplicative.ofAdd (a.toAdd, 0) := rfl

@[simp]
theorem homocyclicEmb₂_apply (N : ℕ) (a : Multiplicative (ZMod N)) :
    homocyclicEmb₂ N a = Multiplicative.ofAdd (0, a.toAdd) := rfl

/-- Any element of `Multiplicative (ZMod N × ZMod N)` decomposes as a product of its two
coordinate images. -/
theorem eq_homocyclicEmb₁_mul_homocyclicEmb₂ (N : ℕ)
    (m : Multiplicative (ZMod N × ZMod N)) :
    m = homocyclicEmb₁ N (Multiplicative.ofAdd m.toAdd.1) *
      homocyclicEmb₂ N (Multiplicative.ofAdd m.toAdd.2) := by
  apply Multiplicative.toAdd.injective
  ext <;> simp

/-- In `ZMod (p ^ k)` (`p` prime, `1 ≤ k`), an element `b` is a unit iff `¬ p ∣ b.val`. -/
theorem isUnit_zmod_primePow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (b : ZMod (p ^ k)) :
    IsUnit b ↔ ¬ p ∣ b.val := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hcop_iff : IsUnit b ↔ b.val.Coprime (p ^ k) := by
    have h := ZMod.isUnit_iff_coprime b.val (p ^ k)
    rwa [ZMod.natCast_zmod_val] at h
  rw [hcop_iff]
  constructor
  · intro hcop hdvd
    have hdvd_pow : p ∣ p ^ k := dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd hdvd_pow)
  · intro hndvd
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k

/-- Adding a unit to a non-unit in `ZMod (p ^ k)` (`p` prime, `1 ≤ k`) yields a unit. -/
theorem isUnit_add_of_not_isUnit_left {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {b c : ZMod (p ^ k)} (hb : ¬ IsUnit b) (hc : IsUnit c) :
    IsUnit (b + c) := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [isUnit_zmod_primePow_iff hp hk] at hb hc ⊢
  rw [not_not] at hb
  have hp_dvd : p ∣ p ^ k := dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk)
  intro hsum
  have hval : (b + c).val ≡ b.val + c.val [MOD p ^ k] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have hmod : p ∣ (b.val + c.val) := by
    have hdvd_eq : (b + c).val % p = (b.val + c.val) % p := hval.of_dvd hp_dvd
    rw [Nat.dvd_iff_mod_eq_zero, ← hdvd_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact hsum
  exact hc ((Nat.dvd_add_right hb).mp hmod)

/-- If a homomorphism `f : G →* Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))` covers
`homocyclicEmb₁ (p ^ k)` and attains some element whose second coordinate is a unit in
`ZMod (p ^ k)`, then `f` is surjective. -/
theorem surjective_of_homocyclicEmb₁_and_isUnit_snd
    {G : Type*} [Group G] {p k : ℕ} (hp : p.Prime)
    (f : G →* Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))
    (hf₁ : ∀ a : Multiplicative (ZMod (p ^ k)), ∃ g : G, f g = homocyclicEmb₁ (p ^ k) a)
    {g₀ : G} (hg₀ : IsUnit (f g₀).toAdd.2) :
    Function.Surjective f := by
  intro m
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨u, hu⟩ := hg₀
  let b₂ : ZMod (p ^ k) := m.toAdd.2 * (u⁻¹ : (ZMod (p ^ k))ˣ)
  let c : ℤ := b₂.val
  have hc_mul : (c : ZMod (p ^ k)) * (f g₀).toAdd.2 = m.toAdd.2 := by
    rw [← hu]
    simp [c, b₂, mul_assoc]
  obtain ⟨g₁, hg₁⟩ := hf₁ (Multiplicative.ofAdd (m.toAdd.1 - c • (f g₀).toAdd.1))
  refine ⟨g₁ * g₀ ^ c, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hg₁, homocyclicEmb₁_apply, toAdd_ofAdd]
  ext <;> simp [hc_mul]

/-- If `χ : C →* Multiplicative (ZMod (p ^ k))` is surjective from a finite cyclic group `C`,
`p` is prime, `1 ≤ k`, and `u : C` is not a `p`-th power in `C`, then `(χ u).toAdd` is a unit
in `ZMod (p ^ k)`. -/
theorem isUnit_of_surjective_of_not_isPow_prime
    {C : Type*} [CommGroup C] [IsCyclic C]
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {χ : C →* Multiplicative (ZMod (p ^ k))} (hχ : Function.Surjective χ)
    {u : C} (hu : ∀ y : C, y ^ p ≠ u) :
    IsUnit (χ u).toAdd := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [isUnit_zmod_primePow_iff hp hk]
  intro hdvd
  obtain ⟨d, hd⟩ := hdvd
  have hval : (χ u).toAdd = (p : ZMod (p ^ k)) * (d : ZMod (p ^ k)) := by
    have hnat : ((χ u).toAdd.val : ZMod (p ^ k)) = (χ u).toAdd := ZMod.natCast_zmod_val _
    rw [← hnat, hd, Nat.cast_mul]
  obtain ⟨y, hy⟩ := hχ (Multiplicative.ofAdd (d : ZMod (p ^ k)))
  have hχ_eq : χ u = χ (y ^ p) := by
    apply Multiplicative.toAdd.injective
    rw [map_pow, toAdd_pow, hy, toAdd_ofAdd, nsmul_eq_mul, hval]
  have hker : u * (y ^ p)⁻¹ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hχ_eq, mul_inv_cancel]
  obtain ⟨g, hg_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic C)
  have hmem_g : u * (y ^ p)⁻¹ ∈ Subgroup.zpowers g := hg_gen ▸ Subgroup.mem_top _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem_g
  have hpow_z : (χ g) ^ z = 1 := by
    rw [← map_zpow, hz]
    exact hker
  have hord_eq : orderOf (χ g) = p ^ k := by
    have hsurj_g : Subgroup.zpowers (χ g) = ⊤ := by
      rw [eq_top_iff]
      intro m _
      obtain ⟨c, rfl⟩ := hχ m
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen ▸ Subgroup.mem_top c)
      rw [← ht, map_zpow]
      exact Subgroup.zpow_mem (Subgroup.zpowers (χ g)) (Subgroup.mem_zpowers (χ g)) t
    rw [← Nat.card_zpowers, hsurj_g, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hdvd_z : ((p ^ k : ℕ) : ℤ) ∣ z := by
    rw [← hord_eq]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hpow_z
  have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk)
  obtain ⟨q, hq⟩ := hp_dvd_pk.trans hdvd_z
  have hup : ((g ^ q) * y) ^ p = u := by
    rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm q (p : ℤ), ← hq, hz, mul_assoc,
      inv_mul_cancel, mul_one]
  exact hu ((g ^ q) * y) hup

/-- If `u : (w.adicCompletionIntegers K)ˣ` is not a `p`-th power in `w.adicCompletion K` and
`(p : 𝓞 K) ∉ w.asIdeal`, then its residue in `𝓀[w.adicCompletion K]ˣ` is not a `p`-th power. -/
theorem not_isPow_residue_of_not_isPow_adicCompletion
    {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp_not : (p : 𝓞 K) ∉ w.asIdeal) (u : (w.adicCompletionIntegers K)ˣ)
    (hu : ∀ b : w.adicCompletion K, b ^ p ≠ (u : w.adicCompletion K)) :
    ∀ y : 𝓀[w.adicCompletion K]ˣ, y ^ p ≠ adicCompletionIntegersUnitsToResidueUnits w u := by
  intro y hy
  let u₀ : 𝒪[w.adicCompletion K] :=
    (w.integerEquivAdicCompletionIntegers (K := K)).symm (u : w.adicCompletionIntegers K)
  obtain ⟨y₀, hy₀⟩ := IsLocalRing.residue_surjective (y : 𝓀[w.adicCompletion K])
  have hy₀_unit : IsUnit y₀ := by
    by_contra hnu
    have hmem : y₀ ∈ IsLocalRing.maximalIdeal 𝒪[w.adicCompletion K] :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hzero : IsLocalRing.residue 𝒪[w.adicCompletion K] y₀ = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [hy₀] at hzero
    exact y.ne_zero hzero
  have hres_pow : IsLocalRing.residue 𝒪[w.adicCompletion K] y₀ ^ p =
      IsLocalRing.residue 𝒪[w.adicCompletion K] u₀ := by
    rw [hy₀]
    have h1 := congrArg Units.val hy
    simpa [coe_adicCompletionIntegersUnitsToResidueUnits_eq_residue, u₀] using h1
  have hp_unit_int : IsUnit (algebraMap (𝓞 K) (w.adicCompletionIntegers K) (p : 𝓞 K)) := by
    by_contra hnu
    apply hp_not
    rw [← w.under_maximalIdeal_adicCompletionIntegers (K := K), Ideal.mem_comap]
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hnu
  have hp_unit_O : IsUnit (p : 𝒪[w.adicCompletion K]) := by
    have h1 := hp_unit_int.map (w.integerEquivAdicCompletionIntegers (K := K)).symm.toRingHom
    simpa only [map_natCast] using h1
  obtain ⟨x, hx, -⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
    hp_unit_O hy₀_unit hres_pow
  refine hu (x : w.adicCompletion K) ?_
  have hx' := congrArg (fun z : 𝒪[w.adicCompletion K] ↦ (z : w.adicCompletion K)) hx
  simpa [u₀] using hx'

end GroupAndCohomologyHelpers

section SIdeleEvaluation

/-- If `Φ : EquivariantIdeleClassHom K M` kills infinite ideles, kills `(w.adicCompletion K)ˣ`
for all `w` above `S`, and kills `(w.adicCompletionIntegers K)ˣ` for all `w` not above `S ∪ T`,
then on any `S`-idele `x ∈ sIdeles K S`, `Φ` evaluates to the finite product of its values on
the `T`-components of `x`. -/
theorem eval_sIdeles_eq_prod_primesAbove
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    {S T : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hΦ_inf : ∀ x : (InfiniteAdeleRing K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1)
    (hΦ_S : ∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
      ∀ u : (w.adicCompletion K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    (hΦ_out : ∀ w : HeightOneSpectrum (𝓞 K),
      w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))) →
      w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))) →
      ∀ u : (w.adicCompletionIntegers K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
          (adicCompletionIntegersUnitToUnit w u)) = 1)
    {x : IdeleGroup (𝓞 K) K}
    (hx : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    Φ.toMonoidHom (x : IdeleClassGroup (𝓞 K) K) =
      ∏ w ∈ (primesAbove_finite (𝓞 ℚ) (𝓞 K) T.finite_toSet).toFinset,
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord x)) := by
  classical
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨𝔪, h𝔪⟩ := exists_raySubgroup_le_of_isOpen Φ.toMonoidHom.ker Φ.isOpen_ker
  let T_fin : Finset (HeightOneSpectrum (𝓞 K)) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) T.finite_toSet).toFinset
  let S_fin : Finset (HeightOneSpectrum (𝓞 K)) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) S.finite_toSet).toFinset
  let F : Finset (HeightOneSpectrum (𝓞 K)) := 𝔪.support ∪ S_fin ∪ T_fin
  let x_inf : IdeleGroup (𝓞 K) K :=
    IdeleGroup.ofInfiniteIdele (𝓞 K) K
      (Units.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).toMonoidHom x)
  let x_fin : IdeleGroup (𝓞 K) K :=
    ∏ w ∈ F, IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord x)
  let z : IdeleGroup (𝓞 K) K := x_inf⁻¹ * x_fin⁻¹ * x
  have hz_inf : ∀ v : InfinitePlace K, v.ideleInfiniteCoord z = 1 := by
    intro v
    have hx_inf_v : v.ideleInfiniteCoord x_inf = v.ideleInfiniteCoord x := by
      apply Units.ext
      simp [x_inf]
    have hx_fin_v : v.ideleInfiniteCoord x_fin = 1 := by
      simp [x_fin, map_prod]
    rw [map_mul, map_mul, map_inv, map_inv, hx_inf_v, hx_fin_v, inv_one, mul_one,
      inv_mul_cancel]
  have hz_fin (w : HeightOneSpectrum (𝓞 K)) :
      w.ideleFiniteCoord z = if w ∈ F then 1 else w.ideleFiniteCoord x := by
    have hx_inf_w : w.ideleFiniteCoord x_inf = 1 := by
      apply Units.ext
      simp [x_inf]
    have hx_fin_w : w.ideleFiniteCoord x_fin = if w ∈ F then w.ideleFiniteCoord x else 1 := by
      rw [map_prod]
      by_cases hw : w ∈ F
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, Finset.prod_eq_single w]
        · rw [ideleFiniteCoord_ofAdicCompletion_self]
        · intro w' _ hne
          rw [ideleFiniteCoord_ofAdicCompletion_of_ne w hne.symm]
        · intro hna
          exact absurd hw hna
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
        refine Finset.prod_eq_one fun w' hw' ↦ ?_
        have hne : w ≠ w' := fun heq ↦ hw (heq ▸ hw')
        rw [ideleFiniteCoord_ofAdicCompletion_of_ne w hne]
    rw [map_mul, map_mul, map_inv, map_inv, hx_inf_w, inv_one, one_mul, hx_fin_w]
    split_ifs with hw
    · exact inv_mul_cancel _
    · rw [inv_one, one_mul]
  have hz_mem : z ∈ ideleCongruenceSubgroup 𝔪 := by
    refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun w _ ↦ ?_, fun w hw ↦ ?_, fun v _ ↦ ?_⟩
    · by_cases hmem : w ∈ F
      · rw [hz_fin w, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Units.val_one, map_one]
      · have hwS : w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))) :=
          fun hs ↦ hmem (Finset.mem_union_left _
            (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hs)))
        rw [hz_fin w, ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
        exact mem_sIdeles_iff.mp hx w (by simpa [mem_primesAbove_iff] using hwS)
    · have hwF : w ∈ F :=
        Finset.mem_union_left _ (Finset.mem_union_left _ ((Modulus.mem_support_iff 𝔪 w).mpr hw))
      rw [hz_fin w, ite_eq_left_iff.mpr fun h ↦ absurd hwF h, Units.val_one, sub_self, map_zero]
      exact zero_le
    · rw [hz_inf v.1, Units.val_one, map_one]
      exact zero_lt_one
  have hΦ_z : Φ.toMonoidHom (z : IdeleClassGroup (𝓞 K) K) = 1 :=
    MonoidHom.mem_ker.mp (h𝔪 (mem_raySubgroup_iff.mpr ⟨z, hz_mem, rfl⟩))
  have hΦ_x_inf : Φ.toMonoidHom (x_inf : IdeleClassGroup (𝓞 K) K) = 1 :=
    hΦ_inf _
  have hΦ_x : Φ.toMonoidHom (x : IdeleClassGroup (𝓞 K) K) =
      Φ.toMonoidHom (x_fin : IdeleClassGroup (𝓞 K) K) := by
    have hzx : (z : IdeleClassGroup (𝓞 K) K) =
        (x_inf : IdeleClassGroup (𝓞 K) K)⁻¹ * (x_fin : IdeleClassGroup (𝓞 K) K)⁻¹ *
          (x : IdeleClassGroup (𝓞 K) K) := by
      simp [z]
    rw [hzx, map_mul, map_mul, map_inv, map_inv, hΦ_x_inf, inv_one, one_mul] at hΦ_z
    exact (eq_of_inv_mul_eq_one hΦ_z).symm
  rw [hΦ_x]
  have hmk_fin : (x_fin : IdeleClassGroup (𝓞 K) K) =
      ∏ w ∈ F, (IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord x) :
        IdeleClassGroup (𝓞 K) K) := by
    simp [x_fin]
  rw [hmk_fin, map_prod]
  have hsub : T_fin ⊆ F := Finset.subset_union_right
  rw [← Finset.prod_subset hsub]
  intro w _ hwT
  have hwT' : w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    fun ht ↦ hwT ((Set.Finite.mem_toFinset _).mpr ht)
  by_cases hwS : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  · exact hΦ_S w hwS _
  · have hval1 : Valued.v (w.ideleFiniteCoord x : w.adicCompletion K) = 1 :=
      mem_sIdeles_iff.mp hx w (by simpa [mem_primesAbove_iff] using hwS)
    have hu_eq : w.ideleFiniteCoord x =
        adicCompletionIntegersUnitToUnit w (unitOfValuedEqOne _ hval1) :=
      (adicCompletionIntegersUnitToUnit_unitOfValuedEqOne _ hval1).symm
    rw [hu_eq]
    exact hΦ_out w hwS hwT' _

end SIdeleEvaluation

section BaseAndAdjustment

/-- At a rational prime `q` unramified in `K` with trivial arithmetic Frobenius at `w`, the
decomposition group of `w` is trivial, the local degree is `1`, and the residue field has
cardinality `q`. -/
theorem stabilizer_eq_bot_of_splitCompletely_rat
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {q : ℕ} (hq : q.Prime) (hunr : IsUnramifiedAtPrime K q)
    (w : HeightOneSpectrum (𝓞 K)) [hw_over : w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal]
    (hfrob : IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w.asIdeal) :
    MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal = ⊥ ∧
    Module.finrank ((ratPrimePlace q hq).adicCompletion ℚ) (w.adicCompletion K) = 1 ∧
    Nat.card 𝓀[w.adicCompletion K] = q ∧
    w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Finite (𝓞 ℚ ⧸ (ratPrimePlace q hq).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimePlace q hq).ne_bot
  have _ : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hq w.asIdeal).mpr hw_over
  have heZ : w.asIdeal.ramificationIdx ℤ = 1 :=
    _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ)
      ((isUnramifiedAtPrime_iff K q).mp hunr) ‹_›
  have heQ : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_ringOfIntegers_rat_eq_int w.asIdeal).trans heZ
  have _ : _root_.Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := w.asIdeal)).mp heQ
  have hinert : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    rw [← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt w.asIdeal hfrob, orderOf_one]
  have hcard_stab : Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal) = 1 := by
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w.asIdeal,
      heQ, hinert, mul_one]
  have hstab : MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal = ⊥ :=
    Subgroup.card_eq_one.mp hcard_stab
  have hfin_loc : Module.finrank ((ratPrimePlace q hq).adicCompletion ℚ) (w.adicCompletion K) =
      1 := by
    rw [← (ratPrimePlace q hq).card_stabilizer_eq_finrank_adicCompletion w, hcard_stab]
  have hcard_rat : Nat.card 𝓀[(ratPrimePlace q hq).adicCompletion ℚ] = q := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]
    exact absNorm_ratPrimePlace q hq
  have hcard_res : Nat.card 𝓀[w.adicCompletion K] = q := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg (K := ℚ) (L := K)
      (ratPrimePlace q hq) w, hcard_rat, hinert, pow_one]
  exact ⟨hstab, hfin_loc, hcard_res, hinert⟩

/-- Coinduce a local integral-unit homomorphism from a prime `w₀` with trivial stabilizer in
`Gal(K/ℚ)` to an `EquivariantLocalUnitsHom K {v} M`. -/
@[expose] def coindOfStabilizerBot
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀ : w₀.under (𝓞 ℚ) = v)
    (hstab : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (hopen₀ : IsOpen (φ₀.ker : Set (w₀.adicCompletionIntegers K)ˣ)) :
    EquivariantLocalUnitsHom K {v} M :=
  EquivariantLocalUnitsHom.coindOfStabilizer w₀ hw₀ φ₀ hopen₀ fun d u ↦ by
    have hd1 : d = 1 := Subtype.ext (Subgroup.mem_bot.mp (hstab ▸ d.2))
    subst hd1
    have hcongr : adicCompletionIntegersUnitsCongr (1 : K ≃ₐ[ℚ] K)
        (MulAction.mem_stabilizer_iff.mp
          (1 : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal).2).symm u = u := by
      have h1 : adicCompletionIntegersUnitsCongr (1 : K ≃ₐ[ℚ] K)
          (MulAction.mem_stabilizer_iff.mp
            (1 : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal).2).symm =
          MulEquiv.refl _ := adicCompletionIntegersUnitsCongr_one
      exact congrArg (· u) h1
    change φ₀ (adicCompletionIntegersUnitsCongr (1 : K ≃ₐ[ℚ] K) _ u) =
      (1 : K ≃ₐ[ℚ] K) • φ₀ u
    rw [hcongr, one_smul]

/-- Evaluating `coindOfStabilizerBot` at the base prime `w₀` recovers `φ₀`. -/
@[simp]
theorem coindOfStabilizerBot_apply_self
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀ : w₀.under (𝓞 ℚ) = v)
    (hstab : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (hopen₀ : IsOpen (φ₀.ker : Set (w₀.adicCompletionIntegers K)ˣ))
    (hw₀_mem : w₀ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (u : (w₀.adicCompletionIntegers K)ˣ) :
    (coindOfStabilizerBot w₀ hw₀ hstab φ₀ hopen₀).toLocalHom w₀ hw₀_mem u = φ₀ u :=
  EquivariantLocalUnitsHom.coindOfStabilizer_apply_self w₀ hw₀ φ₀ hopen₀ _ hw₀_mem u

private lemma ker_comp_of_injective {A B C : Type*} [Group A] [Group B] [Group C]
    (f : B →* C) (hf : Function.Injective f) (g : A →* B) :
    (f.comp g).ker = g.ker := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  rw [← map_one f, hf.eq_iff]

private lemma buildCoordinateHom_local_step
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [NumberField K]
    {p k : ℕ} (hp : p.Prime)
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (emb : Multiplicative (ZMod (p ^ k)) →* M) (hemb_inj : Function.Injective emb)
    {q : ℕ} (hq_prime : q.Prime) (hq_unr : IsUnramifiedAtPrime K q)
    (hq_mod : (q : ZMod (p ^ k)) = 1)
    (w₀ : HeightOneSpectrum (𝓞 K))
    (hw₀_over : w₀.asIdeal.LiesOver (ratPrimePlace q hq_prime).asIdeal)
    (hfrob₀ : IsArithFrobAt (𝓞 ℚ) (1 : K ≃ₐ[ℚ] K) w₀.asIdeal) :
    ∃ (ψ_n : EquivariantLocalUnitsHom K {ratPrimePlace q hq_prime} M),
      w₀.under (𝓞 ℚ) = ratPrimePlace q hq_prime ∧
      MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥ ∧
      ∀ (hw₀_mem : w₀ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
        (({ratPrimePlace q hq_prime} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))),
        (∀ u : (w₀.adicCompletionIntegers K)ˣ,
          ∃ a : Multiplicative (ZMod (p ^ k)), ψ_n.toLocalHom w₀ hw₀_mem u = emb a) ∧
        (∀ a : Multiplicative (ZMod (p ^ k)),
          ∃ u : (w₀.adicCompletionIntegers K)ˣ, ψ_n.toLocalHom w₀ hw₀_mem u = emb a) := by
  have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hpk_pos : 1 ≤ p ^ k := one_le_pow₀ hp.pos
  have _ : w₀.asIdeal.LiesOver (ratPrimePlace q hq_prime).asIdeal := hw₀_over
  have hw₀_under : w₀.under (𝓞 ℚ) = ratPrimePlace q hq_prime :=
    under_eq_iff_liesOver.mpr hw₀_over
  obtain ⟨hstab, -, hcard_res, -⟩ :=
    stabilizer_eq_bot_of_splitCompletely_rat K hq_prime hq_unr w₀ hfrob₀
  have hdvd_card : p ^ k ∣ Nat.card 𝓀[w₀.adicCompletion K] - 1 := by
    rw [hcard_res]
    have hpos : 1 ≤ q := hq_prime.one_le
    have hcast : (((q - 1 : ℕ) : ZMod (p ^ k))) = 0 := by
      rw [Nat.cast_sub hpos, hq_mod, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff (q - 1) (p ^ k)).mp hcast
  obtain ⟨χ₀, hχ₀_surj, hχ₀_open⟩ :=
    exists_surjective_local_tame_character w₀ hpk_pos hdvd_card
  let φ₀ := emb.comp (χ₀.comp (adicCompletionIntegersUnitsToResidueUnits w₀))
  have hker : φ₀.ker = (χ₀.comp (adicCompletionIntegersUnitsToResidueUnits w₀)).ker :=
    ker_comp_of_injective emb hemb_inj _
  have hφ₀_open : IsOpen (φ₀.ker : Set (w₀.adicCompletionIntegers K)ˣ) := by
    rw [hker]
    exact hχ₀_open
  let ψ_n := coindOfStabilizerBot w₀ hw₀_under hstab φ₀ hφ₀_open
  refine ⟨ψ_n, hw₀_under, hstab, fun hw₀_mem ↦ ⟨fun u ↦ ?_, fun a ↦ ?_⟩⟩
  · exact ⟨χ₀ (adicCompletionIntegersUnitsToResidueUnits w₀ u),
      coindOfStabilizerBot_apply_self w₀ hw₀_under hstab φ₀ hφ₀_open hw₀_mem u⟩
  · obtain ⟨u, hu⟩ := hχ₀_surj a
    exact ⟨u, (coindOfStabilizerBot_apply_self w₀ hw₀_under hstab φ₀ hφ₀_open hw₀_mem u).trans
      (congrArg emb hu)⟩

private structure CoordinateHomWitness
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (emb : Multiplicative (ZMod (p ^ k)) →* M)
    (S S_avoid : Finset (HeightOneSpectrum (𝓞 ℚ))) where
  v₁ : HeightOneSpectrum (𝓞 ℚ)
  v₂ : HeightOneSpectrum (𝓞 ℚ)
  w₁ : HeightOneSpectrum (𝓞 K)
  w₂ : HeightOneSpectrum (𝓞 K)
  Φ : EquivariantIdeleClassHom K M
  hv₁S : v₁ ∉ S_avoid
  hv₂S : v₂ ∉ S_avoid
  hv₁₂ : v₁ ≠ v₂
  hw₁ : w₁.under (𝓞 ℚ) = v₁
  hw₂ : w₂.under (𝓞 ℚ) = v₂
  hstab₁ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₁.asIdeal = ⊥
  hstab₂ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₂.asIdeal = ⊥
  hinf : ∀ x : (InfiniteAdeleRing K)ˣ,
    Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1
  hS : ∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
    ∀ u : (w.adicCompletion K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1
  hout : ∀ w : HeightOneSpectrum (𝓞 K),
    w.under (𝓞 ℚ) ∉ S → w.under (𝓞 ℚ) ≠ v₁ → w.under (𝓞 ℚ) ≠ v₂ →
    ∀ u : (w.adicCompletionIntegers K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u)) = 1
  hw₁_mem : ∀ u : (w₁.adicCompletionIntegers K)ˣ,
    ∃ a : Multiplicative (ZMod (p ^ k)),
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁
        (adicCompletionIntegersUnitToUnit w₁ u)) = emb a
  hw₁_surj : ∀ a : Multiplicative (ZMod (p ^ k)),
    ∃ u : (w₁.adicCompletionIntegers K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁
        (adicCompletionIntegersUnitToUnit w₁ u)) = emb a
  hw₂_mem : ∀ u : (w₂.adicCompletionIntegers K)ˣ,
    ∃ a : Multiplicative (ZMod (p ^ k)),
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₂
        (adicCompletionIntegersUnitToUnit w₂ u)) = emb a
  hw₂_surj : ∀ a : Multiplicative (ZMod (p ^ k)),
    ∃ u : (w₂.adicCompletionIntegers K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₂
        (adicCompletionIntegersUnitToUnit w₂ u)) = emb a

private theorem exists_coordinateHomWitness
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} (hp : p.Prime) (hK_unr_p : IsUnramifiedAtPrime K p)
    {M : Type} [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (emb : Multiplicative (ZMod (p ^ k)) →* M) (hemb_inj : Function.Injective emb)
    {S S_avoid : Finset (HeightOneSpectrum (𝓞 ℚ))} (hS_sub : S ⊆ S_avoid)
    (hS_gen : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤) :
    Nonempty (CoordinateHomWitness K emb S S_avoid) := by
  classical
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have hpk_pos : 1 ≤ p ^ k := one_le_pow₀ hp.pos
  have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hunr_pk : ∀ r : ℕ, r.Prime → r ∣ p ^ k → IsUnramifiedAtPrime K r := by
    intro r hr hdvd
    have hrp : r = p := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hdvd)).resolve_left hr.ne_one
    exact hrp ▸ hK_unr_p
  obtain ⟨q_seq, hq_prime, hq_mono, -, hq_not_Sav, hq_mod, hq_unr, hq_frob⟩ :=
    exists_chebotarev_prime_seq_of_unramified K (1 : K ≃ₐ[ℚ] K) hpk_pos hunr_pk 1 ∅ S_avoid
  let v_seq : ℕ → HeightOneSpectrum (𝓞 ℚ) := fun n ↦ ratPrimePlace (q_seq n) (hq_prime n)
  have hv_inj : Function.Injective v_seq := fun a b hab ↦ by
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator hab
    rw [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen
    exact hq_mono.injective hgen
  have hlocal_seq : ∀ n : ℕ,
      ∃ (w₀ : HeightOneSpectrum (𝓞 K))
        (ψ_n : EquivariantLocalUnitsHom K {v_seq n} M),
        w₀.under (𝓞 ℚ) = v_seq n ∧
        MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal = ⊥ ∧
        ∀ (hw₀_mem : w₀ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_seq n} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))),
          (∀ u : (w₀.adicCompletionIntegers K)ˣ,
            ∃ a : Multiplicative (ZMod (p ^ k)), ψ_n.toLocalHom w₀ hw₀_mem u = emb a) ∧
          (∀ a : Multiplicative (ZMod (p ^ k)),
            ∃ u : (w₀.adicCompletionIntegers K)ˣ, ψ_n.toLocalHom w₀ hw₀_mem u = emb a) := by
    intro n
    obtain ⟨w₀, hw₀_over, hfrob₀⟩ := hq_frob n
    obtain ⟨ψ_n, hw₀_under, hstab, hlocal⟩ :=
      buildCoordinateHom_local_step K hp emb hemb_inj (hq_prime n) (hq_unr n)
        (by simpa only [Units.val_one] using hq_mod n) w₀ hw₀_over hfrob₀
    exact ⟨w₀, ψ_n, hw₀_under, hstab, hlocal⟩
  let w₀_fn : ℕ → HeightOneSpectrum (𝓞 K) := fun n ↦ (hlocal_seq n).choose
  let ψ_seq : ∀ n : ℕ, EquivariantLocalUnitsHom K {v_seq n} M :=
    fun n ↦ (hlocal_seq n).choose_spec.choose
  obtain ⟨i, j, Φ, hij, hΦ_inf, hΦ_S, hΦ_out, hΦ_i, hΦ_j⟩ :=
    exists_equivariantIdeleClassHom_from_localUnits_sequence hS_gen hv_inj
      (fun n hmem ↦ hq_not_Sav n (hS_sub hmem)) ψ_seq
  let w_i : HeightOneSpectrum (𝓞 K) := w₀_fn i
  let w_j : HeightOneSpectrum (𝓞 K) := w₀_fn j
  have hw_i_under : w_i.under (𝓞 ℚ) = v_seq i :=
    (hlocal_seq i).choose_spec.choose_spec.1
  have hw_j_under : w_j.under (𝓞 ℚ) = v_seq j :=
    (hlocal_seq j).choose_spec.choose_spec.1
  have hw_i_mem : w_i ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v_seq i} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff, hw_i_under]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  have hw_j_mem : w_j ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v_seq j} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff, hw_j_under]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  have hspec_i := (hlocal_seq i).choose_spec.choose_spec.2.2 hw_i_mem
  have hspec_j := (hlocal_seq j).choose_spec.choose_spec.2.2 hw_j_mem
  have hΦ_i_eq : ∀ u, Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w_i
      (adicCompletionIntegersUnitToUnit w_i u)) = (ψ_seq i).toLocalHom w_i hw_i_mem u :=
    hΦ_i w_i hw_i_mem
  have hΦ_j_eq : ∀ u, Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w_j
      (adicCompletionIntegersUnitToUnit w_j u)) = (ψ_seq j)⁻¹.toLocalHom w_j hw_j_mem u :=
    hΦ_j w_j hw_j_mem
  refine ⟨
    { v₁ := v_seq i
      v₂ := v_seq j
      w₁ := w_i
      w₂ := w_j
      Φ := Φ
      hv₁S := hq_not_Sav i
      hv₂S := hq_not_Sav j
      hv₁₂ := hv_inj.ne hij.ne
      hw₁ := hw_i_under
      hw₂ := hw_j_under
      hstab₁ := (hlocal_seq i).choose_spec.choose_spec.2.1
      hstab₂ := (hlocal_seq j).choose_spec.choose_spec.2.1
      hinf := hΦ_inf
      hS := hΦ_S
      hout := hΦ_out
      hw₁_mem := fun u ↦ ?_
      hw₁_surj := fun a ↦ ?_
      hw₂_mem := fun u ↦ ?_
      hw₂_surj := fun a ↦ ?_ }⟩
  · obtain ⟨a, ha⟩ := hspec_i.1 u
    exact ⟨a, (hΦ_i_eq u).trans ha⟩
  · obtain ⟨u, hu⟩ := hspec_i.2 a
    exact ⟨u, (hΦ_i_eq u).trans hu⟩
  · obtain ⟨a, ha⟩ := hspec_j.1 u
    have h2 : Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w_j
        (adicCompletionIntegersUnitToUnit w_j u)) =
        ((ψ_seq j).toLocalHom w_j hw_j_mem u)⁻¹ := hΦ_j_eq u
    refine ⟨a⁻¹, h2.trans ?_⟩
    rw [ha, map_inv]
  · obtain ⟨u, hu⟩ := hspec_j.2 a⁻¹
    have h2 : Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w_j
        (adicCompletionIntegersUnitToUnit w_j u)) =
        ((ψ_seq j).toLocalHom w_j hw_j_mem u)⁻¹ := hΦ_j_eq u
    refine ⟨u, h2.trans ?_⟩
    rw [hu, ← map_inv, inv_inv]

private lemma equivariantIdeleClassHom_mul_apply_eq
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) (x : IdeleClassGroup (𝓞 K) K) :
    (Φ₁ * Φ₂).toMonoidHom x = Φ₁.toMonoidHom x * Φ₂.toMonoidHom x := rfl

private lemma base_surjective_hom_surj
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ}
    [MulDistribMulAction (K ≃ₐ[ℚ] K) (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))]
    (S S₂ : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (W₁ : CoordinateHomWitness K (homocyclicEmb₁ (p ^ k)) S S)
    (W₂ : CoordinateHomWitness K (homocyclicEmb₂ (p ^ k)) S S₂)
    (hv₁₃ : W₁.v₁ ≠ W₂.v₁) (hv₁₄ : W₁.v₁ ≠ W₂.v₂) (hv₂₃ : W₁.v₂ ≠ W₂.v₁)
    (hv₃S : W₂.v₁ ∉ S) :
    Function.Surjective (W₁.Φ * W₂.Φ).toMonoidHom := by
  intro m
  rw [eq_homocyclicEmb₁_mul_homocyclicEmb₂ (p ^ k) m]
  obtain ⟨u₁, hu₁⟩ := W₁.hw₁_surj (Multiplicative.ofAdd m.toAdd.1)
  have h2_u₁ := W₂.hout W₁.w₁ (W₁.hw₁ ▸ W₁.hv₁S) (W₁.hw₁ ▸ hv₁₃) (W₁.hw₁ ▸ hv₁₄) u₁
  obtain ⟨u₃, hu₃⟩ := W₂.hw₁_surj (Multiplicative.ofAdd m.toAdd.2)
  have h1_u₃ := W₁.hout W₂.w₁ (W₂.hw₁ ▸ hv₃S) (W₂.hw₁ ▸ hv₁₃.symm) (W₂.hw₁ ▸ hv₂₃.symm) u₃
  let x₁ : IdeleClassGroup (𝓞 K) K :=
    IdeleGroup.ofAdicCompletion (𝓞 K) K W₁.w₁ (adicCompletionIntegersUnitToUnit W₁.w₁ u₁)
  let x₃ : IdeleClassGroup (𝓞 K) K :=
    IdeleGroup.ofAdicCompletion (𝓞 K) K W₂.w₁ (adicCompletionIntegersUnitToUnit W₂.w₁ u₃)
  refine ⟨x₁ * x₃, ?_⟩
  rw [map_mul, equivariantIdeleClassHom_mul_apply_eq W₁.Φ W₂.Φ x₁,
    equivariantIdeleClassHom_mul_apply_eq W₁.Φ W₂.Φ x₃, hu₁, h2_u₁, mul_one, h1_u₃, hu₃, one_mul]

/-- Bundled witness for the base surjective homocyclic idele-class homomorphism over `K`. -/
structure BaseSurjectiveHomWitness
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (p k : ℕ)
    [MulDistribMulAction (K ≃ₐ[ℚ] K) (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) where
  /-- First rational prime place of the first coordinate witness. -/
  v₁ : HeightOneSpectrum (𝓞 ℚ)
  /-- Second rational prime place of the first coordinate witness. -/
  v₂ : HeightOneSpectrum (𝓞 ℚ)
  /-- First rational prime place of the second coordinate witness. -/
  v₃ : HeightOneSpectrum (𝓞 ℚ)
  /-- Second rational prime place of the second coordinate witness. -/
  v₄ : HeightOneSpectrum (𝓞 ℚ)
  /-- Chosen prime of `𝓞 K` lying above `v₁` with trivial decomposition group. -/
  w₁ : HeightOneSpectrum (𝓞 K)
  /-- Chosen prime of `𝓞 K` lying above `v₂` with trivial decomposition group. -/
  w₂ : HeightOneSpectrum (𝓞 K)
  /-- Combined equivariant idele-class homomorphism onto
  `Multiplicative (ZMod (p ^ k) × ZMod (p ^ k))`. -/
  Φ₀ : EquivariantIdeleClassHom K (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))
  hv₁S : v₁ ∉ S
  hv₂S : v₂ ∉ S
  hv₁₂ : v₁ ≠ v₂
  hv₃S : v₃ ∉ S
  hv₄S : v₄ ∉ S
  hv₃₄ : v₃ ≠ v₄
  hv₁₃ : v₁ ≠ v₃
  hv₁₄ : v₁ ≠ v₄
  hv₂₃ : v₂ ≠ v₃
  hv₂₄ : v₂ ≠ v₄
  hw₁ : w₁.under (𝓞 ℚ) = v₁
  hw₂ : w₂.under (𝓞 ℚ) = v₂
  hstab₁ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₁.asIdeal = ⊥
  hstab₂ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₂.asIdeal = ⊥
  hinf : ∀ x : (InfiniteAdeleRing K)ˣ,
    Φ₀.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1
  hS : ∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
    ∀ u : (w.adicCompletion K)ˣ,
      Φ₀.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1
  hout : ∀ w : HeightOneSpectrum (𝓞 K),
    w.under (𝓞 ℚ) ∉ S → w.under (𝓞 ℚ) ≠ v₁ → w.under (𝓞 ℚ) ≠ v₂ →
    w.under (𝓞 ℚ) ≠ v₃ → w.under (𝓞 ℚ) ≠ v₄ →
    ∀ u : (w.adicCompletionIntegers K)ˣ,
      Φ₀.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u)) = 1
  hw₁_mem : ∀ u : (w₁.adicCompletionIntegers K)ˣ,
    ∃ a : Multiplicative (ZMod (p ^ k)),
      Φ₀.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁
        (adicCompletionIntegersUnitToUnit w₁ u)) = homocyclicEmb₁ (p ^ k) a
  hw₁_surj : ∀ a : Multiplicative (ZMod (p ^ k)),
    ∃ u : (w₁.adicCompletionIntegers K)ˣ,
      Φ₀.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁
        (adicCompletionIntegersUnitToUnit w₁ u)) = homocyclicEmb₁ (p ^ k) a
  hw₂_mem : ∀ u : (w₂.adicCompletionIntegers K)ˣ,
    ∃ a : Multiplicative (ZMod (p ^ k)),
      Φ₀.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₂
        (adicCompletionIntegersUnitToUnit w₂ u)) = homocyclicEmb₁ (p ^ k) a
  hw₂_surj : ∀ a : Multiplicative (ZMod (p ^ k)),
    ∃ u : (w₂.adicCompletionIntegers K)ˣ,
      Φ₀.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₂
        (adicCompletionIntegersUnitToUnit w₂ u)) = homocyclicEmb₁ (p ^ k) a
  hsurj : Function.Surjective Φ₀.toMonoidHom

private lemma mul_apply_one_right
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) (x : IdeleClassGroup (𝓞 K) K) {y : M}
    (h1 : Φ₁.toMonoidHom x = y) (h2 : Φ₂.toMonoidHom x = 1) :
    (Φ₁ * Φ₂).toMonoidHom x = y := by
  rw [equivariantIdeleClassHom_mul_apply_eq Φ₁ Φ₂ x, h1, h2, mul_one]

/-- **Base surjective homocyclic idele-class homomorphism**: given `K / ℚ` unramified at `p` and
a class-group-generating finite set `S` of rational primes, constructs
`Φ₀ = Φ₁ * Φ₂ : EquivariantIdeleClassHom K (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))`
which is surjective, kills infinite ideles, kills `(w.adicCompletion K)ˣ` above `S`, kills
integral units outside `S ∪ {v₁, v₂, v₃, v₄}`, and sends `(w₁.adicCompletionIntegers K)ˣ` and
`(w₂.adicCompletionIntegers K)ˣ` surjectively onto `(homocyclicEmb₁ (p ^ k)).range` with
`stabilizer w₁ = ⊥` and `stabilizer w₂ = ⊥`. -/
theorem exists_base_surjective_hom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p k : ℕ} (hp : p.Prime) (hK_unr_p : IsUnramifiedAtPrime K p)
    [MulDistribMulAction (K ≃ₐ[ℚ] K) (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)))]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hS_gen : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤) :
    Nonempty (BaseSurjectiveHomWitness K p k S) := by
  classical
  have _ : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hemb₁_inj : Function.Injective (homocyclicEmb₁ (p ^ k)) := fun a b h ↦ by
    apply Multiplicative.toAdd.injective
    exact congrArg (fun z : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ↦ z.toAdd.1) h
  have hemb₂_inj : Function.Injective (homocyclicEmb₂ (p ^ k)) := fun a b h ↦ by
    apply Multiplicative.toAdd.injective
    exact congrArg (fun z : Multiplicative (ZMod (p ^ k) × ZMod (p ^ k)) ↦ z.toAdd.2) h
  obtain ⟨W₁⟩ := exists_coordinateHomWitness K hp hK_unr_p (homocyclicEmb₁ (p ^ k)) hemb₁_inj
    (Finset.Subset.refl S) hS_gen
  let S₂ : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert W₁.v₁ (insert W₁.v₂ S)
  have hS_S₂ : S ⊆ S₂ := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  obtain ⟨W₂⟩ := exists_coordinateHomWitness K hp hK_unr_p (homocyclicEmb₂ (p ^ k)) hemb₂_inj
    hS_S₂ hS_gen
  have hv₃S : W₂.v₁ ∉ S := fun h ↦ W₂.hv₁S (hS_S₂ h)
  have hv₄S : W₂.v₂ ∉ S := fun h ↦ W₂.hv₂S (hS_S₂ h)
  have hv₁₃ : W₁.v₁ ≠ W₂.v₁ := fun h ↦ W₂.hv₁S (h ▸ Finset.mem_insert_self W₁.v₁ _)
  have hv₁₄ : W₁.v₁ ≠ W₂.v₂ := fun h ↦ W₂.hv₂S (h ▸ Finset.mem_insert_self W₁.v₁ _)
  have hv₂₃ : W₁.v₂ ≠ W₂.v₁ :=
    fun h ↦ W₂.hv₁S (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self W₁.v₂ _))
  have hv₂₄ : W₁.v₂ ≠ W₂.v₂ :=
    fun h ↦ W₂.hv₂S (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self W₁.v₂ _))
  refine ⟨
    { v₁ := W₁.v₁
      v₂ := W₁.v₂
      v₃ := W₂.v₁
      v₄ := W₂.v₂
      w₁ := W₁.w₁
      w₂ := W₁.w₂
      Φ₀ := W₁.Φ * W₂.Φ
      hv₁S := W₁.hv₁S
      hv₂S := W₁.hv₂S
      hv₁₂ := W₁.hv₁₂
      hv₃S := hv₃S
      hv₄S := hv₄S
      hv₃₄ := W₂.hv₁₂
      hv₁₃ := hv₁₃
      hv₁₄ := hv₁₄
      hv₂₃ := hv₂₃
      hv₂₄ := hv₂₄
      hw₁ := W₁.hw₁
      hw₂ := W₁.hw₂
      hstab₁ := W₁.hstab₁
      hstab₂ := W₁.hstab₂
      hinf := fun x ↦ mul_apply_one_right W₁.Φ W₂.Φ _ (W₁.hinf x) (W₂.hinf x)
      hS := fun w hw u ↦ mul_apply_one_right W₁.Φ W₂.Φ _ (W₁.hS w hw u) (W₂.hS w hw u)
      hout := fun w hwS h1 h2 h3 h4 u ↦
        mul_apply_one_right W₁.Φ W₂.Φ _ (W₁.hout w hwS h1 h2 u) (W₂.hout w hwS h3 h4 u)
      hw₁_mem := fun u ↦ (W₁.hw₁_mem u).imp fun a ha ↦
        mul_apply_one_right W₁.Φ W₂.Φ _ ha
          (W₂.hout W₁.w₁ (W₁.hw₁ ▸ W₁.hv₁S) (W₁.hw₁ ▸ hv₁₃) (W₁.hw₁ ▸ hv₁₄) u)
      hw₁_surj := fun a ↦ (W₁.hw₁_surj a).imp fun u hu ↦
        mul_apply_one_right W₁.Φ W₂.Φ _ hu
          (W₂.hout W₁.w₁ (W₁.hw₁ ▸ W₁.hv₁S) (W₁.hw₁ ▸ hv₁₃) (W₁.hw₁ ▸ hv₁₄) u)
      hw₂_mem := fun u ↦ (W₁.hw₂_mem u).imp fun a ha ↦
        mul_apply_one_right W₁.Φ W₂.Φ _ ha
          (W₂.hout W₁.w₂ (W₁.hw₂ ▸ W₁.hv₂S) (W₁.hw₂ ▸ hv₂₃) (W₁.hw₂ ▸ hv₂₄) u)
      hw₂_surj := fun a ↦ (W₁.hw₂_surj a).imp fun u hu ↦
        mul_apply_one_right W₁.Φ W₂.Φ _ hu
          (W₂.hout W₁.w₂ (W₁.hw₂ ▸ W₁.hv₂S) (W₁.hw₂ ▸ hv₂₃) (W₁.hw₂ ▸ hv₂₄) u)
      hsurj := base_surjective_hom_surj K S S₂ W₁ W₂ hv₁₃ hv₁₄ hv₂₃ hv₃S }⟩

/-- If `W` does not lie over `ratPrimePlace r hr`, then `(r : 𝓞 E) ∉ W.asIdeal`. -/
theorem natPrime_notMem_of_under_ne
    {E : Type*} [Field E] [NumberField E] (W : HeightOneSpectrum (𝓞 E))
    {r : ℕ} (hr : r.Prime) (hne : W.under (𝓞 ℚ) ≠ ratPrimePlace r hr) :
    (r : 𝓞 E) ∉ W.asIdeal := by
  intro hmem
  rw [← map_natCast (algebraMap (𝓞 ℚ) (𝓞 E)) r] at hmem
  have hmemQ : (r : 𝓞 ℚ) ∈ (W.under (𝓞 ℚ)).asIdeal := Ideal.mem_comap.mpr hmem
  have hle : (ratPrimePlace r hr).asIdeal ≤ (W.under (𝓞 ℚ)).asIdeal := by
    have hspan : Ideal.span {(r : 𝓞 ℚ)} = (ratPrimePlace r hr).asIdeal := by
      conv_lhs => rw [← absNorm_ratPrimePlace r hr]
      exact Rat.RingOfIntegers.ideal_span_absNorm_eq_self _
    rw [← hspan, Ideal.span_le, Set.singleton_subset_iff]
    exact hmemQ
  exact hne (HeightOneSpectrum.ext ((ratPrimePlace r hr).isMaximal.eq_of_le
    (W.under (𝓞 ℚ)).isPrime.ne_top hle).symm)

/-- When `finrank (w.adicCompletion K) (W.adicCompletion L) = 1`, any `n`-th power in
`W.adicCompletion L` of an element of `K` is already an `n`-th power in `w.adicCompletion K`. -/
theorem exists_pow_eq_in_adicCompletion_of_tower_finrank_one
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)) [W.asIdeal.LiesOver w.asIdeal]
    (hfin : Module.finrank (w.adicCompletion K) (W.adicCompletion L) = 1)
    {n : ℕ} {x : K}
    (hb : ∃ b : W.adicCompletion L, b ^ n = algebraMap L (W.adicCompletion L) (algebraMap K L x)) :
    ∃ b₀ : w.adicCompletion K, b₀ ^ n = algebraMap K (w.adicCompletion K) x := by
  obtain ⟨b, hb⟩ := hb
  have _ : FiniteDimensional (w.adicCompletion K) (W.adicCompletion L) :=
    Module.finite_of_finrank_pos (hfin ▸ zero_lt_one)
  let f : w.adicCompletion K →ₗ[w.adicCompletion K] W.adicCompletion L :=
    Algebra.linearMap (w.adicCompletion K) (W.adicCompletion L)
  have hinj : Function.Injective f :=
    (algebraMap (w.adicCompletion K) (W.adicCompletion L)).injective
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finrank_self (w.adicCompletion K)).trans hfin.symm)).mp hinj
  obtain ⟨b₀, hb₀⟩ := hsurj b
  refine ⟨b₀, ?_⟩
  apply (algebraMap (w.adicCompletion K) (W.adicCompletion L)).injective
  rw [map_pow]
  change (f b₀) ^ n = algebraMap (w.adicCompletion K) (W.adicCompletion L)
    (algebraMap K (w.adicCompletion K) x)
  rw [hb₀, hb, ← IsScalarTower.algebraMap_apply K L (W.adicCompletion L),
    ← IsScalarTower.algebraMap_apply K (w.adicCompletion K) (W.adicCompletion L)]

end BaseAndAdjustment

end TauCeti.Algebra.SchacherSonnProof
