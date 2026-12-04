module

public import PaperLib.NumberTheory.ModularityLifting.CyclotomicUnitOrder

import PaperLib.NumberTheory.ModularityLifting.HilbertClassLift
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.FieldTheory.Galois.FiberProduct
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Frobenius

/-!
# Chebotarev Selection of Kolyvagin Primes for Rubin's Euler-System Method

For an odd prime `p ≥ 3`, `M = p ^ m` (`m ≥ 1`), an ideal class `c ∈ Cl(K⁺)` of
`K⁺ = realCyclotomicField p`, a unit `κ ∈ (K⁺)ˣ`, and a finite set of primes `S`, this module
constructs a rational prime `q ∉ S ∪ {p}` with `p ^ m ∣ q - 1` and a degree-one prime `v ∣ q`
of `K⁺` such that:
1. `[v] = c` in `Cl(K⁺)`;
2. `addVal v κ = 0`;
3. `addOrderOf (eulerPhi (p ^ m) q ... v κ) = orderOf ([κ] : (K⁺)ˣ ⧸ ((K⁺)ˣ)^(p ^ m))`.

The construction works inside `SeparableClosure K⁺` using the compositum
`E = H · K⁺(ζ_M) · K⁺(ζ_M, κ^{1/M})`, where `H = hilbertClassField K⁺`. Using complex conjugation
`τ_conj ∈ Gal(K⁺(ζ_M)/K⁺)` (`ζ_M ↦ ζ_M⁻¹`), we show elementary disjointness
`H ⊓ K⁺(ζ_M) = ⊥`, `(K⁺)ˣ ∩ (K⁺(ζ_M)ˣ)^M = ((K⁺)ˣ)^M`, and `(H ⊔ K⁺(ζ_M)) ⊓ L_κ = K⁺(ζ_M)`
without group cohomology, glue the prescribed Frobenius element `γ ∈ Gal(E/K⁺)`, and invoke
TauCeti's Chebotarev density theorem.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open IsCyclotomicExtension.Rat TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField

public section

namespace Iwasawa

/-! ### 1. Cyclotomic Subfield `K⁺(ζ_{p ^ m})` Inside `SeparableClosure K⁺` -/

private lemma exists_primRoot_sepClosure {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [hp : Fact p.Prime] {m : ℕ} :
    ∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ m) := by
  let Ω := SeparableClosure K
  have hMpos : 0 < p ^ m := pow_pos hp.out.pos m
  have : NeZero (p ^ m) := ⟨hMpos.ne'⟩
  have hdeg : (Polynomial.cyclotomic (p ^ m) Ω).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos (p ^ m) Ω hMpos).ne'
  have hsep : (Polynomial.cyclotomic (p ^ m) Ω).Separable :=
    Polynomial.separable_cyclotomic (p ^ m) Ω
  obtain ⟨ζ, hζ⟩ := IsSepClosed.exists_root (Polynomial.cyclotomic (p ^ m) Ω) hdeg hsep
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩

/-- If a subfield `S` of `IntermediateField.adjoin K s` contains `algebraMap K _ r` for all `r : K`
and every generator `a ∈ s`, then `S = ⊤`. -/
private lemma subfield_eq_top_of_adjoin_le {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {s : Set Ω} (S : Subfield (IntermediateField.adjoin K s))
    (hK : ∀ r : K, algebraMap K (IntermediateField.adjoin K s) r ∈ S)
    (hs : ∀ a (ha : a ∈ s), (⟨a, IntermediateField.subset_adjoin K s ha⟩ :
      IntermediateField.adjoin K s) ∈ S) :
    S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let F := IntermediateField.adjoin K s
  let SF : IntermediateField K Ω :=
    (S.map F.val.toRingHom).toIntermediateField (fun r ↦ ⟨algebraMap K F r, hK r, rfl⟩)
  have hsub : F ≤ SF := IntermediateField.adjoin_le_iff.mpr fun a ha ↦
    ⟨⟨a, IntermediateField.subset_adjoin K s ha⟩, hs a ha, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hsub x.2
  exact (Subtype.ext hyx : y = x) ▸ hy

/-- Adjoining a primitive `p ^ m`-th root of unity `ζ ∈ Ω` to `K` (when `Kcyc/K` embeds into
`Ω` and `Kcyc` is `p`-th cyclotomic over `ℚ`) yields a `p ^ m`-th cyclotomic extension `FM/ℚ`,
finite abelian Galois over `K`, containing the image of `Kcyc`. -/
private lemma isCyclotomicExtension_adjoin_of_root {K Kcyc Ω : Type*}
    [Field K] [Field Kcyc] [Field Ω]
    [Algebra ℚ K] [Algebra ℚ Kcyc] [Algebra ℚ Ω]
    [Algebra K Kcyc] [Algebra K Ω]
    [IsScalarTower ℚ K Kcyc] [IsScalarTower ℚ K Ω]
    {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    [IsCyclotomicExtension {p} ℚ Kcyc]
    (ιCyc : Kcyc →ₐ[K] Ω) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    let FM : IntermediateField K Ω := IntermediateField.adjoin K {ζ}
    IsCyclotomicExtension {p ^ m} ℚ FM ∧
    FiniteDimensional K FM ∧
    IsAbelianGalois K FM ∧
    ∀ y : Kcyc, ιCyc y ∈ FM := by
  intro FM
  let M := p ^ m
  have hMpos : 0 < M := pow_pos hp.out.pos m
  have : NeZero M := ⟨hMpos.ne'⟩
  let ζF : FM := ⟨ζ, IntermediateField.subset_adjoin K {ζ} rfl⟩
  have hζF : IsPrimitiveRoot ζF M :=
    (IsPrimitiveRoot.map_iff_of_injective FM.val.injective).mp hζ
  let ζp : Kcyc := IsCyclotomicExtension.zeta p ℚ Kcyc
  have hζp : IsPrimitiveRoot ζp p := IsCyclotomicExtension.zeta_spec p ℚ Kcyc
  have hw_pow : (ιCyc ζp) ^ M = 1 := by
    have hdvd : p ∣ M := dvd_pow_self p (by omega : m ≠ 0)
    rcases hdvd with ⟨t, ht⟩
    rw [ht, pow_mul, ← map_pow, hζp.pow_eq_one, map_one, one_pow]
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hw_pow
  let Srat : IntermediateField ℚ FM := IntermediateField.adjoin ℚ {ζF}
  have himg_Srat : ∀ y : Kcyc, ∃ z : FM, (z : Ω) = ιCyc y ∧ z ∈ Srat := by
    intro y
    have hy : y ∈ Algebra.adjoin ℚ {ζp} := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζp]
      exact Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ rfl
      refine ⟨ζF ^ j, ?_, _root_.pow_mem (IntermediateField.subset_adjoin ℚ {ζF} rfl) j⟩
      change ζ ^ j = ιCyc ζp
      exact hj
    · intro r
      refine ⟨algebraMap ℚ FM r, ?_, Srat.algebraMap_mem r⟩
      have h1 : (algebraMap ℚ FM r : Ω) = algebraMap ℚ Ω r := by
        rw [IsScalarTower.algebraMap_apply ℚ K FM]
        exact (IsScalarTower.algebraMap_apply ℚ K Ω r).symm
      rw [h1, IsScalarTower.algebraMap_apply ℚ K Kcyc, ιCyc.commutes,
        ← IsScalarTower.algebraMap_apply ℚ K Ω]
    · rintro _ _ _ _ ⟨z₁, hz₁, hS₁⟩ ⟨z₂, hz₂, hS₂⟩
      exact ⟨z₁ + z₂, by rw [map_add, ← hz₁, ← hz₂]; rfl, Srat.add_mem hS₁ hS₂⟩
    · rintro _ _ _ _ ⟨z₁, hz₁, hS₁⟩ ⟨z₂, hz₂, hS₂⟩
      exact ⟨z₁ * z₂, by rw [map_mul, ← hz₁, ← hz₂]; rfl, Srat.mul_mem hS₁ hS₂⟩
  have hSrat_top : Srat = ⊤ := by
    have hK_le : ∀ r : K, algebraMap K FM r ∈ Srat := fun r ↦ by
      obtain ⟨z, hz, hzS⟩ := himg_Srat (algebraMap K Kcyc r)
      have heq : z = algebraMap K FM r := Subtype.ext (hz.trans (ιCyc.commutes r))
      rwa [← heq]
    exact IntermediateField.toSubfield_injective (subfield_eq_top_of_adjoin_le Srat.toSubfield hK_le
      (by rintro _ rfl; exact IntermediateField.subset_adjoin ℚ {ζF} rfl))
  have hCyc : IsCyclotomicExtension {M} ℚ FM := by
    refine ⟨fun {b} hb _ ↦ ?_, fun x ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hb
      subst hb
      exact ⟨ζF, hζF⟩
    · have hxS : x ∈ Srat := hSrat_top ▸ IntermediateField.mem_top
      have hζ_int : IsIntegral ℚ ζF :=
        IsIntegral.of_pow hMpos (by rw [hζF.pow_eq_one]; exact isIntegral_one)
      have hsub : Srat.toSubalgebra = Algebra.adjoin ℚ {ζF} :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic
      have hxA : x ∈ Algebra.adjoin ℚ {ζF} := hsub ▸ hxS
      refine Algebra.adjoin_mono ?_ hxA
      rintro _ rfl
      exact ⟨M, Set.mem_singleton M, hMpos.ne', hζF.pow_eq_one⟩
  have hfin_rat : FiniteDimensional ℚ FM := IsCyclotomicExtension.finiteDimensional {M} ℚ FM
  have hfin_K : FiniteDimensional K FM := Module.Finite.of_restrictScalars_finite ℚ K FM
  have : IsAbelianGalois ℚ FM := IsCyclotomicExtension.isAbelianGalois {M} ℚ FM
  have hAb_K : IsAbelianGalois K FM :=
    { toIsGalois := IsGalois.tower_top_of_isGalois ℚ K FM
      is_comm := ⟨fun σ τ ↦ AlgEquiv.restrictScalars_injective ℚ
        (IsMulCommutative.is_comm.comm (σ.restrictScalars ℚ) (τ.restrictScalars ℚ))⟩ }
  refine ⟨hCyc, hfin_K, hAb_K, fun y ↦ ?_⟩
  obtain ⟨z, hz, _⟩ := himg_Srat y
  exact hz ▸ z.2

/-- Restricting the `-1`-automorphism of a `M`-th cyclotomic extension `FM/ℚ` to `Gal(FM/K)` when
complex conjugation on `Kcyc/ℚ` fixes `K`. -/
private lemma exists_conj_aut_cycloSubfield {K Kcyc FM : Type*}
    [Field K] [Field Kcyc] [Field FM]
    [Algebra ℚ Kcyc] [Algebra ℚ FM]
    [Algebra K Kcyc] [Algebra K FM]
    {M : ℕ} (hMpos : 0 < M) [IsCyclotomicExtension {M} ℚ FM]
    (eCyc : Kcyc →ₐ[ℚ] FM)
    (heCyc_K : ∀ r : K, eCyc (algebraMap K Kcyc r) = algebraMap K FM r)
    (cKcyc : Gal(Kcyc/ℚ))
    (hc_fix : ∀ r : K, cKcyc (algebraMap K Kcyc r) = algebraMap K Kcyc r)
    {ζp : Kcyc} (hζp_gen : Algebra.adjoin ℚ ({ζp} : Set Kcyc) = ⊤)
    (hc_ζp : cKcyc ζp = ζp⁻¹) (heζ_pow : (eCyc ζp) ^ M = 1)
    {ζF : FM} (hζF_pow : ζF ^ M = 1) :
    ∃ τ : Gal(FM/K), τ ζF = ζF⁻¹ := by
  have : NeZero M := ⟨hMpos.ne'⟩
  have hirr : Irreducible (Polynomial.cyclotomic M ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hMpos
  let τ0 : Gal(FM/ℚ) := (IsCyclotomicExtension.autEquivPow FM hirr).symm (-1)
  have hτ0_pow : ∀ u : FM, u ^ M = 1 → τ0 u = u⁻¹ := fun u hu ↦ by
    have h1 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one FM hirr τ0 hu
    rw [MulEquiv.apply_symm_apply] at h1
    have hval : ((-1 : (ZMod M)ˣ) : ZMod M).val = M - 1 := by
      have : ((-1 : (ZMod M)ˣ) : ZMod M) = ((M - 1 : ℕ) : ZMod M) := by
        rw [Units.val_neg, Units.val_one, Nat.cast_sub hMpos, ZMod.natCast_self, Nat.cast_one,
          zero_sub]
      rw [this, ZMod.val_natCast_of_lt (by omega)]
    rw [h1, hval]
    have hu_ne : u ≠ 0 := fun h ↦ by
      rw [h, zero_pow hMpos.ne'] at hu; exact zero_ne_one hu
    apply mul_right_cancel₀ hu_ne
    rw [← pow_succ, Nat.sub_add_cancel hMpos, hu, inv_mul_cancel₀ hu_ne]
  have hcomp : τ0.toAlgHom.comp eCyc = eCyc.comp cKcyc.toAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top hζp_gen ?_
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change τ0 (eCyc ζp) = eCyc (cKcyc ζp)
    rw [hτ0_pow (eCyc ζp) heζ_pow, hc_ζp, map_inv₀]
  have hτ0_fix_K : ∀ r : K, τ0 (algebraMap K FM r) = algebraMap K FM r := fun r ↦ by
    calc τ0 (algebraMap K FM r)
        = τ0 (eCyc (algebraMap K Kcyc r)) := by rw [heCyc_K]
      _ = (τ0.toAlgHom.comp eCyc) (algebraMap K Kcyc r) := rfl
      _ = (eCyc.comp cKcyc.toAlgHom) (algebraMap K Kcyc r) := by rw [hcomp]
      _ = eCyc (cKcyc (algebraMap K Kcyc r)) := rfl
      _ = eCyc (algebraMap K Kcyc r) := by rw [hc_fix]
      _ = algebraMap K FM r := heCyc_K r
  exact ⟨{ toRingEquiv := τ0.toRingEquiv, commutes' := hτ0_fix_K }, hτ0_pow ζF hζF_pow⟩

/-- Properties of `F_M = K(ζ_{p ^ m})` inside `SeparableClosure K` over opaque number fields
`K ⊆ Kcyc`: `p ^ m`-th cyclotomic over `ℚ`, finite abelian Galois over `K`, with complex
conjugation `τ ∈ Gal(F_M/K)` sending `ζ ↦ ζ⁻¹`. -/
private lemma cycloSubfield_props {K Kcyc : Type} [Field K] [NumberField K]
    [Field Kcyc] [NumberField Kcyc] [Algebra K Kcyc] [IsScalarTower ℚ K Kcyc]
    {p : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ Kcyc]
    {m : ℕ} (hm : 1 ≤ m)
    (cKcyc : Gal(Kcyc/ℚ))
    (hc_fix : ∀ r : K, cKcyc (algebraMap K Kcyc r) = algebraMap K Kcyc r)
    (hc_ζp : cKcyc (IsCyclotomicExtension.zeta p ℚ Kcyc) =
      (IsCyclotomicExtension.zeta p ℚ Kcyc)⁻¹)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    let FM : IntermediateField K (SeparableClosure K) := IntermediateField.adjoin K {ζ}
    let ζF : FM := ⟨ζ, IntermediateField.subset_adjoin K {ζ} rfl⟩
    IsCyclotomicExtension {p ^ m} ℚ FM ∧
    FiniteDimensional K FM ∧
    IsAbelianGalois K FM ∧
    ∃ τ : Gal(FM/K), τ ζF = ζF⁻¹ := by
  intro FM ζF
  let Ω := SeparableClosure K
  have hMpos : 0 < p ^ m := pow_pos hp.out.pos m
  have : IsGalois ℚ Kcyc := IsCyclotomicExtension.isGalois {p} ℚ Kcyc
  have : Algebra.IsSeparable K Kcyc := Algebra.isSeparable_tower_top_of_isSeparable ℚ K Kcyc
  let ιCyc : Kcyc →ₐ[K] Ω := IsSepClosed.lift
  obtain ⟨hCyc, hfin_K, hAb_K, heCyc_mem⟩ :=
    isCyclotomicExtension_adjoin_of_root (K := K) (Kcyc := Kcyc) (Ω := Ω) hm ιCyc hζ
  let ζp : Kcyc := IsCyclotomicExtension.zeta p ℚ Kcyc
  have hζp : IsPrimitiveRoot ζp p := IsCyclotomicExtension.zeta_spec p ℚ Kcyc
  let eCyc : Kcyc →ₐ[ℚ] FM :=
    { toFun := fun y ↦ ⟨ιCyc y, heCyc_mem y⟩
      map_one' := Subtype.ext (map_one ιCyc)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ιCyc x y)
      map_zero' := Subtype.ext (map_zero ιCyc)
      map_add' := fun x y ↦ Subtype.ext (map_add ιCyc x y)
      commutes' := fun q ↦ Subtype.ext (by
        change ιCyc (algebraMap ℚ Kcyc q) = (algebraMap ℚ FM q : Ω)
        rw [IsScalarTower.algebraMap_apply ℚ K Kcyc, ιCyc.commutes,
          IsScalarTower.algebraMap_apply ℚ K FM]
        exact (IsScalarTower.algebraMap_apply ℚ K Ω q).symm) }
  have heζ_pow : (eCyc ζp) ^ (p ^ m) = 1 := by
    rcases dvd_pow_self p (by omega : m ≠ 0) with ⟨t, ht⟩
    rw [ht, pow_mul, ← map_pow, hζp.pow_eq_one, map_one, one_pow]
  have hζF_pow : ζF ^ (p ^ m) = 1 := Subtype.ext hζ.pow_eq_one
  refine ⟨hCyc, hfin_K, hAb_K, ?_⟩
  exact exists_conj_aut_cycloSubfield (K := K) (Kcyc := Kcyc) (FM := FM) hMpos eCyc
    (fun r ↦ Subtype.ext (ιCyc.commutes r)) cKcyc hc_fix
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζp) hc_ζp heζ_pow hζF_pow

/-! ### 2. Disjointness `H ⊓ F_M = ⊥` and Kummer Descent `Kˣ ∩ (F_Mˣ)^M = (Kˣ)^M` -/

/-- Abstract ramification argument: if `K ⊆ E ⊆ FM` with `FM` a `p ^ (n + 1)`-th cyclotomic
extension of `ℚ` and every prime of `𝓞 E` lying below a prime of `𝓞 FM` over `(p)` is unramified
over `𝓞 K`, then `[E : K] = 1`. -/
private lemma finrank_eq_one_of_unramified_in_prime_pow_cyclo
    {K E FM : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field FM] [NumberField FM] [Algebra K E] [Algebra K FM] [Algebra E FM]
    [IsScalarTower K E FM] [IsScalarTower ℚ E FM] [IsScalarTower ℚ K FM]
    {p n : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p ^ (n + 1)} ℚ FM]
    (hunram : ∀ Q : Ideal (𝓞 FM), Q.IsMaximal → Q.LiesOver (Ideal.span {(p : ℤ)}) →
      (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = 1) :
    Module.finrank K E = 1 := by
  have : FiniteDimensional ℚ FM := IsCyclotomicExtension.finiteDimensional {p ^ (n + 1)} ℚ FM
  have : FiniteDimensional K FM := Module.Finite.of_restrictScalars_finite ℚ K FM
  have : FiniteDimensional E FM := Module.Finite.of_restrictScalars_finite ℚ E FM
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
    hp_prime.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact Int.natCast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨Q, hQmax, hQlo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(p : ℤ)}) (S := 𝓞 FM)
  have : Q.IsPrime := hQmax.isPrime
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQlo
  have hQ_ram : Q.ramificationIdx ℤ = Module.finrank ℚ FM := by
    have h1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow p n FM Q
    have h2 : Module.finrank ℚ FM = (p ^ (n + 1)).totient :=
      IsCyclotomicExtension.finrank FM
        (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.out.pos _))
    rw [h1, h2, Nat.totient_prime_pow_succ hp.out]
  let PE : Ideal (𝓞 E) := Q.under (𝓞 E)
  let PK : Ideal (𝓞 K) := PE.under (𝓞 K)
  have : PE.IsPrime := Ideal.IsPrime.comap (algebraMap (𝓞 E) (𝓞 FM))
  have : PK.IsPrime := Ideal.IsPrime.comap (algebraMap (𝓞 K) (𝓞 E))
  have hPE_ram : PE.ramificationIdx (𝓞 K) = 1 := hunram Q hQmax hQlo
  have htw1 : Q.ramificationIdx ℤ = PE.ramificationIdx ℤ * Q.ramificationIdx (𝓞 E) :=
    Ideal.ramificationIdx_tower (R := ℤ) PE Q
  have htw2 : PE.ramificationIdx ℤ = PK.ramificationIdx ℤ * PE.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower (R := ℤ) PK PE
  have heQ : Q.ramificationIdx (𝓞 E) ≤ Module.finrank E FM :=
    Q.ramificationIdx_le_finrank_of_numberField
  have heK : PK.ramificationIdx ℤ ≤ Module.finrank ℚ K :=
    (TauCeti.RamificationInertia.ramificationIdx_le_finrank ℤ PK).trans_eq
      (IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K).symm
  have hdeg_eq : Module.finrank ℚ FM =
      Module.finrank ℚ K * Module.finrank K E * Module.finrank E FM := by
    rw [mul_assoc, Module.finrank_mul_finrank K E FM, Module.finrank_mul_finrank ℚ K FM]
  have hbound : Module.finrank ℚ K * Module.finrank K E * Module.finrank E FM ≤
      Module.finrank ℚ K * Module.finrank E FM := by
    rw [← hdeg_eq, ← hQ_ram, htw1, htw2, hPE_ram, mul_one]
    exact Nat.mul_le_mul heK heQ
  have hE_le : Module.finrank K E ≤ 1 := by
    have hpos : 0 < Module.finrank ℚ K * Module.finrank E FM :=
      Nat.mul_pos Module.finrank_pos Module.finrank_pos
    have hbound' : Module.finrank K E * (Module.finrank ℚ K * Module.finrank E FM) ≤
        1 * (Module.finrank ℚ K * Module.finrank E FM) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hbound
    exact Nat.le_of_mul_le_mul_right hbound' hpos
  exact le_antisymm hE_le Module.finrank_pos

/-- If `E` embeds into an unramified extension `H` of `K`, then every nonzero prime `PE` of `𝓞 E`
is unramified over `𝓞 K`. -/
private lemma ramificationIdx_eq_one_of_unramified_top {K E H : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field H] [NumberField H] [Algebra K E] [Algebra K H] [Algebra E H]
    [IsScalarTower K E H]
    (hunramH : ∀ w : HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (PE : Ideal (𝓞 E)) [PE.IsPrime] (hPE_ne_bot : PE ≠ ⊥) :
    PE.ramificationIdx (𝓞 K) = 1 := by
  have hPE_max : PE.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPE_ne_bot
  obtain ⟨QH, hQHmax, hQHlo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral PE (S := 𝓞 H)
  have : QH.IsPrime := hQHmax.isPrime
  have : QH.LiesOver PE := hQHlo
  have hQH_ne_bot : QH ≠ ⊥ := by
    intro hbot
    have h1 : QH.under (𝓞 E) = PE := hQHlo.over.symm
    rw [hbot, Ideal.under_bot] at h1
    exact hPE_ne_bot h1.symm
  let wH : HeightOneSpectrum (𝓞 H) := ⟨QH, hQHmax.isPrime, hQH_ne_bot⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) QH := hunramH wH
  have hQH_ram : QH.ramificationIdx (𝓞 K) = 1 :=
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have htw := Ideal.ramificationIdx_tower (R := 𝓞 K) PE QH
  rw [hQH_ram] at htw
  exact Nat.eq_one_of_mul_eq_one_right htw.symm

/-- Combining unramifiedness inside `H` with total `p`-ramification of `FM/ℚ` forces
`[E : K] = 1`. -/
private lemma finrank_eq_one_of_unramified_top_and_cyclo
    {K E H FM : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field H] [NumberField H] [Field FM] [NumberField FM]
    [Algebra K E] [Algebra K H] [Algebra K FM] [Algebra E H] [Algebra E FM]
    [IsScalarTower K E H] [IsScalarTower K E FM]
    [IsScalarTower ℚ E FM] [IsScalarTower ℚ K FM]
    {p n : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p ^ (n + 1)} ℚ FM]
    (hunramH : ∀ w : HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Module.finrank K E = 1 := by
  refine finrank_eq_one_of_unramified_in_prime_pow_cyclo (K := K) (E := E) (FM := FM)
    (p := p) (n := n) fun Q hQmax hQlo ↦ ?_
  have : Q.IsPrime := hQmax.isPrime
  let PE : Ideal (𝓞 E) := Q.under (𝓞 E)
  have : PE.IsPrime := Ideal.IsPrime.comap (algebraMap (𝓞 E) (𝓞 FM))
  have hPE_ne_bot : PE ≠ ⊥ := by
    intro hbot
    have h1 : Q.under ℤ = Ideal.span {(p : ℤ)} := hQlo.over.symm
    have h2 : PE.under ℤ = Q.under ℤ := Ideal.under_under Q
    rw [hbot, Ideal.under_bot] at h2
    rw [← h2] at h1
    exact (Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.out.ne_zero)) h1.symm
  exact ramificationIdx_eq_one_of_unramified_top (E := E) (H := H) hunramH PE hPE_ne_bot

/-- An unramified finite extension `H` of `K` and a `p ^ m`-th cyclotomic extension `FM` of `ℚ`
containing `K` are linearly disjoint over `K`: `H ⊓ FM = ⊥`. -/
private lemma inf_eq_bot_of_unramified_and_cyclo {K : Type*} [Field K] [NumberField K]
    {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    (H FM : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K H]
    [IsCyclotomicExtension {p ^ m} ℚ FM]
    (hunramH : ∀ w : HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    H ⊓ FM = ⊥ := by
  let E : IntermediateField K (SeparableClosure K) := H ⊓ FM
  have hM_eq : p ^ m = p ^ ((m - 1) + 1) := by congr 1; omega
  have : IsCyclotomicExtension {p ^ ((m - 1) + 1)} ℚ FM := hM_eq ▸ inferInstance
  have : FiniteDimensional ℚ FM := IsCyclotomicExtension.finiteDimensional {p ^ m} ℚ FM
  have : NumberField FM := NumberField.of_module_finite ℚ FM
  have : NumberField H := NumberField.of_module_finite K H
  have hEH : E ≤ H := inf_le_left
  have hEF : E ≤ FM := inf_le_right
  have : FiniteDimensional K E := Module.Finite.of_injective
    (IntermediateField.inclusion hEF).toLinearMap (IntermediateField.inclusion hEF).injective
  have : NumberField E := NumberField.of_module_finite K E
  let : Algebra E FM := (IntermediateField.inclusion hEF).toAlgebra
  let : IsScalarTower K E FM := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower ℚ E FM := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra E H := (IntermediateField.inclusion hEH).toAlgebra
  let : IsScalarTower K E H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact IntermediateField.finrank_eq_one_iff.mp
    (finrank_eq_one_of_unramified_top_and_cyclo (K := K) (E := E) (H := H) (FM := FM)
      (p := p) (n := m - 1) hunramH)

/-- Elementary Kummer descent `Kˣ ∩ (F_Mˣ)^M = (Kˣ)^M` for odd `M`, using an involution
`τ ∈ Gal(F_M/K)` inverting `ζ_M`. -/
private lemma pow_mem_range_algebraMap_cyclo {K FM : Type*} [Field K] [Field FM] [Algebra K FM]
    [FiniteDimensional K FM] [IsAbelianGalois K FM]
    {M : ℕ} (hMpos : 0 < M) (hModd : Odd M)
    {ζF : FM} (hζF : IsPrimitiveRoot ζF M)
    (τ : Gal(FM/K)) (hτ : τ ζF = ζF⁻¹)
    (x : Kˣ)
    (hy : ∃ y : FMˣ, y ^ M = Units.map (algebraMap K FM).toMonoidHom x) :
    ∃ z : Kˣ, z ^ M = x := by
  have : NeZero M := ⟨hMpos.ne'⟩
  have h2half : 2 * ((M + 1) / 2) = M + 1 := by rcases hModd with ⟨k, hk⟩; omega
  have hτ_root : ∀ w : FM, w ^ M = 1 → τ w = w⁻¹ := fun w hw ↦ by
    obtain ⟨j, -, rfl⟩ := hζF.eq_pow_of_pow_eq_one hw
    rw [map_pow, hτ, inv_pow]
  obtain ⟨y, hy⟩ := hy
  let α : FMˣ := Units.map τ.toMonoidHom y / y
  have hα_pow : α ^ M = 1 := by
    rw [div_pow, ← map_pow, hy]
    apply Units.ext
    rw [Units.val_div_eq_div_val, Units.val_one]
    change τ (algebraMap K FM (x : K)) / algebraMap K FM (x : K) = 1
    rw [τ.commutes, div_self ((_root_.map_ne_zero _).mpr x.ne_zero)]
  have hτα : Units.map τ.toMonoidHom α = α⁻¹ := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val]
    exact hτ_root (α : FM) (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hα_pow)
  let η : FMˣ := α ^ ((M + 1) / 2)
  have hη_pow : η ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα_pow, one_pow]
  have hη_sq : η ^ 2 = α := by
    rw [← pow_mul, mul_comm, h2half, pow_succ, hα_pow, one_mul]
  have hτη : Units.map τ.toMonoidHom η = η⁻¹ := by
    rw [map_pow, hτα, inv_pow]
  let y' : FMˣ := y * η
  have hy'_pow : y' ^ M = Units.map (algebraMap K FM).toMonoidHom x := by
    rw [mul_pow, hy, hη_pow, mul_one]
  have hτy' : Units.map τ.toMonoidHom y' = y' := by
    rw [map_mul, hτη]
    have hτy : Units.map τ.toMonoidHom y = α * y := by
      dsimp only [α]; rw [div_mul_cancel]
    dsimp only [y']
    rw [hτy, ← hη_sq, mul_comm (η ^ 2) y, mul_assoc, sq, mul_inv_cancel_right]
  have hfix : ∀ σ : Gal(FM/K), σ (y' : FM) = (y' : FM) := by
    intro σ
    let ω : FMˣ := Units.map σ.toMonoidHom y' / y'
    have hω_pow : ω ^ M = 1 := by
      rw [div_pow, ← map_pow, hy'_pow]
      apply Units.ext
      rw [Units.val_div_eq_div_val, Units.val_one]
      change σ (algebraMap K FM (x : K)) / algebraMap K FM (x : K) = 1
      rw [σ.commutes, div_self ((_root_.map_ne_zero _).mpr x.ne_zero)]
    have hτω_inv : Units.map τ.toMonoidHom ω = ω⁻¹ := by
      apply Units.ext
      rw [Units.val_inv_eq_inv_val]
      exact hτ_root (ω : FM)
        (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hω_pow)
    have hτω_self : Units.map τ.toMonoidHom ω = ω := by
      have hcomm : τ * σ = σ * τ := IsMulCommutative.is_comm.comm τ σ
      have hτσ : Units.map τ.toMonoidHom (Units.map σ.toMonoidHom y') =
          Units.map σ.toMonoidHom y' := by
        apply Units.ext
        change (τ * σ) (y' : FM) = σ (y' : FM)
        rw [hcomm]
        change σ (τ (y' : FM)) = σ (y' : FM)
        rw [show τ (y' : FM) = (y' : FM) from congrArg Units.val hτy']
      dsimp only [ω]
      rw [_root_.map_div, hτσ, hτy']
    have hω_sq : ω ^ 2 = 1 := by
      rw [sq, ← mul_inv_cancel ω, ← hτω_inv, hτω_self]
    have hω_one : ω = 1 := by
      calc ω = ω ^ M * ω := by rw [hω_pow, one_mul]
        _ = ω ^ (M + 1) := (pow_succ ω M).symm
        _ = ω ^ (2 * ((M + 1) / 2)) := by rw [h2half]
        _ = (ω ^ 2) ^ ((M + 1) / 2) := pow_mul ω 2 _
        _ = 1 := by rw [hω_sq, one_pow]
    have hval := congrArg Units.val hω_one
    dsimp only [ω] at hval
    rw [Units.val_div_eq_div_val, Units.val_one] at hval
    exact (div_eq_one_iff_eq y'.ne_zero).mp hval
  obtain ⟨z0, hz0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (y' : FM)).mpr hfix
  have hz0_ne : z0 ≠ 0 := fun h ↦ y'.ne_zero (by rw [← hz0, h, map_zero])
  refine ⟨Units.mk0 z0 hz0_ne, Units.ext ((algebraMap K FM).injective ?_)⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hz0]
  simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hy'_pow

/-! ### 3. Kummer Extension `L_κ = K⁺(ζ_M, κ^{1/M})` and Disjointness `(H ⊔ F_M) ⊓ L_κ = F_M` -/

/-- Abstract dihedral disjointness: if `H, FM, Lκ` are intermediate fields of `Ω/K` with `FM ≤ Lκ`,
`H` and `FM` finite abelian Galois over `K`, `Lκ = FM(θL)` Kummer of odd exponent `M` over `FM`
with `θL ^ M = κ' ∈ Kˣ`, and `τ ∈ Gal(FM/K)` inverting `ζF`, then `(H ⊔ FM) ⊓ Lκ = FM`. -/
private lemma kummerSubfield_disjoint_abelian {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {M : ℕ} (hMpos : 0 < M) (hModd : Odd M) (κ' : Kˣ)
    (H FM Lκ : IntermediateField K Ω) [IsAbelianGalois K H]
    [IsAbelianGalois K FM] [IsGalois K Lκ]
    (hFM_le : FM ≤ Lκ)
    [Algebra FM Lκ] [IsScalarTower K FM Lκ]
    (hAlg_eq : ∀ x : FM, (algebraMap FM Lκ x : Ω) = (x : Ω))
    [FiniteDimensional FM Lκ] [IsGalois FM Lκ]
    {ζF : FM} (hζF : IsPrimitiveRoot ζF M)
    (τ : Gal(FM/K)) (hτ : τ ζF = ζF⁻¹)
    {θL : Lκ} (hθL_pow : θL ^ M = algebraMap FM Lκ (algebraMap K FM (κ' : K)))
    (hθL_ne : θL ≠ 0) (hgen_FM : IntermediateField.adjoin FM ({θL} : Set Lκ) = ⊤)
    (hd_dvd : Module.finrank FM Lκ ∣ M) :
    (H ⊔ FM) ⊓ Lκ = FM := by
  have : NeZero M := ⟨hMpos.ne'⟩
  let HFM : IntermediateField K Ω := H ⊔ FM
  let D : IntermediateField K Ω := HFM ⊓ Lκ
  have hFM_D : FM ≤ D := le_inf le_sup_right hFM_le
  have hD_Lκ : D ≤ Lκ := inf_le_right
  have hD_HFM : D ≤ HFM := inf_le_left
  have : IsAbelianGalois K HFM := IsAbelianGalois.sup H FM
  let : Algebra D HFM := (IntermediateField.inclusion hD_HFM).toAlgebra
  let : IsScalarTower K D HFM := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hAb_D : IsAbelianGalois K D := IsAbelianGalois.tower_bot K D HFM
  let : Algebra D Lκ := (IntermediateField.inclusion hD_Lκ).toAlgebra
  let : IsScalarTower K D Lκ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hζL : IsPrimitiveRoot (algebraMap FM Lκ ζF) M :=
    hζF.map_of_injective (algebraMap FM Lκ).injective
  let τL : Gal(Lκ/K) := τ.liftNormal Lκ
  have hτL_FM : ∀ x : FM, τL (algebraMap FM Lκ x) = algebraMap FM Lκ (τ x) := fun x ↦
    AlgEquiv.liftNormal_commutes τ Lκ x
  have hconj_rel : ∀ h : Gal(Lκ/FM),
      τL * h.restrictScalars K = (h.restrictScalars K)⁻¹ * τL := by
    intro h
    have hτθ_pow : (τL θL / θL) ^ M = 1 := by
      rw [div_pow, ← map_pow, hθL_pow, ← IsScalarTower.algebraMap_apply K FM Lκ]
      rw [τL.commutes, div_self ((_root_.map_ne_zero _).mpr κ'.ne_zero)]
    obtain ⟨u, -, hu⟩ := hζL.eq_pow_of_pow_eq_one hτθ_pow
    have hτθ : τL θL = algebraMap FM Lκ (ζF ^ u) * θL := by
      rw [map_pow]; exact (div_eq_iff hθL_ne).mp hu.symm
    have hhθ_pow : (h θL / θL) ^ M = 1 := by
      rw [div_pow, ← map_pow, hθL_pow, h.commutes,
        div_self ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr κ'.ne_zero))]
    obtain ⟨w, -, hw⟩ := hζL.eq_pow_of_pow_eq_one hhθ_pow
    have hhθ : h θL = algebraMap FM Lκ (ζF ^ w) * θL := by
      rw [map_pow]; exact (div_eq_iff hθL_ne).mp hw.symm
    have hhinvθ : h⁻¹ θL = algebraMap FM Lκ ((ζF ^ w)⁻¹) * θL := by
      apply h.injective
      rw [show h (h⁻¹ θL) = θL from h.apply_symm_apply θL, map_mul, h.commutes, hhθ,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero w (hζF.ne_zero hMpos.ne')),
        map_one, one_mul]
    have hagree_FM : ∀ x : FM,
        (τL * h.restrictScalars K) (algebraMap FM Lκ x) =
          ((h.restrictScalars K)⁻¹ * τL) (algebraMap FM Lκ x) := fun x ↦ by
      change τL (h (algebraMap FM Lκ x)) = h⁻¹ (τL (algebraMap FM Lκ x))
      rw [h.commutes, hτL_FM, h⁻¹.commutes]
    have hagree_θ : (τL * h.restrictScalars K) θL = ((h.restrictScalars K)⁻¹ * τL) θL := by
      change τL (h θL) = h⁻¹ (τL θL)
      rw [hhθ, hτθ, map_mul, map_mul, hτL_FM, h⁻¹.commutes, hhinvθ, hτθ, map_pow, hτ,
        inv_pow, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (ζF ^ w)⁻¹, mul_comm]
    let eqF : IntermediateField K Lκ :=
      ((τL * h.restrictScalars K).toAlgHom.equalizer
          ((h.restrictScalars K)⁻¹ * τL).toAlgHom).toIntermediateField (fun y hy ↦ by
        change (τL * h.restrictScalars K) y = ((h.restrictScalars K)⁻¹ * τL) y at hy
        change (τL * h.restrictScalars K) y⁻¹ = ((h.restrictScalars K)⁻¹ * τL) y⁻¹
        rw [map_inv₀, map_inv₀, hy])
    have htop_eq : (IntermediateField.adjoin FM ({θL} : Set Lκ)).restrictScalars K ≤ eqF := by
      intro y hy
      have hsub : IntermediateField.adjoin FM ({θL} : Set Lκ) ≤
          eqF.toSubfield.toIntermediateField hagree_FM :=
        IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hagree_θ)
      exact hsub hy
    apply AlgEquiv.ext
    intro y
    exact htop_eq (hgen_FM ▸ IntermediateField.mem_top)
  refine le_antisymm ?_ hFM_D
  intro z hzD
  have hzL : z ∈ Lκ := hD_Lκ hzD
  have hfix_z : ∀ h : Gal(Lκ/FM), h ⟨z, hzL⟩ = ⟨z, hzL⟩ := by
    intro h
    let resD := AlgEquiv.restrictNormalHom (F := K) (K₁ := Lκ) D
    have hrel := congrArg resD (hconj_rel h)
    rw [map_mul, map_mul, map_inv] at hrel
    have hcomm : (resD (h.restrictScalars K))⁻¹ * resD τL =
        resD τL * (resD (h.restrictScalars K))⁻¹ := IsMulCommutative.is_comm.comm _ _
    rw [hcomm] at hrel
    have hinv_eq : resD (h.restrictScalars K) = (resD (h.restrictScalars K))⁻¹ :=
      mul_left_cancel hrel
    have hsq : (resD (h.restrictScalars K)) ^ 2 = 1 := by
      rw [sq, ← mul_inv_cancel (resD (h.restrictScalars K)), ← hinv_eq]
    have hh_pow : h ^ M = 1 := by
      have hcard : Nat.card Gal(Lκ/FM) = Module.finrank FM Lκ := IsGalois.card_aut_eq_finrank FM Lκ
      have hord := orderOf_dvd_natCard h
      rw [hcard] at hord
      exact orderOf_dvd_iff_pow_eq_one.mp (hord.trans hd_dvd)
    have hpowM : (resD (h.restrictScalars K)) ^ M = 1 := by
      rw [← map_pow]
      have h1 : (h.restrictScalars K) ^ M = 1 := by
        let φ : Gal(Lκ/FM) →* Gal(Lκ/K) :=
          { toFun := AlgEquiv.restrictScalars K
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        change φ h ^ M = 1
        rw [← map_pow, hh_pow, map_one]
      rw [h1, map_one]
    have h2half : 2 * ((M + 1) / 2) = M + 1 := by rcases hModd with ⟨k, hk⟩; omega
    have hone : resD (h.restrictScalars K) = 1 := by
      calc resD (h.restrictScalars K)
          = (resD (h.restrictScalars K)) ^ M * resD (h.restrictScalars K) := by
            rw [hpowM, one_mul]
        _ = (resD (h.restrictScalars K)) ^ (M + 1) := (pow_succ _ M).symm
        _ = (resD (h.restrictScalars K)) ^ (2 * ((M + 1) / 2)) := by rw [h2half]
        _ = ((resD (h.restrictScalars K)) ^ 2) ^ ((M + 1) / 2) := pow_mul _ 2 _
        _ = 1 := by rw [hsq, one_pow]
    have happ := AlgEquiv.restrictNormal_commutes (h.restrictScalars K) D ⟨z, hzD⟩
    change algebraMap D Lκ (resD (h.restrictScalars K) ⟨z, hzD⟩) = h ⟨z, hzL⟩ at happ
    rw [hone, AlgEquiv.one_apply] at happ
    exact happ.symm
  obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (⟨z, hzL⟩ : Lκ)).mpr hfix_z
  have hw_val : (w : Ω) = z := (hAlg_eq w).symm.trans (congrArg Subtype.val hw)
  exact hw_val ▸ w.2

/-- Properties of the Kummer extension `L_κ = K(ζ_M, θ)` (`θ ^ M = κ'`) inside `Ω`: normality
over `K`, a generator `h₀ ∈ Gal(L_κ / F_M)` moving `θ` by `ζ_M ^ (M / r)` where
`r = orderOf ([κ'] : modPowQuot Kˣ M)`, and disjointness `(H ⊔ F_M) ⊓ L_κ = F_M`. -/
private lemma kummerSubfield_props {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsSeparable K Ω]
    {M : ℕ} (hMpos : 0 < M) (hModd : Odd M)
    {ζ θ : Ω} (hζ : IsPrimitiveRoot ζ M) (κ' : Kˣ)
    (hθ : θ ^ M = algebraMap K Ω (κ' : K))
    (H : IntermediateField K Ω) [IsAbelianGalois K H]
    (hfin_FM : FiniteDimensional K (IntermediateField.adjoin K ({ζ} : Set Ω)))
    (hAb_FM : IsAbelianGalois K (IntermediateField.adjoin K ({ζ} : Set Ω)))
    (τ : Gal((IntermediateField.adjoin K ({ζ} : Set Ω))/K))
    (hτ : τ ⟨ζ, IntermediateField.subset_adjoin K {ζ} rfl⟩ =
      (⟨ζ, IntermediateField.subset_adjoin K {ζ} rfl⟩ :
        IntermediateField.adjoin K ({ζ} : Set Ω))⁻¹) :
    let FM : IntermediateField K Ω := IntermediateField.adjoin K {ζ}
    let Lκ : IntermediateField K Ω := IntermediateField.adjoin K {ζ, θ}
    let r : ℕ := orderOf (QuotientGroup.mk κ' : modPowQuot Kˣ M)
    FM ≤ Lκ ∧
    FiniteDimensional K Lκ ∧
    IsGalois K Lκ ∧
    r ∣ M ∧
    (H ⊔ FM) ⊓ Lκ = FM ∧
    ∃ h0 : Gal(Lκ/K),
      (∀ x : FM,
        (h0 ⟨x.1, IntermediateField.adjoin_le_iff.mpr
          (Set.singleton_subset_iff.mpr
            (IntermediateField.subset_adjoin K {ζ, θ} (Set.mem_insert ζ {θ}))) x.2⟩ :
          Ω) = x.1) ∧
      (h0 ⟨θ, IntermediateField.subset_adjoin K {ζ, θ} (by simp)⟩ : Ω) =
        ζ ^ (M / r) * θ := by
  intro FM Lκ r
  have : FiniteDimensional K FM := hfin_FM
  have : IsAbelianGalois K FM := hAb_FM
  have : NeZero M := ⟨hMpos.ne'⟩
  have hFM_le : FM ≤ Lκ := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin K {ζ, θ} (Set.mem_insert ζ {θ})))
  let : Algebra FM Lκ := (IntermediateField.inclusion hFM_le).toAlgebra
  let : IsScalarTower K FM Lκ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ζF : FM := ⟨ζ, IntermediateField.subset_adjoin K {ζ} rfl⟩
  let ζL : Lκ := ⟨ζ, IntermediateField.subset_adjoin K {ζ, θ} (by simp)⟩
  let θL : Lκ := ⟨θ, IntermediateField.subset_adjoin K {ζ, θ} (by simp)⟩
  have hζF : IsPrimitiveRoot ζF M := (IsPrimitiveRoot.map_iff_of_injective FM.val.injective).mp hζ
  have hζL : IsPrimitiveRoot ζL M := (IsPrimitiveRoot.map_iff_of_injective Lκ.val.injective).mp hζ
  have hθL_pow : θL ^ M = algebraMap FM Lκ (algebraMap K FM (κ' : K)) := Subtype.ext hθ
  have hθL_ne : θL ≠ 0 := fun h ↦ by
    have h0 : (θL ^ M : Lκ) = 0 := by rw [h, zero_pow hMpos.ne']
    rw [hθL_pow] at h0
    exact ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr κ'.ne_zero)) h0
  -- `Lκ = FM(θL)` over `FM`.
  have hgen_FM : IntermediateField.adjoin FM ({θL} : Set Lκ) = ⊤ :=
    IntermediateField.toSubfield_injective (subfield_eq_top_of_adjoin_le
      (IntermediateField.adjoin FM ({θL} : Set Lκ)).toSubfield
      (fun a ↦ (IntermediateField.adjoin FM ({θL} : Set Lκ)).algebraMap_mem (algebraMap K FM a))
      (by
        rintro y (rfl | rfl)
        · exact (IntermediateField.adjoin FM ({θL} : Set Lκ)).algebraMap_mem ζF
        · exact IntermediateField.subset_adjoin FM {θL} rfl))
  -- `Lκ` is the splitting field of `(X ^ M - 1) * (X ^ M - C κ')` over `K`, hence finite Galois.
  have hSplit_K : Polynomial.IsSplittingField K Lκ
      ((Polynomial.X ^ M - 1) * (Polynomial.X ^ M - Polynomial.C (κ' : K))) := by
    constructor
    · rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C]
      refine Polynomial.Splits.mul ?_ ?_
      · simpa using X_pow_sub_C_splits_of_isPrimitiveRoot hζL (one_pow M)
      · exact X_pow_sub_C_splits_of_isPrimitiveRoot hζL hθL_pow
    · rw [eq_top_iff]
      have hζ_int : IsIntegral K ζL :=
        IsIntegral.of_pow hMpos (by rw [hζL.pow_eq_one]; exact isIntegral_one)
      have hθ_int : IsIntegral K θL :=
        IsIntegral.of_pow hMpos (by rw [hθL_pow]; exact isIntegral_algebraMap)
      have htop_adjoin : Algebra.adjoin K ({ζL, θL} : Set Lκ) = ⊤ := by
        have hsub : IntermediateField.adjoin K ({ζL, θL} : Set Lκ) = ⊤ :=
          IntermediateField.toSubfield_injective (subfield_eq_top_of_adjoin_le
            (IntermediateField.adjoin K ({ζL, θL} : Set Lκ)).toSubfield
            (fun a ↦ (IntermediateField.adjoin K ({ζL, θL} : Set Lκ)).algebraMap_mem a)
            (by
              rintro y (rfl | rfl)
              · exact IntermediateField.subset_adjoin K {ζL, θL} (by left; rfl)
              · exact IntermediateField.subset_adjoin K {ζL, θL} (by right; rfl)))
        have halg : (IntermediateField.adjoin K ({ζL, θL} : Set Lκ)).toSubalgebra =
            Algebra.adjoin K ({ζL, θL} : Set Lκ) :=
          IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by
            rintro y (rfl | rfl)
            · exact hζ_int.isAlgebraic
            · exact hθ_int.isAlgebraic)
        rw [← halg, hsub]
        exact IntermediateField.top_toSubalgebra
      rw [← htop_adjoin]
      refine Algebra.adjoin_mono ?_
      have hne_poly :
          ((Polynomial.X ^ M - 1) * (Polynomial.X ^ M - Polynomial.C (κ' : K)) : Polynomial K) ≠
            0 :=
        mul_ne_zero (by simpa using Polynomial.X_pow_sub_C_ne_zero hMpos (1 : K))
          (Polynomial.X_pow_sub_C_ne_zero hMpos (κ' : K))
      rintro y (rfl | rfl)
      · rw [Polynomial.mem_rootSet_of_ne hne_poly]
        simp [hζL.pow_eq_one]
      · rw [Polynomial.mem_rootSet_of_ne hne_poly]
        simp [hθL_pow, ← IsScalarTower.algebraMap_apply K FM Lκ]
  have hfin_Lκ : FiniteDimensional K Lκ := Polynomial.IsSplittingField.finiteDimensional Lκ
    ((Polynomial.X ^ M - 1) * (Polynomial.X ^ M - Polynomial.C (κ' : K)))
  have hNorm_Lκ : Normal K Lκ := Normal.of_isSplittingField
    ((Polynomial.X ^ M - 1) * (Polynomial.X ^ M - Polynomial.C (κ' : K)))
  have hGal_Lκ : IsGalois K Lκ :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom K Ω Lκ.val
      to_normal := hNorm_Lκ }
  have hGal_FM_Lκ : IsGalois FM Lκ :=
    TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζF hθL_pow hgen_FM
  have : FiniteDimensional FM Lκ := FiniteDimensional.right K FM Lκ
  -- Compute `[Lκ : FM] = r` and extract the Kummer generator `g0 ∈ Gal(Lκ / FM)`.
  obtain ⟨g0, -, hd_dvd, hg0_θ⟩ :=
    TauCeti.exists_forall_mem_zpowers_apply_eq hζF hθL_pow hgen_FM
  obtain ⟨c0, -, hc0_eq⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζF hθL_pow hgen_FM
  let d := Module.finrank FM Lκ
  have hr_dvd_M : r ∣ M := orderOf_dvd_of_pow_eq_one (modPowQuot_pow_eq_one M _)
  have hκ'F_ord : orderOf (QuotientGroup.mk (Units.map (algebraMap K FM).toMonoidHom κ') :
      modPowQuot FMˣ M) = r := by
    let φ : modPowQuot Kˣ M →* modPowQuot FMˣ M :=
      modPowQuotMap (Units.map (algebraMap K FM).toMonoidHom) M
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [MonoidHom.mem_ker, modPowQuotMap_mk, QuotientGroup.eq_one_iff, mem_powSubgroup_iff] at hq
      rw [QuotientGroup.eq_one_iff, mem_powSubgroup_iff]
      exact pow_mem_range_algebraMap_cyclo hMpos hModd hζF τ hτ x hq
    rw [← modPowQuotMap_mk (Units.map (algebraMap K FM).toMonoidHom) M κ']
    exact orderOf_injective φ hφ_inj (QuotientGroup.mk κ')
  have hr_dvd_d : r ∣ d := by
    rw [← hκ'F_ord, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      mem_powSubgroup_iff]
    have hc0_ne : c0 ≠ 0 := fun h ↦ by
      have h0 : c0 ^ (M / d) = 0 := by
        rw [h, zero_pow (Nat.div_pos (Nat.le_of_dvd hMpos hd_dvd) Module.finrank_pos).ne']
      rw [hc0_eq] at h0
      exact ((_root_.map_ne_zero _).mpr κ'.ne_zero) h0
    refine ⟨Units.mk0 c0 hc0_ne, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_pow_eq_pow_val]
    change c0 ^ M = (algebraMap K FM (κ' : K)) ^ d
    rw [← hc0_eq, ← pow_mul, Nat.div_mul_cancel hd_dvd]
  have hd_dvd_r : d ∣ r := by
    have hr_pow : (QuotientGroup.mk (Units.map (algebraMap K FM).toMonoidHom κ') :
        modPowQuot FMˣ M) ^ r = 1 := by
      rw [← hκ'F_ord]; exact pow_orderOf_eq_one _
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_powSubgroup_iff] at hr_pow
    obtain ⟨y, hy⟩ := hr_pow
    have hpow_eq : (θL ^ r) ^ M = (algebraMap FM Lκ (y : FM)) ^ M := by
      rw [← pow_mul, mul_comm, pow_mul, hθL_pow, ← map_pow (algebraMap FM Lκ),
        ← map_pow (algebraMap FM Lκ)]
      congr 1
      have hval := congrArg Units.val hy
      simpa [Units.val_pow_eq_pow_val] using hval.symm
    obtain ⟨j, -, hj⟩ := hζL.eq_pow_of_pow_eq_one (ξ := θL ^ r / algebraMap FM Lκ (y : FM)) (by
      rw [div_pow, hpow_eq, div_self (pow_ne_zero M ((_root_.map_ne_zero _).mpr y.ne_zero))])
    have hθr_mem : θL ^ r = algebraMap FM Lκ (ζF ^ j * (y : FM)) := by
      rw [map_mul, map_pow]
      exact (div_eq_iff ((_root_.map_ne_zero _).mpr y.ne_zero)).mp hj.symm
    have hfix : g0 (θL ^ r) = θL ^ r := by rw [hθr_mem, g0.commutes]
    rw [map_pow, hg0_θ, mul_pow, ← map_pow, ← pow_mul] at hfix
    have hone : algebraMap FM Lκ (ζF ^ (M / d * r)) = 1 :=
      mul_right_cancel₀ (pow_ne_zero r hθL_ne) (by rw [hfix, one_mul])
    have hone' : ζF ^ (M / d * r) = 1 := (algebraMap FM Lκ).injective (by rwa [map_one])
    have hMdvd : M ∣ M / d * r := hζF.dvd_of_pow_eq_one _ hone'
    have hMdiv_pos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hMpos hd_dvd) Module.finrank_pos
    rcases hMdvd with ⟨k, hk⟩
    have hmul : (M / d) * (d * k) = (M / d) * r := by
      rw [← mul_assoc, Nat.div_mul_cancel hd_dvd, hk]
    exact ⟨k, (Nat.eq_of_mul_eq_mul_left hMdiv_pos hmul).symm⟩
  have hd_eq_r : d = r := Nat.dvd_antisymm hd_dvd_r hr_dvd_d
  have hinf_eq : (H ⊔ FM) ⊓ Lκ = FM :=
    kummerSubfield_disjoint_abelian hMpos hModd κ' H FM Lκ hFM_le (fun _ ↦ rfl) hζF τ hτ
      hθL_pow hθL_ne hgen_FM hd_dvd
  refine ⟨hFM_le, hfin_Lκ, hGal_Lκ, hr_dvd_M, hinf_eq, g0.restrictScalars K, ?_, ?_⟩
  · intro x
    exact congrArg Subtype.val (g0.commutes x)
  · have hval := congrArg Subtype.val hg0_θ
    change ((g0.restrictScalars K) θL : Ω) = ζ ^ (M / d) * θ at hval
    rwa [hd_eq_r] at hval

/-! ### 4. Gluing the Frobenius Element `γ ∈ Gal(E/K⁺)` and Residual Root-of-Unity Injectivity -/

/-- For a prime `Q` of `𝓞 E` over a prime `q ≠ p`, a primitive `p ^ m`-th root of unity in `𝓞 E`
remains a primitive `p ^ m`-th root of unity in `𝓞 E ⧸ Q`. -/
private lemma isPrimitiveRoot_quot_of_prime_pow {E : Type*} [Field E] [NumberField E]
    {p q m : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (hqp : q ≠ p)
    (Q : Ideal (𝓞 E)) [Q.LiesOver (Ideal.span {(q : ℤ)})]
    {ζO : 𝓞 E} (hζ : IsPrimitiveRoot (algebraMap (𝓞 E) E ζO) (p ^ m)) :
    IsPrimitiveRoot (Ideal.Quotient.mk Q ζO) (p ^ m) := by
  let M := p ^ m
  have hMpos : 0 < M := pow_pos hp.out.pos m
  have hζO_pow : ζO ^ M = 1 :=
    IsFractionRing.injective (𝓞 E) E (by rw [map_pow, map_one, hζ.pow_eq_one])
  -- Prove `(M : 𝓞 E) = ∏ j ∈ Finset.Ico 1 M, (1 - ζO ^ j)`.
  have hprod_M : (M : 𝓞 E) = ∏ j ∈ Finset.Ico 1 M, (1 - ζO ^ j) := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_natCast, map_prod]
    let ζE : E := algebraMap (𝓞 E) E ζO
    have hpoly : (Polynomial.X ^ M - 1 : E[X]) =
        ∏ j ∈ Finset.range M, (Polynomial.X - Polynomial.C (ζE ^ j)) := by
      simpa using X_pow_sub_C_eq_prod hζ hMpos (one_pow M)
    have hsplit : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_insert (by simp), pow_zero, map_one] at hpoly
    have hgeom : (Polynomial.X - 1 : E[X]) * ∑ j ∈ Finset.range M, Polynomial.X ^ j =
        Polynomial.X ^ M - 1 := by
      simpa [mul_comm] using geom_sum_mul (Polynomial.X : E[X]) M
    have hcancel : ∑ j ∈ Finset.range M, (Polynomial.X : E[X]) ^ j =
        ∏ j ∈ Finset.Ico 1 M, (Polynomial.X - Polynomial.C (ζE ^ j)) := by
      have hne : (Polynomial.X - 1 : E[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
      exact mul_left_cancel₀ hne (hgeom.trans hpoly)
    have heval := congrArg (Polynomial.evalRingHom (1 : E)) hcancel
    simp only [map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_prod, map_sub,
      Polynomial.eval_C] at heval
    rw [heval]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, map_one, map_pow]
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← map_pow, hζO_pow, map_one], fun l hl ↦ ?_⟩
  by_contra hndvd
  let r := l % M
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h))
  have hr_lt : r < M := Nat.mod_lt l hMpos
  have hr_pow : (Ideal.Quotient.mk Q ζO) ^ r = 1 := by
    have hdiv := Nat.div_add_mod l M
    have h1 : (Ideal.Quotient.mk Q ζO) ^ l =
        ((Ideal.Quotient.mk Q ζO) ^ M) ^ (l / M) * (Ideal.Quotient.mk Q ζO) ^ r := by
      rw [← pow_mul, ← pow_add, hdiv]
    rw [hl, ← map_pow, hζO_pow, map_one, one_pow, one_mul] at h1
    exact h1.symm
  have hmem_Q : 1 - ζO ^ r ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow, hr_pow, sub_self]
  have hM_mem_Q : (M : 𝓞 E) ∈ Q := by
    rw [hprod_M, ← Finset.mul_prod_erase _ _ (Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩)]
    exact Q.mul_mem_right _ hmem_Q
  have hM_int : ((M : ℤ) : 𝓞 E) ∈ Q := by simpa using hM_mem_Q
  have hM_under : (M : ℤ) ∈ Q.under ℤ := Ideal.mem_comap.mpr hM_int
  have hover : Q.under ℤ = Ideal.span {(q : ℤ)} := (Ideal.LiesOver.over (P := Q)).symm
  rw [hover, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hM_under
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow hM_under))

/-- In the cyclic unit group `(𝓞 K⁺ ⧸ v)ˣ` of order `q - 1` (with `M ∣ q - 1`), an element `u`
is an `M`-th power if and only if `u ^ ((q - 1) / M) = 1`. -/
private lemma exists_pow_eq_iff_pow_div_eq_one_res {p q M : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hq : q.Prime) (hpq : p ∣ q - 1) (hMq : M ∣ q - 1)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (u : (𝓞 (realCyclotomicField p) ⧸ v.asIdeal)ˣ) :
    (∃ y : (𝓞 (realCyclotomicField p) ⧸ v.asIdeal)ˣ, y ^ M = u) ↔
      u ^ ((q - 1) / M) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let e := resEquivZMod hp3 hq hpq v
  let g := kolyPrimRoot q hq
  let u' : (ZMod q)ˣ := Units.map e.toMonoidHom u
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← pow_mul, Nat.mul_div_cancel' hMq]
    apply Units.map_injective (f := e.toMonoidHom) e.injective
    rw [map_pow, map_one]
    have hord := orderOf_dvd_natCard (Units.map e.toMonoidHom y)
    rw [hcard] at hord
    exact orderOf_dvd_iff_pow_eq_one.mp hord
  · intro hpow
    have hpow' : u' ^ ((q - 1) / M) = 1 := by
      dsimp only [u']; rw [← map_pow, hpow, map_one]
    have hlog := kolyPrimRoot_pow_dlog q hq u'
    have hg_pow : g ^ ((kolyDlog q hq u').val * ((q - 1) / M)) = 1 := by
      rw [pow_mul, hlog, hpow']
    have hdvd : q - 1 ∣ (kolyDlog q hq u').val * ((q - 1) / M) := by
      have h1 := orderOf_dvd_of_pow_eq_one hg_pow
      rwa [orderOf_kolyPrimRoot q hq] at h1
    have hdiv_pos : 0 < (q - 1) / M := by
      have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
      exact Nat.div_pos (Nat.le_of_dvd hq1 hMq) (Nat.pos_of_ne_zero (fun h ↦ by
        rw [h, zero_dvd_iff] at hMq; omega))
    have hMdvd : M ∣ (kolyDlog q hq u').val := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : ((q - 1) / M) * (M * t) = ((q - 1) / M) * (kolyDlog q hq u').val :=
        calc ((q - 1) / M) * (M * t) = ((q - 1) / M * M) * t := by ring
          _ = (q - 1) * t := by rw [Nat.div_mul_cancel hMq]
          _ = (kolyDlog q hq u').val * ((q - 1) / M) := ht.symm
          _ = ((q - 1) / M) * (kolyDlog q hq u').val := mul_comm _ _
      exact (Nat.eq_of_mul_eq_mul_left hdiv_pos hmul).symm
    rcases hMdvd with ⟨t, ht⟩
    refine ⟨Units.map e.symm.toMonoidHom (g ^ t), ?_⟩
    apply Units.map_injective (f := e.toMonoidHom) e.injective
    rw [map_pow]
    have hcancel : Units.map e.toMonoidHom (Units.map e.symm.toMonoidHom (g ^ t)) = g ^ t := by
      apply Units.ext; exact e.apply_symm_apply _
    rw [hcancel, ← pow_mul, mul_comm, ← ht, hlog]

/-- Gluing two automorphisms of finite Galois intermediate fields that agree on their intersection
into an automorphism of their compositum `A ⊔ B`. -/
private lemma glue_sup_aut {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (A B : IntermediateField K Ω) [FiniteDimensional K A] [FiniteDimensional K B]
    [IsGalois K A] [IsGalois K B] (σA : Gal(A/K)) (σB : Gal(B/K))
    (hagree : ∀ x : ↥(A ⊓ B),
      (σA ⟨x.1, (inf_le_left : A ⊓ B ≤ A) x.2⟩ : Ω) =
        (σB ⟨x.1, (inf_le_right : A ⊓ B ≤ B) x.2⟩ : Ω)) :
    ∃ γ : Gal((A ⊔ B : IntermediateField K Ω)/K),
      (∀ x : A, (γ ⟨x.1, (le_sup_left : A ≤ A ⊔ B) x.2⟩ : Ω) = (σA x : Ω)) ∧
      (∀ x : B, (γ ⟨x.1, (le_sup_right : B ≤ A ⊔ B) x.2⟩ : Ω) = (σB x : Ω)) := by
  have : FiniteDimensional K (A ⊔ B : IntermediateField K Ω) :=
    IntermediateField.finiteDimensional_sup A B
  have : IsGalois K (A ⊔ B : IntermediateField K Ω) := ⟨⟩
  have hmem : (σA, σB) ∈ (IntermediateField.restrictNormalHomSupProd A B).range := by
    rw [IntermediateField.mem_range_restrictNormalHomSupProd_iff]
    ext x
    have h1 := congrArg Subtype.val
      ((IntermediateField.inclusion (inf_le_left : A ⊓ B ≤ A)).restrictNormalHom_commutes σA x)
    have h2 := congrArg Subtype.val
      ((IntermediateField.inclusion (inf_le_right : A ⊓ B ≤ B)).restrictNormalHom_commutes σB x)
    exact h1.trans ((hagree x).trans h2.symm)
  obtain ⟨γ, hγ⟩ := hmem
  refine ⟨γ, ?_, ?_⟩
  · intro x
    let : Algebra A (A ⊔ B : IntermediateField K Ω) :=
      (IntermediateField.inclusion (le_sup_left : A ≤ A ⊔ B)).toAlgebra
    let : IsScalarTower K A (A ⊔ B : IntermediateField K Ω) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h1 := congrArg Prod.fst hγ
    have h2 := congrArg (fun f : Gal(A/K) ↦ (f x : Ω)) h1
    have h3 := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes γ A x)
    exact h3.symm.trans h2
  · intro x
    let : Algebra B (A ⊔ B : IntermediateField K Ω) :=
      (IntermediateField.inclusion (le_sup_right : B ≤ A ⊔ B)).toAlgebra
    let : IsScalarTower K B (A ⊔ B : IntermediateField K Ω) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h1 := congrArg Prod.snd hγ
    have h2 := congrArg (fun f : Gal(B/K) ↦ (f x : Ω)) h1
    have h3 := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes γ B x)
    exact h3.symm.trans h2

/-- Restricting an arithmetic Frobenius `γ` on a Galois extension `E/K` containing the Hilbert
class field `H` pins the ideal class `v.classGroupMk = c` when `γ|_H = hilbertClassArtinEquiv c`.
-/
private lemma classGroupMk_eq_of_isArithFrobAt {K : Type} [Field K] [NumberField K]
    (E : IntermediateField K (SeparableClosure K))
    (hH_le : hilbertClassField K ≤ E)
    (γ : Gal(E/K)) (c : ClassGroup (𝓞 K))
    (hγ_H : ∀ x : hilbertClassField K,
      (γ ⟨x.1, hH_le x.2⟩ : SeparableClosure K) =
        (hilbertClassArtinEquiv K c x : SeparableClosure K))
    (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [hQlo : Q.LiesOver v.asIdeal]
    (hFrob : IsArithFrobAt (𝓞 K) γ Q) :
    v.classGroupMk = c := by
  let H := hilbertClassField K
  let : Algebra H E := (IntermediateField.inclusion hH_le).toAlgebra
  let : IsScalarTower K H E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hFrob_H := hFrob.restrictNormal (M := H)
  let QH : Ideal (𝓞 H) := Q.under (𝓞 H)
  have : QH.IsPrime := Ideal.IsPrime.comap (algebraMap (𝓞 H) (𝓞 E))
  have : QH.LiesOver v.asIdeal := ⟨by rw [Ideal.under_under Q]; exact hQlo.over⟩
  have hQH_ne_bot : QH ≠ ⊥ := by
    intro hbot
    have h1 : QH.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := QH)).symm
    rw [hbot, Ideal.under_bot] at h1
    exact v.ne_bot h1.symm
  let wH : HeightOneSpectrum (𝓞 H) := ⟨QH, inferInstance, hQH_ne_bot⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) QH := isUnramifiedAt_hilbertClassField K wH
  have hFrob_artin : IsArithFrobAt (𝓞 K) (hilbertClassArtinEquiv K v.classGroupMk) QH := by
    have heq_map : hilbertClassArtinEquiv K v.classGroupMk =
        unramArtinMap (isAdmissibleModulus_rayClassField (Modulus.one K)) v.classGroupMk := by
      obtain ⟨x, hx⟩ := oneEquivClassGroup.surjective v.classGroupMk
      rw [← hx, hilbertClassArtinEquiv_oneEquivClassGroup, unramArtinMap_oneEquivClassGroup,
        rayClassArtinEquiv_apply]
    rw [heq_map]
    exact isArithFrobAt_unramArtinMap_classGroupMk _ v QH
  have hγ_resH : γ.restrictNormal H = hilbertClassArtinEquiv K c := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    have h1 := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes γ H x)
    exact h1.trans (hγ_H x)
  rw [hγ_resH] at hFrob_H
  exact (hilbertClassArtinEquiv K).injective
    (isArithFrobAt_eq_of_isUnramifiedAt hFrob_artin hFrob_H)

/-- An algebraic integer not in `v.asIdeal` has `addVal v = 0`. -/
private lemma addVal_int_eq_zero_of_notMem {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ∉ v.asIdeal) :
    addVal v (algebraMap (𝓞 K) K a) = 0 := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ v.asIdeal.zero_mem)
  rw [addVal_eq_zero_iff_valuation_eq_one v
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0),
    v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
  exact ha

/-- From an arithmetic Frobenius `γ ∈ Gal(E/K⁺)` at `Q ∣ v ∣ q` fixing `ζ_M` and moving `θ`
by `ζ_M ^ (M / r)` (where `θ ^ M = κ' = κ * b ^ M`), deduce `M ∣ q - 1` and
`addOrderOf (eulerPhi M q ... v κ) = r`. -/
private lemma frobenius_div_and_addOrderOf {p q m r : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) (hq : q.Prime) (hqp : q ≠ p) (hr_dvd : r ∣ p ^ m)
    {E : Type*} [Field E] [NumberField E] [Algebra (realCyclotomicField p) E]
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [hv_lo : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (hcard_v : Ideal.absNorm v.asIdeal = q)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [hQlo : Q.LiesOver v.asIdeal]
    (γ : Gal(E/realCyclotomicField p))
    (hFrob : IsArithFrobAt (𝓞 (realCyclotomicField p)) γ Q)
    (κ bU κ' : (realCyclotomicField p)ˣ) (κInt : 𝓞 (realCyclotomicField p))
    (hκ'_mul : κ' = κ * bU ^ (p ^ m))
    (hκ'_eq : (κ' : realCyclotomicField p) = algebraMap (𝓞 (realCyclotomicField p)) _ κInt)
    (hval_κ : addVal v (κ : realCyclotomicField p) = 0)
    (hval_b : addVal v (bU : realCyclotomicField p) = 0)
    (hκInt_nmem : κInt ∉ v.asIdeal)
    {ζE θE : E} (hζE : IsPrimitiveRoot ζE (p ^ m))
    (hγ_ζE : γ ζE = ζE)
    (hθE_pow : θE ^ (p ^ m) = algebraMap (𝓞 (realCyclotomicField p)) E κInt)
    (hγ_θE : γ θE = ζE ^ (p ^ m / r) * θE) :
    ∃ hqM : p ^ m ∣ q - 1,
      addOrderOf (eulerPhi (p ^ m) q hp3 hq
        (dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM) v κ) = r := by
  let K := realCyclotomicField p
  let M := p ^ m
  have hMpos : 0 < M := pow_pos hp.out.pos m
  have hcard_resK : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = q := by
    have hu : Q.under (𝓞 K) = v.asIdeal := hQlo.over.symm
    rw [hu, ← hcard_v, Ideal.absNorm_apply]
    rfl
  let ζO : 𝓞 E :=
    ⟨ζE, IsIntegral.of_pow hMpos (by rw [hζE.pow_eq_one]; exact isIntegral_one)⟩
  have : Q.LiesOver (Ideal.span {(q : ℤ)}) := Ideal.LiesOver.trans Q v.asIdeal _
  have hζ_quot : IsPrimitiveRoot (Ideal.Quotient.mk Q ζO) M :=
    isPrimitiveRoot_quot_of_prime_pow hq hqp Q hζE
  have hγ_ζO : γ • ζO = ζO := IsFractionRing.injective (𝓞 E) E hγ_ζE
  have hqM : M ∣ q - 1 := by
    have hfr := hFrob.mk_apply ζO
    change Ideal.Quotient.mk Q (γ • ζO) = _ at hfr
    rw [hγ_ζO, hcard_resK] at hfr
    have hpow_q1 : (Ideal.Quotient.mk Q ζO) ^ (q - 1) = 1 := by
      have hne : Ideal.Quotient.mk Q ζO ≠ 0 := hζ_quot.ne_zero hMpos.ne'
      apply mul_right_cancel₀ hne
      rw [← pow_succ, Nat.sub_add_cancel hq.pos, ← hfr, one_mul]
    exact hζ_quot.dvd_of_pow_eq_one (q - 1) hpow_q1
  refine ⟨hqM, ?_⟩
  let hpq : p ∣ q - 1 := dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM
  let θO : 𝓞 E := ⟨θE, IsIntegral.of_pow hMpos (by
    rw [hθE_pow]
    exact NumberField.RingOfIntegers.isIntegral_coe (algebraMap (𝓞 K) (𝓞 E) κInt))⟩
  have hθO_pow : θO ^ M = algebraMap (𝓞 K) (𝓞 E) κInt := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_pow, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E]
    exact hθE_pow
  have hγ_θO : γ • θO = ζO ^ (M / r) * θO := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_mul, map_pow]
    exact hγ_θE
  have hθO_nmem : θO ∉ Q := fun hmem ↦ by
    have hpow_mem : algebraMap (𝓞 K) (𝓞 E) κInt ∈ Q := by
      rw [← hθO_pow]
      rcases Nat.exists_eq_succ_of_ne_zero hMpos.ne' with ⟨t, ht⟩
      rw [ht, pow_succ]
      exact Q.mul_mem_left _ hmem
    exact hκInt_nmem (by rw [hQlo.over, Ideal.mem_comap]; exact hpow_mem)
  have hmk_ω : (Ideal.Quotient.mk Q ζO) ^ (M / r) =
      (Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 E) κInt)) ^ ((q - 1) / M) := by
    have hfr := hFrob.mk_apply θO
    change Ideal.Quotient.mk Q (γ • θO) = _ at hfr
    rw [hγ_θO, hcard_resK, map_mul, map_pow] at hfr
    have hq_decomp : q = M * ((q - 1) / M) + 1 := by
      rw [Nat.mul_div_cancel' hqM, Nat.sub_add_cancel hq.pos]
    have hrhs : (Ideal.Quotient.mk Q θO) ^ q =
        (Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 E) κInt)) ^ ((q - 1) / M) *
          Ideal.Quotient.mk Q θO := by
      conv_lhs => rw [hq_decomp]
      rw [pow_succ, pow_mul, ← map_pow, hθO_pow]
    rw [hrhs] at hfr
    have hθ_mk_ne : Ideal.Quotient.mk Q θO ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact mul_right_cancel₀ hθ_mk_ne hfr
  let ιQ : 𝓞 K ⧸ v.asIdeal →+* 𝓞 E ⧸ Q :=
    Ideal.Quotient.lift v.asIdeal
      ((Ideal.Quotient.mk Q).comp (algebraMap (𝓞 K) (𝓞 E)))
      (fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        rw [hQlo.over, Ideal.mem_comap] at hx
        exact hx)
  have hιQ_inj : Function.Injective ιQ := by
    have : v.asIdeal.IsMaximal := v.isMaximal
    let _ := Ideal.Quotient.field v.asIdeal
    exact RingHom.injective ιQ
  have hval_κ' : addVal v (κ' : K) = 0 := by
    rw [hκ'_eq]; exact addVal_int_eq_zero_of_notMem v hκInt_nmem
  have hres_κ'_pow : (resUnit v κ' hval_κ') ^ ((q - 1) / M) =
      (resUnit v κ hval_κ) ^ ((q - 1) / M) := by
    have hbM_val : addVal v (((bU ^ M : Kˣ) : K)) = 0 := by
      rw [Units.val_pow_eq_pow_val, addVal_pow, hval_b, mul_zero]
    rw [resUnit_congr v hκ'_mul hval_κ' (by
        rw [Units.val_mul, addVal_mul v κ.ne_zero (Units.ne_zero _), hval_κ, hbM_val, add_zero]),
      resUnit_mul v hval_κ hbM_val, resUnit_pow v bU hval_b M hbM_val, mul_pow, ← pow_mul,
      Nat.mul_div_cancel' hqM]
    have hb_one : (resUnit v bU hval_b) ^ (q - 1) = 1 := by
      have : Fact q.Prime := ⟨hq⟩
      let e := resEquivZMod hp3 hq hpq v
      apply Units.map_injective (f := e.toMonoidHom) e.injective
      rw [map_pow, map_one]
      have hord := orderOf_dvd_natCard (Units.map e.toMonoidHom (resUnit v bU hval_b))
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hord
      exact orderOf_dvd_iff_pow_eq_one.mp hord
    rw [hb_one, mul_one]
  have hres_ord : orderOf ((resUnit v κ hval_κ) ^ ((q - 1) / M)) = r := by
    have hmap_eq : ιQ ((((resUnit v κ hval_κ) ^ ((q - 1) / M) :
        (𝓞 K ⧸ v.asIdeal)ˣ) : 𝓞 K ⧸ v.asIdeal)) =
        (Ideal.Quotient.mk Q ζO) ^ (M / r) := by
      rw [← hres_κ'_pow, Units.val_pow_eq_pow_val, map_pow, resUnit_of_int v κ' hκ'_eq hval_κ']
      exact hmk_ω.symm
    have hω_prim : IsPrimitiveRoot ((Ideal.Quotient.mk Q ζO) ^ (M / r)) r := by
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h ↦ by
        rw [h, zero_dvd_iff] at hr_dvd; exact hMpos.ne' hr_dvd)
      have h1 := hζ_quot.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hMpos hr_dvd) hr_pos).ne'
        (Nat.div_dvd_of_dvd hr_dvd)
      rwa [Nat.div_div_self hr_dvd hMpos.ne'] at h1
    rw [← orderOf_units, ← orderOf_injective ιQ.toMonoidHom hιQ_inj]
    change orderOf (ιQ _) = r
    rw [hmap_eq, ← hω_prim.eq_orderOf]
  have hiff : ∀ k : ℕ, k • eulerPhi M q hp3 hq hpq v κ = 0 ↔ r ∣ k := fun k ↦ by
    rw [nsmul_eq_mul, eulerPhi_nsmul_eq_zero_iff hp3 hq hpq hqM v κ hval_κ k,
      exists_pow_eq_iff_pow_div_eq_one_res hp3 hq hpq hqM v,
      ← pow_mul, mul_comm, pow_mul, ← hres_ord, orderOf_dvd_iff_pow_eq_one]
  exact Nat.dvd_antisymm
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((hiff r).mpr dvd_rfl))
    ((hiff _).mp (addOrderOf_nsmul_eq_zero _))

/-! ### 5. Main Chebotarev Selection Theorem for Kolyvagin Primes -/

/-- Abstract Chebotarev selection over an opaque number field `K` inside a `p`-th cyclotomic
extension `Kcyc/ℚ` fixed by an involution `cKcyc` inverting `ζ_p`. -/
private lemma exists_prime_chebotarev_abstract {p : ℕ} [hp : Fact p.Prime]
    {m : ℕ} (hm : 1 ≤ m) (hModd : Odd (p ^ m))
    {K Kcyc : Type} [Field K] [NumberField K] [Field Kcyc] [NumberField Kcyc]
    [Algebra K Kcyc] [IsScalarTower ℚ K Kcyc] [IsCyclotomicExtension {p} ℚ Kcyc]
    (cKcyc : Gal(Kcyc/ℚ))
    (hc_fix : ∀ r : K, cKcyc (algebraMap K Kcyc r) = algebraMap K Kcyc r)
    (hc_ζp : cKcyc (IsCyclotomicExtension.zeta p ℚ Kcyc) =
      (IsCyclotomicExtension.zeta p ℚ Kcyc)⁻¹)
    (c : ClassGroup (𝓞 K)) (κ : Kˣ) (S : Finset ℕ) :
    ∃ (q : ℕ) (_ : q.Prime) (_ : q ≠ p) (_ : q ∉ S)
      (v : HeightOneSpectrum (𝓞 K)) (_ : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}))
      (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (Q : Ideal (𝓞 E)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal)
      (γ : Gal(E/K)) (_ : IsArithFrobAt (𝓞 K) γ Q)
      (bU κ' : Kˣ) (κInt : 𝓞 K) (ζE θE : E),
      Ideal.absNorm v.asIdeal = q ∧
      v.classGroupMk = c ∧
      κ' = κ * bU ^ (p ^ m) ∧
      (κ' : K) = algebraMap (𝓞 K) K κInt ∧
      addVal v (κ : K) = 0 ∧
      addVal v (bU : K) = 0 ∧
      κInt ∉ v.asIdeal ∧
      IsPrimitiveRoot ζE (p ^ m) ∧
      γ ζE = ζE ∧
      θE ^ (p ^ m) = algebraMap (𝓞 K) E κInt ∧
      γ θE = ζE ^ (p ^ m / orderOf (QuotientGroup.mk κ : modPowQuot Kˣ (p ^ m))) * θE ∧
      orderOf (QuotientGroup.mk κ : modPowQuot Kˣ (p ^ m)) ∣ p ^ m := by
  let Ω := SeparableClosure K
  let M := p ^ m
  have hMpos : 0 < M := pow_pos hp.out.pos m
  have : NeZero M := ⟨hMpos.ne'⟩
  -- Step 1: Clear denominators of `κ` to obtain integral `κInt : 𝓞 K` and `κ' = κ * b ^ M`.
  obtain ⟨a, b, hb_ne, hκ_div⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (κ : K)
  have ha_ne : a ≠ 0 := by
    intro h0
    have : (κ : K) = 0 := by rw [← hκ_div, h0, map_zero, zero_div]
    exact κ.ne_zero this
  have hb_ne0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_ne
  have hb_alg_ne : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hb_ne0
  let bU : Kˣ := Units.mk0 (algebraMap (𝓞 K) K b) hb_alg_ne
  let κInt : 𝓞 K := a * b ^ (M - 1)
  let κ' : Kˣ := κ * bU ^ M
  have hκ'_eq : (κ' : K) = algebraMap (𝓞 K) K κInt := by
    dsimp only [κ', κInt, bU]
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, ← hκ_div, map_mul, map_pow]
    have hM1 : (algebraMap (𝓞 K) K b) ^ M =
        algebraMap (𝓞 K) K b * (algebraMap (𝓞 K) K b) ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hMpos]
    rw [hM1, div_mul_eq_mul_div, ← mul_assoc, mul_comm (algebraMap (𝓞 K) K a), mul_assoc,
      mul_div_cancel_left₀ _ hb_alg_ne]
  have hκ'_mk : (QuotientGroup.mk κ' : modPowQuot Kˣ M) = QuotientGroup.mk κ := by
    rw [QuotientGroup.eq, mem_powSubgroup_iff]
    exact ⟨bU⁻¹, by dsimp only [κ']; rw [inv_pow]; group⟩
  let r : ℕ := orderOf (QuotientGroup.mk κ : modPowQuot Kˣ M)
  have hr_eq : orderOf (QuotientGroup.mk κ' : modPowQuot Kˣ M) = r := by rw [hκ'_mk]
  -- Step 2: Construct `F_M = K(ζ_M)`, `L_κ = K(ζ_M, θ)`, and `Etot = (H ⊔ F_M) ⊔ L_κ`.
  obtain ⟨ζ, hζ⟩ := exists_primRoot_sepClosure (K := K) (p := p) (m := m)
  obtain ⟨hCyc_FM, hfin_FM, hAb_FM, τ, hτ⟩ :=
    cycloSubfield_props (K := K) (Kcyc := Kcyc) hm cKcyc hc_fix hc_ζp hζ
  let H : IntermediateField K Ω := hilbertClassField K
  let FM : IntermediateField K Ω := IntermediateField.adjoin K {ζ}
  have : FiniteDimensional K H := finiteDimensional_rayClassField (Modulus.one K)
  have hH_inf_FM : H ⊓ FM = ⊥ :=
    inf_eq_bot_of_unramified_and_cyclo (p := p) hm H FM (isUnramifiedAt_hilbertClassField K)
  have hκ'_Ω_ne : algebraMap K Ω (κ' : K) ≠ 0 := (_root_.map_ne_zero _).mpr κ'.ne_zero
  have hdeg_κ' : (Polynomial.X ^ M - Polynomial.C (algebraMap K Ω (κ' : K))).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hMpos]; exact Nat.cast_ne_zero.mpr hMpos.ne'
  have hsep_κ' : (Polynomial.X ^ M - Polynomial.C (algebraMap K Ω (κ' : K))).Separable :=
    Polynomial.separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hMpos.ne') hκ'_Ω_ne
  obtain ⟨θ, hθ_root⟩ := IsSepClosed.exists_root _ hdeg_κ' hsep_κ'
  have hθ : θ ^ M = algebraMap K Ω (κ' : K) := by
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using hθ_root
  let Lκ : IntermediateField K Ω := IntermediateField.adjoin K {ζ, θ}
  obtain ⟨hFM_le, hfin_Lκ, hGal_Lκ, hr_dvd_M, hHFM_inf_Lκ, h0, hh0_FM, hh0_θ⟩ :=
    kummerSubfield_props hMpos hModd hζ κ' hθ H hfin_FM hAb_FM τ hτ
  rw [hr_eq] at hr_dvd_M hh0_θ
  let HFM : IntermediateField K Ω := H ⊔ FM
  let Etot : IntermediateField K Ω := HFM ⊔ Lκ
  have : FiniteDimensional K HFM := IntermediateField.finiteDimensional_sup H FM
  have : FiniteDimensional K Etot := IntermediateField.finiteDimensional_sup HFM Lκ
  have : NumberField Etot := NumberField.of_module_finite K Etot
  have : IsGalois K HFM := ⟨⟩
  have : IsGalois K Etot := ⟨⟩
  -- Step 3: Glue `hilbertClassArtinEquiv K c`, `1` on `FM`, and `h0` on `Lκ`.
  obtain ⟨γ1, hγ1_H, hγ1_FM⟩ :=
    glue_sup_aut H FM (hilbertClassArtinEquiv K c) 1 (fun x ↦ by
      have hx_bot : (x : Ω) ∈ (⊥ : IntermediateField K Ω) := hH_inf_FM ▸ x.2
      obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hx_bot
      have hxkH : (⟨x.1, (inf_le_left : H ⊓ FM ≤ H) x.2⟩ : H) = algebraMap K H k :=
        Subtype.ext hk.symm
      have hxkF : (⟨x.1, (inf_le_right : H ⊓ FM ≤ FM) x.2⟩ : FM) = algebraMap K FM k :=
        Subtype.ext hk.symm
      rw [hxkH, hxkF, AlgEquiv.commutes, AlgEquiv.commutes]
      rfl)
  obtain ⟨γ, hγ_HFM, hγ_Lκ⟩ := glue_sup_aut HFM Lκ γ1 h0 (fun x ↦ by
    have hx_FM : (x : Ω) ∈ FM := by
      change (x : Ω) ∈ IntermediateField.adjoin K ({ζ} : Set Ω)
      rw [← hHFM_inf_Lκ]
      exact x.2
    exact (hγ1_FM ⟨x.1, hx_FM⟩).trans (hh0_FM ⟨x.1, hx_FM⟩).symm)
  -- Step 4: Apply Chebotarev to pick a degree-1 prime `v` avoiding `p`, `S`, `a`, `b`.
  let Pset := NumberField.Chebotarev.frobeniusPrimeSet K Etot (ConjClasses.mk γ) ∩
    (higherDegreePrimes K)ᶜ
  have hPset_inf : Pset.Infinite := by
    have hdens := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet K Etot
      (ConjClasses.mk γ)
    have hdens' := TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff.mpr hdens
    exact hdens'.infinite
      ((ConjClasses.mk γ).card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  let Spos : Finset ℕ := S.filter (· ≠ 0)
  let B : Set (HeightOneSpectrum (𝓞 K)) :=
    ↑(primesDividing K (p : ℤ) (Int.natCast_ne_zero.mpr hp.out.ne_zero)) ∪
    (⋃ ℓ ∈ (Spos : Set ℕ),
      {v : HeightOneSpectrum (𝓞 K) | (rationalPrimeBelow v : ℤ) ∣ (ℓ : ℤ)}) ∪
    {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {a}} ∪
    {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {b}}
  have hB_fin : B.Finite := by
    refine (((Finset.finite_toSet _).union ?_).union ?_).union ?_
    · refine Spos.finite_toSet.biUnion fun ℓ hℓ ↦ ?_
      have hℓ0 : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Finset.mem_filter.mp hℓ).2
      exact (Finset.finite_toSet (primesDividing K (ℓ : ℤ) hℓ0)).subset fun v hv ↦ by
        exact Finset.mem_coe.mpr ((mem_primesDividing hℓ0 v).mpr hv)
    · exact Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr ha_ne)
    · exact Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hb_ne0)
  obtain ⟨v, hvP, hvB⟩ := (hPset_inf.sdiff hB_fin).nonempty
  obtain ⟨hv_frob, hv_deg1⟩ := hvP
  -- Step 5: Read off `q = Ideal.absNorm v.asIdeal`, `q.Prime`, `q ≠ p`, `q ∉ S`, valuations.
  let q : ℕ := Ideal.absNorm v.asIdeal
  have hq : q.Prime := not_not.mp ((mem_higherDegreePrimes_iff_not_prime_absNorm).not.mp hv_deg1)
  have hq_eq_below : rationalPrimeBelow v = q := by
    have hpow := absNorm_eq_rationalPrimeBelow_pow v
    have hdeg_le : Ideal.inertiaDeg v.asIdeal ℤ ≤ 1 := by
      have : ¬ 1 < Ideal.inertiaDeg v.asIdeal ℤ := mem_higherDegreePrimes.not.mp hv_deg1
      omega
    have hdeg_eq : Ideal.inertiaDeg v.asIdeal ℤ = 1 :=
      le_antisymm hdeg_le (Ideal.inertiaDeg_pos v.asIdeal ℤ)
    simpa [q, hdeg_eq] using hpow.symm
  have hv_lo : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    ⟨by rw [under_eq_span_rationalPrimeBelow v, hq_eq_below]⟩
  have hqp : q ≠ p := by
    intro heq
    apply hvB
    left; left; left
    rw [Finset.mem_coe, mem_primesDividing, hq_eq_below, heq]
  have hqS : q ∉ S := by
    intro hmem
    apply hvB
    left; left; right
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmem, hq.ne_zero⟩) (by simp [hq_eq_below])
  have ha_nmem : a ∉ v.asIdeal := by
    intro hmem; apply hvB; left; right; exact Ideal.dvd_span_singleton.mpr hmem
  have hb_nmem : b ∉ v.asIdeal := by
    intro hmem; apply hvB; right; exact Ideal.dvd_span_singleton.mpr hmem
  have hval_a : addVal v (algebraMap (𝓞 K) K a) = 0 := addVal_int_eq_zero_of_notMem v ha_nmem
  have hval_b : addVal v (algebraMap (𝓞 K) K b) = 0 := addVal_int_eq_zero_of_notMem v hb_nmem
  have hval_κ : addVal v (κ : K) = 0 := by
    have ha_alg_ne : algebraMap (𝓞 K) K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha_ne
    rw [← hκ_div, addVal_div v ha_alg_ne hb_alg_ne, hval_a, hval_b, sub_self]
  have hκInt_nmem : κInt ∉ v.asIdeal := fun hmem ↦ by
    rcases v.isPrime.mem_or_mem hmem with ha | hbpow
    · exact ha_nmem ha
    · exact hb_nmem (v.isPrime.mem_of_pow_mem (M - 1) hbpow)
  -- Step 6: Extract `Qtot` over `v` and package the Galois/Frobenius data.
  obtain ⟨Qtot, hFrob_tot⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  have : Qtot.1.IsPrime := Qtot.2.1
  have : Qtot.1.LiesOver v.asIdeal := Qtot.2.2
  have hH_HFM : H ≤ HFM := le_sup_left
  have hFM_HFM : FM ≤ HFM := le_sup_right
  have hHFM_Etot : HFM ≤ Etot := le_sup_left
  have hLκ_Etot : Lκ ≤ Etot := le_sup_right
  have hv_class : v.classGroupMk = c :=
    classGroupMk_eq_of_isArithFrobAt Etot (hH_HFM.trans hHFM_Etot) γ c
      (fun x ↦ (hγ_HFM ⟨x.1, hH_HFM x.2⟩).trans (hγ1_H x)) v Qtot.1 hFrob_tot
  have hζ_mem : ζ ∈ Etot :=
    hHFM_Etot (hFM_HFM (IntermediateField.subset_adjoin K {ζ} rfl))
  have hθ_mem : θ ∈ Etot :=
    hLκ_Etot (IntermediateField.subset_adjoin K {ζ, θ} (by simp))
  let ζE : Etot := ⟨ζ, hζ_mem⟩
  let θE : Etot := ⟨θ, hθ_mem⟩
  have hζE : IsPrimitiveRoot ζE M :=
    (IsPrimitiveRoot.map_iff_of_injective Etot.val.injective).mp hζ
  have hγ_ζE : γ ζE = ζE := Subtype.ext (
    (hγ_HFM ⟨ζ, hFM_HFM (IntermediateField.subset_adjoin K {ζ} rfl)⟩).trans
      (hγ1_FM ⟨ζ, IntermediateField.subset_adjoin K {ζ} rfl⟩))
  have hθE_pow : θE ^ M = algebraMap (𝓞 K) Etot κInt := Subtype.ext (by
    change θ ^ M = algebraMap K Ω (algebraMap (𝓞 K) K κInt); rw [hθ, hκ'_eq])
  have hγ_θE : γ θE = ζE ^ (M / r) * θE := Subtype.ext (
    (hγ_Lκ ⟨θ, IntermediateField.subset_adjoin K {ζ, θ} (by simp)⟩).trans hh0_θ)
  exact ⟨q, hq, hqp, hqS, v, hv_lo, Etot, inferInstance, inferInstance, inferInstance,
    Qtot.1, Qtot.2.1, Qtot.2.2, γ, hFrob_tot, bU, κ', κInt, ζE, θE,
    rfl, hv_class, rfl, hκ'_eq, hval_κ, hval_b, hκInt_nmem, hζE, hγ_ζE, hθE_pow, hγ_θE, hr_dvd_M⟩

/-- **Chebotarev selection of Kolyvagin primes**: given an ideal class `c ∈ Cl(K⁺)`, a unit
`κ ∈ (K⁺)ˣ`, `m ≥ 1`, and a finite set `S` of natural numbers, there exists a rational prime
`q ∉ S ∪ {p}` with `p ^ m ∣ q - 1` and a prime `v` of `𝓞 K⁺` lying over `(q : ℤ)` such that
`v.classGroupMk = c`, `addVal v κ = 0`, and `addOrderOf (eulerPhi (p ^ m) q ... v κ)` equals
`orderOf ([κ] : modPowQuot (K⁺)ˣ (p ^ m))`. -/
theorem exists_prime_chebotarev_koly {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) (c : ClassGroup (𝓞 (realCyclotomicField p)))
    (κ : (realCyclotomicField p)ˣ) (S : Finset ℕ) :
    ∃ (q : ℕ) (hq : q.Prime) (_ : q ≠ p) (_ : q ∉ S) (hqM : p ^ m ∣ q - 1)
      (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
      (_ : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})),
      v.classGroupMk = c ∧
      addVal v (κ : realCyclotomicField p) = 0 ∧
      addOrderOf (eulerPhi (p ^ m) q hp3 hq
        (dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM) v κ) =
        orderOf (QuotientGroup.mk κ : modPowQuot (realCyclotomicField p)ˣ (p ^ m)) := by
  have hModd : Odd (p ^ m) := (hp.out.odd_of_ne_two (by omega)).pow
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hc_ζp : cyclotomicComplexConj p (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
      (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))⁻¹ := by
    let ζp := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
    have hζp : IsPrimitiveRoot ζp p := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
    have h1 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (CyclotomicField p ℚ)
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos) (cyclotomicComplexConj p) hζp.pow_eq_one
    have heq_aut : IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ)
        (Polynomial.cyclotomic.irreducible_rat hp.out.pos) (cyclotomicComplexConj p) = -1 := by
      rw [cyclotomicComplexConj_eq]; exact MulEquiv.apply_symm_apply _ _
    rw [heq_aut] at h1
    have hval : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
      have : ((-1 : (ZMod p)ˣ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [Units.val_neg, Units.val_one, Nat.cast_sub hp.out.pos, ZMod.natCast_self, Nat.cast_one,
          zero_sub]
      rw [this, ZMod.val_natCast_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]
    rw [h1, hval]
    have hζp_ne : ζp ≠ 0 := hζp.ne_zero hp.out.ne_zero
    apply mul_right_cancel₀ hζp_ne
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hζp.pow_eq_one, inv_mul_cancel₀ hζp_ne]
  obtain ⟨q, hq, hqp, hqS, v, hv_lo, E, hFE, hNFE, hAE, Q, hQp, hQlo, γ, hFrob, bU, κ', κInt,
      ζE, θE, hcard_v, hv_class, hκ'_mul, hκ'_eq, hval_κ, hval_b, hκInt_nmem, hζE, hγ_ζE,
      hθE_pow, hγ_θE, hr_dvd⟩ :=
    exists_prime_chebotarev_abstract (K := realCyclotomicField p) (Kcyc := CyclotomicField p ℚ)
      hm hModd (cyclotomicComplexConj p)
      (fun r ↦ r.2 ⟨cyclotomicComplexConj p, Subgroup.mem_zpowers _⟩) hc_ζp c κ S
  obtain ⟨hqM, haddOrd⟩ := frobenius_div_and_addOrderOf hp3 hm hq hqp hr_dvd v hcard_v Q γ hFrob
    κ bU κ' κInt hκ'_mul hκ'_eq hval_κ hval_b hκInt_nmem hζE hγ_ζE hθE_pow hγ_θE
  exact ⟨q, hq, hqp, hqS, hqM, v, hv_lo, hv_class, hval_κ, haddOrd⟩

end Iwasawa
