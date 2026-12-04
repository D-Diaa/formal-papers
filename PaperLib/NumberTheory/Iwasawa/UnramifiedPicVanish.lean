/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PicardGroup
public import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
public import PaperLib.NumberTheory.Iwasawa.UnramifiedCohomologicalDimension
public import PaperLib.NumberTheory.Iwasawa.UnramifiedUnits
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.ClassGroup.Extension
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.SInteger.Factorization
import TauCeti.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Principalization and Primary Picard Vanishing in Maximal $S$-Ramified Extensions

For a number field $F$, prime $\ell$, set $S$ of finite primes of $\mathcal{O}_F$ containing all
primes above $\ell$, and subset $T \subseteq S$, this module proves under standard Lean axioms:
1. **Directed-union class-group isomorphism** (`directLimitClassGroupEquiv`):
   $\varinjlim_i \mathrm{Cl}(R_i) \simeq \mathrm{Cl}(\bigcup_i R_i)$.
2. **Away-from-$\ell$ integers & finite integral closures** (`awayEquivPrimesAboveInteger`,
   `integralClosure_integer_eq_primesAbovePullback`): $\mathcal{O}_K[1/\ell] \simeq
   \mathcal{O}_{K, S_\ell(K)}$ and $\mathrm{Int}(\mathcal{O}_{F, T}, L) = \mathcal{O}_{L, T_L}$.
3. **Principalization of $\ell$-power torsion ideals** (`exists_principal_extended_fractionalIdeal`,
   `exists_principal_extended_ringOfIntegers_ideal`, `exists_principal_extended_away_ideal`): every
   $\ell^m$-torsion ideal or class of $\mathcal{O}_{L, T_L}$, $\mathcal{O}_L$, or
   $\mathcal{O}_L[1/\ell]$ over $L \in \mathcal{E}_{F, S}$ principalizes in some $L' \ge L$.
4. **Primary Picard vanishing & unique $\ell^m$-divisibility**
   (`pow_primePow_bijective_pic_sMaximalIntegralClosure`,
   `subsingleton_torsion_pic_sMaximalIntegralClosure`, `subsingleton_torsion_pic_awayMaximal`):
   $x \mapsto x^{\ell^m}$ is bijective on $\mathrm{Pic}(\mathrm{Int}(\mathcal{O}_{F, T},
   F_S^{\mathrm{sep}}))$ and $\varinjlim_L \mathrm{Cl}(\mathcal{O}_{L, T_L})$.
5. **Transport to $F_S \subseteq \overline{F}$ & odd-prime acyclicity**
   (`maximalUnramifiedSepEquivUnramifiedOutside`,
   `mem_unramifiedOutsideIntegralClosure_iff_isLocallyIntegralAt`,
   `pow_primePow_bijective_pic_unramifiedOutsideIntegralClosure`,
   `subsingleton_continuousCohomology_sClosureRootsAdd_of_odd_prime`).

## References
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter II, §2.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften 323, Springer, 2008, Chapter VIII, §3.

## Tags
principalization, class group, Picard group, maximal unramified extension, directed colimit
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open scoped NumberField Pointwise nonZeroDivisors PaperLib.NumberTheory.Iwasawa

namespace PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish

universe u v

/-! ### 1. Class Groups and Picard Groups of Directed Unions of Domains -/

section DirectedUnionClassGroup

private lemma classGroup_map_congr {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] {f g : A →+* B} (hf : Function.Injective f) (hg : Function.Injective g)
    (h : f = g) (x : ClassGroup A) : ClassGroup.map f hf x = ClassGroup.map g hg x := by
  subst h; rfl

private lemma classGroup_map_conj_eq {A B C D : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [CommRing C] [IsDomain C] [CommRing D] [IsDomain D] (e₁ : A ≃+* C) (e₂ : B ≃+* D)
    (f : A →+* B) (hf : Function.Injective f) (g : C →+* D) (hg : Function.Injective g)
    (hcomm : e₂.toRingHom.comp f = g.comp e₁.toRingHom) (x : ClassGroup A) :
    ClassGroup.mulEquiv e₂ (ClassGroup.map f hf x) =
      ClassGroup.map g hg (ClassGroup.mulEquiv e₁ x) := by
  simp only [ClassGroup.mulEquiv_apply, ClassGroup.map_map]; exact classGroup_map_congr _ _ hcomm x

private lemma classGroup_map_eq_extendedHom {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] (f : A →+* B) (hf : Function.Injective f)
    (hEq : f = algebraMap A B) (c : ClassGroup A) :
    ClassGroup.map f hf c = ClassGroup.extendedHom A B c := by
  subst hEq; induction c using QuotientGroup.induction_on with
  | H α => rw [ClassGroup.map_quotientMk, ClassGroup.extendedHom_quotientMk]

private lemma classGroup_map_mk_eq_one {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra B L]
    [IsFractionRing B L] (f : A →+* B) (hf : Function.Injective f) (I : (FractionalIdeal A⁰ K)ˣ)
    (η : Lˣ) (hη : FractionalIdeal.extended L
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf) (I : FractionalIdeal A⁰ K) =
      FractionalIdeal.spanSingleton B⁰ (η : L)) : ClassGroup.map f hf (ClassGroup.mk K I) = 1 := by
  let : Algebra A B := f.toAlgebra
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  rw [classGroup_map_eq_extendedHom f hf rfl, ClassGroup.extendedHom_mk_of_isFractionRing (L := L),
    ClassGroup.mk_eq_one_iff_exists]
  exact ⟨η, Units.ext (by rw [coe_toPrincipalIdeal, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]; exact hη.symm)⟩

private lemma extended_eq_spanSingleton_of_pow_eq {A B K L : Type*} [CommRing A]
    [CommRing B] [IsDedekindDomain B] [Field K] [Algebra A K] [IsFractionRing A K] [Field L]
    [Algebra B L] [IsFractionRing B L] (f : A →+* B) (hf : Function.Injective f) (g : K →+* L)
    (hg : ∀ a : A, g (algebraMap A K a) = algebraMap B L (f a)) {n : ℕ} (hn : n ≠ 0)
    (I : (FractionalIdeal A⁰ K)ˣ) (a : Kˣ) (η : Lˣ) (ha : toPrincipalIdeal A K a = I ^ n)
    (hη : (η : L) ^ n = g (a : K)) :
    FractionalIdeal.extended L (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf)
      (I : FractionalIdeal A⁰ K) = FractionalIdeal.spanSingleton B⁰ (η : L) := by
  let hf' := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf
  let I' : (FractionalIdeal B⁰ L)ˣ := Units.map (FractionalIdeal.extendedHom' L hf').toMonoidHom I
  have hloc : ∀ z : K, IsLocalization.map (S := K) L f hf' z = g z := fun z ↦ by
    obtain ⟨num, den, _, hnd⟩ := IsFractionRing.div_surjective (A := A) z
    rw [← hnd, map_div₀, IsLocalization.map_eq, IsLocalization.map_eq, map_div₀, hg, hg]
  have hpow : I' ^ n = (toPrincipalIdeal B L η) ^ n := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← map_pow (FractionalIdeal.extendedHom' L hf'), FractionalIdeal.extendedHom'_apply,
      ← Units.val_pow_eq_pow_val, ← ha, coe_toPrincipalIdeal,
      FractionalIdeal.extended_spanSingleton, hloc (a : K), coe_toPrincipalIdeal,
      ← map_pow (FractionalIdeal.spanSingleton B⁰), hη]
  have hunit : I' = toPrincipalIdeal B L η := FractionalIdeal.units_ext_count fun q ↦ by
    have hcnt := congrArg (fun J : (FractionalIdeal B⁰ L)ˣ ↦ FractionalIdeal.count L q J.val) hpow
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow,
      FractionalIdeal.count_pow] at hcnt
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hcnt
  simpa only [I', Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    FractionalIdeal.extendedHom'_apply, coe_toPrincipalIdeal] using congrArg Units.val hunit

private lemma pow_eq_of_coprime_torsion {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* H) (c : G) {r m : ℕ} (hcop : Nat.Coprime r m) (htriv : φ (c ^ r) = 1) :
    (φ (c ^ Nat.gcdB r m)) ^ m = φ c := by
  have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r m + (m : ℤ) * Nat.gcdB r m := by
    have h1 := Nat.gcd_eq_gcd_ab r m; rwa [hcop.gcd_eq_one, Nat.cast_one] at h1
  have hdec : c = (c ^ r) ^ Nat.gcdA r m * (c ^ Nat.gcdB r m) ^ m := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (c ^ Nat.gcdB r m), ← zpow_mul,
      mul_comm (Nat.gcdB r m), ← zpow_add, ← hbez, zpow_one]
  calc (φ (c ^ Nat.gcdB r m)) ^ m
      = (φ (c ^ r)) ^ Nat.gcdA r m * φ ((c ^ Nat.gcdB r m) ^ m) := by
          rw [htriv, one_zpow, one_mul, map_pow]
    _ = φ c := by rw [← map_zpow, ← map_mul, ← hdec]

private lemma exists_fin_sum_mul_eq {A M : Type*} [CommRing A] [CommRing M] [Algebra A M]
    {P Q : Submodule A M} {r : M} (hr : r ∈ P * Q) :
    ∃ (n : ℕ) (x y : Fin n → M), (∀ k, x k ∈ P) ∧ (∀ k, y k ∈ Q) ∧ ∑ k, x k * y k = r := by
  refine Submodule.mul_induction_on hr (fun m hm n hn ↦ ⟨1, fun _ ↦ m, fun _ ↦ n, fun _ ↦ hm,
    fun _ ↦ hn, by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]⟩) ?_
  rintro _ _ ⟨n₁, x₁, y₁, hx₁, hy₁, hs₁⟩ ⟨n₂, x₂, y₂, hx₂, hy₂, hs₂⟩
  refine ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂,
    fun k ↦ Fin.addCases (by simpa only [Fin.append_left] using hx₁)
      (by simpa only [Fin.append_right] using hx₂) k,
    fun k ↦ Fin.addCases (by simpa only [Fin.append_left] using hy₁)
      (by simpa only [Fin.append_right] using hy₂) k, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; rw [hs₁, hs₂]

private lemma exists_unit_inv_fin_sum_eq_one {A K : Type*} [CommRing A] [Field K]
    [Algebra A K] (I : (FractionalIdeal A⁰ K)ˣ) :
    ∃ (n : ℕ) (x y : Fin n → K), (∀ k, x k ∈ I.val) ∧ (∀ k, y k ∈ I⁻¹.val) ∧
      ∑ k, x k * y k = 1 :=
  exists_fin_sum_mul_eq (by
    rw [← FractionalIdeal.coeToSubmodule_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      FractionalIdeal.mem_coeToSubmodule]
    exact (FractionalIdeal.mem_one_iff A⁰).mpr ⟨1, map_one _⟩)

private lemma exists_upper_bound_fin {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {n : ℕ} (i₀ : ι) (f : Fin n → ι) : ∃ j : ι, i₀ ≤ j ∧ ∀ k : Fin n, f k ≤ j := by
  induction n with
  | zero => exact ⟨i₀, le_rfl, fun k ↦ k.elim0⟩
  | succ n ih =>
    obtain ⟨j₁, hj₀, hj₁⟩ := ih (fun k ↦ f k.castSucc)
    obtain ⟨j, hj₁j, hjlast⟩ := exists_ge_ge j₁ (f (Fin.last n))
    exact ⟨j, hj₀.trans hj₁j, fun k ↦ Fin.lastCases hjlast (fun i ↦ (hj₁ i).trans hj₁j) k⟩

private def directLimitMulEquiv {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {G H : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, CommGroup (H i)]
    {f : ∀ i j, i ≤ j → G i →* G j} {g : ∀ i j, i ≤ j → H i →* H j}
    [DirectedSystem G (f · · ·)] [DirectedSystem H (g · · ·)] (e : ∀ i, G i ≃* H i)
    (hcomm : ∀ (i j : ι) (h : i ≤ j) (x : G i), e j (f i j h x) = g i j h (e i x)) :
    DirectLimit G f ≃* DirectLimit H g where
  toFun := DirectLimit.lift f (fun i x ↦ ⟦⟨i, e i x⟩⟧) fun i j h x ↦ by
    rw [hcomm i j h x]; exact DirectLimit.eq_of_le (f := g) ⟨i, e i x⟩ j h
  invFun := DirectLimit.lift g (fun i y ↦ ⟦⟨i, (e i).symm y⟩⟧) fun i j h y ↦ by
    rw [((e j).injective (by rw [MulEquiv.apply_symm_apply, hcomm, MulEquiv.apply_symm_apply]) :
      (e j).symm (g i j h y) = f i j h ((e i).symm y))]
    exact DirectLimit.eq_of_le (f := f) ⟨i, (e i).symm y⟩ j h
  left_inv := DirectLimit.induction _ fun i a ↦ by
    change (⟦⟨i, (e i).symm (e i a)⟩⟧ : DirectLimit G f) = ⟦⟨i, a⟩⟧; rw [MulEquiv.symm_apply_apply]
  right_inv := DirectLimit.induction _ fun i b ↦ by
    change (⟦⟨i, e i ((e i).symm b)⟩⟧ : DirectLimit H g) = ⟦⟨i, b⟩⟧; rw [MulEquiv.apply_symm_apply]
  map_mul' := DirectLimit.induction₂ _ fun i a b ↦ by
    rw [DirectLimit.mul_def, DirectLimit.lift_def, DirectLimit.lift_def, DirectLimit.lift_def,
      map_mul (e i), DirectLimit.mul_def]

private lemma isFractional_finSpan {A F : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] {n : ℕ} (v : Fin n → F) :
    IsFractional A⁰ (Submodule.span A (Set.range v)) := by
  choose a b hb_mem hab using fun k : Fin n ↦ IsFractionRing.div_surjective (A := A) (v k)
  let d : A := ∏ k : Fin n, b k
  refine ⟨d, prod_mem fun k _ ↦ hb_mem k, fun _ hz ↦ Submodule.span_induction ?_
    ⟨0, by rw [map_zero, smul_zero]⟩ (fun _ _ _ _ ⟨rx, hrx⟩ ⟨ry, hry⟩ ↦
      ⟨rx + ry, by rw [map_add, smul_add, hrx, hry]⟩)
    (fun c _ _ ⟨rx, hrx⟩ ↦ ⟨c * rx, by
      rw [map_mul, hrx, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring⟩) hz⟩
  rintro _ ⟨k, rfl⟩
  refine ⟨a k * ∏ l ∈ Finset.univ.erase k, b l, ?_⟩
  have hbk_ne : algebraMap A F (b k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero (hb_mem k))
  rw [Algebra.smul_def, ← hab k, show d = b k * ∏ l ∈ Finset.univ.erase k, b l from
    (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ k)).symm, map_mul, map_mul]
  field_simp [hbk_ne]

/-- Inclusion homomorphism `R i →+* ↥(⨆ k, R k)` into the directed union subring. -/
abbrev directedSubringTopInc {ι : Type v} {K : Type u} [Field K]
    (R : ι → Subring K) (i : ι) : R i →+* ↥(⨆ k, R k : Subring K) := Subring.inclusion (le_iSup R i)

/-- Inclusion homomorphism `R i →+* R j` for `i ≤ j` in a monotone family of subrings of `K`. -/
abbrev directedSubringInc {ι : Type v} [Preorder ι] {K : Type u} [Field K] (R : ι → Subring K)
    (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j) {i j : ι} (hij : i ≤ j) : R i →+* R j :=
  Subring.inclusion (hR hij)

/-- Induced class-group transition homomorphism `ClassGroup (R i) →* ClassGroup (R j)`. -/
def directedClassGroupMap {ι : Type v} [Preorder ι] {K : Type u} [Field K] (R : ι → Subring K)
    (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j) (i j : ι) (hij : i ≤ j) :
    ClassGroup (R i) →* ClassGroup (R j) :=
  ClassGroup.map (directedSubringInc R hR hij) (Subring.inclusion_injective (hR hij))

scoped instance instDirectedSystemClassGroup {ι : Type v} [Preorder ι] {K : Type u} [Field K]
    (R : ι → Subring K) (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j) :
    DirectedSystem (fun i ↦ ClassGroup (R i))
      (fun i j hij ↦ directedClassGroupMap R hR i j hij) where
  map_self _ x := ClassGroup.map_id x
  map_map _ _ _ _ _ x := ClassGroup.map_map _ _ _ _ x

/-- Membership in `⨆ i, R i` for a directed monotone family is membership in some `R i`. -/
theorem mem_iSup_subring_iff {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {K : Type u} [Field K] (R : ι → Subring K) (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j) {x : K} :
    x ∈ (⨆ i, R i : Subring K) ↔ ∃ i : ι, x ∈ R i := by
  let U : Subring K :=
    { carrier := {y | ∃ i : ι, y ∈ R i}
      mul_mem' := fun {a b} ⟨i, hi⟩ ⟨j, hj⟩ ↦
        let ⟨k, hik, hjk⟩ := exists_ge_ge i j; ⟨k, (R k).mul_mem (hR hik hi) (hR hjk hj)⟩
      one_mem' := let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (R i₀).one_mem⟩
      add_mem' := fun {a b} ⟨i, hi⟩ ⟨j, hj⟩ ↦
        let ⟨k, hik, hjk⟩ := exists_ge_ge i j; ⟨k, (R k).add_mem (hR hik hi) (hR hjk hj)⟩
      zero_mem' := let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (R i₀).zero_mem⟩
      neg_mem' := fun {a} ⟨i, hi⟩ ↦ ⟨i, (R i).neg_mem hi⟩ }
  rw [show (⨆ i, R i : Subring K) = U from
    le_antisymm (iSup_le fun i _ hx ↦ ⟨i, hx⟩) (fun _ ⟨i, hx⟩ ↦ le_iSup R i hx)]; exact Iff.rfl

/-- Canonical homomorphism `DirectLimit (ClassGroup (R i)) →* ClassGroup ↥(⨆ i, R i)`. -/
def directLimitClassGroupToTop {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {K : Type u} [Field K] (R : ι → Subring K) (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j) :
    DirectLimit (fun i ↦ ClassGroup (R i)) (directedClassGroupMap R hR) →*
      ClassGroup ↥(⨆ i, R i : Subring K) where
  toFun := DirectLimit.lift (directedClassGroupMap R hR)
    (fun i ↦ ClassGroup.map (directedSubringTopInc R i)
      (Subring.inclusion_injective (le_iSup R i)))
    (fun _ j hij x ↦ (ClassGroup.map_map (directedSubringInc R hR hij) _
      (directedSubringTopInc R j) _ x).symm)
  map_one' := DirectLimit.lift_one _ _
  map_mul' x y := DirectLimit.lift_mul _ _ x y

/-- Evaluation of `directLimitClassGroupToTop` on an element represented at layer `i`. -/
@[scoped simp]
theorem directLimitClassGroupToTop_mk {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {K : Type u} [Field K] (R : ι → Subring K) (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j) (i : ι)
    (c : ClassGroup (R i)) : directLimitClassGroupToTop R hR ⟦⟨i, c⟩⟧ =
      ClassGroup.map (directedSubringTopInc R i)
        (Subring.inclusion_injective (le_iSup R i)) c := by
  rw [directLimitClassGroupToTop]; rfl

/-- If subfields `L i ⊆ K` cover `K` and `IsFractionRing (R i) (L i)`, then `K` is a fraction
field of `⨆ i, R i`. -/
theorem isFractionRing_iSup_subring {ι : Type v} {K : Type u} [Field K] (R : ι → Subring K)
    (L : ι → Subfield K) (hLcover : ∀ x : K, ∃ i : ι, x ∈ L i)
    (hFrac : ∀ i : ι, ∀ x ∈ L i, ∃ a ∈ R i, ∃ b ∈ R i, b ≠ 0 ∧ x = a / b) :
    IsFractionRing (⨆ i, R i : Subring K) K where
  map_units b := isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero b.property (Subtype.ext h0)
  surj x := by
    obtain ⟨i, hi⟩ := hLcover x; obtain ⟨a, ha, b, hb, hb0, hx⟩ := hFrac i x hi
    refine ⟨(⟨a, le_iSup R i ha⟩, ⟨⟨b, le_iSup R i hb⟩,
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hb0 (congrArg Subtype.val h0)⟩), ?_⟩
    change x * b = a; rw [hx, div_mul_cancel₀ a hb0]
  exists_of_eq {a b} hab := ⟨1, by simpa only [OneMemClass.coe_one, one_mul] using Subtype.ext hab⟩

private lemma isFractionRing_layer {ι : Type v} {K : Type u} [Field K] (R : ι → Subring K)
    (L : ι → Subfield K) (hRL : ∀ i : ι, (R i : Set K) ⊆ L i)
    (hFrac : ∀ i : ι, ∀ x ∈ L i, ∃ a ∈ R i, ∃ b ∈ R i, b ≠ 0 ∧ x = a / b) (i : ι) :
    let : Algebra (R i) (L i) := (Subring.inclusion (hRL i)).toAlgebra
    IsFractionRing (R i) (L i) := by
  let : Algebra (R i) (L i) := (Subring.inclusion (hRL i)).toAlgebra
  exact { map_units := fun b ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
            nonZeroDivisors.ne_zero b.property (Subtype.ext (congrArg (fun z : L i ↦ z.val) h0)),
          surj := fun x ↦ by
            obtain ⟨a, ha, b, hb, hb0, hx⟩ := hFrac i x.val x.property
            refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
              hb0 (congrArg Subtype.val h0)⟩), Subtype.ext ?_⟩
            change x.val * b = a; rw [hx, div_mul_cancel₀ a hb0],
          exists_of_eq := fun {a b} hab ↦ ⟨1, by
            simpa only [OneMemClass.coe_one, one_mul] using
              (Subtype.ext (congrArg (fun z : L i ↦ z.val) hab) : a = b)⟩ }

private lemma isLocalization_map_subring_val {K : Type u} [Field K] {A B : Subring K}
    {L₁ L₂ : Subfield K} [Algebra A L₁] [IsFractionRing A L₁] [Algebra B L₂] [IsFractionRing B L₂]
    [Algebra A B] [Module.IsTorsionFree A B] (hAB : ∀ a : A, (algebraMap A B a).val = a.val)
    (hAlgA : ∀ a : A, (algebraMap A L₁ a).val = a.val)
    (hAlgB : ∀ b : B, (algebraMap B L₂ b).val = b.val) (w : L₁) :
    (IsLocalization.map (S := L₁) L₂ (algebraMap A B)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective A B)) w).val = w.val := by
  obtain ⟨num, den, _, hnd⟩ := IsFractionRing.div_surjective (A := A) w
  rw [← hnd, map_div₀, IsLocalization.map_eq, IsLocalization.map_eq, Subfield.coe_div,
    hAlgB, hAlgB, hAB, hAB]; simp only [Subfield.coe_div, hAlgA]

private lemma isLocalization_map_top_val {K : Type u} [Field K] {A B : Subring K}
    {L₁ : Subfield K} [Algebra A L₁] [IsFractionRing A L₁] [IsFractionRing B K] [Algebra A B]
    [Module.IsTorsionFree A B] (hAB : ∀ a : A, (algebraMap A B a).val = a.val)
    (hAlgA : ∀ a : A, (algebraMap A L₁ a).val = a.val) (w : L₁) :
    IsLocalization.map (S := L₁) K (algebraMap A B)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective A B)) w = w.val := by
  obtain ⟨num, den, _, hnd⟩ := IsFractionRing.div_surjective (A := A) w
  rw [← hnd, map_div₀, IsLocalization.map_eq, IsLocalization.map_eq]
  change (algebraMap A B num).val / (algebraMap A B den).val = _
  rw [hAB, hAB]; simp only [Subfield.coe_div, hAlgA]

private lemma extended_le_spanSingleton_of_fin_pair {K : Type u} [Field K] {A B : Subring K}
    {L₁ L₂ : Subfield K} (hAB : A ≤ B) [Algebra A L₁] [IsFractionRing A L₁] [Algebra B L₂]
    [IsFractionRing B L₂] [Algebra A B] [Module.IsTorsionFree A B]
    (hAB_val : ∀ a : A, (algebraMap A B a).val = a.val)
    (hAlgA : ∀ a : A, (algebraMap A L₁ a).val = a.val)
    (hAlgB : ∀ b : B, (algebraMap B L₂ b).val = b.val) (I J : FractionalIdeal A⁰ L₁)
    (hIJ : I * J = 1) {n : ℕ} (x y : Fin n → L₁) (hyJ : ∀ k, y k ∈ J) (hsum : ∑ k, x k * y k = 1)
    (b : (L₂)ˣ) (hbx : ∀ k, ((b⁻¹ : (L₂)ˣ) : L₂).val * (x k).val ∈ B) :
    FractionalIdeal.extendedHom L₂ B I ≤ FractionalIdeal.spanSingleton B⁰ (b : L₂) := by
  rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.extendedHom,
    FractionalIdeal.extendedHom'_apply, FractionalIdeal.coeToSubmodule_extended_eq_span,
    Submodule.span_le]
  rintro _ ⟨w, hwI, rfl⟩
  rw [SetLike.mem_coe, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_spanSingleton]
  have hwy : ∀ k, (w * y k).val ∈ A := fun k ↦ by
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff A⁰).mp
      (hIJ ▸ FractionalIdeal.mul_mem_mul hwI (hyJ k))
    have hv := congrArg Subtype.val hr; rw [hAlgA] at hv; exact hv ▸ r.property
  refine ⟨⟨∑ k : Fin n, (w * y k).val * (((b⁻¹ : (L₂)ˣ) : L₂).val * (x k).val),
    B.sum_mem fun k _ ↦ B.mul_mem (hAB (hwy k)) (hbx k)⟩, Subtype.ext ?_⟩
  rw [Algebra.smul_def, Subfield.coe_mul, hAlgB,
    isLocalization_map_subring_val hAB_val hAlgA hAlgB w, Finset.sum_mul]
  have hbb : (((b⁻¹ : (L₂)ˣ) : L₂).val) * (b : L₂).val = 1 := by
    simpa only [Subfield.coe_mul, OneMemClass.coe_one] using congrArg (fun z : L₂ ↦ z.val) b.inv_mul
  have hterm : ∀ k : Fin n,
      (w * y k).val * (((b⁻¹ : (L₂)ˣ) : L₂).val * (x k).val) * (b : L₂).val =
        w.val * ((x k).val * (y k).val) := fun k ↦ by
    change w.val * (y k).val * (((b⁻¹ : (L₂)ˣ) : L₂).val * (x k).val) * (b : L₂).val = _
    calc w.val * (y k).val * (((b⁻¹ : (L₂)ˣ) : L₂).val * (x k).val) * (b : L₂).val
        = w.val * ((x k).val * (y k).val) * ((((b⁻¹ : (L₂)ˣ) : L₂).val) * (b : L₂).val) := by ring
      _ = w.val * ((x k).val * (y k).val) := by rw [hbb, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsumK : ∑ k : Fin n, (x k).val * (y k).val = 1 := by
    simpa only [map_sum, map_mul, map_one, Subfield.coe_subtype] using congrArg L₁.subtype hsum
  rw [hsumK, mul_one]

private lemma mem_subring_of_extended_eq_span {K : Type u} [Field K] {A B : Subring K}
    {L₁ : Subfield K} [Algebra A L₁] [IsFractionRing A L₁] [IsFractionRing B K] [Algebra A B]
    [Module.IsTorsionFree A B] (hAB : ∀ a : A, (algebraMap A B a).val = a.val)
    (hAlgA : ∀ a : A, (algebraMap A L₁ a).val = a.val) {I : FractionalIdeal A⁰ L₁} {u : Kˣ}
    (hI : FractionalIdeal.extendedHom K B I = FractionalIdeal.spanSingleton B⁰ (u : K))
    {w : L₁} (hw : w ∈ I) : ((u⁻¹ : Kˣ) : K) * w.val ∈ B := by
  have hmem : w.val ∈ FractionalIdeal.spanSingleton B⁰ (u : K) := by
    rw [← hI, FractionalIdeal.extendedHom, FractionalIdeal.extendedHom'_apply,
      FractionalIdeal.mem_extended_iff]
    exact Submodule.subset_span ⟨w, hw, isLocalization_map_top_val hAB hAlgA w⟩
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton B⁰).mp hmem
  have heq : ((u⁻¹ : Kˣ) : K) * w.val = r.val := by
    rw [← hr, Algebra.smul_def]; change ((u⁻¹ : Kˣ) : K) * (r.val * (u : K)) = r.val
    rw [mul_comm r.val, ← mul_assoc, Units.inv_mul, one_mul]
  exact heq ▸ r.property

/-- **Directed-union class-group isomorphism**: the canonical homomorphism from
`DirectLimit (ClassGroup (R i))` to `ClassGroup ↥(⨆ i, R i)` is bijective. -/
theorem directLimitClassGroupToTop_bijective {ι : Type v} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {K : Type u} [Field K] (R : ι → Subring K)
    (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j) (L : ι → Subfield K)
    (hLmono : ∀ ⦃i j : ι⦄, i ≤ j → L i ≤ L j) (hLcover : ∀ x : K, ∃ i : ι, x ∈ L i)
    (hRL : ∀ i : ι, (R i : Set K) ⊆ L i)
    (hFrac : ∀ i : ι, ∀ x ∈ L i, ∃ a ∈ R i, ∃ b ∈ R i, b ≠ 0 ∧ x = a / b) :
    Function.Bijective (directLimitClassGroupToTop R hR) := by
  let RTop : Subring K := ⨆ k, R k
  have hFracTop : IsFractionRing RTop K := isFractionRing_iSup_subring R L hLcover hFrac
  constructor
  · rw [injective_iff_map_eq_one]; intro z hz
    induction z using DirectLimit.induction with
    | ih i c =>
      let : Algebra (R i) (L i) := (Subring.inclusion (hRL i)).toAlgebra
      have : IsFractionRing (R i) (L i) := isFractionRing_layer R L hRL hFrac i
      let : Algebra (R i) RTop := (directedSubringTopInc R i).toAlgebra
      have : Module.IsTorsionFree (R i) RTop := Module.isTorsionFree_iff_algebraMap_injective.mpr
        (Subring.inclusion_injective (le_iSup R i))
      revert hz; revert c; refine ClassGroup.induction (L i) fun I hz ↦ ?_
      rw [directLimitClassGroupToTop_mk,
        classGroup_map_eq_extendedHom (directedSubringTopInc R i) _ rfl,
        ClassGroup.extendedHom_mk_of_isFractionRing (L := K) I,
        ClassGroup.mk_eq_one_iff_exists] at hz
      obtain ⟨a, ha⟩ := hz
      let fTop := FractionalIdeal.extendedHom K RTop (A := R i) (K := L i)
      have hI_top : fTop I.val = FractionalIdeal.spanSingleton RTop⁰ (a : K) := by
        simpa only [fTop, coe_toPrincipalIdeal, Units.coe_map, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass] using (congrArg Units.val ha).symm
      have hIinv_top : fTop I⁻¹.val = FractionalIdeal.spanSingleton RTop⁰ ((a⁻¹ : Kˣ) : K) := by
        have hmul : fTop I⁻¹.val * FractionalIdeal.spanSingleton RTop⁰ (a : K) = 1 := by
          rw [← hI_top, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        have hinv := congrArg (· * FractionalIdeal.spanSingleton RTop⁰ ((a⁻¹ : Kˣ) : K)) hmul
        rwa [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, one_mul] at hinv
      obtain ⟨n, x, y, hxI, hyI, hsum⟩ := exists_unit_inv_fin_sum_eq_one I
      obtain ⟨ia, haL⟩ := hLcover (a : K)
      choose ix hix using fun k : Fin n ↦ (mem_iSup_subring_iff R hR).mp
        (mem_subring_of_extended_eq_span (fun _ ↦ rfl) (fun _ ↦ rfl) hI_top (hxI k))
      choose iy hiy using fun k : Fin n ↦ (mem_iSup_subring_iff R hR).mp (by
        have h := mem_subring_of_extended_eq_span (fun _ ↦ rfl) (fun _ ↦ rfl) hIinv_top (hyI k)
        rwa [inv_inv] at h)
      obtain ⟨j₁, hi_j₁, hia_j₁⟩ := exists_ge_ge i ia
      obtain ⟨j₂, hj₁_j₂, hjx⟩ := exists_upper_bound_fin j₁ ix
      obtain ⟨j, hj₂_j, hjy⟩ := exists_upper_bound_fin j₂ iy
      have hij : i ≤ j := hi_j₁.trans (hj₁_j₂.trans hj₂_j)
      rw [DirectLimit.exists_eq_one]; refine ⟨j, hij, ?_⟩
      let : Algebra (R j) (L j) := (Subring.inclusion (hRL j)).toAlgebra
      have : IsFractionRing (R j) (L j) := isFractionRing_layer R L hRL hFrac j
      let : Algebra (R i) (R j) := (directedSubringInc R hR hij).toAlgebra
      have : Module.IsTorsionFree (R i) (R j) := Module.isTorsionFree_iff_algebraMap_injective.mpr
        (Subring.inclusion_injective (hR hij))
      rw [directedClassGroupMap, classGroup_map_eq_extendedHom (directedSubringInc R hR hij) _ rfl,
        ClassGroup.extendedHom_mk_of_isFractionRing (L := L j) I, ClassGroup.mk_eq_one_iff_exists]
      let aj : (L j)ˣ := Units.mk0 ⟨(a : K), hLmono (hia_j₁.trans (hj₁_j₂.trans hj₂_j)) haL⟩
        fun h0 ↦ a.ne_zero (congrArg Subtype.val h0)
      have haj_inv : (((aj⁻¹ : (L j)ˣ) : L j) : K) = ((a⁻¹ : Kˣ) : K) := by
        have hmul : (a : K) * (((aj⁻¹ : (L j)ˣ) : L j) : K) = 1 := by
          have h := congrArg (fun u : L j ↦ u.val) aj.mul_inv
          rw [Subfield.coe_mul, OneMemClass.coe_one] at h; exact h
        rw [← mul_one (((aj⁻¹ : (L j)ˣ) : L j) : K), ← Units.inv_mul a, mul_comm ((a⁻¹ : Kˣ) : K),
          ← mul_assoc, mul_comm (((aj⁻¹ : (L j)ˣ) : L j) : K), hmul, one_mul]
      refine ⟨aj, Units.ext ?_⟩
      rw [coe_toPrincipalIdeal, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
      let fLay := FractionalIdeal.extendedHom (L j) (R j) (A := R i) (K := L i)
      let Ij : (FractionalIdeal (R j)⁰ (L j))ˣ := Units.map fLay.toMonoidHom I
      have hIj_le : Ij.val ≤ FractionalIdeal.spanSingleton (R j)⁰ (aj : L j) :=
        extended_le_spanSingleton_of_fin_pair (hR hij) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          I.val I⁻¹.val (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) x y hyI hsum aj
          (fun k ↦ by rw [haj_inv]; exact hR ((hjx k).trans hj₂_j) (hix k))
      have hIjinv_le : Ij⁻¹.val ≤ FractionalIdeal.spanSingleton (R j)⁰ ((aj⁻¹ : (L j)ˣ) : L j) := by
        rw [show Ij⁻¹.val = fLay I⁻¹.val from by
          rw [show Ij⁻¹ = Units.map fLay.toMonoidHom I⁻¹ from (map_inv _ I).symm]; rfl]
        exact extended_le_spanSingleton_of_fin_pair (hR hij) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) I⁻¹.val I.val (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
          y x hxI (by simpa only [mul_comm] using hsum) aj⁻¹ (fun k ↦ by
            have hinv2 : (((aj⁻¹)⁻¹ : (L j)ˣ) : L j).val = (a : K) := by rw [inv_inv]; rfl
            rw [hinv2]; exact hR (hjy k) (hiy k))
      exact le_antisymm
        (calc FractionalIdeal.spanSingleton (R j)⁰ (aj : L j)
            = FractionalIdeal.spanSingleton (R j)⁰ (aj : L j) * (Ij.val * Ij⁻¹.val) := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ ≤ FractionalIdeal.spanSingleton (R j)⁰ (aj : L j) *
                (Ij.val * FractionalIdeal.spanSingleton (R j)⁰ ((aj⁻¹ : (L j)ˣ) : L j)) := by gcongr
          _ = Ij.val := by rw [mul_left_comm, ← map_mul, Units.mul_inv, map_one, mul_one])
        hIj_le
  · refine ClassGroup.induction K fun I ↦ ?_
    obtain ⟨n, x, y, hxI, hyI, hsum⟩ := exists_unit_inv_fin_sum_eq_one I
    have hmul_RTop : ∀ {w u : K}, w ∈ I.val → u ∈ I⁻¹.val → w * u ∈ RTop := fun hw hu ↦ by
      have hm := FractionalIdeal.mul_mem_mul hw hu
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at hm
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff RTop⁰).mp hm; exact hr ▸ r.property
    choose ix hix using fun k : Fin n ↦ hLcover (x k)
    choose iy hiy using fun k : Fin n ↦ hLcover (y k)
    choose ixy hixy using fun p : Fin n × Fin n ↦
      (mem_iSup_subring_iff R hR).mp (hmul_RTop (hxI p.fst) (hyI p.snd))
    let ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨j₁, _, hjx⟩ := exists_upper_bound_fin i₀ ix
    obtain ⟨j₂, hj₁_j₂, hjy⟩ := exists_upper_bound_fin j₁ iy
    let ePair : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
    obtain ⟨j, hj₂_j, hjxy⟩ := exists_upper_bound_fin j₂ (fun t : Fin (n * n) ↦ ixy (ePair t))
    let : Algebra (R j) (L j) := (Subring.inclusion (hRL j)).toAlgebra
    have : IsFractionRing (R j) (L j) := isFractionRing_layer R L hRL hFrac j
    let : Algebra (R j) RTop := (directedSubringTopInc R j).toAlgebra
    have : Module.IsTorsionFree (R j) RTop := Module.isTorsionFree_iff_algebraMap_injective.mpr
      (Subring.inclusion_injective (le_iSup R j))
    let xj : Fin n → L j := fun k ↦ ⟨x k, hLmono ((hjx k).trans (hj₁_j₂.trans hj₂_j)) (hix k)⟩
    let yj : Fin n → L j := fun k ↦ ⟨y k, hLmono ((hjy k).trans hj₂_j) (hiy k)⟩
    let Ij : FractionalIdeal (R j)⁰ (L j) :=
      ⟨Submodule.span (R j) (Set.range xj), isFractional_finSpan xj⟩
    let Jj : FractionalIdeal (R j)⁰ (L j) :=
      ⟨Submodule.span (R j) (Set.range yj), isFractional_finSpan yj⟩
    have hIJ : Ij * Jj = 1 := le_antisymm (by
      rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul]
      change Submodule.span (R j) (Set.range xj) * Submodule.span (R j) (Set.range yj) ≤ _
      rw [Submodule.span_mul_span, Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]
      refine ⟨⟨x k * y l, ?_⟩, Subtype.ext rfl⟩
      simpa only [Equiv.apply_symm_apply] using
        hR (hjxy (ePair.symm (k, l))) (hixy (ePair (ePair.symm (k, l))))) (by
      have hsumLj : (∑ k : Fin n, xj k * yj k : L j) = 1 := Subtype.ext <| by
        change (L j).subtype (∑ k, xj k * yj k) = 1
        simpa only [map_sum, map_mul, Subfield.coe_subtype] using hsum
      rw [FractionalIdeal.one_le, ← hsumLj, ← FractionalIdeal.mem_coeToSubmodule]
      exact Submodule.sum_mem _ fun k _ ↦ FractionalIdeal.mul_mem_mul
        (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩))
    let uIj : (FractionalIdeal (R j)⁰ (L j))ˣ := ⟨Ij, Jj, hIJ, (mul_comm Jj Ij).trans hIJ⟩
    refine ⟨⟦⟨j, ClassGroup.mk (L j) uIj⟩⟧, ?_⟩
    rw [directLimitClassGroupToTop_mk,
      classGroup_map_eq_extendedHom (directedSubringTopInc R j) _ rfl,
      ClassGroup.extendedHom_mk_of_isFractionRing (L := K) uIj]
    congr 1; apply Units.ext
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    refine le_antisymm ?_ fun z hzI ↦ ?_
    · rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.extendedHom,
        FractionalIdeal.extendedHom'_apply, FractionalIdeal.coeToSubmodule_extended_eq_span,
        Submodule.span_le]; rintro _ ⟨w, hw, rfl⟩
      rw [isLocalization_map_top_val (fun _ ↦ rfl) (fun _ ↦ rfl) w, SetLike.mem_coe,
        FractionalIdeal.mem_coeToSubmodule]
      refine Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact hxI k)
        (I.val : Submodule RTop K).zero_mem
        (fun _ _ _ _ ha hb ↦ (I.val : Submodule RTop K).add_mem ha hb)
        (fun c _ _ ha ↦ (I.val : Submodule RTop K).smul_mem ⟨c.val, le_iSup R j c.property⟩ ha) hw
    · have hz_eq : z = ∑ k : Fin n, (⟨z * y k, hmul_RTop hzI (hyI k)⟩ : RTop) • x k := by
        calc z = z * ∑ k : Fin n, x k * y k := by rw [hsum, mul_one]
          _ = ∑ k : Fin n, (⟨z * y k, hmul_RTop hzI (hyI k)⟩ : RTop) • x k := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
                change z * (x k * y k) = (z * y k) * x k; ring
      rw [hz_eq, ← FractionalIdeal.mem_coeToSubmodule]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.extendedHom,
        FractionalIdeal.extendedHom'_apply, FractionalIdeal.mem_extended_iff]
      exact Submodule.subset_span ⟨xj k, Submodule.subset_span ⟨k, rfl⟩,
        isLocalization_map_top_val (fun _ ↦ rfl) (fun _ ↦ rfl) (xj k)⟩

/-- Canonical isomorphism `DirectLimit (ClassGroup (R i)) ≃* ClassGroup ↥(⨆ i, R i)`. -/
def directLimitClassGroupEquiv {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {K : Type u} [Field K] (R : ι → Subring K) (hR : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j)
    (L : ι → Subfield K) (hLmono : ∀ ⦃i j : ι⦄, i ≤ j → L i ≤ L j)
    (hLcover : ∀ x : K, ∃ i : ι, x ∈ L i) (hRL : ∀ i : ι, (R i : Set K) ⊆ L i)
    (hFrac : ∀ i : ι, ∀ x ∈ L i, ∃ a ∈ R i, ∃ b ∈ R i, b ≠ 0 ∧ x = a / b) :
    DirectLimit (fun i ↦ ClassGroup (R i)) (directedClassGroupMap R hR) ≃*
      ClassGroup ↥(⨆ i, R i : Subring K) :=
  MulEquiv.ofBijective (directLimitClassGroupToTop R hR)
    (directLimitClassGroupToTop_bijective R hR L hLmono hLcover hRL hFrac)

end DirectedUnionClassGroup

/-! ### 2. Away-from-$\ell$ Integers and Integral Closures in Finite Extensions -/

section AwayAndIntegralClosure

private lemma valuation_algebraMap_le_one_of_under {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {w : HeightOneSpectrum (𝓞 L)} {x : F}
    (hx : (w.under (𝓞 F)).valuation F x ≤ 1) : w.valuation L (algebraMap F L x) ≤ 1 := by
  obtain ⟨n, d, hda⟩ := (w.under (𝓞 F)).exists_primeCompl_mul_eq_of_integer (K := F) x hx
  have hmap : algebraMap F L x * algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) d.val) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) n) := by
    have h := congrArg (algebraMap F L) hda
    rwa [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 F) F L,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F L, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L] at h
  have hmul := congrArg (w.valuation L) hmap
  rw [map_mul, (w.valuation_eq_one_iff_notMem (K := L)).mpr fun h ↦ d.property h, mul_one] at hmul
  exact hmul ▸ w.valuation_le_one _

/-- For `L / F` of number fields, the pullback of `primesAboveSet F ℓ` is `primesAboveSet L ℓ`. -/
theorem primesAbovePullback_primesAboveSet {F L : Type*} [Field F] [Field L] [Algebra F L]
    (ℓ : ℕ) : primesAbovePullback (E := L) (primesAboveSet F ℓ) = primesAboveSet L ℓ := by
  ext w; rw [mem_primesAbovePullback_iff, mem_primesAboveSet_iff, mem_primesAboveSet_iff]
  change algebraMap (𝓞 F) (𝓞 L) (ℓ : 𝓞 F) ∈ w.asIdeal ↔ (ℓ : 𝓞 L) ∈ w.asIdeal; rw [map_natCast]

private lemma isUnit_algebraMap_primesAboveSet (K : Type*) [Field K] [NumberField K]
    (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    IsUnit (algebraMap (𝓞 K) ((primesAboveSet K ℓ).integer K) (ℓ : 𝓞 K)) :=
  isUnit_iff_exists_inv.mpr ⟨⟨((ℓ : ℕ) : K)⁻¹, fun w hw ↦ by
    have hv : w.valuation K ((ℓ : ℕ) : K) = 1 := by
      rw [show ((ℓ : ℕ) : K) = algebraMap (𝓞 K) K (ℓ : 𝓞 K) from (map_natCast _ ℓ).symm]
      exact (w.valuation_eq_one_iff_notMem (K := K)).mpr fun hm ↦ hw (mem_primesAboveSet_iff.mpr hm)
    rw [map_inv₀, hv, inv_one]⟩, Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ))⟩

/-- Canonical isomorphism `Localization.Away (ℓ : 𝓞 K) ≃+* (primesAboveSet K ℓ).integer K`. -/
def awayEquivPrimesAboveInteger (K : Type*) [Field K] [NumberField K] (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    Localization.Away (ℓ : 𝓞 K) ≃+* (primesAboveSet K ℓ).integer K := by
  have hℓK : ((ℓ : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  let φ : Localization.Away (ℓ : 𝓞 K) →+* (primesAboveSet K ℓ).integer K :=
    IsLocalization.Away.lift (x := (ℓ : 𝓞 K)) (isUnit_algebraMap_primesAboveSet K ℓ hℓ)
  have hcomm : ∀ s : 𝓞 K, (φ (algebraMap (𝓞 K) (Localization.Away (ℓ : 𝓞 K)) s)).val =
      algebraMap (𝓞 K) K s := fun s ↦ congrArg Subtype.val
    (IsLocalization.Away.lift_eq (S := Localization.Away (ℓ : 𝓞 K)) (x := (ℓ : 𝓞 K))
      (isUnit_algebraMap_primesAboveSet K ℓ hℓ) s)
  have hmk_val : ∀ (r : 𝓞 K) (k : ℕ),
      (φ (IsLocalization.mk' (Localization.Away (ℓ : 𝓞 K)) r
        ⟨(ℓ : 𝓞 K) ^ k, (Submonoid.powers (ℓ : 𝓞 K)).pow_mem (Submonoid.mem_powers _) k⟩)).val =
        algebraMap (𝓞 K) K r / ((ℓ : ℕ) : K) ^ k := fun r k ↦ by
    have hmul := congrArg (fun z : (primesAboveSet K ℓ).integer K ↦ z.val)
      (congrArg φ (IsLocalization.mk'_spec' (Localization.Away (ℓ : 𝓞 K)) r
        ⟨(ℓ : 𝓞 K) ^ k, (Submonoid.powers (ℓ : 𝓞 K)).pow_mem (Submonoid.mem_powers _) k⟩))
    rw [map_mul, Subalgebra.coe_mul, hcomm, hcomm, map_pow, map_natCast] at hmul
    exact eq_div_of_mul_eq (pow_ne_zero k hℓK) (mul_comm (((ℓ : ℕ) : K) ^ k) _ ▸ hmul)
  refine RingEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (ℓ : 𝓞 K)) x
    obtain ⟨b, ⟨_, m, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (ℓ : 𝓞 K)) y
    have hval := congrArg Subtype.val hxy
    rw [hmk_val a n, hmk_val b m, div_eq_div_iff (pow_ne_zero n hℓK) (pow_ne_zero m hℓK)] at hval
    have hEq : a * (ℓ : 𝓞 K) ^ m = b * (ℓ : 𝓞 K) ^ n := IsFractionRing.injective (𝓞 K) K
      (by simpa only [map_mul, map_pow, map_natCast] using hval)
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (𝓞 K) _) (by
      change (ℓ : 𝓞 K) ^ m * a = (ℓ : 𝓞 K) ^ n * b; rw [mul_comm, hEq, mul_comm])
  · let D : Ideal (𝓞 K) :=
      { carrier := {r : 𝓞 K | ∃ a : 𝓞 K, algebraMap (𝓞 K) K r * x.val = algebraMap (𝓞 K) K a}
        add_mem' := fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, by rw [map_add, add_mul, ha₁, ha₂, map_add]⟩
        zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
        smul_mem' := fun c {_} ⟨a, ha⟩ ↦
          ⟨c * a, by rw [smul_eq_mul, map_mul, mul_assoc, ha, map_mul]⟩ }
    have hD_ne_bot : D ≠ ⊥ := fun hbot ↦ by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x.val
      exact nonZeroDivisors.ne_zero hb (Ideal.mem_bot.mp (hbot ▸ (⟨a, by
        rw [← hab, mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
          (nonZeroDivisors.ne_zero hb))]⟩ : b ∈ D)))
    have hℓ_rad : (ℓ : 𝓞 K) ∈ D.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]; rintro P ⟨hDP, hPprime⟩; by_contra hℓ_not
      let w : HeightOneSpectrum (𝓞 K) :=
        ⟨P, hPprime, fun hbot ↦ hD_ne_bot (le_bot_iff.mp (hbot ▸ hDP))⟩
      obtain ⟨a, d, hda⟩ := w.exists_primeCompl_mul_eq_of_integer (K := K) x.val
        (x.property w fun hm ↦ hℓ_not (mem_primesAboveSet_iff.mp hm))
      exact d.property (hDP ⟨a, mul_comm x.val _ ▸ hda⟩)
    obtain ⟨n, a, ha⟩ := Ideal.mem_radical_iff.mp hℓ_rad
    refine ⟨IsLocalization.mk' (Localization.Away (ℓ : 𝓞 K)) a
      ⟨(ℓ : 𝓞 K) ^ n, (Submonoid.powers (ℓ : 𝓞 K)).pow_mem (Submonoid.mem_powers _) n⟩,
      Subtype.ext ?_⟩
    rw [hmk_val a n, ← ha, map_pow, map_natCast, mul_div_cancel_left₀ _ (pow_ne_zero n hℓK)]

/-- `awayEquivPrimesAboveInteger` commutes with the canonical maps from `𝓞 K`. -/
theorem awayEquivPrimesAboveInteger_algebraMap (K : Type*) [Field K] [NumberField K]
    (ℓ : ℕ) (hℓ : ℓ ≠ 0) (r : 𝓞 K) :
    (awayEquivPrimesAboveInteger K ℓ hℓ (algebraMap (𝓞 K) (Localization.Away (ℓ : 𝓞 K)) r)).val =
      algebraMap (𝓞 K) K r :=
  congrArg Subtype.val (IsLocalization.Away.lift_eq (S := Localization.Away (ℓ : 𝓞 K))
    (x := (ℓ : 𝓞 K)) (isUnit_algebraMap_primesAboveSet K ℓ hℓ) r)

/-- The integral closure of `T.integer F` in `L` equals `(primesAbovePullback T).integer L`. -/
theorem integralClosure_integer_eq_primesAbovePullback {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (T : Set (HeightOneSpectrum (𝓞 F))) :
    (integralClosure (T.integer F) L : Set L) =
      ((primesAbovePullback (E := L) T).integer L : Set L) := by
  ext x
  change IsIntegral (T.integer F) x ↔ ∀ w ∉ primesAbovePullback (E := L) T, w.valuation L x ≤ 1
  constructor
  · intro hx w hw
    let Vw := (w.valuation L).valuationSubring
    let f : T.integer F →+* Vw :=
      { toFun := fun a ↦ ⟨algebraMap F L a.val,
          valuation_algebraMap_le_one_of_under (a.property (w.under (𝓞 F)) hw)⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    rcases hx with ⟨p, hpmon, hpval⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (⟨p.map f, hpmon.map f, by rw [Polynomial.eval₂_map]; exact hpval⟩ : IsIntegral Vw x)
    exact hy ▸ y.property
  · intro hx
    let p : Polynomial F := minpoly F x
    have hp_mon : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hcoeff : ∀ i : ℕ, p.coeff i ∈ T.integer F := fun i v hv ↦ by
      let I : Ideal (𝓞 L) :=
        { carrier := {r : 𝓞 L | ∃ n : 𝓞 L, x * algebraMap (𝓞 L) L r = algebraMap (𝓞 L) L n}
          add_mem' := fun ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ ↦
            ⟨n₁ + n₂, by rw [map_add, mul_add, hn₁, hn₂, map_add]⟩
          zero_mem' := ⟨0, by rw [map_zero, mul_zero]⟩
          smul_mem' := fun c {_} ⟨n, hn⟩ ↦ ⟨c * n, by
            rw [smul_eq_mul, map_mul, ← mul_assoc, mul_comm x, mul_assoc, hn, map_mul, mul_comm]⟩ }
      have hnot_le : ¬ (I.under (𝓞 F) ≤ v.asIdeal) := fun hle ↦ by
        obtain ⟨Q, hIQ, hQp, hQunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal I hle
        let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, fun hbot ↦ v.ne_bot (by
          rw [← hQunder, Ideal.under_def, hbot]
          exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)))⟩
        have hw_not : w ∉ primesAbovePullback (E := L) T := by
          change w.under (𝓞 F) ∉ T; rwa [show w.under (𝓞 F) = v from HeightOneSpectrum.ext hQunder]
        obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer (K := L) x (hx w hw_not)
        exact d.property (hIQ ⟨n, hnd⟩)
      obtain ⟨s, ⟨n, hn⟩, hsv⟩ := Set.not_subset.mp hnot_le
      let Vv := (v.valuation F).valuationSubring
      have hs_val : v.valuation F (algebraMap (𝓞 F) F s) = 1 :=
        (v.valuation_eq_one_iff_notMem (K := F)).mpr hsv
      have hsinv_mem : (algebraMap (𝓞 F) F s)⁻¹ ∈ Vv := by
        change v.valuation F (algebraMap (𝓞 F) F s)⁻¹ ≤ 1; rw [map_inv₀, hs_val, inv_one]
      have hs_ne0 : algebraMap (𝓞 F) L s ≠ 0 := fun h0 ↦ zero_ne_one <| by
        rw [← hs_val, show algebraMap (𝓞 F) F s = 0 from (algebraMap F L).injective (by
          rwa [← IsScalarTower.algebraMap_apply (𝓞 F) F L, map_zero]), map_zero]
      have hx_int : IsIntegral Vv x := by
        have hx_eq : x = algebraMap Vv L ⟨(algebraMap (𝓞 F) F s)⁻¹, hsinv_mem⟩ *
            algebraMap (𝓞 L) L n := by
          change x = algebraMap F L (algebraMap (𝓞 F) F s)⁻¹ * algebraMap (𝓞 L) L n
          rw [map_inv₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F L, ← hn,
            ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, mul_comm x, inv_mul_cancel_left₀ hs_ne0]
        rw [hx_eq]
        exact isIntegral_algebraMap.mul (IsIntegral.tower_top (R := ℤ)
          ((Algebra.IsIntegral.isIntegral (R := ℤ) n).map (algebraMap (𝓞 L) L).toIntAlgHom))
      have hcoeff_eq := congrArg (fun q : Polynomial F ↦ q.coeff i)
        (minpoly.isIntegrallyClosed_eq_field_fractions (R := Vv) (S := L) F L hx_int)
      rw [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_map] at hcoeff_eq
      change v.valuation F (p.coeff i) ≤ 1; rw [hcoeff_eq]; exact ((minpoly Vv x).coeff i).property
    let q : Polynomial (T.integer F) :=
      ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C ⟨p.coeff i, hcoeff i⟩ * Polynomial.X ^ i
    have hq_map : q.map (algebraMap (T.integer F) F) = p := by
      simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]; exact (Polynomial.as_sum_range_C_mul_X_pow p).symm
    have hq_mon : q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one p.natDegree
      ((Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun i hi ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Subtype.ext <| by
        have h := congrArg (fun r : Polynomial F ↦ r.coeff p.natDegree) hq_map
        rw [Polynomial.coeff_map] at h; exact h.trans hp_mon.coeff_natDegree)
    exact ⟨q, hq_mon, (by
      rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq_map]
      exact minpoly.aeval F x)⟩

end AwayAndIntegralClosure

/-! ### 3. Principalization of $\ell$-Power Torsion Ideals inside $F_S^{\mathrm{sep}}$ -/

section Principalization

/-- A finite Galois intermediate field of `SeparableClosure F / F` unramified outside `S`. -/
@[ext]
structure UnramifiedSepLayer (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) where
  /-- The underlying finite Galois intermediate field. -/
  field : IntermediateField F (SeparableClosure F)
  /-- Witness that `field` is finite Galois over `F` and unramified outside `S`. -/
  mem : field ∈ unramifiedSepSet F S

instance instPreorderUnramifiedSepLayer (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Preorder (UnramifiedSepLayer F S) where
  le L₁ L₂ := L₁.field ≤ L₂.field
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

instance instNonemptyUnramifiedSepLayer (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Nonempty (UnramifiedSepLayer F S) :=
  ⟨⟨⊥, bot_mem_unramifiedSepSet F S⟩⟩

instance instIsDirectedOrderUnramifiedSepLayer (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IsDirectedOrder (UnramifiedSepLayer F S) :=
  ⟨fun L₁ L₂ ↦ ⟨⟨L₁.field ⊔ L₂.field, sup_mem_unramifiedSepSet L₁.mem L₂.mem⟩,
    (le_sup_left : L₁.field ≤ L₁.field ⊔ L₂.field),
    (le_sup_right : L₂.field ≤ L₁.field ⊔ L₂.field)⟩⟩

scoped instance instNumberFieldUnramifiedSepLayer {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (L : UnramifiedSepLayer F S) : NumberField L.field :=
  have : FiniteDimensional F L.field := L.mem.left; NumberField.of_module_finite F L.field

scoped instance instIsDomainLocalizationAwayPrime {K : Type*} [Field K] [NumberField K]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : IsDomain (Localization.Away (ℓ : 𝓞 K)) :=
  IsLocalization.isDomain_localization (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)))

scoped instance instIsDedekindDomainLocalizationAwayPrime {K : Type*} [Field K] [NumberField K]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : IsDedekindDomain (Localization.Away (ℓ : 𝓞 K)) :=
  IsLocalization.isDedekindDomain (𝓞 K) (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))) _

variable {F : Type u} [Field F]

/-- Canonical injective ring homomorphism `T_{L₁}.integer L₁ →+* T_{L₂}.integer L₂`. -/
def sIntegerLayerInc {T : Set (HeightOneSpectrum (𝓞 F))}
    {L₁ L₂ : IntermediateField F (SeparableClosure F)} [NumberField L₁] [NumberField L₂]
    (h₁₂ : L₁ ≤ L₂) :
    (primesAbovePullback (E := L₁) T).integer L₁ →+*
      (primesAbovePullback (E := L₂) T).integer L₂ :=
  let : Algebra L₁ L₂ := (IntermediateField.inclusion h₁₂).toRingHom.toAlgebra
  have : IsScalarTower F L₁ L₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  { toFun := fun x ↦ ⟨IntermediateField.inclusion h₁₂ x.val, fun w hw ↦
      valuation_algebraMap_le_one_of_under (x.property (w.under (𝓞 L₁)) (by
        change (w.under (𝓞 L₁)).under (𝓞 F) ∉ T
        rwa [show (w.under (𝓞 L₁)).under (𝓞 F) = w.under (𝓞 F) from
          HeightOneSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)]))⟩
    map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl
    map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }

/-- Injectivity of `sIntegerLayerInc`. -/
theorem sIntegerLayerInc_injective {T : Set (HeightOneSpectrum (𝓞 F))}
    {L₁ L₂ : IntermediateField F (SeparableClosure F)} [NumberField L₁] [NumberField L₂]
    (h₁₂ : L₁ ≤ L₂) : Function.Injective (sIntegerLayerInc (T := T) h₁₂) := fun _ _ h ↦
  Subtype.ext <| Subtype.ext <| congrArg (fun z ↦ z.val.val) h

/-- Canonical injective ring homomorphism `𝓞 L₁ →+* 𝓞 L₂` induced by `L₁ ≤ L₂`. -/
def ringOfIntegersLayerInc {L₁ L₂ : IntermediateField F (SeparableClosure F)} (h₁₂ : L₁ ≤ L₂) :
    𝓞 L₁ →+* 𝓞 L₂ :=
  let : Algebra L₁ L₂ := (IntermediateField.inclusion h₁₂).toRingHom.toAlgebra
  algebraMap (𝓞 L₁) (𝓞 L₂)

/-- Injectivity of `ringOfIntegersLayerInc`. -/
theorem ringOfIntegersLayerInc_injective {L₁ L₂ : IntermediateField F (SeparableClosure F)}
    (h₁₂ : L₁ ≤ L₂) : Function.Injective (ringOfIntegersLayerInc h₁₂) := fun _ _ h ↦
  RingOfIntegers.ext <| Subtype.ext <| congrArg (fun z : 𝓞 L₂ ↦ z.val.val) h

/-- Canonical injective ring homomorphism `Localization.Away (ℓ : 𝓞 L₁) →+*
Localization.Away (ℓ : 𝓞 L₂)` induced by `L₁ ≤ L₂`. -/
def awayLayerInc (ℓ : ℕ) {L₁ L₂ : IntermediateField F (SeparableClosure F)} (h₁₂ : L₁ ≤ L₂) :
    Localization.Away (ℓ : 𝓞 L₁) →+* Localization.Away (ℓ : 𝓞 L₂) :=
  IsLocalization.Away.lift (x := (ℓ : 𝓞 L₁))
    (g := (algebraMap (𝓞 L₂) (Localization.Away (ℓ : 𝓞 L₂))).comp (ringOfIntegersLayerInc h₁₂))
    (by
      rw [RingHom.comp_apply, map_natCast]
      exact IsLocalization.Away.algebraMap_isUnit (ℓ : 𝓞 L₂))

private lemma awayLayerInc_algebraMap (ℓ : ℕ)
    {L₁ L₂ : IntermediateField F (SeparableClosure F)} (h₁₂ : L₁ ≤ L₂) (r : 𝓞 L₁) :
    awayLayerInc ℓ h₁₂ (algebraMap (𝓞 L₁) (Localization.Away (ℓ : 𝓞 L₁)) r) =
      algebraMap (𝓞 L₂) (Localization.Away (ℓ : 𝓞 L₂)) (ringOfIntegersLayerInc h₁₂ r) :=
  IsLocalization.Away.lift_eq (S := Localization.Away (ℓ : 𝓞 L₁)) (x := (ℓ : 𝓞 L₁)) _ r

private lemma awayLayerInc_id (ℓ : ℕ) (L : IntermediateField F (SeparableClosure F)) :
    awayLayerInc ℓ (le_rfl : L ≤ L) = RingHom.id _ :=
  IsLocalization.ringHom_ext (Submonoid.powers (ℓ : 𝓞 L)) (RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply, awayLayerInc_algebraMap]; rfl)

private lemma awayLayerInc_comp (ℓ : ℕ)
    {L₁ L₂ L₃ : IntermediateField F (SeparableClosure F)} (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) :
    (awayLayerInc ℓ h₂₃).comp (awayLayerInc ℓ h₁₂) = awayLayerInc ℓ (h₁₂.trans h₂₃) :=
  IsLocalization.ringHom_ext (Submonoid.powers (ℓ : 𝓞 L₁)) (RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, awayLayerInc_algebraMap,
      awayLayerInc_algebraMap, awayLayerInc_algebraMap]; rfl)

private def ringOfIntegersEquivEmptyInteger (L : IntermediateField F (SeparableClosure F))
    [NumberField L] :
    𝓞 L ≃+* (primesAbovePullback (E := L) (∅ : Set (HeightOneSpectrum (𝓞 F)))).integer L :=
  let f : 𝓞 L →+* (primesAbovePullback (E := L) (∅ : Set (HeightOneSpectrum (𝓞 F)))).integer L :=
    { toFun := fun r ↦ ⟨algebraMap (𝓞 L) L r, fun w _ ↦ w.valuation_le_one r⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  RingEquiv.ofBijective f
    ⟨fun _ _ h ↦ IsFractionRing.injective (𝓞 L) L
      (congrArg (fun z : (primesAbovePullback (E := L) ∅).integer L ↦ z.val) h),
     fun x ↦ by
       have hE : primesAbovePullback (E := L) (∅ : Set (HeightOneSpectrum (𝓞 F))) = ∅ :=
         Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h
       have hx : x.val ∈ (∅ : Set (HeightOneSpectrum (𝓞 L))).integer L := hE ▸ x.property
       obtain ⟨r, hr⟩ := (Set.mem_integer_empty_iff L).mp hx; exact ⟨r, Subtype.ext hr⟩⟩

private def awayEquivPullbackInteger (L : IntermediateField F (SeparableClosure F))
    [NumberField L] (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    Localization.Away (ℓ : 𝓞 L) ≃+*
      (primesAbovePullback (E := L) (primesAboveSet F ℓ)).integer L :=
  (awayEquivPrimesAboveInteger L ℓ hℓ).trans
    { toFun := fun x ↦ ⟨x.val, by rw [primesAbovePullback_primesAboveSet]; exact x.property⟩
      invFun := fun x ↦
        ⟨x.val, by rw [← primesAbovePullback_primesAboveSet (F := F)]; exact x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

private lemma awayEquivPullbackInteger_comm {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {L₁ L₂ : IntermediateField F (SeparableClosure F)} [NumberField L₁] [NumberField L₂]
    (h₁₂ : L₁ ≤ L₂) :
    (awayEquivPullbackInteger L₂ ℓ hℓ).toRingHom.comp (awayLayerInc ℓ h₁₂) =
      (sIntegerLayerInc (T := primesAboveSet F ℓ) h₁₂).comp
        (awayEquivPullbackInteger L₁ ℓ hℓ).toRingHom := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (ℓ : 𝓞 L₁)) (RingHom.ext fun r ↦ ?_)
  apply Subtype.ext; apply Subtype.ext
  change (awayEquivPrimesAboveInteger L₂ ℓ hℓ
      (awayLayerInc ℓ h₁₂ (algebraMap (𝓞 L₁) (Localization.Away (ℓ : 𝓞 L₁)) r))).val.val =
    (awayEquivPrimesAboveInteger L₁ ℓ hℓ
      (algebraMap (𝓞 L₁) (Localization.Away (ℓ : 𝓞 L₁)) r)).val.val
  rw [awayLayerInc_algebraMap, awayEquivPrimesAboveInteger_algebraMap,
    awayEquivPrimesAboveInteger_algebraMap]; rfl

/-- Injectivity of `awayLayerInc`. -/
theorem awayLayerInc_injective {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {L₁ L₂ : IntermediateField F (SeparableClosure F)} [NumberField L₁] [NumberField L₂]
    (h₁₂ : L₁ ≤ L₂) : Function.Injective (awayLayerInc ℓ h₁₂) := fun x y hxy ↦ by
  have h1 := DFunLike.congr_fun (awayEquivPullbackInteger_comm hℓ h₁₂) x
  have h2 := DFunLike.congr_fun (awayEquivPullbackInteger_comm hℓ h₁₂) y
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
  exact (awayEquivPullbackInteger L₁ ℓ hℓ).injective
    (sIntegerLayerInc_injective h₁₂ (by rw [← h1, ← h2, hxy]))

variable [NumberField F]

/-- **Principalization of $\ell$-power torsion fractional ideals in $F_S^{\mathrm{sep}}$**. -/
theorem exists_principal_extended_fractionalIdeal {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S) (m : ℕ)
    (I : (FractionalIdeal ((primesAbovePullback (E := L) T).integer L)⁰ L)ˣ)
    (hI : (ClassGroup.mk L I) ^ (ℓ ^ m) = 1) :
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'.field) (η : L'.fieldˣ),
      FractionalIdeal.extended L'.field (f := sIntegerLayerInc (T := T) hLL')
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (sIntegerLayerInc_injective hLL')) (I : FractionalIdeal _ L) =
        FractionalIdeal.spanSingleton
          ((primesAbovePullback (E := L'.field) T).integer L'.field)⁰ (η : L'.field) := by
  obtain ⟨a, ha⟩ := (ClassGroup.mk_eq_one_iff_exists (I := I ^ (ℓ ^ m))).mp (by rwa [map_pow])
  have hSm : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ((ℓ ^ m : ℕ) : 𝓞 F) ∉ v.asIdeal :=
    fun v hvS hmem ↦ hvS (hSℓ (mem_primesAboveSet_iff.mpr
      (v.isPrime.mem_of_pow_mem m (Nat.cast_pow (α := 𝓞 F) ℓ m ▸ hmem))))
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (L.val (a : L)) (pow_pos hℓ.out.pos m)
  have hdvd : ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S →
      ∀ (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.LiesOver v.asIdeal →
        ((ℓ ^ m : ℕ) : ℤ) ∣
          FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (a : L)) := by
    intro v hvS w hw
    have hwT : w ∉ primesAbovePullback (E := L) T := by
      change w.under (𝓞 F) ∉ T
      rw [show w.under (𝓞 F) = v from HeightOneSpectrum.ext hw.over.symm]; exact fun h ↦ hvS (hTS h)
    rw [← IsDedekindDomain.integer_count_spanSingleton L (primesAbovePullback (E := L) T) hwT,
      show FractionalIdeal.spanSingleton ((primesAbovePullback (E := L) T).integer L)⁰ (a : L) =
        (I : FractionalIdeal _ L) ^ (ℓ ^ m) by
        simpa only [coe_toPrincipalIdeal, Units.val_pow_eq_pow_val] using congrArg Units.val ha,
      FractionalIdeal.count_pow]; exact dvd_mul_right _ _
  obtain ⟨L₁, hL₁, hηL₁⟩ := exists_mem_sepSet_of_mem_sSup (radical_mem_maximalSep hSm hL hη hdvd)
  let L' : UnramifiedSepLayer F S := ⟨L ⊔ L₁, sup_mem_unramifiedSepSet hL hL₁⟩
  have : NumberField L'.field := instNumberFieldUnramifiedSepLayer L'
  have hLL' : L ≤ L'.field := le_sup_left
  let ηu : L'.fieldˣ := Units.mk0 ⟨η, (le_sup_right : L₁ ≤ L ⊔ L₁) hηL₁⟩ fun h0 ↦ by
    rw [show η = 0 from congrArg Subtype.val h0, zero_pow (pow_ne_zero m hℓ.out.ne_zero)] at hη
    exact a.ne_zero (L.val.injective (hη.symm.trans (map_zero L.val).symm))
  exact ⟨L', hLL', ηu, extended_eq_spanSingleton_of_pow_eq (sIntegerLayerInc (T := T) hLL')
    (sIntegerLayerInc_injective hLL') (IntermediateField.inclusion hLL').toRingHom (fun _ ↦ rfl)
    (pow_ne_zero m hℓ.out.ne_zero) I a ηu ha (Subtype.ext hη)⟩

/-- **Class-group principalization for $\mathcal{O}_{L, T_L}$**. -/
theorem exists_principal_extended_classGroup {ℓ : ℕ} [Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S) (m : ℕ)
    (c : ClassGroup ((primesAbovePullback (E := L) T).integer L)) (hc : c ^ (ℓ ^ m) = 1) :
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'.field),
      ClassGroup.map (sIntegerLayerInc (T := T) hLL') (sIntegerLayerInc_injective hLL') c = 1 := by
  revert hc; revert c; refine ClassGroup.induction L fun I hc ↦ ?_
  obtain ⟨L', hLL', η, hη⟩ := exists_principal_extended_fractionalIdeal hSℓ hTS hL m I hc
  exact ⟨L', hLL', classGroup_map_mk_eq_one (sIntegerLayerInc (T := T) hLL') _ I η hη⟩

/-- **Principalization in full rings of integers $\mathcal{O}_L$ (class-group form)**. -/
theorem exists_principal_extended_ringOfIntegers_classGroup {ℓ : ℕ} [Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S) (m : ℕ) (c : ClassGroup (𝓞 L)) (hc : c ^ (ℓ ^ m) = 1) :
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'.field),
      ClassGroup.map (ringOfIntegersLayerInc hLL') (ringOfIntegersLayerInc_injective hLL') c =
        1 := by
  obtain ⟨L', hLL', htriv⟩ := exists_principal_extended_classGroup hSℓ (Set.empty_subset S) hL m
    (ClassGroup.mulEquiv (ringOfIntegersEquivEmptyInteger L) c) (by rw [← map_pow, hc, map_one])
  refine ⟨L', hLL', (ClassGroup.mulEquiv (ringOfIntegersEquivEmptyInteger L'.field)).injective ?_⟩
  rw [map_one, classGroup_map_conj_eq (ringOfIntegersEquivEmptyInteger L)
    (ringOfIntegersEquivEmptyInteger L'.field) (ringOfIntegersLayerInc hLL') _
    (sIntegerLayerInc (T := ∅) hLL') (sIntegerLayerInc_injective hLL')
    (RingHom.ext fun _ ↦ Subtype.ext <| Subtype.ext <| by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        ringOfIntegersEquivEmptyInteger]; rfl) c]; exact htriv

/-- **Principalization of $\ell$-power torsion integral ideals in $\mathcal{O}_L$**. -/
theorem exists_principal_extended_ringOfIntegers_ideal {ℓ : ℕ} [Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S) (m : ℕ) (I : (Ideal (𝓞 L))⁰)
    (hI : (ClassGroup.mk0 I) ^ (ℓ ^ m) = 1) :
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'.field),
      (I.val.map (ringOfIntegersLayerInc hLL')).IsPrincipal := by
  obtain ⟨L', hLL', htriv⟩ :=
    exists_principal_extended_ringOfIntegers_classGroup hSℓ hL m (ClassGroup.mk0 I) hI
  rw [ClassGroup.map_mk0] at htriv; exact ⟨L', hLL', (ClassGroup.mk0_eq_one_iff _).mp htriv⟩

/-- **Principalization in away-from-$\ell$ rings $\mathcal{O}_L[1/\ell]$ (class-group form)**. -/
theorem exists_principal_extended_away_classGroup {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S) (m : ℕ)
    (c : ClassGroup (Localization.Away (ℓ : 𝓞 L))) (hc : c ^ (ℓ ^ m) = 1) :
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'.field),
      ClassGroup.map (awayLayerInc ℓ hLL') (awayLayerInc_injective hℓ.out.ne_zero hLL') c = 1 := by
  obtain ⟨L', hLL', htriv⟩ := exists_principal_extended_classGroup hSℓ hSℓ hL m
    (ClassGroup.mulEquiv (awayEquivPullbackInteger L ℓ hℓ.out.ne_zero) c)
    (by rw [← map_pow, hc, map_one])
  refine ⟨L', hLL',
    (ClassGroup.mulEquiv (awayEquivPullbackInteger L'.field ℓ hℓ.out.ne_zero)).injective ?_⟩
  rw [map_one, classGroup_map_conj_eq (awayEquivPullbackInteger L ℓ hℓ.out.ne_zero)
    (awayEquivPullbackInteger L'.field ℓ hℓ.out.ne_zero) (awayLayerInc ℓ hLL') _
    (sIntegerLayerInc (T := primesAboveSet F ℓ) hLL') (sIntegerLayerInc_injective hLL')
    (awayEquivPullbackInteger_comm hℓ.out.ne_zero hLL') c]; exact htriv

/-- **Principalization of $\ell$-power torsion integral ideals in $\mathcal{O}_L[1/\ell]$**. -/
theorem exists_principal_extended_away_ideal {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S) (m : ℕ) (I : (Ideal (Localization.Away (ℓ : 𝓞 L)))⁰)
    (hI : (ClassGroup.mk0 I) ^ (ℓ ^ m) = 1) :
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'.field),
      (I.val.map (awayLayerInc ℓ hLL')).IsPrincipal := by
  obtain ⟨L', hLL', htriv⟩ :=
    exists_principal_extended_away_classGroup hSℓ hL m (ClassGroup.mk0 I) hI
  rw [ClassGroup.map_mk0] at htriv; exact ⟨L', hLL', (ClassGroup.mk0_eq_one_iff _).mp htriv⟩

/-- **Finite-level $\ell^m$-divisibility up to finite extension**: every class `c` in
`ClassGroup ((primesAbovePullback T).integer L)` becomes an `ℓ ^ m`-th power in some `L' ≥ L`. -/
theorem exists_pow_eq_extended_classGroup {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S) (m : ℕ)
    (c : ClassGroup ((primesAbovePullback (E := L) T).integer L)) :
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'.field)
      (d : ClassGroup ((primesAbovePullback (E := L'.field) T).integer L'.field)),
      d ^ (ℓ ^ m) = ClassGroup.map (sIntegerLayerInc (T := T) hLL')
        (sIntegerLayerInc_injective hLL') c := by
  let G := ClassGroup ((primesAbovePullback (E := L) T).integer L)
  let : Fintype G := Fintype.ofFinite G; let h : ℕ := Fintype.card G
  let a : ℕ := h.factorization ℓ; let r : ℕ := h / ℓ ^ a
  have hcop : Nat.Coprime r (ℓ ^ m) :=
    ((Nat.coprime_ordCompl hℓ.out Fintype.card_pos.ne').symm).pow_right m
  obtain ⟨L', hLL', htriv⟩ := exists_principal_extended_classGroup hSℓ hTS hL a (c ^ r)
    (by rw [← pow_mul, mul_comm r (ℓ ^ a), Nat.ordProj_mul_ordCompl_eq_self h ℓ, pow_card_eq_one])
  let φ := ClassGroup.map (sIntegerLayerInc (T := T) hLL') (sIntegerLayerInc_injective hLL')
  exact ⟨L', hLL', φ (c ^ Nat.gcdB r (ℓ ^ m)), pow_eq_of_coprime_torsion φ c hcop htriv⟩

end Principalization

/-! ### 4. Directed Colimits, $R_\infty$, Primary Picard Vanishing, and $\ell$-Divisibility -/

section MaximalPicardVanishing

variable (F : Type u) [Field F] [NumberField F]

/-- The integral closure of `T.integer F` inside `maximalUnramifiedSep F S`. -/
@[expose]
def sMaximalIntegralClosure (S T : Set (HeightOneSpectrum (𝓞 F))) :
    Subalgebra (T.integer F) ↥(maximalUnramifiedSep F S) :=
  integralClosure (T.integer F) ↥(maximalUnramifiedSep F S)

private def sepLayerInc {S : Set (HeightOneSpectrum (𝓞 F))} (L : UnramifiedSepLayer F S) :
    L.field →ₐ[F] ↥(maximalUnramifiedSep F S) :=
  IntermediateField.inclusion (by rw [maximalUnramifiedSep_def]; exact le_sSup L.mem)

private def sepLayerSubfield (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) : Subfield ↥(maximalUnramifiedSep F S) :=
  (L.field.comap (maximalUnramifiedSep F S).val).toSubfield

private def sepLayerSIntegerSubring (S T : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) : Subring ↥(maximalUnramifiedSep F S) :=
  ((primesAbovePullback (E := L.field) T).integer L.field).toSubring.map (sepLayerInc F L).toRingHom

private lemma sepLayerSIntegerSubring_mono {S T : Set (HeightOneSpectrum (𝓞 F))}
    {L₁ L₂ : UnramifiedSepLayer F S} (h₁₂ : L₁ ≤ L₂) :
    sepLayerSIntegerSubring F S T L₁ ≤ sepLayerSIntegerSubring F S T L₂ :=
  fun _ ⟨y, hy, hx⟩ ↦ hx ▸ ⟨IntermediateField.inclusion h₁₂ y,
    (sIntegerLayerInc (T := T) h₁₂ ⟨y, hy⟩).property, rfl⟩

private lemma sepLayerSIntegerSubring_frac (S T : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) (x : ↥(maximalUnramifiedSep F S))
    (hx : x ∈ sepLayerSubfield F S L) :
    ∃ a ∈ sepLayerSIntegerSubring F S T L, ∃ b ∈ sepLayerSIntegerSubring F S T L,
      b ≠ 0 ∧ x = a / b := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective
    (A := (primesAbovePullback (E := L.field) T).integer L.field) (⟨x.val, hx⟩ : L.field)
  let inc := sepLayerInc F L
  refine ⟨inc a.val, ⟨a.val, a.property, rfl⟩, inc b.val, ⟨b.val, b.property, rfl⟩,
    fun h0 ↦ nonZeroDivisors.ne_zero hb
      (Subtype.ext (inc.injective (h0.trans (map_zero inc).symm))), Subtype.ext ?_⟩
  have h := congrArg (fun z : L.field ↦ z.val) hab
  rw [IntermediateField.coe_div] at h ⊢; exact h.symm

/-- Every element of `sMaximalIntegralClosure F S T` lies in `(primesAbovePullback T).integer L`
for some finite Galois layer `L : UnramifiedSepLayer F S`, and conversely. -/
theorem mem_sMaximalIntegralClosure_iff_exists_layer (S T : Set (HeightOneSpectrum (𝓞 F)))
    (x : ↥(maximalUnramifiedSep F S)) :
    x ∈ sMaximalIntegralClosure F S T ↔
      ∃ (L : UnramifiedSepLayer F S) (y : L.field),
        y ∈ (primesAbovePullback (E := L.field) T).integer L.field ∧ y.val = x.val := by
  refine ⟨fun hx ↦ ?_, fun ⟨L, y, hy, hyx⟩ ↦ ?_⟩
  · obtain ⟨L, hL, hxL⟩ := exists_mem_sepSet_of_mem_sSup x.property
    let lay : UnramifiedSepLayer F S := ⟨L, hL⟩
    have : NumberField lay.field := instNumberFieldUnramifiedSepLayer lay
    let inc : lay.field →ₐ[T.integer F] ↥(maximalUnramifiedSep F S) :=
      (sepLayerInc F lay).restrictScalars (T.integer F)
    exact ⟨lay, ⟨x.val, hxL⟩, by
      rw [← SetLike.mem_coe, ← integralClosure_integer_eq_primesAbovePullback T]
      exact (isIntegral_algHom_iff inc inc.injective).mp hx, rfl⟩
  · have hy_int : IsIntegral (T.integer F) y := by
      change y ∈ (integralClosure (T.integer F) L.field : Set L.field)
      rw [integralClosure_integer_eq_primesAbovePullback T]; exact hy
    have hmap := hy_int.map ((sepLayerInc F L).restrictScalars (T.integer F))
    exact (Subtype.ext hyx : sepLayerInc F L y = x) ▸ hmap

/-- Transition map on finite-level `T`-integer class groups over `UnramifiedSepLayer F S`. -/
def sIntegerClassGroupTransition (S T : Set (HeightOneSpectrum (𝓞 F)))
    (L₁ L₂ : UnramifiedSepLayer F S) (h₁₂ : L₁ ≤ L₂) :
    ClassGroup ((primesAbovePullback (E := L₁.field) T).integer L₁.field) →*
      ClassGroup ((primesAbovePullback (E := L₂.field) T).integer L₂.field) :=
  ClassGroup.map (sIntegerLayerInc (T := T) h₁₂) (sIntegerLayerInc_injective h₁₂)

scoped instance instDirectedSystemSIntegerClassGroup (S T : Set (HeightOneSpectrum (𝓞 F))) :
    DirectedSystem
      (fun L : UnramifiedSepLayer F S ↦
        ClassGroup ((primesAbovePullback (E := L.field) T).integer L.field))
      (fun L₁ L₂ h ↦ sIntegerClassGroupTransition F S T L₁ L₂ h) where
  map_self _ x := ClassGroup.map_id x
  map_map _ _ _ _ _ x := ClassGroup.map_map _ _ _ _ x

/-- Directed colimit $\varinjlim_{L \in \mathcal{E}_{F, S}} \mathrm{Cl}(\mathcal{O}_{L, T_L})$. -/
@[expose]
def colimSIntegerClassGroup (S T : Set (HeightOneSpectrum (𝓞 F))) : Type u :=
  DirectLimit (fun L : UnramifiedSepLayer F S ↦
    ClassGroup ((primesAbovePullback (E := L.field) T).integer L.field))
    (sIntegerClassGroupTransition F S T)

instance instCommGroupColimSIntegerClassGroup (S T : Set (HeightOneSpectrum (𝓞 F))) :
    CommGroup (colimSIntegerClassGroup F S T) := inferInstanceAs (CommGroup (DirectLimit _ _))

/-- Transition map on finite-level away-from-$\ell$ class groups. -/
def awayClassGroupTransition (S : Set (HeightOneSpectrum (𝓞 F))) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (L₁ L₂ : UnramifiedSepLayer F S) (h₁₂ : L₁ ≤ L₂) :
    ClassGroup (Localization.Away (ℓ : 𝓞 L₁.field)) →*
      ClassGroup (Localization.Away (ℓ : 𝓞 L₂.field)) :=
  ClassGroup.map (awayLayerInc ℓ h₁₂) (awayLayerInc_injective hℓ.out.ne_zero h₁₂)

scoped instance instDirectedSystemAwayClassGroup (S : Set (HeightOneSpectrum (𝓞 F)))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    DirectedSystem
      (fun L : UnramifiedSepLayer F S ↦ ClassGroup (Localization.Away (ℓ : 𝓞 L.field)))
      (fun L₁ L₂ h ↦ awayClassGroupTransition F S ℓ L₁ L₂ h) where
  map_self L x := (classGroup_map_congr _ Function.injective_id (awayLayerInc_id ℓ L.field) x).trans
    (ClassGroup.map_id x)
  map_map _ _ _ h₁₂ h₂₃ x := (ClassGroup.map_map _ _ _ _ x).trans
    (classGroup_map_congr _ _ (awayLayerInc_comp ℓ h₁₂ h₂₃) x)

/-- Directed colimit $\varinjlim_{L \in \mathcal{E}_{F, S}} \mathrm{Cl}(\mathcal{O}_L[1/\ell])$. -/
@[expose]
def colimAwayClassGroup (S : Set (HeightOneSpectrum (𝓞 F))) (ℓ : ℕ) [Fact ℓ.Prime] : Type u :=
  DirectLimit (fun L : UnramifiedSepLayer F S ↦ ClassGroup (Localization.Away (ℓ : 𝓞 L.field)))
    (awayClassGroupTransition F S ℓ)

instance instCommGroupColimAwayClassGroup (S : Set (HeightOneSpectrum (𝓞 F)))
    (ℓ : ℕ) [Fact ℓ.Prime] : CommGroup (colimAwayClassGroup F S ℓ) :=
  inferInstanceAs (CommGroup (DirectLimit _ _))

private def sepLayerRingEquiv (S T : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) :
    (primesAbovePullback (E := L.field) T).integer L.field ≃+* sepLayerSIntegerSubring F S T L :=
  let f : (primesAbovePullback (E := L.field) T).integer L.field →+*
      sepLayerSIntegerSubring F S T L :=
    { toFun := fun x ↦ ⟨sepLayerInc F L x.val, ⟨x.val, x.property, rfl⟩⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  RingEquiv.ofBijective f
    ⟨fun _ _ h ↦ Subtype.ext <| Subtype.ext <| congrArg (fun z ↦ z.val.val) h,
     fun ⟨_, y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, Subtype.ext hyx⟩⟩

/-- **Canonical colimit-to-integral-closure class-group isomorphism**. -/
def colimSIntegerClassGroupEquiv (S T : Set (HeightOneSpectrum (𝓞 F))) :
    colimSIntegerClassGroup F S T ≃* ClassGroup (sMaximalIntegralClosure F S T) := by
  have hTopEq : ∀ x : ↥(maximalUnramifiedSep F S),
      x ∈ (⨆ L, sepLayerSIntegerSubring F S T L : Subring ↥(maximalUnramifiedSep F S)) ↔
        x ∈ sMaximalIntegralClosure F S T := fun x ↦ by
    rw [mem_iSup_subring_iff _ (fun _ _ h ↦ sepLayerSIntegerSubring_mono F h),
      mem_sMaximalIntegralClosure_iff_exists_layer]
    exact ⟨fun ⟨L, y, hy, hyx⟩ ↦ ⟨L, y, hy, congrArg Subtype.val hyx⟩,
      fun ⟨L, y, hy, hyx⟩ ↦ ⟨L, y, hy, Subtype.ext hyx⟩⟩
  let eTop : ↥(⨆ L, sepLayerSIntegerSubring F S T L : Subring ↥(maximalUnramifiedSep F S)) ≃+*
      sMaximalIntegralClosure F S T :=
    { toFun := fun x ↦ ⟨x.val, (hTopEq x.val).mp x.property⟩
      invFun := fun y ↦ ⟨y.val, (hTopEq y.val).mpr y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eColim := directLimitMulEquiv (f := sIntegerClassGroupTransition F S T)
    (g := directedClassGroupMap (sepLayerSIntegerSubring F S T)
      (fun _ _ h ↦ sepLayerSIntegerSubring_mono F h))
    (fun L ↦ ClassGroup.mulEquiv (sepLayerRingEquiv F S T L))
    fun L₁ L₂ h x ↦ classGroup_map_conj_eq (sepLayerRingEquiv F S T L₁)
      (sepLayerRingEquiv F S T L₂) (sIntegerLayerInc (T := T) h) (sIntegerLayerInc_injective h)
      (directedSubringInc _ _ h) (Subring.inclusion_injective _)
      (RingHom.ext fun _ ↦ Subtype.ext <| Subtype.ext <| by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          sepLayerRingEquiv]; rfl) x
  exact eColim.trans ((directLimitClassGroupEquiv (sepLayerSIntegerSubring F S T)
    (fun _ _ h ↦ sepLayerSIntegerSubring_mono F h) (sepLayerSubfield F S) (fun _ _ h _ hx ↦ h hx)
    (fun x ↦ let ⟨L, hL, hxL⟩ := exists_mem_sepSet_of_mem_sSup x.property; ⟨⟨L, hL⟩, hxL⟩)
    (fun _ _ ⟨y, _, hy⟩ ↦ hy ▸ y.property) (sepLayerSIntegerSubring_frac F S T)).trans
    (ClassGroup.mulEquiv eTop))

/-- **Canonical colimit-to-Picard isomorphism**
$\varinjlim_L \mathrm{Cl}(\mathcal{O}_{L, T_L}) \simeq^* \mathrm{Pic}(R_\infty(F, S, T))$. -/
def colimSIntegerClassGroupEquivPic (S T : Set (HeightOneSpectrum (𝓞 F))) :
    colimSIntegerClassGroup F S T ≃* CommRing.Pic (sMaximalIntegralClosure F S T) :=
  (colimSIntegerClassGroupEquiv F S T).trans (ClassGroup.equivPic (sMaximalIntegralClosure F S T))

/-- Canonical isomorphism $\varinjlim_L \mathrm{Cl}(\mathcal{O}_L[1/\ell]) \simeq^*
\varinjlim_L \mathrm{Cl}(\mathcal{O}_{L, S_\ell(L)})$. -/
def colimAwayEquivColimSInteger (S : Set (HeightOneSpectrum (𝓞 F))) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    colimAwayClassGroup F S ℓ ≃* colimSIntegerClassGroup F S (primesAboveSet F ℓ) :=
  directLimitMulEquiv (f := awayClassGroupTransition F S ℓ)
    (g := sIntegerClassGroupTransition F S (primesAboveSet F ℓ))
    (fun L ↦ ClassGroup.mulEquiv (awayEquivPullbackInteger L.field ℓ hℓ.out.ne_zero))
    fun L₁ L₂ h x ↦ classGroup_map_conj_eq (awayEquivPullbackInteger L₁.field ℓ hℓ.out.ne_zero)
      (awayEquivPullbackInteger L₂.field ℓ hℓ.out.ne_zero) (awayLayerInc ℓ h)
      (awayLayerInc_injective hℓ.out.ne_zero h)
      (sIntegerLayerInc (T := primesAboveSet F ℓ) h) (sIntegerLayerInc_injective h)
      (awayEquivPullbackInteger_comm hℓ.out.ne_zero h) x

/-- Canonical isomorphism $\varinjlim_L \mathrm{Cl}(\mathcal{O}_L[1/\ell]) \simeq^*
\mathrm{Pic}(R_\infty(F, S, S_\ell(F)))$. -/
def colimAwayClassGroupEquivPic (S : Set (HeightOneSpectrum (𝓞 F))) (ℓ : ℕ) [Fact ℓ.Prime] :
    colimAwayClassGroup F S ℓ ≃* CommRing.Pic (sMaximalIntegralClosure F S (primesAboveSet F ℓ)) :=
  (colimAwayEquivColimSInteger F S ℓ).trans
    (colimSIntegerClassGroupEquivPic F S (primesAboveSet F ℓ))

variable {F}

private lemma subsingleton_ker_powMonoidHom_of_injective {G : Type*} [CommGroup G] {n : ℕ}
    (h : Function.Injective (fun x : G ↦ x ^ n)) :
    Subsingleton (powMonoidHom n : G →* G).ker :=
  ⟨fun a b ↦ Subtype.ext <| h ((MonoidHom.mem_ker.mp a.property).trans
    (MonoidHom.mem_ker.mp b.property).symm)⟩

private lemma pow_bijective_of_mulEquiv {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) {n : ℕ} (h : Function.Bijective (fun x : G ↦ x ^ n)) :
    Function.Bijective (fun y : H ↦ y ^ n) := by
  have hcomp : (fun y : H ↦ y ^ n) = e ∘ (fun x : G ↦ x ^ n) ∘ e.symm := funext fun y ↦ by
    simp only [Function.comp_apply, ← map_pow, MulEquiv.apply_symm_apply]
  rw [hcomp]; exact e.bijective.comp (h.comp e.symm.bijective)

/-- **Unique $\ell^m$-divisibility of the colimit class group**: $x \mapsto x^{\ell^m}$ is
bijective on $\varinjlim_{L \in \mathcal{E}_{F, S}} \mathrm{Cl}(\mathcal{O}_{L, T_L})$. -/
theorem pow_primePow_bijective_colimSIntegerClassGroup {ℓ : ℕ} [Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S) (m : ℕ) :
    Function.Bijective (fun x : colimSIntegerClassGroup F S T ↦ x ^ (ℓ ^ m)) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · change Function.Injective (powMonoidHom (ℓ ^ m) : colimSIntegerClassGroup F S T →* _)
    rw [injective_iff_map_eq_one]; intro x hx
    induction x using DirectLimit.induction with
    | ih L c =>
      have hx' : (⟦⟨L, c ^ (ℓ ^ m)⟩⟧ : DirectLimit _ (sIntegerClassGroupTransition F S T)) = 1 := hx
      obtain ⟨L₁, hLL₁, h1⟩ := (DirectLimit.exists_eq_one _).mp hx'
      let c₁ := sIntegerClassGroupTransition F S T L L₁ hLL₁ c
      obtain ⟨L₂, hL₁L₂, htriv⟩ := exists_principal_extended_classGroup hSℓ hTS L₁.mem m c₁
        (by rw [← map_pow]; exact h1)
      change (⟦⟨L, c⟩⟧ : DirectLimit _ (sIntegerClassGroupTransition F S T)) = 1
      rw [DirectLimit.exists_eq_one]; refine ⟨L₂, hLL₁.trans hL₁L₂, ?_⟩
      rw [← DirectedSystem.map_map (f := fun A B h ↦ sIntegerClassGroupTransition F S T A B h)
        hLL₁ hL₁L₂ c]; exact htriv
  · induction x using DirectLimit.induction with
    | ih L c =>
      obtain ⟨L', hLL', d, hd⟩ := exists_pow_eq_extended_classGroup hSℓ hTS L.mem m c
      refine ⟨⟦⟨L', d⟩⟧, ?_⟩
      change (⟦⟨L', d ^ (ℓ ^ m)⟩⟧ : DirectLimit _ (sIntegerClassGroupTransition F S T)) = ⟦⟨L, c⟩⟧
      rw [hd]
      exact (DirectLimit.eq_of_le (f := sIntegerClassGroupTransition F S T) ⟨L, c⟩ L' hLL').symm

/-- **Unique $\ell^m$-divisibility of $\mathrm{Pic}(R_\infty(F, S, T))$**. -/
theorem pow_primePow_bijective_pic_sMaximalIntegralClosure {ℓ : ℕ} [Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S) (m : ℕ) :
    Function.Bijective (fun x : CommRing.Pic (sMaximalIntegralClosure F S T) ↦ x ^ (ℓ ^ m)) :=
  pow_bijective_of_mulEquiv (colimSIntegerClassGroupEquivPic F S T)
    (pow_primePow_bijective_colimSIntegerClassGroup hSℓ hTS m)

/-- **Primary Picard torsion vanishing ($\mathrm{Pic}(R_\infty)[\ell^m] = 0$)**. -/
theorem subsingleton_torsion_pic_sMaximalIntegralClosure {ℓ : ℕ} [Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S) (m : ℕ) :
    Subsingleton (powMonoidHom (ℓ ^ m) : CommRing.Pic (sMaximalIntegralClosure F S T) →* _).ker :=
  subsingleton_ker_powMonoidHom_of_injective
    (pow_primePow_bijective_pic_sMaximalIntegralClosure hSℓ hTS m).left

/-- **Unique $\ell^m$-divisibility of $\varinjlim_L \mathrm{Cl}(\mathcal{O}_L[1/\ell])$**. -/
theorem pow_primePow_bijective_colimAwayClassGroup {ℓ : ℕ} [Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (m : ℕ) :
    Function.Bijective (fun x : colimAwayClassGroup F S ℓ ↦ x ^ (ℓ ^ m)) :=
  pow_bijective_of_mulEquiv (colimAwayEquivColimSInteger F S ℓ).symm
    (pow_primePow_bijective_colimSIntegerClassGroup hSℓ hSℓ m)

/-- Primary Picard torsion vanishing for the away-from-$\ell$ maximal integral closure. -/
theorem subsingleton_torsion_pic_awayMaximal {ℓ : ℕ} [Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (m : ℕ) :
    Subsingleton (powMonoidHom (ℓ ^ m) :
      CommRing.Pic (sMaximalIntegralClosure F S (primesAboveSet F ℓ)) →* _).ker :=
  subsingleton_torsion_pic_sMaximalIntegralClosure hSℓ hSℓ m

end MaximalPicardVanishing

/-! ### 5. Transport to $F_S \subseteq \overline{F}$ and Odd-Prime Acyclicity -/

section AlgebraicClosureBridge

variable (F : Type u) [Field F] [NumberField F]

/-- Canonical isomorphism `SeparableClosure F ≃ₐ[F] AlgebraicClosure F`. -/
def separableClosureEquivAlgebraicClosure : SeparableClosure F ≃ₐ[F] AlgebraicClosure F := by
  let φ : SeparableClosure F →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  refine AlgEquiv.ofBijective φ ⟨φ.injective, fun y ↦ ?_⟩
  let p := minpoly F y
  obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.mp
    (IsAlgClosed.splits (p.map (algebraMap F (SeparableClosure F))))
  rw [((minpoly.monic (Algebra.IsIntegral.isIntegral y)).map _).leadingCoeff, Polynomial.C_1,
    one_mul] at hs
  have hmap := congrArg (Polynomial.map φ.toRingHom) hs
  have hcomp : φ.toRingHom.comp (algebraMap F (SeparableClosure F)) =
      algebraMap F (AlgebraicClosure F) := φ.comp_algebraMap
  rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod] at hmap
  have heval : Polynomial.eval y (p.map (algebraMap F (AlgebraicClosure F))) = 0 := by
    rw [Polynomial.eval_map_algebraMap]; exact minpoly.aeval F y
  rw [hmap, Polynomial.eval_multiset_prod] at heval
  obtain ⟨_, hq, hq0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval)
  obtain ⟨_, hr, rfl⟩ := Multiset.mem_map.mp hq
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hr
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
  exact ⟨z, hq0.symm⟩

omit [NumberField F] in
private lemma isUnramifiedIn_of_algEquiv_fields {L₁ L₂ : Type*} [Field L₁] [Algebra F L₁]
    [Field L₂] [Algebra F L₂] (e : L₁ ≃ₐ[F] L₂) {p : Ideal (𝓞 F)}
    (h : Algebra.IsUnramifiedIn (𝓞 L₁) p) : Algebra.IsUnramifiedIn (𝓞 L₂) p := by
  let eInt : 𝓞 L₁ ≃ₐ[𝓞 F] 𝓞 L₂ := { RingOfIntegers.mapRingEquiv e.toRingEquiv with
    commutes' := fun r ↦ RingOfIntegers.ext <| by
      change e (algebraMap F L₁ (r : F)) = algebraMap F L₂ (r : F); exact e.commutes (r : F) }
  intro Q hQprime hQlies; have : Q.IsPrime := hQprime
  let Q₁ : Ideal (𝓞 L₁) := Ideal.comap eInt.toRingHom Q
  have : Q₁.IsPrime := Ideal.comap_isPrime eInt.toRingHom Q
  have hQ₁_lies : Q₁.LiesOver p := ⟨by
    rw [hQlies.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
    exact congrArg (Ideal.comap · Q) (RingHom.ext fun r ↦ (eInt.commutes r).symm)⟩
  exact (AlgEquiv.isUnramifiedAt_iff_of_eq_comap eInt (p := Q₁) rfl).mp
    (h Q₁ inferInstance hQ₁_lies)

/-- Canonical $F$-algebra isomorphism
`↥(maximalUnramifiedSep F S) ≃ₐ[F] ↥(unramifiedOutsideMaximalField F S)`. -/
def maximalUnramifiedSepEquivUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 F))) :
    ↥(maximalUnramifiedSep F S) ≃ₐ[F] ↥(unramifiedOutsideMaximalField F S) := by
  let e := separableClosureEquivAlgebraicClosure F
  have hmap_eq : (maximalUnramifiedSep F S).map e.toAlgHom = unramifiedOutsideMaximalField F S := by
    apply le_antisymm
    · rw [maximalUnramifiedSep_def, IntermediateField.map_le_iff_le_comap]
      refine sSup_le fun L ⟨hfinL, hgalL, hurL⟩ ↦ ?_
      rw [← IntermediateField.map_le_iff_le_comap, unramifiedOutsideMaximalField_def]
      let eL : L ≃ₐ[F] L.map e.toAlgHom := IntermediateField.equivMap L e.toAlgHom
      have : FiniteDimensional F L := hfinL; have : IsGalois F L := hgalL
      exact le_sSup ⟨Module.Finite.equiv eL.toLinearEquiv,
        { to_isSeparable := Algebra.IsSeparable.of_integral F _,
          to_normal := Normal.of_algEquiv eL },
        fun v hv ↦ isUnramifiedIn_of_algEquiv_fields F eL (hurL v hv)⟩
    · rw [unramifiedOutsideMaximalField_def]
      refine sSup_le fun M ⟨hfinM, hgalM, hurM⟩ ↦ ?_
      let L : IntermediateField F (SeparableClosure F) := M.map e.symm.toAlgHom
      let eM : M ≃ₐ[F] L := IntermediateField.equivMap M e.symm.toAlgHom
      have : FiniteDimensional F M := hfinM; have : IsGalois F M := hgalM
      have hL_le : L ≤ maximalUnramifiedSep F S := le_sSup ⟨Module.Finite.equiv eM.toLinearEquiv,
        { to_isSeparable := Algebra.IsSeparable.of_algHom (f := L.val),
          to_normal := Normal.of_algEquiv eM },
        fun v hv ↦ isUnramifiedIn_of_algEquiv_fields F eM (hurM v hv)⟩
      intro y hy; exact ⟨e.symm y, hL_le ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  exact (IntermediateField.equivMap (maximalUnramifiedSep F S) e.toAlgHom).trans
    (IntermediateField.equivOfEq hmap_eq)

/-- The integral closure of `T.integer F` inside `unramifiedOutsideMaximalField F S`. -/
@[expose]
def unramifiedOutsideIntegralClosure (S T : Set (HeightOneSpectrum (𝓞 F))) :
    Subalgebra (T.integer F) ↥(unramifiedOutsideMaximalField F S) :=
  integralClosure (T.integer F) ↥(unramifiedOutsideMaximalField F S)

variable {F}

/-- **Local-integrality characterization**: $x \in F_S$ is integral over $\mathcal{O}_{F, T}$ iff
$x$ is locally integral at every prime $v \notin T$. -/
theorem mem_unramifiedOutsideIntegralClosure_iff_isLocallyIntegralAt
    {S T : Set (HeightOneSpectrum (𝓞 F))} (x : ↥(unramifiedOutsideMaximalField F S)) :
    x ∈ unramifiedOutsideIntegralClosure F S T ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
        IsLocallyIntegralAt F v (x.val : AlgebraicClosure F) := by
  obtain ⟨M, ⟨hfinM, hgalM, hurM⟩, hxM, -⟩ :=
    exists_galois_unramifiedOutside_pair x.property (unramifiedOutsideMaximalField F S).one_mem
  have : FiniteDimensional F M := hfinM; have : NumberField M := NumberField.of_module_finite F M
  have hM_le : M ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def]; exact le_sSup ⟨hfinM, hgalM, hurM⟩
  let inc : M →ₐ[T.integer F] ↥(unramifiedOutsideMaximalField F S) :=
    (IntermediateField.inclusion hM_le).restrictScalars (T.integer F)
  let xM : M := ⟨x.val, hxM⟩
  have hinc_xM : inc xM = x := Subtype.ext rfl
  refine ⟨fun hx v hv ↦ ?_, fun hloc ↦ ?_⟩
  · have hx_mem : xM ∈ (primesAbovePullback (E := M) T).integer M := by
      rw [← SetLike.mem_coe, ← integralClosure_integer_eq_primesAbovePullback T]
      exact (isIntegral_algHom_iff inc inc.injective).mp (hinc_xM.symm ▸ hx)
    exact (isLocallyIntegralAt_iff_valuation_le_one M.val v xM).mpr fun w hw ↦
      hx_mem w (by change w.under (𝓞 F) ∉ T; rwa [hw])
  · have hx_intM : IsIntegral (T.integer F) xM := by
      change xM ∈ (integralClosure (T.integer F) M : Set M)
      rw [integralClosure_integer_eq_primesAbovePullback T]
      exact fun w hw ↦ (isLocallyIntegralAt_iff_valuation_le_one M.val (w.under (𝓞 F)) xM).mp
        (hloc (w.under (𝓞 F)) hw) w rfl
    exact hinc_xM ▸ hx_intM.map inc

/-- **Unique $\ell^m$-divisibility of $\mathrm{Pic}(\mathrm{Int}(\mathcal{O}_{F, T}, F_S))$**. -/
theorem pow_primePow_bijective_pic_unramifiedOutsideIntegralClosure {ℓ : ℕ} [Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S) (m : ℕ) :
    Function.Bijective
      (fun x : CommRing.Pic (unramifiedOutsideIntegralClosure F S T) ↦ x ^ (ℓ ^ m)) :=
  let e := (maximalUnramifiedSepEquivUnramifiedOutside F S).restrictScalars (T.integer F)
  let eR : sMaximalIntegralClosure F S T ≃+* unramifiedOutsideIntegralClosure F S T :=
    { toFun := fun x ↦ ⟨e x.val, x.property.map e.toAlgHom⟩
      invFun := fun y ↦ ⟨e.symm y.val, y.property.map e.symm.toAlgHom⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul e x₁.val x₂.val)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e x₁.val x₂.val) }
  pow_bijective_of_mulEquiv
    ((ClassGroup.equivPic (sMaximalIntegralClosure F S T)).symm.trans <|
      (ClassGroup.mulEquiv eR).trans
        (ClassGroup.equivPic (unramifiedOutsideIntegralClosure F S T)))
    (pow_primePow_bijective_pic_sMaximalIntegralClosure hSℓ hTS m)

/-- **Primary Picard torsion vanishing on $F_S$**. -/
theorem subsingleton_torsion_pic_unramifiedOutsideIntegralClosure {ℓ : ℕ} [Fact ℓ.Prime]
    {S T : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (hTS : T ⊆ S) (m : ℕ) :
    Subsingleton (powMonoidHom (ℓ ^ m) :
      CommRing.Pic (unramifiedOutsideIntegralClosure F S T) →* _).ker :=
  subsingleton_ker_powMonoidHom_of_injective
    (pow_primePow_bijective_pic_unramifiedOutsideIntegralClosure hSℓ hTS m).left

end AlgebraicClosureBridge

/-- **Odd-prime higher-degree vanishing for $\mu_{\ell^m}(F_S)$**: for $\ell \neq 2$,
$S \supseteq S_\ell(F)$, and $q > 2$, $H^q_{\mathrm{cont}}(G_{F, S}, \mu_{\ell^m}(F_S)) = 0$. -/
theorem subsingleton_continuousCohomology_sClosureRootsAdd_of_odd_prime {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (m q : ℕ) (hq : 2 < q) :
    Subsingleton (continuousCohomology q (TauCeti.ofDiscreteModule ℤ
      (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ m)))) :=
  TauCeti.cohomologicalDimensionLE_iff.mp
    ((TauCeti.cohomologicalDimensionAt_le_iff ℓ (unramifiedOutsideGaloisGroup F S) 2).mp
      (cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two hℓ2 F S hSℓ))
    (SClosureRootsAdd F S (ℓ ^ m)) (fun x ↦ ⟨m, SClosureRootsAdd.nsmul_self_eq_zero x⟩) q hq

/-! ### 6. Non-Vacuity Witness over $\mathbb{Q}$ at $\ell = 3$ -/

example : Subsingleton (powMonoidHom (3 ^ 2) :
    CommRing.Pic (sMaximalIntegralClosure ℚ (primesAboveSet ℚ 3) (primesAboveSet ℚ 3)) →* _).ker :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  subsingleton_torsion_pic_awayMaximal (F := ℚ) (ℓ := 3) (S := primesAboveSet ℚ 3)
    (Set.Subset.refl _) 2

end PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish

end
