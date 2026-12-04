module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperLib.NumberTheory.ShimuraVarieties.AlgebraicQexpansionPrinciple
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-! # Regular Proper Flat Integral Toroidal Compactifications and `q`-Expansion Integrality
Regular proper flat integral toroidal compactifications over `\mathbb{Z}[1/N]` and
`\mathcal{O}_K[1/N]`, cone-dependent toric charts, `\omega`, and mod-`\mathfrak{p}` `q`-expansion
integrality (Faltings--Chai 1990; Lan 2013). -/
public section
noncomputable section
namespace PaperLib.IntegralModel
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory NumberField TauCeti.AlgebraicGeometry
  NumberTheory.ShimuraVarieties AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
open scoped NumberField TensorProduct BigOperators
/-! ## Section 1: Integral Base Rings `\mathbb{Z}[1/N]` and `\mathcal{O}_K[1/N]` -/
/-- Localized ring of integers `\mathbb{Z}[1/N] = \mathrm{Localization.Away}\,(N : \mathbb{Z})`. -/
abbrev IntAway (N : ℕ) : Type := Localization.Away (N : ℤ)
/-- Localized ring of algebraic integers `\mathcal{O}_K[1/N]` of a field `K`. -/
abbrev RingOfIntegersAway (K : Type*) [Field K] (N : ℕ) : Type _ := Localization.Away (N : 𝓞 K)
/-- Canonical base-change homomorphism `\mathbb{Z}[1/N] \to \mathcal{O}_K[1/N]`. -/
@[expose] def intAwayToRingOfIntegersAway (K : Type*) [Field K] (N : ℕ) :
    IntAway N →+* RingOfIntegersAway K N :=
  IsLocalization.Away.lift (x := (N : ℤ))
    (g := (algebraMap (𝓞 K) (RingOfIntegersAway K N)).comp (Int.castRingHom (𝓞 K))) <| by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := RingOfIntegersAway K N) (N : 𝓞 K)
/-- `intAwayToRingOfIntegersAway` intertwines the canonical maps from `ℤ`. -/
theorem intAwayToRingOfIntegersAway_algebraMap (K : Type*) [Field K] (N : ℕ) (a : ℤ) :
    intAwayToRingOfIntegersAway K N (algebraMap ℤ (IntAway N) a) =
      algebraMap (𝓞 K) (RingOfIntegersAway K N) (a : 𝓞 K) :=
  IsLocalization.Away.lift_eq (x := (N : ℤ)) _ a
/-- Canonical embedding `\mathcal{O}_K[1/N] \to K` for `N ≠ 0`. -/
@[expose] def ringOfIntegersAwayToField (K : Type*) [Field K] [NumberField K]
    (N : ℕ) (hN : N ≠ 0) : RingOfIntegersAway K N →+* K :=
  IsLocalization.Away.lift (x := (N : 𝓞 K)) (g := algebraMap (𝓞 K) K) <|
    isUnit_iff_ne_zero.mpr (by simpa using (Nat.cast_ne_zero (R := K)).mpr hN)
/-- `ringOfIntegersAwayToField` extends `algebraMap (𝓞 K) K`. -/
@[simp] theorem ringOfIntegersAwayToField_algebraMap (K : Type*) [Field K] [NumberField K]
    (N : ℕ) (hN : N ≠ 0) (a : 𝓞 K) : ringOfIntegersAwayToField K N hN
      (algebraMap (𝓞 K) (RingOfIntegersAway K N) a) = algebraMap (𝓞 K) K a :=
  IsLocalization.Away.lift_eq (x := (N : 𝓞 K)) _ a
/-- Canonical embedding `\mathbb{Z}[1/N] \to \mathbb{Q}` for `N ≠ 0`. -/
@[expose] def intAwayToRat (N : ℕ) (hN : N ≠ 0) : IntAway N →+* ℚ :=
  IsLocalization.Away.lift (x := (N : ℤ)) (g := Int.castRingHom ℚ) <|
    isUnit_iff_ne_zero.mpr (by simpa using (Nat.cast_ne_zero (R := ℚ)).mpr hN)
/-- `intAwayToRat` extends `Int.cast : ℤ → ℚ`. -/
theorem intAwayToRat_algebraMap (N : ℕ) (hN : N ≠ 0) (a : ℤ) :
    intAwayToRat N hN (algebraMap ℤ (IntAway N) a) = (a : ℚ) :=
  IsLocalization.Away.lift_eq (x := (N : ℤ)) _ a
private lemma away_dedekind_aux {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {x : R} (hx : x ≠ 0) (f : Localization.Away x →+* K)
    (hf : ∀ a : R, f (algebraMap R (Localization.Away x) a) = algebraMap R K a) :
    let : Algebra (Localization.Away x) K := f.toAlgebra
    IsDedekindDomain (Localization.Away x) ∧ Function.Injective f ∧
      IsFractionRing (Localization.Away x) K ∧ f.Flat := by
  intro _; have hle : Submonoid.powers x ≤ nonZeroDivisors R :=
    fun _ ⟨m, hm⟩ ↦ hm ▸ mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hx)
  have : IsDomain (Localization.Away x) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hinj : Function.Injective f := fun p q hpq ↦ by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers x) p
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers x) q
    have hR : a * t.1 = b * s.1 := IsFractionRing.injective R K <| by
      have hp := congrArg f hs; have hq := congrArg f ht
      simp only [map_mul, hf] at hp hq ⊢; rw [← hp, ← hq, hpq]; ring
    refine (IsLocalization.map_units (Localization.Away x) (s * t)).mul_right_cancel ?_
    change p * algebraMap R _ (s.1 * t.1) = q * algebraMap R _ (s.1 * t.1)
    rw [map_mul, ← mul_assoc, hs, ← map_mul, hR, map_mul, ← ht]; ring
  have hfr : IsFractionRing (Localization.Away x) K :=
    ⟨fun s ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.coe_ne_zero s
      (hinj (h0.trans (map_zero _).symm)), fun y ↦
      let ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) y
      ⟨⟨algebraMap R _ a, ⟨algebraMap R _ s.1, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.coe_ne_zero s <| IsFractionRing.injective R K (by rw [← hf, h0]; simp)⟩⟩,
        by change y * f (algebraMap R _ s.1) = f (algebraMap R _ a); rwa [hf, hf]⟩,
     fun hab ↦ ⟨1, by simp [hinj hab]⟩⟩
  exact ⟨IsLocalization.isDedekindDomain R hle _, hinj, hfr,
    (IsLocalization.flat K (nonZeroDivisors _) : Module.Flat _ K)⟩
/-- Regularity, normality, Dedekind, injectivity, fraction field, and flatness of `IntAway N`. -/
theorem intAway_arithmetic_properties (N : ℕ) : IsRegularRing (IntAway N) ∧
    IsRegular (Spec (.of (IntAway N))) ∧ IsNormalScheme (Spec (.of (IntAway N))) ∧
    ∀ hN : N ≠ 0, IsDedekindDomain (IntAway N) ∧ Function.Injective (intAwayToRat N hN) ∧
      let : Algebra (IntAway N) ℚ := (intAwayToRat N hN).toAlgebra
      IsFractionRing (IntAway N) ℚ ∧ (intAwayToRat N hN).Flat :=
  have := TauCeti.IsRegularRing.isRegularRing_localization (Submonoid.powers (N : ℤ))
  ⟨this, inferInstance, inferInstance, fun hN ↦
    away_dedekind_aux (by exact_mod_cast hN) (intAwayToRat N hN) (intAwayToRat_algebraMap N hN)⟩
/-- Regularity, normality, Dedekind, injectivity, fraction field, and flatness of `O_K[1/N]`. -/
theorem ringOfIntegersAway_arithmetic_properties (K : Type) [Field K] [NumberField K] (N : ℕ) :
    IsRegularRing (RingOfIntegersAway K N) ∧ IsRegular (Spec (.of (RingOfIntegersAway K N))) ∧
      IsNormalScheme (Spec (.of (RingOfIntegersAway K N))) ∧ ∀ hN : N ≠ 0,
        IsDedekindDomain (RingOfIntegersAway K N) ∧
        Function.Injective (ringOfIntegersAwayToField K N hN) ∧
        Function.Injective (intAwayToRingOfIntegersAway K N) ∧
        let : Algebra (RingOfIntegersAway K N) K := (ringOfIntegersAwayToField K N hN).toAlgebra
        IsFractionRing (RingOfIntegersAway K N) K ∧ (ringOfIntegersAwayToField K N hN).Flat :=
  have := TauCeti.IsRegularRing.isRegularRing_localization (Submonoid.powers (N : 𝓞 K))
  ⟨this, inferInstance, inferInstance, fun hN ↦
    let ha := away_dedekind_aux ((Nat.cast_ne_zero (R := 𝓞 K)).mpr hN)
      (ringOfIntegersAwayToField K N hN) (ringOfIntegersAwayToField_algebraMap K N hN)
    ⟨ha.1, ha.2.1, Function.Injective.of_comp (f := ringOfIntegersAwayToField K N hN) <| by
      change Function.Injective ((ringOfIntegersAwayToField K N hN).comp _)
      rw [show (ringOfIntegersAwayToField K N hN).comp (intAwayToRingOfIntegersAway K N) =
        (algebraMap ℚ K).comp (intAwayToRat N hN) from
          IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ)) (by ext a; simp)]
      exact (algebraMap ℚ K).injective.comp ((intAway_arithmetic_properties N).2.2.2 hN).2.1,
     ha.2.2.1, ha.2.2.2⟩⟩
/-- Flatness and finite-rank `[K : ℚ]` freeness of `\mathbb{Z}[1/N] \to \mathcal{O}_K[1/N]`. -/
theorem flat_intAwayToRingOfIntegersAway (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    let : Algebra (IntAway N) (RingOfIntegersAway K N) :=
      (intAwayToRingOfIntegersAway K N).toAlgebra
    (intAwayToRingOfIntegersAway K N).Flat ∧
      Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) (IntAway N) (RingOfIntegersAway K N)) := by
  intro _; have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 K) (Submonoid.powers (N : ℤ)))
      (RingOfIntegersAway K N) := by rw [show Algebra.algebraMapSubmonoid (𝓞 K)
    (Submonoid.powers (N : ℤ)) = Submonoid.powers (N : 𝓞 K) by
      ext; simp [Algebra.algebraMapSubmonoid, Submonoid.mem_powers_iff]]; infer_instance
  have : @IsScalarTower ℤ (IntAway N) (RingOfIntegersAway K N) Algebra.toSMul _ Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (intAwayToRingOfIntegersAway_algebraMap K N z).symm
  let b := (NumberField.RingOfIntegers.basis K).localizationLocalization (IntAway N)
    (Submonoid.powers (N : ℤ)) (RingOfIntegersAway K N)
  have : Module.Free (IntAway N) (RingOfIntegersAway K N) := Module.Free.of_basis b
  exact ⟨(inferInstance : Module.Flat _ _), ⟨b.reindex (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]))⟩⟩
/-- `x ∈ K` lies in `\mathcal{O}_K[1/N]` iff `N^m · x ∈ \mathcal{O}_K` for some `m : ℕ`. -/
theorem mem_range_ringOfIntegersAwayToField_iff (K : Type*) [Field K] [NumberField K]
    (N : ℕ) (hN : N ≠ 0) (x : K) : x ∈ Set.range (ringOfIntegersAwayToField K N hN) ↔
      ∃ (a : 𝓞 K) (m : ℕ), (N : K) ^ m * x = algebraMap (𝓞 K) K a := ⟨fun ⟨r, hr⟩ ↦ by
    subst hr; obtain ⟨⟨a, _, m, rfl⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (N : 𝓞 K)) r
    have h1 := congrArg (ringOfIntegersAwayToField K N hN) hs
    simp only [map_mul, ringOfIntegersAwayToField_algebraMap, map_pow, map_natCast] at h1
    exact ⟨a, m, by rwa [mul_comm] at h1⟩, fun ⟨a, m, ham⟩ ↦
    let s : Submonoid.powers (N : 𝓞 K) := ⟨(N : 𝓞 K) ^ m, ⟨m, rfl⟩⟩
    ⟨IsLocalization.mk' (RingOfIntegersAway K N) a s, mul_left_cancel₀ (pow_ne_zero m
      ((Nat.cast_ne_zero (R := K)).mpr hN)) <| by
      simpa [s, ham] using congrArg (ringOfIntegersAwayToField K N hN)
        (IsLocalization.mk'_spec' _ a s)⟩⟩
/-- If `p` is prime, `N ≠ 0`, and `¬ (p ∣ N)`, then `p⁻¹ ∉ \mathbb{Z}[1/N]`. -/
theorem inv_prime_notMem_range_intAwayToRat {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hndvd : ¬ p ∣ N) : ((p : ℚ)⁻¹) ∉ Set.range (intAwayToRat N hN) := by
  rintro ⟨r, hr⟩; obtain ⟨⟨a, _, m, rfl⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (N : ℤ)) r
  have hq := congrArg (intAwayToRat N hN) hs
  simp only [map_mul, intAwayToRat_algebraMap, hr, Int.cast_pow, Int.cast_natCast] at hq
  have hint : ((N : ℤ) ^ m) = a * (p : ℤ) := by exact_mod_cast (by
    have h2 := congrArg (· * (p : ℚ)) hq; field_simp [Nat.cast_ne_zero.mpr hp.ne_zero] at h2
    linarith : ((N : ℚ) ^ m) = (a : ℚ) * p)
  exact hndvd (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp ⟨a, by push_cast; linarith⟩))
/-- Every `x ∈ K` admits `d > 0` clearing it into `\mathcal{O}_K`. -/
theorem exists_pos_nat_mul_mem_ringOfIntegers (K : Type*) [Field K] [NumberField K] (x : K) :
    ∃ (d : ℕ) (a : 𝓞 K), 0 < d ∧ (d : K) * x = algebraMap (𝓞 K) K a := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {s.1}))
  exact ⟨(Ideal.span {s.1}).absNorm, a * q, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (by simp [nonZeroDivisors.coe_ne_zero s])), by
    rw [show ((Ideal.span {s.1}).absNorm : K) = algebraMap (𝓞 K) K s.1 * algebraMap (𝓞 K) K q by
      simpa using congrArg (algebraMap (𝓞 K) K) hq, map_mul, mul_right_comm, mul_comm _ x, hs]⟩
/-! ## Section 2: Coupled `SiegelToroidalCompactification`, `\omega^{\otimes k}`, and Mod-`p` Map -/
section SiegelToroidalTheory
/-- Relative dimension `g (g + 1) / 2` of the Siegel moduli space `\mathcal{A}_g`. -/
@[expose] def siegelRelDim (g : ℕ) : ℕ := g * (g + 1) / 2
/-- Iterated `k`-th tensor power `\mathcal{L}^{\otimes k}` of a sheaf of modules on a scheme. -/
@[expose] def moduleTensorPow {X : Scheme.{0}} (L : X.Modules) : ℕ → X.Modules
  | 0 => 𝟙_ X.Modules | k + 1 => moduleTensorPow L k ⊗ L
/-- Global sections `H^0(X, (\bigwedge^g E)^{\otimes k})` with `S`-module structure via `π`. -/
@[expose] def GlobalHodgeSections {S : Type} [CommRing S] (X : Scheme.{0})
    (_π : X ⟶ Spec (.of S)) (E : X.Modules) (g k : ℕ) : Type :=
  Γ(moduleTensorPow ((SheafOfModules.exteriorPower X.sheaf g).obj E) k, ⊤)
/-- Additive group structure on `GlobalHodgeSections` with `zsmul` aligned to `π` (diamond-free). -/
instance instAddCommGroupGlobalHodgeSections {S : Type} [CommRing S] {X : Scheme.{0}}
    {π : X ⟶ Spec (.of S)} {E : X.Modules} {g k : ℕ} :
    AddCommGroup (GlobalHodgeSections X π E g k) :=
  let : X.Over (Spec (.of S)) := ⟨π⟩; let φ := ((X.baseRingToStructurePresheaf S).app (.op ⊤)).hom
  let M := Γ(moduleTensorPow ((SheafOfModules.exteriorPower X.sheaf g).obj E) k, ⊤)
  { (inferInstance : AddCommGroup M) with
    zsmul := fun n (x : M) ↦ φ (n : S) • x
    zsmul_zero' := fun (x : M) ↦ by change φ ((0 : ℤ) : S) • x = 0; simp
    zsmul_succ' := fun n (x : M) ↦ by
      change φ (((n.succ : ℕ) : ℤ) : S) • x = φ ((n : ℤ) : S) • x + x
      rw [Nat.cast_succ, Int.cast_add, Int.cast_one, map_add, map_one, add_smul, one_smul]
    zsmul_neg' := fun n (x : M) ↦ by
      change φ (Int.negSucc n : S) • x = -(φ (((n.succ : ℕ) : ℤ) : S) • x)
      rw [Int.cast_negSucc, map_neg, neg_smul]; simp }
/-- Canonical `S`-module structure on `GlobalHodgeSections X π E g k` induced by `π`. -/
instance instModuleGlobalHodgeSections {S : Type} [CommRing S] {X : Scheme.{0}}
    {π : X ⟶ Spec (.of S)} {E : X.Modules} {g k : ℕ} :
    Module S (GlobalHodgeSections X π E g k) := let : X.Over (Spec (.of S)) := ⟨π⟩
  Module.compHom (Γ(moduleTensorPow ((SheafOfModules.exteriorPower X.sheaf g).obj E) k, ⊤))
    ((X.baseRingToStructurePresheaf S).app (.op ⊤)).hom
/-- `ℤ`-module alignment on `GlobalHodgeSections` (reducible to `instModuleGlobalHodgeSections`). -/
@[reducible] instance instModuleIntGlobalHodgeSections {X : Scheme.{0}} {π : X ⟶ Spec (.of ℤ)}
    {E : X.Modules} {g k : ℕ} : Module ℤ (GlobalHodgeSections X π E g k) :=
  instModuleGlobalHodgeSections
/-- Data-only integral Siegel toroidal compactification over `S` with Fourier--Jacobi maps. -/
structure SiegelToroidalCompactification (g N r : ℕ) (S : Type) [CommRing S] (Cusp : Type) where
  /-- Underlying compactified scheme `\overline{\mathcal{A}}_{g, N, \Sigma}`. -/
  compactScheme : Scheme.{0}
  /-- Structure morphism `\overline{\mathcal{A}}_{g, N, \Sigma} \to \mathrm{Spec}\,S`. -/
  structHom : compactScheme ⟶ Spec (.of S)
  /-- Extended dual Lie sheaf `\mathrm{Lie}(\mathcal{G})^\vee` on `compactScheme`. -/
  cotangentSheaf : compactScheme.Modules
  /-- Symmetric cusp bilinear lattice of rank `g` over `\mathbb{Z}`. -/
  cuspLattice : PelCuspLattice ℤ g
  /-- Polyhedral boundary cone chart of rank `r` at each cusp. -/
  cuspCone : Cusp → ToroidalConeChart ℤ g r
  /-- Boundary cusp section `\mathrm{Spec}\,S \to \overline{\mathcal{A}}_{g, N, \Sigma}`. -/
  cuspSection : Cusp → (Spec (.of S) ⟶ compactScheme)
  /-- Weight-`k` `S`-linear algebraic Fourier--Jacobi expansion map at each cusp. -/
  fjExpansion : ∀ k : ℕ, Cusp → (GlobalHodgeSections compactScheme structHom cotangentSheaf g k
    →ₗ[S] FourierJacobiExpansion ℤ g S)
/-- Canonical alias `SiegelToroidalIntegralModel` for `SiegelToroidalCompactification`. -/
abbrev SiegelToroidalIntegralModel := SiegelToroidalCompactification
variable {g N r : ℕ} {S : Type} [CommRing S] {Cusp : Type}
/-- Extended Hodge line bundle `\omega = \bigwedge^g \mathrm{Lie}(\mathcal{G})^\vee`. -/
@[expose] def SiegelToroidalCompactification.hodgeBundle (M : SiegelToroidalCompactification g N r S
    Cusp) : M.compactScheme.Modules :=
  (SheafOfModules.exteriorPower M.compactScheme.sheaf g).obj M.cotangentSheaf
/-- Weight-`k` extended Hodge bundle `\omega^{\otimes k}`. -/
@[expose] def SiegelToroidalCompactification.hodgeBundlePow (M : SiegelToroidalCompactification g N
    r S Cusp) (k : ℕ) : M.compactScheme.Modules := moduleTensorPow M.hodgeBundle k
/-- Weight-`k` global sections `H^0(\overline{\mathcal{A}}, \omega^{\otimes k})` of `M`. -/
abbrev SiegelToroidalCompactification.hodgeSections (M : SiegelToroidalCompactification g N r S
    Cusp) (k : ℕ) : Type := GlobalHodgeSections M.compactScheme M.structHom M.cotangentSheaf g k
/-- Every boundary cone chart is unimodular and every cusp section splits `M.structHom`. -/
@[expose] def HasSmoothBoundaryCharts (M : SiegelToroidalCompactification g N r S Cusp) : Prop :=
  (∀ c : Cusp, IsUnimodularChart M.cuspLattice (M.cuspCone c)) ∧
    ∀ c : Cusp, M.cuspSection c ≫ M.structHom = 𝟙 (Spec (.of S))
/-- Reduced mod-`p` Fourier--Jacobi map `H^0(\omega^{\otimes k}) / p H^0 → ∏_{i ∈ T} FJ(S/p)`. -/
@[expose] def qExpansionModPQuot (M : SiegelToroidalCompactification g N r S Cusp) (k : ℕ)
    (T : Set Cusp) (p : Ideal S) : (M.hodgeSections k ⧸ (p • (⊤ : Submodule S (M.hodgeSections k))))
      →ₗ[S] (T → FourierJacobiExpansion ℤ g (S ⧸ p)) :=
  Submodule.liftQ (p • (⊤ : Submodule S (M.hodgeSections k)))
    { toFun := fun w i ↦ mapCoeffs (Ideal.Quotient.mkₐ S p).toLinearMap (M.fjExpansion k i.1 w)
      map_add' := fun _ _ ↦ funext fun _ ↦ by rw [map_add, map_add]; rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ by rw [map_smul, map_smul]; rfl } fun w hw ↦
    LinearMap.mem_ker.mpr <| funext fun i ↦ ext_expansion fun h ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Submodule.smul_induction_on hw
        (fun _ ha _ _ ↦ by
          rw [map_smul, coeff_smul_expansion, smul_eq_mul]; exact p.mul_mem_right _ ha)
        fun _ _ hu hv ↦ by rw [map_add, coeff_add_expansion]; exact p.add_mem hu hv
/-- Katz/Faltings--Chai mod-`p` injectivity hypothesis on `T` (reduced + normal + mod-`p` inj.). -/
@[expose] def IsModPInjectiveOnCusps (M : SiegelToroidalCompactification g N r S Cusp) (k : ℕ)
    (T : Set Cusp) : Prop := IsReduced M.compactScheme ∧ IsNormalScheme M.compactScheme ∧
    ∀ p : Ideal S, p.IsMaximal → Function.Injective (qExpansionModPQuot M k T p)
/-- Coefficient-membership characterization of injectivity of `qExpansionModPQuot M k T p`. -/
theorem injective_qExpansionModPQuot_iff (M : SiegelToroidalCompactification g N r S Cusp) (k : ℕ)
    (T : Set Cusp) (p : Ideal S) : Function.Injective (qExpansionModPQuot M k T p) ↔
      ∀ w : M.hodgeSections k, (∀ i ∈ T, ∀ h : Matrix (Fin g) (Fin g) ℤ,
        (M.fjExpansion k i w).coeff h ∈ p) → w ∈ p • (⊤ : Submodule S (M.hodgeSections k)) :=
  (injective_iff_map_eq_zero _).trans ⟨fun hinj _ hw ↦ (Submodule.Quotient.mk_eq_zero _).mp <|
      hinj _ <| funext fun ⟨i, hi⟩ ↦ ext_expansion fun h ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (hw i hi h),
    fun hmem x hx ↦ let ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ x
      hw ▸ (Submodule.Quotient.mk_eq_zero _).mpr <| hmem w fun i hi h ↦
        Ideal.Quotient.eq_zero_iff_mem.mp <| congrArg
          (fun F : T → FourierJacobiExpansion ℤ g (S ⧸ p) ↦ (F ⟨i, hi⟩).coeff h) (hw ▸ hx)⟩
private lemma not_mem_smul_top_of_linear {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p : Ideal R} (hp : p.IsMaximal) (φ : M →ₗ[R] R) {w : M} (hw : φ w = 1) :
    w ∉ p • (⊤ : Submodule R M) := fun hmem ↦ hp.ne_top <| Ideal.eq_top_of_isUnit_mem p
  (hw ▸ Submodule.smul_induction_on hmem
    (fun a ha _ _ ↦ by rw [map_smul, smul_eq_mul]; exact p.mul_mem_right _ ha)
    fun _ _ h₁ h₂ ↦ by rw [map_add]; exact p.add_mem h₁ h₂) isUnit_one
/-! ## Section 3: Geometry, Cone-Dependent Toric Charts, Base Change, and Extended Hodge Bundle -/
/-- Smooth toroidal compactifications over regular `S` are flat, regular, normal, and reduced. -/
theorem siegelToroidal_flat_regular_normal_over_regular [IsRegularRing S]
    (M : SiegelToroidalIntegralModel g N r S Cusp)
    [SmoothOfRelativeDimension (siegelRelDim g) M.structHom] :
    Flat M.structHom ∧ IsRegular M.compactScheme ∧
      IsNormalScheme M.compactScheme ∧ IsReduced M.compactScheme :=
  have : Smooth M.structHom := SmoothOfRelativeDimension.smooth (siegelRelDim g) M.structHom
  have hreg : IsRegular M.compactScheme := IsRegular.of_smooth M.structHom
  ⟨inferInstance, hreg, IsRegular.isNormal, (IsRegular.isNormal (X := M.compactScheme)).isReduced⟩
/-- Flatness, regularity, normality, and reducedness over `\mathbb{Z}[1/N]`. -/
theorem siegelToroidal_flat_regular_normal_over_intAway
    (M : SiegelToroidalIntegralModel g N r (IntAway N) Cusp)
    [SmoothOfRelativeDimension (siegelRelDim g) M.structHom] : Flat M.structHom ∧
      IsRegular M.compactScheme ∧ IsNormalScheme M.compactScheme ∧ IsReduced M.compactScheme :=
  have := (intAway_arithmetic_properties N).1; siegelToroidal_flat_regular_normal_over_regular M
/-- Flatness, regularity, normality, and reducedness over `\mathcal{O}_K[1/N]`. -/
theorem siegelToroidal_flat_regular_normal_over_ringOfIntegersAway {K : Type} [Field K]
    [NumberField K] (M : SiegelToroidalIntegralModel g N r (RingOfIntegersAway K N) Cusp)
    [SmoothOfRelativeDimension (siegelRelDim g) M.structHom] : Flat M.structHom ∧
      IsRegular M.compactScheme ∧ IsNormalScheme M.compactScheme ∧ IsReduced M.compactScheme :=
  have : IsRegularRing (RingOfIntegersAway K N) := (ringOfIntegersAway_arithmetic_properties K N).1
  siegelToroidal_flat_regular_normal_over_regular M
/-- Dual cone lattice monoid `\sigma^\vee \cap \mathbb{Z}^r` attached to a maximal cone `C`. -/
@[expose] def DualConeMonoid {d : ℕ} (C : ToroidalMaximalCone d) : AddSubmonoid (Fin d → ℤ) where
  carrier := { m | ∀ j : Fin d, 0 ≤ (C.rayMatrix.transpose.mulVec m) j }; zero_mem' j := by simp
  add_mem' {a b} ha hb j := by rw [Matrix.mulVec_add, Pi.add_apply]; exact add_nonneg (ha j) (hb j)
/-- Affine toric coordinate ring `R[\sigma^\vee \cap \mathbb{Z}^r]` of a maximal cone `C`. -/
abbrev ToroidalConeRing {d : ℕ} (C : ToroidalMaximalCone d) (R : Type) [CommRing R] : Type :=
  AddMonoidAlgebra R (DualConeMonoid C)
/-- Cone-dependent affine toric chart `U_C = \mathrm{Spec}\,R[\sigma^\vee \cap \mathbb{Z}^r]`. -/
@[expose] def toroidalAffineChartHom {d : ℕ} (C : ToroidalMaximalCone d) (R : Type) [CommRing R] :
    Spec (.of (ToroidalConeRing C R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (ToroidalConeRing C R)))
/-- For unimodular `C`, `R[\sigma^\vee \cap \mathbb{Z}^r] \simeq_R R[q_1,\dots,q_d]`. -/
@[expose] def toroidalConeRingEquivMvPolynomial {d : ℕ} (C : ToroidalMaximalCone d)
    (hC : C.IsUnimodular) (R : Type) [CommRing R] :
    ToroidalConeRing C R ≃ₐ[R] MvPolynomial (Fin d) R := let U := toroidalDualMatrix C.rayMatrix
  have hUtR : C.rayMatrix.transpose * U.transpose = 1 := by
    rw [← Matrix.transpose_mul, toroidalDualMatrix_mul hC, Matrix.transpose_one]
  have hRUt : U.transpose * C.rayMatrix.transpose = 1 := by
    rw [← Matrix.transpose_mul, mul_toroidalDualMatrix hC, Matrix.transpose_one]
  AddMonoidAlgebra.domCongr R R
    { toFun := fun m ↦ Finsupp.equivFunOnFinite.symm fun j ↦
        (C.rayMatrix.transpose.mulVec m.1 j).toNat
      invFun := fun f ↦ ⟨U.transpose.mulVec fun j ↦ (f j : ℤ), fun j ↦ by
        rw [Matrix.mulVec_mulVec, hUtR, Matrix.one_mulVec]; exact Int.natCast_nonneg _⟩
      left_inv := fun m ↦ Subtype.ext <| by
        change U.transpose.mulVec (fun j ↦ ((C.rayMatrix.transpose.mulVec m.1 j).toNat : ℤ)) = m.1
        rw [show (fun j ↦ ((C.rayMatrix.transpose.mulVec m.1 j).toNat : ℤ)) =
          C.rayMatrix.transpose.mulVec m.1 from funext fun j ↦ Int.toNat_of_nonneg (m.2 j),
          Matrix.mulVec_mulVec, hRUt, Matrix.one_mulVec]
      right_inv := fun f ↦ by
        ext j; change (C.rayMatrix.transpose.mulVec (U.transpose.mulVec fun i ↦ (f i : ℤ)) j).toNat
          = _; rw [Matrix.mulVec_mulVec, hUtR, Matrix.one_mulVec]; exact Int.toNat_natCast (f j)
      map_add' := fun a b ↦ by
        ext j; change (C.rayMatrix.transpose.mulVec (a.1 + b.1) j).toNat = _
        rw [Matrix.mulVec_add, Pi.add_apply]; exact Int.toNat_add (a.2 j) (b.2 j) }
/-- Unimodular toric charts are smooth, flat, regular, normal, and preserved by subdivisions. -/
theorem toroidalAffineChart_smooth_regular_and_subdivision {d : ℕ} (R : Type) [CommRing R]
    [IsRegularRing R] (C : ToroidalMaximalCone d) (hC : C.IsUnimodular) :
    Function.Bijective C.rayMatrix.mulVec ∧
      SmoothOfRelativeDimension d (toroidalAffineChartHom C R) ∧
      Flat (toroidalAffineChartHom C R) ∧ IsRegular (Spec (.of (ToroidalConeRing C R))) ∧
      IsNormalScheme (Spec (.of (ToroidalConeRing C R))) ∧ ∀ k l : Fin d, k ≠ l →
        (C.subdivideLeft k l).IsUnimodular ∧ (C.subdivideRight k l).IsUnimodular := by
  have hsm : SmoothOfRelativeDimension d (toroidalAffineChartHom C R) := by
    rw [toroidalAffineChartHom, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr
        ((by simpa [Nat.card_eq_fintype_card] using
            Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin d) :
            Algebra.IsStandardSmoothOfRelativeDimension d R (MvPolynomial (Fin d) R)).of_algEquiv d
          (toroidalConeRingEquivMvPolynomial C hC R).symm))
  have : Smooth (toroidalAffineChartHom C R) := SmoothOfRelativeDimension.smooth d _
  have hreg := IsRegular.of_smooth (toroidalAffineChartHom C R)
  exact ⟨(coneLatticeEquiv C.rayMatrix hC).bijective, hsm, inferInstance, hreg, IsRegular.isNormal,
    fun k l hkl ↦ ⟨C.isUnimodular_subdivideLeft hC hkl, C.isUnimodular_subdivideRight hC hkl⟩⟩
private theorem rankOne_exteriorPower_gen {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})] [HasWeakSheafify J AddCommGrpCat.{0}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    [∀ X : C, (J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{0}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}]
    (R : Sheaf J CommRingCat.{0}) (E : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R))
    (q : E.LocalGeneratorsData.{0}) (hq : q.IsLocallyFreeData) (hq' : q.IsFiniteType)
    (hrank : ∀ i : q.I, Nat.card (q.generators i).I = g) :
    ∃ q' : ((SheafOfModules.exteriorPower R g).obj E).LocalGeneratorsData.{0},
      q'.IsLocallyFreeData ∧ q'.IsFiniteType ∧ ∀ i : q'.I, Nat.card (q'.generators i).I = 1 := by
  classical
  have (i : q.I) : IsIso (q.generators i).π := hq.isIso i
  have (i : q.I) : Finite (q.generators i).I := (hq'.isFiniteType i).finite
  let _ (i : q.I) : LinearOrder (q.generators i).I := linearOrderOfSTO WellOrderingRel
  refine ⟨⟨q.I, q.X, q.coversTop, fun i ↦ (q.generators i).exteriorPower g⟩,
    ⟨fun _ ↦ inferInstance⟩, ⟨fun _ ↦ ⟨inferInstance⟩⟩, fun i ↦ ?_⟩
  have : Fintype (q.generators i).I := Fintype.ofFinite _
  have : Unique (Set.powersetCard (q.generators i).I g) := ⟨⟨⟨Finset.univ, by
    simpa [← Nat.card_eq_fintype_card] using hrank i⟩⟩, fun ⟨s, hs⟩ ↦ Subtype.ext
    (Finset.eq_univ_of_card s (by simpa [← Nat.card_eq_fintype_card, hrank i] using hs))⟩
  rw [SheafOfModules.GeneratingSections.exteriorPower_I, Nat.card_eq_fintype_card]
  exact Fintype.card_unique
/-- Finite local freeness and rank-`1` line-bundle property of `\omega = \bigwedge^g E`. -/
theorem isFiniteLocallyFree_hodgeBundle (M : SiegelToroidalIntegralModel g N r S Cusp)
    (hlf : SheafOfModules.isFiniteLocallyFree M.compactScheme.ringCatSheaf M.cotangentSheaf) :
    SheafOfModules.isFiniteLocallyFree M.compactScheme.ringCatSheaf M.hodgeBundle ∧
      (∀ (q : M.cotangentSheaf.LocalGeneratorsData.{0}), q.IsLocallyFreeData → q.IsFiniteType →
        (∀ i : q.I, Nat.card (q.generators i).I = g) → ∃ q' : M.hodgeBundle.LocalGeneratorsData.{0},
          q'.IsLocallyFreeData ∧ q'.IsFiniteType ∧ ∀ i : q'.I, Nat.card (q'.generators i).I = 1) :=
  ⟨SheafOfModules.isFiniteLocallyFree_exteriorPower M.cotangentSheaf g hlf,
    fun q hq hq' hr ↦ rankOne_exteriorPower_gen M.compactScheme.sheaf M.cotangentSheaf q hq hq' hr⟩
/-- All tensor powers `\mathcal{L}^{\otimes k}` of a quasicoherent sheaf are quasicoherent. -/
theorem isQuasicoherent_moduleTensorPow {X : Scheme.{0}} (L : X.Modules) [L.IsQuasicoherent] :
    ∀ k : ℕ, (moduleTensorPow L k).IsQuasicoherent
  | 0 => TauCeti.AlgebraicGeometry.isQuasicoherent_unit X
  | k + 1 => @Scheme.Modules.isQuasicoherent_tensorObj X _ L (isQuasicoherent_moduleTensorPow L k) _
/-- Functorial compatibility of `\omega^{\otimes k}` with pullback along `f`. -/
@[expose] def pullbackHodgeBundlePowIso (M : SiegelToroidalIntegralModel g N r S Cusp)
    [M.cotangentSheaf.IsQuasicoherent] [M.hodgeBundle.IsQuasicoherent]
    {Y : Scheme.{0}} (f : Y ⟶ M.compactScheme) : ∀ k : ℕ,
    (Scheme.Modules.pullback f).obj (M.hodgeBundlePow k) ≅
      moduleTensorPow ((SheafOfModules.exteriorPower Y.sheaf g).obj
        ((Scheme.Modules.pullback f).obj M.cotangentSheaf)) k
  | 0 => Scheme.Modules.pullbackObjUnitIso f
  | k + 1 => (@Functor.Monoidal.μIso _ _ _ _ _ _
      ((ObjectProperty.ι _ : QuasicoherentSheaf _ ⥤ _) ⋙ Scheme.Modules.pullback f)
      (Scheme.Modules.pullbackToModulesBraided f).toMonoidal
      ⟨M.hodgeBundlePow k, isQuasicoherent_moduleTensorPow M.hodgeBundle k⟩
      ⟨M.hodgeBundle, inferInstance⟩).symm ≪≫ tensorIso (pullbackHodgeBundlePowIso M f k)
        (@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison f g).app _)
          (TauCeti.AlgebraicGeometry.isIso_pullbackExteriorPowerComparison_app f g
            M.cotangentSheaf))
/-- Compatibility of `\omega^{\otimes k}` with restriction along every boundary cusp section. -/
@[expose] def cuspRestrictionHodgeBundlePowIso (M : SiegelToroidalIntegralModel g N r S Cusp)
    [M.cotangentSheaf.IsQuasicoherent] [M.hodgeBundle.IsQuasicoherent] (c : Cusp) (k : ℕ) :
    (Scheme.Modules.pullback (M.cuspSection c)).obj (M.hodgeBundlePow k) ≅
      moduleTensorPow ((SheafOfModules.exteriorPower (Spec (.of S)).sheaf g).obj
        ((Scheme.Modules.pullback (M.cuspSection c)).obj M.cotangentSheaf)) k :=
  pullbackHodgeBundlePowIso M (M.cuspSection c) k
/-- **Flat base change for global sections of `\omega^{\otimes k}`** along any flat `S → S'`. -/
theorem globalSections_hodgeBundlePow_flatBaseChange {S' : Type} [CommRing S'] [Algebra S S']
    [Module.Flat S S'] (M : SiegelToroidalIntegralModel g N r S Cusp)
    [IsProper M.structHom] [M.hodgeBundle.IsQuasicoherent] (k : ℕ) :
    let : M.compactScheme.Over (Spec (.of S)) := ⟨M.structHom⟩
    let φ := Spec.map (CommRingCat.ofHom (algebraMap S S')); let Y := Limits.pullback M.structHom φ
    let gMap := Limits.pullback.fst M.structHom φ
    let : Y.Over (Spec (.of S')) := ⟨Limits.pullback.snd M.structHom φ⟩
    let H : IsPullback gMap (Y ↘ Spec (.of S')) (M.compactScheme ↘ Spec (.of S)) φ :=
      IsPullback.of_hasPullback M.structHom φ
    let Q := Γ((Scheme.Modules.pullback gMap).obj (M.hodgeBundlePow k), gMap ⁻¹ᵁ ⊤)
    let : Algebra S Γ(M.compactScheme, ⊤) :=
      ((M.compactScheme.baseRingToStructurePresheaf S).app (.op ⊤)).hom.toAlgebra
    let : Algebra S' Γ(Y, gMap ⁻¹ᵁ ⊤) :=
      ((Y.baseRingToStructurePresheaf S').app (.op (gMap ⁻¹ᵁ ⊤))).hom.toAlgebra
    let : Module S Γ(M.hodgeBundlePow k, ⊤) :=
      Module.compHom _ ((M.compactScheme.baseRingToStructurePresheaf S).app (.op ⊤)).hom
    let : Module S' Q := Module.compHom _ ((Y.baseRingToStructurePresheaf S').app (.op _)).hom
    let : Module S Q := Module.compHom _ (algebraMap S S')
    let : IsScalarTower S Γ(M.compactScheme, ⊤) Γ(M.hodgeBundlePow k, ⊤) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let : IsScalarTower S' Γ(Y, gMap ⁻¹ᵁ ⊤) Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let : IsScalarTower S S' Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange S' (gMap.pullbackSectionsBaseLinear (M.hodgeBundlePow k) ⊤ H.toCommSq) := by
  intro _ φ Y gMap _ H Q _ _ _ _ _ _ _ _
  have : (M.hodgeBundlePow k).IsQuasicoherent := isQuasicoherent_moduleTensorPow M.hodgeBundle k
  have : QuasiSeparatedSpace M.compactScheme := quasiSeparatedSpace_of_quasiSeparated M.structHom
  exact Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated (R := S) (S := S') gMap
    (M.hodgeBundlePow k) H (by simpa [Set.preimage_univ] using
      (inferInstance : QuasiCompact M.structHom).isCompact_preimage _ isOpen_univ isCompact_univ)
    isQuasiSeparated_univ
private lemma isBaseChange_hodgeSections {S' : Type} [CommRing S'] [Algebra S S'] [Module.Flat S S']
    (M : SiegelToroidalIntegralModel g N r S Cusp) [IsProper M.structHom]
    [M.hodgeBundle.IsQuasicoherent] (k : ℕ) :
    let φ := Spec.map (CommRingCat.ofHom (algebraMap S S'))
    let Y := Limits.pullback M.structHom φ; let p := Limits.pullback.fst M.structHom φ
    let : Y.Over (Spec (.of S')) := ⟨Limits.pullback.snd M.structHom φ⟩; let U := p ⁻¹ᵁ ⊤
    let Q := Γ((Scheme.Modules.pullback p).obj (M.hodgeBundlePow k), U)
    let : Module S' Q := Module.compHom Q ((Y.baseRingToStructurePresheaf S').app (.op U)).hom
    let : Module S Q := Module.compHom Q (algebraMap S S')
    let : IsScalarTower S S' Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    ∃ (sectionsMap : M.hodgeSections k →ₗ[S] Q), IsBaseChange S' sectionsMap := by
  intro φ Y p _ U Q _ _ _; exact ⟨_, globalSections_hodgeBundlePow_flatBaseChange (S' := S') M k⟩
/-- Weight-`k` Fourier--Jacobi (`q`-)expansion on `H^0(\omega^{\otimes k}) \otimes_S A`. -/
@[expose] def qExpansionAt (M : SiegelToroidalIntegralModel g N r S Cusp) (k : ℕ)
    (A : Type*) [AddCommMonoid A] [Module S A] (i : Cusp) :
    (M.hodgeSections k ⊗[S] A) →ₗ[S] FourierJacobiExpansion ℤ g A :=
  TensorProduct.lift <| LinearMap.mk₂ S
    (fun v (a : A) ↦ (⟨fun h ↦ ((M.fjExpansion k i v).coeff h) • a⟩ : FourierJacobiExpansion ℤ g A))
    (fun _ _ _ ↦ ext_expansion fun _ ↦ by
      change _ • _ = _ • _ + _ • _; rw [map_add, coeff_add_expansion, add_smul])
    (fun _ _ _ ↦ ext_expansion fun _ ↦ by
      change _ • _ = _ • (_ • _); rw [map_smul, coeff_smul_expansion, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ ext_expansion fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ ext_expansion fun _ ↦ by
      change _ • (_ • _) = _ • (_ • _); rw [smul_smul, mul_comm, smul_smul])
/-- Evaluation of `qExpansionAt` on a pure tensor `v ⊗ₜ[S] a`. -/
@[simp] theorem coeff_qExpansionAt_tmul (M : SiegelToroidalIntegralModel g N r S Cusp) (k : ℕ)
    (A : Type*) [AddCommMonoid A] [Module S A] (i : Cusp) (v : M.hodgeSections k) (a : A)
    (h : Matrix (Fin g) (Fin g) ℤ) :
    (qExpansionAt M k A i (v ⊗ₜ[S] a)).coeff h = ((M.fjExpansion k i v).coeff h) • a := rfl
/-- Scheme-theoretic flat base change of a proper `SiegelToroidalIntegralModel` along `S → S'`. -/
@[expose] def SiegelToroidalCompactification.baseChange
    (M : SiegelToroidalCompactification g N r S Cusp) (S' : Type) [CommRing S'] [Algebra S S']
    [Module.Flat S S'] [IsProper M.structHom] [M.cotangentSheaf.IsQuasicoherent]
    [M.hodgeBundle.IsQuasicoherent]
    (hsec : ∀ c : Cusp, M.cuspSection c ≫ M.structHom = 𝟙 (Spec (.of S))) :
    SiegelToroidalCompactification g N r S' Cusp :=
  let φ := Spec.map (CommRingCat.ofHom (algebraMap S S')); let Y := Limits.pullback M.structHom φ
  let gMap := Limits.pullback.fst M.structHom φ; let π' := Limits.pullback.snd M.structHom φ
  let E' : Y.Modules := (Scheme.Modules.pullback gMap).obj M.cotangentSheaf
  { compactScheme := Y, structHom := π', cotangentSheaf := E', cuspLattice := M.cuspLattice
    cuspCone := M.cuspCone, cuspSection := fun c ↦ Limits.pullback.lift (φ ≫ M.cuspSection c)
      (𝟙 (Spec (.of S'))) (by rw [Category.assoc, hsec c, Category.comp_id, Category.id_comp])
    fjExpansion := fun k i ↦
      let : Y.Over (Spec (.of S')) := ⟨π'⟩
      let : M.compactScheme.Over (Spec (.of S)) := ⟨M.structHom⟩
      let Q := Γ((Scheme.Modules.pullback gMap).obj (M.hodgeBundlePow k), gMap ⁻¹ᵁ ⊤)
      let : Module S Γ(M.hodgeBundlePow k, ⊤) :=
        Module.compHom _ ((M.compactScheme.baseRingToStructurePresheaf S).app (.op ⊤)).hom
      let : Module S' Q := Module.compHom _ ((Y.baseRingToStructurePresheaf S').app (.op _)).hom
      let : Module S Q := Module.compHom _ (algebraMap S S')
      let : IsScalarTower S S' Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      let mE := ((pullbackHodgeBundlePowIso M gMap k).inv.val.app (.op ⊤)).hom
      let mG := (((Scheme.Modules.pullback gMap).obj (M.hodgeBundlePow k)).val.map
        (homOfLE (le_top : gMap ⁻¹ᵁ ⊤ ≤ ⊤)).op).hom
      LinearMap.comp
        ({ toFun := fun z ↦ qExpansionAt M k S' i (TensorProduct.comm S S' (M.hodgeSections k) z)
           map_add' := fun _ _ ↦ by rw [map_add, map_add]
           map_smul' := fun s' z ↦ z.inductionOn (fun a v ↦ ext_expansion fun _ ↦ by
             change ((M.fjExpansion k i v).coeff _) • (s' * a) =
               s' * (((M.fjExpansion k i v).coeff _) • a); rw [Algebra.smul_def, Algebra.smul_def]
             ring) fun _ _ hx hy ↦ by
               rw [smul_add, map_add, map_add, map_add, map_add, smul_add, hx, hy] }
          : (S' ⊗[S] M.hodgeSections k) →ₗ[S'] FourierJacobiExpansion ℤ g S')
        ((globalSections_hodgeBundlePow_flatBaseChange (S' := S') M k).equiv.symm.toLinearMap.comp
          { toFun := fun s ↦ mG (mE s)
            map_add' := fun a b ↦ (congrArg mG (mE.map_add a b)).trans (mG.map_add _ _)
            map_smul' := fun s' a ↦ (congrArg mG (mE.map_smul _ a)).trans <|
              (mG.map_smul _ (mE a)).trans <| congrArg (fun x : Γ(Y, gMap ⁻¹ᵁ ⊤) ↦ x • mG (mE a))
                (ConcreteCategory.congr_hom ((Y.baseRingToStructurePresheaf S').naturality
                  (homOfLE (le_top : gMap ⁻¹ᵁ ⊤ ≤ ⊤)).op) s').symm }) }
/-- Compatibility of `\omega^{\otimes k}` with flat base change along `S → S'`. -/
@[expose] def baseChangeHodgeBundlePowIso {S' : Type} [CommRing S'] [Algebra S S']
    [Module.Flat S S'] (M : SiegelToroidalIntegralModel g N r S Cusp)
    [IsProper M.structHom] [M.cotangentSheaf.IsQuasicoherent] [M.hodgeBundle.IsQuasicoherent]
    (hsec : ∀ c : Cusp, M.cuspSection c ≫ M.structHom = 𝟙 (Spec (.of S))) (k : ℕ) :
    (Scheme.Modules.pullback (Limits.pullback.fst M.structHom
      (Spec.map (CommRingCat.ofHom (algebraMap S S'))))).obj (M.hodgeBundlePow k) ≅
        (M.baseChange S' hsec).hodgeBundlePow k := pullbackHodgeBundlePowIso M _ k
/-- Flat base change into regular `S'` preserves properness, smoothness, regularity & cusps. -/
theorem siegelToroidal_baseChange_preserves_properties {S' : Type} [CommRing S'] [Algebra S S']
    [Module.Flat S S'] [IsRegularRing S'] (M : SiegelToroidalIntegralModel g N r S Cusp)
    [IsProper M.structHom] [SmoothOfRelativeDimension (siegelRelDim g) M.structHom]
    [M.cotangentSheaf.IsQuasicoherent] [M.hodgeBundle.IsQuasicoherent]
    (hbd : HasSmoothBoundaryCharts M) : let M' := M.baseChange S' hbd.2
    IsProper M'.structHom ∧ SmoothOfRelativeDimension (siegelRelDim g) M'.structHom ∧
      Flat M'.structHom ∧ IsRegular M'.compactScheme ∧ IsNormalScheme M'.compactScheme ∧
      IsReduced M'.compactScheme ∧ HasSmoothBoundaryCharts M' := by
  intro M'; have hpb := IsPullback.of_hasPullback M.structHom
    (Spec.map (CommRingCat.ofHom (algebraMap S S')))
  have : SmoothOfRelativeDimension (siegelRelDim g) M'.structHom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (siegelRelDim g)).1 hpb inferInstance
  have hgeo := siegelToroidal_flat_regular_normal_over_regular M'
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) hpb inferInstance, inferInstance, hgeo.1,
    hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2, ⟨hbd.1, fun _ ↦ Limits.pullback.lift_snd _ _ _⟩⟩
/-- Base change along `\mathbb{Z}[1/N] \to \mathcal{O}_K[1/N]` preserves all properties. -/
theorem siegelToroidal_baseChange_intAway_to_ringOfIntegersAway (K : Type) [Field K]
    [NumberField K] (M : SiegelToroidalIntegralModel g N r (IntAway N) Cusp)
    [IsProper M.structHom] [SmoothOfRelativeDimension (siegelRelDim g) M.structHom]
    [M.cotangentSheaf.IsQuasicoherent] [M.hodgeBundle.IsQuasicoherent]
    (hbd : HasSmoothBoundaryCharts M) : let : Algebra (IntAway N) (RingOfIntegersAway K N) :=
      (intAwayToRingOfIntegersAway K N).toAlgebra
    have : Module.Flat (IntAway N) (RingOfIntegersAway K N) :=
      (flat_intAwayToRingOfIntegersAway K N).1
    let M' := M.baseChange (RingOfIntegersAway K N) hbd.2
    IsProper M'.structHom ∧ SmoothOfRelativeDimension (siegelRelDim g) M'.structHom ∧
      Flat M'.structHom ∧ IsRegular M'.compactScheme ∧ IsNormalScheme M'.compactScheme ∧
      IsReduced M'.compactScheme ∧ HasSmoothBoundaryCharts M' := by
  intro _ _; have := (ringOfIntegersAway_arithmetic_properties K N).1
  exact siegelToroidal_baseChange_preserves_properties M hbd
/-! ## Section 4: Mod-`\mathfrak{p}` Arithmetic `q`-Expansion / Fourier--Jacobi Integrality -/
/-- Formal toroidal boundary chart `q`-series in `MvPowerSeries (Fin r) A` at cusp `i`. -/
@[expose] def toroidalChartQSeries (M : SiegelToroidalIntegralModel g N r S Cusp) (k : ℕ)
    (A : Type*) [CommSemiring A] [Module S A] (i : Cusp) (f : M.hodgeSections k ⊗[S] A) :
    MvPowerSeries (Fin r) A := toConeSeries (M.cuspCone i) (qExpansionAt M k A i f)
/-- Canonical scalar-extension map `w ↦ w ⊗ₜ 1`. -/
@[expose] def integralSectionEmbed (M : SiegelToroidalIntegralModel g N r S Cusp) (k : ℕ)
    (A : Type*) [CommRing A] [Algebra S A] : M.hodgeSections k →ₗ[S] (M.hodgeSections k ⊗[S] A) :=
  (LinearMap.lTensor (M.hodgeSections k) (Algebra.linearMap S A)).comp
    (TensorProduct.rid S (M.hodgeSections k)).symm.toLinearMap
/-- Evaluation of `integralSectionEmbed` on `w`. -/
@[simp] theorem integralSectionEmbed_apply (M : SiegelToroidalIntegralModel g N r S Cusp) (k : ℕ)
    (A : Type*) [CommRing A] [Algebra S A] (w : M.hodgeSections k) :
    integralSectionEmbed M k A w = w ⊗ₜ[S] (1 : A) := by simp [integralSectionEmbed]
/-- Evaluation of `qExpansionAt` on `integralSectionEmbed`. -/
theorem coeff_qExpansionAt_integralSectionEmbed
    (M : SiegelToroidalIntegralModel g N r S Cusp) (k : ℕ) {A : Type*} [CommRing A] [Algebra S A]
    (w : M.hodgeSections k) (i : Cusp) (h : Matrix (Fin g) (Fin g) ℤ) :
    (qExpansionAt M k A i (integralSectionEmbed M k A w)).coeff h =
      algebraMap S A ((M.fjExpansion k i w).coeff h) := by
  rw [integralSectionEmbed_apply, coeff_qExpansionAt_tmul, Algebra.smul_def, mul_one]
private lemma tensor_clear_denom {K : Type*} [CommRing K] [Algebra S K]
    {M : SiegelToroidalIntegralModel g N r S Cusp} {k : ℕ} (P : S → Prop)
    (hPm : ∀ {a b}, P a → P b → P (a * b))
    (h1 : ∀ a : K, ∃ s b : S, P s ∧ algebraMap S K b = algebraMap S K s * a)
    (x : M.hodgeSections k ⊗[S] K) :
    ∃ (s : S) (w : M.hodgeSections k), P s ∧ integralSectionEmbed M k K w = s • x :=
  x.inductionOn (fun v a ↦ let ⟨s, b, hs, hb⟩ := h1 a; ⟨s, b • v, hs, by
    rw [integralSectionEmbed_apply, TensorProduct.smul_tmul, ← TensorProduct.tmul_smul,
      Algebra.smul_def, Algebra.smul_def, mul_one, hb]⟩)
    fun _ _ ⟨s₁, w₁, hs₁, hw₁⟩ ⟨s₂, w₂, hs₂, hw₂⟩ ↦ ⟨s₁ * s₂, s₂ • w₁ + s₁ • w₂, hPm hs₁ hs₂, by
      rw [map_add, map_smul, map_smul, hw₁, hw₂, smul_add, smul_smul, smul_smul, mul_comm]⟩
/-- Predicate that all weight-`k` Fourier--Jacobi coefficients on `T` lie in `im(S → K)`. -/
abbrev HasIntegralQExpansion (M : SiegelToroidalIntegralModel g N r S Cusp) (k : ℕ) (K : Type*)
    [CommRing K] [Algebra S K] (T : Set Cusp) (f : M.hodgeSections k ⊗[S] K) : Prop :=
  ∀ i ∈ T, ∀ h : Matrix (Fin g) (Fin g) ℤ,
    (qExpansionAt M k K i f).coeff h ∈ Set.range (algebraMap S K)
/-- **Dedekind Mod-`\mathfrak{p}` `q`-Expansion Integrality Principle** (Faltings--Chai; Lan). -/
theorem toroidal_qExpansion_integrality_dedekind [IsDedekindDomain S]
    {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]
    {M : SiegelToroidalIntegralModel g N r S Cusp} {k : ℕ} {T : Set Cusp}
    [Module.Flat S (M.hodgeSections k)] (hT : IsModPInjectiveOnCusps M k T)
    (f : M.hodgeSections k ⊗[S] K) :
    ((∃ f₀ : M.hodgeSections k, integralSectionEmbed M k K f₀ = f) ↔
        HasIntegralQExpansion M k K T f) ∧
      (HasIntegralQExpansion M k K T f →
        (∃! f₀ : M.hodgeSections k, integralSectionEmbed M k K f₀ = f) ∧
          HasIntegralQExpansion M k K Set.univ f ∧ ∀ (i : Cusp) (e : Fin r →₀ ℕ),
          MvPowerSeries.coeff e (toroidalChartQSeries M k K i f) ∈ Set.range (algebraMap S K)) := by
  let ι := integralSectionEmbed M k K; let qE := qExpansionAt M k K
  have hiff : (∃ f₀, ι f₀ = f) ↔ HasIntegralQExpansion M k K T f :=
    ⟨fun ⟨f₀, hf₀⟩ i _ h ↦ ⟨_, hf₀ ▸ (coeff_qExpansionAt_integralSectionEmbed M k f₀ i h).symm⟩,
     fun hint ↦ by
      let J : Ideal S :=
        { carrier := { s | ∃ w, ι w = s • f }, zero_mem' := ⟨0, by simp⟩
          add_mem' := fun ⟨wa, ha⟩ ⟨wb, hb⟩ ↦ ⟨wa + wb, by rw [map_add, ha, hb, add_smul]⟩
          smul_mem' := fun c _ ⟨w, hw⟩ ↦ ⟨c • w, by rw [map_smul, hw, smul_smul, smul_eq_mul]⟩ }
      have hJ0 : J ≠ ⊥ := by
        obtain ⟨s, w, hs, hw⟩ := tensor_clear_denom (M := M) (k := k) (K := K) (· ≠ 0) mul_ne_zero
          (fun a ↦ let ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors S) a
            ⟨t.1, b, nonZeroDivisors.coe_ne_zero t, by rw [mul_comm, ht]⟩) f
        exact fun hbot ↦ hs (Ideal.mem_bot.mp (hbot ▸ (⟨w, hw⟩ : s ∈ J)))
      by_contra hnot
      obtain ⟨p, hp_max, hJp⟩ := Ideal.exists_le_maximal J fun htop ↦
        let ⟨w, hw⟩ : (1 : S) ∈ J := htop ▸ Submodule.mem_top; hnot ⟨w, by rwa [one_smul] at hw⟩
      let pF : FractionalIdeal (nonZeroDivisors S) K := p
      let JF : FractionalIdeal (nonZeroDivisors S) K := J
      have hpF0 : pF ≠ 0 := by simpa [pF] using fun (h : p = ⊥) ↦ hJ0 (le_bot_iff.mp (h ▸ hJp))
      let sc (x : K) := LinearMap.lTensor (M.hodgeSections k) (LinearMap.mulLeft S x)
      have hmul_le : pF⁻¹ * JF ≤ JF := by
        rw [FractionalIdeal.mul_le]; intro x hx y hy
        obtain ⟨s, ⟨w, hw⟩, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
        have hmul1 (q : S) (hq : q ∈ p) : ∃ r' : S, algebraMap S K r' = x * algebraMap S K q :=
          (FractionalIdeal.mem_one_iff _).mp <| inv_mul_cancel₀ hpF0 ▸
            FractionalIdeal.mul_mem_mul hx ((FractionalIdeal.mem_coeIdeal _).mpr ⟨q, hq, rfl⟩)
        obtain ⟨t, ht⟩ := hmul1 s (hJp ⟨w, hw⟩)
        have hwp := (injective_qExpansionModPQuot_iff M k T p).mp (hT.2.2 p hp_max) w
          fun i hi h ↦ let ⟨r, hr⟩ := hint i hi h; by
            have hq := congrArg (fun E ↦ E.coeff h) (congrArg (qE i) hw)
            rw [coeff_qExpansionAt_integralSectionEmbed, map_smul, coeff_smul_expansion,
              Algebra.smul_def, ← hr, ← map_mul] at hq
            rw [IsFractionRing.injective S K hq]; exact p.mul_mem_right r (hJp ⟨w, hw⟩)
        obtain ⟨w', hw'⟩ : ∃ u', ι u' = sc x (ι w) := Submodule.smul_induction_on hwp
          (fun q hq v _ ↦ let ⟨r', hr'⟩ := hmul1 q hq; ⟨r' • v, by
            simp only [ι, integralSectionEmbed_apply, TensorProduct.smul_tmul, Algebra.smul_def,
              mul_one]; change v ⊗ₜ[S] algebraMap S K r' = v ⊗ₜ[S] (x * _); rw [hr']⟩)
          fun _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ ↦ ⟨v₁ + v₂, by rw [map_add, h₁, h₂, map_add, map_add]⟩
        exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ⟨w', hw'.trans <| hw.symm ▸ f.inductionOn
          (fun v a ↦ by
            rw [← TensorProduct.tmul_smul, Algebra.smul_def]
            change v ⊗ₜ[S] (x * (algebraMap S K s * a)) = t • (v ⊗ₜ[S] a)
            rw [← mul_assoc, ← ht, ← TensorProduct.tmul_smul, Algebra.smul_def])
          fun _ _ h₁ h₂ ↦ by rw [smul_add, map_add, smul_add, h₁, h₂]⟩, ht⟩
      have h1_le : (1 : FractionalIdeal (nonZeroDivisors S) K) ≤ pF := by
        have hJF0 : JF ≠ 0 := by simpa [JF] using hJ0
        have h2 := mul_le_mul_right (by
          simpa [mul_assoc, mul_inv_cancel₀ hJF0] using mul_le_mul_left hmul_le JF⁻¹) pF
        rwa [mul_inv_cancel₀ hpF0, mul_one] at h2
      obtain ⟨a, ha, ha1⟩ := (FractionalIdeal.mem_coeIdeal _).mp <|
        h1_le ((FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩)
      exact hp_max.ne_top (Ideal.eq_top_of_isUnit_mem p
        ((IsFractionRing.injective S K (ha1.trans (map_one _).symm)) ▸ ha) isUnit_one)⟩
  refine ⟨hiff, fun hint ↦ let ⟨f₀, hf₀⟩ := hiff.mpr hint
    have hall : HasIntegralQExpansion M k K Set.univ f :=
      fun i _ h ↦ ⟨_, hf₀ ▸ (coeff_qExpansionAt_integralSectionEmbed M k f₀ i h).symm⟩
    ⟨⟨f₀, hf₀, fun g₀ hg₀ ↦ ((Module.Flat.lTensor_preserves_injective_linearMap
      (Algebra.linearMap S K) (IsFractionRing.injective S K)).comp
      (TensorProduct.rid S _).symm.injective) (hg₀.trans hf₀.symm)⟩, hall,
      fun i e ↦ by rw [toroidalChartQSeries, coeff_toConeSeries]; exact hall i (Set.mem_univ _) _⟩⟩
/-- **Injectivity of the arithmetic `q`-expansion map** from mod-`\mathfrak{p}` injectivity. -/
theorem toroidal_qExpansion_injective [IsDedekindDomain S]
    {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]
    {M : SiegelToroidalIntegralModel g N r S Cusp} {k : ℕ} {T : Set Cusp}
    [Module.Projective S (M.hodgeSections k)] (hT : IsModPInjectiveOnCusps M k T) :
    Function.Injective (fun (f : M.hodgeSections k ⊗[S] K) (i : T) ↦ qExpansionAt M k K i.1 f) ∧
    ∀ f₁ f₂ : M.hodgeSections k ⊗[S] K, (∀ i ∈ T, qExpansionAt M k K i f₁ = qExpansionAt M k K i f₂)
      → ∀ i : Cusp, qExpansionAt M k K i f₁ = qExpansionAt M k K i f₂ := by
  classical
  let qE := qExpansionAt M k K
  have hvan (f : M.hodgeSections k ⊗[S] K) (hz : ∀ i ∈ T, qE i f = 0) : f = 0 := by
    by_contra hfne
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Finsupp.linearCombination S
      (id : M.hodgeSections k → M.hodgeSections k)) LinearMap.id
      (Finsupp.linearCombination_id_surjective S _)
    let eF := TensorProduct.equivFinsuppOfBasisLeft (N := K)
      (Finsupp.basisSingleOne : Module.Basis (M.hodgeSections k) S (M.hodgeSections k →₀ S))
    let sK := eF.toLinearMap.comp (LinearMap.rTensor K s)
    obtain ⟨j₀, hj₀⟩ : ∃ j, sK f j ≠ 0 := by
      by_contra h0; push Not at h0
      exact hfne ((eF.injective.comp <| Function.LeftInverse.injective (f := LinearMap.rTensor K s)
        (g := LinearMap.rTensor K (Finsupp.linearCombination S (id : M.hodgeSections k → _)))
        fun z ↦ by rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hs, LinearMap.rTensor_id,
          LinearMap.id_apply]) ((Finsupp.ext h0).trans (map_zero _).symm))
    let sc (x : K) := LinearMap.lTensor (M.hodgeSections k) (LinearMap.mulLeft S x)
    let c : K := (sK f j₀)⁻¹
    have hg0 (i) (hi : i ∈ T) : qE i (sc c f) = 0 := by
      rw [show qE i (sc c f) = c • qE i f from f.inductionOn (fun _ _ ↦ ext_expansion fun _ ↦ by
        rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, coeff_qExpansionAt_tmul,
          coeff_smul_expansion, coeff_qExpansionAt_tmul, smul_eq_mul, Algebra.smul_def,
          Algebra.smul_def]; ring) fun _ _ h₁ h₂ ↦ by
        rw [map_add, map_add, map_add, smul_add, h₁, h₂], hz i hi, smul_zero]
    obtain ⟨w, hw⟩ := (toroidal_qExpansion_integrality_dedekind hT (sc c f)).1.mpr
      fun i hi _ ↦ ⟨0, by rw [hg0 i hi, coeff_zero_expansion, map_zero]⟩
    have hsK_tmul (v) (a) : sK (v ⊗ₜ[S] a) j₀ = algebraMap S K (s v j₀) * a := by
      rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Finsupp.basisSingleOne_repr,
        LinearEquiv.refl_apply, Algebra.smul_def]
    have hsw : s w j₀ = 1 := IsFractionRing.injective S K <| by
      have hsc : sK (sc c f) j₀ = c * sK f j₀ := f.inductionOn (fun _ _ ↦ by
        rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hsK_tmul, hsK_tmul]; ring)
        fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply,
          mul_add, h₁, h₂]
      have h1 := congrArg (fun z ↦ sK z j₀) hw
      rw [hsc, inv_mul_cancel₀ hj₀, integralSectionEmbed_apply, hsK_tmul, mul_one] at h1
      rwa [map_one]
    obtain ⟨p, hp_max⟩ := Ideal.exists_maximal S
    exact not_mem_smul_top_of_linear hp_max ((Finsupp.lapply j₀).comp s) hsw <|
      (injective_qExpansionModPQuot_iff M k T p).mp (hT.2.2 p hp_max) w fun i hi h ↦ by
        have h0 : algebraMap S K ((M.fjExpansion k i w).coeff h) = 0 := by
          rw [← coeff_qExpansionAt_integralSectionEmbed, hw, hg0 i hi, coeff_zero_expansion]
        rw [IsFractionRing.injective S K (h0.trans (map_zero _).symm)]; exact p.zero_mem
  have heq (f₁ f₂) (h : ∀ i ∈ T, qE i f₁ = qE i f₂) : f₁ = f₂ :=
    sub_eq_zero.mp (hvan (f₁ - f₂) fun i hi ↦ by rw [map_sub, h i hi, sub_self])
  exact ⟨fun _ _ hfn ↦ heq _ _ fun i hi ↦ congrFun hfn ⟨i, hi⟩, fun _ _ h i ↦ by rw [heq _ _ h]⟩
/-- **Arithmetic `q`-Expansion Integrality over `\mathcal{O}_K[1/N]`** (Faltings--Chai; Lan). -/
theorem toroidal_qExpansion_integrality (K : Type) [Field K] [NumberField K] (hN : N ≠ 0)
    {M : SiegelToroidalIntegralModel g N r (RingOfIntegersAway K N) Cusp}
    {k : ℕ} {T : Set Cusp} [Module.Projective (RingOfIntegersAway K N) (M.hodgeSections k)]
    (hT : IsModPInjectiveOnCusps M k T) :
    let : Algebra (RingOfIntegersAway K N) K := (ringOfIntegersAwayToField K N hN).toAlgebra
    ∀ f : M.hodgeSections k ⊗[RingOfIntegersAway K N] K,
      (f = 0 ↔ ∀ i ∈ T, qExpansionAt M k K i f = 0) ∧
        ((∃ f₀ : M.hodgeSections k, integralSectionEmbed M k K f₀ = f) ↔
          HasIntegralQExpansion M k K T f) ∧ (HasIntegralQExpansion M k K T f →
          (∃! f₀ : M.hodgeSections k, integralSectionEmbed M k K f₀ = f) ∧
            HasIntegralQExpansion M k K Set.univ f ∧ ∀ (i : Cusp) (e : Fin r →₀ ℕ),
              MvPowerSeries.coeff e (toroidalChartQSeries M k K i f) ∈
                Set.range (ringOfIntegersAwayToField K N hN)) := by
  intro _ f; have hOK := (ringOfIntegersAway_arithmetic_properties K N).2.2.2 hN
  have : IsDedekindDomain (RingOfIntegersAway K N) := hOK.1
  have : IsFractionRing (RingOfIntegersAway K N) K := hOK.2.2.2.1
  have hmain := toroidal_qExpansion_integrality_dedekind (K := K) hT f
  exact ⟨⟨by rintro rfl _ _; exact map_zero _, fun hz ↦ (toroidal_qExpansion_injective (K := K)
    hT).1 (funext fun ⟨i, hi⟩ ↦ (hz i hi).trans (map_zero _).symm)⟩, hmain.1, hmain.2⟩
/-- **Scheme-theoretic flat base-change bridge for `toroidal_qExpansion_integrality`**. -/
theorem toroidal_qExpansion_integrality_of_isBaseChange (K : Type) [Field K] [NumberField K]
    (hN : N ≠ 0) {M : SiegelToroidalIntegralModel g N r (RingOfIntegersAway K N) Cusp}
    {k : ℕ} {T : Set Cusp} [Module.Projective (RingOfIntegersAway K N) (M.hodgeSections k)]
    (hT : IsModPInjectiveOnCusps M k T)
    {H0_K : Type*} [AddCommGroup H0_K] [Module K H0_K] [Module (RingOfIntegersAway K N) H0_K] :
    let : Algebra (RingOfIntegersAway K N) K := (ringOfIntegersAwayToField K N hN).toAlgebra
    ∀ [IsScalarTower (RingOfIntegersAway K N) K H0_K]
      (sectionsMap : M.hodgeSections k →ₗ[RingOfIntegersAway K N] H0_K)
      (hbc : IsBaseChange K sectionsMap) (s : H0_K),
      (∃ f₀ : M.hodgeSections k, sectionsMap f₀ = s) ↔ HasIntegralQExpansion M k K T
        (TensorProduct.comm (RingOfIntegersAway K N) K (M.hodgeSections k) (hbc.equiv.symm s)) := by
  intro _ _ sectionsMap hbc s
  let sw := TensorProduct.comm (RingOfIntegersAway K N) K (M.hodgeSections k)
  rw [← (toroidal_qExpansion_integrality K hN hT (sw (hbc.equiv.symm s))).2.1]
  exact ⟨fun ⟨f₀, hf₀⟩ ↦ ⟨f₀, by
      rw [hbc.equiv.injective (by rw [LinearEquiv.apply_symm_apply, hbc.equiv_tmul, one_smul, hf₀] :
        hbc.equiv (hbc.equiv.symm s) = hbc.equiv (1 ⊗ₜ[RingOfIntegersAway K N] f₀))]; simp [sw]⟩,
    fun ⟨f₀, hf₀⟩ ↦ ⟨f₀, by
      have hs := congrArg hbc.equiv (sw.injective (by simpa [sw] using hf₀.symm) :
        hbc.equiv.symm s = 1 ⊗ₜ[RingOfIntegersAway K N] f₀)
      rw [LinearEquiv.apply_symm_apply, hbc.equiv_tmul, one_smul] at hs; exact hs.symm⟩⟩
/-- **Bounded denominators**: every `K`-rational section clears into `\mathcal{O}_K[1/N]`. -/
theorem toroidal_qExpansion_bounded_denominators (K : Type) [Field K] [NumberField K]
    (hN : N ≠ 0) {M : SiegelToroidalIntegralModel g N r (RingOfIntegersAway K N) Cusp} {k : ℕ} :
    let : Algebra (RingOfIntegersAway K N) K := (ringOfIntegersAwayToField K N hN).toAlgebra
    ∀ f : M.hodgeSections k ⊗[RingOfIntegersAway K N] K, ∃ (d : ℕ) (f₀ : M.hodgeSections k),
      0 < d ∧ integralSectionEmbed M k K f₀ = (d : RingOfIntegersAway K N) • f ∧
      ∀ (i : Cusp) (h : Matrix (Fin g) (Fin g) ℤ), (d : K) * (qExpansionAt M k K i f).coeff h ∈
        Set.range (ringOfIntegersAwayToField K N hN) := by
  intro _ f; obtain ⟨_, f₀, ⟨d, hd, rfl⟩, hf₀⟩ := tensor_clear_denom (M := M) (k := k) (K := K)
    (fun s : RingOfIntegersAway K N ↦ ∃ d : ℕ, 0 < d ∧ s = d)
    (fun ⟨d₁, h₁, e₁⟩ ⟨d₂, h₂, e₂⟩ ↦ ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, by rw [e₁, e₂, Nat.cast_mul]⟩)
    (fun a ↦ let ⟨d, b, hd, hdb⟩ := exists_pos_nat_mul_mem_ringOfIntegers K a
      ⟨d, algebraMap (𝓞 K) _ b, ⟨d, hd, rfl⟩, by
        change ringOfIntegersAwayToField K N hN (algebraMap (𝓞 K) _ b) =
          ringOfIntegersAwayToField K N hN (d : _) * a
        rw [ringOfIntegersAwayToField_algebraMap, map_natCast, hdb]⟩) f
  refine ⟨d, f₀, hd, hf₀, fun i h ↦ ⟨(M.fjExpansion k i f₀).coeff h, ?_⟩⟩
  have hfj := congrArg (fun z ↦ (qExpansionAt M k K i z).coeff h) hf₀
  rw [coeff_qExpansionAt_integralSectionEmbed, map_smul, coeff_smul_expansion] at hfj
  simpa [Algebra.smul_def, map_natCast, RingHom.algebraMap_toAlgebra] using hfj
end SiegelToroidalTheory
/-! ## Section 5: Closed Ground Realizations and Genuine Sharpness Counterexamples -/
/-- Trivialized rank-`g` free sheaf `\mathcal{O}_X^{\oplus g}` as an object of `X.Modules`. -/
@[expose] def freeDualLieSheaf (X : Scheme.{0}) (g : ℕ) : X.Modules := SheafOfModules.free (Fin g)
/-- Isomorphism `(\bigwedge^g \mathcal{O}_X^{\oplus g})^{\otimes k} \cong \mathcal{O}_X`. -/
@[expose] def freeHodgeBundlePowIso (X : Scheme.{0}) (g : ℕ) :
    ∀ k : ℕ, moduleTensorPow ((SheafOfModules.exteriorPower X.sheaf g).obj (freeDualLieSheaf X g)) k
      ≅ 𝟙_ X.Modules
  | 0 => Iso.refl _
  | k + 1 => have : Unique (Set.powersetCard (Fin g) g) := ⟨⟨⟨Finset.univ, by simp⟩⟩,
      fun ⟨s, hs⟩ ↦ Subtype.ext (Finset.eq_univ_of_card s (by simpa using hs))⟩
    tensorIso (freeHodgeBundlePowIso X g k) ((SheafOfModules.exteriorPowerFreeIso (Fin g) g) ≪≫
      coproductUniqueIso (fun _ : Set.powersetCard (Fin g) g ↦ 𝟙_ X.Modules)) ≪≫ λ_ (𝟙_ X.Modules)
/-- Quasicoherence, local freeness, and nonvanishing of `\bigwedge^g \mathcal{O}_X^{\oplus g}`. -/
theorem free_hodgeBundle_props (X : Scheme.{0}) (g : ℕ) :
    let E := freeDualLieSheaf X g; let ω := (SheafOfModules.exteriorPower X.sheaf g).obj E
    E.IsQuasicoherent ∧ ω.IsQuasicoherent ∧ SheafOfModules.isFiniteLocallyFree X.ringCatSheaf E ∧
      (Nontrivial Γ(X, ⊤) → ¬ Limits.IsZero ω) := by
  intro E ω; have eω : ω ≅ 𝟙_ X.Modules := (λ_ ω).symm ≪≫ freeHodgeBundlePowIso X g 1
  exact ⟨(inferInstance : (SheafOfModules.free (R := X.ringCatSheaf) (Fin g)).IsQuasicoherent),
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso eω.symm
      (TauCeti.AlgebraicGeometry.isQuasicoherent_unit X),
    ⟨(inferInstance : SheafOfModules.isLocallyFree X.ringCatSheaf (SheafOfModules.free (Fin g))),
      TauCeti.SheafOfModules.isFinitePresentation_free (Fin g)⟩, fun _ hz ↦
      zero_ne_one (@Subsingleton.elim Γ(X, ⊤) (ModuleCat.isZero_iff_subsingleton.mp
        ((SheafOfModules.evaluation X.ringCatSheaf (.op ⊤)).map_isZero (hz.of_iso eω.symm))) 0 1)⟩
/-- `S`-linear identification of `GlobalHodgeSections` for `\mathcal{O}_X^{\oplus g}` with `Γ`. -/
@[expose] def freeGlobalHodgeSectionsEquiv {S : Type} [CommRing S] (X : Scheme.{0})
    (π : X ⟶ Spec (.of S)) (g k : ℕ) : let : X.Over (Spec (.of S)) := ⟨π⟩
    let : Algebra S Γ(X, ⊤) := ((X.baseRingToStructurePresheaf S).app (.op ⊤)).hom.toAlgebra
    GlobalHodgeSections X π (freeDualLieSheaf X g) g k ≃ₗ[S] Γ(X, ⊤) :=
  let : X.Over (Spec (.of S)) := ⟨π⟩
  let : Algebra S Γ(X, ⊤) := ((X.baseRingToStructurePresheaf S).app (.op ⊤)).hom.toAlgebra
  let e1 := ((SheafOfModules.evaluation X.ringCatSheaf (.op ⊤)).mapIso
    (freeHodgeBundlePowIso X g k)).toLinearEquiv
  { toFun := fun s ↦ (e1 s : Γ(X, ⊤)), invFun := fun r ↦ e1.symm r, left_inv := e1.symm_apply_apply
    right_inv := e1.apply_symm_apply, map_add' := e1.map_add
    map_smul' := fun c a ↦ e1.map_smul (((X.baseRingToStructurePresheaf S).app (.op ⊤)).hom c) a }
/-- Evaluation of global extended Hodge sections of `\mathcal{O}_X^{\oplus g}` along a section. -/
@[expose] def freeCuspEval {S : Type} [CommRing S] (X : Scheme.{0}) (π : X ⟶ Spec (.of S))
    (g k : ℕ) (sec : Spec (.of S) ⟶ X) (hsec : sec ≫ π = 𝟙 (Spec (.of S))) :
    GlobalHodgeSections X π (freeDualLieSheaf X g) g k →ₗ[S] S :=
  let : X.Over (Spec (.of S)) := ⟨π⟩
  let : Algebra S Γ(X, ⊤) := ((X.baseRingToStructurePresheaf S).app (.op ⊤)).hom.toAlgebra
  { toFun := fun s ↦ (Scheme.ΓSpecIso _).hom (sec.appTop (freeGlobalHodgeSectionsEquiv X π g k s))
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun c a ↦ by
      rw [map_smul, Algebra.smul_def, map_mul, map_mul, smul_eq_mul, RingHom.id_apply]; congr 1
      refine (congrArg (fun x ↦ (Scheme.ΓSpecIso _).hom (sec.appTop x))
        ((ConcreteCategory.congr_hom (Scheme.baseRingToStructurePresheaf_app_top S X) c).trans
          (Scheme.Modules.baseRingToGlobalSections_apply S X c))).trans ?_
      change ((Scheme.ΓSpecIso _).inv ≫ π.appTop ≫ sec.appTop ≫ (Scheme.ΓSpecIso _).hom) c = c
      rw [← Category.assoc π.appTop, ← Scheme.Hom.comp_appTop, hsec, Scheme.Hom.id_appTop,
        Category.id_comp, Iso.inv_hom_id]; rfl }
/-- Constant-cone Fourier--Jacobi map built from `freeCuspEval` along a boundary cone chart. -/
@[expose] def freeConstFj {S : Type} [CommRing S] (X : Scheme.{0}) (π : X ⟶ Spec (.of S))
    {g r : ℕ} (k : ℕ) (cone : ToroidalConeChart ℤ g r) (sec : Spec (.of S) ⟶ X)
    (hsec : sec ≫ π = 𝟙 (Spec (.of S))) :
    GlobalHodgeSections X π (freeDualLieSheaf X g) g k →ₗ[S] FourierJacobiExpansion ℤ g S :=
  (coneFjMap S cone).comp (LinearMap.pi fun _ ↦ freeCuspEval X π g k sec hsec)
private def freeGlobalSectionsEquivBase {S : Type} [CommRing S] (X : Scheme.{0})
    (π : X ⟶ Spec (.of S)) (g k : ℕ) (sec : Spec (.of S) ⟶ X) (hsec : sec ≫ π = 𝟙 (Spec (.of S)))
    (hbij : let : X.Over (Spec (.of S)) := ⟨π⟩
      Function.Bijective (Scheme.Modules.baseRingToGlobalSections S X)) :
    GlobalHodgeSections X π (freeDualLieSheaf X g) g k ≃ₗ[S] S :=
  let : X.Over (Spec (.of S)) := ⟨π⟩
  LinearEquiv.ofBijective (freeCuspEval X π g k sec hsec) <|
    (Function.Bijective.of_comp_iff _ ((freeGlobalHodgeSectionsEquiv X π g k).symm.bijective.comp
      hbij)).mp <| (congrArg Function.Bijective (funext fun c ↦ by
        simp only [Function.comp_apply, id_eq, freeCuspEval, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.apply_symm_apply, Scheme.Modules.baseRingToGlobalSections_apply]
        change ((Scheme.ΓSpecIso (.of S)).inv ≫ π.appTop ≫ sec.appTop ≫
          (Scheme.ΓSpecIso (.of S)).hom) c = c
        rw [← Category.assoc π.appTop, ← Scheme.Hom.comp_appTop, hsec, Scheme.Hom.id_appTop,
          Category.id_comp, Iso.inv_hom_id]; rfl)).mpr Function.bijective_id
private lemma modPInj_of_rankOne {g N r : ℕ} {S : Type} [CommRing S] {Cusp : Type}
    {M : SiegelToroidalIntegralModel g N r S Cusp} {k : ℕ} {T : Set Cusp}
    (hred : IsReduced M.compactScheme) (hnorm : IsNormalScheme M.compactScheme)
    (eSec : M.hodgeSections k ≃ₗ[S] S) (c : Cusp) (hcT : c ∈ T) (h : Matrix (Fin g) (Fin g) ℤ)
    (u uInv : S) (hinv : uInv * u = 1) (hcoeff : ∀ w, (M.fjExpansion k c w).coeff h = u * eSec w) :
    IsModPInjectiveOnCusps M k T :=
  ⟨hred, hnorm, fun p _ ↦ (injective_qExpansionModPQuot_iff M k T p).mpr fun w hw ↦ by
    rw [show w = (eSec w) • eSec.symm 1 from eSec.injective (by simp)]
    exact Submodule.smul_mem_smul (by
      rw [← one_mul (eSec w), ← hinv, mul_assoc]
      exact p.mul_mem_left uInv (hcoeff w ▸ hw c hcT h)) Submodule.mem_top⟩
private lemma inv_nat_mem_range_intAwayToRat (N : ℕ) (hN : N ≠ 0) :
    ∃ r : IntAway N, intAwayToRat N hN r = (N : ℚ)⁻¹ :=
  let u := (IsLocalization.Away.algebraMap_isUnit (S := IntAway N) (N : ℤ)).unit
  ⟨(u⁻¹ : (IntAway N)ˣ), eq_inv_of_mul_eq_one_right <| by
    have h1 : intAwayToRat N hN u * intAwayToRat N hN (u⁻¹ : (IntAway N)ˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [show intAwayToRat N hN u = (N : ℚ) by
      change intAwayToRat N hN (algebraMap ℤ _ (N : ℤ)) = _; simp] at h1⟩
/-- Rank-`1` (genus `g = 1`) Siegel modular cusp lattice `Sym_1(\mathbb{Z}) = \mathbb{Z}`. -/
@[expose] def siegelOneLattice : PelCuspLattice ℤ 1 where traceHom := AddMonoidHom.id ℤ; gram := 1
/-- Standard unimodular rank-`1` boundary cone chart at `∞`. -/
@[expose] def siegelOneCone : ToroidalConeChart ℤ 1 1 where
  ray _ := Matrix.of ![![1]]; dualBase _ := Matrix.of ![![1]]
/-- Unimodularity of the genus-`1` cusp cone `siegelOneCone`. -/
theorem isUnimodular_siegelOneCone : IsUnimodularChart siegelOneLattice siegelOneCone :=
  ⟨fun a ↦ by fin_cases a; ext i j; fin_cases i; fin_cases j; rfl,
    fun a b ↦ by fin_cases a; fin_cases b; decide⟩
/-- Toy genus-`1`, level-`N` projective model `\mathbb{P}^1_{\mathbb{Z}[1/N]}` scaled by `scale`. -/
@[expose] def genusOneScaledModel (N : ℕ) (scale : IntAway N) :
    SiegelToroidalIntegralModel 1 N 1 (IntAway N) Unit where
  compactScheme := projectiveLine (IntAway N)
  structHom := projectiveLine (IntAway N) ↘ Spec (.of (IntAway N))
  cotangentSheaf := freeDualLieSheaf (projectiveLine (IntAway N)) 1
  cuspLattice := siegelOneLattice; cuspCone _ := siegelOneCone
  cuspSection _ := projectiveLine.infinitySection (IntAway N)
  fjExpansion k _ := scale • freeConstFj (projectiveLine (IntAway N)) _ k siegelOneCone
    (projectiveLine.infinitySection (IntAway N)) (projectiveLine.infinitySection_over (IntAway N))
/-- Toy genus-`1`, level-`5` projective integral toroidal model `\mathbb{P}^1_{\mathbb{Z}[1/5]}`. -/
abbrev genusOneModularModel := genusOneScaledModel 5 1
/-- Toy genus-`1` model over `\mathbb{Z}[1/N]` whose boundary `q`-expansion is ramified by `2`. -/
abbrev ramifiedLevelTwoModel (N : ℕ) := genusOneScaledModel N 2
private def genusOneSecEquiv (N : ℕ) (scale : IntAway N) (k : ℕ) :
    (genusOneScaledModel N scale).hodgeSections k ≃ₗ[IntAway N] IntAway N :=
  freeGlobalSectionsEquivBase (projectiveLine _) (projectiveLine _ ↘ Spec (.of _)) 1 k
    (projectiveLine.infinitySection _) (projectiveLine.infinitySection_over _)
    (projectiveLine.bijective_baseRingToGlobalSections _)
private lemma genusOne_coeff (N : ℕ) (scale : IntAway N) (k : ℕ)
    (w : (genusOneScaledModel N scale).hodgeSections k) :
    ((genusOneScaledModel N scale).fjExpansion k () w).coeff (siegelOneCone.dualBase 0) =
      scale * genusOneSecEquiv N scale k w := by
  change scale * (coneFjMap _ siegelOneCone (fun _ ↦ genusOneSecEquiv N scale k w)).coeff _ = _
  rw [coeff_coneFjMap_dualBase isUnimodular_siegelOneCone]
/-- Ground Realization 1 (toy genus-`1` `\mathbb{P}^1_{\mathbb{Z}[1/5]}`): regularity & `1/5`. -/
theorem genusOne_modular_compactification_regular_and_qExpansion :
    let M := genusOneModularModel
    let : Algebra (IntAway 5) ℚ := (intAwayToRat 5 (by decide)).toAlgebra
    Flat M.structHom ∧ IsRegular M.compactScheme ∧ IsNormalScheme M.compactScheme ∧
      SheafOfModules.isFiniteLocallyFree M.compactScheme.ringCatSheaf M.hodgeBundle ∧
      ¬ Limits.IsZero M.hodgeBundle ∧ HasSmoothBoundaryCharts M ∧
      IsModPInjectiveOnCusps M 2 Set.univ ∧ (∃ f : M.hodgeSections 2 ⊗[IntAway 5] ℚ,
        (qExpansionAt M 2 ℚ () f).coeff (siegelOneCone.dualBase 0) = (5 : ℚ)⁻¹ ∧
        (∃! f₀ : M.hodgeSections 2, integralSectionEmbed M 2 ℚ f₀ = f)) := by
  intro M _; have : SmoothOfRelativeDimension (siegelRelDim 1) M.structHom :=
    (inferInstance : SmoothOfRelativeDimension 1 (projectiveLine (IntAway 5) ↘ Spec (.of _)))
  have hgeo := siegelToroidal_flat_regular_normal_over_intAway M
  have hpr := free_hodgeBundle_props (projectiveLine (IntAway 5)) 1
  have h5 := (intAway_arithmetic_properties 5).2.2.2 (by decide); let eSec := genusOneSecEquiv 5 1 2
  have : IsDedekindDomain (IntAway 5) := h5.1; have : IsFractionRing (IntAway 5) ℚ := h5.2.2.1
  have hmod := modPInj_of_rankOne hgeo.2.2.2 hgeo.2.2.1 eSec () (Set.mem_univ _)
    (siegelOneCone.dualBase 0) 1 1 (mul_one 1) (genusOne_coeff 5 1 2)
  have : Module.Free (IntAway 5) (M.hodgeSections 2) := Module.Free.of_equiv eSec.symm
  obtain ⟨r5, hr5⟩ := inv_nat_mem_range_intAwayToRat 5 (by decide)
  let f₀ := eSec.symm r5; let f := integralSectionEmbed M 2 ℚ f₀
  exact ⟨hgeo.1, hgeo.2.1, hgeo.2.2.1, (isFiniteLocallyFree_hodgeBundle M hpr.2.2.1).1,
    hpr.2.2.2 (projectiveLine.bijective_baseRingToGlobalSections (IntAway 5)).1.nontrivial,
    ⟨fun _ ↦ isUnimodular_siegelOneCone, fun _ ↦ projectiveLine.infinitySection_over _⟩, hmod,
    ⟨f, by
      rw [coeff_qExpansionAt_integralSectionEmbed, genusOne_coeff, one_mul, eSec.apply_symm_apply]
      exact hr5, let hp := toroidal_qExpansion_integrality_dedekind (K := ℚ) hmod f
      (hp.2 (hp.1.mp ⟨f₀, rfl⟩)).1⟩⟩
/-- Canonical diagonal finite étale double cover `Spec (S × S) ⟶ Spec S`. -/
@[expose] def diagSpecHom (S : Type) [CommRing S] : Spec (.of (S × S)) ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id S) (RingHom.id S)))
/-- `diagSpecHom S : Spec (S × S) ⟶ Spec S` is finite (hence proper) and smooth of rel. dim. `0`. -/
theorem diagSpecHom_proper_and_smoothZero (S : Type) [CommRing S] :
    IsProper (diagSpecHom S) ∧ SmoothOfRelativeDimension 0 (diagSpecHom S) := by
  have hdiag : diagSpecHom S = inv (coprodSpec S S) ≫ coprod.desc (𝟙 _) (𝟙 _) :=
    (IsIso.eq_inv_comp _).mpr <| by apply coprod.hom_ext <;> (
      simp only [coprodSpec_inl_assoc, coprodSpec_inr_assoc, coprod.inl_desc, coprod.inr_desc,
        diagSpecHom, ← Spec.map_comp, ← CommRingCat.ofHom_comp];
      exact (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id (.of S)))
  have : IsFinite (coprod.desc (𝟙 (Spec (.of S))) (𝟙 (Spec (.of S)))) := inferInstance
  let 𝒰 : (Spec (.of S) ⨿ Spec (.of S)).OpenCover.{0} := coprodOpenCover (Spec (.of S)) _
  have (j : 𝒰.I₀) : IsAffine (𝒰.X j) := by
    rcases j with ⟨⟩ | ⟨⟩ <;> exact inferInstanceAs (IsAffine (Spec (.of S)))
  have : SmoothOfRelativeDimension 0 (coprod.desc (𝟙 (Spec (.of S))) (𝟙 (Spec (.of S)))) :=
    HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 0) 𝒰 fun j ↦ by
      rw [← HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 0)]
      rcases j with _ | _
      · change SmoothOfRelativeDimension 0 (coprod.inl ≫ coprod.desc (𝟙 (Spec (.of S))) _)
        rw [coprod.inl_desc]; infer_instance
      · change SmoothOfRelativeDimension 0 (coprod.inr ≫ coprod.desc _ (𝟙 (Spec (.of S))))
        rw [coprod.inr_desc]; infer_instance
  rw [hdiag]; exact ⟨inferInstance, inferInstance⟩
/-- Projective threefold `(\mathbb{P}^1_R)^3` of relative dimension `3 = siegelRelDim 2`. -/
abbrev projLineCube (R : Type) [CommRing R] : Scheme.{0} :=
  let π := projectiveLine R ↘ Spec (.of R); Limits.pullback (Limits.pullback.fst π π ≫ π) π
/-- Structure morphism `(\mathbb{P}^1_R)^3 \to \mathrm{Spec}\,R`. -/
abbrev projLineCubeHom (R : Type) [CommRing R] : projLineCube R ⟶ Spec (.of R) :=
  let π := projectiveLine R ↘ Spec (.of R); Limits.pullback.fst _ _ ≫ Limits.pullback.fst π π ≫ π
/-- Two diagonal sections `(0,0,0)` and `(\infty,\infty,\infty)` on `(\mathbb{P}^1_R)^3`. -/
@[expose] def projLineCubeSec (R : Type) [CommRing R] (c : Fin 2) :
    Spec (.of R) ⟶ projLineCube R :=
  let s : Spec (.of R) ⟶ projectiveLine R := match c with
    | 0 => Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ≫
        projectiveLine.polynomialChartι R 0
    | 1 => projectiveLine.infinitySection R
  Limits.pullback.lift (Limits.pullback.lift s s rfl) s (by rw [Limits.pullback.lift_fst_assoc])
private lemma pullback_projLine_bijective {R : Type} [CommRing R] (X : Scheme.{0})
    (πX : X ⟶ Spec (.of R)) (hX : let : X.Over (Spec (.of R)) := ⟨πX⟩
      Function.Bijective (Scheme.Modules.baseRingToGlobalSections R X)) :
    let Y := Limits.pullback πX (projectiveLine R ↘ Spec (.of R))
    let : Y.Over (Spec (.of R)) := ⟨Limits.pullback.fst _ _ ≫ πX⟩
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections R Y) := by
  intro Y _; let π₁ := projectiveLine R ↘ Spec (.of R); let p₁ := Limits.pullback.fst πX π₁
  let σ : X ⟶ Y := Limits.pullback.lift (𝟙 X) (πX ≫ projectiveLine.infinitySection R) <| by
    rw [Category.id_comp, Category.assoc, projectiveLine.infinitySection_over, Category.comp_id]
  have hσ : σ ≫ p₁ = 𝟙 X := Limits.pullback.lift_fst _ _ _
  have hbijp : Function.Bijective p₁.appTop := by
    refine ⟨Function.LeftInverse.injective (g := σ.appTop) fun x ↦ by
      change (p₁.appTop ≫ σ.appTop) x = x; rw [← Scheme.Hom.comp_appTop, hσ]; rfl,
      fun s ↦ ⟨σ.appTop s, ?_⟩⟩
    refine Scheme.OpenCover.ext_elem _ _ (X.affineOpenCover.openCover.pullback₁ p₁) fun i ↦ ?_
    let A : Type := X.affineOpenCover.X i; let u : Spec (.of A) ⟶ X := X.affineOpenCover.f i
    let w := Limits.pullback.fst p₁ u
    let : Algebra R A := (Scheme.Spec.preimage (u ≫ πX)).unop.hom.toAlgebra
    let e : projectiveLine A ≅ Limits.pullback p₁ u :=
      (projectiveLine.isPullback_baseChangeProjection R A).isoIsPullback _ _ <| by
        rw [show Spec.map (CommRingCat.ofHom (algebraMap R A)) = u ≫ πX from
          Scheme.Spec.map_preimage _]
        exact (IsPullback.of_hasPullback p₁ u).paste_horiz (IsPullback.of_hasPullback πX π₁).flip
    let πA := projectiveLine A ↘ Spec (.of A); let q := e.hom ≫ w
    let τ : Spec (.of A) ⟶ projectiveLine A := Limits.pullback.lift (u ≫ σ) (𝟙 _)
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) ≫ e.inv
    obtain ⟨a, ha⟩ := (projectiveLine.bijective_baseRingToGlobalSections A).2 (q.appTop s)
    rw [Scheme.Modules.baseRingToGlobalSections_apply] at ha
    have hqeq : q.appTop (p₁.appTop (σ.appTop s)) = q.appTop s := by
      have hb : (Scheme.ΓSpecIso (.of A)).inv a = u.appTop (σ.appTop s) := by
        have h1 : (πA.appTop ≫ τ.appTop) ((Scheme.ΓSpecIso _).inv a) = (q.appTop ≫ τ.appTop) s :=
          congrArg τ.appTop ha
        rwa [← Scheme.Hom.comp_appTop, show τ ≫ πA = 𝟙 _ by
            rw [Category.assoc, e.inv_comp_eq.mpr (IsPullback.isoIsPullback_hom_snd ..).symm,
              Limits.pullback.lift_snd],
          Scheme.Hom.id_appTop, ← Scheme.Hom.comp_appTop, show τ ≫ q = u ≫ σ by
            rw [Category.assoc, e.inv_hom_id_assoc, Limits.pullback.lift_fst],
          Scheme.Hom.comp_appTop] at h1
      rw [← ha, hb]; change (p₁.appTop ≫ q.appTop) _ = (u.appTop ≫ πA.appTop) _
      rw [← Scheme.Hom.comp_appTop, show q ≫ p₁ = πA ≫ u by
          rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
            IsPullback.isoIsPullback_hom_snd], Scheme.Hom.comp_appTop]
    change w.appTop (p₁.appTop (σ.appTop s)) = w.appTop s
    have h2 : ((e.hom ≫ w).appTop ≫ e.inv.appTop) (p₁.appTop (σ.appTop s)) =
      ((e.hom ≫ w).appTop ≫ e.inv.appTop) s := congrArg e.inv.appTop hqeq
    simpa only [← Scheme.Hom.comp_appTop, e.inv_hom_id_assoc] using h2
  let : X.Over (Spec (.of R)) := ⟨πX⟩
  rw [show Scheme.Modules.baseRingToGlobalSections R Y = p₁.appTop ∘
      Scheme.Modules.baseRingToGlobalSections R X from funext fun r ↦ by
    simp only [Function.comp_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    change ((Scheme.ΓSpecIso _).inv ≫ (p₁ ≫ πX).appTop) r =
      ((Scheme.ΓSpecIso _).inv ≫ πX.appTop ≫ p₁.appTop) r; rw [Scheme.Hom.comp_appTop]]
  exact hbijp.comp hX
/-- `(\mathbb{P}^1_R)^3` is proper, smooth of rel. dim. `3`, has `Γ = R`, and distinct cusps. -/
theorem projLineCube_geom_and_globalSections (R : Type) [CommRing R] :
    let : (projLineCube R).Over (Spec (.of R)) := ⟨projLineCubeHom R⟩
    IsProper (projLineCubeHom R) ∧ SmoothOfRelativeDimension 3 (projLineCubeHom R) ∧
      Function.Bijective (Scheme.Modules.baseRingToGlobalSections R (projLineCube R)) ∧
      (∀ c : Fin 2, projLineCubeSec R c ≫ projLineCubeHom R = 𝟙 (Spec (.of R))) ∧
      (Nontrivial R → Function.Injective (projLineCubeSec R)) := by
  intro _; let π₁ := projectiveLine R ↘ Spec (.of R); let π₂ := Limits.pullback.fst π₁ π₁ ≫ π₁
  have : SmoothOfRelativeDimension 2 π₂ := (inferInstance : SmoothOfRelativeDimension (1 + 1) π₂)
  refine ⟨inferInstance, (inferInstance : SmoothOfRelativeDimension (1 + 2)
      (Limits.pullback.fst π₂ π₁ ≫ π₂)), pullback_projLine_bijective _ π₂
      (pullback_projLine_bijective _ π₁ (projectiveLine.bijective_baseRingToGlobalSections R)),
    fun c ↦ by
      dsimp only [projLineCubeSec, projLineCubeHom]
      rw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst_assoc]; fin_cases c
      · dsimp only; rw [Category.assoc, projectiveLine.polynomialChartι_over, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp]
        exact (congrArg Spec.map (by ext r; simp)).trans (Spec.map_id (.of R))
      · exact projectiveLine.infinitySection_over R, fun _ a b h ↦ ?_⟩
  have hne : projLineCubeSec R 0 ≠ projLineCubeSec R 1 := fun h01 ↦ by
    have hsnd := congrArg (· ≫ Limits.pullback.snd π₂ π₁) h01
    dsimp only [projLineCubeSec, π₂, π₁] at hsnd; simp only [Limits.pullback.lift_snd] at hsnd
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    exact projectiveLine.infinitySection_notMem_range_polynomialChartι R ⟨m, hm.isPrime⟩
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ⟨m, hm.isPrime⟩,
        (Scheme.Hom.comp_apply _ _ _).symm.trans
          (congrArg (fun φ : Spec (.of R) ⟶ projectiveLine R ↦ φ ⟨m, hm.isPrime⟩) hsnd)⟩
  fin_cases a <;> fin_cases b <;> first | rfl | exact (hne h).elim | exact (hne h.symm).elim
/-- Connected toy genus-`2` threefold `(\mathbb{P}^1_S)^3` with `\mathcal{O}_X^{\oplus 2}`. -/
@[expose] def genusTwoSiegelModel (S : Type) [CommRing S] :
    SiegelToroidalIntegralModel 2 6 3 S (Fin 2) where
  compactScheme := projLineCube S; structHom := projLineCubeHom S
  cotangentSheaf := freeDualLieSheaf (projLineCube S) 2; cuspLattice := siegelTwoLattice
  cuspCone | 0 => siegelTwoCone | 1 => siegelFlipCone; cuspSection := projLineCubeSec S
  fjExpansion k c := freeConstFj _ _ k (match c with | 0 => siegelTwoCone | 1 => siegelFlipCone)
    (projLineCubeSec S c) ((projLineCube_geom_and_globalSections S).2.2.2.1 c)
/-- Ground Realization 2 (toy genus-`2` `(\mathbb{P}^1)^3`): geometry, base change, & `1/6`. -/
theorem genusTwo_siegel_toroidal_regular_and_qExpansion :
    let Mℤ := genusTwoSiegelModel (IntAway 6); let O6 := RingOfIntegersAway ℚ 6
    let M := genusTwoSiegelModel O6; let O6K := RingOfIntegersAway (CyclotomicField 3 ℚ) 6
    let : Algebra O6 ℚ := (ringOfIntegersAwayToField ℚ 6 (by decide)).toAlgebra
    let : Algebra (IntAway 6) O6K := (intAwayToRingOfIntegersAway _ 6).toAlgebra
    have : Module.Flat (IntAway 6) O6K := (flat_intAwayToRingOfIntegersAway _ 6).1
    have : IsProper Mℤ.structHom := (projLineCube_geom_and_globalSections (IntAway 6)).1
    have : Mℤ.cotangentSheaf.IsQuasicoherent := (free_hodgeBundle_props _ 2).1
    have : Mℤ.hodgeBundle.IsQuasicoherent := (free_hodgeBundle_props _ 2).2.1
    let Mcyc := Mℤ.baseChange O6K (projLineCube_geom_and_globalSections (IntAway 6)).2.2.2.1
    let φ := Spec.map (CommRingCat.ofHom (algebraMap O6 ℚ)); let Y := Limits.pullback M.structHom φ
    let gMap := Limits.pullback.fst M.structHom φ
    let : Y.Over (Spec (.of ℚ)) := ⟨Limits.pullback.snd M.structHom φ⟩
    let Q := Γ((Scheme.Modules.pullback gMap).obj (M.hodgeBundlePow 4), gMap ⁻¹ᵁ ⊤)
    let : Module ℚ Q := Module.compHom Q
      ((Y.baseRingToStructurePresheaf ℚ).app (.op (gMap ⁻¹ᵁ ⊤))).hom
    let : Module O6 Q := Module.compHom Q (algebraMap O6 ℚ)
    let : IsScalarTower O6 ℚ Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsProper Mℤ.structHom ∧ SmoothOfRelativeDimension (siegelRelDim 2) Mℤ.structHom ∧
      Flat Mℤ.structHom ∧ IsRegular Mℤ.compactScheme ∧ IsNormalScheme Mℤ.compactScheme ∧
      SheafOfModules.isFiniteLocallyFree Mℤ.compactScheme.ringCatSheaf Mℤ.hodgeBundle ∧
      ¬ Limits.IsZero Mℤ.hodgeBundle ∧ Function.Injective Mℤ.cuspSection ∧
      SmoothOfRelativeDimension 3 (toroidalAffineChartHom (.stdOrthant 3) (IntAway 6)) ∧
      (IsProper Mcyc.structHom ∧ SmoothOfRelativeDimension (siegelRelDim 2) Mcyc.structHom ∧
        Flat Mcyc.structHom ∧ IsRegular Mcyc.compactScheme ∧ IsNormalScheme Mcyc.compactScheme ∧
        IsReduced Mcyc.compactScheme ∧ HasSmoothBoundaryCharts Mcyc) ∧
      IsModPInjectiveOnCusps M 4 ({0} : Set (Fin 2)) ∧
      (∃ (sectionsMap : M.hodgeSections 4 →ₗ[O6] Q) (hbc : IsBaseChange ℚ sectionsMap),
        ∀ s : Q, (∃ f₀ : M.hodgeSections 4, sectionsMap f₀ = s) ↔
          HasIntegralQExpansion M 4 ℚ {0} (TensorProduct.comm O6 ℚ _ (hbc.equiv.symm s))) ∧
      (∃ f : M.hodgeSections 4 ⊗[O6] ℚ,
        (qExpansionAt M 4 ℚ 0 f).coeff (siegelTwoCone.dualBase 0) = (6 : ℚ)⁻¹ ∧
        (∃! f₀ : M.hodgeSections 4, integralSectionEmbed M 4 ℚ f₀ = f) ∧
        HasIntegralQExpansion M 4 ℚ Set.univ f ∧ ∃ (d : ℕ) (g₀ : M.hodgeSections 4),
          0 < d ∧ integralSectionEmbed M 4 ℚ g₀ = (d : O6) • f) := by
  intro Mℤ O6 M O6K _ _ _ _ _ _ Mcyc φ Y gMap _ Q _ _ _
  have hPℤ := projLineCube_geom_and_globalSections (IntAway 6)
  have hPQ := projLineCube_geom_and_globalSections O6; have : IsProper M.structHom := hPQ.1
  have : SmoothOfRelativeDimension (siegelRelDim 2) Mℤ.structHom := hPℤ.2.1
  have : SmoothOfRelativeDimension (siegelRelDim 2) M.structHom := hPQ.2.1
  have hgeoℤ := siegelToroidal_flat_regular_normal_over_intAway Mℤ
  have hgeoQ := siegelToroidal_flat_regular_normal_over_ringOfIntegersAway M
  have hprℤ := free_hodgeBundle_props (projLineCube (IntAway 6)) 2
  have : M.hodgeBundle.IsQuasicoherent := (free_hodgeBundle_props (projLineCube O6) 2).2.1
  have : IsDedekindDomain (IntAway 6) := ((intAway_arithmetic_properties 6).2.2.2 (by decide)).1
  let eSec : M.hodgeSections 4 ≃ₗ[O6] O6 := freeGlobalSectionsEquivBase M.compactScheme M.structHom
    2 4 (projLineCubeSec O6 0) (hPQ.2.2.2.1 0) hPQ.2.2.1
  have hc0 (w : M.hodgeSections 4) : (M.fjExpansion 4 0 w).coeff (siegelTwoCone.dualBase 0) =
    1 * eSec w := by rw [one_mul]; exact coeff_coneFjMap_dualBase isUnimodular_siegelTwoCones.1 _ 0
  have hmod := modPInj_of_rankOne (T := ({0} : Set (Fin 2))) hgeoQ.2.2.2 hgeoQ.2.2.1 eSec 0 rfl
    (siegelTwoCone.dualBase 0) 1 1 (mul_one 1) hc0
  have : Module.Free O6 (M.hodgeSections 4) := Module.Free.of_equiv eSec.symm
  have : Module.Flat O6 ℚ :=
    ((ringOfIntegersAway_arithmetic_properties ℚ 6).2.2.2 (by decide)).2.2.2.2
  obtain ⟨sectionsMap, hbc⟩ := isBaseChange_hodgeSections (S' := ℚ) M 4
  obtain ⟨r6, hr6⟩ := (mem_range_ringOfIntegersAwayToField_iff ℚ 6 (by decide) (6 : ℚ)⁻¹).mpr
    ⟨(1 : 𝓞 ℚ), 1, by norm_num⟩
  let f₀ : M.hodgeSections 4 := eSec.symm r6; let f := integralSectionEmbed M 4 ℚ f₀
  obtain ⟨d, g₀, hd, hg₀, _⟩ :=
    toroidal_qExpansion_bounded_denominators ℚ (Nat.succ_ne_zero 5) (M := M) (k := 4) f
  have hprinc := toroidal_qExpansion_integrality ℚ (by decide) hmod f
  have hpt := hprinc.2.2 (hprinc.2.1.mp ⟨f₀, rfl⟩)
  exact ⟨hPℤ.1, inferInstance, hgeoℤ.1, hgeoℤ.2.1, hgeoℤ.2.2.1,
    (isFiniteLocallyFree_hodgeBundle Mℤ hprℤ.2.2.1).1, hprℤ.2.2.2 hPℤ.2.2.1.1.nontrivial,
    hPℤ.2.2.2.2 inferInstance, (toroidalAffineChart_smooth_regular_and_subdivision (IntAway 6)
      (.stdOrthant 3) (ToroidalMaximalCone.isUnimodular_stdOrthant 3)).2.1,
    siegelToroidal_baseChange_intAway_to_ringOfIntegersAway (CyclotomicField 3 ℚ) Mℤ
      ⟨fun c ↦ by fin_cases c <;> [exact isUnimodular_siegelTwoCones.1;
        exact isUnimodular_siegelTwoCones.2], hPℤ.2.2.2.1⟩, hmod,
    ⟨sectionsMap, hbc, toroidal_qExpansion_integrality_of_isBaseChange ℚ (Nat.succ_ne_zero 5) hmod
      sectionsMap hbc⟩, ⟨f, by
      rw [coeff_qExpansionAt_integralSectionEmbed, hc0 f₀, one_mul, eSec.apply_symm_apply]
      exact hr6, hpt.1, hpt.2.1, d, g₀, hd, hg₀⟩⟩
/-- Disjoint cusp sections on the two clopen components of `\mathbb{P}^1_{S \times S}`. -/
@[expose] def twoCompSec (S : Type) [CommRing S] : Fin 2 → (Spec (.of S) ⟶ projectiveLine (S × S))
  | 0 => Spec.map (CommRingCat.ofHom (RingHom.fst S S)) ≫ projectiveLine.infinitySection (S × S)
  | 1 => Spec.map (CommRingCat.ofHom (RingHom.snd S S)) ≫ projectiveLine.infinitySection (S × S)
/-- Each `twoCompSec S c` splits the structure morphism `\mathbb{P}^1_{S \times S} \to Spec S`. -/
theorem twoCompSec_over (S : Type) [CommRing S] (c : Fin 2) :
    twoCompSec S c ≫ ((projectiveLine (S × S) ↘ Spec (.of (S × S))) ≫ diagSpecHom S) =
      𝟙 (Spec (.of S)) := by
  fin_cases c <;>
    (dsimp only [twoCompSec, diagSpecHom]
     rw [Category.assoc, ← Category.assoc (projectiveLine.infinitySection _),
       projectiveLine.infinitySection_over, Category.id_comp, ← Spec.map_comp,
       ← CommRingCat.ofHom_comp]
     exact (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id (.of S)))
/-- Genuine `2`-component projective model `\mathbb{P}^1_{S \times S} \to \mathrm{Spec}\,S`. -/
@[expose] def twoCompModularModel (S : Type) [CommRing S] :
    SiegelToroidalIntegralModel 1 6 1 S (Fin 2) where
  compactScheme := projectiveLine (S × S)
  structHom := (projectiveLine (S × S) ↘ Spec (.of (S × S))) ≫ diagSpecHom S
  cotangentSheaf := freeDualLieSheaf (projectiveLine (S × S)) 1
  cuspLattice := siegelOneLattice; cuspCone _ := siegelOneCone; cuspSection := twoCompSec S
  fjExpansion k c := freeConstFj _ _ k siegelOneCone (twoCompSec S c) (twoCompSec_over S c)
/-- Sharpness Counterexample 1: missing a connected component breaks mod-`p` inj. and descent. -/
theorem missing_component_cusp_fails_qExpansion_integrality :
    let S := IntAway 6; let M := twoCompModularModel S
    let : Algebra S ℚ := (intAwayToRat 6 (by decide)).toAlgebra
    IsProper M.structHom ∧ SmoothOfRelativeDimension (siegelRelDim 1) M.structHom ∧
      M.cuspSection 0 ≠ M.cuspSection 1 ∧ ¬ IsModPInjectiveOnCusps M 2 ({0} : Set (Fin 2)) ∧
      ∃ f : M.hodgeSections 2 ⊗[S] ℚ, f ≠ 0 ∧ qExpansionAt M 2 ℚ 0 f = 0 ∧
        ¬ ∃ f₀ : M.hodgeSections 2, integralSectionEmbed M 2 ℚ f₀ = f := by
  intro S M _; let X := projectiveLine (S × S); let π := (X ↘ Spec (.of (S × S))) ≫ diagSpecHom S
  have hD := diagSpecHom_proper_and_smoothZero S
  have : IsDedekindDomain S := ((intAway_arithmetic_properties 6).2.2.2 (by decide)).1
  let ev (c : Fin 2) := freeCuspEval X π 1 2 (twoCompSec S c) (twoCompSec_over S c)
  let Φ : M.hodgeSections 2 →ₗ[S] (S × S) :=
    { toFun := fun s ↦ (ev 0 s, ev 1 s), map_add' := fun _ _ ↦ Prod.ext (map_add ..) (map_add ..)
      map_smul' := fun _ _ ↦ Prod.ext (map_smul ..) (map_smul ..) }
  let eG := freeGlobalHodgeSectionsEquiv X π 1 2
  have hbase (ab : S × S) : Φ (eG.symm (Scheme.Modules.baseRingToGlobalSections (S × S) X ab)) =
      ab := by
    refine Prod.ext ?_ ?_ <;> (
      simp only [Φ, ev, eG, freeCuspEval, LinearMap.coe_mk, AddHom.coe_mk, twoCompSec, X,
        LinearEquiv.apply_symm_apply, Scheme.Modules.baseRingToGlobalSections_apply]
      change ((Scheme.ΓSpecIso (.of (S × S))).inv ≫ (projectiveLine (S × S) ↘ _).appTop ≫
        (Spec.map _ ≫ projectiveLine.infinitySection (S × S)).appTop ≫
        (Scheme.ΓSpecIso (.of S)).hom) ab = _
      rw [← Category.assoc (projectiveLine (S × S) ↘ _).appTop, ← Scheme.Hom.comp_appTop,
        Category.assoc, projectiveLine.infinitySection_over, Category.comp_id, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl)
  let eSec : M.hodgeSections 2 ≃ₗ[S] (S × S) := LinearEquiv.ofBijective Φ <|
    (Function.Bijective.of_comp_iff Φ (eG.symm.bijective.comp
      (projectiveLine.bijective_baseRingToGlobalSections (S × S)))).mp
      ((congrArg Function.Bijective (funext hbase)).mpr Function.bijective_id)
  have h01 : ev 0 (eSec.symm (0, 1)) = 0 := congrArg Prod.fst (eSec.apply_symm_apply (0, 1))
  have hvan0 : M.fjExpansion 2 0 (eSec.symm (0, 1)) = 0 :=
    (congrArg (coneFjMap S siegelOneCone) (funext fun _ ↦ h01)).trans (map_zero _)
  let f : M.hodgeSections 2 ⊗[S] ℚ := eSec.symm (0, 1) ⊗ₜ[S] (5 : ℚ)⁻¹
  have hq1 : (qExpansionAt M 2 ℚ 1 f).coeff (siegelOneCone.dualBase 0) = (5 : ℚ)⁻¹ := by
    have h11 : ev 1 (eSec.symm (0, 1)) = 1 := congrArg Prod.snd (eSec.apply_symm_apply (0, 1))
    rw [coeff_qExpansionAt_tmul, show (M.fjExpansion 2 1 (eSec.symm (0, 1))).coeff
      (siegelOneCone.dualBase 0) = 1 by
        change (coneFjMap S siegelOneCone (fun _ ↦ ev 1 (eSec.symm (0, 1)))).coeff _ = 1
        rw [coeff_coneFjMap_dualBase isUnimodular_siegelOneCone, h11], one_smul]
  exact ⟨by change IsProper π; have := hD.1; infer_instance,
    by change SmoothOfRelativeDimension (1 + 0) π; have := hD.2; exact inferInstance,
    fun heq ↦ one_ne_zero <| (congrArg Prod.fst (eSec.apply_symm_apply (1, 0))).symm.trans <|
      (show ev 0 (eSec.symm (1, 0)) = ev 1 (eSec.symm (1, 0)) by
        change twoCompSec S 0 = twoCompSec S 1 at heq; simp only [ev, freeCuspEval, heq]).trans
      (congrArg Prod.snd (eSec.apply_symm_apply (1, 0))),
    fun hmod ↦ let ⟨p, hp⟩ := Ideal.exists_maximal S
      not_mem_smul_top_of_linear hp (LinearMap.snd S S S |>.comp eSec.toLinearMap) (by simp) <|
        (injective_qExpansionModPQuot_iff M 2 {0} p).mp (hmod.2.2 p hp) (eSec.symm (0, 1))
          fun _ hi _ ↦ by rcases hi with rfl; rw [hvan0, coeff_zero_expansion]; simp,
    f, fun h0 ↦ by rw [h0, map_zero, coeff_zero_expansion] at hq1; norm_num at hq1,
    ext_expansion fun _ ↦ by rw [coeff_qExpansionAt_tmul, hvan0]; simp, fun ⟨f₀, hf₀⟩ ↦
      inv_prime_notMem_range_intAwayToRat (p := 5) (N := 6) (by decide) (by decide) (by decide)
        ⟨(M.fjExpansion 2 1 f₀).coeff (siegelOneCone.dualBase 0), by
          change algebraMap S ℚ (((M.fjExpansion 2 1) f₀).coeff (siegelOneCone.dualBase 0)) = _
          rw [← coeff_qExpansionAt_integralSectionEmbed, hf₀, hq1]; norm_cast⟩⟩
/-- Sharpness Counterexample 2: uninverted prime `2 \mid 6` breaks mod-`p` inj. and descent. -/
theorem uninverted_level_prime_fails_qExpansion_integrality :
    let M3 := ramifiedLevelTwoModel 3; let M6 := ramifiedLevelTwoModel 6
    let : Algebra (IntAway 3) ℚ := (intAwayToRat 3 (by decide)).toAlgebra
    let : Algebra (IntAway 6) ℚ := (intAwayToRat 6 (by decide)).toAlgebra
    ¬ IsModPInjectiveOnCusps M3 2 Set.univ ∧ (∃ f : M3.hodgeSections 2 ⊗[IntAway 3] ℚ,
        (qExpansionAt M3 2 ℚ () f).coeff (siegelOneCone.dualBase 0) = 1 ∧
        HasIntegralQExpansion M3 2 ℚ Set.univ f ∧
        ¬ ∃ f₀ : M3.hodgeSections 2, integralSectionEmbed M3 2 ℚ f₀ = f) ∧
      IsModPInjectiveOnCusps M6 2 Set.univ ∧ (∃ f : M6.hodgeSections 2 ⊗[IntAway 6] ℚ,
        (qExpansionAt M6 2 ℚ () f).coeff (siegelOneCone.dualBase 0) = 1 ∧
        ∃! f₀ : M6.hodgeSections 2, integralSectionEmbed M6 2 ℚ f₀ = f) := by
  intro M3 M6 _ _; let e3 := genusOneSecEquiv 3 2 2; let e6 := genusOneSecEquiv 6 2 2
  let mod2 : IntAway 3 →+* ZMod 2 := IsLocalization.Away.lift (x := (3 : ℤ))
    (g := Int.castRingHom (ZMod 2)) (by decide); let p2 : Ideal (IntAway 3) := RingHom.ker mod2
  have hp2_max : p2.IsMaximal := have : Fact (Nat.Prime 2) := ⟨by decide⟩
    RingHom.ker_isMaximal_of_surjective mod2 fun y ↦ by
      fin_cases y <;> [exact ⟨0, map_zero _⟩; exact ⟨1, map_one _⟩]
  let f3 : M3.hodgeSections 2 ⊗[IntAway 3] ℚ := e3.symm 1 ⊗ₜ[IntAway 3] (2 : ℚ)⁻¹
  have hq3 : (qExpansionAt M3 2 ℚ () f3).coeff (siegelOneCone.dualBase 0) = 1 := by
    rw [coeff_qExpansionAt_tmul, genusOne_coeff, e3.apply_symm_apply, mul_one, Algebra.smul_def]
    change intAwayToRat 3 (by decide) 2 * (2 : ℚ)⁻¹ = 1; rw [map_ofNat]; norm_num
  have : SmoothOfRelativeDimension (siegelRelDim 1) M6.structHom :=
    (inferInstance : SmoothOfRelativeDimension 1 (projectiveLine (IntAway 6) ↘ Spec (.of _)))
  have hgeo6 := siegelToroidal_flat_regular_normal_over_intAway M6
  have h6 := (intAway_arithmetic_properties 6).2.2.2 (by decide)
  obtain ⟨r6, hr6⟩ := inv_nat_mem_range_intAwayToRat 6 (by decide)
  have hmod6 := modPInj_of_rankOne hgeo6.2.2.2 hgeo6.2.2.1 e6 () (Set.mem_univ _)
    (siegelOneCone.dualBase 0) 2 (3 * r6) (h6.2.1 (by
      rw [map_mul, map_mul, map_ofNat, map_ofNat, hr6, map_one]; norm_num)) (genusOne_coeff 6 2 2)
  have : IsDedekindDomain (IntAway 6) := h6.1; have : IsFractionRing (IntAway 6) ℚ := h6.2.2.1
  have : Module.Free (IntAway 6) (M6.hodgeSections 2) := Module.Free.of_equiv e6.symm
  let f6₀ := e6.symm (3 * r6); let f6 := integralSectionEmbed M6 2 ℚ f6₀
  exact ⟨fun hmod ↦ not_mem_smul_top_of_linear hp2_max e3.toLinearMap (by simp) <|
      (injective_qExpansionModPQuot_iff M3 2 Set.univ p2).mp (hmod.2.2 p2 hp2_max) (e3.symm 1)
        fun _ _ _ ↦ p2.mul_mem_right _ (by change mod2 2 = 0; rw [map_ofNat]; decide),
    ⟨f3, hq3, fun _ _ h ↦ by
      by_cases hh : h = siegelOneCone.dualBase 0; · exact ⟨1, by rw [hh, hq3, map_one]⟩
      exact ⟨0, (map_zero _).trans <| by
        change 0 = ((2 : IntAway 3) * (∑ a : Fin 1, if h = siegelOneCone.dualBase a then
          e3 (e3.symm 1) else 0)) • (2 : ℚ)⁻¹
        rw [Fin.sum_univ_one, ite_eq_right_iff.mpr fun hc ↦ (hh hc).elim, mul_zero, zero_smul]⟩,
     fun ⟨f₀, hf₀⟩ ↦ by
      have hc := congrArg (fun z ↦ (qExpansionAt M3 2 ℚ () z).coeff (siegelOneCone.dualBase 0)) hf₀
      rw [coeff_qExpansionAt_integralSectionEmbed, hq3, genusOne_coeff, map_mul, map_ofNat] at hc
      exact inv_prime_notMem_range_intAwayToRat (p := 2) (N := 3) (by decide) (by decide)
        (by decide) ⟨e3 f₀, by change algebraMap (IntAway 3) ℚ (e3 f₀) = (2 : ℚ)⁻¹; linarith [hc]⟩⟩,
    hmod6, ⟨f6, by
      rw [coeff_qExpansionAt_integralSectionEmbed, genusOne_coeff, e6.apply_symm_apply, map_mul,
        map_mul, map_ofNat, map_ofNat]
      change 2 * (3 * intAwayToRat 6 (by decide) r6) = 1; rw [hr6]; norm_num,
      let hpr6 := toroidal_qExpansion_integrality_dedekind (K := ℚ) hmod6 f6
      (hpr6.2 (hpr6.1.mp ⟨f6₀, rfl⟩)).1⟩⟩
/-- Non-smoothness of the `A_1`-singular toric boundary chart over every nontrivial ring `R`. -/
theorem singular_cone_chart_not_smooth (R : Type) [CommRing R] [Nontrivial R] :
    let C₁ : ToroidalMaximalCone 2 := ⟨a1SingularCone⟩
    ¬ Algebra.FormallySmooth R (ToroidalConeRing C₁ R) ∧ ¬ Smooth (toroidalAffineChartHom C₁ R) ∧
      IsEmpty (ToroidalConeRing C₁ R ≃ₐ[R] MvPolynomial (Fin 2) R) := by
  intro C₁; have hmem (m : Fin 2 → ℤ) : m ∈ DualConeMonoid C₁ ↔ 0 ≤ m 0 ∧ 0 ≤ m 0 + 2 * m 1 := by
    have h01 : (a1SingularCone.transpose.mulVec m) 0 = m 0 ∧
        (a1SingularCone.transpose.mulVec m) 1 = m 0 + 2 * m 1 := by
      change ((Matrix.of ![![(1 : ℤ), 1], ![0, 2]]).transpose.mulVec m) 0 = m 0 ∧
        ((Matrix.of ![![(1 : ℤ), 1], ![0, 2]]).transpose.mulVec m) 1 = m 0 + 2 * m 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨fun h ↦ ⟨h01.1 ▸ h 0, h01.2 ▸ h 1⟩,
      fun ⟨a, b⟩ j ↦ by fin_cases j <;> [exact h01.1 ▸ a; exact h01.2 ▸ b]⟩
  let mX : DualConeMonoid C₁ := ⟨![0, 1], (hmem _).mpr (by decide)⟩
  let mY : DualConeMonoid C₁ := ⟨![1, 0], (hmem _).mpr (by decide)⟩
  let mZ : DualConeMonoid C₁ := ⟨![2, -1], (hmem _).mpr (by decide)⟩
  have hrel : mX + mZ = mY + mY := Subtype.ext <| by ext i; fin_cases i <;> norm_num [mX, mY, mZ]
  have hdeg (m : DualConeMonoid C₁) (hm : m ≠ 0) : 1 ≤ m.1 0 + m.1 1 := by
    have ⟨h0, h1⟩ := (hmem m.1).mp m.2; by_contra hle; exact hm (Subtype.ext <| funext fun i ↦ by
      fin_cases i <;> [change m.1 0 = 0; change m.1 1 = 0] <;> omega)
  let R3 := Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ 3}
  let t : R3 := Ideal.Quotient.mk _ Polynomial.X
  let I : Ideal R3 := Ideal.span {t ^ 2}; let qI := Ideal.Quotient.mkₐ R I
  have ht3 : t ^ 3 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have ht2_ne : t ^ 2 ≠ 0 := fun h0 ↦ by
    obtain ⟨_, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hc := congrArg (fun P : Polynomial R ↦ P.coeff 2) hq
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul'] at hc
  have hI2 : I ^ 2 = ⊥ := eq_bot_iff.mpr fun _ hx ↦ by
    rw [Ideal.span_singleton_pow] at hx; obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [show (t ^ 2) ^ 2 = t ^ 3 * t by ring, ht3, zero_mul, zero_mul]; exact Ideal.zero_mem _
  have hqt2 : qI t * qI t = 0 := (map_mul ..).symm.trans <|
    Ideal.Quotient.eq_zero_iff_mem.mpr (sq t ▸ Ideal.subset_span rfl)
  classical
  let g (m : DualConeMonoid C₁) : R3 ⧸ I := if m = 0 then 1 else if m = mX ∨ m = mZ then qI t else 0
  let fMon : Multiplicative (DualConeMonoid C₁) →* (R3 ⧸ I) :=
    ⟨⟨fun u ↦ g (Multiplicative.toAdd u), by simp [g]⟩, fun a b ↦ by
      let u := Multiplicative.toAdd a; let v := Multiplicative.toAdd b; change g (u + v) = g u * g v
      by_cases hu : u = 0; · simp [g, hu]
      by_cases hv : v = 0; · simp [g, hv]
      have hge : 2 ≤ (u + v).1 0 + (u + v).1 1 := by
        have := hdeg u hu; have := hdeg v hv; change 2 ≤ (u.1 0 + v.1 0) + (u.1 1 + v.1 1); omega
      have hne : u + v ≠ 0 ∧ u + v ≠ mX ∧ u + v ≠ mZ := ⟨fun h ↦ by rw [h] at hge; norm_num at hge,
        fun h ↦ by rw [h] at hge; change (2 : ℤ) ≤ 0 + 1 at hge; omega,
        fun h ↦ by rw [h] at hge; change (2 : ℤ) ≤ 2 + -1 at hge; omega⟩
      simp [g, hu, hv, hne.1, hne.2.1, hne.2.2, hqt2]⟩
  let φ := AddMonoidAlgebra.lift R (R3 ⧸ I) (DualConeMonoid C₁) fMon
  let sm (m : DualConeMonoid C₁) : ToroidalConeRing C₁ R := AddMonoidAlgebra.single m 1
  have hnot_fs : ¬ Algebra.FormallySmooth R (ToroidalConeRing C₁ R) := fun hfs ↦ by
    obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective R (ToroidalConeRing C₁ R) I hI2 φ
    have hlift (m c) (hm : φ (sm m) = qI c) : ∃ α : R3, ψ (sm m) = c + α * t ^ 2 :=
      let ⟨α, hα⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, ← AlgHom.comp_apply, hψ, hm, sub_self] : qI (ψ (sm m) - c) = 0))
      ⟨α, by rw [sub_eq_iff_eq_add.mp hα, mul_comm, add_comm]⟩
    have hne (a b : DualConeMonoid C₁) (k : Fin 2) (hk : a.1 k ≠ b.1 k) : a ≠ b :=
      fun e ↦ hk (congrArg (fun u : DualConeMonoid C₁ ↦ u.1 k) e)
    obtain ⟨α, hα⟩ := hlift mX t (by simp [φ, sm, fMon, g, hne mX 0 1 (by norm_num [mX])])
    obtain ⟨β, hβ⟩ := hlift mY 0 (by simp [φ, sm, fMon, g, hne mY 0 0 (by norm_num [mY]),
      hne mY mX 0 (by norm_num [mY, mX]), hne mY mZ 0 (by norm_num [mY, mZ])])
    obtain ⟨γ, hγ⟩ := hlift mZ t (by simp [φ, sm, fMon, g, hne mZ 0 0 (by norm_num [mZ])])
    have hmul : ψ (sm mX) * ψ (sm mZ) = ψ (sm mY) * ψ (sm mY) := by
      simp only [sm, ← map_mul, AddMonoidAlgebra.single_mul_single, hrel]
    rw [hα, hβ, hγ, zero_add, show (t + α * t ^ 2) * (t + γ * t ^ 2) = t ^ 2 +
        (α + γ + α * γ * t) * t ^ 3 by ring, show (β * t ^ 2) * (β * t ^ 2) = β ^ 2 * t * t ^ 3 by
        ring, ht3, mul_zero, mul_zero, add_zero] at hmul; exact ht2_ne hmul
  exact ⟨hnot_fs, fun hsm ↦ by
      rw [toroidalAffineChartHom, HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm
      exact hnot_fs (RingHom.smooth_algebraMap.mp hsm).formallySmooth,
    ⟨fun e ↦ hnot_fs (Algebra.FormallySmooth.of_equiv e.symm)⟩⟩
/-- Sharpness Counterexample 3: `A_1`-singular cone `C₁` over `\mathbb{Z}[1/6]`. -/
theorem singular_cone_fails_smoothness_and_bijectivity :
    let C₁ : ToroidalMaximalCone 2 := ⟨a1SingularCone⟩
    ¬ C₁.IsUnimodular ∧ ¬ Function.Bijective C₁.rayMatrix.mulVec ∧
      ¬ Algebra.FormallySmooth (IntAway 6) (ToroidalConeRing C₁ (IntAway 6)) ∧
      ¬ Smooth (toroidalAffineChartHom C₁ (IntAway 6)) ∧
      IsEmpty (ToroidalConeRing C₁ (IntAway 6) ≃ₐ[IntAway 6] MvPolynomial (Fin 2) (IntAway 6)) := by
  have : IsDedekindDomain (IntAway 6) := ((intAway_arithmetic_properties 6).2.2.2 (by decide)).1
  have ⟨h1, h2, h3⟩ := singular_cone_chart_not_smooth (IntAway 6)
  exact ⟨not_isUnimodularCone_a1SingularCone, fun h ↦ a1SingularCone_not_surjective h.2, h1, h2, h3⟩
end PaperLib.IntegralModel
end
