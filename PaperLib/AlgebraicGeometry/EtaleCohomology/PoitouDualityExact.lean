module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.AddCircle
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Algebra.Module.CharacterModule.Range
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.Cardinality

/-!
# Poitou–Tate Nine-Term Exact Sequence and Shafarevich–Tate Duality

Over `NumberField.RingOfIntegers F` of a number field `F`, a finite prime set `S` in
`IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)`, odd prime `l ≥ 3`, `r ≥ 1`,
and cyclotomic twist `i ≥ 2` with dual twist `1 - (i : ℤ)`, G. Poitou and J. Tate established a
nine-term exact sequence pairing global `S`-ramified cohomology against finite-`S` local cohomology
and `ZMod (l ^ r)` Pontryagin duals `Module.Dual (ZMod (l ^ r))`.

## References
* J. S. Milne (2006), *Arithmetic Duality Theorems*, 2nd ed., Ch. I Thm. 4.10 & Ch. II Thm. 4.10.
* K. Fujiwara (2002), *A proof of the absolute purity conjecture (after Gabber)*, pp. 153–183.
-/

@[expose] public section
namespace AlgebraicGeometry.EtaleCohomology.PoitouDualityExact
open IsDedekindDomain NumberField
universe u v

/-! ### 1. Cyclotomic Twist Arithmetic and Odd Prime-Power Guards -/

/-- Kummer dual Tate twist `1 - (i : ℤ)` associated to the cyclotomic twist weight `i : ℕ`. -/
def dualTwist (i : ℕ) : ℤ := 1 - (i : ℤ)
/-- Definitional unfolding of `dualTwist`. -/
@[scoped simp] theorem dualTwist_apply (i : ℕ) : dualTwist i = 1 - (i : ℤ) := rfl
/-- Primal and dual Tate twist weights sum to `1` in `ℤ`. -/
@[scoped simp] theorem add_dualTwist_eq_one (i : ℕ) : (i : ℤ) + dualTwist i = 1 := by
  simp [dualTwist]

/-- For weight `2 ≤ i`, the Kummer dual Tate twist satisfies `dualTwist i ≤ -1`. -/
theorem dualTwist_le_neg_one {i : ℕ} (hi : 2 ≤ i) : dualTwist i ≤ -1 := by
  unfold dualTwist
  omega

/-- Arithmetic domain guard: odd prime `l ≥ 3`, exponent `r ≥ 1`, and twist weight `i ≥ 2`. -/
def IsAdmissibleTwist (l r i : ℕ) : Prop := 3 ≤ l ∧ Odd l ∧ 1 ≤ r ∧ 2 ≤ i
/-- Prime powers `l ^ r` with `3 ≤ l` and `1 ≤ r` satisfy `3 ≤ l ^ r`. -/
theorem three_le_pow {l r : ℕ} (hl : 3 ≤ l) (hr : 1 ≤ r) : 3 ≤ l ^ r :=
  le_trans (by simpa using hl) (Nat.pow_le_pow_right (by omega) hr)
/-- Scoped `NeZero` instance for prime powers `l ^ r` when `[Fact (Nat.Prime l)]`. -/
scoped instance instNeZeroPrimePow {l : ℕ} [Fact (Nat.Prime l)] (r : ℕ) : NeZero (l ^ r) :=
  ⟨pow_ne_zero r (Fact.out : Nat.Prime l).ne_zero⟩

/-- When `Odd l`, `2` is a unit in `ZMod (l ^ r)`. -/
theorem isUnit_two_zmod_pow {l : ℕ} (hodd : Odd l) (r : ℕ) : IsUnit (2 : ZMod (l ^ r)) := by
  obtain ⟨m, hm⟩ := Odd.pow (n := r) hodd
  refine (ZMod.isUnit_iff_coprime 2 (l ^ r)).mpr ?_
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  omega

/-! ### 2. Pontryagin–Matlis Duality over `ZMod m` -/

section ZModPontryaginDuality
private theorem bijective_of_inj_natCard {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hinj : Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩
private theorem zmod_nsmul_eq_zero {m : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    (x : M) : m • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m) m x, ZMod.natCast_self m, zero_smul]

/-- Kernel of `f.dualMap` equals `(LinearMap.range f).dualAnnihilator`. -/
theorem ker_dualMap_eq_annihilator {m : ℕ} {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) :
    LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator := Submodule.ext fun φ ↦ by
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  exact ⟨fun hφ _ ⟨x, hx⟩ ↦ hx ▸ LinearMap.congr_fun hφ x,
    fun hφ ↦ LinearMap.ext fun x ↦ hφ (f x) ⟨x, rfl⟩⟩

/-- Additive equivalence identifying `Module.Dual (ZMod m) M` with `CharacterModule M`. -/
noncomputable def zmodDualCharEquiv (m : ℕ) [NeZero m] (M : Type*) [AddCommGroup M]
    [Module (ZMod m) M] : Module.Dual (ZMod m) M ≃+ CharacterModule M :=
  have hmem : ∀ (χ : CharacterModule M) (x : M), m • χ x = 0 := fun χ x ↦ by
    rw [← map_nsmul, zmod_nsmul_eq_zero (m := m) x, map_zero]
  let liftVal : CharacterModule M → M → ZMod m := fun χ x ↦
    (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero m (hmem χ x)).choose
  have hspec : ∀ (χ : CharacterModule M) (x : M), ZMod.toRatAddCircle m (liftVal χ x) = χ x :=
    fun χ x ↦ (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero m (hmem χ x)).choose_spec
  { toFun := fun φ ↦ (ZMod.toRatAddCircle m).comp φ.toAddMonoidHom
    invFun := fun χ ↦
      let g : M →+ ZMod m :=
        { toFun := liftVal χ
          map_zero' := ZMod.toRatAddCircle_injective m <| by rw [hspec, map_zero, map_zero]
          map_add' := fun x y ↦ ZMod.toRatAddCircle_injective m <| by
            rw [map_add, hspec, hspec, hspec, map_add] }
      { toAddHom := g.toAddHom
        map_smul' := fun c x ↦ by
          change g (c • x) = c • g x
          rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul,
            ← Nat.cast_smul_eq_nsmul (ZMod m)] }
    left_inv := fun _ ↦ DFunLike.ext _ _ fun x ↦ ZMod.toRatAddCircle_injective m (hspec _ x)
    right_inv := fun χ ↦ DFunLike.ext _ _ fun x ↦ hspec χ x
    map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ map_add (ZMod.toRatAddCircle m) _ _ }

/-- Every `ZMod m`-module `M` (`[NeZero m]`) satisfies `Nat.card (Dual M) = Nat.card M`. -/
theorem natCard_zmodDual (m : ℕ) [NeZero m] (M : Type*) [AddCommGroup M] [Module (ZMod m) M] :
    Nat.card (Module.Dual (ZMod m) M) = Nat.card M :=
  (Nat.card_congr (zmodDualCharEquiv m M).toEquiv).trans (TauCeti.natCard_characterModule M)

variable {m : ℕ} [NeZero m]

/-- Scoped `Finite` instance on `Module.Dual (ZMod m) M` whenever `M` is finite. -/
scoped instance instFiniteZModDual {M : Type*} [AddCommGroup M] [Module (ZMod m) M] [Finite M] :
    Finite (Module.Dual (ZMod m) M) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- Evaluation formula for `zmodDualCharEquiv`. -/
@[scoped simp]
theorem zmodDualCharEquiv_apply {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    (φ : Module.Dual (ZMod m) M) (x : M) :
    zmodDualCharEquiv m M φ x = ZMod.toRatAddCircle m (φ x) := rfl

/-- Naturality of `zmodDualCharEquiv` with respect to `LinearMap.dualMap`. -/
theorem zmodDualCharEquiv_dualMap {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) (φ : Module.Dual (ZMod m) N) :
    zmodDualCharEquiv m M (f.dualMap φ) = CharacterModule.dual f (zmodDualCharEquiv m N φ) :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Any injective `ZMod m`-linear map `Dual M →ₗ M` on a finite `ZMod m`-module `M` is bijective. -/
theorem bijective_zmodDual_of_injective {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [Finite M] (f : Module.Dual (ZMod m) M →ₗ[ZMod m] M) (hinj : Function.Injective f) :
    Function.Bijective f :=
  bijective_of_inj_natCard hinj (natCard_zmodDual m M)

/-- Pontryagin range detection for `ZMod m`-linear maps via `LinearMap.ker f.dualMap`. -/
theorem mem_range_iff_zmodDual {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) (y : N) :
    y ∈ LinearMap.range f ↔ ∀ φ : Module.Dual (ZMod m) N, f.dualMap φ = 0 → φ y = 0 := by
  rw [show (y ∈ LinearMap.range f ↔ y ∈ f.toAddMonoidHom.range) from Iff.rfl,
    AddMonoidHom.mem_range_iff_forall_characterModule f.toAddMonoidHom y]
  refine ⟨fun hy φ hφ ↦ ?_, fun hy χ hχ ↦ ?_⟩
  · have h0 : ∀ x : M, zmodDualCharEquiv m N φ (f.toAddMonoidHom x) = 0 := fun x ↦ by
      change ZMod.toRatAddCircle m ((f.dualMap φ) x) = 0
      rw [hφ, LinearMap.zero_apply, map_zero]
    exact (ZMod.toRatAddCircle_eq_zero (n := m)).mp (hy (zmodDualCharEquiv m N φ) h0)
  · let φ : Module.Dual (ZMod m) N := (zmodDualCharEquiv m N).symm χ
    have hχ_eq : zmodDualCharEquiv m N φ = χ := (zmodDualCharEquiv m N).apply_symm_apply χ
    have hφ : f.dualMap φ = 0 := LinearMap.ext fun x ↦ by
      apply (ZMod.toRatAddCircle_eq_zero (n := m)).mp
      change zmodDualCharEquiv m N φ (f.toAddMonoidHom x) = 0
      rw [hχ_eq]
      exact hχ x
    rw [← hχ_eq, zmodDualCharEquiv_apply, hy φ hφ, map_zero]

/-- Nonzero elements of any `ZMod m`-module (`[NeZero m]`) are separated by `Module.Dual`. -/
theorem exists_zmodDual_ne_zero {M : Type*} [AddCommGroup M] [Module (ZMod m) M] {x : M}
    (hx : x ≠ 0) : ∃ φ : Module.Dual (ZMod m) M, φ x ≠ 0 := by
  by_contra hAll
  push Not at hAll
  have hmem := (mem_range_iff_zmodDual (0 : M →ₗ[ZMod m] M) x).mpr fun φ _ ↦ hAll φ
  rw [LinearMap.range_zero, Submodule.mem_bot] at hmem
  exact hx hmem

/-- `LinearMap.dualMap` over `ZMod m` (`[NeZero m]`) is injective iff `f` is surjective. -/
theorem injective_dualMap_iff {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) :
    Function.Injective f.dualMap ↔ Function.Surjective f := by
  refine ⟨fun hinj y ↦ ?_, fun hsurj φ₁ φ₂ hφ ↦ LinearMap.ext fun y ↦ ?_⟩
  · change y ∈ LinearMap.range f
    refine (mem_range_iff_zmodDual f y).mpr fun φ hφ ↦ ?_
    rw [hinj (hφ.trans (map_zero f.dualMap).symm)]
    rfl
  · obtain ⟨x, rfl⟩ := hsurj y
    exact LinearMap.congr_fun hφ x

/-- `LinearMap.dualMap` over `ZMod m` (`[NeZero m]`) is surjective iff `f` is injective. -/
theorem surjective_dualMap_iff {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) :
    Function.Surjective f.dualMap ↔ Function.Injective f := by
  refine ⟨fun hsurj x₁ x₂ hx ↦ ?_, fun hinj ψ ↦ ?_⟩
  · by_contra hne
    obtain ⟨ψ, hψ⟩ := exists_zmodDual_ne_zero (m := m) (sub_ne_zero.mpr hne)
    obtain ⟨φ, hφ⟩ := hsurj ψ
    refine hψ ?_
    rw [← hφ]
    change φ (f (x₁ - x₂)) = 0
    rw [map_sub, hx, sub_self, map_zero]
  · obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective f hinj (zmodDualCharEquiv m M ψ)
    refine ⟨(zmodDualCharEquiv m N).symm χ, (zmodDualCharEquiv m M).injective ?_⟩
    rw [zmodDualCharEquiv_dualMap, (zmodDualCharEquiv m N).apply_symm_apply, hχ]

private theorem dualAnnihilator_injective {N : Type*} [AddCommGroup N] [Module (ZMod m) N]
    {U V : Submodule (ZMod m) N} (h : U.dualAnnihilator = V.dualAnnihilator) : U = V := by
  ext y
  rw [← Submodule.range_subtype U, ← Submodule.range_subtype V, mem_range_iff_zmodDual,
    mem_range_iff_zmodDual]
  have hker : LinearMap.ker U.subtype.dualMap = LinearMap.ker V.subtype.dualMap := by
    rw [ker_dualMap_eq_annihilator, ker_dualMap_eq_annihilator, Submodule.range_subtype,
      Submodule.range_subtype, h]
  have hiff : ∀ φ, U.subtype.dualMap φ = 0 ↔ V.subtype.dualMap φ = 0 := fun φ ↦ by
    change φ ∈ LinearMap.ker U.subtype.dualMap ↔ φ ∈ LinearMap.ker V.subtype.dualMap
    rw [hker]
  exact forall_congr' fun φ ↦ imp_congr_left (hiff φ)

/-- Image of `f.dualMap` over `ZMod m` (`[NeZero m]`) equals `(LinearMap.ker f).dualAnnihilator`. -/
theorem range_dualMap_eq_annihilator {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N] (f : M →ₗ[ZMod m] N) :
    LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator := by
  ext φ
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨?_, fun hφ ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    change ψ (f x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  · let φbar := (LinearMap.ker f).liftQ φ fun x hx ↦ hφ x hx
    have hsurj := (surjective_dualMap_iff (LinearMap.range f).subtype).mpr Subtype.val_injective
    obtain ⟨ψ, hψ⟩ := hsurj (φbar ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
    refine ⟨ψ, LinearMap.ext fun x ↦ ?_⟩
    have hψx : ((LinearMap.range f).subtype.dualMap ψ) ⟨f x, ⟨x, rfl⟩⟩ = ψ (f x) := rfl
    change ψ (f x) = φ x
    rw [← hψx, hψ]
    change φbar (f.quotKerEquivRange.symm (f.quotKerEquivRange (Submodule.Quotient.mk x))) = φ x
    rw [LinearEquiv.symm_apply_apply]
    rfl

/-- Contravariant exactness preservation and reflection of `LinearMap.dualMap` over `ZMod m`. -/
theorem exact_dualMap_iff {M N P : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [AddCommGroup N] [Module (ZMod m) N] [AddCommGroup P] [Module (ZMod m) P]
    (f : M →ₗ[ZMod m] N) (g : N →ₗ[ZMod m] P) :
    Function.Exact g.dualMap f.dualMap ↔ Function.Exact f g := by
  rw [LinearMap.exact_iff, LinearMap.exact_iff, ker_dualMap_eq_annihilator,
    range_dualMap_eq_annihilator]
  exact ⟨fun h ↦ (dualAnnihilator_injective h).symm, fun h ↦ by rw [h]⟩

/-- Every finite `ZMod m`-module (`[NeZero m]`) is reflexive (`Module.IsReflexive (ZMod m) M`). -/
scoped instance instIsReflexiveZMod {M : Type*} [AddCommGroup M] [Module (ZMod m) M] [Finite M] :
    Module.IsReflexive (ZMod m) M where
  bijective_dual_eval' := by
    refine bijective_of_inj_natCard (fun x y hxy ↦ ?_) ?_
    · by_contra hne
      obtain ⟨φ, hφ⟩ := exists_zmodDual_ne_zero (m := m) (sub_ne_zero.mpr hne)
      refine hφ ?_
      change (Module.Dual.eval (ZMod m) M (x - y)) φ = 0
      rw [map_sub, hxy, sub_self]
      rfl
    · rw [natCard_zmodDual, natCard_zmodDual]

/-- Canonical Pontryagin biduality `LinearEquiv` for a finite `ZMod m`-module (`[NeZero m]`). -/
noncomputable def zmodBidualEquiv (M : Type*) [AddCommGroup M] [Module (ZMod m) M] [Finite M] :
    M ≃ₗ[ZMod m] Module.Dual (ZMod m) (Module.Dual (ZMod m) M) :=
  Module.evalEquiv (ZMod m) M

/-- Evaluation of `zmodBidualEquiv` at `x` and `φ` gives `φ x`. -/
@[scoped simp]
theorem zmodBidualEquiv_apply {M : Type*} [AddCommGroup M] [Module (ZMod m) M] [Finite M] (x : M)
    (φ : Module.Dual (ZMod m) M) : zmodBidualEquiv (m := m) M x φ = φ x := rfl

/-- Canonical `ZMod m`-linear equivalence `(Dual M ⧸ W.dualAnnihilator) ≃ₗ[ZMod m] Dual W`. -/
noncomputable def quotDualAnnihilatorEquiv {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    (W : Submodule (ZMod m) M) :
    (Module.Dual (ZMod m) M ⧸ W.dualAnnihilator) ≃ₗ[ZMod m] Module.Dual (ZMod m) W := by
  have hker : LinearMap.ker W.subtype.dualMap = W.dualAnnihilator := by
    rw [ker_dualMap_eq_annihilator, Submodule.range_subtype]
  have hsurj := (surjective_dualMap_iff W.subtype).mpr Subtype.val_injective
  exact (Submodule.quotEquivOfEq W.dualAnnihilator _ hker.symm).trans
    (W.subtype.dualMap.quotKerEquivOfSurjective hsurj)

/-- Exact cardinality product `Nat.card W * Nat.card W.dualAnnihilator = Nat.card M`. -/
theorem natCard_mul_dualAnnihilator {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    (W : Submodule (ZMod m) M) : Nat.card W * Nat.card W.dualAnnihilator = Nat.card M := by
  have hsurj := (surjective_dualMap_iff W.subtype).mpr Subtype.val_injective
  have hrange :
      Nat.card (LinearMap.range W.subtype.dualMap) = Nat.card (Module.Dual (ZMod m) W) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact Nat.card_congr (Submodule.topEquiv (R := ZMod m) (M := Module.Dual (ZMod m) W)).toEquiv
  have hker : Nat.card (LinearMap.ker W.subtype.dualMap) = Nat.card W.dualAnnihilator := by
    rw [ker_dualMap_eq_annihilator, Submodule.range_subtype]
  have hmul := LinearMap.card_eq_card_range_mul_card_ker W.subtype.dualMap
  rw [natCard_zmodDual m M, hrange, natCard_zmodDual m W, hker] at hmul
  exact hmul.symm

/-- On finite `ZMod m`-modules (`[NeZero m]`), `B.IsPerfPair` iff `B` and `B.flip` are injective. -/
theorem isPerfPair_iff_injective_zmod {M N : Type*} [AddCommGroup M] [Module (ZMod m) M]
    [Finite M] [AddCommGroup N] [Module (ZMod m) N] [Finite N]
    (B : M →ₗ[ZMod m] N →ₗ[ZMod m] ZMod m) :
    B.IsPerfPair ↔ Function.Injective B ∧ Function.Injective B.flip := by
  refine ⟨fun hB ↦ ⟨hB.bijective_left.injective, hB.bijective_right.injective⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  have hcL : Nat.card M ≤ Nat.card N :=
    natCard_zmodDual m N ▸ Nat.card_le_card_of_injective B hL
  have hcR : Nat.card N ≤ Nat.card M :=
    natCard_zmodDual m M ▸ Nat.card_le_card_of_injective B.flip hR
  have hMN := le_antisymm hcL hcR
  exact
    { bijective_left := bijective_of_inj_natCard hL (hMN.trans (natCard_zmodDual m N).symm)
      bijective_right := bijective_of_inj_natCard hR (hMN.symm.trans (natCard_zmodDual m M).symm) }

end ZModPontryaginDuality

/-! ### 3. Finite-`S` Local Tate Cup-Product Pairings over `RingOfIntegers F` -/

/-- Placewise local Tate cup-product pairings across a finite set `S` of primes of `𝓞 F`. -/
@[scoped ext]
structure LocalTatePairing (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (l r : ℕ) (Hloc HlocDual : ℕ → ↥S → Type v)
    [∀ k v, AddCommGroup (Hloc k v)] [∀ k v, Module (ZMod (l ^ r)) (Hloc k v)]
    [∀ k v, Finite (Hloc k v)] [∀ k v, AddCommGroup (HlocDual k v)]
    [∀ k v, Module (ZMod (l ^ r)) (HlocDual k v)] [∀ k v, Finite (HlocDual k v)] where
  /-- Degree-`0` local Tate pairing `H^0(F_v, M) × H^2(F_v, M') → ZMod (l ^ r)`. -/
  cup0 : ∀ v : ↥S, Hloc 0 v →ₗ[ZMod (l ^ r)] HlocDual 2 v →ₗ[ZMod (l ^ r)] ZMod (l ^ r)
  /-- Degree-`1` local Tate pairing `H^1(F_v, M) × H^1(F_v, M') → ZMod (l ^ r)`. -/
  cup1 : ∀ v : ↥S, Hloc 1 v →ₗ[ZMod (l ^ r)] HlocDual 1 v →ₗ[ZMod (l ^ r)] ZMod (l ^ r)
  /-- Degree-`2` local Tate pairing `H^2(F_v, M) × H^0(F_v, M') → ZMod (l ^ r)`. -/
  cup2 : ∀ v : ↥S, Hloc 2 v →ₗ[ZMod (l ^ r)] HlocDual 0 v →ₗ[ZMod (l ^ r)] ZMod (l ^ r)

section LocalPairings

variable {F : Type u} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (RingOfIntegers F))} {l r : ℕ} {Hloc HlocDual : ℕ → ↥S → Type v}
  [∀ k v, AddCommGroup (Hloc k v)] [∀ k v, Module (ZMod (l ^ r)) (Hloc k v)]
  [∀ k v, Finite (Hloc k v)] [∀ k v, AddCommGroup (HlocDual k v)]
  [∀ k v, Module (ZMod (l ^ r)) (HlocDual k v)] [∀ k v, Finite (HlocDual k v)]

/-- Guarded degree-indexed placewise local Tate pairing in degree `k ≤ 2`. -/
def localCupAt (P : LocalTatePairing F S l r Hloc HlocDual) (k : ℕ) (hk : k ≤ 2) (v : ↥S) :
    Hloc k v →ₗ[ZMod (l ^ r)] HlocDual (2 - k) v →ₗ[ZMod (l ^ r)] ZMod (l ^ r) :=
  match k, hk with
  | 0, _ => P.cup0 v
  | 1, _ => P.cup1 v
  | 2, _ => P.cup2 v
  | _ + 3, hk => absurd hk (by omega)

/-- Every placewise local Tate pairing for `v ∈ S` and `k ≤ 2` is a perfect pairing. -/
def IsPerfectTatePairing (P : LocalTatePairing F S l r Hloc HlocDual) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ 2) (v : ↥S), (localCupAt P k hk v).IsPerfPair

/-- Summed finite-`S` local Tate cup-product pairing in degree `k ≤ 2`. -/
def sumLocalCupAt (P : LocalTatePairing F S l r Hloc HlocDual) (k : ℕ) (hk : k ≤ 2) :
    (∀ v : ↥S, Hloc k v) →ₗ[ZMod (l ^ r)]
      (∀ v : ↥S, HlocDual (2 - k) v) →ₗ[ZMod (l ^ r)] ZMod (l ^ r) where
  toFun x :=
    { toFun := fun y ↦ ∑ v : ↥S, localCupAt P k hk v (x v) (y v)
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, Finset.mul_sum] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul, Finset.mul_sum]

/-- Evaluation formula for `sumLocalCupAt`. -/
@[scoped simp]
theorem sumLocalCupAt_apply (P : LocalTatePairing F S l r Hloc HlocDual) (k : ℕ) (hk : k ≤ 2)
    (x : ∀ v : ↥S, Hloc k v) (y : ∀ v : ↥S, HlocDual (2 - k) v) :
    sumLocalCupAt P k hk x y = ∑ v : ↥S, localCupAt P k hk v (x v) (y v) := rfl

private theorem sum_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] {R : Type*} [AddCommMonoid R] (g : ∀ i, A i →+ R) (i₀ : ι)
    (a₀ : A i₀) : (∑ i : ι, g i (Function.update (0 : ∀ j, A j) i₀ a₀ i)) = g i₀ a₀ := by
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀

/-- Placewise perfect local Tate pairings sum over `S` to a perfect pairing for every `k ≤ 2`. -/
theorem isPerfPair_sumLocalCupAt [Fact (Nat.Prime l)] {P : LocalTatePairing F S l r Hloc HlocDual}
    (hP : IsPerfectTatePairing P) (k : ℕ) (hk : k ≤ 2) : (sumLocalCupAt P k hk).IsPerfPair := by
  classical
  refine (isPerfPair_iff_injective_zmod _).mpr ⟨fun x₁ x₂ hxeq ↦ funext fun v₀ ↦ ?_,
    fun y₁ y₂ hyeq ↦ funext fun v₀ ↦ ?_⟩
  · refine (hP k hk v₀).bijective_left.injective (LinearMap.ext fun y₀ ↦ ?_)
    have hval := LinearMap.congr_fun hxeq (Function.update 0 v₀ y₀)
    have h₁ := sum_update_zero (fun v ↦ (localCupAt P k hk v (x₁ v)).toAddMonoidHom) v₀ y₀
    have h₂ := sum_update_zero (fun v ↦ (localCupAt P k hk v (x₂ v)).toAddMonoidHom) v₀ y₀
    exact h₁.symm.trans (hval.trans h₂)
  · refine (hP k hk v₀).bijective_right.injective (LinearMap.ext fun x₀ ↦ ?_)
    have hval := LinearMap.congr_fun hyeq (Function.update 0 v₀ x₀)
    have h₁ := sum_update_zero (fun v ↦ ((localCupAt P k hk v).flip (y₁ v)).toAddMonoidHom) v₀ x₀
    have h₂ := sum_update_zero (fun v ↦ ((localCupAt P k hk v).flip (y₂ v)).toAddMonoidHom) v₀ x₀
    exact h₁.symm.trans (hval.trans h₂)

/-- Canonical `ZMod (l ^ r)`-linear equivalence from `Loc^k_S(M)` to `(Loc^{2-k}_S(M'))^v`. -/
noncomputable def localToDualEquiv [Fact (Nat.Prime l)]
    {P : LocalTatePairing F S l r Hloc HlocDual} (hP : IsPerfectTatePairing P) (k : ℕ)
    (hk : k ≤ 2) : (∀ v : ↥S, Hloc k v) ≃ₗ[ZMod (l ^ r)]
      Module.Dual (ZMod (l ^ r)) (∀ v : ↥S, HlocDual (2 - k) v) :=
  have : (sumLocalCupAt P k hk).IsPerfPair := isPerfPair_sumLocalCupAt hP k hk
  (sumLocalCupAt P k hk).toPerfPair

/-- Evaluation of `localToDualEquiv` agrees with `sumLocalCupAt`. -/
@[scoped simp]
theorem localToDualEquiv_apply [Fact (Nat.Prime l)] {P : LocalTatePairing F S l r Hloc HlocDual}
    (hP : IsPerfectTatePairing P) (k : ℕ) (hk : k ≤ 2) (x : ∀ v : ↥S, Hloc k v)
    (y : ∀ v : ↥S, HlocDual (2 - k) v) :
    localToDualEquiv hP k hk x y = sumLocalCupAt P k hk x y := rfl

/-- Cardinality of `∀ v : ↥S, Hloc k v` matches `∀ v : ↥S, HlocDual (2 - k) v` and `∏_v card`. -/
theorem natCard_local_eq_dual [Fact (Nat.Prime l)] {P : LocalTatePairing F S l r Hloc HlocDual}
    (hP : IsPerfectTatePairing P) (k : ℕ) (hk : k ≤ 2) :
    Nat.card (∀ v : ↥S, Hloc k v) = Nat.card (∀ v : ↥S, HlocDual (2 - k) v) ∧
      Nat.card (∀ v : ↥S, Hloc k v) = ∏ v : ↥S, Nat.card (Hloc k v) :=
  ⟨(Nat.card_congr (localToDualEquiv hP k hk).toEquiv).trans
      (natCard_zmodDual (l ^ r) (∀ v : ↥S, HlocDual (2 - k) v)), Nat.card_pi⟩

/-- Flipped local Tate pairing swapping `Hloc` and `HlocDual` via `(cup_{2-k} v).flip`. -/
def flipLocalPairing (P : LocalTatePairing F S l r Hloc HlocDual) :
    LocalTatePairing F S l r HlocDual Hloc :=
  ⟨fun v ↦ (P.cup2 v).flip, fun v ↦ (P.cup1 v).flip, fun v ↦ (P.cup0 v).flip⟩

/-- Flipping a perfect local Tate pairing preserves `IsPerfectTatePairing`. -/
theorem isPerfect_flipLocalPairing {P : LocalTatePairing F S l r Hloc HlocDual}
    (hP : IsPerfectTatePairing P) : IsPerfectTatePairing (flipLocalPairing P) := fun k hk v ↦
  match k, hk with
  | 0, _ => ⟨(hP 2 (by decide) v).bijective_right, (hP 2 (by decide) v).bijective_left⟩
  | 1, _ => ⟨(hP 1 (by decide) v).bijective_right, (hP 1 (by decide) v).bijective_left⟩
  | 2, _ => ⟨(hP 0 (by decide) v).bijective_right, (hP 0 (by decide) v).bijective_left⟩
  | _ + 3, hk => absurd hk (by omega)
end LocalPairings

/-! ### 4. Poitou–Tate Nine-Term Complex, Global Reciprocity, and `Sha` Duality -/

/-- Nine-term Poitou–Tate linear-map complex over `RingOfIntegers F` away from `S`. -/
@[scoped ext] structure PoitouNineComplex (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (l r i : ℕ)
    (Hglob HglobDual : ℕ → Type v) (Hloc HlocDual : ℕ → ↥S → Type v)
    [∀ k, AddCommGroup (Hglob k)] [∀ k, Module (ZMod (l ^ r)) (Hglob k)] [∀ k, Finite (Hglob k)]
    [∀ k, AddCommGroup (HglobDual k)] [∀ k, Module (ZMod (l ^ r)) (HglobDual k)]
    [∀ k, Finite (HglobDual k)] [∀ k v, AddCommGroup (Hloc k v)]
    [∀ k v, Module (ZMod (l ^ r)) (Hloc k v)] [∀ k v, Finite (Hloc k v)]
    [∀ k v, AddCommGroup (HlocDual k v)] [∀ k v, Module (ZMod (l ^ r)) (HlocDual k v)]
    [∀ k v, Finite (HlocDual k v)] where
  /-- Placewise local Tate cup-product pairings across `v ∈ S`. -/
  pairing : LocalTatePairing F S l r Hloc HlocDual
  /-- Global-to-local restriction `H^0_S(M) → ∏_{v ∈ S} H^0(F_v, M)`. -/
  res0 : Hglob 0 →ₗ[ZMod (l ^ r)] ∀ v : ↥S, Hloc 0 v
  /-- Global-to-local restriction `H^1_S(M) → ∏_{v ∈ S} H^1(F_v, M)`. -/
  res1 : Hglob 1 →ₗ[ZMod (l ^ r)] ∀ v : ↥S, Hloc 1 v
  /-- Global-to-local restriction `H^2_S(M) → ∏_{v ∈ S} H^2(F_v, M)`. -/
  res2 : Hglob 2 →ₗ[ZMod (l ^ r)] ∀ v : ↥S, Hloc 2 v
  /-- Dual global-to-local restriction `H^0_S(M') → ∏_{v ∈ S} H^0(F_v, M')`. -/
  resDual0 : HglobDual 0 →ₗ[ZMod (l ^ r)] ∀ v : ↥S, HlocDual 0 v
  /-- Dual global-to-local restriction `H^1_S(M') → ∏_{v ∈ S} H^1(F_v, M')`. -/
  resDual1 : HglobDual 1 →ₗ[ZMod (l ^ r)] ∀ v : ↥S, HlocDual 1 v
  /-- Dual global-to-local restriction `H^2_S(M') → ∏_{v ∈ S} H^2(F_v, M')`. -/
  resDual2 : HglobDual 2 →ₗ[ZMod (l ^ r)] ∀ v : ↥S, HlocDual 2 v
  /-- Connecting map `(H^2_S(M'))^v → H^1_S(M)` in the nine-term sequence. -/
  conn0 : Module.Dual (ZMod (l ^ r)) (HglobDual 2) →ₗ[ZMod (l ^ r)] Hglob 1
  /-- Connecting map `(H^1_S(M'))^v → H^2_S(M)` in the nine-term sequence. -/
  conn1 : Module.Dual (ZMod (l ^ r)) (HglobDual 1) →ₗ[ZMod (l ^ r)] Hglob 2

section NineTermDuality
variable {F : Type u} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (RingOfIntegers F))} {l r i : ℕ}
  {Hglob HglobDual : ℕ → Type v} {Hloc HlocDual : ℕ → ↥S → Type v}
  [∀ k, AddCommGroup (Hglob k)] [∀ k, Module (ZMod (l ^ r)) (Hglob k)] [∀ k, Finite (Hglob k)]
  [∀ k, AddCommGroup (HglobDual k)] [∀ k, Module (ZMod (l ^ r)) (HglobDual k)]
  [∀ k, Finite (HglobDual k)] [∀ k v, AddCommGroup (Hloc k v)]
  [∀ k v, Module (ZMod (l ^ r)) (Hloc k v)] [∀ k v, Finite (Hloc k v)]
  [∀ k v, AddCommGroup (HlocDual k v)] [∀ k v, Module (ZMod (l ^ r)) (HlocDual k v)]
  [∀ k v, Finite (HlocDual k v)]

/-- Guarded degree-indexed global-to-local restriction `Hglob k →ₗ Loc^k_S(M)` for `k ≤ 2`. -/
def resAt (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) (k : ℕ) (hk : k ≤ 2) :
    Hglob k →ₗ[ZMod (l ^ r)] ∀ v : ↥S, Hloc k v :=
  match k, hk with
  | 0, _ => C.res0 | 1, _ => C.res1 | 2, _ => C.res2 | _ + 3, hk => absurd hk (by omega)

/-- Guarded degree-indexed dual global-to-local restriction `HglobDual k →ₗ Loc^k_S(M')`. -/
def resDualAt (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) (k : ℕ)
    (hk : k ≤ 2) : HglobDual k →ₗ[ZMod (l ^ r)] ∀ v : ↥S, HlocDual k v :=
  match k, hk with
  | 0, _ => C.resDual0 | 1, _ => C.resDual1 | 2, _ => C.resDual2 | _ + 3, hk => absurd hk (by omega)

/-- Guarded degree-indexed corestriction `(Loc^k_S(M)) →ₗ (H^{2-k}_S(M'))^v` for `k ≤ 2`. -/
def coresAt (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) (k : ℕ) (hk : k ≤ 2) :
    (∀ v : ↥S, Hloc k v) →ₗ[ZMod (l ^ r)] Module.Dual (ZMod (l ^ r)) (HglobDual (2 - k)) :=
  (resDualAt C (2 - k) (by omega)).dualMap ∘ₗ sumLocalCupAt C.pairing k hk

/-- Degree-`0` corestriction `(∀ v : ↥S, Hloc 0 v) →ₗ Module.Dual (ZMod (l ^ r)) (HglobDual 2)`. -/
def cores0 (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    (∀ v : ↥S, Hloc 0 v) →ₗ[ZMod (l ^ r)] Module.Dual (ZMod (l ^ r)) (HglobDual 2) :=
  coresAt C 0 (by decide)
/-- Degree-`1` corestriction `(∀ v : ↥S, Hloc 1 v) →ₗ Module.Dual (ZMod (l ^ r)) (HglobDual 1)`. -/
def cores1 (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    (∀ v : ↥S, Hloc 1 v) →ₗ[ZMod (l ^ r)] Module.Dual (ZMod (l ^ r)) (HglobDual 1) :=
  coresAt C 1 (by decide)
/-- Degree-`2` corestriction `(∀ v : ↥S, Hloc 2 v) →ₗ Module.Dual (ZMod (l ^ r)) (HglobDual 0)`. -/
def cores2 (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    (∀ v : ↥S, Hloc 2 v) →ₗ[ZMod (l ^ r)] Module.Dual (ZMod (l ^ r)) (HglobDual 0) :=
  coresAt C 2 (by decide)

/-- Explicit evaluation of `coresAt` via the sum of local Tate cup products over `v ∈ S`. -/
@[scoped simp] theorem coresAt_apply (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual)
    (k : ℕ) (hk : k ≤ 2) (x : ∀ v : ↥S, Hloc k v) (y : HglobDual (2 - k)) :
    coresAt C k hk x y =
      ∑ v : ↥S, localCupAt C.pairing k hk v (x v) (resDualAt C (2 - k) (by omega) y v) := rfl

/-- Exactness of `0 → H^0_S(M) → Loc^0_S(M) → (H^2_S(M'))^v → H^1_S(M)`. -/
def IsExactDegreeZero (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) : Prop :=
  Function.Injective C.res0 ∧ Function.Exact C.res0 (cores0 C) ∧ Function.Exact (cores0 C) C.conn0
/-- Exactness of `(H^2_S(M'))^v → H^1_S(M) → Loc^1_S(M) → (H^1_S(M'))^v → H^2_S(M)`. -/
def IsExactDegreeOne (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) : Prop :=
  Function.Exact C.conn0 C.res1 ∧ Function.Exact C.res1 (cores1 C) ∧
    Function.Exact (cores1 C) C.conn1
/-- Exactness of `(H^1_S(M'))^v → H^2_S(M) → Loc^2_S(M) → (H^0_S(M'))^v → 0`. -/
def IsExactDegreeTwo (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) : Prop :=
  Function.Exact C.conn1 C.res2 ∧ Function.Exact C.res2 (cores2 C) ∧ Function.Surjective (cores2 C)
/-- Full Poitou–Tate nine-term duality predicate: perfect local pairings and nine-term exactness. -/
def IsExactPoitouDuality (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) : Prop :=
  IsPerfectTatePairing C.pairing ∧ IsExactDegreeZero C ∧ IsExactDegreeOne C ∧ IsExactDegreeTwo C
/-- Global Poitou–Tate reciprocity law across `v ∈ S` in degrees `k ≤ 2`. -/
def IsGlobalReciprocity (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ 2) (x : Hglob k) (y : HglobDual (2 - k)),
    sumLocalCupAt C.pairing k hk (resAt C k hk x) (resDualAt C (2 - k) (by omega) y) = 0

/-- Nine-term Poitou–Tate exactness implies global reciprocity in every degree `k ≤ 2`. -/
theorem isGlobalReciprocity_of_exact {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual}
    (hC : IsExactPoitouDuality C) : IsGlobalReciprocity C := by
  rcases hC with ⟨_, ⟨_, hex0, _⟩, ⟨_, hex1, _⟩, ⟨_, hex2, _⟩⟩
  intro k hk x y
  match k, hk with
  | 0, _ => exact LinearMap.congr_fun (hex0.apply_apply_eq_zero x) y
  | 1, _ => exact LinearMap.congr_fun (hex1.apply_apply_eq_zero x) y
  | 2, _ => exact LinearMap.congr_fun (hex2.apply_apply_eq_zero x) y
  | _ + 3, hk => exact absurd hk (by omega)

/-- Under `IsPerfectTatePairing`, `range (coresAt C k hk)` equals `(ker resDual_{2-k})^⊥`. -/
theorem range_coresAt_eq_annihilator [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual}
    (hP : IsPerfectTatePairing C.pairing) (k : ℕ) (hk : k ≤ 2) :
    LinearMap.range (coresAt C k hk) =
      (LinearMap.ker (resDualAt C (2 - k) (by omega))).dualAnnihilator := by
  have hbij := (isPerfPair_sumLocalCupAt hP k hk).bijective_left.surjective
  have hrange : LinearMap.range (coresAt C k hk) =
      LinearMap.range (resDualAt C (2 - k) (by omega)).dualMap := Submodule.ext fun φ ↦ by
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨sumLocalCupAt C.pairing k hk x, rfl⟩, fun ⟨ψ, hψ⟩ ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij ψ
    exact ⟨x, hψ ▸ by simp [coresAt, hx]⟩
  exact hrange.trans (range_dualMap_eq_annihilator (resDualAt C (2 - k) (by omega)))

/-- Degree-`1` primal Tate–Shafarevich kernel `Sha^1_S(F, M) = ker(H^1_S(M) → Loc^1_S(M))`. -/
def sha1 (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    Submodule (ZMod (l ^ r)) (Hglob 1) := LinearMap.ker C.res1
/-- Degree-`2` primal Tate–Shafarevich kernel `Sha^2_S(F, M) = ker(H^2_S(M) → Loc^2_S(M))`. -/
def sha2 (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    Submodule (ZMod (l ^ r)) (Hglob 2) := LinearMap.ker C.res2
/-- Degree-`1` dual Tate–Shafarevich kernel `Sha^1_S(F, M') = ker(H^1_S(M') → Loc^1_S(M'))`. -/
def sha1Dual (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    Submodule (ZMod (l ^ r)) (HglobDual 1) := LinearMap.ker C.resDual1
/-- Degree-`2` dual Tate–Shafarevich kernel `Sha^2_S(F, M') = ker(H^2_S(M') → Loc^2_S(M'))`. -/
def sha2Dual (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    Submodule (ZMod (l ^ r)) (HglobDual 2) := LinearMap.ker C.resDual2

/-- Canonical `ZMod (l ^ r)`-linear Poitou–Tate isomorphism `Sha^2_S(M) ≃ₗ (Sha^1_S(M'))^v`. -/
noncomputable def sha2EquivDualSha1 [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    sha2 C ≃ₗ[ZMod (l ^ r)] Module.Dual (ZMod (l ^ r)) (sha1Dual C) := by
  rcases hC with ⟨hP, _, ⟨_, _, hex_c1⟩, ⟨hex_12, _, _⟩⟩
  have hker := hex_c1.linearMap_ker_eq.trans (range_coresAt_eq_annihilator hP 1 (by decide))
  exact (LinearEquiv.ofEq (sha2 C) (LinearMap.range C.conn1) hex_12.linearMap_ker_eq).trans
    (C.conn1.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (quotDualAnnihilatorEquiv (sha1Dual C))))

/-- Canonical `ZMod (l ^ r)`-linear Poitou–Tate isomorphism `Sha^1_S(M) ≃ₗ (Sha^2_S(M'))^v`. -/
noncomputable def sha1EquivDualSha2 [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    sha1 C ≃ₗ[ZMod (l ^ r)] Module.Dual (ZMod (l ^ r)) (sha2Dual C) := by
  rcases hC with ⟨hP, ⟨_, _, hex_c0⟩, ⟨hex_01, _, _⟩, _⟩
  have hker := hex_c0.linearMap_ker_eq.trans (range_coresAt_eq_annihilator hP 0 (by decide))
  exact (LinearEquiv.ofEq (sha1 C) (LinearMap.range C.conn0) hex_01.linearMap_ker_eq).trans
    (C.conn0.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (quotDualAnnihilatorEquiv (sha2Dual C))))

/-- Exact cardinality identities `Nat.card (sha2 C) = Nat.card (Dual (sha1Dual C)) = card sha1'`. -/
theorem natCard_sha2_eq_sha1Dual [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    Nat.card (sha2 C) = Nat.card (Module.Dual (ZMod (l ^ r)) (sha1Dual C)) ∧
      Nat.card (sha2 C) = Nat.card (sha1Dual C) :=
  let h1 := Nat.card_congr (sha2EquivDualSha1 hC).toEquiv
  ⟨h1, h1.trans (natCard_zmodDual (l ^ r) (sha1Dual C))⟩
/-- Exact cardinality identities `Nat.card (sha1 C) = Nat.card (Dual (sha2Dual C)) = card sha2'`. -/
theorem natCard_sha1_eq_sha2Dual [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    Nat.card (sha1 C) = Nat.card (Module.Dual (ZMod (l ^ r)) (sha2Dual C)) ∧
      Nat.card (sha1 C) = Nat.card (sha2Dual C) :=
  let h1 := Nat.card_congr (sha1EquivDualSha2 hC).toEquiv
  ⟨h1, h1.trans (natCard_zmodDual (l ^ r) (sha2Dual C))⟩

private theorem submodule_eq_bot_iff_card {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (W : Submodule R M) : W = ⊥ ↔ Nat.card W = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨fun h ↦ h ▸ ⟨inferInstance, ⟨0⟩⟩, fun ⟨_, _⟩ ↦ Submodule.ext fun x ↦ ?_⟩
  exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0),
    fun hx ↦ hx.symm ▸ W.zero_mem⟩

/-- Vanishing equivalences `sha2 C = ⊥ ↔ sha1Dual C = ⊥` and `sha1 C = ⊥ ↔ sha2Dual C = ⊥`. -/
theorem sha_eq_bot_iff_dual [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    (sha2 C = ⊥ ↔ sha1Dual C = ⊥) ∧ (sha1 C = ⊥ ↔ sha2Dual C = ⊥) := by
  rw [submodule_eq_bot_iff_card, submodule_eq_bot_iff_card, submodule_eq_bot_iff_card,
    submodule_eq_bot_iff_card, (natCard_sha2_eq_sha1Dual hC).2, (natCard_sha1_eq_sha2Dual hC).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Canonical nondegenerate Poitou–Tate pairing `sha2 C × sha1Dual C → ZMod (l ^ r)`. -/
noncomputable def sha21Pairing [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    sha2 C →ₗ[ZMod (l ^ r)] sha1Dual C →ₗ[ZMod (l ^ r)] ZMod (l ^ r) :=
  (sha2EquivDualSha1 hC).toLinearMap

/-- The induced Shafarevich–Tate pairing `sha21Pairing` is a perfect `ZMod (l ^ r)`-pairing. -/
theorem isPerfPair_sha21Pairing [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    (sha21Pairing hC).IsPerfPair := by
  refine (isPerfPair_iff_injective_zmod _).mpr ⟨(sha2EquivDualSha1 hC).injective, fun y₁ y₂ hy ↦ ?_⟩
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_zmodDual_ne_zero (m := l ^ r) (sub_ne_zero.mpr hne)
  obtain ⟨x, hx⟩ := (sha2EquivDualSha1 hC).surjective φ
  have hxy := LinearMap.congr_fun hy x
  simp only [LinearMap.flip_apply, sha21Pairing, LinearEquiv.coe_coe, hx] at hxy
  exact hφ (by rw [map_sub, hxy, sub_self])

/-- Admissible odd-prime Poitou–Tate twist theorem combining modulus, unit `2`, and `Sha` card. -/
theorem admissible_poitou_sha_duality [Fact (Nat.Prime l)] (hl : 3 ≤ l) (hodd : Odd l) (hr : 1 ≤ r)
    (hi : 2 ≤ i) {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual}
    (hC : IsExactPoitouDuality C) :
    3 ≤ l ^ r ∧ IsUnit (2 : ZMod (l ^ r)) ∧ dualTwist i ≤ -1 ∧
      Nat.card (sha2 C) = Nat.card (Module.Dual (ZMod (l ^ r)) (sha1Dual C)) :=
  ⟨three_le_pow hl hr, isUnit_two_zmod_pow hodd r, dualTwist_le_neg_one hi,
    (natCard_sha2_eq_sha1Dual hC).1⟩

/-! ### 5. Contravariant Dual Nine-Term Complex and Symmetry under `M ↔ M'` -/

/-- Dual nine-term Poitou–Tate complex swapping `(Hglob, Hloc)` with `(HglobDual, HlocDual)`. -/
noncomputable def dualPoitouComplex [Fact (Nat.Prime l)]
    (C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual) :
    PoitouNineComplex F S l r i HglobDual Hglob HlocDual Hloc :=
  PoitouNineComplex.mk (flipLocalPairing C.pairing) C.resDual0 C.resDual1 C.resDual2
    C.res0 C.res1 C.res2
    ((zmodBidualEquiv (m := l ^ r) (HglobDual 1)).symm.toLinearMap ∘ₗ C.conn1.dualMap)
    ((zmodBidualEquiv (m := l ^ r) (HglobDual 2)).symm.toLinearMap ∘ₗ C.conn0.dualMap)

section TransposeHelpers

variable {m : ℕ} [NeZero m] {A B A' B' C' : Type*}
  [AddCommGroup A] [Module (ZMod m) A] [AddCommGroup B] [Module (ZMod m) B]
  [AddCommGroup A'] [Module (ZMod m) A'] [Finite A']
  [AddCommGroup B'] [Module (ZMod m) B'] [AddCommGroup C'] [Module (ZMod m) C']

private theorem exact_transpose_loc (res : A →ₗ[ZMod m] B) (res' : A' →ₗ[ZMod m] B')
    (cup : B →ₗ[ZMod m] B' →ₗ[ZMod m] ZMod m) (cupFlip : B' →ₗ[ZMod m] B →ₗ[ZMod m] ZMod m)
    (hflip : ∀ b b', cupFlip b' b = cup b b') (hbij : Function.Bijective cupFlip)
    (hex : Function.Exact res (res'.dualMap ∘ₗ cup)) :
    Function.Exact res' (res.dualMap ∘ₗ cupFlip) := by
  have hdual := (exact_dualMap_iff res (res'.dualMap ∘ₗ cup)).mpr hex
  have hcomp : (res'.dualMap ∘ₗ cup).dualMap ∘ₗ (zmodBidualEquiv (m := m) A').toLinearMap =
      cupFlip ∘ₗ res' := LinearMap.ext fun y ↦ LinearMap.ext fun b ↦ (hflip b (res' y)).symm
  intro w
  refine ⟨fun hw ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨Φ, hΦ⟩ := (hdual (cupFlip w)).mp hw
    let bEq := zmodBidualEquiv (m := m) A'
    let y₀ : A' := bEq.symm Φ
    have hΦ_eq : bEq y₀ = Φ := bEq.apply_symm_apply Φ
    have hId := LinearMap.congr_fun hcomp y₀
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hId
    rw [← hΦ_eq, hId] at hΦ
    exact ⟨y₀, hbij.injective hΦ⟩
  · subst hy
    change res.dualMap ((cupFlip ∘ₗ res') y) = 0
    rw [← LinearMap.congr_fun hcomp y]
    exact hdual.apply_apply_eq_zero _

private theorem exact_transpose_cores_conn (conn : Module.Dual (ZMod m) A' →ₗ[ZMod m] A)
    (res : A →ₗ[ZMod m] B) (cupFlip : C' →ₗ[ZMod m] B →ₗ[ZMod m] ZMod m)
    (hsurj : Function.Surjective cupFlip) (hex : Function.Exact conn res) :
    Function.Exact (res.dualMap ∘ₗ cupFlip)
      ((zmodBidualEquiv (m := m) A').symm.toLinearMap ∘ₗ conn.dualMap) := by
  have hd := (exact_dualMap_iff conn res).mpr hex
  refine fun ψ ↦ ⟨fun hψ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨ξ, rfl⟩ := (hd ψ).mp ((zmodBidualEquiv (m := m) A').symm.injective (by simpa using hψ))
    obtain ⟨y, hy⟩ := hsurj ξ
    exact ⟨y, congrArg res.dualMap hy⟩
  · subst hy
    change (zmodBidualEquiv (m := m) A').symm (conn.dualMap (res.dualMap (cupFlip y))) = 0
    rw [hd.apply_apply_eq_zero _, map_zero]

private theorem exact_transpose_conn_res (res' : A' →ₗ[ZMod m] B')
    (conn : Module.Dual (ZMod m) A' →ₗ[ZMod m] A) (cup : B →ₗ[ZMod m] B' →ₗ[ZMod m] ZMod m)
    (cupFlip : B' →ₗ[ZMod m] B →ₗ[ZMod m] ZMod m) (hflip : ∀ b b', cupFlip b' b = cup b b')
    (hinj : Function.Injective cupFlip) (hex : Function.Exact (res'.dualMap ∘ₗ cup) conn) :
    Function.Exact ((zmodBidualEquiv (m := m) A').symm.toLinearMap ∘ₗ conn.dualMap) res' := by
  have hd := (exact_dualMap_iff (res'.dualMap ∘ₗ cup) conn).mpr hex
  have hcomp : (res'.dualMap ∘ₗ cup).dualMap ∘ₗ (zmodBidualEquiv (m := m) A').toLinearMap =
      cupFlip ∘ₗ res' := LinearMap.ext fun y ↦ LinearMap.ext fun b ↦ (hflip b (res' y)).symm
  refine fun y ↦ ⟨fun hy ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · have h0 : (res'.dualMap ∘ₗ cup).dualMap (zmodBidualEquiv (m := m) A' y) = 0 := by
      change ((res'.dualMap ∘ₗ cup).dualMap ∘ₗ (zmodBidualEquiv (m := m) A').toLinearMap) y = 0
      rw [LinearMap.congr_fun hcomp y]
      change cupFlip (res' y) = 0
      rw [hy, map_zero]
    obtain ⟨ψ, hψ⟩ := (hd (zmodBidualEquiv (m := m) A' y)).mp h0
    refine ⟨ψ, ?_⟩
    change (zmodBidualEquiv (m := m) A').symm (conn.dualMap ψ) = y
    rw [hψ, LinearEquiv.symm_apply_apply]
  · subst hψ
    refine hinj ?_
    rw [map_zero]
    have hId := LinearMap.congr_fun hcomp ((zmodBidualEquiv (m := m) A').symm (conn.dualMap ψ))
    change (cupFlip ∘ₗ res') ((zmodBidualEquiv (m := m) A').symm (conn.dualMap ψ)) = 0
    rw [← hId]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hd.apply_apply_eq_zero ψ

end TransposeHelpers

/-- Contravariant exactness symmetry: `dualPoitouComplex C` preserves `IsExactPoitouDuality`. -/
theorem isExactPoitou_dual [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    IsExactPoitouDuality (dualPoitouComplex C) := by
  rcases hC with ⟨hP, ⟨hinj0, hex_r0, hex_c0⟩, ⟨hex_d0, hex_r1, hex_c1⟩, ⟨hex_d1, hex_r2, hsurj2⟩⟩
  have hPflip := isPerfect_flipLocalPairing hP
  have hb0 := (isPerfPair_sumLocalCupAt hPflip 0 (by decide)).bijective_left
  have hb1 := (isPerfPair_sumLocalCupAt hPflip 1 (by decide)).bijective_left
  have hb2 := (isPerfPair_sumLocalCupAt hPflip 2 (by decide)).bijective_left
  have hinj_dual0 : Function.Injective C.resDual0 := (surjective_dualMap_iff C.resDual0).mp
    fun ψ ↦ let ⟨z, hz⟩ := hsurj2 ψ
      ⟨sumLocalCupAt C.pairing 2 (by decide) z, hz⟩
  have hsurj_dual2 : Function.Surjective (cores2 (dualPoitouComplex C)) := fun ψ ↦ by
    obtain ⟨ξ, hξ⟩ := (surjective_dualMap_iff C.res0).mpr hinj0 ψ
    obtain ⟨y, hy⟩ := hb2.surjective ξ
    exact ⟨y, (congrArg C.res0.dualMap hy).trans hξ⟩
  exact ⟨hPflip, ⟨hinj_dual0, exact_transpose_loc C.res2 C.resDual0 _ _ (fun _ _ ↦ rfl) hb0 hex_r2,
      exact_transpose_cores_conn C.conn1 C.res2 _ hb0.surjective hex_d1⟩,
    ⟨exact_transpose_conn_res C.resDual1 C.conn1 _ _ (fun _ _ ↦ rfl) hb1.injective hex_c1,
      exact_transpose_loc C.res1 C.resDual1 _ _ (fun _ _ ↦ rfl) hb1 hex_r1,
      exact_transpose_cores_conn C.conn0 C.res1 _ hb1.surjective hex_d0⟩,
    ⟨exact_transpose_conn_res C.resDual2 C.conn0 _ _ (fun _ _ ↦ rfl) hb2.injective hex_c0,
      exact_transpose_loc C.res0 C.resDual2 _ _ (fun _ _ ↦ rfl) hb2 hex_r0, hsurj_dual2⟩⟩
/-! ### 6. Nine-Term Euler Characteristic, Degree-`1` Lagrangian Exactness, and `H^2` Cokernel -/
/-- Alternating nine-term cardinality product identity across all nine `[Finite]` terms. -/
theorem natCard_nineTerm_prod [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    Nat.card (Hglob 0) * Nat.card (Module.Dual (ZMod (l ^ r)) (HglobDual 2)) *
        Nat.card (∀ v : ↥S, Hloc 1 v) * Nat.card (Hglob 2) *
        Nat.card (Module.Dual (ZMod (l ^ r)) (HglobDual 0)) =
      Nat.card (∀ v : ↥S, Hloc 0 v) * Nat.card (Hglob 1) *
        Nat.card (Module.Dual (ZMod (l ^ r)) (HglobDual 1)) * Nat.card (∀ v : ↥S, Hloc 2 v) ∧
      0 < Nat.card (Hglob 0) * Nat.card (Module.Dual (ZMod (l ^ r)) (HglobDual 2)) *
        Nat.card (∀ v : ↥S, Hloc 1 v) * Nat.card (Hglob 2) *
        Nat.card (Module.Dual (ZMod (l ^ r)) (HglobDual 0)) := by
  rcases hC with ⟨_, ⟨h0, he1, he2⟩, ⟨he3, he4, he5⟩, ⟨he6, he7, h8⟩⟩
  refine ⟨?_, Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos)
    Nat.card_pos⟩
  have hc₀ := Nat.card_congr (LinearEquiv.ofInjective C.res0 h0).toEquiv
  have hc₈ : Nat.card (LinearMap.range (cores2 C)) =
      Nat.card (Module.Dual (ZMod (l ^ r)) (HglobDual 0)) := by
    rw [LinearMap.range_eq_top.mpr h8]
    exact Nat.card_congr (Submodule.topEquiv (R := ZMod (l ^ r))
      (M := Module.Dual (ZMod (l ^ r)) (HglobDual 0))).toEquiv
  rw [hc₀, ← hc₈, LinearMap.card_eq_card_range_mul_card_ker (cores0 C), he1.linearMap_ker_eq,
    LinearMap.card_eq_card_range_mul_card_ker C.conn0, he2.linearMap_ker_eq,
    LinearMap.card_eq_card_range_mul_card_ker C.res1, he3.linearMap_ker_eq,
    LinearMap.card_eq_card_range_mul_card_ker (cores1 C), he4.linearMap_ker_eq,
    LinearMap.card_eq_card_range_mul_card_ker C.conn1, he5.linearMap_ker_eq,
    LinearMap.card_eq_card_range_mul_card_ker C.res2, he6.linearMap_ker_eq,
    LinearMap.card_eq_card_range_mul_card_ker (cores2 C), he7.linearMap_ker_eq]
  ring

/-- Undualized global-local Euler-characteristic product identity across all nine terms. -/
theorem natCard_euler_prod [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    Nat.card (Hglob 0) * Nat.card (HglobDual 2) * Nat.card (∀ v : ↥S, Hloc 1 v) *
        Nat.card (Hglob 2) * Nat.card (HglobDual 0) =
      Nat.card (∀ v : ↥S, Hloc 0 v) * Nat.card (Hglob 1) * Nat.card (HglobDual 1) *
        Nat.card (∀ v : ↥S, Hloc 2 v) := by
  have h9 := (natCard_nineTerm_prod hC).1
  rwa [natCard_zmodDual, natCard_zmodDual, natCard_zmodDual] at h9

/-- Left orthogonal complement `{x ∈ Loc^1_S(M) | ∀ y ∈ W', ⟨x, y⟩_S = 0}` in degree `1`. -/
def orthogonalLeft1 (P : LocalTatePairing F S l r Hloc HlocDual)
    (W' : Submodule (ZMod (l ^ r)) (∀ v : ↥S, HlocDual 1 v)) :
    Submodule (ZMod (l ^ r)) (∀ v : ↥S, Hloc 1 v) :=
  W'.dualAnnihilator.comap (sumLocalCupAt P 1 (by decide))

/-- Right orthogonal complement `{y ∈ Loc^1_S(M') | ∀ x ∈ W, ⟨x, y⟩_S = 0}` in degree `1`. -/
def orthogonalRight1 (P : LocalTatePairing F S l r Hloc HlocDual)
    (W : Submodule (ZMod (l ^ r)) (∀ v : ↥S, Hloc 1 v)) :
    Submodule (ZMod (l ^ r)) (∀ v : ↥S, HlocDual 1 v) :=
  W.dualAnnihilator.comap (sumLocalCupAt P 1 (by decide)).flip

/-- Mutual orthogonal-complement (Lagrangian pair) predicate in degree `1`. -/
def IsLagrangianPair (P : LocalTatePairing F S l r Hloc HlocDual)
    (W : Submodule (ZMod (l ^ r)) (∀ v : ↥S, Hloc 1 v))
    (W' : Submodule (ZMod (l ^ r)) (∀ v : ↥S, HlocDual 1 v)) : Prop :=
  W = orthogonalLeft1 P W' ∧ W' = orthogonalRight1 P W

/-- In any exact Poitou–Tate complex, `(range res1, range resDual1)` is an `IsLagrangianPair`. -/
theorem isLagrangianPair_res1 [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    IsLagrangianPair C.pairing (LinearMap.range C.res1) (LinearMap.range C.resDual1) := by
  have hDualC := isExactPoitou_dual hC
  rcases hC with ⟨_, _, ⟨_, hex1, _⟩, _⟩
  rcases hDualC with ⟨_, _, ⟨_, hexDual1, _⟩, _⟩
  refine ⟨Submodule.ext fun x ↦ ?_, Submodule.ext fun y ↦ ?_⟩
  · have hxEq : x ∈ LinearMap.range C.res1 ↔ cores1 C x = 0 := (hex1 x).symm
    rw [hxEq, orthogonalLeft1, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    exact ⟨fun hx _ ⟨y, hy⟩ ↦ hy ▸ LinearMap.congr_fun hx y,
      fun hx ↦ LinearMap.ext fun y ↦ hx (C.resDual1 y) ⟨y, rfl⟩⟩
  · have hyEq : y ∈ LinearMap.range C.resDual1 ↔ cores1 (dualPoitouComplex C) y = 0 :=
      (hexDual1 y).symm
    rw [hyEq, orthogonalRight1, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    exact ⟨fun hy _ ⟨x, hx⟩ ↦ hx ▸ LinearMap.congr_fun hy x,
      fun hy ↦ LinearMap.ext fun x ↦ hy (C.res1 x) ⟨x, rfl⟩⟩

/-- Every `IsLagrangianPair` under `IsPerfectTatePairing` has `card W * card W' = card Loc^1`. -/
theorem natCard_mul_of_lagrangian [Fact (Nat.Prime l)]
    {P : LocalTatePairing F S l r Hloc HlocDual} (hP : IsPerfectTatePairing P)
    {W : Submodule (ZMod (l ^ r)) (∀ v : ↥S, Hloc 1 v)}
    {W' : Submodule (ZMod (l ^ r)) (∀ v : ↥S, HlocDual 1 v)} (hL : IsLagrangianPair P W W') :
    Nat.card W * Nat.card W' = Nat.card (∀ v : ↥S, Hloc 1 v) := by
  let eqv := localToDualEquiv hP 1 (by decide)
  have himg : W.map eqv.toLinearMap = W'.dualAnnihilator := Submodule.ext fun φ ↦ by
    obtain ⟨x, rfl⟩ := eqv.surjective φ
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, eqv.injective.eq_iff, exists_eq_right]
    rw [hL.1, orthogonalLeft1, Submodule.mem_comap]
    rfl
  have hcW : Nat.card W = Nat.card W'.dualAnnihilator := by
    rw [← himg]
    exact Nat.card_congr (W.equivMapOfInjective eqv.toLinearMap eqv.injective).toEquiv
  rw [hcW, mul_comm, natCard_mul_dualAnnihilator (m := l ^ r) W',
    (natCard_local_eq_dual hP 1 (by decide)).1]

/-- Unconditional local-image product and global `H^1` Shafarevich–Tate defect formula. -/
theorem natCard_h1_mul_defect [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    Nat.card (LinearMap.range C.res1) * Nat.card (LinearMap.range C.resDual1) =
        Nat.card (∀ v : ↥S, Hloc 1 v) ∧
      Nat.card (Hglob 1) * Nat.card (HglobDual 1) =
        Nat.card (sha1 C) * Nat.card (sha2 C) * Nat.card (∀ v : ↥S, Hloc 1 v) := by
  have hImg := natCard_mul_of_lagrangian hC.1 (isLagrangianPair_res1 hC)
  have hH1 : Nat.card (Hglob 1) = Nat.card (LinearMap.range C.res1) * Nat.card (sha1 C) :=
    LinearMap.card_eq_card_range_mul_card_ker C.res1
  have hH1D : Nat.card (HglobDual 1) =
      Nat.card (LinearMap.range C.resDual1) * Nat.card (sha1Dual C) :=
    LinearMap.card_eq_card_range_mul_card_ker C.resDual1
  refine ⟨hImg, ?_⟩
  calc
    Nat.card (Hglob 1) * Nat.card (HglobDual 1) = Nat.card (sha1 C) * Nat.card (sha1Dual C) *
        (Nat.card (LinearMap.range C.res1) * Nat.card (LinearMap.range C.resDual1)) := by
      rw [hH1, hH1D]
      ring
    _ = Nat.card (sha1 C) * Nat.card (sha2 C) * Nat.card (∀ v : ↥S, Hloc 1 v) := by
      rw [hImg, ← (natCard_sha2_eq_sha1Dual hC).2]

/-- Lagrangian global `H^1` product identity when `Sha^1_S(F, M)` and `Sha^2_S(F, M)` vanish. -/
theorem natCard_h1_mul_of_sha_bot [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C)
    (hsha1 : sha1 C = ⊥) (hsha2 : sha2 C = ⊥) :
    Function.Injective C.res1 ∧ Function.Injective C.resDual1 ∧
      Nat.card (Hglob 1) * Nat.card (HglobDual 1) = Nat.card (∀ v : ↥S, Hloc 1 v) := by
  have hsha1D : sha1Dual C = ⊥ := ((sha_eq_bot_iff_dual hC).1).mp hsha2
  have hDef := (natCard_h1_mul_defect hC).2
  rw [(submodule_eq_bot_iff_card (sha1 C)).mp hsha1,
    (submodule_eq_bot_iff_card (sha2 C)).mp hsha2, one_mul, one_mul] at hDef
  exact ⟨LinearMap.ker_eq_bot.mp hsha1, LinearMap.ker_eq_bot.mp hsha1D, hDef⟩

/-- Canonical `ZMod (l ^ r)`-linear equivalence `Loc^2_S(M) ⧸ range res2 ≃ₗ (H^0_S(M'))^v`. -/
noncomputable def cokerRes2EquivDualH0
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    ((∀ v : ↥S, Hloc 2 v) ⧸ LinearMap.range C.res2) ≃ₗ[ZMod (l ^ r)]
      Module.Dual (ZMod (l ^ r)) (HglobDual 0) :=
  hC.2.2.2.2.1.linearEquivOfSurjective hC.2.2.2.2.2

/-- Surjectivity criterion and exact cardinality for the degree-`2` localization cokernel. -/
theorem surjective_res2_iff_subsingleton [Fact (Nat.Prime l)]
    {C : PoitouNineComplex F S l r i Hglob HglobDual Hloc HlocDual} (hC : IsExactPoitouDuality C) :
    (Function.Surjective C.res2 ↔ Subsingleton (HglobDual 0)) ∧
      Nat.card ((∀ v : ↥S, Hloc 2 v) ⧸ LinearMap.range C.res2) = Nat.card (HglobDual 0) := by
  have hcard : Nat.card ((∀ v : ↥S, Hloc 2 v) ⧸ LinearMap.range C.res2) = Nat.card (HglobDual 0) :=
    (Nat.card_congr (cokerRes2EquivDualH0 hC).toEquiv).trans
      (natCard_zmodDual (l ^ r) (HglobDual 0))
  refine ⟨⟨fun hsurj ↦ ?_, fun hsub z ↦ ?_⟩, hcard⟩
  · have hc1 : Nat.card ((∀ v : ↥S, Hloc 2 v) ⧸ LinearMap.range C.res2) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj]
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩
    exact (Nat.card_eq_one_iff_unique.mp (hcard ▸ hc1)).1
  · have hc1 := hcard.trans (Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩)
    have hqsub := (Nat.card_eq_one_iff_unique.mp hc1).1
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range C.res2)).mp
      (@Subsingleton.elim _ hqsub (Submodule.Quotient.mk z) 0)

end NineTermDuality

/-! ### 7. Ground Realizations over `RingOfIntegers ℚ` and Sharpness Counterexamples -/

/-- Height-one prime `(p)` of `NumberField.RingOfIntegers ℚ` attached to a prime `p : ℕ`. -/
noncomputable def ratPrimeSpectrum (p : ℕ) (hp : Nat.Prime p) :
    HeightOneSpectrum (RingOfIntegers ℚ) :=
  HeightOneSpectrum.equivOfRingEquiv Rat.ringOfIntegersEquiv.symm
    { asIdeal := Ideal.span {(p : ℤ)}
      isPrime := (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
      ne_bot := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr hp.ne_zero }

/-- Height-one prime `(3)` of `NumberField.RingOfIntegers ℚ`. -/
noncomputable def primeThreeRat : HeightOneSpectrum (RingOfIntegers ℚ) :=
  ratPrimeSpectrum 3 Nat.prime_three

/-- Height-one prime `(5)` of `NumberField.RingOfIntegers ℚ`. -/
noncomputable def primeFiveRat : HeightOneSpectrum (RingOfIntegers ℚ) :=
  ratPrimeSpectrum 5 Nat.prime_five

/-- The primes `(3)` and `(5)` of `NumberField.RingOfIntegers ℚ` are distinct. -/
theorem primeThreeRat_ne_five : primeThreeRat ≠ primeFiveRat := fun heq ↦ by
  have hinj := (HeightOneSpectrum.equivOfRingEquiv Rat.ringOfIntegersEquiv.symm).injective heq
  have hid : Ideal.span {(3 : ℤ)} = Ideal.span {(5 : ℤ)} := congrArg HeightOneSpectrum.asIdeal hinj
  have hdvd : (5 : ℤ) ∣ (3 : ℤ) :=
    Ideal.mem_span_singleton.mp (hid ▸ Ideal.mem_span_singleton_self (3 : ℤ))
  omega

/-- Finite two-prime ramification locus `S = {(3), (5)}` of `NumberField.RingOfIntegers ℚ`. -/
noncomputable def twoPrimesRat : Finset (HeightOneSpectrum (RingOfIntegers ℚ)) :=
  Finset.cons primeThreeRat {primeFiveRat} (Finset.notMem_singleton.mpr primeThreeRat_ne_five)
/-- `twoPrimesRat` contains `2` primes of `NumberField.RingOfIntegers ℚ`. -/
@[scoped simp] theorem card_twoPrimesRat : twoPrimesRat.card = 2 := rfl
/-- Distinguished element `(3) ∈ twoPrimesRat`. -/
noncomputable def placeThreeRat : ↥twoPrimesRat := ⟨primeThreeRat, Finset.mem_cons_self _ _⟩
/-- Distinguished element `(5) ∈ twoPrimesRat`. -/
noncomputable def placeFiveRat : ↥twoPrimesRat :=
  ⟨primeFiveRat, Finset.mem_cons_of_mem (Finset.mem_singleton_self _)⟩

private theorem placeThree_ne_five : placeThreeRat ≠ placeFiveRat :=
  fun h ↦ primeThreeRat_ne_five (congrArg Subtype.val h)
private theorem twoPrimes_dichotomy (v : ↥twoPrimesRat) : v = placeThreeRat ∨ v = placeFiveRat :=
  (Finset.mem_cons.mp v.2).imp Subtype.ext fun h ↦ Subtype.ext (Finset.mem_singleton.mp h)
private theorem univ_twoPrimes : (Finset.univ : Finset ↥twoPrimesRat) =
    Finset.cons placeThreeRat {placeFiveRat} (Finset.notMem_singleton.mpr placeThree_ne_five) :=
  Finset.ext fun v ↦ by simpa [Finset.mem_cons] using twoPrimes_dichotomy v
private theorem sum_twoPrimes {M : Type*} [AddCommMonoid M] (f : ↥twoPrimesRat → M) :
    (∑ v : ↥twoPrimesRat, f v) = f placeThreeRat + f placeFiveRat := by
  rw [univ_twoPrimes, Finset.sum_cons, Finset.sum_singleton]
private theorem prod_twoPrimes {M : Type*} [CommMonoid M] (f : ↥twoPrimesRat → M) :
    (∏ v : ↥twoPrimesRat, f v) = f placeThreeRat * f placeFiveRat := by
  rw [univ_twoPrimes, Finset.prod_cons, Finset.prod_singleton]

/-- Place-weighted `ZMod m`-linear restriction map `a ↦ (c₃ * a, c₅ * a)` on `twoPrimesRat`. -/
noncomputable def twoPlaceResMap (m : ℕ) (c₃ c₅ : ZMod m) :
    ZMod m →ₗ[ZMod m] ∀ _ : ↥twoPrimesRat, ZMod m where
  toFun a v := @ite _ (v = placeThreeRat) (Classical.propDecidable _) (c₃ * a) (c₅ * a)
  map_add' a₁ a₂ := funext fun v ↦ by
    simp only [Pi.add_apply]
    split_ifs
    · exact mul_add c₃ a₁ a₂
    · exact mul_add c₅ a₁ a₂
  map_smul' c a := funext fun v ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · exact mul_left_comm c₃ c a
    · exact mul_left_comm c₅ c a

/-- Evaluation of `twoPlaceResMap` at `placeThreeRat`. -/
@[scoped simp] theorem twoPlaceResMap_three (m : ℕ) (c₃ c₅ a : ZMod m) :
    twoPlaceResMap m c₃ c₅ a placeThreeRat = c₃ * a := by simp [twoPlaceResMap]
/-- Evaluation of `twoPlaceResMap` at `placeFiveRat`. -/
@[scoped simp] theorem twoPlaceResMap_five (m : ℕ) (c₃ c₅ a : ZMod m) :
    twoPlaceResMap m c₃ c₅ a placeFiveRat = c₅ * a := by
  simp [twoPlaceResMap, placeThree_ne_five.symm]

private theorem twoPlaceResMap_injective (m : ℕ) (c₅ : ZMod m) :
    Function.Injective (twoPlaceResMap m 1 c₅) := fun _ _ h ↦ by
  simpa using congrFun h placeThreeRat

/-- Standard placewise multiplication pairing on `twoPrimesRat` over `ZMod (l ^ r)`. -/
def unitMulPairing (l r : ℕ) [Fact (Nat.Prime l)] :
    LocalTatePairing ℚ twoPrimesRat l r (fun _ _ ↦ ZMod (l ^ r)) (fun _ _ ↦ ZMod (l ^ r)) :=
  ⟨fun _ ↦ LinearMap.mul _ _, fun _ ↦ LinearMap.mul _ _, fun _ ↦ LinearMap.mul _ _⟩

/-- Coordinatewise multiplication `unitMulPairing l r` forms a perfect local Tate pairing. -/
theorem isPerfect_unitMul (l r : ℕ) [Fact (Nat.Prime l)] :
    IsPerfectTatePairing (unitMulPairing l r) := by
  have hmul : (LinearMap.mul (ZMod (l ^ r)) (ZMod (l ^ r))).IsPerfPair :=
    (isPerfPair_iff_injective_zmod _).mpr
      ⟨fun _ _ h ↦ by simpa using LinearMap.congr_fun h 1,
        fun _ _ h ↦ by simpa using LinearMap.congr_fun h 1⟩
  exact fun k hk _ ↦ match k, hk with
    | 0, _ => hmul | 1, _ => hmul | 2, _ => hmul | _ + 3, hk => absurd hk (by omega)

private theorem exact_weighted_twoPrimes (l r : ℕ) [Fact (Nat.Prime l)] (k : ℕ) (hk : k ≤ 2)
    (a₂ b₁ b₂ : ZMod (l ^ r)) (horth : b₁ + a₂ * b₂ = 0) (hb₂ : b₂ * b₂ = 1) :
    Function.Exact (twoPlaceResMap (l ^ r) 1 a₂)
      ((twoPlaceResMap (l ^ r) b₁ b₂).dualMap ∘ₗ sumLocalCupAt (unitMulPairing l r) k hk) ∧
      Function.Surjective
        ((twoPlaceResMap (l ^ r) b₁ b₂).dualMap ∘ₗ sumLocalCupAt (unitMulPairing l r) k hk) := by
  have hcup : ∀ x y : ∀ _ : ↥twoPrimesRat, ZMod (l ^ r),
      sumLocalCupAt (unitMulPairing l r) k hk x y =
        x placeThreeRat * y placeThreeRat + x placeFiveRat * y placeFiveRat := fun x y ↦ by
    rw [sumLocalCupAt_apply, sum_twoPrimes]
    exact match k, hk with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | _ + 3, hk => absurd hk (by omega)
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩, fun φ ↦ ?_⟩
  · have h1 := LinearMap.congr_fun hx 1
    change sumLocalCupAt (unitMulPairing l r) k hk x (twoPlaceResMap (l ^ r) b₁ b₂ 1) = 0 at h1
    rw [hcup, twoPlaceResMap_three, twoPlaceResMap_five, mul_one, mul_one] at h1
    have hkey : x placeFiveRat = a₂ * x placeThreeRat +
        (x placeThreeRat * b₁ + x placeFiveRat * b₂) * b₂ -
        x placeThreeRat * (b₁ + a₂ * b₂) * b₂ +
        (x placeFiveRat - a₂ * x placeThreeRat) * (1 - b₂ * b₂) := by ring
    rw [h1, horth, hb₂] at hkey
    have hxeq : x placeFiveRat = a₂ * x placeThreeRat := by simpa using hkey
    refine ⟨x placeThreeRat, funext fun v ↦ ?_⟩
    rcases twoPrimes_dichotomy v with rfl | rfl
    · simp
    · simp [hxeq]
  · subst ha
    refine LinearMap.ext fun b ↦ ?_
    change sumLocalCupAt (unitMulPairing l r) k hk (twoPlaceResMap (l ^ r) 1 a₂ a)
      (twoPlaceResMap (l ^ r) b₁ b₂ b) = 0
    rw [hcup, twoPlaceResMap_three, twoPlaceResMap_three, twoPlaceResMap_five, twoPlaceResMap_five]
    calc
      1 * a * (b₁ * b) + a₂ * a * (b₂ * b) = a * b * (b₁ + a₂ * b₂) := by ring
      _ = 0 := by rw [horth, mul_zero]
  · refine ⟨twoPlaceResMap (l ^ r) 0 (b₂ * φ 1) 1, LinearMap.ext fun b ↦ ?_⟩
    change sumLocalCupAt (unitMulPairing l r) k hk (twoPlaceResMap (l ^ r) 0 (b₂ * φ 1) 1)
      (twoPlaceResMap (l ^ r) b₁ b₂ b) = φ b
    have hφb : φ b = b * φ 1 := by
      conv_lhs => rw [show b = b • (1 : ZMod (l ^ r)) by simp, map_smul]
      rfl
    rw [hcup, twoPlaceResMap_three, twoPlaceResMap_three, twoPlaceResMap_five, twoPlaceResMap_five,
      zero_mul, zero_mul, zero_add, hφb]
    calc
      b₂ * φ 1 * 1 * (b₂ * b) = b * φ 1 * (b₂ * b₂) := by ring
      _ = b * φ 1 := by rw [hb₂, mul_one]

/-- Scoped `[Fact (Nat.Prime 3)]` instance for concrete prime-`3` ground complexes. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
/-- Scoped `[Fact (Nat.Prime 5)]` instance for concrete prime-`5` ground complexes. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Admissibility of the prime-`3`, prime-`5`, and `3^2` cyclotomic twists. -/
theorem isAdmissibleTwist_examples :
    IsAdmissibleTwist 3 1 2 ∧ IsAdmissibleTwist 5 1 2 ∧ IsAdmissibleTwist 3 2 3 :=
  ⟨⟨by decide, ⟨1, by decide⟩, by decide, by decide⟩,
    ⟨by decide, ⟨2, by decide⟩, by decide, by decide⟩,
    ⟨by decide, ⟨1, by decide⟩, by decide, by decide⟩⟩

/-- First closed `0`-binder ground Poitou–Tate complex over `ℚ` at `ZMod 5` with `Sha = ⊥`. -/
noncomputable def modFiveCleanComplex :
    PoitouNineComplex ℚ twoPrimesRat 5 1 2 (fun _ ↦ ZMod (5 ^ 1)) (fun _ ↦ ZMod (5 ^ 1))
      (fun _ _ ↦ ZMod (5 ^ 1)) (fun _ _ ↦ ZMod (5 ^ 1)) :=
  PoitouNineComplex.mk (unitMulPairing 5 1)
    (twoPlaceResMap (5 ^ 1) 1 1) (twoPlaceResMap (5 ^ 1) 1 2) (twoPlaceResMap (5 ^ 1) 1 (-1))
    (twoPlaceResMap (5 ^ 1) 1 1) (twoPlaceResMap (5 ^ 1) 2 (-1)) (twoPlaceResMap (5 ^ 1) 1 (-1))
    0 0

/-- Exactness and vanishing-`Sha` Lagrangian properties of `modFiveCleanComplex`. -/
theorem isExact_modFiveClean :
    IsExactPoitouDuality modFiveCleanComplex ∧ sha1 modFiveCleanComplex = ⊥ ∧
      sha2 modFiveCleanComplex = ⊥ ∧ Nat.card (∀ _ : ↥twoPrimesRat, ZMod (5 ^ 1)) = 25 := by
  have hinj1 := twoPlaceResMap_injective (5 ^ 1) 2
  have hinj2 := twoPlaceResMap_injective (5 ^ 1) (-1)
  have hw0 := exact_weighted_twoPrimes 5 1 0 (by decide) 1 1 (-1) (by ring) (by ring)
  have hw1 := exact_weighted_twoPrimes 5 1 1 (by decide) 2 2 (-1) (by ring) (by ring)
  have hw2 := exact_weighted_twoPrimes 5 1 2 (by decide) (-1) 1 1 (by ring) (by ring)
  have hcardLoc : Nat.card (∀ _ : ↥twoPrimesRat, ZMod (5 ^ 1)) = 25 := by
    rw [Nat.card_pi, prod_twoPrimes, Nat.card_zmod]
    rfl
  exact ⟨⟨isPerfect_unitMul 5 1,
      ⟨twoPlaceResMap_injective (5 ^ 1) 1, hw0.1, fun φ ↦ ⟨fun _ ↦ hw0.2 φ, fun _ ↦ rfl⟩⟩,
      ⟨fun a ↦ ⟨fun ha ↦ ⟨0, hinj1 ((map_zero modFiveCleanComplex.res1).trans ha.symm)⟩,
        fun ⟨_, h⟩ ↦ h ▸ map_zero modFiveCleanComplex.res1⟩, hw1.1,
        fun φ ↦ ⟨fun _ ↦ hw1.2 φ, fun _ ↦ rfl⟩⟩,
      ⟨fun a ↦ ⟨fun ha ↦ ⟨0, hinj2 ((map_zero modFiveCleanComplex.res2).trans ha.symm)⟩,
        fun ⟨_, h⟩ ↦ h ▸ map_zero modFiveCleanComplex.res2⟩, hw2.1, hw2.2⟩⟩,
    LinearMap.ker_eq_bot.mpr hinj1, LinearMap.ker_eq_bot.mpr hinj2, hcardLoc⟩

/-- Ground evaluations exercising pairings, restrictions, and cokernel of `modFiveCleanComplex`. -/
theorem modFiveClean_fields_and_coker :
    modFiveCleanComplex.pairing.cup0 placeThreeRat 2 3 = 1 ∧
      modFiveCleanComplex.pairing.cup2 placeFiveRat 3 2 = 1 ∧
      modFiveCleanComplex.res1 1 placeFiveRat = 2 ∧
      Nat.card ((∀ _ : ↥twoPrimesRat, ZMod (5 ^ 1)) ⧸ LinearMap.range modFiveCleanComplex.res2) =
        5 := by
  have hcoker := (surjective_res2_iff_subsingleton isExact_modFiveClean.1).2
  rw [Nat.card_zmod] at hcoker
  exact ⟨by decide, by decide, by simp [modFiveCleanComplex], hcoker⟩

/-- Ground evaluations exercising `res0`, `res2`, `resDual0`, and `resDual2`. -/
theorem modFiveClean_all_restrictions :
    modFiveCleanComplex.res0 1 placeThreeRat = 1 ∧ modFiveCleanComplex.res2 1 placeFiveRat = 4 ∧
      modFiveCleanComplex.resDual0 1 placeFiveRat = 1 ∧
      modFiveCleanComplex.resDual2 1 placeFiveRat = 4 := by
  have h2 : modFiveCleanComplex.res2 1 placeFiveRat = 4 := by
    change twoPlaceResMap (5 ^ 1) 1 (-1) 1 placeFiveRat = 4
    rw [twoPlaceResMap_five]
    decide
  exact ⟨by simp [modFiveCleanComplex], h2, by simp [modFiveCleanComplex], h2⟩

/-- Degree-indexed global cohomology family `ZMod m` in degree `0` and `ZMod m × K` in `k + 1`. -/
def SplitShaGlob (m : ℕ) (K : Type) (k : ℕ) : Type := Nat.casesOn k (ZMod m) fun _ ↦ ZMod m × K
/-- Scoped `AddCommGroup` instance on `SplitShaGlob m K k`. -/
scoped instance instAddGroupSplitSha {m : ℕ} {K : Type} [AddCommGroup K] (k : ℕ) :
    AddCommGroup (SplitShaGlob m K k) :=
  Nat.casesOn k (inferInstanceAs (AddCommGroup (ZMod m)))
    fun _ ↦ inferInstanceAs (AddCommGroup (ZMod m × K))
/-- Scoped `Module (ZMod m)` instance on `SplitShaGlob m K k`. -/
scoped instance instModuleSplitSha {m : ℕ} {K : Type} [AddCommGroup K] [Module (ZMod m) K] (k : ℕ) :
    Module (ZMod m) (SplitShaGlob m K k) :=
  Nat.casesOn k (inferInstanceAs (Module (ZMod m) (ZMod m)))
    fun _ ↦ inferInstanceAs (Module (ZMod m) (ZMod m × K))
/-- Scoped `Finite` instance on `SplitShaGlob m K k`. -/
scoped instance instFiniteSplitSha {m : ℕ} [NeZero m] {K : Type} [Finite K] (k : ℕ) :
    Finite (SplitShaGlob m K k) :=
  Nat.casesOn k (inferInstanceAs (Finite (ZMod m))) fun _ ↦ inferInstanceAs (Finite (ZMod m × K))

/-- Parametrized Poitou–Tate nine-term complex over `ℚ` with Shafarevich–Tate kernel `K`. -/
noncomputable def splitShaComplex {l r i : ℕ} [Fact (Nat.Prime l)] (K : Type)
    [AddCommGroup K] [Module (ZMod (l ^ r)) K] [Finite K]
    (eK : Module.Dual (ZMod (l ^ r)) K ≃ₗ[ZMod (l ^ r)] K) :
    PoitouNineComplex ℚ twoPrimesRat l r i (SplitShaGlob (l ^ r) K) (SplitShaGlob (l ^ r) K)
      (fun _ _ ↦ ZMod (l ^ r)) (fun _ _ ↦ ZMod (l ^ r)) :=
  let inrK := LinearMap.inr (ZMod (l ^ r)) (ZMod (l ^ r)) K
  let fstM := LinearMap.fst (ZMod (l ^ r)) (ZMod (l ^ r)) K
  let connMap := inrK ∘ₗ eK.toLinearMap ∘ₗ inrK.dualMap
  { pairing := unitMulPairing l r, res0 := twoPlaceResMap (l ^ r) 1 1
    res1 := twoPlaceResMap (l ^ r) 1 1 ∘ₗ fstM, res2 := twoPlaceResMap (l ^ r) 1 (-1) ∘ₗ fstM
    resDual0 := twoPlaceResMap (l ^ r) 1 1, resDual1 := twoPlaceResMap (l ^ r) 1 (-1) ∘ₗ fstM
    resDual2 := twoPlaceResMap (l ^ r) 1 (-1) ∘ₗ fstM, conn0 := connMap, conn1 := connMap }

private theorem exact_splitShaComplex {l r i : ℕ} [Fact (Nat.Prime l)] (K : Type)
    [AddCommGroup K] [Module (ZMod (l ^ r)) K] [Finite K]
    (eK : Module.Dual (ZMod (l ^ r)) K ≃ₗ[ZMod (l ^ r)] K) :
    let C := splitShaComplex (l := l) (r := r) (i := i) K eK
    IsExactPoitouDuality C ∧ Nat.card (sha1 C) = Nat.card K ∧ Nat.card (sha2 C) = Nat.card K := by
  let C := splitShaComplex (l := l) (r := r) (i := i) K eK
  have hP := isPerfect_unitMul l r
  have hw0 := exact_weighted_twoPrimes l r 0 (by decide) 1 1 (-1) (by ring) (by ring)
  have hw1 := exact_weighted_twoPrimes l r 1 (by decide) 1 1 (-1) (by ring) (by ring)
  have hw2 := exact_weighted_twoPrimes l r 2 (by decide) (-1) 1 1 (by ring) (by ring)
  let inrK := LinearMap.inr (ZMod (l ^ r)) (ZMod (l ^ r)) K
  let inlM := LinearMap.inl (ZMod (l ^ r)) (ZMod (l ^ r)) K
  let fstM := LinearMap.fst (ZMod (l ^ r)) (ZMod (l ^ r)) K
  have hinr_inj := LinearMap.inr_injective (R := ZMod (l ^ r)) (M := ZMod (l ^ r)) (M₂ := K)
  have hker_fst : ∀ c₅ : ZMod (l ^ r),
      LinearMap.ker (twoPlaceResMap (l ^ r) 1 c₅ ∘ₗ fstM) = LinearMap.range inrK := fun c₅ ↦
    Submodule.ext fun ⟨a, t⟩ ↦ ⟨fun hp ↦ by
      have ha : a = 0 := twoPlaceResMap_injective (l ^ r) c₅ (by simpa [fstM] using hp)
      exact ⟨t, by simp [inrK, ha]⟩, fun ⟨s, hs⟩ ↦ by
      have ha : a = 0 := congrArg Prod.fst hs.symm
      change twoPlaceResMap (l ^ r) 1 c₅ a = 0
      rw [ha, map_zero]⟩
  have hker_conn : LinearMap.ker (inrK ∘ₗ eK.toLinearMap ∘ₗ inrK.dualMap) =
      (LinearMap.range inrK).dualAnnihilator := by
    rw [← ker_dualMap_eq_annihilator]
    refine Submodule.ext fun φ ↦ ?_
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine ⟨fun hφ ↦ eK.injective ?_, fun hφ ↦ by simp [hφ]⟩
    have he0 : eK (inrK.dualMap φ) = 0 := hinr_inj (by simpa [inrK] using hφ)
    rw [he0, map_zero]
  have hrange_conn : LinearMap.range (inrK ∘ₗ eK.toLinearMap ∘ₗ inrK.dualMap) =
      LinearMap.range inrK := Submodule.ext fun p ↦ by
    refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨eK (inrK.dualMap φ), rfl⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := ((surjective_dualMap_iff inrK).mpr hinr_inj) (eK.symm t)
    exact ⟨φ, ht ▸ by simp [hφ]⟩
  have hex_c0 : Function.Exact (cores0 C) C.conn0 := by
    have hr := range_coresAt_eq_annihilator hP 0 (by decide) (C := C)
    change LinearMap.range (cores0 C) =
      (LinearMap.ker (twoPlaceResMap (l ^ r) 1 (-1) ∘ₗ fstM)).dualAnnihilator at hr
    rw [hker_fst (-1)] at hr
    exact fun φ ↦ Iff.of_eq (congrArg (φ ∈ ·) (hker_conn.trans hr.symm))
  have hex_c1 : Function.Exact (cores1 C) C.conn1 := by
    have hr := range_coresAt_eq_annihilator hP 1 (by decide) (C := C)
    change LinearMap.range (cores1 C) =
      (LinearMap.ker (twoPlaceResMap (l ^ r) 1 (-1) ∘ₗ fstM)).dualAnnihilator at hr
    rw [hker_fst (-1)] at hr
    exact fun φ ↦ Iff.of_eq (congrArg (φ ∈ ·) (hker_conn.trans hr.symm))
  have hcK := Nat.card_congr (LinearEquiv.ofInjective inrK hinr_inj).symm.toEquiv
  have hcSha : ∀ c₅ : ZMod (l ^ r),
      Nat.card ↥(LinearMap.ker (twoPlaceResMap (l ^ r) 1 c₅ ∘ₗ fstM)) = Nat.card K := fun c₅ ↦ by
    rw [hker_fst c₅, hcK]
  exact ⟨⟨hP,
      ⟨twoPlaceResMap_injective (l ^ r) 1,
        fun x ↦ ⟨fun hx ↦ (hw0.1 x).mp (LinearMap.ext fun a ↦ LinearMap.congr_fun hx (inlM a)),
          fun ⟨a, ha⟩ ↦ ha ▸ LinearMap.ext fun q ↦
            LinearMap.congr_fun (hw0.1.apply_apply_eq_zero a) q.1⟩, hex_c0⟩,
      ⟨fun p ↦ Iff.of_eq (congrArg (p ∈ ·) ((hker_fst 1).trans hrange_conn.symm)),
        fun x ↦ ⟨fun hx ↦ let ⟨a, ha⟩ := (hw1.1 x).mp (LinearMap.ext fun b ↦
            LinearMap.congr_fun hx (inlM b))
          ⟨(a, 0), ha⟩, fun ⟨p, hp⟩ ↦ hp ▸ LinearMap.ext fun q ↦
            LinearMap.congr_fun (hw1.1.apply_apply_eq_zero p.1) q.1⟩, hex_c1⟩,
      ⟨fun p ↦ Iff.of_eq (congrArg (p ∈ ·) ((hker_fst (-1)).trans hrange_conn.symm)),
        fun x ↦ ⟨fun hx ↦ let ⟨a, ha⟩ := (hw2.1 x).mp hx
          ⟨(a, 0), ha⟩, fun ⟨p, hp⟩ ↦ hp ▸ hw2.1.apply_apply_eq_zero p.1⟩, hw2.2⟩⟩,
    hcSha 1, hcSha (-1)⟩

/-- Evaluation isomorphism `Module.Dual (ZMod m) (ZMod m) ≃ₗ[ZMod m] ZMod m` sending `φ ↦ φ 1`. -/
noncomputable def evalAtOneEquiv (m : ℕ) [NeZero m] :
    Module.Dual (ZMod m) (ZMod m) ≃ₗ[ZMod m] ZMod m :=
  let eval1 : Module.Dual (ZMod m) (ZMod m) →ₗ[ZMod m] ZMod m :=
    { toFun := fun φ ↦ φ 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofBijective eval1 <| bijective_zmodDual_of_injective eval1 fun φ ψ h ↦
    LinearMap.ext fun a ↦ by
      change φ 1 = ψ 1 at h
      have ha : a = a • (1 : ZMod m) := by simp
      rw [ha, map_smul, map_smul, h]

/-- Second closed `0`-binder ground Poitou–Tate complex over `ℚ` at `ZMod 3` with `Sha ≃ ZMod 3`. -/
noncomputable def modThreeShaComplex :
    PoitouNineComplex ℚ twoPrimesRat 3 1 2 (SplitShaGlob (3 ^ 1) (ZMod (3 ^ 1)))
      (SplitShaGlob (3 ^ 1) (ZMod (3 ^ 1))) (fun _ _ ↦ ZMod (3 ^ 1)) (fun _ _ ↦ ZMod (3 ^ 1)) :=
  splitShaComplex (l := 3) (r := 1) (i := 2) (ZMod (3 ^ 1)) (evalAtOneEquiv (3 ^ 1))

/-- Explicit `ZMod (3 ^ 1)`-linear equivalence `sha1 modThreeShaComplex ≃ₗ ZMod (3 ^ 1)`. -/
noncomputable def sha1ModThreeEquiv : sha1 modThreeShaComplex ≃ₗ[ZMod (3 ^ 1)] ZMod (3 ^ 1) where
  toFun x := x.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨(0, a), map_zero (twoPlaceResMap (3 ^ 1) 1 1)⟩
  left_inv x := by
    rcases x with ⟨⟨b, a⟩, hx⟩
    have hb3 := congrFun hx placeThreeRat
    change twoPlaceResMap (3 ^ 1) 1 1 b placeThreeRat = 0 at hb3
    rw [twoPlaceResMap_three, one_mul] at hb3
    subst hb3
    rfl
  right_inv _ := rfl

/-- Exactness, `Sha` cardinalities (`3`), and `H^1` product `81` on `modThreeShaComplex`. -/
theorem isExact_modThreeSha :
    IsExactPoitouDuality modThreeShaComplex ∧ Nat.card (sha1 modThreeShaComplex) = 3 ∧
      Nat.card (sha2 modThreeShaComplex) = 3 ∧
      Nat.card (SplitShaGlob (3 ^ 1) (ZMod (3 ^ 1)) 1) *
        Nat.card (SplitShaGlob (3 ^ 1) (ZMod (3 ^ 1)) 1) = 81 := by
  have hBase := exact_splitShaComplex (l := 3) (r := 1) (i := 2)
    (ZMod (3 ^ 1)) (evalAtOneEquiv (3 ^ 1))
  have hc3 : Nat.card (ZMod (3 ^ 1)) = 3 := Nat.card_zmod (3 ^ 1)
  have hcProd : Nat.card (SplitShaGlob (3 ^ 1) (ZMod (3 ^ 1)) 1) = 9 := by
    change Nat.card (ZMod (3 ^ 1) × ZMod (3 ^ 1)) = 9
    rw [Nat.card_prod, hc3]
  refine ⟨hBase.1, (Nat.card_congr sha1ModThreeEquiv.toEquiv).trans hc3, hBase.2.2.trans hc3, ?_⟩
  rw [hcProd]

/-- Ground evaluations exercising `cup1`, `resDual1`, `conn0`, and `conn1` at `ZMod 3`. -/
theorem modThreeSha_fields_nonzero :
    modThreeShaComplex.pairing.cup1 placeThreeRat 2 2 = 1 ∧
      modThreeShaComplex.resDual1 (1, 0) placeFiveRat = 2 ∧
      modThreeShaComplex.conn0 (LinearMap.snd (ZMod (3 ^ 1)) (ZMod (3 ^ 1)) (ZMod (3 ^ 1))) =
        (0, 1) ∧
      modThreeShaComplex.conn1 (LinearMap.snd (ZMod (3 ^ 1)) (ZMod (3 ^ 1)) (ZMod (3 ^ 1))) =
        (0, 1) := by
  refine ⟨by decide, ?_, rfl, rfl⟩
  change twoPlaceResMap (3 ^ 1) 1 (-1) 1 placeFiveRat = 2
  rw [twoPlaceResMap_five]
  decide

/-- Third closed `0`-binder ground Poitou–Tate complex at prime power `ZMod 9` (`l = 3, r = 2`). -/
noncomputable def modNinePrimePowComplex :
    PoitouNineComplex ℚ twoPrimesRat 3 2 3 (SplitShaGlob (3 ^ 2) (ZMod (3 ^ 2)))
      (SplitShaGlob (3 ^ 2) (ZMod (3 ^ 2))) (fun _ _ ↦ ZMod (3 ^ 2)) (fun _ _ ↦ ZMod (3 ^ 2)) :=
  splitShaComplex (l := 3) (r := 2) (i := 3) (ZMod (3 ^ 2)) (evalAtOneEquiv (3 ^ 2))

/-- Exactness and prime-power `Sha` cardinalities (`9`) of `modNinePrimePowComplex`. -/
theorem isExact_modNinePrimePow :
    IsExactPoitouDuality modNinePrimePowComplex ∧ Nat.card (sha1 modNinePrimePowComplex) = 9 ∧
      Nat.card (sha2 modNinePrimePowComplex) = 9 ∧
      Nat.card (SplitShaGlob (3 ^ 2) (ZMod (3 ^ 2)) 1) = 81 := by
  have hBase := exact_splitShaComplex (l := 3) (r := 2) (i := 3)
    (ZMod (3 ^ 2)) (evalAtOneEquiv (3 ^ 2))
  have hc9 : Nat.card (ZMod (3 ^ 2)) = 9 := Nat.card_zmod (3 ^ 2)
  have hc1 : Nat.card (SplitShaGlob (3 ^ 2) (ZMod (3 ^ 2)) 1) = 81 := by
    change Nat.card (ZMod (3 ^ 2) × ZMod (3 ^ 2)) = 81
    rw [Nat.card_prod, hc9]
  exact ⟨hBase.1, hBase.2.1.trans hc9, hBase.2.2.trans hc9, hc1⟩

/-- Degenerate bilinear pairing `(p, q) ↦ p.1 * q.1` on `ZMod 3 × ZMod 3` with nonzero radical. -/
def fstProjPairing : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] (ZMod 3 × ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  LinearMap.compl₂ (LinearMap.mul (ZMod 3) (ZMod 3) ∘ₗ LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3))
    (LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3))
/-- `fstProjPairing` evaluates to `1` on `(1, 0)` and `(1, 0)` (hence `fstProjPairing ≠ 0`). -/
@[scoped simp] theorem fstProjPairing_one_zero : fstProjPairing (1, 0) (1, 0) = 1 := rfl

/-- Closed `0`-binder complex over `S = ∅` whose degree-`2` corestriction fails surjectivity. -/
def emptyLocusComplex :
    PoitouNineComplex ℚ (∅ : Finset (HeightOneSpectrum (RingOfIntegers ℚ))) 3 1 2
      (fun _ ↦ ZMod (3 ^ 1)) (fun _ ↦ ZMod (3 ^ 1))
      (fun _ _ ↦ ZMod (3 ^ 1)) (fun _ _ ↦ ZMod (3 ^ 1)) :=
  PoitouNineComplex.mk
    ⟨fun v ↦ False.elim (Finset.notMem_empty v.1 v.2),
      fun v ↦ False.elim (Finset.notMem_empty v.1 v.2),
      fun v ↦ False.elim (Finset.notMem_empty v.1 v.2)⟩ 0 0 0 0 0 0 0 0

/-- Degreewise exactness on `modFiveCleanComplex` and Poitou duality on `modThreeShaComplex`. -/
theorem exact_parts_modFive_and_modThree :
    IsExactDegreeZero modFiveCleanComplex ∧ IsExactDegreeOne modFiveCleanComplex ∧
      IsExactDegreeTwo modFiveCleanComplex ∧ IsExactPoitouDuality modThreeShaComplex :=
  ⟨isExact_modFiveClean.1.2.1, isExact_modFiveClean.1.2.2.1, isExact_modFiveClean.1.2.2.2,
    isExact_modThreeSha.1⟩

/-- Bijectivity of the four canonical Poitou–Tate `LinearEquiv`s on `modThreeShaComplex`. -/
theorem bijective_duality_equivs_modThree :
    Function.Bijective (quotDualAnnihilatorEquiv (m := 3 ^ 1)
      (⊥ : Submodule (ZMod (3 ^ 1)) (ZMod (3 ^ 1)))) ∧
      Function.Bijective (sha2EquivDualSha1 isExact_modThreeSha.1) ∧
      Function.Bijective (sha1EquivDualSha2 isExact_modThreeSha.1) ∧
      Function.Bijective (cokerRes2EquivDualH0 isExact_modThreeSha.1) :=
  ⟨(quotDualAnnihilatorEquiv _).bijective, (sha2EquivDualSha1 _).bijective,
    (sha1EquivDualSha2 _).bijective, (cokerRes2EquivDualH0 _).bijective⟩

/-- Bijectivity of `evalAtOneEquiv` and `sha1ModThreeEquiv` plus ground `resAt` and `(3)`. -/
theorem bijective_ground_equivs_and_resAt :
    Function.Bijective (evalAtOneEquiv 5) ∧ Function.Bijective sha1ModThreeEquiv ∧
      resAt modFiveCleanComplex 1 (by decide) 1 placeFiveRat = 2 ∧
      (ratPrimeSpectrum 3 Nat.prime_three).asIdeal.IsMaximal :=
  ⟨(evalAtOneEquiv 5).bijective, sha1ModThreeEquiv.bijective,
    modFiveClean_fields_and_coker.2.2.1, (ratPrimeSpectrum 3 Nat.prime_three).isMaximal⟩

/-- Surjectivity of `cores0`, `cores1`, `cores2` and full left annihilator of `⊥` on `C_5`. -/
theorem surjective_cores_and_orthogonal_bot :
    Function.Surjective (cores0 modFiveCleanComplex) ∧
      Function.Surjective (cores1 modFiveCleanComplex) ∧
      Function.Surjective (cores2 modFiveCleanComplex) ∧
      orthogonalLeft1 modFiveCleanComplex.pairing ⊥ = ⊤ :=
  ⟨fun φ ↦ (isExact_modFiveClean.1.2.1.2.2 φ).mp rfl,
    fun φ ↦ (isExact_modFiveClean.1.2.2.1.2.2 φ).mp rfl,
    isExact_modFiveClean.1.2.2.2.2.2,
    by
      ext x
      simp [orthogonalLeft1]⟩

/-- Full right annihilator of `⊥`, ground `splitShaComplex` restriction, and `∅` reciprocity. -/
theorem orthogonalRight1_and_ground_complexes :
    orthogonalRight1 modFiveCleanComplex.pairing ⊥ = ⊤ ∧
      (splitShaComplex (l := 3) (r := 1) (i := 2) (ZMod (3 ^ 1))
        (evalAtOneEquiv (3 ^ 1))).res0 (1 : ZMod (3 ^ 1)) placeThreeRat = 1 ∧
      IsGlobalReciprocity emptyLocusComplex :=
  ⟨by
      ext y
      simp [orthogonalRight1],
    (twoPlaceResMap_three (3 ^ 1) 1 1 1).trans (one_mul 1),
    fun _ _ _ _ ↦ by simp only [sumLocalCupAt_apply, Finset.univ_eq_empty, Finset.sum_empty]⟩

/-- Sharpness 1: `Sha ≠ ⊥` breaks `H^1` Lagrangian card, and `H'^0 ≠ 0` blocks `res2`. -/
theorem sharpness_sha_and_res2 :
    Nat.card (SplitShaGlob (3 ^ 1) (ZMod (3 ^ 1)) 1) *
        Nat.card (SplitShaGlob (3 ^ 1) (ZMod (3 ^ 1)) 1) ≠
        Nat.card (∀ _ : ↥twoPrimesRat, ZMod (3 ^ 1)) ∧
      ¬ Function.Surjective modFiveCleanComplex.res2 ∧
      ¬ Function.Surjective modThreeShaComplex.res2 := by
  have hcLoc3 : Nat.card (∀ _ : ↥twoPrimesRat, ZMod (3 ^ 1)) = 9 := by
    rw [Nat.card_pi, prod_twoPrimes, Nat.card_zmod]
    rfl
  refine ⟨?_, fun h5 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [isExact_modThreeSha.2.2.2, hcLoc3]
    decide
  · have hs := (surjective_res2_iff_subsingleton isExact_modFiveClean.1).1.mp h5
    exact absurd (@Subsingleton.elim (ZMod (5 ^ 1)) hs 1 0 : (1 : ZMod 5) = 0) (by decide)
  · have hs := (surjective_res2_iff_subsingleton isExact_modThreeSha.1).1.mp h3
    unfold SplitShaGlob at hs
    exact absurd (@Subsingleton.elim (ZMod (3 ^ 1)) hs 1 0 : (1 : ZMod 3) = 0) (by decide)

/-- Sharpness 2: failure at `l = 2`, over `ℤ`, and for degenerate `fstProjPairing`. -/
theorem sharpness_prime_and_pairing :
    ¬ IsAdmissibleTwist 2 1 2 ∧ ¬ IsUnit (2 : ZMod (2 ^ 1)) ∧
      ¬ Module.IsReflexive ℤ (ZMod 3) ∧ ¬ fstProjPairing.IsPerfPair := by
  refine ⟨fun ⟨hl, _, _, _⟩ ↦ by omega, by decide, fun _ ↦ ?_, fun hPerf ↦ ?_⟩
  · have hinj := (Module.bijective_dual_eval ℤ (ZMod 3)).injective
    have heq : Module.Dual.eval ℤ (ZMod 3) (1 : ZMod 3) =
        Module.Dual.eval ℤ (ZMod 3) (0 : ZMod 3) := LinearMap.ext fun φ ↦ by
      have h3 : (3 : ℤ) * φ 1 = 0 := by
        calc
          (3 : ℤ) * φ 1 = φ ((3 : ℤ) • (1 : ZMod 3)) := (φ.map_smul _ _).symm
          _ = φ 0 := congrArg φ (by decide)
          _ = 0 := map_zero φ
      have hφ1 : φ 1 = 0 := by omega
      simpa using hφ1
    exact one_ne_zero (hinj heq)
  · have heq : fstProjPairing (0, 1) = fstProjPairing (0, 0) :=
      LinearMap.ext fun _ ↦ fstProjPairing_one_zero ▸ rfl
    exact one_ne_zero (congrArg Prod.snd (hPerf.bijective_left.injective heq))

/-- Sharpness counterexample 3: negative witnesses for the Poitou–Tate custom `Prop` predicates. -/
theorem sharpness_predicates :
    ¬ IsPerfectTatePairing
        ({ cup0 := fun _ ↦ 0, cup1 := fun _ ↦ 0, cup2 := fun _ ↦ 0 } :
          LocalTatePairing ℚ twoPrimesRat 3 1
            (fun _ _ ↦ ZMod (3 ^ 1)) (fun _ _ ↦ ZMod (3 ^ 1))) ∧
      ¬ IsGlobalReciprocity
        (PoitouNineComplex.mk (unitMulPairing 5 1)
          (twoPlaceResMap (5 ^ 1) 1 1) (twoPlaceResMap (5 ^ 1) 1 2)
          (twoPlaceResMap (5 ^ 1) 1 (-1)) (twoPlaceResMap (5 ^ 1) 1 1)
          (twoPlaceResMap (5 ^ 1) 2 (-1)) (twoPlaceResMap (5 ^ 1) 1 1) 0 0 :
          PoitouNineComplex ℚ twoPrimesRat 5 1 2 (fun _ ↦ ZMod (5 ^ 1)) (fun _ ↦ ZMod (5 ^ 1))
            (fun _ _ ↦ ZMod (5 ^ 1)) (fun _ _ ↦ ZMod (5 ^ 1))) ∧
      ¬ IsLagrangianPair modFiveCleanComplex.pairing ⊥ ⊥ ∧
      ¬ IsExactDegreeTwo emptyLocusComplex := by
  refine ⟨fun hP ↦ ?_, fun hRec ↦ ?_, fun hLag ↦ ?_, fun ⟨_, _, hsurj⟩ ↦ ?_⟩
  · have hinj := (hP 0 (by decide) placeThreeRat).bijective_left.injective
    exact absurd (hinj rfl : (1 : ZMod 3) = 0) (by decide)
  · have h0 := hRec 0 (by decide) 1 1
    rw [sumLocalCupAt_apply, sum_twoPrimes] at h0
    change twoPlaceResMap (5 ^ 1) 1 1 1 placeThreeRat *
        twoPlaceResMap (5 ^ 1) 1 1 1 placeThreeRat +
      twoPlaceResMap (5 ^ 1) 1 1 1 placeFiveRat *
        twoPlaceResMap (5 ^ 1) 1 1 1 placeFiveRat = 0 at h0
    rw [twoPlaceResMap_three, twoPlaceResMap_five] at h0
    have h5 : (1 + 1 : ZMod 5) = 0 := by simpa using h0
    exact absurd h5 (by decide)
  · have hmul := natCard_mul_of_lagrangian isExact_modFiveClean.1.1 hLag
    have hcBot : Nat.card (⊥ : Submodule (ZMod (5 ^ 1)) (∀ _ : ↥twoPrimesRat, ZMod (5 ^ 1))) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩
    rw [hcBot, mul_one, isExact_modFiveClean.2.2.2] at hmul
    omega
  · obtain ⟨_, hx⟩ := hsurj LinearMap.id
    have h1 := LinearMap.congr_fun hx 1
    simp only [emptyLocusComplex, cores2, coresAt_apply, Finset.univ_eq_empty,
      Finset.sum_empty] at h1
    exact absurd (h1 : (0 : ZMod 3) = 1) (by decide)

end AlgebraicGeometry.EtaleCohomology.PoitouDualityExact
