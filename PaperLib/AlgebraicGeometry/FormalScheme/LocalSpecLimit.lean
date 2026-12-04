/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Morphisms from Spectra of Adically Complete Local Rings

Let `A` be a local ring, let `𝔞 : Ideal A` be a proper ideal (`𝔞 ≠ ⊤`), and assume that `A` is
`𝔞`-adically complete and separated (`IsAdicComplete 𝔞 A`). For any scheme `S`, morphism
`f : Spec A ⟶ S`, and `S`-scheme `p : X ⟶ S`, restriction along the closed immersions
`ι_n : Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ Spec A` induces a bijection between `S`-morphisms
`Spec A ⟶ X` and compatible systems `(g_n : Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ X)_{n ≥ 0}` of
`S`-morphisms (`g_n ≫ p = ι_n ≫ f` and `t_n ≫ g_{n+1} = g_n`). No Noetherian or finite-ideal-type
assumption is required. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.FormalScheme.adicThickeningIncl`: the closed immersion
  `Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ Spec A`.
* `PaperLib.AlgebraicGeometry.FormalScheme.adicThickeningTransition`: the transition morphism
  `Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ Spec (A ⧸ 𝔞 ^ (n + 2))`.
* `PaperLib.AlgebraicGeometry.FormalScheme.AdicCompatibleSystem`: the subtype of compatible
  systems of `S`-morphisms `Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ X`.
* `PaperLib.AlgebraicGeometry.FormalScheme.homSpecToAdicCompatibleSystem`: the canonical
  restriction map from `{ g : Spec A ⟶ X // g ≫ p = f }` to `AdicCompatibleSystem 𝔞 f p`.
* `PaperLib.AlgebraicGeometry.FormalScheme.homSpecEquivAdicCompatibleSystem`: the canonical
  bijection `{ g : Spec A ⟶ X // g ≫ p = f } ≃ AdicCompatibleSystem 𝔞 f p`.
* `PaperLib.AlgebraicGeometry.FormalScheme.homSpecEquivAdicCompatibleSystemPowerSeries`:
  specialization of `homSpecEquivAdicCompatibleSystem` to `k⟦T⟧` over a field `k` and the ideal
  `(T)`.
* `PaperLib.AlgebraicGeometry.FormalScheme.homSpecEquivAdicCompatibleSystemPowerSeriesRat`:
  specialization of `homSpecEquivAdicCompatibleSystemPowerSeries` to `ℚ⟦T⟧`.

## Main results

Inside `PaperLib.AlgebraicGeometry.FormalScheme`:

* `adicThickeningTransition_comp_ι`: compatibility of transition morphisms with
  `adicThickeningIncl`.
* `adicThickeningTransition_comp_val`: transition compatibility for elements of
  `AdicCompatibleSystem`.
* `homSpecToAdicCompatibleSystem_apply`, `homSpecEquivAdicCompatibleSystem_apply`,
  `homSpecToAdicCompatibleSystem_homSpecEquivAdicCompatibleSystem_symm`,
  `homSpecEquivAdicCompatibleSystem_symm_homSpecToAdicCompatibleSystem`,
  `homSpecEquivAdicCompatibleSystem_symm_apply`: forward and inverse characterization lemmas for
  `homSpecEquivAdicCompatibleSystem`.
* `bijOn_homSpec_adicCompatibleSystem`: set-level `Set.BijOn` characterization of the
  inverse-limit bijection.
* `homSpecEquivAdicCompatibleSystemPowerSeries_apply`,
  `homSpecToAdicCompatibleSystem_powerSeries_symm`,
  `homSpecEquivAdicCompatibleSystemPowerSeries_symm_toSystem`,
  `homSpecEquivAdicCompatibleSystemPowerSeries_symm_apply`: characterization lemmas for `k⟦T⟧`
  (together with the corresponding `PowerSeriesRat` specializations for `ℚ⟦T⟧`).

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. I,
  §10, ISBN 978-3-540-05113-8.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §8,
  doi:10.1017/cbo9781139171762, ISBN 9781139171762.

## Tags

formal scheme, adic completion, local ring, inverse limit
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory

universe u

namespace PaperLib.AlgebraicGeometry.FormalScheme

section Definitions

variable {A : Type u} [CommRing A] (𝔞 : Ideal A)

/-- The canonical closed immersion `Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ Spec A` induced by the quotient
homomorphism `A →+* A ⧸ 𝔞 ^ (n + 1)`. -/
@[expose]
noncomputable def adicThickeningIncl (n : ℕ) :
    Spec (CommRingCat.of (A ⧸ 𝔞 ^ (n + 1))) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔞 ^ (n + 1))))

/-- Definitional unfolding of `adicThickeningIncl`. -/
theorem adicThickeningIncl_def (n : ℕ) :
    adicThickeningIncl 𝔞 n = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔞 ^ (n + 1)))) := rfl

/-- The canonical transition morphism `Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ Spec (A ⧸ 𝔞 ^ (n + 2))` induced
by `A ⧸ 𝔞 ^ (n + 2) →+* A ⧸ 𝔞 ^ (n + 1)`. -/
@[expose]
noncomputable def adicThickeningTransition (n : ℕ) :
    Spec (CommRingCat.of (A ⧸ 𝔞 ^ (n + 1))) ⟶ Spec (CommRingCat.of (A ⧸ 𝔞 ^ (n + 2))) :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))))

/-- Definitional unfolding of `adicThickeningTransition`. -/
theorem adicThickeningTransition_def (n : ℕ) :
    adicThickeningTransition 𝔞 n =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))) := rfl

/-- The transition morphism `adicThickeningTransition 𝔞 n` commutes with the closed immersions
`adicThickeningIncl 𝔞`. -/
@[reassoc (attr := simp), grind =]
theorem adicThickeningTransition_comp_ι (n : ℕ) :
    adicThickeningTransition 𝔞 n ≫ adicThickeningIncl 𝔞 (n + 1) = adicThickeningIncl 𝔞 n := by
  rw [adicThickeningTransition_def, adicThickeningIncl_def, adicThickeningIncl_def, ← Spec.map_comp]
  rfl

/-- Compatible systems of `S`-morphisms `(g_n : Spec (A ⧸ 𝔞 ^ (n + 1)) ⟶ X)_{n ≥ 0}` over
`f : Spec A ⟶ S` along `p : X ⟶ S`. -/
@[expose]
def AdicCompatibleSystem {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S) : Type u :=
  { g : ∀ n : ℕ, Spec (CommRingCat.of (A ⧸ 𝔞 ^ (n + 1))) ⟶ X //
      (∀ n : ℕ, g n ≫ p = adicThickeningIncl 𝔞 n ≫ f) ∧
      (∀ n : ℕ, adicThickeningTransition 𝔞 n ≫ g (n + 1) = g n) }

/-- Definitional unfolding of `AdicCompatibleSystem`. -/
theorem adicCompatibleSystem_def {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S) :
    AdicCompatibleSystem 𝔞 f p =
      { g : ∀ n : ℕ, Spec (CommRingCat.of (A ⧸ 𝔞 ^ (n + 1))) ⟶ X //
          (∀ n : ℕ, g n ≫ p = adicThickeningIncl 𝔞 n ≫ f) ∧
          (∀ n : ℕ, adicThickeningTransition 𝔞 n ≫ g (n + 1) = g n) } := rfl

/-- Transition compatibility for an element of `AdicCompatibleSystem 𝔞 f p`: composing the
`(n + 1)`-st morphism with `adicThickeningTransition 𝔞 n` recovers the `n`-th morphism. -/
@[reassoc (attr := simp), grind =]
theorem adicThickeningTransition_comp_val {S X : Scheme.{u}}
    {f : Spec (CommRingCat.of A) ⟶ S} {p : X ⟶ S}
    (g : AdicCompatibleSystem 𝔞 f p) (n : ℕ) :
    adicThickeningTransition 𝔞 n ≫ g.1 (n + 1) = g.1 n :=
  g.2.2 n

/-- The canonical restriction map sending an `S`-morphism `h : Spec A ⟶ X` to its compatible
system `(adicThickeningIncl 𝔞 n ≫ h)_{n ≥ 0}`. -/
@[expose]
noncomputable def homSpecToAdicCompatibleSystem {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S) :
    { h : Spec (CommRingCat.of A) ⟶ X // h ≫ p = f } → AdicCompatibleSystem 𝔞 f p :=
  fun h ↦
    ⟨fun n ↦ adicThickeningIncl 𝔞 n ≫ h.1,
      fun n ↦ by rw [Category.assoc, h.2],
      fun n ↦ by rw [adicThickeningTransition_comp_ι_assoc]⟩

/-- Definitional unfolding of `homSpecToAdicCompatibleSystem`. -/
theorem homSpecToAdicCompatibleSystem_def {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of A) ⟶ X // h ≫ p = f }) :
    (homSpecToAdicCompatibleSystem 𝔞 f p h).1 = fun n ↦ adicThickeningIncl 𝔞 n ≫ h.1 := rfl

/-- The `n`-th component of `homSpecToAdicCompatibleSystem 𝔞 f p h` is
`adicThickeningIncl 𝔞 n ≫ h.1`. -/
@[simp, grind =]
theorem homSpecToAdicCompatibleSystem_apply {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of A) ⟶ X // h ≫ p = f }) (n : ℕ) :
    (homSpecToAdicCompatibleSystem 𝔞 f p h).1 n = adicThickeningIncl 𝔞 n ≫ h.1 := rfl

end Definitions

section LocalCompleteLimit

private lemma isLocalRing_quotient_pow {A : Type u} [CommRing A] [IsLocalRing A]
    {𝔞 : Ideal A} (h𝔞 : 𝔞 ≠ ⊤) (n : ℕ) : IsLocalRing (A ⧸ 𝔞 ^ (n + 1)) :=
  have : Nontrivial (A ⧸ 𝔞 ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr <|
      ne_top_of_le_ne_top h𝔞 (Ideal.pow_le_self (Nat.succ_ne_zero n))
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (𝔞 ^ (n + 1))) Ideal.Quotient.mk_surjective

private noncomputable def affineCoverSpecChart (T : Scheme.{u}) (x : T) :
    Spec Γ(T.affineCover.X (T.affineCover.idx x), ⊤) ⟶ T :=
  (T.affineCover.X (T.affineCover.idx x)).isoSpec.inv ≫
    T.affineCover.f (T.affineCover.idx x)

private lemma isOpenImmersion_affineCoverSpecChart (T : Scheme.{u}) (x : T) :
    IsOpenImmersion (affineCoverSpecChart T x) := by
  dsimp only [affineCoverSpecChart]
  have : IsAffine (T.affineCover.X (T.affineCover.idx x)) := inferInstance
  infer_instance

private lemma mem_range_affineCoverSpecChart (T : Scheme.{u}) (x : T) :
    x ∈ Set.range (affineCoverSpecChart T x).base := by
  obtain ⟨w, hw⟩ := T.affineCover.covers x
  refine ⟨(T.affineCover.X (T.affineCover.idx x)).isoSpec.hom.base w, ?_⟩
  change ((T.affineCover.X (T.affineCover.idx x)).isoSpec.hom ≫
    (T.affineCover.X (T.affineCover.idx x)).isoSpec.inv ≫
    T.affineCover.f (T.affineCover.idx x)).base w = x
  rw [Iso.hom_inv_id_assoc]
  exact hw

private lemma range_subset_of_closedPoint_mem {R : Type u} [CommRing R] [IsLocalRing R]
    {T : Scheme.{u}} {B : CommRingCat.{u}} (fIdx : Spec B ⟶ T) [IsOpenImmersion fIdx]
    (u : Spec (CommRingCat.of R) ⟶ T)
    (hu : u.base (IsLocalRing.closedPoint R) ∈ Set.range fIdx.base) :
    Set.range u.base ⊆ Set.range fIdx.base := by
  let U : T.Opens := ⟨Set.range fIdx.base, IsOpenImmersion.isOpen_range fIdx⟩
  have hpre : u ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem u hu
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) := trivial
  rw [← hpre] at hz
  exact hz

private theorem specHom_eq_of_adicThickeningIncl_comp_eq {A : Type u} [CommRing A]
    (𝔞 : Ideal A) [IsHausdorff 𝔞 A] {B : CommRingCat.{u}}
    (u v : Spec (CommRingCat.of A) ⟶ Spec B)
    (huv : ∀ n : ℕ, adicThickeningIncl 𝔞 n ≫ u = adicThickeningIncl 𝔞 n ≫ v) : u = v := by
  let φu : B →+* A := (Spec.preimage u).hom
  let φv : B →+* A := (Spec.preimage v).hom
  have hφ_fun : (φu : B → A) = φv := by
    refine IsHausdorff.StrictMono.funext' 𝔞 Order.succ_strictMono fun n b ↦ ?_
    have hn : Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (𝔞 ^ (n + 1))).comp φu)) =
        Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (𝔞 ^ (n + 1))).comp φv)) := by
      have h1 : CommRingCat.ofHom ((Ideal.Quotient.mk (𝔞 ^ (n + 1))).comp φu) =
          Spec.preimage u ≫ CommRingCat.ofHom (Ideal.Quotient.mk (𝔞 ^ (n + 1))) := rfl
      have h2 : CommRingCat.ofHom ((Ideal.Quotient.mk (𝔞 ^ (n + 1))).comp φv) =
          Spec.preimage v ≫ CommRingCat.ofHom (Ideal.Quotient.mk (𝔞 ^ (n + 1))) := rfl
      rw [h1, h2, Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
      exact huv n
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hn)) b
  have hpreEq : Spec.preimage u = Spec.preimage v :=
    CommRingCat.hom_ext (DFunLike.coe_injective hφ_fun)
  rw [← Spec.map_preimage u, ← Spec.map_preimage v, hpreEq]

private theorem hom_eq_of_adicThickeningIncl_comp_eq {A : Type u} [CommRing A] [IsLocalRing A]
    (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊤) [IsHausdorff 𝔞 A] {T : Scheme.{u}}
    (u v : Spec (CommRingCat.of A) ⟶ T)
    (huv : ∀ n : ℕ, adicThickeningIncl 𝔞 n ≫ u = adicThickeningIncl 𝔞 n ≫ v) : u = v := by
  -- Step 1: Identify the images of the closed point of `Spec A` under `u` and `v`.
  have : IsLocalRing (A ⧸ 𝔞 ^ (0 + 1)) := isLocalRing_quotient_pow h𝔞 0
  have : IsLocalHom (Ideal.Quotient.mk (𝔞 ^ (0 + 1))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hι0 : (adicThickeningIncl 𝔞 0).base (IsLocalRing.closedPoint (A ⧸ 𝔞 ^ (0 + 1))) =
      IsLocalRing.closedPoint A := by
    rw [adicThickeningIncl_def]
    exact AlgebraicGeometry.Spec_closedPoint
  have hy_eq : u.base (IsLocalRing.closedPoint A) = v.base (IsLocalRing.closedPoint A) := by
    rw [← hι0]
    change (adicThickeningIncl 𝔞 0 ≫ u).base (IsLocalRing.closedPoint (A ⧸ 𝔞 ^ (0 + 1))) =
      (adicThickeningIncl 𝔞 0 ≫ v).base (IsLocalRing.closedPoint (A ⧸ 𝔞 ^ (0 + 1)))
    rw [huv 0]
  -- Step 2: Factor both `u` and `v` through an affine open chart around `u(𝔪_A)`.
  let fIdx := affineCoverSpecChart T (u.base (IsLocalRing.closedPoint A))
  have : IsOpenImmersion fIdx := isOpenImmersion_affineCoverSpecChart T _
  have hx : u.base (IsLocalRing.closedPoint A) ∈ Set.range fIdx.base :=
    mem_range_affineCoverSpecChart T _
  have hRangeU : Set.range u.base ⊆ Set.range fIdx.base :=
    range_subset_of_closedPoint_mem fIdx u hx
  have hRangeV : Set.range v.base ⊆ Set.range fIdx.base :=
    range_subset_of_closedPoint_mem fIdx v (hy_eq ▸ hx)
  -- Step 3: Compare the affine lifts via `𝔞`-adic separatedness (`IsHausdorff`).
  let u' := IsOpenImmersion.lift fIdx u hRangeU
  let v' := IsOpenImmersion.lift fIdx v hRangeV
  have hlift : u' = v' :=
    specHom_eq_of_adicThickeningIncl_comp_eq 𝔞 u' v' fun n ↦ by
      rw [← cancel_mono fIdx, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
        IsOpenImmersion.lift_fac, huv n]
  rw [← IsOpenImmersion.lift_fac fIdx u hRangeU, ← IsOpenImmersion.lift_fac fIdx v hRangeV]
  exact congrArg (· ≫ fIdx) hlift

private lemma exists_lift_of_compatible_affine {A : Type u} [CommRing A]
    (𝔞 : Ideal A) [IsAdicComplete 𝔞 A]
    {X : Scheme.{u}} {B : CommRingCat.{u}} (fIdx : Spec B ⟶ X) [IsOpenImmersion fIdx]
    (g : ∀ n : ℕ, Spec (CommRingCat.of (A ⧸ 𝔞 ^ (n + 1))) ⟶ X)
    (hgt : ∀ n : ℕ, adicThickeningTransition 𝔞 n ≫ g (n + 1) = g n)
    (hRange : ∀ n : ℕ, Set.range (g n).base ⊆ Set.range fIdx.base) :
    ∃ h : Spec (CommRingCat.of A) ⟶ X, ∀ n : ℕ, adicThickeningIncl 𝔞 n ≫ h = g n := by
  let g' : ∀ n : ℕ, Spec (CommRingCat.of (A ⧸ 𝔞 ^ (n + 1))) ⟶ Spec B :=
    fun n ↦ IsOpenImmersion.lift fIdx (g n) (hRange n)
  let φ : ∀ n : ℕ, B →+* A ⧸ 𝔞 ^ (n + 1) :=
    fun n ↦ (Spec.preimage (g' n)).hom
  have hφ : ∀ {m : ℕ},
      (Ideal.Quotient.factorPow 𝔞 (Order.succ_strictMono.monotone m.le_succ)).comp (φ (m + 1)) =
        φ m := by
    intro m
    have hgt' : adicThickeningTransition 𝔞 m ≫ g' (m + 1) = g' m := by
      rw [← cancel_mono fIdx, Category.assoc, IsOpenImmersion.lift_fac,
        IsOpenImmersion.lift_fac, hgt m]
    have hspec : Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.factorPow 𝔞 (Order.succ_strictMono.monotone m.le_succ)).comp
          (φ (m + 1)))) = Spec.map (CommRingCat.ofHom (φ m)) := by
      have h1 : CommRingCat.ofHom
          ((Ideal.Quotient.factorPow 𝔞 (Order.succ_strictMono.monotone m.le_succ)).comp
            (φ (m + 1))) =
          Spec.preimage (g' (m + 1)) ≫
            CommRingCat.ofHom
              (Ideal.Quotient.factorPow 𝔞 (Order.succ_strictMono.monotone m.le_succ)) := rfl
      have h2 : CommRingCat.ofHom (φ m) = Spec.preimage (g' m) := rfl
      rw [h1, h2, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
      exact hgt'
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  let ψ : B →+* A := IsAdicComplete.StrictMono.liftRingHom 𝔞 Order.succ_strictMono φ hφ
  have hψ (n : ℕ) : (Ideal.Quotient.mk (𝔞 ^ (n + 1))).comp ψ = φ n :=
    IsAdicComplete.StrictMono.mk_comp_liftRingHom 𝔞 Order.succ_strictMono φ hφ
  let h' : Spec (CommRingCat.of A) ⟶ Spec B := Spec.map (CommRingCat.ofHom ψ)
  refine ⟨h' ≫ fIdx, fun n ↦ ?_⟩
  have hι' : adicThickeningIncl 𝔞 n ≫ h' = g' n := by
    rw [adicThickeningIncl_def]
    dsimp [h']
    rw [← Spec.map_comp]
    have heq : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (Ideal.Quotient.mk (𝔞 ^ (n + 1))) =
        Spec.preimage (g' n) := CommRingCat.hom_ext (hψ n)
    rw [heq, Spec.map_preimage]
  calc
    adicThickeningIncl 𝔞 n ≫ h' ≫ fIdx = (adicThickeningIncl 𝔞 n ≫ h') ≫ fIdx :=
      (Category.assoc _ _ _).symm
    _ = g' n ≫ fIdx := by rw [hι']
    _ = g n := IsOpenImmersion.lift_fac fIdx (g n) (hRange n)

/-- **Inverse-limit bijection for morphisms from the spectrum of an adically complete local ring.**
For a local ring `A`, a proper ideal `𝔞 ≠ ⊤` with `IsAdicComplete 𝔞 A`, a morphism
`f : Spec A ⟶ S`, and an `S`-scheme `p : X ⟶ S`, restriction along `adicThickeningIncl 𝔞 n` gives a
bijection `{ h : Spec A ⟶ X // h ≫ p = f } ≃ AdicCompatibleSystem 𝔞 f p`. -/
noncomputable def homSpecEquivAdicCompatibleSystem {A : Type u} [CommRing A] [IsLocalRing A]
    (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊤) [IsAdicComplete 𝔞 A]
    {S X : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S) :
    { h : Spec (CommRingCat.of A) ⟶ X // h ≫ p = f } ≃ AdicCompatibleSystem 𝔞 f p := by
  refine Equiv.ofBijective (homSpecToAdicCompatibleSystem 𝔞 f p) ⟨?_, ?_⟩
  · -- Step 1: Injectivity follows from `𝔞`-adic separatedness at the closed point.
    intro h₁ h₂ heq
    apply Subtype.ext
    refine hom_eq_of_adicThickeningIncl_comp_eq 𝔞 h𝔞 h₁.1 h₂.1 fun n ↦ ?_
    exact congrFun (congrArg Subtype.val heq) n
  · -- Step 2: Compatibility forces all `g n` to send the closed point to `x = g 0 (𝔪₀)`.
    rintro ⟨g, hgp, hgt⟩
    have hloc (n : ℕ) : IsLocalRing (A ⧸ 𝔞 ^ (n + 1)) := isLocalRing_quotient_pow h𝔞 n
    have hgn_y : ∀ n : ℕ,
        (g n).base (@IsLocalRing.closedPoint _ _ (hloc n)) =
          (g 0).base (@IsLocalRing.closedPoint _ _ (hloc 0)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have : IsLocalRing (A ⧸ 𝔞 ^ (n + 1)) := hloc n
        have : IsLocalRing (A ⧸ 𝔞 ^ (n + 2)) := hloc (n + 1)
        have htrans :
            (adicThickeningTransition 𝔞 n).base (@IsLocalRing.closedPoint _ _ (hloc n)) =
              @IsLocalRing.closedPoint _ _ (hloc (n + 1)) := by
          rw [adicThickeningTransition_def]
          have : IsLocalHom (Ideal.Quotient.factor
              (Ideal.pow_le_pow_right (I := 𝔞) (Nat.le_succ (n + 1)))) :=
            IsLocalHom.of_surjective _ (Ideal.Quotient.factor_surjective _)
          exact AlgebraicGeometry.Spec_closedPoint
        rw [← htrans]
        change (adicThickeningTransition 𝔞 n ≫ g (n + 1)).base
          (@IsLocalRing.closedPoint _ _ (hloc n)) = _
        rw [hgt n, ih]
    -- Step 3: Cover `x` by an affine open chart `fIdx : Spec B ⟶ X`, capturing all `g n`.
    let x : X := (g 0).base (@IsLocalRing.closedPoint _ _ (hloc 0))
    let fIdx := affineCoverSpecChart X x
    have : IsOpenImmersion fIdx := isOpenImmersion_affineCoverSpecChart X x
    have hx : x ∈ Set.range fIdx.base := mem_range_affineCoverSpecChart X x
    have hRange : ∀ n : ℕ, Set.range (g n).base ⊆ Set.range fIdx.base := fun n ↦ by
      have : IsLocalRing (A ⧸ 𝔞 ^ (n + 1)) := hloc n
      exact range_subset_of_closedPoint_mem fIdx (g n) ((hgn_y n).symm ▸ hx)
    -- Step 4: Lift the compatible affine morphisms by completeness and verify `h ≫ p = f`.
    obtain ⟨h, hι⟩ := exists_lift_of_compatible_affine 𝔞 fIdx g hgt hRange
    have hhp : h ≫ p = f :=
      hom_eq_of_adicThickeningIncl_comp_eq 𝔞 h𝔞 (h ≫ p) f fun n ↦ by
        rw [← Category.assoc, hι n, hgp n]
    exact ⟨⟨h, hhp⟩, Subtype.ext (funext hι)⟩

/-- The forward map of `homSpecEquivAdicCompatibleSystem` is the canonical restriction
`homSpecToAdicCompatibleSystem`. -/
@[simp, grind =]
theorem homSpecEquivAdicCompatibleSystem_apply {A : Type u} [CommRing A] [IsLocalRing A]
    (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊤) [IsAdicComplete 𝔞 A]
    {S X : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of A) ⟶ X // h ≫ p = f }) :
    homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p h = homSpecToAdicCompatibleSystem 𝔞 f p h := by
  rfl

/-- Applying `homSpecToAdicCompatibleSystem` to the inverse of `homSpecEquivAdicCompatibleSystem`
recovers the compatible system. -/
@[simp, grind =]
theorem homSpecToAdicCompatibleSystem_homSpecEquivAdicCompatibleSystem_symm
    {A : Type u} [CommRing A] [IsLocalRing A] (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊤) [IsAdicComplete 𝔞 A]
    {S X : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S)
    (g : AdicCompatibleSystem 𝔞 f p) :
    homSpecToAdicCompatibleSystem 𝔞 f p
      ((homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p).symm g) = g := by
  rw [← homSpecEquivAdicCompatibleSystem_apply 𝔞 h𝔞 f p]
  exact (homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p).apply_symm_apply g

/-- Applying the inverse of `homSpecEquivAdicCompatibleSystem` to `homSpecToAdicCompatibleSystem`
recovers the original `S`-morphism. -/
@[simp, grind =]
theorem homSpecEquivAdicCompatibleSystem_symm_homSpecToAdicCompatibleSystem
    {A : Type u} [CommRing A] [IsLocalRing A] (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊤) [IsAdicComplete 𝔞 A]
    {S X : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of A) ⟶ X // h ≫ p = f }) :
    (homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p).symm
      (homSpecToAdicCompatibleSystem 𝔞 f p h) = h := by
  rw [← homSpecEquivAdicCompatibleSystem_apply 𝔞 h𝔞 f p]
  exact (homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p).symm_apply_apply h

/-- Inverse characterization of `homSpecEquivAdicCompatibleSystem`: restricting the lifted
`S`-morphism `(homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p).symm g` to `Spec (A ⧸ 𝔞 ^ (n + 1))`
recovers `g.1 n`. -/
@[reassoc (attr := simp), grind =]
theorem homSpecEquivAdicCompatibleSystem_symm_apply {A : Type u} [CommRing A] [IsLocalRing A]
    (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊤) [IsAdicComplete 𝔞 A]
    {S X : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ S) (p : X ⟶ S)
    (g : AdicCompatibleSystem 𝔞 f p) (n : ℕ) :
    adicThickeningIncl 𝔞 n ≫ ((homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p).symm g).1 =
      g.1 n :=
  congrFun (congrArg Subtype.val
    (homSpecToAdicCompatibleSystem_homSpecEquivAdicCompatibleSystem_symm 𝔞 h𝔞 f p g)) n

/-- Set-level `Set.BijOn` formulation of `homSpecEquivAdicCompatibleSystem`. -/
theorem bijOn_homSpec_adicCompatibleSystem {A : Type u} [CommRing A] [IsLocalRing A]
    (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊤) [IsAdicComplete 𝔞 A]
    (S : Scheme.{u}) (f : Spec (CommRingCat.of A) ⟶ S)
    (X : Scheme.{u}) (p : X ⟶ S) :
    Set.BijOn
      (fun (g : Spec (CommRingCat.of A) ⟶ X) (n : ℕ) ↦ adicThickeningIncl 𝔞 n ≫ g)
      { g | g ≫ p = f }
      { g | (∀ n : ℕ, g n ≫ p = adicThickeningIncl 𝔞 n ≫ f) ∧
            (∀ n : ℕ, adicThickeningTransition 𝔞 n ≫ g (n + 1) = g n) } := by
  let e := homSpecEquivAdicCompatibleSystem 𝔞 h𝔞 f p
  refine ⟨fun g hg ↦ (e ⟨g, hg⟩).2, fun g₁ hg₁ g₂ hg₂ heq ↦ ?_, fun g hg ↦ ?_⟩
  · have hsub : (⟨g₁, hg₁⟩ : { g // g ≫ p = f }) = ⟨g₂, hg₂⟩ :=
      e.injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub
  · obtain ⟨⟨h, hhp⟩, hh⟩ := e.surjective ⟨g, hg⟩
    exact ⟨h, hhp, congrArg Subtype.val hh⟩

end LocalCompleteLimit

section PowerSeriesSpecialization

/-- Specialization of `homSpecEquivAdicCompatibleSystem` to the formal power series ring `k⟦T⟧`
over any field `k` with respect to the proper maximal ideal `(T)`. -/
noncomputable def homSpecEquivAdicCompatibleSystemPowerSeries
    {k : Type u} [Field k] {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) (p : X ⟶ S) :
    { h : Spec (CommRingCat.of (PowerSeries k)) ⟶ X // h ≫ p = f } ≃
      AdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries k)}) f p :=
  have hne : Ideal.span {(PowerSeries.X : PowerSeries k)} ≠ ⊤ := by
    rw [← PowerSeries.maximalIdeal_eq_span_X]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  homSpecEquivAdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries k)}) hne f p

/-- The forward map of `homSpecEquivAdicCompatibleSystemPowerSeries` is the canonical restriction
`homSpecToAdicCompatibleSystem`. -/
@[simp, grind =]
theorem homSpecEquivAdicCompatibleSystemPowerSeries_apply
    {k : Type u} [Field k] {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of (PowerSeries k)) ⟶ X // h ≫ p = f }) :
    homSpecEquivAdicCompatibleSystemPowerSeries f p h =
      homSpecToAdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries k)}) f p h := by
  rfl

/-- Applying `homSpecToAdicCompatibleSystem` to the inverse of
`homSpecEquivAdicCompatibleSystemPowerSeries` recovers the compatible system. -/
@[simp, grind =]
theorem homSpecToAdicCompatibleSystem_powerSeries_symm
    {k : Type u} [Field k] {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) (p : X ⟶ S)
    (g : AdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries k)}) f p) :
    homSpecToAdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries k)}) f p
      ((homSpecEquivAdicCompatibleSystemPowerSeries f p).symm g) = g := by
  rw [← homSpecEquivAdicCompatibleSystemPowerSeries_apply f p]
  exact (homSpecEquivAdicCompatibleSystemPowerSeries f p).apply_symm_apply g

/-- Applying the inverse of `homSpecEquivAdicCompatibleSystemPowerSeries` to
`homSpecToAdicCompatibleSystem` recovers the original `S`-morphism. -/
@[simp, grind =]
theorem homSpecEquivAdicCompatibleSystemPowerSeries_symm_toSystem
    {k : Type u} [Field k] {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of (PowerSeries k)) ⟶ X // h ≫ p = f }) :
    (homSpecEquivAdicCompatibleSystemPowerSeries f p).symm
      (homSpecToAdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries k)}) f p h) =
      h := by
  rw [← homSpecEquivAdicCompatibleSystemPowerSeries_apply f p]
  exact (homSpecEquivAdicCompatibleSystemPowerSeries f p).symm_apply_apply h

/-- Restricting the inverse of `homSpecEquivAdicCompatibleSystemPowerSeries` to the `n`-th
infinitesimal thickening recovers `g.1 n`. -/
@[reassoc (attr := simp), grind =]
theorem homSpecEquivAdicCompatibleSystemPowerSeries_symm_apply
    {k : Type u} [Field k] {S X : Scheme.{u}}
    (f : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) (p : X ⟶ S)
    (g : AdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries k)}) f p) (n : ℕ) :
    adicThickeningIncl (Ideal.span {(PowerSeries.X : PowerSeries k)}) n ≫
      ((homSpecEquivAdicCompatibleSystemPowerSeries f p).symm g).1 = g.1 n :=
  congrFun (congrArg Subtype.val
    (homSpecToAdicCompatibleSystem_powerSeries_symm f p g)) n

/-- Specialization of `homSpecEquivAdicCompatibleSystem` to the formal power series ring `ℚ⟦T⟧`
with respect to the proper ideal `(T)`. -/
noncomputable def homSpecEquivAdicCompatibleSystemPowerSeriesRat
    {S X : Scheme.{0}} (f : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ S) (p : X ⟶ S) :
    { h : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ X // h ≫ p = f } ≃
      AdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) f p :=
  homSpecEquivAdicCompatibleSystemPowerSeries f p

/-- The forward map of `homSpecEquivAdicCompatibleSystemPowerSeriesRat` is the canonical
restriction `homSpecToAdicCompatibleSystem`. -/
@[simp, grind =]
theorem homSpecEquivAdicCompatibleSystemPowerSeriesRat_apply
    {S X : Scheme.{0}} (f : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ X // h ≫ p = f }) :
    homSpecEquivAdicCompatibleSystemPowerSeriesRat f p h =
      homSpecToAdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) f p h := by
  rfl

/-- Applying `homSpecToAdicCompatibleSystem` to the inverse of
`homSpecEquivAdicCompatibleSystemPowerSeriesRat` recovers the compatible system. -/
@[simp, grind =]
theorem homSpecToAdicCompatibleSystem_powerSeriesRat_symm
    {S X : Scheme.{0}} (f : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ S) (p : X ⟶ S)
    (g : AdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) f p) :
    homSpecToAdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) f p
      ((homSpecEquivAdicCompatibleSystemPowerSeriesRat f p).symm g) = g :=
  homSpecToAdicCompatibleSystem_powerSeries_symm f p g

/-- Applying the inverse of `homSpecEquivAdicCompatibleSystemPowerSeriesRat` to
`homSpecToAdicCompatibleSystem` recovers the original `S`-morphism. -/
@[simp, grind =]
theorem homSpecEquivAdicCompatibleSystemPowerSeriesRat_symm_toSystem
    {S X : Scheme.{0}} (f : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ S) (p : X ⟶ S)
    (h : { h : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ X // h ≫ p = f }) :
    (homSpecEquivAdicCompatibleSystemPowerSeriesRat f p).symm
      (homSpecToAdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) f p h) = h :=
  homSpecEquivAdicCompatibleSystemPowerSeries_symm_toSystem f p h

/-- Restricting the inverse of `homSpecEquivAdicCompatibleSystemPowerSeriesRat` to the `n`-th
infinitesimal thickening recovers `g.1 n`. -/
@[reassoc (attr := simp), grind =]
theorem homSpecEquivAdicCompatibleSystemPowerSeriesRat_symm_apply
    {S X : Scheme.{0}} (f : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ S) (p : X ⟶ S)
    (g : AdicCompatibleSystem (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) f p) (n : ℕ) :
    adicThickeningIncl (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) n ≫
      ((homSpecEquivAdicCompatibleSystemPowerSeriesRat f p).symm g).1 = g.1 n :=
  homSpecEquivAdicCompatibleSystemPowerSeries_symm_apply f p g n

end PowerSeriesSpecialization

-- Sanity check: on `Spec k⟦T⟧` over `Spec k`, restricting along `adicThickeningIncl` and lifting
-- back via `homSpecEquivAdicCompatibleSystemPowerSeries` recovers the canonical projection.
example {k : Type u} [Field k] :
    let f : Spec (CommRingCat.of (PowerSeries k)) ⟶ Spec (CommRingCat.of k) :=
      Spec.map (CommRingCat.ofHom PowerSeries.C)
    let idH : { h : Spec (CommRingCat.of (PowerSeries k)) ⟶ Spec (CommRingCat.of k) //
        h ≫ 𝟙 (Spec (CommRingCat.of k)) = f } :=
      ⟨f, Category.comp_id f⟩
    ((homSpecEquivAdicCompatibleSystemPowerSeries f (𝟙 _)).symm
      (homSpecToAdicCompatibleSystem
        (Ideal.span {(PowerSeries.X : PowerSeries k)}) f (𝟙 _) idH)).1 = f := by
  intro f idH
  exact congrArg Subtype.val
    (homSpecEquivAdicCompatibleSystemPowerSeries_symm_toSystem f (𝟙 _) idH)

end PaperLib.AlgebraicGeometry.FormalScheme
