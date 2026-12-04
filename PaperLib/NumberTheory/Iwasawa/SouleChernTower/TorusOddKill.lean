/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusChernBasis

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusChernBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.ClassifyingSpace.Exponent
import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence

/-!
# Odd Integral Cohomology Killing on Diagonal Tori Over Finite Field Extensions

Proves that for every finite field `K` and torus rank `N : ℕ`, there exists a finite field
extension `ι : K →+* L` whose induced torus map `torusMapOfRingHom ι N : (Fin N → Kˣ) →*
(Fin N → Lˣ)` induces the zero map on:

1. all positive even integral homology `H_{2m}(BT_N(K); ℤ) → H_{2m}(BT_N(L); ℤ)` (`m ≥ 1`),
   proved by induction on `N` via the natural Künneth short exact sequence;
2. all odd integral cohomology `H^{2m+1}(BT_N(L); ℤ) → H^{2m+1}(BT_N(K); ℤ)` (`m ≥ 0`),
   deduced via naturality of the integral Universal Coefficient Theorem;
3. all odd integral cohomology `H^{2m+1}(B_M(T_N(L)); ℤ) → H^{2m+1}(B_M(T_N(K)); ℤ)` in the
   stable range `2 * m + 3 ≤ M`.

Also establishes `exists_adamsPow_brauerLiftHom_eq`, matching `brauerLiftHom K` on all
eigenvalues of `GL_N(K)` (and `brauerCircleChar K` on `Kˣ`) with an Adams power of
`brauerLiftHom L` along any finite-field embedding `ι : K →+* L`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian Limits Module MonoidalCategory
open TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusChernBasis
open scoped BigOperators ZeroObject

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusOddKill

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Finite Field Extensions of Prescribed Degree and Torus Functoriality -/

section FieldExtensions

/-- Torus homomorphism `(Fin N → Kˣ) →* (Fin N → Lˣ)` induced by a ring homomorphism `ι : K →+* L`
(`\label{def:sct-toik-torus-map}`). -/
@[expose] def torusMapOfRingHom {K L : Type*} [Field K] [Field L] (ι : K →+* L) (N : ℕ) :
    (Fin N → Kˣ) →* (Fin N → Lˣ) where
  toFun u i := Units.map ι.toMonoidHom (u i)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

@[simp] theorem torusMapOfRingHom_apply {K L : Type*} [Field K] [Field L] (ι : K →+* L) (N : ℕ)
    (u : Fin N → Kˣ) (i : Fin N) :
    torusMapOfRingHom ι N u i = Units.map ι.toMonoidHom (u i) := rfl

theorem torusMapOfRingHom_comp {K L E : Type*} [Field K] [Field L] [Field E]
    (ι₁ : K →+* L) (ι₂ : L →+* E) (N : ℕ) :
    torusMapOfRingHom (ι₂.comp ι₁) N =
      (torusMapOfRingHom ι₂ N).comp (torusMapOfRingHom ι₁ N) := by
  ext u i; rfl

/-- Existence of a finite field extension `ι : K →+* L` with `|L| = |K| ^ d` for any `d ≥ 1`
(`\label{lem:sct-toik-field-ext}`). -/
theorem exists_finiteField_ext_card_pow (K : Type) [Field K] [Finite K] {d : ℕ} (hd : 1 ≤ d) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : K →+* L),
      Nat.card L = (Nat.card K) ^ d := by
  let p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have _ : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let a := Module.finrank (ZMod p) K
  have ha : 1 ≤ a := Nat.succ_le_of_lt (Module.finrank_pos (R := ZMod p) (M := K))
  have had : a * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  let L := GaloisField p (a * d)
  have hfinL : Module.finrank (ZMod p) L = a * d := GaloisField.finrank p had
  have hcardK : p ^ a = Nat.card K := FiniteField.pow_finrank_eq_natCard p K
  have hcardL : p ^ (a * d) = Nat.card L := by
    rw [← hfinL]; exact FiniteField.pow_finrank_eq_natCard p L
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K) (L := L)
    (by rw [hfinL]; exact dvd_mul_right a d)
  refine ⟨L, inferInstance, inferInstance, f.toRingHom, ?_⟩
  rw [← hcardL, ← hcardK, pow_mul]

/-- For every finite field `K` and `d = |K| - 1`, if `|L| = |K| ^ (|K| - 1)` then
`|Kˣ| * |Kˣ| ∣ |Lˣ|` (`\label{lem:sct-toik-unit-index}`). -/
theorem card_units_sq_dvd_of_card_pow (K L : Type) [Field K] [Finite K] [Field L] [Finite L]
    (hcard : Nat.card L = (Nat.card K) ^ (Nat.card K - 1)) :
    (Nat.card Kˣ) * (Nat.card Kˣ) ∣ Nat.card Lˣ := by
  classical
  have _ : Fintype K := Fintype.ofFinite K
  have _ : Fintype L := Fintype.ofFinite L
  have hK : Nat.card Kˣ = Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hL : Nat.card Lˣ = Nat.card L - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hQ0 : 2 ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  set Q := Nat.card K
  have hQ : 2 ≤ Q := hQ0
  set m := Q - 1
  have hm : 1 ≤ m := by omega
  rw [hK, hL, hcard]
  have hgeom : Q ^ m - 1 = m * ∑ i ∈ Finset.range m, Q ^ i := by
    have h1 := geom_sum_mul (Q : ℤ) m
    have h2 : ((Q ^ m - 1 : ℕ) : ℤ) = ((Q : ℤ) - 1) * ∑ i ∈ Finset.range m, (Q : ℤ) ^ i := by
      have hle : 1 ≤ Q ^ m := Nat.one_le_pow m Q (by omega)
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, mul_comm, h1]
    have h3 : ((m * ∑ i ∈ Finset.range m, Q ^ i : ℕ) : ℤ) =
        ((Q : ℤ) - 1) * ∑ i ∈ Finset.range m, (Q : ℤ) ^ i := by
      rw [Nat.cast_mul, Nat.cast_sum, show (m : ℤ) = (Q : ℤ) - 1 by omega]
      simp only [Nat.cast_pow]
    exact Int.ofNat.inj (h2.trans h3.symm)
  rw [hgeom]
  refine mul_dvd_mul_left m ?_
  rw [← ZMod.natCast_eq_zero_iff]
  have hQm : (Q : ZMod m) = 1 := by
    have hEq : Q = m + 1 := by omega
    rw [hEq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow, hQm, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ZMod.natCast_self]

end FieldExtensions

/-! ### 2. Even Integral Homology Killing on `BT_N(K) → BT_N(L)` via Künneth Induction -/

section EvenHomologyKilling

/-- In a diagram of two composable morphisms of short exact sequences whose outer components vanish,
the composite middle morphism vanishes (`\label{lem:sct-toik-ses-comp}`). -/
private lemma ses_comp_mid_eq_zero {S₁ S₂ S₃ : ShortComplex (ModuleCat.{0} ℤ)}
    (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (ψ : S₂ ⟶ S₃)
    (hφ₃ : φ.τ₃ = 0) (hψ₁ : ψ.τ₁ = 0) :
    φ.τ₂ ≫ ψ.τ₂ = 0 := by
  ext x
  have hgx : S₂.g (φ.τ₂ x) = 0 := by
    have h1 : (φ.τ₂ ≫ S₂.g) x = (S₁.g ≫ φ.τ₃) x := congrArg (fun k : S₁.X₂ ⟶ S₂.X₃ ↦ k x) φ.comm₂₃
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hφ₃] at h1
    exact h1
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S₂).mp hS₂.exact (φ.τ₂ x) hgx
  have h2 : (S₂.f ≫ ψ.τ₂) a = (ψ.τ₁ ≫ S₃.f) a :=
    congrArg (fun k : S₂.X₁ ⟶ S₃.X₂ ↦ k a) ψ.comm₁₂.symm
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hψ₁] at h2
  change ψ.τ₂ (φ.τ₂ x) = 0
  rw [← ha, h2]; simp

/-- In `ZMod (m * n)`, any element killed by `n` is a multiple of `m`. -/
private lemma exists_nsmul_eq_of_nsmul_eq_zero_zmod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (z : ZMod (m * n)) (hz : n • z = 0) :
    ∃ w : ZMod (m * n), m • w = z := by
  have _ : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h0 : ((n * z.val : ℕ) : ZMod (m * n)) = 0 := by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hz
  have hdvd : n * m ∣ n * z.val := mul_comm m n ▸ (ZMod.natCast_eq_zero_iff _ _).mp h0
  obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left (by omega : n ≠ 0)).mp hdvd
  refine ⟨(q : ZMod (m * n)), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

/-- Every positive-degree integral homology group of `B(Fin N → Kˣ)` is killed by `|Kˣ|`. -/
private lemma card_units_nsmul_torus_singularHomology_eq_zero (K : Type) [Field K] [Finite K]
    (N n : ℕ)
    (x : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj mZ).obj
      (TopCat.of (classifyingSpace (Fin N → Kˣ))))) :
    (Nat.card Kˣ) • x = 0 := by
  have _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  have hexp : Monoid.exponent (Fin N → Kˣ) ∣ Nat.card Kˣ := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ funext fun i ↦ ?_
    rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
  obtain ⟨t, ht⟩ := hexp
  have h0 : Monoid.exponent (Fin N → Kˣ) • x = 0 :=
    TauCeti.exponent_nsmul_classifyingSpace_singularHomology_eq_zero (k := ℤ)
      (G := Fin N → Kˣ) (n := n) x
  have hcomm : Monoid.exponent (Fin N → Kˣ) * t = t * Monoid.exponent (Fin N → Kˣ) := mul_comm _ _
  calc (Nat.card Kˣ) • x
      = t • (Monoid.exponent (Fin N → Kˣ) • x) := by rw [ht, hcomm, mul_nsmul']
    _ = 0 := (congrArg (t • ·) h0).trans (smul_zero t)

/-- On odd integral homology of `B(Kˣ) → B(Lˣ)`, if `|Kˣ| * |Kˣ| ∣ |Lˣ|` then the image of every
class is divisible by `|Kˣ|`. -/
private lemma exists_card_units_nsmul_eq_map_cyclic (K L : Type) [Field K] [Finite K]
    [Field L] [Finite L] (ι : K →+* L)
    (hdvd : Nat.card Kˣ * Nat.card Kˣ ∣ Nat.card Lˣ) (q : ℕ) (hq : Odd q)
    (y : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
      (TopCat.of (classifyingSpace Kˣ)))) :
    ∃ w : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
        (TopCat.of (classifyingSpace Lˣ))),
      (Nat.card Kˣ) • w =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map
          (TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap)) y := by
  have _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  have _ : Fintype Lˣ := Fintype.ofFinite Lˣ
  obtain ⟨gL, hgL⟩ := IsCyclic.exists_generator (α := Lˣ)
  let eL : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
      (TopCat.of (classifyingSpace Lˣ))) ≃ₗ[ℤ] ZMod (Nat.card Lˣ) :=
    TauCeti.classifyingSpaceSingularHomologyIntLinearEquivOdd gL hgL q hq
  obtain ⟨k, hk⟩ := hdvd
  have hKpos : 1 ≤ Nat.card Kˣ := Nat.card_pos
  have hkpos : 1 ≤ k := by
    have hLpos : 1 ≤ Nat.card Lˣ := Nat.card_pos
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · rw [mul_zero] at hk; omega
    · exact hp
  have hcardL : Nat.card Lˣ = (Nat.card Kˣ * k) * Nat.card Kˣ := by rw [hk]; ring
  let z0 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
      (TopCat.of (classifyingSpace Lˣ))) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map
      (TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap)) y
  have hy0 : (Nat.card Kˣ) • y = 0 := by
    obtain ⟨m, rfl⟩ := hq
    have hexp : Monoid.exponent Kˣ ∣ Nat.card Kˣ :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ by
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    obtain ⟨t, ht⟩ := hexp
    have h0 : Monoid.exponent Kˣ • y = 0 :=
      TauCeti.exponent_nsmul_classifyingSpace_singularHomology_eq_zero (k := ℤ)
        (G := Kˣ) (n := 2 * m) y
    have hcomm : Monoid.exponent Kˣ * t = t * Monoid.exponent Kˣ := mul_comm _ _
    calc (Nat.card Kˣ) • y
        = t • (Monoid.exponent Kˣ • y) := by rw [ht, hcomm, mul_nsmul']
      _ = 0 := (congrArg (t • ·) h0).trans (smul_zero t)
  have hz0 : (Nat.card Kˣ) • z0 = 0 := by
    change (Nat.card Kˣ) • (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map
      (TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap)) y = 0
    rw [← map_nsmul, hy0, map_zero]
  let eCast : ZMod (Nat.card Lˣ) ≃ₗ[ℤ] ZMod ((Nat.card Kˣ * k) * Nat.card Kˣ) :=
    (ZMod.ringEquivCongr hcardL).toAddEquiv.toIntLinearEquiv
  have hze : (Nat.card Kˣ) • (eCast (eL z0)) = 0 := by
    rw [← map_nsmul eCast, ← map_nsmul eL, hz0, map_zero, map_zero]
  obtain ⟨w0, hw0⟩ := exists_nsmul_eq_of_nsmul_eq_zero_zmod
    (Nat.mul_pos hKpos hkpos) hKpos (eCast (eL z0)) hze
  refine ⟨k • eL.symm (eCast.symm w0), ?_⟩
  apply eL.injective; apply eCast.injective
  rw [map_nsmul eL, map_nsmul eL, map_nsmul eCast, map_nsmul eCast,
    eL.apply_symm_apply, eCast.apply_symm_apply, ← mul_nsmul, mul_comm k (Nat.card Kˣ), hw0]

/-- `Tor_1(M, H_0(Y; ℤ)) = 0` because `H_0(Y; ℤ)` is projective. -/
private lemma isZero_tor_one_homology_zero_right (M : ModuleCat.{0} ℤ) (Y : TopCat.{0}) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj Y)) := by
  let H₀ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj Y
  have _ : Projective H₀ := Projective.of_iso (Y.singularHomology₀Iso mZ).symm inferInstance
  exact isZero_Tor_succ_of_projective (ModuleCat.{0} ℤ) M H₀ 0

/-- `Tor_1(H_0(X; ℤ), N) = 0` because `H_0(X; ℤ)` is free, hence flat. -/
private lemma isZero_tor_one_homology_zero_left (X : TopCat.{0}) (N : ModuleCat.{0} ℤ) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj X)).obj N) := by
  let H₀ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj X
  have hProj : Projective H₀ := Projective.of_iso (X.singularHomology₀Iso mZ).symm inferInstance
  have _ : Module.Projective ℤ H₀ := (IsProjective.iff_projective H₀).2 hProj
  have _ : ((tensoringLeft (ModuleCat.{0} ℤ)).obj H₀).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      Module.Flat.lTensor_shortComplex_exact H₀ S hS
  exact Functor.isZero_leftDerived_succ _ _ 0

/-- `Tor_1(PUnit, N) = 0` in `ModuleCat ℤ`. -/
private lemma isZero_tor_one_punit_left (N : ModuleCat.{0} ℤ) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of.{0} ℤ PUnit.{1})).obj N) := by
  have _ : Module.Projective ℤ (ModuleCat.of.{0} ℤ PUnit.{1}) := Module.Projective.of_free
  have _ : ((tensoringLeft (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of.{0} ℤ PUnit.{1})).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      Module.Flat.lTensor_shortComplex_exact (ModuleCat.of.{0} ℤ PUnit.{1}) S hS
  exact Functor.isZero_leftDerived_succ _ _ 0

/-- `((Tor 1).map 0).app N = 0` in `ModuleCat ℤ`. -/
private lemma tor_one_map_zero_app {X Y : ModuleCat.{0} ℤ} (N : ModuleCat.{0} ℤ) :
    ((Tor (ModuleCat.{0} ℤ) 1).map (0 : X ⟶ Y)).app N = 0 := by
  have h0 : (0 : X ⟶ Y) =
      (0 : X ⟶ ModuleCat.of.{0} ℤ PUnit.{1}) ≫ (0 : ModuleCat.of.{0} ℤ PUnit.{1} ⟶ Y) := by simp
  rw [h0, Functor.map_comp, NatTrans.comp_app]
  have hZ : ((Tor (ModuleCat.{0} ℤ) 1).map (0 : X ⟶ ModuleCat.of.{0} ℤ PUnit.{1})).app N = 0 :=
    (isZero_tor_one_punit_left N).eq_of_tgt _ 0
  rw [hZ, Limits.zero_comp]

/-- Single-step outer-term annihilation in the Künneth short exact sequence for
`BT_N(K) × B(Kˣ) → BT_N(L) × B(Lˣ)`. -/
private lemma kunneth_outer_zero_of_even_and_index (K L : Type) [Field K] [Finite K]
    [Field L] [Finite L] (ι : K →+* L) (N : ℕ)
    (hEven : ∀ m : ℕ, 1 ≤ m →
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) = 0)
    (hdvd : Nat.card Kˣ * Nat.card Kˣ ∣ Nat.card Lˣ) (m : ℕ) (hm : 1 ≤ m) :
    let f : TopCat.of (classifyingSpace (Fin N → Kˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Lˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap
    let g : TopCat.of (classifyingSpace Kˣ) ⟶ TopCat.of (classifyingSpace Lˣ) :=
      TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap
    let φ := TopCat.singularHomologyKunnethShortComplexMap f g mZ mZ (2 * m - 1)
    φ.τ₁ = 0 ∧ φ.τ₃ = 0 := by
  intro f g φ
  constructor
  · -- `τ₁ : ⨁_{p+q = 2m} H_p(BT_N(K)) ⊗ H_q(BKˣ) → ⨁ H_p(BT_N(L)) ⊗ H_q(BLˣ)` is `0`.
    refine GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ ?_
    rw [TopCat.singularHomologyKunnethShortComplexMap_τ₁]
    change GradedObject.Monoidal.ιTensorObj _ _ p q (2 * m - 1 + 1) hpq ≫
        GradedObject.Monoidal.tensorHom _ _ (2 * m - 1 + 1) = _
    rw [GradedObject.Monoidal.ι_tensorHom]
    have hcomp : (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).map f ⊗ₘ
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map g) = 0 := by
      rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hp : p = 2 * m := by dsimp at hpq; omega
          subst hp
          refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
          change (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map f x) ⊗ₜ[ℤ]
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) (0 + 0)).obj mZ).map g y) = 0
          rw [hEven m hm]; simp
        · have _ : NeZero (j + j) := ⟨by omega⟩
          have _ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even (G := Kˣ)
              (j + j) ⟨j, rfl⟩
          refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
          rw [Subsingleton.elim y 0]
          change (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).map f x) ⊗ₜ[ℤ]
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj mZ).map g 0) = 0
          rw [map_zero, TensorProduct.tmul_zero]
      · have hp1 : 1 ≤ p := by dsimp at hpq; omega
        obtain ⟨p', rfl⟩ : ∃ p', p' + 1 = p := ⟨p - 1, by omega⟩
        refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
        obtain ⟨w, hw⟩ := exists_card_units_nsmul_eq_map_cyclic K L ι hdvd (2 * j + 1) ⟨j, rfl⟩ y
        change (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p' + 1)).obj mZ).map f x) ⊗ₜ[ℤ]
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * j + 1)).obj mZ).map g y) = 0
        rw [← hw, ← TensorProduct.smul_tmul, ← map_nsmul,
          card_units_nsmul_torus_singularHomology_eq_zero K N p' x, map_zero,
          TensorProduct.zero_tmul]
    rw [hcomp, Limits.zero_comp]
    exact Limits.comp_zero.symm
  · -- `τ₃ : ⨁_{p+q = 2m-1} Tor₁(H_p(BT_N(K)), H_q(BKˣ)) → ⨁ Tor₁(...)` is `0`.
    refine GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ ?_
    rw [TopCat.singularHomologyKunnethShortComplexMap_τ₃]
    change GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{0} ℤ) 1) _ _ _ p q _ hpq ≫
        GradedObject.mapBifunctorMapMap (Tor (ModuleCat.{0} ℤ) 1) _ _ _ (2 * m - 1) = _
    rw [GradedObject.ι_mapBifunctorMapMap]
    have hcomp : (((Tor (ModuleCat.{0} ℤ) 1).map
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).map f)).app _ ≫
        ((Tor (ModuleCat.{0} ℤ) 1).obj _).map
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map g)) = 0 := by
      rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact (isZero_tor_one_homology_zero_right _ _).eq_of_src _ _
        · have _ : NeZero (j + j) := ⟨by omega⟩
          have hSub : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even (G := Kˣ)
              (j + j) ⟨j, rfl⟩
          have hZero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            ModuleCat.isZero_of_subsingleton _
          have _ : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            Projective.of_iso hZero.isoZero.symm inferInstance
          exact (isZero_Tor_succ_of_projective (ModuleCat.{0} ℤ) _ _ 0).eq_of_src _ _
      · rcases Nat.eq_zero_or_pos p with rfl | hppos
        · exact (isZero_tor_one_homology_zero_left _ _).eq_of_src _ _
        · have hpeven : Even p := by
            have : p + (2 * j + 1) = 2 * m - 1 := hpq
            exact ⟨(p / 2), by omega⟩
          obtain ⟨r, hr⟩ := hpeven
          have hp2r : p = 2 * r := by omega
          have hr1 : 1 ≤ r := by omega
          subst hp2r
          rw [hEven r hr1, tor_one_map_zero_app, Limits.zero_comp]
    rw [← Category.assoc, hcomp, Limits.zero_comp]
    exact Limits.comp_zero.symm

/-- Splitting equivalence `(Fin (N + 1) → C) ≃* (Fin N → C) × C`. -/
private def torusSnocEquiv (C : Type*) [Group C] (N : ℕ) :
    (Fin (N + 1) → C) ≃* (Fin N → C) × C where
  toFun u := (fun i ↦ u i.castSucc, u (Fin.last N))
  invFun p := Fin.snoc p.1 p.2
  left_inv u := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc]
    · simp [Fin.snoc]
  right_inv p := Prod.ext (funext fun i ↦ by simp [Fin.snoc]) (by simp [Fin.snoc])
  map_mul' _ _ := rfl

/-- **Even Integral Homology Killing on Diagonal Tori**: for every finite field `K` and torus rank
`N : ℕ`, there exists a finite field extension `ι : K →+* L` whose induced torus map kills all
positive even integral singular homology `H_{2m}(BT_N(K); ℤ) → H_{2m}(BT_N(L); ℤ)` (`m ≥ 1`)
(`\label{thm:sct-toik-even-hom}`). -/
theorem exists_finiteField_ext_torus_evenHomology_zero (K : Type) [Field K] [Finite K] (N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (ι : K →+* L),
      ∀ m : ℕ, 1 ≤ m →
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
          (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) = 0 := by
  induction N generalizing K with
  | zero =>
    refine ⟨K, inferInstance, inferInstance, RingHom.id K, fun m hm ↦ ?_⟩
    have _ : IsCyclic (Fin 0 → Kˣ) := ⟨⟨1, fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩⟩
    have _ : NeZero (2 * m) := ⟨by omega⟩
    have _ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).obj
        (TopCat.of (classifyingSpace (Fin 0 → Kˣ)))) :=
      TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even (G := Fin 0 → Kˣ)
        (2 * m) ⟨m, two_mul m⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero]; rfl
  | succ N ih =>
    have hHalfStep : ∀ (F : Type) [Field F] [Finite F],
        ∃ (F₂ : Type) (_ : Field F₂) (_ : Finite F₂) (j : F →+* F₂),
          (∀ m : ℕ, 1 ≤ m →
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
              (TopCat.ofHom (torusMapOfRingHom j N).classifyingSpaceMap) = 0) ∧
          Nat.card Fˣ * Nat.card Fˣ ∣ Nat.card F₂ˣ := by
      intro F _ _
      obtain ⟨F₁, _, _, j₁, hj₁⟩ := ih F
      have _ : Fintype F₁ := Fintype.ofFinite F₁
      have hF1pos : 1 ≤ Nat.card F₁ - 1 := by
        rw [Nat.card_eq_fintype_card]; have := Fintype.one_lt_card (α := F₁); omega
      obtain ⟨F₂, _, _, j₂, hcard₂⟩ :=
        exists_finiteField_ext_card_pow F₁ (d := Nat.card F₁ - 1) hF1pos
      have hsq₁ : Nat.card F₁ˣ * Nat.card F₁ˣ ∣ Nat.card F₂ˣ :=
        card_units_sq_dvd_of_card_pow F₁ F₂ hcard₂
      have hFdvd : Nat.card Fˣ ∣ Nat.card F₁ˣ := by
        have hInj : Function.Injective (Units.map j₁.toMonoidHom) :=
          Units.map_injective j₁.injective
        let S : Subgroup F₁ˣ := (Units.map j₁.toMonoidHom).range
        let eS : Fˣ ≃ S := Equiv.ofBijective
          (fun a ↦ ⟨Units.map j₁.toMonoidHom a, ⟨a, rfl⟩⟩)
          ⟨fun a b h ↦ hInj (congrArg Subtype.val h),
            fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
        rw [Nat.card_congr eS]
        exact Subgroup.card_subgroup_dvd_card S
      refine ⟨F₂, inferInstance, inferInstance, j₂.comp j₁, fun m hm ↦ ?_,
        dvd_trans (mul_dvd_mul hFdvd hFdvd) hsq₁⟩
      rw [torusMapOfRingHom_comp, MonoidHom.classifyingSpaceMap_comp, TopCat.ofHom_comp,
        Functor.map_comp, hj₁ m hm, Limits.zero_comp]
    obtain ⟨F, _, _, ι₁, hEven₁, hdvd₁⟩ := hHalfStep K
    obtain ⟨L, _, _, ι₂, hEven₂, hdvd₂⟩ := hHalfStep F
    refine ⟨L, inferInstance, inferInstance, ι₂.comp ι₁, fun m hm ↦ ?_⟩
    let f₁ : TopCat.of (classifyingSpace (Fin N → Kˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Fˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι₁ N).classifyingSpaceMap
    let g₁ : TopCat.of (classifyingSpace Kˣ) ⟶ TopCat.of (classifyingSpace Fˣ) :=
      TopCat.ofHom (Units.map ι₁.toMonoidHom).classifyingSpaceMap
    let f₂ : TopCat.of (classifyingSpace (Fin N → Fˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Lˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι₂ N).classifyingSpaceMap
    let g₂ : TopCat.of (classifyingSpace Fˣ) ⟶ TopCat.of (classifyingSpace Lˣ) :=
      TopCat.ofHom (Units.map ι₂.toMonoidHom).classifyingSpaceMap
    have ⟨hφ₁, hφ₃⟩ := kunneth_outer_zero_of_even_and_index K F ι₁ N hEven₁ hdvd₁ m hm
    have ⟨hψ₁, hψ₃⟩ := kunneth_outer_zero_of_even_and_index F L ι₂ N hEven₂ hdvd₂ m hm
    let φ := TopCat.singularHomologyKunnethShortComplexMap f₁ g₁ mZ mZ (2 * m - 1)
    let ψ := TopCat.singularHomologyKunnethShortComplexMap f₂ g₂ mZ mZ (2 * m - 1)
    have hMid0 : φ.τ₂ ≫ ψ.τ₂ = 0 :=
      ses_comp_mid_eq_zero (TopCat.singularHomologyKunnethShortComplex_shortExact _ _ _ _ _)
        φ ψ hφ₃ hψ₁
    have hProdTensor0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj
          (mZ ⊗ mZ)).map ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)) = 0 := by
      have h2m : 2 * m - 1 + 1 = 2 * m := by omega
      have hMid0' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m - 1 + 1)).obj
          (mZ ⊗ mZ)).map ((f₁ ⊗ₘ g₁) ≫ (f₂ ⊗ₘ g₂)) = 0 := by
        rw [Functor.map_comp]
        simpa only [φ, ψ, TopCat.singularHomologyKunnethShortComplexMap_τ₂] using hMid0
      rw [← tensorHom_comp_tensorHom]
      exact h2m ▸ hMid0'
    have hProd0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)) = 0 := by
      let u : mZ ⊗ mZ ⟶ mZ := (λ_ mZ).hom
      have hNat := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).map u).naturality
        ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂))
      rw [hProdTensor0, Limits.zero_comp] at hNat
      have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).map u).app
          (TopCat.of (classifyingSpace (Fin N → Kˣ)) ⊗ TopCat.of (classifyingSpace Kˣ))) :=
        inferInstance
      exact (cancel_epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).map u).app _)).mp
        (hNat.symm.trans Limits.comp_zero.symm)
    let prodMap (E : Type) [Field E] :
        TopCat.of (classifyingSpace ((Fin N → Eˣ) × Eˣ)) ⟶
          TopCat.of (classifyingSpace (Fin N → Eˣ)) ⊗ TopCat.of (classifyingSpace Eˣ) :=
      TopCat.ofHom (classifyingSpaceProdMap (Fin N → Eˣ) Eˣ)
    let compMap (E : Type) [Field E] :
        TopCat.of (classifyingSpace (Fin (N + 1) → Eˣ)) ⟶
          TopCat.of (classifyingSpace (Fin N → Eˣ)) ⊗ TopCat.of (classifyingSpace Eˣ) :=
      TopCat.ofHom (torusSnocEquiv Eˣ N).toMonoidHom.classifyingSpaceMap ≫ prodMap E
    have hProdFst (E : Type) [Field E] :
        prodMap E ≫ CartesianMonoidalCategory.fst _ _ =
          TopCat.ofHom (MonoidHom.fst (Fin N → Eˣ) Eˣ).classifyingSpaceMap := by
      ext x; exact congrArg Prod.fst (classifyingSpaceProdMap_apply (Fin N → Eˣ) Eˣ x)
    have hProdSnd (E : Type) [Field E] :
        prodMap E ≫ CartesianMonoidalCategory.snd _ _ =
          TopCat.ofHom (MonoidHom.snd (Fin N → Eˣ) Eˣ).classifyingSpaceMap := by
      ext x; exact congrArg Prod.snd (classifyingSpaceProdMap_apply (Fin N → Eˣ) Eˣ x)
    have hComm : TopCat.ofHom (torusMapOfRingHom (ι₂.comp ι₁) (N + 1)).classifyingSpaceMap ≫
          compMap L =
        compMap K ≫ ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)) := by
      apply CartesianMonoidalCategory.hom_ext
      · conv_rhs =>
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst]
          dsimp only [compMap]
          rw [Category.assoc, ← Category.assoc (prodMap K), hProdFst]
        simp only [compMap, Category.assoc, hProdFst, f₁, f₂, ← TopCat.ofHom_comp,
          ← MonoidHom.classifyingSpaceMap_comp]
        congr 2
      · conv_rhs =>
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd]
          dsimp only [compMap]
          rw [Category.assoc, ← Category.assoc (prodMap K), hProdSnd]
        simp only [compMap, Category.assoc, hProdSnd, g₁, g₂, ← TopCat.ofHom_comp,
          ← MonoidHom.classifyingSpaceMap_comp]
        congr 2
    have hIsoL : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        (compMap L)) := by
      change IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        (TopCat.ofHom (torusSnocEquiv Lˣ N).toMonoidHom.classifyingSpaceMap ≫ prodMap L))
      rw [Functor.map_comp]
      have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
            (TopCat.ofHom (torusSnocEquiv Lˣ N).toMonoidHom.classifyingSpaceMap)) := by
        refine ⟨⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
            (TopCat.ofHom (torusSnocEquiv Lˣ N).symm.toMonoidHom.classifyingSpaceMap), ?_, ?_⟩⟩
        · rw [← Functor.map_comp, ← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp,
            show (torusSnocEquiv Lˣ N).symm.toMonoidHom.comp (torusSnocEquiv Lˣ N).toMonoidHom =
              MonoidHom.id _ from MonoidHom.ext fun u ↦ (torusSnocEquiv Lˣ N).left_inv u,
            MonoidHom.classifyingSpaceMap_id]
          exact CategoryTheory.Functor.map_id _ _
        · rw [← Functor.map_comp, ← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp,
            show (torusSnocEquiv Lˣ N).toMonoidHom.comp (torusSnocEquiv Lˣ N).symm.toMonoidHom =
              MonoidHom.id _ from MonoidHom.ext fun p ↦ (torusSnocEquiv Lˣ N).right_inv p,
            MonoidHom.classifyingSpaceMap_id]
          exact CategoryTheory.Functor.map_id _ _
      have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
          (prodMap L)) :=
        TauCeti.isIso_singularHomologyMap_classifyingSpaceProdMap (Fin N → Lˣ) Lˣ ℤ (2 * m)
      exact IsIso.comp_isIso
    have hMapEq := congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map) hComm
    conv_lhs at hMapEq => rw [CategoryTheory.Functor.map_comp]
    conv_rhs at hMapEq => rw [CategoryTheory.Functor.map_comp, hProd0, Limits.comp_zero]
    exact (cancel_mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
      (compMap L))).mp (hMapEq.trans Limits.zero_comp.symm)

end EvenHomologyKilling

/-! ### 3. Odd Integral Cohomology Killing via Naturality of UCT -/

section OddCohomologyKilling

/-- **Odd Integral Cohomology Killing on Diagonal Tori**: for every finite field `K` and torus rank
`N : ℕ`, there exists a finite field extension `ι : K →+* L` such that
`(B(torusMapOfRingHom ι N))^* = 0 : H^{2m+1}(BT_N(L); ℤ) → H^{2m+1}(BT_N(K); ℤ)` for ALL `m : ℕ`
(and hence also on every finite Milnor stage `B_M(T_N(L)) → B_M(T_N(K))` in degrees `2m + 3 ≤ M`)
(`\label{thm:sct-toik-odd-cohom}`). -/
theorem exists_finiteField_ext_torus_oddCohomology_zero (K : Type) [Field K] [Finite K] (N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (ι : K →+* L),
      (∀ m : ℕ,
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) (2 * m + 1) = 0) ∧
      (∀ (M m : ℕ), 2 * m + 3 ≤ M →
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (classifyingStageMap (torusMapOfRingHom ι N) M)) (2 * m + 1) = 0) := by
  obtain ⟨L, _, _, ι, hEven⟩ := exists_finiteField_ext_torus_evenHomology_zero K N
  have hGlobal : ∀ m : ℕ,
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) (2 * m + 1) = 0 := by
    intro m
    let f : TopCat.of (classifyingSpace (Fin N → Kˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Lˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have _ : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj
          (TopCat.of (classifyingSpace (Fin N → Kˣ)))) :=
        Projective.of_iso ((TopCat.of (classifyingSpace (Fin N → Kˣ))).singularHomology₀Iso mZ).symm
          inferInstance
      have hBij := (TopCat.of (classifyingSpace (Fin N → Kˣ)))
        |>.singularKronecker_bijective_succ_of_projective_homology mZ mZ 0
      have hSubHom : Subsingleton ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj mZ).obj
          (TopCat.of (classifyingSpace (Fin N → Kˣ)))) ⟶ mZ) := ⟨fun g₁ g₂ ↦ by
        ext z
        have hz := card_units_nsmul_torus_singularHomology_eq_zero K N 0 z
        have hEq (g : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj mZ).obj
            (TopCat.of (classifyingSpace (Fin N → Kˣ)))) ⟶ mZ) : g z = 0 := by
          have h1 : (Nat.card Kˣ : ℤ) * (g z : ℤ) = 0 := by
            rw [← nsmul_eq_mul, ← map_nsmul, hz, map_zero]
          exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        exact (hEq g₁).trans (hEq g₂).symm⟩
      have _ : Subsingleton ((TopCat.of (classifyingSpace (Fin N → Kˣ))).singularCohomology
          mZ ℤ mZ 1) := hBij.1.subsingleton
      ext α
      exact Subsingleton.elim _ _
    · ext α
      have hKron0 : (TopCat.of (classifyingSpace (Fin N → Lˣ))).singularKronecker (R := mZ)
          (M := mZ) ℤ (2 * m + 1) α = 0 := by
        ext z
        have hz := card_units_nsmul_torus_singularHomology_eq_zero L N (2 * m) z
        have h1 : (Nat.card Lˣ : ℤ) *
            (((TopCat.of (classifyingSpace (Fin N → Lˣ))).singularKronecker (R := mZ)
              (M := mZ) ℤ (2 * m + 1) α) z : ℤ) = 0 := by
          rw [← nsmul_eq_mul, ← map_nsmul, hz, map_zero]
        exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      obtain ⟨e, he⟩ := ((TopCat.of (classifyingSpace (Fin N → Lˣ)))
        |>.exact_singularExtToCohomology_singularKronecker mZ mZ (2 * m) α).mp hKron0
      rw [← he, ← TopCat.singularExtToCohomology_naturality (R := mZ) (M := mZ) f (2 * m) e]
      have hf0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map f = 0 :=
        hEven m hm
      rw [hf0, Ext.mk₀_zero, Ext.zero_comp, map_zero]; rfl
  refine ⟨L, inferInstance, inferInstance, ι, hGlobal, fun M m hm ↦ ?_⟩
  have hSquare : TopCat.ofHom (classifyingStageMap (torusMapOfRingHom ι N) M) ≫
        TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M) =
      TopCat.ofHom (classifyingStageIncl (Fin N → Kˣ) M) ≫
        TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap := by
    apply TopCat.ext; intro x
    exact ContinuousMap.congr_fun (classifyingStageIncl_comp_map (torusMapOfRingHom ι N) M) x
  have _ : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M)) (2 * m + 1)) :=
    isIso_singularCohomologyMap_classifyingStageIncl (Fin N → Lˣ) ℤ ℤ (M := M) (q := 2 * m + 1) hm
  have hNat : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M)) (2 * m + 1) ≫
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageMap (torusMapOfRingHom ι N) M)) (2 * m + 1) = 0 := by
    rw [← TopCat.singularCohomologyMap_comp, hSquare, TopCat.singularCohomologyMap_comp,
      hGlobal m, Limits.zero_comp]
  exact (cancel_epi (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M)) (2 * m + 1))).mp
    (hNat.trans Limits.comp_zero.symm)

end OddCohomologyKilling

/-! ### 4. Adams-Power Matching of `brauerLiftHom` Across Finite Field Extensions -/

section BrauerLiftMatching

/-- For any finite field embedding `ι : K →+* L` and rank `N : ℕ`, there exist a ring embedding
`e : AlgebraicClosure K →+* AlgebraicClosure L` extending `ι` and a positive integer `a ≥ 1` such
that:
1. `(brauerLiftHom L (Units.map e.toMonoidHom ζ)) ^ a = brauerLiftHom K ζ` for every root of unity
   `ζ : (AlgebraicClosure K)ˣ` of order dividing `|K|^(max N 1)! - 1` (in particular every
   eigenvalue of every `g : GL (Fin N) K`);
2. `(brauerCircleChar L (Units.map ι.toMonoidHom u)) ^ a = brauerCircleChar K u` for all `u : Kˣ`
(`\label{thm:sct-toik-brauer-match}`). -/
theorem exists_adamsPow_brauerLiftHom_eq (K L : Type) [Field K] [Finite K] [Field L] [Finite L]
    (ι : K →+* L) (N : ℕ) :
    ∃ (e : AlgebraicClosure K →+* AlgebraicClosure L) (a : ℕ),
      1 ≤ a ∧
      e.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp ι ∧
      (∀ ζ : (AlgebraicClosure K)ˣ,
        ζ ^ ((Nat.card K) ^ (Nat.factorial (max N 1)) - 1) = 1 →
        (brauerLiftHom L (Units.map e.toMonoidHom ζ)) ^ a = brauerLiftHom K ζ) ∧
      (∀ u : Kˣ, (brauerCircleChar L (Units.map ι.toMonoidHom u)) ^ a =
        brauerCircleChar K u) := by
  let _ : Algebra K L := ι.toAlgebra
  let _ : Algebra K (AlgebraicClosure L) := ((algebraMap L (AlgebraicClosure L)).comp ι).toAlgebra
  let eAlg : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let e : AlgebraicClosure K →+* AlgebraicClosure L := eAlg.toRingHom
  have heComp : e.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp ι := eAlg.comp_algebraMap
  set D : ℕ := (Nat.card K) ^ (Nat.factorial (max N 1)) - 1
  have hQ : 2 ≤ Nat.card K := by
    have _ : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hDpos : 1 ≤ D := by
    have h1 : 1 ≤ Nat.factorial (max N 1) := Nat.factorial_pos _
    have h2 : 2 ≤ (Nat.card K) ^ (Nat.factorial (max N 1)) :=
      le_trans hQ (Nat.le_self_pow (by omega) _)
    omega
  let H : Subgroup (AlgebraicClosure K)ˣ :=
    { carrier := {x | x ^ D = 1}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ D = 1; rw [mul_pow, ha, hb, mul_one]
      one_mem' := one_pow D
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ ^ D = 1; rw [inv_pow, ha, inv_one] }
  have hHfin : Finite H := by
    classical
    let P : Polynomial (AlgebraicClosure K) := Polynomial.X ^ D - 1
    have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
    refine Finite.of_injective
      (fun x : H ↦ (⟨(x.1 : AlgebraicClosure K), by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
          Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        have hx : (x.1 : (AlgebraicClosure K)ˣ) ^ D = 1 := x.2
        have hval := congrArg Units.val hx
        simp only [Units.val_pow_eq_pow_val, Units.val_one] at hval
        exact sub_eq_zero.mpr hval⟩ : (P.roots.toFinset : Set (AlgebraicClosure K)))) ?_
    intro x y hxy
    exact Subtype.ext (Units.ext (congrArg Subtype.val hxy))
  have _ : Fintype H := Fintype.ofFinite H
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := H)
  let χ₁ : H →* ℂˣ := (brauerLiftHom K).comp H.subtype
  let χ₂ : H →* ℂˣ := ((brauerLiftHom L).comp (Units.map e.toMonoidHom)).comp H.subtype
  have hχ₁Inj : Function.Injective χ₁ :=
    (brauerLiftHom_injective K).comp Subtype.val_injective
  have hχ₂Inj : Function.Injective χ₂ :=
    ((brauerLiftHom_injective L).comp (Units.map_injective e.injective)).comp Subtype.val_injective
  set m := orderOf g₀
  have hmpos : 0 < m := orderOf_pos g₀
  have hord₁ : orderOf (χ₁ g₀) = m := orderOf_injective χ₁ hχ₁Inj g₀
  have hord₂ : orderOf (χ₂ g₀) = m := orderOf_injective χ₂ hχ₂Inj g₀
  have hmem : χ₁ g₀ ∈ Subgroup.zpowers (χ₂ g₀) := by
    classical
    have _ : Finite (Subgroup.zpowers (χ₂ g₀)) := by
      refine Finite.of_surjective (fun i : Fin m ↦
        (⟨(χ₂ g₀) ^ (i : ℕ), ⟨i, zpow_natCast _ _⟩⟩ : Subgroup.zpowers (χ₂ g₀))) ?_
      rintro ⟨z, hz⟩
      obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have hnn : 0 ≤ r % (m : ℤ) := Int.emod_nonneg r (Int.natCast_ne_zero.mpr hmpos.ne')
      have hlt : (r % (m : ℤ)).toNat < m := by
        have hltz : r % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos r (Int.natCast_pos.mpr hmpos)
        omega
      refine ⟨⟨(r % (m : ℤ)).toNat, hlt⟩, Subtype.ext ?_⟩
      change (χ₂ g₀) ^ (r % (m : ℤ)).toNat = (χ₂ g₀) ^ r
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord₂, Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq r m
    have _ : Fintype (Subgroup.zpowers (χ₂ g₀)) := Fintype.ofFinite _
    let P : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C 1
    have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hmpos 1
    let fZ : Subgroup.zpowers (χ₂ g₀) → ℂ := fun z ↦ (z.1 : ℂ)
    have hfZ : Function.Injective fZ := fun x y h ↦ Subtype.ext (Units.ext h)
    have hIm : Finset.image fZ Finset.univ ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp w.2
      have hpow : (w.1 : ℂˣ) ^ m = 1 := by
        rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hord₂,
          pow_orderOf_eq_one, one_zpow]
      have hval := congrArg Units.val hpow
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at hval
      exact sub_eq_zero.mpr hval
    have hCardLe : P.roots.toFinset.card ≤ m :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P)
        (by rw [Polynomial.natDegree_X_pow_sub_C]))
    have hCardZ : (Finset.image fZ Finset.univ).card = m := by
      rw [Finset.card_image_of_injective _ hfZ, Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_zpowers, hord₂]
    have hEqFin : Finset.image fZ Finset.univ = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hIm (by rw [hCardZ]; exact hCardLe)
    have h1Mem : ((χ₁ g₀ : ℂˣ) : ℂ) ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hpow : (χ₁ g₀) ^ m = 1 := by rw [← hord₁, pow_orderOf_eq_one]
      have hval := congrArg Units.val hpow
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at hval
      exact sub_eq_zero.mpr hval
    rw [← hEqFin, Finset.mem_image] at h1Mem
    obtain ⟨w, _, hw⟩ := h1Mem
    have hweq : w.1 = χ₁ g₀ := Units.ext hw
    exact hweq ▸ w.2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  let a : ℕ := (k % (m : ℤ)).toNat + m
  have ha1 : 1 ≤ a := by omega
  have hga : (χ₂ g₀) ^ a = χ₁ g₀ := by
    have hmod : (a : ℤ) % (m : ℤ) = k % (m : ℤ) := by
      have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hmpos.ne')
      have hcast : (a : ℤ) = k % (m : ℤ) + (m : ℤ) := by
        simp only [a, Nat.cast_add, Int.toNat_of_nonneg hnn]
      rw [hcast, Int.add_emod_right, Int.emod_emod]
    rw [← zpow_natCast, ← hk, zpow_eq_zpow_iff_modEq, hord₂]
    exact hmod
  have hAll : ∀ x : H, (χ₂ x) ^ a = χ₁ x := fun x ↦ by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ x)
    rw [map_zpow, map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hga]
  refine ⟨e, a, ha1, heComp, fun ζ hζ ↦ hAll ⟨ζ, hζ⟩, fun u ↦ ?_⟩
  apply Subtype.ext
  have huD : (Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom u) ^ D = 1 := by
    have hK1 : Nat.card K - 1 ∣ D := by
      have h2 := Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 (Nat.factorial (max N 1))
      simpa only [one_pow] using h2
    obtain ⟨t, ht⟩ := hK1
    rw [ht, pow_mul, ← map_pow]
    classical
    have _ : Fintype K := Fintype.ofFinite K
    have hu1 : u ^ (Nat.card K - 1) = 1 := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_units]; exact pow_card_eq_one
    rw [hu1, map_one, one_pow]
  have hMatch := hAll ⟨Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom u, huD⟩
  have hMapEq : Units.map e.toMonoidHom
      (Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom u) =
      Units.map (algebraMap L (AlgebraicClosure L)).toMonoidHom (Units.map ι.toMonoidHom u) := by
    ext
    change e (algebraMap K (AlgebraicClosure K) (u : K)) =
      algebraMap L (AlgebraicClosure L) (ι (u : K))
    exact congrArg (fun f : K →+* AlgebraicClosure L ↦ f (u : K)) heComp
  have hval := congrArg Units.val hMatch
  simp only [χ₁, χ₂, MonoidHom.comp_apply, Subgroup.coe_subtype, Units.val_pow_eq_pow_val,
    hMapEq] at hval
  change ((brauerCircleChar L (Units.map ι.toMonoidHom u) ^ a : Circle) : ℂ) =
    (brauerCircleChar K u : ℂ)
  rw [Circle.coe_pow]
  exact hval

end BrauerLiftMatching

/-! ### 5. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `TorusOddKill`:
1. `ZMod 3` admits a finite field extension `L` of cardinality `3 ^ 2 = 9`;
2. `|𝔽₃ˣ|² = 4 ∣ 8 = |𝔽₉ˣ|`, whereas `|𝔽₃ˣ|² = 4 ∤ 2 = |𝔽₃ˣ|`
(`\label{prop:sct-toik-ground}`). -/
theorem ground_and_sharpness_torusOddIntKill :
    (∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : ZMod 3 →+* L),
      Nat.card L = 9) ∧
    (Nat.card (ZMod 3)ˣ * Nat.card (ZMod 3)ˣ ∣ (3 ^ 2 - 1)) ∧
    ¬ (Nat.card (ZMod 3)ˣ * Nat.card (ZMod 3)ˣ ∣ Nat.card (ZMod 3)ˣ) := by
  obtain ⟨L, _, _, ι, hcard⟩ := exists_finiteField_ext_card_pow (ZMod 3) (d := 2) (by omega)
  have h3 : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have h3u : Nat.card (ZMod 3)ˣ = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  refine ⟨⟨L, inferInstance, inferInstance, ι, by rw [hcard, h3]; norm_num⟩,
    by rw [h3u]; decide, by rw [h3u]; decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusOddKill
