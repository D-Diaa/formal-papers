/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.JLineDeformation

import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Etale.Purity
import TauCeti.RingTheory.Flat.Fiber.Basic
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Unramified.Fiber

/-!
# Étaleness of the Modular `j`-Invariant Map Away from `j ∈ {0, 1728}`

Using the all-characteristic dual-number lifting and rigidity theorems of `JLineDeformation`, this
module proves that the `j`-invariant map from `Y₁(L)` (`4 ≤ L`) over
`R := Localization.Away (L : ℤ)` to `𝔸¹_j` is finite, flat, formally unramified, and hence étale
away from `j * (j - 1728)` (`etale_y1JAlgHom_away`), together with arbitrary base-change étaleness
(`finite_and_etale_y1CoordRing_baseChange`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), §§2.2, 4.7, 8.2.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics **349**, Springer (1973), II–IV.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial TensorProduct
open TauCeti TauCeti.AlgebraicGeometry
open scoped DualNumber

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

section EtaleOverJLine

/-- Base-change equivalence for `Y1CoordRing` over polynomial rings:
`S[X] ⊗[R[X]] Y1CoordRing R L ≃ₐ[S[X]] Y1CoordRing S L`. -/
theorem exists_y1CoordRingBaseChangeOverPolyEquiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    let _ : Algebra R[X] S[X] := Polynomial.algebra R S
    let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    ∃ e : S[X] ⊗[R[X]] Y1CoordRing R L ≃ₐ[S[X]] Y1CoordRing S L,
      ∀ p y, e (p ⊗ₜ[R[X]] y) =
        y1JAlgHom S L p * y1CoordRingMap (algebraMap R S) L h4 y := by
  let _ : Algebra R[X] S[X] := Polynomial.algebra R S
  let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
  let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
  let _ : Algebra R (Y1CoordRing S L) :=
    ((algebraMap S (Y1CoordRing S L)).comp (algebraMap R S)).toAlgebra
  have _ : IsScalarTower R S (Y1CoordRing S L) := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R R[X] (Y1CoordRing R L) :=
    IsScalarTower.of_algebraMap_eq' (y1JAlgHom R L).comp_algebraMap.symm
  have _ : IsScalarTower R R[X] S[X] :=
    IsScalarTower.of_algebraMap_eq' (by ext r; simp [RingHom.algebraMap_toAlgebra])
  have _ : IsScalarTower R S[X] (Y1CoordRing S L) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext r
      change algebraMap R (Y1CoordRing S L) r = y1JAlgHom S L (C (algebraMap R S r))
      rw [← Polynomial.algebraMap_eq, (y1JAlgHom S L).commutes,
        ← IsScalarTower.algebraMap_apply R S (Y1CoordRing S L)])
  let _ : Algebra R[X] (Y1CoordRing S L) :=
    ((y1JAlgHom S L).toRingHom.comp (Polynomial.mapRingHom (algebraMap R S))).toAlgebra
  have _ : IsScalarTower R[X] S[X] (Y1CoordRing S L) := IsScalarTower.of_algebraMap_eq' rfl
  let yMap : Y1CoordRing R L →ₐ[R[X]] Y1CoordRing S L :=
    { toRingHom := y1CoordRingMap (algebraMap R S) L h4
      commutes' := fun p ↦ congrArg (fun g : R[X] →+* Y1CoordRing S L ↦ g p)
        (y1CoordRingMap_comp_y1JAlgHom (algebraMap R S) L h4) }
  let fwd : S[X] ⊗[R[X]] Y1CoordRing R L →ₐ[S[X]] Y1CoordRing S L :=
    Algebra.TensorProduct.lift (Algebra.ofId S[X] (Y1CoordRing S L)) yMap
      (fun _ _ ↦ Commute.all _ _)
  let sToT : S →ₐ[R] S[X] ⊗[R[X]] Y1CoordRing R L :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := R[X]) (A := S[X])
          (B := Y1CoordRing R L)).comp C
      commutes' := fun r ↦ by
        change (C (algebraMap R S r) : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) =
          algebraMap R (S[X] ⊗[R[X]] Y1CoordRing R L) r
        rw [IsScalarTower.algebraMap_apply R R[X] (S[X] ⊗[R[X]] Y1CoordRing R L),
          IsScalarTower.algebraMap_apply R[X] S[X] (S[X] ⊗[R[X]] Y1CoordRing R L)]
        change (C (algebraMap R S r) : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) =
          (Polynomial.map (algebraMap R S) (C r)) ⊗ₜ[R[X]] (1 : Y1CoordRing R L)
        rw [Polynomial.map_C] }
  let yToT : Y1CoordRing R L →ₐ[R] S[X] ⊗[R[X]] Y1CoordRing R L :=
    (Algebra.TensorProduct.includeRight (R := R[X]) (A := S[X])
      (B := Y1CoordRing R L)).restrictScalars R
  let bwd0 : S ⊗[R] Y1CoordRing R L →ₐ[R] S[X] ⊗[R[X]] Y1CoordRing R L :=
    Algebra.TensorProduct.lift sToT yToT (fun _ _ ↦ Commute.all _ _)
  let eBC := y1CoordRingBaseChangeEquiv R S L h4 hLR
  let bwd_ring : Y1CoordRing S L →+* S[X] ⊗[R[X]] Y1CoordRing R L :=
    bwd0.toRingHom.comp eBC.symm.toRingHom
  have hbwd_comm : ∀ p : S[X],
      bwd_ring (y1JAlgHom S L p) = p ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    | monomial n s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
        (y1JAlgHom S L).commutes, y1JAlgHom_X, map_mul, map_pow]
      have hs : eBC.symm (algebraMap S (Y1CoordRing S L) s) = s ⊗ₜ[R] (1 : Y1CoordRing R L) := by
        apply eBC.injective
        rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, mul_one]
      have hj : eBC.symm (y1JInvariant S L) = 1 ⊗ₜ[R] y1JInvariant R L := by
        apply eBC.injective
        rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul,
          y1CoordRingMap_y1JInvariant]
      change bwd0 (eBC.symm (algebraMap S _ s)) * bwd0 (eBC.symm (y1JInvariant S L)) ^ n = _
      rw [hs, hj]
      simp only [bwd0, Algebra.TensorProduct.lift_tmul, sToT, yToT, AlgHom.coe_mk,
        RingHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, map_one, mul_one, one_mul]
      have hX : ((1 : S[X]) ⊗ₜ[R[X]] y1JInvariant R L) =
          (X : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := by
        have h1 : y1JInvariant R L = algebraMap R[X] (Y1CoordRing R L) X := (y1JAlgHom_X R L).symm
        rw [h1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
        change (Polynomial.map (algebraMap R S) X) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) = _
        rw [Polynomial.map_X]
      rw [hX]
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← mul_assoc, ih, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_assoc]
  let bwd : Y1CoordRing S L →ₐ[S[X]] S[X] ⊗[R[X]] Y1CoordRing R L :=
    { toRingHom := bwd_ring, commutes' := hbwd_comm }
  refine ⟨AlgEquiv.ofAlgHom fwd bwd ?_ ?_, fun p y ↦ by
    change fwd (p ⊗ₜ[R[X]] y) = _
    rw [Algebra.TensorProduct.lift_tmul]
    rfl⟩
  · apply AlgHom.toRingHom_injective; apply RingHom.ext; intro y0
    obtain ⟨t, rfl⟩ := eBC.surjective y0
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul s y =>
      change fwd (bwd0 (eBC.symm (eBC (s ⊗ₜ[R] y)))) = eBC (s ⊗ₜ[R] y)
      rw [AlgEquiv.symm_apply_apply, y1CoordRingBaseChangeEquiv_tmul]
      simp only [bwd0, Algebra.TensorProduct.lift_tmul, map_mul, sToT, yToT, AlgHom.coe_mk,
        RingHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, fwd, yMap, map_one, one_mul]
      change Algebra.TensorProduct.lift (Algebra.ofId S[X] (Y1CoordRing S L)) yMap _
          ((C s : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L)) *
          y1CoordRingMap (algebraMap R S) L h4 y = _
      rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, map_one, mul_one]
      exact congrArg (· * _) ((y1JAlgHom S L).commutes s)
  · apply Algebra.TensorProduct.ext'; intro p y
    change bwd (fwd (p ⊗ₜ[R[X]] y)) = p ⊗ₜ[R[X]] y
    have hfwd : fwd (p ⊗ₜ[R[X]] y) =
        y1JAlgHom S L p * y1CoordRingMap (algebraMap R S) L h4 y := by
      simp only [fwd, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, yMap, AlgHom.coe_mk]
      rfl
    rw [hfwd, map_mul,
      show bwd (y1JAlgHom S L p) = p ⊗ₜ[R[X]] (1 : Y1CoordRing R L) from bwd.commutes p]
    have hy : bwd (y1CoordRingMap (algebraMap R S) L h4 y) = (1 : S[X]) ⊗ₜ[R[X]] y := by
      have h1 : eBC.symm (y1CoordRingMap (algebraMap R S) L h4 y) = 1 ⊗ₜ[R] y := by
        apply eBC.injective
        rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
      change bwd0 (eBC.symm _) = _
      rw [h1]; simp [bwd0, sToT, yToT]
    rw [hy]
    change (p ⊗ₜ[R[X]] (1 : Y1CoordRing R L)) * ((1 : S[X]) ⊗ₜ[R[X]] y) = p ⊗ₜ[R[X]] y
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Helper: localizing a finite `S[X]`-algebra `Y₁(L)_S` away from `d` remains module-finite. -/
private theorem moduleFinite_localizationAway_y1 {S : Type} [CommRing S] (L : ℕ) [NeZero L]
    (hfin : (y1JAlgHom S L).toRingHom.Finite) (d : S[X]) :
    let Ad := Localization.Away d
    let Bd := Localization.Away (y1JAlgHom S L d)
    let _ : Algebra Ad Bd :=
      (IsLocalization.Away.map Ad Bd (y1JAlgHom S L).toRingHom d).toAlgebra
    Module.Finite Ad Bd := by
  intro Ad Bd _
  classical
  let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
  have _ : Module.Finite S[X] (Y1CoordRing S L) := RingHom.finite_algebraMap.mp hfin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S[X]) (M := Y1CoordRing S L)
  refine Module.finite_def.mpr ⟨s.image (algebraMap (Y1CoordRing S L) Bd), ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨y, t⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (y1JAlgHom S L d)) x
  obtain ⟨n, hn⟩ := t.2
  rw [← hn] at hy
  have hy_mem : y ∈ Submodule.span S[X] (s : Set (Y1CoordRing S L)) := hs.symm ▸ Submodule.mem_top
  have hmap_mem : algebraMap (Y1CoordRing S L) Bd y ∈
      Submodule.span Ad (↑(s.image (algebraMap (Y1CoordRing S L) Bd)) : Set Bd) := by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun p a _ ha ↦ by
        have hsm : algebraMap (Y1CoordRing S L) Bd (p • a) =
            algebraMap S[X] Ad p • algebraMap (Y1CoordRing S L) Bd a := by
          change algebraMap (Y1CoordRing S L) Bd (y1JAlgHom S L p * a) =
            IsLocalization.Away.map Ad Bd (y1JAlgHom S L).toRingHom d (algebraMap S[X] Ad p) *
              algebraMap (Y1CoordRing S L) Bd a
          rw [map_mul, IsLocalization.Away.map, IsLocalization.map_eq]; rfl
        rw [hsm]; exact Submodule.smul_mem _ _ ha) hy_mem
    intro a ha
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  have hdn_unit : IsUnit (algebraMap S[X] Ad (d ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Ad) d).pow n
  have hx_eq : x = (↑hdn_unit.unit⁻¹ : Ad) • algebraMap (Y1CoordRing S L) Bd y := by
    change x = IsLocalization.Away.map Ad Bd (y1JAlgHom S L).toRingHom d (↑hdn_unit.unit⁻¹ : Ad) *
      algebraMap (Y1CoordRing S L) Bd y
    have hmul :
        IsLocalization.Away.map Ad Bd (y1JAlgHom S L).toRingHom d (algebraMap S[X] Ad (d ^ n)) =
          algebraMap (Y1CoordRing S L) Bd (y1JAlgHom S L d ^ n) := by
      rw [IsLocalization.Away.map, IsLocalization.map_eq, map_pow]; rfl
    have hcancel :
        IsLocalization.Away.map Ad Bd (y1JAlgHom S L).toRingHom d (↑hdn_unit.unit⁻¹ : Ad) *
          algebraMap (Y1CoordRing S L) Bd (y1JAlgHom S L d ^ n) = 1 := by
      rw [← hmul, ← map_mul, hdn_unit.val_inv_mul, map_one]
    calc x = 1 * x := (one_mul x).symm
      _ = (IsLocalization.Away.map Ad Bd (y1JAlgHom S L).toRingHom d (↑hdn_unit.unit⁻¹ : Ad) *
            algebraMap (Y1CoordRing S L) Bd (y1JAlgHom S L d ^ n)) * x := by rw [hcancel]
      _ = IsLocalization.Away.map Ad Bd (y1JAlgHom S L).toRingHom d (↑hdn_unit.unit⁻¹ : Ad) *
            (x * algebraMap (Y1CoordRing S L) Bd (y1JAlgHom S L d ^ n)) := by ring
      _ = _ := by rw [hy]
  rw [hx_eq]
  exact Submodule.smul_mem _ _ hmap_mem

private theorem isReduced_of_localization {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced A] (M : Submonoid A) [IsLocalization M B] : IsReduced B := by
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj M x
  have hpow : algebraMap A B (a ^ n) = 0 := by
    rw [map_pow, ← ha, mul_pow, hn, zero_mul]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M B (a ^ n)).mp hpow
  have hta : (t * a) ^ (n + 1) = 0 := by
    rw [pow_succ, mul_pow]
    calc (t : A) ^ n * a ^ n * ((t : A) * a) = (t : A) ^ n * ((t : A) * a ^ n) * a := by ring
      _ = 0 := by rw [ht, mul_zero, zero_mul]
  have hta0 : (t : A) * a = 0 := IsReduced.eq_zero _ ⟨n + 1, hta⟩
  have ha0 : algebraMap A B a = 0 := by
    have h1 := congrArg (algebraMap A B) hta0
    rw [map_mul, map_zero] at h1
    exact (IsLocalization.map_units B t).mul_left_cancel (h1.trans (mul_zero _).symm)
  rw [ha0] at ha
  exact (IsLocalization.map_units B s).mul_right_cancel (ha.trans (zero_mul _).symm)

private theorem isUnit_dualNumber_of_fst_ne {Ω : Type} [Field Ω] {x : DualNumber Ω}
    (hx : x.fst ≠ 0) : IsUnit x := by
  refine ⟨⟨x, TrivSqZeroExt.inl x.fst⁻¹ - TrivSqZeroExt.inr (x.snd * x.fst⁻¹ ^ 2), ?_, ?_⟩, rfl⟩
  · ext
    · simp [hx]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, sub_zero, zero_sub, TrivSqZeroExt.snd_one]
      field_simp [hx]
      ring
  · ext
    · simp [hx]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, sub_zero, zero_sub, TrivSqZeroExt.snd_one]
      field_simp [hx]
      ring

/-- Over an algebraically closed field `Ω` with `IsUnit (L : Ω)` (`4 ≤ L`), the localization
`(Y1CoordRing Ω L)[(j(j - 1728))⁻¹]` is torsion-free, hence flat, over `Ω[X][(X(X - 1728))⁻¹]`. -/
private theorem flat_y1CoordRing_away_algClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLΩ : IsUnit (L : Ω))
    (hfin : (y1JAlgHom Ω L).toRingHom.Finite) :
    let d : Polynomial Ω := X * (X - 1728)
    let Ad := Localization.Away d
    let Bd := Localization.Away (y1JAlgHom Ω L d)
    let _ : Algebra Ad Bd :=
      (IsLocalization.Away.map Ad Bd (y1JAlgHom Ω L).toRingHom d).toAlgebra
    Module.Flat Ad Bd := by
  intro d Ad Bd _
  have _ : IsDomain Ad := IsLocalization.isDomain_localization (M := Submonoid.powers d) (by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (mul_ne_zero Polynomial.X_ne_zero
      (sub_ne_zero.mpr fun h ↦ by
        have hdeg := congrArg Polynomial.natDegree h
        simp at hdeg))))
  have _ : IsPrincipalIdealRing Ad :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers d)
  have _ : Algebra.Smooth Ω (Y1CoordRing Ω L) := smooth_y1CoordRing_of_isUnit Ω L h4 hLΩ
  have _ : IsReduced (Y1CoordRing Ω L) := TauCeti.isReduced_of_smooth Ω (Y1CoordRing Ω L)
  have _ : IsReduced Bd := isReduced_of_localization (Submonoid.powers (y1JAlgHom Ω L d))
  have _ : IsNoetherianRing (Polynomial Ω) := inferInstance
  have _ : IsNoetherianRing Ad :=
    IsLocalization.isNoetherianRing (Submonoid.powers d) Ad inferInstance
  have hfin_Ad : Module.Finite Ad Bd := moduleFinite_localizationAway_y1 L hfin d
  have _ : IsNoetherianRing Bd := isNoetherian_of_tower Ad inferInstance
  -- Show `Bd` is torsion-free over the PID `Ad`: no minimal prime `𝔮` of `Bd` can contract to a
  -- nonzero prime of `Ad`, otherwise `Bd_𝔮 ≃ Ω`, contradicting `exists_dualNumber_lift_j_add_eps`.
  have htf : Module.IsTorsionFree Ad Bd := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a b hab ↦ ?_
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    right
    -- Since `Bd` is reduced, it suffices to show `b ∈ 𝔮` for every minimal prime `𝔮` of `Bd`.
    have hb_nil : b ∈ nilradical Bd := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro 𝔮 h𝔮
      have h𝔮_prime : 𝔮.IsPrime := h𝔮.1.1
      have hprod : algebraMap Ad Bd a * b ∈ 𝔮 := by
        rw [← Algebra.smul_def, hab]; exact 𝔮.zero_mem
      refine (h𝔮_prime.mem_or_mem hprod).resolve_left fun ha𝔮 ↦ ?_
      -- Suppose `algebraMap Ad Bd a ∈ 𝔮` with `a ≠ 0`; deduce a contradiction.
      let p₀ : Ideal Ad := 𝔮.comap (algebraMap Ad Bd)
      have hp₀_prime : p₀.IsPrime := Ideal.IsPrime.comap _
      have hp₀_ne_bot : p₀ ≠ ⊥ := fun hbot ↦ ha0 (by
        have : a ∈ (⊥ : Ideal Ad) := hbot ▸ ha𝔮
        exact Ideal.mem_bot.mp this)
      have hp₀_max : p₀.IsMaximal := hp₀_prime.isMaximal hp₀_ne_bot
      have h𝔮_max : 𝔮.IsMaximal := by
        have _ : Algebra.IsIntegral Ad Bd := Algebra.IsIntegral.of_finite Ad Bd
        exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap Ad Bd)
          (fun x ↦ Algebra.IsIntegral.isIntegral x) 𝔮 hp₀_max
      -- Since `Bd` is reduced and `𝔮` is minimal, `Bd_𝔮` has unique prime `⊥`, hence max = `⊥`.
      let Bd𝔮 := Localization.AtPrime 𝔮
      have hnil_bot : nilradical Bd𝔮 = ⊥ := by
        have _ : IsReduced Bd𝔮 := isReduced_of_localization 𝔮.primeCompl
        exact nilradical_eq_zero Bd𝔮
      have hmax_eq_bot : IsLocalRing.maximalIdeal Bd𝔮 = ⊥ := by
        rw [← hnil_bot, nilradical, Ideal.radical_eq_sInf, le_antisymm_iff]
        refine ⟨le_sInf fun P ⟨_, hP⟩ ↦ ?_,
          sInf_le ⟨bot_le, (IsLocalRing.maximalIdeal.isMaximal Bd𝔮).isPrime⟩⟩
        have hle_q : P.comap (algebraMap Bd Bd𝔮) ≤ 𝔮 := fun x hx ↦ by
          by_contra hx'
          have hu : IsUnit (algebraMap Bd Bd𝔮 x) :=
            IsLocalization.map_units Bd𝔮 (⟨x, hx'⟩ : 𝔮.primeCompl)
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hx hu)
        have hcomap : P.comap (algebraMap Bd Bd𝔮) = 𝔮 :=
          le_antisymm hle_q (h𝔮.2 ⟨hP.comap _, bot_le⟩ hle_q)
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.map_le_iff_le_comap.mpr hcomap.ge
      -- Since `Ω` is algebraically closed and `p₀ ≠ ⊥`, `q₀ := p₀ ∩ Ω[X]` contains `X - C j₀`.
      have _ : Field (Ad ⧸ p₀) := Ideal.Quotient.field p₀
      have _ : Field (Bd ⧸ 𝔮) := Ideal.Quotient.field 𝔮
      let q₀ : Ideal (Polynomial Ω) := p₀.comap (algebraMap (Polynomial Ω) Ad)
      have hq₀_prime : q₀.IsPrime := Ideal.IsPrime.comap _
      have hq₀_ne : q₀ ≠ ⊥ := by
        intro hbot
        obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj (Submonoid.powers d) a
        obtain ⟨n, hn⟩ := s.2
        have hp_mem : p ∈ q₀ := by
          change algebraMap (Polynomial Ω) Ad p ∈ p₀
          rw [← hp]
          exact p₀.mul_mem_right _ ha𝔮
        rw [hbot, Ideal.mem_bot] at hp_mem
        rw [hp_mem, map_zero, ← hn] at hp
        have hdn : algebraMap (Polynomial Ω) Ad (d ^ n) ≠ 0 := by
          rw [map_pow]
          exact ((IsLocalization.Away.algebraMap_isUnit (S := Ad) d).pow n).ne_zero
        exact ha0 ((mul_eq_zero.mp hp).resolve_right hdn)
      have hq₀_max : q₀.IsMaximal := hq₀_prime.isMaximal hq₀_ne
      obtain ⟨g, hg_span⟩ := IsPrincipalIdealRing.principal q₀
      have hg_ne0 : g ≠ 0 := fun h0 ↦ hq₀_ne (by rw [hg_span, h0]; exact Ideal.span_singleton_zero)
      have hspan : Ideal.span {g} = q₀ := hg_span.symm
      have hg_irr : Irreducible g :=
        ((Ideal.span_singleton_prime hg_ne0).mp (by rwa [hspan])).irreducible
      obtain ⟨j₁, hj₁_root⟩ := IsAlgClosed.exists_root g (by
        have hne : g ≠ 0 := hg_irr.ne_zero
        have hpos : 0 < g.natDegree := by
          by_contra h0
          have hdeg0 : g.natDegree = 0 := by omega
          have hc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hc0 : g.coeff 0 ≠ 0 := fun h ↦ hne (by rw [hc, h, map_zero])
          exact hg_irr.not_isUnit (by rw [hc]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
        rw [Polynomial.degree_eq_natDegree hne]; exact_mod_cast hpos.ne')
      have hXg : Polynomial.X - Polynomial.C j₁ ∣ g := Polynomial.dvd_iff_isRoot.mpr hj₁_root
      obtain ⟨q_fac, hq_fac⟩ := hXg
      have hq_unit : IsUnit q_fac := by
        rcases hg_irr.isUnit_or_isUnit hq_fac with hlin | hu
        · exfalso
          have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hlin
          have hdeg1 : (Polynomial.X - Polynomial.C j₁).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C j₁
          omega
        · exact hu
      have hX_sub_mem : Polynomial.X - Polynomial.C j₁ ∈ q₀ := by
        rw [hg_span, Ideal.mem_span_singleton]
        exact ⟨↑hq_unit.unit⁻¹, by
          rw [hq_fac, mul_assoc, hq_unit.mul_val_inv, mul_one]⟩
      have hX_eq_j₁ : Ideal.Quotient.mk p₀ (algebraMap (Polynomial Ω) Ad Polynomial.X) =
          algebraMap Ω (Ad ⧸ p₀) j₁ := by
        rw [← sub_eq_zero]
        have h1 : algebraMap Ω (Ad ⧸ p₀) j₁ =
            Ideal.Quotient.mk p₀ (algebraMap (Polynomial Ω) Ad (Polynomial.C j₁)) := rfl
        rw [h1, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hX_sub_mem
      have hAdQ_surj : Function.Surjective (algebraMap Ω (Ad ⧸ p₀)) := by
        intro z
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj (Submonoid.powers d) u
        obtain ⟨n, hn⟩ := s.2
        rw [← hn] at hp
        have heval : ∀ r : Polynomial Ω, Ideal.Quotient.mk p₀ (algebraMap (Polynomial Ω) Ad r) =
            algebraMap Ω (Ad ⧸ p₀) (r.eval j₁) := fun r ↦ by
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
              hX_eq_j₁, map_mul, map_pow]
            rfl
        have hdn_ne : (d.eval j₁) ^ n ≠ 0 := by
          intro h0
          have h0' : Ideal.Quotient.mk p₀ (algebraMap (Polynomial Ω) Ad (d ^ n)) = 0 := by
            rw [heval, Polynomial.eval_pow, h0, map_zero]
          have hu : IsUnit (Ideal.Quotient.mk p₀ (algebraMap (Polynomial Ω) Ad (d ^ n))) := by
            rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit (S := Ad) d).pow n).map _
          exact hu.ne_zero h0'
        refine ⟨p.eval j₁ / (d.eval j₁) ^ n, ?_⟩
        apply mul_right_cancel₀ (b := algebraMap Ω (Ad ⧸ p₀) ((d.eval j₁) ^ n))
          (fun h0 ↦ hdn_ne
            ((algebraMap Ω (Ad ⧸ p₀)).injective (h0.trans (map_zero _).symm)))
        rw [← map_mul, div_mul_cancel₀ _ hdn_ne, ← heval p, ← hp, map_mul, heval (d ^ n),
          Polynomial.eval_pow]
      -- Now `Bd ⧸ 𝔮` is finite over `Ad ⧸ p₀`, hence integral over `Ω`, so `Ω ≃ Bd ⧸ 𝔮`.
      have hBdQ_int : Algebra.IsIntegral Ω (Bd ⧸ 𝔮) := by
        let _ : Algebra (Ad ⧸ p₀) (Bd ⧸ 𝔮) :=
          (Ideal.quotientMap 𝔮 (algebraMap Ad Bd) (fun _ h ↦ h)).toAlgebra
        have hΩ_AdBd : ∀ c : Ω, algebraMap Ω Bd c = algebraMap Ad Bd (algebraMap Ω Ad c) :=
          fun c ↦ by
            rw [IsScalarTower.algebraMap_apply Ω (Polynomial Ω) Ad, Polynomial.algebraMap_eq]
            change algebraMap (Y1CoordRing Ω L) Bd (algebraMap Ω (Y1CoordRing Ω L) c) =
              IsLocalization.Away.map Ad Bd (y1JAlgHom Ω L).toRingHom d
                (algebraMap (Polynomial Ω) Ad (Polynomial.C c))
            rw [IsLocalization.Away.map, IsLocalization.map_eq]
            exact congrArg (algebraMap (Y1CoordRing Ω L) Bd)
              ((y1JAlgHom Ω L).commutes c).symm
        have _ : IsScalarTower Ω (Ad ⧸ p₀) (Bd ⧸ 𝔮) := IsScalarTower.of_algebraMap_eq fun c ↦ by
          change Ideal.Quotient.mk 𝔮 (algebraMap Ω Bd c) =
            Ideal.Quotient.mk 𝔮 (algebraMap Ad Bd (algebraMap Ω Ad c))
          rw [hΩ_AdBd c]
        have hAd_int : Algebra.IsIntegral Ω (Ad ⧸ p₀) := ⟨fun x ↦ by
          obtain ⟨c, rfl⟩ := hAdQ_surj x; exact isIntegral_algebraMap⟩
        have hBd_int : Algebra.IsIntegral (Ad ⧸ p₀) (Bd ⧸ 𝔮) := ⟨fun x ↦ by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          have _ : Algebra.IsIntegral Ad Bd := Algebra.IsIntegral.of_finite Ad Bd
          obtain ⟨P, hPm, hPe⟩ := Algebra.IsIntegral.isIntegral (R := Ad) y
          refine ⟨P.map (Ideal.Quotient.mk p₀), hPm.map _, ?_⟩
          have h1 := congrArg (Ideal.Quotient.mk 𝔮) hPe
          rw [map_zero] at h1
          rw [Polynomial.eval₂_map]
          have hcomp : (algebraMap (Ad ⧸ p₀) (Bd ⧸ 𝔮)).comp (Ideal.Quotient.mk p₀) =
              (Ideal.Quotient.mk 𝔮).comp (algebraMap Ad Bd) := by
            ext u; rfl
          rw [hcomp, ← Polynomial.hom_eval₂]
          exact h1⟩
        exact Algebra.IsIntegral.trans (R := Ω) (A := Ad ⧸ p₀) (B := Bd ⧸ 𝔮)
      have hBdQ_bij : Function.Bijective (algebraMap Ω (Bd ⧸ 𝔮)) :=
        IsAlgClosed.algebraMap_bijective_of_isIntegral
      let eQ : (Bd ⧸ 𝔮) ≃ₐ[Ω] Ω := (AlgEquiv.ofBijective (Algebra.ofId Ω (Bd ⧸ 𝔮)) hBdQ_bij).symm
      let πBd : Bd →ₐ[Ω] Ω := eQ.toAlgHom.comp (Ideal.Quotient.mkₐ Ω 𝔮)
      have hker_πBd : ∀ x : Bd, πBd x = 0 ↔ x ∈ 𝔮 := fun x ↦ by
        simp only [πBd, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _ eQ.injective]
        exact Ideal.Quotient.eq_zero_iff_mem
      let φ₀ : Y1CoordRing Ω L →ₐ[Ω] Ω :=
        πBd.comp (IsScalarTower.toAlgHom Ω (Y1CoordRing Ω L) Bd)
      have hφ₀_d_unit : IsUnit (φ₀ (y1JAlgHom Ω L d)) :=
        (IsLocalization.Away.algebraMap_isUnit (S := Bd) (y1JAlgHom Ω L d)).map πBd
      have hφ₀_j0 : φ₀ (y1JInvariant Ω L) ≠ 0 := by
        intro h0
        have hd0 : φ₀ (y1JAlgHom Ω L d) = 0 := by
          simp only [d, map_mul, map_sub, y1JAlgHom_X, map_ofNat, h0, zero_mul]
        exact hφ₀_d_unit.ne_zero hd0
      have hφ₀_j1728 : φ₀ (y1JInvariant Ω L) - 1728 ≠ 0 := by
        intro h0
        have hd0 : φ₀ (y1JAlgHom Ω L d) = 0 := by
          simp only [d, map_mul, map_sub, y1JAlgHom_X, map_ofNat, h0, mul_zero]
        exact hφ₀_d_unit.ne_zero hd0
      obtain ⟨φ, hφ_fst, hφ_j⟩ :=
        exists_dualNumber_lift_j_add_eps L h4 hLΩ φ₀ hφ₀_j0 hφ₀_j1728
      -- Lift `φ` to `Bd` and then to `Bd_𝔮`.
      have hφ_d_unit : IsUnit (φ (y1JAlgHom Ω L d)) :=
        isUnit_dualNumber_of_fst_ne (by
          have h1 := congrArg (fun g : Y1CoordRing Ω L →+* Ω ↦ g (y1JAlgHom Ω L d)) hφ_fst
          exact fun h0 ↦ hφ₀_d_unit.ne_zero (h1.symm.trans h0))
      let φBd_ring : Bd →+* DualNumber Ω :=
        IsLocalization.Away.lift (y1JAlgHom Ω L d) (g := φ.toRingHom) hφ_d_unit
      let φBd : Bd →ₐ[Ω] DualNumber Ω :=
        { toRingHom := φBd_ring
          commutes' := fun c ↦ by
            change φBd_ring (algebraMap (Y1CoordRing Ω L) Bd (algebraMap Ω (Y1CoordRing Ω L) c)) = _
            rw [IsLocalization.Away.lift_eq]
            exact φ.commutes c }
      have hφBd_fst :
          (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp φBd.toRingHom = πBd.toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (y1JAlgHom Ω L d))
        apply RingHom.ext; intro x
        change TrivSqZeroExt.fstHom Ω Ω Ω (φBd_ring (algebraMap (Y1CoordRing Ω L) Bd x)) = φ₀ x
        rw [IsLocalization.Away.lift_eq]
        exact congrArg (fun g : Y1CoordRing Ω L →+* Ω ↦ g x) hφ_fst
      have hφBd_s_unit : ∀ s : 𝔮.primeCompl, IsUnit (φBd s) := fun s ↦
        isUnit_dualNumber_of_fst_ne (by
          have h1 := congrArg (fun g : Bd →+* Ω ↦ g s) hφBd_fst
          change ((TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp φBd.toRingHom) s ≠ 0
          rw [h1]
          exact fun h0 ↦ s.2 ((hker_πBd s).mp h0))
      let φLoc_ring : Bd𝔮 →+* DualNumber Ω :=
        IsLocalization.lift (M := 𝔮.primeCompl) (g := φBd.toRingHom) hφBd_s_unit
      let φLoc : Bd𝔮 →ₐ[Ω] DualNumber Ω :=
        { toRingHom := φLoc_ring
          commutes' := fun c ↦ by
            change φLoc_ring (algebraMap Bd Bd𝔮 (algebraMap Ω Bd c)) = _
            rw [IsLocalization.lift_eq]
            exact φBd.commutes c }
      -- Because `maximalIdeal Bd𝔮 = ⊥`, `algebraMap Ω Bd𝔮` is surjective, forcing `φLoc` constant.
      have hΩ_surj : Function.Surjective (algebraMap Ω Bd𝔮) := by
        intro x
        obtain ⟨⟨u, s⟩, hu⟩ := IsLocalization.surj 𝔮.primeCompl x
        have hs0 : πBd s ≠ 0 := fun h0 ↦ s.2 ((hker_πBd s).mp h0)
        let c : Ω := πBd u / πBd s
        refine ⟨c, ?_⟩
        have hmem : u - algebraMap Ω Bd c * s ∈ 𝔮 := by
          rw [← hker_πBd, map_sub πBd, map_mul πBd, πBd.commutes c]
          change πBd u - (πBd u / πBd s) * πBd s = 0
          rw [div_mul_cancel₀ _ hs0, sub_self]
        have hzero : algebraMap Bd Bd𝔮 (u - algebraMap Ω Bd c * s) = 0 := by
          have hmem' : algebraMap Bd Bd𝔮 (u - algebraMap Ω Bd c * s) ∈
              IsLocalRing.maximalIdeal Bd𝔮 := by
            rw [← Localization.AtPrime.map_eq_maximalIdeal]
            exact Ideal.mem_map_of_mem _ hmem
          rwa [hmax_eq_bot, Ideal.mem_bot] at hmem'
        rw [(algebraMap Bd Bd𝔮).map_sub, (algebraMap Bd Bd𝔮).map_mul, sub_eq_zero] at hzero
        have hs_unit : IsUnit (algebraMap Bd Bd𝔮 s) := IsLocalization.map_units Bd𝔮 s
        apply hs_unit.mul_right_cancel
        rw [hu]
        exact hzero.symm
      obtain ⟨c, hc⟩ :=
        hΩ_surj (algebraMap Bd Bd𝔮 (algebraMap (Y1CoordRing Ω L) Bd (y1JInvariant Ω L)))
      have hconst : φ (y1JInvariant Ω L) = TrivSqZeroExt.inl c := by
        have h1 := congrArg φLoc hc
        rw [φLoc.commutes c] at h1
        have h2 : φLoc (algebraMap Bd Bd𝔮 (algebraMap (Y1CoordRing Ω L) Bd (y1JInvariant Ω L))) =
            φ (y1JInvariant Ω L) := by
          change φLoc_ring
            (algebraMap Bd Bd𝔮 (algebraMap (Y1CoordRing Ω L) Bd (y1JInvariant Ω L))) = _
          rw [IsLocalization.lift_eq]
          change φBd_ring (algebraMap (Y1CoordRing Ω L) Bd (y1JInvariant Ω L)) = _
          rw [IsLocalization.Away.lift_eq]
          rfl
        exact h2.symm.trans h1.symm
      rw [hφ_j] at hconst
      have h10 := congrArg TrivSqZeroExt.snd hconst
      simp at h10
    exact IsReduced.eq_zero b (by simpa [nilradical] using hb_nil)
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp htf)

/-- Base-change equivalence of `Localization.Away (X * (X - 1728))` along `R → S`. -/
private noncomputable def polyAwayBaseChangeEquiv (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] :
    let dR : R[X] := X * (X - 1728)
    let dS : S[X] := X * (X - 1728)
    Localization.Away dR ⊗[R] S ≃ₐ[R] Localization.Away dS := by
  intro dR dS
  let mapRS : R[X] →+* Localization.Away dS :=
    (algebraMap S[X] (Localization.Away dS)).comp (Polynomial.mapRingHom (algebraMap R S))
  have hd_unit : IsUnit (mapRS dR) := by
    have heq : Polynomial.map (algebraMap R S) dR = dS := by simp [dR, dS]
    change IsUnit (algebraMap S[X] (Localization.Away dS) (Polynomial.map (algebraMap R S) dR))
    rw [heq]; exact IsLocalization.Away.algebraMap_isUnit dS
  let locToS_ring : Localization.Away dR →+* Localization.Away dS :=
    IsLocalization.Away.lift dR (g := mapRS) hd_unit
  let locToS : Localization.Away dR →ₐ[R] Localization.Away dS :=
    { toRingHom := locToS_ring
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R R[X] (Localization.Away dR)]
        change locToS_ring (algebraMap R[X] (Localization.Away dR) (Polynomial.C r)) = _
        rw [IsLocalization.Away.lift_eq]
        simp only [mapRS, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
        rw [IsScalarTower.algebraMap_apply R S (Localization.Away dS),
          IsScalarTower.algebraMap_apply S S[X] (Localization.Away dS)]
        rfl }
  let fwd : Localization.Away dR ⊗[R] S →ₐ[R] Localization.Away dS :=
    Algebra.TensorProduct.lift locToS
      ((Algebra.ofId S (Localization.Away dS)).restrictScalars R)
      (fun _ _ ↦ Commute.all _ _)
  let polyToT_ring : S[X] →+* Localization.Away dR ⊗[R] S :=
    Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeRight (R := R) (A := Localization.Away dR) (B := S)).toRingHom
      (algebraMap R[X] (Localization.Away dR) Polynomial.X ⊗ₜ[R] (1 : S))
  have hdS_unit : IsUnit (polyToT_ring dS) := by
    have h1 : polyToT_ring dS = algebraMap R[X] (Localization.Away dR) dR ⊗ₜ[R] (1 : S) := by
      simp only [dS, dR, polyToT_ring, map_mul, map_sub, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, map_ofNat]
      have h1728 : (1728 : Localization.Away dR ⊗[R] S) =
          (1728 : Localization.Away dR) ⊗ₜ[R] (1 : S) := by
        rw [← map_ofNat (Algebra.TensorProduct.includeLeftRingHom (R := R)
          (A := Localization.Away dR) (B := S))]; rfl
      rw [h1728, ← TensorProduct.sub_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [h1]
    exact (IsLocalization.Away.algebraMap_isUnit dR).map
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Localization.Away dR) (B := S))
  let bwd_ring : Localization.Away dS →+* Localization.Away dR ⊗[R] S :=
    IsLocalization.Away.lift dS (g := polyToT_ring) hdS_unit
  let bwd : Localization.Away dS →ₐ[R] Localization.Away dR ⊗[R] S :=
    { toRingHom := bwd_ring
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R S (Localization.Away dS),
          IsScalarTower.algebraMap_apply S S[X] (Localization.Away dS)]
        change bwd_ring
          (algebraMap S[X] (Localization.Away dS) (Polynomial.C (algebraMap R S r))) = _
        rw [IsLocalization.Away.lift_eq]
        simp only [polyToT_ring, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (Algebra.TensorProduct.includeRight (R := R) (A := Localization.Away dR)
          (B := S)).commutes r }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers dS)
    apply Polynomial.ringHom_ext
    · intro s
      change fwd (bwd_ring (algebraMap S[X] (Localization.Away dS) (Polynomial.C s))) = _
      rw [IsLocalization.Away.lift_eq]
      simp only [polyToT_ring, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change fwd ((1 : Localization.Away dR) ⊗ₜ[R] s) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    · change fwd (bwd_ring (algebraMap S[X] (Localization.Away dS) Polynomial.X)) = _
      rw [IsLocalization.Away.lift_eq]
      simp only [polyToT_ring, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one, locToS, locToS_ring,
        AlgHom.coe_mk, IsLocalization.Away.lift_eq, mapRS, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_X]
      rfl
  · apply Algebra.TensorProduct.ext'
    intro a s
    have hsplit : a ⊗ₜ[R] s = (a ⊗ₜ[R] (1 : S)) * ((1 : Localization.Away dR) ⊗ₜ[R] s) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, map_mul, map_mul]
    congr 1
    · have hleft : ((bwd.comp fwd).toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom
            (R := R) (A := Localization.Away dR) (B := S))) =
          Algebra.TensorProduct.includeLeftRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers dR)
        apply Polynomial.ringHom_ext
        · intro r
          change bwd (fwd (algebraMap R[X] (Localization.Away dR)
            (Polynomial.C r) ⊗ₜ[R] (1 : S))) = _
          have h1 : fwd (algebraMap R[X] (Localization.Away dR) (Polynomial.C r) ⊗ₜ[R] (1 : S)) =
              algebraMap S (Localization.Away dS) (algebraMap R S r) := by
            simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one, locToS, locToS_ring,
              AlgHom.coe_mk, IsLocalization.Away.lift_eq, mapRS, RingHom.comp_apply,
              Polynomial.coe_mapRingHom, Polynomial.map_C]
            rfl
          rw [h1]
          change bwd_ring (algebraMap S[X] (Localization.Away dS)
            (Polynomial.C (algebraMap R S r))) = _
          rw [IsLocalization.Away.lift_eq]
          simp only [polyToT_ring, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change (1 : Localization.Away dR) ⊗ₜ[R] algebraMap R S r = _
          rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]; rfl
        · change bwd (fwd (algebraMap R[X] (Localization.Away dR) Polynomial.X ⊗ₜ[R] (1 : S))) = _
          have h1 : fwd (algebraMap R[X] (Localization.Away dR) Polynomial.X ⊗ₜ[R] (1 : S)) =
              algebraMap S[X] (Localization.Away dS) Polynomial.X := by
            simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one, locToS, locToS_ring,
              AlgHom.coe_mk, IsLocalization.Away.lift_eq, mapRS, RingHom.comp_apply,
              Polynomial.coe_mapRingHom, Polynomial.map_X]
          rw [h1]
          change bwd_ring (algebraMap S[X] (Localization.Away dS) Polynomial.X) = _
          rw [IsLocalization.Away.lift_eq]; simp [polyToT_ring]
      exact congrArg (fun g : Localization.Away dR →+* _ ↦ g a) hleft
    · change bwd_ring (fwd ((1 : Localization.Away dR) ⊗ₜ[R] s)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change bwd_ring (algebraMap S[X] (Localization.Away dS) (Polynomial.C s)) = _
      rw [IsLocalization.Away.lift_eq]
      simp [polyToT_ring]

private theorem polyAwayBaseChangeEquiv_tmul_one (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S]
    (hdu : IsUnit ((algebraMap S[X] (Localization.Away (X * (X - 1728) : S[X]))).comp
      (Polynomial.mapRingHom (algebraMap R S)) (X * (X - 1728))))
    (a : Localization.Away (X * (X - 1728) : R[X])) :
    polyAwayBaseChangeEquiv R S (a ⊗ₜ[R] (1 : S)) =
      IsLocalization.Away.lift (X * (X - 1728) : R[X])
        (g := (algebraMap S[X] (Localization.Away (X * (X - 1728) : S[X]))).comp
          (Polynomial.mapRingHom (algebraMap R S))) hdu a := by
  have h : (polyAwayBaseChangeEquiv R S).toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := R)
        (A := Localization.Away (X * (X - 1728) : R[X])) (B := S)) =
      IsLocalization.Away.lift (X * (X - 1728) : R[X])
        (g := (algebraMap S[X] (Localization.Away (X * (X - 1728) : S[X]))).comp
          (Polynomial.mapRingHom (algebraMap R S))) hdu := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X * (X - 1728) : R[X]))
    apply RingHom.ext; intro p
    change polyAwayBaseChangeEquiv R S
      (algebraMap R[X] (Localization.Away (X * (X - 1728) : R[X])) p ⊗ₜ[R] (1 : S)) =
      IsLocalization.Away.lift (X * (X - 1728) : R[X])
        (g := (algebraMap S[X] (Localization.Away (X * (X - 1728) : S[X]))).comp
          (Polynomial.mapRingHom (algebraMap R S))) hdu
        (algebraMap R[X] (Localization.Away (X * (X - 1728) : R[X])) p)
    rw [IsLocalization.Away.lift_eq]
    dsimp only [polyAwayBaseChangeEquiv]
    rw [AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact IsLocalization.Away.lift_eq (X * (X - 1728) : R[X]) hdu p
  exact congrArg (fun g : _ →+* _ ↦ g a) h

/-- Base-change equivalence for localized `Y1CoordRing` along `R → S`:
`(Ad ⊗[R] S) ⊗[Ad] Bd ≃ₐ[Ad_S] Bd_S`. -/
private theorem exists_y1AwayBaseChangeEquiv (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    let dR : R[X] := X * (X - 1728)
    let dS : S[X] := X * (X - 1728)
    let AdR := Localization.Away dR
    let BdR := Localization.Away (y1JAlgHom R L dR)
    let AdS := Localization.Away dS
    let BdS := Localization.Away (y1JAlgHom S L dS)
    let _ : Algebra AdR BdR :=
      (IsLocalization.Away.map AdR BdR (y1JAlgHom R L).toRingHom dR).toAlgebra
    let _ : Algebra AdS BdS :=
      (IsLocalization.Away.map AdS BdS (y1JAlgHom S L).toRingHom dS).toAlgebra
    let _ : Algebra AdR AdS :=
      (IsLocalization.Away.lift dR
        (g := (algebraMap S[X] AdS).comp (Polynomial.mapRingHom (algebraMap R S))) (by
          change IsUnit (algebraMap S[X] AdS (Polynomial.map (algebraMap R S) dR))
          rw [show Polynomial.map (algebraMap R S) dR = dS by simp [dR, dS]]
          exact IsLocalization.Away.algebraMap_isUnit dS)).toAlgebra
    Nonempty (AdS ⊗[AdR] BdR ≃ₐ[AdS] BdS) := by
  intro dR dS AdR BdR AdS BdS _ _ _
  let _ : Algebra R[X] S[X] := Polynomial.algebra R S
  let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
  let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
  obtain ⟨eBC, heBC⟩ := exists_y1CoordRingBaseChangeOverPolyEquiv (R := R) (S := S) L h4 hLR
  have _ : IsScalarTower R[X] AdR AdS := ⟨fun p a b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, (algebraMap AdR AdS).map_mul,
      mul_assoc]
    congr 1
    rw [IsScalarTower.algebraMap_apply R[X] S[X] AdS]
    change IsLocalization.Away.lift dR _ (algebraMap R[X] AdR p) =
      algebraMap S[X] AdS (Polynomial.map (algebraMap R S) p)
    rw [IsLocalization.Away.lift_eq]; rfl⟩
  have _ : IsScalarTower R[X] AdR BdR :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.map_comp (Submonoid.powers dR).le_comap_map).symm
  have _ : IsScalarTower S[X] AdS BdS :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.map_comp (Submonoid.powers dS).le_comap_map).symm
  let _ : Algebra AdR BdS := ((algebraMap AdS BdS).comp (algebraMap AdR AdS)).toAlgebra
  have _ : IsScalarTower AdR AdS BdS := IsScalarTower.of_algebraMap_eq' rfl
  have hb0_unit : IsUnit (algebraMap (Y1CoordRing S L) BdS
      (y1CoordRingMap (algebraMap R S) L h4 (y1JAlgHom R L dR))) := by
    have hcomm := congrArg (fun g : R[X] →+* Y1CoordRing S L ↦ g dR)
      (y1CoordRingMap_comp_y1JAlgHom (algebraMap R S) L h4)
    change IsUnit (algebraMap (Y1CoordRing S L) BdS
      ((y1CoordRingMap (algebraMap R S) L h4).comp (y1JAlgHom R L).toRingHom dR))
    rw [hcomm, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      show Polynomial.map (algebraMap R S) dR = dS by simp [dR, dS]]
    exact IsLocalization.Away.algebraMap_isUnit (y1JAlgHom S L dS)
  let b0ToBS_ring : BdR →+* BdS :=
    IsLocalization.Away.lift (y1JAlgHom R L dR)
      (g := (algebraMap (Y1CoordRing S L) BdS).comp (y1CoordRingMap (algebraMap R S) L h4))
      hb0_unit
  let b0ToBS : BdR →ₐ[AdR] BdS :=
    { toRingHom := b0ToBS_ring
      commutes' := fun a ↦ by
        obtain ⟨⟨p, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers dR) a
        obtain ⟨n, hn⟩ := s.2
        rw [← hn] at ha
        have hu : IsUnit (algebraMap AdR BdS (algebraMap R[X] AdR (dR ^ n))) := by
          rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit dR).pow n).map _
        apply hu.mul_right_cancel
        have hbase : ∀ q : R[X], b0ToBS_ring (algebraMap AdR BdR (algebraMap R[X] AdR q)) =
            algebraMap AdR BdS (algebraMap R[X] AdR q) := fun q ↦ by
          rw [← IsScalarTower.algebraMap_apply R[X] AdR BdR,
            IsScalarTower.algebraMap_apply R[X] (Y1CoordRing R L) BdR]
          change b0ToBS_ring (algebraMap (Y1CoordRing R L) BdR (y1JAlgHom R L q)) = _
          rw [IsLocalization.Away.lift_eq]
          have hcomm := congrArg (fun g : R[X] →+* Y1CoordRing S L ↦ g q)
            (y1CoordRingMap_comp_y1JAlgHom (algebraMap R S) L h4)
          simp only [RingHom.comp_apply]
          change algebraMap (Y1CoordRing S L) BdS
            ((y1CoordRingMap (algebraMap R S) L h4).comp (y1JAlgHom R L).toRingHom q) = _
          rw [hcomm, RingHom.comp_apply, Polynomial.coe_mapRingHom]
          change algebraMap (Y1CoordRing S L) BdS
            (algebraMap S[X] (Y1CoordRing S L) (Polynomial.map (algebraMap R S) q)) = _
          rw [← IsScalarTower.algebraMap_apply S[X] (Y1CoordRing S L) BdS,
            IsScalarTower.algebraMap_apply S[X] AdS BdS,
            IsScalarTower.algebraMap_apply AdR AdS BdS,
            ← IsScalarTower.algebraMap_apply R[X] AdR AdS]
          rfl
        have hl : b0ToBS_ring (algebraMap AdR BdR a) *
              algebraMap AdR BdS (algebraMap R[X] AdR (dR ^ n)) =
            b0ToBS_ring (algebraMap AdR BdR (a * algebraMap R[X] AdR (dR ^ n))) := by
          rw [← hbase (dR ^ n), ← map_mul b0ToBS_ring, ← map_mul (algebraMap AdR BdR)]
        change b0ToBS_ring (algebraMap AdR BdR a) *
            algebraMap AdR BdS (algebraMap R[X] AdR (dR ^ n)) = _
        rw [hl, ha, hbase p, ← ha, map_mul (algebraMap AdR BdS)] }
  let fwd : AdS ⊗[AdR] BdR →ₐ[AdS] BdS :=
    Algebra.TensorProduct.lift (Algebra.ofId AdS BdS) b0ToBS (fun _ _ ↦ Commute.all _ _)
  let sToT : S[X] →ₐ[R[X]] AdS ⊗[AdR] BdR :=
    { toRingHom :=
        (Algebra.TensorProduct.includeLeftRingHom (R := AdR) (A := AdS) (B := BdR)).comp
          (algebraMap S[X] AdS)
      commutes' := fun p ↦ by
        change algebraMap S[X] AdS (algebraMap R[X] S[X] p) ⊗ₜ[AdR] (1 : BdR) =
          algebraMap R[X] AdS p ⊗ₜ[AdR] (1 : BdR)
        rw [← IsScalarTower.algebraMap_apply R[X] S[X] AdS] }
  let yToT : Y1CoordRing R L →ₐ[R[X]] AdS ⊗[AdR] BdR :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight (R := AdR) (A := AdS) (B := BdR)).toRingHom.comp
          (algebraMap (Y1CoordRing R L) BdR)
      commutes' := fun p ↦ by
        change (1 : AdS) ⊗ₜ[AdR] algebraMap (Y1CoordRing R L) BdR (y1JAlgHom R L p) =
          algebraMap R[X] AdS p ⊗ₜ[AdR] (1 : BdR)
        have h1 : algebraMap (Y1CoordRing R L) BdR (y1JAlgHom R L p) =
            algebraMap AdR BdR (algebraMap R[X] AdR p) := by
          rw [← IsScalarTower.algebraMap_apply R[X] AdR BdR]; rfl
        rw [h1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
        change algebraMap AdR AdS (algebraMap R[X] AdR p) ⊗ₜ[AdR] (1 : BdR) = _
        rw [← IsScalarTower.algebraMap_apply R[X] AdR AdS] }
  let bwdPoly : S[X] ⊗[R[X]] Y1CoordRing R L →ₐ[R[X]] AdS ⊗[AdR] BdR :=
    Algebra.TensorProduct.lift sToT yToT (fun _ _ ↦ Commute.all _ _)
  have hbwdPoly_tmul (p : S[X]) (y : Y1CoordRing R L) :
      bwdPoly (p ⊗ₜ[R[X]] y) =
        algebraMap S[X] AdS p ⊗ₜ[AdR] algebraMap (Y1CoordRing R L) BdR y := by
    rw [Algebra.TensorProduct.lift_tmul]
    change (algebraMap S[X] AdS p ⊗ₜ[AdR] (1 : BdR)) *
      ((1 : AdS) ⊗ₜ[AdR] algebraMap (Y1CoordRing R L) BdR y) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let bwdY : Y1CoordRing S L →+* AdS ⊗[AdR] BdR :=
    bwdPoly.toRingHom.comp eBC.symm.toRingHom
  have hbwdY_poly (q : S[X]) :
      bwdY (y1JAlgHom S L q) = algebraMap AdS (AdS ⊗[AdR] BdR) (algebraMap S[X] AdS q) := by
    have hq : eBC.symm (y1JAlgHom S L q) = q ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := by
      apply eBC.injective
      rw [AlgEquiv.apply_symm_apply, heBC q 1, map_one, mul_one]
    change bwdPoly (eBC.symm (y1JAlgHom S L q)) = _
    rw [hq, hbwdPoly_tmul, map_one]; rfl
  have hbwdY_d : IsUnit (bwdY (y1JAlgHom S L dS)) := by
    rw [hbwdY_poly dS]
    exact (IsLocalization.Away.algebraMap_isUnit (S := AdS) dS).map
      (Algebra.TensorProduct.includeLeftRingHom (R := AdR) (A := AdS) (B := BdR))
  let bwd_ring : BdS →+* AdS ⊗[AdR] BdR :=
    IsLocalization.Away.lift (y1JAlgHom S L dS) (g := bwdY) hbwdY_d
  let bwd : BdS →ₐ[AdS] AdS ⊗[AdR] BdR :=
    { toRingHom := bwd_ring
      commutes' := fun a ↦ by
        obtain ⟨⟨p, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers dS) a
        obtain ⟨n, hn⟩ := s.2
        rw [← hn] at ha
        have hu : IsUnit (algebraMap AdS (AdS ⊗[AdR] BdR) (algebraMap S[X] AdS (dS ^ n))) := by
          rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit dS).pow n).map _
        apply hu.mul_right_cancel
        have hbase : ∀ q : S[X], bwd_ring (algebraMap AdS BdS (algebraMap S[X] AdS q)) =
            algebraMap AdS (AdS ⊗[AdR] BdR) (algebraMap S[X] AdS q) := fun q ↦ by
          rw [← IsScalarTower.algebraMap_apply S[X] AdS BdS,
            IsScalarTower.algebraMap_apply S[X] (Y1CoordRing S L) BdS]
          change bwd_ring (algebraMap (Y1CoordRing S L) BdS (y1JAlgHom S L q)) = _
          rw [IsLocalization.Away.lift_eq]; exact hbwdY_poly q
        have hl : bwd_ring (algebraMap AdS BdS a) *
              algebraMap AdS (AdS ⊗[AdR] BdR) (algebraMap S[X] AdS (dS ^ n)) =
            bwd_ring (algebraMap AdS BdS (a * algebraMap S[X] AdS (dS ^ n))) := by
          rw [← hbase (dS ^ n), ← map_mul bwd_ring, ← map_mul (algebraMap AdS BdS)]
        change bwd_ring (algebraMap AdS BdS a) *
            algebraMap AdS (AdS ⊗[AdR] BdR) (algebraMap S[X] AdS (dS ^ n)) = _
        rw [hl, ha, hbase p, ← ha, map_mul (algebraMap AdS (AdS ⊗[AdR] BdR))] }
  refine ⟨AlgEquiv.ofAlgHom fwd bwd ?_ ?_⟩
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (y1JAlgHom S L dS))
    have honY : fwd.toRingHom.comp bwdY = algebraMap (Y1CoordRing S L) BdS := by
      apply RingHom.ext; intro y0
      obtain ⟨t, rfl⟩ := eBC.surjective y0
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul p y =>
        change fwd (bwdPoly (eBC.symm (eBC (p ⊗ₜ[R[X]] y)))) =
          algebraMap (Y1CoordRing S L) BdS (eBC (p ⊗ₜ[R[X]] y))
        rw [eBC.symm_apply_apply, hbwdPoly_tmul, Algebra.TensorProduct.lift_tmul,
          Algebra.ofId_apply, heBC p y, (algebraMap (Y1CoordRing S L) BdS).map_mul]
        congr 1
        · rw [← IsScalarTower.algebraMap_apply S[X] AdS BdS]; rfl
        · exact IsLocalization.Away.lift_eq (y1JAlgHom R L dR) hb0_unit y
    apply RingHom.ext; intro y
    change fwd (bwd_ring (algebraMap (Y1CoordRing S L) BdS y)) = _
    rw [IsLocalization.Away.lift_eq]
    exact congrArg (fun g : Y1CoordRing S L →+* BdS ↦ g y) honY
  · apply Algebra.TensorProduct.ext'; intro a b
    have hright : bwd_ring.comp b0ToBS_ring =
        (Algebra.TensorProduct.includeRight (R := AdR) (A := AdS) (B := BdR)).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (y1JAlgHom R L dR))
      apply RingHom.ext; intro y
      change bwd_ring (b0ToBS_ring (algebraMap (Y1CoordRing R L) BdR y)) = _
      rw [IsLocalization.Away.lift_eq]
      change bwd_ring (algebraMap (Y1CoordRing S L) BdS
        (y1CoordRingMap (algebraMap R S) L h4 y)) = _
      rw [IsLocalization.Away.lift_eq]
      have hy : eBC (1 ⊗ₜ[R[X]] y) = y1CoordRingMap (algebraMap R S) L h4 y := by
        simpa [map_one, one_mul] using heBC 1 y
      rw [← hy]
      change bwdPoly (eBC.symm (eBC (1 ⊗ₜ[R[X]] y))) = _
      rw [eBC.symm_apply_apply, hbwdPoly_tmul, map_one]; rfl
    change bwd_ring (fwd (a ⊗ₜ[AdR] b)) = a ⊗ₜ[AdR] b
    rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, bwd_ring.map_mul]
    have ha : bwd_ring (algebraMap AdS BdS a) = a ⊗ₜ[AdR] (1 : BdR) := bwd.commutes a
    have hb : bwd_ring (b0ToBS b) = (1 : AdS) ⊗ₜ[AdR] b :=
      congrArg (fun g : BdR →+* AdS ⊗[AdR] BdR ↦ g b) hright
    rw [ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Fibral flatness step over a field `k` receiving `R = Localization.Away (L : ℤ)`. -/
private theorem flat_y1JAlgHom_away_fiber (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (k : Type) [Field k] [Algebra (Localization.Away (L : ℤ)) k] :
    let R := Localization.Away (L : ℤ)
    let d : R[X] := X * (X - 1728)
    let Ad := Localization.Away d
    let Bd := Localization.Away (y1JAlgHom R L d)
    let _ : Algebra Ad Bd :=
      (IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d).toAlgebra
    Module.Flat (Ad ⊗[R] k) ((Ad ⊗[R] k) ⊗[Ad] Bd) := by
  intro R d Ad Bd _
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  have hfin_R : (y1JAlgHom R L).toRingHom.Finite := ringHomFinite_y1JAlgHom_away L h4
  let Ω := AlgebraicClosure k
  have hLk : IsUnit (L : k) := by simpa only [map_natCast] using hLR.map (algebraMap R k)
  have hLΩ : IsUnit (L : Ω) := by simpa only [map_natCast] using hLk.map (algebraMap k Ω)
  let dk : k[X] := X * (X - 1728)
  let dΩ : Polynomial Ω := X * (X - 1728)
  let Adk := Localization.Away dk
  let Bdk := Localization.Away (y1JAlgHom k L dk)
  let AdΩ := Localization.Away dΩ
  let BdΩ := Localization.Away (y1JAlgHom Ω L dΩ)
  let _ : Algebra Adk Bdk :=
    (IsLocalization.Away.map Adk Bdk (y1JAlgHom k L).toRingHom dk).toAlgebra
  let _ : Algebra AdΩ BdΩ :=
    (IsLocalization.Away.map AdΩ BdΩ (y1JAlgHom Ω L).toRingHom dΩ).toAlgebra
  have hfin_Ω : (y1JAlgHom Ω L).toRingHom.Finite := by
    let _ : Algebra R[X] (Polynomial Ω) := Polynomial.algebra R Ω
    let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
    let _ : Algebra (Polynomial Ω) (Y1CoordRing Ω L) := (y1JAlgHom Ω L).toRingHom.toAlgebra
    have _ : Module.Finite R[X] (Y1CoordRing R L) := RingHom.finite_algebraMap.mp hfin_R
    obtain ⟨eBC, -⟩ := exists_y1CoordRingBaseChangeOverPolyEquiv (R := R) (S := Ω) L h4 hLR
    have _ : Module.Finite (Polynomial Ω) (Polynomial Ω ⊗[R[X]] Y1CoordRing R L) := inferInstance
    exact RingHom.finite_algebraMap.mpr (Module.Finite.equiv eBC.toLinearEquiv)
  have hflat_Ω : Module.Flat AdΩ BdΩ := flat_y1CoordRing_away_algClosed L h4 hLΩ hfin_Ω
  let _ : Algebra Ad Adk :=
    (IsLocalization.Away.lift d
      (g := (algebraMap k[X] Adk).comp (Polynomial.mapRingHom (algebraMap R k))) (by
        change IsUnit (algebraMap k[X] Adk (Polynomial.map (algebraMap R k) d))
        rw [show Polynomial.map (algebraMap R k) d = dk by simp [d, dk]]
        exact IsLocalization.Away.algebraMap_isUnit dk)).toAlgebra
  let _ : Algebra Adk AdΩ :=
    (IsLocalization.Away.lift dk
      (g := (algebraMap (Polynomial Ω) AdΩ).comp (Polynomial.mapRingHom (algebraMap k Ω))) (by
        change IsUnit (algebraMap (Polynomial Ω) AdΩ (Polynomial.map (algebraMap k Ω) dk))
        rw [show Polynomial.map (algebraMap k Ω) dk = dΩ by simp [dk, dΩ]]
        exact IsLocalization.Away.algebraMap_isUnit dΩ)).toAlgebra
  obtain ⟨eBC_k⟩ := exists_y1AwayBaseChangeEquiv R k L h4 hLR
  obtain ⟨eBC_Ω⟩ := exists_y1AwayBaseChangeEquiv k Ω L h4 hLk
  have hflat_kΩ : Module.Flat AdΩ (AdΩ ⊗[Adk] Bdk) :=
    Module.Flat.of_linearEquiv eBC_Ω.toLinearEquiv
  have hff_AdkΩ : Module.FaithfullyFlat Adk AdΩ := by
    let eT : Adk ⊗[k] Ω ≃ₐ[k] AdΩ := polyAwayBaseChangeEquiv k Ω
    let eT_Adk : Adk ⊗[k] Ω ≃ₐ[Adk] AdΩ :=
      AlgEquiv.ofRingEquiv (f := eT.toRingEquiv) fun a ↦
        polyAwayBaseChangeEquiv_tmul_one k Ω _ a
    have _ : Module.FaithfullyFlat Adk (Adk ⊗[k] Ω) := inferInstance
    exact Module.FaithfullyFlat.of_linearEquiv Adk (Adk ⊗[k] Ω) eT_Adk.symm.toLinearEquiv
  have hflat_Bdk : Module.Flat Adk Bdk := Module.Flat.of_flat_tensorProduct Adk Bdk AdΩ
  have hflat_AdkBd : Module.Flat Adk (Adk ⊗[Ad] Bd) :=
    Module.Flat.of_linearEquiv eBC_k.toLinearEquiv
  let eTk : Ad ⊗[R] k ≃ₐ[R] Adk := polyAwayBaseChangeEquiv R k
  let eTk_Ad : Ad ⊗[R] k ≃ₐ[Ad] Adk :=
    AlgEquiv.ofRingEquiv (f := eTk.toRingEquiv) fun a ↦
      polyAwayBaseChangeEquiv_tmul_one R k _ a
  let _ : Algebra Adk (Ad ⊗[R] k) := eTk_Ad.symm.toRingHom.toAlgebra
  have _ : IsScalarTower Ad Adk (Ad ⊗[R] k) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (eTk_Ad.symm.commutes a).symm
  have _ : Module.Flat (Ad ⊗[R] k) ((Ad ⊗[R] k) ⊗[Adk] (Adk ⊗[Ad] Bd)) := inferInstance
  exact Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.cancelBaseChange Ad Adk (Ad ⊗[R] k) (Ad ⊗[R] k) Bd).symm.toLinearEquiv

/-- **Flatness over the punctured `j`-line**: over `R := Localization.Away (L : ℤ)` (`4 ≤ L`),
`(Y1CoordRing R L)[(j(j - 1728))⁻¹]` is flat over `R[X][(X(X - 1728))⁻¹]`. -/
theorem flat_y1JAlgHom_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let R := Localization.Away (L : ℤ)
    let d : R[X] := X * (X - 1728)
    let Ad := Localization.Away d
    let Bd := Localization.Away (y1JAlgHom R L d)
    let _ : Algebra Ad Bd :=
      (IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d).toAlgebra
    Module.Flat Ad Bd := by
  intro R d Ad Bd _
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  have _ : IsNoetherianRing R :=
    IsLocalization.isNoetherianRing (Submonoid.powers (L : ℤ)) R inferInstance
  have _ : IsNoetherianRing R[X] := inferInstance
  have _ : IsNoetherianRing Ad :=
    IsLocalization.isNoetherianRing (Submonoid.powers d) Ad inferInstance
  have hR_Bd : algebraMap R Bd = (algebraMap Ad Bd).comp (algebraMap R Ad) := by
    ext r
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R (Y1CoordRing R L) Bd,
      IsScalarTower.algebraMap_apply R R[X] Ad, Polynomial.algebraMap_eq]
    change algebraMap (Y1CoordRing R L) Bd (algebraMap R (Y1CoordRing R L) r) =
      IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d
        (algebraMap R[X] Ad (Polynomial.C r))
    rw [IsLocalization.Away.map, IsLocalization.map_eq, ← Polynomial.algebraMap_eq]
    exact congrArg (algebraMap (Y1CoordRing R L) Bd) ((y1JAlgHom R L).commutes r).symm
  have _ : IsScalarTower R Ad Bd := ⟨fun r a b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, (algebraMap Ad Bd).map_mul,
      mul_assoc]
    congr 1
    exact (congrArg (fun g : R →+* Bd ↦ g r) hR_Bd).symm⟩
  have _ : Module.Flat R (Y1CoordRing R L) := flat_y1CoordRing_of_isUnit R L h4 hLR
  have _ : Module.Flat R Bd := Module.Flat.trans R (Y1CoordRing R L) Bd
  have hfin_R : (y1JAlgHom R L).toRingHom.Finite := ringHomFinite_y1JAlgHom_away L h4
  have _ : Module.Finite Ad Bd := moduleFinite_localizationAway_y1 L hfin_R d
  have _ : Module.FinitePresentation Ad Bd := Module.finitePresentation_of_finite Ad Bd
  exact Module.Flat.of_flat_fiber (R := R) (B := Ad) (M := Bd) fun p _ ↦
    flat_y1JAlgHom_away_fiber L h4 p.ResidueField

private theorem residueField_surjective_of_isMaximal {A : Type*} [CommRing A]
    (m : Ideal A) [m.IsMaximal] : Function.Surjective (algebraMap A m.ResidueField) := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  intro x
  obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ m)) x
  have hs0 : (s : A ⧸ m) ≠ 0 := nonZeroDivisors.ne_zero s.2
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (y / (s : A ⧸ m))
  refine ⟨t, ?_⟩
  rw [IsScalarTower.algebraMap_apply A (A ⧸ m) m.ResidueField]
  change algebraMap (A ⧸ m) m.ResidueField (Ideal.Quotient.mk m t) = x
  rw [ht]
  have hs_ne : algebraMap (A ⧸ m) m.ResidueField s ≠ 0 := fun h0 ↦
    hs0 ((algebraMap (A ⧸ m) m.ResidueField).injective (h0.trans (map_zero _).symm))
  apply mul_right_cancel₀ hs_ne
  rw [← (algebraMap (A ⧸ m) m.ResidueField).map_mul, div_mul_cancel₀ _ hs0, hy]

private theorem subsingleton_residueField_tensor_kaehler_of_derivation_zero
    (Ω T : Type) [Field Ω] [IsAlgClosed Ω] [CommRing T] [Algebra Ω T] [Module.Finite Ω T]
    (q : PrimeSpectrum T)
    (hDer : ∀ (π : T →ₐ[Ω] Ω), let _ : Algebra T Ω := π.toRingHom.toAlgebra
      have _ : IsScalarTower Ω T Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
      ∀ D : Derivation Ω T Ω, D = 0) :
    Subsingleton (q.asIdeal.ResidueField ⊗[T] Ω[T⁄Ω]) := by
  have hq_max : q.asIdeal.IsMaximal := by
    have _ : Algebra.IsIntegral Ω T := Algebra.IsIntegral.of_finite Ω T
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap Ω T)
      (fun x ↦ Algebra.IsIntegral.isIntegral x) q.asIdeal
      (by
        have hbot : q.asIdeal.comap (algebraMap Ω T) = ⊥ :=
          Ideal.eq_bot_of_prime (q.asIdeal.comap (algebraMap Ω T))
        rw [hbot]; exact Ideal.bot_isMaximal)
  have hq_surj : Function.Surjective (algebraMap T q.asIdeal.ResidueField) :=
    residueField_surjective_of_isMaximal q.asIdeal
  have _ : Algebra.IsIntegral Ω q.asIdeal.ResidueField := ⟨fun x ↦ by
    obtain ⟨t, rfl⟩ := hq_surj x
    have _ : Algebra.IsIntegral Ω T := Algebra.IsIntegral.of_finite Ω T
    exact (Algebra.IsIntegral.isIntegral (R := Ω) t).map
      (IsScalarTower.toAlgHom Ω T q.asIdeal.ResidueField)⟩
  have hRes_bij : Function.Bijective (algebraMap Ω q.asIdeal.ResidueField) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eResΩ : q.asIdeal.ResidueField ≃ₐ[Ω] Ω :=
    (AlgEquiv.ofBijective (Algebra.ofId Ω q.asIdeal.ResidueField) hRes_bij).symm
  let πT : T →ₐ[Ω] Ω := eResΩ.toAlgHom.comp (IsScalarTower.toAlgHom Ω T q.asIdeal.ResidueField)
  let _ : Algebra T Ω := πT.toRingHom.toAlgebra
  have _ : IsScalarTower Ω T Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (πT.commutes c).symm
  have hlin_zero : ∀ f : (q.asIdeal.ResidueField ⊗[T] Ω[T⁄Ω]) →ₗ[Ω] Ω, f = 0 := fun f ↦ by
    let g : Ω[T⁄Ω] →ₗ[T] Ω :=
      { toFun := fun ω ↦ f ((1 : q.asIdeal.ResidueField) ⊗ₜ[T] ω)
        map_add' := fun ω₁ ω₂ ↦ by rw [TensorProduct.tmul_add, f.map_add]
        map_smul' := fun t ω ↦ by
          change f ((1 : q.asIdeal.ResidueField) ⊗ₜ[T] (t • ω)) = πT t * f (1 ⊗ₜ[T] ω)
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          have h1 : algebraMap T q.asIdeal.ResidueField t =
              algebraMap Ω q.asIdeal.ResidueField (πT t) := by
            apply eResΩ.injective
            rw [eResΩ.commutes]; rfl
          have h2 : algebraMap Ω q.asIdeal.ResidueField (πT t) =
              πT t • (1 : q.asIdeal.ResidueField) := by rw [Algebra.smul_def, mul_one]
          rw [h1, h2, ← TensorProduct.smul_tmul', f.map_smul, smul_eq_mul] }
    have hD0 : g.compDer (KaehlerDifferential.D Ω T) = 0 := hDer πT _
    have hg0 : g = 0 :=
      Derivation.liftKaehlerDifferential_unique g 0 (hD0.trans (by ext x; simp))
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul r ω =>
      obtain ⟨c, rfl⟩ := hRes_bij.2 r
      have h1 : (algebraMap Ω q.asIdeal.ResidueField c) ⊗ₜ[T] ω =
          c • ((1 : q.asIdeal.ResidueField) ⊗ₜ[T] ω) := by
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rw [h1, map_smul, show f (1 ⊗ₜ[T] ω) = g ω from rfl, hg0, LinearMap.zero_apply, smul_zero]
      rfl
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  refine subsingleton_of_forall_eq 0 fun v ↦ ?_
  by_contra hv
  let b := Module.Free.chooseBasis Ω (q.asIdeal.ResidueField ⊗[T] Ω[T⁄Ω])
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact hall i
  obtain ⟨i, hi⟩ := hex
  let f : (q.asIdeal.ResidueField ⊗[T] Ω[T⁄Ω]) →ₗ[Ω] Ω := (Finsupp.lapply i).comp b.repr.toLinearMap
  exact hi (LinearMap.congr_fun (hlin_zero f) v)

/-- Geometric-fiber formal unramifiedness of `(Y1CoordRing R L)[(j(j-1728))⁻¹]` over
`R[X][(X(X-1728))⁻¹]` over an algebraically closed field `Ω`. -/
private theorem formallyUnramified_y1JAlgHom_away_fiber (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (Localization.Away (X * (X - 1728) : (Localization.Away (L : ℤ))[X])) Ω] :
    let R := Localization.Away (L : ℤ)
    let d : R[X] := X * (X - 1728)
    let Ad := Localization.Away d
    let Bd := Localization.Away (y1JAlgHom R L d)
    let _ : Algebra Ad Bd :=
      (IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d).toAlgebra
    Algebra.FormallyUnramified Ω (Ω ⊗[Ad] Bd) := by
  intro R d Ad Bd _
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  have hfin_R : (y1JAlgHom R L).toRingHom.Finite := ringHomFinite_y1JAlgHom_away L h4
  have hfin_Ad : Module.Finite Ad Bd := moduleFinite_localizationAway_y1 L hfin_R d
  let T := Ω ⊗[Ad] Bd
  have _ : Module.Finite Ω T := inferInstance
  have _ : Algebra.FiniteType Ω T := inferInstance
  have _ : Module.Finite T Ω[T⁄Ω] := inferInstance
  -- Pre-compute the geometric `j`-value `j₀` and base-change morphism `toT_Ω` before adding
  -- `Algebra T Ω`, avoiding any `Algebra` cycle in typeclass synthesis.
  let fAdΩ : Ad →+* Ω := algebraMap Ad Ω
  let _ : Algebra R Ω := (fAdΩ.comp (algebraMap R Ad)).toAlgebra
  have hLΩ : IsUnit (L : Ω) := by simpa only [map_natCast] using hLR.map (algebraMap R Ω)
  obtain ⟨j₀, hj₀_def⟩ : ∃ j₀ : Ω, j₀ = fAdΩ (algebraMap R[X] Ad Polynomial.X) := ⟨_, rfl⟩
  have hd_eq : fAdΩ (algebraMap R[X] Ad d) = j₀ * (j₀ - 1728) := by
    change fAdΩ ((algebraMap R[X] Ad) (Polynomial.X * (Polynomial.X - 1728))) = _
    rw [(algebraMap R[X] Ad).map_mul, (algebraMap R[X] Ad).map_sub,
      map_ofNat (algebraMap R[X] Ad), fAdΩ.map_mul, fAdΩ.map_sub, map_ofNat fAdΩ, ← hj₀_def]
  have hd_unit : IsUnit (j₀ * (j₀ - 1728)) := by
    rw [← hd_eq]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Ad) d).map fAdΩ
  have hj₀ : j₀ ≠ 0 := fun h0 ↦ hd_unit.ne_zero (by rw [h0, zero_mul])
  have hj₀' : j₀ - 1728 ≠ 0 := fun h0 ↦ hd_unit.ne_zero (by rw [h0, mul_zero])
  let toT : Y1CoordRing R L →ₐ[R] T :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight (R := Ad) (A := Ω) (B := Bd)).toRingHom.comp
          (algebraMap (Y1CoordRing R L) Bd)
      commutes' := fun r ↦ by
        change (1 : Ω) ⊗ₜ[Ad]
          algebraMap (Y1CoordRing R L) Bd (algebraMap R (Y1CoordRing R L) r) = _
        have h1 : algebraMap (Y1CoordRing R L) Bd (algebraMap R (Y1CoordRing R L) r) =
            algebraMap Ad Bd (algebraMap R[X] Ad (Polynomial.C r)) := by
          rw [← (y1JAlgHom R L).commutes r]
          change algebraMap (Y1CoordRing R L) Bd (y1JAlgHom R L (Polynomial.C r)) =
            IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d
              (algebraMap R[X] Ad (Polynomial.C r))
          rw [IsLocalization.Away.map, IsLocalization.map_eq]
          rfl
        rw [h1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
        change fAdΩ (algebraMap R[X] Ad (Polynomial.C r)) ⊗ₜ[Ad] (1 : Bd) = _
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R R[X] Ad]
        rfl }
  let liftBC : Ω ⊗[R] Y1CoordRing R L →ₐ[Ω] T :=
    Algebra.TensorProduct.lift (Algebra.ofId Ω T) toT (fun _ _ ↦ Commute.all _ _)
  let eBC := y1CoordRingBaseChangeEquiv R Ω L h4 hLR
  let toT_Ω : Y1CoordRing Ω L →ₐ[Ω] T := liftBC.comp eBC.symm.toAlgHom
  have htoT_j : toT_Ω (y1JInvariant Ω L) = algebraMap Ω T j₀ := by
    have hj : eBC.symm (y1JInvariant Ω L) = 1 ⊗ₜ[R] y1JInvariant R L := by
      apply eBC.injective
      rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul,
        y1CoordRingMap_y1JInvariant]
    change liftBC (eBC.symm (y1JInvariant Ω L)) = _
    rw [hj, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change (1 : Ω) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Bd (y1JInvariant R L) = _
    rw [← y1JAlgHom_X R L]
    have h1 : algebraMap (Y1CoordRing R L) Bd (y1JAlgHom R L Polynomial.X) =
        algebraMap Ad Bd (algebraMap R[X] Ad Polynomial.X) := by
      change _ = IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d
        (algebraMap R[X] Ad Polynomial.X)
      rw [IsLocalization.Away.map, IsLocalization.map_eq]
      rfl
    rw [h1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    change fAdΩ (algebraMap R[X] Ad Polynomial.X) ⊗ₜ[Ad] (1 : Bd) = _
    rw [← hj₀_def]; rfl
  have htoT_eq : ∀ y : Y1CoordRing R L,
      toT y = toT_Ω (y1CoordRingMap (algebraMap R Ω) L h4 y) := fun y ↦ by
    have h1 : eBC.symm (y1CoordRingMap (algebraMap R Ω) L h4 y) = 1 ⊗ₜ[R] y := by
      apply eBC.injective
      rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    change toT y = liftBC (eBC.symm _)
    rw [h1, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hdn_eq : ∀ n : ℕ, (1 : Ω) ⊗ₜ[Ad] algebraMap (Y1CoordRing R L) Bd (y1JAlgHom R L d ^ n) =
      algebraMap Ω T ((j₀ * (j₀ - 1728)) ^ n) := fun n ↦ by
    have h1 : algebraMap (Y1CoordRing R L) Bd (y1JAlgHom R L d ^ n) =
        algebraMap Ad Bd (algebraMap R[X] Ad (d ^ n)) := by
      rw [← map_pow]
      change _ = IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d
        (algebraMap R[X] Ad (d ^ n))
      rw [IsLocalization.Away.map, IsLocalization.map_eq]
      rfl
    rw [h1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    change fAdΩ (algebraMap R[X] Ad (d ^ n)) ⊗ₜ[Ad] (1 : Bd) = _
    rw [(algebraMap R[X] Ad).map_pow, fAdΩ.map_pow, hd_eq]; rfl
  -- Show `Ω[T⁄Ω] = 0` by checking its fiber at every prime `q` of `T`.
  constructor
  apply (Module.support_eq_empty_iff (R := T) (M := Ω[T⁄Ω])).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  refine subsingleton_residueField_tensor_kaehler_of_derivation_zero Ω T q fun πT D ↦ ?_
  let _ : Algebra T Ω := πT.toRingHom.toAlgebra
  have _ : IsScalarTower Ω T Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (πT.commutes c).symm
  let φT_ring : T →+* DualNumber Ω :=
    { toFun := fun x ↦ TrivSqZeroExt.inl (πT x) + TrivSqZeroExt.inr (D x)
      map_one' := by
        ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            map_one, add_zero, TrivSqZeroExt.fst_one]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            D.map_one_eq_zero, zero_add, TrivSqZeroExt.snd_one]
      map_mul' := fun x y ↦ by
        ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.fst_mul, map_mul, add_zero]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, D.leibniz, Algebra.smul_def, zero_add, add_zero]
          change πT x * D y + πT y * D x = πT x * D y + D x * πT y
          ring
      map_zero' := by
        ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            map_zero, add_zero, TrivSqZeroExt.fst_zero]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            map_zero, add_zero, TrivSqZeroExt.snd_zero]
      map_add' := fun x y ↦ by
        ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            map_add, add_zero]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            map_add, zero_add] }
  let φT : T →ₐ[Ω] DualNumber Ω :=
    { toRingHom := φT_ring
      commutes' := fun c ↦ by
        ext
        · exact (by simp only [φT_ring, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, πT.commutes]; rfl)
        · simp only [φT_ring, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, D.map_algebraMap, zero_add]
          rfl }
  let φ : Y1CoordRing Ω L →ₐ[Ω] DualNumber Ω := φT.comp toT_Ω
  have hφj : φ (y1JInvariant Ω L) = TrivSqZeroExt.inl j₀ := by
    change φT (toT_Ω (y1JInvariant Ω L)) = _
    rw [htoT_j, φT.commutes j₀]
    rfl
  have hφ_const := dualNumber_eq_const_of_j_const L h4 hLΩ φ hj₀ hj₀' hφj
  have hD_on_Y : ∀ y : Y1CoordRing R L, D (toT y) = 0 := fun y ↦ by
    rw [htoT_eq y]
    have h2 := congrArg (fun g : Y1CoordRing Ω L →+* DualNumber Ω ↦
      (g (y1CoordRingMap (algebraMap R Ω) L h4 y)).snd) hφ_const
    simpa [φ, φT, φT_ring] using h2
  have hD_on_Bd : ∀ b : Bd, D ((1 : Ω) ⊗ₜ[Ad] b) = 0 := fun b ↦ by
    obtain ⟨⟨y, s⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (y1JAlgHom R L d)) b
    obtain ⟨n, hn⟩ := s.2
    rw [← hn] at hb
    have hprod : ((1 : Ω) ⊗ₜ[Ad] b) * algebraMap Ω T ((j₀ * (j₀ - 1728)) ^ n) = toT y := by
      rw [← hdn_eq n, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hb]; rfl
    have hDprod := congrArg D hprod
    rw [hD_on_Y y, D.leibniz, D.map_algebraMap, smul_zero, zero_add, Algebra.smul_def] at hDprod
    change πT (algebraMap Ω T ((j₀ * (j₀ - 1728)) ^ n)) * D ((1 : Ω) ⊗ₜ[Ad] b) = 0 at hDprod
    rw [πT.commutes] at hDprod
    exact (mul_eq_zero.mp hDprod).resolve_left (pow_ne_zero n hd_unit.ne_zero)
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul c b =>
    have hsm : (c ⊗ₜ[Ad] b : T) = c • ((1 : Ω) ⊗ₜ[Ad] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, D.map_smul, hD_on_Bd b, smul_zero]; rfl
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]

/-- **Formal unramifiedness over the punctured `j`-line**: over `R := Localization.Away (L : ℤ)`
(`4 ≤ L`), `(Y1CoordRing R L)[(j(j - 1728))⁻¹]` is formally unramified over
`R[X][(X(X - 1728))⁻¹]`. -/
theorem formallyUnramified_y1JAlgHom_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let R := Localization.Away (L : ℤ)
    let d : R[X] := X * (X - 1728)
    let Ad := Localization.Away d
    let Bd := Localization.Away (y1JAlgHom R L d)
    let _ : Algebra Ad Bd :=
      (IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d).toAlgebra
    Algebra.FormallyUnramified Ad Bd := by
  intro R d Ad Bd _
  have hfin_R : (y1JAlgHom R L).toRingHom.Finite := ringHomFinite_y1JAlgHom_away L h4
  have hfin_Ad : Module.Finite Ad Bd := moduleFinite_localizationAway_y1 L hfin_R d
  have _ : Algebra.FiniteType Ad Bd := inferInstance
  refine Algebra.FormallyUnramified.of_formallyUnramified_baseChange_field fun K _ _ ↦ ?_
  let Ω := AlgebraicClosure K
  have hΩ : Algebra.FormallyUnramified Ω (Ω ⊗[Ad] Bd) :=
    formallyUnramified_y1JAlgHom_away_fiber L h4 Ω
  let eCancel : Ω ⊗[K] (K ⊗[Ad] Bd) ≃ₐ[Ω] Ω ⊗[Ad] Bd :=
    Algebra.TensorProduct.cancelBaseChange Ad K Ω Ω Bd
  have _ : Algebra.FormallyUnramified Ω (Ω ⊗[K] (K ⊗[Ad] Bd)) :=
    Algebra.FormallyUnramified.of_equiv eCancel.symm
  exact Algebra.FormallyUnramified.of_formallyUnramified_tensorProduct_of_faithfullyFlat Ω

/-- **Étaleness over the punctured `j`-line**: over `R := Localization.Away (L : ℤ)` (`4 ≤ L`),
the localization of `y1JAlgHom R L` away from `X * (X - 1728)` is étale. -/
theorem etale_y1JAlgHom_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let R := Localization.Away (L : ℤ)
    let d : R[X] := X * (X - 1728)
    let Ad := Localization.Away d
    let Bd := Localization.Away (y1JAlgHom R L d)
    let _ : Algebra Ad Bd :=
      (IsLocalization.Away.map Ad Bd (y1JAlgHom R L).toRingHom d).toAlgebra
    Algebra.Etale Ad Bd := by
  intro R d Ad Bd _
  have _ : IsNoetherianRing R :=
    IsLocalization.isNoetherianRing (Submonoid.powers (L : ℤ)) R inferInstance
  have _ : IsNoetherianRing R[X] := inferInstance
  have _ : IsNoetherianRing Ad :=
    IsLocalization.isNoetherianRing (Submonoid.powers d) Ad inferInstance
  have _ : Module.Flat Ad Bd := flat_y1JAlgHom_away L h4
  have _ : Algebra.FormallyUnramified Ad Bd := formallyUnramified_y1JAlgHom_away L h4
  have hfin_R : (y1JAlgHom R L).toRingHom.Finite := ringHomFinite_y1JAlgHom_away L h4
  have _ : Module.Finite Ad Bd := moduleFinite_localizationAway_y1 L hfin_R d
  have _ : Algebra.FinitePresentation Ad Bd :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Base-change étaleness: for any commutative ring `S` in which `L ≥ 4` is invertible and any
element `j ∈ S` with `IsUnit (j * (j - 1728))`, the base change `S ⊗[S[X]] Y1CoordRing S L` along
`X ↦ j` is finite and étale over `S`. -/
theorem finite_and_etale_y1CoordRing_baseChange {S : Type} [CommRing S] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLS : IsUnit (L : S)) (j : S) (hj : IsUnit (j * (j - 1728))) :
    let _ : Algebra S[X] S := (Polynomial.eval₂RingHom (RingHom.id S) j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    Module.Finite S (S ⊗[S[X]] Y1CoordRing S L) ∧ Algebra.Etale S (S ⊗[S[X]] Y1CoordRing S L) := by
  intro _ _
  let R := Localization.Away (L : ℤ)
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  let _ : Algebra R S :=
    (IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom S) (by simpa using hLS)).toAlgebra
  let dR : R[X] := X * (X - 1728)
  let dS : S[X] := X * (X - 1728)
  let AdR := Localization.Away dR
  let BdR := Localization.Away (y1JAlgHom R L dR)
  let AdS := Localization.Away dS
  let BdS := Localization.Away (y1JAlgHom S L dS)
  let _ : Algebra AdR BdR :=
    (IsLocalization.Away.map AdR BdR (y1JAlgHom R L).toRingHom dR).toAlgebra
  let _ : Algebra AdS BdS :=
    (IsLocalization.Away.map AdS BdS (y1JAlgHom S L).toRingHom dS).toAlgebra
  let _ : Algebra AdR AdS :=
    (IsLocalization.Away.lift dR
      (g := (algebraMap S[X] AdS).comp (Polynomial.mapRingHom (algebraMap R S))) (by
        change IsUnit (algebraMap S[X] AdS (Polynomial.map (algebraMap R S) dR))
        rw [show Polynomial.map (algebraMap R S) dR = dS by simp [dR, dS]]
        exact IsLocalization.Away.algebraMap_isUnit dS)).toAlgebra
  have _ : Algebra.Etale AdR BdR := etale_y1JAlgHom_away L h4
  obtain ⟨eBC⟩ := exists_y1AwayBaseChangeEquiv R S L h4 hLR
  have _ : Algebra.Etale AdS BdS := Algebra.Etale.of_equiv eBC
  have hfin_R : (y1JAlgHom R L).toRingHom.Finite := ringHomFinite_y1JAlgHom_away L h4
  have hfin_S : Module.Finite S[X] (Y1CoordRing S L) := by
    let _ : Algebra R[X] S[X] := Polynomial.algebra R S
    let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
    have _ : Module.Finite R[X] (Y1CoordRing R L) := RingHom.finite_algebraMap.mp hfin_R
    obtain ⟨eP, -⟩ := exists_y1CoordRingBaseChangeOverPolyEquiv (R := R) (S := S) L h4 hLR
    have _ : Module.Finite S[X] (S[X] ⊗[R[X]] Y1CoordRing R L) := inferInstance
    exact Module.Finite.equiv eP.toLinearEquiv
  refine ⟨inferInstance, ?_⟩
  -- Since `j * (j - 1728)` is a unit in `S`, `S[X] → S` factors through `AdS` and
  -- `S ⊗[AdS] BdS ≃ₐ[S] S ⊗[S[X]] Y1CoordRing S L`.
  let ev : S[X] →+* S := Polynomial.eval₂RingHom (RingHom.id S) j
  have hev_d : IsUnit (ev dS) := by simpa [ev, dS] using hj
  let _ : Algebra AdS S := (IsLocalization.Away.lift dS (g := ev) hev_d).toAlgebra
  have _ : IsScalarTower S[X] AdS S := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change ev p = IsLocalization.Away.lift dS hev_d (algebraMap S[X] AdS p)
    rw [IsLocalization.Away.lift_eq]
  have _ : IsScalarTower S[X] AdS BdS :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.map_comp (Submonoid.powers dS).le_comap_map).symm
  have _ : Algebra.Etale S (S ⊗[AdS] BdS) := inferInstance
  -- Identify `S ⊗[S[X]] Y1CoordRing S L ≃ₐ[S] S ⊗[AdS] BdS`.
  let fwd : S ⊗[S[X]] Y1CoordRing S L →ₐ[S] S ⊗[AdS] BdS :=
    Algebra.TensorProduct.lift (Algebra.ofId S (S ⊗[AdS] BdS))
      ({ toRingHom :=
           (Algebra.TensorProduct.includeRight (R := AdS) (A := S) (B := BdS)).toRingHom.comp
             (algebraMap (Y1CoordRing S L) BdS)
         commutes' := fun p ↦ by
           change (1 : S) ⊗ₜ[AdS] algebraMap (Y1CoordRing S L) BdS (y1JAlgHom S L p) =
             algebraMap S[X] (S ⊗[AdS] BdS) p
           have h1 : algebraMap (Y1CoordRing S L) BdS (y1JAlgHom S L p) =
               algebraMap AdS BdS (algebraMap S[X] AdS p) := by
             rw [← IsScalarTower.algebraMap_apply S[X] AdS BdS]; rfl
           rw [h1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
           change algebraMap AdS S (algebraMap S[X] AdS p) ⊗ₜ[AdS] (1 : BdS) = _
           rw [← IsScalarTower.algebraMap_apply S[X] AdS S]; rfl } :
        Y1CoordRing S L →ₐ[S[X]] S ⊗[AdS] BdS) (fun _ _ ↦ Commute.all _ _)
  have hy_unit : IsUnit (Algebra.TensorProduct.includeRight (R := S[X]) (A := S)
      (B := Y1CoordRing S L) (y1JAlgHom S L dS)) := by
    have h1 : (1 : S) ⊗ₜ[S[X]] y1JAlgHom S L dS = (ev dS) ⊗ₜ[S[X]] (1 : Y1CoordRing S L) := by
      change (1 : S) ⊗ₜ[S[X]] algebraMap S[X] (Y1CoordRing S L) dS =
        algebraMap S[X] S dS ⊗ₜ[S[X]] (1 : Y1CoordRing S L)
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    change IsUnit ((1 : S) ⊗ₜ[S[X]] y1JAlgHom S L dS)
    rw [h1]
    exact hev_d.map (Algebra.TensorProduct.includeLeftRingHom (R := S[X]) (A := S)
      (B := Y1CoordRing S L))
  let bwdBd_ring : BdS →+* S ⊗[S[X]] Y1CoordRing S L :=
    IsLocalization.Away.lift (y1JAlgHom S L dS)
      (g := (Algebra.TensorProduct.includeRight (R := S[X]) (A := S)
        (B := Y1CoordRing S L)).toRingHom) hy_unit
  let bwdBd : BdS →ₐ[AdS] S ⊗[S[X]] Y1CoordRing S L :=
    { toRingHom := bwdBd_ring
      commutes' := fun a ↦ by
        obtain ⟨⟨p, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers dS) a
        obtain ⟨n, hn⟩ := s.2
        rw [← hn] at ha
        have hu :
            IsUnit (algebraMap AdS (S ⊗[S[X]] Y1CoordRing S L) (algebraMap S[X] AdS (dS ^ n))) := by
          rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit dS).pow n).map _
        apply hu.mul_right_cancel
        have hbase : ∀ q : S[X], bwdBd_ring (algebraMap AdS BdS (algebraMap S[X] AdS q)) =
            algebraMap AdS (S ⊗[S[X]] Y1CoordRing S L) (algebraMap S[X] AdS q) := fun q ↦ by
          rw [← IsScalarTower.algebraMap_apply S[X] AdS BdS,
            IsScalarTower.algebraMap_apply S[X] (Y1CoordRing S L) BdS,
            IsLocalization.Away.lift_eq]
          change (1 : S) ⊗ₜ[S[X]] algebraMap S[X] (Y1CoordRing S L) q =
            algebraMap AdS S (algebraMap S[X] AdS q) ⊗ₜ[S[X]] (1 : Y1CoordRing S L)
          rw [← IsScalarTower.algebraMap_apply S[X] AdS S,
            ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
        have hl : bwdBd_ring (algebraMap AdS BdS a) *
              algebraMap AdS (S ⊗[S[X]] Y1CoordRing S L) (algebraMap S[X] AdS (dS ^ n)) =
            bwdBd_ring (algebraMap AdS BdS (a * algebraMap S[X] AdS (dS ^ n))) := by
          rw [← hbase (dS ^ n), ← map_mul bwdBd_ring, ← map_mul (algebraMap AdS BdS)]
        change bwdBd_ring (algebraMap AdS BdS a) *
            algebraMap AdS (S ⊗[S[X]] Y1CoordRing S L) (algebraMap S[X] AdS (dS ^ n)) = _
        rw [hl, ha, hbase p, ← ha, map_mul (algebraMap AdS (S ⊗[S[X]] Y1CoordRing S L))] }
  let bwd : S ⊗[AdS] BdS →ₐ[S] S ⊗[S[X]] Y1CoordRing S L :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) bwdBd (fun _ _ ↦ Commute.all _ _)
  let e : S ⊗[S[X]] Y1CoordRing S L ≃ₐ[S] S ⊗[AdS] BdS := AlgEquiv.ofAlgHom fwd bwd (by
    apply Algebra.TensorProduct.ext'; intro s b
    have hdecomp : s ⊗ₜ[AdS] b = algebraMap S (S ⊗[AdS] BdS) s * ((1 : S) ⊗ₜ[AdS] b) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hdecomp, map_mul (fwd.comp bwd), map_mul (AlgHom.id S _),
      (fwd.comp bwd).commutes s, (AlgHom.id S _).commutes s]
    congr 1
    have hright : (fwd.comp bwd).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := AdS) (A := S) (B := BdS)).toRingHom =
        (Algebra.TensorProduct.includeRight (R := AdS) (A := S) (B := BdS)).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (y1JAlgHom S L dS))
      apply RingHom.ext; intro y
      change fwd (bwd ((1 : S) ⊗ₜ[AdS] algebraMap (Y1CoordRing S L) BdS y)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change fwd (bwdBd_ring (algebraMap (Y1CoordRing S L) BdS y)) = _
      rw [IsLocalization.Away.lift_eq]
      change fwd ((1 : S) ⊗ₜ[S[X]] y) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    exact congrArg (fun g : BdS →+* S ⊗[AdS] BdS ↦ g b) hright)
    (by
      apply Algebra.TensorProduct.ext'; intro s y
      change bwd (fwd (s ⊗ₜ[S[X]] y)) = s ⊗ₜ[S[X]] y
      rw [Algebra.TensorProduct.lift_tmul]
      change bwd ((s ⊗ₜ[AdS] (1 : BdS)) * ((1 : S) ⊗ₜ[AdS] algebraMap (Y1CoordRing S L) BdS y)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.lift_tmul]
      change (s ⊗ₜ[S[X]] (1 : Y1CoordRing S L)) *
        bwdBd_ring (algebraMap (Y1CoordRing S L) BdS y) = _
      rw [IsLocalization.Away.lift_eq]
      change (s ⊗ₜ[S[X]] (1 : Y1CoordRing S L)) * ((1 : S) ⊗ₜ[S[X]] y) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  exact Algebra.Etale.of_equiv e.symm

end EtaleOverJLine

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
