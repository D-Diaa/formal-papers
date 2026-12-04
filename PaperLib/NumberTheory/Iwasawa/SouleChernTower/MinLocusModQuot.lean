/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclotomicGaloisTransfer

import Mathlib.Data.Nat.Prime.Factorial

/-!
# All-Level Kummer Quotient Embeddings and Factorial-Cokernel Surjectivity

Following C. Soulé (*Invent. Math.* **55** (1979), 251–295, §§2–3) and W. G. Dwyer and
E. M. Friedlander (*Trans. Amer. Math. Soc.* **292** (1985), 247–280), this module constructs
all-level mod-`r^m` Kummer quotient embeddings of `MinLocusPadicH2`, transition homomorphisms
`modQuotPowStep`, and positive-level mod-`r^{m+1}` quotient factorizations `modQuotFactorPos`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Function NumberField
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.KaroubiSteinbergSymbol
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclotomicGaloisTransfer
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MinLocusModQuot

universe u

/-! ### 1. All-Level Kummer Quotient Embeddings of `MinLocusPadicH2` -/

/-- Every `(r ^ m)`-multiple in `MinLocusPadicH2 F₀ r w` vanishes under `minLocusProj F₀ r w m`
(`\label{thm:sct-ecs-results}`). -/
theorem nsmul_mem_ker_minLocusProj (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    ∀ c ∈ nsmulSubgroup (r ^ m) (MinLocusPadicH2 F₀ r w), minLocusProj F₀ r w m c = 0 := by
  rintro c ⟨d, rfl⟩
  exact (mem_ker_minLocusProj_iff F₀ r w m ((r ^ m) • d)).mpr ⟨d, rfl⟩

/-- Canonical level-`m` Kummer homomorphism
`modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w) →+ MinLocusModPowH2 F₀ r w m`
(`\label{def:sct-ecs-carriers}`). -/
@[expose] def minLocusModQuotToPow (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w) →+ MinLocusModPowH2 F₀ r w m :=
  QuotientAddGroup.lift (nsmulSubgroup (r ^ m) (MinLocusPadicH2 F₀ r w))
    (minLocusProj F₀ r w m) (nsmul_mem_ker_minLocusProj F₀ r w m)

/-- Evaluation of `minLocusModQuotToPow F₀ r w m` on `modQuotMk`
(`\label{thm:sct-ecs-results}`). -/
@[simp]
theorem minLocusModQuotToPow_mk (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) (c : MinLocusPadicH2 F₀ r w) :
    minLocusModQuotToPow F₀ r w m (modQuotMk (r ^ m) (MinLocusPadicH2 F₀ r w) c) =
      minLocusProj F₀ r w m c :=
  rfl

/-- Unconditional injectivity of `minLocusModQuotToPow F₀ r w m` across all levels `m : ℕ`
(`\label{thm:sct-ecs-results}`). -/
theorem injective_minLocusModQuotToPow (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    Function.Injective (minLocusModQuotToPow F₀ r w m) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  rw [AddMonoidHom.mem_ker] at hq
  obtain ⟨c, rfl⟩ := surjective_modQuotMk (r ^ m) (MinLocusPadicH2 F₀ r w) q
  rw [minLocusModQuotToPow_mk] at hq
  have hker : c ∈ (minLocusProj F₀ r w m).ker := hq
  obtain ⟨d, hd⟩ := (mem_ker_minLocusProj_iff F₀ r w m c).mp hker
  rw [AddSubgroup.mem_bot]
  change (c : MinLocusPadicH2 F₀ r w ⧸ nsmulSubgroup (r ^ m) (MinLocusPadicH2 F₀ r w)) = 0
  rw [QuotientAddGroup.eq_zero_iff, mem_nsmulSubgroup_iff]
  exact ⟨d, hd⟩

/-- Canonical additive isomorphism
`modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w) ≃+ ↥(minLocusProj F₀ r w m).range`
(`\label{def:sct-ecs-carriers}`). -/
@[expose] def minLocusModQuotEquivRange (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w) ≃+ ↥(minLocusProj F₀ r w m).range :=
  AddEquiv.ofBijective
    ((minLocusModQuotToPow F₀ r w m).codRestrict (minLocusProj F₀ r w m).range fun q ↦ by
      obtain ⟨c, rfl⟩ := surjective_modQuotMk (r ^ m) (MinLocusPadicH2 F₀ r w) q
      exact ⟨c, rfl⟩)
    ⟨fun q₁ q₂ h ↦ injective_minLocusModQuotToPow F₀ r w m (congrArg Subtype.val h),
      by
        rintro ⟨_, ⟨c, rfl⟩⟩
        exact ⟨modQuotMk (r ^ m) (MinLocusPadicH2 F₀ r w) c, Subtype.ext rfl⟩⟩

/-- Unconditional finiteness and cardinality bound
`Nat.card (modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w)) ≤ Nat.card (MinLocusModPowH2 F₀ r w m)`
across all levels `m : ℕ` (`\label{thm:sct-ecs-results}`). -/
theorem finite_and_card_modQuot_pow_le (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    Finite (modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w)) ∧
      Nat.card (modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w)) ≤
        Nat.card (MinLocusModPowH2 F₀ r w m) := by
  have _ : Finite (MinLocusModPowH2 F₀ r w m) := finite_minLocusModPowH2 F₀ r w m
  have hinj := injective_minLocusModQuotToPow F₀ r w m
  exact ⟨Finite.of_injective _ hinj, Nat.card_le_card_of_injective _ hinj⟩

/-- Scalar-quotient transition homomorphism `modQuotGroup (r ^ n) A →+ modQuotGroup (r ^ m) A` for
`m ≤ n` (`\label{def:sct-ecs-carriers}`). -/
@[expose] def modQuotPowStep (r : ℕ) {m n : ℕ} (h : m ≤ n) (A : Type u) [AddCommGroup A] :
    modQuotGroup (r ^ n) A →+ modQuotGroup (r ^ m) A :=
  QuotientAddGroup.map (nsmulSubgroup (r ^ n) A) (nsmulSubgroup (r ^ m) A) (AddMonoidHom.id A)
    (by
      rintro _ ⟨a, rfl⟩
      refine ⟨(r ^ (n - m)) • a, ?_⟩
      change (r ^ m) • ((r ^ (n - m)) • a) = (r ^ n) • a
      rw [← mul_nsmul', ← pow_add, Nat.add_sub_cancel' h])

/-- Commutativity `(minLocusStep F₀ r w h).comp (minLocusModQuotToPow F₀ r w n) =
(minLocusModQuotToPow F₀ r w m).comp (modQuotPowStep r h _)` across `m ≤ n`
(`\label{thm:sct-ecs-results}`). -/
theorem minLocusStep_comp_modQuotToPow (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) {m n : ℕ} (h : m ≤ n) :
    (minLocusStep F₀ r w h).comp (minLocusModQuotToPow F₀ r w n) =
      (minLocusModQuotToPow F₀ r w m).comp
        (modQuotPowStep r h (MinLocusPadicH2 F₀ r w)) := by
  ext q
  obtain ⟨c, rfl⟩ := surjective_modQuotMk (r ^ n) (MinLocusPadicH2 F₀ r w) q
  have hstep := DFunLike.congr_fun (minLocusStep_comp_proj F₀ r w h) c
  dsimp only [AddMonoidHom.comp_apply] at hstep ⊢
  rw [minLocusModQuotToPow_mk, hstep]
  rfl

/-! ### 2. Factorial Coprimality, All-Level Surjectivity, and Irregular K-Quotient Non-Vanishing -/

/-- For every prime `r` and weight `i` with `2 * i < r`, `(2 * i)!` is coprime to `r`
(`\label{thm:sct-ecs-results}`). -/
theorem coprime_factorial_of_two_mul_lt (r : ℕ) [hr : Fact r.Prime] {i : ℕ}
    (hlt : 2 * i < r) :
    Nat.Coprime (2 * i).factorial r := by
  refine Nat.Coprime.symm (hr.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
  have hle : r ≤ 2 * i := hr.out.dvd_factorial.mp hdvd
  omega

/-- In the regime `2 * i < r`, any positive-level homomorphism `φ : K →+ MinLocusModPowH2 F₀ r w
(m + 1)` hitting `(2 * i)! • y` for all `y` is surjective (`\label{thm:sct-ecs-results}`). -/
theorem surjective_posChern_of_lt {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ)
    {i : ℕ} (hlt : 2 * i < r)
    (φ : K →+ MinLocusModPowH2 F₀ r w (m + 1))
    (hcoker : ∀ y : MinLocusModPowH2 F₀ r w (m + 1), (2 * i).factorial • y ∈ φ.range) :
    Function.Surjective φ := fun y ↦ by
  have hcop := coprime_factorial_of_two_mul_lt r hlt
  let y₀ := (coprimeNsmulEquiv F₀ r w m hcop).symm y
  obtain ⟨x, hx⟩ := hcoker y₀
  refine ⟨x, ?_⟩
  rw [hx]
  exact (coprimeNsmulEquiv F₀ r w m hcop).apply_symm_apply y

/-- Every homomorphism `φ : K →+ MinLocusModPowH2 F₀ r w (m + 1)` factors canonically through
`modQuotGroup (r ^ (m + 1)) K` (`\label{def:sct-ecs-carriers}`). -/
@[expose] def modQuotFactorPos {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ)
    (φ : K →+ MinLocusModPowH2 F₀ r w (m + 1)) :
    modQuotGroup (r ^ (m + 1)) K →+ MinLocusModPowH2 F₀ r w (m + 1) :=
  QuotientAddGroup.lift (nsmulSubgroup (r ^ (m + 1)) K) φ
    (by
      rintro _ ⟨x, rfl⟩
      change φ ((r ^ (m + 1)) • x) = 0
      rw [map_nsmul]
      exact pow_nsmul_minLocusModPowH2_eq_zero F₀ r w (m + 1) (φ x))

/-- In the regime `2 * i < r`, `modQuotFactorPos` is surjective whenever `φ` hits `(2 * i)! • y`
(`\label{thm:sct-ecs-results}`). -/
theorem surjective_modQuotFactorPos_of_lt {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ)
    {i : ℕ} (hlt : 2 * i < r)
    (φ : K →+ MinLocusModPowH2 F₀ r w (m + 1))
    (hcoker : ∀ y : MinLocusModPowH2 F₀ r w (m + 1), (2 * i).factorial • y ∈ φ.range) :
    Function.Surjective (modQuotFactorPos F₀ r w m φ) := fun y ↦ by
  obtain ⟨x, hx⟩ := surjective_posChern_of_lt F₀ r w m hlt φ hcoker y
  exact ⟨modQuotMk (r ^ (m + 1)) K x, hx⟩

/-- At any irregular pair `¬ Subsingleton (MinLocusModOneH2 F₀ r w)` in the range `2 * i < r`,
existence of a level-`1` map `φ : K →+ MinLocusModPowH2 F₀ r w 1` hitting `(2 * i)! • y` forces
`¬ Subsingleton (modQuotGroup r K)` (`\label{thm:sct-ecs-results}`). -/
theorem nontrivial_modQuotK_of_irregular_posChern {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {i : ℕ} (hlt : 2 * i < r)
    (hIrreg : ¬ Subsingleton (MinLocusModOneH2 F₀ r w))
    (φ : K →+ MinLocusModPowH2 F₀ r w 1)
    (hcoker : ∀ y : MinLocusModPowH2 F₀ r w 1, (2 * i).factorial • y ∈ φ.range) :
    ¬ Subsingleton (modQuotGroup r K) := by
  intro hSub
  apply hIrreg
  have hSubPow : Subsingleton (modQuotGroup (r ^ 1) K) := by
    rw [pow_one]
    exact hSub
  have hSurj := surjective_modQuotFactorPos_of_lt F₀ r w 0 hlt φ hcoker
  exact @Function.Surjective.subsingleton _ _ _ hSubPow hSurj


end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MinLocusModQuot
