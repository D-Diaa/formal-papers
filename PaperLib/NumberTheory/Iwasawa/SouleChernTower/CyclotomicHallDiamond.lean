/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Hall–Sylow Complement Diamond and Prime-Degree Kummer Tower

For any prime `r`, any `m : ℕ`, and any level-`r ^ (m + 1)` cyclotomic extension `E / F₀` of
number fields with primitive `r ^ (m + 1)`-th root of unity `ζ ∈ E`, this module establishes under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. The Kummer subextension filtration `cycStepField F₀ E r m ζ k = F₀(ζ ^ (r ^ (m - k)))`
   (`0 ≤ k ≤ m`) from `F₁ = F₀(ζ_r)` (`k = 0`) to `E` (`k = m`), where every step
   `cycStepField k ⊆ cycStepField (k + 1)` is a level-`r ^ (k + 2)` cyclotomic extension of
   degree `1` or `r`, yielding `Module.finrank F₁ E ∣ r ^ m` and
   `Module.finrank F₀ F₁ ∣ r - 1` (`Nat.Coprime (Module.finrank F₀ F₁) r`).
2. The canonical Hall–Sylow complement subgroup `Δ = {g ∈ Gal(E / F₀) | g ^ [F₁ : F₀] = 1}` and
   fixed field `K₀ = E ^ Δ` (`hallComplementField`), giving the linearly disjoint Galois diamond
   `(F₀, K₀, F₁, E)` with `[E : K₀] = [F₁ : F₀]`, `[K₀ : F₀] = [E : F₁] ∣ r ^ m`,
   `[E : F₀] = [K₀ : F₀] * [F₁ : F₀]`, and bijective multiplication
   `F₁ ⊗[F₀] K₀ ≃ₐ[F₀] E` (`bijective_tensorLift_hallDiamond`).
-/

public noncomputable section

open Function NumberField Polynomial
open scoped BigOperators NumberField TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclotomicHallDiamond

section CyclotomicTower

/-- Every subalgebra of a finite-dimensional field extension is closed under inverses
(`\label{lem:sct-chd-tower}`). -/
private theorem subalgebra_inv_mem {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (S : Subalgebra K L) {y : L} (hy : y ∈ S) : y⁻¹ ∈ S := by
  by_cases hy0 : y = 0
  · rw [hy0, inv_zero]; exact S.zero_mem
  · let f : S →ₗ[K] S :=
      { toFun := fun z ↦ ⟨y * z.1, S.mul_mem hy z.2⟩
        map_add' := fun a b ↦ Subtype.ext (mul_add y a.1 b.1)
        map_smul' := fun c a ↦ Subtype.ext (by
          simp only [RingHom.id_apply, Algebra.smul_def]
          change y * (algebraMap K L c * a.1) = algebraMap K L c * (y * a.1); ring) }
    have hf_inj : Function.Injective f := fun a b hab ↦
      Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hab))
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hf_inj 1
    have hzy : y * z.1 = 1 := congrArg Subtype.val hz
    have hinv : y⁻¹ = z.1 := inv_eq_of_mul_eq_one_right hzy
    exact hinv ▸ z.2

/-- Raising a primitive `r ^ (a + b)`-th root of unity to the `r ^ a`-th power yields a primitive
`r ^ b`-th root of unity (`\label{lem:sct-chd-tower}`). -/
theorem isPrimitiveRoot_pow_primePow {r : ℕ} [Fact r.Prime] {E : Type} [Field E] {ζ : E} {a b : ℕ}
    (hζ : IsPrimitiveRoot ζ (r ^ (a + b))) : IsPrimitiveRoot (ζ ^ (r ^ a)) (r ^ b) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← pow_mul, ← pow_add, hζ.pow_eq_one], fun l hl ↦ ?_⟩
  rw [← pow_mul] at hl
  have hdvd : r ^ (a + b) ∣ r ^ a * l := hζ.dvd_of_pow_eq_one (r ^ a * l) hl
  rw [pow_add] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : r.Prime).pos a) hdvd

/-- Commutativity of the cyclotomic Galois group `Gal(E / F₀)` (`\label{lem:sct-chd-tower}`). -/
theorem cycGal_comm (F₀ E : Type) [Field F₀] [Field E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime]
    (m : ℕ) [IsCyclotomicExtension {r ^ (m + 1)} F₀ E] (g h : E ≃ₐ[F₀] E) : g * h = h * g := by
  have _ : NeZero (r ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (Fact.out : r.Prime).ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec (r ^ (m + 1)) F₀ E
  exact hζ.autToPow_injective F₀ (by rw [map_mul, map_mul, mul_comm])

/-- Every intermediate field `M` of a cyclotomic extension `E / F₀` is Galois over `F₀`
(`\label{lem:sct-chd-tower}`). -/
theorem isGalois_intermediateField_of_cyc (F₀ E : Type) [Field F₀] [NumberField F₀] [Field E]
    [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E] (M : IntermediateField F₀ E) : IsGalois F₀ M := by
  have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
  have _ : IsGalois F₀ E := IsCyclotomicExtension.isGalois {r ^ (m + 1)} F₀ E
  have _ : M.fixingSubgroup.Normal :=
    ⟨fun g hg h ↦ by
      rw [cycGal_comm F₀ E r m h g, mul_assoc, mul_inv_cancel, mul_one]; exact hg⟩
  have hgal : IsGalois F₀ (IntermediateField.fixedField M.fixingSubgroup) :=
    IsGalois.of_fixedField_normal_subgroup M.fixingSubgroup
  rwa [IsGalois.fixedField_fixingSubgroup M] at hgal

/-- Adjoining a primitive `n`-th root of unity `μ ∈ B` over `A ≤ B` yields
`IsCyclotomicExtension {n} A B` (`\label{lem:sct-chd-tower}`). -/
theorem isCyclotomicExtension_adjoin_primRoot {F₀ E : Type} [Field F₀] [NumberField F₀]
    [Field E] [NumberField E] [Algebra F₀ E] {A B : IntermediateField F₀ E} (hAB : A ≤ B)
    {n : ℕ} (hn : n ≠ 0) {μ : E} (hμ : IsPrimitiveRoot μ n) (hμB : μ ∈ B)
    (hgen : B = IntermediateField.adjoin F₀ {μ} ⊔ A) :
    let _ : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
    IsCyclotomicExtension {n} A B := by
  let _ : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
  have _ : IsScalarTower F₀ A B := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  have _ : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
  have _ : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite F₀ A B
  refine ⟨fun {k} hk _ ↦ ?_, fun x ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp hk with rfl
    exact ⟨⟨μ, hμB⟩,
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap B E) hμ (algebraMap B E).injective⟩
  · let S : Subalgebra A B := Algebra.adjoin A {b : B | ∃ k ∈ ({n} : Set ℕ), k ≠ 0 ∧ b ^ k = 1}
    let S_E : IntermediateField F₀ E :=
      { carrier := {y : E | ∃ b : B, b ∈ S ∧ (b : E) = y}
        add_mem' := fun {_ _} ⟨b₁, hb₁, h1⟩ ⟨b₂, hb₂, h2⟩ ↦
          ⟨b₁ + b₂, S.add_mem hb₁ hb₂, by rw [← h1, ← h2]; rfl⟩
        zero_mem' := ⟨0, S.zero_mem, rfl⟩
        mul_mem' := fun {_ _} ⟨b₁, hb₁, h1⟩ ⟨b₂, hb₂, h2⟩ ↦
          ⟨b₁ * b₂, S.mul_mem hb₁ hb₂, by rw [← h1, ← h2]; rfl⟩
        one_mem' := ⟨1, S.one_mem, rfl⟩
        algebraMap_mem' := fun c ↦
          ⟨algebraMap A B (algebraMap F₀ A c), S.algebraMap_mem _, rfl⟩
        inv_mem' := fun {_} ⟨b, hb, h1⟩ ↦
          ⟨b⁻¹, subalgebra_inv_mem S hb, by rw [← h1]; rfl⟩ }
    have hμ_S : (⟨μ, hμB⟩ : B) ∈ S :=
      Algebra.subset_adjoin ⟨n, Set.mem_singleton n, hn, Subtype.ext hμ.pow_eq_one⟩
    have hle : B ≤ S_E := by
      rw [hgen, sup_le_iff]
      refine ⟨IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        ⟨⟨μ, hμB⟩, hμ_S, rfl⟩), fun a ha ↦ ⟨algebraMap A B ⟨a, ha⟩, S.algebraMap_mem _, rfl⟩⟩
    obtain ⟨b, hb, hbx⟩ := hle x.2
    exact (Subtype.ext hbx : b = x) ▸ hb

/-- The `k`-th cyclotomic Kummer intermediate field `F₀(ζ ^ (r ^ (m - k)))` inside `E`
(`\label{def:sct-chd-step}`). -/
@[expose] def cycStepField (F₀ E : Type) [Field F₀] [Field E] [Algebra F₀ E] (r m : ℕ) (ζ : E)
    (k : ℕ) : IntermediateField F₀ E :=
  IntermediateField.adjoin F₀ {ζ ^ (r ^ (m - k))}

/-- Monotonicity `cycStepField k ≤ cycStepField (k + 1)` for `k < m`
(`\label{lem:sct-chd-tower}`). -/
theorem cycStepField_le_succ (F₀ E : Type) [Field F₀] [Field E] [Algebra F₀ E] (r m : ℕ) (ζ : E)
    {k : ℕ} (hk : k < m) :
    cycStepField F₀ E r m ζ k ≤ cycStepField F₀ E r m ζ (k + 1) := by
  rw [cycStepField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hpow : ζ ^ (r ^ (m - k)) = (ζ ^ (r ^ (m - (k + 1)))) ^ r := by
    rw [← pow_mul, ← pow_succ, show m - (k + 1) + 1 = m - k by omega]
  rw [hpow]
  exact pow_mem (IntermediateField.subset_adjoin F₀ _ (Set.mem_singleton _)) r

/-- Monotonicity `cycStepField j ≤ cycStepField k` for `j ≤ k ≤ m`
(`\label{lem:sct-chd-tower}`). -/
theorem cycStepField_mono (F₀ E : Type) [Field F₀] [Field E] [Algebra F₀ E] (r m : ℕ) (ζ : E)
    {j k : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) :
    cycStepField F₀ E r m ζ j ≤ cycStepField F₀ E r m ζ k := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp hjk
    subst hj; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans
        (cycStepField_le_succ F₀ E r m ζ (by omega))

/-- At `k = m`, `cycStepField F₀ E r m ζ m = ⊤` (`\label{lem:sct-chd-tower}`). -/
@[simp] theorem cycStepField_top (F₀ E : Type) [Field F₀] [NumberField F₀] [Field E] [NumberField E]
    [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ) [IsCyclotomicExtension {r ^ (m + 1)} F₀ E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) :
    cycStepField F₀ E r m ζ m = ⊤ := by
  have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
  rw [eq_top_iff]; intro x _
  have hx := IsCyclotomicExtension.adjoin_roots (S := {r ^ (m + 1)}) (A := F₀) x
  have hsub : Algebra.adjoin F₀ {b : E | ∃ n ∈ ({r ^ (m + 1)} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} ≤
      (cycStepField F₀ E r m ζ m).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro b ⟨n, hn, _, hbn⟩
    rcases Set.mem_singleton_iff.mp hn with rfl
    obtain ⟨a, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hbn
    have hζm : ζ ∈ cycStepField F₀ E r m ζ m := by
      have hmem := IntermediateField.subset_adjoin F₀ {ζ ^ (r ^ (m - m))} (Set.mem_singleton _)
      simpa [cycStepField] using hmem
    exact pow_mem hζm a
  exact hsub hx

/-- At `k = 0`, `cycStepField F₀ E r m ζ 0` is a level-`r` cyclotomic extension of `F₀`
(`\label{lem:sct-chd-tower}`). -/
theorem isCyclotomicExtension_cycStepField_zero (F₀ E : Type) [Field F₀] [NumberField F₀]
    [Field E] [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) :
    IsCyclotomicExtension {r} F₀ (cycStepField F₀ E r m ζ 0) := by
  have hζr : IsPrimitiveRoot (ζ ^ (r ^ m)) r := by
    have h := isPrimitiveRoot_pow_primePow (a := m) (b := 1) (by simpa only [pow_one] using hζ)
    simpa only [pow_one] using h
  have hmem : ζ ^ (r ^ m) ∈ cycStepField F₀ E r m ζ 0 := by
    simpa [cycStepField] using IntermediateField.subset_adjoin F₀ {ζ ^ (r ^ (m - 0))}
      (Set.mem_singleton _)
  have hbot : cycStepField F₀ E r m ζ 0 =
      IntermediateField.adjoin F₀ {ζ ^ (r ^ m)} ⊔ (⊥ : IntermediateField F₀ E) := by
    simp [cycStepField]
  have hcyc := isCyclotomicExtension_adjoin_primRoot (A := ⊥) (B := cycStepField F₀ E r m ζ 0)
    bot_le (Fact.out : r.Prime).ne_zero hζr hmem hbot
  refine ⟨fun {k} hk _ ↦ ?_, fun x ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hk]
    exact ⟨⟨ζ ^ (r ^ m), hmem⟩,
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap (cycStepField F₀ E r m ζ 0) E) hζr
        (algebraMap (cycStepField F₀ E r m ζ 0) E).injective⟩
  · have hx := @IsCyclotomicExtension.adjoin_roots {r} _ _ _ _ _ hcyc x
    refine Algebra.adjoin_induction (fun b hb ↦ Algebra.subset_adjoin hb)
      (fun c ↦ ?_) (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hx
    obtain ⟨c₀, hc₀⟩ := IntermediateField.mem_bot.mp c.2
    have hce : (IntermediateField.inclusion (bot_le : (⊥ : IntermediateField F₀ E) ≤
          cycStepField F₀ E r m ζ 0)) c = algebraMap F₀ (cycStepField F₀ E r m ζ 0) c₀ :=
      Subtype.ext hc₀.symm
    change (IntermediateField.inclusion _) c ∈ _
    rw [hce]; exact Subalgebra.algebraMap_mem _ c₀

/-- Every step `cycStepField k ⊆ cycStepField (k + 1)` (`k < m`) is a level-`r ^ (k + 2)`
cyclotomic extension (`\label{lem:sct-chd-tower}`). -/
theorem isCyclotomicExtension_cycStepField_succ (F₀ E : Type) [Field F₀] [NumberField F₀]
    [Field E] [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) {k : ℕ} (hk : k < m) :
    let _ : Algebra (cycStepField F₀ E r m ζ k) (cycStepField F₀ E r m ζ (k + 1)) :=
      (IntermediateField.inclusion (cycStepField_le_succ F₀ E r m ζ hk)).toRingHom.toAlgebra
    IsCyclotomicExtension {r ^ (k + 2)} (cycStepField F₀ E r m ζ k)
      (cycStepField F₀ E r m ζ (k + 1)) := by
  have hμ : IsPrimitiveRoot (ζ ^ (r ^ (m - (k + 1)))) (r ^ (k + 2)) :=
    isPrimitiveRoot_pow_primePow (a := m - (k + 1)) (b := k + 2)
      (by rwa [show m - (k + 1) + (k + 2) = m + 1 by omega])
  have hμB : ζ ^ (r ^ (m - (k + 1))) ∈ cycStepField F₀ E r m ζ (k + 1) :=
    IntermediateField.subset_adjoin F₀ _ (Set.mem_singleton _)
  have hgen : cycStepField F₀ E r m ζ (k + 1) =
      IntermediateField.adjoin F₀ {ζ ^ (r ^ (m - (k + 1)))} ⊔ cycStepField F₀ E r m ζ k :=
    (sup_eq_left.mpr (cycStepField_le_succ F₀ E r m ζ hk)).symm
  exact isCyclotomicExtension_adjoin_primRoot (cycStepField_le_succ F₀ E r m ζ hk)
    (pow_ne_zero (k + 2) (Fact.out : r.Prime).ne_zero) hμ hμB hgen

/-- Every Kummer step `cycStepField k ⊆ cycStepField (k + 1)` (`k < m`) has degree `1` or `r`
(`\label{lem:sct-chd-step-deg}`). -/
theorem finrank_cycStepField_succ_eq_one_or_prime (F₀ E : Type) [Field F₀] [NumberField F₀]
    [Field E] [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) {k : ℕ} (hk : k < m) :
    let _ : Algebra (cycStepField F₀ E r m ζ k) (cycStepField F₀ E r m ζ (k + 1)) :=
      (IntermediateField.inclusion (cycStepField_le_succ F₀ E r m ζ hk)).toRingHom.toAlgebra
    Module.finrank (cycStepField F₀ E r m ζ k) (cycStepField F₀ E r m ζ (k + 1)) = 1 ∨
      Module.finrank (cycStepField F₀ E r m ζ k) (cycStepField F₀ E r m ζ (k + 1)) = r := by
  let A := cycStepField F₀ E r m ζ k
  let B := cycStepField F₀ E r m ζ (k + 1)
  have hAB : A ≤ B := cycStepField_le_succ F₀ E r m ζ hk
  let _ : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
  have _ : IsScalarTower F₀ A B := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  have _ : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
  have _ : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite F₀ A B
  have _ : IsGalois F₀ B := isGalois_intermediateField_of_cyc F₀ E r m B
  have _ : IsGalois A B :=
    { to_isSeparable := Algebra.isSeparable_tower_top_of_isSeparable F₀ A B
      to_normal := Normal.tower_top_of_normal F₀ A B }
  have hζrE : IsPrimitiveRoot (ζ ^ (r ^ m)) r := by
    have h := isPrimitiveRoot_pow_primePow (a := m) (b := 1) (by simpa only [pow_one] using hζ)
    simpa only [pow_one] using h
  have hζrA : ζ ^ (r ^ m) ∈ A := by
    have h0 : ζ ^ (r ^ m) ∈ cycStepField F₀ E r m ζ 0 := by
      simpa [cycStepField] using IntermediateField.subset_adjoin F₀ {ζ ^ (r ^ (m - 0))}
        (Set.mem_singleton _)
    exact cycStepField_mono F₀ E r m ζ (Nat.zero_le k) (by omega) h0
  let z : A := ⟨ζ ^ (r ^ m), hζrA⟩
  have hz : IsPrimitiveRoot z r :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap A E) hζrE (algebraMap A E).injective
  let μ : B := ⟨ζ ^ (r ^ (m - (k + 1))), IntermediateField.subset_adjoin F₀ _ (Set.mem_singleton _)⟩
  have hμE : IsPrimitiveRoot (μ : E) (r ^ (k + 2)) :=
    isPrimitiveRoot_pow_primePow (a := m - (k + 1)) (b := k + 2)
      (by rwa [show m - (k + 1) + (k + 2) = m + 1 by omega])
  have hμ0 : μ ≠ 0 := fun h0 ↦
    hμE.ne_zero (pow_ne_zero (k + 2) (Fact.out : r.Prime).ne_zero) (congrArg Subtype.val h0)
  have hμr : (μ : E) ^ r ∈ A := by
    have hpow : (μ : E) ^ r = ζ ^ (r ^ (m - k)) := by
      change (ζ ^ (r ^ (m - (k + 1)))) ^ r = ζ ^ (r ^ (m - k))
      rw [← pow_mul, ← pow_succ, show m - (k + 1) + 1 = m - k by omega]
    rw [hpow]; exact IntermediateField.subset_adjoin F₀ _ (Set.mem_singleton _)
  let ζB : B := algebraMap A B z
  have hζB : IsPrimitiveRoot ζB r := hz.map_of_injective (algebraMap A B).injective
  have hdiv : ∀ σ : B ≃ₐ[A] B, ∃ c : A, σ μ = algebraMap A B c * μ ∧ c ^ r = 1 := fun σ ↦ by
    have hpow : (σ μ / μ) ^ r = 1 := by
      rw [div_pow, ← map_pow]
      have hμA : μ ^ r = algebraMap A B ⟨(μ : E) ^ r, hμr⟩ := Subtype.ext rfl
      rw [hμA, σ.commutes, ← hμA, div_self (pow_ne_zero r hμ0)]
    obtain ⟨j, _, hj⟩ := hζB.eq_pow_of_pow_eq_one hpow
    refine ⟨z ^ j, ?_, ?_⟩
    · rw [map_pow]; change σ μ = ζB ^ j * μ; rw [hj, div_mul_cancel₀ _ hμ0]
    · rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  let φ : (B ≃ₐ[A] B) →* rootsOfUnity r A :=
    { toFun := fun σ ↦ rootsOfUnity.mkOfPowEq (hdiv σ).choose (hdiv σ).choose_spec.2
      map_one' := by
        apply Subtype.ext; apply Units.ext; apply (algebraMap A B).injective
        let c1 := (hdiv 1).choose
        have h1 : μ = algebraMap A B c1 * μ := (hdiv 1).choose_spec.1
        change algebraMap A B c1 = algebraMap A B 1
        exact (mul_right_cancel₀ hμ0 (h1.symm.trans (one_mul μ).symm)).trans (map_one _).symm
      map_mul' := fun σ τ ↦ by
        apply Subtype.ext; apply Units.ext; apply (algebraMap A B).injective
        let cσ := (hdiv σ).choose
        let cτ := (hdiv τ).choose
        let cστ := (hdiv (σ * τ)).choose
        have hσ : σ μ = algebraMap A B cσ * μ := (hdiv σ).choose_spec.1
        have hτ : τ μ = algebraMap A B cτ * μ := (hdiv τ).choose_spec.1
        have hστ : (σ * τ) μ = algebraMap A B cστ * μ := (hdiv (σ * τ)).choose_spec.1
        have hcalc : (σ * τ) μ = algebraMap A B (cσ * cτ) * μ := by
          rw [AlgEquiv.mul_apply, hτ, map_mul, σ.commutes, hσ, map_mul]; ring
        exact mul_right_cancel₀ hμ0 (hστ.symm.trans hcalc) }
  have hφ_inj : Function.Injective φ := fun σ τ hστ ↦ by
    have hc : (hdiv σ).choose = (hdiv τ).choose :=
      congrArg (fun u : rootsOfUnity r A ↦ (u.1 : A)) hστ
    have hμ_eq : σ μ = τ μ := by rw [(hdiv σ).choose_spec.1, (hdiv τ).choose_spec.1, hc]
    let EqE : IntermediateField F₀ E :=
      { carrier := {y : E | ∃ b : B, (b : E) = y ∧ σ b = τ b}
        add_mem' := fun {_ _} ⟨b₁, h1, e1⟩ ⟨b₂, h2, e2⟩ ↦
          ⟨b₁ + b₂, by rw [← h1, ← h2]; rfl, by rw [map_add, map_add, e1, e2]⟩
        zero_mem' := ⟨0, rfl, by rw [map_zero, map_zero]⟩
        mul_mem' := fun {_ _} ⟨b₁, h1, e1⟩ ⟨b₂, h2, e2⟩ ↦
          ⟨b₁ * b₂, by rw [← h1, ← h2]; rfl, by rw [map_mul, map_mul, e1, e2]⟩
        one_mem' := ⟨1, rfl, by rw [map_one, map_one]⟩
        algebraMap_mem' := fun c ↦
          ⟨algebraMap A B (algebraMap F₀ A c), rfl, by rw [σ.commutes, τ.commutes]⟩
        inv_mem' := fun {_} ⟨b, h1, e1⟩ ↦
          ⟨b⁻¹, by rw [← h1]; rfl, by rw [map_inv₀, map_inv₀, e1]⟩ }
    have hle : B ≤ EqE :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨μ, rfl, hμ_eq⟩)
    apply AlgEquiv.ext; intro x
    obtain ⟨b, hb, hst⟩ := hle x.2
    exact (Subtype.ext hb : b = x) ▸ hst
  have hcard_roots : Nat.card (rootsOfUnity r A) = r := by
    have _ : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
    have hbij : Function.Bijective (fun j : ZMod r ↦
        (rootsOfUnity.mkOfPowEq z hz.pow_eq_one) ^ j.val) := by
      refine ⟨fun a b hab ↦ ?_, fun u ↦ ?_⟩
      · have hval : z ^ a.val = z ^ b.val := by
          have := congrArg (fun w : rootsOfUnity r A ↦ (w.1 : A)) hab
          simpa using this
        exact ZMod.val_injective r (hz.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hval)
      · obtain ⟨j, hj_lt, hj⟩ := hz.eq_pow_of_pow_eq_one (by
          have hu : u.1 ^ r = 1 := u.2
          simpa [Units.val_pow_eq_pow_val] using congrArg (fun w : Aˣ ↦ (w : A)) hu :
          (u.1 : A) ^ r = 1)
        refine ⟨(j : ZMod r), Subtype.ext (Units.ext ?_)⟩
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt] using hj
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, ZMod.card]
  have hdvd : Module.finrank A B ∣ r := by
    have h1 : Nat.card (B ≃ₐ[A] B) = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofInjective φ hφ_inj)
    have h2 : Nat.card φ.range ∣ Nat.card (rootsOfUnity r A) :=
      Subgroup.card_subgroup_dvd_card φ.range
    rw [← h1, IsGalois.card_aut_eq_finrank, hcard_roots] at h2
    exact h2
  exact (Nat.dvd_prime (Fact.out : r.Prime)).mp hdvd

/-- Inductive `r`-power degree bound `Module.finrank (cycStepField 0) (cycStepField k) ∣ r ^ k`
for all `k ≤ m` (`\label{lem:sct-chd-step-deg}`). -/
theorem finrank_cycStepField_zero_dvd_pow (F₀ E : Type) [Field F₀] [NumberField F₀] [Field E]
    [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) {k : ℕ} (hk : k ≤ m) :
    let _ : Algebra (cycStepField F₀ E r m ζ 0) (cycStepField F₀ E r m ζ k) :=
      (IntermediateField.inclusion (cycStepField_mono F₀ E r m ζ (Nat.zero_le k)
        hk)).toRingHom.toAlgebra
    Module.finrank (cycStepField F₀ E r m ζ 0) (cycStepField F₀ E r m ζ k) ∣ r ^ k := by
  induction k with
  | zero =>
    intro alg
    let F₁ := cycStepField F₀ E r m ζ 0
    let e : F₁ ≃ₗ[F₁] F₁ :=
      @LinearEquiv.mk F₁ F₁ _ _ (RingHom.id F₁) (RingHom.id F₁) _ _ F₁ F₁ _ _
        Semiring.toModule (@Algebra.toModule F₁ F₁ _ _ alg)
        ⟨⟨id, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ id (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hfin : @Module.finrank F₁ F₁ _ _ (@Algebra.toModule F₁ F₁ _ _ alg) = 1 :=
      e.finrank_eq.symm.trans (Module.finrank_self F₁)
    change @Module.finrank F₁ F₁ _ _ (@Algebra.toModule F₁ F₁ _ _ alg) ∣ r ^ 0
    rw [hfin]; exact one_dvd _
  | succ k ih =>
    intro _
    let F₁ := cycStepField F₀ E r m ζ 0
    let A := cycStepField F₀ E r m ζ k
    let B := cycStepField F₀ E r m ζ (k + 1)
    let _ : Algebra F₁ A :=
      (IntermediateField.inclusion (cycStepField_mono F₀ E r m ζ (Nat.zero_le k)
        (by omega))).toRingHom.toAlgebra
    let _ : Algebra A B :=
      (IntermediateField.inclusion (cycStepField_le_succ F₀ E r m ζ (by omega))).toRingHom.toAlgebra
    have _ : IsScalarTower F₁ A B := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
    have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
    have _ : FiniteDimensional F₁ A := Module.Finite.of_restrictScalars_finite F₀ F₁ A
    have _ : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite F₀ A B
    change Module.finrank F₁ B ∣ r ^ (k + 1)
    rw [← Module.finrank_mul_finrank F₁ A B, pow_succ]
    have hstep := finrank_cycStepField_succ_eq_one_or_prime F₀ E r m hζ (by omega : k < m)
    have hstep_dvd : Module.finrank A B ∣ r := by
      rcases hstep with h1 | hr
      · rw [h1]; exact one_dvd r
      · rw [hr]
    exact mul_dvd_mul (ih (by omega)) hstep_dvd

/-- Degree bound `Module.finrank (cycStepField 0) E ∣ r ^ m` (`\label{lem:sct-chd-step-deg}`). -/
theorem finrank_cycBase_top_dvd_pow (F₀ E : Type) [Field F₀] [NumberField F₀] [Field E]
    [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) :
    Module.finrank (cycStepField F₀ E r m ζ 0) E ∣ r ^ m := by
  let F₁ := cycStepField F₀ E r m ζ 0
  let Fm := cycStepField F₀ E r m ζ m
  let _ : Algebra F₁ Fm :=
    (IntermediateField.inclusion (cycStepField_mono F₀ E r m ζ (Nat.zero_le m)
      le_rfl)).toRingHom.toAlgebra
  have htop : Fm = ⊤ := cycStepField_top F₀ E r m hζ
  let e : Fm ≃ₗ[F₁] E :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, htop.symm ▸ IntermediateField.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq]
  exact finrank_cycStepField_zero_dvd_pow F₀ E r m hζ le_rfl

/-- Base cyclotomic degree bound `Module.finrank F₀ F₁ ∣ r - 1` and coprimality to `r`
(`\label{lem:sct-chd-step-deg}`). -/
theorem finrank_cycBase_dvd_pred_and_coprime (F₀ E : Type) [Field F₀] [NumberField F₀] [Field E]
    [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) :
    Module.finrank F₀ (cycStepField F₀ E r m ζ 0) ∣ r - 1 ∧
      Nat.Coprime (Module.finrank F₀ (cycStepField F₀ E r m ζ 0)) r := by
  let F₁ := cycStepField F₀ E r m ζ 0
  have _ : IsCyclotomicExtension {r} F₀ F₁ := isCyclotomicExtension_cycStepField_zero F₀ E r m hζ
  have _ : IsGalois F₀ F₁ := IsCyclotomicExtension.isGalois {r} F₀ F₁
  have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
  have _ : FiniteDimensional F₀ F₁ := Module.Finite.of_restrictScalars_finite F₀ F₀ F₁
  have _ : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  have hζ₁ := IsCyclotomicExtension.zeta_spec r F₀ F₁
  have hdvd : Module.finrank F₀ F₁ ∣ r - 1 := by
    have h1 : Nat.card (F₁ ≃ₐ[F₀] F₁) = Nat.card (hζ₁.autToPow F₀).range :=
      Nat.card_congr (Equiv.ofInjective _ (hζ₁.autToPow_injective F₀))
    have h2 : Nat.card (hζ₁.autToPow F₀).range ∣ Nat.card (ZMod r)ˣ :=
      Subgroup.card_subgroup_dvd_card _
    rw [← h1, IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : r.Prime)] at h2
    exact h2
  have hcop_pred : Nat.Coprime (r - 1) r := by
    have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
    rw [← Nat.sub_add_cancel hr1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact ⟨hdvd, hcop_pred.coprime_dvd_left hdvd⟩

end CyclotomicTower

section HallSylowDiamond

/-- The Hall–Sylow complement subgroup `Δ = {g ∈ Gal(E / F₀) | g ^ [F₁ : F₀] = 1}`
(`\label{def:sct-chd-hall}`). -/
@[expose] def hallComplementSubgroup (F₀ E : Type) [Field F₀] [Field E]
    [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E] (ζ : E) :
    Subgroup (E ≃ₐ[F₀] E) where
  carrier := {g | g ^ Module.finrank F₀ (cycStepField F₀ E r m ζ 0) = 1}
  one_mem' := one_pow _
  mul_mem' {a b} ha hb := by
    change (a * b) ^ _ = 1
    rw [Commute.mul_pow (cycGal_comm F₀ E r m a b), ha, hb, one_mul]
  inv_mem' {a} ha := by
    change a⁻¹ ^ _ = 1
    rw [inv_pow, ha, inv_one]

/-- The Hall–Sylow complement fixed field `K₀ = E ^ Δ` (`\label{def:sct-chd-hall}`). -/
@[expose] def hallComplementField (F₀ E : Type) [Field F₀] [Field E]
    [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E] (ζ : E) :
    IntermediateField F₀ E :=
  IntermediateField.fixedField (hallComplementSubgroup F₀ E r m ζ)

/-- Restriction `Δ →* Gal(F₁ / F₀)` is bijective (`\label{thm:sct-chd-diamond}`). -/
theorem bijective_restrictNormal_hallComplement (F₀ E : Type) [Field F₀] [NumberField F₀]
    [Field E] [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) :
    let F₁ := cycStepField F₀ E r m ζ 0
    have _ : Normal F₀ F₁ := (isGalois_intermediateField_of_cyc F₀ E r m F₁).to_normal
    Function.Bijective
      ((AlgEquiv.restrictNormalHom (F := F₀) (K₁ := E) F₁).comp
        (hallComplementSubgroup F₀ E r m ζ).subtype) := by
  let F₁ := cycStepField F₀ E r m ζ 0
  let Δ := hallComplementSubgroup F₀ E r m ζ
  let d₀ := Module.finrank F₀ F₁
  have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
  have _ : FiniteDimensional F₀ F₁ := Module.Finite.of_restrictScalars_finite F₀ F₀ F₁
  have _ : FiniteDimensional F₁ E := Module.Finite.of_restrictScalars_finite F₀ F₁ E
  have _ : IsGalois F₀ E := IsCyclotomicExtension.isGalois {r ^ (m + 1)} F₀ E
  have _ : IsGalois F₀ F₁ := isGalois_intermediateField_of_cyc F₀ E r m F₁
  have _ : Normal F₀ F₁ := inferInstance
  have hcop : Nat.Coprime d₀ (r ^ m) :=
    (finrank_cycBase_dvd_pred_and_coprime F₀ E r m hζ).2.pow_right m
  have hdvd_rm : Module.finrank F₁ E ∣ r ^ m := finrank_cycBase_top_dvd_pow F₀ E r m hζ
  have hbez := Nat.gcd_eq_gcd_ab d₀ (r ^ m)
  rw [hcop.gcd_eq_one] at hbez
  let u : ℤ := Nat.gcdA d₀ (r ^ m)
  let v : ℤ := Nat.gcdB d₀ (r ^ m)
  have huv : (d₀ : ℤ) * u + (r ^ m : ℤ) * v = 1 := by
    have := hbez.symm; push_cast at this; exact this
  have hcard_P : Nat.card F₁.fixingSubgroup = Module.finrank F₁ E := by
    rw [← IntermediateField.finrank_fixedField_eq_card, IsGalois.fixedField_fixingSubgroup]
  have hP_pow : ∀ p ∈ F₁.fixingSubgroup, p ^ (r ^ m) = 1 := fun p hp ↦ by
    obtain ⟨q, hq⟩ := hdvd_rm
    rw [hq, pow_mul, ← hcard_P]
    have _ : Fintype F₁.fixingSubgroup := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have h1 : (⟨p, hp⟩ : F₁.fixingSubgroup) ^ Fintype.card F₁.fixingSubgroup = 1 :=
      pow_card_eq_one
    have h2 : p ^ Fintype.card F₁.fixingSubgroup = 1 := congrArg Subtype.val h1
    rw [h2, one_pow]
  have hE_pow : ∀ g : E ≃ₐ[F₀] E, g ^ (d₀ * r ^ m) = 1 := fun g ↦ by
    have _ : Fintype (E ≃ₐ[F₀] E) := Fintype.ofFinite _
    have hcardE : Fintype.card (E ≃ₐ[F₀] E) ∣ d₀ * r ^ m := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        ← Module.finrank_mul_finrank F₀ F₁ E]
      exact mul_dvd_mul_left d₀ hdvd_rm
    obtain ⟨q, hq⟩ := hcardE
    rw [hq, pow_mul, pow_card_eq_one, one_pow]
  refine ⟨fun a b hab ↦ ?_, fun σ ↦ ?_⟩
  · apply Subtype.ext
    have hker : a.1 * b.1⁻¹ ∈ F₁.fixingSubgroup := by
      change AlgEquiv.restrictNormalHom F₁ a.1 = AlgEquiv.restrictNormalHom F₁ b.1 at hab
      rw [← F₁.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    have hΔ : a.1 * b.1⁻¹ ∈ Δ := Δ.mul_mem a.2 (Δ.inv_mem b.2)
    have h1 : (a.1 * b.1⁻¹) ^ (d₀ : ℤ) = 1 := by
      rw [zpow_natCast]; exact hΔ
    have h2 : (a.1 * b.1⁻¹) ^ ((r ^ m : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]; exact hP_pow _ hker
    have heq1 : a.1 * b.1⁻¹ = 1 := by
      calc a.1 * b.1⁻¹ = (a.1 * b.1⁻¹) ^ (1 : ℤ) := (zpow_one _).symm
        _ = (a.1 * b.1⁻¹) ^ ((d₀ : ℤ) * u + (r ^ m : ℤ) * v) := by rw [huv]
        _ = ((a.1 * b.1⁻¹) ^ (d₀ : ℤ)) ^ u * ((a.1 * b.1⁻¹) ^ ((r ^ m : ℕ) : ℤ)) ^ v := by
            rw [zpow_add, zpow_mul, zpow_mul]; rfl
        _ = 1 := by rw [h1, h2, one_zpow, one_zpow, one_mul]
    exact mul_inv_eq_one.mp heq1
  · obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := F₀) (K₁ := F₁) E σ
    let g' : E ≃ₐ[F₀] E := g ^ ((r ^ m : ℤ) * v)
    have hg'_mem : g' ∈ Δ := by
      change (g ^ ((r ^ m : ℤ) * v)) ^ d₀ = 1
      rw [← zpow_natCast, ← zpow_mul, show (r ^ m : ℤ) * v * (d₀ : ℤ) =
        ((d₀ * r ^ m : ℕ) : ℤ) * v by push_cast; ring, zpow_mul, zpow_natCast, hE_pow g, one_zpow]
    refine ⟨⟨g', hg'_mem⟩, ?_⟩
    change AlgEquiv.restrictNormalHom F₁ g' = σ
    have hsplit : g = g' * g ^ ((d₀ : ℤ) * u) := by
      change g = g ^ ((r ^ m : ℤ) * v) * g ^ ((d₀ : ℤ) * u)
      rw [← zpow_add, add_comm, huv, zpow_one]
    have hkill : AlgEquiv.restrictNormalHom F₁ (g ^ ((d₀ : ℤ) * u)) = 1 := by
      rw [map_zpow, zpow_mul, zpow_natCast, hg]
      have hσ_pow : σ ^ d₀ = 1 := by
        have _ : Fintype (F₁ ≃ₐ[F₀] F₁) := Fintype.ofFinite _
        have hcard : Fintype.card (F₁ ≃ₐ[F₀] F₁) = d₀ := by
          rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank F₀ F₁
        rw [← hcard]; exact pow_card_eq_one
      rw [hσ_pow, one_zpow]
    have hmap := congrArg (AlgEquiv.restrictNormalHom F₁) hsplit
    rw [hg, map_mul, hkill, mul_one] at hmap
    exact hmap.symm

/-- **Hall–Sylow Diamond Degrees and Tensor Bijectivity** (`\label{thm:sct-chd-diamond}`):
for `F₁ = F₀(ζ_r)` and `K₀ = E ^ Δ`, we have `[E : K₀] = [F₁ : F₀]`, `[K₀ : F₀] = [E : F₁] ∣ r ^ m`,
`Nat.Coprime [K₀ : F₀] [F₁ : F₀]`, `[E : F₀] = [K₀ : F₀] * [F₁ : F₀]`, and the canonical
multiplication map `F₁ ⊗[F₀] K₀ →ₐ[F₀] E` is bijective. -/
theorem hallDiamond_finranks_and_bijective (F₀ E : Type) [Field F₀] [NumberField F₀] [Field E]
    [NumberField E] [Algebra F₀ E] (r : ℕ) [Fact r.Prime] (m : ℕ)
    [IsCyclotomicExtension {r ^ (m + 1)} F₀ E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ (r ^ (m + 1))) :
    let F₁ := cycStepField F₀ E r m ζ 0
    let K₀ := hallComplementField F₀ E r m ζ
    Module.finrank K₀ E = Module.finrank F₀ F₁ ∧
    Module.finrank F₀ K₀ = Module.finrank F₁ E ∧
    Nat.Coprime (Module.finrank F₀ K₀) (Module.finrank F₀ F₁) ∧
    Module.finrank F₀ E = Module.finrank F₀ K₀ * Module.finrank F₀ F₁ ∧
    Function.Bijective
      (Algebra.TensorProduct.lift (Algebra.ofId F₁ E) (IsScalarTower.toAlgHom F₀ K₀ E)
        (fun _ _ ↦ Commute.all _ _)) := by
  let F₁ := cycStepField F₀ E r m ζ 0
  let K₀ := hallComplementField F₀ E r m ζ
  let Δ := hallComplementSubgroup F₀ E r m ζ
  have _ : FiniteDimensional F₀ E := FiniteDimensional.right ℚ F₀ E
  have _ : FiniteDimensional F₀ F₁ := Module.Finite.of_restrictScalars_finite F₀ F₀ F₁
  have _ : FiniteDimensional F₁ E := Module.Finite.of_restrictScalars_finite F₀ F₁ E
  have _ : FiniteDimensional F₀ K₀ := Module.Finite.of_restrictScalars_finite F₀ F₀ K₀
  have _ : FiniteDimensional K₀ E := Module.Finite.of_restrictScalars_finite F₀ K₀ E
  have _ : IsGalois F₀ E := IsCyclotomicExtension.isGalois {r ^ (m + 1)} F₀ E
  have _ : IsGalois F₀ F₁ := isGalois_intermediateField_of_cyc F₀ E r m F₁
  have _ : Normal F₀ F₁ := inferInstance
  have hbij := bijective_restrictNormal_hallComplement F₀ E r m hζ
  dsimp only at hbij
  have hK₀E : Module.finrank K₀ E = Module.finrank F₀ F₁ :=
    (IntermediateField.finrank_fixedField_eq_card Δ).trans (by
      rw [Nat.card_congr (Equiv.ofBijective _ hbij), IsGalois.card_aut_eq_finrank])
  have hF₀K₀ : Module.finrank F₀ K₀ = Module.finrank F₁ E := by
    have hmul : Module.finrank F₀ K₀ * Module.finrank F₀ F₁ =
        Module.finrank F₁ E * Module.finrank F₀ F₁ := by
      calc Module.finrank F₀ K₀ * Module.finrank F₀ F₁
          = Module.finrank F₀ K₀ * Module.finrank K₀ E := by rw [hK₀E]
        _ = Module.finrank F₀ E := Module.finrank_mul_finrank F₀ K₀ E
        _ = Module.finrank F₀ F₁ * Module.finrank F₁ E := (Module.finrank_mul_finrank F₀ F₁ E).symm
        _ = Module.finrank F₁ E * Module.finrank F₀ F₁ := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos hmul
  have hcop : Nat.Coprime (Module.finrank F₀ K₀) (Module.finrank F₀ F₁) := by
    rw [hF₀K₀]
    exact ((finrank_cycBase_dvd_pred_and_coprime F₀ E r m hζ).2.pow_right m).symm.coprime_dvd_left
      (finrank_cycBase_top_dvd_pow F₀ E r m hζ)
  have hdeg : Module.finrank F₀ E = Module.finrank F₀ K₀ * Module.finrank F₀ F₁ := by
    rw [← hK₀E, Module.finrank_mul_finrank F₀ K₀ E]
  have hinf : F₁.fixingSubgroup ⊓ Δ = ⊥ := by
    rw [eq_bot_iff]; rintro g ⟨hgP, hgΔ⟩
    rw [Subgroup.mem_bot]
    have hcop_pow : Nat.Coprime (Module.finrank F₀ F₁) (r ^ m) :=
      (finrank_cycBase_dvd_pred_and_coprime F₀ E r m hζ).2.pow_right m
    have hbez := Nat.gcd_eq_gcd_ab (Module.finrank F₀ F₁) (r ^ m)
    rw [hcop_pow.gcd_eq_one] at hbez
    let u : ℤ := Nat.gcdA (Module.finrank F₀ F₁) (r ^ m)
    let v : ℤ := Nat.gcdB (Module.finrank F₀ F₁) (r ^ m)
    have huv : (Module.finrank F₀ F₁ : ℤ) * u + (r ^ m : ℤ) * v = 1 := by
      have := hbez.symm; push_cast at this; exact this
    have h1 : g ^ (Module.finrank F₀ F₁ : ℤ) = 1 := by rw [zpow_natCast]; exact hgΔ
    have hcard_P : Nat.card F₁.fixingSubgroup = Module.finrank F₁ E := by
      rw [← IntermediateField.finrank_fixedField_eq_card, IsGalois.fixedField_fixingSubgroup]
    have h2 : g ^ ((r ^ m : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]
      obtain ⟨q, hq⟩ := finrank_cycBase_top_dvd_pow F₀ E r m hζ
      rw [hq, pow_mul, ← hcard_P]
      have _ : Fintype F₁.fixingSubgroup := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have hp1 : (⟨g, hgP⟩ : F₁.fixingSubgroup) ^ Fintype.card F₁.fixingSubgroup = 1 :=
        pow_card_eq_one
      have hp2 : g ^ Fintype.card F₁.fixingSubgroup = 1 := congrArg Subtype.val hp1
      rw [hp2, one_pow]
    calc g = g ^ (1 : ℤ) := (zpow_one g).symm
      _ = g ^ ((Module.finrank F₀ F₁ : ℤ) * u + (r ^ m : ℤ) * v) := by rw [huv]
      _ = (g ^ (Module.finrank F₀ F₁ : ℤ)) ^ u * (g ^ ((r ^ m : ℕ) : ℤ)) ^ v := by
          rw [zpow_add, zpow_mul, zpow_mul]; rfl
      _ = 1 := by rw [h1, h2, one_zpow, one_zpow, one_mul]
  have hK₀_fix : K₀.fixingSubgroup = Δ := IntermediateField.fixingSubgroup_fixedField Δ
  have hsup : F₁ ⊔ K₀ = ⊤ := by
    have hfix : (F₁ ⊔ K₀).fixingSubgroup = ⊥ := by
      rw [IntermediateField.fixingSubgroup_sup, hK₀_fix, hinf]
    rw [← IsGalois.fixedField_fixingSubgroup (F₁ ⊔ K₀), hfix, IntermediateField.fixedField_bot]
  let liftHom := Algebra.TensorProduct.lift (Algebra.ofId F₁ E) (IsScalarTower.toAlgHom F₀ K₀ E)
    (fun _ _ ↦ Commute.all _ _)
  have hsurj : Function.Surjective liftHom := by
    let R0 : Subalgebra F₀ E := (liftHom.restrictScalars F₀).range
    let R_E : IntermediateField F₀ E :=
      { R0 with inv_mem' := fun {y} hy ↦ subalgebra_inv_mem R0 hy }
    have hle : F₁ ⊔ K₀ ≤ R_E := by
      rw [sup_le_iff]
      refine ⟨fun x hx ↦ ⟨⟨x, hx⟩ ⊗ₜ[F₀] 1, by simp [liftHom]⟩,
        fun y hy ↦ ⟨1 ⊗ₜ[F₀] ⟨y, hy⟩, by simp [liftHom]⟩⟩
    rw [hsup] at hle
    intro z
    exact hle IntermediateField.mem_top
  have hfin : Module.finrank F₀ (F₁ ⊗[F₀] K₀) = Module.finrank F₀ E := by
    rw [Module.finrank_tensorProduct, hdeg, mul_comm]
  have hinj : Function.Injective liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (liftHom.restrictScalars F₀).toLinearMap) hfin).mpr hsurj
  exact ⟨hK₀E, hF₀K₀, hcop, hdeg, ⟨hinj, hsurj⟩⟩

end HallSylowDiamond

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclotomicHallDiamond

end
