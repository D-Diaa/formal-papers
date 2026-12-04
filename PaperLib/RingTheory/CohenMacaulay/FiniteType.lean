/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay

import PaperLib.RingTheory.CohenMacaulay.Miyata
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.RingTheory.CohenMacaulay.Resolution
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Finite Cohen–Macaulay Type and the Auslander–Huneke–Leuschke Theorem

This file defines **finite Cohen–Macaulay representation type** (`IsLocalRing.IsFiniteCMType`) for a
commutative local ring `(R, 𝔪)` via representative sets of indecomposable maximal Cohen–Macaulay
modules (`IsLocalRing.IsIndecomposableMCMRepSet`), without completeness, Henselianity, or
algebraically closed residue field assumptions.

Using Miyata's theorem and the unified splitting-lifting lemma from
`PaperLib.RingTheory.CohenMacaulay.Miyata`, we prove the **Auslander–Huneke–Leuschke isolated
singularity theorem** (`IsLocalRing.IsFiniteCMType.isRegularLocalRing_localization`): every
Cohen–Macaulay Noetherian local ring of finite CM type has an isolated singularity (`R_𝔭` is a
regular local ring for every prime `𝔭 ≠ 𝔪`). Combining this with Serre's normality criterion
(`TauCeti.RingTheory.SerreCondition.Normal`), when `2 ≤ ringKrullDim R` such a ring satisfies
`(R_1)`, is an integrally closed domain, and has `minimalPrimes R = {⊥}`.

## Main declarations

- `IsLocalRing.IsIndecomposableMCMRepSet`, `IsLocalRing.isIndecomposableMCMRepSet_iff`:
  representative set of indecomposable maximal Cohen–Macaulay `R`-modules in `ModuleCat.{u} R`.
- `IsLocalRing.IsFiniteCMType`, `IsLocalRing.isFiniteCMType_iff`: finite Cohen–Macaulay type.
- `IsLocalRing.IsFiniteCMType.exists_infinitely_many_linearEquiv`: pigeonhole principle for
  sequences of maximal Cohen–Macaulay modules with bounded minimal generator count.
- `IsLocalRing.pushoutRel`, `IsLocalRing.pushoutMod`, `IsLocalRing.pushoutIn`,
  `IsLocalRing.pushoutProj`, `IsLocalRing.IsFiniteCMType.exists_pushout_splits`: pushout along
  multiplication by `x ^ n` and splitting under finite CM type.
- `IsLocalRing.IsFiniteCMType.isRegularLocalRing_localization`: **isolated singularity theorem**
  (`R_𝔭` is a regular local ring for every prime `𝔭 ≠ 𝔪`).
- `IsLocalRing.IsFiniteCMType.satisfiesSerreR_one`, `IsLocalRing.IsFiniteCMType.isIntegrallyClosed`,
  `IsLocalRing.IsFiniteCMType.isDomain`, `IsLocalRing.IsFiniteCMType.minimalPrimes_eq_singleton`:
  normality and domain consequences when `2 ≤ ringKrullDim R`.
- `IsLocalRing.isFiniteCMType_of_field`, `IsLocalRing.isFiniteCMType_rat`,
  `IsLocalRing.not_isIndecomposableMCMRepSet_empty_rat`,
  `IsLocalRing.not_isIndecomposableMCMRepSet_prod_rat`: positive and negative examples.
-/

public section

open CategoryTheory IsLocalRing TauCeti
open scoped Pointwise TensorProduct

universe u v

namespace IsLocalRing

section Definitions

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- A set `S : Set (ModuleCat.{u} R)` is a *representative set of indecomposable maximal
Cohen–Macaulay modules* over `(R, 𝔪)` if every `X ∈ S` is maximal Cohen–Macaulay and indecomposable,
and every indecomposable maximal Cohen–Macaulay `M : ModuleCat.{u} R` is `R`-linearly equivalent to
some `X ∈ S`. -/
@[expose]
def IsIndecomposableMCMRepSet (S : Set (ModuleCat.{u} R)) : Prop :=
  (∀ X ∈ S, Module.IsMaximalCohenMacaulay R X ∧ IsIndecomposableModule R X) ∧
    ∀ M : ModuleCat.{u} R, Module.IsMaximalCohenMacaulay R M → IsIndecomposableModule R M →
      ∃ X ∈ S, Nonempty (M ≃ₗ[R] X)

/-- Unfolds `IsLocalRing.IsIndecomposableMCMRepSet`. -/
@[grind =]
theorem isIndecomposableMCMRepSet_iff (S : Set (ModuleCat.{u} R)) :
    IsIndecomposableMCMRepSet R S ↔
      (∀ X ∈ S, Module.IsMaximalCohenMacaulay R X ∧ IsIndecomposableModule R X) ∧
        ∀ M : ModuleCat.{u} R, Module.IsMaximalCohenMacaulay R M → IsIndecomposableModule R M →
          ∃ X ∈ S, Nonempty (M ≃ₗ[R] X) :=
  Iff.rfl

/-- A commutative local ring `R` has *finite Cohen–Macaulay type* (`IsFiniteCMType R`) if there
exists a finite representative set of indecomposable maximal Cohen–Macaulay `R`-modules. -/
@[expose]
def IsFiniteCMType : Prop :=
  ∃ S : Set (ModuleCat.{u} R), S.Finite ∧ IsIndecomposableMCMRepSet R S

/-- Unfolds `IsLocalRing.IsFiniteCMType`. -/
@[grind =]
theorem isFiniteCMType_iff :
    IsFiniteCMType R ↔ ∃ S : Set (ModuleCat.{u} R), S.Finite ∧ IsIndecomposableMCMRepSet R S :=
  Iff.rfl

/-- Every field has finite Cohen–Macaulay type, with `{K}` as the unique indecomposable maximal
Cohen–Macaulay representative. -/
theorem isFiniteCMType_of_field (K : Type u) [Field K] : IsFiniteCMType K := by
  refine ⟨{ModuleCat.of K K}, Set.finite_singleton _, ?_, ?_⟩
  · rintro X rfl
    exact ⟨Module.isMaximalCohenMacaulay_of_free K Module.isCohenMacaulay_of_krullDimLE_zero K,
      isIndecomposableModule_self K⟩
  · intro M _ hind
    have : Module.Free K M := Module.Free.of_divisionRing K M
    exact ⟨ModuleCat.of K K, rfl, hind.nonempty_linearEquiv_of_free⟩

/-- Positive example: `ℚ` has finite Cohen–Macaulay type. -/
theorem isFiniteCMType_rat : IsFiniteCMType ℚ := isFiniteCMType_of_field ℚ

/-- Negative example: `∅` is not a representative set of indecomposable maximal Cohen–Macaulay
`ℚ`-modules (since `ℚ` itself is indecomposable maximal Cohen–Macaulay). -/
theorem not_isIndecomposableMCMRepSet_empty_rat :
    ¬ IsIndecomposableMCMRepSet ℚ (∅ : Set (ModuleCat.{0} ℚ)) := by
  intro h
  have hcm : Module.IsMaximalCohenMacaulay ℚ (ModuleCat.of ℚ ℚ) :=
    Module.isMaximalCohenMacaulay_of_free ℚ Module.isCohenMacaulay_of_krullDimLE_zero ℚ
  obtain ⟨_, hmem, _⟩ := h.2 (ModuleCat.of ℚ ℚ) hcm (isIndecomposableModule_self ℚ)
  exact hmem

/-- Negative example: `{ℚ × ℚ}` is not a representative set of indecomposable maximal Cohen–Macaulay
`ℚ`-modules (since `ℚ × ℚ` is decomposable). -/
theorem not_isIndecomposableMCMRepSet_prod_rat :
    ¬ IsIndecomposableMCMRepSet ℚ ({ModuleCat.of ℚ (ℚ × ℚ)} : Set (ModuleCat.{0} ℚ)) := by
  intro h
  have hind := (h.1 (ModuleCat.of ℚ (ℚ × ℚ)) rfl).2
  let N : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  let P : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
  have hcompl : IsCompl N P := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · rintro ⟨a, b⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      simp only [LinearMap.inl_apply, Prod.mk.injEq] at hx
      simp only [LinearMap.inr_apply, Prod.mk.injEq] at hy
      simp [← hx.2, ← hy.1]
    · rintro ⟨a, b⟩ _
      rw [show (a, b) = (a, 0) + (0, b) by simp]
      exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
  rcases hind.eq_bot_or_eq_bot hcompl with hN | hP
  · have hmem : ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) := hN ▸ ⟨1, rfl⟩; simp at hmem
  · have hmem : ((0 : ℚ), (1 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) := hP ▸ ⟨1, rfl⟩; simp at hmem

end Definitions

section DecompositionPigeonhole

private noncomputable def minGen (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] : ℕ :=
  Module.finrank (ResidueField R) (ResidueField R ⊗[R] M)

variable {R : Type u} [CommRing R] [IsLocalRing R]

private lemma minGen_congr {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) : minGen R M = minGen R N :=
  (e.baseChange R (ResidueField R) M N).finrank_eq

private lemma minGen_prod {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] :
    minGen R (M × N) = minGen R M + minGen R N := by
  unfold minGen
  rw [(TensorProduct.prodRight R (ResidueField R) (ResidueField R) M N).finrank_eq,
    Module.finrank_prod]

private lemma subsingleton_of_minGen_eq_zero {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : minGen R M = 0) : Subsingleton M := by
  obtain ⟨f, hf, -⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul R M
  have hempty : IsEmpty (Fin (Module.finrank (ResidueField R) (ResidueField R ⊗[R] M))) := by
    rw [show Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) = 0 from h]
    exact Fin.isEmpty
  have : Subsingleton (Fin (Module.finrank (ResidueField R) (ResidueField R ⊗[R] M)) → R) :=
    ⟨fun _ _ ↦ funext fun i ↦ hempty.elim i⟩
  exact hf.subsingleton

private lemma minGen_pos_of_nontrivial {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] : 0 < minGen R M :=
  Nat.pos_of_ne_zero fun h ↦ not_subsingleton M (subsingleton_of_minGen_eq_zero h)

private lemma minGen_le_of_surjective {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) : minGen R N ≤ minGen R M := by
  have : Module.Finite R N := Module.Finite.of_surjective f hf
  let f' : (ResidueField R ⊗[R] M) →ₗ[ResidueField R] (ResidueField R ⊗[R] N) :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id f
  have hf' : Function.Surjective f' := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul r n => obtain ⟨m, rfl⟩ := hf n; exact ⟨r ⊗ₜ[R] m, rfl⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨x₁, rfl⟩ := h₁; obtain ⟨x₂, rfl⟩ := h₂; exact ⟨x₁ + x₂, map_add _ _ _⟩
  exact LinearMap.finrank_le_finrank_of_surjective hf'

private def listProd : List (ModuleCat.{u} R) → ModuleCat.{u} R
  | [] => ModuleCat.of R PUnit
  | X :: l => ModuleCat.of R (X × listProd l)

private noncomputable def listProdAppend :
    ∀ (l₁ l₂ : List (ModuleCat.{u} R)),
      ↑(listProd (R := R) (l₁ ++ l₂)) ≃ₗ[R] ↑(listProd (R := R) l₁) × ↑(listProd (R := R) l₂)
  | [], _ =>
    { toFun := fun x ↦ (PUnit.unit, x)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | X :: l₁, l₂ =>
    ((LinearEquiv.refl R X).prodCongr (listProdAppend l₁ l₂)).trans
      (LinearEquiv.prodAssoc R X (listProd l₁) (listProd l₂)).symm

omit [IsLocalRing R] in
private lemma listProd_perm {l₁ l₂ : List (ModuleCat.{u} R)} (h : l₁.Perm l₂) :
    Nonempty (↑(listProd (R := R) l₁) ≃ₗ[R] ↑(listProd (R := R) l₂)) := by
  induction h with
  | nil => exact ⟨LinearEquiv.refl R _⟩
  | cons X _ ih => obtain ⟨e⟩ := ih; exact ⟨(LinearEquiv.refl R X).prodCongr e⟩
  | swap X Y l =>
    exact ⟨{ toFun := fun ⟨y, x, z⟩ ↦ (x, y, z)
             invFun := fun ⟨x, y, z⟩ ↦ (y, x, z)
             left_inv := fun ⟨_, _, _⟩ ↦ rfl
             right_inv := fun ⟨_, _, _⟩ ↦ rfl
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl }⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂; exact ⟨e₁.trans e₂⟩

omit [IsLocalRing R] in
private lemma listProd_congr :
    ∀ {l₁ l₂ : List (ModuleCat.{u} R)},
      List.Forall₂ (fun (X Y : ModuleCat.{u} R) ↦ Nonempty (X ≃ₗ[R] Y)) l₁ l₂ →
      Nonempty (↑(listProd (R := R) l₁) ≃ₗ[R] ↑(listProd (R := R) l₂))
  | [], [], .nil => ⟨LinearEquiv.refl R _⟩
  | _ :: _, _ :: _, .cons ⟨e⟩ h => by
    obtain ⟨et⟩ := listProd_congr h
    exact ⟨e.prodCongr et⟩

private lemma exists_list_indecomposable_mcm (n : ℕ) :
    ∀ (M : ModuleCat.{u} R), Module.IsMaximalCohenMacaulay R M → minGen R M ≤ n →
      ∃ l : List (ModuleCat.{u} R), l.length ≤ minGen R M ∧
        (∀ X ∈ l, Module.IsMaximalCohenMacaulay R X ∧ IsIndecomposableModule R X) ∧
        Nonempty (M ≃ₗ[R] listProd (R := R) l) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM hn
    have : Module.Finite R M := hM.finite
    cases subsingleton_or_nontrivial M with
    | inl _ =>
      refine ⟨[], Nat.zero_le _, by simp, ⟨?_⟩⟩
      exact
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun ⟨⟩ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    | inr _ =>
      by_cases hind : IsIndecomposableModule R M
      · refine ⟨[M], minGen_pos_of_nontrivial, by simpa using ⟨hM, hind⟩, ⟨?_⟩⟩
        exact
          { toFun := fun x ↦ (x, PUnit.unit)
            invFun := fun p ↦ p.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      · rw [isIndecomposableModule_iff_nontrivial_and_forall_isCompl] at hind
        push Not at hind
        obtain ⟨N, P, hNP, hN0, hP0⟩ := hind ‹Nontrivial M›
        have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN0
        have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP0
        let eNP : (↥N × ↥P) ≃ₗ[R] M := Submodule.prodEquivOfIsCompl N P hNP
        have hN_mcm : Module.IsMaximalCohenMacaulay R (ModuleCat.of R ↥N) :=
          hM.of_leftInverse (f := N.subtype)
            (g := (LinearMap.fst R ↥N ↥P).comp eNP.symm.toLinearMap) fun x ↦ by
              have h1 : eNP (x, 0) = N.subtype x := by simp [eNP]
              change (eNP.symm (N.subtype x)).1 = x; rw [← h1, eNP.symm_apply_apply]
        have hP_mcm : Module.IsMaximalCohenMacaulay R (ModuleCat.of R ↥P) :=
          hM.of_leftInverse (f := P.subtype)
            (g := (LinearMap.snd R ↥N ↥P).comp eNP.symm.toLinearMap) fun x ↦ by
              have h1 : eNP (0, x) = P.subtype x := by simp [eNP]
              change (eNP.symm (P.subtype x)).2 = x; rw [← h1, eNP.symm_apply_apply]
        have : Module.Finite R ↥N := hN_mcm.finite
        have : Module.Finite R ↥P := hP_mcm.finite
        have hsum : minGen R M = minGen R ↥N + minGen R ↥P := by
          rw [minGen_congr eNP.symm, minGen_prod]
        have hNpos : 0 < minGen R ↥N := minGen_pos_of_nontrivial
        have hPpos : 0 < minGen R ↥P := minGen_pos_of_nontrivial
        obtain ⟨l₁, hl₁, hX₁, ⟨e₁⟩⟩ :=
          ih (minGen R ↥N) (by omega) (ModuleCat.of R ↥N) hN_mcm le_rfl
        obtain ⟨l₂, hl₂, hX₂, ⟨e₂⟩⟩ :=
          ih (minGen R ↥P) (by omega) (ModuleCat.of R ↥P) hP_mcm le_rfl
        have hl₁' : l₁.length ≤ minGen R ↥N := hl₁
        have hl₂' : l₂.length ≤ minGen R ↥P := hl₂
        refine ⟨l₁ ++ l₂, by simp only [List.length_append]; omega, fun X hX ↦ ?_,
          ⟨eNP.symm.trans ((e₁.prodCongr e₂).trans (listProdAppend l₁ l₂).symm)⟩⟩
        rcases List.mem_append.mp hX with h | h
        · exact hX₁ X h
        · exact hX₂ X h

/-- **Pigeonhole principle for bounded maximal Cohen–Macaulay sequences.** Over a local ring of
finite CM type, any sequence `E : ℕ → ModuleCat.{u} R` of maximal Cohen–Macaulay modules whose
minimal generator counts `dim_k (k ⊗_R E n)` are uniformly bounded by `B` contains an infinite
subsequence of pairwise isomorphic modules. -/
theorem IsFiniteCMType.exists_infinitely_many_linearEquiv (hft : IsFiniteCMType R)
    (E : ℕ → ModuleCat.{u} R) (hMCM : ∀ n, Module.IsMaximalCohenMacaulay R (E n))
    (B : ℕ) (hB : ∀ n, Module.finrank (ResidueField R) (ResidueField R ⊗[R] E n) ≤ B) :
    ∃ a : ℕ, {n : ℕ | Nonempty (E n ≃ₗ[R] E a)}.Infinite := by
  classical
  obtain ⟨S, hSfin, hSrep⟩ := hft
  let _ : Fintype S := hSfin.fintype
  have hdecomp : ∀ n : ℕ, ∃ (ls : List S), ls.length ≤ B ∧
      Nonempty (E n ≃ₗ[R] listProd (R := R) (ls.map Subtype.val)) := fun n ↦ by
    obtain ⟨l, hl, hX, ⟨eL⟩⟩ := exists_list_indecomposable_mcm B (E n) (hMCM n) (hB n)
    have hmap : ∀ X ∈ l, ∃ s : S, Nonempty (X ≃ₗ[R] s.1) := fun X hXl ↦ by
      obtain ⟨Y, hYS, heY⟩ := hSrep.2 X (hX X hXl).1 (hX X hXl).2; exact ⟨⟨Y, hYS⟩, heY⟩
    have hex_ls : ∃ ls : List S, ls.length = l.length ∧
        List.Forall₂ (fun (X Y : ModuleCat.{u} R) ↦ Nonempty (X ≃ₗ[R] Y))
          l (ls.map Subtype.val) := by
      clear eL hl
      induction l with
      | nil => exact ⟨[], rfl, .nil⟩
      | cons X l ih =>
        obtain ⟨s, hs⟩ := hmap X (by simp)
        obtain ⟨ls, hlen, hfa⟩ := ih (fun Y hY ↦ hX Y (by simp [hY]))
          (fun Y hY ↦ hmap Y (by simp [hY]))
        exact ⟨s :: ls, by simp [hlen], .cons hs hfa⟩
    obtain ⟨ls, hls_len, hfa⟩ := hex_ls
    obtain ⟨eCon⟩ := listProd_congr hfa
    exact ⟨ls, hls_len.le.trans (hl.trans (hB n)), ⟨eL.trans eCon⟩⟩
  choose ls hls_len hls_eq using hdecomp
  let mult : ℕ → S → Fin (B + 1) := fun n s ↦
    ⟨(ls n).count s, Nat.lt_succ_of_le ((List.count_le_length).trans (hls_len n))⟩
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber mult
  have hv_inf : (mult ⁻¹' {v}).Infinite := Set.infinite_coe_iff.mp hv
  obtain ⟨a, ha⟩ := hv_inf.nonempty
  refine ⟨a, hv_inf.mono fun n hn ↦ ?_⟩
  have hperm : (ls n).Perm (ls a) := List.perm_iff_count.mpr fun s ↦ by
    have h := congrFun (hn.trans ha.symm) s
    exact congrArg Fin.val h
  obtain ⟨eP⟩ := listProd_perm (R := R) (hperm.map Subtype.val)
  obtain ⟨en⟩ := hls_eq n; obtain ⟨ea⟩ := hls_eq a
  exact ⟨en.trans (eP.trans ea.symm)⟩

end DecompositionPigeonhole

section PushoutSplitting

variable {R : Type u} [CommRing R]

/-- Relation submodule `{(x ^ n • y, -i₀ y) | y ∈ N} ≤ N × E₀` defining the pushout of
`0 → N -i₀→ E₀ -p₀→ M → 0` along multiplication by `x ^ n` on `N`. -/
@[expose]
def pushoutRel {N E₀ : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] (i₀ : N →ₗ[R] E₀) (x : R) (n : ℕ) :
    Submodule R (N × E₀) :=
  LinearMap.range ((x ^ n • LinearMap.id).prod (-i₀))

/-- Membership characterization for `pushoutRel i₀ x n`. -/
@[grind =]
theorem mem_pushoutRel_iff {N E₀ : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] (i₀ : N →ₗ[R] E₀) (x : R) (n : ℕ) (z : N × E₀) :
    z ∈ pushoutRel i₀ x n ↔ ∃ y : N, (x ^ n • y, -i₀ y) = z :=
  Iff.rfl

/-- Pushout module `(N × E₀) ⧸ {(x ^ n • y, -i₀ y) | y ∈ N}` representing `x ^ n` times the
extension `0 → N -i₀→ E₀ -p₀→ M → 0`. -/
abbrev pushoutMod {N E₀ : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] (i₀ : N →ₗ[R] E₀) (x : R) (n : ℕ) : Type u :=
  (N × E₀) ⧸ pushoutRel i₀ x n

/-- Canonical inclusion `N →ₗ[R] pushoutMod i₀ x n`, sending `y ↦ [(y, 0)]`. -/
@[expose]
def pushoutIn {N E₀ : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] (i₀ : N →ₗ[R] E₀) (x : R) (n : ℕ) :
    N →ₗ[R] pushoutMod i₀ x n :=
  (pushoutRel i₀ x n).mkQ.comp (LinearMap.inl R N E₀)

@[simp, grind =]
theorem pushoutIn_apply {N E₀ : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] (i₀ : N →ₗ[R] E₀) (x : R) (n : ℕ) (y : N) :
    pushoutIn i₀ x n y = (pushoutRel i₀ x n).mkQ (y, 0) :=
  rfl

/-- Canonical projection `pushoutMod i₀ x n →ₗ[R] M`, sending `[(y, z)] ↦ p₀ z`. -/
@[expose]
def pushoutProj {N E₀ M : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup M] [Module R M]
    {i₀ : N →ₗ[R] E₀} {p₀ : E₀ →ₗ[R] M} (hex : Function.Exact i₀ p₀) (x : R) (n : ℕ) :
    pushoutMod i₀ x n →ₗ[R] M :=
  (pushoutRel i₀ x n).liftQ (p₀.comp (LinearMap.snd R N E₀)) <| by
    rintro _ ⟨y, rfl⟩; simp [LinearMap.mem_ker, hex.apply_apply_eq_zero]

@[grind =]
theorem pushoutProj_mkQ {N E₀ M : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup M] [Module R M]
    {i₀ : N →ₗ[R] E₀} {p₀ : E₀ →ₗ[R] M} (hex : Function.Exact i₀ p₀) (x : R) (n : ℕ)
    (y : N) (z : E₀) :
    pushoutProj hex x n ((pushoutRel i₀ x n).mkQ (y, z)) = p₀ z :=
  rfl

/-- `pushoutIn i₀ x n` is injective whenever `i₀` is injective. -/
theorem pushoutIn_injective {N E₀ : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] {i₀ : N →ₗ[R] E₀} (hi₀ : Function.Injective i₀)
    (x : R) (n : ℕ) : Function.Injective (pushoutIn i₀ x n) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
  have hw0 : w = 0 := hi₀ (by simpa using neg_eq_zero.mp (congrArg Prod.snd hw))
  simpa [hw0] using (congrArg Prod.fst hw).symm

/-- `pushoutProj hex x n` is surjective whenever `p₀` is surjective. -/
theorem pushoutProj_surjective {N E₀ M : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup M] [Module R M]
    {i₀ : N →ₗ[R] E₀} {p₀ : E₀ →ₗ[R] M} (hp₀ : Function.Surjective p₀)
    (hex : Function.Exact i₀ p₀) (x : R) (n : ℕ) :
    Function.Surjective (pushoutProj hex x n) := fun m ↦ by
  obtain ⟨z, rfl⟩ := hp₀ m; exact ⟨(pushoutRel i₀ x n).mkQ (0, z), rfl⟩

/-- The pushout sequence `0 → N → pushoutMod i₀ x n → M → 0` is exact at the middle term. -/
theorem pushout_exact {N E₀ M : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup M] [Module R M]
    {i₀ : N →ₗ[R] E₀} {p₀ : E₀ →ₗ[R] M} (hex : Function.Exact i₀ p₀) (x : R) (n : ℕ) :
    Function.Exact (pushoutIn i₀ x n) (pushoutProj hex x n) := by
  rw [LinearMap.exact_iff]; ext q
  obtain ⟨⟨y, z⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hz
    have hmem : z ∈ LinearMap.range i₀ := by
      rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker]; exact hz
    obtain ⟨w, rfl⟩ := hmem
    refine ⟨y + x ^ n • w, (Submodule.Quotient.eq _).mpr ⟨w, Prod.ext ?_ ?_⟩⟩ <;> simp
  · rintro ⟨w, hw⟩; rw [← hw]; change p₀ 0 = 0; exact map_zero p₀

private noncomputable def linearEquivProdOfSection
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {p : B →ₗ[R] C}
    (hi : Function.Injective i) (hex : Function.Exact i p)
    (s : C →ₗ[R] B) (hs : p.comp s = LinearMap.id) : B ≃ₗ[R] A × C := by
  have hker : ∀ b : B, b - s (p b) ∈ LinearMap.range i := fun b ↦ by
    rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hs (p b)).symm
  choose f hf using hker
  let fL : B →ₗ[R] A :=
    { toFun := f
      map_add' := fun _ _ ↦ hi (by rw [map_add, hf, hf, hf, map_add, map_add]; abel)
      map_smul' := fun _ _ ↦ hi (by
        rw [map_smul, hf, hf, map_smul, map_smul, RingHom.id_apply, smul_sub]) }
  refine LinearEquiv.ofLinearMap (fL.prod p) (i.coprod s)
    (LinearMap.ext fun ac ↦ ?_) (LinearMap.ext fun b ↦ ?_)
  · rcases ac with ⟨a, c⟩
    have hpc : p (i a + s c) = c := by
      rw [map_add, hex.apply_apply_eq_zero, zero_add]; exact LinearMap.congr_fun hs c
    exact Prod.ext (hi (by change i (f (i a + s c)) = i a; rw [hf, hpc, add_sub_cancel_right])) hpc
  · change i (f b) + s (p b) = b; rw [hf, sub_add_cancel]

private lemma range_inf_span_pow_eq_map_of_isSMulRegular
    {N E M : Type u} [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module R M] {i : N →ₗ[R] E} {p : E →ₗ[R] M}
    (hex : Function.Exact i p) {x : R} (hxM : IsSMulRegular M x) (t : ℕ) :
    LinearMap.range i ⊓ (Ideal.span {x} ^ t • (⊤ : Submodule R E)) =
      Submodule.map i (Ideal.span {x} ^ t • (⊤ : Submodule R N)) := by
  rw [Ideal.span_singleton_pow]
  refine le_antisymm ?_ (le_inf (fun _ ⟨w, _, hw⟩ ↦ ⟨w, hw⟩) (by
    rw [Submodule.map_smul'', Submodule.map_top]; exact Submodule.smul_mono le_rfl le_top))
  rintro _ ⟨⟨y, rfl⟩, hmem⟩
  rw [Submodule.ideal_span_singleton_smul] at hmem
  obtain ⟨e, -, he⟩ := (Submodule.mem_smul_pointwise_iff_exists (i y) (x ^ t) ⊤).mp hmem
  have hpe : p e = 0 := (hxM.pow t) <| by
    dsimp; rw [smul_zero, ← map_smul, he]; exact hex.apply_apply_eq_zero y
  have he_mem : e ∈ LinearMap.range i := by
    rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker]; exact hpe
  obtain ⟨w, rfl⟩ := he_mem
  refine Submodule.mem_map.mpr ⟨x ^ t • w, ?_, by rw [map_smul, he]⟩
  rw [Submodule.ideal_span_singleton_smul]
  exact Submodule.smul_mem_pointwise_smul w (x ^ t) ⊤ Submodule.mem_top

private lemma pushout_split_mod_pow_of_le
    {N E₀ M : Type u} [AddCommGroup N] [Module R N] [AddCommGroup E₀] [Module R E₀]
    [AddCommGroup M] [Module R M] {i₀ : N →ₗ[R] E₀} {p₀ : E₀ →ₗ[R] M}
    (hp₀ : Function.Surjective p₀) (hex : Function.Exact i₀ p₀)
    {x : R} {t n : ℕ} (htn : t ≤ n) :
    ∃ s : (M ⧸ (Ideal.span {x} ^ t • (⊤ : Submodule R M))) →ₗ[R]
        (pushoutMod i₀ x n ⧸ (Ideal.span {x} ^ t • (⊤ : Submodule R (pushoutMod i₀ x n)))),
      ((pushoutProj hex x n).quotSMulTopMap (Ideal.span {x} ^ t)).comp s = LinearMap.id := by
  let J := Ideal.span {x} ^ t
  let Q := pushoutMod i₀ x n ⧸ (J • (⊤ : Submodule R (pushoutMod i₀ x n)))
  let σ : E₀ →ₗ[R] Q :=
    (J • (⊤ : Submodule R (pushoutMod i₀ x n))).mkQ.comp
      ((pushoutRel i₀ x n).mkQ.comp (LinearMap.inr R N E₀))
  have hker : LinearMap.ker p₀ ≤ LinearMap.ker σ := fun z hz ↦ by
    rw [LinearMap.exact_iff.mp hex] at hz; obtain ⟨w, rfl⟩ := hz
    rw [LinearMap.mem_ker]; apply (Submodule.Quotient.mk_eq_zero _).mpr
    have heq : (pushoutRel i₀ x n).mkQ (0, i₀ w) = (pushoutRel i₀ x n).mkQ (x ^ n • w, 0) :=
      (Submodule.Quotient.eq _).mpr ⟨-w, Prod.ext (by simp) (by simp)⟩
    change (pushoutRel i₀ x n).mkQ (0, i₀ w) ∈ J • ⊤; rw [heq]
    have hpow : x ^ n = x ^ t * x ^ (n - t) := by rw [← pow_add, Nat.add_sub_of_le htn]
    have hx : x ^ t ∈ J := by
      rw [show J = Ideal.span {x ^ t} from Ideal.span_singleton_pow x t]
      exact Ideal.subset_span rfl
    have hsmul : (pushoutRel i₀ x n).mkQ (x ^ n • w, 0) =
        x ^ t • (pushoutRel i₀ x n).mkQ (x ^ (n - t) • w, 0) := by
      rw [← map_smul]; congr 1; ext <;> simp [hpow, mul_smul]
    rw [hsmul]; exact Submodule.smul_mem_smul hx Submodule.mem_top
  let eM := LinearMap.quotKerEquivOfSurjective p₀ hp₀
  let τ : M →ₗ[R] Q := ((LinearMap.ker p₀).liftQ σ hker).comp eM.symm.toLinearMap
  have hτ_apply : ∀ z : E₀, τ (p₀ z) = σ z := fun z ↦ by
    have he : eM ((LinearMap.ker p₀).mkQ z) = p₀ z := rfl
    change (LinearMap.ker p₀).liftQ σ hker (eM.symm (p₀ z)) = σ z
    rw [← he, eM.symm_apply_apply]; rfl
  have hJker : J • (⊤ : Submodule R M) ≤ LinearMap.ker τ :=
    Submodule.smul_le.mpr fun r hr m _ ↦ by
      rw [LinearMap.mem_ker, map_smul]
      obtain ⟨u, hu⟩ := Submodule.mkQ_surjective (J • (⊤ : Submodule R (pushoutMod i₀ x n))) (τ m)
      rw [← hu, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)
  let s : (M ⧸ (J • (⊤ : Submodule R M))) →ₗ[R] Q := (J • (⊤ : Submodule R M)).liftQ τ hJker
  refine ⟨s, LinearMap.ext fun q ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q; obtain ⟨z, rfl⟩ := hp₀ m
  change ((pushoutProj hex x n).quotSMulTopMap J) (τ (p₀ z)) = (J • (⊤ : Submodule R M)).mkQ (p₀ z)
  rw [hτ_apply]; rfl

/-- **Auslander–Huneke–Leuschke pushout splitting lemma.** Over a Noetherian local ring `(R, 𝔪)` of
finite CM type, given a short exact sequence `0 → N -i₀→ E₀ -p₀→ M → 0` with `N` and `M` maximal
Cohen–Macaulay and an `M`-regular element `x ∈ 𝔪`, some pushout sequence `pushoutMod i₀ x a`
splits over `R`. -/
theorem IsFiniteCMType.exists_pushout_splits [IsLocalRing R] [IsNoetherianRing R]
    (hft : IsFiniteCMType R) {N E₀ M : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup M] [Module R M]
    {i₀ : N →ₗ[R] E₀} {p₀ : E₀ →ₗ[R] M}
    (hi₀ : Function.Injective i₀) (hp₀ : Function.Surjective p₀) (hex : Function.Exact i₀ p₀)
    (hN : Module.IsMaximalCohenMacaulay R N) (hM : Module.IsMaximalCohenMacaulay R M)
    {x : R} (hx : x ∈ maximalIdeal R) (hxM : IsSMulRegular M x) :
    ∃ (a : ℕ) (s : M →ₗ[R] pushoutMod i₀ x a), (pushoutProj hex x a).comp s = LinearMap.id := by
  have : Module.Finite R N := hN.finite; have : Module.Finite R M := hM.finite
  have : Module.Finite R E₀ := (hN.of_shortExact_mid hi₀ hp₀ hex hM).finite
  let E : ℕ → ModuleCat.{u} R := fun n ↦ ModuleCat.of R (pushoutMod i₀ x n)
  have hMCM : ∀ n, Module.IsMaximalCohenMacaulay R (E n) := fun n ↦
    hN.of_shortExact_mid (pushoutIn_injective hi₀ x n)
      (pushoutProj_surjective hp₀ hex x n) (pushout_exact hex x n) hM
  obtain ⟨a, ha_inf⟩ := hft.exists_infinitely_many_linearEquiv E hMCM (minGen R (N × E₀)) fun n ↦
    minGen_le_of_surjective (Submodule.mkQ_surjective (pushoutRel i₀ x n))
  have : Module.Finite R (pushoutMod i₀ x a) := (hMCM a).finite
  have hinter : ∀ t : ℕ, LinearMap.range (pushoutIn i₀ x a) ⊓
      (Ideal.span {x} ^ t • (⊤ : Submodule R (pushoutMod i₀ x a))) =
      Submodule.map (pushoutIn i₀ x a) (Ideal.span {x} ^ t • (⊤ : Submodule R N)) :=
    fun t ↦ range_inf_span_pow_eq_map_of_isSMulRegular (pushout_exact hex x a) hxM t
  have hsplit : ∀ t : ℕ, ∃ s : (M ⧸ (Ideal.span {x} ^ t • (⊤ : Submodule R M))) →ₗ[R]
      (pushoutMod i₀ x a ⧸ (Ideal.span {x} ^ t • (⊤ : Submodule R (pushoutMod i₀ x a)))),
      ((pushoutProj hex x a).quotSMulTopMap (Ideal.span {x} ^ t)).comp s = LinearMap.id := by
    intro t
    obtain ⟨n, ⟨e⟩, htn⟩ := ha_inf.exists_gt t
    let J := Ideal.span {x} ^ t
    obtain ⟨s_n, hs_n⟩ := pushout_split_mod_pow_of_le hp₀ hex (show t ≤ n by omega)
    have hinj_n : Function.Injective ((pushoutIn i₀ x n).quotSMulTopMap J) :=
      (LinearMap.injective_quotSMulTopMap_iff J (pushoutIn_injective hi₀ x n)).mpr
        (range_inf_span_pow_eq_map_of_isSMulRegular (pushout_exact hex x n) hxM t)
    have hex_n := LinearMap.exact_iff.mpr (LinearMap.ker_quotSMulTopMap_of_exact J
      (pushoutProj_surjective hp₀ hex x n) (pushout_exact hex x n))
    let e_a := (e.symm.quotSMulTopMap J).trans (linearEquivProdOfSection hinj_n hex_n s_n hs_n)
    have hinj_a := (LinearMap.injective_quotSMulTopMap_iff J (pushoutIn_injective hi₀ x a)).mpr
      (hinter t)
    have hsurj_a := (pushoutProj hex x a).quotSMulTopMap_surjective J
      (pushoutProj_surjective hp₀ hex x a)
    have hex_a := LinearMap.exact_iff.mpr (LinearMap.ker_quotSMulTopMap_of_exact J
      (pushoutProj_surjective hp₀ hex x a) (pushout_exact hex x a))
    exact Module.exists_section_of_linearEquiv_prod hinj_a hsurj_a hex_a ⟨e_a⟩
  exact ⟨a, Module.exists_section_of_forall_split_mod_pow
    ((Ideal.span_singleton_le_iff_mem _).mpr hx) (pushoutIn_injective hi₀ x a)
    (pushoutProj_surjective hp₀ hex x a) (pushout_exact hex x a) hinter hsplit⟩

private lemma exists_localized_section_of_pushout_section
    {N E₀ M : Type u} [AddCommGroup N] [Module R N] [AddCommGroup E₀] [Module R E₀]
    [AddCommGroup M] [Module R M] {i₀ : N →ₗ[R] E₀} {p₀ : E₀ →ₗ[R] M}
    (hex : Function.Exact i₀ p₀) (p : Ideal R) [p.IsPrime] {x : R} (hxp : x ∉ p) (a : ℕ)
    (s : M →ₗ[R] pushoutMod i₀ x a) (hs : (pushoutProj hex x a).comp s = LinearMap.id) :
    ∃ s_p : LocalizedModule p.primeCompl M →ₗ[Localization.AtPrime p]
        LocalizedModule p.primeCompl E₀,
      ((LocalizedModule.map p.primeCompl p₀).extendScalarsOfIsLocalization p.primeCompl
        (Localization.AtPrime p)).comp s_p = LinearMap.id := by
  let S := p.primeCompl
  let Rp := Localization.AtPrime p
  have hxa : x ^ a ∈ S := S.pow_mem hxp a
  let invX : Rp := Localization.mk 1 ⟨x ^ a, hxa⟩
  let θ₁ : N →ₗ[R] LocalizedModule S E₀ :=
    ((LinearMap.lsmul Rp (LocalizedModule S E₀) invX).restrictScalars R).comp
      ((LocalizedModule.mkLinearMap S E₀).comp i₀)
  let θ₀ : (N × E₀) →ₗ[R] LocalizedModule S E₀ := θ₁.coprod (LocalizedModule.mkLinearMap S E₀)
  have hθ₁_eq : ∀ y : N, θ₁ y = LocalizedModule.mk (i₀ y) ⟨x ^ a, hxa⟩ := fun y ↦ by
    change (Localization.mk (1 : R) ⟨x ^ a, hxa⟩ : Rp) •
      LocalizedModule.mk (S := S) (i₀ y) 1 = _
    rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
  have hker : pushoutRel i₀ x a ≤ LinearMap.ker θ₀ := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change θ₁ (x ^ a • w) + LocalizedModule.mk (-i₀ w) 1 = 0
    rw [hθ₁_eq]
    have h1 : LocalizedModule.mk (i₀ (x ^ a • w)) ⟨x ^ a, hxa⟩ = LocalizedModule.mk (i₀ w) 1 := by
      rw [map_smul, LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [h1, LocalizedModule.mk_add_mk]; simp [add_neg_cancel]
  let θ : pushoutMod i₀ x a →ₗ[R] LocalizedModule S E₀ := (pushoutRel i₀ x a).liftQ θ₀ hker
  have hmap_θ : ∀ u : pushoutMod i₀ x a,
      LocalizedModule.map S p₀ (θ u) = LocalizedModule.mk (pushoutProj hex x a u) 1 := fun u ↦ by
    obtain ⟨⟨y, z⟩, rfl⟩ := Submodule.mkQ_surjective _ u
    change LocalizedModule.map S p₀ (θ₁ y + LocalizedModule.mk z 1) = LocalizedModule.mk (p₀ z) 1
    rw [hθ₁_eq, map_add, LocalizedModule.map_mk, LocalizedModule.map_mk,
      hex.apply_apply_eq_zero, LocalizedModule.zero_mk, zero_add]
  have hisUnit : ∀ t : S, IsUnit ((algebraMap R (Module.End R (LocalizedModule S E₀))) t) :=
    fun t ↦ IsLocalizedModule.map_units (LocalizedModule.mkLinearMap S E₀) t
  let gR : LocalizedModule S M →ₗ[R] LocalizedModule S E₀ :=
    LocalizedModule.lift S (θ.comp s) hisUnit
  let s_p : LocalizedModule S M →ₗ[Rp] LocalizedModule S E₀ :=
    gR.extendScalarsOfIsLocalization S Rp
  refine ⟨s_p, LinearMap.ext fun q ↦ ?_⟩
  induction q using LocalizedModule.induction_on with
  | h m t =>
    have hmt : LocalizedModule.mk m t = Localization.mk 1 t • LocalizedModule.mk m 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    have hg : s_p (LocalizedModule.mk m t) = Localization.mk 1 t • θ (s m) := by
      rw [hmt, map_smul]; congr 1
      exact LocalizedModule.lift_mk_one S (θ.comp s) hisUnit m
    change ((LocalizedModule.map S p₀).extendScalarsOfIsLocalization S Rp)
      (s_p (LocalizedModule.mk m t)) = LocalizedModule.mk m t
    rw [hg, map_smul]
    change Localization.mk 1 t • LocalizedModule.map S p₀ (θ (s m)) = LocalizedModule.mk m t
    rw [hmap_θ, show pushoutProj hex x a (s m) = m from LinearMap.congr_fun hs m, ← hmt]

end PushoutSplitting

section IsolatedSingularity

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private lemma exists_ringKrullDim_eq_natCast : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  have hne_bot : ringKrullDim R ≠ ⊥ := fun h ↦
    not_subsingleton R (ringKrullDim_eq_bot_iff_subsingleton.mp h)
  have hne_top : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  cases h : ringKrullDim R with
  | bot => exact absurd h hne_bot
  | coe a => cases a with | top => exact absurd h hne_top | coe d => exact ⟨d, rfl⟩

private lemma associatedPrimes_subset_minimalPrimes_of_isMaximalCohenMacaulay
    {M : Type u} [AddCommGroup M] [Module R M]
    (hM : Module.IsMaximalCohenMacaulay R M) : associatedPrimes R M ⊆ minimalPrimes R := by
  have : Module.Finite R M := hM.finite
  intro q hq
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun hsub ↦ by
    have : Subsingleton M := hsub
    exact not_isAssociatedPrime_of_subsingleton hq
  have : q.IsPrime := hq.isPrime
  have hdim_q : ringKrullDim (R ⧸ q) = ringKrullDim R :=
    (hM.isCohenMacaulay.ringKrullDim_quotient_eq_supportDim hq).trans hM.supportDim_eq_ringKrullDim
  refine ⟨⟨‹_›, bot_le⟩, fun q' ⟨hq', _⟩ hle ↦ by_contra fun hnot ↦ ?_⟩
  have hstep := (TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_not_ge hle hnot)).trans
    (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [hdim_q] at hstep
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R := R)
  rw [hd] at hstep
  exact Nat.not_succ_le_self d (by exact_mod_cast hstep)

private lemma exists_mem_maximalIdeal_notMem_prime_notMem_minimalPrimes
    {p : Ideal R} [hp_prime : p.IsPrime] (hp : p ≠ maximalIdeal R) :
    ∃ x ∈ maximalIdeal R, x ∉ p ∧ ∀ q ∈ minimalPrimes R, x ∉ q := by
  have hSfin : (insert p (minimalPrimes R)).Finite :=
    (minimalPrimes.finite_of_isNoetherianRing R).insert p
  by_contra! hall
  have hsub : (maximalIdeal R : Set R) ⊆ ⋃ q ∈ insert p (minimalPrimes R), (q : Set R) := by
    intro x hx; rw [Set.mem_iUnion₂]
    by_cases hxp : x ∈ p
    · exact ⟨p, Set.mem_insert _ _, hxp⟩
    · obtain ⟨q, hq, hxq⟩ := hall x hx hxp; exact ⟨q, Set.mem_insert_of_mem _ hq, hxq⟩
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite hSfin (f := id) ⊥ ⊥ fun r hr _ _ ↦ by
    rcases Set.mem_insert_iff.mp hr with rfl | hrm
    · exact hp_prime
    · exact hrm.1.1).mp hsub
  rcases Set.mem_insert_iff.mp hq with rfl | hqm
  · exact hp (le_antisymm (le_maximalIdeal hp_prime.ne_top) hle)
  · have hqm_eq : q = maximalIdeal R := le_antisymm (le_maximalIdeal hqm.1.1.ne_top) hle
    have hpm : p ≤ maximalIdeal R := le_maximalIdeal hp_prime.ne_top
    exact hp (le_antisymm hpm (hqm_eq ▸ hqm.2 ⟨hp_prime, bot_le⟩ (hqm_eq.symm ▸ hpm)))

omit [IsLocalRing R] [IsNoetherianRing R] in
private lemma hasProjectiveDimensionLE_localizedModule_of_finiteResolution
    (p : Ideal R) [p.IsPrime] {P : ObjectProperty (ModuleCat.{u} R)} :
    ∀ {X : ModuleCat.{u} R}
      (r : (ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution P X),
      (∀ i < r.length, Module.Free R (r.term i)) →
      Module.Projective (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (r.syzygy r.length)) →
      HasProjectiveDimensionLE
        (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl X)) r.length := by
  intro X r
  induction r with
  | @base X hX =>
    intro _ hproj
    simp only [ExactStructure.FiniteResolution.length_base,
      ExactStructure.FiniteResolution.syzygy_base] at hproj ⊢
    have : Module.Projective (Localization.AtPrime p) (LocalizedModule p.primeCompl X) := hproj
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | @step K Q X hQ i f zero hp r ih =>
    intro hfree hproj
    rw [ExactStructure.FiniteResolution.length_step] at hproj ⊢
    simp only [ExactStructure.FiniteResolution.syzygy_step_succ] at hproj
    have hfreeQ : Module.Free R Q :=
      hfree 0 (by rw [ExactStructure.FiniteResolution.length_step]; exact Nat.succ_pos _)
    have hih := ih (fun j hj ↦ hfree (j + 1)
      (by rw [ExactStructure.FiniteResolution.length_step]; exact Nat.succ_lt_succ hj)) hproj
    have hQ_free : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl Q) :=
      Module.free_of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl Q)
    have hQ_proj : Projective (ModuleCat.of (Localization.AtPrime p)
        (LocalizedModule p.primeCompl Q)) := inferInstance
    have hSE : (ShortComplex.mk i f zero).ShortExact := (ExactStructure.abelian_conflation _).mp hp
    let i_p : LocalizedModule p.primeCompl K →ₗ[Localization.AtPrime p]
        LocalizedModule p.primeCompl Q := LocalizedModule.map p.primeCompl i.hom
    let f_p : LocalizedModule p.primeCompl Q →ₗ[Localization.AtPrime p]
        LocalizedModule p.primeCompl X := LocalizedModule.map p.primeCompl f.hom
    have hex_p : Function.Exact i_p f_p :=
      LocalizedModule.map_exact p.primeCompl i.hom f.hom
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSE.exact)
    let sc : ShortComplex (ModuleCat.{u} (Localization.AtPrime p)) :=
      ShortComplex.mk (ModuleCat.ofHom i_p) (ModuleCat.ofHom f_p)
        (ModuleCat.hom_ext (LinearMap.ext fun y ↦ hex_p.apply_apply_eq_zero y))
    have hsc : sc.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sc).mpr hex_p
        mono_f := (ModuleCat.mono_iff_injective _).mpr
          (LocalizedModule.map_injective p.primeCompl i.hom
            ((ModuleCat.mono_iff_injective i).mp hSE.mono_f))
        epi_g := (ModuleCat.epi_iff_surjective _).mpr
          (LocalizedModule.map_surjective p.primeCompl f.hom
            ((ModuleCat.epi_iff_surjective f).mp hSE.epi_g)) }
    exact (hsc.hasProjectiveDimensionLT_X₃_iff r.length hQ_proj).mpr hih

/-- **Auslander–Huneke–Leuschke isolated singularity theorem.** Every Cohen–Macaulay Noetherian
local ring `(R, 𝔪)` of finite Cohen–Macaulay type has an isolated singularity: for every prime
ideal `p ≠ 𝔪`, the localization `R_p` is a regular local ring (`[LW, Thm 7.12]`). -/
theorem IsFiniteCMType.isRegularLocalRing_localization (hft : IsFiniteCMType R)
    (hCM : Module.IsCohenMacaulay R R) (p : Ideal R) [p.IsPrime] (hp : p ≠ maximalIdeal R) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨x, hxm, hxp, hxmin⟩ := exists_mem_maximalIdeal_notMem_prime_notMem_minimalPrimes hp
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R := R)
  have hle : ringKrullDim R ≤ (depth (ModuleCat.of R (R ⧸ p)) : WithBot ℕ∞) + d := by
    rw [hd]; exact le_add_of_nonneg_left (by exact_mod_cast zero_le)
  obtain ⟨r, hr_len, hr_free⟩ :=
    TauCeti.exists_resolution_maximalCohenMacaulay hCM (ModuleCat.of R (R ⧸ p)) hle
  let M : ModuleCat.{u} R := r.syzygy r.length
  have hM_prop := r.prop_syzygy_length
  have hM_mcm : Module.IsMaximalCohenMacaulay R M := ⟨hM_prop.1, hM_prop.2⟩
  have : Module.Finite R M := hM_mcm.finite
  have hxM : IsSMulRegular M x := by
    have hcompl : x ∉ ⋃ q ∈ associatedPrimes R M, (q : Set R) := by
      rw [Set.mem_iUnion₂]; push Not
      exact fun q hq ↦ hxmin q
        (associatedPrimes_subset_minimalPrimes_of_isMaximalCohenMacaulay hM_mcm hq)
    rw [biUnion_associatedPrimes_eq_compl_regular R M] at hcompl; simpa using hcompl
  obtain ⟨q, p₀, hp₀⟩ := Module.Finite.exists_fin' R M
  let N := LinearMap.ker p₀
  have hF_mcm : Module.IsMaximalCohenMacaulay R (Fin q → R) :=
    Module.isMaximalCohenMacaulay_of_free R hCM (Fin q → R)
  have hN_mcm : Module.IsMaximalCohenMacaulay R N :=
    hF_mcm.of_shortExact_left N.injective_subtype hp₀ (LinearMap.exact_subtype_ker_map p₀) hM_mcm
  obtain ⟨a, s, hs⟩ := IsFiniteCMType.exists_pushout_splits hft N.injective_subtype hp₀
    (LinearMap.exact_subtype_ker_map p₀) hN_mcm hM_mcm hxm hxM
  obtain ⟨s_p, hs_p⟩ := exists_localized_section_of_pushout_section
    (LinearMap.exact_subtype_ker_map p₀) p hxp a s hs
  have hFp_free : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl (Fin q → R)) :=
    Module.free_of_isLocalizedModule p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl (Fin q → R))
  have hMp_proj : Module.Projective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.Projective.of_split s_p
      ((LocalizedModule.map p.primeCompl p₀).extendScalarsOfIsLocalization p.primeCompl
        (Localization.AtPrime p)) hs_p
  have hpd_loc : HasProjectiveDimensionLE
      (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ p))) d := by
    rw [← hr_len]
    exact hasProjectiveDimensionLE_localizedModule_of_finiteResolution p r
      (fun i hi ↦ hr_free i (hr_len ▸ hi)) hMp_proj
  have := IsLocalization.linearMap_compatibleSMul p.primeCompl (Localization.AtPrime p)
  let e1 := (IsLocalizedModule.linearEquiv p.primeCompl
    (p.toLocalizedQuotient' (Localization.AtPrime p) p.primeCompl
      (Algebra.linearMap R (Localization.AtPrime p)))
    (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ p))).restrictScalars (Localization.AtPrime p)
  let e2 := Submodule.quotEquivOfEq (maximalIdeal (Localization.AtPrime p))
    (p.localized' (Localization.AtPrime p) p.primeCompl
      (Algebra.linearMap R (Localization.AtPrime p)))
    (by rw [Ideal.localized'_eq_map, Localization.AtPrime.map_eq_maximalIdeal])
  let e := (Shrink.linearEquiv (Localization.AtPrime p) _).trans (e2.trans e1)
  have : HasProjectiveDimensionLE
      (ModuleCat.of (Localization.AtPrime p)
        (Shrink.{u} (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p)))) d :=
    hasProjectiveDimensionLT_of_iso e.symm.toModuleIso (d + 1)
  exact TauCeti.IsRegularLocalRing.of_hasProjectiveDimensionLE d

end IsolatedSingularity

section NormalDomain

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A Cohen–Macaulay Noetherian local ring of finite CM type and Krull dimension at least `2`
satisfies Serre's condition `(R_1)`. -/
theorem IsFiniteCMType.satisfiesSerreR_one (hft : IsFiniteCMType R)
    (hCM : Module.IsCohenMacaulay R R) (hdim : 2 ≤ ringKrullDim R) :
    Ring.SatisfiesSerreR 1 R := by
  refine Ring.satisfiesSerreR_iff.mpr fun p _ hp ↦ ?_
  have hne : p ≠ maximalIdeal R := by
    intro heq; rw [heq] at hp
    have h2 : (2 : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) := calc
      (2 : WithBot ℕ∞) ≤ ringKrullDim R := hdim
      _ = ((maximalIdeal R).height : WithBot ℕ∞) := maximalIdeal_height_eq_ringKrullDim.symm
      _ ≤ 1 := by exact_mod_cast hp
    exact absurd h2 (by decide)
  exact hft.isRegularLocalRing_localization hCM p hne

/-- A Cohen–Macaulay Noetherian local ring of finite CM type and Krull dimension at least `2` is
integrally closed in its total ring of fractions. -/
theorem IsFiniteCMType.isIntegrallyClosed (hft : IsFiniteCMType R)
    (hCM : Module.IsCohenMacaulay R R) (hdim : 2 ≤ ringKrullDim R) :
    IsIntegrallyClosed R :=
  TauCeti.isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two
    (hft.satisfiesSerreR_one hCM hdim) (hCM.satisfiesSerreS (n := 2))

/-- A Cohen–Macaulay Noetherian local ring of finite CM type and Krull dimension at least `2` is an
integral domain. -/
theorem IsFiniteCMType.isDomain (hft : IsFiniteCMType R)
    (hCM : Module.IsCohenMacaulay R R) (hdim : 2 ≤ ringKrullDim R) :
    IsDomain R := by
  have hR1 : Ring.SatisfiesSerreR 1 R := hft.satisfiesSerreR_one hCM hdim
  have hS2 : Module.SatisfiesSerreS 2 R R := hCM.satisfiesSerreS
  have : IsIntegrallyClosed R := hft.isIntegrallyClosed hCM hdim
  have : IsReduced R :=
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mpr
      ⟨hR1.mono zero_le_one, hS2.mono one_le_two⟩
  exact IsLocalRing.isDomain_of_isIntegrallyClosed

/-- A Cohen–Macaulay Noetherian local ring of finite CM type and Krull dimension at least `2` has a
unique minimal prime ideal, namely `⊥`. -/
theorem IsFiniteCMType.minimalPrimes_eq_singleton (hft : IsFiniteCMType R)
    (hCM : Module.IsCohenMacaulay R R) (hdim : 2 ≤ ringKrullDim R) :
    minimalPrimes R = {⊥} := by
  have : IsDomain R := hft.isDomain hCM hdim
  exact IsDomain.minimalPrimes_eq_singleton_bot R

/-- Contrapositive criterion: a Cohen–Macaulay Noetherian local ring with a non-regular localization
at a proper prime ideal `p ≠ 𝔪` does not have finite CM type. -/
theorem not_isFiniteCMType_of_not_isRegularLocalRing_localization
    (hCM : Module.IsCohenMacaulay R R) {p : Ideal R} [p.IsPrime] (hp : p ≠ maximalIdeal R)
    (hreg : ¬ IsRegularLocalRing (Localization.AtPrime p)) : ¬ IsFiniteCMType R :=
  fun hft ↦ hreg (hft.isRegularLocalRing_localization hCM p hp)

/-- Contrapositive criterion: a non-domain Cohen–Macaulay Noetherian local ring of Krull dimension
at least `2` does not have finite CM type. -/
theorem not_isFiniteCMType_of_not_isDomain (hCM : Module.IsCohenMacaulay R R)
    (hdim : 2 ≤ ringKrullDim R) (hdom : ¬ IsDomain R) : ¬ IsFiniteCMType R :=
  fun hft ↦ hdom (hft.isDomain hCM hdim)

end NormalDomain

end IsLocalRing
