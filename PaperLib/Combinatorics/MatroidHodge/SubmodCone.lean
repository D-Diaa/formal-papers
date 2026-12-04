module

public import PaperLib.Combinatorics.MatroidHodge.ChowDegree

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submodular Ample Cone for Matroid Chow Rings

Develops the strictly and weakly submodular cones on the Boolean lattice `2^{M.E}`, their image
`chowSubmodClass M c ∈ chowPiece ℝ M 1`, nonemptiness via `A ↦ |A| (|E| - |A|)`, weak
submodularity of the Bergman classes `β_M` and `α_M`, Edmonds' greedy modular-shift positive
expansion, divisor functoriality under `chowDivisorMap G`, and weak submodularity of deletion
pullbacks and coloop `ε`-perturbations.

## Main declarations
- `Matroid.IsWeaklySubmodular`, `Matroid.IsStrictlySubmodular`: submodular functions on `2^{M.E}`.
- `Matroid.chowSubmodClass`, `Matroid.IsAmpleChowClass`: ample Chow classes.
- `Matroid.stdSubmodFn`, `Matroid.isStrictlySubmodular_stdSubmodFn`,
  `Matroid.exists_isAmpleChowClass`: canonical strictly submodular class.
- `Matroid.exists_weaklySubmodular_bergmanBeta`, `Matroid.exists_weaklySubmodular_bergmanAlpha`,
  `Matroid.isAmpleChowClass_combo_bergman`: weak submodularity of `β_M`, `α_M` and ample
  perturbations `s • β_M + t • α_M + ε • ℓ`.
- `Matroid.exists_pos_expansion_of_isStrictlySubmodular`: Edmonds greedy modular-shift positive
  expansion `chowSubmodClass M c = ∑ F, d F • x_F` with `d F > 0`.
- `Matroid.chowDivisorMap_chowSubmodClass`: `chowDivisorMap G` sends strictly submodular classes
  to sums of strictly submodular classes on `M ↾ G` and `M ／ G`.
- `Matroid.isWeaklySubmodular_deletePull`, `Matroid.exists_pos_isWeaklySubmodular_coloopPerturb`:
  weak submodularity of deletion pullbacks and coloop perturbations.
-/

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

/-! ### 1. Weakly and Strictly Submodular Functions on `2^{M.E}` -/

section SubmodDefs
variable {α : Type*}

/-- A real-valued function `c : Set α → ℝ` is **weakly submodular** on `M` if `c ∅ = 0`,
`c M.E = 0`, and `c (A ∩ B) + c (A ∪ B) ≤ c A + c B` for all `A, B ⊆ M.E`. -/
def IsWeaklySubmodular (M : Matroid α) (c : Set α → ℝ) : Prop :=
  c ∅ = 0 ∧ c M.E = 0 ∧ ∀ A ⊆ M.E, ∀ B ⊆ M.E, c (A ∩ B) + c (A ∪ B) ≤ c A + c B

/-- A real-valued function `c : Set α → ℝ` is **strictly submodular** on `M` if `c ∅ = 0`,
`c M.E = 0`, and `c (A ∩ B) + c (A ∪ B) < c A + c B` for all incomparable `A, B ⊆ M.E`. -/
def IsStrictlySubmodular (M : Matroid α) (c : Set α → ℝ) : Prop :=
  c ∅ = 0 ∧ c M.E = 0 ∧ ∀ A ⊆ M.E, ∀ B ⊆ M.E, ¬ A ⊆ B → ¬ B ⊆ A →
    c (A ∩ B) + c (A ∪ B) < c A + c B

lemma IsStrictlySubmodular.isWeaklySubmodular {M : Matroid α} {c : Set α → ℝ}
    (hc : IsStrictlySubmodular M c) : IsWeaklySubmodular M c := by
  refine ⟨hc.1, hc.2.1, fun A hA B hB ↦ ?_⟩
  by_cases hAB : A ⊆ B
  · rw [inter_eq_left.mpr hAB, union_eq_right.mpr hAB]
  · by_cases hBA : B ⊆ A
    · rw [inter_eq_right.mpr hBA, union_eq_left.mpr hBA, add_comm]
    · exact (hc.2.2 A hA B hB hAB hBA).le

lemma IsWeaklySubmodular.add {M : Matroid α} {c₁ c₂ : Set α → ℝ}
    (h₁ : IsWeaklySubmodular M c₁) (h₂ : IsWeaklySubmodular M c₂) :
    IsWeaklySubmodular M (fun A ↦ c₁ A + c₂ A) :=
  ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1], fun A hA B hB ↦ by
    have := h₁.2.2 A hA B hB; have := h₂.2.2 A hA B hB; linarith⟩

lemma IsWeaklySubmodular.smul {M : Matroid α} {c : Set α → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : IsWeaklySubmodular M c) : IsWeaklySubmodular M (fun A ↦ t * c A) :=
  ⟨by simp [hc.1], by simp [hc.2.1], fun A hA B hB ↦ by
    have := hc.2.2 A hA B hB; nlinarith⟩

lemma IsStrictlySubmodular.add {M : Matroid α} {c₁ c₂ : Set α → ℝ}
    (h₁ : IsStrictlySubmodular M c₁) (h₂ : IsStrictlySubmodular M c₂) :
    IsStrictlySubmodular M (fun A ↦ c₁ A + c₂ A) :=
  ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1], fun A hA B hB hAB hBA ↦ by
    have := h₁.2.2 A hA B hB hAB hBA; have := h₂.2.2 A hA B hB hAB hBA; linarith⟩

lemma IsStrictlySubmodular.smul {M : Matroid α} {c : Set α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : IsStrictlySubmodular M c) : IsStrictlySubmodular M (fun A ↦ t * c A) :=
  ⟨by simp [hc.1], by simp [hc.2.1], fun A hA B hB hAB hBA ↦ by
    have := hc.2.2 A hA B hB hAB hBA; nlinarith⟩

lemma IsWeaklySubmodular.add_strict {M : Matroid α} {c₁ c₂ : Set α → ℝ}
    (h₁ : IsWeaklySubmodular M c₁) (h₂ : IsStrictlySubmodular M c₂) :
    IsStrictlySubmodular M (fun A ↦ c₁ A + c₂ A) :=
  ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1], fun A hA B hB hAB hBA ↦ by
    have := h₁.2.2 A hA B hB; have := h₂.2.2 A hA B hB hAB hBA; linarith⟩

lemma IsStrictlySubmodular.add_weak {M : Matroid α} {c₁ c₂ : Set α → ℝ}
    (h₁ : IsStrictlySubmodular M c₁) (h₂ : IsWeaklySubmodular M c₂) :
    IsStrictlySubmodular M (fun A ↦ c₁ A + c₂ A) :=
  ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1], fun A hA B hB hAB hBA ↦ by
    have := h₁.2.2 A hA B hB hAB hBA; have := h₂.2.2 A hA B hB; linarith⟩

/-- Degree-1 Chow class `∑_{F : M.ProperFlat} c F • x_F` associated to `c : Set α → ℝ`. -/
noncomputable def chowSubmodClass (M : Matroid α) [M.Finite] (c : Set α → ℝ) : ChowRing ℝ M :=
  let _ := Fintype.ofFinite M.ProperFlat
  ∑ F : M.ProperFlat, c (F : Set α) • chowFlatClass ℝ M F

lemma chowSubmodClass_def (M : Matroid α) [M.Finite] (c : Set α → ℝ) :
    chowSubmodClass M c =
      let _ := Fintype.ofFinite M.ProperFlat
      ∑ F : M.ProperFlat, c (F : Set α) • chowFlatClass ℝ M F := rfl

@[simp]
lemma chowSubmodClass_zero (M : Matroid α) [M.Finite] :
    chowSubmodClass M (fun _ ↦ 0) = 0 := by
  let _ := Fintype.ofFinite M.ProperFlat
  simp [chowSubmodClass_def]

lemma chowSubmodClass_mem_chowPiece_one (M : Matroid α) [M.Finite] (c : Set α → ℝ) :
    chowSubmodClass M c ∈ chowPiece ℝ M 1 := by
  let _ := Fintype.ofFinite M.ProperFlat
  exact Submodule.sum_mem _ fun F _ ↦ Submodule.smul_mem _ _ (chowFlatClass_mem_chowPiece_one ℝ M F)

lemma chowSubmodClass_add (M : Matroid α) [M.Finite] (c₁ c₂ : Set α → ℝ) :
    chowSubmodClass M (fun A ↦ c₁ A + c₂ A) = chowSubmodClass M c₁ + chowSubmodClass M c₂ := by
  let _ := Fintype.ofFinite M.ProperFlat
  simp only [chowSubmodClass_def, add_smul, Finset.sum_add_distrib]

lemma chowSubmodClass_smul (M : Matroid α) [M.Finite] (t : ℝ) (c : Set α → ℝ) :
    chowSubmodClass M (fun A ↦ t * c A) = t • chowSubmodClass M c := by
  let _ := Fintype.ofFinite M.ProperFlat
  simp only [chowSubmodClass_def, mul_smul, Finset.smul_sum]

/-- An element `ℓ : ChowRing ℝ M` is an **ample Chow class** if it is represented by a strictly
submodular function on `2^{M.E}`. -/
def IsAmpleChowClass (M : Matroid α) [M.Finite] (ℓ : ChowRing ℝ M) : Prop :=
  ∃ c : Set α → ℝ, IsStrictlySubmodular M c ∧ ℓ = chowSubmodClass M c

lemma IsAmpleChowClass.mem_chowPiece_one {M : Matroid α} [M.Finite] {ℓ : ChowRing ℝ M}
    (hℓ : IsAmpleChowClass M ℓ) : ℓ ∈ chowPiece ℝ M 1 := by
  obtain ⟨c, _, rfl⟩ := hℓ; exact chowSubmodClass_mem_chowPiece_one M c

lemma IsAmpleChowClass.add {M : Matroid α} [M.Finite] {ℓ₁ ℓ₂ : ChowRing ℝ M}
    (h₁ : IsAmpleChowClass M ℓ₁) (h₂ : IsAmpleChowClass M ℓ₂) :
    IsAmpleChowClass M (ℓ₁ + ℓ₂) := by
  obtain ⟨c₁, hc₁, rfl⟩ := h₁; obtain ⟨c₂, hc₂, rfl⟩ := h₂
  exact ⟨fun A ↦ c₁ A + c₂ A, hc₁.add hc₂, (chowSubmodClass_add M c₁ c₂).symm⟩

lemma IsAmpleChowClass.smul {M : Matroid α} [M.Finite] {ℓ : ChowRing ℝ M} {t : ℝ} (ht : 0 < t)
    (hℓ : IsAmpleChowClass M ℓ) : IsAmpleChowClass M (t • ℓ) := by
  obtain ⟨c, hc, rfl⟩ := hℓ
  exact ⟨fun A ↦ t * c A, hc.smul ht, (chowSubmodClass_smul M t c).symm⟩

/-- Canonical strictly submodular function `A ↦ |A| (|E| - |A|)` on `2^{M.E}`. -/
noncomputable def stdSubmodFn (M : Matroid α) (A : Set α) : ℝ :=
  (A.ncard : ℝ) * ((M.E.ncard : ℝ) - (A.ncard : ℝ))

/-- `stdSubmodFn M` is strictly submodular on any finite matroid `M`. -/
theorem isStrictlySubmodular_stdSubmodFn (M : Matroid α) [M.Finite] :
    IsStrictlySubmodular M (stdSubmodFn M) := by
  refine ⟨by simp [stdSubmodFn], by simp [stdSubmodFn], fun A hA B hB hAB hBA ↦ ?_⟩
  have hAfin : A.Finite := M.ground_finite.subset hA
  have hBfin : B.Finite := M.ground_finite.subset hB
  have hAB_pos : 0 < (A \ B).ncard :=
    (Set.ncard_pos (hAfin.sdiff)).mpr (Set.sdiff_nonempty.mpr hAB)
  have hBA_pos : 0 < (B \ A).ncard :=
    (Set.ncard_pos (hBfin.sdiff)).mpr (Set.sdiff_nonempty.mpr hBA)
  have hA_card : A.ncard = (A ∩ B).ncard + (A \ B).ncard := by
    rw [← Set.ncard_union_eq disjoint_inf_sdiff (hAfin.inter_of_left B) hAfin.sdiff,
      Set.inter_union_sdiff]
  have hB_card : B.ncard = (A ∩ B).ncard + (B \ A).ncard := by
    rw [inter_comm A B, ← Set.ncard_union_eq disjoint_inf_sdiff (hBfin.inter_of_left A) hBfin.sdiff,
      Set.inter_union_sdiff]
  have hU_card : (A ∪ B).ncard = (A ∩ B).ncard + (A \ B).ncard + (B \ A).ncard := by
    have h1 := Set.ncard_union_add_ncard_inter A B hAfin hBfin
    omega
  have ha : (0 : ℝ) < ((A \ B).ncard : ℝ) := Nat.cast_pos.mpr hAB_pos
  have hb : (0 : ℝ) < ((B \ A).ncard : ℝ) := Nat.cast_pos.mpr hBA_pos
  simp only [stdSubmodFn, hA_card, hB_card, hU_card, Nat.cast_add]
  nlinarith

/-- Every finite matroid `M` admits an ample Chow class. -/
theorem exists_isAmpleChowClass (M : Matroid α) [M.Finite] :
    ∃ ℓ : ChowRing ℝ M, IsAmpleChowClass M ℓ :=
  ⟨chowSubmodClass M (stdSubmodFn M), stdSubmodFn M, isStrictlySubmodular_stdSubmodFn M, rfl⟩

end SubmodDefs

/-! ### 2. Weak Submodularity of `β_M` and `α_M` and Modular-Shift Positive Expansion -/

section BergmanAndGreedy
variable {α : Type*}

/-- On a finite loopless nonempty matroid `M`, `β_M` is represented by a weakly submodular
function on `2^{M.E}`. -/
theorem exists_weaklySubmodular_bergmanBeta (M : Matroid α) [M.Finite] [M.Loopless]
    (hE : M.E.Nonempty) :
    ∃ c : Set α → ℝ, IsWeaklySubmodular M c ∧ bergmanBetaClass ℝ M = chowSubmodClass M c := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  obtain ⟨e, he⟩ := hE
  let f : Set α → ℝ := fun A ↦ if e ∈ A then 1 else 0
  let g : Set α → ℝ := fun A ↦ if A = M.E then 1 else 0
  let c : Set α → ℝ := fun A ↦ f A - g A
  refine ⟨c, ⟨?_, ?_, fun A hA B hB ↦ ?_⟩, ?_⟩
  · have hne : (∅ : Set α) ≠ M.E := fun h ↦ (h.symm ▸ he : e ∈ (∅ : Set α))
    simp [c, f, g, hne]
  · simp [c, f, g, he]
  · dsimp only [c]
    have hI : g A + g B ≤ g (A ∩ B) + g (A ∪ B) := by
      by_cases h1 : A = M.E
      · subst h1; rw [inter_eq_right.mpr hB, union_eq_left.mpr hB]; linarith
      · by_cases h2 : B = M.E
        · subst h2; rw [inter_eq_left.mpr hA, union_eq_right.mpr hA]
        · simp only [g, h1, h2, ite_false]; split_ifs <;> linarith
    have heI : f (A ∩ B) + f (A ∪ B) = f A + f B := by
      dsimp only [f]
      by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;> simp [heA, heB]
    linarith
  · have he' : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless he
    rw [← chowBetaClass_eq_bergmanBetaClass ℝ he', chowBetaClass_def, chowIncidenceForm_eq_sum,
      map_sum, chowSubmodClass_def, Finset.sum_filter]
    simp_rw [← chowFlatClass_def]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hne : (F : Set α) ≠ M.E := fun h ↦ F.lt_top.ne (SetLike.coe_injective h)
    change (if e ∈ (F.carrier : Set α) then chowFlatClass ℝ M F else 0) =
      ((if e ∈ (F : Set α) then (1 : ℝ) else 0) - (if (F : Set α) = M.E then 1 else 0)) •
        chowFlatClass ℝ M F
    simp only [ProperFlat.coe_carrier]
    rw [ite_eq_right hne, sub_zero]
    by_cases heF : e ∈ (F : Set α)
    · rw [ite_eq_left heF, ite_eq_left heF, one_smul]
    · rw [ite_eq_right heF, ite_eq_right heF, zero_smul]

/-- On a finite loopless nonempty matroid `M`, `α_M` is represented by a weakly submodular
function on `2^{M.E}`. -/
theorem exists_weaklySubmodular_bergmanAlpha (M : Matroid α) [M.Finite] [M.Loopless]
    (hE : M.E.Nonempty) :
    ∃ c : Set α → ℝ, IsWeaklySubmodular M c ∧ bergmanAlphaClass ℝ M = chowSubmodClass M c := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  obtain ⟨e, he⟩ := hE
  let c : Set α → ℝ := fun A ↦ (if A = ∅ then 0 else 1) - (if e ∈ A then 1 else 0)
  refine ⟨c, ⟨?_, ?_, fun A _ B _ ↦ ?_⟩, ?_⟩
  · simp [c]
  · have hne : M.E ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨e, he⟩
    simp [c, hne, he]
  · dsimp only [c]
    by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;>
      by_cases h1 : A = ∅ <;> by_cases h2 : B = ∅
    all_goals simp [heA, heB, h1, h2]
    all_goals split_ifs <;> linarith
  · have he' : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless he
    rw [← chowAlphaClass_eq_bergmanAlphaClass ℝ he', chowAlphaClass_def, chowComplForm_eq_sum,
      map_sum, chowSubmodClass_def, Finset.sum_filter]
    simp_rw [← chowFlatClass_def]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hne : (F : Set α) ≠ ∅ := by
      have h := F.bot_lt; change M.loops ⊂ (F : Set α) at h
      rw [loops_eq_empty] at h; exact h.ne'
    change (if e ∉ (F.carrier : Set α) then chowFlatClass ℝ M F else 0) =
      ((if (F : Set α) = ∅ then (0 : ℝ) else 1) - (if e ∈ (F : Set α) then 1 else 0)) •
        chowFlatClass ℝ M F
    simp only [ProperFlat.coe_carrier]
    rw [ite_eq_right hne]
    by_cases heF : e ∈ (F : Set α)
    · rw [ite_eq_right (not_not.mpr heF), ite_eq_left heF, sub_self, zero_smul]
    · rw [ite_eq_left heF, ite_eq_right heF, sub_zero, one_smul]

/-- For `s, t ≥ 0`, `ε > 0`, and any ample `ℓ`, `s • β_M + t • α_M + ε • ℓ` is ample. -/
theorem isAmpleChowClass_combo_bergman (M : Matroid α) [M.Finite] [M.Loopless]
    (hE : M.E.Nonempty) {s t ε : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hε : 0 < ε)
    {ℓ : ChowRing ℝ M} (hℓ : IsAmpleChowClass M ℓ) :
    IsAmpleChowClass M (s • bergmanBetaClass ℝ M + t • bergmanAlphaClass ℝ M + ε • ℓ) := by
  obtain ⟨cβ, hcβ, hβ⟩ := exists_weaklySubmodular_bergmanBeta M hE
  obtain ⟨cα, hcα, hα⟩ := exists_weaklySubmodular_bergmanAlpha M hE
  obtain ⟨c, hc, rfl⟩ := hℓ
  refine ⟨fun A ↦ (s * cβ A + t * cα A) + ε * c A,
    ((hcβ.smul hs).add (hcα.smul ht)).add_strict (hc.smul hε), ?_⟩
  rw [hβ, hα, chowSubmodClass_add, chowSubmodClass_add, chowSubmodClass_smul, chowSubmodClass_smul,
    chowSubmodClass_smul]

/-- Adding a zero-sum modular function `A ↦ ∑_{e ∈ A ∩ E} w e` preserves `chowSubmodClass M c`. -/
lemma chowSubmodClass_add_modular (M : Matroid α) [M.Finite] [M.Loopless]
    (c : Set α → ℝ) (w : α → ℝ) (hw : ∑ e ∈ M.ground_finite.toFinset, w e = 0) :
    chowSubmodClass M (fun A ↦ c A +
      ∑ e ∈ M.ground_finite.toFinset,
        let _ := Classical.dec (e ∈ A)
        if e ∈ A then w e else 0) = chowSubmodClass M c := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  rw [chowSubmodClass_add, add_eq_left]
  rw [chowSubmodClass_def]
  have hswap : (∑ F : M.ProperFlat,
      (∑ e ∈ M.ground_finite.toFinset, if e ∈ (F : Set α) then w e else 0) •
        chowFlatClass ℝ M F) =
      ∑ e ∈ M.ground_finite.toFinset, w e •
        (∑ F : M.ProperFlat with e ∈ (F.carrier : Set α), chowFlatClass ℝ M F) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_filter, Finset.smul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [ProperFlat.coe_carrier]
    by_cases h : e ∈ (F : Set α)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, zero_smul, smul_zero]
  rw [hswap]
  have hbeta : ∀ e ∈ M.ground_finite.toFinset,
      (∑ F : M.ProperFlat with e ∈ (F.carrier : Set α), chowFlatClass ℝ M F) =
        bergmanBetaClass ℝ M := fun e he ↦ by
    have he' : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless (M.ground_finite.mem_toFinset.mp he)
    rw [← chowBetaClass_eq_bergmanBetaClass ℝ he', chowBetaClass_def, chowIncidenceForm_eq_sum,
      map_sum]
    simp_rw [← chowFlatClass_def]
  rw [Finset.sum_congr rfl fun e he ↦ by rw [hbeta e he], ← Finset.sum_smul, hw, zero_smul]

/-- **Edmonds Greedy Modular-Shift Positive Expansion**: every strictly submodular class on a
finite loopless matroid admits a representation `∑ F, d F • x_F` with strictly positive
coefficients `0 < d F` for every `F : M.ProperFlat`. -/
theorem exists_pos_expansion_of_isStrictlySubmodular (M : Matroid α) [M.Finite] [M.Loopless]
    {c : Set α → ℝ} (hc : IsStrictlySubmodular M c) :
    ∃ d : M.ProperFlat → ℝ, (∀ F : M.ProperFlat, 0 < d F) ∧
      chowSubmodClass M c =
        let _ := Fintype.ofFinite M.ProperFlat
        ∑ F : M.ProperFlat, d F • chowFlatClass ℝ M F := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let E₀ : Finset α := M.ground_finite.toFinset
  by_cases hEempty : E₀ = ∅
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    rw [chowSubmodClass_def]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    obtain ⟨e, heF, _⟩ := F.exists_mem_sdiff_loops
    exact False.elim (by
      have heE : e ∈ E₀ := M.ground_finite.mem_toFinset.mpr (F.subset_ground heF)
      rw [hEempty] at heE; exact Finset.notMem_empty e heE)
  have hEne : E₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEempty
  -- For each `b ∈ E₀`, build a list `L b` of `E₀` starting with `b` and its greedy shift `d_b`
  let L (b : α) : List α := b :: (E₀.erase b).toList
  have hL_nodup : ∀ b ∈ E₀, (L b).Nodup := fun b _ ↦
    List.nodup_cons.mpr ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl,
      Finset.nodup_toList _⟩
  have hL_mem : ∀ b ∈ E₀, ∀ x : α, x ∈ L b ↔ x ∈ E₀ := fun b hb x ↦ by
    simp only [L, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
    exact ⟨fun h ↦ h.elim (· ▸ hb) And.right, fun hx ↦ by
      by_cases hxb : x = b
      · exact Or.inl hxb
      · exact Or.inr ⟨hxb, hx⟩⟩
  let pref (b : α) (k : ℕ) : Set α := {x : α | x ∈ (L b).take k}
  have hpref_sub : ∀ b ∈ E₀, ∀ k, pref b k ⊆ M.E := fun b hb k x hx ↦
    M.ground_finite.mem_toFinset.mp ((hL_mem b hb x).mp (List.mem_of_mem_take hx))
  have hpref_zero : ∀ b, pref b 0 = ∅ := fun b ↦ by ext x; simp [pref]
  have hpref_all : ∀ b ∈ E₀, pref b (L b).length = M.E := fun b hb ↦ by
    ext x; simp [pref, hL_mem b hb, E₀]
  have hpref_succ : ∀ b ∈ E₀, ∀ i (hi : i < (L b).length),
      pref b (i + 1) = insert ((L b)[i]'hi) (pref b i) := fun b _ i hi ↦ by
    ext x
    simp only [pref, Set.mem_ofPred_eq, Set.mem_insert_iff,
      List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]
    exact or_comm
  have hget_notMem_pref : ∀ b ∈ E₀, ∀ i (hi : i < (L b).length),
      (L b)[i]'hi ∉ pref b i := fun b hb i hi hmem ↦ by
    have hnd := hL_nodup b hb
    rw [show L b = (L b).take i ++ (L b).drop i from (List.take_append_drop i (L b)).symm] at hnd
    have hdisj := (List.nodup_append.mp hnd).2.2 _ hmem
    have hmem_drop : (L b)[i]'hi ∈ (L b).drop i := by
      have h0 : 0 < ((L b).drop i).length := by simp [hi]
      have hEq : ((L b).drop i)[0]'h0 = (L b)[i]'hi := by simp
      rw [← hEq]; exact List.getElem_mem h0
    exact hdisj _ hmem_drop rfl
  let w (b : α) (x : α) : ℝ :=
    if hx : x ∈ E₀ then
      let i := (L b).idxOf x
      c (pref b i) - c (pref b (i + 1))
    else 0
  have hw_get : ∀ b ∈ E₀, ∀ i (hi : i < (L b).length),
      w b ((L b)[i]'hi) = c (pref b i) - c (pref b (i + 1)) := fun b hb i hi ↦ by
    have hxE : (L b)[i]'hi ∈ E₀ := (hL_mem b hb _).mp (List.getElem_mem hi)
    have hidx : (L b).idxOf ((L b)[i]'hi) = i := (hL_nodup b hb).idxOf_getElem i hi
    simp only [w, dite_eq_left hxE, hidx]
  have hsum_w : ∀ b ∈ E₀, ∑ e ∈ E₀, w b e = 0 := fun b hb ↦ by
    have hbij : ∑ e ∈ E₀, w b e =
        ∑ i : Fin (L b).length, (c (pref b i.1) - c (pref b (i.1 + 1))) := by
      refine Finset.sum_bij (fun e he ↦ ⟨(L b).idxOf e, List.idxOf_lt_length_of_mem
          ((hL_mem b hb e).mpr he)⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ hEq ↦ by
          have h1 : (L b).idxOf e₁ = (L b).idxOf e₂ := congrArg Fin.val hEq
          have hlt₁ := List.idxOf_lt_length_of_mem ((hL_mem b hb e₁).mpr he₁)
          have hlt₂ := List.idxOf_lt_length_of_mem ((hL_mem b hb e₂).mpr he₂)
          have hg₁ := List.getElem_idxOf hlt₁
          have hg₂ := List.getElem_idxOf hlt₂
          rw [← hg₁, ← hg₂]; congr 1)
        (fun i _ ↦ ⟨(L b)[i.1]'i.2, (hL_mem b hb _).mp (List.getElem_mem i.2),
          Fin.ext ((hL_nodup b hb).idxOf_getElem i.1 i.2)⟩)
        (fun e he ↦ by simp only [w, dite_eq_left he])
    rw [hbij, Fin.sum_univ_eq_sum_range (fun k ↦ c (pref b k) - c (pref b (k + 1))),
      Finset.sum_range_sub', hpref_zero, hpref_all b hb, hc.1, hc.2.1, sub_self]
  let db (b : α) (A : Set α) : ℝ := c A + ∑ e ∈ E₀, if e ∈ A then w b e else 0
  have hdb_formula : ∀ b ∈ E₀, ∀ A ⊆ M.E,
      db b A = ∑ i : Fin (L b).length,
        if (L b)[i.1]'i.2 ∈ A then
          (c (A ∩ pref b (i.1 + 1)) + c (pref b i.1)) -
            (c (A ∩ pref b i.1) + c (pref b (i.1 + 1)))
        else 0 := fun b hb A hA ↦ by
    have htele : c A = ∑ i : Fin (L b).length,
        (c (A ∩ pref b (i.1 + 1)) - c (A ∩ pref b i.1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ c (A ∩ pref b (k + 1)) - c (A ∩ pref b k)),
        Finset.sum_range_sub (fun k ↦ c (A ∩ pref b k)),
        hpref_all b hb, hpref_zero, inter_eq_left.mpr hA, Set.inter_empty, hc.1, sub_zero]
    have htele_ite : c A = ∑ i : Fin (L b).length,
        if (L b)[i.1]'i.2 ∈ A then c (A ∩ pref b (i.1 + 1)) - c (A ∩ pref b i.1) else 0 := by
      rw [htele]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hmem : (L b)[i.1]'i.2 ∈ A
      · rw [ite_eq_left hmem]
      · rw [ite_eq_right hmem, hpref_succ b hb i.1 i.2,
          show A ∩ insert ((L b)[i.1]'i.2) (pref b i.1) = A ∩ pref b i.1 by
            ext x; exact ⟨fun ⟨hxA, hx⟩ ↦ ⟨hxA, hx.elim (fun hEq ↦ absurd (hEq ▸ hxA) hmem) id⟩,
              fun ⟨hxA, hxp⟩ ↦ ⟨hxA, Or.inr hxp⟩⟩, sub_self]
    have hmod_bij : (∑ e ∈ E₀, if e ∈ A then w b e else 0) =
        ∑ i : Fin (L b).length,
          if (L b)[i.1]'i.2 ∈ A then c (pref b i.1) - c (pref b (i.1 + 1)) else 0 := by
      refine Finset.sum_bij (fun e he ↦ ⟨(L b).idxOf e, List.idxOf_lt_length_of_mem
          ((hL_mem b hb e).mpr he)⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ hEq ↦ by
          have h1 : (L b).idxOf e₁ = (L b).idxOf e₂ := congrArg Fin.val hEq
          have hg₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hL_mem b hb e₁).mpr he₁))
          have hg₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hL_mem b hb e₂).mpr he₂))
          rw [← hg₁, ← hg₂]; congr 1)
        (fun i _ ↦ ⟨(L b)[i.1]'i.2, (hL_mem b hb _).mp (List.getElem_mem i.2),
          Fin.ext ((hL_nodup b hb).idxOf_getElem i.1 i.2)⟩)
        (fun e he ↦ by
          have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hL_mem b hb e).mpr he))
          simp only [hg, w, dite_eq_left he])
    dsimp only [db]
    rw [htele_ite, hmod_bij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hterm_inter_union : ∀ b ∈ E₀, ∀ A ⊆ M.E, ∀ i : Fin (L b).length,
      (L b)[i.1]'i.2 ∈ A →
      ((A ∩ pref b (i.1 + 1)) ∩ pref b i.1 = A ∩ pref b i.1) ∧
      ((A ∩ pref b (i.1 + 1)) ∪ pref b i.1 = pref b (i.1 + 1)) := fun b hb A _ i hiA ↦ by
    constructor
    · ext x; simp only [Set.mem_inter_iff, hpref_succ b hb i.1 i.2, Set.mem_insert_iff]
      tauto
    · ext x; simp only [Set.mem_union, hpref_succ b hb i.1 i.2, Set.mem_insert_iff]
      exact ⟨fun h ↦ h.elim And.right Or.inr,
        fun h ↦ h.elim (fun hEq ↦ Or.inl ⟨hEq ▸ hiA, Or.inl hEq⟩) Or.inr⟩
  have hdb_nonneg : ∀ b ∈ E₀, ∀ A ⊆ M.E, 0 ≤ db b A := fun b hb A hA ↦ by
    rw [hdb_formula b hb A hA]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hiA : (L b)[i.1]'i.2 ∈ A
    · rw [ite_eq_left hiA]
      obtain ⟨hI, hU⟩ := hterm_inter_union b hb A hA i hiA
      have hle := hc.isWeaklySubmodular.2.2 (A ∩ pref b (i.1 + 1)) (inter_subset_left.trans hA)
        (pref b i.1) (hpref_sub b hb i.1)
      rw [hI, hU] at hle; linarith
    · rw [ite_eq_right hiA]
  have hdb_pos : ∀ b ∈ E₀, ∀ A ⊆ M.E, A.Nonempty → b ∉ A → 0 < db b A :=
      fun b hb A hA ⟨a, haA⟩ hbA ↦ by
    rw [hdb_formula b hb A hA]
    have haE : a ∈ E₀ := M.ground_finite.mem_toFinset.mpr (hA haA)
    let i₀ : Fin (L b).length :=
      ⟨(L b).idxOf a, List.idxOf_lt_length_of_mem ((hL_mem b hb a).mpr haE)⟩
    have hi₀_eq : (L b)[i₀.1]'i₀.2 = a := List.getElem_idxOf i₀.2
    have hi₀_pos : 0 < i₀.1 := by
      by_contra h0; have h0' : i₀.1 = 0 := by omega
      have hhead : (L b)[0]'(by simp [L]) = b := rfl
      have : a = b := by rw [← hi₀_eq]; simp only [h0', hhead]
      exact hbA (this ▸ haA)
    have hb_pref : b ∈ pref b i₀.1 := by
      simp only [pref, Set.mem_ofPred_eq, L]
      cases h : i₀.1 with
      | zero => omega
      | succ k => simp
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hiA : (L b)[i.1]'i.2 ∈ A
      · rw [ite_eq_left hiA]
        obtain ⟨hI, hU⟩ := hterm_inter_union b hb A hA i hiA
        have hle := hc.isWeaklySubmodular.2.2 (A ∩ pref b (i.1 + 1)) (inter_subset_left.trans hA)
          (pref b i.1) (hpref_sub b hb i.1)
        rw [hI, hU] at hle; linarith
      · rw [ite_eq_right hiA]
    · rw [ite_eq_left (hi₀_eq.symm ▸ haA)]
      obtain ⟨hI, hU⟩ := hterm_inter_union b hb A hA i₀ (hi₀_eq.symm ▸ haA)
      have h1 : ¬ (A ∩ pref b (i₀.1 + 1) ⊆ pref b i₀.1) := fun hsub ↦
        hget_notMem_pref b hb i₀.1 i₀.2 (hsub ⟨hi₀_eq.symm ▸ haA, by
          rw [hpref_succ b hb i₀.1 i₀.2]; exact mem_insert _ _⟩)
      have h2 : ¬ (pref b i₀.1 ⊆ A ∩ pref b (i₀.1 + 1)) := fun hsub ↦ hbA (hsub hb_pref).1
      have hlt := hc.2.2 (A ∩ pref b (i₀.1 + 1)) (inter_subset_left.trans hA)
        (pref b i₀.1) (hpref_sub b hb i₀.1) h1 h2
      rw [hI, hU] at hlt; linarith
  -- Average `db b` over all `b ∈ E₀`
  let d : M.ProperFlat → ℝ := fun F ↦ ((E₀.card : ℝ)⁻¹) * ∑ b ∈ E₀, db b (F : Set α)
  refine ⟨d, fun F ↦ ?_, ?_⟩
  · obtain ⟨b₀, hb₀E, hb₀F⟩ := exists_of_ssubset F.lt_top
    have hb₀ : b₀ ∈ E₀ := M.ground_finite.mem_toFinset.mpr hb₀E
    have hFne : (F : Set α).Nonempty := by
      obtain ⟨a, haF, _⟩ := F.exists_mem_sdiff_loops; exact ⟨a, haF⟩
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hEne.card_pos))
      (Finset.sum_pos' (fun b hb ↦ hdb_nonneg b hb (F : Set α) F.subset_ground)
        ⟨b₀, hb₀, hdb_pos b₀ hb₀ (F : Set α) F.subset_ground hFne hb₀F⟩)
  · have havg : ∑ b ∈ E₀, chowSubmodClass M (db b) = (E₀.card : ℝ) • chowSubmodClass M c := by
      have hEq : ∀ b ∈ E₀, chowSubmodClass M (db b) = chowSubmodClass M c := fun b hb ↦
        chowSubmodClass_add_modular M c (w b) (hsum_w b hb)
      rw [Finset.sum_congr rfl hEq, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hcard_ne : (E₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEne.card_pos.ne'
    calc chowSubmodClass M c
        = ((E₀.card : ℝ)⁻¹) • ((E₀.card : ℝ) • chowSubmodClass M c) := by
          rw [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
      _ = ((E₀.card : ℝ)⁻¹) • ∑ b ∈ E₀, chowSubmodClass M (db b) := by rw [← havg]
      _ = ∑ F : M.ProperFlat, d F • chowFlatClass ℝ M F := by
          simp_rw [chowSubmodClass_def, d, mul_smul, ← Finset.smul_sum, Finset.sum_smul]
          rw [Finset.sum_comm]

end BergmanAndGreedy

/-! ### 3. Divisor Functoriality and Deletion / Coloop Submodularity -/

section FunctorialityAndDeletion
variable {α : Type*}

/-- **Divisor Functoriality of Strict Submodularity**: for any proper flat `G` and strictly
submodular `c` on `M`, `chowDivisorMap G (chowSubmodClass M c)` splits as
`chowSubmodClass (M ↾ G) cL ⊗ₜ 1 + 1 ⊗ₜ chowSubmodClass (M ／ G) cR` with both `cL` and `cR`
strictly submodular. -/
theorem chowDivisorMap_chowSubmodClass {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) {c : Set α → ℝ} (hc : IsStrictlySubmodular M c) :
    ∃ (cL cR : Set α → ℝ),
      IsStrictlySubmodular (M ↾ (G : Set α)) cL ∧
      IsStrictlySubmodular (M ／ (G : Set α)) cR ∧
      chowDivisorMap G (chowSubmodClass M c) =
        chowSubmodClass (M ↾ (G : Set α)) cL ⊗ₜ[ℝ] 1 +
          1 ⊗ₜ[ℝ] chowSubmodClass (M ／ (G : Set α)) cR := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ↾ (G : Set α)).ProperFlat
  let _ := Fintype.ofFinite (M ／ (G : Set α)).ProperFlat
  let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
  let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
  obtain ⟨a₀, ha₀G, _⟩ := G.exists_mem_sdiff_loops
  obtain ⟨b₀, hb₀E, hb₀G⟩ := exists_of_ssubset G.lt_top
  let cL : Set α → ℝ := fun A ↦ c A - if a₀ ∈ A then c (G : Set α) else 0
  let cR : Set α → ℝ := fun B ↦ c (B ∪ (G : Set α)) - c (G : Set α) +
    if b₀ ∈ B then c (G : Set α) else 0
  have hcL : IsStrictlySubmodular (M ↾ (G : Set α)) cL := by
    refine ⟨by simp [cL, hc.1], by simp [cL, restrict_ground_eq, ha₀G],
      fun A hA B hB hAB hBA ↦ ?_⟩
    rw [restrict_ground_eq] at hA hB
    have hlt := hc.2.2 A (hA.trans G.subset_ground) B (hB.trans G.subset_ground) hAB hBA
    dsimp only [cL]
    by_cases h1 : a₀ ∈ A <;> by_cases h2 : a₀ ∈ B <;> simp [h1, h2] <;> linarith
  have hcR : IsStrictlySubmodular (M ／ (G : Set α)) cR := by
    refine ⟨by simp [cR], ?_, fun A hA B hB hAB hBA ↦ ?_⟩
    · have hb₀ : b₀ ∈ M.E \ (G : Set α) := ⟨hb₀E, hb₀G⟩
      dsimp only [cR]
      rw [contract_ground, sdiff_union_of_subset G.subset_ground, hc.2.1, ite_eq_left hb₀]
      ring
    · rw [contract_ground] at hA hB
      have h1 : ¬ (A ∪ (G : Set α) ⊆ B ∪ (G : Set α)) := fun hsub ↦ hAB fun x hxA ↦
        (hsub (Or.inl hxA)).resolve_right (hA hxA).2
      have h2 : ¬ (B ∪ (G : Set α) ⊆ A ∪ (G : Set α)) := fun hsub ↦ hBA fun x hxB ↦
        (hsub (Or.inl hxB)).resolve_right (hB hxB).2
      have hlt := hc.2.2 (A ∪ (G : Set α)) (union_subset (hA.trans sdiff_subset) G.subset_ground)
        (B ∪ (G : Set α)) (union_subset (hB.trans sdiff_subset) G.subset_ground) h1 h2
      have hI : (A ∪ (G : Set α)) ∩ (B ∪ (G : Set α)) = (A ∩ B) ∪ (G : Set α) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
      have hU : (A ∪ (G : Set α)) ∪ (B ∪ (G : Set α)) = (A ∪ B) ∪ (G : Set α) := by
        ext x; simp only [Set.mem_union]; tauto
      rw [hI, hU] at hlt
      dsimp only [cR]
      by_cases h1' : b₀ ∈ A <;> by_cases h2' : b₀ ∈ B <;> simp [h1', h2'] <;> linarith
  refine ⟨cL, cR, hcL, hcR, ?_⟩
  rw [chowSubmodClass_def, map_sum]
  simp_rw [map_smul]
  have hsplit : ∑ F : M.ProperFlat, c (F : Set α) • chowDivisorMap G (chowFlatClass ℝ M F) =
      (∑ F : M.ProperFlat with F < G, c (F : Set α) • chowDivisorMap G (chowFlatClass ℝ M F)) +
      c (G : Set α) • chowDivisorMap G (chowFlatClass ℝ M G) +
      (∑ F : M.ProperFlat with G < F, c (F : Set α) • chowDivisorMap G (chowFlatClass ℝ M F)) := by
    have hGsum : c (G : Set α) • chowDivisorMap G (chowFlatClass ℝ M G) =
        ∑ F : M.ProperFlat,
          if F = G then c (F : Set α) • chowDivisorMap G (chowFlatClass ℝ M F) else 0 := by simp
    rw [Finset.sum_filter, Finset.sum_filter, hGsum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    by_cases hlt : F < G
    · simp [hlt, hlt.ne, not_lt_of_gt hlt]
    · by_cases hEq : F = G
      · subst hEq; simp
      · by_cases hgt : G < F
        · simp [hlt, hEq, hgt]
        · rw [chowDivisorMap_chowFlatClass_of_incomp
            ⟨fun hle ↦ (eq_or_lt_of_le hle).elim hEq hlt,
             fun hle ↦ (eq_or_lt_of_le hle).elim (Ne.symm hEq) hgt⟩, smul_zero]
          simp [hlt, hEq, hgt]
  have hsumL : (∑ F : M.ProperFlat with F < G,
      c (F : Set α) • chowDivisorMap G (chowFlatClass ℝ M F)) =
      (∑ K : (M ↾ (G : Set α)).ProperFlat,
        c (K : Set α) • chowFlatClass ℝ (M ↾ (G : Set α)) K) ⊗ₜ[ℝ] 1 := by
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_bij (fun F hF ↦ ProperFlat.restrictOfLt (Finset.mem_filter.mp hF).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
        have := congrArg (ProperFlat.restrictEmb G) hEq
        simpa only [ProperFlat.restrictEmb_restrictOfLt] using this)
      (fun K _ ↦ ⟨G.restrictEmb K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.restrictEmb_lt K⟩,
        ProperFlat.restrictOfLt_restrictEmb G K⟩)
      (fun F hF ↦ by
        rw [chowDivisorMap_chowFlatClass_of_lt (Finset.mem_filter.mp hF).2,
          TensorProduct.smul_tmul', ProperFlat.coe_restrictOfLt])
  have hsumR : (∑ F : M.ProperFlat with G < F,
      c (F : Set α) • chowDivisorMap G (chowFlatClass ℝ M F)) =
      1 ⊗ₜ[ℝ] (∑ K : (M ／ (G : Set α)).ProperFlat,
        c ((K : Set α) ∪ (G : Set α)) • chowFlatClass ℝ (M ／ (G : Set α)) K) := by
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_bij (fun F hF ↦ ProperFlat.contractOfGt (Finset.mem_filter.mp hF).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
        have := congrArg (ProperFlat.contractEmb G) hEq
        simpa only [ProperFlat.contractEmb_contractOfGt] using this)
      (fun K _ ↦ ⟨G.contractEmb K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.lt_contractEmb K⟩,
        ProperFlat.contractOfGt_contractEmb G K⟩)
      (fun F hF ↦ by
        have hGF := (Finset.mem_filter.mp hF).2
        rw [chowDivisorMap_chowFlatClass_of_gt hGF, TensorProduct.tmul_smul,
          ProperFlat.coe_contractOfGt, sdiff_union_of_subset hGF.le])
  have ha1 : a₀ ∈ (M ↾ (G : Set α)).E \ (M ↾ (G : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [restrict_ground_eq] using ha₀G)
  have hb2 : b₀ ∈ (M ／ (G : Set α)).E \ (M ／ (G : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [contract_ground] using ⟨hb₀E, hb₀G⟩)
  have hβL : bergmanBetaClass ℝ (M ↾ (G : Set α)) =
      ∑ K : (M ↾ (G : Set α)).ProperFlat,
        (if a₀ ∈ (K : Set α) then (1 : ℝ) else 0) • chowFlatClass ℝ (M ↾ (G : Set α)) K := by
    rw [← chowBetaClass_eq_bergmanBetaClass ℝ ha1, chowBetaClass_def, chowIncidenceForm_eq_sum,
      map_sum, Finset.sum_filter]
    simp_rw [← chowFlatClass_def]
    refine Finset.sum_congr rfl fun K _ ↦ by
      simp only [ProperFlat.coe_carrier]
      by_cases h : a₀ ∈ (K : Set α)
      · rw [ite_eq_left h, ite_eq_left h, one_smul]
      · rw [ite_eq_right h, ite_eq_right h, zero_smul]
  have hαR : bergmanAlphaClass ℝ (M ／ (G : Set α)) =
      ∑ K : (M ／ (G : Set α)).ProperFlat,
        (if b₀ ∈ (K : Set α) then (0 : ℝ) else 1) • chowFlatClass ℝ (M ／ (G : Set α)) K := by
    rw [← chowAlphaClass_eq_bergmanAlphaClass ℝ hb2, chowAlphaClass_def, chowComplForm_eq_sum,
      map_sum, Finset.sum_filter]
    simp_rw [← chowFlatClass_def]
    refine Finset.sum_congr rfl fun K _ ↦ by
      simp only [ProperFlat.coe_carrier]
      by_cases h : b₀ ∈ (K : Set α)
      · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, zero_smul]
      · rw [ite_eq_left h, ite_eq_right h, one_smul]
  have hcL_eq : chowSubmodClass (M ↾ (G : Set α)) cL =
      (∑ K : (M ↾ (G : Set α)).ProperFlat,
        c (K : Set α) • chowFlatClass ℝ (M ↾ (G : Set α)) K) -
      c (G : Set α) • bergmanBetaClass ℝ (M ↾ (G : Set α)) := by
    rw [chowSubmodClass_def, hβL, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    dsimp only [cL]; rw [smul_smul, ← sub_smul]; congr 1
    by_cases h : a₀ ∈ (K : Set α) <;> simp [h]
  have hcR_eq : chowSubmodClass (M ／ (G : Set α)) cR =
      (∑ K : (M ／ (G : Set α)).ProperFlat,
        c ((K : Set α) ∪ (G : Set α)) • chowFlatClass ℝ (M ／ (G : Set α)) K) -
      c (G : Set α) • bergmanAlphaClass ℝ (M ／ (G : Set α)) := by
    rw [chowSubmodClass_def, hαR, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    dsimp only [cR]; rw [smul_smul, ← sub_smul]; congr 1
    by_cases h : b₀ ∈ (K : Set α) <;> simp [h]
  rw [hsplit, hsumL, hsumR, chowDivisorMap_chowFlatClass_self, hcL_eq, hcR_eq,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_sub, smul_neg,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

/-- Pulling back a weakly (or strictly) submodular function on `M ＼ {i}` along `A ↦ A \ {i}`
yields a weakly submodular function on `M`. -/
theorem isWeaklySubmodular_deletePull {M : Matroid α} (i : α) {c' : Set α → ℝ}
    (hc' : IsWeaklySubmodular (M ＼ ({i} : Set α)) c') :
    IsWeaklySubmodular M (fun A ↦ c' (A \ {i})) := by
  refine ⟨by simpa using hc'.1, by simpa [delete_ground] using hc'.2.1, fun A hA B hB ↦ ?_⟩
  have h1 : (A ∩ B) \ {i} = (A \ {i}) ∩ (B \ {i}) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have h2 : (A ∪ B) \ {i} = (A \ {i}) ∪ (B \ {i}) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  dsimp only
  rw [h1, h2]
  exact hc'.2.2 (A \ {i}) (by rw [delete_ground]; exact sdiff_subset_sdiff_left hA)
    (B \ {i}) (by rw [delete_ground]; exact sdiff_subset_sdiff_left hB)

/-- For a strictly submodular function `c'` on `M ＼ {i}` (`i ∈ M.E`, `(M.E \ {i}).Nonempty`),
there exists `δ > 0` such that `A ↦ c' (A \ {i}) + ε * 1_{A = M.E \ {i}}` is weakly submodular
on `M` for every `0 ≤ ε ≤ δ`. -/
theorem exists_pos_isWeaklySubmodular_coloopPerturb {M : Matroid α} [M.Finite] {i : α}
    (hi : i ∈ M.E) (hHne : (M.E \ {i}).Nonempty) {c' : Set α → ℝ}
    (hc' : IsStrictlySubmodular (M ＼ ({i} : Set α)) c') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      IsWeaklySubmodular M (fun A ↦
        let _ := Classical.dec (A = M.E \ {i})
        c' (A \ {i}) + if A = M.E \ {i} then ε else 0) := by
  classical
  let E' : Set α := (M ＼ ({i} : Set α)).E
  have hE'_eq : E' = M.E \ {i} := delete_ground M {i}
  have hE'_fin : (M.E \ {i}).Finite := M.ground_finite.subset Set.sdiff_subset
  let P : Finset (Set α) := hE'_fin.powerset.toFinset
  let incPairs : Finset (Set α × Set α) :=
    (P ×ˢ P).filter fun p ↦ ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1
  let defect : Set α × Set α → ℝ := fun p ↦
    c' p.1 + c' p.2 - c' (p.1 ∩ p.2) - c' (p.1 ∪ p.2)
  have hdef_pos : ∀ p ∈ incPairs, 0 < defect p := fun p hp ↦ by
    obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    have hA : p.1 ⊆ E' := by
      rw [hE'_eq]; exact hE'_fin.powerset.mem_toFinset.mp hp1
    have hB : p.2 ⊆ E' := by
      rw [hE'_eq]; exact hE'_fin.powerset.mem_toFinset.mp hp2
    have hlt := hc'.2.2 p.1 hA p.2 hB h1 h2
    dsimp only [defect]; linarith
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ incPairs, δ ≤ defect p := by
    by_cases hne : incPairs.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image incPairs defect hne
      exact ⟨defect p₀, hdef_pos p₀ hp₀, hmin⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  refine ⟨δ, hδ_pos, fun ε hε0 hεδ ↦ ⟨?_, ?_, fun A hA B hB ↦ ?_⟩⟩
  · have hH : (∅ : Set α) ≠ M.E \ {i} := fun h ↦ hHne.ne_empty h.symm
    simp [hc'.1, hH]
  · have hne : M.E ≠ M.E \ {i} := fun h ↦ ((h ▸ hi : i ∈ M.E \ {i}).2 rfl)
    have hcE' : c' (M.E \ {i}) = 0 := by simpa [delete_ground] using hc'.2.1
    simp [hcE', hne]
  · let A' := A \ {i}
    let B' := B \ {i}
    have hI : (A ∩ B) \ {i} = A' ∩ B' := by
      ext x; simp only [A', B', Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hU : (A ∪ B) \ {i} = A' ∪ B' := by
      ext x; simp only [A', B', Set.mem_union, Set.mem_sdiff]; tauto
    dsimp only
    rw [hI, hU]
    by_cases h1 : ¬ A' ⊆ B' ∧ ¬ B' ⊆ A'
    · have hp : (A', B') ∈ incPairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hE'_fin.powerset.mem_toFinset.mpr (sdiff_subset_sdiff_left hA),
         hE'_fin.powerset.mem_toFinset.mpr (sdiff_subset_sdiff_left hB)⟩, h1⟩
      have hdef := hδ_le (A', B') hp
      have hnotI : A ∩ B ≠ M.E \ {i} := fun hEq ↦ h1.1 fun x hxA' ↦ by
        have hxH : x ∈ A ∩ B := hEq.symm ▸ ⟨hA hxA'.1, hxA'.2⟩
        exact ⟨hxH.2, hxA'.2⟩
      rw [ite_eq_right hnotI, add_zero]
      dsimp only [defect, A', B'] at hdef ⊢
      split_ifs <;> linarith
    · have hcomp : A' ⊆ B' ∨ B' ⊆ A' := by tauto
      have hc_eq : c' (A' ∩ B') + c' (A' ∪ B') = c' A' + c' B' := by
        rcases hcomp with hAB' | hBA'
        · rw [inter_eq_left.mpr hAB', union_eq_right.mpr hAB']
        · rw [inter_eq_right.mpr hBA', union_eq_left.mpr hBA', add_comm]
      by_cases hAB : A ⊆ B
      · rw [inter_eq_left.mpr hAB, union_eq_right.mpr hAB]; linarith
      · by_cases hBA : B ⊆ A
        · rw [inter_eq_right.mpr hBA, union_eq_left.mpr hBA]; linarith
        · have hnotU : A ∪ B ≠ M.E \ {i} := fun hEq ↦ by
            rcases hcomp with hAB' | hBA'
            · have hiA : i ∈ A := by
                by_contra hiA; exact hAB fun x hxA ↦ (hAB' ⟨hxA, fun h ↦ hiA (h ▸ hxA)⟩).1
              exact ((hEq ▸ Or.inl hiA : i ∈ M.E \ {i}).2 rfl)
            · have hiB : i ∈ B := by
                by_contra hiB; exact hBA fun x hxB ↦ (hBA' ⟨hxB, fun h ↦ hiB (h ▸ hxB)⟩).1
              exact ((hEq ▸ Or.inr hiB : i ∈ M.E \ {i}).2 rfl)
          have hnotI : A ∩ B ≠ M.E \ {i} := fun hEq ↦ by
            rcases hcomp with hAB' | hBA'
            · obtain ⟨x, hxB, hxA⟩ := Set.not_subset.mp hBA
              have hiB : i ∉ B := fun hiB ↦ hAB fun y hyA ↦ by
                by_cases hyi : y = i
                · exact hyi ▸ hiB
                · exact (hAB' ⟨hyA, hyi⟩).1
              have hxi : x ≠ i := fun h ↦ hiB (h ▸ hxB)
              exact hxA (hEq.symm ▸ (show x ∈ M.E \ {i} from ⟨hB hxB, hxi⟩)).1
            · obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hAB
              have hiA : i ∉ A := fun hiA ↦ hBA fun y hyB ↦ by
                by_cases hyi : y = i
                · exact hyi ▸ hiA
                · exact (hBA' ⟨hyB, hyi⟩).1
              have hxi : x ≠ i := fun h ↦ hiA (h ▸ hxA)
              exact hxB (hEq.symm ▸ (show x ∈ M.E \ {i} from ⟨hA hxA, hxi⟩)).2
          rw [ite_eq_right hnotI, ite_eq_right hnotU]
          dsimp only [A', B'] at hc_eq ⊢
          split_ifs <;> linarith

/-- For a splitting flat `F : M.ProperFlat` (`i ∈ M.E`, `i ∉ F`, `insert i F ≠ M.E`) and a strictly
submodular function `c'` on `M ＼ {i}`, the induced functions `cL` on `M ↾ F` and `cR` on
`M ／ insert i F` are strictly submodular. -/
theorem exists_strictlySubmodular_split {M : Matroid α}
    {i : α} (hi : i ∈ M.E) {F : M.ProperFlat} (hiF : i ∉ (F : Set α))
    (hF'ne : insert i (F : Set α) ≠ M.E) {c' : Set α → ℝ}
    (hc' : IsStrictlySubmodular (M ＼ ({i} : Set α)) c') :
    ∃ (a₀ b₀ : α) (_ : a₀ ∈ (F : Set α)) (_ : b₀ ∈ M.E \ insert i (F : Set α)),
      IsStrictlySubmodular (M ↾ (F : Set α))
        (fun A ↦ let _ := Classical.dec (a₀ ∈ A); c' A - if a₀ ∈ A then c' (F : Set α) else 0) ∧
      IsStrictlySubmodular (M ／ insert i (F : Set α))
        (fun B ↦
          let _ := Classical.dec (b₀ ∈ B)
          c' (B ∪ (F : Set α)) - c' (F : Set α) + if b₀ ∈ B then c' (F : Set α) else 0) := by
  classical
  obtain ⟨a₀, ha₀F, _⟩ := F.exists_mem_sdiff_loops
  have hF'sub : insert i (F : Set α) ⊆ M.E := insert_subset hi F.subset_ground
  obtain ⟨b₀, hb₀E, hb₀F'⟩ : ∃ b₀ ∈ M.E, b₀ ∉ insert i (F : Set α) := by
    by_contra hall
    push Not at hall
    exact hF'ne (Subset.antisymm hF'sub hall)
  have hFsub : (F : Set α) ⊆ (M ＼ ({i} : Set α)).E := by
    rw [delete_ground]
    exact fun x hx ↦ ⟨F.subset_ground hx, fun h ↦ hiF (h ▸ hx)⟩
  let cL : Set α → ℝ := fun A ↦ c' A - if a₀ ∈ A then c' (F : Set α) else 0
  let cR : Set α → ℝ := fun B ↦
    c' (B ∪ (F : Set α)) - c' (F : Set α) + if b₀ ∈ B then c' (F : Set α) else 0
  have hcL : IsStrictlySubmodular (M ↾ (F : Set α)) cL := by
    refine ⟨by simp [cL, hc'.1], by simp [cL, restrict_ground_eq, ha₀F],
      fun A hA B hB h1 h2 ↦ ?_⟩
    rw [restrict_ground_eq] at hA hB
    have hlt := hc'.2.2 A (hA.trans hFsub) B (hB.trans hFsub) h1 h2
    dsimp only [cL]
    by_cases h1' : a₀ ∈ A <;> by_cases h2' : a₀ ∈ B <;> simp [h1', h2'] <;> linarith
  have hcR : IsStrictlySubmodular (M ／ insert i (F : Set α)) cR := by
    have hUground : (M.E \ insert i (F : Set α)) ∪ (F : Set α) = (M ＼ ({i} : Set α)).E := by
      rw [delete_ground]
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hxE, hx⟩ | hxF)
        · exact ⟨hxE, fun h ↦ hx (Or.inl h)⟩
        · exact ⟨F.subset_ground hxF, fun h ↦ hiF (h ▸ hxF)⟩
      · rintro ⟨hxE, hxi⟩
        by_cases hxF : x ∈ (F : Set α)
        · exact Or.inr hxF
        · exact Or.inl ⟨hxE, by tauto⟩
    refine ⟨by simp [cR], ?_, fun A hA B hB h1 h2 ↦ ?_⟩
    · rw [contract_ground]
      have hb₀mem : b₀ ∈ M.E \ insert i (F : Set α) := ⟨hb₀E, hb₀F'⟩
      dsimp only [cR]
      rw [hUground, hc'.2.1, ite_eq_left hb₀mem]; ring
    · rw [contract_ground] at hA hB
      have hAE : A ∪ (F : Set α) ⊆ (M ＼ ({i} : Set α)).E := by
        rw [delete_ground]
        refine union_subset (fun x hx ↦ ⟨(hA hx).1, fun h ↦ (hA hx).2 (Or.inl h)⟩) ?_
        rw [← delete_ground]; exact hFsub
      have hBE : B ∪ (F : Set α) ⊆ (M ＼ ({i} : Set α)).E := by
        rw [delete_ground]
        refine union_subset (fun x hx ↦ ⟨(hB hx).1, fun h ↦ (hB hx).2 (Or.inl h)⟩) ?_
        rw [← delete_ground]; exact hFsub
      have h1' : ¬ A ∪ (F : Set α) ⊆ B ∪ (F : Set α) := fun hsub ↦ h1 fun x hxA ↦ by
        rcases hsub (Or.inl hxA) with hxB | hxF
        · exact hxB
        · exact ((hA hxA).2 (Or.inr hxF)).elim
      have h2' : ¬ B ∪ (F : Set α) ⊆ A ∪ (F : Set α) := fun hsub ↦ h2 fun x hxB ↦ by
        rcases hsub (Or.inl hxB) with hxA | hxF
        · exact hxA
        · exact ((hB hxB).2 (Or.inr hxF)).elim
      have hlt := hc'.2.2 (A ∪ (F : Set α)) hAE (B ∪ (F : Set α)) hBE h1' h2'
      have hI : (A ∪ (F : Set α)) ∩ (B ∪ (F : Set α)) = (A ∩ B) ∪ (F : Set α) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
      have hU : (A ∪ (F : Set α)) ∪ (B ∪ (F : Set α)) = (A ∪ B) ∪ (F : Set α) := by
        ext x; simp only [Set.mem_union]; tauto
      rw [hI, hU] at hlt
      dsimp only [cR]
      by_cases h1'' : b₀ ∈ A <;> by_cases h2'' : b₀ ∈ B <;> simp [h1'', h2''] <;> linarith
  exact ⟨a₀, b₀, ha₀F, ⟨hb₀E, hb₀F'⟩, hcL, hcR⟩

end FunctorialityAndDeletion

end Matroid
