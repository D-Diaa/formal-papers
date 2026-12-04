/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatroidColoring.RainbowCircuit
public import PaperLib.Combinatorics.MatroidColoring.RankPreservingReduction
public import PaperLib.Combinatorics.Polymatroid.MatroidMinor

/-!
# Stratified Colorings of Binary Matroids

This module formalizes stratified colorings of matroids, proves the Bérczi–Schwarcz equivalence
between circuit-achromaticity and stratification for binary matroids via rank-preserving
reductions into unit-capacity partition matroids, and establishes parallel-class, cocircuit, and
simple rainbow-circuit corollaries.

## Main declarations

- Stratified colorings: `Matroid.stratPrefix`, `Matroid.IsStratification`,
  `Matroid.IsStratifiedColoring`, `Matroid.IsStratification.rk_stratPrefix_eq`,
  `Matroid.IsStratification.colorClass_nonempty`,
  `Matroid.IsStratifiedColoring.isCircuitAchromatic`.
- Bérczi–Schwarcz theorem: `Matroid.IsBinary.isStratifiedColoring_of_isCircuitAchromatic`,
  `Matroid.IsBinary.isCircuitAchromatic_iff_isStratifiedColoring`,
  `Matroid.IsBinary.isCircuitAchromatic_iff_loopless_and_isStratifiedColoring`.
- Corollaries and witnesses:
  `Matroid.IsBinary.exists_colorClass_eq_parallelClass_of_isCircuitAchromatic`,
  `Matroid.IsBinary.exists_colorClass_isCocircuit_of_isCircuitAchromatic`,
  `Matroid.IsBinary.hasRainbowCircuit_of_not_isColorSingular`,
  `Matroid.IsBinary.hasRainbowCircuit_of_isColorUniform`,
  `Matroid.IsBinary.not_isColoop_isColorSingular`,
  `Matroid.exists_isStratifiedColoring_and_not_loopless_witness`.
-/

public section

open Set Function PaperLib.Matroid
open scoped BigOperators

namespace Matroid

/-! ### 1. Stratified Colorings and Basic Properties -/

section Stratification

variable {α γ : Type*} [Fintype γ]

/-- The `j`-th prefix union of color classes of `(M, c)` under color ordering `σ`. -/
@[expose]
def stratPrefix (M : Matroid α) (c : α → γ)
    (σ : Fin (Fintype.card γ) ≃ γ) (j : Fin (Fintype.card γ)) : Set α :=
  {e ∈ M.E | ∃ i : Fin (Fintype.card γ), i ≤ j ∧ c e = σ i}

/-- Unfolded equality for `Matroid.stratPrefix`. -/
theorem stratPrefix_def (M : Matroid α) (c : α → γ)
    (σ : Fin (Fintype.card γ) ≃ γ) (j : Fin (Fintype.card γ)) :
    M.stratPrefix c σ j = {e ∈ M.E | ∃ i : Fin (Fintype.card γ), i ≤ j ∧ c e = σ i} := rfl

/-- Membership characterization for `Matroid.stratPrefix`. -/
@[simp]
theorem mem_stratPrefix_iff {M : Matroid α} {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} {j : Fin (Fintype.card γ)} {e : α} :
    e ∈ M.stratPrefix c σ j ↔ e ∈ M.E ∧ ∃ i : Fin (Fintype.card γ), i ≤ j ∧ c e = σ i :=
  Iff.rfl

/-- Every stratification prefix is a subset of the ground set. -/
theorem stratPrefix_subset_ground (M : Matroid α) (c : α → γ)
    (σ : Fin (Fintype.card γ) ≃ γ) (j : Fin (Fintype.card γ)) :
    M.stratPrefix c σ j ⊆ M.E := fun _ he ↦ he.1

/-- Stratification prefixes are monotone in the prefix index. -/
theorem stratPrefix_mono (M : Matroid α) (c : α → γ)
    (σ : Fin (Fintype.card γ) ≃ γ) {i j : Fin (Fintype.card γ)} (hij : i ≤ j) :
    M.stratPrefix c σ i ⊆ M.stratPrefix c σ j := by
  intro e ⟨heE, k, hki, hck⟩
  exact ⟨heE, k, hki.trans hij, hck⟩

/-- The `0`-th stratification prefix equals the color class of the first color `σ 0`. -/
theorem stratPrefix_zero_eq_colorClass (M : Matroid α) (c : α → γ)
    (σ : Fin (Fintype.card γ) ≃ γ) (hpos : 0 < Fintype.card γ) :
    M.stratPrefix c σ ⟨0, hpos⟩ = colorClass M c (σ ⟨0, hpos⟩) := by
  ext e
  simp only [mem_stratPrefix_iff, mem_colorClass_iff]
  constructor
  · rintro ⟨heE, i, hi0, hce⟩
    have hi_eq : i = ⟨0, hpos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi0)
    exact ⟨heE, hi_eq ▸ hce⟩
  · rintro ⟨heE, hce⟩
    exact ⟨heE, ⟨0, hpos⟩, le_rfl, hce⟩

/-- A color ordering `σ` is a stratification of `(M, c)` if each prefix `M.stratPrefix c σ j` is
closed in `M`, has extended rank at least `1`, and their extended ranks strictly increase. -/
def IsStratification (M : Matroid α) (c : α → γ)
    (σ : Fin (Fintype.card γ) ≃ γ) : Prop :=
  (∀ j, M.IsFlat (M.stratPrefix c σ j)) ∧
    (∀ j, 1 ≤ M.eRk (M.stratPrefix c σ j)) ∧
    StrictMono (fun j ↦ M.eRk (M.stratPrefix c σ j))

/-- Unfolded equality for `Matroid.IsStratification`. -/
theorem isStratification_def (M : Matroid α) (c : α → γ)
    (σ : Fin (Fintype.card γ) ≃ γ) :
    M.IsStratification c σ =
      ((∀ j, M.IsFlat (M.stratPrefix c σ j)) ∧
        (∀ j, 1 ≤ M.eRk (M.stratPrefix c σ j)) ∧
        StrictMono (fun j ↦ M.eRk (M.stratPrefix c σ j))) := by rfl

/-- Logical characterization of `Matroid.IsStratification`. -/
@[simp]
theorem isStratification_iff {M : Matroid α} {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} :
    M.IsStratification c σ ↔
      (∀ j, M.IsFlat (M.stratPrefix c σ j)) ∧
        (∀ j, 1 ≤ M.eRk (M.stratPrefix c σ j)) ∧
        StrictMono (fun j ↦ M.eRk (M.stratPrefix c σ j)) := Iff.rfl

/-- A coloring `c` of `M` is stratified if it admits some stratification `σ`. -/
def IsStratifiedColoring (M : Matroid α) (c : α → γ) : Prop :=
  ∃ σ : Fin (Fintype.card γ) ≃ γ, M.IsStratification c σ

/-- Unfolded equality for `Matroid.IsStratifiedColoring`. -/
theorem isStratifiedColoring_def (M : Matroid α) (c : α → γ) :
    M.IsStratifiedColoring c = ∃ σ : Fin (Fintype.card γ) ≃ γ, M.IsStratification c σ := by rfl

/-- Logical characterization of `Matroid.IsStratifiedColoring`. -/
@[simp]
theorem isStratifiedColoring_iff {M : Matroid α} {c : α → γ} :
    M.IsStratifiedColoring c ↔ ∃ σ : Fin (Fintype.card γ) ≃ γ, M.IsStratification c σ := Iff.rfl

/-- Every stratification prefix of a stratification is a flat. -/
theorem IsStratification.isFlat {M : Matroid α} {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} (h : M.IsStratification c σ) (j : Fin (Fintype.card γ)) :
    M.IsFlat (M.stratPrefix c σ j) := h.1 j

/-- Every stratification prefix of a stratification has extended rank at least `1`. -/
theorem IsStratification.one_le_eRk {M : Matroid α} {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} (h : M.IsStratification c σ) (j : Fin (Fintype.card γ)) :
    1 ≤ M.eRk (M.stratPrefix c σ j) := h.2.1 j

/-- The extended ranks of stratification prefixes strictly increase. -/
theorem IsStratification.strictMono_eRk {M : Matroid α} {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} (h : M.IsStratification c σ) :
    StrictMono (fun j ↦ M.eRk (M.stratPrefix c σ j)) := h.2.2

/-- When `M` has finite rank equal to the palette size, the `j`-th stratification prefix has rank
exactly `j + 1`. -/
theorem IsStratification.rk_stratPrefix_eq {M : Matroid α} [M.RankFinite] {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} (h : M.IsStratification c σ)
    (hcard : Fintype.card γ = M.rank) (j : Fin (Fintype.card γ)) :
    M.rk (M.stratPrefix c σ j) = j.1 + 1 := by
  let k := Fintype.card γ
  let f : Fin k → ℕ := fun i ↦ M.rk (M.stratPrefix c σ i)
  have hf_mono : StrictMono f := by
    intro a b hab
    have hlt := h.strictMono_eRk hab
    dsimp only at hlt
    rw [← M.cast_rk_eq (M.isRkFinite_set _), ← M.cast_rk_eq (M.isRkFinite_set _)] at hlt
    exact Nat.cast_lt.mp hlt
  have hf_ge : ∀ i : Fin k, i.1 + 1 ≤ f i := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have h1 := h.one_le_eRk ⟨0, hm⟩
      rw [← M.cast_rk_eq (M.isRkFinite_set _)] at h1
      exact Nat.cast_le.mp h1
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hprev : m + 1 ≤ f ⟨m, hm'⟩ := ih hm'
      have hlt : f ⟨m, hm'⟩ < f ⟨m + 1, hm⟩ :=
        hf_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      change m + 1 + 1 ≤ f ⟨m + 1, hm⟩
      omega
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlast_le : f ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ ≤ k := by
    change M.rk _ ≤ Fintype.card γ
    rw [hcard]
    exact M.rk_le_rank _
  have hf_step_le : ∀ (d : ℕ) (i : Fin k),
      i.1 + d ≤ k - 1 → f i + d ≤ f ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hi
      simp only [add_zero] at hi ⊢
      by_cases heq : i.1 = k - 1
      · have : i = ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ := Fin.ext heq
        rw [this]
      · exact (hf_mono (Fin.mk_lt_mk.mpr (lt_of_le_of_ne hi heq))).le
    | succ d ih =>
      intro i hid
      have hi1 : i.1 + 1 < k := by omega
      have hnext := ih ⟨i.1 + 1, hi1⟩ (by change i.1 + 1 + d ≤ k - 1; omega)
      have hlt : f i < f ⟨i.1 + 1, hi1⟩ :=
        hf_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
      omega
  have hge := hf_ge j
  have hle := hf_step_le (k - 1 - j.1) j (by omega)
  change M.rk (M.stratPrefix c σ j) = j.1 + 1
  dsimp only [f] at hge hle hlast_le
  omega

/-- Every color class of a stratification of a finite-rank matroid with `|γ| = M.rank` is
nonempty. -/
theorem IsStratification.colorClass_nonempty {M : Matroid α} [M.RankFinite] {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} (h : M.IsStratification c σ)
    (hcard : Fintype.card γ = M.rank) (s : γ) :
    (colorClass M c s).Nonempty := by
  obtain ⟨j, rfl⟩ := σ.surjective s
  rcases j with ⟨m, hm⟩
  cases m with
  | zero =>
    have hrk := h.rk_stratPrefix_eq hcard ⟨0, hm⟩
    have hne : (M.stratPrefix c σ ⟨0, hm⟩).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty.mp hem, M.rk_empty] at hrk
      omega
    rwa [stratPrefix_zero_eq_colorClass M c σ hm] at hne
  | succ m =>
    have hm' : m < Fintype.card γ := Nat.lt_of_succ_lt hm
    have hrk1 : M.rk (M.stratPrefix c σ ⟨m, hm'⟩) = m + 1 :=
      h.rk_stratPrefix_eq hcard ⟨m, hm'⟩
    have hrk2 : M.rk (M.stratPrefix c σ ⟨m + 1, hm⟩) = m + 2 :=
      h.rk_stratPrefix_eq hcard ⟨m + 1, hm⟩
    have hne_eq : M.stratPrefix c σ ⟨m, hm'⟩ ≠ M.stratPrefix c σ ⟨m + 1, hm⟩ := by
      intro heq
      rw [heq, hrk2] at hrk1
      omega
    have hsub := stratPrefix_mono M c σ
      (show (⟨m, hm'⟩ : Fin _) ≤ ⟨m + 1, hm⟩ from Nat.le_succ m)
    obtain ⟨e, he2, hen1⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub hne_eq)
    obtain ⟨heE, i, hi, hce⟩ := he2
    have him : i.1 = m + 1 := by
      by_contra hne
      apply hen1
      exact ⟨heE, i, by change i.1 ≤ m; exact Nat.lt_succ_iff.mp (lt_of_le_of_ne hi hne), hce⟩
    have hi_eq : i = ⟨m + 1, hm⟩ := Fin.ext him
    exact ⟨e, heE, hce.trans (congrArg σ hi_eq)⟩

/-- Any stratification of a loopless matroid is circuit-achromatic. -/
theorem IsStratification.isCircuitAchromatic {M : Matroid α} [M.Loopless] {c : α → γ}
    {σ : Fin (Fintype.card γ) ≃ γ} (h : M.IsStratification c σ) :
    IsCircuitAchromatic M c := by
  classical
  rw [isCircuitAchromatic_iff]
  intro C hC hinj
  let idxSet : Finset (Fin (Fintype.card γ)) :=
    Finset.univ.filter fun j ↦ ∃ e ∈ C, c e = σ j
  have hne_idx : idxSet.Nonempty := by
    obtain ⟨e, heC⟩ := hC.nonempty
    exact ⟨σ.symm (c e),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heC, (σ.apply_symm_apply _).symm⟩⟩
  let jmax := idxSet.max' hne_idx
  have hjmax_mem : jmax ∈ idxSet := Finset.max'_mem idxSet hne_idx
  obtain ⟨e, heC, hce⟩ := (Finset.mem_filter.mp hjmax_mem).2
  have hle_jmax : ∀ f ∈ C, σ.symm (c f) ≤ jmax := by
    intro f hfC
    apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfC, (σ.apply_symm_apply _).symm⟩
  rcases jmax with ⟨m, hm⟩
  cases m with
  | zero =>
    have hC_nontriv : C.Nontrivial := by
      by_contra hnt
      obtain ⟨x, hxC⟩ := hC.nonempty
      have hCx : C = {x} := Set.Subset.antisymm
        (fun y hy ↦ by_contra fun hyne ↦ hnt ⟨x, hxC, y, hy, Ne.symm hyne⟩)
        (Set.singleton_subset_iff.mpr hxC)
      rw [hCx, singleton_isCircuit] at hC
      exact M.not_isLoop x hC
    obtain ⟨f, hfC, hfne⟩ := hC_nontriv.exists_ne e
    have hf0 : σ.symm (c f) ≤ ⟨0, hm⟩ := hle_jmax f hfC
    have hif0 : σ.symm (c f) = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hf0)
    have hcf : c f = σ ⟨0, hm⟩ := by
      rw [← hif0, σ.apply_symm_apply]
    exact hfne (hinj hfC heC (hcf.trans hce.symm))
  | succ m =>
    have hm' : m < Fintype.card γ := Nat.lt_of_succ_lt hm
    have hsub : C \ {e} ⊆ M.stratPrefix c σ ⟨m, hm'⟩ := by
      intro f ⟨hfC, hfne⟩
      refine ⟨hC.subset_ground hfC, σ.symm (c f), ?_, (σ.apply_symm_apply _).symm⟩
      have hle := hle_jmax f hfC
      have hne_idx : σ.symm (c f) ≠ ⟨m + 1, hm⟩ := by
        intro heq
        have hcf : c f = c e := by
          rw [← σ.apply_symm_apply (c f), heq, hce]
        exact hfne (hinj hfC heC hcf)
      change (σ.symm (c f)).1 ≤ m
      have hle' : (σ.symm (c f)).1 ≤ m + 1 := hle
      have hne' : (σ.symm (c f)).1 ≠ m + 1 := fun hval ↦ hne_idx (Fin.ext hval)
      omega
    have he_cl : e ∈ M.closure (C \ {e}) := hC.mem_closure_sdiff_singleton_of_mem heC
    have he_flat : e ∈ M.stratPrefix c σ ⟨m, hm'⟩ := by
      rw [← (h.isFlat ⟨m, hm'⟩).closure]
      exact M.closure_subset_closure hsub he_cl
    obtain ⟨_, i, him, hci⟩ := he_flat
    have hci' : σ i = σ ⟨m + 1, hm⟩ := hci.symm.trans hce
    have hi_eq : i = ⟨m + 1, hm⟩ := σ.injective hci'
    have him' : i.1 ≤ m := him
    rw [hi_eq] at him'
    change m + 1 ≤ m at him'
    omega

/-- Any stratified coloring of a loopless matroid is circuit-achromatic. -/
theorem IsStratifiedColoring.isCircuitAchromatic {M : Matroid α} [M.Loopless] {c : α → γ}
    (h : M.IsStratifiedColoring c) : IsCircuitAchromatic M c :=
  let ⟨_, hσ⟩ := h
  hσ.isCircuitAchromatic

end Stratification

/-! ### 2. Bérczi–Schwarcz Stratification Theorem -/

section BercziSchwarcz

/-- Helper: in a unit-capacity partition matroid formed by the nonempty color classes of `(M, c)`,
every union of color classes over a color subset `A` is a flat of extended rank `A.encard`. -/
private theorem unitPartition_colorUnion_isFlat_and_eRk {α γ : Type*}
    (M : Matroid α) (c : α → γ) (pick : γ → α)
    (hpick_mem : ∀ s, pick s ∈ colorClass M c s)
    (A : Set γ) :
    let P := colorClass M c
    let hP : Pairwise (Disjoint on P) := pairwise_disjoint_colorClass M c
    let N := partitionMatroid M.E P (fun _ ↦ 1) hP
    let U := {e ∈ M.E | c e ∈ A}
    N.IsFlat U ∧ N.eRk U = A.encard := by
  intro P hP N U
  have hcov : M.E ⊆ ⋃ s, P s := ground_subset_iUnion_colorClass M c
  have hNE : N.E = M.E := partitionMatroid_ground _ _ _ _
  have hpick_inj : Function.Injective pick := by
    intro s₁ s₂ h
    have h₁ := (hpick_mem s₁).2
    have h₂ := (hpick_mem s₂).2
    rw [← h₁, ← h₂, h]
  let I : Set α := pick '' A
  have hIU : I ⊆ U := by
    rintro _ ⟨s, hsA, rfl⟩
    exact ⟨(hpick_mem s).1, (hpick_mem s).2.symm ▸ hsA⟩
  have hU_sub : U ⊆ N.E := fun _ he ↦ hNE.symm ▸ he.1
  have hIN : N.Indep I := by
    rw [partitionMatroid_indep_iff_of_subset hcov]
    refine ⟨hIU.trans (fun _ he ↦ he.1), fun s ↦ ?_⟩
    have hsub : I ∩ P s ⊆ {pick s} := by
      rintro _ ⟨⟨t, _, rfl⟩, _, hct⟩
      have hcs : c (pick t) = t := (hpick_mem t).2
      rw [hcs] at hct
      subst hct
      rfl
    exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; rfl)
  have hU_cl : U ⊆ N.closure I := by
    intro y hyU
    by_cases hyI : y ∈ I
    · exact N.subset_closure I hIN.subset_ground hyI
    · have hpyI : pick (c y) ∈ I := ⟨c y, hyU.2, rfl⟩
      have hne : y ≠ pick (c y) := fun heq ↦ hyI (heq ▸ hpyI)
      have hdep : ¬ N.Indep (insert y I) := by
        intro hind
        rw [partitionMatroid_indep_iff_of_subset hcov] at hind
        have hpair : {y, pick (c y)} ⊆ insert y I ∩ P (c y) :=
          Set.pair_subset ⟨Or.inl rfl, hyU.1, rfl⟩
            ⟨Or.inr hpyI, (hpick_mem (c y)).1, (hpick_mem (c y)).2⟩
        have hcard := (Set.encard_le_encard hpair).trans (hind.2 (c y))
        rw [Set.encard_pair hne] at hcard
        exact absurd hcard (by decide)
      exact (hIN.insert_indep_iff_of_notMem hyI).not.mp hdep |> fun h ↦ by
        by_contra hnot
        exact h ⟨hU_sub hyU, hnot⟩
  have hBasis : N.IsBasis I U := hIN.isBasis_of_subset_of_subset_closure hIU hU_cl
  have hcl_eq : N.closure U = N.closure I := by
    apply Set.Subset.antisymm
    · exact N.closure_subset_closure_of_subset_closure hU_cl
    · exact N.closure_subset_closure hIU
  refine ⟨?_, ?_⟩
  · rw [Matroid.isFlat_iff_closure_eq]
    apply Set.Subset.antisymm
    · intro x hxcl
      have hxE : x ∈ M.E := hNE ▸ N.closure_subset_ground _ hxcl
      by_contra hxU
      have hcx : c x ∉ A := fun hmem ↦ hxU ⟨hxE, hmem⟩
      have hxI : x ∉ I := fun hxI ↦ hxU (hIU hxI)
      have hins : N.Indep (insert x I) := by
        rw [partitionMatroid_indep_iff_of_subset hcov]
        refine ⟨Set.insert_subset hxE (hIU.trans fun _ h ↦ h.1), fun s ↦ ?_⟩
        by_cases hsc : s = c x
        · subst hsc
          have hsub : insert x I ∩ P (c x) ⊆ {x} := by
            rintro z ⟨hzins, _, hcz⟩
            rcases hzins with rfl | ⟨t, htA, rfl⟩
            · rfl
            · have : t = c x := (hpick_mem t).2.symm.trans hcz
              exact absurd (this ▸ htA) hcx
          exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; rfl)
        · have hsub : insert x I ∩ P s ⊆ {pick s} := by
            rintro z ⟨hzins, _, hcz⟩
            rcases hzins with rfl | ⟨t, _, rfl⟩
            · exact absurd hcz.symm hsc
            · have : t = s := (hpick_mem t).2.symm.trans hcz
              subst this
              rfl
          exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; rfl)
      have hx_not_cl : x ∉ N.closure I :=
        ((hIN.insert_indep_iff_of_notMem hxI).mp hins).2
      exact hx_not_cl (hcl_eq ▸ hxcl)
    · exact N.subset_closure U hU_sub
  · rw [hBasis.eRk_eq_encard, hpick_inj.encard_image]

/-- Restriction of a loopless matroid to a subset of its ground set is loopless. -/
private theorem loopless_restrict {α : Type*} {M : Matroid α} [M.Loopless]
    {R : Set α} (hR : R ⊆ M.E) : (M ↾ R).Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro e he hloop
  rw [restrict_ground_eq] at he
  have hne : M.IsNonloop e := M.isNonloop_of_loopless (hR he)
  have hind : (M ↾ R).Indep {e} :=
    (restrict_indep_iff).mpr ⟨hne.indep, Set.singleton_subset_iff.mpr he⟩
  exact hloop.dep.not_indep hind

/-- Contraction of a matroid by a flat is loopless. -/
private theorem loopless_contract_of_isFlat {α : Type*} {M : Matroid α}
    {F : Set α} (hF : M.IsFlat F) : (M ／ F).Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro e _ hloop
  rw [Matroid.contract_isLoop_iff_mem_closure] at hloop
  exact hloop.2 (hF.closure ▸ hloop.1)

/-- If `F` is a flat of `M` and `U` is a flat of `M ↾ F`, then `U` is a flat of `M`. -/
private theorem isFlat_of_restrict_isFlat {α : Type*} {M : Matroid α}
    {F U : Set α} (hF : M.IsFlat F) (hU : (M ↾ F).IsFlat U) : M.IsFlat U := by
  have hUF : U ⊆ F := by
    have := hU.subset_ground
    rwa [restrict_ground_eq] at this
  rw [Matroid.isFlat_iff_closure_eq]
  have hcl_sub : M.closure U ⊆ F :=
    (M.closure_subset_closure hUF).trans hF.closure.subset
  have hres : (M ↾ F).closure U = M.closure U ∩ F :=
    M.restrict_closure_eq hUF hF.subset_ground
  rw [← Set.inter_eq_left.mpr hcl_sub, ← hres, hU.closure]

/-- If `F` is a flat of `M` and `V` is a flat of `M ／ F`, then `F ∪ V` is a flat of `M`. -/
private theorem isFlat_union_of_contract_isFlat {α : Type*} {M : Matroid α}
    {F V : Set α} (hF : M.IsFlat F) (hV : (M ／ F).IsFlat V) : M.IsFlat (F ∪ V) := by
  rw [Matroid.isFlat_iff_closure_eq]
  have hF_sub : F ⊆ M.closure (F ∪ V) :=
    (M.subset_closure F hF.subset_ground).trans (M.closure_subset_closure Set.subset_union_left)
  have hcon : M.closure (F ∪ V) \ F = V := by
    rw [Set.union_comm, ← M.contract_closure_eq F V, hV.closure]
  rw [← Set.union_sdiff_cancel hF_sub, hcon]

private theorem isStratifiedColoring_of_rank_ind :
    ∀ n : ℕ, ∀ {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless]
      {γ : Type*} [Fintype γ] (c : α → γ),
      M.IsBinary → Fintype.card γ = n → M.rank = n →
      (∀ s : γ, (colorClass M c s).Nonempty) → IsCircuitAchromatic M c →
      M.IsStratifiedColoring c := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α M _ _ γ _ c hMbin hcard hrk hsurj hach
    cases n with
    | zero =>
      have hEmpty : IsEmpty γ := Fintype.card_eq_zero_iff.mp hcard
      have hEmptyFin : IsEmpty (Fin (Fintype.card γ)) := by
        rw [hcard]
        infer_instance
      refine ⟨Equiv.equivOfIsEmpty _ _, fun j ↦ (hEmptyFin.false j).elim,
        fun j ↦ (hEmptyFin.false j).elim, fun a _ _ ↦ (hEmptyFin.false a).elim⟩
    | succ m =>
      let n := m + 1
      let P := colorClass M c
      have hP : Pairwise (Disjoint on P) := pairwise_disjoint_colorClass M c
      have hcov : M.E ⊆ ⋃ s, P s := ground_subset_iUnion_colorClass M c
      let N := partitionMatroid M.E P (fun _ ↦ 1) hP
      have hN_ground : N.E = M.E := partitionMatroid_ground _ _ _ _
      have hN_unit : N.IsUnitPartitionMatroid :=
        isUnitPartitionMatroid_partitionMatroid_one M.E P hP hcov
      have : N.Loopless := hN_unit.loopless
      have hNbin : N.IsBinary := partitionMatroid_one_isBinary M.E P hP
      have hNred : N.IsReduction M := by
        refine ⟨hN_ground, fun I hIN ↦ ?_⟩
        rw [partitionMatroid_indep_iff_of_subset hcov] at hIN
        have hIinj : Set.InjOn c I := by
          intro x hx y hy hxy
          have hcard1 := hIN.2 (c x)
          have hxmem : x ∈ I ∩ P (c x) := ⟨hx, hIN.1 hx, rfl⟩
          have hymem : y ∈ I ∩ P (c x) := ⟨hy, hIN.1 hy, hxy.symm⟩
          have hsub : {x, y} ⊆ I ∩ P (c x) := Set.pair_subset hxmem hymem
          have hpair := (Set.encard_le_encard hsub).trans hcard1
          by_contra hne
          rw [Set.encard_pair hne] at hpair
          exact absurd hpair (by decide)
        exact hach.indep_of_injOn hIN.1 hIinj
      have : N.Finite := ⟨hN_ground.symm ▸ M.ground_finite⟩
      have hN_rank_le : N.rank ≤ n := by
        refine (partitionMatroid_rank_le M.E P (fun _ ↦ 1) hP).trans ?_
        simp [hcard, n]
      let pick : γ → α := fun s ↦ Classical.choose (hsurj s)
      have hpick_mem : ∀ s, pick s ∈ P s := fun s ↦ Classical.choose_spec (hsurj s)
      have hpick_inj : Function.Injective pick := by
        intro s₁ s₂ h
        have h₁ := (hpick_mem s₁).2
        have h₂ := (hpick_mem s₂).2
        rw [← h₁, ← h₂, h]
      let B : Set α := Set.range pick
      have hBN : N.Indep B := by
        rw [partitionMatroid_indep_iff_of_subset hcov]
        refine ⟨?_, fun s ↦ ?_⟩
        · rintro _ ⟨s, rfl⟩
          exact (hpick_mem s).1
        · have hsub : B ∩ P s ⊆ {pick s} := by
            rintro _ ⟨⟨t, rfl⟩, _, hct⟩
            have hcs : c (pick t) = t := (hpick_mem t).2
            rw [hcs] at hct
            subst hct
            rfl
          exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; rfl)
      have hB_card : B.ncard = n := by
        have h1 : B.ncard = (pick '' Set.univ).ncard := by rw [Set.image_univ]
        rw [h1, Set.ncard_image_of_injective _ hpick_inj, Set.ncard_univ,
          Nat.card_eq_fintype_card, hcard]
      have hN_rank_ge : n ≤ N.rank := by
        rw [← hB_card, ← hBN.rk_eq_ncard]
        exact N.rk_le_rank B
      have hN_rank_eq : N.rank = n := le_antisymm hN_rank_le hN_rank_ge
      have hN_rpr : N.IsRankPreservingReduction M := by
        rw [isRankPreservingReduction_iff_rank_eq]
        exact ⟨hNred, hN_rank_eq.trans hrk.symm⟩
      by_cases hNM : N = M
      · let σ : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
        let A : Fin (Fintype.card γ) → Set γ :=
          fun j ↦ σ '' {i : Fin (Fintype.card γ) | i ≤ j}
        have hpref_eq : ∀ j, N.stratPrefix c σ j = {e ∈ M.E | c e ∈ A j} := by
          intro j
          ext e
          simp only [mem_stratPrefix_iff, hN_ground, Set.mem_ofPred_eq, A, Set.mem_image]
          constructor
          · rintro ⟨heE, i, hij, hce⟩
            exact ⟨heE, i, hij, hce.symm⟩
          · rintro ⟨heE, i, hij, hce⟩
            exact ⟨heE, i, hij, hce.symm⟩
        have hflat_rk : ∀ j, N.IsFlat (N.stratPrefix c σ j) ∧
            N.eRk (N.stratPrefix c σ j) = (A j).encard := by
          intro j
          rw [hpref_eq j]
          exact unitPartition_colorUnion_isFlat_and_eRk M c pick hpick_mem (A j)
        refine ⟨σ, ?_, ?_, ?_⟩
        · intro j
          rw [← hNM]
          exact (hflat_rk j).1
        · intro j
          rw [← hNM, (hflat_rk j).2]
          have hneA : (A j).Nonempty := ⟨σ j, Set.mem_image_of_mem σ (show j ≤ j from le_rfl)⟩
          exact Set.one_le_encard_iff_nonempty.mpr hneA
        · intro a b hab
          dsimp only
          rw [← hNM, (hflat_rk a).2, (hflat_rk b).2]
          have hss : A a ⊂ A b := by
            refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · rintro _ ⟨i, hi, rfl⟩
              exact ⟨i, hi.trans hab.le, rfl⟩
            · intro heq
              have hb : σ b ∈ A a :=
                heq ▸ Set.mem_image_of_mem σ (show b ≤ b from le_rfl)
              obtain ⟨i, hia, hib⟩ := hb
              have : i = b := σ.injective hib
              exact absurd (this ▸ hia) (not_le_of_gt hab)
          exact (Set.toFinite (A a)).encard_lt_encard hss
      · obtain ⟨F, hF, hFne, hFss, hFsum⟩ :=
          hMbin.exists_proper_isFlat_isRankPreservingReduction hNbin hN_rpr hNM
        obtain ⟨_, hrF, hrC⟩ :=
          (isRankPreservingReduction_disjointSum_restrict_contract_iff hF.subset_ground).mp hFsum.1
        have : (M ↾ F).Finite :=
          ⟨by rw [restrict_ground_eq]; exact M.ground_finite.subset hF.subset_ground⟩
        have : (M ／ F).Finite :=
          ⟨by rw [contract_ground]; exact M.ground_finite.subset Set.sdiff_subset⟩
        have : (M ↾ F).Loopless := loopless_restrict hF.subset_ground
        have : (M ／ F).Loopless := loopless_contract_of_isFlat hF
        have hF_bin : (M ↾ F).IsBinary :=
          isBinary_iff.mpr ((isBinary_iff.mp hMbin).restrict hF.subset_ground)
        have hC_bin : (M ／ F).IsBinary :=
          isBinary_iff.mpr ((isBinary_iff.mp hMbin).contract F)
        have hFrk_eq : (M ↾ F).rank = M.rk F := by
          rw [← (M ↾ F).rk_ground, restrict_ground_eq, M.restrict_rk_eq Subset.rfl]
        have hsum_rk : (M ↾ F).rank + (M ／ F).rank = n := by
          rw [hFrk_eq, ← (M ／ F).rk_ground, contract_ground, add_comm,
            M.contract_rk_add_rk_eq F (M.E \ F), Set.sdiff_union_of_subset hF.subset_ground,
            M.rk_ground, hrk]
        let S₁ : Finset γ := Finset.univ.filter fun s ↦ (P s ∩ F).Nonempty
        let S₂ : Finset γ := Finset.univ.filter fun s ↦ (P s ∩ (M.E \ F)).Nonempty
        have hS₁_le : S₁.card ≤ (M ↾ F).rank := by
          let pick₁ : {s : γ // s ∈ S₁} → α := fun s ↦
            Classical.choose (Finset.mem_filter.mp s.2).2
          have hpick₁_mem : ∀ s : {s : γ // s ∈ S₁}, pick₁ s ∈ P s.1 ∩ F :=
            fun s ↦ Classical.choose_spec (Finset.mem_filter.mp s.2).2
          have hpick₁_inj : Function.Injective pick₁ := by
            intro a b hab
            apply Subtype.ext
            have ha := (hpick₁_mem a).1.2
            have hb := (hpick₁_mem b).1.2
            rw [← ha, ← hb, hab]
          let I₁ : Set α := Set.range pick₁
          have hI₁_sub : I₁ ⊆ F := by
            rintro _ ⟨s, rfl⟩
            exact (hpick₁_mem s).2
          have hI₁_indN : N.Indep I₁ := by
            rw [partitionMatroid_indep_iff_of_subset hcov]
            refine ⟨hI₁_sub.trans hF.subset_ground, fun s ↦ ?_⟩
            by_cases hs : s ∈ S₁
            · have hsub : I₁ ∩ P s ⊆ {pick₁ ⟨s, hs⟩} := by
                rintro _ ⟨⟨t, rfl⟩, _, hct⟩
                have ht : t.1 = s := (hpick₁_mem t).1.2.symm.trans hct
                have hteq : t = ⟨s, hs⟩ := Subtype.ext ht
                rw [hteq]
                rfl
              exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; rfl)
            · have hemp : I₁ ∩ P s = ∅ := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
                rintro ⟨t, rfl⟩ hxP
                have : t.1 = s := (hpick₁_mem t).1.2.symm.trans hxP.2
                exact hs (this ▸ t.2)
              rw [hemp, Set.encard_empty]
              exact bot_le
          have hI₁_indMF : (M ↾ F).Indep I₁ :=
            hrF.indep (restrict_indep_iff.mpr ⟨hI₁_indN, hI₁_sub⟩)
          have hI₁_card : I₁.ncard = S₁.card := by
            have h1 : I₁.ncard = (pick₁ '' Set.univ).ncard := by rw [Set.image_univ]
            rw [h1, Set.ncard_image_of_injective _ hpick₁_inj, Set.ncard_univ,
              Nat.card_eq_fintype_card, Fintype.card_coe]
          rw [← hI₁_card, ← hI₁_indMF.rk_eq_ncard]
          exact (M ↾ F).rk_le_rank I₁
        have hS₂_le : S₂.card ≤ (M ／ F).rank := by
          let pick₂ : {s : γ // s ∈ S₂} → α := fun s ↦
            Classical.choose (Finset.mem_filter.mp s.2).2
          have hpick₂_mem : ∀ s : {s : γ // s ∈ S₂}, pick₂ s ∈ P s.1 ∩ (M.E \ F) :=
            fun s ↦ Classical.choose_spec (Finset.mem_filter.mp s.2).2
          have hpick₂_inj : Function.Injective pick₂ := by
            intro a b hab
            apply Subtype.ext
            have ha := (hpick₂_mem a).1.2
            have hb := (hpick₂_mem b).1.2
            rw [← ha, ← hb, hab]
          let I₂ : Set α := Set.range pick₂
          have hI₂_sub : I₂ ⊆ M.E \ F := by
            rintro _ ⟨s, rfl⟩
            exact (hpick₂_mem s).2
          have hI₂_indN : N.Indep I₂ := by
            rw [partitionMatroid_indep_iff_of_subset hcov]
            refine ⟨hI₂_sub.trans Set.sdiff_subset, fun s ↦ ?_⟩
            by_cases hs : s ∈ S₂
            · have hsub : I₂ ∩ P s ⊆ {pick₂ ⟨s, hs⟩} := by
                rintro _ ⟨⟨t, rfl⟩, _, hct⟩
                have ht : t.1 = s := (hpick₂_mem t).1.2.symm.trans hct
                have hteq : t = ⟨s, hs⟩ := Subtype.ext ht
                rw [hteq]
                rfl
              exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; rfl)
            · have hemp : I₂ ∩ P s = ∅ := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
                rintro ⟨t, rfl⟩ hxP
                have : t.1 = s := (hpick₂_mem t).1.2.symm.trans hxP.2
                exact hs (this ▸ t.2)
              rw [hemp, Set.encard_empty]
              exact bot_le
          have hI₂_indMC : (M ／ F).Indep I₂ :=
            hrC.indep (restrict_indep_iff.mpr ⟨hI₂_indN, hI₂_sub⟩)
          have hI₂_card : I₂.ncard = S₂.card := by
            have h1 : I₂.ncard = (pick₂ '' Set.univ).ncard := by rw [Set.image_univ]
            rw [h1, Set.ncard_image_of_injective _ hpick₂_inj, Set.ncard_univ,
              Nat.card_eq_fintype_card, Fintype.card_coe]
          rw [← hI₂_card, ← hI₂_indMC.rk_eq_ncard]
          exact (M ／ F).rk_le_rank I₂
        have hunion_univ : S₁ ∪ S₂ = Finset.univ := by
          ext s
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            S₁, S₂]
          obtain ⟨e, heP⟩ := hsurj s
          by_cases heF : e ∈ F
          · exact Or.inl ⟨e, heP, heF⟩
          · exact Or.inr ⟨e, heP, heP.1, heF⟩
        have hcard_union := Finset.card_union_add_card_inter S₁ S₂
        rw [hunion_univ, Finset.card_univ, hcard] at hcard_union
        have hdisj_card : (S₁ ∩ S₂).card = 0 := by omega
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp hdisj_card)
        have hS₁_eq : S₁.card = (M ↾ F).rank := by omega
        have hS₂_eq : S₂.card = (M ／ F).rank := by omega
        have hFrk_pos : 0 < (M ↾ F).rank := by
          obtain ⟨e, heF⟩ := hFne
          have hind : (M ↾ F).Indep {e} :=
            restrict_indep_iff.mpr ⟨(M.isNonloop_of_loopless (hF.subset_ground heF)).indep,
              Set.singleton_subset_iff.mpr heF⟩
          have hle : ({e} : Set α).ncard ≤ (M ↾ F).rank := by
            rw [← hind.rk_eq_ncard]
            exact (M ↾ F).rk_le_rank {e}
          rw [Set.ncard_singleton] at hle
          omega
        have hCrk_pos : 0 < (M ／ F).rank := by
          obtain ⟨e, heE, heF⟩ := Set.exists_of_ssubset hFss
          have heCE : e ∈ (M ／ F).E := ⟨heE, heF⟩
          have hnl : (M ／ F).IsNonloop e := (M ／ F).isNonloop_of_loopless heCE
          have hle : ({e} : Set α).ncard ≤ (M ／ F).rank := by
            rw [← hnl.indep.rk_eq_ncard]
            exact (M ／ F).rk_le_rank {e}
          rw [Set.ncard_singleton] at hle
          omega
        have hFrk_lt : (M ↾ F).rank < n := by omega
        have hCrk_lt : (M ／ F).rank < n := by omega
        obtain ⟨s₁₀, hs₁₀⟩ := Finset.card_pos.mp (hS₁_eq ▸ hFrk_pos)
        obtain ⟨s₂₀, hs₂₀⟩ := Finset.card_pos.mp (hS₂_eq ▸ hCrk_pos)
        let c₁ : α → {s : γ // s ∈ S₁} := fun e ↦
          if h : c e ∈ S₁ then ⟨c e, h⟩ else ⟨s₁₀, hs₁₀⟩
        let c₂ : α → {s : γ // s ∈ S₂} := fun e ↦
          if h : c e ∈ S₂ then ⟨c e, h⟩ else ⟨s₂₀, hs₂₀⟩
        have hc₁_mem : ∀ e ∈ F, c e ∈ S₁ := fun e heF ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ⟨hF.subset_ground heF, rfl⟩, heF⟩
        have hc₂_mem : ∀ e ∈ M.E \ F, c e ∈ S₂ := fun e he ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ⟨he.1, rfl⟩, he⟩
        have hc₁_val : ∀ e ∈ F, (c₁ e).1 = c e := fun e heF ↦ by
          dsimp only [c₁]
          split_ifs with h
          · rfl
          · exact absurd (hc₁_mem e heF) h
        have hc₂_val : ∀ e ∈ M.E \ F, (c₂ e).1 = c e := fun e he ↦ by
          dsimp only [c₂]
          split_ifs with h
          · rfl
          · exact absurd (hc₂_mem e he) h
        have hsurj₁ : ∀ s : {s : γ // s ∈ S₁}, (colorClass (M ↾ F) c₁ s).Nonempty := by
          intro ⟨s, hs⟩
          obtain ⟨e, ⟨heE, hce⟩, heF⟩ := (Finset.mem_filter.mp hs).2
          refine ⟨e, ?_, ?_⟩
          · rwa [restrict_ground_eq]
          · apply Subtype.ext
            rw [hc₁_val e heF, hce]
        have hsurj₂ : ∀ s : {s : γ // s ∈ S₂}, (colorClass (M ／ F) c₂ s).Nonempty := by
          intro ⟨s, hs⟩
          obtain ⟨e, ⟨heE, hce⟩, heMF⟩ := (Finset.mem_filter.mp hs).2
          refine ⟨e, ?_, ?_⟩
          · rwa [contract_ground]
          · apply Subtype.ext
            rw [hc₂_val e heMF, hce]
        have hach₁ : IsCircuitAchromatic (M ↾ F) c₁ := by
          have hres_ach : IsCircuitAchromatic (M ↾ F) c :=
            hach.of_isRestriction (M.restrict_isRestriction F hF.subset_ground)
          rw [isCircuitAchromatic_iff] at hres_ach ⊢
          intro C hC hinj
          apply hres_ach C hC
          intro x hx y hy hxy
          have hxF : x ∈ F := by have := hC.subset_ground hx; rwa [restrict_ground_eq] at this
          have hyF : y ∈ F := by have := hC.subset_ground hy; rwa [restrict_ground_eq] at this
          apply hinj hx hy
          apply Subtype.ext
          rw [hc₁_val x hxF, hc₁_val y hyF, hxy]
        have hach₂ : IsCircuitAchromatic (M ／ F) c₂ := by
          rw [isCircuitAchromatic_iff]
          intro C hC hinj
          have hC_sub : C ⊆ M.E \ F := by
            have := hC.subset_ground
            rwa [contract_ground] at this
          have hC_inj : Set.InjOn c C := by
            intro x hx y hy hxy
            apply hinj hx hy
            apply Subtype.ext
            rw [hc₂_val x (hC_sub hx), hc₂_val y (hC_sub hy), hxy]
          have hC_indN : N.Indep C := by
            rw [partitionMatroid_indep_iff_of_subset hcov]
            refine ⟨hC_sub.trans Set.sdiff_subset, fun s ↦ ?_⟩
            by_cases hne : (C ∩ P s).Nonempty
            · obtain ⟨x, hxC, hxP⟩ := hne
              have hsub : C ∩ P s ⊆ {x} := by
                rintro y ⟨hyC, hyP⟩
                exact hC_inj hyC hxC (hyP.2.trans hxP.2.symm)
              exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; rfl)
            · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.encard_empty]
              exact bot_le
          have hC_indMC : (M ／ F).Indep C :=
            hrC.indep (restrict_indep_iff.mpr ⟨hC_indN, hC_sub⟩)
          exact hC.dep.not_indep hC_indMC
        obtain ⟨σ₁, hσ₁⟩ := ih (M ↾ F).rank hFrk_lt (M ↾ F) c₁ hF_bin
          (by rw [Fintype.card_coe, hS₁_eq]) rfl hsurj₁ hach₁
        obtain ⟨σ₂, hσ₂⟩ := ih (M ／ F).rank hCrk_lt (M ／ F) c₂ hC_bin
          (by rw [Fintype.card_coe, hS₂_eq]) rfl hsurj₂ hach₂
        let k₁ := Fintype.card {s : γ // s ∈ S₁}
        let k₂ := Fintype.card {s : γ // s ∈ S₂}
        have hk₁ : k₁ = (M ↾ F).rank := by dsimp only [k₁]; rw [Fintype.card_coe, hS₁_eq]
        have hk₂ : k₂ = (M ／ F).rank := by dsimp only [k₂]; rw [Fintype.card_coe, hS₂_eq]
        have hk_sum : k₁ + k₂ = Fintype.card γ := by omega
        let eSum : {s : γ // s ∈ S₁} ⊕ {s : γ // s ∈ S₂} ≃ γ :=
          { toFun := Sum.elim Subtype.val Subtype.val
            invFun := fun s ↦ if h : s ∈ S₁ then Sum.inl ⟨s, h⟩ else
              Sum.inr ⟨s, by
                have hmem : s ∈ S₁ ∪ S₂ := hunion_univ ▸ Finset.mem_univ s
                exact (Finset.mem_union.mp hmem).resolve_left h⟩
            left_inv := by
              rintro (⟨s, hs⟩ | ⟨s, hs⟩)
              · simp [hs]
              · have hnot : s ∉ S₁ := fun h1 ↦
                  Finset.disjoint_left.mp hdisj h1 hs
                simp [hnot]
            right_inv := by
              intro s
              by_cases h : s ∈ S₁ <;> simp [h] }
        let σ : Fin (Fintype.card γ) ≃ γ :=
          (finCongr hk_sum.symm).trans
            (finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans eSum))
        have hσ_lt : ∀ (j : Fin (Fintype.card γ)) (hj : j.1 < k₁),
            σ j = (σ₁ ⟨j.1, hj⟩).1 := by
          intro j hj
          have hfin : (⟨j.1, by omega⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ ⟨j.1, hj⟩ := Fin.ext rfl
          change eSum (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm ⟨j.1, by omega⟩)) = _
          rw [hfin, finSumFinEquiv_symm_apply_castAdd]
          rfl
        have hσ_ge : ∀ (j : Fin (Fintype.card γ)) (hj : k₁ ≤ j.1),
            σ j = (σ₂ ⟨j.1 - k₁, by omega⟩).1 := by
          intro j hj
          have hfin : (⟨j.1, by omega⟩ : Fin (k₁ + k₂)) =
              Fin.natAdd k₁ ⟨j.1 - k₁, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
          change eSum (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm ⟨j.1, by omega⟩)) = _
          rw [hfin, finSumFinEquiv_symm_apply_natAdd]
          rfl
        have hpref_flat_rk : ∀ j : Fin (Fintype.card γ),
            M.IsFlat (M.stratPrefix c σ j) ∧ M.rk (M.stratPrefix c σ j) = j.1 + 1 := by
          intro j
          by_cases hj : j.1 < k₁
          · let j₁ : Fin k₁ := ⟨j.1, hj⟩
            have hpref_eq : M.stratPrefix c σ j = (M ↾ F).stratPrefix c₁ σ₁ j₁ := by
              ext e
              simp only [mem_stratPrefix_iff, restrict_ground_eq]
              constructor
              · rintro ⟨heE, i, hij, hce⟩
                have hi1 : i.1 < k₁ := lt_of_le_of_lt hij hj
                have hσi : σ i = (σ₁ ⟨i.1, hi1⟩).1 := hσ_lt i hi1
                have hceS₁ : c e ∈ S₁ := by rw [hce, hσi]; exact (σ₁ ⟨i.1, hi1⟩).2
                have heF : e ∈ F := by
                  by_contra hnotF
                  have hceS₂ : c e ∈ S₂ := hc₂_mem e ⟨heE, hnotF⟩
                  exact Finset.disjoint_left.mp hdisj hceS₁ hceS₂
                refine ⟨heF, ⟨i.1, hi1⟩, hij, ?_⟩
                apply Subtype.ext
                rw [hc₁_val e heF, hce, hσi]
              · rintro ⟨heF, i₁, hi₁j, hce₁⟩
                have hi1 : i₁.1 < Fintype.card γ := by omega
                refine ⟨hF.subset_ground heF, ⟨i₁.1, hi1⟩, hi₁j, ?_⟩
                rw [hσ_lt ⟨i₁.1, hi1⟩ i₁.isLt, ← hc₁_val e heF, hce₁]
            rw [hpref_eq]
            refine ⟨isFlat_of_restrict_isFlat hF (hσ₁.isFlat j₁), ?_⟩
            have hsubF : (M ↾ F).stratPrefix c₁ σ₁ j₁ ⊆ F := by
              have := stratPrefix_subset_ground (M ↾ F) c₁ σ₁ j₁
              rwa [restrict_ground_eq] at this
            rw [← M.restrict_rk_eq hsubF]
            exact hσ₁.rk_stratPrefix_eq hk₁ j₁
          · have hjge : k₁ ≤ j.1 := not_lt.mp hj
            let j₂ : Fin k₂ := ⟨j.1 - k₁, by omega⟩
            have hpref_eq : M.stratPrefix c σ j = F ∪ (M ／ F).stratPrefix c₂ σ₂ j₂ := by
              ext e
              simp only [mem_stratPrefix_iff, Set.mem_union, contract_ground]
              constructor
              · rintro ⟨heE, i, hij, hce⟩
                by_cases heF : e ∈ F
                · exact Or.inl heF
                · right
                  have hceS₂ : c e ∈ S₂ := hc₂_mem e ⟨heE, heF⟩
                  have hige : k₁ ≤ i.1 := by
                    by_contra hilt
                    have hi1 : i.1 < k₁ := not_le.mp hilt
                    have hceS₁ : c e ∈ S₁ := by
                      rw [hce, hσ_lt i hi1]
                      exact (σ₁ ⟨i.1, hi1⟩).2
                    exact Finset.disjoint_left.mp hdisj hceS₁ hceS₂
                  have hσi : σ i = (σ₂ ⟨i.1 - k₁, by omega⟩).1 := hσ_ge i hige
                  refine ⟨⟨heE, heF⟩, ⟨i.1 - k₁, by omega⟩, ?_, ?_⟩
                  · change i.1 - k₁ ≤ j.1 - k₁
                    have hij' : i.1 ≤ j.1 := hij
                    omega
                  · apply Subtype.ext
                    rw [hc₂_val e ⟨heE, heF⟩, hce, hσi]
              · rintro (heF | ⟨⟨heE, heF⟩, i₂, hi₂j, hce₂⟩)
                · let i₁ : Fin k₁ := σ₁.symm ⟨c e, hc₁_mem e heF⟩
                  have hi1 : i₁.1 < Fintype.card γ := by omega
                  refine ⟨hF.subset_ground heF, ⟨i₁.1, hi1⟩, ?_, ?_⟩
                  · change i₁.1 ≤ j.1
                    have := i₁.isLt
                    omega
                  · rw [hσ_lt ⟨i₁.1, hi1⟩ i₁.isLt]
                    have := σ₁.apply_symm_apply ⟨c e, hc₁_mem e heF⟩
                    exact (congrArg Subtype.val this).symm
                · have hi : k₁ + i₂.1 < Fintype.card γ := by omega
                  refine ⟨heE, ⟨k₁ + i₂.1, hi⟩, ?_, ?_⟩
                  · change k₁ + i₂.1 ≤ j.1
                    have hi₂' : i₂.1 ≤ j.1 - k₁ := hi₂j
                    omega
                  · rw [hσ_ge ⟨k₁ + i₂.1, hi⟩ (Nat.le_add_right k₁ i₂.1)]
                    have hidx : (⟨k₁ + i₂.1 - k₁, by omega⟩ : Fin k₂) = i₂ :=
                      Fin.ext (Nat.add_sub_cancel_left k₁ i₂.1)
                    rw [hidx, ← hc₂_val e ⟨heE, heF⟩, hce₂]
            rw [hpref_eq]
            refine ⟨isFlat_union_of_contract_isFlat hF (hσ₂.isFlat j₂), ?_⟩
            have hadd := M.contract_rk_add_rk_eq F ((M ／ F).stratPrefix c₂ σ₂ j₂)
            rw [Set.union_comm] at hadd
            have hrk2 := hσ₂.rk_stratPrefix_eq hk₂ j₂
            rw [← hadd, hrk2, ← hFrk_eq, ← hk₁]
            dsimp only [j₂]
            omega
        refine ⟨σ, fun j ↦ (hpref_flat_rk j).1, ?_, ?_⟩
        · intro j
          rw [← M.cast_rk_eq (M.isRkFinite_set _), (hpref_flat_rk j).2]
          exact_mod_cast Nat.succ_pos j.1
        · intro a b hab
          dsimp only
          rw [← M.cast_rk_eq (M.isRkFinite_set _), ← M.cast_rk_eq (M.isRkFinite_set _),
            (hpref_flat_rk a).2, (hpref_flat_rk b).2]
          exact Nat.cast_lt.mpr (Nat.succ_lt_succ hab)

/-- Bérczi–Schwarcz theorem (forward direction): every surjective circuit-achromatic coloring of a
finite binary matroid with palette size equal to `M.rank` is stratified. -/
theorem IsBinary.isStratifiedColoring_of_isCircuitAchromatic {α γ : Type*} {M : Matroid α}
    [M.Finite] [Fintype γ] {c : α → γ} (hM : M.IsBinary) (hcard : Fintype.card γ = M.rank)
    (hsurj : ∀ s : γ, (colorClass M c s).Nonempty) (hach : IsCircuitAchromatic M c) :
    M.IsStratifiedColoring c := by
  have : M.Loopless := hach.loopless
  exact isStratifiedColoring_of_rank_ind M.rank M c hM hcard rfl hsurj hach

/-- Bérczi–Schwarcz theorem for loopless finite binary matroids: a surjective `M.rank`-coloring is
circuit-achromatic if and only if it is stratified. -/
theorem IsBinary.isCircuitAchromatic_iff_isStratifiedColoring {α γ : Type*} {M : Matroid α}
    [M.Finite] [M.Loopless] [Fintype γ] {c : α → γ} (hM : M.IsBinary)
    (hcard : Fintype.card γ = M.rank) (hsurj : ∀ s : γ, (colorClass M c s).Nonempty) :
    IsCircuitAchromatic M c ↔ M.IsStratifiedColoring c :=
  ⟨hM.isStratifiedColoring_of_isCircuitAchromatic hcard hsurj,
    IsStratifiedColoring.isCircuitAchromatic⟩

/-- Bérczi–Schwarcz theorem without assuming looplessness: a surjective `M.rank`-coloring of a
finite binary matroid is circuit-achromatic if and only if `M` is loopless and `c` is
stratified. -/
theorem IsBinary.isCircuitAchromatic_iff_loopless_and_isStratifiedColoring {α γ : Type*}
    {M : Matroid α} [M.Finite] [Fintype γ] {c : α → γ} (hM : M.IsBinary)
    (hcard : Fintype.card γ = M.rank) (hsurj : ∀ s : γ, (colorClass M c s).Nonempty) :
    IsCircuitAchromatic M c ↔ M.Loopless ∧ M.IsStratifiedColoring c := by
  refine ⟨fun hach ↦ ⟨hach.loopless,
    hM.isStratifiedColoring_of_isCircuitAchromatic hcard hsurj hach⟩, ?_⟩
  rintro ⟨hloop, hstrat⟩
  have : M.Loopless := hloop
  exact hstrat.isCircuitAchromatic

end BercziSchwarcz

/-! ### 3. Parallel-Class, Cocircuit, and Simple Rainbow-Circuit Corollaries -/

section Corollaries

/-- In a circuit-achromatic surjective `M.rank`-coloring of a positive-rank finite binary matroid,
some color class is a parallel class of `M`. -/
theorem IsBinary.exists_colorClass_eq_parallelClass_of_isCircuitAchromatic {α γ : Type*}
    {M : Matroid α} [M.Finite] [Fintype γ] {c : α → γ} (hM : M.IsBinary)
    (hrk : 1 ≤ M.rank) (hcard : Fintype.card γ = M.rank)
    (hsurj : ∀ s : γ, (colorClass M c s).Nonempty) (hach : IsCircuitAchromatic M c) :
    ∃ s : γ, ∃ e ∈ M.E, colorClass M c s = M.parallelClass e := by
  have : M.Loopless := hach.loopless
  obtain ⟨σ, hσ⟩ := hM.isStratifiedColoring_of_isCircuitAchromatic hcard hsurj hach
  have hpos : 0 < Fintype.card γ := hcard ▸ hrk
  let s := σ ⟨0, hpos⟩
  have hS₀_eq : M.stratPrefix c σ ⟨0, hpos⟩ = colorClass M c s :=
    stratPrefix_zero_eq_colorClass M c σ hpos
  have hS₀_flat : M.IsFlat (colorClass M c s) := hS₀_eq ▸ hσ.isFlat ⟨0, hpos⟩
  have hS₀_rk : M.rk (colorClass M c s) = 1 := hS₀_eq ▸ hσ.rk_stratPrefix_eq hcard ⟨0, hpos⟩
  obtain ⟨e, heS₀⟩ := hsurj s
  refine ⟨s, e, heS₀.1, ?_⟩
  have he_rk : M.rk {e} = 1 := by
    have := M.eRk_singleton_eq heS₀.1
    rw [← M.cast_rk_eq (M.isRkFinite_set _)] at this
    exact Nat.cast_injective this
  ext f
  rw [Matroid.mem_parallelClass_iff]
  constructor
  · intro hfS₀
    have hf_rk : M.rk {f} = 1 := by
      have := M.eRk_singleton_eq hfS₀.1
      rw [← M.cast_rk_eq (M.isRkFinite_set _)] at this
      exact Nat.cast_injective this
    have hef_le : M.rk {e, f} ≤ 1 := by
      rw [← hS₀_rk]
      exact M.rk_mono (Set.pair_subset heS₀ hfS₀)
    have hef_ge : 1 ≤ M.rk {e, f} := by
      rw [← he_rk]
      exact M.rk_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))
    exact Matroid.parallel_iff_rk.mpr ⟨he_rk, hf_rk, le_antisymm hef_le hef_ge⟩
  · intro hpar
    have hf_cl : f ∈ M.closure {e} := (Matroid.parallel_iff_mem_closure.mp hpar).2.2
    rw [← hS₀_flat.closure]
    exact M.closure_subset_closure (Set.singleton_subset_iff.mpr heS₀) hf_cl

/-- In a circuit-achromatic surjective `M.rank`-coloring of a positive-rank finite binary matroid,
some color class is a cocircuit of `M`. -/
theorem IsBinary.exists_colorClass_isCocircuit_of_isCircuitAchromatic {α γ : Type*}
    {M : Matroid α} [M.Finite] [Fintype γ] {c : α → γ} (hM : M.IsBinary)
    (hrk : 1 ≤ M.rank) (hcard : Fintype.card γ = M.rank)
    (hsurj : ∀ s : γ, (colorClass M c s).Nonempty) (hach : IsCircuitAchromatic M c) :
    ∃ s : γ, M.IsCocircuit (colorClass M c s) := by
  have : M.Loopless := hach.loopless
  obtain ⟨σ, hσ⟩ := hM.isStratifiedColoring_of_isCircuitAchromatic hcard hsurj hach
  let k := Fintype.card γ
  have hk_pos : 0 < k := by dsimp only [k]; omega
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
  let s := σ last
  refine ⟨s, ?_⟩
  let H : Set α := M.E \ colorClass M c s
  have hH_hyp : M.IsHyperplane H := by
    rw [Matroid.isHyperplane_iff_rk_add_one_eq_rank]
    by_cases hk1 : k = 1
    · have hH_empty : H = ∅ := by
        ext e
        simp only [H, Set.mem_sdiff, mem_colorClass_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨heE, hnot⟩
        apply hnot
        refine ⟨heE, ?_⟩
        have hidx : σ.symm (c e) = last := Fin.ext (by have := (σ.symm (c e)).isLt; omega)
        rw [← σ.apply_symm_apply (c e), hidx]
      rw [hH_empty, M.rk_empty, zero_add]
      refine ⟨?_, by omega⟩
      rw [Matroid.isFlat_iff_closure_eq, M.closure_empty]
      exact M.loops_eq_empty
    · have hk2 : 2 ≤ k := by omega
      let prev : Fin k := ⟨k - 2, by omega⟩
      have hH_eq : H = M.stratPrefix c σ prev := by
        ext e
        simp only [H, Set.mem_sdiff, mem_colorClass_iff, mem_stratPrefix_iff]
        constructor
        · rintro ⟨heE, hne⟩
          have hne_c : c e ≠ s := fun hce ↦ hne ⟨heE, hce⟩
          have hne_idx : σ.symm (c e) ≠ last := fun heq ↦
            hne_c ((σ.apply_symm_apply (c e)).symm.trans (congrArg σ heq))
          refine ⟨heE, σ.symm (c e), ?_, (σ.apply_symm_apply _).symm⟩
          change (σ.symm (c e)).1 ≤ k - 2
          have hlt := (σ.symm (c e)).isLt
          have hne' : (σ.symm (c e)).1 ≠ k - 1 := fun hval ↦ hne_idx (Fin.ext hval)
          omega
        · rintro ⟨heE, i, hiprev, hce⟩
          refine ⟨heE, fun ⟨_, hcs⟩ ↦ ?_⟩
          have hi_eq : i = last := σ.injective (hce.symm.trans hcs)
          have hi_le : i.1 ≤ k - 2 := hiprev
          rw [hi_eq] at hi_le
          dsimp only [last] at hi_le
          omega
      rw [hH_eq]
      refine ⟨hσ.isFlat prev, ?_⟩
      rw [hσ.rk_stratPrefix_eq hcard prev]
      dsimp only [prev]
      omega
  have hcoc := (Matroid.isHyperplane_iff_compl_isCocircuit.mp hH_hyp).1
  have hcompl : M.E \ H = colorClass M c s :=
    Set.sdiff_sdiff_cancel_left (colorClass_subset_ground M c s)
  rwa [hcompl] at hcoc

/-- If a positive-rank finite simple binary matroid has a surjective `M.rank`-coloring with no
color-singular elements, then it contains a rainbow circuit. -/
theorem IsBinary.hasRainbowCircuit_of_not_isColorSingular {α γ : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] [Fintype γ] {c : α → γ} (hM : M.IsBinary)
    (hrk : 1 ≤ M.rank) (hcard : Fintype.card γ = M.rank)
    (hsurj : ∀ s : γ, (colorClass M c s).Nonempty)
    (hns : ∀ e, ¬ IsColorSingular M c e) :
    HasRainbowCircuit M c := by
  by_contra hach
  have hach' : IsCircuitAchromatic M c := isCircuitAchromatic_iff.mpr
    fun C hC hinj ↦ hach (hasRainbowCircuit_iff.mpr ⟨C, isRainbowCircuit_iff.mpr ⟨hC, hinj⟩⟩)
  obtain ⟨s, e, heE, hpar⟩ :=
    hM.exists_colorClass_eq_parallelClass_of_isCircuitAchromatic hrk hcard hsurj hach'
  rw [Matroid.parallelClass_eq_singleton_of_simple heE] at hpar
  have hce : c e = s := by
    have he_mem : e ∈ colorClass M c s := hpar.symm ▸ Set.mem_singleton e
    exact he_mem.2
  have hsing : IsColorSingular M c e := by
    rw [isColorSingular_iff]
    refine ⟨heE, fun f hfE hcf ↦ ?_⟩
    have hf_mem : f ∈ colorClass M c s := ⟨hfE, hcf.trans hce⟩
    rw [hpar] at hf_mem
    exact Set.mem_singleton_iff.mp hf_mem
  exact hns e hsing

/-- If a positive-rank finite simple binary matroid has a `k`-uniform `M.rank`-coloring with
`2 ≤ k`, then it contains a rainbow circuit. -/
theorem IsBinary.hasRainbowCircuit_of_isColorUniform {α γ : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] [Fintype γ] {c : α → γ} {k : ℕ} (hM : M.IsBinary)
    (hrk : 1 ≤ M.rank) (hcard : Fintype.card γ = M.rank) (hk : 2 ≤ k)
    (huni : IsColorUniform M c k) :
    HasRainbowCircuit M c := by
  have hsurj : ∀ s : γ, (colorClass M c s).Nonempty := by
    intro s
    have hcard_s : (colorClass M c s).encard = k := isColorUniform_iff.mp huni s
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.encard_empty] at hcard_s
    have hk0 : (0 : ℕ∞) = (k : ℕ∞) := hcard_s
    have hk0' : 0 = k := Nat.cast_injective hk0
    omega
  exact hM.hasRainbowCircuit_of_not_isColorSingular hrk hcard hsurj
    (huni.not_isColorSingular hk)

/-- Deletion of a subset from a simple matroid is simple. -/
private theorem simple_delete {α : Type*} {M : Matroid α} [M.Simple] (D : Set α) :
    (M ＼ D).Simple := by
  refine ⟨fun I hIE hIcard ↦ ?_⟩
  rw [delete_ground] at hIE
  rw [delete_indep_iff]
  exact ⟨M.indep_of_encard_le_two (hIE.trans Set.sdiff_subset) hIcard,
    Set.disjoint_of_subset_left hIE disjoint_sdiff_left⟩

/-- In a circuit-achromatic `2`-bounded coloring of a finite simple binary matroid of rank at
least `2` with `|M.E| + 1 = 2 * M.rank`, the unique color-singular element is not a coloop. -/
theorem IsBinary.not_isColoop_isColorSingular {α γ : Type*} {M : Matroid α}
    [M.Finite] [M.Simple] {c : α → γ} (hM : M.IsBinary) (hrk : 2 ≤ M.rank)
    (hach : IsCircuitAchromatic M c) (hbd : IsColorBounded M c 2)
    (heps : M.E.ncard + 1 = 2 * M.rank) {e : α} (hsing : IsColorSingular M c e) :
    ¬ M.IsColoop e := by
  classical
  intro hcol
  let M' := M ＼ {e}
  have : M'.Finite := ⟨by rw [delete_ground]; exact M.ground_finite.subset Set.sdiff_subset⟩
  have : M'.Simple := simple_delete {e}
  have hM'bin : M'.IsBinary := isBinary_iff.mpr ((isBinary_iff.mp hM).delete {e})
  have hM'rk : M'.rank + 1 = M.rank := hcol.deleteElem_rank_add_one_eq
  have hM'rk_ge : 1 ≤ M'.rank := by omega
  have hM'ach : IsCircuitAchromatic M' c := hach.delete {e}
  have hM'bd : IsColorBounded M' c 2 := hbd.delete {e}
  have hM'E_ncard : M'.E.ncard + 1 = M.E.ncard := by
    rw [delete_ground]
    exact Set.ncard_sdiff_singleton_add_one hsing.mem_ground M.ground_finite
  have hM'E_eq : M'.E.ncard = 2 * M'.rank := by omega
  have himg_le : (c '' M'.E).ncard ≤ M'.rank := hM'ach.ncard_image_le_rank
  have himg_ge : M'.rank ≤ (c '' M'.E).ncard := by
    have hmul := hM'bd.ncard_ground_le_mul
    omega
  have himg_eq : (c '' M'.E).ncard = M'.rank := le_antisymm himg_le himg_ge
  have himg_fin : (c '' M'.E).Finite := M'.ground_finite.image c
  let : Fintype (c '' M'.E) := himg_fin.fintype
  have hcard' : Fintype.card (c '' M'.E) = M'.rank := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, himg_eq]
  have hne' : Nonempty (c '' M'.E) := Fintype.card_pos_iff.mp (by omega)
  let d₀ : c '' M'.E := Classical.arbitrary _
  let c' : α → c '' M'.E := fun x ↦ if hx : c x ∈ c '' M'.E then ⟨c x, hx⟩ else d₀
  have hc'_val : ∀ x ∈ M'.E, (c' x).1 = c x := by
    intro x hx
    dsimp only [c']
    split_ifs with h
    · rfl
    · exact absurd (Set.mem_image_of_mem c hx) h
  have hsurj' : ∀ s : c '' M'.E, (colorClass M' c' s).Nonempty := by
    intro ⟨s, x, hx, hcx⟩
    refine ⟨x, hx, ?_⟩
    apply Subtype.ext
    exact (hc'_val x hx).trans hcx
  have hns' : ∀ x, ¬ IsColorSingular M' c' x := by
    intro x hxsing'
    have hxM' : x ∈ M'.E := hxsing'.mem_ground
    have hxE : x ∈ M.E := (delete_ground M {e} ▸ hxM').1
    have hxne : x ≠ e := (delete_ground M {e} ▸ hxM').2
    have hcxne : c x ≠ c e := fun hceq ↦ hxne (hsing.eq_of_eq hxE hceq)
    have hxsingM : IsColorSingular M c x := by
      rw [isColorSingular_iff]
      refine ⟨hxE, fun f hfE hcf ↦ ?_⟩
      have hfne : f ≠ e := fun hfe ↦ hcxne (hcf.symm.trans (congrArg c hfe))
      have hfM' : f ∈ M'.E := by rw [delete_ground]; exact ⟨hfE, hfne⟩
      apply hxsing'.eq_of_eq hfM'
      apply Subtype.ext
      rw [hc'_val f hfM', hc'_val x hxM', hcf]
    obtain ⟨u, _, huniq⟩ := hach.existsUnique_isColorSingular hbd heps
    exact hxne ((huniq x hxsingM).trans (huniq e hsing).symm)
  have hrc' : HasRainbowCircuit M' c' :=
    hM'bin.hasRainbowCircuit_of_not_isColorSingular hM'rk_ge hcard' hsurj' hns'
  obtain ⟨C, hCrc⟩ := hasRainbowCircuit_iff.mp hrc'
  obtain ⟨hC, hCinj'⟩ := isRainbowCircuit_iff.mp hCrc
  have hCinj : Set.InjOn c C := by
    intro x hx y hy hxy
    apply hCinj' hx hy
    apply Subtype.ext
    rw [hc'_val x (hC.subset_ground hx), hc'_val y (hC.subset_ground hy), hxy]
  exact hM'ach.not_isRainbowCircuit (isRainbowCircuit_iff.mpr ⟨hC, hCinj⟩)

/-- Sharpness witness for looplessness in the Bérczi–Schwarcz equivalence: a finite binary matroid
of rank `1` with one nonloop and one loop admits a surjective stratified `1`-coloring yet is
neither loopless nor circuit-achromatic. -/
theorem exists_isStratifiedColoring_and_not_loopless_witness :
    ∃ (M : Matroid (Fin 2)) (c : Fin 2 → Fin 1),
      M.Finite ∧ M.IsBinary ∧ M.rank = 1 ∧
      (∀ s : Fin 1, (colorClass M c s).Nonempty) ∧
      M.IsStratifiedColoring c ∧ ¬ M.Loopless ∧ ¬ IsCircuitAchromatic M c := by
  have hdisj : Disjoint (freeOn ({0} : Set (Fin 2))).E (loopyOn ({1} : Set (Fin 2))).E := by
    rw [freeOn_ground, loopyOn_ground]
    simp
  let M : Matroid (Fin 2) :=
    (freeOn ({0} : Set (Fin 2))).disjointSum (loopyOn ({1} : Set (Fin 2))) hdisj
  let c : Fin 2 → Fin 1 := fun _ ↦ 0
  have hME : M.E = Set.univ := by
    ext x
    dsimp only [M]
    rw [disjointSum_ground_eq, freeOn_ground, loopyOn_ground]
    fin_cases x <;> simp
  have hMfin : M.Finite := ⟨hME.symm ▸ Set.finite_univ⟩
  have hfree_bin : (freeOn ({0} : Set (Fin 2))).IsBinary := isBinary_freeOn _
  have hloopy_bin : (loopyOn ({1} : Set (Fin 2))).IsBinary := by
    have : (freeOn ({1} : Set (Fin 2))).Finite := ⟨Set.finite_singleton 1⟩
    rw [← Matroid.freeOn_dual_eq]
    exact (isBinary_freeOn _).dual
  have hMbin : M.IsBinary := hfree_bin.disjointSum _ hloopy_bin
  have hMindep : ∀ I : Set (Fin 2), M.Indep I ↔ I ⊆ {0} := by
    intro I
    dsimp only [M]
    rw [disjointSum_indep_iff]
    simp only [freeOn_ground, loopyOn_ground, freeOn_indep_iff, loopyOn_indep_iff]
    constructor
    · rintro ⟨_, hI1, hIsub⟩ x hx
      rcases hIsub hx with hx0 | hx1
      · exact hx0
      · have hmem : x ∈ I ∩ {1} := ⟨hx, hx1⟩
        rw [hI1] at hmem
        exact hmem.elim
    · intro hI0
      refine ⟨Set.inter_subset_right, ?_, hI0.trans Set.subset_union_left⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hxI hx1
      have hx0 : x = 0 := hI0 hxI
      rw [hx0] at hx1
      exact absurd hx1 (by decide)
  have hBase : M.IsBase {0} := by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨(hMindep {0}).mpr Subset.rfl, fun I hI _ ↦ (hMindep I).mp hI⟩
  have hMeRank : M.eRank = 1 := by
    rw [← hBase.encard_eq_eRank, Set.encard_singleton]
  have hMrank : M.rank = 1 := by
    rw [Matroid.rank_def, hMeRank]
    rfl
  have hsurj : ∀ s : Fin 1, (colorClass M c s).Nonempty := by
    intro s
    refine ⟨0, hME.symm ▸ Set.mem_univ 0, ?_⟩
    exact Subsingleton.elim (c 0) s
  have hstrat : M.IsStratifiedColoring c := by
    let σ : Fin (Fintype.card (Fin 1)) ≃ Fin 1 := (Fintype.equivFin (Fin 1)).symm
    have hpref : ∀ j : Fin (Fintype.card (Fin 1)), M.stratPrefix c σ j = M.E := by
      intro j
      ext e
      simp only [mem_stratPrefix_iff, and_iff_left_iff_imp]
      intro _
      exact ⟨j, le_rfl, Subsingleton.elim (c e) (σ j)⟩
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro j
      rw [hpref j]
      exact M.ground_isFlat
    · intro j
      rw [hpref j, M.eRk_ground, hMeRank]
    · intro a b hab
      have ha : a.1 < 1 := by simpa using a.isLt
      have hb : b.1 < 1 := by simpa using b.isLt
      have hlt : a.1 < b.1 := hab
      omega
  have hloop1 : M.IsLoop (1 : Fin 2) := by
    rw [← Matroid.singleton_dep, Matroid.dep_iff]
    refine ⟨?_, Set.singleton_subset_iff.mpr (hME.symm ▸ Set.mem_univ 1)⟩
    intro hind
    have hsub := (hMindep {1}).mp hind
    have h10 : (1 : Fin 2) = 0 := hsub (Set.mem_singleton 1)
    exact absurd h10 (by decide)
  have hnotloop : ¬ M.Loopless := by
    intro hL
    exact M.not_isLoop 1 hloop1
  have hnotach : ¬ IsCircuitAchromatic M c := fun hach ↦ hnotloop hach.loopless
  exact ⟨M, c, hMfin, hMbin, hMrank, hsurj, hstrat, hnotloop, hnotach⟩

end Corollaries

end Matroid
