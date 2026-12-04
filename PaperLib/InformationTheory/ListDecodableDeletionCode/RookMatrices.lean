module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.GridPassage
public import Mathlib.Data.Fintype.Perm

/-!
# Rook Matrices and Permutation Longest Increasing Subsequences

This module classifies boolean `R × C` rook matrices and establishes the `(R × C)`-independence and
monotonicity of expected longest increasing subsequence length over the symmetric group:

1. **Rook grids and permutation LIS (`TauCeti.IsRookGrid`, `TauCeti.rookFinset`,
   `TauCeti.permRookGrid`, `TauCeti.permLisLen`, `TauCeti.rookLcsMean`)**: classifies boolean
   `R × C` matrices with `t` `true` entries and at most one `true` entry per row and column via
   order-preserving row/column embeddings `Fin t ↪o Fin R`, `Fin t ↪o Fin C` and permutations
   `Equiv.Perm (Fin t)`.
2. **Transitive `Perm (Fin R) × Perm (Fin C)` action (`TauCeti.sum_rookFinset_mul_gridLcsLen`)**:
   proves that under any row/column-permutation-invariant weight `w`, the weighted sum of
   `gridLcsLen` over `rookFinset R C t` factors as `(∑ η ∈ rookFinset R C t, w η) * rookLcsMean t`.
3. **Monotonicity (`TauCeti.rookLcsMean_mono`)**: proves `Monotone rookLcsMean` via the
   row-deletion bijection `Equiv.Perm (Fin (t + 1)) → rookFinset t (t + 1) t`.

## Main declarations

- `TauCeti.IsRookGrid`
- `TauCeti.rookFinset`
- `TauCeti.permRookGrid`
- `TauCeti.permLisLen`
- `TauCeti.rookLcsMean`
- `TauCeti.sum_rookFinset_mul_gridLcsLen`
- `TauCeti.rookLcsMean_mono`
-/

@[expose] public section

open Finset Function Set

namespace TauCeti

section RookMatrices

/-- A boolean `R × C` matrix `η` is a **rook grid** if every row contains at most one `true` entry
and every column contains at most one `true` entry. -/
def IsRookGrid {R C : ℕ} (η : Fin R → Fin C → Bool) : Prop :=
  (∀ i : Fin R, ∀ c₁ c₂ : Fin C, η i c₁ = true → η i c₂ = true → c₁ = c₂) ∧
    (∀ r₁ r₂ : Fin R, ∀ j : Fin C, η r₁ j = true → η r₂ j = true → r₁ = r₂)

/-- Definitional unfolding of `IsRookGrid`. -/
theorem isRookGrid_def {R C : ℕ} (η : Fin R → Fin C → Bool) :
    IsRookGrid η ↔
      (∀ i : Fin R, ∀ c₁ c₂ : Fin C, η i c₁ = true → η i c₂ = true → c₁ = c₂) ∧
        (∀ r₁ r₂ : Fin R, ∀ j : Fin C, η r₁ j = true → η r₂ j = true → r₁ = r₂) :=
  Iff.rfl

/-- Constructive decidability of `IsRookGrid η` on finite `R × C` boolean grids. -/
instance instDecidableIsRookGrid {R C : ℕ} (η : Fin R → Fin C → Bool) :
    Decidable (IsRookGrid η) := by
  unfold IsRookGrid; infer_instance

/-- The finite set of all `R × C` rook grids with exactly `t` `true` entries. -/
def rookFinset (R C t : ℕ) : Finset (Fin R → Fin C → Bool) :=
  Finset.univ.filter (fun η ↦ IsRookGrid η ∧ boolGridCount η = t)

/-- Membership in `rookFinset R C t`. -/
theorem mem_rookFinset {R C t : ℕ} {η : Fin R → Fin C → Bool} :
    η ∈ rookFinset R C t ↔ IsRookGrid η ∧ boolGridCount η = t := by
  simp [rookFinset]

/-- The `t × t` permutation rook matrix associated to `π : Equiv.Perm (Fin t)`. -/
def permRookGrid {t : ℕ} (π : Equiv.Perm (Fin t)) : Fin t → Fin t → Bool :=
  fun i j ↦ decide (π i = j)

/-- Definitional unfolding of `permRookGrid`. -/
theorem permRookGrid_def {t : ℕ} (π : Equiv.Perm (Fin t)) (i j : Fin t) :
    permRookGrid π i j = decide (π i = j) :=
  rfl

/-- Longest increasing subsequence length of `π : Equiv.Perm (Fin t)`, defined as the planar grid
LCS length of its permutation rook matrix. -/
def permLisLen {t : ℕ} (π : Equiv.Perm (Fin t)) : ℕ :=
  gridLcsLen (permRookGrid π)

/-- Definitional unfolding of `permLisLen`. -/
theorem permLisLen_def {t : ℕ} (π : Equiv.Perm (Fin t)) :
    permLisLen π = gridLcsLen (permRookGrid π) :=
  rfl

/-- Average longest increasing subsequence length over the symmetric group `Equiv.Perm (Fin t)`. -/
noncomputable def rookLcsMean (t : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin t), (permLisLen π : ℝ)) / (Nat.factorial t : ℝ)

/-- Definitional unfolding of `rookLcsMean`. -/
theorem rookLcsMean_def (t : ℕ) :
    rookLcsMean t = (∑ π : Equiv.Perm (Fin t), (permLisLen π : ℝ)) / (Nat.factorial t : ℝ) :=
  rfl

/-- Nonnegativity of `rookLcsMean t`. -/
theorem rookLcsMean_nonneg (t : ℕ) : 0 ≤ rookLcsMean t :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma mul_rookLcsMean (t : ℕ) :
    (Nat.factorial t : ℝ) * rookLcsMean t = ∑ π : Equiv.Perm (Fin t), (permLisLen π : ℝ) := by
  have hne : (Nat.factorial t : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  rw [rookLcsMean_def, mul_div_cancel₀ _ hne]

private lemma boolGridCount_eq_card_true {R C : ℕ} (η : Fin R → Fin C → Bool) :
    boolGridCount η =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin R × Fin C)).filter
        (fun p ↦ η p.1 p.2 = true)).card := by
  rw [boolGridCount_def]
  simp_rw [boolVecCount_def]
  have hrow : ∀ i : Fin R, (∑ j : Fin C, if η i j then 1 else 0) =
      (Finset.univ.filter (fun j : Fin C ↦ η i j = true)).card := by
    intro i; rw [Finset.card_filter]
  simp_rw [hrow]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun (p : Σ i : Fin R, Fin C) _ ↦ (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    simp [hp]
  · intro a _ b _ h
    rcases a with ⟨i₁, j₁⟩; rcases b with ⟨i₂, j₂⟩
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩

private def mkRookGrid {R C t : ℕ}
    (I : (Finset.univ : Finset (Fin R)).powersetCard t)
    (J : (Finset.univ : Finset (Fin C)).powersetCard t)
    (π : Equiv.Perm (Fin t)) : Fin R → Fin C → Bool :=
  let eI := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
  let eJ := J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2
  fun r c ↦ decide (∃ a : Fin t, eI a = r ∧ eJ (π a) = c)

private lemma mkRookGrid_mem_rookFinset {R C t : ℕ}
    (I : (Finset.univ : Finset (Fin R)).powersetCard t)
    (J : (Finset.univ : Finset (Fin C)).powersetCard t)
    (π : Equiv.Perm (Fin t)) :
    mkRookGrid I J π ∈ rookFinset R C t := by
  let eI := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
  let eJ := J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2
  rw [mem_rookFinset]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i c₁ c₂ h₁ h₂
    simp only [mkRookGrid, decide_eq_true_eq] at h₁ h₂
    rcases h₁ with ⟨a₁, ha₁, hc₁⟩; rcases h₂ with ⟨a₂, ha₂, hc₂⟩
    have ha : a₁ = a₂ := eI.injective (ha₁.trans ha₂.symm)
    subst ha; exact hc₁.symm.trans hc₂
  · intro r₁ r₂ j h₁ h₂
    simp only [mkRookGrid, decide_eq_true_eq] at h₁ h₂
    rcases h₁ with ⟨a₁, hr₁, hc₁⟩; rcases h₂ with ⟨a₂, hr₂, hc₂⟩
    have ha : a₁ = a₂ := π.injective (eJ.injective (hc₁.trans hc₂.symm))
    subst ha; exact hr₁.symm.trans hr₂
  · rw [boolGridCount_eq_card_true]
    have hbij : ((Finset.univ ×ˢ Finset.univ : Finset (Fin R × Fin C)).filter
        (fun p ↦ mkRookGrid I J π p.1 p.2 = true)).card =
        (Finset.univ : Finset (Fin t)).card := by
      symm
      refine Finset.card_bij (fun (a : Fin t) _ ↦ (eI a, eJ (π a))) ?_ ?_ ?_
      · intro a _
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, mkRookGrid,
          decide_eq_true_eq]
        exact ⟨a, rfl, rfl⟩
      · intro a₁ _ a₂ _ h
        exact eI.injective (Prod.mk.inj h).1
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, mkRookGrid,
          decide_eq_true_eq] at hp
        rcases hp with ⟨a, hr, hc⟩
        exact ⟨a, Finset.mem_univ a, Prod.ext hr hc⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma gridLcsLen_mkRookGrid {R C t : ℕ}
    (I : (Finset.univ : Finset (Fin R)).powersetCard t)
    (J : (Finset.univ : Finset (Fin C)).powersetCard t)
    (π : Equiv.Perm (Fin t)) :
    gridLcsLen (mkRookGrid I J π) = permLisLen π := by
  let eI := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
  let eJ := J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2
  apply le_antisymm
  · have hk : gridLcsLen (mkRookGrid I J π) ≤ gridLcsLen (mkRookGrid I J π) := le_rfl
    rw [le_gridLcsLen_iff] at hk
    rw [permLisLen_def, le_gridLcsLen_iff]
    rcases hk with ⟨f, g, hf, hg, htrue⟩
    have hex : ∀ s, ∃ a : Fin t, eI a = f s ∧ eJ (π a) = g s := by
      intro s; simpa only [mkRookGrid, decide_eq_true_eq] using htrue s
    choose a ha_r ha_c using hex
    refine ⟨a, fun s ↦ π (a s), ?_, ?_, fun s ↦ by simp [permRookGrid]⟩
    · intro s₁ s₂ hs
      exact eI.lt_iff_lt.mp (by rw [ha_r s₁, ha_r s₂]; exact hf hs)
    · intro s₁ s₂ hs
      exact eJ.lt_iff_lt.mp (by rw [ha_c s₁, ha_c s₂]; exact hg hs)
  · have hk : permLisLen π ≤ permLisLen π := le_rfl
    rw [permLisLen_def, le_gridLcsLen_iff] at hk
    rw [le_gridLcsLen_iff]
    rcases hk with ⟨f, g, hf, hg, htrue⟩
    refine ⟨fun s ↦ eI (f s), fun s ↦ eJ (g s), eI.strictMono.comp hf, eJ.strictMono.comp hg,
      fun s ↦ ?_⟩
    have hπ : π (f s) = g s := by simpa only [permRookGrid, decide_eq_true_eq] using htrue s
    simp only [mkRookGrid, decide_eq_true_eq]
    exact ⟨f s, rfl, congrArg eJ hπ⟩

private lemma mkRookGrid_injective {R C t : ℕ} :
    Function.Injective
      (fun q : (Finset.univ : Finset (Fin R)).powersetCard t ×
          (Finset.univ : Finset (Fin C)).powersetCard t × Equiv.Perm (Fin t) ↦
        mkRookGrid q.1 q.2.1 q.2.2) := by
  rintro ⟨I₁, J₁, π₁⟩ ⟨I₂, J₂, π₂⟩ heq
  dsimp only at heq
  have hrow_supp : ∀ (I : (Finset.univ : Finset (Fin R)).powersetCard t)
      (J : (Finset.univ : Finset (Fin C)).powersetCard t) (π : Equiv.Perm (Fin t)),
      I.1 = Finset.univ.filter (fun r : Fin R ↦ ∃ c : Fin C, mkRookGrid I J π r c = true) := by
    intro I J π
    let eI := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
    let eJ := J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkRookGrid, decide_eq_true_eq]
    constructor
    · intro hr
      have hr' : r ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hr
      rcases hr' with ⟨a, rfl⟩
      exact ⟨eJ (π a), a, rfl, rfl⟩
    · rintro ⟨_, a, rfl, _⟩
      exact Finset.orderEmbOfFin_mem I.1 (Finset.mem_powersetCard.mp I.2).2 a
  have hcol_supp : ∀ (I : (Finset.univ : Finset (Fin R)).powersetCard t)
      (J : (Finset.univ : Finset (Fin C)).powersetCard t) (π : Equiv.Perm (Fin t)),
      J.1 = Finset.univ.filter (fun c : Fin C ↦ ∃ r : Fin R, mkRookGrid I J π r c = true) := by
    intro I J π
    let eI := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
    let eJ := J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkRookGrid, decide_eq_true_eq]
    constructor
    · intro hc
      have hc' : c ∈ Set.range eJ := by rw [Finset.range_orderEmbOfFin]; exact hc
      rcases hc' with ⟨b, rfl⟩
      refine ⟨eI (π.symm b), π.symm b, rfl, ?_⟩
      change eJ (π (π.symm b)) = eJ b
      rw [Equiv.apply_symm_apply]
    · rintro ⟨_, a, _, rfl⟩
      exact Finset.orderEmbOfFin_mem J.1 (Finset.mem_powersetCard.mp J.2).2 (π a)
  have hI : I₁ = I₂ := Subtype.ext (by rw [hrow_supp I₁ J₁ π₁, hrow_supp I₂ J₂ π₂, heq])
  have hJ : J₁ = J₂ := Subtype.ext (by rw [hcol_supp I₁ J₁ π₁, hcol_supp I₂ J₂ π₂, heq])
  subst hI; subst hJ
  have hπ : π₁ = π₂ := by
    let eI := I₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp I₁.2).2
    let eJ := J₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp J₁.2).2
    refine Equiv.ext fun a ↦ ?_
    have h1 : mkRookGrid I₁ J₁ π₁ (eI a) (eJ (π₁ a)) = true := by
      simp only [mkRookGrid, decide_eq_true_eq]; exact ⟨a, rfl, rfl⟩
    rw [heq] at h1
    simp only [mkRookGrid, decide_eq_true_eq] at h1
    rcases h1 with ⟨a', ha', hc'⟩
    rw [eI.injective ha'] at hc'
    exact (eJ.injective hc').symm
  subst hπ; rfl

private lemma mkRookGrid_surjective {R C t : ℕ} {η : Fin R → Fin C → Bool}
    (hη : η ∈ rookFinset R C t) :
    ∃ q : (Finset.univ : Finset (Fin R)).powersetCard t ×
        (Finset.univ : Finset (Fin C)).powersetCard t × Equiv.Perm (Fin t),
      mkRookGrid q.1 q.2.1 q.2.2 = η := by
  rcases (mem_rookFinset.mp hη) with ⟨⟨hrow, hcol⟩, hcnt⟩
  let S := (Finset.univ ×ˢ Finset.univ : Finset (Fin R × Fin C)).filter
    (fun p ↦ η p.1 p.2 = true)
  have hScard : S.card = t := by rw [← boolGridCount_eq_card_true]; exact hcnt
  let I₀ := S.image Prod.fst
  let J₀ := S.image Prod.snd
  have hIcard : I₀.card = t := by
    rw [Finset.card_image_of_injOn, hScard]
    intro p₁ hp₁ p₂ hp₂ hr
    have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    exact Prod.ext hr (hrow p₁.1 p₁.2 p₂.2 h₁ (by rwa [hr]))
  have hJcard : J₀.card = t := by
    rw [Finset.card_image_of_injOn, hScard]
    intro p₁ hp₁ p₂ hp₂ hc
    have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    exact Prod.ext (hcol p₁.1 p₂.1 p₁.2 h₁ (by rwa [hc])) hc
  let I : (Finset.univ : Finset (Fin R)).powersetCard t :=
    ⟨I₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩⟩
  let J : (Finset.univ : Finset (Fin C)).powersetCard t :=
    ⟨J₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩⟩
  let eI := I.1.orderEmbOfFin hIcard
  let eJ := J.1.orderEmbOfFin hJcard
  have hex : ∀ a : Fin t, ∃ b : Fin t, η (eI a) (eJ b) = true := by
    intro a
    have hm : eI a ∈ I₀ := Finset.orderEmbOfFin_mem I.1 hIcard a
    rcases Finset.mem_image.mp hm with ⟨⟨r, c⟩, hp, hr⟩
    dsimp at hr; subst hr
    have hc_mem : c ∈ J₀ := Finset.mem_image.mpr ⟨(eI a, c), hp, rfl⟩
    have hc_range : c ∈ Set.range eJ := by rw [Finset.range_orderEmbOfFin]; exact hc_mem
    rcases hc_range with ⟨b, rfl⟩
    exact ⟨b, (Finset.mem_filter.mp hp).2⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ hfa
    exact eI.injective (hcol (eI a₁) (eI a₂) (eJ (f a₁)) (hf a₁) (by rw [hfa]; exact hf a₂))
  let π : Equiv.Perm (Fin t) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨(I, J, π), ?_⟩
  ext r c
  have hπ_apply : ∀ a, π a = f a := fun _ ↦ rfl
  by_cases hrc : η r c = true
  · rw [hrc]; simp only [mkRookGrid, decide_eq_true_eq]
    have hp : (r, c) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      hrc⟩
    have hr_range : r ∈ Set.range eI := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.mpr ⟨(r, c), hp, rfl⟩
    rcases hr_range with ⟨a, rfl⟩
    refine ⟨a, rfl, ?_⟩
    rw [hπ_apply]
    exact hrow (eI a) (eJ (f a)) c (hf a) hrc
  · have hfalse : η r c = false := by cases h : η r c <;> simp_all
    rw [hfalse]; simp only [mkRookGrid, decide_eq_false_iff_not, not_exists]
    rintro a ⟨rfl, rfl⟩
    rw [hπ_apply] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans (hf a))

private lemma card_rookFinset (R C t : ℕ) :
    (rookFinset R C t).card = Nat.choose R t * Nat.choose C t * Nat.factorial t := by
  let Dom := (Finset.univ : Finset (Fin R)).powersetCard t ×
    (Finset.univ : Finset (Fin C)).powersetCard t × Equiv.Perm (Fin t)
  have hbij : (rookFinset R C t).card = Fintype.card Dom := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (q : Dom) _ ↦ mkRookGrid q.1 q.2.1 q.2.2)
      (fun q _ ↦ mkRookGrid_mem_rookFinset q.1 q.2.1 q.2.2)
      (fun q₁ _ q₂ _ h ↦ mkRookGrid_injective h)
      (fun η hη ↦ let ⟨q, hq⟩ := mkRookGrid_surjective hη; ⟨q, Finset.mem_univ q, hq⟩)
  rw [hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have hcR : Fintype.card ((Finset.univ : Finset (Fin R)).powersetCard t) = Nat.choose R t := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcC : Fintype.card ((Finset.univ : Finset (Fin C)).powersetCard t) = Nat.choose C t := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcR, hcC, mul_assoc]

private lemma sum_rookFinset_gridLcsLen (R C t : ℕ) :
    (∑ η ∈ rookFinset R C t, (gridLcsLen η : ℝ)) =
      ((rookFinset R C t).card : ℝ) * rookLcsMean t := by
  let Dom := (Finset.univ : Finset (Fin R)).powersetCard t ×
    (Finset.univ : Finset (Fin C)).powersetCard t × Equiv.Perm (Fin t)
  have hsum : (∑ η ∈ rookFinset R C t, (gridLcsLen η : ℝ)) =
      ∑ q : Dom, (gridLcsLen (mkRookGrid q.1 q.2.1 q.2.2) : ℝ) := by
    symm
    refine Finset.sum_bij (fun (q : Dom) _ ↦ mkRookGrid q.1 q.2.1 q.2.2)
      (fun q _ ↦ mkRookGrid_mem_rookFinset q.1 q.2.1 q.2.2)
      (fun q₁ _ q₂ _ h ↦ mkRookGrid_injective h)
      (fun η hη ↦ let ⟨q, hq⟩ := mkRookGrid_surjective hη; ⟨q, Finset.mem_univ q, hq⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  dsimp [Dom]
  simp_rw [gridLcsLen_mkRookGrid, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_rookLcsMean]
  have hcR : Fintype.card ((Finset.univ : Finset (Fin R)).powersetCard t) = Nat.choose R t := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcC : Fintype.card ((Finset.univ : Finset (Fin C)).powersetCard t) = Nat.choose C t := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcR, hcC, card_rookFinset]
  push_cast; ring

private lemma exists_perm_comp_injective {t N : ℕ} {f₁ f₂ : Fin t → Fin N}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    ∃ σ : Equiv.Perm (Fin N), ∀ a : Fin t, σ (f₁ a) = f₂ a := by
  let S₁ : Finset (Fin N) := Finset.univ.image f₁
  let S₂ : Finset (Fin N) := Finset.univ.image f₂
  have hc₁ : S₁.card = t := by
    rw [Finset.card_image_of_injective _ hf₁, Finset.card_univ, Fintype.card_fin]
  have hc₂ : S₂.card = t := by
    rw [Finset.card_image_of_injective _ hf₂, Finset.card_univ, Fintype.card_fin]
  let g₁ : Fin t ≃ S₁ :=
    Equiv.ofBijective (fun a ↦ ⟨f₁ a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      ⟨fun a b h ↦ hf₁ (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩
  let g₂ : Fin t ≃ S₂ :=
    Equiv.ofBijective (fun a ↦ ⟨f₂ a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      ⟨fun a b h ↦ hf₂ (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩
  have hcompl : Fintype.card {x : Fin N // x ∉ S₁} = Fintype.card {x : Fin N // x ∉ S₂} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin N ↦ x ∈ S₁)
    have h2 := Fintype.card_subtype_compl (fun x : Fin N ↦ x ∈ S₂)
    simp only [Fintype.card_coe, hc₁, hc₂] at h1 h2
    exact h1.trans h2.symm
  let e_in : {x : Fin N // x ∈ S₁} ≃ {x : Fin N // x ∈ S₂} := g₁.symm.trans g₂
  let e_out : {x : Fin N // x ∉ S₁} ≃ {x : Fin N // x ∉ S₂} := Fintype.equivOfCardEq hcompl
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans
      ((Equiv.sumCongr e_in e_out).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨σ, fun a ↦ ?_⟩
  have hm : f₁ a ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hsymm : g₁.symm ⟨f₁ a, hm⟩ = a := g₁.symm_apply_apply a
  simp only [σ, e_in, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hm, Equiv.sumCongr_apply,
    Sum.map_inl, hsymm, Equiv.sumCompl_apply_inl]
  rfl

private lemma exists_perm_of_mem_rookFinset {R C t : ℕ} {η₁ η₂ : Fin R → Fin C → Bool}
    (h₁ : η₁ ∈ rookFinset R C t) (h₂ : η₂ ∈ rookFinset R C t) :
    ∃ (σ : Equiv.Perm (Fin R)) (τ : Equiv.Perm (Fin C)),
      (fun r c ↦ η₂ (σ r) (τ c)) = η₁ := by
  rcases mkRookGrid_surjective h₁ with ⟨⟨I₁, J₁, π₁⟩, rfl⟩
  rcases mkRookGrid_surjective h₂ with ⟨⟨I₂, J₂, π₂⟩, rfl⟩
  dsimp only
  let eI₁ := I₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp I₁.2).2
  let eJ₁ := J₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp J₁.2).2
  let eI₂ := I₂.1.orderEmbOfFin (Finset.mem_powersetCard.mp I₂.2).2
  let eJ₂ := J₂.1.orderEmbOfFin (Finset.mem_powersetCard.mp J₂.2).2
  rcases exists_perm_comp_injective eI₁.injective eI₂.injective with ⟨σ, hσ⟩
  rcases exists_perm_comp_injective (eJ₁.injective.comp π₁.injective)
    (eJ₂.injective.comp π₂.injective) with ⟨τ, hτ⟩
  refine ⟨σ, τ, ?_⟩
  ext r c
  simp only [mkRookGrid]
  congr 1; apply propext
  constructor
  · rintro ⟨a, hr, hc⟩
    have hr' : σ (eI₁ a) = σ r := (hσ a).trans hr
    have hc' : τ (eJ₁ (π₁ a)) = τ c := (hτ a).trans hc
    exact ⟨a, σ.injective hr', τ.injective hc'⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a, (hσ a).symm, (hτ a).symm⟩

/-- **Permutation-Invariant Rook-Slice Expectation**: for any weight `w` on `R × C` boolean grids
that is invariant under `Perm (Fin R) × Perm (Fin C)`, the `w`-weighted sum of `gridLcsLen` over
`rookFinset R C t` equals `(∑ η ∈ rookFinset R C t, w η) * rookLcsMean t`. -/
theorem sum_rookFinset_mul_gridLcsLen {R C : ℕ} (t : ℕ)
    (w : (Fin R → Fin C → Bool) → ℝ)
    (hw : ∀ (σ : Equiv.Perm (Fin R)) (τ : Equiv.Perm (Fin C)) (η : Fin R → Fin C → Bool),
      w (fun r c ↦ η (σ r) (τ c)) = w η) :
    (∑ η ∈ rookFinset R C t, w η * (gridLcsLen η : ℝ)) =
      (∑ η ∈ rookFinset R C t, w η) * rookLcsMean t := by
  rcases (rookFinset R C t).eq_empty_or_nonempty with hemp | ⟨η₀, hη₀⟩
  · simp [hemp]
  · have hconst : ∀ η ∈ rookFinset R C t, w η = w η₀ := by
      intro η hη
      rcases exists_perm_of_mem_rookFinset hη₀ hη with ⟨σ, τ, hστ⟩
      rw [← hw σ τ η, hστ]
    have h1 : (∑ η ∈ rookFinset R C t, w η * (gridLcsLen η : ℝ)) =
        w η₀ * ∑ η ∈ rookFinset R C t, (gridLcsLen η : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun η hη ↦ by rw [hconst η hη]
    have h2 : (∑ η ∈ rookFinset R C t, w η) = ((rookFinset R C t).card : ℝ) * w η₀ := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [h1, sum_rookFinset_gridLcsLen, h2]
    ring

/-- **Monotonicity of Expected Permutation LIS**: `rookLcsMean` is nondecreasing on `ℕ`. -/
theorem rookLcsMean_mono : Monotone rookLcsMean := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  let dropLastRow (π : Equiv.Perm (Fin (t + 1))) : Fin t → Fin (t + 1) → Bool :=
    fun i j ↦ permRookGrid π i.castSucc j
  have hmem : ∀ π : Equiv.Perm (Fin (t + 1)), dropLastRow π ∈ rookFinset t (t + 1) t := by
    intro π
    rw [mem_rookFinset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i c₁ c₂ h₁ h₂
      simp only [dropLastRow, permRookGrid, decide_eq_true_eq] at h₁ h₂
      exact h₁.symm.trans h₂
    · intro r₁ r₂ j h₁ h₂
      simp only [dropLastRow, permRookGrid, decide_eq_true_eq] at h₁ h₂
      exact Fin.castSucc_inj.mp (π.injective (h₁.trans h₂.symm))
    · rw [boolGridCount_def]
      have hrow : ∀ i : Fin t, boolVecCount (dropLastRow π i) = 1 := by
        intro i; rw [boolVecCount_def]
        rw [Finset.sum_eq_single (π i.castSucc)]
        · simp [dropLastRow, permRookGrid]
        · intro j _ hj; simp [dropLastRow, permRookGrid, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [hrow]
  have hinj : Function.Injective dropLastRow := by
    intro π₁ π₂ h
    have hcast : ∀ i : Fin t, π₁ i.castSucc = π₂ i.castSucc := by
      intro i
      have h1 : dropLastRow π₁ i (π₁ i.castSucc) = true := by simp [dropLastRow, permRookGrid]
      rw [h] at h1
      simp only [dropLastRow, permRookGrid, decide_eq_true_eq] at h1
      exact h1.symm
    have hsum1 : (∑ x : Fin (t + 1), (π₁ x).1) = ∑ y : Fin (t + 1), y.1 :=
      Equiv.sum_comp π₁ Fin.val
    have hsum2 : (∑ x : Fin (t + 1), (π₂ x).1) = ∑ y : Fin (t + 1), y.1 :=
      Equiv.sum_comp π₂ Fin.val
    rw [Fin.sum_univ_castSucc] at hsum1 hsum2
    have hsum_cast : (∑ i : Fin t, (π₁ i.castSucc).1) = ∑ i : Fin t, (π₂ i.castSucc).1 :=
      Finset.sum_congr rfl fun i _ ↦ congrArg Fin.val (hcast i)
    have hlast : π₁ (Fin.last t) = π₂ (Fin.last t) := Fin.ext (by omega)
    exact Equiv.ext fun x ↦ Fin.lastCases hlast hcast x
  have himg : Finset.univ.image dropLastRow = rookFinset t (t + 1) t := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun π _ ↦ hmem π) ?_
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, card_rookFinset, Nat.choose_self, Nat.choose_succ_self_right, one_mul,
      ← Nat.factorial_succ]
  have hle_pt : ∀ π : Equiv.Perm (Fin (t + 1)), gridLcsLen (dropLastRow π) ≤ permLisLen π := by
    intro π
    have hk : gridLcsLen (dropLastRow π) ≤ gridLcsLen (dropLastRow π) := le_rfl
    rw [le_gridLcsLen_iff] at hk
    rw [permLisLen_def, le_gridLcsLen_iff]
    rcases hk with ⟨f, g, hf, hg, htrue⟩
    exact ⟨fun s ↦ (f s).castSucc, g,
      fun _ _ hab ↦ Fin.castSucc_lt_castSucc_iff.mpr (hf hab), hg, htrue⟩
  have hsum_le : ((Nat.factorial (t + 1) : ℝ) * rookLcsMean t) ≤
      (Nat.factorial (t + 1) : ℝ) * rookLcsMean (t + 1) := by
    have hcard : (rookFinset t (t + 1) t).card = Nat.factorial (t + 1) := by
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    calc
      (Nat.factorial (t + 1) : ℝ) * rookLcsMean t
          = ((rookFinset t (t + 1) t).card : ℝ) * rookLcsMean t := by rw [hcard]
      _ = ∑ η ∈ rookFinset t (t + 1) t, (gridLcsLen η : ℝ) :=
          (sum_rookFinset_gridLcsLen t (t + 1) t).symm
      _ = ∑ π : Equiv.Perm (Fin (t + 1)), (gridLcsLen (dropLastRow π) : ℝ) := by
          rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      _ ≤ ∑ π : Equiv.Perm (Fin (t + 1)), (permLisLen π : ℝ) :=
          Finset.sum_le_sum fun π _ ↦ by exact_mod_cast hle_pt π
      _ = (Nat.factorial (t + 1) : ℝ) * rookLcsMean (t + 1) := (mul_rookLcsMean (t + 1)).symm
  exact le_of_mul_le_mul_left hsum_le (by exact_mod_cast Nat.factorial_pos (t + 1))

end RookMatrices

end TauCeti
