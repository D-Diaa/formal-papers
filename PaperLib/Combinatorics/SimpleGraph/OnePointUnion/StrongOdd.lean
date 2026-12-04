module

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import PaperLib.Combinatorics.SimpleGraph.StrongOdd
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Strong Odd Coloring Bounds on One-Point Unions

Develops strong odd coloring upper bounds for binary one-point unions
(`SimpleGraph.onePointUnionPair`) and homogeneous one-point powers
(`SimpleGraph.onePointUnionPower`): the additive bound $k_1 + k_2 - 1$, odd-power invariance
$\chi_{\mathrm{so}}(I_x^n(G)) \le \chi_{\mathrm{so}}(G)$, even-power bound
$\chi_{\mathrm{so}}(I_x^n(G)) \le 2\chi_{\mathrm{so}}(G) - 1$, neighborhood-avoiding
recoloring bounds in both `ℕ∞` and `ℕ`, and nontrivial sharpness and negative parity witnesses.

## Main declarations

* **Binary and power bounds**: `SimpleGraph.onePointUnionPairColoring`,
  `SimpleGraph.IsStrongOddColoring.onePointUnionPair`, `SimpleGraph.onePointUnionPairFinColoring`,
  `SimpleGraph.isStrongOddColoring_onePointUnionPairFinColoring`,
  `SimpleGraph.strongOddChromaticNumberENat_onePointUnionPair_le`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPair_le`,
  `SimpleGraph.onePointUnionPowerLiftColoring`,
  `SimpleGraph.IsStrongOddColoring.onePointUnionPower_of_odd`,
  `SimpleGraph.strongOddChromaticNumberENat_onePointUnionPower_le_of_odd`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPower_le_of_odd`,
  `SimpleGraph.onePointUnionPowerEvenColoring`,
  `SimpleGraph.isStrongOddColoring_onePointUnionPower_of_even`,
  `SimpleGraph.strongOddChromaticNumberENat_onePointUnionPower_le_of_even`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPower_le_of_even`.
* **Neighborhood-avoiding recoloring bounds**:
  `SimpleGraph.isStrongOddColoring_onePointUnionPair_of_avoiding_le`,
  `SimpleGraph.strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding_le`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPair_le_of_avoiding_le`,
  `SimpleGraph.isStrongOddColoring_onePointUnionPair_of_avoiding_compl`,
  `SimpleGraph.strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding_compl`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPair_le_of_avoiding_compl`,
  `SimpleGraph.strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPair_le_of_avoiding`.
* **Strong-odd witnesses**: `SimpleGraph.strongOddChromaticNumber_top_fin2`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPair_top_fin2`,
  `SimpleGraph.exists_not_isStrongOddColoring_onePointUnionPair_nontrivial`,
  `SimpleGraph.exists_not_isStrongOddColoring_onePointUnionPower_two_nontrivial`,
  `SimpleGraph.strongOddChromaticNumber_onePointUnionPower_three_top_fin2`,
  `SimpleGraph.exists_strongOddChromaticNumber_onePointUnionPair_avoiding_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Strong Odd Coloring Bounds on One-Point Unions -/

section StrongOddColoringBounds

variable {V V₁ V₂ α β : Type*}

/-- Descended vertex coloring on `onePointUnionPair G₁ G₂ x₁ x₂`. -/
abbrev onePointUnionPairColoring {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}
    (c₁ : V₁ → α) (c₂ : V₂ → α) (hbase : c₁ x₁ = c₂ x₂) :
    GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂) → α :=
  onePointUnionPairLift c₁ c₂ hbase

private lemma image_inter_preimage {X Y α : Type*} (f : X → Y) (S : Set X) (c : Y → α)
    (g : X → α) (γ : α) (hfg : ∀ x, c (f x) = g x) :
    (f '' S) ∩ c ⁻¹' {γ} = f '' (S ∩ g ⁻¹' {γ}) := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨u, hu, hzu⟩, hcz⟩ ↦ ⟨u, ⟨hu, by rw [← hfg u, hzu, hcz]⟩, hzu⟩,
    fun ⟨u, ⟨hu, hgu⟩, hzu⟩ ↦ ⟨⟨u, hu, hzu⟩, by rw [← hzu, hfg u, hgu]⟩⟩

/-- **Disjoint-neighborhood binary strong odd coloring criterion**: if `c₁` and `c₂` are strong
odd colorings of `G₁` and `G₂` with `c₁ x₁ = c₂ x₂` and disjoint color sets on `G₁.neighborSet x₁`
and `G₂.neighborSet x₂`, then `onePointUnionPairColoring c₁ c₂ hbase` is a strong odd coloring. -/
theorem IsStrongOddColoring.onePointUnionPair {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ : V₁} {x₂ : V₂} {c₁ : V₁ → α} {c₂ : V₂ → α}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    (hbase : c₁ x₁ = c₂ x₂) (hdisj : ∀ u v, G₁.Adj x₁ u → G₂.Adj x₂ v → c₁ u ≠ c₂ v) :
    (SimpleGraph.onePointUnionPair G₁ G₂ x₁ x₂).IsStrongOddColoring
      (onePointUnionPairColoring (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) c₁ c₂ hbase) := by
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let c := onePointUnionPairColoring (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) c₁ c₂ hbase
  have hcenter : ∀ γ : α, ((SimpleGraph.onePointUnionPair G₁ G₂ x₁ x₂).neighborSet
      (gluingInl φ x₁) ∩ c ⁻¹' {γ}).Nonempty →
      Odd ((SimpleGraph.onePointUnionPair G₁ G₂ x₁ x₂).neighborSet (gluingInl φ x₁) ∩
        c ⁻¹' {γ}).ncard := fun γ hne ↦ by
    rw [neighborSet_onePointUnionPair_basepoint] at hne ⊢
    rcases hne with ⟨_, hw1 | hw2, hcw⟩
    · rcases hw1 with ⟨u, hu, rfl⟩
      have hdisj_r : (gluingInr φ '' G₂.neighborSet x₂) ∩ c ⁻¹' {γ} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨v, hv, hz⟩, hcz⟩ ↦ by
          rw [← hz] at hcz; exact hdisj u v hu hv (hcw.trans hcz.symm)
      rw [Set.union_inter_distrib_right, hdisj_r, Set.union_empty,
        image_inter_preimage (gluingInl φ) _ c c₁ γ (fun _ ↦ rfl),
        Set.ncard_image_of_injective _ (gluingInl_injective φ)]
      exact hc₁.2 x₁ γ ⟨u, hu, hcw⟩
    · rcases hw2 with ⟨v, hv, rfl⟩
      have hdisj_l : (gluingInl φ '' G₁.neighborSet x₁) ∩ c ⁻¹' {γ} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨u, hu, hz⟩, hcz⟩ ↦ by
          rw [← hz] at hcz; exact hdisj u v hu hv (hcz.trans hcw.symm)
      rw [Set.union_inter_distrib_right, hdisj_l, Set.empty_union,
        image_inter_preimage (gluingInr φ) _ c c₂ γ (fun _ ↦ rfl),
        Set.ncard_image_of_injective _ (gluingInr_injective φ)]
      exact hc₂.2 x₂ γ ⟨v, hv, hcw⟩
  refine ⟨fun u v hadj ↦ ?_, fun v γ hne ↦ ?_⟩
  · rw [glue_adj_def] at hadj
    rcases hadj with ⟨a₁, a₂, rfl, rfl, h⟩ | ⟨b₁, b₂, rfl, rfl, h⟩
    · exact hc₁.adj_ne h
    · exact hc₂.adj_ne h
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ v
    · by_cases ha : a = x₁
      · rw [ha] at hne ⊢; exact hcenter γ hne
      · rw [neighborSet_onePointUnionPair_inl_ne G₁ G₂ x₂ ha,
          image_inter_preimage (gluingInl φ) _ c c₁ γ (fun _ ↦ rfl)] at hne ⊢
        rw [Set.ncard_image_of_injective _ (gluingInl_injective φ)]
        rcases hne with ⟨_, u, ⟨hu, hcu⟩, rfl⟩; exact hc₁.2 a γ ⟨u, hu, hcu⟩
    · by_cases hb : b = x₂
      · rw [hb, ← gluingInl_onePointUnionPair_basepoint] at hne ⊢; exact hcenter γ hne
      · rw [neighborSet_onePointUnionPair_inr_ne G₁ G₂ x₁ hb,
          image_inter_preimage (gluingInr φ) _ c c₂ γ (fun _ ↦ rfl)] at hne ⊢
        rw [Set.ncard_image_of_injective _ (gluingInr_injective φ)]
        rcases hne with ⟨_, u, ⟨hu, hcu⟩, rfl⟩; exact hc₂.2 b γ ⟨u, hu, hcu⟩

private lemma pairShiftLeft_inj {k M : ℕ} (hk : k ≤ M) :
    Function.Injective (fun i : Fin k ↦ (⟨i.1, lt_of_lt_of_le i.isLt hk⟩ : Fin M)) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma pairShiftRight_inj {k₁ k₂ M : ℕ} (hk₁ : 0 < k₁) (hM : k₁ + k₂ - 1 ≤ M) :
    Function.Injective (fun j : Fin k₂ ↦ (if j.1 = 0 then ⟨0, by have := Fin.pos j; omega⟩
      else ⟨k₁ - 1 + j.1, by have := j.isLt; omega⟩ : Fin M)) := fun a b h ↦ by
  dsimp only at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (ha.trans hb.symm)
  · have hval := congrArg Fin.val h; dsimp at hval; omega
  · have hval := congrArg Fin.val h; dsimp at hval; omega
  · have hval := congrArg Fin.val h; dsimp at hval; exact Fin.ext (by omega)

private lemma pairShiftLeft_ne_pairShiftRight {k₁ k₂ M : ℕ} {hk₁ : 0 < k₁} {hk : k₁ ≤ M}
    {hM : k₁ + k₂ - 1 ≤ M} {a : Fin k₁} {b : Fin k₂} (ha : a ≠ ⟨0, hk₁⟩) (hb : b.1 ≠ 0) :
    (⟨a.1, lt_of_lt_of_le a.isLt hk⟩ : Fin M) ≠
      if b.1 = 0 then ⟨0, by have := Fin.pos b; omega⟩
      else ⟨k₁ - 1 + b.1, by have := b.isLt; omega⟩ := fun h ↦ by
  split_ifs at h with hb0
  · exact hb hb0
  · have hval := congrArg Fin.val h; dsimp at hval
    have ha0 : a.1 ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
    have hb_pos : 0 < b.1 := Nat.pos_of_ne_zero hb
    have ha_lt := a.isLt; omega

/-- Explicit strong odd coloring of `onePointUnionPair G₁ G₂ x₁ x₂` using `k₁ + k₂ - 1` colors. -/
def onePointUnionPairFinColoring {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}
    {k₁ k₂ : ℕ} (c₁ : V₁ → Fin k₁) (c₂ : V₂ → Fin k₂) :
    GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂) → Fin (k₁ + k₂ - 1) :=
  let hk₁ : 0 < k₁ := Fin.pos (c₁ x₁); let hk₂ : 0 < k₂ := Fin.pos (c₂ x₂)
  let c₁' : V₁ → Fin (k₁ + k₂ - 1) := fun v ↦
    ⟨(Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).1,
      by have := (Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).isLt; omega⟩
  let c₂' : V₂ → Fin (k₁ + k₂ - 1) := fun w ↦
    let j := Equiv.swap (c₂ x₂) ⟨0, hk₂⟩ (c₂ w)
    if j.1 = 0 then ⟨0, by omega⟩ else ⟨k₁ - 1 + j.1, by have := j.isLt; omega⟩
  have hbase : c₁' x₁ = c₂' x₂ := by
    apply Fin.ext; simp only [c₁', c₂', Equiv.swap_apply_left]; simp
  onePointUnionPairColoring c₁' c₂' hbase

lemma onePointUnionPairFinColoring_def {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ} (c₁ : V₁ → Fin k₁) (c₂ : V₂ → Fin k₂) :
    onePointUnionPairFinColoring (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) c₁ c₂ =
      let hk₁ : 0 < k₁ := Fin.pos (c₁ x₁); let hk₂ : 0 < k₂ := Fin.pos (c₂ x₂)
      onePointUnionPairColoring
        (fun v ↦ ⟨(Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).1,
          by have := (Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).isLt; omega⟩)
        (fun w ↦
          let j := Equiv.swap (c₂ x₂) ⟨0, hk₂⟩ (c₂ w)
          if j.1 = 0 then ⟨0, by omega⟩
          else ⟨k₁ - 1 + j.1, by have := j.isLt; omega⟩)
        (Fin.ext (by simp [Equiv.swap_apply_left])) := rfl

@[simp, grind =] lemma onePointUnionPairFinColoring_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ} (c₁ : V₁ → Fin k₁) (c₂ : V₂ → Fin k₂) (v : V₁) :
    onePointUnionPairFinColoring (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) c₁ c₂
        (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) v) =
      let hk₁ : 0 < k₁ := Fin.pos (c₁ x₁)
      ⟨(Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).1, by
        have := Fin.pos (c₂ x₂)
        have := (Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).isLt
        omega⟩ := rfl

@[simp, grind =] lemma onePointUnionPairFinColoring_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ} (c₁ : V₁ → Fin k₁) (c₂ : V₂ → Fin k₂) (w : V₂) :
    onePointUnionPairFinColoring (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) c₁ c₂
        (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) w) =
      let hk₂ : 0 < k₂ := Fin.pos (c₂ x₂)
      let j := Equiv.swap (c₂ x₂) ⟨0, hk₂⟩ (c₂ w)
      if j.1 = 0 then ⟨0, by have := Fin.pos (c₁ x₁); omega⟩
      else ⟨k₁ - 1 + j.1, by have := Fin.pos (c₁ x₁); have := j.isLt; omega⟩ := rfl

/-- `onePointUnionPairFinColoring c₁ c₂` is a strong odd coloring of `onePointUnionPair`. -/
theorem isStrongOddColoring_onePointUnionPairFinColoring {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ} {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsStrongOddColoring
      (onePointUnionPairFinColoring (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) c₁ c₂) := by
  let hk₁ : 0 < k₁ := Fin.pos (c₁ x₁); let hk₂ : 0 < k₂ := Fin.pos (c₂ x₂)
  have hc₁' : G₁.IsStrongOddColoring (fun v ↦
      (⟨(Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).1, by
          have := (Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ v)).isLt; omega⟩ : Fin (k₁ + k₂ - 1))) :=
    PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective
      (PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc₁ (Equiv.swap _ _).injective)
      (pairShiftLeft_inj (by omega))
  have hc₂' : G₂.IsStrongOddColoring (fun w ↦
      (if (Equiv.swap (c₂ x₂) ⟨0, hk₂⟩ (c₂ w)).1 = 0 then ⟨0, by omega⟩
       else ⟨k₁ - 1 + (Equiv.swap (c₂ x₂) ⟨0, hk₂⟩ (c₂ w)).1,
        by have := (Equiv.swap (c₂ x₂) ⟨0, hk₂⟩ (c₂ w)).isLt; omega⟩ : Fin (k₁ + k₂ - 1))) :=
    PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective
      (PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc₂ (Equiv.swap _ _).injective)
      (pairShiftRight_inj hk₁ le_rfl)
  rw [onePointUnionPairFinColoring_def]
  refine IsStrongOddColoring.onePointUnionPair hc₁' hc₂'
    (Fin.ext (by simp [Equiv.swap_apply_left])) fun u v hu hv ↦ ?_
  have hne₁ : Equiv.swap (c₁ x₁) ⟨0, hk₁⟩ (c₁ u) ≠ ⟨0, hk₁⟩ := fun h ↦ hc₁.adj_ne hu
    ((Equiv.swap (c₁ x₁) ⟨0, hk₁⟩).injective (h.trans (Equiv.swap_apply_left _ _).symm)).symm
  have hne₂ : (Equiv.swap (c₂ x₂) ⟨0, hk₂⟩ (c₂ v)).1 ≠ 0 := fun h ↦ hc₂.adj_ne hv
    ((Equiv.swap (c₂ x₂) ⟨0, hk₂⟩).injective
      ((Fin.ext h).trans (Equiv.swap_apply_left _ _).symm)).symm
  exact pairShiftLeft_ne_pairShiftRight (hk := by omega) (hM := le_rfl) hne₁ hne₂

/-- Extended-natural additive bound `χ_so(G₁ ∪_{x₁~x₂} G₂) ≤ χ_so(G₁) + χ_so(G₂) - 1`. -/
theorem strongOddChromaticNumberENat_onePointUnionPair_le {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumberENat ≤
      G₁.strongOddChromaticNumberENat + G₂.strongOddChromaticNumberENat - 1 := by
  by_cases h1 : G₁.strongOddChromaticNumberENat = ⊤
  · simp [h1]
  · by_cases h2 : G₂.strongOddChromaticNumberENat = ⊤
    · simp [h2]
    · obtain ⟨c₁, hc₁⟩ :=
        (PaperLib.SimpleGraph.strongOddChromaticNumberENat_le_iff_exists_coloring G₁ _).mp
          (ENat.natCast_toNat h1).ge
      obtain ⟨c₂, hc₂⟩ :=
        (PaperLib.SimpleGraph.strongOddChromaticNumberENat_le_iff_exists_coloring G₂ _).mp
          (ENat.natCast_toNat h2).ge
      have hpos₁ : 1 ≤ G₁.strongOddChromaticNumberENat.toNat := Fin.pos (c₁ x₁)
      have hpos₂ : 1 ≤ G₂.strongOddChromaticNumberENat.toNat := Fin.pos (c₂ x₂)
      have hle := strongOddChromaticNumberENat_le_of_isStrongOddColoring
        (isStrongOddColoring_onePointUnionPairFinColoring (x₁ := x₁) (x₂ := x₂) hc₁ hc₂)
      rw [← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2, ← ENat.natCast_add, ← ENat.natCast_one,
        ← ENat.natCast_sub]
      exact hle

/-- Natural-valued additive bound `χ_so(G₁ ∪_{x₁~x₂} G₂) ≤ χ_so(G₁) + χ_so(G₂) - 1`. -/
theorem strongOddChromaticNumber_onePointUnionPair_le [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumber ≤
      G₁.strongOddChromaticNumber + G₂.strongOddChromaticNumber - 1 := by
  rw [← ENat.natCast_le_natCast,
    (onePointUnionPair G₁ G₂ x₁ x₂).coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat,
    ENat.natCast_sub, ENat.natCast_add, Nat.cast_one,
    G₁.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat,
    G₂.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact strongOddChromaticNumberENat_onePointUnionPair_le x₁ x₂

/-- Lifted coloring on `onePointUnionPower n G x` assigning `c v` on each copy. -/
def onePointUnionPowerLiftColoring {n : ℕ} {x : V} (c : V → α) :
    OnePointUnionVertex (fun _ : Fin n ↦ x) → α :=
  Quotient.lift (fun p : Σ _ : Fin n, V ↦ c p.2) fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
    rcases (onePointUnionSetoid_r_mk (fun _ : Fin n ↦ x) i j u v).mp h with
      ⟨rfl, he⟩ | ⟨hu, hv⟩
    · obtain rfl := eq_of_heq he; rfl
    · rw [hu, hv]

@[simp, grind =] lemma onePointUnionPowerLiftColoring_mk {n : ℕ} {x : V} (c : V → α)
    (i : Fin n) (v : V) :
    onePointUnionPowerLiftColoring c (onePointUnionMk (fun _ : Fin n ↦ x) i v) = c v := rfl

private lemma odd_ncard_center_of_power_coloring {n : ℕ} {G : SimpleGraph V} {x : V}
    {c : OnePointUnionVertex (fun _ : Fin n ↦ x) → α}
    (hc_piece : ∀ i : Fin n, G.IsStrongOddColoring (fun v ↦ c (onePointUnionMk _ i v)))
    (hfactor : ∀ γ : α, (∃ j : Fin n, (G.neighborSet x ∩
        (fun v ↦ c (onePointUnionMk _ j v)) ⁻¹' {γ}).Nonempty) →
      Odd (⋃ i : Fin n, onePointUnionMk (fun _ : Fin n ↦ x) i ''
        (G.neighborSet x ∩ (fun v ↦ c (onePointUnionMk _ i v)) ⁻¹' {γ})).ncard) :
    (onePointUnionPower n G x).IsStrongOddColoring c := by
  refine ⟨fun u v hadj ↦ ?_, fun v γ hne ↦ ?_⟩
  · rcases hadj with ⟨i, a, b, rfl, rfl, h⟩; exact (hc_piece i).adj_ne h
  · obtain ⟨i, a, rfl⟩ := exists_onePointUnionMk (fun _ : Fin n ↦ x) v
    by_cases ha : a = x
    · rw [ha, neighborSet_onePointUnionMk_self] at hne ⊢
      have heq : (⋃ j : Fin n, onePointUnionMk (fun _ : Fin n ↦ x) j '' G.neighborSet x) ∩
          c ⁻¹' {γ} = ⋃ j : Fin n, onePointUnionMk (fun _ : Fin n ↦ x) j ''
            (G.neighborSet x ∩ (fun w ↦ c (onePointUnionMk _ j w)) ⁻¹' {γ}) := by
        rw [Set.iUnion_inter]
        exact Set.iUnion_congr fun j ↦ image_inter_preimage _ _ c _ γ (fun _ ↦ rfl)
      rw [heq] at hne ⊢
      rcases hne with ⟨_, hz⟩; rw [Set.mem_iUnion] at hz
      rcases hz with ⟨j, u, hu, -⟩; exact hfactor γ ⟨j, u, hu⟩
    · rw [neighborSet_onePointUnionMk_ne _ _ ha,
        image_inter_preimage (onePointUnionMk _ i) _ c _ γ (fun _ ↦ rfl)] at hne ⊢
      rw [Set.ncard_image_of_injective _ (onePointUnionMk_injective _ i)]
      rcases hne with ⟨_, u, ⟨hu, hcu⟩, rfl⟩; exact (hc_piece i).2 a γ ⟨u, hu, hcu⟩

private lemma odd_ncard_iUnion_copies {n : ℕ} {G : SimpleGraph V} {x : V} {S : Set V}
    (hodd : Odd S.ncard) (p : Fin n → Prop) [DecidablePred p]
    (hcard_p : Odd (Fintype.card {i : Fin n // p i})) (hsub : S ⊆ G.neighborSet x) :
    Odd (⋃ i : Fin n, if p i then onePointUnionMk (fun _ : Fin n ↦ x) i '' S else ∅).ncard := by
  classical
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by rcases hodd with ⟨m, hm⟩; omega)
  let f : Fin n → Set (OnePointUnionVertex (fun _ : Fin n ↦ x)) := fun i ↦
    if p i then onePointUnionMk (fun _ : Fin n ↦ x) i '' S else ∅
  have hf_fin : ∀ i : Fin n, (f i).Finite := fun i ↦ by
    dsimp [f]; split_ifs
    · exact hfin.image _
    · exact Set.finite_empty
  have hU_fin : (⋃ i : Fin n, f i).Finite := Set.finite_iUnion hf_fin
  rw [Set.ncard_eq_toFinset_card _ hU_fin,
    show hU_fin.toFinset = Finset.univ.biUnion fun i ↦ (hf_fin i).toFinset from by ext; simp,
    Finset.card_biUnion]
  · have hsum : ∑ i : Fin n, (hf_fin i).toFinset.card =
        ∑ i : Fin n, (if p i then S.ncard else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Set.ncard_eq_toFinset_card _ (hf_fin i)]; dsimp [f]
        split_ifs <;> [exact Set.ncard_image_of_injective S (onePointUnionMk_injective _ i);
          exact Set.ncard_empty _]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype]
    exact hcard_p.mul hodd
  · intro i _ j _ hij; dsimp only [Function.onFun]
    rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    dsimp only [f]; split_ifs
    · exact (disjoint_onePointUnionMk_image_neighborSet (fun _ : Fin n ↦ G)
        (fun _ ↦ x) hij).mono (Set.image_mono hsub) (Set.image_mono hsub)
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left

/-- **Odd homogeneous power theorem**: for odd `n`, `onePointUnionPowerLiftColoring c` is a
strong odd coloring of `onePointUnionPower n G x`. -/
theorem IsStrongOddColoring.onePointUnionPower_of_odd {n : ℕ} (hn : Odd n)
    {G : SimpleGraph V} {x : V} {c : V → α} (hc : G.IsStrongOddColoring c) :
    (onePointUnionPower n G x).IsStrongOddColoring (onePointUnionPowerLiftColoring c) := by
  refine odd_ncard_center_of_power_coloring (fun _ ↦ hc) fun γ ⟨_, u, hu, hcu⟩ ↦ ?_
  have hodd : Odd (G.neighborSet x ∩ c ⁻¹' {γ}).ncard := hc.2 x γ ⟨u, hu, hcu⟩
  have hcard : Odd (Fintype.card {i : Fin n // True}) := by
    simpa [Fintype.card_subtype_true] using hn
  simpa using odd_ncard_iUnion_copies (n := n) (G := G) (x := x) hodd (fun _ ↦ True) hcard
    Set.inter_subset_left

/-- Extended-natural odd homogeneous power bound: `χ_so(I_x^n(G)) ≤ χ_so(G)` for odd `n`. -/
theorem strongOddChromaticNumberENat_onePointUnionPower_le_of_odd {n : ℕ} (hn : Odd n)
    (G : SimpleGraph V) (x : V) :
    (onePointUnionPower n G x).strongOddChromaticNumberENat ≤ G.strongOddChromaticNumberENat := by
  by_cases h : G.strongOddChromaticNumberENat = ⊤
  · simp [h]
  · obtain ⟨c, hc⟩ :=
      (PaperLib.SimpleGraph.strongOddChromaticNumberENat_le_iff_exists_coloring G _).mp
        (ENat.natCast_toNat h).ge
    have hle := strongOddChromaticNumberENat_le_of_isStrongOddColoring
      (IsStrongOddColoring.onePointUnionPower_of_odd hn hc (x := x))
    rwa [ENat.natCast_toNat h] at hle

/-- Natural-valued odd homogeneous power bound for finite graphs. -/
theorem strongOddChromaticNumber_onePointUnionPower_le_of_odd [Finite V] {n : ℕ} (hn : Odd n)
    (G : SimpleGraph V) (x : V) :
    (onePointUnionPower n G x).strongOddChromaticNumber ≤ G.strongOddChromaticNumber := by
  rw [← ENat.natCast_le_natCast,
    (onePointUnionPower n G x).coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat,
    G.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact strongOddChromaticNumberENat_onePointUnionPower_le_of_odd hn G x

/-- Explicit strong odd coloring of `onePointUnionPower n G x` using `2 * k - 1` colors for even
`n` from `c : V → Fin k`. -/
def onePointUnionPowerEvenColoring {n k : ℕ} {x : V} (c : V → Fin k) :
    OnePointUnionVertex (fun _ : Fin n ↦ x) → Fin (2 * k - 1) :=
  let hk : 0 < k := Fin.pos (c x)
  let c₀ := Equiv.swap (c x) ⟨0, hk⟩ ∘ c
  let c₁ : V → Fin (2 * k - 1) := fun v ↦ ⟨(c₀ v).1, by have := (c₀ v).isLt; omega⟩
  let c₂ : V → Fin (2 * k - 1) := fun v ↦
    if (c₀ v).1 = 0 then ⟨0, by omega⟩ else ⟨k - 1 + (c₀ v).1, by have := (c₀ v).isLt; omega⟩
  Quotient.lift (fun ⟨i, v⟩ ↦ if i.1 = 0 then c₁ v else c₂ v) fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
    rcases (onePointUnionSetoid_r_mk (fun _ : Fin n ↦ x) i j u v).mp h with
      ⟨rfl, he⟩ | ⟨hu, hv⟩
    · obtain rfl := eq_of_heq he; rfl
    · have hc₀ : c₀ x = ⟨0, hk⟩ := Equiv.swap_apply_left (c x) ⟨0, hk⟩
      have h1 : c₁ x = ⟨0, by omega⟩ := Fin.ext (by simp [c₁, hc₀])
      have h2 : c₂ x = ⟨0, by omega⟩ := Fin.ext (by simp [c₂, hc₀])
      change (if i.1 = 0 then c₁ u else c₂ u) = if j.1 = 0 then c₁ v else c₂ v
      rw [hu, hv]; split_ifs <;> simp [h1, h2]

lemma onePointUnionPowerEvenColoring_def {n k : ℕ} {x : V} (c : V → Fin k)
    (u : OnePointUnionVertex (fun _ : Fin n ↦ x)) :
    onePointUnionPowerEvenColoring c u =
      let hk : 0 < k := Fin.pos (c x)
      let c₀ := Equiv.swap (c x) ⟨0, hk⟩ ∘ c
      let c₁ : V → Fin (2 * k - 1) := fun v ↦ ⟨(c₀ v).1, by have := (c₀ v).isLt; omega⟩
      let c₂ : V → Fin (2 * k - 1) := fun v ↦
        if (c₀ v).1 = 0 then ⟨0, by omega⟩ else ⟨k - 1 + (c₀ v).1, by have := (c₀ v).isLt; omega⟩
      Quotient.lift (fun ⟨i, v⟩ ↦ if i.1 = 0 then c₁ v else c₂ v) (fun ⟨i, a⟩ ⟨j, b⟩ h ↦ by
        rcases (onePointUnionSetoid_r_mk (fun _ : Fin n ↦ x) i j a b).mp h with
          ⟨rfl, he⟩ | ⟨ha, hb⟩
        · obtain rfl := eq_of_heq he; rfl
        · have hc₀ : c₀ x = ⟨0, hk⟩ := Equiv.swap_apply_left (c x) ⟨0, hk⟩
          have h1 : c₁ x = ⟨0, by omega⟩ := Fin.ext (by simp [c₁, hc₀])
          have h2 : c₂ x = ⟨0, by omega⟩ := Fin.ext (by simp [c₂, hc₀])
          change (if i.1 = 0 then c₁ a else c₂ a) = if j.1 = 0 then c₁ b else c₂ b
          rw [ha, hb]; split_ifs <;> simp [h1, h2]) u := rfl

@[simp, grind =] lemma onePointUnionPowerEvenColoring_mk {n k : ℕ} {x : V} (c : V → Fin k)
    (i : Fin n) (v : V) :
    onePointUnionPowerEvenColoring c (onePointUnionMk (fun _ : Fin n ↦ x) i v) =
      let c₀ := Equiv.swap (c x) ⟨0, Fin.pos (c x)⟩ (c v)
      if i.1 = 0 then ⟨c₀.1, by have := c₀.isLt; omega⟩
      else if c₀.1 = 0 then ⟨0, by have := Fin.pos (c x); omega⟩
      else ⟨k - 1 + c₀.1, by have := c₀.isLt; omega⟩ := rfl

/-- **Even homogeneous power theorem**: `onePointUnionPowerEvenColoring c` is a strong odd
coloring of `onePointUnionPower n G x` for even `n`. -/
theorem isStrongOddColoring_onePointUnionPower_of_even {n k : ℕ} (hn : Even n)
    {G : SimpleGraph V} {x : V} {c : V → Fin k} (hc : G.IsStrongOddColoring c) :
    (onePointUnionPower n G x).IsStrongOddColoring (onePointUnionPowerEvenColoring c) := by
  let hk : 0 < k := Fin.pos (c x); let c₀ := Equiv.swap (c x) ⟨0, hk⟩ ∘ c
  let c₁ : V → Fin (2 * k - 1) := fun v ↦ ⟨(c₀ v).1, by have := (c₀ v).isLt; omega⟩
  let c₂ : V → Fin (2 * k - 1) := fun v ↦
    if (c₀ v).1 = 0 then ⟨0, by omega⟩ else ⟨k - 1 + (c₀ v).1, by have := (c₀ v).isLt; omega⟩
  have hc₀ : G.IsStrongOddColoring c₀ :=
    PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc (Equiv.swap _ _).injective
  have hc₁ : G.IsStrongOddColoring c₁ :=
    PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc₀ (pairShiftLeft_inj (by omega))
  have hc₂ : G.IsStrongOddColoring c₂ :=
    PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc₀ (pairShiftRight_inj hk (by omega))
  have hpiece_eq : ∀ i : Fin n,
      (fun v ↦ onePointUnionPowerEvenColoring c (onePointUnionMk (fun _ : Fin n ↦ x) i v)) =
        if i.1 = 0 then c₁ else c₂ := fun i ↦ by
    split_ifs with hi <;> funext v <;>
      · change (if i.1 = 0 then c₁ v else c₂ v) = _; simp [hi]
  have hpiece : ∀ i : Fin n, G.IsStrongOddColoring
      (fun v ↦ onePointUnionPowerEvenColoring c (onePointUnionMk _ i v)) := fun i ↦ by
    rw [hpiece_eq i]; split_ifs <;> assumption
  refine odd_ncard_center_of_power_coloring hpiece fun γ ⟨j, u, hu, hcu⟩ ↦ ?_
  have hpos : 0 < n := Fin.pos j
  have hn_sub : Odd (n - 1) := by
    rcases hn with ⟨m, rfl⟩; cases m with | zero => omega | succ m => exact ⟨m, by omega⟩
  have hne_adj : ∀ {w : V}, G.Adj x w → (c₀ w).1 ≠ 0 := fun hw h0 ↦ hc.adj_ne hw
    ((Equiv.swap (c x) ⟨0, hk⟩).injective
      ((Fin.ext h0).trans (Equiv.swap_apply_left _ _).symm)).symm
  have hne_c12 : ∀ {w₁ w₂ : V}, G.Adj x w₁ → G.Adj x w₂ → c₁ w₁ ≠ c₂ w₂ := fun hw₁ hw₂ ↦
    pairShiftLeft_ne_pairShiftRight (hk₁ := hk) (hk := by omega) (hM := by omega)
      (fun h ↦ hne_adj hw₁ (congrArg Fin.val h)) (hne_adj hw₂)
  by_cases hj : j.1 = 0
  · have hcu' : c₁ u = γ := by rw [hpiece_eq j] at hcu; simpa [hj] using hcu
    have hdisj_c2 : G.neighborSet x ∩ c₂ ⁻¹' {γ} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun w ⟨hw, hcw⟩ ↦ hne_c12 hu hw (hcu'.trans hcw.symm)
    have hU : (⋃ i : Fin n, onePointUnionMk (fun _ : Fin n ↦ x) i ''
        (G.neighborSet x ∩ (fun v ↦ onePointUnionPowerEvenColoring c
          (onePointUnionMk (fun _ : Fin n ↦ x) i v)) ⁻¹' {γ})) =
        onePointUnionMk (fun _ : Fin n ↦ x) j '' (G.neighborSet x ∩ c₁ ⁻¹' {γ}) :=
      Set.Subset.antisymm (Set.iUnion_subset fun i ↦ by
        rw [hpiece_eq i]
        by_cases hi : i.1 = 0
        · obtain rfl : i = j := Fin.ext (hi.trans hj.symm); simp [hi]
        · simp [hi, hdisj_c2])
        (Set.subset_iUnion_of_subset j (by rw [hpiece_eq j]; simp [hj]))
    rw [hU, Set.ncard_image_of_injective _ (onePointUnionMk_injective _ j)]
    exact hc₁.2 x γ ⟨u, hu, hcu'⟩
  · have hcu' : c₂ u = γ := by rw [hpiece_eq j] at hcu; simpa [hj] using hcu
    have hdisj_c1 : G.neighborSet x ∩ c₁ ⁻¹' {γ} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun w ⟨hw, hcw⟩ ↦ hne_c12 hw hu (hcw.trans hcu'.symm)
    have hU : (⋃ i : Fin n, onePointUnionMk (fun _ : Fin n ↦ x) i ''
        (G.neighborSet x ∩ (fun v ↦ onePointUnionPowerEvenColoring c
          (onePointUnionMk (fun _ : Fin n ↦ x) i v)) ⁻¹' {γ})) =
        ⋃ i : Fin n, if i.1 ≠ 0 then
          onePointUnionMk (fun _ : Fin n ↦ x) i '' (G.neighborSet x ∩ c₂ ⁻¹' {γ}) else ∅ :=
      Set.iUnion_congr fun i ↦ by rw [hpiece_eq i]; by_cases hi : i.1 = 0 <;> simp [hi, hdisj_c1]
    have hcard_ne0 : Odd (Fintype.card {i : Fin n // i.1 ≠ 0}) := by
      have huniq : Fintype.card {i : Fin n // i.1 = 0} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, hpos⟩, rfl⟩, fun ⟨_, ha⟩ ↦ Subtype.ext (Fin.ext ha)⟩
      have h1 := Fintype.card_subtype_compl (fun i : Fin n ↦ i.1 = 0)
      rw [Fintype.card_fin, huniq] at h1; rwa [h1]
    rw [hU]
    exact odd_ncard_iUnion_copies (n := n) (G := G) (x := x) (hc₂.2 x γ ⟨u, hu, hcu'⟩)
      (fun i : Fin n ↦ i.1 ≠ 0) hcard_ne0 Set.inter_subset_left

/-- Extended-natural even homogeneous power bound: `χ_so(I_x^n(G)) ≤ 2 * χ_so(G) - 1`. -/
theorem strongOddChromaticNumberENat_onePointUnionPower_le_of_even {n : ℕ} (hn : Even n)
    (G : SimpleGraph V) (x : V) :
    (onePointUnionPower n G x).strongOddChromaticNumberENat ≤
      2 * G.strongOddChromaticNumberENat - 1 := by
  by_cases h : G.strongOddChromaticNumberENat = ⊤
  · have hmul : 2 * (⊤ : ℕ∞) = ⊤ := by simp
    simp [h, hmul]
  · obtain ⟨c, hc⟩ :=
      (PaperLib.SimpleGraph.strongOddChromaticNumberENat_le_iff_exists_coloring G _).mp
        (ENat.natCast_toNat h).ge
    have hpos : 1 ≤ G.strongOddChromaticNumberENat.toNat := Fin.pos (c x)
    have hle := strongOddChromaticNumberENat_le_of_isStrongOddColoring
      (isStrongOddColoring_onePointUnionPower_of_even hn hc (x := x))
    rw [← ENat.natCast_toNat h]; norm_cast at hle ⊢

/-- Natural-valued even homogeneous power bound for finite graphs. -/
theorem strongOddChromaticNumber_onePointUnionPower_le_of_even [Finite V] {n : ℕ} (hn : Even n)
    (G : SimpleGraph V) (x : V) :
    (onePointUnionPower n G x).strongOddChromaticNumber ≤ 2 * G.strongOddChromaticNumber - 1 := by
  rw [← ENat.natCast_le_natCast,
    (onePointUnionPower n G x).coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat,
    ENat.natCast_sub, ENat.natCast_mul, Nat.cast_ofNat, Nat.cast_one,
    G.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact strongOddChromaticNumberENat_onePointUnionPower_le_of_even hn G x

private def avoidingEmbed {k : ℕ} (x₀ : Fin k) (B : Finset (Fin k))
    {C₁ C₂ : Type*} (eA : {α : Fin k // α ∈ (Finset.univ : Finset (Fin k)) \ insert x₀ B} → C₁)
    (eB : {α : Fin k // α ∈ B} → C₂) (α : Fin k) : Fin 1 ⊕ (C₁ ⊕ C₂) :=
  if h0 : α = x₀ then Sum.inl 0
  else if hB : α ∈ B then Sum.inr (Sum.inr (eB ⟨α, hB⟩))
  else Sum.inr (Sum.inl (eA ⟨α, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ α, by simp [Finset.mem_insert, h0, hB]⟩⟩))

private lemma avoidingEmbed_injective {k : ℕ} (x₀ : Fin k) (B : Finset (Fin k)) {C₁ C₂ : Type*}
    {eA : {α : Fin k // α ∈ (Finset.univ : Finset (Fin k)) \ insert x₀ B} → C₁}
    {eB : {α : Fin k // α ∈ B} → C₂} (heA : Function.Injective eA)
    (heB : Function.Injective eB) : Function.Injective (avoidingEmbed x₀ B eA eB) := by
  intro α β h; dsimp [avoidingEmbed] at h
  split_ifs at h with hα hβ hBα hBβ hBβ <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact hα.trans hβ.symm
  · exact congrArg Subtype.val (heB h)
  · exact congrArg Subtype.val (heA h)

private lemma isStrongOddColoring_onePointUnionPair_of_avoiding_aux
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂)
    {C₁ C₂ : Type*}
    (eA₁ : {α : Fin k₁ // α ∈ (Finset.univ : Finset (Fin k₁)) \ insert (c₁ x₁) B₁} → C₁)
    (eB₁ : {α : Fin k₁ // α ∈ B₁} → C₂)
    (eA₂ : {β : Fin k₂ // β ∈ (Finset.univ : Finset (Fin k₂)) \ insert (c₂ x₂) B₂} → C₂)
    (eB₂ : {β : Fin k₂ // β ∈ B₂} → C₁)
    (heA₁ : Function.Injective eA₁) (heB₁ : Function.Injective eB₁)
    (heA₂ : Function.Injective eA₂) (heB₂ : Function.Injective eB₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsStrongOddColoring
      (onePointUnionPairColoring
        (avoidingEmbed (c₁ x₁) B₁ eA₁ eB₁ ∘ c₁)
        (Sum.map id (Equiv.sumComm C₂ C₁) ∘ avoidingEmbed (c₂ x₂) B₂ eA₂ eB₂ ∘ c₂)
        (by simp [avoidingEmbed])) := by
  have hf₁ := avoidingEmbed_injective (c₁ x₁) B₁ heA₁ heB₁
  have hf₂ := (Function.Injective.sumMap Function.injective_id
    (Equiv.sumComm C₂ C₁).injective).comp (avoidingEmbed_injective (c₂ x₂) B₂ heA₂ heB₂)
  refine IsStrongOddColoring.onePointUnionPair
    (PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc₁ hf₁)
    (PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc₂ hf₂) _ fun u v hu hv ↦ ?_
  have hne₁ : c₁ u ≠ c₁ x₁ := (hc₁.adj_ne hu).symm
  have hnotB₁ : c₁ u ∉ B₁ := hB₁ u (G₁.neighborSet_subset_closedNeighborSet x₁ hu)
  have hne₂ : c₂ v ≠ c₂ x₂ := (hc₂.adj_ne hv).symm
  have hnotB₂ : c₂ v ∉ B₂ := hB₂ v (G₂.neighborSet_subset_closedNeighborSet x₂ hv)
  simp [avoidingEmbed, hne₁, hnotB₁, hne₂, hnotB₂]

private lemma card_sdiff_insert_fin {k : ℕ} (x₀ : Fin k) (B : Finset (Fin k)) (hx₀ : x₀ ∉ B) :
    ((Finset.univ : Finset (Fin k)) \ insert x₀ B).card = k - 1 - B.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem hx₀]
  omega

private lemma exists_inj_of_finset_card_le {α β : Type*} (s : Finset α) (t : Finset β)
    (h : s.card ≤ t.card) : ∃ f : {a // a ∈ s} → {b // b ∈ t}, Function.Injective f := by
  let e₁ := Fintype.equivFin {a // a ∈ s}; let e₂ := Fintype.equivFin {b // b ∈ t}
  refine ⟨fun x ↦ e₂.symm (Fin.castLE (by simpa [Fintype.card_coe] using h) (e₁ x)), ?_⟩
  exact e₂.symm.injective.comp ((Fin.castLE_injective _).comp e₁.injective)

private lemma enat_le_of_avoiding_fintype {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ : V₁} {x₂ : V₂} {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    {c : GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂) → Fin 1 ⊕ (C₁ ⊕ C₂)}
    (hc : (onePointUnionPair G₁ G₂ x₁ x₂).IsStrongOddColoring c) {m : ℕ}
    (hm : 1 + Fintype.card C₁ + Fintype.card C₂ = m) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumberENat ≤ (m : ℕ∞) := by
  let e := Fintype.equivFin (Fin 1 ⊕ (C₁ ⊕ C₂))
  have hcard : Fintype.card (Fin 1 ⊕ (C₁ ⊕ C₂)) = m := by
    simpa [Fintype.card_sum, Fintype.card_fin, add_assoc] using hm
  have hle := strongOddChromaticNumberENat_le_of_isStrongOddColoring
    (PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective hc e.injective)
  rwa [hcard] at hle

/-- **Neighborhood-avoiding recoloring (spare-color regime)** into `Fin 1 ⊕ (B₁ ⊕ B₂)`. -/
theorem isStrongOddColoring_onePointUnionPair_of_avoiding_le
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂)
    (h12 : k₁ - 1 - B₁.card ≤ B₂.card) (h21 : k₂ - 1 - B₂.card ≤ B₁.card) :
    ∃ c : GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂) → Fin 1 ⊕ (B₁ ⊕ B₂),
      (onePointUnionPair G₁ G₂ x₁ x₂).IsStrongOddColoring c := by
  have hx₁ : c₁ x₁ ∉ B₁ := hB₁ x₁ (G₁.self_mem_closedNeighborSet x₁)
  have hx₂ : c₂ x₂ ∉ B₂ := hB₂ x₂ (G₂.self_mem_closedNeighborSet x₂)
  obtain ⟨eA₁, heA₁⟩ := exists_inj_of_finset_card_le
    ((Finset.univ : Finset (Fin k₁)) \ insert (c₁ x₁) B₁) B₂
    (by rw [card_sdiff_insert_fin (c₁ x₁) B₁ hx₁]; exact h12)
  obtain ⟨eA₂, heA₂⟩ := exists_inj_of_finset_card_le
    ((Finset.univ : Finset (Fin k₂)) \ insert (c₂ x₂) B₂) B₁
    (by rw [card_sdiff_insert_fin (c₂ x₂) B₂ hx₂]; exact h21)
  exact ⟨_, PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective
    (isStrongOddColoring_onePointUnionPair_of_avoiding_aux hc₁ hc₂ hB₁ hB₂
      eA₁ id eA₂ id heA₁ Function.injective_id heA₂ Function.injective_id)
    (Function.Injective.sumMap Function.injective_id (Equiv.sumComm B₂ B₁).injective)⟩

/-- Extended-natural spare-color neighborhood-avoiding bound: `χ_so ≤ 1 + |B₁| + |B₂|`. -/
theorem strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding_le
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂)
    (h12 : k₁ - 1 - B₁.card ≤ B₂.card) (h21 : k₂ - 1 - B₂.card ≤ B₁.card) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumberENat ≤
      (1 + B₁.card + B₂.card : ℕ) :=
  let ⟨_, hc⟩ := isStrongOddColoring_onePointUnionPair_of_avoiding_le hc₁ hc₂ hB₁ hB₂ h12 h21
  enat_le_of_avoiding_fintype hc (by simp [Fintype.card_coe, add_assoc])

/-- Natural-valued spare-color neighborhood-avoiding bound for finite graphs. -/
theorem strongOddChromaticNumber_onePointUnionPair_le_of_avoiding_le [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂)
    (h12 : k₁ - 1 - B₁.card ≤ B₂.card) (h21 : k₂ - 1 - B₂.card ≤ B₁.card) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumber ≤ 1 + B₁.card + B₂.card := by
  rw [← ENat.natCast_le_natCast,
    (onePointUnionPair G₁ G₂ x₁ x₂).coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding_le hc₁ hc₂ hB₁ hB₂ h12 h21

/-- **Neighborhood-avoiding recoloring (complementary regime)** into `Fin 1 ⊕ (A₁ ⊕ A₂)`. -/
theorem isStrongOddColoring_onePointUnionPair_of_avoiding_compl
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂)
    (h21 : B₂.card ≤ k₁ - 1 - B₁.card) (h12 : B₁.card ≤ k₂ - 1 - B₂.card) :
    ∃ c : GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂) →
        Fin 1 ⊕ (↥((Finset.univ : Finset (Fin k₁)) \ insert (c₁ x₁) B₁) ⊕
          ↥((Finset.univ : Finset (Fin k₂)) \ insert (c₂ x₂) B₂)),
      (onePointUnionPair G₁ G₂ x₁ x₂).IsStrongOddColoring c := by
  have hx₁ : c₁ x₁ ∉ B₁ := hB₁ x₁ (G₁.self_mem_closedNeighborSet x₁)
  have hx₂ : c₂ x₂ ∉ B₂ := hB₂ x₂ (G₂.self_mem_closedNeighborSet x₂)
  obtain ⟨eB₁, heB₁⟩ := exists_inj_of_finset_card_le B₁
    ((Finset.univ : Finset (Fin k₂)) \ insert (c₂ x₂) B₂)
    (by rw [card_sdiff_insert_fin (c₂ x₂) B₂ hx₂]; exact h12)
  obtain ⟨eB₂, heB₂⟩ := exists_inj_of_finset_card_le B₂
    ((Finset.univ : Finset (Fin k₁)) \ insert (c₁ x₁) B₁)
    (by rw [card_sdiff_insert_fin (c₁ x₁) B₁ hx₁]; exact h21)
  exact ⟨_, isStrongOddColoring_onePointUnionPair_of_avoiding_aux hc₁ hc₂ hB₁ hB₂
    id eB₁ id eB₂ Function.injective_id heB₁ Function.injective_id heB₂⟩

/-- Extended-natural complementary neighborhood-avoiding bound:
`χ_so ≤ k₁ + k₂ - 1 - |B₁| - |B₂|`. -/
theorem strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding_compl
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂)
    (h21 : B₂.card ≤ k₁ - 1 - B₁.card) (h12 : B₁.card ≤ k₂ - 1 - B₂.card) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumberENat ≤
      (k₁ + k₂ - 1 - B₁.card - B₂.card : ℕ) := by
  obtain ⟨c, hc⟩ :=
    isStrongOddColoring_onePointUnionPair_of_avoiding_compl hc₁ hc₂ hB₁ hB₂ h21 h12
  have hx₁ : c₁ x₁ ∉ B₁ := hB₁ x₁ (G₁.self_mem_closedNeighborSet x₁)
  have hx₂ : c₂ x₂ ∉ B₂ := hB₂ x₂ (G₂.self_mem_closedNeighborSet x₂)
  have h1le₁ : 1 + B₁.card ≤ k₁ := by
    have := (insert (c₁ x₁) B₁).card_le_univ
    rw [Fintype.card_fin, Finset.card_insert_of_notMem hx₁] at this; omega
  have h1le₂ : 1 + B₂.card ≤ k₂ := by
    have := (insert (c₂ x₂) B₂).card_le_univ
    rw [Fintype.card_fin, Finset.card_insert_of_notMem hx₂] at this; omega
  refine enat_le_of_avoiding_fintype hc ?_
  simp only [Fintype.card_coe, card_sdiff_insert_fin (c₁ x₁) B₁ hx₁,
    card_sdiff_insert_fin (c₂ x₂) B₂ hx₂]
  omega

/-- Natural-valued complementary neighborhood-avoiding bound for finite graphs. -/
theorem strongOddChromaticNumber_onePointUnionPair_le_of_avoiding_compl [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂)
    (h21 : B₂.card ≤ k₁ - 1 - B₁.card) (h12 : B₁.card ≤ k₂ - 1 - B₂.card) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumber ≤
      k₁ + k₂ - 1 - B₁.card - B₂.card := by
  rw [← ENat.natCast_le_natCast,
    (onePointUnionPair G₁ G₂ x₁ x₂).coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding_compl hc₁ hc₂ hB₁ hB₂ h21 h12

/-- **Unified four-regime neighborhood-avoiding bound** in `ℕ∞`:
`χ_so(G₁ ∪_{x₁~x₂} G₂) ≤ max(k₁, k₂, 1 + |B₁| + |B₂|, k₁ + k₂ - 1 - |B₁| - |B₂|)`. -/
theorem strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumberENat ≤
      (max k₁ (max k₂ (max (1 + B₁.card + B₂.card)
        (k₁ + k₂ - 1 - B₁.card - B₂.card))) : ℕ) := by
  have hx₁ : c₁ x₁ ∉ B₁ := hB₁ x₁ (G₁.self_mem_closedNeighborSet x₁)
  have hx₂ : c₂ x₂ ∉ B₂ := hB₂ x₂ (G₂.self_mem_closedNeighborSet x₂)
  let A₁ := (Finset.univ : Finset (Fin k₁)) \ insert (c₁ x₁) B₁
  let A₂ := (Finset.univ : Finset (Fin k₂)) \ insert (c₂ x₂) B₂
  have hA₁ : A₁.card = k₁ - 1 - B₁.card := card_sdiff_insert_fin (c₁ x₁) B₁ hx₁
  have hA₂ : A₂.card = k₂ - 1 - B₂.card := card_sdiff_insert_fin (c₂ x₂) B₂ hx₂
  have h1le₁ : 1 + B₁.card ≤ k₁ := by
    have := (insert (c₁ x₁) B₁).card_le_univ
    rw [Fintype.card_fin, Finset.card_insert_of_notMem hx₁] at this; omega
  have h1le₂ : 1 + B₂.card ≤ k₂ := by
    have := (insert (c₂ x₂) B₂).card_le_univ
    rw [Fintype.card_fin, Finset.card_insert_of_notMem hx₂] at this; omega
  let m₁ := max A₁.card B₂.card; let m₂ := max A₂.card B₁.card
  obtain ⟨eA₁, heA₁⟩ := exists_inj_of_finset_card_le A₁ (Finset.univ : Finset (Fin m₁))
    (by simp [m₁])
  obtain ⟨eB₂, heB₂⟩ := exists_inj_of_finset_card_le B₂ (Finset.univ : Finset (Fin m₁))
    (by simp [m₁])
  obtain ⟨eA₂, heA₂⟩ := exists_inj_of_finset_card_le A₂ (Finset.univ : Finset (Fin m₂))
    (by simp [m₂])
  obtain ⟨eB₁, heB₁⟩ := exists_inj_of_finset_card_le B₁ (Finset.univ : Finset (Fin m₂))
    (by simp [m₂])
  have hcol := isStrongOddColoring_onePointUnionPair_of_avoiding_aux hc₁ hc₂ hB₁ hB₂
    (fun a ↦ (eA₁ a).1) (fun a ↦ (eB₁ a).1) (fun b ↦ (eA₂ b).1) (fun b ↦ (eB₂ b).1)
    (Subtype.val_injective.comp heA₁) (Subtype.val_injective.comp heB₁)
    (Subtype.val_injective.comp heA₂) (Subtype.val_injective.comp heB₂)
  refine enat_le_of_avoiding_fintype hcol ?_
  simp only [Fintype.card_fin, m₁, m₂, hA₁, hA₂]; omega

/-- Natural-valued unified four-regime neighborhood-avoiding bound for finite graphs. -/
theorem strongOddChromaticNumber_onePointUnionPair_le_of_avoiding [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {k₁ k₂ : ℕ}
    {c₁ : V₁ → Fin k₁} {c₂ : V₂ → Fin k₂}
    (hc₁ : G₁.IsStrongOddColoring c₁) (hc₂ : G₂.IsStrongOddColoring c₂)
    {B₁ : Finset (Fin k₁)} {B₂ : Finset (Fin k₂)}
    (hB₁ : ∀ v ∈ G₁.closedNeighborSet x₁, c₁ v ∉ B₁)
    (hB₂ : ∀ v ∈ G₂.closedNeighborSet x₂, c₂ v ∉ B₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).strongOddChromaticNumber ≤
      max k₁ (max k₂ (max (1 + B₁.card + B₂.card) (k₁ + k₂ - 1 - B₁.card - B₂.card))) := by
  rw [← ENat.natCast_le_natCast,
    (onePointUnionPair G₁ G₂ x₁ x₂).coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact strongOddChromaticNumberENat_onePointUnionPair_le_of_avoiding hc₁ hc₂ hB₁ hB₂

end StrongOddColoringBounds

/-! ### 2. Strong Odd Sharpness and Negative Witnesses -/

section StrongOddWitnesses

/-- The complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) has strong odd chromatic number `2`. -/
theorem strongOddChromaticNumber_top_fin2 :
    (⊤ : SimpleGraph (Fin 2)).strongOddChromaticNumber = 2 := by
  rw [PaperLib.SimpleGraph.strongOddChromaticNumber_top, Fintype.card_fin]

/-- **Sharpness witness for binary additive bound**: `χ_so(K₂ ∪_{0~0} K₂) = 3 = 2 + 2 - 1`. -/
theorem strongOddChromaticNumber_onePointUnionPair_top_fin2 :
    (onePointUnionPair (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
      0 0).strongOddChromaticNumber = 3 := by
  let G := onePointUnionPair (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0
  have hup : G.strongOddChromaticNumber ≤ 3 := by
    have h := strongOddChromaticNumber_onePointUnionPair_le
      (G₁ := (⊤ : SimpleGraph (Fin 2))) (G₂ := (⊤ : SimpleGraph (Fin 2))) 0 0
    rw [strongOddChromaticNumber_top_fin2] at h; omega
  refine le_antisymm hup ?_
  change 3 ≤ G.strongOddChromaticNumber
  obtain ⟨c, hc⟩ := G.exists_isStrongOddColoring_strongOddChromaticNumber
  let φ := onePointUnionPairIso (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0
  let u₀ := gluingInl φ 0; let u₁ := gluingInl φ 1; let u₂ := gluingInr φ 1
  have h01 : G.Adj u₀ u₁ := (glue_adj_inl_inl _ 0 1).mpr (by decide)
  have h02 : G.Adj u₀ u₂ := by
    dsimp [u₀, u₂]; rw [gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr]; decide
  have hne01 := hc.adj_ne h01; have hne02 := hc.adj_ne h02
  have hne12 : c u₁ ≠ c u₂ := fun heq ↦ by
    have hnb : G.neighborSet u₀ = {u₁, u₂} := by
      dsimp [u₀]; rw [neighborSet_onePointUnionPair_basepoint]; ext z
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ z
      · simp only [Set.mem_union, Set.mem_image, mem_neighborSet, top_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        fin_cases a <;> simp [u₁, u₂, φ]
      · simp only [Set.mem_union, Set.mem_image, mem_neighborSet, top_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        fin_cases b <;> simp [u₁, u₂, φ]
    have hinter : G.neighborSet u₀ ∩ c ⁻¹' {c u₁} = {u₁, u₂} := by
      rw [hnb]; ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun hz ↦ hz ▸ rfl) (fun hz ↦ hz ▸ heq.symm)⟩⟩
    have hodd := hc.2 u₀ (c u₁) ⟨u₁, h01, rfl⟩
    have h12 : u₁ ≠ u₂ := by simp [u₁, u₂]
    rw [hinter, Set.ncard_pair h12] at hodd
    exact Nat.not_odd_iff_even.mpr even_two hodd
  by_contra hlt
  have hle : G.strongOddChromaticNumber ≤ 2 := by omega
  have h0 : (c u₀).1 < 2 := lt_of_lt_of_le (c u₀).isLt hle
  have h1 : (c u₁).1 < 2 := lt_of_lt_of_le (c u₁).isLt hle
  have h2 : (c u₂).1 < 2 := lt_of_lt_of_le (c u₂).isLt hle
  have hv01 : (c u₀).1 ≠ (c u₁).1 := fun h ↦ hne01 (Fin.ext h)
  have hv02 : (c u₀).1 ≠ (c u₂).1 := fun h ↦ hne02 (Fin.ext h)
  have hv12 : (c u₁).1 ≠ (c u₂).1 := fun h ↦ hne12 (Fin.ext h)
  omega

/-- **Negative center-parity witness (binary union)**: proper $2$-coloring of `K₂ ∪_{0~0} K₂`
failing `IsStrongOddColoring`. -/
theorem exists_not_isStrongOddColoring_onePointUnionPair_nontrivial :
    ∃ (G : SimpleGraph (GluingVertex (onePointUnionPairIso
        (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0)))
      (c : GluingVertex (onePointUnionPairIso
        (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0) → Fin 2),
      Nontrivial (GluingVertex (onePointUnionPairIso
        (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0)) ∧
      (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧ ¬ G.IsStrongOddColoring c := by
  let G := onePointUnionPair (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0
  let c : GluingVertex (onePointUnionPairIso
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0) → Fin 2 :=
    onePointUnionPairColoring id id rfl
  refine ⟨G, c, nontrivial_onePointUnionPair_top_fin2, fun u v hadj ↦ ?_, fun hc ↦ ?_⟩
  · rw [glue_adj_def] at hadj
    rcases hadj with ⟨a₁, a₂, rfl, rfl, h⟩ | ⟨b₁, b₂, rfl, rfl, h⟩ <;> exact h.ne
  · have hodd := hc.2 (gluingInl _ 0) 1
      ⟨gluingInl _ 1, (glue_adj_inl_inl _ 0 1).mpr (by decide), rfl⟩
    have hinter : G.neighborSet (gluingInl _ 0) ∩ c ⁻¹' {1} = {gluingInl _ 1, gluingInr _ 1} := by
      rw [neighborSet_onePointUnionPair_basepoint]; ext z
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ z
      · simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_image, mem_neighborSet, top_adj,
          Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, c]
        fin_cases a <;> simp
      · simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_image, mem_neighborSet, top_adj,
          Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, c]
        fin_cases b <;> simp
    have hne : (gluingInl (onePointUnionPairIso (⊤ : SimpleGraph (Fin 2))
        (⊤ : SimpleGraph (Fin 2)) 0 0) 1) ≠ gluingInr _ 1 := by simp
    rw [hinter, Set.ncard_pair hne] at hodd
    exact Nat.not_odd_iff_even.mpr even_two hodd

/-- **Negative parity-sharpness witness (even homogeneous power)** for `onePointUnionPower 2`. -/
theorem exists_not_isStrongOddColoring_onePointUnionPower_two_nontrivial :
    ∃ (c : OnePointUnionVertex (fun _ : Fin 2 ↦ (0 : Fin 2)) → Fin 2),
      Nontrivial (OnePointUnionVertex (fun _ : Fin 2 ↦ (0 : Fin 2))) ∧
      (∀ ⦃u v⦄, (onePointUnionPower 2 (⊤ : SimpleGraph (Fin 2)) 0).Adj u v → c u ≠ c v) ∧
      ¬ (onePointUnionPower 2 (⊤ : SimpleGraph (Fin 2)) 0).IsStrongOddColoring c := by
  let x : Fin 2 → Fin 2 := fun _ ↦ 0
  let G := onePointUnionPower 2 (⊤ : SimpleGraph (Fin 2)) 0
  let c : OnePointUnionVertex x → Fin 2 := onePointUnionPowerLiftColoring id
  refine ⟨c, ⟨⟨onePointUnionMk x 0 0, onePointUnionMk x 0 1, by simp⟩⟩,
    fun u v hadj ↦ ?_, fun hc ↦ ?_⟩
  · rcases hadj with ⟨i, a, b, rfl, rfl, h⟩; exact h.ne
  · have h1 : G.Adj (onePointUnionCenter x) (onePointUnionMk x 0 1) := by
      rw [onePointUnion_adj_center_mk_iff]; decide
    have hodd := hc.2 (onePointUnionCenter x) 1 ⟨onePointUnionMk x 0 1, h1, rfl⟩
    have hinter : G.neighborSet (onePointUnionCenter x) ∩ c ⁻¹' {1} =
        {onePointUnionMk x 0 1, onePointUnionMk x 1 1} := by
      rw [neighborSet_onePointUnionMk_center]; ext z
      obtain ⟨j, b, rfl⟩ := exists_onePointUnionMk x z
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, mem_neighborSet, top_adj,
        Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, c]
      fin_cases j <;> fin_cases b <;> simp [x]
    have hne : onePointUnionMk x 0 1 ≠ onePointUnionMk x 1 1 := by simp [x]
    rw [hinter, Set.ncard_pair hne] at hodd
    exact Nat.not_odd_iff_even.mpr even_two hodd

/-- **Odd homogeneous power witness**: `χ_so(I₀³(K₂)) = 2 = χ_so(K₂)`. -/
theorem strongOddChromaticNumber_onePointUnionPower_three_top_fin2 :
    (onePointUnionPower 3 (⊤ : SimpleGraph (Fin 2)) 0).strongOddChromaticNumber = 2 := by
  let G := onePointUnionPower 3 (⊤ : SimpleGraph (Fin 2)) 0
  have hup : G.strongOddChromaticNumber ≤ 2 := by
    have h := strongOddChromaticNumber_onePointUnionPower_le_of_odd
      (by decide : Odd 3) (⊤ : SimpleGraph (Fin 2)) 0
    rwa [strongOddChromaticNumber_top_fin2] at h
  refine le_antisymm hup ?_
  change 2 ≤ G.strongOddChromaticNumber
  obtain ⟨c, hc⟩ := G.exists_isStrongOddColoring_strongOddChromaticNumber
  have hadj : G.Adj (onePointUnionMk _ 0 0) (onePointUnionMk _ 0 1) :=
    (onePointUnion_adj_mk_mk _ _ 0 0 1).mpr (by decide)
  have hne := hc.adj_ne hadj
  by_contra hlt
  have hle : G.strongOddChromaticNumber ≤ 1 := by omega
  have h0 : (c (onePointUnionMk _ 0 0)).1 < 1 := lt_of_lt_of_le (c _).isLt hle
  have h1 : (c (onePointUnionMk _ 0 1)).1 < 1 := lt_of_lt_of_le (c _).isLt hle
  have hv : (c (onePointUnionMk _ 0 0)).1 ≠ (c (onePointUnionMk _ 0 1)).1 := fun h ↦ hne (Fin.ext h)
  omega

/-- **Nontrivial neighborhood-avoiding recoloring witness**: gluing two $3$-vertex paths
`pathGraph 3` colored with `3` colors avoiding `{2}` on `N[0]` achieves `χ_so ≤ 3 < 5`. -/
theorem exists_strongOddChromaticNumber_onePointUnionPair_avoiding_witness :
    Nontrivial (GluingVertex (onePointUnionPairIso (pathGraph 3) (pathGraph 3) 0 0)) ∧
    (onePointUnionPair (pathGraph 3) (pathGraph 3) 0 0).strongOddChromaticNumber ≤ 3 := by
  have hc : (pathGraph 3).IsStrongOddColoring (id : Fin 3 → Fin 3) :=
    IsStrongOddColoring.of_injective (pathGraph 3) Function.injective_id
  have hB : ∀ v ∈ (pathGraph 3).closedNeighborSet 0,
      (id : Fin 3 → Fin 3) v ∉ ({2} : Finset (Fin 3)) := fun v hv ↦ by
    rw [mem_closedNeighborSet] at hv
    fin_cases v
    · simp
    · simp
    · exfalso; rcases hv with h | h
      · exact absurd h (by decide)
      · rw [pathGraph_adj] at h; simp at h
  have hle := strongOddChromaticNumber_onePointUnionPair_le_of_avoiding_le hc hc hB hB
    (by simp) (by simp)
  simp only [Finset.card_singleton] at hle
  exact ⟨⟨⟨gluingInl _ 0, gluingInl _ 1, fun h ↦ by simp at h⟩⟩, hle⟩

end StrongOddWitnesses

end SimpleGraph

end
