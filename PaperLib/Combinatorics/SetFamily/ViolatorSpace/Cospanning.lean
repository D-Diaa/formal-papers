module

public import PaperLib.Combinatorics.SetFamily.ViolatorSpace.Basic

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Cospanning Equivalence Relation Characterizations of Violator and Co-Violator Spaces

This module proves the relational characterizations of finite violator spaces and finite
co-violator spaces via Korte–Lovász–Schrader cospanning equivalence relations on `E.powerset`
(Kempner–Levit, 2021):

1. **Violator spaces**: an equivalence relation `R : Setoid E.powerset` is the cospanning relation
   `PaperLib.Finset.cospanningSetoid E φ` of a violator operator `φ` on `E` if and only if `R`
   satisfies **R1** (union closure: `R X Y → R X (X ∪ Y)`) and **R2** (order-convexity:
   `X ⊆ Y ⊆ Z → R X Z → R X Y`). Moreover, the violator operator realizing `R` is uniquely
   determined on `E.powerset` as the classwise union `PaperLib.Finset.maxInSetoidClass E R`.
2. **Co-violator spaces**: an equivalence relation `R : Setoid E.powerset` is the cospanning
   relation `PaperLib.Finset.cospanningSetoid E c` of a co-violator operator `c` on `E` if and
   only if `R` satisfies **R3** (intersection closure: `R X Y → R X (X ∩ Y)`) and **R2**
   (order-convexity). Moreover, the co-violator operator realizing `R` is uniquely determined on
   `E.powerset` as the classwise intersection `PaperLib.Finset.minInSetoidClass E R`.

## Main definitions

- `PaperLib.Finset.IsOrderConvexSetoid`: order-convexity (**R2**) for `Setoid E.powerset`.
- `PaperLib.Finset.IsUnionClosedSetoid`: union closure (**R1**) for `Setoid E.powerset`.
- `PaperLib.Finset.IsInterClosedSetoid`: intersection closure (**R3**) for `Setoid E.powerset`.
- `PaperLib.Finset.maxInSetoidClass`: canonical maximum-element reconstruction of a violator
  operator from a union-closed, order-convex equivalence relation on `E.powerset`.
- `PaperLib.Finset.minInSetoidClass`: canonical minimum-element reconstruction of a co-violator
  operator from an intersection-closed, order-convex equivalence relation on `E.powerset`.

## Main results

- `PaperLib.Finset.IsViolatorOp.eq_on_of_cospanningSetoid_eq`,
  `PaperLib.Finset.IsCoViolatorOp.eq_on_of_cospanningSetoid_eq`: uniqueness on `E.powerset` of the
  violator or co-violator operator realizing a cospanning equivalence relation.
- `PaperLib.Finset.cospanningSetoid_maxInSetoidClass`,
  `PaperLib.Finset.isViolatorOp_maxInSetoidClass`,
  `PaperLib.Finset.exists_isViolatorOp_cospanningSetoid_eq_iff`: cospanning characterization of
  finite violator spaces via **R1** and **R2**.
- `PaperLib.Finset.cospanningSetoid_minInSetoidClass`,
  `PaperLib.Finset.isCoViolatorOp_minInSetoidClass`,
  `PaperLib.Finset.exists_isCoViolatorOp_cospanningSetoid_eq_iff`: cospanning characterization of
  finite co-violator spaces via **R3** and **R2**.

## References

- B. Korte, L. Lovász, and R. Schrader, *Greedoids*, Algorithms and Combinatorics, vol. 4,
  Springer, Berlin, 1991, `doi:10.1007/978-3-642-58191-5`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 2011,
  `doi:10.1017/cbo9781139058520`.
- B. Gärtner, J. Matoušek, L. Rüst, and P. Škovroň, *Violator spaces: Structure and algorithms*,
  Discrete Appl. Math. **156** (2008), 2124–2141, `doi:10.1016/j.dam.2007.08.048`.
- K. V. Adaricheva, V. A. Gorbunov, and V. I. Tumanov, *Join-semidistributive lattices and convex
  geometries*, Adv. Math. (2003), `doi:10.1016/s0001-8708(02)00011-7`.
- P. H. Edelman and R. E. Jamison, *The theory of convex geometries*, Geom. Dedicata **19** (1985),
  247–270, `doi:10.1007/bf00149365`.
- B. L. Dietrich, *A circuit set characterization of antimatroids*, J. Combin. Theory Ser. B (1987),
  `doi:10.1016/0095-8956(87)90007-4`.
-/

public section

namespace PaperLib.Finset

open _root_.Finset hiding sdiff_sdiff_eq_self

variable {α : Type*}

/-! ### Order-Convexity and Uniqueness Without `DecidableEq` -/

section OrderConvexAndUniqueness

/-- Property **R2** (order-convexity) for an equivalence relation `R : Setoid E.powerset`: whenever
`X ⊆ Y ⊆ Z` in `E.powerset` satisfy `R X Z`, we have `R X Y`. -/
@[expose]
def IsOrderConvexSetoid (E : Finset α) (R : Setoid E.powerset) : Prop :=
  ∀ ⦃X Y Z : E.powerset⦄, X.1 ⊆ Y.1 → Y.1 ⊆ Z.1 → R.r X Z → R.r X Y

/-- Characterization of `PaperLib.Finset.IsOrderConvexSetoid`. -/
theorem isOrderConvexSetoid_iff {E : Finset α} {R : Setoid E.powerset} :
    IsOrderConvexSetoid E R ↔
      ∀ ⦃X Y Z : E.powerset⦄, X.1 ⊆ Y.1 → Y.1 ⊆ Z.1 → R.r X Z → R.r X Y :=
  Iff.rfl

/-- Necessity of **R2** for violator spaces: `cospanningSetoid E φ` is order-convex. -/
theorem IsViolatorOp.isOrderConvexSetoid_cospanningSetoid {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) :
    IsOrderConvexSetoid E (cospanningSetoid E φ) := by
  intro X Y Z hXY hYZ hXZ
  exact (hφ.convexity (mem_powerset.mp Z.2) hXY hYZ hXZ).symm

/-- Necessity of **R2** for co-violator spaces: `cospanningSetoid E c` is order-convex. -/
theorem IsCoViolatorOp.isOrderConvexSetoid_cospanningSetoid {E : Finset α}
    {c : Finset α → Finset α} (hc : IsCoViolatorOp E c) :
    IsOrderConvexSetoid E (cospanningSetoid E c) := by
  intro X Y Z hXY hYZ hXZ
  exact (hc.coConvexity (mem_powerset.mp Z.2) hXY hYZ hXZ).symm

/-- Uniqueness of the violator operator realizing a cospanning equivalence relation: if two violator
operators `φ₁, φ₂` on `E` induce the same cospanning relation on `E.powerset`, then `φ₁ X = φ₂ X`
for every `X ⊆ E`. -/
theorem IsViolatorOp.eq_on_of_cospanningSetoid_eq {E : Finset α} {φ₁ φ₂ : Finset α → Finset α}
    (hφ₁ : IsViolatorOp E φ₁) (hφ₂ : IsViolatorOp E φ₂)
    (hcosp : cospanningSetoid E φ₁ = cospanningSetoid E φ₂) {X : Finset α} (hXE : X ⊆ E) :
    φ₁ X = φ₂ X := by
  have hrel₁ : (cospanningSetoid E φ₁).r ⟨X, mem_powerset.mpr hXE⟩
      ⟨φ₁ X, mem_powerset.mpr (hφ₁.subset_ground hXE)⟩ :=
    (hφ₁.idempotent hXE).symm
  have hrel₁' : φ₂ X = φ₂ (φ₁ X) :=
    (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩
      ⟨φ₁ X, mem_powerset.mpr (hφ₁.subset_ground hXE)⟩).mp hrel₁
  have hsub₁₂ : φ₁ X ⊆ φ₂ X := hrel₁' ▸ hφ₂.subset_apply (hφ₁.subset_ground hXE)
  have hrel₂ : (cospanningSetoid E φ₂).r ⟨X, mem_powerset.mpr hXE⟩
      ⟨φ₂ X, mem_powerset.mpr (hφ₂.subset_ground hXE)⟩ :=
    (hφ₂.idempotent hXE).symm
  have hrel₂' : φ₁ X = φ₁ (φ₂ X) :=
    (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩
      ⟨φ₂ X, mem_powerset.mpr (hφ₂.subset_ground hXE)⟩).mpr hrel₂
  have hsub₂₁ : φ₂ X ⊆ φ₁ X := hrel₂' ▸ hφ₁.subset_apply (hφ₂.subset_ground hXE)
  exact Subset.antisymm hsub₁₂ hsub₂₁

/-- Uniqueness of the co-violator operator realizing a cospanning equivalence relation: if two
co-violator operators `c₁, c₂` on `E` induce the same cospanning relation on `E.powerset`, then
`c₁ X = c₂ X` for every `X ⊆ E`. -/
theorem IsCoViolatorOp.eq_on_of_cospanningSetoid_eq {E : Finset α} {c₁ c₂ : Finset α → Finset α}
    (hc₁ : IsCoViolatorOp E c₁) (hc₂ : IsCoViolatorOp E c₂)
    (hcosp : cospanningSetoid E c₁ = cospanningSetoid E c₂) {X : Finset α} (hXE : X ⊆ E) :
    c₁ X = c₂ X := by
  have hrel₁ : (cospanningSetoid E c₁).r ⟨X, mem_powerset.mpr hXE⟩
      ⟨c₁ X, mem_powerset.mpr (hc₁.subset_ground hXE)⟩ :=
    (hc₁.idempotent hXE).symm
  have hrel₁' : c₂ X = c₂ (c₁ X) :=
    (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩
      ⟨c₁ X, mem_powerset.mpr (hc₁.subset_ground hXE)⟩).mp hrel₁
  have hsub₂₁ : c₂ X ⊆ c₁ X := hrel₁' ▸ hc₂.apply_subset (hc₁.subset_ground hXE)
  have hrel₂ : (cospanningSetoid E c₂).r ⟨X, mem_powerset.mpr hXE⟩
      ⟨c₂ X, mem_powerset.mpr (hc₂.subset_ground hXE)⟩ :=
    (hc₂.idempotent hXE).symm
  have hrel₂' : c₁ X = c₁ (c₂ X) :=
    (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩
      ⟨c₂ X, mem_powerset.mpr (hc₂.subset_ground hXE)⟩).mpr hrel₂
  have hsub₁₂ : c₁ X ⊆ c₂ X := hrel₂' ▸ hc₁.apply_subset (hc₂.subset_ground hXE)
  exact Subset.antisymm hsub₁₂ hsub₂₁

end OrderConvexAndUniqueness

/-! ### Relational Axioms R1 and R3 and Operator Reconstructions -/

section DecidableEq

variable [DecidableEq α]

/-- Property **R1** (union closure) for an equivalence relation `R : Setoid E.powerset`: whenever
`X` and `Y` are `R`-equivalent subsets of `E`, `X` is `R`-equivalent to `X ∪ Y`. -/
@[expose]
def IsUnionClosedSetoid (E : Finset α) (R : Setoid E.powerset) : Prop :=
  ∀ ⦃X Y : E.powerset⦄, R.r X Y →
    R.r X ⟨X.1 ∪ Y.1,
      mem_powerset.mpr (union_subset (mem_powerset.mp X.2) (mem_powerset.mp Y.2))⟩

/-- Characterization of `PaperLib.Finset.IsUnionClosedSetoid`. -/
theorem isUnionClosedSetoid_iff {E : Finset α} {R : Setoid E.powerset} :
    IsUnionClosedSetoid E R ↔
      ∀ ⦃X Y : E.powerset⦄, R.r X Y →
        R.r X ⟨X.1 ∪ Y.1,
          mem_powerset.mpr (union_subset (mem_powerset.mp X.2) (mem_powerset.mp Y.2))⟩ :=
  Iff.rfl

/-- Property **R3** (intersection closure) for an equivalence relation `R : Setoid E.powerset`:
whenever `X` and `Y` are `R`-equivalent subsets of `E`, `X` is `R`-equivalent to `X ∩ Y`. -/
@[expose]
def IsInterClosedSetoid (E : Finset α) (R : Setoid E.powerset) : Prop :=
  ∀ ⦃X Y : E.powerset⦄, R.r X Y →
    R.r X ⟨X.1 ∩ Y.1,
      mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp X.2))⟩

/-- Characterization of `PaperLib.Finset.IsInterClosedSetoid`. -/
theorem isInterClosedSetoid_iff {E : Finset α} {R : Setoid E.powerset} :
    IsInterClosedSetoid E R ↔
      ∀ ⦃X Y : E.powerset⦄, R.r X Y →
        R.r X ⟨X.1 ∩ Y.1,
          mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp X.2))⟩ :=
  Iff.rfl

/-- Necessity of **R1** for violator spaces: `cospanningSetoid E φ` is closed under binary
unions. -/
theorem IsViolatorOp.isUnionClosedSetoid_cospanningSetoid {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) :
    IsUnionClosedSetoid E (cospanningSetoid E φ) := by
  intro X Y hXY
  exact (hφ.union_eq_of_eq (mem_powerset.mp X.2) (mem_powerset.mp Y.2) hXY).symm

/-- Necessity of **R3** for co-violator spaces: `cospanningSetoid E c` is closed under binary
intersections. -/
theorem IsCoViolatorOp.isInterClosedSetoid_cospanningSetoid {E : Finset α}
    {c : Finset α → Finset α} (hc : IsCoViolatorOp E c) :
    IsInterClosedSetoid E (cospanningSetoid E c) := by
  intro X Y hXY
  exact (hc.inter_eq_of_eq (mem_powerset.mp X.2) (mem_powerset.mp Y.2) hXY).symm

/-- Given an equivalence relation `R : Setoid E.powerset`, `maxInSetoidClass E R X` takes the union
of all subsets `W ⊆ E` that are `R`-equivalent to `X ∩ E`. When `R` satisfies **R1**, this is the
unique maximum element of `[X]_R` for every `X ⊆ E`. -/
noncomputable def maxInSetoidClass (E : Finset α) (R : Setoid E.powerset) (X : Finset α) :
    Finset α := by
  classical
  exact (E.powerset.attach.filter
    (fun W ↦ R.r ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ W)).sup Subtype.val

private lemma maxInSetoidClass_eq (E : Finset α) (R : Setoid E.powerset) (X : Finset α) :
    maxInSetoidClass E R X = (by
      classical
      exact (E.powerset.attach.filter
        (fun W ↦ R.r ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ W)).sup Subtype.val) :=
  rfl

private lemma maxInSetoidClass_subset_ground {E : Finset α} (R : Setoid E.powerset)
    (X : Finset α) : maxInSetoidClass E R X ⊆ E := by
  classical
  rw [maxInSetoidClass_eq]
  exact Finset.sup_le fun W _ ↦ mem_powerset.mp W.2

private lemma subset_maxInSetoidClass {E : Finset α} (R : Setoid E.powerset)
    {X : Finset α} (hXE : X ⊆ E) : X ⊆ maxInSetoidClass E R X := by
  classical
  rw [maxInSetoidClass_eq]
  let X₀ : E.powerset := ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩
  have hmem : X₀ ∈ E.powerset.attach.filter (fun W ↦ R.r X₀ W) :=
    mem_filter.mpr ⟨mem_attach _ _, R.refl X₀⟩
  have hle : X ∩ E ⊆ (E.powerset.attach.filter (fun W ↦ R.r X₀ W)).sup Subtype.val :=
    Finset.le_sup (f := Subtype.val) hmem
  rwa [inter_eq_left.mpr hXE] at hle

/-- Relativization invariance of `PaperLib.Finset.maxInSetoidClass` with respect to `E`. -/
@[simp]
theorem maxInSetoidClass_inter_ground (E : Finset α) (R : Setoid E.powerset) (X : Finset α) :
    maxInSetoidClass E R (X ∩ E) = maxInSetoidClass E R X := by
  classical
  simp only [maxInSetoidClass_eq, inter_assoc, inter_self]

/-- On the ground set itself, `PaperLib.Finset.maxInSetoidClass E R E = E`. -/
@[simp]
theorem maxInSetoidClass_ground (E : Finset α) (R : Setoid E.powerset) :
    maxInSetoidClass E R E = E :=
  Subset.antisymm (maxInSetoidClass_subset_ground R E) (subset_maxInSetoidClass R Subset.rfl)

private lemma rel_maxInSetoidClass_of_isUnionClosed {E : Finset α} {R : Setoid E.powerset}
    (hR1 : IsUnionClosedSetoid E R) {X : Finset α} (hXE : X ⊆ E) :
    R.r ⟨X, mem_powerset.mpr hXE⟩
      ⟨maxInSetoidClass E R X, mem_powerset.mpr (maxInSetoidClass_subset_ground R X)⟩ := by
  classical
  let X₀ : E.powerset := ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩
  have hX₀_eq : X₀ = ⟨X, mem_powerset.mpr hXE⟩ := Subtype.ext (inter_eq_left.mpr hXE)
  let S : Finset E.powerset := E.powerset.attach.filter (fun W ↦ R.r X₀ W)
  have hX₀_mem : X₀ ∈ S := mem_filter.mpr ⟨mem_attach _ _, R.refl X₀⟩
  have hind : ∀ T : Finset E.powerset, T.Nonempty → T ⊆ S →
      R.r X₀ ⟨T.sup Subtype.val,
        mem_powerset.mpr (Finset.sup_le fun W _ ↦ mem_powerset.mp W.2)⟩ := by
    intro T hTne hTS
    induction T using Finset.cons_induction with
    | empty => exact (not_nonempty_empty hTne).elim
    | cons a U haU ih =>
      have haS : a ∈ S := hTS (mem_cons_self a U)
      have haR : R.r X₀ a := (mem_filter.mp haS).2
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · simpa using haR
      · have hUS : U ⊆ S := fun u hu ↦ hTS (mem_cons.mpr (Or.inr hu))
        have ihU := ih hUne hUS
        have ha_sup : R.r a ⟨U.sup Subtype.val,
            mem_powerset.mpr (Finset.sup_le fun W _ ↦ mem_powerset.mp W.2)⟩ :=
          R.trans (R.symm haR) ihU
        have hunion := hR1 ha_sup
        have htrans : R.r X₀ ⟨a.1 ∪ U.sup Subtype.val,
            mem_powerset.mpr (union_subset (mem_powerset.mp a.2)
              (Finset.sup_le fun W _ ↦ mem_powerset.mp W.2))⟩ :=
          R.trans haR hunion
        simpa [Finset.sup_cons] using htrans
  have hmain := hind S ⟨X₀, hX₀_mem⟩ Subset.rfl
  rw [hX₀_eq] at hmain
  exact hmain

/-- When `R` satisfies **R1**, two subsets `X, Y ⊆ E` are `R`-related if and only if
`maxInSetoidClass E R X = maxInSetoidClass E R Y`. -/
theorem cospanningSetoid_maxInSetoidClass {E : Finset α} {R : Setoid E.powerset}
    (hR1 : IsUnionClosedSetoid E R) :
    cospanningSetoid E (maxInSetoidClass E R) = R := by
  classical
  ext ⟨X, hX⟩ ⟨Y, hY⟩
  have hXE : X ⊆ E := mem_powerset.mp hX
  have hYE : Y ⊆ E := mem_powerset.mp hY
  simp only [cospanningSetoid_rel_iff]
  constructor
  · intro heq
    have hRX := rel_maxInSetoidClass_of_isUnionClosed hR1 hXE
    have hRY := rel_maxInSetoidClass_of_isUnionClosed hR1 hYE
    have hsame : (⟨maxInSetoidClass E R X, mem_powerset.mpr (maxInSetoidClass_subset_ground R X)⟩ :
        E.powerset) =
        ⟨maxInSetoidClass E R Y, mem_powerset.mpr (maxInSetoidClass_subset_ground R Y)⟩ :=
      Subtype.ext heq
    exact R.trans hRX (hsame ▸ R.symm hRY)
  · intro hXY
    have hX₀ : (⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ : E.powerset) = ⟨X, hX⟩ :=
      Subtype.ext (inter_eq_left.mpr hXE)
    have hY₀ : (⟨Y ∩ E, mem_powerset.mpr inter_subset_right⟩ : E.powerset) = ⟨Y, hY⟩ :=
      Subtype.ext (inter_eq_left.mpr hYE)
    simp only [maxInSetoidClass_eq]
    congr 1
    ext W
    simp only [mem_filter, mem_attach, true_and, hX₀, hY₀]
    exact ⟨fun hXW ↦ R.trans (R.symm hXY) hXW, fun hYW ↦ R.trans hXY hYW⟩

/-- When `R : Setoid E.powerset` satisfies **R1** and **R2**, `maxInSetoidClass E R` is a violator
operator on `E`. -/
theorem isViolatorOp_maxInSetoidClass {E : Finset α} {R : Setoid E.powerset}
    (hR1 : IsUnionClosedSetoid E R) (hR2 : IsOrderConvexSetoid E R) :
    IsViolatorOp E (maxInSetoidClass E R) := by
  refine ⟨fun X _ ↦ maxInSetoidClass_subset_ground R X,
    fun X hXE ↦ subset_maxInSetoidClass R hXE, fun X Y hXE hXY hYmax ↦ ?_⟩
  have hYE : Y ⊆ E := hYmax.trans (maxInSetoidClass_subset_ground R X)
  have hX_max := rel_maxInSetoidClass_of_isUnionClosed hR1 hXE
  have hX_Y : R.r ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩ :=
    hR2 hXY hYmax hX_max
  have hker := cospanningSetoid_maxInSetoidClass hR1
  exact (Setoid.ext_iff.mp hker ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩).mpr hX_Y

/-- **Cospanning characterization of violator spaces**: an equivalence relation
`R` on `E.powerset` is the cospanning relation of a violator operator on `E` if and only if `R`
satisfies **R1** (`IsUnionClosedSetoid`) and **R2** (`IsOrderConvexSetoid`). -/
theorem exists_isViolatorOp_cospanningSetoid_eq_iff {E : Finset α} {R : Setoid E.powerset} :
    (∃ φ : Finset α → Finset α, IsViolatorOp E φ ∧ cospanningSetoid E φ = R) ↔
      IsUnionClosedSetoid E R ∧ IsOrderConvexSetoid E R := by
  refine ⟨fun ⟨φ, hφ, hR⟩ ↦ ?_, fun ⟨hR1, hR2⟩ ↦
    ⟨maxInSetoidClass E R, isViolatorOp_maxInSetoidClass hR1 hR2,
      cospanningSetoid_maxInSetoidClass hR1⟩⟩
  subst hR
  exact ⟨hφ.isUnionClosedSetoid_cospanningSetoid, hφ.isOrderConvexSetoid_cospanningSetoid⟩

/-- Given an equivalence relation `R : Setoid E.powerset`, `minInSetoidClass E R X` takes the
intersection of all subsets `W ⊆ E` (relativized inside `E`) that are `R`-equivalent to `X ∩ E`,
computed via De Morgan complementation `E \ sup (fun W ↦ E \ W.1)`. When `R` satisfies **R3**, this
is the unique minimum element of `[X]_R` for every `X ⊆ E`. -/
noncomputable def minInSetoidClass (E : Finset α) (R : Setoid E.powerset) (X : Finset α) :
    Finset α := by
  classical
  exact E \ (E.powerset.attach.filter
    (fun W ↦ R.r ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ W)).sup (fun W ↦ E \ W.1)

private lemma minInSetoidClass_eq (E : Finset α) (R : Setoid E.powerset) (X : Finset α) :
    minInSetoidClass E R X = (by
      classical
      exact E \ (E.powerset.attach.filter
        (fun W ↦ R.r ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ W)).sup (fun W ↦ E \ W.1)) :=
  rfl

private lemma mem_minInSetoidClass_iff {E : Finset α} {R : Setoid E.powerset} {X : Finset α}
    {x : α} :
    x ∈ minInSetoidClass E R X ↔
      x ∈ E ∧
        ∀ W : E.powerset, R.r ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ W → x ∈ W.1 := by
  classical
  simp only [minInSetoidClass_eq, mem_sdiff, Finset.mem_sup, mem_filter, mem_attach,
    true_and, not_exists, not_and]
  refine ⟨fun ⟨hxE, hall⟩ ↦ ⟨hxE, fun W hRW ↦ by_contra fun hxW ↦ hall W hRW hxE hxW⟩,
    fun ⟨hxE, hall⟩ ↦ ⟨hxE, fun W hRW _ hxW ↦ hxW (hall W hRW)⟩⟩

private lemma minInSetoidClass_subset_self {E : Finset α} (R : Setoid E.powerset)
    (X : Finset α) : minInSetoidClass E R X ⊆ X := by
  intro x hx
  have hall := (mem_minInSetoidClass_iff.mp hx).2
  have hmem := hall ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ (R.refl _)
  exact (mem_inter.mp hmem).1

/-- Relativization invariance of `PaperLib.Finset.minInSetoidClass` with respect to `E`. -/
@[simp]
theorem minInSetoidClass_inter_ground (E : Finset α) (R : Setoid E.powerset) (X : Finset α) :
    minInSetoidClass E R (X ∩ E) = minInSetoidClass E R X := by
  classical
  simp only [minInSetoidClass_eq, inter_assoc, inter_self]

/-- At `∅`, `PaperLib.Finset.minInSetoidClass E R ∅ = ∅`. -/
@[simp]
theorem minInSetoidClass_empty (E : Finset α) (R : Setoid E.powerset) :
    minInSetoidClass E R ∅ = ∅ :=
  subset_empty.mp (minInSetoidClass_subset_self R ∅)

private lemma rel_minInSetoidClass_of_isInterClosed {E : Finset α} {R : Setoid E.powerset}
    (hR3 : IsInterClosedSetoid E R) {X : Finset α} (hXE : X ⊆ E) :
    R.r ⟨X, mem_powerset.mpr hXE⟩
      ⟨minInSetoidClass E R X,
        mem_powerset.mpr ((minInSetoidClass_subset_self R X).trans hXE)⟩ := by
  classical
  let X₀ : E.powerset := ⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩
  have hX₀_eq : X₀ = ⟨X, mem_powerset.mpr hXE⟩ := Subtype.ext (inter_eq_left.mpr hXE)
  let S : Finset E.powerset := E.powerset.attach.filter (fun W ↦ R.r X₀ W)
  have hX₀_mem : X₀ ∈ S := mem_filter.mpr ⟨mem_attach _ _, R.refl X₀⟩
  have hind : ∀ T : Finset E.powerset, T.Nonempty → T ⊆ S →
      R.r X₀ ⟨E \ T.sup (fun W ↦ E \ W.1), mem_powerset.mpr sdiff_subset⟩ := by
    intro T hTne hTS
    induction T using Finset.cons_induction with
    | empty => exact (not_nonempty_empty hTne).elim
    | cons a U haU ih =>
      have haS : a ∈ S := hTS (mem_cons_self a U)
      have haR : R.r X₀ a := (mem_filter.mp haS).2
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · have haE : E \ (E \ a.1) = a.1 := sdiff_sdiff_eq_self (mem_powerset.mp a.2)
        simpa [haE] using haR
      · have hUS : U ⊆ S := fun u hu ↦ hTS (mem_cons.mpr (Or.inr hu))
        have ihU := ih hUne hUS
        have ha_inf : R.r a ⟨E \ U.sup (fun W ↦ E \ W.1), mem_powerset.mpr sdiff_subset⟩ :=
          R.trans (R.symm haR) ihU
        have hinter := hR3 ha_inf
        have htrans : R.r X₀ ⟨a.1 ∩ (E \ U.sup (fun W ↦ E \ W.1)),
            mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp a.2))⟩ :=
          R.trans haR hinter
        have hset_eq : E \ (cons a U haU).sup (fun W ↦ E \ W.1) =
            a.1 ∩ (E \ U.sup (fun W ↦ E \ W.1)) := by
          ext x
          have ha_sub : a.1 ⊆ E := mem_powerset.mp a.2
          simp only [Finset.sup_cons, mem_sdiff, mem_union, mem_inter]
          exact ⟨fun ⟨hxE, hnot⟩ ↦
              ⟨by_contra fun hxa ↦ hnot (Or.inl ⟨hxE, hxa⟩), hxE,
                fun hxU ↦ hnot (Or.inr hxU)⟩,
            fun ⟨hxa, hxE, hxU⟩ ↦
              ⟨ha_sub hxa, fun h ↦ h.elim (fun ⟨_, hna⟩ ↦ hna hxa) hxU⟩⟩
        convert htrans using 1
        exact Subtype.ext hset_eq
  have hmain := hind S ⟨X₀, hX₀_mem⟩ Subset.rfl
  rw [hX₀_eq] at hmain
  exact hmain

/-- When `R` satisfies **R3**, two subsets `X, Y ⊆ E` are `R`-related if and only if
`minInSetoidClass E R X = minInSetoidClass E R Y`. -/
theorem cospanningSetoid_minInSetoidClass {E : Finset α} {R : Setoid E.powerset}
    (hR3 : IsInterClosedSetoid E R) :
    cospanningSetoid E (minInSetoidClass E R) = R := by
  classical
  ext ⟨X, hX⟩ ⟨Y, hY⟩
  have hXE : X ⊆ E := mem_powerset.mp hX
  have hYE : Y ⊆ E := mem_powerset.mp hY
  simp only [cospanningSetoid_rel_iff]
  constructor
  · intro heq
    have hRX := rel_minInSetoidClass_of_isInterClosed hR3 hXE
    have hRY := rel_minInSetoidClass_of_isInterClosed hR3 hYE
    have hsame :
        (⟨minInSetoidClass E R X,
            mem_powerset.mpr ((minInSetoidClass_subset_self R X).trans hXE)⟩ : E.powerset) =
        ⟨minInSetoidClass E R Y,
            mem_powerset.mpr ((minInSetoidClass_subset_self R Y).trans hYE)⟩ :=
      Subtype.ext heq
    exact R.trans hRX (hsame ▸ R.symm hRY)
  · intro hXY
    have hX₀ : (⟨X ∩ E, mem_powerset.mpr inter_subset_right⟩ : E.powerset) = ⟨X, hX⟩ :=
      Subtype.ext (inter_eq_left.mpr hXE)
    have hY₀ : (⟨Y ∩ E, mem_powerset.mpr inter_subset_right⟩ : E.powerset) = ⟨Y, hY⟩ :=
      Subtype.ext (inter_eq_left.mpr hYE)
    simp only [minInSetoidClass_eq]
    congr 2
    ext W
    simp only [mem_filter, mem_attach, true_and, hX₀, hY₀]
    exact ⟨fun hXW ↦ R.trans (R.symm hXY) hXW, fun hYW ↦ R.trans hXY hYW⟩

/-- When `R : Setoid E.powerset` satisfies **R3** and **R2**, `minInSetoidClass E R` is a
co-violator operator on `E`. -/
theorem isCoViolatorOp_minInSetoidClass {E : Finset α} {R : Setoid E.powerset}
    (hR3 : IsInterClosedSetoid E R) (hR2 : IsOrderConvexSetoid E R) :
    IsCoViolatorOp E (minInSetoidClass E R) := by
  refine ⟨fun X _ ↦ minInSetoidClass_subset_self R X, fun X Y hXE hminY hYX ↦ ?_⟩
  have hYE : Y ⊆ E := hYX.trans hXE
  have hmin_X : R.r ⟨minInSetoidClass E R X,
      mem_powerset.mpr ((minInSetoidClass_subset_self R X).trans hXE)⟩
      ⟨X, mem_powerset.mpr hXE⟩ :=
    R.symm (rel_minInSetoidClass_of_isInterClosed hR3 hXE)
  have hmin_Y : R.r ⟨minInSetoidClass E R X,
      mem_powerset.mpr ((minInSetoidClass_subset_self R X).trans hXE)⟩
      ⟨Y, mem_powerset.mpr hYE⟩ :=
    hR2 hminY hYX hmin_X
  have hX_Y : R.r ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩ :=
    R.trans (rel_minInSetoidClass_of_isInterClosed hR3 hXE) hmin_Y
  have hker := cospanningSetoid_minInSetoidClass hR3
  exact (Setoid.ext_iff.mp hker ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩).mpr hX_Y

/-- **Cospanning characterization of co-violator spaces**: an equivalence
relation `R` on `E.powerset` is the cospanning relation of a co-violator operator on `E` if and
only if `R` satisfies **R3** (`IsInterClosedSetoid`) and **R2** (`IsOrderConvexSetoid`). -/
theorem exists_isCoViolatorOp_cospanningSetoid_eq_iff {E : Finset α} {R : Setoid E.powerset} :
    (∃ c : Finset α → Finset α, IsCoViolatorOp E c ∧ cospanningSetoid E c = R) ↔
      IsInterClosedSetoid E R ∧ IsOrderConvexSetoid E R := by
  refine ⟨fun ⟨c, hc, hR⟩ ↦ ?_, fun ⟨hR3, hR2⟩ ↦
    ⟨minInSetoidClass E R, isCoViolatorOp_minInSetoidClass hR3 hR2,
      cospanningSetoid_minInSetoidClass hR3⟩⟩
  subst hR
  exact ⟨hc.isInterClosedSetoid_cospanningSetoid, hc.isOrderConvexSetoid_cospanningSetoid⟩

end DecidableEq

end PaperLib.Finset
