module

public import PaperLib.AlgebraicTopology.Cellular.CubicalSet.Homology

/-!
# Geometric Realization of Combinatorial Cubical Complexes in Euclidean Space

This module connects combinatorial cubical complexes `CubicalComplex ι` (`012`-subcube
complexes) with Euclidean cubical sets `Set (EuclideanSpace ℝ ι)` via the canonical unit-cube
realization embedding `PaperLib.CubicalSet.toElementaryCube`:

1. **Subcube-to-cube embedding**: `PaperLib.CubicalSet.toElementaryInterval` (`none ↦ [0, 1]`,
   `some false ↦ {0}`, `some true ↦ {1}`) and `PaperLib.CubicalSet.toElementaryCube`, proving
   injectivity, order-embedding (`PaperLib.CubicalSet.toElementaryCube_le_iff`), facet
   compatibility on free coordinates, dimension and `freeFinset` preservation, and exact
   intersection behavior (`PaperLib.CubicalSet.toElementaryCube_inter?_of_compatible`).
2. **Geometric realization of a cubical complex**: `PaperLib.CubicalSet.realization K`, commuting
   with `⊥`, `⊔`, `⊓`, and `CubicalComplex.cube`, with
   `PaperLib.IsCubicalSet (PaperLib.CubicalSet.realization K)` over any finite coordinate type `ι`.
3. **Cell, chain, Euler characteristic, and homology isomorphisms**:
   `PaperLib.CubicalSet.realizationCellEquiv`, `PaperLib.CubicalSet.faceCount_realization`,
   `PaperLib.CubicalSet.eulerChar_realization`, `PaperLib.CubicalSet.realizationChainEquiv`,
   `PaperLib.CubicalSet.realizationHomologyEquiv`, and
   `PaperLib.CubicalSet.bettiNumber_realization`.

## Main definitions

* `PaperLib.CubicalSet.toElementaryInterval`, `PaperLib.CubicalSet.toElementaryCube`,
  `PaperLib.CubicalSet.realization`, `PaperLib.CubicalSet.realizationCellEquiv`,
  `PaperLib.CubicalSet.realizationChainEquiv`, `PaperLib.CubicalSet.realizationHomologyEquiv`.

## Main results

* `PaperLib.CubicalSet.toElementaryCube_injective`,
  `PaperLib.CubicalSet.toElementaryCube_le_iff`, `PaperLib.CubicalSet.toElementaryCube_facet`,
  `PaperLib.CubicalSet.dim_toElementaryCube`,
  `PaperLib.CubicalSet.toElementaryCube_inter?_of_compatible`.
* `PaperLib.CubicalSet.realization_bot`, `PaperLib.CubicalSet.realization_sup`,
  `PaperLib.CubicalSet.realization_inf`, `PaperLib.CubicalSet.realization_cube`,
  `PaperLib.CubicalSet.isCubicalSet_realization`.
* `PaperLib.CubicalSet.faceCount_realization`, `PaperLib.CubicalSet.eulerChar_realization`,
  `PaperLib.CubicalSet.augmentation_comp_realizationChainEquiv`,
  `PaperLib.CubicalSet.cubicalBoundary_comp_realizationChainEquiv`,
  `PaperLib.CubicalSet.bettiNumber_realization`.

## References

* Tomasz Kaczyński, Konstantin Mischaikow, and Marian Mrozek, *Computational Homology*,
  Applied Mathematical Sciences, vol. 157, Springer, 2004, doi:10.1007/b97315.
* William S. Massey, *Singular Homology Theory*, Graduate Texts in Mathematics, vol. 70,
  Springer, 1980, doi:10.1007/978-1-4684-9231-6.
-/

public section

namespace PaperLib.CubicalSet

open PaperLib Set

universe u v

section Embedding

variable {ι : Type u}

/-- Canonical embedding of a ternary subcube coordinate `Option Bool` into `ElementaryInterval`:
`none ↦ [0, 1]`, `some false ↦ {0}`, `some true ↦ {1}`. -/
@[expose] def toElementaryInterval : Option Bool → ElementaryInterval
  | none => ElementaryInterval.unit 0
  | some false => ElementaryInterval.point 0
  | some true => ElementaryInterval.point 1

@[simp, grind =]
lemma toElementaryInterval_none : toElementaryInterval none = ElementaryInterval.unit 0 := rfl

@[simp, grind =]
lemma toElementaryInterval_some_false :
    toElementaryInterval (some false) = ElementaryInterval.point 0 := rfl

@[simp, grind =]
lemma toElementaryInterval_some_true :
    toElementaryInterval (some true) = ElementaryInterval.point 1 := rfl

/-- `PaperLib.CubicalSet.toElementaryInterval` is injective. -/
theorem toElementaryInterval_injective : Function.Injective toElementaryInterval := by
  rintro (_ | _ | _) (_ | _ | _) h
  · rfl
  · have hb := congrArg ElementaryInterval.isNondegen h; simp [toElementaryInterval] at hb
  · have hb := congrArg ElementaryInterval.isNondegen h; simp [toElementaryInterval] at hb
  · have hb := congrArg ElementaryInterval.isNondegen h; simp [toElementaryInterval] at hb
  · rfl
  · have ha := congrArg ElementaryInterval.base h; simp [toElementaryInterval] at ha
  · have hb := congrArg ElementaryInterval.isNondegen h; simp [toElementaryInterval] at hb
  · have ha := congrArg ElementaryInterval.base h; simp [toElementaryInterval] at ha
  · rfl

@[simp]
theorem toElementaryInterval_inj {a b : Option Bool} :
    toElementaryInterval a = toElementaryInterval b ↔ a = b :=
  toElementaryInterval_injective.eq_iff

/-- Membership in `(toElementaryInterval a : Set ℝ)` characterized by `Option Bool` cases. -/
theorem mem_toElementaryInterval_iff {a : Option Bool} {r : ℝ} :
    r ∈ (toElementaryInterval a : Set ℝ) ↔
      match a with
      | none => 0 ≤ r ∧ r ≤ 1
      | some false => r = 0
      | some true => r = 1 := by
  rcases a with _ | (_ | _) <;> simp [SetLike.mem_coe]

/-- Canonical realization of `c : Subcube ι` as an `ElementaryCube ι` inside `[0, 1] ^ ι`. -/
@[expose] def toElementaryCube (c : Subcube ι) : ElementaryCube ι :=
  ⟨fun i ↦ toElementaryInterval (c i)⟩

/-- Definitional expansion of `PaperLib.CubicalSet.toElementaryCube`. -/
lemma toElementaryCube_def (c : Subcube ι) :
    toElementaryCube c = ⟨fun i ↦ toElementaryInterval (c i)⟩ := rfl

@[simp, grind =]
lemma toElementaryCube_apply (c : Subcube ι) (i : ι) :
    toElementaryCube c i = toElementaryInterval (c i) := rfl

/-- `PaperLib.CubicalSet.toElementaryCube` is injective. -/
theorem toElementaryCube_injective : Function.Injective (@toElementaryCube ι) := by
  intro c₁ c₂ h
  refine Subcube.ext fun i ↦ toElementaryInterval_injective ?_
  exact congrArg (fun Q : ElementaryCube ι ↦ Q i) h

@[simp]
theorem toElementaryCube_inj {c₁ c₂ : Subcube ι} :
    toElementaryCube c₁ = toElementaryCube c₂ ↔ c₁ = c₂ :=
  toElementaryCube_injective.eq_iff

/-- Pointwise membership characterization for `toElementaryCube c` in `EuclideanSpace ℝ ι`. -/
theorem mem_toElementaryCube_iff {c : Subcube ι} {x : EuclideanSpace ℝ ι} :
    x ∈ (toElementaryCube c : Set (EuclideanSpace ℝ ι)) ↔
      ∀ i, (c i = some false → x i = 0) ∧ (c i = some true → x i = 1) ∧
        (c i = none → 0 ≤ x i ∧ x i ≤ 1) := by
  simp only [SetLike.mem_coe, ElementaryCube.mem_coe_iff, toElementaryCube_apply]
  refine forall_congr' fun i ↦ ?_
  cases hci : c i with
  | none => simp
  | some b => cases b <;> simp

/-- Face inclusion on `ElementaryCube ι` restricts along `toElementaryCube` to `Subcube` face
order. -/
theorem toElementaryCube_le_iff {c₁ c₂ : Subcube ι} :
    toElementaryCube c₁ ≤ toElementaryCube c₂ ↔ c₁ ≤ c₂ := by
  rw [ElementaryCube.le_iff_forall_le, Subcube.le_iff_forall_eq_or_eq_none]
  refine forall_congr' fun i ↦ ?_
  rw [toElementaryCube_apply, toElementaryCube_apply, ElementaryInterval.le_iff_midpoint_mem]
  rcases c₁ i with _ | (_ | _) <;> rcases c₂ i with _ | (_ | _)
  · simp; norm_num
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

/-- `(toElementaryCube (⊤ : Subcube ι)).subface c = toElementaryCube c`. -/
@[simp]
theorem toElementaryCube_top_subface (c : Subcube ι) :
    (toElementaryCube (⊤ : Subcube ι)).subface c = toElementaryCube c := by
  refine ElementaryCube.ext fun i ↦ ?_
  rw [ElementaryCube.subface_apply, toElementaryCube_apply, Subcube.top_apply,
    toElementaryInterval_none, ElementaryInterval.unit_isNondegen, ite_eq_left rfl,
    toElementaryCube_apply]
  cases hci : c i with
  | none => rfl
  | some b => cases b <;> rfl

/-- `(toElementaryCube (⊤ : Subcube ι)).topSubcube = ⊤`. -/
@[simp]
theorem topSubcube_toElementaryCube_top :
    (toElementaryCube (⊤ : Subcube ι)).topSubcube = ⊤ := by
  refine Subcube.ext fun i ↦ ?_
  simp [ElementaryCube.topSubcube_apply, toElementaryCube_apply]

/-- An elementary cube `Q` satisfies `Q ≤ toElementaryCube (⊤ : Subcube ι)` iff `Q` lies in the
image of `PaperLib.CubicalSet.toElementaryCube`. -/
theorem elementaryCube_le_toElementaryCube_top_iff {Q : ElementaryCube ι} :
    Q ≤ toElementaryCube (⊤ : Subcube ι) ↔ ∃ c : Subcube ι, toElementaryCube c = Q := by
  constructor
  · intro hQ
    refine ⟨(toElementaryCube (⊤ : Subcube ι)).toSubcubeBelow Q, ?_⟩
    rw [← toElementaryCube_top_subface, ElementaryCube.subface_toSubcubeBelow hQ]
  · rintro ⟨c, rfl⟩
    exact toElementaryCube_le_iff.mpr le_top

/-- On a free coordinate `i ∈ c.freeSet`, `toElementaryCube` commutes with taking facets. -/
theorem toElementaryCube_facet [DecidableEq ι] {c : Subcube ι} {i : ι} (hi : i ∈ c.freeSet)
    (b : Bool) :
    toElementaryCube (c.facet i b) = (toElementaryCube c).facet i b := by
  refine ElementaryCube.ext fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    rw [toElementaryCube_apply, Subcube.facet_apply_self, ElementaryCube.facet_apply_self,
      toElementaryCube_apply, Subcube.mem_freeSet_iff.mp hi, toElementaryInterval_none]
    cases b <;> rfl
  · rw [toElementaryCube_apply, Subcube.facet_apply_of_ne hji,
      ElementaryCube.facet_apply_of_ne hji, toElementaryCube_apply]

/-- `toElementaryCube c` has the same `freeFinset` as `c`. -/
theorem freeFinset_toElementaryCube [Fintype ι] (c : Subcube ι)
    (hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c) :
    (toElementaryCube c).freeFinset = hc.freeFinset := by
  ext i
  rw [ElementaryCube.mem_freeFinset_iff, Subcube.mem_freeFinset_iff, toElementaryCube_apply]
  cases hci : c i with
  | none => simp
  | some b => cases b <;> simp

/-- `toElementaryCube c` has the same combinatorial dimension as `c`. -/
@[simp]
theorem dim_toElementaryCube [Fintype ι] (c : Subcube ι) :
    (toElementaryCube c).dim = c.dim := by
  have hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  rw [ElementaryCube.dim_def, freeFinset_toElementaryCube c hc, hc.card_freeFinset]

private lemma coe_toElementaryCube_inter_of_compatible {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) :
    (toElementaryCube c₁ : Set (EuclideanSpace ℝ ι)) ∩
        (toElementaryCube c₂ : Set (EuclideanSpace ℝ ι)) =
      (toElementaryCube (c₁.inter c₂) : Set (EuclideanSpace ℝ ι)) := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, ElementaryCube.mem_coe_iff,
    toElementaryCube_apply, Subcube.inter_apply]
  constructor
  · rintro ⟨hx₁, hx₂⟩ i
    have h1 := hx₁ i
    have h2 := hx₂ i
    cases hc₁ : c₁ i with
    | none =>
      rw [Option.none_or]
      exact h2
    | some b₁ =>
      rw [Option.some_or, ← hc₁]
      exact h1
  · intro hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := hx i
      cases hc₁ : c₁ i with
      | none =>
        rw [hc₁, Option.none_or] at hi
        cases hc₂ : c₂ i with
        | none => rwa [hc₂] at hi
        | some b₂ =>
          rw [hc₂] at hi
          cases b₂ <;> simp at hi ⊢ <;> norm_num [hi]
      | some b₁ =>
        rwa [hc₁, Option.some_or] at hi
    · have hi := hx i
      cases hc₁ : c₁ i with
      | none => rwa [hc₁, Option.none_or] at hi
      | some b₁ =>
        rw [hc₁, Option.some_or] at hi
        cases hc₂ : c₂ i with
        | none =>
          cases b₁ <;> simp at hi ⊢ <;> norm_num [hi]
        | some b₂ =>
          obtain rfl : b₁ = b₂ := h i b₁ b₂ hc₁ hc₂
          exact hi

private lemma coe_toElementaryCube_inter_of_not_compatible {c₁ c₂ : Subcube ι}
    (h : ¬ c₁.Compatible c₂) :
    (toElementaryCube c₁ : Set (EuclideanSpace ℝ ι)) ∩
        (toElementaryCube c₂ : Set (EuclideanSpace ℝ ι)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨i, b₁, b₂, hc₁, hc₂, hne⟩ := Subcube.not_compatible_iff_exists_coord.mp h
  have h1 := (mem_toElementaryCube_iff.mp hx₁) i
  have h2 := (mem_toElementaryCube_iff.mp hx₂) i
  cases b₁ <;> cases b₂
  · exact hne rfl
  · have := (h1.1 hc₁).symm.trans (h2.2.1 hc₂); norm_num at this
  · have := (h1.2.1 hc₁).symm.trans (h2.1 hc₂); norm_num at this
  · exact hne rfl

/-- Computable intersection of `toElementaryCube c₁` and `toElementaryCube c₂` when
`c₁.Compatible c₂`. -/
theorem toElementaryCube_inter?_of_compatible [Fintype ι] {c₁ c₂ : Subcube ι}
    (h : c₁.Compatible c₂) :
    (toElementaryCube c₁).inter? (toElementaryCube c₂) = some (toElementaryCube (c₁.inter c₂)) := by
  have hcoe := (toElementaryCube c₁).coe_inter? (toElementaryCube c₂)
  rw [coe_toElementaryCube_inter_of_compatible h] at hcoe
  cases hopt : (toElementaryCube c₁).inter? (toElementaryCube c₂) with
  | none =>
    rw [hopt, Option.elim_none] at hcoe
    obtain ⟨x, hx⟩ := (toElementaryCube (c₁.inter c₂)).nonempty
    exact (hcoe ▸ hx : x ∈ (∅ : Set (EuclideanSpace ℝ ι))).elim
  | some K =>
    rw [hopt, Option.elim_some] at hcoe
    exact congrArg some (SetLike.coe_injective hcoe)

/-- `toElementaryCube c₁` and `toElementaryCube c₂` have `inter? = none` when incompatible. -/
theorem toElementaryCube_inter?_of_not_compatible [Fintype ι] {c₁ c₂ : Subcube ι}
    (h : ¬ c₁.Compatible c₂) :
    (toElementaryCube c₁).inter? (toElementaryCube c₂) = none := by
  have hcoe := (toElementaryCube c₁).coe_inter? (toElementaryCube c₂)
  rw [coe_toElementaryCube_inter_of_not_compatible h] at hcoe
  cases hopt : (toElementaryCube c₁).inter? (toElementaryCube c₂) with
  | none => rfl
  | some K =>
    rw [hopt, Option.elim_some] at hcoe
    obtain ⟨x, hx⟩ := K.nonempty
    exact (hcoe ▸ hx : x ∈ (∅ : Set (EuclideanSpace ℝ ι))).elim

/-- Intersection of realizations of two `Subcube`s equals the realization of `c₁.inter c₂` when
compatible, and `∅` otherwise. -/
theorem coe_toElementaryCube_inter (c₁ c₂ : Subcube ι) :
    let _ : Decidable (c₁.Compatible c₂) := Classical.propDecidable _
    (toElementaryCube c₁ : Set (EuclideanSpace ℝ ι)) ∩
        (toElementaryCube c₂ : Set (EuclideanSpace ℝ ι)) =
      if c₁.Compatible c₂ then (toElementaryCube (c₁.inter c₂) : Set (EuclideanSpace ℝ ι))
      else ∅ := by
  dsimp only
  by_cases h : c₁.Compatible c₂
  · rw [ite_eq_left h, coe_toElementaryCube_inter_of_compatible h]
  · rw [ite_eq_right h, coe_toElementaryCube_inter_of_not_compatible h]

end Embedding

section Realization

variable {ι : Type u}

/-- Euclidean geometric realization `|K| ⊆ EuclideanSpace ℝ ι` of a combinatorial cubical
complex `K : CubicalComplex ι`, defined as the union of unit elementary cubes `toElementaryCube c`
over all `c ∈ K`. -/
@[expose] def realization (K : CubicalComplex ι) : Set (EuclideanSpace ℝ ι) :=
  ⋃ c ∈ K, (toElementaryCube c : Set (EuclideanSpace ℝ ι))

/-- Definitional expansion of `PaperLib.CubicalSet.realization`. -/
lemma realization_def (K : CubicalComplex ι) :
    realization K = ⋃ c ∈ K, (toElementaryCube c : Set (EuclideanSpace ℝ ι)) := rfl

/-- Pointwise membership characterization for `PaperLib.CubicalSet.realization`. -/
@[grind =]
theorem mem_realization_iff {K : CubicalComplex ι} {x : EuclideanSpace ℝ ι} :
    x ∈ realization K ↔ ∃ c ∈ K, x ∈ toElementaryCube c := by
  simp only [realization_def, Set.mem_iUnion, SetLike.mem_coe, exists_prop]

/-- Geometric realization of `⊥` is `∅`. -/
@[simp]
theorem realization_bot : realization (⊥ : CubicalComplex ι) = ∅ := by
  ext x; simp [mem_realization_iff]

/-- Geometric realization is monotone with respect to subcomplex inclusion. -/
theorem realization_mono {K L : CubicalComplex ι} (hKL : K ≤ L) :
    realization K ⊆ realization L := by
  intro x hx
  rw [mem_realization_iff] at hx ⊢
  obtain ⟨c, hcK, hxc⟩ := hx
  exact ⟨c, hKL hcK, hxc⟩

/-- Geometric realization preserves binary joins: `|K ⊔ L| = |K| ∪ |L|`. -/
@[simp]
theorem realization_sup (K L : CubicalComplex ι) :
    realization (K ⊔ L) = realization K ∪ realization L := by
  ext x
  simp only [mem_realization_iff, CubicalComplex.mem_sup_iff, Set.mem_union]
  constructor
  · rintro ⟨c, hcK | hcL, hxc⟩
    · exact Or.inl ⟨c, hcK, hxc⟩
    · exact Or.inr ⟨c, hcL, hxc⟩
  · rintro (⟨c, hcK, hxc⟩ | ⟨c, hcL, hxc⟩)
    · exact ⟨c, Or.inl hcK, hxc⟩
    · exact ⟨c, Or.inr hcL, hxc⟩

/-- Geometric realization preserves binary meets: `|K ⊓ L| = |K| ∩ |L|`. -/
@[simp]
theorem realization_inf (K L : CubicalComplex ι) :
    realization (K ⊓ L) = realization K ∩ realization L := by
  ext x
  simp only [mem_realization_iff, CubicalComplex.mem_inf_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨c, ⟨hcK, hcL⟩, hxc⟩
    exact ⟨⟨c, hcK, hxc⟩, ⟨c, hcL, hxc⟩⟩
  · rintro ⟨⟨c, hcK, hxc⟩, ⟨d, hdL, hxd⟩⟩
    have hcomp : c.Compatible d := by
      intro i b₁ b₂ hci hdi
      have hx₁ := (SetLike.mem_coe.mpr hxc : x ∈ (toElementaryCube c : Set _)) i
      have hx₂ := (SetLike.mem_coe.mpr hxd : x ∈ (toElementaryCube d : Set _)) i
      rw [toElementaryCube_apply, hci] at hx₁
      rw [toElementaryCube_apply, hdi] at hx₂
      cases b₁ <;> cases b₂
      · rfl
      · simp at hx₁ hx₂; linarith
      · simp at hx₁ hx₂; linarith
      · rfl
    have hxcd : x ∈ toElementaryCube (c.inter d) := by
      intro i
      have hx₁ := (SetLike.mem_coe.mpr hxc : x ∈ (toElementaryCube c : Set _)) i
      have hx₂ := (SetLike.mem_coe.mpr hxd : x ∈ (toElementaryCube d : Set _)) i
      rw [toElementaryCube_apply, Subcube.inter_apply]
      rw [toElementaryCube_apply] at hx₁ hx₂
      cases hci : c i with
      | none =>
        rw [Option.none_or]
        exact hx₂
      | some b₁ =>
        rw [Option.some_or, ← hci]
        exact hx₁
    exact ⟨c.inter d, ⟨K.mem_of_le hcK (Subcube.inter_le_left c d),
      L.mem_of_le hdL hcomp.inter_le_right⟩, hxcd⟩

/-- Geometric realization of a principal closed cube `CubicalComplex.cube c hc` is
`toElementaryCube c`. -/
@[simp]
theorem realization_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    realization (CubicalComplex.cube c hc) = (toElementaryCube c : Set (EuclideanSpace ℝ ι)) := by
  ext x
  simp only [mem_realization_iff, CubicalComplex.mem_cube_iff]
  constructor
  · rintro ⟨d, hdc, hxd⟩
    exact (ElementaryCube.le_iff_subset.mp (toElementaryCube_le_iff.mpr hdc)) hxd
  · intro hxc
    exact ⟨c, le_rfl, hxc⟩

/-- `toElementaryCube c` is contained in `realization K` if and only if `c ∈ K`. -/
theorem toElementaryCube_subset_realization_iff (K : CubicalComplex ι) (c : Subcube ι) :
    (toElementaryCube c : Set (EuclideanSpace ℝ ι)) ⊆ realization K ↔ c ∈ K := by
  constructor
  · intro hsub
    have hmid := hsub (toElementaryCube c).midpoint_mem
    rw [mem_realization_iff] at hmid
    obtain ⟨d, hdK, hmd⟩ := hmid
    have hle : c ≤ d := toElementaryCube_le_iff.mp
      (ElementaryCube.le_iff_midpoint_mem.mpr hmd)
    exact K.mem_of_le hdK hle
  · intro hcK x hx
    exact mem_realization_iff.mpr ⟨c, hcK, hx⟩

/-- An arbitrary elementary cube `Q : ElementaryCube ι` is contained in `realization K` iff `Q`
is `toElementaryCube c` for some `c ∈ K`. -/
theorem elementaryCube_subset_realization_iff (K : CubicalComplex ι) (Q : ElementaryCube ι) :
    (Q : Set (EuclideanSpace ℝ ι)) ⊆ realization K ↔ ∃ c ∈ K, toElementaryCube c = Q := by
  constructor
  · intro hsub
    have hmid := hsub Q.midpoint_mem
    rw [mem_realization_iff] at hmid
    obtain ⟨d, _hdK, hmd⟩ := hmid
    have hQd : Q ≤ toElementaryCube d := ElementaryCube.le_iff_midpoint_mem.mpr hmd
    have hQtop : Q ≤ toElementaryCube (⊤ : Subcube ι) :=
      hQd.trans (toElementaryCube_le_iff.mpr le_top)
    obtain ⟨c, rfl⟩ := elementaryCube_le_toElementaryCube_top_iff.mp hQtop
    exact ⟨c, (toElementaryCube_subset_realization_iff K c).mp hsub, rfl⟩
  · rintro ⟨c, hcK, rfl⟩
    exact (toElementaryCube_subset_realization_iff K c).mpr hcK

/-- Over a finite coordinate type `ι`, `realization K` is a Euclidean cubical set. -/
theorem isCubicalSet_realization [Finite ι] (K : CubicalComplex ι) :
    IsCubicalSet (realization K) := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Finset (ElementaryCube ι) :=
    (Finset.univ.filter fun c : Subcube ι ↦ c ∈ K).image toElementaryCube
  refine ⟨S, ?_⟩
  ext x
  simp only [mem_realization_iff, mem_iUnion, SetLike.mem_coe, exists_prop, S, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hcK, hxc⟩
    exact ⟨toElementaryCube c, ⟨c, hcK, rfl⟩, hxc⟩
  · rintro ⟨Q, ⟨c, hcK, rfl⟩, hxQ⟩
    exact ⟨c, hcK, hxQ⟩

section CellAndHomologyIso

variable [Fintype ι]

/-- Bijection between Euclidean `k`-cells of `realization K` and combinatorial `k`-cells of `K`.
-/
@[expose] noncomputable def realizationCellEquiv (K : CubicalComplex ι) (k : ℕ) :
    CubicalSet.Cell (realization K) k ≃ K.DimCell k where
  toFun c :=
    ⟨(toElementaryCube (⊤ : Subcube ι)).toSubcubeBelow c.cube,
      by
        obtain ⟨s, hsK, hsc⟩ := (elementaryCube_subset_realization_iff K c.cube).mp c.mem
        have hsub : (toElementaryCube (⊤ : Subcube ι)).toSubcubeBelow c.cube = s := by
          rw [← hsc, ← toElementaryCube_top_subface s,
            ElementaryCube.toSubcubeBelow_subface (by simp)]
        rwa [hsub],
      by
        obtain ⟨s, _, hsc⟩ := (elementaryCube_subset_realization_iff K c.cube).mp c.mem
        have hsub : (toElementaryCube (⊤ : Subcube ι)).toSubcubeBelow c.cube = s := by
          rw [← hsc, ← toElementaryCube_top_subface s,
            ElementaryCube.toSubcubeBelow_subface (by simp)]
        rw [hsub, ← dim_toElementaryCube, hsc, c.dim_coe]⟩
  invFun e :=
    ⟨toElementaryCube e.subcube,
      (toElementaryCube_subset_realization_iff K e.subcube).mpr e.mem,
      (dim_toElementaryCube e.subcube).trans e.dim_coe⟩
  left_inv c := CubicalSet.Cell.ext (by
    obtain ⟨s, _, hsc⟩ := (elementaryCube_subset_realization_iff K c.cube).mp c.mem
    have hle : c.cube ≤ toElementaryCube (⊤ : Subcube ι) :=
      hsc ▸ toElementaryCube_le_iff.mpr le_top
    dsimp only
    rw [← toElementaryCube_top_subface, ElementaryCube.subface_toSubcubeBelow hle])
  right_inv e := CubicalComplex.DimCell.ext (by
    dsimp only
    rw [← toElementaryCube_top_subface e.subcube,
      ElementaryCube.toSubcubeBelow_subface (by simp)])

@[simp, grind =]
theorem realizationCellEquiv_subcube (K : CubicalComplex ι) {k : ℕ}
    (c : CubicalSet.Cell (realization K) k) :
    (realizationCellEquiv K k c).subcube =
      (toElementaryCube (⊤ : Subcube ι)).toSubcubeBelow c.cube := rfl

@[simp, grind =]
theorem realizationCellEquiv_symm_cube (K : CubicalComplex ι) {k : ℕ} (e : K.DimCell k) :
    ((realizationCellEquiv K k).symm e).cube = toElementaryCube e.subcube := rfl

/-- The `k`-dimensional cell count of `realization K` equals `K.faceCount k`. -/
theorem faceCount_realization (K : CubicalComplex ι) (k : ℕ) :
    CubicalSet.faceCount (realization K) k = K.faceCount k := by
  rw [CubicalSet.faceCount_def, Nat.card_congr (realizationCellEquiv K k),
    K.natCard_dimCell_eq_faceCount]

/-- The Euclidean cubical Euler characteristic of `realization K` equals `K.eulerChar`. -/
theorem eulerChar_realization (K : CubicalComplex ι) :
    CubicalSet.eulerChar (realization K) = K.eulerChar := by
  have hd : ∀ c ∈ K, c.dim ≤ Fintype.card ι := fun c _ ↦ by
    have hfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
    rw [← hfin.card_freeFinset]
    exact Finset.card_le_univ _
  rw [CubicalSet.eulerChar_def,
    K.eulerChar_eq_sum_faceCount (Set.toFinite K.cells) (d := Fintype.card ι) hd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [faceCount_realization]

/-- `R`-linear chain isomorphism `C_k(|K|; R) ≃ₗ[R] C_k(K; R)`. -/
@[expose] noncomputable def realizationChainEquiv (K : CubicalComplex ι) (R : Type v) [Ring R]
    (k : ℕ) :
    CubicalSet.Chain (realization K) R k ≃ₗ[R] K.CubicalChain R k :=
  Finsupp.domLCongr (realizationCellEquiv K k)

@[simp, grind =]
theorem realizationChainEquiv_single (K : CubicalComplex ι) (R : Type v) [Ring R] {k : ℕ}
    (c : CubicalSet.Cell (realization K) k) (r : R) :
    realizationChainEquiv K R k (Finsupp.single c r) =
      Finsupp.single (realizationCellEquiv K k c) r :=
  Finsupp.domLCongr_single (realizationCellEquiv K k) c r

@[simp, grind =]
theorem realizationChainEquiv_symm_single (K : CubicalComplex ι) (R : Type v) [Ring R] {k : ℕ}
    (e : K.DimCell k) (r : R) :
    (realizationChainEquiv K R k).symm (Finsupp.single e r) =
      Finsupp.single ((realizationCellEquiv K k).symm e) r :=
  Finsupp.domLCongr_single (realizationCellEquiv K k).symm e r

/-- `realizationChainEquiv` intertwines the degree-`0` augmentation maps. -/
theorem augmentation_comp_realizationChainEquiv (K : CubicalComplex ι) (R : Type v) [Ring R] :
    (K.augmentation R).comp (realizationChainEquiv K R 0).toLinearMap =
      CubicalSet.augmentation (realization K) R := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp

variable [LinearOrder ι]

/-- `realizationChainEquiv` intertwines the signed cubical boundary operators in every degree. -/
theorem cubicalBoundary_comp_realizationChainEquiv (K : CubicalComplex ι) (R : Type v) [Ring R]
    (k : ℕ) :
    (K.cubicalBoundary R k).comp (realizationChainEquiv K R (k + 1)).toLinearMap =
      (realizationChainEquiv K R k).toLinearMap.comp
        (CubicalSet.boundary (realization K) R k) := by
  classical
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  set d := realizationCellEquiv K (k + 1) e
  have hed : (realizationCellEquiv K (k + 1)).symm d = e :=
    (realizationCellEquiv K (k + 1)).symm_apply_apply e
  rw [← hed]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lsingle_apply]
  have hL : realizationChainEquiv K R (k + 1)
      (Finsupp.single ((realizationCellEquiv K (k + 1)).symm d) (1 : R)) =
      Finsupp.single d 1 := by
    rw [realizationChainEquiv_single, Equiv.apply_symm_apply]
  rw [hL, CubicalComplex.cubicalBoundary_single, one_smul, CubicalComplex.cubicalBoundaryCell_def,
    CubicalSet.boundary_single, one_smul, CubicalSet.boundaryCell_def]
  simp only [map_sum, map_zsmul, map_sub, realizationChainEquiv_single]
  have hcube : ((realizationCellEquiv K (k + 1)).symm d).cube = toElementaryCube d.subcube :=
    realizationCellEquiv_symm_cube K d
  set S' := ((realizationCellEquiv K (k + 1)).symm d).cube.freeFinset
  have hff : d.isFiniteDim.freeFinset = S' := by
    dsimp only [S']
    rw [hcube, freeFinset_toElementaryCube d.subcube d.isFiniteDim]
  refine Finset.sum_bij
    (fun (x : {a // a ∈ d.isFiniteDim.freeFinset}) _ ↦
      (⟨x.1, hff ▸ x.2⟩ : {a // a ∈ S'}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {a // a ∈ S'} ↦ z.1) h))
    (fun (y : {a // a ∈ S'}) _ ↦
      ⟨⟨y.1, hff.symm ▸ y.2⟩, Finset.mem_attach _ _, rfl⟩)
    (fun x _ ↦ ?_)
  dsimp only
  rw [congrArg (CubicalComplex.coordPos · x.1) hff]
  have hfacet (i : ι) (hi₁ : i ∈ d.isFiniteDim.freeFinset)
      (hi₂ : i ∈ ((realizationCellEquiv K (k + 1)).symm d).cube.freeFinset) (b : Bool) :
      CubicalComplex.facetDimCell d hi₁ b =
        realizationCellEquiv K k (CubicalSet.facetCell ((realizationCellEquiv K (k + 1)).symm d)
          hi₂ b) := by
    apply (realizationCellEquiv K k).symm.injective
    rw [Equiv.symm_apply_apply]
    refine CubicalSet.Cell.ext ?_
    rw [realizationCellEquiv_symm_cube, CubicalSet.coe_facetCell, realizationCellEquiv_symm_cube,
      CubicalComplex.coe_facetDimCell]
    have hi_free : i ∈ d.subcube.freeSet :=
      Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff d.isFiniteDim).mp hi₁)
    exact toElementaryCube_facet hi_free b
  rw [hfacet x.1 x.2 _ true, hfacet x.1 x.2 _ false]

/-- `R`-linear homology isomorphism `H_n(|K|; R) ≃ₗ[R] H_n(K; R)` in every degree `n` and over
every associative unital ring `R`. -/
@[expose] noncomputable def realizationHomologyEquiv (K : CubicalComplex ι) (R : Type v) [Ring R]
    (n : ℕ) :
    CubicalSet.Homology (realization K) R n ≃ₗ[R] K.CubicalHomology R n := by
  let eKer :
      (LinearMap.ker (CubicalSet.outBoundary (realization K) R n) : Type (max u v)) ≃ₗ[R]
        (LinearMap.ker (K.cubicalOutBoundary R n) : Type (max u v)) :=
    { toFun := fun z ↦ ⟨realizationChainEquiv K R n z.1, by
        cases n with
        | zero => simp
        | succ m =>
          have hz : CubicalSet.boundary (realization K) R m z.1 = 0 := z.2
          change K.cubicalBoundary R m (realizationChainEquiv K R (m + 1) z.1) = 0
          have hcomm := LinearMap.congr_fun
            (cubicalBoundary_comp_realizationChainEquiv K R m) z.1
          simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hcomm
          rw [hcomm, hz, map_zero]⟩
      invFun := fun z ↦ ⟨(realizationChainEquiv K R n).symm z.1, by
        cases n with
        | zero => simp
        | succ m =>
          have hz : K.cubicalBoundary R m z.1 = 0 := z.2
          change CubicalSet.boundary (realization K) R m
            ((realizationChainEquiv K R (m + 1)).symm z.1) = 0
          apply (realizationChainEquiv K R m).injective
          have hcomm := LinearMap.congr_fun
            (cubicalBoundary_comp_realizationChainEquiv K R m)
            ((realizationChainEquiv K R (m + 1)).symm z.1)
          simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearEquiv.apply_symm_apply] at hcomm
          rw [← hcomm, hz, map_zero]⟩
      left_inv := fun z ↦ Subtype.ext ((realizationChainEquiv K R n).symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext ((realizationChainEquiv K R n).apply_symm_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (realizationChainEquiv K R n) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (realizationChainEquiv K R n) r x.1) }
  refine Submodule.Quotient.equiv _ _ eKer ?_
  ext ⟨w, hw⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    Subtype.exists, eKer]
  constructor
  · rintro ⟨y, hy, ⟨u, hu⟩, hwy⟩
    have hweq : w = realizationChainEquiv K R n y :=
      (congrArg Subtype.val hwy).symm
    refine ⟨realizationChainEquiv K R (n + 1) u, ?_⟩
    have hcomm := LinearMap.congr_fun (cubicalBoundary_comp_realizationChainEquiv K R n) u
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hcomm
    rw [hcomm, hu, ← hweq]
  · rintro ⟨v, hv⟩
    refine ⟨(realizationChainEquiv K R n).symm w, ?_,
      ⟨(realizationChainEquiv K R (n + 1)).symm v, ?_⟩,
      Subtype.ext ((realizationChainEquiv K R n).apply_symm_apply w)⟩
    · cases n with
      | zero => simp
      | succ m =>
        have hw' : K.cubicalBoundary R m w = 0 := hw
        change CubicalSet.boundary (realization K) R m
          ((realizationChainEquiv K R (m + 1)).symm w) = 0
        apply (realizationChainEquiv K R m).injective
        have hcomm := LinearMap.congr_fun
          (cubicalBoundary_comp_realizationChainEquiv K R m)
          ((realizationChainEquiv K R (m + 1)).symm w)
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearEquiv.apply_symm_apply] at hcomm
        rw [← hcomm, hw', map_zero]
    · apply (realizationChainEquiv K R n).injective
      have hcomm := LinearMap.congr_fun (cubicalBoundary_comp_realizationChainEquiv K R n)
        ((realizationChainEquiv K R (n + 1)).symm v)
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.apply_symm_apply] at hcomm
      rw [← hcomm, hv, (realizationChainEquiv K R n).apply_symm_apply]

/-- Over any division ring `D`, the `n`-th Betti number of `realization K` equals
`K.bettiNumber D n`. -/
theorem bettiNumber_realization (K : CubicalComplex ι) (D : Type v) [DivisionRing D] (n : ℕ) :
    CubicalSet.bettiNumber (realization K) D n = K.bettiNumber D n := by
  rw [CubicalSet.bettiNumber_def, CubicalComplex.bettiNumber_def,
    (realizationHomologyEquiv K D n).finrank_eq]

end CellAndHomologyIso

end Realization

end PaperLib.CubicalSet
