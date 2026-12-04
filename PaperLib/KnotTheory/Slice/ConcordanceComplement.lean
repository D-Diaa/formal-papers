module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Concordance

import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# Complements of Smooth Concordances and Boundary Inclusions

This module develops the topological complement `F.compl` of a smooth collared concordance
`F : TauCeti.SmoothEmbedding.Concordance f g` inside the closed ambient cylinder `N × I`
(`I = unitInterval`), together with its bottom and top boundary inclusions and homotopy-equivalence
criteria for product and ambient-diffeotopy concordances:

1. **Concordance complement and boundary inclusions**: for any `C^n` smooth concordance
   `F : Concordance f g`, we define `F.complSet : Set (N × I)` and `F.compl := ↥F.complSet`,
   prove that its `t = 0` and `t = 1` slices coincide with `(Set.range f)ᶜ` and `(Set.range g)ᶜ`
   respectively (via `IsCollaredTrack`), and bundle the continuous bottom and top inclusions
   `F.complInclBottom : C(↥(Set.range f)ᶜ, F.compl)` and
   `F.complInclTop : C(↥(Set.range g)ᶜ, F.compl)`.
2. **Product concordances**: for `Concordance.refl f`, both boundary inclusions are homotopy
   equivalences (`complReflHomotopyEquivBottom`, `complReflHomotopyEquivTop`) via straight-line
   deformation retractions in `unitInterval`, inducing bijections on `FundamentalGroup`.
3. **Ambient diffeotopy concordances**: for `Concordance.ofDiffeotopy hn Φ f`, the levelwise
   diffeotopy induces a homeomorphism `complOfDiffeotopyHomeomorph` from
   `(Concordance.refl f).compl` to `(Concordance.ofDiffeotopy hn Φ f).compl`, yielding homotopy
   equivalences from both boundary complements (`complOfDiffeotopyHomotopyEquivBottom`,
   `complOfDiffeotopyHomotopyEquivTop`) and bijectivity of the induced maps on `FundamentalGroup`.

## Main declarations

* `TauCeti.SmoothEmbedding.Concordance.complSet`, `compl`, `mem_complSet_iff`,
  `mem_complSet_zero_iff`, `mem_complSet_one_iff`, `complInclBottom`, `complInclTop`.
* `KnotTheory.Slice.complReflHomotopyEquivBottom`, `complReflHomotopyEquivTop`,
  `bijective_fundamentalGroup_map_complInclBottom_refl`,
  `bijective_fundamentalGroup_map_complInclTop_refl`.
* `KnotTheory.Slice.complOfDiffeotopyHomeomorph`, `complOfDiffeotopyHomotopyEquivBottom`,
  `complOfDiffeotopyHomotopyEquivTop`,
  `bijective_fundamentalGroup_map_complInclBottom_ofDiffeotopy`,
  `bijective_fundamentalGroup_map_complInclTop_ofDiffeotopy`.
-/

public section

noncomputable section

open Function Set Topology
open scoped ContDiff ContinuousMap Manifold

namespace TauCeti.SmoothEmbedding.Concordance

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} {f g : SmoothEmbedding I J n M N}

/-- The subset `(N × I) \ range F` of the ambient closed cylinder `N × unitInterval` complementary
to the image of a smooth concordance `F : Concordance f g`. -/
def complSet (F : Concordance f g) : Set (N × unitInterval) :=
  {p | (p.1, (p.2 : ℝ)) ∉ Set.range F}

/-- The topological complement `↥F.complSet` of a smooth concordance `F : Concordance f g` inside
`N × unitInterval`. -/
abbrev compl (F : Concordance f g) : Type _ :=
  ↥F.complSet

/-- Membership characterization for `Concordance.complSet`. -/
@[simp, grind =]
theorem mem_complSet_iff (F : Concordance f g) (p : N × unitInterval) :
    p ∈ F.complSet ↔ (p.1, (p.2 : ℝ)) ∉ Set.range F :=
  Iff.rfl

/-- A point `(y, 0)` lies in the complement of a collared concordance `F : Concordance f g` if and
only if `y ∉ Set.range f`. -/
@[grind =]
theorem mem_complSet_zero_iff (F : Concordance f g) (y : N) :
    (y, (0 : unitInterval)) ∈ F.complSet ↔ y ∉ Set.range f := by
  rw [mem_complSet_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, hxt⟩
    have h2 : (F (x, t)).2 = 0 := by simpa using congrArg Prod.snd hxt
    have h0_notMem : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := by simp
    have ht_ge : 0 ≤ t := by
      by_contra hlt
      rw [not_le] at hlt
      have := (F.isCollaredTrack.snd_apply_lt_iff x h0_notMem).2 hlt
      linarith
    have ht_le : t ≤ 0 := by
      by_contra hgt
      rw [not_le] at hgt
      have := (F.isCollaredTrack.lt_snd_apply_iff x h0_notMem).2 hgt
      linarith
    have ht0 : t = 0 := le_antisymm ht_le ht_ge
    subst ht0
    rw [F.apply_zero] at hxt
    exact ⟨x, congrArg Prod.fst hxt⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), by simp [F.apply_zero]⟩

/-- A point `(y, 1)` lies in the complement of a collared concordance `F : Concordance f g` if and
only if `y ∉ Set.range g`. -/
@[grind =]
theorem mem_complSet_one_iff (F : Concordance f g) (y : N) :
    (y, (1 : unitInterval)) ∈ F.complSet ↔ y ∉ Set.range g := by
  rw [mem_complSet_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, hxt⟩
    have h2 : (F (x, t)).2 = 1 := by simpa using congrArg Prod.snd hxt
    have h1_notMem : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := by simp
    have ht_ge : 1 ≤ t := by
      by_contra hlt
      rw [not_le] at hlt
      have := (F.isCollaredTrack.snd_apply_lt_iff x h1_notMem).2 hlt
      linarith
    have ht_le : t ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have := (F.isCollaredTrack.lt_snd_apply_iff x h1_notMem).2 hgt
      linarith
    have ht1 : t = 1 := le_antisymm ht_le ht_ge
    subst ht1
    rw [F.apply_one] at hxt
    exact ⟨x, congrArg Prod.fst hxt⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 1), by simp [F.apply_one]⟩

/-- The bottom boundary inclusion `(Set.range f)ᶜ ↪ F.compl` sending `y ↦ (y, 0)`. -/
def complInclBottom (F : Concordance f g) : C(↥((Set.range f)ᶜ : Set N), F.compl) where
  toFun y := ⟨(y.1, 0), (F.mem_complSet_zero_iff y.1).2 y.2⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

/-- Evaluating `complInclBottom` in `N × unitInterval`. -/
@[simp, grind =]
theorem coe_complInclBottom_apply (F : Concordance f g) (y : ↥((Set.range f)ᶜ : Set N)) :
    (F.complInclBottom y : N × unitInterval) = (y.1, 0) := by
  rfl

/-- The top boundary inclusion `(Set.range g)ᶜ ↪ F.compl` sending `y ↦ (y, 1)`. -/
def complInclTop (F : Concordance f g) : C(↥((Set.range g)ᶜ : Set N), F.compl) where
  toFun y := ⟨(y.1, 1), (F.mem_complSet_one_iff y.1).2 y.2⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

/-- Evaluating `complInclTop` in `N × unitInterval`. -/
@[simp, grind =]
theorem coe_complInclTop_apply (F : Concordance f g) (y : ↥((Set.range g)ᶜ : Set N)) :
    (F.complInclTop y : N × unitInterval) = (y.1, 1) := by
  rfl

end Basic

end TauCeti.SmoothEmbedding.Concordance

namespace KnotTheory.Slice

open TauCeti TauCeti.SmoothEmbedding

section ProductAndDiffeotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- Membership in the complement of the product concordance `Concordance.refl f` depends only on
the spatial coordinate. -/
@[grind =]
theorem mem_complSet_refl_iff (f : SmoothEmbedding I J n M N) (p : N × unitInterval) :
    p ∈ (Concordance.refl f).complSet ↔ p.1 ∉ Set.range f := by
  rw [Concordance.mem_complSet_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, hxt⟩
    rw [Concordance.refl_apply] at hxt
    exact ⟨x, congrArg Prod.fst hxt⟩
  · rintro ⟨x, hx⟩
    exact ⟨(x, (p.2 : ℝ)), by rw [Concordance.refl_apply, hx]⟩

/-- Projection from the product concordance complement `(Concordance.refl f).compl` to
`(Set.range f)ᶜ`. -/
private def complReflProj (f : SmoothEmbedding I J n M N) :
    C((Concordance.refl f).compl, ↥((Set.range f)ᶜ : Set N)) where
  toFun p := ⟨p.1.1, (mem_complSet_refl_iff f p.1).1 p.2⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- The bottom boundary inclusion `(Set.range f)ᶜ ↪ (Concordance.refl f).compl` is a homotopy
equivalence via straight-line retraction in `unitInterval`. -/
def complReflHomotopyEquivBottom (f : SmoothEmbedding I J n M N) :
    ↥((Set.range f)ᶜ : Set N) ≃ₕ (Concordance.refl f).compl where
  toFun := (Concordance.refl f).complInclBottom
  invFun := complReflProj f
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv :=
    ⟨{ toFun q := ⟨(q.2.1.1, q.1 * q.2.1.2),
         (mem_complSet_refl_iff f _).2 ((mem_complSet_refl_iff f q.2.1).1 q.2.2)⟩
       continuous_toFun := by
         refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
         · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
         · exact continuous_fst.mul
             (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
       map_zero_left p := by
         apply Subtype.ext
         exact Prod.ext rfl (zero_mul _)
       map_one_left p := by
         apply Subtype.ext
         exact Prod.ext rfl (one_mul _) }⟩

/-- The forward map of `complReflHomotopyEquivBottom` is `(Concordance.refl f).complInclBottom`. -/
@[simp]
theorem complReflHomotopyEquivBottom_toFun (f : SmoothEmbedding I J n M N) :
    (complReflHomotopyEquivBottom f).toFun = (Concordance.refl f).complInclBottom := by
  rfl

/-- The top boundary inclusion `(Set.range f)ᶜ ↪ (Concordance.refl f).compl` is a homotopy
equivalence via straight-line retraction to `t = 1`. -/
def complReflHomotopyEquivTop (f : SmoothEmbedding I J n M N) :
    ↥((Set.range f)ᶜ : Set N) ≃ₕ (Concordance.refl f).compl where
  toFun := (Concordance.refl f).complInclTop
  invFun := complReflProj f
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv :=
    ⟨{ toFun q := ⟨(q.2.1.1, unitInterval.symm (q.1 * unitInterval.symm q.2.1.2)),
         (mem_complSet_refl_iff f _).2 ((mem_complSet_refl_iff f q.2.1).1 q.2.2)⟩
       continuous_toFun := by
         refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
         · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
         · exact unitInterval.continuous_symm.comp (continuous_fst.mul
             (unitInterval.continuous_symm.comp
               (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
       map_zero_left p := by
         apply Subtype.ext
         exact Prod.ext rfl (by simp [unitInterval.symm_zero])
       map_one_left p := by
         apply Subtype.ext
         exact Prod.ext rfl (by simp [unitInterval.symm_symm]) }⟩

/-- The forward map of `complReflHomotopyEquivTop` is `(Concordance.refl f).complInclTop`. -/
@[simp]
theorem complReflHomotopyEquivTop_toFun (f : SmoothEmbedding I J n M N) :
    (complReflHomotopyEquivTop f).toFun = (Concordance.refl f).complInclTop := by
  rfl

/-- The bottom boundary inclusion of `Concordance.refl f` induces a bijection on `π₁`. -/
theorem bijective_fundamentalGroup_map_complInclBottom_refl (f : SmoothEmbedding I J n M N)
    (z₀ : ↥((Set.range f)ᶜ : Set N)) :
    Function.Bijective (FundamentalGroup.map (Concordance.refl f).complInclBottom z₀) :=
  (complReflHomotopyEquivBottom f).fundamentalGroup_map_bijective z₀

/-- The top boundary inclusion of `Concordance.refl f` induces a bijection on `π₁`. -/
theorem bijective_fundamentalGroup_map_complInclTop_refl (f : SmoothEmbedding I J n M N)
    (z₁ : ↥((Set.range f)ᶜ : Set N)) :
    Function.Bijective (FundamentalGroup.map (Concordance.refl f).complInclTop z₁) :=
  (complReflHomotopyEquivTop f).fundamentalGroup_map_bijective z₁

/-- Membership characterization for `(Concordance.ofDiffeotopy hn Φ f).complSet`. -/
theorem mem_complSet_ofDiffeotopy_iff (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) (p : N × unitInterval) :
    p ∈ (Concordance.ofDiffeotopy hn Φ f).complSet ↔
      Φ.symm (collaredSmoothTransitionUnit (p.2 : ℝ), p.1) ∉ Set.range f := by
  rw [Concordance.mem_complSet_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, hxt⟩
    rw [Concordance.ofDiffeotopy_apply] at hxt
    have ht : t = (p.2 : ℝ) := congrArg Prod.snd hxt
    subst ht
    have h1 : Φ (collaredSmoothTransitionUnit (p.2 : ℝ), f x) = p.1 := congrArg Prod.fst hxt
    refine ⟨x, ?_⟩
    rw [← h1, ← Φ.symm_timeSlice_apply, ← Φ.timeSlice_apply, Diffeomorph.symm_apply_apply]
  · rintro ⟨x, hx⟩
    refine ⟨(x, (p.2 : ℝ)), ?_⟩
    rw [Concordance.ofDiffeotopy_apply]
    refine Prod.ext ?_ rfl
    rw [hx, ← Φ.timeSlice_apply, ← Φ.symm_timeSlice_apply, Diffeomorph.apply_symm_apply]

/-- Levelwise ambient diffeotopy gives a homeomorphism from `(Concordance.refl f).compl` to
`(Concordance.ofDiffeotopy hn Φ f).compl`. -/
def complOfDiffeotopyHomeomorph (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) :
    (Concordance.refl f).compl ≃ₜ (Concordance.ofDiffeotopy hn Φ f).compl where
  toFun p :=
    ⟨(Φ (collaredSmoothTransitionUnit (p.1.2 : ℝ), p.1.1), p.1.2), by
      rw [mem_complSet_ofDiffeotopy_iff, ← Φ.symm_timeSlice_apply, ← Φ.timeSlice_apply,
        Diffeomorph.symm_apply_apply]
      exact (mem_complSet_refl_iff f p.1).1 p.2⟩
  invFun q :=
    ⟨(Φ.symm (collaredSmoothTransitionUnit (q.1.2 : ℝ), q.1.1), q.1.2), by
      rw [mem_complSet_refl_iff]
      exact (mem_complSet_ofDiffeotopy_iff hn Φ f q.1).1 q.2⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change Φ.symm (collaredSmoothTransitionUnit (p.1.2 : ℝ),
      Φ (collaredSmoothTransitionUnit (p.1.2 : ℝ), p.1.1)) = p.1.1
    rw [← Φ.symm_timeSlice_apply, ← Φ.timeSlice_apply, Diffeomorph.symm_apply_apply]
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change Φ (collaredSmoothTransitionUnit (q.1.2 : ℝ),
      Φ.symm (collaredSmoothTransitionUnit (q.1.2 : ℝ), q.1.1)) = q.1.1
    rw [← Φ.timeSlice_apply, ← Φ.symm_timeSlice_apply, Diffeomorph.apply_symm_apply]
  continuous_toFun := by
    have hΦ : Continuous fun r : unitInterval × N ↦ Φ r :=
      continuous_snd.comp Φ.toDiffeomorph.continuous
    have ht : Continuous fun p : (Concordance.refl f).compl ↦
        collaredSmoothTransitionUnit (p.1.2 : ℝ) :=
      continuous_collaredSmoothTransitionUnit.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hy : Continuous fun p : (Concordance.refl f).compl ↦ p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.prodMk (hΦ.comp (ht.prodMk hy)) ?_) _
    exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    have hΦ : Continuous fun r : unitInterval × N ↦ Φ.symm r :=
      continuous_snd.comp Φ.symm.toDiffeomorph.continuous
    have ht : Continuous fun q : (Concordance.ofDiffeotopy hn Φ f).compl ↦
        collaredSmoothTransitionUnit (q.1.2 : ℝ) :=
      continuous_collaredSmoothTransitionUnit.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hz : Continuous fun q : (Concordance.ofDiffeotopy hn Φ f).compl ↦ q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.prodMk (hΦ.comp (ht.prodMk hz)) ?_) _
    exact continuous_snd.comp continuous_subtype_val

/-- Evaluating `complOfDiffeotopyHomeomorph` in `N × unitInterval`. -/
@[simp, grind =]
theorem coe_complOfDiffeotopyHomeomorph_apply (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) (p : (Concordance.refl f).compl) :
    (complOfDiffeotopyHomeomorph hn Φ f p : N × unitInterval) =
      (Φ (collaredSmoothTransitionUnit (p.1.2 : ℝ), p.1.1), p.1.2) := by
  rfl

/-- Evaluating `complOfDiffeotopyHomeomorph.symm` in `N × unitInterval`. -/
@[simp, grind =]
theorem coe_complOfDiffeotopyHomeomorph_symm_apply (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) (q : (Concordance.ofDiffeotopy hn Φ f).compl) :
    ((complOfDiffeotopyHomeomorph hn Φ f).symm q : N × unitInterval) =
      (Φ.symm (collaredSmoothTransitionUnit (q.1.2 : ℝ), q.1.1), q.1.2) := by
  rfl

/-- The bottom boundary inclusion of `Concordance.ofDiffeotopy hn Φ f` is a homotopy equivalence. -/
def complOfDiffeotopyHomotopyEquivBottom (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) :
    ↥((Set.range f)ᶜ : Set N) ≃ₕ (Concordance.ofDiffeotopy hn Φ f).compl :=
  let e := (complReflHomotopyEquivBottom f).trans
    (complOfDiffeotopyHomeomorph hn Φ f).toHomotopyEquiv
  have hto : e.toFun = (Concordance.ofDiffeotopy hn Φ f).complInclBottom := by
    ext y
    · change Φ (collaredSmoothTransitionUnit 0, y.1) = y.1
      rw [collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num), Φ.apply_zero]
    · rfl
  { toFun := (Concordance.ofDiffeotopy hn Φ f).complInclBottom
    invFun := e.invFun
    left_inv := hto ▸ e.left_inv
    right_inv := hto ▸ e.right_inv }

/-- The forward map of `complOfDiffeotopyHomotopyEquivBottom` is `complInclBottom`. -/
@[simp]
theorem complOfDiffeotopyHomotopyEquivBottom_toFun (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) :
    (complOfDiffeotopyHomotopyEquivBottom hn Φ f).toFun =
      (Concordance.ofDiffeotopy hn Φ f).complInclBottom := by
  rfl

/-- Homeomorphism between `(Set.range (f.transDiffeomorph Φ.final))ᶜ` and `(Set.range f)ᶜ`
induced by `Φ.final.symm`. -/
private def complFinalHomeomorph (Φ : Diffeotopy J n N) (f : SmoothEmbedding I J n M N) :
    ↥((Set.range (f.transDiffeomorph Φ.final))ᶜ : Set N) ≃ₜ ↥((Set.range f)ᶜ : Set N) :=
  Φ.final.symm.toHomeomorph.subtype fun y ↦ by
    simp only [mem_compl_iff, SmoothEmbedding.range_transDiffeomorph]
    constructor
    · intro hy ⟨x, hx⟩
      apply hy
      refine ⟨f x, ⟨x, rfl⟩, ?_⟩
      have hx' : f x = Φ.final.symm y := hx
      rw [hx', Diffeomorph.apply_symm_apply]
    · rintro hy ⟨z, ⟨x, rfl⟩, rfl⟩
      apply hy
      exact ⟨x, (Φ.final.symm_apply_apply (f x)).symm⟩

/-- The top boundary inclusion of `Concordance.ofDiffeotopy hn Φ f` is a homotopy equivalence. -/
def complOfDiffeotopyHomotopyEquivTop (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) :
    ↥((Set.range (f.transDiffeomorph Φ.final))ᶜ : Set N) ≃ₕ
      (Concordance.ofDiffeotopy hn Φ f).compl :=
  let e := ((complFinalHomeomorph Φ f).toHomotopyEquiv.trans
    (complReflHomotopyEquivTop f)).trans
    (complOfDiffeotopyHomeomorph hn Φ f).toHomotopyEquiv
  have hto : e.toFun = (Concordance.ofDiffeotopy hn Φ f).complInclTop := by
    ext y
    · change Φ (collaredSmoothTransitionUnit 1, Φ.final.symm y.1) = y.1
      rw [collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num), ← Φ.final_apply,
        Diffeomorph.apply_symm_apply]
    · rfl
  { toFun := (Concordance.ofDiffeotopy hn Φ f).complInclTop
    invFun := e.invFun
    left_inv := hto ▸ e.left_inv
    right_inv := hto ▸ e.right_inv }

/-- The forward map of `complOfDiffeotopyHomotopyEquivTop` is `complInclTop`. -/
@[simp]
theorem complOfDiffeotopyHomotopyEquivTop_toFun (hn : n ≤ ∞) (Φ : Diffeotopy J n N)
    (f : SmoothEmbedding I J n M N) :
    (complOfDiffeotopyHomotopyEquivTop hn Φ f).toFun =
      (Concordance.ofDiffeotopy hn Φ f).complInclTop := by
  rfl

/-- The bottom boundary inclusion of `Concordance.ofDiffeotopy hn Φ f` induces a bijection on
`π₁`. -/
theorem bijective_fundamentalGroup_map_complInclBottom_ofDiffeotopy (hn : n ≤ ∞)
    (Φ : Diffeotopy J n N) (f : SmoothEmbedding I J n M N)
    (z₀ : ↥((Set.range f)ᶜ : Set N)) :
    Function.Bijective
      (FundamentalGroup.map (Concordance.ofDiffeotopy hn Φ f).complInclBottom z₀) :=
  (complOfDiffeotopyHomotopyEquivBottom hn Φ f).fundamentalGroup_map_bijective z₀

/-- The top boundary inclusion of `Concordance.ofDiffeotopy hn Φ f` induces a bijection on `π₁`. -/
theorem bijective_fundamentalGroup_map_complInclTop_ofDiffeotopy (hn : n ≤ ∞)
    (Φ : Diffeotopy J n N) (f : SmoothEmbedding I J n M N)
    (z₁ : ↥((Set.range (f.transDiffeomorph Φ.final))ᶜ : Set N)) :
    Function.Bijective
      (FundamentalGroup.map (Concordance.ofDiffeotopy hn Φ f).complInclTop z₁) :=
  (complOfDiffeotopyHomotopyEquivTop hn Φ f).fundamentalGroup_map_bijective z₁

end ProductAndDiffeotopy

end KnotTheory.Slice

end
