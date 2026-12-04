module

public import PaperLib.Algebra.NonAssociative.Gyrogroup.Basic

/-!
# Topological Additive Gyrogroups

This module introduces topological additive gyrogroups (`PaperLib.IsTopologicalAddGyrogroup`),
extending `PaperLib.AddGyrogroup` with joint continuity of addition and continuity of negation. It
establishes the canonical embeddings from topological additive groups and binary products, joint
and compositional continuity of Thomas gyrations and their inverses, left/right translation and
negation homeomorphisms, Atiponrat's regularity theorem (and hence $T_3$ and Hausdorff separation
from $T_0$, as well as Hausdorffness from closedness of $\{0\}$), first-countability at zero,
symmetric open add-half neighborhoods and antitone shrinking neighborhood bases on first-countable
subsets, and the canonical induced metric and topological additive gyrogroup structure on
`PaperLib.MobiusDisk` and `PaperLib.MobiusDisk × ℝ`.

## Main definitions

- `PaperLib.IsTopologicalAddGyrogroup`: typeclass mixin requiring `ContinuousAdd` and
  `ContinuousNeg` on an `PaperLib.AddGyrogroup`.
- `PaperLib.IsTopologicalAddGroup.toIsTopologicalAddGyrogroup`,
  `PaperLib.Prod.instIsTopologicalAddGyrogroup`: canonical instances on topological additive groups
  and binary products.
- `PaperLib.IsTopologicalAddGyrogroup.leftAddHomeomorph`,
  `PaperLib.IsTopologicalAddGyrogroup.rightAddHomeomorph`,
  `PaperLib.IsTopologicalAddGyrogroup.negHomeomorph`: translation and negation homeomorphisms.
- `PaperLib.MobiusDisk.instMetricSpace`, `PaperLib.MobiusDisk.instIsTopologicalAddGyrogroup`,
  `PaperLib.MobiusDisk.instIsTopologicalAddGyrogroupProdReal`: canonical induced metric and
  topological additive gyrogroup structures on `PaperLib.MobiusDisk` and `PaperLib.MobiusDisk × ℝ`.

## Main results

- `PaperLib.IsTopologicalAddGyrogroup.continuous_gyr`,
  `PaperLib.IsTopologicalAddGyrogroup.continuous_gyr_symm`, `PaperLib.Continuous.gyr`,
  `PaperLib.Continuous.gyr_symm`: joint and compositional continuity of Thomas gyrations.
- `PaperLib.IsTopologicalAddGyrogroup.toRegularSpace`,
  `PaperLib.IsTopologicalAddGyrogroup.t3Space_of_t0Space`,
  `PaperLib.IsTopologicalAddGyrogroup.t2Space_iff_isClosed_singleton_zero`,
  `PaperLib.IsTopologicalAddGyrogroup.t0Space_iff_t2Space`: Atiponrat's regularity theorem and
  separation equivalences.
- `PaperLib.IsTopologicalAddGyrogroup.firstCountableTopology_iff_nhds_zero`,
  `PaperLib.IsTopologicalAddGyrogroup.exists_symm_open_nhds_add_subset`,
  `PaperLib.IsTopologicalAddGyrogroup.exists_antitone_symm_open_nhds_add_subset_basis`:
  first-countability characterization at `0` and symmetric shrinking open neighborhood bases.

## References

- W. Atiponrat, *Topological gyrogroups: Generalization of topological groups*, *Topology Appl.*
  224 (2017), 73--82, DOI: `10.1016/j.topol.2017.04.004`.
- A. A. Ungar, *Analytic Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity*,
  World Scientific, 2008, DOI: `10.1142/9789812772305`, ISBN: `978-981-277-229-9`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace PaperLib

/-! ### Topological Additive Gyrogroups -/

/-- A **topological additive gyrogroup** is an additive gyrogroup equipped with a topology making
binary addition `(x, y) ↦ x + y` jointly continuous and negation `x ↦ -x` continuous. -/
class IsTopologicalAddGyrogroup (G : Type*) [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] : Prop where
  /-- Addition `(x, y) ↦ x + y` is jointly continuous on `G × G`. -/
  continuous_add : Continuous (fun p : G × G ↦ p.1 + p.2)
  /-- Negation `x ↦ -x` is continuous on `G`. -/
  continuous_neg : Continuous (fun x : G ↦ -x)

namespace IsTopologicalAddGyrogroup

/-- Scoped `ContinuousAdd` instance derived from `IsTopologicalAddGyrogroup`. -/
scoped instance (priority := 100) toContinuousAdd {G : Type*} [TopologicalSpace G]
    [AddZeroClass G] [Neg G] [AddGyrogroup G] [h : IsTopologicalAddGyrogroup G] :
    ContinuousAdd G :=
  ⟨h.continuous_add⟩

/-- Scoped `ContinuousNeg` instance derived from `IsTopologicalAddGyrogroup`. -/
scoped instance (priority := 100) toContinuousNeg {G : Type*} [TopologicalSpace G]
    [AddZeroClass G] [Neg G] [AddGyrogroup G] [h : IsTopologicalAddGyrogroup G] :
    ContinuousNeg G :=
  ⟨h.continuous_neg⟩

end IsTopologicalAddGyrogroup

open scoped IsTopologicalAddGyrogroup

/-- Characterization of `IsTopologicalAddGyrogroup` as joint continuity of addition and continuity
of negation. -/
theorem isTopologicalAddGyrogroup_iff {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] :
    IsTopologicalAddGyrogroup G ↔ ContinuousAdd G ∧ ContinuousNeg G :=
  ⟨fun h ↦ ⟨⟨h.continuous_add⟩, ⟨h.continuous_neg⟩⟩,
    fun ⟨hadd, hneg⟩ ↦ ⟨hadd.continuous_add, hneg.continuous_neg⟩⟩

/-- Every topological additive group is a topological additive gyrogroup. -/
instance (priority := 100) IsTopologicalAddGroup.toIsTopologicalAddGyrogroup
    {G : Type*} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G] :
    IsTopologicalAddGyrogroup G where
  continuous_add := continuous_add
  continuous_neg := continuous_neg

/-- Direct product of two topological additive gyrogroups. -/
instance Prod.instIsTopologicalAddGyrogroup
    {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [AddZeroClass G] [Neg G] [AddGyrogroup G] [AddZeroClass H] [Neg H] [AddGyrogroup H]
    [IsTopologicalAddGyrogroup G] [IsTopologicalAddGyrogroup H] :
    IsTopologicalAddGyrogroup (G × H) where
  continuous_add := continuous_add
  continuous_neg := continuous_neg

/-! ### Continuity of Gyrations -/

namespace IsTopologicalAddGyrogroup

section Continuity

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
    [IsTopologicalAddGyrogroup G]

/-- Joint continuity of the Thomas gyration map `(x, y, z) ↦ AddGyrogroup.gyr x y z` on a
topological additive gyrogroup. -/
@[continuity, fun_prop]
theorem continuous_gyr :
    Continuous (fun p : G × G × G ↦ AddGyrogroup.gyr p.1 p.2.1 p.2.2) := by
  have h : (fun p : G × G × G ↦ AddGyrogroup.gyr p.1 p.2.1 p.2.2) =
      fun p ↦ -(p.1 + p.2.1) + (p.1 + (p.2.1 + p.2.2)) :=
    funext fun p ↦ AddGyrogroup.gyr_apply_eq p.1 p.2.1 p.2.2
  rw [h]
  fun_prop

/-- Joint continuity of the inverse Thomas gyration map
`(x, y, z) ↦ (AddGyrogroup.gyr x y).symm z` on a topological additive gyrogroup. -/
@[continuity, fun_prop]
theorem continuous_gyr_symm :
    Continuous (fun p : G × G × G ↦ (AddGyrogroup.gyr p.1 p.2.1).symm p.2.2) := by
  have h : (fun p : G × G × G ↦ (AddGyrogroup.gyr p.1 p.2.1).symm p.2.2) =
      fun p ↦ AddGyrogroup.gyr p.1 (AddGyrogroup.gyr p.1 p.2.1 (-p.2.1)) p.2.2 := by
    funext p
    rw [AddGyrogroup.gyr_symm_eq]
  rw [h]
  have hp1 : Continuous (fun p : G × G × G ↦ p.1) := continuous_fst
  have hp21 : Continuous (fun p : G × G × G ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hp22 : Continuous (fun p : G × G × G ↦ p.2.2) := continuous_snd.comp continuous_snd
  exact continuous_gyr.comp
    (hp1.prodMk ((continuous_gyr.comp (hp1.prodMk (hp21.prodMk hp21.neg))).prodMk hp22))

/-- Filter limit compatibility of `AddGyrogroup.gyr` in a topological additive gyrogroup. -/
theorem tendsto_gyr {α : Type*} {l : Filter α} {f g h : α → G} {a b c : G}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun x ↦ AddGyrogroup.gyr (f x) (g x) (h x)) l (𝓝 (AddGyrogroup.gyr a b c)) :=
  (continuous_gyr.tendsto (a, b, c)).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))

/-- Filter limit compatibility of `(AddGyrogroup.gyr · ·).symm` in a topological additive
gyrogroup. -/
theorem tendsto_gyr_symm {α : Type*} {l : Filter α} {f g h : α → G} {a b c : G}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun x ↦ (AddGyrogroup.gyr (f x) (g x)).symm (h x)) l
      (𝓝 ((AddGyrogroup.gyr a b).symm c)) :=
  (continuous_gyr_symm.tendsto (a, b, c)).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))

end Continuity

end IsTopologicalAddGyrogroup

section GyrFunProp

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G]
  [IsTopologicalAddGyrogroup G] {f g h : X → G} {s : Set X} {x : X}

/-- Continuity within a set of a composite Thomas gyration in a topological additive gyrogroup. -/
@[fun_prop]
theorem ContinuousWithinAt.gyr (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x)
    (hh : ContinuousWithinAt h s x) :
    ContinuousWithinAt (fun y ↦ AddGyrogroup.gyr (f y) (g y) (h y)) s x :=
  IsTopologicalAddGyrogroup.tendsto_gyr hf hg hh

/-- Continuity at a point of a composite Thomas gyration in a topological additive gyrogroup. -/
@[fun_prop]
theorem ContinuousAt.gyr (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hh : ContinuousAt h x) :
    ContinuousAt (fun y ↦ AddGyrogroup.gyr (f y) (g y) (h y)) x :=
  IsTopologicalAddGyrogroup.tendsto_gyr hf hg hh

/-- Continuity on a set of a composite Thomas gyration in a topological additive gyrogroup. -/
@[fun_prop]
theorem ContinuousOn.gyr (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun y ↦ AddGyrogroup.gyr (f y) (g y) (h y)) s :=
  fun y hy ↦ ContinuousWithinAt.gyr (hf y hy) (hg y hy) (hh y hy)

/-- Continuity of a composite Thomas gyration in a topological additive gyrogroup. -/
@[continuity, fun_prop]
theorem Continuous.gyr (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun y ↦ AddGyrogroup.gyr (f y) (g y) (h y)) :=
  IsTopologicalAddGyrogroup.continuous_gyr.comp (hf.prodMk (hg.prodMk hh))

/-- Continuity within a set of a composite inverse Thomas gyration in a topological additive
gyrogroup. -/
@[fun_prop]
theorem ContinuousWithinAt.gyr_symm (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x)
    (hh : ContinuousWithinAt h s x) :
    ContinuousWithinAt (fun y ↦ (AddGyrogroup.gyr (f y) (g y)).symm (h y)) s x :=
  IsTopologicalAddGyrogroup.tendsto_gyr_symm hf hg hh

/-- Continuity at a point of a composite inverse Thomas gyration in a topological additive
gyrogroup. -/
@[fun_prop]
theorem ContinuousAt.gyr_symm (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hh : ContinuousAt h x) :
    ContinuousAt (fun y ↦ (AddGyrogroup.gyr (f y) (g y)).symm (h y)) x :=
  IsTopologicalAddGyrogroup.tendsto_gyr_symm hf hg hh

/-- Continuity on a set of a composite inverse Thomas gyration in a topological additive
gyrogroup. -/
@[fun_prop]
theorem ContinuousOn.gyr_symm (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hh : ContinuousOn h s) :
    ContinuousOn (fun y ↦ (AddGyrogroup.gyr (f y) (g y)).symm (h y)) s :=
  fun y hy ↦ ContinuousWithinAt.gyr_symm (hf y hy) (hg y hy) (hh y hy)

/-- Continuity of a composite inverse Thomas gyration in a topological additive gyrogroup. -/
@[continuity, fun_prop]
theorem Continuous.gyr_symm (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun y ↦ (AddGyrogroup.gyr (f y) (g y)).symm (h y)) :=
  IsTopologicalAddGyrogroup.continuous_gyr_symm.comp (hf.prodMk (hg.prodMk hh))

end GyrFunProp

/-! ### Translation Homeomorphisms and Openness -/

namespace IsTopologicalAddGyrogroup

section Basic

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
    [IsTopologicalAddGyrogroup G]

/-- Left addition `x ↦ a + x` as a self-homeomorphism of a topological additive gyrogroup, with
inverse `y ↦ -a + y`. -/
@[expose]
def leftAddHomeomorph (a : G) : G ≃ₜ G where
  toFun x := a + x
  invFun y := -a + y
  left_inv := AddGyrogroup.neg_add_cancel_left a
  right_inv := AddGyrogroup.add_neg_cancel_left a
  continuous_toFun := continuous_const.add continuous_id
  continuous_invFun := continuous_const.add continuous_id

/-- Evaluation of `leftAddHomeomorph a` at `x`. -/
@[simp, grind =]
theorem leftAddHomeomorph_apply (a x : G) : leftAddHomeomorph a x = a + x := rfl

/-- Evaluation of `(leftAddHomeomorph a).symm` at `y`. -/
@[simp, grind =]
theorem leftAddHomeomorph_symm_apply (a y : G) : (leftAddHomeomorph a).symm y = -a + y := rfl

/-- The inverse of `leftAddHomeomorph a` is `leftAddHomeomorph (-a)`. -/
theorem leftAddHomeomorph_symm (a : G) :
    (leftAddHomeomorph a).symm = leftAddHomeomorph (-a) :=
  Homeomorph.ext fun _ ↦ rfl

/-- Right addition `x ↦ x + a` as a self-homeomorphism of a topological additive gyrogroup, with
inverse `y ↦ y + AddGyrogroup.gyr y a (-a)`. -/
@[expose]
def rightAddHomeomorph (a : G) : G ≃ₜ G where
  toFun x := x + a
  invFun y := y + AddGyrogroup.gyr y a (-a)
  left_inv x := by
    dsimp only
    rw [AddGyrogroup.gyr_add_left, ← AddGyrogroup.add_assoc_gyr,
      AddGyrogroup.add_neg_cancel, add_zero]
  right_inv y := AddGyrogroup.add_gyr_neg_add_cancel_right y a
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := by fun_prop

/-- Evaluation of `rightAddHomeomorph a` at `x`. -/
@[simp, grind =]
theorem rightAddHomeomorph_apply (a x : G) : rightAddHomeomorph a x = x + a := rfl

/-- Evaluation of `(rightAddHomeomorph a).symm` at `y`. -/
@[simp, grind =]
theorem rightAddHomeomorph_symm_apply (a y : G) :
    (rightAddHomeomorph a).symm y = y + AddGyrogroup.gyr y a (-a) := rfl

/-- Additive negation `x ↦ -x` as a self-homeomorphism of a topological additive gyrogroup. -/
@[expose]
def negHomeomorph : G ≃ₜ G where
  toFun x := -x
  invFun x := -x
  left_inv := AddGyrogroup.neg_neg
  right_inv := AddGyrogroup.neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

/-- Evaluation of `negHomeomorph` at `x`. -/
@[simp, grind =]
theorem negHomeomorph_apply (x : G) : negHomeomorph x = -x := rfl

/-- Evaluation of `negHomeomorph.symm` at `y`. -/
@[simp, grind =]
theorem negHomeomorph_symm_apply (y : G) : (negHomeomorph : G ≃ₜ G).symm y = -y := rfl

/-- Negation homeomorphism is self-inverse. -/
theorem negHomeomorph_symm : (negHomeomorph : G ≃ₜ G).symm = negHomeomorph :=
  rfl

/-- Left addition by any fixed element is an open map in a topological additive gyrogroup. -/
theorem isOpenMap_add_left (a : G) : IsOpenMap (a + ·) :=
  (leftAddHomeomorph a).isOpenMap

/-- Right addition by any fixed element is an open map in a topological additive gyrogroup. -/
theorem isOpenMap_add_right (a : G) : IsOpenMap (· + a) :=
  (rightAddHomeomorph a).isOpenMap

/-- Additive negation is an open map in a topological additive gyrogroup. -/
theorem isOpenMap_neg : IsOpenMap (Neg.neg : G → G) :=
  (negHomeomorph : G ≃ₜ G).isOpenMap

/-- Left addition by any fixed element is a homeomorphism in a topological additive gyrogroup. -/
theorem isHomeomorph_add_left (a : G) : IsHomeomorph (a + ·) :=
  (leftAddHomeomorph a).isHomeomorph

/-- Right addition by any fixed element is a homeomorphism in a topological additive gyrogroup. -/
theorem isHomeomorph_add_right (a : G) : IsHomeomorph (· + a) :=
  (rightAddHomeomorph a).isHomeomorph

/-- Additive negation is a homeomorphism in a topological additive gyrogroup. -/
theorem isHomeomorph_neg : IsHomeomorph (Neg.neg : G → G) :=
  (negHomeomorph : G ≃ₜ G).isHomeomorph

/-- Left addition pushes the neighborhood filter at `x` to the neighborhood filter at `a + x`. -/
theorem map_add_left_nhds (a x : G) : Filter.map (a + ·) (𝓝 x) = 𝓝 (a + x) :=
  (leftAddHomeomorph a).map_nhds_eq x

/-- Left addition pushes the neighborhood filter at `0` to the neighborhood filter at `a`. -/
theorem map_add_left_nhds_zero (a : G) : Filter.map (a + ·) (𝓝 0) = 𝓝 a := by
  simpa only [add_zero] using map_add_left_nhds a 0

/-- Right addition pushes the neighborhood filter at `x` to the neighborhood filter at `x + a`. -/
theorem map_add_right_nhds (a x : G) : Filter.map (· + a) (𝓝 x) = 𝓝 (x + a) :=
  (rightAddHomeomorph a).map_nhds_eq x

/-- Right addition pushes the neighborhood filter at `0` to the neighborhood filter at `a`. -/
theorem map_add_right_nhds_zero (a : G) : Filter.map (· + a) (𝓝 0) = 𝓝 a := by
  simpa only [zero_add] using map_add_right_nhds a 0

/-- Negation preserves the neighborhood filter at `0`. -/
theorem map_neg_nhds_zero : Filter.map (Neg.neg : G → G) (𝓝 0) = 𝓝 0 := by
  have h := (negHomeomorph : G ≃ₜ G).map_nhds_eq 0
  rwa [show ⇑(negHomeomorph : G ≃ₜ G) = Neg.neg from rfl, AddGyrogroup.neg_zero] at h

/-- Negation of a neighborhood of `0` is again a neighborhood of `0`. -/
theorem neg_mem_nhds_zero {U : Set G} (hU : U ∈ 𝓝 (0 : G)) : -U ∈ 𝓝 (0 : G) := by
  have hpre : -U = Neg.neg ⁻¹' U := by
    ext x
    simp [Set.mem_neg]
  rw [hpre]
  exact continuous_neg.continuousAt (x := (0 : G)) (by simpa only [AddGyrogroup.neg_zero] using hU)

/-- Pointwise negation `-s` is open if and only if `s` is open. -/
theorem isOpen_neg_iff {s : Set G} : IsOpen (-s) ↔ IsOpen s := by
  have hpre : -s = (negHomeomorph : G ≃ₜ G) ⁻¹' s := by
    ext x
    simp [Set.mem_neg]
  rw [hpre]
  exact (negHomeomorph : G ≃ₜ G).isOpen_preimage

/-- Pointwise negation `-s` is closed if and only if `s` is closed. -/
theorem isClosed_neg_iff {s : Set G} : IsClosed (-s) ↔ IsClosed s := by
  have hpre : -s = (negHomeomorph : G ≃ₜ G) ⁻¹' s := by
    ext x
    simp [Set.mem_neg]
  rw [hpre]
  exact (negHomeomorph : G ≃ₜ G).isClosed_preimage

/-- Pointwise negation commutes with topological closure in a topological additive gyrogroup. -/
theorem neg_closure (s : Set G) : -closure s = closure (-s) := by
  have h1 : -closure s = (negHomeomorph : G ≃ₜ G) ⁻¹' closure s := by
    ext x
    simp [Set.mem_neg]
  have h2 : -s = (negHomeomorph : G ≃ₜ G) ⁻¹' s := by
    ext x
    simp [Set.mem_neg]
  rw [h1, h2]
  exact (negHomeomorph : G ≃ₜ G).preimage_closure s

/-- Pointwise sum `s + t` is open whenever `t` is open. -/
theorem isOpen_add_left {s t : Set G} (ht : IsOpen t) : IsOpen (s + t) := by
  have hunion : s + t = ⋃ a ∈ s, (a + ·) '' t := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_image, exists_prop]
  rw [hunion]
  exact isOpen_biUnion fun a _ ↦ isOpenMap_add_left a t ht

/-- Pointwise sum `s + t` is open whenever `s` is open. -/
theorem isOpen_add_right {s t : Set G} (hs : IsOpen s) : IsOpen (s + t) := by
  have hunion : s + t = ⋃ b ∈ t, (· + b) '' s := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, a, ha, hab⟩,
      fun ⟨b, hb, a, ha, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩⟩
  rw [hunion]
  exact isOpen_biUnion fun b _ ↦ isOpenMap_add_right b s hs

/-! ### Regularity, Separation, First-Countability, and Shrinking Bases -/

/-- Every topological additive gyrogroup is a regular space. -/
scoped instance (priority := 100) toRegularSpace : RegularSpace G := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun a s hs ↦ ?_
  have hs0 : (leftAddHomeomorph a) ⁻¹' s ∈ 𝓝 (0 : G) := by
    have hcont : ContinuousAt (leftAddHomeomorph a) 0 :=
      (leftAddHomeomorph a).continuous.continuousAt
    rw [ContinuousAt, leftAddHomeomorph_apply, add_zero] at hcont
    exact hcont hs
  let Φ : G × G → G := fun p ↦ p.1 + AddGyrogroup.gyr p.1 p.2 (-p.2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ0 : Φ (0, 0) = 0 := by simp [Φ]
  have hΦ_nhds : Φ ⁻¹' ((leftAddHomeomorph a) ⁻¹' s) ∈ 𝓝 ((0, 0) : G × G) := by
    have hcont : ContinuousAt Φ (0, 0) := hΦ_cont.continuousAt
    rw [ContinuousAt, hΦ0] at hcont
    exact hcont hs0
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hΦ_nhds
  rcases hΦ_nhds with ⟨W, hW, V, hV, hWV⟩
  have hclosure : closure W ⊆ (leftAddHomeomorph a) ⁻¹' s := by
    intro y hy
    have hyV : (leftAddHomeomorph y) '' V ∈ 𝓝 y := by
      have hmap := (leftAddHomeomorph y).map_nhds_eq 0
      rw [leftAddHomeomorph_apply, add_zero] at hmap
      rw [← hmap]
      exact Filter.image_mem_map hV
    obtain ⟨x, ⟨v, hv, hxv⟩, hxW⟩ := mem_closure_iff_nhds.mp hy _ hyV
    have hy_eq : y = Φ (x, v) := by
      rw [leftAddHomeomorph_apply] at hxv
      dsimp only [Φ]
      rw [← hxv, AddGyrogroup.gyr_add_left, ← AddGyrogroup.add_assoc_gyr,
        AddGyrogroup.add_neg_cancel, add_zero]
    rw [hy_eq]
    exact hWV (Set.mk_mem_prod hxW hv)
  refine ⟨(leftAddHomeomorph a) '' closure W, ?_, ?_, ?_⟩
  · have hmap := (leftAddHomeomorph a).map_nhds_eq 0
    rw [leftAddHomeomorph_apply, add_zero] at hmap
    rw [← hmap]
    exact Filter.image_mem_map (mem_of_superset hW subset_closure)
  · exact (leftAddHomeomorph a).isClosedMap _ isClosed_closure
  · exact Set.image_subset_iff.mpr hclosure

/-- Every $T_0$ topological additive gyrogroup is $T_3$. -/
theorem t3Space_of_t0Space [T0Space G] : T3Space G :=
  inferInstance

/-- Every $T_0$ topological additive gyrogroup is Hausdorff ($T_2$). -/
theorem t2Space_of_t0Space [T0Space G] : T2Space G :=
  inferInstance

/-- A topological additive gyrogroup whose identity singleton `{0}` is closed is $T_1$. -/
theorem t1Space_of_isClosed_singleton_zero (h0 : IsClosed ({0} : Set G)) : T1Space G := by
  refine ⟨fun x ↦ ?_⟩
  have himg : (leftAddHomeomorph x) '' ({0} : Set G) = {x} := by
    simp [Set.image_singleton]
  rw [← himg]
  exact (leftAddHomeomorph x).isClosedMap _ h0

/-- A topological additive gyrogroup is Hausdorff if and only if `{0}` is closed. -/
theorem t2Space_iff_isClosed_singleton_zero : T2Space G ↔ IsClosed ({0} : Set G) :=
  ⟨fun _ ↦ isClosed_singleton, fun h0 ↦
    have := t1Space_of_isClosed_singleton_zero h0
    t2Space_of_t0Space⟩

/-- A topological additive gyrogroup is $T_0$ if and only if it is Hausdorff. -/
theorem t0Space_iff_t2Space : T0Space G ↔ T2Space G :=
  ⟨fun _ ↦ t2Space_of_t0Space, fun _ ↦ inferInstance⟩

/-- A topological additive gyrogroup is first-countable if and only if its neighborhood filter at
`0` is countably generated. -/
theorem firstCountableTopology_iff_nhds_zero :
    FirstCountableTopology G ↔ (𝓝 (0 : G)).IsCountablyGenerated := by
  refine ⟨fun h ↦ h.nhds_generated_countable 0, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  rw [← map_add_left_nhds_zero a]
  infer_instance

/-- Given a neighborhood `U` of `0` in a topological additive gyrogroup, there exists a symmetric
open neighborhood `V` of `0` satisfying `V + V ⊆ U`. -/
theorem exists_symm_open_nhds_add_subset {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ -V = V ∧ V + V ⊆ U := by
  obtain ⟨W, hW_open, hW0, hWW⟩ := exists_open_nhds_zero_add_subset hU
  refine ⟨W ∩ -W, ?_, ?_, ?_, ?_⟩
  · exact hW_open.inter (isOpen_neg_iff.mpr hW_open)
  · exact ⟨hW0, by simp [Set.mem_neg, AddGyrogroup.neg_zero, hW0]⟩
  · ext x
    simp [Set.mem_neg, AddGyrogroup.neg_neg, and_comm]
  · exact (Set.add_subset_add Set.inter_subset_left Set.inter_subset_left).trans hWW

/-- Given a subset `H` containing `0` that is first-countable in the subspace topology, there
exists an antitone sequence `W : ℕ → Set G` of symmetric open neighborhoods of `0` satisfying
`W (n + 1) + W (n + 1) ⊆ W n` whose preimages in `H` form an antitone neighborhood basis of
`⟨0, h0⟩`. -/
theorem exists_antitone_symm_open_nhds_add_subset_basis
    {H : Set G} (h0 : (0 : G) ∈ H) [FirstCountableTopology H] :
    ∃ W : ℕ → Set G,
      Antitone W ∧
      (∀ n, IsOpen (W n)) ∧
      (∀ n, (0 : G) ∈ W n) ∧
      (∀ n, -(W n) = W n) ∧
      (∀ n, W (n + 1) + W (n + 1) ⊆ W n) ∧
      (𝓝 (⟨0, h0⟩ : H)).HasAntitoneBasis (fun n ↦ Subtype.val ⁻¹' W n) := by
  classical
  obtain ⟨B, hB⟩ := (𝓝 (⟨0, h0⟩ : H)).exists_antitone_basis
  have hU_ex : ∀ n, ∃ U ∈ 𝓝 (0 : G), (Subtype.val : H → G) ⁻¹' U ⊆ B n := fun n ↦
    Filter.mem_comap.mp (by rw [← nhds_subtype_eq_comap]; exact hB.mem n)
  choose U hU_nhds hU_sub using hU_ex
  let F : ℕ → { V : Set G // IsOpen V ∧ (0 : G) ∈ V ∧ -V = V } :=
    Nat.rec
      (let h := Classical.choose_spec (exists_symm_open_nhds_add_subset (hU_nhds 0))
       ⟨Classical.choose (exists_symm_open_nhds_add_subset (hU_nhds 0)), h.1, h.2.1, h.2.2.1⟩)
      (fun n prev ↦
        let hS : prev.1 ∩ U (n + 1) ∈ 𝓝 (0 : G) :=
          Filter.inter_mem (prev.2.1.mem_nhds prev.2.2.1) (hU_nhds (n + 1))
        let h := Classical.choose_spec (exists_symm_open_nhds_add_subset hS)
        ⟨Classical.choose (exists_symm_open_nhds_add_subset hS), h.1, h.2.1, h.2.2.1⟩)
  let W : ℕ → Set G := fun n ↦ (F n).1
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦ (F n).2.1
  have hW_zero : ∀ n, (0 : G) ∈ W n := fun n ↦ (F n).2.2.1
  have hW_symm : ∀ n, -(W n) = W n := fun n ↦ (F n).2.2.2
  have hW_add_inter : ∀ n, W (n + 1) + W (n + 1) ⊆ W n ∩ U (n + 1) := fun n ↦ by
    have hS : (F n).1 ∩ U (n + 1) ∈ 𝓝 (0 : G) :=
      Filter.inter_mem ((F n).2.1.mem_nhds (F n).2.2.1) (hU_nhds (n + 1))
    exact (Classical.choose_spec (exists_symm_open_nhds_add_subset hS)).2.2.2
  have hW_add : ∀ n, W (n + 1) + W (n + 1) ⊆ W n := fun n ↦
    (hW_add_inter n).trans Set.inter_subset_left
  have hW_succ_sub : ∀ n, W (n + 1) ⊆ W n := fun n x hx ↦ by
    have hmem : x + 0 ∈ W (n + 1) + W (n + 1) := Set.add_mem_add hx (hW_zero (n + 1))
    rw [add_zero] at hmem
    exact hW_add n hmem
  have hW_anti : Antitone W := antitone_nat_of_succ_le hW_succ_sub
  have hW_sub_U : ∀ n, W n ⊆ U n := fun n ↦ by
    cases n with
    | zero =>
      intro x hx
      have hmem : x + 0 ∈ W 0 + W 0 := Set.add_mem_add hx (hW_zero 0)
      rw [add_zero] at hmem
      exact (Classical.choose_spec (exists_symm_open_nhds_add_subset (hU_nhds 0))).2.2.2 hmem
    | succ n =>
      intro x hx
      have hmem : x + 0 ∈ W (n + 1) + W (n + 1) := Set.add_mem_add hx (hW_zero (n + 1))
      rw [add_zero] at hmem
      exact (hW_add_inter n hmem).2
  have hbasis : (𝓝 (⟨0, h0⟩ : H)).HasAntitoneBasis (fun n ↦ Subtype.val ⁻¹' W n) := by
    refine ⟨Filter.hasBasis_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun ⟨n, _, hns⟩ ↦ ?_⟩,
      fun _ _ hmn ↦ Set.preimage_mono (hW_anti hmn)⟩
    · obtain ⟨n, hnB⟩ := hB.mem_iff.mp hs
      exact ⟨n, trivial, (Set.preimage_mono (hW_sub_U n)).trans ((hU_sub n).trans hnB)⟩
    · have hWn : Subtype.val ⁻¹' W n ∈ 𝓝 (⟨0, h0⟩ : H) :=
        continuous_subtype_val.continuousAt (x := (⟨0, h0⟩ : H)) ((hW_open n).mem_nhds (hW_zero n))
      exact mem_of_superset hWn hns
  exact ⟨W, hW_anti, hW_open, hW_zero, hW_symm, hW_add, hbasis⟩

end Basic

end IsTopologicalAddGyrogroup

/-! ### Topological Structure on the Complex Möbius Disk -/

namespace MobiusDisk

/-- The coordinate map `MobiusDisk.val : MobiusDisk → ℂ` is injective. -/
theorem val_injective : Function.Injective MobiusDisk.val :=
  fun _ _ h ↦ MobiusDisk.ext h

/-- The canonical `MetricSpace` structure on `MobiusDisk` induced from `ℂ` via `MobiusDisk.val`,
simultaneously providing `TopologicalSpace`, `T2Space`, `FirstCountableTopology`, and
`MetrizableSpace`. -/
noncomputable instance instMetricSpace : MetricSpace MobiusDisk :=
  MetricSpace.induced MobiusDisk.val val_injective inferInstance

/-- Distance on `MobiusDisk` agrees with Euclidean distance on `ℂ`. -/
theorem dist_eq (z w : MobiusDisk) : dist z w = dist z.val w.val :=
  rfl

/-- `MobiusDisk.val : MobiusDisk → ℂ` is a uniform embedding. -/
theorem isUniformEmbedding_val : IsUniformEmbedding MobiusDisk.val :=
  ⟨⟨rfl⟩, val_injective⟩

/-- `MobiusDisk.val : MobiusDisk → ℂ` is a topological embedding. -/
theorem isEmbedding_val : IsEmbedding MobiusDisk.val :=
  isUniformEmbedding_val.isEmbedding

private lemma one_add_conj_mul_ne_zero (z w : MobiusDisk) :
    1 + starRingEnd ℂ z.val * w.val ≠ 0 := by
  intro h
  have hmul : starRingEnd ℂ z.val * w.val = -1 := _root_.eq_neg_of_add_eq_zero_right h
  have hnorm : ‖starRingEnd ℂ z.val * w.val‖ = 1 := by rw [hmul, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  have hlt : ‖z.val‖ * ‖w.val‖ < 1 := by
    nlinarith [norm_nonneg z.val, norm_nonneg w.val, z.norm_lt_one, w.norm_lt_one]
  exact hlt.ne hnorm

/-- `MobiusDisk` equipped with Möbius addition and negation is a topological additive
gyrogroup. -/
instance instIsTopologicalAddGyrogroup : IsTopologicalAddGyrogroup MobiusDisk where
  continuous_add := by
    rw [isEmbedding_val.continuous_iff]
    have hval : (MobiusDisk.val ∘ fun p : MobiusDisk × MobiusDisk ↦ p.1 + p.2) =
        fun p ↦ (p.1.val + p.2.val) / (1 + starRingEnd ℂ p.1.val * p.2.val) := by
      funext p
      exact val_add p.1 p.2
    rw [hval]
    have h1 : Continuous (fun p : MobiusDisk × MobiusDisk ↦ p.1.val) :=
      isEmbedding_val.continuous.comp continuous_fst
    have h2 : Continuous (fun p : MobiusDisk × MobiusDisk ↦ p.2.val) :=
      isEmbedding_val.continuous.comp continuous_snd
    exact (h1.add h2).div
      (continuous_const.add ((Complex.continuous_conj.comp h1).mul h2))
      (fun p ↦ one_add_conj_mul_ne_zero p.1 p.2)
  continuous_neg := by
    rw [isEmbedding_val.continuous_iff]
    have hval : (MobiusDisk.val ∘ fun z : MobiusDisk ↦ -z) = fun z ↦ -z.val := by
      funext z
      exact val_neg z
    rw [hval]
    exact isEmbedding_val.continuous.neg

/-- `MobiusDisk × ℝ` is a topological additive gyrogroup under the product topology and
product gyrogroup operations. -/
instance instIsTopologicalAddGyrogroupProdReal : IsTopologicalAddGyrogroup (MobiusDisk × ℝ) :=
  inferInstance

end MobiusDisk

end PaperLib
