module

public import PaperLib.CategoryTheory.Groupoid.AlmostGroupoid.Defs
public import PaperLib.CategoryTheory.Groupoid.PartialNormal
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Almost Subgroupoids, Normality, Morphisms, Isomorphisms, and Concrete Separation Witnesses

Builds on `PaperLib.CategoryTheory.Groupoid.AlmostGroupoid.Defs` to develop the structural and
categorical theory of almost groupoids (M. Ivan 2023; Gh. Ivan 2025):

1. **Subgroupoids and normality**: `IsSubgroupoidClosed`, `IsSubgroupoid`, two-sorted pair
   characterization `IsSubgroupoidPair`, induced structure `induce`, `IsWideClosed`,
   `IsWideSubgroupoid`, local conjugation `conj`, `IsNormalClosed`, `IsNormalSubgroupoid`,
   canonical examples (`units_isNormalSubgroupoid`, `isotropySet_isSubgroupoid`,
   `isotropyBundle_eq_univ`, `univ_isNormalSubgroupoid`), and exact equivalence with
   `PartialGroupoid` subgroupoids, normality, and strict normality under `toPartialGroupoid`.
2. **Morphisms and isomorphisms**: `IsHom`, `isHom_iff`, two-map characterization `isHom_iff_pair`,
   preservation of local units (`IsHom.map_θ`, `IsHom.map_mem_units`), inverses (`IsHom.map_inv`),
   and composable products (`IsHom.map_mul`), bridge `IsHom.toPartialGroupoidHom`, bundled `Hom`
   (`FunLike`) and `Iso` (`EquivLike`), and automatic inverse homomorphism theorem
   `exists_iso_iff_bijective_and_isHom`.
3. **Concrete `[Nontrivial]` witnesses**: the order-6 abelian almost groupoid
   `Bool × Multiplicative (ZMod 3)` (neither a group nor null) with its surjective second-projection
   morphism, the non-abelian almost groupoid `Bool × Equiv.Perm (Fin 3)`, and the impossibility of
   realizing `PartialGroupoid.pair Bool` as `𝒜.toPartialGroupoid`.

## Main definitions

- `PaperLib.CategoryTheory.AlmostGroupoid.IsSubgroupoidClosed`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsSubgroupoid`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsSubgroupoidPair`,
  `PaperLib.CategoryTheory.AlmostGroupoid.induce`: almost subgroupoids, two-sorted pairs, and
  induced almost groupoid structures.
- `PaperLib.CategoryTheory.AlmostGroupoid.IsWideClosed`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsWideSubgroupoid`,
  `PaperLib.CategoryTheory.AlmostGroupoid.conj`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsNormalClosed`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsNormalSubgroupoid`: wide subgroupoids, local
  conjugation, and normal almost subgroupoids.
- `PaperLib.CategoryTheory.AlmostGroupoid.IsHom`, `PaperLib.CategoryTheory.AlmostGroupoid.Hom`,
  `PaperLib.CategoryTheory.AlmostGroupoid.Iso`: almost groupoid morphisms and isomorphisms.

## Main results

- `PaperLib.CategoryTheory.AlmostGroupoid.units_isNormalSubgroupoid`,
  `PaperLib.CategoryTheory.AlmostGroupoid.isotropySet_isSubgroupoid`,
  `PaperLib.CategoryTheory.AlmostGroupoid.isotropyBundle_eq_univ`,
  `PaperLib.CategoryTheory.AlmostGroupoid.univ_isNormalSubgroupoid`: canonical subgroupoids and
  normal subgroupoids.
- `PaperLib.CategoryTheory.AlmostGroupoid.toPartialGroupoid_isSubgroupoidClosed_iff`,
  `PaperLib.CategoryTheory.AlmostGroupoid.toPartialGroupoid_isNormalClosed_iff`,
  `PaperLib.CategoryTheory.AlmostGroupoid.toPartialGroupoid_isStrictlyNormalClosed_iff`:
  equivalence with partial-groupoid normality and automatic strict normality.
- `PaperLib.CategoryTheory.AlmostGroupoid.isHom_iff`,
  `PaperLib.CategoryTheory.AlmostGroupoid.isHom_iff_pair`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsHom.map_θ`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsHom.map_inv`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsHom.map_mul`,
  `PaperLib.CategoryTheory.AlmostGroupoid.exists_iso_iff_bijective_and_isHom`: automatic unit and
  inverse preservation and bijective-homomorphism criterion for isomorphisms.
- `PaperLib.CategoryTheory.AlmostGroupoid.bool_prod_zmod3_properties`,
  `PaperLib.CategoryTheory.AlmostGroupoid.not_isAbelian_bool_prod_perm3`,
  `PaperLib.CategoryTheory.AlmostGroupoid.not_exists_toPartialGroupoid_eq_pair_bool`: concrete
  separation witnesses.

## References

- P. J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold, 1971.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, 1998, `doi:10.1007/978-1-4757-4721-8`, ISBN 978-0-387-98403-2.
- Gh. Ivan, *On three generalizations of the group concept: groupoid, generalized group and almost
  groupoid*, `arXiv:2510.27652` (2025).
- M. Ivan, *Almost groupoids and their substructures*, `arXiv:2602.04897` (2026).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
namespace AlmostGroupoid
universe u v w

/-! ### Subgroupoids, Wide Subgroupoids, and Induced Almost Groupoids -/

section Subgroupoid
variable {G : Type u} (𝒜 : AlmostGroupoid G)

/-- A subset `H ⊆ G` is *subgroupoid-closed* in `𝒜` if it is closed under `inv` and composable
multiplication `mul`. -/
def IsSubgroupoidClosed (H : Set G) : Prop :=
  (∀ ⦃x : G⦄, x ∈ H → 𝒜.inv x ∈ H) ∧
    (∀ ⦃x y : G⦄, x ∈ H → y ∈ H → (hxy : 𝒜.Comp x y) → 𝒜.mul x y hxy ∈ H)

lemma isSubgroupoidClosed_def (H : Set G) :
    𝒜.IsSubgroupoidClosed H = ((∀ ⦃x : G⦄, x ∈ H → 𝒜.inv x ∈ H) ∧
      (∀ ⦃x y : G⦄, x ∈ H → y ∈ H → (hxy : 𝒜.Comp x y) → 𝒜.mul x y hxy ∈ H)) := by rfl

/-- Characterization of `IsSubgroupoidClosed` in terms of `mul?`. -/
theorem isSubgroupoidClosed_iff_mul? {H : Set G} :
    𝒜.IsSubgroupoidClosed H ↔ (∀ ⦃x : G⦄, x ∈ H → 𝒜.inv x ∈ H) ∧
      (∀ ⦃x y z : G⦄, x ∈ H → y ∈ H → 𝒜.mul? x y = some z → z ∈ H) :=
  ⟨fun ⟨hi, hm⟩ ↦ ⟨hi, fun _ _ _ hx hy hz ↦
      let ⟨hc, heq⟩ := 𝒜.mul?_eq_some_iff.mp hz; heq ▸ hm hx hy hc⟩,
    fun ⟨hi, hm⟩ ↦ ⟨hi, fun _ _ hx hy hxy ↦ hm hx hy (𝒜.mul?_eq_some hxy)⟩⟩

lemma IsSubgroupoidClosed.inv_mem {𝒜 : AlmostGroupoid G} {H : Set G}
    (hH : 𝒜.IsSubgroupoidClosed H) {x : G} (hx : x ∈ H) : 𝒜.inv x ∈ H := hH.1 hx

lemma IsSubgroupoidClosed.mul_mem {𝒜 : AlmostGroupoid G} {H : Set G}
    (hH : 𝒜.IsSubgroupoidClosed H) {x y : G} (hx : x ∈ H) (hy : y ∈ H) (hxy : 𝒜.Comp x y) :
    𝒜.mul x y hxy ∈ H := hH.2 hx hy hxy

lemma IsSubgroupoidClosed.mul?_mem {𝒜 : AlmostGroupoid G} {H : Set G}
    (hH : 𝒜.IsSubgroupoidClosed H) {x y z : G} (hx : x ∈ H) (hy : y ∈ H)
    (hz : 𝒜.mul? x y = some z) : z ∈ H :=
  (𝒜.isSubgroupoidClosed_iff_mul?.mp hH).2 hx hy hz

lemma IsSubgroupoidClosed.θ_mem {𝒜 : AlmostGroupoid G} {H : Set G}
    (hH : 𝒜.IsSubgroupoidClosed H) {x : G} (hx : x ∈ H) : 𝒜.θ x ∈ H :=
  hH.mul?_mem (hH.inv_mem hx) hx (𝒜.mul?_inv_self x)

/-- For any subgroupoid-closed subset `H`, `θ '' H = H ∩ 𝒜.units`. -/
theorem IsSubgroupoidClosed.image_θ_eq_inter_units {𝒜 : AlmostGroupoid G} {H : Set G}
    (hH : 𝒜.IsSubgroupoidClosed H) : 𝒜.θ '' H = H ∩ 𝒜.units := by
  ext u
  refine ⟨?_, fun ⟨huH, huU⟩ ↦ ⟨u, huH, 𝒜.mem_units_iff.mp huU⟩⟩
  rintro ⟨x, hxH, rfl⟩
  exact ⟨hH.θ_mem hxH, 𝒜.θ_mem_units x⟩

/-- An *almost subgroupoid* of `𝒜` is a nonempty subgroupoid-closed subset `H ⊆ G`. -/
def IsSubgroupoid (H : Set G) : Prop := H.Nonempty ∧ 𝒜.IsSubgroupoidClosed H

lemma isSubgroupoid_def (H : Set G) :
    𝒜.IsSubgroupoid H = (H.Nonempty ∧ 𝒜.IsSubgroupoidClosed H) := by rfl

/-- Two-sorted *almost subgroupoid pair* `(H, H₀)` consisting of nonempty subsets `H ⊆ G` and
`H₀ ⊆ 𝒜.units` with `θ '' H = H₀` and `H` closed under `inv` and composable `mul`. -/
def IsSubgroupoidPair (H H₀ : Set G) : Prop :=
  H.Nonempty ∧ H₀.Nonempty ∧ H₀ ⊆ 𝒜.units ∧ 𝒜.θ '' H = H₀ ∧ 𝒜.IsSubgroupoidClosed H

lemma isSubgroupoidPair_def (H H₀ : Set G) :
    𝒜.IsSubgroupoidPair H H₀ =
      (H.Nonempty ∧ H₀.Nonempty ∧ H₀ ⊆ 𝒜.units ∧ 𝒜.θ '' H = H₀ ∧ 𝒜.IsSubgroupoidClosed H) := by rfl

/-- `(H, H₀)` is an almost subgroupoid pair iff `H` is an almost subgroupoid and `H₀ = θ '' H`. -/
theorem isSubgroupoidPair_iff_isSubgroupoid {H H₀ : Set G} :
    𝒜.IsSubgroupoidPair H H₀ ↔ 𝒜.IsSubgroupoid H ∧ H₀ = 𝒜.θ '' H := by
  refine ⟨fun ⟨hne, _, _, himg, hcl⟩ ↦ ⟨⟨hne, hcl⟩, himg.symm⟩, fun ⟨⟨hne, hcl⟩, hEq⟩ ↦ ?_⟩
  subst hEq
  exact ⟨hne, hne.image 𝒜.θ, by rintro _ ⟨x, _, rfl⟩; exact 𝒜.θ_mem_units x, rfl, hcl⟩

/-- Induced `AlmostGroupoid` structure on any subgroupoid-closed subset `H ⊆ G`. -/
noncomputable def induce {H : Set G} (hH : 𝒜.IsSubgroupoidClosed H) : AlmostGroupoid H :=
  ofPartialMul
    (fun a ↦ ⟨𝒜.θ a.1, hH.θ_mem a.2⟩)
    (fun a b hab ↦
      ⟨𝒜.mul a.1 b.1 (𝒜.comp_iff.mpr (congrArg Subtype.val hab)),
        hH.mul_mem a.2 b.2 (𝒜.comp_iff.mpr (congrArg Subtype.val hab))⟩)
    (fun a ↦ ⟨𝒜.inv a.1, hH.inv_mem a.2⟩)
    (fun a ↦ Subtype.ext (𝒜.θ_θ a.1))
    (fun a ↦ Subtype.ext (𝒜.θ_inv a.1))
    (fun _ _ hab ↦ Subtype.ext (𝒜.θ_mul (𝒜.comp_iff.mpr (congrArg Subtype.val hab))))
    (fun _ _ _ hab hbc ↦ Subtype.ext (𝒜.mul_assoc
      (𝒜.comp_iff.mpr (congrArg Subtype.val hab))
      (𝒜.comp_iff.mpr (congrArg Subtype.val hbc))))
    (fun a ↦ Subtype.ext (𝒜.mul_θ_left a.1))
    (fun a ↦ Subtype.ext (𝒜.mul_θ_right a.1))
    (fun a ↦ Subtype.ext (𝒜.mul_inv_self a.1))
    (fun a ↦ Subtype.ext (𝒜.mul_self_inv a.1))

@[simp, grind =] lemma induce_θ {H : Set G} (hH : 𝒜.IsSubgroupoidClosed H) (a : H) :
    (𝒜.induce hH).θ a = ⟨𝒜.θ a.1, hH.θ_mem a.2⟩ := by
  exact ofPartialMul_θ _ _ _ _ _ _ _ _ _ _ _ a

lemma induce_comp_iff {H : Set G} (hH : 𝒜.IsSubgroupoidClosed H) {a b : H} :
    (𝒜.induce hH).Comp a b ↔ 𝒜.Comp a.1 b.1 := by
  simp [Subtype.ext_iff]

@[simp, grind =] lemma induce_mul_val {H : Set G} (hH : 𝒜.IsSubgroupoidClosed H) {a b : H}
    (hab : (𝒜.induce hH).Comp a b) :
    ((𝒜.induce hH).mul a b hab).1 = 𝒜.mul a.1 b.1 ((𝒜.induce_comp_iff hH).mp hab) := by
  have hθ : (⟨𝒜.θ a.1, hH.θ_mem a.2⟩ : H) = ⟨𝒜.θ b.1, hH.θ_mem b.2⟩ :=
    Subtype.ext (𝒜.comp_iff.mp ((𝒜.induce_comp_iff hH).mp hab))
  have hm : (𝒜.induce hH).mul? a b =
      some ⟨𝒜.mul a.1 b.1 ((𝒜.induce_comp_iff hH).mp hab),
        hH.mul_mem a.2 b.2 ((𝒜.induce_comp_iff hH).mp hab)⟩ :=
    ofPartialMul_mul?_of_eq _ _ _ _ _ _ _ _ _ _ _ hθ
  exact congrArg Subtype.val ((𝒜.induce hH).mul_eq_of_mul?_eq_some hm hab)

@[simp, grind =] lemma induce_inv {H : Set G} (hH : 𝒜.IsSubgroupoidClosed H) (a : H) :
    (𝒜.induce hH).inv a = ⟨𝒜.inv a.1, hH.inv_mem a.2⟩ := by
  exact ofPartialMul_inv _ _ _ _ _ _ _ _ _ _ _ a

@[simp, grind =] lemma induce_units {H : Set G} (hH : 𝒜.IsSubgroupoidClosed H) :
    (𝒜.induce hH).units = Subtype.val ⁻¹' 𝒜.units := by
  ext a; simp [Subtype.ext_iff]

lemma induce_mul?_map_val {H : Set G} (hH : 𝒜.IsSubgroupoidClosed H) (a b : H) :
    ((𝒜.induce hH).mul? a b).map Subtype.val = 𝒜.mul? a.1 b.1 := by
  by_cases hc : 𝒜.Comp a.1 b.1
  · have hc' : (𝒜.induce hH).Comp a b := (𝒜.induce_comp_iff hH).mpr hc
    rw [(𝒜.induce hH).mul?_eq_some hc', 𝒜.mul?_eq_some hc, Option.map_some, induce_mul_val]
  · have hc' : ¬ (𝒜.induce hH).Comp a b := fun h ↦ hc ((𝒜.induce_comp_iff hH).mp h)
    rw [(𝒜.induce hH).mul?_eq_none_iff.mpr hc', 𝒜.mul?_eq_none_iff.mpr hc, Option.map_none]

/-- A subset `H ⊆ G` is *wide-closed* in `𝒜` if it is subgroupoid-closed and contains `𝒜.units`. -/
def IsWideClosed (H : Set G) : Prop := 𝒜.IsSubgroupoidClosed H ∧ 𝒜.units ⊆ H

lemma isWideClosed_def (H : Set G) :
    𝒜.IsWideClosed H = (𝒜.IsSubgroupoidClosed H ∧ 𝒜.units ⊆ H) := by rfl

/-- A *wide almost subgroupoid* of `𝒜` is an almost subgroupoid containing all units of `𝒜`. -/
def IsWideSubgroupoid (H : Set G) : Prop := 𝒜.IsSubgroupoid H ∧ 𝒜.units ⊆ H

lemma isWideSubgroupoid_def (H : Set G) :
    𝒜.IsWideSubgroupoid H = (𝒜.IsSubgroupoid H ∧ 𝒜.units ⊆ H) := by rfl

/-- Every wide almost subgroupoid `H` satisfies `θ '' H = 𝒜.units`. -/
theorem IsWideSubgroupoid.image_θ_eq_units {𝒜 : AlmostGroupoid G} {H : Set G}
    (hH : 𝒜.IsWideSubgroupoid H) : 𝒜.θ '' H = 𝒜.units := by
  rw [hH.1.2.image_θ_eq_inter_units, Set.inter_eq_right.mpr hH.2]

/-- `H` is a wide almost subgroupoid iff `(H, 𝒜.units)` is an almost subgroupoid pair. -/
theorem isWideSubgroupoid_iff_isSubgroupoidPair_units {H : Set G} :
    𝒜.IsWideSubgroupoid H ↔ 𝒜.IsSubgroupoidPair H 𝒜.units := by
  rw [isSubgroupoidPair_iff_isSubgroupoid, isWideSubgroupoid_def]
  refine ⟨fun ⟨hS, hw⟩ ↦ ⟨hS, (IsWideSubgroupoid.image_θ_eq_units ⟨hS, hw⟩).symm⟩,
    fun ⟨hS, hEq⟩ ↦ ⟨hS, ?_⟩⟩
  rw [hEq, hS.2.image_θ_eq_inter_units]
  exact Set.inter_subset_left

/-- Local conjugate `g * h * g⁻¹` of `h` by `g` on composable pairs `𝒜.Comp g h`. -/
def conj (g h : G) (hgh : 𝒜.Comp g h) : G :=
  𝒜.mul (𝒜.mul g h hgh) (𝒜.inv g) (𝒜.comp_iff.mpr ((𝒜.θ_mul hgh).trans (𝒜.θ_inv g).symm))

lemma conj_def (g h : G) (hgh : 𝒜.Comp g h) :
    𝒜.conj g h hgh =
      𝒜.mul (𝒜.mul g h hgh) (𝒜.inv g)
        (𝒜.comp_iff.mpr ((𝒜.θ_mul hgh).trans (𝒜.θ_inv g).symm)) := by rfl

@[simp, grind =] lemma θ_conj {g h : G} (hgh : 𝒜.Comp g h) :
    𝒜.θ (𝒜.conj g h hgh) = 𝒜.θ g := by
  rw [conj_def, 𝒜.θ_mul, 𝒜.θ_mul]

/-- A subset `H ⊆ G` is *normal-closed* in `𝒜` if it is wide-closed and closed under local
conjugation `g * h * g⁻¹` whenever `𝒜.Comp g h`. -/
def IsNormalClosed (H : Set G) : Prop :=
  𝒜.IsWideClosed H ∧ ∀ ⦃g h : G⦄, h ∈ H → (hgh : 𝒜.Comp g h) → 𝒜.conj g h hgh ∈ H

lemma isNormalClosed_def (H : Set G) :
    𝒜.IsNormalClosed H =
      (𝒜.IsWideClosed H ∧ ∀ ⦃g h : G⦄, h ∈ H → (hgh : 𝒜.Comp g h) → 𝒜.conj g h hgh ∈ H) := by rfl

/-- A *normal almost subgroupoid* of `𝒜` is a nonempty normal-closed subset of `G`. -/
def IsNormalSubgroupoid (H : Set G) : Prop := H.Nonempty ∧ 𝒜.IsNormalClosed H

lemma isNormalSubgroupoid_def (H : Set G) :
    𝒜.IsNormalSubgroupoid H = (H.Nonempty ∧ 𝒜.IsNormalClosed H) := by rfl

/-- `H` is a normal almost subgroupoid iff it is a wide almost subgroupoid closed under `conj`. -/
theorem isNormalSubgroupoid_iff_isWideSubgroupoid {H : Set G} :
    𝒜.IsNormalSubgroupoid H ↔
      𝒜.IsWideSubgroupoid H ∧ ∀ ⦃g h : G⦄, h ∈ H → (hgh : 𝒜.Comp g h) → 𝒜.conj g h hgh ∈ H := by
  rw [isNormalSubgroupoid_def, isNormalClosed_def, isWideClosed_def, isWideSubgroupoid_def,
    isSubgroupoid_def]
  tauto

/-- The unit set `𝒜.units` is normal-closed in `𝒜`. -/
theorem units_isNormalClosed : 𝒜.IsNormalClosed 𝒜.units := by
  refine ⟨⟨⟨fun u hu ↦ by rw [𝒜.inv_eq_of_mem_units hu]; exact hu,
    fun u v hu hv huv ↦ ?_⟩, subset_rfl⟩, fun g u hu hgu ↦ ?_⟩
  · have heq : u = v := (𝒜.mem_units_iff.mp hu).symm.trans
      ((𝒜.comp_iff.mp huv).trans (𝒜.mem_units_iff.mp hv))
    subst heq
    rw [𝒜.mul_θ_of_mem_units hu]
    exact hu
  · have hmul : 𝒜.mul g u hgu = g := 𝒜.mul_right_of_mem_units hu hgu
    have hc : 𝒜.Comp (𝒜.mul g u hgu) (𝒜.inv g) :=
      𝒜.comp_iff.mpr ((𝒜.θ_mul hgu).trans (𝒜.θ_inv g).symm)
    have hm : 𝒜.mul? (𝒜.mul g u hgu) (𝒜.inv g) = some (𝒜.θ g) := by
      rw [hmul]; exact 𝒜.mul?_self_inv g
    rw [conj_def, 𝒜.mul_eq_of_mul?_eq_some hm hc]
    exact 𝒜.θ_mem_units g

/-- On a nonempty carrier `G`, `𝒜.units` is a normal almost subgroupoid of `𝒜`. -/
theorem units_isNormalSubgroupoid [Nonempty G] : 𝒜.IsNormalSubgroupoid 𝒜.units :=
  let ⟨g⟩ := ‹Nonempty G›
  ⟨⟨𝒜.θ g, 𝒜.θ_mem_units g⟩, 𝒜.units_isNormalClosed⟩

/-- For every unit `u ∈ 𝒜.units`, the isotropy fiber `𝒜.isotropySet u` is an almost subgroupoid. -/
theorem isotropySet_isSubgroupoid {u : G} (hu : u ∈ 𝒜.units) :
    𝒜.IsSubgroupoid (𝒜.isotropySet u) :=
  ⟨⟨u, 𝒜.mem_isotropySet_iff.mpr (𝒜.mem_units_iff.mp hu)⟩,
    ⟨fun x hx ↦ by rw [mem_isotropySet_iff, 𝒜.θ_inv]; exact 𝒜.mem_isotropySet_iff.mp hx,
     fun x y hx _ hxy ↦ by rw [mem_isotropySet_iff, 𝒜.θ_mul]; exact 𝒜.mem_isotropySet_iff.mp hx⟩⟩

/-- For every unit `u ∈ 𝒜.units`, `(𝒜.isotropySet u, {u})` is an almost subgroupoid pair. -/
theorem isotropySet_isSubgroupoidPair {u : G} (hu : u ∈ 𝒜.units) :
    𝒜.IsSubgroupoidPair (𝒜.isotropySet u) {u} := by
  rw [isSubgroupoidPair_iff_isSubgroupoid]
  refine ⟨𝒜.isotropySet_isSubgroupoid hu, ?_⟩
  ext v
  simp only [Set.mem_singleton_iff, Set.mem_image, mem_isotropySet_iff]
  exact ⟨fun hv ↦ ⟨u, 𝒜.mem_units_iff.mp hu, (𝒜.mem_units_iff.mp hu).trans hv.symm⟩,
    fun ⟨_, hx, hv⟩ ↦ hv.symm.trans hx⟩

/-- The isotropy bundle `⋃ u ∈ 𝒜.units, 𝒜.isotropySet u` of an almost groupoid equals `Set.univ`. -/
theorem isotropyBundle_eq_univ : (⋃ u ∈ 𝒜.units, 𝒜.isotropySet u) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_isotropySet_iff, Set.mem_univ, iff_true]
  exact ⟨𝒜.θ x, 𝒜.θ_mem_units x, rfl⟩

/-- `Set.univ` is normal-closed in `𝒜`. -/
theorem univ_isNormalClosed : 𝒜.IsNormalClosed Set.univ :=
  ⟨⟨⟨fun _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩, Set.subset_univ _⟩, fun _ _ _ _ ↦ trivial⟩

/-- On a nonempty carrier `G`, `Set.univ` is a normal almost subgroupoid of `𝒜`. -/
theorem univ_isNormalSubgroupoid [Nonempty G] : 𝒜.IsNormalSubgroupoid Set.univ :=
  ⟨Set.univ_nonempty, 𝒜.univ_isNormalClosed⟩

/-- Intersection of two subgroupoid-closed subsets is subgroupoid-closed. -/
theorem inter_isSubgroupoidClosed {H K : Set G} (hH : 𝒜.IsSubgroupoidClosed H)
    (hK : 𝒜.IsSubgroupoidClosed K) : 𝒜.IsSubgroupoidClosed (H ∩ K) :=
  ⟨fun _ ⟨h1, h2⟩ ↦ ⟨hH.inv_mem h1, hK.inv_mem h2⟩,
   fun _ _ ⟨h1, h2⟩ ⟨k1, k2⟩ hxy ↦ ⟨hH.mul_mem h1 k1 hxy, hK.mul_mem h2 k2 hxy⟩⟩

/-- Intersection of two normal-closed subsets is normal-closed. -/
theorem inter_isNormalClosed {H K : Set G} (hH : 𝒜.IsNormalClosed H) (hK : 𝒜.IsNormalClosed K) :
    𝒜.IsNormalClosed (H ∩ K) :=
  ⟨⟨𝒜.inter_isSubgroupoidClosed hH.1.1 hK.1.1, Set.subset_inter hH.1.2 hK.1.2⟩,
   fun _ _ ⟨hh1, hh2⟩ hgh ↦ ⟨hH.2 hh1 hgh, hK.2 hh2 hgh⟩⟩

/-! ### Subgroupoid and Normality Equivalence with `PartialGroupoid` -/

/-- `H` is subgroupoid-closed in `𝒜.toPartialGroupoid` iff it is subgroupoid-closed in `𝒜`. -/
@[simp, grind =] theorem toPartialGroupoid_isSubgroupoidClosed_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsSubgroupoidClosed H ↔ 𝒜.IsSubgroupoidClosed H := by
  rw [PartialGroupoid.isSubgroupoidClosed_iff_mul?, 𝒜.isSubgroupoidClosed_iff_mul?]
  simp

/-- `H` is a subgroupoid of `𝒜.toPartialGroupoid` iff it is an almost subgroupoid of `𝒜`. -/
@[simp, grind =] theorem toPartialGroupoid_isSubgroupoid_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsSubgroupoid H ↔ 𝒜.IsSubgroupoid H := by
  rw [PartialGroupoid.isSubgroupoid_def, 𝒜.isSubgroupoid_def,
    toPartialGroupoid_isSubgroupoidClosed_iff]

/-- `H` is wide-closed in `𝒜.toPartialGroupoid` iff it is wide-closed in `𝒜`. -/
@[simp, grind =] theorem toPartialGroupoid_isWideClosed_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsWideClosed H ↔ 𝒜.IsWideClosed H := by
  rw [PartialGroupoid.isWideClosed_def, 𝒜.isWideClosed_def,
    toPartialGroupoid_isSubgroupoidClosed_iff, toPartialGroupoid_identities]

/-- `H` is a wide subgroupoid of `𝒜.toPartialGroupoid` iff it is a wide almost subgroupoid. -/
@[simp, grind =] theorem toPartialGroupoid_isWideSubgroupoid_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsWideSubgroupoid H ↔ 𝒜.IsWideSubgroupoid H := by
  rw [PartialGroupoid.isWideSubgroupoid_def, 𝒜.isWideSubgroupoid_def,
    toPartialGroupoid_isSubgroupoid_iff, toPartialGroupoid_identities]

/-- `H` is normal-closed in `𝒜.toPartialGroupoid` iff it is normal-closed in `𝒜`. -/
@[simp, grind =] theorem toPartialGroupoid_isNormalClosed_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsNormalClosed H ↔ 𝒜.IsNormalClosed H := by
  rw [PartialGroupoid.isNormalClosed_iff_conj, toPartialGroupoid_isWideClosed_iff,
    isNormalClosed_def]
  refine and_congr_right fun _ ↦ ⟨fun h g a ha hga ↦ ?_, fun h g a ag x ha hi h1 h2 ↦ ?_⟩
  · have hi : a ∈ 𝒜.toPartialGroupoid.isotropySet (𝒜.toPartialGroupoid.ran (𝒜.inv g)) := by
      simp [(𝒜.comp_iff.mp hga).symm]
    have hc1 : 𝒜.Comp a (𝒜.inv g) :=
      𝒜.comp_iff.mpr ((𝒜.comp_iff.mp hga).symm.trans (𝒜.θ_inv g).symm)
    have hc2 : 𝒜.Comp g (𝒜.mul a (𝒜.inv g) hc1) :=
      𝒜.comp_iff.mpr ((𝒜.comp_iff.mp hga).trans (𝒜.θ_mul hc1).symm)
    have h1 : 𝒜.toPartialGroupoid.mul? a (𝒜.inv g) = some (𝒜.mul a (𝒜.inv g) hc1) :=
      𝒜.mul?_eq_some hc1
    have h2 : 𝒜.toPartialGroupoid.mul? (𝒜.toPartialGroupoid.inv (𝒜.inv g))
        (𝒜.mul a (𝒜.inv g) hc1) = some (𝒜.conj g a hga) := by
      rw [toPartialGroupoid_inv, 𝒜.inv_inv g, toPartialGroupoid_mul?, conj_def,
        𝒜.mul_assoc hga hc1]
      exact 𝒜.mul?_eq_some hc2
    exact h (𝒜.inv g) a (𝒜.mul a (𝒜.inv g) hc1) (𝒜.conj g a hga) ha hi h1 h2
  · rw [toPartialGroupoid_ran, toPartialGroupoid_isotropySet, mem_isotropySet_iff] at hi
    rw [toPartialGroupoid_mul?] at h1
    rw [toPartialGroupoid_inv, toPartialGroupoid_mul?] at h2
    obtain ⟨hc1, rfl⟩ := 𝒜.mul?_eq_some_iff.mp h1
    obtain ⟨hc2, rfl⟩ := 𝒜.mul?_eq_some_iff.mp h2
    have hinv_a : 𝒜.Comp (𝒜.inv g) a := 𝒜.comp_iff.mpr ((𝒜.θ_inv g).trans hi.symm)
    have heq : 𝒜.mul (𝒜.inv g) (𝒜.mul a g hc1) hc2 = 𝒜.conj (𝒜.inv g) a hinv_a := by
      apply Option.some.inj
      have ha := 𝒜.mul?_assoc (𝒜.inv g) a g
      rw [𝒜.mul?_eq_some hc1, Option.bind_some, 𝒜.mul?_eq_some hc2,
        𝒜.mul?_eq_some hinv_a, Option.bind_some] at ha
      rw [ha, conj_def]
      have hc_r : 𝒜.Comp (𝒜.mul (𝒜.inv g) a hinv_a) (𝒜.inv (𝒜.inv g)) :=
        𝒜.comp_iff.mpr ((𝒜.θ_mul hinv_a).trans (𝒜.θ_inv (𝒜.inv g)).symm)
      rw [← 𝒜.mul?_eq_some hc_r, 𝒜.inv_inv g]
    rw [heq]
    exact h ha hinv_a

/-- Every normal-closed subset of `𝒜` is automatically *strictly normal-closed* in
`𝒜.toPartialGroupoid`, because `𝒜.toPartialGroupoid.isotropyBundle = Set.univ`. -/
@[simp, grind =] theorem toPartialGroupoid_isStrictlyNormalClosed_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsStrictlyNormalClosed H ↔ 𝒜.IsNormalClosed H := by
  rw [PartialGroupoid.isStrictlyNormalClosed_def, toPartialGroupoid_isNormalClosed_iff,
    toPartialGroupoid_isotropyBundle]
  simp

/-- `H` is a normal subgroupoid of `𝒜.toPartialGroupoid` iff it is a normal almost subgroupoid. -/
@[simp, grind =] theorem toPartialGroupoid_isNormalSubgroupoid_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsNormalSubgroupoid H ↔ 𝒜.IsNormalSubgroupoid H := by
  rw [PartialGroupoid.isNormalSubgroupoid_def, 𝒜.isNormalSubgroupoid_def,
    toPartialGroupoid_isNormalClosed_iff]

/-- `H` is a strictly normal subgroupoid of `𝒜.toPartialGroupoid` iff it is a normal almost
subgroupoid of `𝒜`. -/
@[simp, grind =] theorem toPartialGroupoid_isStrictlyNormalSubgroupoid_iff {H : Set G} :
    𝒜.toPartialGroupoid.IsStrictlyNormalSubgroupoid H ↔ 𝒜.IsNormalSubgroupoid H := by
  rw [PartialGroupoid.isStrictlyNormalSubgroupoid_def, 𝒜.isNormalSubgroupoid_def,
    toPartialGroupoid_isStrictlyNormalClosed_iff]

end Subgroupoid

/-! ### Morphisms and Isomorphisms of Almost Groupoids -/

section Morphisms
variable {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
variable {𝒜₁ : AlmostGroupoid G₁} {𝒜₂ : AlmostGroupoid G₂} {𝒜₃ : AlmostGroupoid G₃}

/-- A map `φ : G₁ → G₂` is an *almost groupoid morphism* if it preserves partial multiplication on
all composable pairs. -/
def IsHom (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) (φ : G₁ → G₂) : Prop :=
  ∀ ⦃x y : G₁⦄, 𝒜₁.Comp x y → 𝒜₂.mul? (φ x) (φ y) = (𝒜₁.mul? x y).map φ

lemma isHom_def (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) (φ : G₁ → G₂) :
    𝒜₁.IsHom 𝒜₂ φ = (∀ ⦃x y : G₁⦄, 𝒜₁.Comp x y → 𝒜₂.mul? (φ x) (φ y) = (𝒜₁.mul? x y).map φ) := by
  rfl

/-- Characterization of `IsHom` via totalized composable multiplication `mul`. -/
theorem isHom_iff {φ : G₁ → G₂} :
    𝒜₁.IsHom 𝒜₂ φ ↔ ∀ ⦃x y : G₁⦄ (hxy : 𝒜₁.Comp x y),
      ∃ hφ : 𝒜₂.Comp (φ x) (φ y), 𝒜₂.mul (φ x) (φ y) hφ = φ (𝒜₁.mul x y hxy) :=
  ⟨fun h _ _ hxy ↦
      let hm := (h hxy).trans (by rw [𝒜₁.mul?_eq_some hxy, Option.map_some])
      ⟨𝒜₂.comp_iff_isSome.mpr (by rw [hm]; rfl), 𝒜₂.mul_eq_of_mul?_eq_some hm _⟩,
    fun h _ _ hxy ↦
      let ⟨hφ, heq⟩ := h hxy
      by rw [𝒜₂.mul?_eq_some hφ, 𝒜₁.mul?_eq_some hxy, Option.map_some, heq]⟩

lemma isHom_id (𝒜 : AlmostGroupoid G₁) : 𝒜.IsHom 𝒜 id := fun _ _ _ ↦ by simp

lemma IsHom.comp_map {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) {x y : G₁} (hxy : 𝒜₁.Comp x y) :
    𝒜₂.Comp (φ x) (φ y) := by
  rw [𝒜₂.comp_iff_isSome, hφ hxy, Option.isSome_map]
  exact 𝒜₁.comp_iff_isSome.mp hxy

lemma IsHom.comp {φ : G₁ → G₂} {ψ : G₂ → G₃} (hψ : 𝒜₂.IsHom 𝒜₃ ψ) (hφ : 𝒜₁.IsHom 𝒜₂ φ) :
    𝒜₁.IsHom 𝒜₃ (ψ ∘ φ) := fun _ _ hxy ↦ by
  rw [Function.comp_apply, Function.comp_apply, hψ (hφ.comp_map hxy), hφ hxy, Option.map_map]

/-- Every almost groupoid morphism preserves totalized composable multiplication. -/
theorem IsHom.map_mul {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) {x y : G₁} (hxy : 𝒜₁.Comp x y) :
    𝒜₂.mul (φ x) (φ y) (hφ.comp_map hxy) = φ (𝒜₁.mul x y hxy) :=
  𝒜₂.mul_eq_of_mul?_eq_some (by have hm := hφ hxy; rwa [𝒜₁.mul?_eq_some hxy] at hm) _

/-- Every almost groupoid morphism maps units to units. -/
theorem IsHom.map_mem_units {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) {u : G₁} (hu : u ∈ 𝒜₁.units) :
    φ u ∈ 𝒜₂.units :=
  𝒜₂.isUnit_iff_mul?_self_eq_some.mpr (by
    simpa [𝒜₁.isUnit_iff_mul?_self_eq_some.mp hu] using hφ (𝒜₁.comp_self u))

/-- Every almost groupoid morphism commutes with the local unit map: `φ (θ x) = θ (φ x)`. -/
theorem IsHom.map_θ {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) (x : G₁) :
    φ (𝒜₁.θ x) = 𝒜₂.θ (φ x) :=
  𝒜₂.θ_unique (.inl (by simpa [𝒜₁.mul?_θ_self x] using hφ (𝒜₁.comp_θ_left x)))

/-- Every almost groupoid morphism commutes with inversion: `φ (inv x) = inv (φ x)`. -/
theorem IsHom.map_inv {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) (x : G₁) :
    φ (𝒜₁.inv x) = 𝒜₂.inv (φ x) :=
  𝒜₂.inv_unique (.inl (by simpa [𝒜₁.mul?_inv_self x, hφ.map_θ x] using hφ (𝒜₁.comp_inv_self x)))

/-- Equivalence between `IsHom` and the two-map formulation `(φ, φ₀)` with `φ₀ : G₁,₀ → G₂,₀`
satisfying `θ₂ ∘ φ = φ₀ ∘ θ₁` and preserving composable products. -/
theorem isHom_iff_pair {φ : G₁ → G₂} :
    𝒜₁.IsHom 𝒜₂ φ ↔ ∃ φ₀ : 𝒜₁.units → 𝒜₂.units,
      (∀ x : G₁, 𝒜₂.θ (φ x) = (φ₀ ⟨𝒜₁.θ x, 𝒜₁.θ_mem_units x⟩).1) ∧
      ∀ ⦃x y : G₁⦄ (hxy : 𝒜₁.Comp x y),
        ∃ hφ : 𝒜₂.Comp (φ x) (φ y), 𝒜₂.mul (φ x) (φ y) hφ = φ (𝒜₁.mul x y hxy) :=
  ⟨fun hφ ↦ ⟨fun u ↦ ⟨φ u.1, hφ.map_mem_units u.2⟩,
      fun x ↦ (hφ.map_θ x).symm, fun _ _ hxy ↦ ⟨hφ.comp_map hxy, hφ.map_mul hxy⟩⟩,
    fun ⟨_, _, hmul⟩ ↦ 𝒜₁.isHom_iff.mpr hmul⟩

/-- `IsHom` coincides with `PartialGroupoid.IsHom` under `toPartialGroupoid`. -/
@[simp, grind =] theorem toPartialGroupoid_isHom_iff {φ : G₁ → G₂} :
    𝒜₁.toPartialGroupoid.IsHom 𝒜₂.toPartialGroupoid φ ↔ 𝒜₁.IsHom 𝒜₂ φ := by
  rw [PartialGroupoid.isHom_def, isHom_def]; rfl

/-- Promote an `AlmostGroupoid.IsHom` proof to a bundled `PartialGroupoid.Hom`. -/
def IsHom.toPartialGroupoidHom {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) :
    𝒜₁.toPartialGroupoid.Hom 𝒜₂.toPartialGroupoid :=
  ⟨φ, toPartialGroupoid_isHom_iff.mpr hφ⟩

@[simp, grind =] lemma IsHom.toPartialGroupoidHom_apply {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ)
    (x : G₁) : hφ.toPartialGroupoidHom x = φ x := by rfl

/-- Preimage of a subgroupoid-closed subset under an almost groupoid morphism is closed. -/
theorem preimage_isSubgroupoidClosed {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) {H : Set G₂}
    (hH : 𝒜₂.IsSubgroupoidClosed H) : 𝒜₁.IsSubgroupoidClosed (φ ⁻¹' H) :=
  ⟨fun _ hx ↦ by change φ (𝒜₁.inv _) ∈ H; rw [hφ.map_inv]; exact hH.inv_mem hx,
   fun _ _ hx hy hxy ↦ by
     change φ (𝒜₁.mul _ _ hxy) ∈ H; rw [← hφ.map_mul hxy]
     exact hH.mul_mem hx hy (hφ.comp_map hxy)⟩

/-- Preimage of a normal-closed subset under an almost groupoid morphism is normal-closed. -/
theorem preimage_isNormalClosed {φ : G₁ → G₂} (hφ : 𝒜₁.IsHom 𝒜₂ φ) {N : Set G₂}
    (hN : 𝒜₂.IsNormalClosed N) : 𝒜₁.IsNormalClosed (φ ⁻¹' N) := by
  rw [← toPartialGroupoid_isNormalClosed_iff] at hN ⊢
  exact PartialGroupoid.preimage_isNormalClosed (toPartialGroupoid_isHom_iff.mpr hφ) hN

/-- Bundled morphism between almost groupoids. -/
@[ext] structure Hom (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) where
  /-- Underlying function. -/
  toFun : G₁ → G₂
  /-- Homomorphism property on composable pairs. -/
  isHom' : 𝒜₁.IsHom 𝒜₂ toFun

/-- `FunLike` instance for bundled almost groupoid morphisms. -/
instance instFunLikeHom (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) :
    FunLike (𝒜₁.Hom 𝒜₂) G₁ G₂ :=
  ⟨Hom.toFun, fun f g h ↦ by cases f; cases g; congr⟩

lemma Hom.isHom (φ : 𝒜₁.Hom 𝒜₂) : 𝒜₁.IsHom 𝒜₂ φ := φ.isHom'

/-- Identity bundled almost groupoid morphism. -/
def Hom.id (𝒜 : AlmostGroupoid G₁) : 𝒜.Hom 𝒜 := ⟨_root_.id, isHom_id 𝒜⟩

/-- Composition of bundled almost groupoid morphisms. -/
def Hom.comp (ψ : 𝒜₂.Hom 𝒜₃) (φ : 𝒜₁.Hom 𝒜₂) : 𝒜₁.Hom 𝒜₃ :=
  ⟨ψ ∘ φ, ψ.isHom'.comp φ.isHom'⟩

@[simp, grind =] lemma Hom.id_apply (𝒜 : AlmostGroupoid G₁) (x : G₁) : Hom.id 𝒜 x = x := by rfl

@[simp, grind =] lemma Hom.comp_apply (ψ : 𝒜₂.Hom 𝒜₃) (φ : 𝒜₁.Hom 𝒜₂) (x : G₁) :
    ψ.comp φ x = ψ (φ x) := by rfl

/-- Convert a bundled `AlmostGroupoid.Hom` into a `PartialGroupoid.Hom`. -/
def Hom.toPartialGroupoidHom (φ : 𝒜₁.Hom 𝒜₂) :
    𝒜₁.toPartialGroupoid.Hom 𝒜₂.toPartialGroupoid := φ.isHom.toPartialGroupoidHom

/-- Canonical inclusion morphism from `𝒜.induce hH` into `𝒜`. -/
noncomputable def subtypeHom {H : Set G₁} (hH : 𝒜₁.IsSubgroupoidClosed H) :
    (𝒜₁.induce hH).Hom 𝒜₁ :=
  ⟨Subtype.val, fun a b _ ↦ (𝒜₁.induce_mul?_map_val hH a b).symm⟩

@[simp, grind =] lemma subtypeHom_apply {H : Set G₁} (hH : 𝒜₁.IsSubgroupoidClosed H) (a : H) :
    𝒜₁.subtypeHom hH a = a.1 := by rfl

/-- First-projection morphism `(𝒜₁.prod 𝒜₂) → 𝒜₁`. -/
def prodFstHom (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) : (𝒜₁.prod 𝒜₂).Hom 𝒜₁ :=
  ⟨_root_.Prod.fst, isHom_iff.mpr fun _ _ h ↦ ⟨((𝒜₁.prod_comp_iff 𝒜₂).mp h).1, by simp⟩⟩

@[simp, grind =] lemma prodFstHom_apply (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂)
    (p : G₁ × G₂) : 𝒜₁.prodFstHom 𝒜₂ p = p.1 := by rfl

/-- Second-projection morphism `(𝒜₁.prod 𝒜₂) → 𝒜₂`. -/
def prodSndHom (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) : (𝒜₁.prod 𝒜₂).Hom 𝒜₂ :=
  ⟨_root_.Prod.snd, isHom_iff.mpr fun _ _ h ↦ ⟨((𝒜₁.prod_comp_iff 𝒜₂).mp h).2, by simp⟩⟩

@[simp, grind =] lemma prodSndHom_apply (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂)
    (p : G₁ × G₂) : 𝒜₁.prodSndHom 𝒜₂ p = p.2 := by rfl

/-- Bundled isomorphism between almost groupoids. -/
@[ext] structure Iso (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) where
  /-- Underlying bijection. -/
  toEquiv : G₁ ≃ G₂
  /-- Forward morphism property. -/
  isHom_toFun : 𝒜₁.IsHom 𝒜₂ toEquiv
  /-- Inverse morphism property. -/
  isHom_invFun : 𝒜₂.IsHom 𝒜₁ toEquiv.symm

/-- `EquivLike` instance for bundled almost groupoid isomorphisms. -/
instance instEquivLikeIso (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂) :
    EquivLike (𝒜₁.Iso 𝒜₂) G₁ G₂ :=
  ⟨fun e ↦ e.toEquiv, fun e ↦ e.toEquiv.symm, fun e ↦ e.toEquiv.left_inv,
    fun e ↦ e.toEquiv.right_inv, fun e₁ e₂ h _ ↦ by
      cases e₁; cases e₂; congr 1; exact Equiv.coe_fn_injective h⟩

/-- Reflexivity isomorphism of almost groupoids. -/
def Iso.refl (𝒜 : AlmostGroupoid G₁) : 𝒜.Iso 𝒜 := ⟨Equiv.refl G₁, isHom_id 𝒜, isHom_id 𝒜⟩

/-- Inverse isomorphism of almost groupoids. -/
def Iso.symm (e : 𝒜₁.Iso 𝒜₂) : 𝒜₂.Iso 𝒜₁ := ⟨e.toEquiv.symm, e.isHom_invFun, e.isHom_toFun⟩

/-- Transitivity composition of almost groupoid isomorphisms. -/
def Iso.trans (e₁ : 𝒜₁.Iso 𝒜₂) (e₂ : 𝒜₂.Iso 𝒜₃) : 𝒜₁.Iso 𝒜₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isHom_toFun.comp e₁.isHom_toFun,
    e₁.isHom_invFun.comp e₂.isHom_invFun⟩

/-- Coerce an `AlmostGroupoid.Iso` to an `AlmostGroupoid.Hom`. -/
def Iso.toHom (e : 𝒜₁.Iso 𝒜₂) : 𝒜₁.Hom 𝒜₂ := ⟨e.toEquiv, e.isHom_toFun⟩

/-- Induced bijection on local unit sets `𝒜₁.units ≃ 𝒜₂.units` from an isomorphism `e`. -/
def Iso.unitsEquiv (e : 𝒜₁.Iso 𝒜₂) : 𝒜₁.units ≃ 𝒜₂.units where
  toFun u := ⟨e u.1, e.isHom_toFun.map_mem_units u.2⟩
  invFun v := ⟨e.symm v.1, e.isHom_invFun.map_mem_units v.2⟩
  left_inv u := Subtype.ext (e.toEquiv.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.toEquiv.apply_symm_apply v.1)

/-- The inverse of a bijective almost groupoid morphism is automatically an almost groupoid
morphism. -/
theorem isHom_equiv_symm (e : G₁ ≃ G₂) (h : 𝒜₁.IsHom 𝒜₂ e) : 𝒜₂.IsHom 𝒜₁ e.symm :=
  toPartialGroupoid_isHom_iff.mp
    (PartialGroupoid.isHom_equiv_symm e (toPartialGroupoid_isHom_iff.mpr h))

/-- A map extends to an `AlmostGroupoid.Iso` iff it is bijective and satisfies `IsHom`. -/
theorem exists_iso_iff_bijective_and_isHom {φ : G₁ → G₂} :
    (∃ e : 𝒜₁.Iso 𝒜₂, (e : G₁ → G₂) = φ) ↔ Function.Bijective φ ∧ 𝒜₁.IsHom 𝒜₂ φ :=
  ⟨fun ⟨e, he⟩ ↦ ⟨he ▸ e.toEquiv.bijective, he ▸ e.isHom_toFun⟩, fun ⟨hbij, hh⟩ ↦
    let e := Equiv.ofBijective φ hbij
    ⟨⟨e, hh, isHom_equiv_symm e hh⟩, rfl⟩⟩

end Morphisms

/-! ### Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- `(null Bool).prod (ofGroup (Multiplicative (ZMod 3)))` has finite order `6`, is abelian, is
strictly partial (hence not a total group), and is not a null almost groupoid (`units ≠ Set.univ`).
-/
theorem bool_prod_zmod3_properties :
    let 𝒜 := (null Bool).prod (ofGroup (Multiplicative (ZMod 3)))
    Fintype.card (Bool × Multiplicative (ZMod 3)) = 6 ∧
      𝒜.IsAbelian ∧ ¬ 𝒜.Comp (false, 1) (true, 1) ∧ 𝒜.units ≠ Set.univ := by
  refine ⟨by decide, (null Bool).prod_isAbelian (ofGroup (Multiplicative (ZMod 3)))
    null_isAbelian ofCommGroup_isAbelian, by simp, fun huniv ↦ ?_⟩
  have hmem : ((false, Multiplicative.ofAdd (1 : ZMod 3)) : Bool × Multiplicative (ZMod 3)) ∈
      ((null Bool).prod (ofGroup (Multiplicative (ZMod 3)))).units := by
    rw [huniv]; trivial
  rw [prod_units, Set.mem_prod, ofGroup_units, Set.mem_singleton_iff] at hmem
  have h1 : Multiplicative.ofAdd (1 : ZMod 3) = 1 := hmem.2
  revert h1
  decide

/-- The second projection from `(null Bool).prod (ofGroup (Multiplicative (ZMod 3)))` onto
`ofGroup (Multiplicative (ZMod 3))` is a surjective almost groupoid morphism that does not reflect
composability. -/
theorem surjective_sndHom_bool_prod_zmod3 :
    let 𝒜 := (null Bool).prod (ofGroup (Multiplicative (ZMod 3)))
    let φ := (null Bool).prodSndHom (ofGroup (Multiplicative (ZMod 3)))
    Function.Surjective φ ∧ 𝒜.IsHom (ofGroup (Multiplicative (ZMod 3))) φ ∧
      ¬ 𝒜.toPartialGroupoid.IsStrongHom
          (ofGroup (Multiplicative (ZMod 3))).toPartialGroupoid φ := by
  refine ⟨fun z ↦ ⟨(false, z), rfl⟩, ((null Bool).prodSndHom _).isHom, fun hs ↦ ?_⟩
  have hc :
      ¬ ((null Bool).prod (ofGroup (Multiplicative (ZMod 3)))).Comp (false, 1) (true, 1) := by
    simp
  exact hc (hs.2 (g := (false, 1)) (h := (true, 1)) (by
    rw [ofGroup_toPartialGroupoid]; exact PartialGroupoid.ofGroup_comp 1 1))

/-- `(null Bool).prod (ofGroup (Equiv.Perm (Fin 3)))` is a `[Nontrivial]` non-abelian almost
groupoid. -/
theorem not_isAbelian_bool_prod_perm3 :
    ¬ ((null Bool).prod (ofGroup (Equiv.Perm (Fin 3)))).IsAbelian := by
  rw [((null Bool).prod (ofGroup (Equiv.Perm (Fin 3)))).isAbelian_iff_comp_mul_comm]
  intro hab
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hc : ((null Bool).prod (ofGroup (Equiv.Perm (Fin 3)))).Comp (false, σ) (false, τ) := by
    simp
  have heq := hab (false, σ) (false, τ) hc
  rw [prod_mul, prod_mul, ofGroup_mul, ofGroup_mul] at heq
  have hperm : (σ * τ) 0 = (τ * σ) 0 := DFunLike.congr_fun (Prod.mk.inj heq).2 0
  revert hperm
  decide

/-- For any `[Nontrivial]` type `X`, the pair groupoid `PartialGroupoid.pair X` cannot arise as
`𝒜.toPartialGroupoid` for any `𝒜 : AlmostGroupoid (X × X)`. -/
theorem not_exists_toPartialGroupoid_eq_pair {X : Type u} [Nontrivial X] :
    ¬ ∃ 𝒜 : AlmostGroupoid (X × X), 𝒜.toPartialGroupoid = PartialGroupoid.pair X := by
  rintro ⟨𝒜, h𝒜⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd : 𝒜.toPartialGroupoid.dom (x, y) = (x, x) := by rw [h𝒜, PartialGroupoid.pair_dom]
  have hr : 𝒜.toPartialGroupoid.ran (x, y) = (y, y) := by rw [h𝒜, PartialGroupoid.pair_ran]
  rw [toPartialGroupoid_dom] at hd
  rw [toPartialGroupoid_ran, hd] at hr
  exact hxy (Prod.mk.inj hr).1

/-- Concrete specialization: `PartialGroupoid.pair Bool` cannot arise from any
`AlmostGroupoid (Bool × Bool)`. -/
theorem not_exists_toPartialGroupoid_eq_pair_bool :
    ¬ ∃ 𝒜 : AlmostGroupoid (Bool × Bool), 𝒜.toPartialGroupoid = PartialGroupoid.pair Bool :=
  not_exists_toPartialGroupoid_eq_pair

end Witnesses

end AlmostGroupoid
end PaperLib.CategoryTheory
