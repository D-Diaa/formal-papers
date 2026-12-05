module

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import Mathlib.Order.Hom.Basic

/-!
# Subgroupoids, Normal & Strictly Normal Subgroupoids, Quotients, and Isomorphism Theorems

Reusable algebraic theory of subgroupoids, pointwise products `HK`, conjugation, normal and strictly
normal subgroupoids, sharp left-coset congruence criteria, quotient partial groupoids, the
correspondence `OrderIso`s, and the First, Second, Third, and Direct-Product Isomorphism Theorems
for `PartialGroupoid` (Lawson 1998, Ch. 3; Ávila–Marín–Pinedo, `arXiv:1905.09389`, §3).

## Main declarations
`IsSubgroupoidClosed`, `IsSubgroupoid`, `IsWideClosed`, `IsWideSubgroupoid`, `induce`,
`subtypeStrongHom`, `setMul`, `isSubgroupoidClosed_setMul_iff_comm`, `conjSet`, `IsNormalClosed`,
`IsNormalSubgroupoid`, `IsStrictlyNormalClosed`, `IsStrictlyNormalSubgroupoid`,
`conjSet_nonempty_iff_identities_subset`, `ker_subset_isotropyBundle_of_isStrongHom`, `IsNormalIn`,
`IsStrictlyNormalIn`, `leftCosetRel`, `equivalence_leftCosetRel`, `leftCosetSetoid`, `LeftCoset`,
`quotientMk`, `comp_invariant_leftCosetRel_iff`, `strongCongruence_leftCosetRel_iff`,
`quotientGroupoid`, `quotientStrongHom`, `setMul_ker_eq_preimage_image`,
`injective_iff_ker_eq_identities`, `correspondenceOrderIso`, `normalCorrespondenceOrderIso`,
`strictlyNormalCorrespondenceOrderIso`, `isoOfQuotient`, `firstIso`, `firstIsoRange`,
`quotientIdentitiesIso`, `secondIso`, `thirdIso`, `prodQuotientIso`.

##;
`arXiv:1905.09389` Section 3 (Defs. 3.1, 3.5; Remark 3.6; Props. 3.14–3.15; Thms. 3.16, 3.18,
3.20; Examples 3.17; Remark 3.19).
-/

@[expose] public section

namespace CategoryTheory
namespace PartialGroupoid

universe u v

private lemma ofR_dom {G : Type u} (ℛ : RenaultGroupoid G) {g d : G}
    (h : ℛ.mul? (ℛ.inv g) g = some d) : (ofRenaultGroupoid ℛ).dom g = d := by
  have hm := (ofRenaultGroupoid ℛ).mul?_inv_self g
  rw [ofRenaultGroupoid_mul?, ofRenaultGroupoid_inv, h] at hm; exact Option.some.inj hm.symm

private lemma ofR_ran {G : Type u} (ℛ : RenaultGroupoid G) {g r : G}
    (h : ℛ.mul? g (ℛ.inv g) = some r) : (ofRenaultGroupoid ℛ).ran g = r := by
  have hm := (ofRenaultGroupoid ℛ).mul?_self_inv g
  rw [ofRenaultGroupoid_mul?, ofRenaultGroupoid_inv, h] at hm; exact Option.some.inj hm.symm

private lemma comp_of_mul?_eq {G : Type u} (𝒢 : PartialGroupoid G) {g h x : G}
    (hx : 𝒢.mul? g h = some x) : 𝒢.Comp g h := 𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨x, hx⟩

/-! ### Subgroupoids and Induced Partial Groupoid Structure -/

section Subgroupoid
variable {G : Type u} (𝒢 : PartialGroupoid G)

/-- A subset `H ⊆ G` is *subgroupoid-closed* if closed under `inv` and partial multiplication. -/
def IsSubgroupoidClosed (H : Set G) : Prop :=
  (∀ ⦃g⦄, g ∈ H → 𝒢.inv g ∈ H) ∧ (∀ ⦃g h⦄, g ∈ H → h ∈ H → (hgh : 𝒢.Comp g h) → 𝒢.mul g h hgh ∈ H)

/-- Definitional equality for `IsSubgroupoidClosed`. -/
lemma isSubgroupoidClosed_def (H : Set G) : 𝒢.IsSubgroupoidClosed H = ((∀ ⦃g⦄, g ∈ H →
    𝒢.inv g ∈ H) ∧ (∀ ⦃g h⦄, g ∈ H → h ∈ H → (hgh : 𝒢.Comp g h) → 𝒢.mul g h hgh ∈ H)) := rfl

/-- Characterization of `IsSubgroupoidClosed` in terms of `mul?`. -/
theorem isSubgroupoidClosed_iff_mul? {H : Set G} :
    𝒢.IsSubgroupoidClosed H ↔ (∀ ⦃g⦄, g ∈ H → 𝒢.inv g ∈ H) ∧
      (∀ ⦃g h x⦄, g ∈ H → h ∈ H → 𝒢.mul? g h = some x → x ∈ H) :=
  ⟨fun ⟨hi, hm⟩ ↦ ⟨hi, fun _ _ _ hg hh hx ↦
    let hgh := 𝒢.comp_of_mul?_eq hx; (𝒢.mul_eq_of_mul?_eq_some hx hgh) ▸ hm hg hh hgh⟩,
   fun ⟨hi, hm⟩ ↦ ⟨hi, fun _ _ hg hh hgh ↦ hm hg hh (𝒢.mul?_eq_some hgh)⟩⟩

lemma IsSubgroupoidClosed.inv_mem {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsSubgroupoidClosed H) {g : G} (hg : g ∈ H) : 𝒢.inv g ∈ H := hH.1 hg

lemma IsSubgroupoidClosed.mul_mem {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsSubgroupoidClosed H) {g h : G} (hg : g ∈ H) (hh : h ∈ H) (hgh : 𝒢.Comp g h) :
    𝒢.mul g h hgh ∈ H := hH.2 hg hh hgh

lemma IsSubgroupoidClosed.mul?_mem {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsSubgroupoidClosed H) {g h x : G} (hg : g ∈ H) (hh : h ∈ H)
    (hx : 𝒢.mul? g h = some x) : x ∈ H := (𝒢.isSubgroupoidClosed_iff_mul?.mp hH).2 hg hh hx

lemma IsSubgroupoidClosed.dom_mem {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsSubgroupoidClosed H) {g : G} (hg : g ∈ H) : 𝒢.dom g ∈ H :=
  hH.mul?_mem (hH.inv_mem hg) hg (𝒢.mul?_inv_self g)

lemma IsSubgroupoidClosed.ran_mem {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsSubgroupoidClosed H) {g : G} (hg : g ∈ H) : 𝒢.ran g ∈ H :=
  hH.mul?_mem hg (hH.inv_mem hg) (𝒢.mul?_self_inv g)

/-- A *subgroupoid* of `𝒢` is a nonempty subgroupoid-closed subset of `G`. -/
def IsSubgroupoid (H : Set G) : Prop := H.Nonempty ∧ 𝒢.IsSubgroupoidClosed H

lemma isSubgroupoid_def (H : Set G) :
    𝒢.IsSubgroupoid H = (H.Nonempty ∧ 𝒢.IsSubgroupoidClosed H) := rfl

/-- A *wide closed* subset of `𝒢` is subgroupoid-closed and contains `𝒢.identities`. -/
def IsWideClosed (H : Set G) : Prop := 𝒢.IsSubgroupoidClosed H ∧ 𝒢.identities ⊆ H

lemma isWideClosed_def (H : Set G) :
    𝒢.IsWideClosed H = (𝒢.IsSubgroupoidClosed H ∧ 𝒢.identities ⊆ H) := rfl

lemma IsWideClosed.mem_of_isIdentity {𝒢 : PartialGroupoid G} {H : Set G} (hH : 𝒢.IsWideClosed H)
    {e : G} (he : 𝒢.IsIdentity e) : e ∈ H := hH.2 he

/-- A *wide subgroupoid* of `𝒢` is a subgroupoid containing `𝒢.identities`. -/
def IsWideSubgroupoid (H : Set G) : Prop := 𝒢.IsSubgroupoid H ∧ 𝒢.identities ⊆ H

lemma isWideSubgroupoid_def (H : Set G) :
    𝒢.IsWideSubgroupoid H = (𝒢.IsSubgroupoid H ∧ 𝒢.identities ⊆ H) := rfl

lemma IsWideSubgroupoid.toIsWideClosed {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsWideSubgroupoid H) : 𝒢.IsWideClosed H := ⟨hH.1.2, hH.2⟩

lemma IsWideClosed.toIsWideSubgroupoid [Nonempty G] {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsWideClosed H) : 𝒢.IsWideSubgroupoid H :=
  let ⟨g⟩ := ‹Nonempty G›; ⟨⟨⟨𝒢.dom g, hH.2 (𝒢.dom_mem_identities g)⟩, hH.1⟩, hH.2⟩

/-- Induced `PartialGroupoid` structure on a subgroupoid-closed subset `H ⊆ G`. -/
noncomputable def induce {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) : PartialGroupoid H :=
  ofRenaultGroupoid
    { mul? := fun a b ↦ by
        classical exact if h : 𝒢.Comp a.1 b.1 then some ⟨𝒢.mul a.1 b.1 h, hH.mul_mem a.2 b.2 h⟩
          else none
      inv := fun a ↦ ⟨𝒢.inv a.1, hH.inv_mem a.2⟩
      inv_inv := fun a ↦ Subtype.ext (𝒢.inv_inv a.1)
      mul?_assoc_of_comp := fun a b c hab hbc ↦ by
        classical
        have h1 : 𝒢.Comp a.1 b.1 := by by_contra hn; simp [hn] at hab
        have h2 : 𝒢.Comp b.1 c.1 := by by_contra hn; simp [hn] at hbc
        simp only [h1, h2, ↓reduceDIte, Option.bind_some, 𝒢.comp_mul_right h1 h2,
          𝒢.comp_mul_left h1 h2]
        exact ⟨rfl, congrArg some (Subtype.ext (𝒢.mul_assoc h1 h2))⟩
      comp_inv_self := fun a ↦ by classical simp [𝒢.comp_inv_self a.1]
      inv_mul_cancel_left := fun a b hab ↦ by
        classical
        have h1 : 𝒢.Comp a.1 b.1 := by by_contra hn; simp [hn] at hab
        have h2 : 𝒢.Comp (𝒢.inv a.1) (𝒢.mul a.1 b.1 h1) :=
          𝒢.comp_of_mul?_eq (𝒢.mul?_inv_mul_left h1)
        simp only [h1, h2, ↓reduceDIte, Option.bind_some]
        exact congrArg some (Subtype.ext (𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_inv_mul_left h1) h2))
      comp_self_inv := fun a ↦ by classical simp [𝒢.comp_self_inv a.1]
      mul_inv_cancel_right := fun a b hab ↦ by
        classical
        have h1 : 𝒢.Comp a.1 b.1 := by by_contra hn; simp [hn] at hab
        have h2 : 𝒢.Comp (𝒢.mul a.1 b.1 h1) (𝒢.inv b.1) :=
          𝒢.comp_of_mul?_eq (𝒢.mul?_mul_inv_right h1)
        simp only [h1, h2, ↓reduceDIte, Option.bind_some]
        exact congrArg some (Subtype.ext (𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_mul_inv_right h1) h2)) }

lemma induce_mul?_eq {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) {a b : H} {z : G}
    (hz : 𝒢.mul? a.1 b.1 = some z) :
    (𝒢.induce hH).mul? a b = some ⟨z, hH.mul?_mem a.2 b.2 hz⟩ := by
  classical have hc := 𝒢.comp_of_mul?_eq hz
  simp only [induce, ofRenaultGroupoid_mul?, hc, ↓reduceDIte]
  exact congrArg some (Subtype.ext (𝒢.mul_eq_of_mul?_eq_some hz hc))

lemma induce_mul?_eq_none {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) {a b : H}
    (hn : 𝒢.mul? a.1 b.1 = none) : (𝒢.induce hH).mul? a b = none := by
  classical have hnc := 𝒢.mul?_eq_none_iff.mp hn
  simp only [induce, ofRenaultGroupoid_mul?, hnc, ↓reduceDIte]

@[grind =] lemma induce_mul?_map_val {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) (a b : H) :
    ((𝒢.induce hH).mul? a b).map Subtype.val = 𝒢.mul? a.1 b.1 := by
  cases h : 𝒢.mul? a.1 b.1 with
  | none => rw [𝒢.induce_mul?_eq_none hH h, Option.map_none]
  | some _ => rw [𝒢.induce_mul?_eq hH h, Option.map_some]

@[simp, grind =] lemma induce_comp_iff {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) {a b : H} :
    (𝒢.induce hH).Comp a b ↔ 𝒢.Comp a.1 b.1 := by
  rw [(𝒢.induce hH).comp_iff_isSome, 𝒢.comp_iff_isSome, ← 𝒢.induce_mul?_map_val hH a b,
    Option.isSome_map]

@[simp, grind =] lemma induce_mul_val {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) {a b : H}
    (hab : (𝒢.induce hH).Comp a b) :
    ((𝒢.induce hH).mul a b hab).1 = 𝒢.mul a.1 b.1 ((𝒢.induce_comp_iff hH).mp hab) :=
  congrArg Subtype.val ((𝒢.induce hH).mul_eq_of_mul?_eq_some
    (𝒢.induce_mul?_eq hH (𝒢.mul?_eq_some ((𝒢.induce_comp_iff hH).mp hab))) hab)

@[simp, grind =] lemma induce_inv {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) (a : H) :
    (𝒢.induce hH).inv a = ⟨𝒢.inv a.1, hH.inv_mem a.2⟩ := ofRenaultGroupoid_inv _ a

@[simp, grind =] lemma induce_dom {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) (a : H) :
    (𝒢.induce hH).dom a = ⟨𝒢.dom a.1, hH.dom_mem a.2⟩ :=
  ofR_dom _ (by classical simp [𝒢.comp_inv_self a.1])

@[simp, grind =] lemma induce_ran {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) (a : H) :
    (𝒢.induce hH).ran a = ⟨𝒢.ran a.1, hH.ran_mem a.2⟩ :=
  ofR_ran _ (by classical simp [𝒢.comp_self_inv a.1])

@[simp, grind =] lemma induce_isIdentity_iff {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) {a : H} :
    (𝒢.induce hH).IsIdentity a ↔ 𝒢.IsIdentity a.1 := by
  rw [(𝒢.induce hH).isIdentity_iff_eq_dom, 𝒢.isIdentity_iff_eq_dom, induce_dom, Subtype.ext_iff]

lemma induce_identities {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) :
    (𝒢.induce hH).identities = Subtype.val ⁻¹' 𝒢.identities := by ext a; simp

lemma induce_isotropyBundle {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) :
    (𝒢.induce hH).isotropyBundle = Subtype.val ⁻¹' 𝒢.isotropyBundle := by
  ext a; simp [Subtype.ext_iff]

/-- Canonical strong inclusion homomorphism `𝒢.induce hH → 𝒢`. -/
noncomputable def subtypeStrongHom {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) :
    (𝒢.induce hH).StrongHom 𝒢 :=
  ⟨Subtype.val, isStrongHom_iff_mul?_eq.mpr fun a b ↦ (𝒢.induce_mul?_map_val hH a b).symm⟩

@[simp, grind =] lemma subtypeStrongHom_apply {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) (a : H) :
    𝒢.subtypeStrongHom hH a = a.1 := rfl

/-- The identity set `𝒢.identities` is subgroupoid-closed. -/
theorem identities_isSubgroupoidClosed : 𝒢.IsSubgroupoidClosed 𝒢.identities :=
  𝒢.isSubgroupoidClosed_iff_mul?.mpr
    ⟨fun _ he ↦ by rw [𝒢.inv_eq_of_isIdentity he]; exact he, fun _ _ _ he hf hx ↦ by
      have heq := 𝒢.eq_of_isIdentity_comp he hf (𝒢.comp_of_mul?_eq hx)
      subst heq; rw [𝒢.mul?_self_of_isIdentity he] at hx; exact (Option.some.inj hx) ▸ he⟩

/-- The isotropy bundle `𝒢.isotropyBundle` is subgroupoid-closed. -/
theorem isotropyBundle_isSubgroupoidClosed : 𝒢.IsSubgroupoidClosed 𝒢.isotropyBundle :=
  ⟨fun _ hg ↦ by simpa using hg.symm, fun _ _ hg hh hgh ↦ by
    rw [mem_isotropyBundle_iff, dom_mul, ran_mul]; rw [mem_isotropyBundle_iff] at hg hh
    exact hh.trans ((𝒢.comp_iff_dom_eq_ran.mp hgh).symm.trans hg)⟩

/-- `Set.univ` is subgroupoid-closed. -/
theorem univ_isSubgroupoidClosed : 𝒢.IsSubgroupoidClosed Set.univ :=
  ⟨fun _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- Intersection of two subgroupoid-closed subsets is subgroupoid-closed. -/
theorem inter_isSubgroupoidClosed {H K : Set G} (hH : 𝒢.IsSubgroupoidClosed H)
    (hK : 𝒢.IsSubgroupoidClosed K) : 𝒢.IsSubgroupoidClosed (H ∩ K) :=
  ⟨fun _ ⟨h1, h2⟩ ↦ ⟨hH.inv_mem h1, hK.inv_mem h2⟩,
   fun _ _ ⟨h1, h2⟩ ⟨k1, k2⟩ hgh ↦ ⟨hH.mul_mem h1 k1 hgh, hK.mul_mem h2 k2 hgh⟩⟩
end Subgroupoid

section SubgroupoidMaps
variable {G₁ : Type u} {G₂ : Type v} {𝒢₁ : PartialGroupoid G₁} {𝒢₂ : PartialGroupoid G₂}
/-- Preimage of a subgroupoid-closed subset under any homomorphism is subgroupoid-closed. -/
theorem preimage_isSubgroupoidClosed {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) {H : Set G₂}
    (hH : 𝒢₂.IsSubgroupoidClosed H) : 𝒢₁.IsSubgroupoidClosed (φ ⁻¹' H) :=
  ⟨fun _ hg ↦ by change φ (𝒢₁.inv _) ∈ H; rw [hφ.map_inv]; exact hH.inv_mem hg,
   fun _ _ hg hh hgh ↦ by
     change φ (𝒢₁.mul _ _ hgh) ∈ H; rw [← hφ.map_mul hgh]
     exact hH.mul_mem hg hh (hφ.comp_map hgh)⟩

/-- The kernel of any homomorphism is subgroupoid-closed. -/
theorem ker_isSubgroupoidClosed {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) :
    𝒢₁.IsSubgroupoidClosed (𝒢₁.ker 𝒢₂ φ) :=
  preimage_isSubgroupoidClosed hφ 𝒢₂.identities_isSubgroupoidClosed

/-- Image of a subgroupoid-closed subset under a strong homomorphism is subgroupoid-closed. -/
theorem image_isSubgroupoidClosed_of_isStrongHom {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ)
    {H : Set G₁} (hH : 𝒢₁.IsSubgroupoidClosed H) : 𝒢₂.IsSubgroupoidClosed (φ '' H) :=
  ⟨by rintro _ ⟨g, hg, rfl⟩; exact ⟨𝒢₁.inv g, hH.inv_mem hg, hφ.1.map_inv g⟩,
   by rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩ hc
      have hgh := hφ.2 hc; exact ⟨𝒢₁.mul g h hgh, hH.mul_mem hg hh hgh, (hφ.1.map_mul hgh).symm⟩⟩

/-- The range of a strong homomorphism is subgroupoid-closed. -/
theorem range_isSubgroupoidClosed_of_isStrongHom {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) :
    𝒢₂.IsSubgroupoidClosed (Set.range φ) := by
  rw [← Set.image_univ]
  exact image_isSubgroupoidClosed_of_isStrongHom hφ 𝒢₁.univ_isSubgroupoidClosed

/-- The kernel of a strong homomorphism lies inside the isotropy bundle. -/
theorem ker_subset_isotropyBundle_of_isStrongHom {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) :
    𝒢₁.ker 𝒢₂ φ ⊆ 𝒢₁.isotropyBundle := fun g hg ↦
  ((isStrongHom_iff_injOn_identities hφ.1).mp hφ) (𝒢₁.dom_mem_identities g)
    (𝒢₁.ran_mem_identities g) (by
      rw [hφ.1.map_dom, hφ.1.map_ran, 𝒢₂.dom_eq_of_isIdentity hg, 𝒢₂.ran_eq_of_isIdentity hg])

/-- Cartesian product of subgroupoid-closed subsets is subgroupoid-closed in `prod`. -/
theorem prod_isSubgroupoidClosed {H : Set G₁} {K : Set G₂} (hH : 𝒢₁.IsSubgroupoidClosed H)
    (hK : 𝒢₂.IsSubgroupoidClosed K) : (𝒢₁.prod 𝒢₂).IsSubgroupoidClosed (H ×ˢ K) :=
  (𝒢₁.prod 𝒢₂).isSubgroupoidClosed_iff_mul?.mpr
    ⟨fun _ ⟨h1, h2⟩ ↦ by rw [Set.mem_prod, prod_inv]; exact ⟨hH.inv_mem h1, hK.inv_mem h2⟩,
     fun p q _ ⟨hp1, hp2⟩ ⟨hq1, hq2⟩ hx ↦ by
       rw [prod_mul?] at hx
       cases h1 : 𝒢₁.mul? p.1 q.1 <;> cases h2 : 𝒢₂.mul? p.2 q.2 <;>
         rw [h1, h2] at hx <;> simp only [Option.some.injEq, reduceCtorEq] at hx
       subst hx; exact ⟨hH.mul?_mem hp1 hq1 h1, hK.mul?_mem hp2 hq2 h2⟩⟩
end SubgroupoidMaps

/-! ### Pointwise Product `setMul` -/

section SetMul
variable {G : Type u} (𝒢 : PartialGroupoid G)

/-- Pointwise partial product `HK = {h * k | h ∈ H, k ∈ K, 𝒢.Comp h k}`. -/
def setMul (H K : Set G) : Set G := {x | ∃ h ∈ H, ∃ k ∈ K, 𝒢.mul? h k = some x}

lemma setMul_def (H K : Set G) :
    𝒢.setMul H K = {x | ∃ h ∈ H, ∃ k ∈ K, 𝒢.mul? h k = some x} := rfl

lemma mem_setMul_iff {H K : Set G} {x : G} :
    x ∈ 𝒢.setMul H K ↔ ∃ h ∈ H, ∃ k ∈ K, 𝒢.mul? h k = some x := Iff.rfl

/-- Associativity of the pointwise partial product `(HK)L = H(KL)`. -/
theorem setMul_assoc (H K L : Set G) :
    𝒢.setMul (𝒢.setMul H K) L = 𝒢.setMul H (𝒢.setMul K L) := by
  ext x; constructor
  · rintro ⟨_, ⟨h, hh, k, hk, hhk⟩, l, hl, hal⟩
    have hc := (𝒢.comp_assoc_left_iff h k l).mp (by
      rw [hhk, Option.bind_some]; exact 𝒢.comp_of_mul?_eq hal)
    obtain ⟨kl, hkl⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp hc.2
    obtain ⟨_, hz1, hz2⟩ := 𝒢.mul?_assoc_some hhk hkl
    rw [hal] at hz2; cases Option.some.inj hz2; exact ⟨h, hh, kl, ⟨k, hk, l, hl, hkl⟩, hz1⟩
  · rintro ⟨h, hh, _, ⟨k, hk, l, hl, hkl⟩, hhb⟩
    have hc := (𝒢.comp_assoc_iff h k l).mp (by
      rw [hkl, Option.bind_some]; exact 𝒢.comp_of_mul?_eq hhb)
    obtain ⟨hk', hhk⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp hc.1
    obtain ⟨_, hz1, hz2⟩ := 𝒢.mul?_assoc_some hhk hkl
    rw [hhb] at hz1; cases Option.some.inj hz1; exact ⟨hk', ⟨h, hh, k, hk, hhk⟩, l, hl, hz2⟩

lemma setMul_subset_setMul {H₁ H₂ K₁ K₂ : Set G} (hH : H₁ ⊆ H₂) (hK : K₁ ⊆ K₂) :
    𝒢.setMul H₁ K₁ ⊆ 𝒢.setMul H₂ K₂ := fun _ ⟨h, hh, k, hk, hm⟩ ↦ ⟨h, hH hh, k, hK hk, hm⟩

lemma subset_setMul_of_identities_subset {H K : Set G} (hK : 𝒢.identities ⊆ K) :
    H ⊆ 𝒢.setMul H K := fun h hh ↦ ⟨h, hh, 𝒢.dom h, hK (𝒢.dom_mem_identities h), 𝒢.mul?_dom h⟩

lemma subset_setMul_right_of_identities_subset {H K : Set G} (hH : 𝒢.identities ⊆ H) :
    K ⊆ 𝒢.setMul H K := fun k hk ↦ ⟨𝒢.ran k, hH (𝒢.ran_mem_identities k), k, hk, 𝒢.mul?_ran k⟩

lemma identities_subset_setMul {H K : Set G} (hH : 𝒢.identities ⊆ H) (hK : 𝒢.identities ⊆ K) :
    𝒢.identities ⊆ 𝒢.setMul H K := fun _ he ↦ ⟨_, hH he, _, hK he, 𝒢.mul?_self_of_isIdentity he⟩

/-- Idempotence `HH = H` for any subgroupoid-closed subset `H`. -/
theorem setMul_self_of_isSubgroupoidClosed {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) :
    𝒢.setMul H H = H := by
  ext x; exact ⟨fun ⟨_, hh, _, hk, hm⟩ ↦ hH.mul?_mem hh hk hm,
    fun hx ↦ ⟨x, hx, 𝒢.dom x, hH.dom_mem hx, 𝒢.mul?_dom x⟩⟩

private lemma inv_mem_setMul_of_closed {H K : Set G} (hH : 𝒢.IsSubgroupoidClosed H)
    (hK : 𝒢.IsSubgroupoidClosed K) {x : G} (hx : x ∈ 𝒢.setMul H K) :
    𝒢.inv x ∈ 𝒢.setMul K H := by
  rcases hx with ⟨h, hh, k, hk, hmk⟩; have hc := 𝒢.comp_of_mul?_eq hmk
  refine ⟨𝒢.inv k, hK.inv_mem hk, 𝒢.inv h, hH.inv_mem hh, ?_⟩
  rw [← 𝒢.mul_eq_of_mul?_eq_some hmk hc, 𝒢.inv_mul hc, 𝒢.mul?_eq_some (𝒢.comp_inv_iff.mpr hc)]

/-- For subgroupoid-closed `H, K`, `HK` is subgroupoid-closed iff `HK = KH`. -/
theorem isSubgroupoidClosed_setMul_iff_comm {H K : Set G} (hH : 𝒢.IsSubgroupoidClosed H)
    (hK : 𝒢.IsSubgroupoidClosed K) :
    𝒢.IsSubgroupoidClosed (𝒢.setMul H K) ↔ 𝒢.setMul H K = 𝒢.setMul K H := by
  refine ⟨fun hHK ↦ Set.ext fun x ↦
      ⟨fun hx ↦ by simpa using 𝒢.inv_mem_setMul_of_closed hH hK (hHK.inv_mem hx),
       fun hx ↦ by simpa using hHK.inv_mem (𝒢.inv_mem_setMul_of_closed hK hH hx)⟩,
    fun hcomm ↦ 𝒢.isSubgroupoidClosed_iff_mul?.mpr
      ⟨fun _ hx ↦ hcomm ▸ 𝒢.inv_mem_setMul_of_closed hH hK hx, fun x y z hx hy hxyz ↦ ?_⟩⟩
  have hz : z ∈ 𝒢.setMul (𝒢.setMul H K) (𝒢.setMul H K) := ⟨x, hx, y, hy, hxyz⟩
  rwa [𝒢.setMul_assoc, ← 𝒢.setMul_assoc K H K, ← hcomm, 𝒢.setMul_assoc H K K,
    ← 𝒢.setMul_assoc H H (𝒢.setMul K K), 𝒢.setMul_self_of_isSubgroupoidClosed hH,
    𝒢.setMul_self_of_isSubgroupoidClosed hK] at hz

/-- For subgroupoid-closed `H, K` with nonempty `HK`, `HK` is a subgroupoid iff `HK = KH`. -/
theorem isSubgroupoid_setMul_iff_comm {H K : Set G} (hH : 𝒢.IsSubgroupoidClosed H)
    (hK : 𝒢.IsSubgroupoidClosed K) (hne : (𝒢.setMul H K).Nonempty) :
    𝒢.IsSubgroupoid (𝒢.setMul H K) ↔ 𝒢.setMul H K = 𝒢.setMul K H :=
  ⟨fun h ↦ (𝒢.isSubgroupoidClosed_setMul_iff_comm hH hK).mp h.2,
   fun hc ↦ ⟨hne, (𝒢.isSubgroupoidClosed_setMul_iff_comm hH hK).mpr hc⟩⟩
end SetMul

/-! ### Conjugation, Normal, and Strictly Normal Subgroupoids -/

section Normal
variable {G : Type u} (𝒢 : PartialGroupoid G)

/-- Conjugate set `g⁻¹ (H ∩ 𝒢_{r(g)}) g` of `H` by `g`. -/
def conjSet (H : Set G) (g : G) : Set G :=
  {x | ∃ h ∈ H, h ∈ 𝒢.isotropySet (𝒢.ran g) ∧ ∃ hg, 𝒢.mul? h g = some hg ∧
    𝒢.mul? (𝒢.inv g) hg = some x}

lemma conjSet_def (H : Set G) (g : G) :
    𝒢.conjSet H g = {x | ∃ h ∈ H, h ∈ 𝒢.isotropySet (𝒢.ran g) ∧
      ∃ hg, 𝒢.mul? h g = some hg ∧ 𝒢.mul? (𝒢.inv g) hg = some x} := rfl

lemma mem_conjSet_iff {H : Set G} {g x : G} :
    x ∈ 𝒢.conjSet H g ↔ ∃ h ∈ H, h ∈ 𝒢.isotropySet (𝒢.ran g) ∧
      ∃ hg, 𝒢.mul? h g = some hg ∧ 𝒢.mul? (𝒢.inv g) hg = some x := Iff.rfl

lemma exists_conj_of_mem_isotropySet {g h : G} (hh : h ∈ 𝒢.isotropySet (𝒢.ran g)) :
    ∃ hg x, 𝒢.mul? h g = some hg ∧ 𝒢.mul? (𝒢.inv g) hg = some x ∧
      x ∈ 𝒢.isotropySet (𝒢.dom g) := by
  have hhg : 𝒢.Comp h g := 𝒢.comp_iff_dom_eq_ran.mpr hh.1
  have hgh : 𝒢.Comp (𝒢.inv g) (𝒢.mul h g hhg) :=
    𝒢.comp_iff_dom_eq_ran.mpr (by rw [dom_inv, ran_mul, hh.2])
  exact ⟨𝒢.mul h g hhg, 𝒢.mul (𝒢.inv g) (𝒢.mul h g hhg) hgh,
    𝒢.mul?_eq_some hhg, 𝒢.mul?_eq_some hgh, by rw [dom_mul, dom_mul], by rw [ran_mul, ran_inv]⟩

lemma conjSet_subset_isotropySet (H : Set G) (g : G) :
    𝒢.conjSet H g ⊆ 𝒢.isotropySet (𝒢.dom g) := by
  rintro x ⟨h, _, _, hg, h1, h2⟩
  have c1 := 𝒢.comp_of_mul?_eq h1; have c2 := 𝒢.comp_of_mul?_eq h2
  exact ⟨by rw [← 𝒢.mul_eq_of_mul?_eq_some h2 c2, dom_mul, ← 𝒢.mul_eq_of_mul?_eq_some h1 c1,
      dom_mul], by rw [← 𝒢.mul_eq_of_mul?_eq_some h2 c2, ran_mul, ran_inv]⟩

lemma conj_inv_of_eq {g h hg x : G} (hh : h ∈ 𝒢.isotropySet (𝒢.ran g))
    (h1 : 𝒢.mul? h g = some hg) (h2 : 𝒢.mul? (𝒢.inv g) hg = some x) :
    ∃ xg, 𝒢.mul? x (𝒢.inv g) = some xg ∧ 𝒢.mul? g xg = some h := by
  have hx := 𝒢.conjSet_subset_isotropySet Set.univ g ⟨h, trivial, hh, hg, h1, h2⟩
  obtain ⟨xg, hxg⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp
    (𝒢.comp_iff_dom_eq_ran.mpr (by rw [hx.1, ran_inv]))
  have hgx : 𝒢.mul? g x = some hg := by
    have := 𝒢.mul?_inv_mul_left_of_eq h2; rwa [𝒢.inv_inv g] at this
  have hass := 𝒢.mul?_assoc g x (𝒢.inv g)
  rw [hxg, Option.bind_some, hgx, Option.bind_some, 𝒢.mul?_mul_inv_right_of_eq h1] at hass
  exact ⟨xg, hxg, hass⟩

/-- A subset `H` is *normal-closed* if subgroupoid-closed, every `conjSet H g` is nonempty, and
`conjSet H g ⊆ H` for all `g`. -/
def IsNormalClosed (H : Set G) : Prop :=
  𝒢.IsSubgroupoidClosed H ∧ (∀ g, (𝒢.conjSet H g).Nonempty) ∧ (∀ g, 𝒢.conjSet H g ⊆ H)

lemma isNormalClosed_def (H : Set G) : 𝒢.IsNormalClosed H =
    (𝒢.IsSubgroupoidClosed H ∧ (∀ g, (𝒢.conjSet H g).Nonempty) ∧ (∀ g, 𝒢.conjSet H g ⊆ H)) := rfl

/-- All conjugates `g⁻¹ H g` are nonempty iff `𝒢.identities ⊆ H` for subgroupoid-closed `H`. -/
theorem conjSet_nonempty_iff_identities_subset {H : Set G} (hH : 𝒢.IsSubgroupoidClosed H) :
    (∀ g, (𝒢.conjSet H g).Nonempty) ↔ 𝒢.identities ⊆ H :=
  ⟨fun hne e he ↦ let ⟨_, _, hhH, hh, _, _, _⟩ := hne e
     (hh.1.trans (𝒢.ran_eq_of_isIdentity he)) ▸ hH.dom_mem hhH,
   fun hw g ↦ ⟨𝒢.dom g, 𝒢.ran g, hw (𝒢.ran_mem_identities g), ⟨by simp, by simp⟩,
     g, 𝒢.mul?_ran g, 𝒢.mul?_inv_self g⟩⟩

/-- Equivalent characterization of `IsNormalClosed` using `IsWideClosed`. -/
theorem isNormalClosed_iff {H : Set G} :
    𝒢.IsNormalClosed H ↔ 𝒢.IsWideClosed H ∧ ∀ g, 𝒢.conjSet H g ⊆ H :=
  ⟨fun ⟨hc, hne, hs⟩ ↦ ⟨⟨hc, (𝒢.conjSet_nonempty_iff_identities_subset hc).mp hne⟩, hs⟩,
   fun ⟨⟨hc, hw⟩, hs⟩ ↦ ⟨hc, (𝒢.conjSet_nonempty_iff_identities_subset hc).mpr hw, hs⟩⟩

/-- Conjugation-invariance characterization of `IsNormalClosed`. -/
theorem isNormalClosed_iff_conj {H : Set G} :
    𝒢.IsNormalClosed H ↔ 𝒢.IsWideClosed H ∧ ∀ g h hg x, h ∈ H → h ∈ 𝒢.isotropySet (𝒢.ran g) →
      𝒢.mul? h g = some hg → 𝒢.mul? (𝒢.inv g) hg = some x → x ∈ H :=
  𝒢.isNormalClosed_iff.trans (and_congr_right fun _ ↦
    ⟨fun hs g h hg _ hh hi h1 h2 ↦ hs g ⟨h, hh, hi, hg, h1, h2⟩,
     fun h g _ ⟨h', hh', hi, hg, h1, h2⟩ ↦ h g h' hg _ hh' hi h1 h2⟩)

lemma IsNormalClosed.toIsWideClosed {𝒢 : PartialGroupoid G} {H : Set G} (hH : 𝒢.IsNormalClosed H) :
    𝒢.IsWideClosed H := (𝒢.isNormalClosed_iff.mp hH).1

/-- For normal-closed `H`, `g⁻¹ H_{r(g)} g = H ∩ 𝒢_{d(g)}`. -/
theorem conjSet_eq_inter_isotropySet {H : Set G} (hH : 𝒢.IsNormalClosed H) (g : G) :
    𝒢.conjSet H g = H ∩ 𝒢.isotropySet (𝒢.dom g) := by
  ext x; refine ⟨fun hx ↦ ⟨hH.2.2 g hx, 𝒢.conjSet_subset_isotropySet H g hx⟩, fun ⟨hxH, hxi⟩ ↦ ?_⟩
  have hxi' : x ∈ 𝒢.isotropySet (𝒢.ran (𝒢.inv g)) := by simpa using hxi
  obtain ⟨xg, h, h1, h2, hhiso⟩ := 𝒢.exists_conj_of_mem_isotropySet hxi'
  obtain ⟨hg, h3, h4⟩ := 𝒢.conj_inv_of_eq hxi' h1 h2; rw [𝒢.inv_inv g] at h3
  exact ⟨h, hH.2.2 (𝒢.inv g) ⟨x, hxH, hxi', xg, h1, h2⟩, by simpa using hhiso, hg, h3, h4⟩

/-- A *normal subgroupoid* is a nonempty normal-closed subset of `𝒢`. -/
def IsNormalSubgroupoid (H : Set G) : Prop := H.Nonempty ∧ 𝒢.IsNormalClosed H

lemma isNormalSubgroupoid_def (H : Set G) :
    𝒢.IsNormalSubgroupoid H = (H.Nonempty ∧ 𝒢.IsNormalClosed H) := rfl

/-- A subset `H` is *strictly normal-closed* if normal-closed and in `𝒢.isotropyBundle`. -/
def IsStrictlyNormalClosed (H : Set G) : Prop := 𝒢.IsNormalClosed H ∧ H ⊆ 𝒢.isotropyBundle

lemma isStrictlyNormalClosed_def (H : Set G) :
    𝒢.IsStrictlyNormalClosed H = (𝒢.IsNormalClosed H ∧ H ⊆ 𝒢.isotropyBundle) := rfl

lemma IsStrictlyNormalClosed.toIsWideClosed {𝒢 : PartialGroupoid G} {H : Set G}
    (hH : 𝒢.IsStrictlyNormalClosed H) : 𝒢.IsWideClosed H := hH.1.toIsWideClosed

/-- A *strictly normal subgroupoid* is a nonempty strictly normal-closed subset of `𝒢`. -/
def IsStrictlyNormalSubgroupoid (H : Set G) : Prop := H.Nonempty ∧ 𝒢.IsStrictlyNormalClosed H

lemma isStrictlyNormalSubgroupoid_def (H : Set G) :
    𝒢.IsStrictlyNormalSubgroupoid H = (H.Nonempty ∧ 𝒢.IsStrictlyNormalClosed H) := rfl

/-- `𝒢.identities` is strictly normal-closed. -/
theorem identities_isStrictlyNormalClosed : 𝒢.IsStrictlyNormalClosed 𝒢.identities :=
  ⟨𝒢.isNormalClosed_iff_conj.mpr ⟨⟨𝒢.identities_isSubgroupoidClosed, subset_rfl⟩,
    fun g h _ _ hh hi h1 h2 ↦ by
      have heq : h = 𝒢.ran g := (𝒢.dom_eq_of_isIdentity hh).symm.trans hi.1
      subst heq; rw [𝒢.mul?_ran g] at h1; cases Option.some.inj h1
      rw [𝒢.mul?_inv_self g] at h2; cases Option.some.inj h2; exact 𝒢.dom_mem_identities g⟩,
   𝒢.identities_subset_isotropyBundle⟩

/-- `𝒢.isotropyBundle` is strictly normal-closed. -/
theorem isotropyBundle_isStrictlyNormalClosed : 𝒢.IsStrictlyNormalClosed 𝒢.isotropyBundle :=
  ⟨𝒢.isNormalClosed_iff.mpr ⟨⟨𝒢.isotropyBundle_isSubgroupoidClosed,
    𝒢.identities_subset_isotropyBundle⟩, fun g _ hx ↦
      let h := 𝒢.conjSet_subset_isotropySet _ g hx; h.1.trans h.2.symm⟩, subset_rfl⟩

/-- `Set.univ` is normal-closed. -/
theorem univ_isNormalClosed : 𝒢.IsNormalClosed Set.univ :=
  𝒢.isNormalClosed_iff.mpr ⟨⟨𝒢.univ_isSubgroupoidClosed, Set.subset_univ _⟩, fun _ _ _ ↦ trivial⟩

/-- Intersection of two normal-closed subsets is normal-closed. -/
theorem inter_isNormalClosed {H K : Set G} (hH : 𝒢.IsNormalClosed H) (hK : 𝒢.IsNormalClosed K) :
    𝒢.IsNormalClosed (H ∩ K) :=
  𝒢.isNormalClosed_iff_conj.mpr
    ⟨⟨𝒢.inter_isSubgroupoidClosed hH.1 hK.1,
      Set.subset_inter hH.toIsWideClosed.2 hK.toIsWideClosed.2⟩,
     fun g h hg _ ⟨hhH, hhK⟩ hi h1 h2 ↦
      ⟨hH.2.2 g ⟨h, hhH, hi, hg, h1, h2⟩, hK.2.2 g ⟨h, hhK, hi, hg, h1, h2⟩⟩⟩

/-- Intersection of two strictly normal-closed subsets is strictly normal-closed. -/
theorem inter_isStrictlyNormalClosed {H K : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (hK : 𝒢.IsStrictlyNormalClosed K) : 𝒢.IsStrictlyNormalClosed (H ∩ K) :=
  ⟨𝒢.inter_isNormalClosed hH.1 hK.1, Set.inter_subset_left.trans hH.2⟩

/-- Any strictly normal-closed `K` commutes with every subset `H`: `HK = KH`. -/
theorem setMul_comm_of_isStrictlyNormalClosed {H K : Set G} (hK : 𝒢.IsStrictlyNormalClosed K) :
    𝒢.setMul H K = 𝒢.setMul K H := by
  ext x; constructor
  · rintro ⟨h, hhH, k, hkK, hmk⟩
    have hdom : 𝒢.dom h = 𝒢.ran k := 𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_of_mul?_eq hmk)
    have hki : k ∈ 𝒢.isotropySet (𝒢.ran (𝒢.inv h)) := by
      rw [ran_inv, mem_isotropySet_iff]; exact ⟨(hK.2 hkK).trans hdom.symm, hdom.symm⟩
    obtain ⟨kh, k', hk1, hk2, _⟩ := 𝒢.exists_conj_of_mem_isotropySet hki
    refine ⟨k', hK.1.2.2 (𝒢.inv h) ⟨k, hkK, hki, kh, hk1, hk2⟩, h, hhH, ?_⟩
    rw [𝒢.inv_inv h] at hk2
    have h1 : 𝒢.mul? x (𝒢.inv h) = some k' := by
      have ha := 𝒢.mul?_assoc h k (𝒢.inv h)
      rw [hmk, Option.bind_some, hk1, Option.bind_some, hk2] at ha; exact ha.symm
    have h2 := 𝒢.mul?_mul_inv_right_of_eq h1; rwa [𝒢.inv_inv h] at h2
  · rintro ⟨k, hkK, h, hhH, hmk⟩
    have hdom : 𝒢.dom k = 𝒢.ran h := 𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_of_mul?_eq hmk)
    have hki : k ∈ 𝒢.isotropySet (𝒢.ran h) := ⟨hdom, (hK.2 hkK).symm.trans hdom⟩
    have hc := 𝒢.comp_of_mul?_eq hmk
    have hc2 : 𝒢.Comp (𝒢.inv h) x := 𝒢.comp_iff_dom_eq_ran.mpr (by
      rw [dom_inv, ← 𝒢.mul_eq_of_mul?_eq_some hmk hc, ran_mul, hki.2])
    obtain ⟨k', hk'⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp hc2
    refine ⟨h, hhH, k', hK.1.2.2 h ⟨k, hkK, hki, x, hmk, hk'⟩, ?_⟩
    have := 𝒢.mul?_inv_mul_left_of_eq hk'; rwa [𝒢.inv_inv h] at this

/-- If `H` is subgroupoid-closed and `K` is strictly normal-closed, `HK` is subgroupoid-closed. -/
theorem setMul_isSubgroupoidClosed_of_isStrictlyNormalClosed {H K : Set G}
    (hH : 𝒢.IsSubgroupoidClosed H) (hK : 𝒢.IsStrictlyNormalClosed K) :
    𝒢.IsSubgroupoidClosed (𝒢.setMul H K) :=
  (𝒢.isSubgroupoidClosed_setMul_iff_comm hH hK.1.1).mpr
    (𝒢.setMul_comm_of_isStrictlyNormalClosed hK)

/-- If `H` is normal-closed and `K` is strictly normal-closed, then `HK` is normal-closed. -/
theorem setMul_isNormalClosed_of_isStrictlyNormalClosed {H K : Set G}
    (hH : 𝒢.IsNormalClosed H) (hK : 𝒢.IsStrictlyNormalClosed K) :
    𝒢.IsNormalClosed (𝒢.setMul H K) := by
  refine 𝒢.isNormalClosed_iff_conj.mpr
    ⟨⟨𝒢.setMul_isSubgroupoidClosed_of_isStrictlyNormalClosed hH.1 hK,
      𝒢.identities_subset_setMul hH.toIsWideClosed.2 hK.toIsWideClosed.2⟩,
     fun g z zg x ⟨h, hhH, k, hkK, hmk⟩ hi h1 h2 ↦ ?_⟩
  have hchk := 𝒢.comp_of_mul?_eq hmk
  have hkd : 𝒢.dom k = 𝒢.ran g := by
    have := 𝒢.dom_mul hchk; rw [𝒢.mul_eq_of_mul?_eq_some hmk hchk] at this
    exact this.symm.trans hi.1
  have hhr : 𝒢.ran h = 𝒢.ran g := by
    have := 𝒢.ran_mul hchk; rw [𝒢.mul_eq_of_mul?_eq_some hmk hchk] at this
    exact this.symm.trans hi.2
  have hki : k ∈ 𝒢.isotropySet (𝒢.ran g) := ⟨hkd, (hK.2 hkK).symm.trans hkd⟩
  have hhi : h ∈ 𝒢.isotropySet (𝒢.ran g) := ⟨(𝒢.comp_iff_dom_eq_ran.mp hchk).trans hki.2, hhr⟩
  obtain ⟨hg, h', hh1, hh2, hh'i⟩ := 𝒢.exists_conj_of_mem_isotropySet hhi
  obtain ⟨kg, k', hk1, hk2, hk'i⟩ := 𝒢.exists_conj_of_mem_isotropySet hki
  obtain ⟨y, hy⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp
    (𝒢.comp_iff_dom_eq_ran.mpr (hh'i.1.trans hk'i.2.symm))
  have hgh' : 𝒢.mul? g h' = some hg := by
    have := 𝒢.mul?_inv_mul_left_of_eq hh2; rwa [𝒢.inv_inv g] at this
  have hgk' : 𝒢.mul? g k' = some kg := by
    have := 𝒢.mul?_inv_mul_left_of_eq hk2; rwa [𝒢.inv_inv g] at this
  have h_kg : 𝒢.mul? h kg = some zg := by
    have ha := 𝒢.mul?_assoc h k g; rw [hmk, Option.bind_some, hk1, Option.bind_some, h1] at ha
    exact ha
  have hg_k' : 𝒢.mul? hg k' = some zg := by
    have ha := 𝒢.mul?_assoc h g k'; rw [hh1, Option.bind_some, hgk', Option.bind_some, h_kg] at ha
    exact ha.symm
  have hgy : 𝒢.mul? g y = some zg := by
    have ha := 𝒢.mul?_assoc g h' k'; rw [hy, Option.bind_some, hgh', Option.bind_some, hg_k'] at ha
    exact ha
  exact ⟨h', hH.2.2 g ⟨h, hhH, hhi, hg, hh1, hh2⟩, k', hK.1.2.2 g ⟨k, hkK, hki, kg, hk1, hk2⟩,
    (Option.some.inj ((𝒢.mul?_inv_mul_left_of_eq hgy).symm.trans h2)) ▸ hy⟩

/-- If `H` and `K` are strictly normal-closed, then `HK` is strictly normal-closed. -/
theorem setMul_isStrictlyNormalClosed {H K : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (hK : 𝒢.IsStrictlyNormalClosed K) : 𝒢.IsStrictlyNormalClosed (𝒢.setMul H K) :=
  ⟨𝒢.setMul_isNormalClosed_of_isStrictlyNormalClosed hH.1 hK, by
    rintro _ ⟨h, hhH, k, hkK, hmk⟩; have hc := 𝒢.comp_of_mul?_eq hmk
    rw [← 𝒢.mul_eq_of_mul?_eq_some hmk hc, mem_isotropyBundle_iff, dom_mul, ran_mul]
    exact (hK.2 hkK).trans ((𝒢.comp_iff_dom_eq_ran.mp hc).symm.trans (hH.2 hhH))⟩

/-- Relative normality: `N` is normal-closed inside the subgroupoid-closed subset `M`. -/
def IsNormalIn (N M : Set G) : Prop :=
  N ⊆ M ∧ ∃ hM : 𝒢.IsSubgroupoidClosed M, (𝒢.induce hM).IsNormalClosed (Subtype.val ⁻¹' N)

lemma isNormalIn_def (N M : Set G) : 𝒢.IsNormalIn N M = (N ⊆ M ∧ ∃ hM : 𝒢.IsSubgroupoidClosed M,
    (𝒢.induce hM).IsNormalClosed (Subtype.val ⁻¹' N)) := rfl

/-- Direct characterization of `IsNormalIn` without subtype indirection. -/
theorem isNormalIn_iff {N M : Set G} :
    𝒢.IsNormalIn N M ↔ N ⊆ M ∧ 𝒢.IsSubgroupoidClosed M ∧ 𝒢.IsSubgroupoidClosed N ∧
      M ∩ 𝒢.identities ⊆ N ∧ ∀ g ∈ M, 𝒢.conjSet N g ⊆ N := by
  constructor
  · rintro ⟨hsub, hM, hN⟩
    have hNc : 𝒢.IsSubgroupoidClosed N := 𝒢.isSubgroupoidClosed_iff_mul?.mpr
      ⟨fun g hg ↦ by simpa [induce_inv] using hN.1.inv_mem (g := ⟨g, hsub hg⟩) hg,
       fun g h _ hg hh hx ↦
         hN.1.mul?_mem hg hh (𝒢.induce_mul?_eq hM (a := ⟨g, hsub hg⟩) (b := ⟨h, hsub hh⟩) hx)⟩
    refine ⟨hsub, hM, hNc, fun e ⟨heM, heI⟩ ↦ ?_, fun g hgM _ ⟨h, hhN, hi, hg, h1, h2⟩ ↦ ?_⟩
    · exact show (⟨e, heM⟩ : M) ∈ Subtype.val ⁻¹' N from hN.toIsWideClosed.2 (by simpa using heI)
    · have hgm : hg ∈ M := hM.mul?_mem (hsub hhN) hgM h1
      have h1' := 𝒢.induce_mul?_eq hM (a := ⟨h, hsub hhN⟩) (b := ⟨g, hgM⟩) h1
      have h2' := 𝒢.induce_mul?_eq hM (a := ⟨𝒢.inv g, hM.inv_mem hgM⟩) (b := ⟨hg, hgm⟩) h2
      exact hN.2.2 ⟨g, hgM⟩ ⟨⟨h, hsub hhN⟩, hhN, ⟨Subtype.ext (by simpa using hi.1),
        Subtype.ext (by simpa using hi.2)⟩, ⟨hg, hgm⟩, h1', by simpa using h2'⟩
  · rintro ⟨hsub, hM, hNc, hwide, hconj⟩
    refine ⟨hsub, hM, (𝒢.induce hM).isNormalClosed_iff_conj.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · refine (𝒢.induce hM).isSubgroupoidClosed_iff_mul?.mpr
        ⟨fun _ ha ↦ by simpa using hNc.inv_mem ha, fun a b _ ha hb hm ↦
          hNc.mul?_mem ha hb (by rw [← 𝒢.induce_mul?_map_val hM a b, hm, Option.map_some])⟩
    · intro e he; exact hwide ⟨e.2, (𝒢.induce_isIdentity_iff hM).mp he⟩
    · intro g h hg x hh hi h1 h2
      have h1' : 𝒢.mul? h.1 g.1 = some hg.1 := by
        rw [← 𝒢.induce_mul?_map_val hM h g, h1, Option.map_some]
      have h2' : 𝒢.mul? (𝒢.inv g.1) hg.1 = some x.1 := by
        simpa [𝒢.induce_mul?_map_val hM, induce_inv] using congrArg (Option.map Subtype.val) h2
      exact hconj g.1 g.2 ⟨h.1, hh,
        ⟨by simpa [induce_dom, induce_ran] using congrArg Subtype.val hi.1,
         by simpa [induce_ran] using congrArg Subtype.val hi.2⟩, hg.1, h1', h2'⟩

/-- `IsNormalIn N Set.univ` is equivalent to `IsNormalClosed N`. -/
theorem isNormalIn_univ_iff {N : Set G} : 𝒢.IsNormalIn N Set.univ ↔ 𝒢.IsNormalClosed N := by
  rw [𝒢.isNormalIn_iff, 𝒢.isNormalClosed_iff, isWideClosed_def]
  simp [𝒢.univ_isSubgroupoidClosed, and_assoc]

/-- Relative strict normality: `N` is normal-closed inside `M` and lies in `𝒢.isotropyBundle`. -/
def IsStrictlyNormalIn (N M : Set G) : Prop := 𝒢.IsNormalIn N M ∧ N ⊆ 𝒢.isotropyBundle

lemma isStrictlyNormalIn_def (N M : Set G) :
    𝒢.IsStrictlyNormalIn N M = (𝒢.IsNormalIn N M ∧ N ⊆ 𝒢.isotropyBundle) := rfl

/-- `IsStrictlyNormalIn N Set.univ` is equivalent to `IsStrictlyNormalClosed N`. -/
theorem isStrictlyNormalIn_univ_iff {N : Set G} :
    𝒢.IsStrictlyNormalIn N Set.univ ↔ 𝒢.IsStrictlyNormalClosed N :=
  and_congr_left' 𝒢.isNormalIn_univ_iff

/-- If `N` is normal-closed in `𝒢` and `M` is subgroupoid-closed, then `M ∩ N` is normal in `M`. -/
theorem inter_isNormalIn {M N : Set G} (hM : 𝒢.IsSubgroupoidClosed M) (hN : 𝒢.IsNormalClosed N) :
    𝒢.IsNormalIn (M ∩ N) M :=
  𝒢.isNormalIn_iff.mpr ⟨Set.inter_subset_left, hM, 𝒢.inter_isSubgroupoidClosed hM hN.1,
    fun _ ⟨h1, h2⟩ ↦ ⟨h1, hN.toIsWideClosed.2 h2⟩,
    fun g hgM _ ⟨h, ⟨hhM, hhN⟩, hi, hg, h1, h2⟩ ↦
      ⟨hM.mul?_mem (hM.inv_mem hgM) (hM.mul?_mem hhM hgM h1) h2,
       hN.2.2 g ⟨h, hhN, hi, hg, h1, h2⟩⟩⟩

/-- If `N` is strictly normal-closed and `M` is closed, `M ∩ N` is strictly normal in `M`. -/
theorem inter_isStrictlyNormalIn {M N : Set G} (hM : 𝒢.IsSubgroupoidClosed M)
    (hN : 𝒢.IsStrictlyNormalClosed N) : 𝒢.IsStrictlyNormalIn (M ∩ N) M :=
  ⟨𝒢.inter_isNormalIn hM hN.1, Set.inter_subset_right.trans hN.2⟩

/-- Restricting a strictly normal-closed `N` to `𝒢.induce hM` is strictly normal-closed. -/
theorem preimage_isStrictlyNormalClosed_induce {M N : Set G} (hM : 𝒢.IsSubgroupoidClosed M)
    (hN : 𝒢.IsStrictlyNormalClosed N) :
    (𝒢.induce hM).IsStrictlyNormalClosed (Subtype.val ⁻¹' N) := by
  have heq : Subtype.val ⁻¹' (M ∩ N) = (Subtype.val ⁻¹' N : Set M) := by ext ⟨_, _⟩; simp
  obtain ⟨_, _, hnorm⟩ := 𝒢.inter_isNormalIn hM hN.1; rw [heq] at hnorm
  exact ⟨hnorm, fun _ ha ↦ by rw [induce_isotropyBundle]; exact hN.2 ha⟩
end Normal

section NormalMaps
variable {G₁ : Type u} {G₂ : Type v} {𝒢₁ : PartialGroupoid G₁} {𝒢₂ : PartialGroupoid G₂}

/-- Preimage of a normal-closed subset under any homomorphism is normal-closed. -/
theorem preimage_isNormalClosed {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) {N : Set G₂}
    (hN : 𝒢₂.IsNormalClosed N) : 𝒢₁.IsNormalClosed (φ ⁻¹' N) := by
  refine 𝒢₁.isNormalClosed_iff_conj.mpr ⟨⟨preimage_isSubgroupoidClosed hφ hN.1,
    fun _ he ↦ hN.toIsWideClosed.2 (hφ.map_isIdentity he)⟩, fun g h hg x hh hi h1 h2 ↦ ?_⟩
  have h1' : 𝒢₂.mul? (φ h) (φ g) = some (φ hg) := by
    have hm := hφ (𝒢₁.comp_of_mul?_eq h1); rwa [h1, Option.map_some] at hm
  have h2' : 𝒢₂.mul? (𝒢₂.inv (φ g)) (φ hg) = some (φ x) := by
    have hm := hφ (𝒢₁.comp_of_mul?_eq h2); rwa [h2, Option.map_some, hφ.map_inv] at hm
  exact hN.2.2 (φ g) ⟨φ h, hh, ⟨by rw [← hφ.map_dom, hi.1, hφ.map_ran],
    by rw [← hφ.map_ran, hi.2, hφ.map_ran]⟩, φ hg, h1', h2'⟩

/-- Preimage of a strictly normal-closed subset under a strong hom is strictly normal-closed. -/
theorem preimage_isStrictlyNormalClosed {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) {N : Set G₂}
    (hN : 𝒢₂.IsStrictlyNormalClosed N) : 𝒢₁.IsStrictlyNormalClosed (φ ⁻¹' N) :=
  ⟨preimage_isNormalClosed hφ.1 hN.1, fun g hg ↦
    ((isStrongHom_iff_injOn_identities hφ.1).mp hφ) (𝒢₁.dom_mem_identities g)
      (𝒢₁.ran_mem_identities g) (by rw [hφ.1.map_dom, hφ.1.map_ran, hN.2 hg])⟩

/-- The kernel of any homomorphism is normal-closed. -/
theorem ker_isNormalClosed_of_isHom {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) :
    𝒢₁.IsNormalClosed (𝒢₁.ker 𝒢₂ φ) :=
  preimage_isNormalClosed hφ 𝒢₂.identities_isStrictlyNormalClosed.1

/-- The kernel of any strong homomorphism is strictly normal-closed. -/
theorem ker_isStrictlyNormalClosed_of_isStrongHom {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) :
    𝒢₁.IsStrictlyNormalClosed (𝒢₁.ker 𝒢₂ φ) :=
  ⟨ker_isNormalClosed_of_isHom hφ.1, ker_subset_isotropyBundle_of_isStrongHom hφ⟩

private lemma conj_image_mem {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) {N : Set G₁}
    (hN : 𝒢₁.IsNormalClosed N) {g u ug x : G₂} {g₁ : G₁} (hg : φ g₁ = g)
    (hu : u ∈ φ '' N) (hi : u ∈ 𝒢₂.isotropySet (𝒢₂.ran g)) (h1 : 𝒢₂.mul? u g = some ug)
    (h2 : 𝒢₂.mul? (𝒢₂.inv g) ug = some x) : x ∈ φ '' N := by
  subst hg; rcases hu with ⟨h, hhN, rfl⟩
  have hinj := (isStrongHom_iff_injOn_identities hφ.1).mp hφ
  have hhi : h ∈ 𝒢₁.isotropySet (𝒢₁.ran g₁) :=
    ⟨hinj (𝒢₁.dom_mem_identities h) (𝒢₁.ran_mem_identities g₁)
       (by rw [hφ.1.map_dom, hφ.1.map_ran]; exact hi.1),
     hinj (𝒢₁.ran_mem_identities h) (𝒢₁.ran_mem_identities g₁)
       (by rw [hφ.1.map_ran, hφ.1.map_ran]; exact hi.2)⟩
  obtain ⟨hg₁, z, hz1, hz2, _⟩ := 𝒢₁.exists_conj_of_mem_isotropySet hhi
  have h1' : 𝒢₂.mul? (φ h) (φ g₁) = some (φ hg₁) := by
    have hm := hφ.1 (𝒢₁.comp_of_mul?_eq hz1); rwa [hz1, Option.map_some] at hm
  cases Option.some.inj (h1.symm.trans h1')
  have h2' : 𝒢₂.mul? (𝒢₂.inv (φ g₁)) (φ hg₁) = some (φ z) := by
    have hm := hφ.1 (𝒢₁.comp_of_mul?_eq hz2); rwa [hz2, Option.map_some, hφ.1.map_inv] at hm
  cases Option.some.inj (h2.symm.trans h2')
  exact ⟨z, hN.2.2 g₁ ⟨h, hhN, hhi, hg₁, hz1, hz2⟩, rfl⟩

/-- Image of a normal-closed subset under a surjective strong hom is normal-closed. -/
theorem image_isNormalClosed_of_isStrongHom {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ)
    (hsurj : Function.Surjective φ) {N : Set G₁} (hN : 𝒢₁.IsNormalClosed N) :
    𝒢₂.IsNormalClosed (φ '' N) :=
  𝒢₂.isNormalClosed_iff_conj.mpr
    ⟨⟨image_isSubgroupoidClosed_of_isStrongHom hφ hN.1, fun e he ↦
      let ⟨g, hg⟩ := hsurj e
      ⟨𝒢₁.dom g, hN.toIsWideClosed.2 (𝒢₁.dom_mem_identities g), by
        rw [hφ.1.map_dom, hg, 𝒢₂.dom_eq_of_isIdentity he]⟩⟩,
     fun y _ _ _ hu hi h1 h2 ↦ let ⟨_, hg⟩ := hsurj y; conj_image_mem hφ hN hg hu hi h1 h2⟩

/-- Image of a strictly normal-closed subset under a surjective strong hom is strictly normal. -/
theorem image_isStrictlyNormalClosed_of_isStrongHom {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ)
    (hsurj : Function.Surjective φ) {N : Set G₁} (hN : 𝒢₁.IsStrictlyNormalClosed N) :
    𝒢₂.IsStrictlyNormalClosed (φ '' N) :=
  ⟨image_isNormalClosed_of_isStrongHom hφ hsurj hN.1, by
    rintro _ ⟨h, hh, rfl⟩; rw [mem_isotropyBundle_iff, ← hφ.1.map_dom, ← hφ.1.map_ran, hN.2 hh]⟩

/-- Product of two strictly normal-closed subsets is strictly normal-closed in `𝒢₁.prod 𝒢₂`. -/
theorem prod_isStrictlyNormalClosed {H : Set G₁} {K : Set G₂} (hH : 𝒢₁.IsStrictlyNormalClosed H)
    (hK : 𝒢₂.IsStrictlyNormalClosed K) : (𝒢₁.prod 𝒢₂).IsStrictlyNormalClosed (H ×ˢ K) := by
  refine ⟨(𝒢₁.prod 𝒢₂).isNormalClosed_iff_conj.mpr
    ⟨⟨prod_isSubgroupoidClosed hH.1.1 hK.1.1, fun p hp ↦
      ⟨hH.toIsWideClosed.2 ((prod_isIdentity_iff 𝒢₁ 𝒢₂).mp hp).1,
       hK.toIsWideClosed.2 ((prod_isIdentity_iff 𝒢₁ 𝒢₂).mp hp).2⟩⟩,
     fun g h _ _ ⟨hh1, hh2⟩ hi h1 h2 ↦ ?_⟩, fun p ⟨hp1, hp2⟩ ↦ by
      rw [mem_isotropyBundle_iff, prod_dom, prod_ran]; exact Prod.ext (hH.2 hp1) (hK.2 hp2)⟩
  rw [prod_mul?] at h1 h2
  cases a1 : 𝒢₁.mul? h.1 g.1 <;> cases a2 : 𝒢₂.mul? h.2 g.2 <;>
    rw [a1, a2] at h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h1
  rename_i y1 y2; subst h1
  rw [prod_inv] at h2
  cases b1 : 𝒢₁.mul? (𝒢₁.inv g.1) y1 <;> cases b2 : 𝒢₂.mul? (𝒢₂.inv g.2) y2 <;>
    rw [b1, b2] at h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h2
  subst h2
  exact ⟨hH.1.2.2 g.1 ⟨h.1, hh1, ⟨by simpa [prod_dom, prod_ran] using congrArg _root_.Prod.fst hi.1,
    by simpa [prod_ran] using congrArg _root_.Prod.fst hi.2⟩, y1, a1, b1⟩,
   hK.1.2.2 g.2 ⟨h.2, hh2, ⟨by simpa [prod_dom, prod_ran] using congrArg _root_.Prod.snd hi.1,
    by simpa [prod_ran] using congrArg _root_.Prod.snd hi.2⟩, y2, a2, b2⟩⟩
end NormalMaps

/-! ### Left Coset Relation, Sharp Congruence Criterion, and Quotient Groupoid -/

section Quotient
variable {G : Type u} (𝒢 : PartialGroupoid G)

/-- Left coset relation: `g ~_H l` iff `l⁻¹ * g` is defined and belongs to `H`. -/
def leftCosetRel (H : Set G) (g l : G) : Prop := ∃ h ∈ H, 𝒢.mul? (𝒢.inv l) g = some h

lemma leftCosetRel_def (H : Set G) (g l : G) :
    𝒢.leftCosetRel H g l = (∃ h ∈ H, 𝒢.mul? (𝒢.inv l) g = some h) := rfl

/-- Equivalent formulation: `g ~_H l` iff `g = l * h` for some `h ∈ H`. -/
theorem leftCosetRel_iff_exists_mul? {H : Set G} {g l : G} :
    𝒢.leftCosetRel H g l ↔ ∃ h ∈ H, 𝒢.mul? l h = some g :=
  ⟨fun ⟨h, hh, hm⟩ ↦ ⟨h, hh, by have := 𝒢.mul?_inv_mul_left_of_eq hm; rwa [𝒢.inv_inv l] at this⟩,
   fun ⟨h, hh, hm⟩ ↦ ⟨h, hh, 𝒢.mul?_inv_mul_left_of_eq hm⟩⟩

lemma leftCosetRel_ran_eq {H : Set G} {g l : G} (h : 𝒢.leftCosetRel H g l) :
    𝒢.ran g = 𝒢.ran l := by
  rcases h with ⟨_, _, hm⟩
  have hc := 𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_of_mul?_eq hm); rw [dom_inv] at hc; exact hc.symm

lemma leftCosetRel_dom_eq {H : Set G} (hiso : H ⊆ 𝒢.isotropyBundle) {g l : G}
    (h : 𝒢.leftCosetRel H g l) : 𝒢.dom g = 𝒢.dom l := by
  rcases 𝒢.leftCosetRel_iff_exists_mul?.mp h with ⟨k, hkH, hm⟩; have hc := 𝒢.comp_of_mul?_eq hm
  rw [← 𝒢.mul_eq_of_mul?_eq_some hm hc, dom_mul]
  exact (hiso hkH).trans (𝒢.comp_iff_dom_eq_ran.mp hc).symm

/-- For every wide closed `H`, `leftCosetRel H` is an equivalence relation on `G`. -/
theorem equivalence_leftCosetRel {H : Set G} (hH : 𝒢.IsWideClosed H) :
    _root_.Equivalence (𝒢.leftCosetRel H) where
  refl g := ⟨𝒢.dom g, hH.2 (𝒢.dom_mem_identities g), 𝒢.mul?_inv_self g⟩
  symm {g l} := fun ⟨h, hhH, hm⟩ ↦ by
    have hc := 𝒢.comp_of_mul?_eq hm; have hi := 𝒢.inv_mul hc
    rw [𝒢.mul_eq_of_mul?_eq_some hm hc] at hi
    have hm' := 𝒢.mul?_eq_some (𝒢.comp_inv_iff.mpr hc); rw [← hi, 𝒢.inv_inv l] at hm'
    exact ⟨𝒢.inv h, hH.1.inv_mem hhH, hm'⟩
  trans {g l k} hgl hlk := by
    rcases hgl with ⟨h₁, hh₁, hm₁⟩; rcases hlk with ⟨h₂, hh₂, hm₂⟩
    have hc₁ := 𝒢.comp_of_mul?_eq hm₁; have hc₂ := 𝒢.comp_of_mul?_eq hm₂
    have hc : 𝒢.Comp h₂ h₁ := 𝒢.comp_iff_dom_eq_ran.mpr (by
      rw [← 𝒢.mul_eq_of_mul?_eq_some hm₂ hc₂, ← 𝒢.mul_eq_of_mul?_eq_some hm₁ hc₁,
        dom_mul, ran_mul, ran_inv])
    obtain ⟨h₃, hm₃⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp hc
    have hl : 𝒢.mul? l h₁ = some g := by
      have := 𝒢.mul?_inv_mul_left_of_eq hm₁; rwa [𝒢.inv_inv l] at this
    have ha := 𝒢.mul?_assoc (𝒢.inv k) l h₁
    rw [hl, Option.bind_some, hm₂, Option.bind_some, hm₃] at ha
    exact ⟨h₃, hH.1.mul?_mem hh₂ hh₁ hm₃, ha⟩

/-- Setoid associated to `leftCosetRel` for a wide closed subset `H`. -/
def leftCosetSetoid {H : Set G} (hH : 𝒢.IsWideClosed H) : Setoid G :=
  ⟨𝒢.leftCosetRel H, 𝒢.equivalence_leftCosetRel hH⟩

/-- The type of left cosets `G / H` for a wide closed subset `H`. -/
abbrev LeftCoset {H : Set G} (hH : 𝒢.IsWideClosed H) : Type u := Quotient (𝒢.leftCosetSetoid hH)

/-- Quotient projection `G → 𝒢.LeftCoset hH`. -/
def quotientMk {H : Set G} (hH : 𝒢.IsWideClosed H) (g : G) : 𝒢.LeftCoset hH :=
  Quotient.mk (𝒢.leftCosetSetoid hH) g

/-- Equality criterion in `𝒢.LeftCoset hH`. -/
theorem quotientMk_eq_iff {H : Set G} (hH : 𝒢.IsWideClosed H) {g l : G} :
    𝒢.quotientMk hH g = 𝒢.quotientMk hH l ↔ 𝒢.leftCosetRel H g l :=
  Quotient.eq (r := 𝒢.leftCosetSetoid hH)

lemma quotientMk_surjective {H : Set G} (hH : 𝒢.IsWideClosed H) :
    Function.Surjective (𝒢.quotientMk hH) := Quotient.exists_rep

/-- Sharp composability criterion: composability is invariant under `leftCosetRel H` iff
`H ⊆ 𝒢.isotropyBundle`. -/
theorem comp_invariant_leftCosetRel_iff {H : Set G} (hH : 𝒢.IsWideClosed H) :
    (∀ g₁ g₂ l₁ l₂, 𝒢.leftCosetRel H g₁ g₂ → 𝒢.leftCosetRel H l₁ l₂ →
      (𝒢.Comp g₁ l₁ ↔ 𝒢.Comp g₂ l₂)) ↔ H ⊆ 𝒢.isotropyBundle :=
  ⟨fun hinv h hhH ↦ by
    have hrel : 𝒢.leftCosetRel H h (𝒢.ran h) :=
      ⟨h, hhH, by rw [𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_ran h), 𝒢.mul?_ran h]⟩
    simpa [𝒢.comp_iff_dom_eq_ran] using (hinv h (𝒢.ran h) (𝒢.ran h) (𝒢.ran h) hrel
      ((𝒢.equivalence_leftCosetRel hH).refl _)).mpr
      (𝒢.comp_of_isIdentity_self (𝒢.isIdentity_ran h)),
   fun hiso g₁ g₂ l₁ l₂ hg hl ↦ by
    rw [𝒢.comp_iff_dom_eq_ran, 𝒢.comp_iff_dom_eq_ran,
      𝒢.leftCosetRel_dom_eq hiso hg, 𝒢.leftCosetRel_ran_eq hl]⟩

/-- Sharp congruence criterion: `leftCosetRel H` is both composability-invariant and
product-invariant iff `H` is strictly normal-closed. -/
theorem strongCongruence_leftCosetRel_iff {H : Set G} (hH : 𝒢.IsWideClosed H) :
    ((∀ g₁ g₂ l₁ l₂, 𝒢.leftCosetRel H g₁ g₂ → 𝒢.leftCosetRel H l₁ l₂ →
        (𝒢.Comp g₁ l₁ ↔ 𝒢.Comp g₂ l₂)) ∧
      (∀ g₁ g₂ l₁ l₂ p₁ p₂, 𝒢.leftCosetRel H g₁ g₂ → 𝒢.leftCosetRel H l₁ l₂ →
        𝒢.mul? g₁ l₁ = some p₁ → 𝒢.mul? g₂ l₂ = some p₂ → 𝒢.leftCosetRel H p₁ p₂)) ↔
      𝒢.IsStrictlyNormalClosed H := by
  constructor
  · rintro ⟨hcomp, hprod⟩
    refine ⟨𝒢.isNormalClosed_iff_conj.mpr ⟨hH, fun g h hg _ hh hi h1 h2 ↦ ?_⟩,
      (𝒢.comp_invariant_leftCosetRel_iff hH).mp hcomp⟩
    have hrel : 𝒢.leftCosetRel H h (𝒢.ran g) :=
      ⟨h, hh, by rw [𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_ran g),
        (𝒢.isIdentity_ran g).1 h (𝒢.comp_iff_dom_eq_ran.mpr (by simpa using hi.2.symm))]⟩
    obtain ⟨h', hh', hm⟩ := hprod h (𝒢.ran g) g g hg g hrel
      ((𝒢.equivalence_leftCosetRel hH).refl g) h1 (𝒢.mul?_ran g)
    exact (Option.some.inj (h2.symm.trans hm)) ▸ hh'
  · intro hS
    refine ⟨(𝒢.comp_invariant_leftCosetRel_iff hH).mpr hS.2,
      fun g₁ g₂ l₁ l₂ p₁ p₂ hg hl hp₁ hp₂ ↦ ?_⟩
    rcases 𝒢.leftCosetRel_iff_exists_mul?.mp hg with ⟨h₁, hh₁, hm₁⟩
    rcases 𝒢.leftCosetRel_iff_exists_mul?.mp hl with ⟨h₂, hh₂, hm₂⟩
    have h1r := (𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_of_mul?_eq hm₁)).symm.trans
      (𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_of_mul?_eq hp₂))
    have hh₁i : h₁ ∈ 𝒢.isotropySet (𝒢.ran l₂) := ⟨(hS.2 hh₁).trans h1r, h1r⟩
    obtain ⟨h₁l, c, hc1, hc2, hci⟩ := 𝒢.exists_conj_of_mem_isotropySet hh₁i
    obtain ⟨w, hw⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp (𝒢.comp_iff_dom_eq_ran.mpr
      (hci.1.trans (𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_of_mul?_eq hm₂))))
    refine 𝒢.leftCosetRel_iff_exists_mul?.mpr
      ⟨w, hH.1.mul?_mem (hS.1.2.2 l₂ ⟨h₁, hh₁, hh₁i, h₁l, hc1, hc2⟩) hh₂ hw, ?_⟩
    have hch₁l₁ : 𝒢.Comp h₁ l₁ :=
      𝒢.comp_iff_dom_eq_ran.mpr (hh₁i.1.trans (𝒢.leftCosetRel_ran_eq hl).symm)
    have hl₂c : 𝒢.mul? l₂ c = some h₁l := by
      have := 𝒢.mul?_inv_mul_left_of_eq hc2; rwa [𝒢.inv_inv l₂] at this
    have hl₂w : 𝒢.mul? l₂ w = some (𝒢.mul h₁ l₁ hch₁l₁) := by
      have ha1 := 𝒢.mul?_assoc l₂ c h₂; rw [hw, Option.bind_some, hl₂c, Option.bind_some] at ha1
      have ha2 := 𝒢.mul?_assoc h₁ l₂ h₂; rw [hm₂, Option.bind_some, hc1, Option.bind_some] at ha2
      rw [ha1, ← ha2, 𝒢.mul?_eq_some hch₁l₁]
    have ha3 := 𝒢.mul?_assoc g₂ l₂ w; rw [hp₂, Option.bind_some, hl₂w, Option.bind_some] at ha3
    have ha4 := 𝒢.mul?_assoc g₂ h₁ l₁
    rw [hm₁, Option.bind_some, 𝒢.mul?_eq_some hch₁l₁, Option.bind_some, hp₁] at ha4
    exact ha3.symm.trans ha4

/-- For strictly normal-closed `H`, `leftCosetRel H` is preserved by inversion. -/
theorem leftCosetRel_inv {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H) {g l : G}
    (h : 𝒢.leftCosetRel H g l) : 𝒢.leftCosetRel H (𝒢.inv g) (𝒢.inv l) := by
  rcases 𝒢.leftCosetRel_iff_exists_mul?.mp h with ⟨k, hkH, hm⟩
  have hdom : 𝒢.dom l = 𝒢.ran k := 𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_of_mul?_eq hm)
  have hki : k ∈ 𝒢.isotropySet (𝒢.ran (𝒢.inv l)) := by
    rw [ran_inv]; exact ⟨(hH.2 hkH).trans hdom.symm, hdom.symm⟩
  obtain ⟨kl, c, hc1, hc2, _⟩ := 𝒢.exists_conj_of_mem_isotropySet hki
  have hcH : c ∈ H := hH.1.2.2 (𝒢.inv l) ⟨k, hkH, hki, kl, hc1, hc2⟩
  rw [𝒢.inv_inv l] at hc2
  have hg : 𝒢.mul? g (𝒢.inv l) = some c := by
    have ha := 𝒢.mul?_assoc l k (𝒢.inv l)
    rw [hm, Option.bind_some, hc1, Option.bind_some, hc2] at ha; exact ha.symm
  have hcg := 𝒢.comp_of_mul?_eq hg; have hi := 𝒢.inv_mul hcg
  rw [𝒢.mul_eq_of_mul?_eq_some hg hcg] at hi
  have hm' := 𝒢.mul?_eq_some (𝒢.comp_inv_iff.mpr hcg); rw [← hi] at hm'
  exact ⟨𝒢.inv c, hH.1.1.inv_mem hcH, hm'⟩

/-- Quotient partial groupoid `𝒢 / H` for a strictly normal-closed `H`. -/
noncomputable def quotientGroupoid {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H) :
    PartialGroupoid (𝒢.LeftCoset hH.toIsWideClosed) :=
  let s := 𝒢.leftCosetSetoid hH.toIsWideClosed
  let mk := Quotient.mk s
  let hcong := (𝒢.strongCongruence_leftCosetRel_iff hH.toIsWideClosed).mpr hH
  ofRenaultGroupoid
    { mul? := @Quotient.lift₂ G G (Option (𝒢.LeftCoset hH.toIsWideClosed)) s s
        (fun g l ↦ (𝒢.mul? g l).map mk) (fun g₁ l₁ g₂ l₂ hg hl ↦ by
          by_cases hc : 𝒢.Comp g₁ l₁
          · obtain ⟨p₁, hp₁⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp hc
            obtain ⟨p₂, hp₂⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp ((hcong.1 _ _ _ _ hg hl).mp hc)
            rw [hp₁, hp₂, Option.map_some, Option.map_some]
            exact congrArg some ((𝒢.quotientMk_eq_iff hH.toIsWideClosed).mpr
              (hcong.2 _ _ _ _ _ _ hg hl hp₁ hp₂))
          · have hc2 : ¬ 𝒢.Comp g₂ l₂ := fun h ↦ hc ((hcong.1 _ _ _ _ hg hl).mpr h)
            rw [𝒢.mul?_eq_none_iff.mpr hc, 𝒢.mul?_eq_none_iff.mpr hc2, Option.map_none])
      inv := @Quotient.lift G (𝒢.LeftCoset hH.toIsWideClosed) s (fun g ↦ mk (𝒢.inv g))
        (fun _ _ h ↦ (𝒢.quotientMk_eq_iff hH.toIsWideClosed).mpr (𝒢.leftCosetRel_inv hH h))
      inv_inv := fun q ↦ by
        induction q using Quotient.ind with | _ g => exact congrArg mk (𝒢.inv_inv g)
      mul?_assoc_of_comp := fun q₁ q₂ q₃ ↦ by
        induction q₁ using Quotient.ind with | _ g =>
        induction q₂ using Quotient.ind with | _ h =>
        induction q₃ using Quotient.ind with | _ l =>
        intro h12 h23
        change ((𝒢.mul? g h).map mk).isSome = true at h12
        change ((𝒢.mul? h l).map mk).isSome = true at h23
        obtain ⟨a, ha⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp
          (by rwa [Option.isSome_map, ← 𝒢.comp_iff_isSome] at h12)
        obtain ⟨b, hb⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp
          (by rwa [Option.isSome_map, ← 𝒢.comp_iff_isSome] at h23)
        obtain ⟨_, hz1, hz2⟩ := 𝒢.mul?_assoc_some ha hb
        exact ⟨by change (((𝒢.mul? h l).map mk).bind _).isSome = true
                  rw [hb, Option.map_some, Option.bind_some]
                  change ((𝒢.mul? g b).map mk).isSome = true; simp [hz1],
               by change ((𝒢.mul? h l).map mk).bind _ = ((𝒢.mul? g h).map mk).bind _
                  rw [ha, hb, Option.map_some, Option.map_some, Option.bind_some, Option.bind_some]
                  change (𝒢.mul? g b).map mk = (𝒢.mul? a l).map mk; rw [hz1, hz2]⟩
      comp_inv_self := fun q ↦ by
        induction q using Quotient.ind with | _ g =>
        change ((𝒢.mul? (𝒢.inv g) g).map mk).isSome = true; simp [𝒢.mul?_inv_self g]
      inv_mul_cancel_left := fun q₁ q₂ ↦ by
        induction q₁ using Quotient.ind with | _ g =>
        induction q₂ using Quotient.ind with | _ h =>
        intro h12; change ((𝒢.mul? g h).map mk).isSome = true at h12
        obtain ⟨a, ha⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp
          (by rwa [Option.isSome_map, ← 𝒢.comp_iff_isSome] at h12)
        change ((𝒢.mul? g h).map mk).bind _ = some (mk h)
        rw [ha, Option.map_some, Option.bind_some]
        change (𝒢.mul? (𝒢.inv g) a).map mk = some (mk h)
        rw [𝒢.mul?_inv_mul_left_of_eq ha, Option.map_some]
      comp_self_inv := fun q ↦ by
        induction q using Quotient.ind with | _ g =>
        change ((𝒢.mul? g (𝒢.inv g)).map mk).isSome = true; simp [𝒢.mul?_self_inv g]
      mul_inv_cancel_right := fun q₁ q₂ ↦ by
        induction q₁ using Quotient.ind with | _ g =>
        induction q₂ using Quotient.ind with | _ h =>
        intro h12; change ((𝒢.mul? g h).map mk).isSome = true at h12
        obtain ⟨a, ha⟩ := 𝒢.comp_iff_exists_mul?_eq_some.mp
          (by rwa [Option.isSome_map, ← 𝒢.comp_iff_isSome] at h12)
        change ((𝒢.mul? g h).map mk).bind _ = some (mk g)
        rw [ha, Option.map_some, Option.bind_some]
        change (𝒢.mul? a (𝒢.inv h)).map mk = some (mk g)
        rw [𝒢.mul?_mul_inv_right_of_eq ha, Option.map_some] }

@[simp, grind =] lemma quotientGroupoid_mul?_mk {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (g l : G) :
    (𝒢.quotientGroupoid hH).mul? (𝒢.quotientMk hH.toIsWideClosed g)
      (𝒢.quotientMk hH.toIsWideClosed l) =
      (𝒢.mul? g l).map (𝒢.quotientMk hH.toIsWideClosed) := rfl

@[simp, grind =] lemma quotientGroupoid_comp_iff {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (g l : G) :
    (𝒢.quotientGroupoid hH).Comp (𝒢.quotientMk hH.toIsWideClosed g)
      (𝒢.quotientMk hH.toIsWideClosed l) ↔ 𝒢.Comp g l := by
  rw [(𝒢.quotientGroupoid hH).comp_iff_isSome, 𝒢.comp_iff_isSome, quotientGroupoid_mul?_mk,
    Option.isSome_map]

@[simp, grind =] lemma quotientGroupoid_inv_mk {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (g : G) : (𝒢.quotientGroupoid hH).inv (𝒢.quotientMk hH.toIsWideClosed g) =
      𝒢.quotientMk hH.toIsWideClosed (𝒢.inv g) := ofRenaultGroupoid_inv _ _

@[simp, grind =] lemma quotientGroupoid_dom_mk {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (g : G) : (𝒢.quotientGroupoid hH).dom (𝒢.quotientMk hH.toIsWideClosed g) =
      𝒢.quotientMk hH.toIsWideClosed (𝒢.dom g) :=
  ofR_dom _ (by
    change Option.map (𝒢.quotientMk hH.toIsWideClosed) (𝒢.mul? (𝒢.inv g) g) = _
    rw [𝒢.mul?_inv_self g, Option.map_some])

@[simp, grind =] lemma quotientGroupoid_ran_mk {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (g : G) : (𝒢.quotientGroupoid hH).ran (𝒢.quotientMk hH.toIsWideClosed g) =
      𝒢.quotientMk hH.toIsWideClosed (𝒢.ran g) :=
  ofR_ran _ (by
    change Option.map (𝒢.quotientMk hH.toIsWideClosed) (𝒢.mul? g (𝒢.inv g)) = _
    rw [𝒢.mul?_self_inv g, Option.map_some])

/-- A coset `gH` is an identity in `𝒢 / H` iff `g ∈ H`. -/
@[simp, grind =] theorem quotientGroupoid_isIdentity_mk_iff {H : Set G}
    (hH : 𝒢.IsStrictlyNormalClosed H) (g : G) :
    (𝒢.quotientGroupoid hH).IsIdentity (𝒢.quotientMk hH.toIsWideClosed g) ↔ g ∈ H := by
  rw [(𝒢.quotientGroupoid hH).isIdentity_iff_eq_dom, quotientGroupoid_dom_mk, quotientMk_eq_iff]
  refine ⟨fun ⟨_, hhH, hm⟩ ↦ ?_, fun hg ↦ ⟨g, hg, by
    rw [𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_dom g), hH.2 hg, 𝒢.mul?_ran g]⟩⟩
  rw [𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_dom g)] at hm
  exact (Option.some.inj (hm.symm.trans ((𝒢.isIdentity_dom g).1 g (𝒢.comp_of_mul?_eq hm)))) ▸ hhH

/-- Canonical surjective strong projection `𝒢 → 𝒢 / H`. -/
noncomputable def quotientStrongHom {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H) :
    𝒢.StrongHom (𝒢.quotientGroupoid hH) :=
  ⟨𝒢.quotientMk hH.toIsWideClosed,
    isStrongHom_iff_mul?_eq.mpr fun g l ↦ 𝒢.quotientGroupoid_mul?_mk hH g l⟩

@[simp, grind =] lemma quotientStrongHom_apply {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H)
    (g : G) : 𝒢.quotientStrongHom hH g = 𝒢.quotientMk hH.toIsWideClosed g := rfl

lemma quotientStrongHom_surjective {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H) :
    Function.Surjective (𝒢.quotientStrongHom hH) := 𝒢.quotientMk_surjective hH.toIsWideClosed

/-- The kernel of `quotientStrongHom hH` is `H`. -/
@[simp, grind =] theorem ker_quotientStrongHom {H : Set G} (hH : 𝒢.IsStrictlyNormalClosed H) :
    𝒢.ker (𝒢.quotientGroupoid hH) (𝒢.quotientStrongHom hH) = H := by ext g; simp
end Quotient

/-! ### Correspondence and Strong Isomorphism Theorems -/

section IsomorphismTheorems
variable {G₁ : Type u} {G₂ : Type v} {𝒢₁ : PartialGroupoid G₁} {𝒢₂ : PartialGroupoid G₂}

/-- For a strong homomorphism `φ`, `φ g = φ l` iff `g ~_{ker φ} l`. -/
theorem eq_iff_leftCosetRel_ker {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) {g l : G₁} :
    φ g = φ l ↔ 𝒢₁.leftCosetRel (𝒢₁.ker 𝒢₂ φ) g l := by
  constructor
  · intro heq
    have hc : 𝒢₁.Comp (𝒢₁.inv l) g := hφ.2 (by
      rw [hφ.1.map_inv, heq]; exact 𝒢₂.comp_inv_self (φ l))
    obtain ⟨h, hh⟩ := 𝒢₁.comp_iff_exists_mul?_eq_some.mp hc
    refine ⟨h, ?_, hh⟩
    have hm := hφ.1 hc; rw [hh, Option.map_some, hφ.1.map_inv, heq, 𝒢₂.mul?_inv_self (φ l)] at hm
    rw [mem_ker_iff, Option.some.inj hm.symm]; exact 𝒢₂.isIdentity_dom (φ l)
  · intro hrel
    rcases 𝒢₁.leftCosetRel_iff_exists_mul?.mp hrel with ⟨h, hh, hm⟩
    have hc := 𝒢₁.comp_of_mul?_eq hm; have hmap := hφ.1 hc; rw [hm, Option.map_some] at hmap
    exact Option.some.inj (hmap.symm.trans (hh.2 (φ l) (hφ.1.comp_map hc)))

/-- For a strong homomorphism `φ` and any `H : Set G₁`, `(ker φ) * H = φ⁻¹(φ(H))`. -/
theorem setMul_ker_eq_preimage_image {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) (H : Set G₁) :
    𝒢₁.setMul (𝒢₁.ker 𝒢₂ φ) H = φ ⁻¹' (φ '' H) := by
  ext g; constructor
  · rintro ⟨k, hk, h, hh, hm⟩
    have hc := 𝒢₁.comp_of_mul?_eq hm; have hmap := hφ.1 hc; rw [hm, Option.map_some] at hmap
    exact ⟨h, hh, Option.some.inj ((hk.1 (φ h) (hφ.1.comp_map hc)).symm.trans hmap)⟩
  · rintro ⟨h, hh, heq⟩
    rcases 𝒢₁.leftCosetRel_iff_exists_mul?.mp ((eq_iff_leftCosetRel_ker hφ).mp heq.symm)
      with ⟨k, hk, hm⟩
    have hgk : g ∈ 𝒢₁.setMul H (𝒢₁.ker 𝒢₂ φ) := ⟨h, hh, k, hk, hm⟩
    rwa [𝒢₁.setMul_comm_of_isStrictlyNormalClosed (ker_isStrictlyNormalClosed_of_isStrongHom hφ)]
      at hgk

/-- For a strong homomorphism `φ` and any `H : Set G₁`, `H * (ker φ) = φ⁻¹(φ(H))`. -/
theorem setMul_right_ker_eq_preimage_image {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) (H : Set G₁) :
    𝒢₁.setMul H (𝒢₁.ker 𝒢₂ φ) = φ ⁻¹' (φ '' H) := by
  rw [𝒢₁.setMul_comm_of_isStrictlyNormalClosed (ker_isStrictlyNormalClosed_of_isStrongHom hφ),
    setMul_ker_eq_preimage_image hφ H]

lemma preimage_image_eq_of_ker_subset {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) {H : Set G₁}
    (hH : 𝒢₁.IsSubgroupoidClosed H) (hker : 𝒢₁.ker 𝒢₂ φ ⊆ H) : φ ⁻¹' (φ '' H) = H := by
  rw [← setMul_ker_eq_preimage_image hφ H]
  exact Set.Subset.antisymm ((𝒢₁.setMul_subset_setMul hker subset_rfl).trans
    (𝒢₁.setMul_self_of_isSubgroupoidClosed hH).subset)
    (𝒢₁.subset_setMul_right_of_identities_subset (identities_subset_ker hφ.1))

lemma image_subset_image_iff_of_ker_subset {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ)
    {H₁ H₂ : Set G₁} (h1 : 𝒢₁.IsSubgroupoidClosed H₁) (hk1 : 𝒢₁.ker 𝒢₂ φ ⊆ H₁)
    (h2 : 𝒢₁.IsSubgroupoidClosed H₂) (hk2 : 𝒢₁.ker 𝒢₂ φ ⊆ H₂) :
    φ '' H₁ ⊆ φ '' H₂ ↔ H₁ ⊆ H₂ :=
  ⟨fun h ↦ by
    have hp := Set.preimage_mono (f := φ) h
    rwa [preimage_image_eq_of_ker_subset hφ h1 hk1,
      preimage_image_eq_of_ker_subset hφ h2 hk2] at hp, fun h ↦ Set.image_mono h⟩

/-- A strong homomorphism is injective iff its kernel equals `𝒢₁.identities`. -/
theorem injective_iff_ker_eq_identities {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) :
    Function.Injective φ ↔ 𝒢₁.ker 𝒢₂ φ = 𝒢₁.identities :=
  ⟨fun hinj ↦ Set.Subset.antisymm (fun g hg ↦ by
      have heq : φ (𝒢₁.dom g) = φ g := by rw [hφ.1.map_dom, 𝒢₂.dom_eq_of_isIdentity hg]
      exact hinj heq ▸ 𝒢₁.dom_mem_identities g) (identities_subset_ker hφ.1),
   fun hker g l heq ↦ by
    rcases 𝒢₁.leftCosetRel_iff_exists_mul?.mp ((eq_iff_leftCosetRel_ker hφ).mp heq) with ⟨_, hk, hm⟩
    rw [hker] at hk; exact Option.some.inj (hm.symm.trans (hk.2 l (𝒢₁.comp_of_mul?_eq hm)))⟩

/-- Correspondence `OrderIso` between subgroupoid-closed subsets containing `ker φ` and wide
subgroupoid-closed subsets of `Set.range φ`. -/
def correspondenceOrderIso {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) :
    {H : Set G₁ // 𝒢₁.IsSubgroupoidClosed H ∧ 𝒢₁.ker 𝒢₂ φ ⊆ H} ≃o
      {H' : Set G₂ // 𝒢₂.IsSubgroupoidClosed H' ∧ H' ⊆ Set.range φ ∧
        𝒢₂.identities ∩ Set.range φ ⊆ H'} where
  toFun H := ⟨φ '' H.1, image_isSubgroupoidClosed_of_isStrongHom hφ H.2.1,
    Set.image_subset_range _ _, by rintro e ⟨he, g, rfl⟩; exact ⟨g, H.2.2 he, rfl⟩⟩
  invFun H' := ⟨φ ⁻¹' H'.1, preimage_isSubgroupoidClosed hφ.1 H'.2.1,
    fun g hg ↦ H'.2.2.2 ⟨hg, g, rfl⟩⟩
  left_inv H := Subtype.ext (preimage_image_eq_of_ker_subset hφ H.2.1 H.2.2)
  right_inv H' := Subtype.ext (Set.image_preimage_eq_iff.mpr H'.2.2.1)
  map_rel_iff' {H₁ H₂} := image_subset_image_iff_of_ker_subset hφ H₁.2.1 H₁.2.2 H₂.2.1 H₂.2.2

@[simp, grind =] lemma correspondenceOrderIso_apply {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ)
    (H : {H : Set G₁ // 𝒢₁.IsSubgroupoidClosed H ∧ 𝒢₁.ker 𝒢₂ φ ⊆ H}) :
    (correspondenceOrderIso hφ H).1 = φ '' H.1 := rfl

@[simp, grind =] lemma correspondenceOrderIso_symm_apply {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ)
    (H' : {H' : Set G₂ // 𝒢₂.IsSubgroupoidClosed H' ∧ H' ⊆ Set.range φ ∧
      𝒢₂.identities ∩ Set.range φ ⊆ H'}) :
    ((correspondenceOrderIso hφ).symm H').1 = φ ⁻¹' H'.1 := rfl

/-- Normality is preserved and reflected across the correspondence of a strong homomorphism. -/
theorem correspondence_isNormalClosed_iff {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) {H : Set G₁}
    (hH : 𝒢₁.IsSubgroupoidClosed H) (hker : 𝒢₁.ker 𝒢₂ φ ⊆ H) :
    𝒢₁.IsNormalClosed H ↔ 𝒢₂.IsNormalIn (φ '' H) (Set.range φ) := by
  rw [𝒢₂.isNormalIn_iff]; constructor
  · intro hN
    refine ⟨Set.image_subset_range _ _, range_isSubgroupoidClosed_of_isStrongHom hφ,
      image_isSubgroupoidClosed_of_isStrongHom hφ hH,
      fun _ ⟨⟨g, hg⟩, he⟩ ↦ ⟨g, hker (by rw [mem_ker_iff, hg]; exact he), hg⟩,
      fun _ ⟨_, hg₁⟩ _ ⟨_, hu, hi, _, h1, h2⟩ ↦ conj_image_mem hφ hN hg₁ hu hi h1 h2⟩
  · rintro ⟨_, _, _, _, hconj⟩
    refine 𝒢₁.isNormalClosed_iff_conj.mpr
      ⟨⟨hH, (identities_subset_ker hφ.1).trans hker⟩, fun g h hg x hhH hi h1 h2 ↦ ?_⟩
    have h1' : 𝒢₂.mul? (φ h) (φ g) = some (φ hg) := by
      have hm := hφ.1 (𝒢₁.comp_of_mul?_eq h1); rwa [h1, Option.map_some] at hm
    have h2' : 𝒢₂.mul? (𝒢₂.inv (φ g)) (φ hg) = some (φ x) := by
      have hm := hφ.1 (𝒢₁.comp_of_mul?_eq h2); rwa [h2, Option.map_some, hφ.1.map_inv] at hm
    have hxpre : x ∈ φ ⁻¹' (φ '' H) := hconj (φ g) ⟨g, rfl⟩ ⟨φ h, ⟨h, hhH, rfl⟩,
      ⟨by rw [← hφ.1.map_dom, hi.1, hφ.1.map_ran], by rw [← hφ.1.map_ran, hi.2, hφ.1.map_ran]⟩,
      φ hg, h1', h2'⟩
    rwa [preimage_image_eq_of_ker_subset hφ hH hker] at hxpre

/-- Strict normality is preserved and reflected across the correspondence of a strong hom. -/
theorem correspondence_isStrictlyNormalClosed_iff {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ)
    {H : Set G₁} (hH : 𝒢₁.IsSubgroupoidClosed H) (hker : 𝒢₁.ker 𝒢₂ φ ⊆ H) :
    𝒢₁.IsStrictlyNormalClosed H ↔ 𝒢₂.IsStrictlyNormalIn (φ '' H) (Set.range φ) :=
  and_congr (correspondence_isNormalClosed_iff hφ hH hker)
    ⟨by rintro hiso _ ⟨h, hh, rfl⟩
        rw [mem_isotropyBundle_iff, ← hφ.1.map_dom, ← hφ.1.map_ran, hiso hh],
     fun hiso g hg ↦ ((isStrongHom_iff_injOn_identities hφ.1).mp hφ) (𝒢₁.dom_mem_identities g)
      (𝒢₁.ran_mem_identities g) (by rw [hφ.1.map_dom, hφ.1.map_ran, hiso ⟨g, hg, rfl⟩])⟩

/-- Correspondence `OrderIso` for normal-closed subgroupoids containing `ker φ`. -/
def normalCorrespondenceOrderIso {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) :
    {H : Set G₁ // 𝒢₁.IsNormalClosed H ∧ 𝒢₁.ker 𝒢₂ φ ⊆ H} ≃o
      {H' : Set G₂ // 𝒢₂.IsNormalIn H' (Set.range φ)} where
  toFun H := ⟨φ '' H.1, (correspondence_isNormalClosed_iff hφ H.2.1.1 H.2.2).mp H.2.1⟩
  invFun H' :=
    let hinf := 𝒢₂.isNormalIn_iff.mp H'.2
    let hcl := preimage_isSubgroupoidClosed hφ.1 hinf.2.2.1
    let hker : 𝒢₁.ker 𝒢₂ φ ⊆ φ ⁻¹' H'.1 := fun g hg ↦ hinf.2.2.2.1 ⟨⟨g, rfl⟩, hg⟩
    ⟨φ ⁻¹' H'.1, (correspondence_isNormalClosed_iff hφ hcl hker).mpr
      ((Set.image_preimage_eq_iff.mpr hinf.1).symm ▸ H'.2), hker⟩
  left_inv H := Subtype.ext (preimage_image_eq_of_ker_subset hφ H.2.1.1 H.2.2)
  right_inv H' := Subtype.ext (Set.image_preimage_eq_iff.mpr H'.2.1)
  map_rel_iff' {H₁ H₂} :=
    image_subset_image_iff_of_ker_subset hφ H₁.2.1.1 H₁.2.2 H₂.2.1.1 H₂.2.2

/-- Correspondence `OrderIso` for strictly normal-closed subgroupoids containing `ker φ`. -/
def strictlyNormalCorrespondenceOrderIso {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) :
    {H : Set G₁ // 𝒢₁.IsStrictlyNormalClosed H ∧ 𝒢₁.ker 𝒢₂ φ ⊆ H} ≃o
      {H' : Set G₂ // 𝒢₂.IsStrictlyNormalIn H' (Set.range φ)} where
  toFun H := ⟨φ '' H.1, (correspondence_isStrictlyNormalClosed_iff hφ H.2.1.1.1 H.2.2).mp H.2.1⟩
  invFun H' :=
    let hinf := 𝒢₂.isNormalIn_iff.mp H'.2.1
    let hcl := preimage_isSubgroupoidClosed hφ.1 hinf.2.2.1
    let hker : 𝒢₁.ker 𝒢₂ φ ⊆ φ ⁻¹' H'.1 := fun g hg ↦ hinf.2.2.2.1 ⟨⟨g, rfl⟩, hg⟩
    ⟨φ ⁻¹' H'.1, (correspondence_isStrictlyNormalClosed_iff hφ hcl hker).mpr
      ((Set.image_preimage_eq_iff.mpr hinf.1).symm ▸ H'.2), hker⟩
  left_inv H := Subtype.ext (preimage_image_eq_of_ker_subset hφ H.2.1.1.1 H.2.2)
  right_inv H' := Subtype.ext (Set.image_preimage_eq_iff.mpr H'.2.1.1)
  map_rel_iff' {H₁ H₂} :=
    image_subset_image_iff_of_ker_subset hφ H₁.2.1.1.1 H₁.2.2 H₂.2.1.1.1 H₂.2.2

/-- Build a quotient isomorphism `𝒢₁ / H ≅ 𝒢₂` from a surjective strong homomorphism whose kernel
equals `H`. -/
noncomputable def isoOfQuotient {H : Set G₁} (hH : 𝒢₁.IsStrictlyNormalClosed H)
    {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) (hsurj : Function.Surjective φ)
    (hker : 𝒢₁.ker 𝒢₂ φ = H) : (𝒢₁.quotientGroupoid hH).Iso 𝒢₂ :=
  let s := 𝒢₁.leftCosetSetoid hH.toIsWideClosed
  let f : 𝒢₁.LeftCoset hH.toIsWideClosed → G₂ :=
    @Quotient.lift G₁ G₂ s φ (fun _ _ h ↦ (eq_iff_leftCosetRel_ker hφ).mpr (hker.symm ▸ h))
  have hbij : Function.Bijective f :=
    ⟨fun q₁ q₂ ↦ by
       induction q₁ using Quotient.ind with | _ g =>
       induction q₂ using Quotient.ind with | _ l =>
       intro heq; exact (𝒢₁.quotientMk_eq_iff hH.toIsWideClosed).mpr
         (hker ▸ (eq_iff_leftCosetRel_ker hφ).mp heq),
     fun y ↦ let ⟨g, hg⟩ := hsurj y; ⟨𝒢₁.quotientMk hH.toIsWideClosed g, hg⟩⟩
  have hhom : (𝒢₁.quotientGroupoid hH).IsHom 𝒢₂ f := fun q₁ q₂ ↦ by
    induction q₁ using Quotient.ind with | _ g =>
    induction q₂ using Quotient.ind with | _ l =>
    intro hc; have hgl : 𝒢₁.Comp g l := (𝒢₁.quotientGroupoid_comp_iff hH g l).mp hc
    change 𝒢₂.mul? (f (𝒢₁.quotientMk hH.toIsWideClosed g))
      (f (𝒢₁.quotientMk hH.toIsWideClosed l)) =
      ((𝒢₁.quotientGroupoid hH).mul? (𝒢₁.quotientMk hH.toIsWideClosed g)
        (𝒢₁.quotientMk hH.toIsWideClosed l)).map f
    rw [𝒢₁.quotientGroupoid_mul?_mk hH g l, Option.map_map]; exact hφ.1 hgl
  let e := Equiv.ofBijective f hbij
  ⟨e, hhom, isHom_equiv_symm e hhom⟩

@[simp, grind =] lemma isoOfQuotient_mk {H : Set G₁} (hH : 𝒢₁.IsStrictlyNormalClosed H)
    {φ : G₁ → G₂} (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) (hsurj : Function.Surjective φ)
    (hker : 𝒢₁.ker 𝒢₂ φ = H) (g : G₁) :
    isoOfQuotient hH hφ hsurj hker (𝒢₁.quotientMk hH.toIsWideClosed g) = φ g := rfl

/-- First Isomorphism Theorem (surjective form): `𝒢₁ / ker φ ≅ 𝒢₂` for surjective strong `φ`. -/
noncomputable def firstIso (φ : 𝒢₁.StrongHom 𝒢₂) (hsurj : Function.Surjective φ) :
    (𝒢₁.quotientGroupoid (ker_isStrictlyNormalClosed_of_isStrongHom φ.isStrongHom)).Iso 𝒢₂ :=
  isoOfQuotient (ker_isStrictlyNormalClosed_of_isStrongHom φ.isStrongHom) φ.isStrongHom hsurj rfl

@[simp, grind =] lemma firstIso_mk (φ : 𝒢₁.StrongHom 𝒢₂) (hsurj : Function.Surjective φ) (g : G₁) :
    firstIso φ hsurj
      (𝒢₁.quotientMk (ker_isStrictlyNormalClosed_of_isStrongHom φ.isStrongHom).toIsWideClosed g) =
      φ g := rfl

/-- Factorization `firstIso φ hsurj ∘ quotientStrongHom = φ`. -/
theorem firstIso_comp_quotientStrongHom (φ : 𝒢₁.StrongHom 𝒢₂) (hsurj : Function.Surjective φ) :
    (firstIso φ hsurj : _ → G₂) ∘
      𝒢₁.quotientStrongHom (ker_isStrictlyNormalClosed_of_isStrongHom φ.isStrongHom) = φ := rfl

/-- First Isomorphism Theorem (general form): `𝒢₁ / ker φ ≅ Im φ` for any strong `φ`. -/
noncomputable def firstIsoRange (φ : 𝒢₁.StrongHom 𝒢₂) :
    (𝒢₁.quotientGroupoid (ker_isStrictlyNormalClosed_of_isStrongHom φ.isStrongHom)).Iso
      (𝒢₂.induce (range_isSubgroupoidClosed_of_isStrongHom φ.isStrongHom)) :=
  let hr := range_isSubgroupoidClosed_of_isStrongHom φ.isStrongHom
  let ψ : G₁ → Set.range φ := fun g ↦ ⟨φ g, g, rfl⟩
  have hψ : 𝒢₁.IsStrongHom (𝒢₂.induce hr) ψ := isStrongHom_iff_mul?_eq.mpr fun g l ↦ by
    have hm := (isStrongHom_iff_mul?_eq.mp φ.isStrongHom) g l
    cases h : 𝒢₁.mul? g l with
    | none => rw [h, Option.map_none] at hm; rw [Option.map_none, 𝒢₂.induce_mul?_eq_none hr hm]
    | some _ => rw [h, Option.map_some] at hm; rw [Option.map_some, 𝒢₂.induce_mul?_eq hr hm]
  isoOfQuotient (ker_isStrictlyNormalClosed_of_isStrongHom φ.isStrongHom) hψ
    (fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩) (by ext g; simp [ψ])

@[simp, grind =] lemma firstIsoRange_mk_val (φ : 𝒢₁.StrongHom 𝒢₂) (g : G₁) :
    (firstIsoRange φ (𝒢₁.quotientMk
        (ker_isStrictlyNormalClosed_of_isStrongHom φ.isStrongHom).toIsWideClosed g)).1 =
      φ g := rfl

/-- Canonical isomorphism `𝒢 / 𝒢.identities ≅ 𝒢`. -/
noncomputable def quotientIdentitiesIso {G : Type u} (𝒢 : PartialGroupoid G) :
    (𝒢.quotientGroupoid 𝒢.identities_isStrictlyNormalClosed).Iso 𝒢 :=
  isoOfQuotient 𝒢.identities_isStrictlyNormalClosed (isStrongHom_id 𝒢) Function.surjective_id rfl

@[simp, grind =] lemma quotientIdentitiesIso_mk {G : Type u} (𝒢 : PartialGroupoid G) (g : G) :
    𝒢.quotientIdentitiesIso (𝒢.quotientMk 𝒢.identities_isStrictlyNormalClosed.toIsWideClosed g) =
      g := rfl

/-- Characterization of `N ⊆ MN`: for subgroupoid-closed `M` and strictly normal-closed `N`,
`N ⊆ MN ↔ 𝒢.identities ⊆ M`. -/
theorem subset_setMul_iff_identities_subset {G : Type u} (𝒢 : PartialGroupoid G) {M N : Set G}
    (hM : 𝒢.IsSubgroupoidClosed M) (hN : 𝒢.IsStrictlyNormalClosed N) :
    N ⊆ 𝒢.setMul M N ↔ 𝒢.identities ⊆ M := by
  refine ⟨fun hsub e he ↦ ?_, fun hwide ↦ 𝒢.subset_setMul_right_of_identities_subset hwide⟩
  obtain ⟨m, hmM, n, hnN, hmn⟩ := hsub (hN.toIsWideClosed.2 he)
  have hc := 𝒢.comp_of_mul?_eq hmn
  have hd : 𝒢.dom n = e := by
    have := 𝒢.dom_mul hc; rw [𝒢.mul_eq_of_mul?_eq_some hmn hc] at this
    exact this.symm.trans (𝒢.dom_eq_of_isIdentity he)
  exact ((𝒢.comp_iff_dom_eq_ran.mp hc).trans ((hN.2 hnN).symm.trans hd)) ▸ hM.dom_mem hmM

/-- Second Isomorphism Theorem: for wide closed `M` and strictly normal-closed `N`,
`M / (M ∩ N) ≅ (MN) / N`. -/
noncomputable def secondIso {G : Type u} (𝒢 : PartialGroupoid G) {M N : Set G}
    (hM : 𝒢.IsWideClosed M) (hN : 𝒢.IsStrictlyNormalClosed N) :
    ((𝒢.induce hM.1).quotientGroupoid (𝒢.preimage_isStrictlyNormalClosed_induce hM.1 hN)).Iso
      ((𝒢.induce (𝒢.setMul_isSubgroupoidClosed_of_isStrictlyNormalClosed hM.1 hN)).quotientGroupoid
        (𝒢.preimage_isStrictlyNormalClosed_induce
          (𝒢.setMul_isSubgroupoidClosed_of_isStrictlyNormalClosed hM.1 hN) hN)) :=
  let hMN := 𝒢.setMul_isSubgroupoidClosed_of_isStrictlyNormalClosed hM.1 hN
  let hN_M := 𝒢.preimage_isStrictlyNormalClosed_induce hM.1 hN
  let hN_MN := 𝒢.preimage_isStrictlyNormalClosed_induce hMN hN
  let incl : M → 𝒢.setMul M N :=
    fun m ↦ ⟨m.1, 𝒢.subset_setMul_of_identities_subset hN.toIsWideClosed.2 m.2⟩
  have hincl : (𝒢.induce hM.1).IsStrongHom (𝒢.induce hMN) incl :=
    isStrongHom_iff_mul?_eq.mpr fun a b ↦ by
      cases h : 𝒢.mul? a.1 b.1 with
      | none => rw [𝒢.induce_mul?_eq_none hM.1 h, Option.map_none, 𝒢.induce_mul?_eq_none hMN h]
      | some _ => rw [𝒢.induce_mul?_eq hM.1 h, Option.map_some, 𝒢.induce_mul?_eq hMN h]
  let ψ := (𝒢.induce hMN).quotientStrongHom hN_MN ∘ incl
  have hψ := ((𝒢.induce hMN).quotientStrongHom hN_MN).isStrongHom.comp hincl
  have hsurj : Function.Surjective ψ := fun q ↦ by
    induction q using Quotient.ind with | _ x =>
    rcases x with ⟨x, m, hmM, n, hnN, hmn⟩
    refine ⟨⟨m, hmM⟩, ((𝒢.induce hMN).quotientMk_eq_iff hN_MN.toIsWideClosed).mpr ?_⟩
    have hnMN : n ∈ 𝒢.setMul M N := 𝒢.subset_setMul_right_of_identities_subset hM.2 hnN
    exact ((𝒢.induce hMN).equivalence_leftCosetRel hN_MN.toIsWideClosed).symm
      (((𝒢.induce hMN).leftCosetRel_iff_exists_mul?).mpr
        ⟨⟨n, hnMN⟩, hnN, 𝒢.induce_mul?_eq hMN hmn⟩)
  isoOfQuotient hN_M hψ hsurj (by ext m; simp [incl])

@[simp, grind =] lemma secondIso_mk {G : Type u} (𝒢 : PartialGroupoid G) {M N : Set G}
    (hM : 𝒢.IsWideClosed M) (hN : 𝒢.IsStrictlyNormalClosed N) (m : M) :
    𝒢.secondIso hM hN ((𝒢.induce hM.1).quotientMk
        (𝒢.preimage_isStrictlyNormalClosed_induce hM.1 hN).toIsWideClosed m) =
      (𝒢.induce (𝒢.setMul_isSubgroupoidClosed_of_isStrictlyNormalClosed hM.1 hN)).quotientMk
        (𝒢.preimage_isStrictlyNormalClosed_induce
          (𝒢.setMul_isSubgroupoidClosed_of_isStrictlyNormalClosed hM.1 hN) hN).toIsWideClosed
        ⟨m.1, 𝒢.subset_setMul_of_identities_subset hN.toIsWideClosed.2 m.2⟩ := rfl

/-- Image of a subgroupoid-closed `H` in `𝒢 / K` is subgroupoid-closed. -/
theorem quotientImage_isSubgroupoidClosed {G : Type u} (𝒢 : PartialGroupoid G) {K H : Set G}
    (hK : 𝒢.IsStrictlyNormalClosed K) (hH : 𝒢.IsSubgroupoidClosed H) :
    (𝒢.quotientGroupoid hK).IsSubgroupoidClosed (𝒢.quotientStrongHom hK '' H) :=
  image_isSubgroupoidClosed_of_isStrongHom (𝒢.quotientStrongHom hK).isStrongHom hH

/-- Image of a normal-closed `H` in `𝒢 / K` is normal-closed. -/
theorem quotientImage_isNormalClosed {G : Type u} (𝒢 : PartialGroupoid G) {K H : Set G}
    (hK : 𝒢.IsStrictlyNormalClosed K) (hH : 𝒢.IsNormalClosed H) :
    (𝒢.quotientGroupoid hK).IsNormalClosed (𝒢.quotientStrongHom hK '' H) :=
  image_isNormalClosed_of_isStrongHom (𝒢.quotientStrongHom hK).isStrongHom
    (𝒢.quotientStrongHom_surjective hK) hH

/-- Image of a strictly normal-closed `H` in `𝒢 / K` is strictly normal-closed. -/
theorem quotientImage_isStrictlyNormalClosed {G : Type u} (𝒢 : PartialGroupoid G) {K H : Set G}
    (hK : 𝒢.IsStrictlyNormalClosed K) (hH : 𝒢.IsStrictlyNormalClosed H) :
    (𝒢.quotientGroupoid hK).IsStrictlyNormalClosed (𝒢.quotientStrongHom hK '' H) :=
  image_isStrictlyNormalClosed_of_isStrongHom (𝒢.quotientStrongHom hK).isStrongHom
    (𝒢.quotientStrongHom_surjective hK) hH

/-- Third Isomorphism Theorem: for strictly normal-closed `K ⊆ H`, `(𝒢 / K) / (H / K) ≅ 𝒢 / H`. -/
noncomputable def thirdIso {G : Type u} (𝒢 : PartialGroupoid G) {K H : Set G}
    (hK : 𝒢.IsStrictlyNormalClosed K) (hH : 𝒢.IsStrictlyNormalClosed H) (hKH : K ⊆ H) :
    ((𝒢.quotientGroupoid hK).quotientGroupoid
      (𝒢.quotientImage_isStrictlyNormalClosed hK hH)).Iso (𝒢.quotientGroupoid hH) :=
  let s := 𝒢.leftCosetSetoid hK.toIsWideClosed
  let ψ : 𝒢.LeftCoset hK.toIsWideClosed → 𝒢.LeftCoset hH.toIsWideClosed :=
    @Quotient.lift G _ s (𝒢.quotientMk hH.toIsWideClosed)
      (fun _ _ ⟨k, hk, hm⟩ ↦ (𝒢.quotientMk_eq_iff hH.toIsWideClosed).mpr ⟨k, hKH hk, hm⟩)
  have hψ : (𝒢.quotientGroupoid hK).IsStrongHom (𝒢.quotientGroupoid hH) ψ :=
    isStrongHom_iff_mul?_eq.mpr fun q₁ q₂ ↦ by
      induction q₁ using Quotient.ind with | _ g =>
      induction q₂ using Quotient.ind with | _ l =>
      change (𝒢.quotientGroupoid hH).mul? (ψ (𝒢.quotientMk hK.toIsWideClosed g))
          (ψ (𝒢.quotientMk hK.toIsWideClosed l)) =
        ((𝒢.quotientGroupoid hK).mul? (𝒢.quotientMk hK.toIsWideClosed g)
          (𝒢.quotientMk hK.toIsWideClosed l)).map ψ
      rw [𝒢.quotientGroupoid_mul?_mk hK g l, Option.map_map]
      change (𝒢.quotientGroupoid hH).mul? (𝒢.quotientMk hH.toIsWideClosed g)
        (𝒢.quotientMk hH.toIsWideClosed l) = _
      rw [𝒢.quotientGroupoid_mul?_mk hH g l]; rfl
  have hsurj : Function.Surjective ψ := fun q ↦ by
    induction q using Quotient.ind with | _ g => exact ⟨𝒢.quotientMk hK.toIsWideClosed g, rfl⟩
  have hker : (𝒢.quotientGroupoid hK).ker (𝒢.quotientGroupoid hH) ψ =
      𝒢.quotientStrongHom hK '' H := by
    ext q; induction q using Quotient.ind with | _ g =>
    change (𝒢.quotientGroupoid hH).IsIdentity (𝒢.quotientMk hH.toIsWideClosed g) ↔ _
    rw [quotientGroupoid_isIdentity_mk_iff]
    refine ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨h, hhH, heq⟩ ↦ ?_⟩
    rcases 𝒢.leftCosetRel_iff_exists_mul?.mp ((𝒢.quotientMk_eq_iff hK.toIsWideClosed).mp heq.symm)
      with ⟨k, hkK, hm⟩
    exact hH.1.1.mul?_mem hhH (hKH hkK) hm
  isoOfQuotient (𝒢.quotientImage_isStrictlyNormalClosed hK hH) hψ hsurj hker

@[simp, grind =] lemma thirdIso_mk {G : Type u} (𝒢 : PartialGroupoid G) {K H : Set G}
    (hK : 𝒢.IsStrictlyNormalClosed K) (hH : 𝒢.IsStrictlyNormalClosed H) (hKH : K ⊆ H) (g : G) :
    𝒢.thirdIso hK hH hKH ((𝒢.quotientGroupoid hK).quotientMk
        (𝒢.quotientImage_isStrictlyNormalClosed hK hH).toIsWideClosed
        (𝒢.quotientMk hK.toIsWideClosed g)) =
      𝒢.quotientMk hH.toIsWideClosed g := rfl

/-- Direct product quotient isomorphism: `(𝒢₁ × 𝒢₂) / (H ×ˢ K) ≅ (𝒢₁ / H) × (𝒢₂ / K)`. -/
noncomputable def prodQuotientIso {H : Set G₁} {K : Set G₂}
    (hH : 𝒢₁.IsStrictlyNormalClosed H) (hK : 𝒢₂.IsStrictlyNormalClosed K) :
    ((𝒢₁.prod 𝒢₂).quotientGroupoid (prod_isStrictlyNormalClosed hH hK)).Iso
      ((𝒢₁.quotientGroupoid hH).prod (𝒢₂.quotientGroupoid hK)) :=
  let ψ : G₁ × G₂ → 𝒢₁.LeftCoset hH.toIsWideClosed × 𝒢₂.LeftCoset hK.toIsWideClosed :=
    fun p ↦ (𝒢₁.quotientMk hH.toIsWideClosed p.1, 𝒢₂.quotientMk hK.toIsWideClosed p.2)
  have hψ : (𝒢₁.prod 𝒢₂).IsStrongHom ((𝒢₁.quotientGroupoid hH).prod (𝒢₂.quotientGroupoid hK)) ψ :=
    isStrongHom_iff_mul?_eq.mpr fun p q ↦ by
      rw [prod_mul?, prod_mul?, quotientGroupoid_mul?_mk, quotientGroupoid_mul?_mk]
      cases 𝒢₁.mul? p.1 q.1 <;> cases 𝒢₂.mul? p.2 q.2 <;> simp [ψ]
  have hsurj : Function.Surjective ψ := fun ⟨q₁, q₂⟩ ↦
    let ⟨g₁, hg₁⟩ := 𝒢₁.quotientMk_surjective hH.toIsWideClosed q₁
    let ⟨g₂, hg₂⟩ := 𝒢₂.quotientMk_surjective hK.toIsWideClosed q₂
    ⟨(g₁, g₂), Prod.ext hg₁ hg₂⟩
  isoOfQuotient (prod_isStrictlyNormalClosed hH hK) hψ hsurj (by ext ⟨g₁, g₂⟩; simp [ψ])

@[simp, grind =] lemma prodQuotientIso_mk {H : Set G₁} {K : Set G₂}
    (hH : 𝒢₁.IsStrictlyNormalClosed H) (hK : 𝒢₂.IsStrictlyNormalClosed K) (g₁ : G₁) (g₂ : G₂) :
    prodQuotientIso hH hK ((𝒢₁.prod 𝒢₂).quotientMk
        (prod_isStrictlyNormalClosed hH hK).toIsWideClosed (g₁, g₂)) =
      (𝒢₁.quotientMk hH.toIsWideClosed g₁, 𝒢₂.quotientMk hK.toIsWideClosed g₂) := rfl
end IsomorphismTheorems

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses
/-- On `pair Bool`, `Set.univ` is a normal subgroupoid. -/
theorem isNormalSubgroupoid_univ_pair_bool : (pair Bool).IsNormalSubgroupoid Set.univ :=
  ⟨⟨(false, false), trivial⟩, (pair Bool).univ_isNormalClosed⟩

/-- On `pair Bool`, `Set.univ` is NOT strictly normal since `(false, true) ∉ isotropyBundle`. -/
theorem not_isStrictlyNormalSubgroupoid_univ_pair_bool :
    ¬ (pair Bool).IsStrictlyNormalSubgroupoid Set.univ := fun h ↦ by
  have := h.2.2 (show (false, true) ∈ (Set.univ : Set (Bool × Bool)) from trivial); simp at this

/-- On `pair Bool`, the isotropy bundle coincides with the identities. -/
theorem isotropyBundle_pair_bool_eq_identities :
    (pair Bool).isotropyBundle = (pair Bool).identities := by ext ⟨a, b⟩; simp

/-- On `pair Bool`, the isotropy bundle is a strictly normal subgroupoid. -/
theorem isStrictlyNormalSubgroupoid_isotropyBundle_pair_bool :
    (pair Bool).IsStrictlyNormalSubgroupoid (pair Bool).isotropyBundle :=
  ⟨⟨(false, false), by simp⟩, (pair Bool).isotropyBundle_isStrictlyNormalClosed⟩

/-- Non-strictly-normal failure of quotient composability on `pair Bool` with `H = Set.univ`. -/
theorem exists_not_comp_invariant_leftCosetRel_univ_pair_bool :
    ∃ g₁ g₂ l₁ l₂ : Bool × Bool,
      (pair Bool).leftCosetRel Set.univ g₁ g₂ ∧ (pair Bool).leftCosetRel Set.univ l₁ l₂ ∧
      (pair Bool).Comp g₁ l₁ ∧ ¬ (pair Bool).Comp g₂ l₂ :=
  ⟨(true, true), (false, true), (true, true), (true, true),
    ⟨(true, false), trivial, by simp [pair_mul?_of_eq]⟩,
    ⟨(true, true), trivial, by simp [pair_mul?_of_eq]⟩, by simp, by simp⟩

/-- A singleton identity in `pair Bool` is a subgroupoid that is not wide (hence not normal). -/
theorem isSubgroupoid_singleton_not_wide_pair_bool :
    (pair Bool).IsSubgroupoid {(false, false)} ∧
      ¬ (pair Bool).IsNormalSubgroupoid {(false, false)} := by
  refine ⟨⟨⟨(false, false), rfl⟩, (pair Bool).isSubgroupoidClosed_iff_mul?.mpr
    ⟨fun _ h ↦ by subst h; simp, fun _ _ _ h1 h2 hm ↦ by
      subst h1; subst h2; simp at hm; exact hm.symm⟩⟩, fun h ↦ ?_⟩
  have hmem : (true, true) ∈ ({(false, false)} : Set (Bool × Bool)) :=
    h.2.toIsWideClosed.2 (by simp)
  simp at hmem
end Witnesses

end PartialGroupoid
end CategoryTheory
