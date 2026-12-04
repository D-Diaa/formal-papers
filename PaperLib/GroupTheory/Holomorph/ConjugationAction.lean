module

public import PaperLib.CategoryTheory.Equivalence.OuterAut
public import PaperLib.GroupTheory.Holomorph.RegularSubgroup

/-!
# Conjugation Action of the Holomorph on Translations

This module develops the canonical conjugation homomorphism
$\alpha_G : \mathrm{Hol}(G) \to \mathrm{Aut}(G)$ induced by conjugating the normal translation
subgroup $G_0 = \{(g, 1) \mid g \in G\} \trianglelefteq \mathrm{Hol}(G)$, together with
kernel-intersection criteria for subgroups of $\mathrm{Hol}(G)$.

## Main declarations

* `Holomorph.conjMulAut`: canonical homomorphism `Holomorph G →* MulAut G` sending `(g, α)` to
  `MulAut.conj g * α`.
* `Holomorph.conjMulAut_def`, `Holomorph.conjMulAut_apply`, `Holomorph.conjMulAut_inl`,
  `Holomorph.conjMulAut_inr`, `Holomorph.inl_conjMulAut`: evaluation and conjugation formulas.
* `Holomorph.map_conjMulAut_translationSubgroup`, `Holomorph.map_conjMulAut_autSubgroup`,
  `Holomorph.conjMulAut_surjective`: images of the translation and automorphism subgroups.
* `Holomorph.ker_conjMulAut`, `Holomorph.ker_conjMulAut_eq_range_rightRegHom`: identification of
  `ker (conjMulAut G)` with `C_{Hol(G)}(G_0)` and the opposing right-regular subgroup.
* `Holomorph.map_ker_rightHom_domRestrict`, `Holomorph.map_ker_conjMulAut_domRestrict`,
  `Holomorph.map_ker_rightHom_inf_ker_conjMulAut`,
  `Holomorph.disjoint_ker_rightHom_ker_conjMulAut_of_center_eq_bot`: intersection of the kernels
  of `rightHom|_H` and `conjMulAut|_H` equals `H ∩ Z(G)_0` (hence `⊥` when `Z(G) = ⊥`).
-/

public section

namespace Holomorph

section ConjMulAut

variable (G : Type*) [Group G]

/-- Group homomorphism `Holomorph G →* MulAut G` induced by conjugation of `Holomorph G` on its
normal translation subgroup `translationSubgroup G`, sending `(g, α)` to `MulAut.conj g * α`. -/
def conjMulAut : Holomorph G →* MulAut G where
  toFun z := MulAut.conj z.left * z.right
  map_one' := by simp
  map_mul' z w := by
    ext x
    simp [SemidirectProduct.mul_right, MulAut.conj_apply, mul_assoc]

/-- Definitional expansion of `Holomorph.conjMulAut`. -/
theorem conjMulAut_def :
    ⇑(conjMulAut G) = fun z : Holomorph G ↦ MulAut.conj z.left * z.right := by
  rfl

variable {G}

@[simp, grind =]
theorem conjMulAut_apply (z : Holomorph G) :
    conjMulAut G z = MulAut.conj z.left * z.right := by
  rfl

@[grind =]
theorem conjMulAut_inl (g : G) :
    conjMulAut G (SemidirectProduct.inl g) = MulAut.conj g := by
  ext x
  simp

@[grind =]
theorem conjMulAut_inr (α : MulAut G) :
    conjMulAut G (SemidirectProduct.inr α) = α := by
  ext x
  simp

@[grind =]
theorem inl_conjMulAut (z : Holomorph G) (g : G) :
    (SemidirectProduct.inl (conjMulAut G z g) : Holomorph G) =
      z * SemidirectProduct.inl g * z⁻¹ := by
  ext
  · simp [MulAut.conj_apply, mul_assoc]
  · simp

variable (G)

/-- Conjugation by `translationSubgroup G` maps onto `MulAut.innerAut G`. -/
theorem map_conjMulAut_translationSubgroup :
    (translationSubgroup G).map (conjMulAut G) = MulAut.innerAut G := by
  ext α
  simp only [Subgroup.mem_map, translationSubgroup_def, MonoidHom.mem_range,
    MulAut.mem_innerAut_iff]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, conjMulAut_inl g⟩
  · rintro ⟨g, rfl⟩
    exact ⟨SemidirectProduct.inl g, ⟨g, rfl⟩, conjMulAut_inl g⟩

/-- Conjugation by `autSubgroup G` maps onto `⊤ : Subgroup (MulAut G)`. -/
theorem map_conjMulAut_autSubgroup :
    (autSubgroup G).map (conjMulAut G) = ⊤ := by
  rw [eq_top_iff]
  intro α _
  exact ⟨SemidirectProduct.inr α, (mem_autSubgroup_iff _).mpr rfl, conjMulAut_inr α⟩

/-- `Holomorph.conjMulAut G` is surjective onto `MulAut G`. -/
theorem conjMulAut_surjective : Function.Surjective (conjMulAut G) := fun α ↦
  ⟨SemidirectProduct.inr α, conjMulAut_inr α⟩

/-- The kernel of `Holomorph.conjMulAut G` is the centralizer of `translationSubgroup G` in
`Holomorph G`. -/
theorem ker_conjMulAut :
    (conjMulAut G).ker = Subgroup.centralizer (translationSubgroup G : Set (Holomorph G)) := by
  ext z
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro hz t ht
    have hteq : (SemidirectProduct.inl t.left : Holomorph G) = t :=
      SemidirectProduct.ext rfl ((mem_translationSubgroup_iff t).mp ht).symm
    have hconj := inl_conjMulAut z t.left
    rw [hz, MulAut.one_apply, hteq] at hconj
    exact eq_mul_inv_iff_mul_eq.mp hconj
  · intro hcent
    ext g
    rw [conjMulAut_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.one_apply]
    have hcomm := hcent (SemidirectProduct.inl g) ((mem_translationSubgroup_iff _).mpr rfl)
    have hleft := congrArg SemidirectProduct.left hcomm
    simp only [mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      MulAut.one_apply] at hleft
    exact mul_inv_eq_iff_eq_mul.mpr hleft.symm

/-- The kernel of `Holomorph.conjMulAut G` coincides with `(rightRegHom G).range`. -/
theorem ker_conjMulAut_eq_range_rightRegHom :
    (conjMulAut G).ker = (rightRegHom G).range := by
  ext z
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hz
    refine ⟨z.left⁻¹, ?_⟩
    have hright : z.right = MulAut.conj z.left⁻¹ := by
      have h1 := eq_inv_of_mul_eq_one_right hz
      rwa [← map_inv] at h1
    exact SemidirectProduct.ext (by simp) (by simpa using hright.symm)
  · rintro ⟨g, rfl⟩
    ext x
    simp

variable {G}

/-- Mapping `(SemidirectProduct.rightHom.domRestrict H).ker` back into `Holomorph G` yields
`translationSubgroup G ⊓ H`. -/
theorem map_ker_rightHom_domRestrict (H : Subgroup (Holomorph G)) :
    (SemidirectProduct.rightHom.domRestrict H).ker.map H.subtype = translationSubgroup G ⊓ H := by
  ext z
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.domRestrict_apply,
    Subgroup.coe_subtype, Subtype.exists, Subgroup.mem_inf, mem_translationSubgroup_iff]
  exact ⟨fun ⟨_, hwH, hwR, hwz⟩ ↦ hwz ▸ ⟨hwR, hwH⟩,
    fun ⟨hzR, hzH⟩ ↦ ⟨z, hzH, hzR, rfl⟩⟩

/-- Mapping `((conjMulAut G).domRestrict H).ker` back into `Holomorph G` yields
`Subgroup.centralizer (translationSubgroup G : Set (Holomorph G)) ⊓ H`. -/
theorem map_ker_conjMulAut_domRestrict (H : Subgroup (Holomorph G)) :
    ((conjMulAut G).domRestrict H).ker.map H.subtype =
      Subgroup.centralizer (translationSubgroup G : Set (Holomorph G)) ⊓ H := by
  ext z
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.domRestrict_apply,
    Subgroup.coe_subtype, Subtype.exists, Subgroup.mem_inf, ← ker_conjMulAut G]
  exact ⟨fun ⟨_, hwH, hwK, hwz⟩ ↦ hwz ▸ ⟨hwK, hwH⟩,
    fun ⟨hzK, hzH⟩ ↦ ⟨z, hzH, hzK, rfl⟩⟩

/-- The intersection of the kernels of `rightHom.domRestrict H` and `(conjMulAut G).domRestrict H`
maps into `(Subgroup.center G).map SemidirectProduct.inl ⊓ H`. -/
theorem map_ker_rightHom_inf_ker_conjMulAut (H : Subgroup (Holomorph G)) :
    ((SemidirectProduct.rightHom.domRestrict H).ker ⊓
        ((conjMulAut G).domRestrict H).ker).map H.subtype =
      (Subgroup.center G).map SemidirectProduct.inl ⊓ H := by
  rw [Subgroup.map_inf _ _ H.subtype H.subtype_injective, map_ker_rightHom_domRestrict,
    map_ker_conjMulAut_domRestrict, ← ker_conjMulAut G, ker_conjMulAut_eq_range_rightRegHom]
  rw [inf_assoc, ← inf_assoc H (rightRegHom G).range H, inf_comm H (rightRegHom G).range,
    inf_assoc (rightRegHom G).range H H, inf_idem, ← inf_assoc,
    translationSubgroup_inf_range_rightRegHom]

/-- When `Subgroup.center G = ⊥`, the kernels of `rightHom.domRestrict H` and
`(conjMulAut G).domRestrict H` are disjoint for every subgroup `H ≤ Holomorph G`. -/
theorem disjoint_ker_rightHom_ker_conjMulAut_of_center_eq_bot
    (hZ : Subgroup.center G = ⊥) (H : Subgroup (Holomorph G)) :
    Disjoint (SemidirectProduct.rightHom.domRestrict H).ker ((conjMulAut G).domRestrict H).ker := by
  rw [disjoint_iff]
  apply Subgroup.map_injective H.subtype_injective
  rw [map_ker_rightHom_inf_ker_conjMulAut, hZ, Subgroup.map_bot, bot_inf_eq, Subgroup.map_bot]

end ConjMulAut

end Holomorph
