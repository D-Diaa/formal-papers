/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.AbstractPolytope.Automorphism
public import Mathlib.Order.LatticeIntervals

/-!
# Sections of Abstract Polytopes

This module formalizes sections (closed intervals `[F, G]`) of an abstract polytope following
McMullen and Schulte (*Abstract Regular Polytopes*, Ch. 2A–2B).

Every interval `[F, G]` with `F < G` in an abstract $n$-polytope is itself an abstract polytope
of rank `(rank P G - rank P F - 1).toNat` (while `[F, F]` is a subsingleton, corresponding to the
$(-1)$-polytope). Restriction of automorphisms fixing the endpoints `F` and `G` induces a group
homomorphism into `Aut (Set.Icc F G)` that is injective on the stabilizer of the complementary
flag subchain.

## Main definitions

- `PaperLib.AbstractPolytope.Aut.sectionOrderIso`, `PaperLib.AbstractPolytope.Aut.restrictIcc`,
  `PaperLib.AbstractPolytope.restrictIccHom`: order isomorphisms and restriction homomorphisms on
  sections.
- `PaperLib.AbstractPolytope.Flag.restrictIcc`, `PaperLib.AbstractPolytope.Flag.extendIcc`:
  restriction and extension of flags on closed intervals `Set.Icc F G`.

## Main results

- `PaperLib.AbstractPolytope.Icc_eq_Icc_iff_eq`: interval endpoints are uniquely determined by the
  interval.
- `PaperLib.AbstractPolytope.subsingleton_Icc_self`: `Set.Icc F F` is a subsingleton.
- `PaperLib.AbstractPolytope.Flag.restrictIcc_extendIcc`,
  `PaperLib.AbstractPolytope.Flag.extendIcc_restrictIcc`: mutual inverse bijection between
  `Flag (Set.Icc F G)` and flags of `P` containing `F` and `G`.
- `PaperLib.AbstractPolytope.isAbstractPolytope_Icc`, `PaperLib.AbstractPolytope.rank_Icc`,
  `PaperLib.AbstractPolytope.Flag.restrictIcc_adj`: polytopality of every strict interval
  `Set.Icc F G` (`F < G`) with shifted rank function and compatibility with `Flag.adj`.
- `PaperLib.AbstractPolytope.restrictIcc_injective_on_chainStab`: injectivity of section
  restriction on the stabilizer of the complementary flag subchain.

## References

* P. McMullen and E. Schulte, *Abstract Regular Polytopes*, Encyclopedia of Mathematics and
  its Applications **92**, Cambridge University Press (2002), Ch. 2A–2B.
-/

public section

namespace PaperLib.AbstractPolytope

section Sections

variable {P : Type*} [PartialOrder P]

/-- Two nonempty closed intervals in a poset are equal if and only if their endpoints agree. -/
theorem Icc_eq_Icc_iff_eq {F G F' G' : P} (hFG : F ≤ G) (hF'G' : F' ≤ G') :
    Set.Icc F G = Set.Icc F' G' ↔ F = F' ∧ G = G' := by
  constructor
  · intro heq
    have hF : F ∈ Set.Icc F' G' := heq ▸ ⟨le_rfl, hFG⟩
    have hG : G ∈ Set.Icc F' G' := heq ▸ ⟨hFG, le_rfl⟩
    have hF' : F' ∈ Set.Icc F G := heq.symm ▸ ⟨le_rfl, hF'G'⟩
    have hG' : G' ∈ Set.Icc F G := heq.symm ▸ ⟨hF'G', le_rfl⟩
    exact ⟨le_antisymm hF'.1 hF.1, le_antisymm hG.2 hG'.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `Set.Icc F F` is a subsingleton (corresponding to the `(-1)`-polytope). -/
theorem subsingleton_Icc_self (F : P) : Subsingleton (Set.Icc F F) :=
  ⟨fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ ↦ Subtype.ext ((le_antisymm h2 h1).trans (le_antisymm h3 h4))⟩

/-- Order isomorphism between two sections `Set.Icc F G` and `Set.Icc (actFace F g) (actFace G g)`
induced by `g : Aut P`. -/
@[expose]
def Aut.sectionOrderIso {F G : P} (g : Aut P) :
    Set.Icc F G ≃o Set.Icc (actFace F g) (actFace G g) where
  toFun x := ⟨actFace x.1 g, (actFace_le_iff g).mpr x.2.1, (actFace_le_iff g).mpr x.2.2⟩
  invFun y := ⟨actFace y.1 g⁻¹, by
    have h1 := (actFace_le_iff g⁻¹).mpr y.2.1
    have h2 := (actFace_le_iff g⁻¹).mpr y.2.2
    simpa using And.intro h1 h2⟩
  left_inv x := Subtype.ext (actFace_inv x.1 g)
  right_inv y := Subtype.ext (actFace_inv_right y.1 g)
  map_rel_iff' := fun {a b} ↦ actFace_le_iff g

@[simp]
theorem Aut.sectionOrderIso_apply {F G : P} (g : Aut P) (x : Set.Icc F G) :
    (Aut.sectionOrderIso g x).1 = actFace x.1 g :=
  rfl

/-- Restriction of an automorphism fixing `F` and `G` to `Aut (Set.Icc F G)`. -/
@[expose]
def Aut.restrictIcc {F G : P} (g : (faceStab F ⊓ faceStab G : Subgroup (Aut P))) :
    Aut (Set.Icc F G) where
  toOrderIso :=
    { toFun := fun x ↦ ⟨actFace x.1 g.1, by
        have hF : actFace F g.1 = F := mem_faceStab_iff.mp g.2.1
        have hG : actFace G g.1 = G := mem_faceStab_iff.mp g.2.2
        have h1 : actFace F g.1 ≤ actFace x.1 g.1 := (actFace_le_iff g.1).mpr x.2.1
        have h2 : actFace x.1 g.1 ≤ actFace G g.1 := (actFace_le_iff g.1).mpr x.2.2
        rw [hF] at h1
        rw [hG] at h2
        exact ⟨h1, h2⟩⟩
      invFun := fun y ↦ ⟨actFace y.1 g.1⁻¹, by
        have hF : actFace F g.1 = F := mem_faceStab_iff.mp g.2.1
        have hG : actFace G g.1 = G := mem_faceStab_iff.mp g.2.2
        have h1 : actFace F g.1⁻¹ ≤ actFace y.1 g.1⁻¹ := (actFace_le_iff g.1⁻¹).mpr y.2.1
        have h2 : actFace y.1 g.1⁻¹ ≤ actFace G g.1⁻¹ := (actFace_le_iff g.1⁻¹).mpr y.2.2
        have hF' : actFace F g.1⁻¹ = F := by
          calc actFace F g.1⁻¹ = actFace (actFace F g.1) g.1⁻¹ := by rw [hF]
            _ = F := actFace_inv F g.1
        have hG' : actFace G g.1⁻¹ = G := by
          calc actFace G g.1⁻¹ = actFace (actFace G g.1) g.1⁻¹ := by rw [hG]
            _ = G := actFace_inv G g.1
        rw [hF'] at h1
        rw [hG'] at h2
        exact ⟨h1, h2⟩⟩
      left_inv := fun x ↦ Subtype.ext (actFace_inv x.1 g.1)
      right_inv := fun y ↦ Subtype.ext (actFace_inv_right y.1 g.1)
      map_rel_iff' := fun {a b} ↦ actFace_le_iff g.1 }

@[simp]
theorem Aut.restrictIcc_apply {F G : P} (g : (faceStab F ⊓ faceStab G : Subgroup (Aut P)))
    (x : Set.Icc F G) :
    (actFace x (Aut.restrictIcc g)).1 = actFace x.1 g.1 :=
  rfl

/-- Group homomorphism restricting `faceStab F ⊓ faceStab G` to `Aut (Set.Icc F G)`. -/
@[expose]
def restrictIccHom (F G : P) :
    (faceStab F ⊓ faceStab G : Subgroup (Aut P)) →* Aut (Set.Icc F G) where
  toFun := Aut.restrictIcc
  map_one' := by ext ⟨x, hx⟩; rfl
  map_mul' g h := by ext ⟨x, hx⟩; rfl

@[simp]
theorem restrictIccHom_apply {F G : P} (g : (faceStab F ⊓ faceStab G : Subgroup (Aut P)))
    (x : Set.Icc F G) :
    (actFace x (restrictIccHom F G g)).1 = actFace x.1 g.1 :=
  rfl

end Sections

section SectionPolytope

variable {P : Type*} [PartialOrder P]

/-- Equivalence between chains in `Set.Icc F G` and chains in `P` lying in `Set.Icc F G`. -/
lemma isChain_Icc_iff {F G : P} {C : Set (Set.Icc F G)} :
    IsChain (· ≤ ·) C ↔ IsChain (· ≤ ·) (Subtype.val '' C) := by
  constructor
  · intro h
    exact h.image_of_map_rel (· ≤ ·) (· ≤ ·) Subtype.val (fun _ _ hx ↦ hx)
  · intro h a ha b hb hne
    exact h (Set.mem_image_of_mem Subtype.val ha) (Set.mem_image_of_mem Subtype.val hb)
      (fun heq ↦ hne (Subtype.ext heq))

/-- Restriction of a flag `Φ` containing `F` and `G` to `Set.Icc F G`. -/
@[expose]
def Flag.restrictIcc {F G : P} (Φ : Flag P) (hF : F ∈ Φ.1) (hG : G ∈ Φ.1) :
    Flag (Set.Icc F G) := by
  refine ⟨Subtype.val ⁻¹' Φ.1, ?_⟩
  refine ⟨Φ.isChain.preimage _ _ _ Subtype.val_injective (fun _ _ h ↦ h), ?_⟩
  intro T hT hsub
  apply Set.Subset.antisymm hsub
  intro x hxT
  have hx_mem : x.1 ∈ Φ.1 := by
    let T' : Set P := (Φ.1 \ Set.Icc F G) ∪ (Subtype.val '' T)
    have hT'_chain : IsChain (· ≤ ·) T' := by
      rw [isChain_union]
      refine ⟨Φ.isChain.diff, isChain_Icc_iff.mp hT, ?_⟩
      rintro a ⟨haΦ, ha_nIcc⟩ _ ⟨b, _, rfl⟩ _
      rcases Φ.le_or_le haΦ hF with haF | hFa
      · exact Or.inl (haF.trans b.2.1)
      · rcases Φ.le_or_le haΦ hG with haG | hGa
        · exact absurd ⟨hFa, haG⟩ ha_nIcc
        · exact Or.inr (b.2.2.trans hGa)
    have hΦ_sub : Φ.1 ⊆ T' := by
      intro y hyΦ
      by_cases hy : y ∈ Set.Icc F G
      · exact Or.inr ⟨⟨y, hy⟩, hsub hyΦ, rfl⟩
      · exact Or.inl ⟨hyΦ, hy⟩
    have hΦ_eq : Φ.1 = T' := Φ.2.2 hT'_chain hΦ_sub
    rw [hΦ_eq]
    exact Or.inr ⟨x, hxT, rfl⟩
  exact hx_mem

@[simp]
theorem Flag.mem_restrictIcc_iff {F G : P} (Φ : Flag P) (hF : F ∈ Φ.1) (hG : G ∈ Φ.1)
    (x : Set.Icc F G) :
    x ∈ (Φ.restrictIcc hF hG).1 ↔ x.1 ∈ Φ.1 :=
  Iff.rfl

/-- Extension of a flag `Ψ` of `Set.Icc F G` to a flag of `P` using a reference flag `Φ`
containing `F` and `G`. -/
@[expose]
def Flag.extendIcc {F G : P} (hFG : F ≤ G) (Φ : Flag P) (hF : F ∈ Φ.1) (hG : G ∈ Φ.1)
    (Ψ : Flag (Set.Icc F G)) : Flag P := by
  refine ⟨(Φ.1 \ Set.Icc F G) ∪ (Subtype.val '' Ψ.1), ?_⟩
  have hchain : IsChain (· ≤ ·) ((Φ.1 \ Set.Icc F G) ∪ (Subtype.val '' Ψ.1)) := by
    rw [isChain_union]
    refine ⟨Φ.isChain.diff, isChain_Icc_iff.mp Ψ.isChain, ?_⟩
    rintro a ⟨haΦ, ha_nIcc⟩ _ ⟨b, _, rfl⟩ _
    rcases Φ.le_or_le haΦ hF with haF | hFa
    · exact Or.inl (haF.trans b.2.1)
    · rcases Φ.le_or_le haΦ hG with haG | hGa
      · exact absurd ⟨hFa, haG⟩ ha_nIcc
      · exact Or.inr (b.2.2.trans hGa)
  refine ⟨hchain, fun T hT hsub ↦ Set.Subset.antisymm hsub fun x hxT ↦ ?_⟩
  by_cases hxIcc : x ∈ Set.Icc F G
  · refine Or.inr ⟨⟨x, hxIcc⟩, ?_, rfl⟩
    let S : Set (Set.Icc F G) := Subtype.val ⁻¹' T
    have hS_chain : IsChain (· ≤ ·) S :=
      hT.preimage _ _ _ Subtype.val_injective (fun _ _ h ↦ h)
    have hΨ_sub : Ψ.1 ⊆ S := fun y hyΨ ↦ hsub (Or.inr ⟨y, hyΨ, rfl⟩)
    have hΨ_eq : Ψ.1 = S := Ψ.2.2 hS_chain hΨ_sub
    rw [hΨ_eq]
    exact hxT
  · refine Or.inl ⟨?_, hxIcc⟩
    have : Fact (F ≤ G) := ⟨hFG⟩
    have hF_in_Ψ : (⟨F, le_rfl, hFG⟩ : Set.Icc F G) ∈ Ψ.1 := Ψ.2.bot_mem
    have hG_in_Ψ : (⟨G, hFG, le_rfl⟩ : Set.Icc F G) ∈ Ψ.1 := Ψ.2.top_mem
    have hFT : F ∈ T := hsub (Or.inr ⟨_, hF_in_Ψ, rfl⟩)
    have hGT : G ∈ T := hsub (Or.inr ⟨_, hG_in_Ψ, rfl⟩)
    have hcmp : x < F ∨ G < x := by
      rcases hT.total hxT hFT with hxF | hFx
      · exact Or.inl (hxF.lt_of_ne fun heq ↦ hxIcc ⟨heq ▸ le_rfl, heq ▸ hFG⟩)
      · rcases hT.total hxT hGT with hxG | hGx
        · exact absurd ⟨hFx, hxG⟩ hxIcc
        · exact Or.inr (hGx.lt_of_ne fun heq ↦ hxIcc ⟨heq ▸ hFG, heq ▸ le_rfl⟩)
    let Φ' : Set P := insert x Φ.1
    have hΦ'_chain : IsChain (· ≤ ·) Φ' := by
      refine Φ.isChain.insert ?_
      intro b hbΦ _
      rcases hcmp with hxF | hGx
      · by_cases hbF : b < F
        · have hb_nIcc : b ∉ Set.Icc F G := fun hbIcc ↦ hbF.not_ge hbIcc.1
          have hbT : b ∈ T := hsub (Or.inl ⟨hbΦ, hb_nIcc⟩)
          exact hT.total hxT hbT
        · rcases Φ.le_or_le hF hbΦ with hFb | hbF'
          · exact Or.inl (hxF.le.trans hFb)
          · have heq : F = b := le_antisymm (by
              by_contra hnot
              exact hbF (hbF'.lt_of_ne fun h ↦ hnot (by rw [h]))) hbF'
            exact Or.inl (heq ▸ hxF.le)
      · by_cases hbG : G < b
        · have hb_nIcc : b ∉ Set.Icc F G := fun hbIcc ↦ hbG.not_ge hbIcc.2
          have hbT : b ∈ T := hsub (Or.inl ⟨hbΦ, hb_nIcc⟩)
          exact hT.total hxT hbT
        · rcases Φ.le_or_le hbΦ hG with hbG' | hGb
          · exact Or.inr (hbG'.trans hGx.le)
          · have heq : G = b := le_antisymm hGb (by
              by_contra hne
              exact hbG (hGb.lt_of_ne fun h ↦ hne (by rw [h])))
            exact Or.inr (heq ▸ hGx.le)
    have hΦ_eq : Φ.1 = Φ' := Φ.2.2 hΦ'_chain (Set.subset_insert _ _)
    rw [hΦ_eq]
    exact Set.mem_insert _ _

/-- Membership in the extended flag `Φ.extendIcc hFG hF hG Ψ`. -/
theorem Flag.mem_extendIcc_iff {F G : P} (hFG : F ≤ G) (Φ : Flag P) (hF : F ∈ Φ.1)
    (hG : G ∈ Φ.1) (Ψ : Flag (Set.Icc F G)) {x : P} :
    x ∈ (Φ.extendIcc hFG hF hG Ψ).1 ↔
      (x ∈ Φ.1 ∧ x ∉ Set.Icc F G) ∨ ∃ h : x ∈ Set.Icc F G, (⟨x, h⟩ : Set.Icc F G) ∈ Ψ.1 := by
  change x ∈ (Φ.1 \ Set.Icc F G) ∪ (Subtype.val '' Ψ.1) ↔ _
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Subtype.exists]
  constructor
  · rintro (h | ⟨y, hy, hyΨ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hy, hyΨ⟩
  · rintro (h | ⟨hx, hxΨ⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, hxΨ, rfl⟩

@[simp]
theorem Flag.restrictIcc_extendIcc {F G : P} (hFG : F ≤ G) (Φ : Flag P) (hF : F ∈ Φ.1)
    (hG : G ∈ Φ.1) (Ψ : Flag (Set.Icc F G))
    (hF' : F ∈ (Φ.extendIcc hFG hF hG Ψ).1) (hG' : G ∈ (Φ.extendIcc hFG hF hG Ψ).1) :
    (Φ.extendIcc hFG hF hG Ψ).restrictIcc hF' hG' = Ψ := by
  ext ⟨x, hx⟩
  simp [Flag.mem_extendIcc_iff, hx]

@[simp]
theorem Flag.extendIcc_restrictIcc {F G : P} (hFG : F ≤ G) (Φ : Flag P) (hF : F ∈ Φ.1)
    (hG : G ∈ Φ.1) :
    Φ.extendIcc hFG hF hG (Φ.restrictIcc hF hG) = Φ := by
  ext x
  simp only [Flag.mem_extendIcc_iff, Flag.mem_restrictIcc_iff]
  tauto

variable [BoundedOrder P] {n : ℕ} [IsAbstractPolytope P n]

/-- Every strict interval `Set.Icc F G` (`F < G`) in an abstract polytope is an abstract polytope
of rank `(rank P G - rank P F - 1).toNat`. -/
theorem isAbstractPolytope_Icc {F G : P} (hFG : F < G) :
    have : Fact (F ≤ G) := ⟨hFG.le⟩
    IsAbstractPolytope (Set.Icc F G) (rank P G - rank P F - 1).toNat := by
  have : Fact (F ≤ G) := ⟨hFG.le⟩
  let m : ℕ := (rank P G - rank P F - 1).toNat
  have hrlt : rank P F < rank P G := rank_strictMono hFG
  have hm_cast : (m : ℤ) = rank P G - rank P F - 1 := by
    dsimp [m]; omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x ↦ rank P x.1 - rank P F - 1, ?_, ?_, ?_⟩
    · intro a b hab
      have hlt : rank P a.1 < rank P b.1 := rank_strictMono (show a.1 < b.1 from hab)
      dsimp only
      omega
    · intro x
      have h1 : rank P F ≤ rank P x.1 := rank_strictMono.monotone x.2.1
      have h2 : rank P x.1 ≤ rank P G := rank_strictMono.monotone x.2.2
      dsimp only
      omega
    · intro C hC k hk1 hk2
      obtain ⟨Φ, hFΦ, hGΦ⟩ := exists_flag_mem_pair hFG.le
      let Ψ : Flag (Set.Icc F G) := ⟨C, hC⟩
      let Λ : Flag P := Φ.extendIcc hFG.le hFΦ hGΦ Ψ
      have hk_lo : -1 ≤ k + rank P F + 1 := by
        have := neg_one_le_rank F; omega
      have hk_hi : k + rank P F + 1 ≤ n := by
        have := rank_le G; omega
      let y : P := Λ.faceOfRank (k + rank P F + 1) hk_lo hk_hi
      have hyΛ : y ∈ Λ.1 := Λ.faceOfRank_mem _ hk_lo hk_hi
      have hry : rank P y = k + rank P F + 1 := Λ.rank_faceOfRank _ hk_lo hk_hi
      have hFΛ : F ∈ Λ.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
        (Or.inr ⟨⟨le_rfl, hFG.le⟩, Ψ.2.bot_mem⟩)
      have hGΛ : G ∈ Λ.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
        (Or.inr ⟨⟨hFG.le, le_rfl⟩, Ψ.2.top_mem⟩)
      have hyIcc : y ∈ Set.Icc F G := by
        refine ⟨?_, ?_⟩
        · rcases Λ.le_or_le hFΛ hyΛ with h | h
          · exact h
          · have hlt := rank_strictMono.monotone h
            have hle : rank P F ≤ rank P y := by rw [hry]; omega
            exact (Λ.eq_of_mem_of_rank_eq hFΛ hyΛ (le_antisymm hle hlt)).le
        · rcases Λ.le_or_le hyΛ hGΛ with h | h
          · exact h
          · have hlt := rank_strictMono.monotone h
            have hle : rank P y ≤ rank P G := by rw [hry]; omega
            exact (Λ.eq_of_mem_of_rank_eq hyΛ hGΛ (le_antisymm hle hlt)).le
      rw [Flag.mem_extendIcc_iff] at hyΛ
      rcases hyΛ with ⟨_, hnot⟩ | ⟨hy', hyC⟩
      · exact absurd hyIcc hnot
      · exact ⟨⟨y, hyIcc⟩, hyC, by dsimp only; omega⟩
  · intro a b hab ⟨c, hac, hcb⟩
    have hac' : a.1 ⋖ c.1 := by
      refine ⟨hac.lt, fun z haz hzb ↦ ?_⟩
      have hzIcc : z ∈ Set.Icc F G := ⟨a.2.1.trans haz.le, hzb.le.trans c.2.2⟩
      exact hac.2 (c := ⟨z, hzIcc⟩) haz hzb
    have hcb' : c.1 ⋖ b.1 := by
      refine ⟨hcb.lt, fun z hcz hzb ↦ ?_⟩
      have hzIcc : z ∈ Set.Icc F G := ⟨c.2.1.trans hcz.le, hzb.le.trans b.2.2⟩
      exact hcb.2 (c := ⟨z, hzIcc⟩) hcz hzb
    obtain ⟨H₁, H₂, hne, hbet⟩ := IsAbstractPolytope.diamond (P := P) hab ⟨c.1, hac', hcb'⟩
    have hH₁ : H₁ ∈ Set.Icc F G := by
      have hh := (hbet H₁).mpr (Or.inl rfl)
      exact ⟨a.2.1.trans hh.1.le, hh.2.le.trans b.2.2⟩
    have hH₂ : H₂ ∈ Set.Icc F G := by
      have hh := (hbet H₂).mpr (Or.inr rfl)
      exact ⟨a.2.1.trans hh.1.le, hh.2.le.trans b.2.2⟩
    refine ⟨⟨H₁, hH₁⟩, ⟨H₂, hH₂⟩, fun heq ↦ hne (congrArg Subtype.val heq), fun H ↦ ?_⟩
    simpa [Subtype.ext_iff] using hbet H.1
  · intro Ψ₁ Ψ₂
    obtain ⟨Φ, hFΦ, hGΦ⟩ := exists_flag_mem_pair hFG.le
    let Λ₁ : Flag P := Φ.extendIcc hFG.le hFΦ hGΦ Ψ₁
    let Λ₂ : Flag P := Φ.extendIcc hFG.le hFΦ hGΦ Ψ₂
    have hFΛ₁ : F ∈ Λ₁.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
      (Or.inr ⟨⟨le_rfl, hFG.le⟩, Ψ₁.2.bot_mem⟩)
    have hGΛ₁ : G ∈ Λ₁.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
      (Or.inr ⟨⟨hFG.le, le_rfl⟩, Ψ₁.2.top_mem⟩)
    have hFΛ₂ : F ∈ Λ₂.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
      (Or.inr ⟨⟨le_rfl, hFG.le⟩, Ψ₂.2.bot_mem⟩)
    have hGΛ₂ : G ∈ Λ₂.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
      (Or.inr ⟨⟨hFG.le, le_rfl⟩, Ψ₂.2.top_mem⟩)
    have hsfc := IsAbstractPolytope.stronglyFlagConnected Λ₁ Λ₂
    have hmap : ∀ {Λ : Flag P},
        Relation.ReflTransGen
          (fun Γ₁ Γ₂ ↦ Adjacent Γ₁ Γ₂ ∧ (Λ₁.1 ∩ Λ₂.1) ⊆ Γ₁.1 ∧ (Λ₁.1 ∩ Λ₂.1) ⊆ Γ₂.1) Λ₁ Λ →
        ∀ (hFΛ : F ∈ Λ.1) (hGΛ : G ∈ Λ.1),
        Relation.ReflTransGen
          (fun Δ₁ Δ₂ ↦ Adjacent Δ₁ Δ₂ ∧ (Ψ₁.1 ∩ Ψ₂.1) ⊆ Δ₁.1 ∧ (Ψ₁.1 ∩ Ψ₂.1) ⊆ Δ₂.1)
          Ψ₁ (Λ.restrictIcc hFΛ hGΛ) := by
      intro Λ h
      induction h with
      | refl =>
        intro hF' hG'
        rw [Flag.restrictIcc_extendIcc hFG.le Φ hFΦ hGΦ Ψ₁ hF' hG']
      | @tail Γ₁ Γ₂ _ hstep ih =>
        intro hF₂ hG₂
        rcases hstep with ⟨hadj, hsub1, hsub2⟩
        have hF₁ : F ∈ Γ₁.1 := hsub1 ⟨hFΛ₁, hFΛ₂⟩
        have hG₁ : G ∈ Γ₁.1 := hsub1 ⟨hGΛ₁, hGΛ₂⟩
        have ih' := ih hF₁ hG₁
        obtain ⟨i, rfl⟩ := Flag.adjacent_iff_exists_adj.mp hadj
        by_cases heq : Γ₁.restrictIcc hF₁ hG₁ = (Γ₁.adj i).restrictIcc hF₂ hG₂
        · rwa [← heq]
        · have hi_bet : rank P F < (i : ℤ) ∧ (i : ℤ) < rank P G := by
            by_contra hnot
            apply heq
            ext ⟨z, hz⟩
            simp only [Flag.mem_restrictIcc_iff]
            have h1 := neg_one_le_rank z
            have h2 := rank_le z
            have hrz_ne : rank P z ≠ (i : ℤ) := by
              intro hzi
              have hF_ne : z ≠ F := by
                intro hzeq
                have h2' : Γ₁.face i = F := Γ₁.face_eq_of_mem hF₁ (hzeq ▸ hzi)
                have h3' : (Γ₁.adj i).face i = F := (Γ₁.adj i).face_eq_of_mem hF₂ (hzeq ▸ hzi)
                exact Γ₁.face_adj_self_ne i (h3'.trans h2'.symm)
              have hG_ne : z ≠ G := by
                intro hzeq
                have h2' : Γ₁.face i = G := Γ₁.face_eq_of_mem hG₁ (hzeq ▸ hzi)
                have h3' : (Γ₁.adj i).face i = G := (Γ₁.adj i).face_eq_of_mem hG₂ (hzeq ▸ hzi)
                exact Γ₁.face_adj_self_ne i (h3'.trans h2'.symm)
              have hlt1 : rank P F < rank P z := rank_strictMono (hz.1.lt_of_ne hF_ne.symm)
              have hlt2 : rank P z < rank P G := rank_strictMono (hz.2.lt_of_ne hG_ne)
              exact hnot ⟨by omega, by omega⟩
            constructor
            · intro hz1
              have hz_eq := (Γ₁.faceOfRank_eq_of_mem hz1 h1 h2 rfl).symm
              rw [hz_eq, ← Γ₁.faceOfRank_adj_of_ne i h1 h2 hrz_ne]
              exact (Γ₁.adj i).faceOfRank_mem _ h1 h2
            · intro hz2
              have hz_eq := ((Γ₁.adj i).faceOfRank_eq_of_mem hz2 h1 h2 rfl).symm
              rw [hz_eq, Γ₁.faceOfRank_adj_of_ne i h1 h2 hrz_ne]
              exact Γ₁.faceOfRank_mem _ h1 h2
          have hxIcc : Γ₁.face i ∈ Set.Icc F G := by
            have hFi : Γ₁.faceOfRank (rank P F) (neg_one_le_rank F) (rank_le F) <
                Γ₁.faceOfRank (i : ℤ) (by omega) (by omega) :=
              Γ₁.faceOfRank_strictMono _ _ _ _ hi_bet.1
            have hiG : Γ₁.faceOfRank (i : ℤ) (by omega) (by omega) <
                Γ₁.faceOfRank (rank P G) (neg_one_le_rank G) (rank_le G) :=
              Γ₁.faceOfRank_strictMono _ _ _ _ hi_bet.2
            have hri : Γ₁.faceOfRank (i : ℤ) (by omega) (by omega) = Γ₁.face i :=
              Γ₁.faceOfRank_eq_of_mem (Γ₁.face_mem i) _ _ (Γ₁.rank_face i)
            have hrF : Γ₁.faceOfRank (rank P F) (neg_one_le_rank F) (rank_le F) = F :=
              Γ₁.faceOfRank_eq_of_mem hF₁ _ _ rfl
            have hrG : Γ₁.faceOfRank (rank P G) (neg_one_le_rank G) (rank_le G) = G :=
              Γ₁.faceOfRank_eq_of_mem hG₁ _ _ rfl
            rw [hri] at hFi hiG
            rw [hrF] at hFi
            rw [hrG] at hiG
            exact ⟨hFi.le, hiG.le⟩
          have hyIcc : (Γ₁.adj i).face i ∈ Set.Icc F G := by
            have hrF : (Γ₁.adj i).faceOfRank (rank P F) (neg_one_le_rank F) (rank_le F) = F :=
              (Γ₁.adj i).faceOfRank_eq_of_mem hF₂ _ _ rfl
            have hrG : (Γ₁.adj i).faceOfRank (rank P G) (neg_one_le_rank G) (rank_le G) = G :=
              (Γ₁.adj i).faceOfRank_eq_of_mem hG₂ _ _ rfl
            have hri : (Γ₁.adj i).faceOfRank (i : ℤ) (by omega) (by omega) = (Γ₁.adj i).face i :=
              (Γ₁.adj i).faceOfRank_eq_of_mem ((Γ₁.adj i).face_mem i) _ _ ((Γ₁.adj i).rank_face i)
            have hFi : (Γ₁.adj i).faceOfRank (rank P F) (neg_one_le_rank F) (rank_le F) <
                (Γ₁.adj i).faceOfRank (i : ℤ) (by omega) (by omega) :=
              (Γ₁.adj i).faceOfRank_strictMono _ _ _ _ hi_bet.1
            have hiG : (Γ₁.adj i).faceOfRank (i : ℤ) (by omega) (by omega) <
                (Γ₁.adj i).faceOfRank (rank P G) (neg_one_le_rank G) (rank_le G) :=
              (Γ₁.adj i).faceOfRank_strictMono _ _ _ _ hi_bet.2
            rw [hri] at hFi hiG
            exact ⟨hrF ▸ hFi.le, hrG ▸ hiG.le⟩
          refine ih'.tail ⟨?_, ?_, ?_⟩
          · refine ⟨⟨Γ₁.face i, hxIcc⟩, Γ₁.face_mem i, ⟨(Γ₁.adj i).face i, hyIcc⟩,
              (Γ₁.adj i).face_mem i, ?_, ?_⟩
            · intro hsub_eq
              exact (Γ₁.face_adj_self_ne i) (congrArg Subtype.val hsub_eq).symm
            · ext ⟨z, hz⟩
              simp only [Set.mem_sdiff, Set.mem_singleton_iff, Flag.mem_restrictIcc_iff]
              constructor
              · rintro ⟨hz1, hzne⟩
                have hzne' : z ≠ Γ₁.face i := fun h ↦ hzne (Subtype.ext h)
                have hrz : rank P z ≠ (i : ℤ) := fun h ↦
                  hzne' (Γ₁.face_eq_of_mem hz1 h).symm
                have h1 := neg_one_le_rank z
                have h2 := rank_le z
                have hzeq := (Γ₁.faceOfRank_eq_of_mem hz1 h1 h2 rfl).symm
                refine ⟨?_, fun h ↦ hrz ?_⟩
                · rw [hzeq, ← Γ₁.faceOfRank_adj_of_ne i h1 h2 hrz]
                  exact (Γ₁.adj i).faceOfRank_mem _ h1 h2
                · have := congrArg (fun u : Set.Icc F G ↦ rank P u.1) h
                  simpa using this
              · rintro ⟨hz2, hzne⟩
                have hzne' : z ≠ (Γ₁.adj i).face i := fun h ↦ hzne (Subtype.ext h)
                have hrz : rank P z ≠ (i : ℤ) := fun h ↦
                  hzne' ((Γ₁.adj i).face_eq_of_mem hz2 h).symm
                have h1 := neg_one_le_rank z
                have h2 := rank_le z
                have hzeq := ((Γ₁.adj i).faceOfRank_eq_of_mem hz2 h1 h2 rfl).symm
                refine ⟨?_, fun h ↦ hrz ?_⟩
                · rw [hzeq, Γ₁.faceOfRank_adj_of_ne i h1 h2 hrz]
                  exact Γ₁.faceOfRank_mem _ h1 h2
                · have := congrArg (fun u : Set.Icc F G ↦ rank P u.1) h
                  simpa using this
          · intro ⟨z, hz⟩ ⟨hz1, hz2⟩
            exact hsub1 ⟨(Flag.mem_extendIcc_iff _ _ _ _ _).mpr (Or.inr ⟨hz, hz1⟩),
              (Flag.mem_extendIcc_iff _ _ _ _ _).mpr (Or.inr ⟨hz, hz2⟩)⟩
          · intro ⟨z, hz⟩ ⟨hz1, hz2⟩
            exact hsub2 ⟨(Flag.mem_extendIcc_iff _ _ _ _ _).mpr (Or.inr ⟨hz, hz1⟩),
              (Flag.mem_extendIcc_iff _ _ _ _ _).mpr (Or.inr ⟨hz, hz2⟩)⟩
    have hfinal := hmap hsfc hFΛ₂ hGΛ₂
    rwa [Flag.restrictIcc_extendIcc] at hfinal

/-- The rank function on a strict section `Set.Icc F G` (`F < G`) is shifted from `rank P`. -/
theorem rank_Icc {F G : P} (hFG : F < G) (x : Set.Icc F G) :
    have : Fact (F ≤ G) := ⟨hFG.le⟩
    have : IsAbstractPolytope (Set.Icc F G) (rank P G - rank P F - 1).toNat :=
      isAbstractPolytope_Icc hFG
    rank (Set.Icc F G) x = rank P x.1 - rank P F - 1 := by
  have : Fact (F ≤ G) := ⟨hFG.le⟩
  let := isAbstractPolytope_Icc hFG
  have huniq : (fun y : Set.Icc F G ↦ rank P y.1 - rank P F - 1) = rank (Set.Icc F G) := by
    apply rank_unique (P := Set.Icc F G) (n := (rank P G - rank P F - 1).toNat)
    · intro a b hab
      have hlt : rank P a.1 < rank P b.1 := rank_strictMono (show a.1 < b.1 from hab)
      dsimp only
      omega
    · intro y
      have h1 : rank P F ≤ rank P y.1 := rank_strictMono.monotone y.2.1
      have h2 : rank P y.1 ≤ rank P G := rank_strictMono.monotone y.2.2
      have h3 : rank P F < rank P G := rank_strictMono hFG
      omega
    · intro C hC k hk1 hk2
      obtain ⟨Φ, hFΦ, hGΦ⟩ := exists_flag_mem_pair hFG.le
      let Ψ : Flag (Set.Icc F G) := ⟨C, hC⟩
      let Λ : Flag P := Φ.extendIcc hFG.le hFΦ hGΦ Ψ
      have hrlt : rank P F < rank P G := rank_strictMono hFG
      have hk_lo : -1 ≤ k + rank P F + 1 := by have := neg_one_le_rank F; omega
      have hk_hi : k + rank P F + 1 ≤ n := by have := rank_le G; omega
      let y : P := Λ.faceOfRank (k + rank P F + 1) hk_lo hk_hi
      have hyΛ : y ∈ Λ.1 := Λ.faceOfRank_mem _ hk_lo hk_hi
      have hry : rank P y = k + rank P F + 1 := Λ.rank_faceOfRank _ hk_lo hk_hi
      have hFΛ : F ∈ Λ.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
        (Or.inr ⟨⟨le_rfl, hFG.le⟩, Ψ.2.bot_mem⟩)
      have hGΛ : G ∈ Λ.1 := (Flag.mem_extendIcc_iff _ _ _ _ _).mpr
        (Or.inr ⟨⟨hFG.le, le_rfl⟩, Ψ.2.top_mem⟩)
      have hyIcc : y ∈ Set.Icc F G := by
        refine ⟨?_, ?_⟩
        · rcases Λ.le_or_le hFΛ hyΛ with h | h
          · exact h
          · have hlt := rank_strictMono.monotone h
            have hle : rank P F ≤ rank P y := by rw [hry]; omega
            exact (Λ.eq_of_mem_of_rank_eq hFΛ hyΛ (le_antisymm hle hlt)).le
        · rcases Λ.le_or_le hyΛ hGΛ with h | h
          · exact h
          · have hlt := rank_strictMono.monotone h
            have hle : rank P y ≤ rank P G := by rw [hry]; omega
            exact (Λ.eq_of_mem_of_rank_eq hyΛ hGΛ (le_antisymm hle hlt)).le
      rw [Flag.mem_extendIcc_iff] at hyΛ
      rcases hyΛ with ⟨_, hnot⟩ | ⟨hy', hyC⟩
      · exact absurd hyIcc hnot
      · exact ⟨⟨y, hyIcc⟩, hyC, by dsimp only; omega⟩
  exact (congrFun huniq x).symm

/-- Restricting a flag to a section `Set.Icc F G` commutes with `Flag.adj` on interior ranks. -/
theorem Flag.restrictIcc_adj {r s : ℤ} (hrs : r < s) (hr1 : -1 ≤ r) (hs1 : s ≤ n)
    (Φ : Flag P) (j : Fin (s - r - 1).toNat) :
    let F := Φ.faceOfRank r hr1 (by omega)
    let G := Φ.faceOfRank s (by omega) hs1
    let hFG : F < G := Φ.faceOfRank_strictMono hr1 (by omega) (by omega) hs1 hrs
    have : Fact (F ≤ G) := ⟨hFG.le⟩
    have : IsAbstractPolytope (Set.Icc F G) (rank P G - rank P F - 1).toNat :=
      isAbstractPolytope_Icc hFG
    let i : Fin n := ⟨(r + 1 + j).toNat, by omega⟩
    let j' : Fin (rank P G - rank P F - 1).toNat :=
      ⟨j.val, by simp [F, G]; omega⟩
    (Φ.adj i).restrictIcc (F := F) (G := G)
      (by dsimp only [F]; rw [← Φ.faceOfRank_adj_of_ne i hr1 (by omega) (by dsimp [i]; omega)]
          exact (Φ.adj i).faceOfRank_mem _ _ _)
      (by dsimp only [G]; rw [← Φ.faceOfRank_adj_of_ne i (by omega) hs1 (by dsimp [i]; omega)]
          exact (Φ.adj i).faceOfRank_mem _ _ _) =
    (Φ.restrictIcc (Φ.faceOfRank_mem r hr1 (by omega))
      (Φ.faceOfRank_mem s (by omega) hs1)).adj j' := by
  dsimp only
  let F := Φ.faceOfRank r hr1 (by omega)
  let G := Φ.faceOfRank s (by omega) hs1
  have hFG : F < G := Φ.faceOfRank_strictMono hr1 (by omega) (by omega) hs1 hrs
  have : Fact (F ≤ G) := ⟨hFG.le⟩
  have : IsAbstractPolytope (Set.Icc F G) (rank P G - rank P F - 1).toNat :=
    isAbstractPolytope_Icc hFG
  let i : Fin n := ⟨(r + 1 + j).toNat, by omega⟩
  let j' : Fin (rank P G - rank P F - 1).toNat :=
    ⟨j.val, by simp [F, G]; omega⟩
  have hi_val : (i : ℤ) = r + 1 + j := by simp [i]; omega
  have hj'_val : (j' : ℤ) = (j : ℤ) := rfl
  apply Flag.adj_unique
  · intro k hkj'
    have hk_lt : (k : ℤ) < s - r - 1 := by
      have hk' := k.isLt
      simp only [Flag.rank_faceOfRank] at hk'
      omega
    let ik : Fin n := ⟨(r + 1 + k).toNat, by omega⟩
    have hik_val : (ik : ℤ) = r + 1 + k := by simp [ik]; omega
    have hik_ne : ik ≠ i := fun heq ↦ hkj' (Fin.ext (by
      have := congrArg Fin.val heq; omega))
    have hik_eq : Φ.faceOfRank (ik : ℤ) (by omega) (by omega) = Φ.face ik :=
      Φ.faceOfRank_eq_of_mem (Φ.face_mem ik) _ _ (Φ.rank_face ik)
    have hik'_eq : (Φ.adj i).faceOfRank (ik : ℤ) (by omega) (by omega) = (Φ.adj i).face ik :=
      (Φ.adj i).faceOfRank_eq_of_mem ((Φ.adj i).face_mem ik) _ _ ((Φ.adj i).rank_face ik)
    have hF_le_ik : F ≤ Φ.face ik :=
      hik_eq ▸ Φ.faceOfRank_mono hr1 (by omega) (by omega) (by omega) (by omega)
    have hik_le_G : Φ.face ik ≤ G :=
      hik_eq ▸ Φ.faceOfRank_mono (by omega) (by omega) (by omega) hs1 (by omega)
    have hF_le_ik' : F ≤ (Φ.adj i).face ik := by
      have h1 : (Φ.adj i).faceOfRank r hr1 (by omega) ≤ (Φ.adj i).face ik :=
        hik'_eq ▸ (Φ.adj i).faceOfRank_mono hr1 (by omega) (by omega) (by omega) (by omega)
      rw [Φ.faceOfRank_adj_of_ne i hr1 (by omega) (by dsimp [i]; omega)] at h1
      exact h1
    have hik'_le_G : (Φ.adj i).face ik ≤ G := by
      have h1 : (Φ.adj i).face ik ≤ (Φ.adj i).faceOfRank s (by omega) hs1 :=
        hik'_eq ▸ (Φ.adj i).faceOfRank_mono (by omega) (by omega) (by omega) hs1 (by omega)
      rw [Φ.faceOfRank_adj_of_ne i (by omega) hs1 (by dsimp [i]; omega)] at h1
      exact h1
    have hF_rank : rank P F = r := Φ.rank_faceOfRank r hr1 (by omega)
    apply Subtype.ext
    have hmem_k : (Φ.restrictIcc (F := F) (G := G) (Φ.faceOfRank_mem r hr1 (by omega))
        (Φ.faceOfRank_mem s (by omega) hs1)).face k = ⟨Φ.face ik, hF_le_ik, hik_le_G⟩ := by
      refine Flag.face_eq_of_mem _ (by simp [Flag.face_mem]) ?_
      rw [rank_Icc hFG]
      have hr2' : rank P (Φ.face ik) = (ik : ℤ) := Φ.rank_face ik
      change rank P (Φ.face ik) - rank P F - 1 = (k : ℤ)
      omega
    have hmem_k' : ((Φ.adj i).restrictIcc (F := F) (G := G)
        (by dsimp only [F]; rw [← Φ.faceOfRank_adj_of_ne i hr1 (by omega) (by dsimp [i]; omega)]
            exact (Φ.adj i).faceOfRank_mem _ _ _)
        (by dsimp only [G]; rw [← Φ.faceOfRank_adj_of_ne i (by omega) hs1 (by dsimp [i]; omega)]
            exact (Φ.adj i).faceOfRank_mem _ _ _)).face k =
        ⟨(Φ.adj i).face ik, hF_le_ik', hik'_le_G⟩ := by
      refine Flag.face_eq_of_mem _ (by simp [Flag.face_mem]) ?_
      rw [rank_Icc hFG]
      have hr2' : rank P ((Φ.adj i).face ik) = (ik : ℤ) := (Φ.adj i).rank_face ik
      change rank P ((Φ.adj i).face ik) - rank P F - 1 = (k : ℤ)
      omega
    have hval : (((Φ.adj i).restrictIcc (F := F) (G := G)
        (by dsimp only [F]; rw [← Φ.faceOfRank_adj_of_ne i hr1 (by omega) (by dsimp [i]; omega)]
            exact (Φ.adj i).faceOfRank_mem _ _ _)
        (by dsimp only [G]; rw [← Φ.faceOfRank_adj_of_ne i (by omega) hs1 (by dsimp [i]; omega)]
            exact (Φ.adj i).faceOfRank_mem _ _ _)).face k).1 =
        ((Φ.restrictIcc (F := F) (G := G) (Φ.faceOfRank_mem r hr1 (by omega))
        (Φ.faceOfRank_mem s (by omega) hs1)).face k).1 := by
      rw [hmem_k, hmem_k']
      exact Φ.face_adj_of_ne hik_ne
    exact hval
  · intro heq
    have hi_eq : Φ.faceOfRank (i : ℤ) (by omega) (by omega) = Φ.face i :=
      Φ.faceOfRank_eq_of_mem (Φ.face_mem i) _ _ (Φ.rank_face i)
    have hi'_eq : (Φ.adj i).faceOfRank (i : ℤ) (by omega) (by omega) = (Φ.adj i).face i :=
      (Φ.adj i).faceOfRank_eq_of_mem ((Φ.adj i).face_mem i) _ _ ((Φ.adj i).rank_face i)
    have hF_le_i : F ≤ Φ.face i :=
      hi_eq ▸ Φ.faceOfRank_mono hr1 (by omega) (by omega) (by omega) (by omega)
    have hi_le_G : Φ.face i ≤ G :=
      hi_eq ▸ Φ.faceOfRank_mono (by omega) (by omega) (by omega) hs1 (by omega)
    have hF_le_i' : F ≤ (Φ.adj i).face i := by
      have h1 : (Φ.adj i).faceOfRank r hr1 (by omega) ≤ (Φ.adj i).face i :=
        hi'_eq ▸ (Φ.adj i).faceOfRank_mono hr1 (by omega) (by omega) (by omega) (by omega)
      rw [Φ.faceOfRank_adj_of_ne i hr1 (by omega) (by dsimp [i]; omega)] at h1
      exact h1
    have hi'_le_G : (Φ.adj i).face i ≤ G := by
      have h1 : (Φ.adj i).face i ≤ (Φ.adj i).faceOfRank s (by omega) hs1 :=
        hi'_eq ▸ (Φ.adj i).faceOfRank_mono (by omega) (by omega) (by omega) hs1 (by omega)
      rw [Φ.faceOfRank_adj_of_ne i (by omega) hs1 (by dsimp [i]; omega)] at h1
      exact h1
    have hF_rank : rank P F = r := Φ.rank_faceOfRank r hr1 (by omega)
    have hmem1 : (Φ.restrictIcc (F := F) (G := G) (Φ.faceOfRank_mem r hr1 (by omega))
        (Φ.faceOfRank_mem s (by omega) hs1)).face j' = ⟨Φ.face i, hF_le_i, hi_le_G⟩ := by
      refine Flag.face_eq_of_mem _ (by simp [Flag.face_mem]) ?_
      rw [rank_Icc hFG]
      have hr2' : rank P (Φ.face i) = (i : ℤ) := Φ.rank_face i
      change rank P (Φ.face i) - rank P F - 1 = (j' : ℤ)
      omega
    have hmem2 : ((Φ.adj i).restrictIcc (F := F) (G := G)
        (by dsimp only [F]; rw [← Φ.faceOfRank_adj_of_ne i hr1 (by omega) (by dsimp [i]; omega)]
            exact (Φ.adj i).faceOfRank_mem _ _ _)
        (by dsimp only [G]; rw [← Φ.faceOfRank_adj_of_ne i (by omega) hs1 (by dsimp [i]; omega)]
            exact (Φ.adj i).faceOfRank_mem _ _ _)).face j' =
        ⟨(Φ.adj i).face i, hF_le_i', hi'_le_G⟩ := by
      refine Flag.face_eq_of_mem _ (by simp [Flag.face_mem]) ?_
      rw [rank_Icc hFG]
      have hr2' : rank P ((Φ.adj i).face i) = (i : ℤ) := (Φ.adj i).rank_face i
      change rank P ((Φ.adj i).face i) - rank P F - 1 = (j' : ℤ)
      omega
    have heqv := congrArg Subtype.val heq
    rw [hmem1, hmem2] at heqv
    exact Φ.face_adj_self_ne i heqv

/-- Restriction of automorphisms fixing all faces of `Φ` outside `(r, s)` to the section
`[Φ.faceOfRank r, Φ.faceOfRank s]` is injective. -/
theorem restrictIcc_injective_on_chainStab (Φ : Flag P) {r s : ℤ} (hr1 : -1 ≤ r)
    (hrs : r < s) (hs1 : s ≤ n) :
    let F := Φ.faceOfRank r hr1 (by omega)
    let G := Φ.faceOfRank s (by omega) hs1
    let J : Set (Fin n) := {i : Fin n | ¬ (r < (i : ℤ) ∧ (i : ℤ) < s)}
    Function.Injective (fun g : chainStab (Φ.subchain J) ↦
      restrictIccHom F G ⟨g.1, by
          rw [Subgroup.mem_inf]
          refine ⟨?_, ?_⟩
          · by_cases hr_bot : r = -1
            · subst hr_bot; simp [F]
            · have hr0 : 0 ≤ r := by omega
              let ir : Fin n := ⟨r.toNat, by omega⟩
              have hir : Φ.face ir = F := Φ.face_eq_of_mem (Φ.faceOfRank_mem _ _ _)
                (by simp [ir]; omega)
              rw [mem_faceStab_iff, ← hir]
              exact g.2 (Φ.face ir) ⟨ir, by simp [J, ir]; omega, rfl⟩
          · by_cases hs_top : s = n
            · subst hs_top; simp [G]
            · have hs0 : 0 ≤ s := by omega
              let is : Fin n := ⟨s.toNat, by omega⟩
              have his : Φ.face is = G := Φ.face_eq_of_mem (Φ.faceOfRank_mem _ _ _)
                (by simp [is]; omega)
              rw [mem_faceStab_iff, ← his]
              exact g.2 (Φ.face is) ⟨is, by simp [J, is]⟩⟩) := by
  intro F G J g₁ g₂ hres
  apply Subtype.ext
  apply eq_of_actFlag_eq (n := n) (Φ := Φ)
  rw [Flag.ext_iff_face]
  intro i
  rw [face_actFlag, face_actFlag]
  by_cases hi : r < (i : ℤ) ∧ (i : ℤ) < s
  · have hi_eq : Φ.faceOfRank (i : ℤ) (by omega) (by omega) = Φ.face i :=
      Φ.faceOfRank_eq_of_mem (Φ.face_mem i) _ _ (Φ.rank_face i)
    have hmem : Φ.face i ∈ Set.Icc F G :=
      ⟨hi_eq ▸ (Φ.faceOfRank_strictMono hr1 (by omega) (by omega) (by omega) hi.1).le,
       hi_eq ▸ (Φ.faceOfRank_strictMono (by omega) (by omega) (by omega) hs1 hi.2).le⟩
    have hcongr := congrArg (fun a : Aut (Set.Icc F G) ↦ (actFace ⟨Φ.face i, hmem⟩ a).1) hres
    simpa using hcongr
  · have hg₁ : actFace (Φ.face i) g₁.1 = Φ.face i := g₁.2 (Φ.face i) ⟨i, hi, rfl⟩
    have hg₂ : actFace (Φ.face i) g₂.1 = Φ.face i := g₂.2 (Φ.face i) ⟨i, hi, rfl⟩
    rw [hg₁, hg₂]

end SectionPolytope

end PaperLib.AbstractPolytope
