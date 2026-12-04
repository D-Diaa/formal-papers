module

public import PaperLib.GroupTheory.Subgroup.Variety.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.CSA

/-!
# Variety-Transitive and Conjugate-Separable Groups

This module develops variety-transitive groups (`PaperLib.Group.IsVarietyTransitive`, commonly
called $\mathfrak{X}\mathrm{T}$-groups) and conjugate-separable groups
(`PaperLib.Group.IsConjugateSeparable`, commonly called $\mathrm{CS}\mathfrak{X}$-groups) relative
to an arbitrary group variety `V : PaperLib.Group.Variety`.

## Main declarations

* `PaperLib.Group.IsVarietyTransitive`, `PaperLib.Group.isVarietyTransitive_def`,
  `PaperLib.Group.isVarietyTransitive_iff`: a group `G` is `V`-transitive if any two
  `V`-subgroups of `G` with nontrivial intersection generate a `V`-subgroup.
* `PaperLib.Group.IsConjugateSeparable`, `PaperLib.Group.isConjugateSeparable_def`,
  `PaperLib.Group.isConjugateSeparable_iff`: a group `G` is conjugate-separable for `V` if every
  maximal `V`-subgroup of `G` is a trivial-intersection (malnormal) subgroup
  (`TauCeti.IsTISubgroup`).
* `PaperLib.Group.isConjugateSeparable_abelian_iff_isCSA`,
  `PaperLib.Group.isVarietyTransitive_abelian_iff_isCommTransitive`: exact bridges specializing
  `PaperLib.Group.Variety.abelian` to `Group.IsCSA` and `Group.IsCommTransitive` from `TauCeti`.
* `PaperLib.Group.IsVarietyTransitive.of_mem`,
  `PaperLib.Group.IsVarietyTransitive.of_not_isProper`,
  `PaperLib.Group.IsVarietyTransitive.of_injective`,
  `PaperLib.Group.IsVarietyTransitive.subgroup`,
  `PaperLib.Group.IsVarietyTransitive.iff_of_mulEquiv`,
  `PaperLib.Group.IsVarietyTransitive.eq_of_maximal_of_inf_ne_bot`: basic permanence and uniqueness
  of maximal `V`-subgroups in `V`-transitive groups.
* `PaperLib.Group.IsConjugateSeparable.of_mem`,
  `PaperLib.Group.IsConjugateSeparable.of_not_isProper`,
  `PaperLib.Group.IsConjugateSeparable.of_injective`,
  `PaperLib.Group.IsConjugateSeparable.subgroup`,
  `PaperLib.Group.IsConjugateSeparable.iff_of_mulEquiv`: subgroup, isomorphism, and membership
  permanence for `PaperLib.Group.IsConjugateSeparable`.
* `PaperLib.Group.IsVarietyTransitive.of_directed_iSup`,
  `PaperLib.Group.IsVarietyTransitive.of_monotone_iSup`,
  `PaperLib.Group.IsConjugateSeparable.of_directed_iSup`,
  `PaperLib.Group.IsConjugateSeparable.of_monotone_iSup`: ascending-union permanence theorems for
  directed and countable ascending chains of subgroups.
* `PaperLib.Group.isConjugateSeparable_abelian_multiplicative_int`,
  `PaperLib.Group.isVarietyTransitive_abelian_multiplicative_int`,
  `PaperLib.Group.not_isVarietyTransitive_abelian_dihedral_four`,
  `PaperLib.Group.not_isConjugateSeparable_abelian_dihedral_four`: `[Nontrivial]` positive and
  negative witnesses.
-/

public section

namespace PaperLib

namespace Group

section Definitions

/-- A group `G` is `V`-transitive (an $\mathfrak{X}\mathrm{T}$-group for the variety `V`) if
whenever two `V`-subgroups `A` and `B` of `G` have nontrivial intersection `A ⊓ B ≠ ⊥`, their
join `A ⊔ B` also belongs to `V`. -/
@[expose]
def IsVarietyTransitive (V : Variety) (G : Type*) [Group G] : Prop :=
  ∀ A B : Subgroup G, V.Mem A → V.Mem B → A ⊓ B ≠ ⊥ → V.Mem ↥(A ⊔ B)

/-- Definitional unfolding of `PaperLib.Group.IsVarietyTransitive`. -/
theorem isVarietyTransitive_def (V : Variety) (G : Type*) [Group G] :
    IsVarietyTransitive V G ↔
      ∀ A B : Subgroup G, V.Mem A → V.Mem B → A ⊓ B ≠ ⊥ → V.Mem ↥(A ⊔ B) :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Group.IsVarietyTransitive`. -/
@[grind =]
theorem isVarietyTransitive_iff {V : Variety} {G : Type*} [Group G] :
    IsVarietyTransitive V G ↔
      ∀ A B : Subgroup G, V.Mem A → V.Mem B → A ⊓ B ≠ ⊥ → V.Mem ↥(A ⊔ B) :=
  Iff.rfl

/-- A group `G` is conjugate-separable for a variety `V` (a $\mathrm{CS}\mathfrak{X}$-group) if
every maximal `V`-subgroup of `G` is a trivial-intersection (malnormal) subgroup. -/
@[expose]
def IsConjugateSeparable (V : Variety) (G : Type*) [Group G] : Prop :=
  ∀ M : Subgroup G, Maximal (fun K : Subgroup G ↦ V.Mem K) M → TauCeti.IsTISubgroup M

/-- Definitional unfolding of `PaperLib.Group.IsConjugateSeparable`. -/
theorem isConjugateSeparable_def (V : Variety) (G : Type*) [Group G] :
    IsConjugateSeparable V G ↔
      ∀ M : Subgroup G, Maximal (fun K : Subgroup G ↦ V.Mem K) M → TauCeti.IsTISubgroup M :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Group.IsConjugateSeparable`. -/
@[grind =]
theorem isConjugateSeparable_iff {V : Variety} {G : Type*} [Group G] :
    IsConjugateSeparable V G ↔
      ∀ M : Subgroup G, Maximal (fun K : Subgroup G ↦ V.Mem K) M → TauCeti.IsTISubgroup M :=
  Iff.rfl

end Definitions

section AbelianBridges

/-- A group is conjugate-separable for the abelian variety if and only if it is CSA. -/
theorem isConjugateSeparable_abelian_iff_isCSA (G : Type*) [Group G] :
    IsConjugateSeparable Variety.abelian G ↔ _root_.Group.IsCSA G := by
  simp only [isConjugateSeparable_iff, _root_.Group.isCSA_iff, Variety.mem_abelian_iff]

/-- A group is `Variety.abelian`-transitive if and only if it is commutative-transitive. -/
theorem isVarietyTransitive_abelian_iff_isCommTransitive (G : Type*) [Group G] :
    IsVarietyTransitive Variety.abelian G ↔ _root_.Group.IsCommTransitive G := by
  constructor
  · intro hG
    rw [_root_.Group.isCommTransitive_iff]
    intro x y z hy hxy hyz
    let A : Subgroup G := Subgroup.closure ({x, y} : Set G)
    let B : Subgroup G := Subgroup.closure ({y, z} : Set G)
    have hAcomm : IsMulCommutative A := by
      refine Subgroup.isMulCommutative_closure ?_
      rintro a (rfl | rfl) b (rfl | rfl) _
      · exact Commute.refl _
      · exact hxy
      · exact hxy.symm
      · exact Commute.refl _
    have hBcomm : IsMulCommutative B := by
      refine Subgroup.isMulCommutative_closure ?_
      rintro a (rfl | rfl) b (rfl | rfl) _
      · exact Commute.refl _
      · exact hyz
      · exact hyz.symm
      · exact Commute.refl _
    have hyA : y ∈ A := Subgroup.subset_closure (by simp)
    have hyB : y ∈ B := Subgroup.subset_closure (by simp)
    have hinf : A ⊓ B ≠ ⊥ := by
      intro hbot
      exact hy ((Subgroup.eq_bot_iff_forall _).mp hbot y ⟨hyA, hyB⟩)
    have hsup : IsMulCommutative ↥(A ⊔ B) :=
      (Variety.mem_abelian_iff _).mp
        (hG A B ((Variety.mem_abelian_iff _).mpr hAcomm)
          ((Variety.mem_abelian_iff _).mpr hBcomm) hinf)
    have hxsup : x ∈ A ⊔ B := (le_sup_left : A ≤ A ⊔ B) (Subgroup.subset_closure (by simp))
    have hzsup : z ∈ A ⊔ B := (le_sup_right : B ≤ A ⊔ B) (Subgroup.subset_closure (by simp))
    exact (commute_iff_eq _ _).mpr ((isMulCommutative_iff_of_setLike.mp hsup) x hxsup z hzsup)
  · intro hG A B hA hB hinf
    rw [Variety.mem_abelian_iff] at hA hB ⊢
    obtain ⟨⟨y, hyA, hyB⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf
    have hy : y ≠ 1 := fun h ↦ hy1 (Subtype.ext h)
    have hA_le : A ≤ Subgroup.centralizer {y} := fun a ha ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm ha hyA)
    have hB_le : B ≤ Subgroup.centralizer {y} := fun b hb ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hb hyB)
    have hCcomm : IsMulCommutative (Subgroup.centralizer {y}) :=
      _root_.Group.isCommTransitive_iff_centralizer_isMulCommutative.mp hG y hy
    have hCmem : Variety.abelian.Mem ↥(Subgroup.centralizer {y}) :=
      (Variety.mem_abelian_iff _).mpr hCcomm
    exact (Variety.mem_abelian_iff _).mp (hCmem.subgroup_of_le (sup_le hA_le hB_le))

end AbelianBridges

section Permanence

variable {V : Variety}

private lemma mem_comap_of_mem {G H : Type*} [Group G] [Group H] {N : Subgroup H}
    (hN : V.Mem N) (φ : G →* H) (hφ : Function.Injective φ) :
    V.Mem ↥(N.comap φ) := by
  let ψ : ↥(N.comap φ) →* N :=
    { toFun := fun x ↦ ⟨φ x.1, x.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1) }
  refine hN.of_injective ψ fun x y hxy ↦ ?_
  exact Subtype.ext (hφ (congrArg Subtype.val hxy))

/-- Every group belonging to `V` is `V`-transitive. -/
theorem IsVarietyTransitive.of_mem {G : Type*} [Group G] (hG : V.Mem G) :
    IsVarietyTransitive V G :=
  fun A B _ _ _ ↦ hG.subgroup (A ⊔ B)

/-- Every group is `V`-transitive when `V` is not a proper variety. -/
theorem IsVarietyTransitive.of_not_isProper (hV : ¬ V.IsProper) (G : Type*) [Group G] :
    IsVarietyTransitive V G :=
  IsVarietyTransitive.of_mem (Variety.mem_all_of_not_isProper hV G)

/-- `V`-transitivity is inherited along injective group homomorphisms. -/
theorem IsVarietyTransitive.of_injective {G H : Type*} [Group G] [Group H]
    (hH : IsVarietyTransitive V H) (φ : G →* H) (hφ : Function.Injective φ) :
    IsVarietyTransitive V G := by
  intro A B hA hB hinf
  have hAmap : V.Mem ↥(A.map φ) :=
    (Variety.Mem.iff_of_mulEquiv (Subgroup.equivMapOfInjective A φ hφ)).mp hA
  have hBmap : V.Mem ↥(B.map φ) :=
    (Variety.Mem.iff_of_mulEquiv (Subgroup.equivMapOfInjective B φ hφ)).mp hB
  obtain ⟨⟨y, hyA, hyB⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf
  have hinf' : A.map φ ⊓ B.map φ ≠ ⊥ := by
    intro hbot
    have hφy : φ y = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp hbot (φ y) ⟨⟨y, hyA, rfl⟩, ⟨y, hyB, rfl⟩⟩
    exact hy1 (Subtype.ext (hφ (hφy.trans (map_one φ).symm)))
  have hsup : V.Mem ↥(A.map φ ⊔ B.map φ) := hH (A.map φ) (B.map φ) hAmap hBmap hinf'
  rw [← Subgroup.map_sup] at hsup
  exact (Variety.Mem.iff_of_mulEquiv (Subgroup.equivMapOfInjective (A ⊔ B) φ hφ)).mpr hsup

/-- Every subgroup of a `V`-transitive group is `V`-transitive. -/
theorem IsVarietyTransitive.subgroup {G : Type*} [Group G] (hG : IsVarietyTransitive V G)
    (H : Subgroup G) : IsVarietyTransitive V H :=
  hG.of_injective H.subtype Subtype.val_injective

/-- Multiplicatively isomorphic groups have the same `V`-transitivity property. -/
theorem IsVarietyTransitive.iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsVarietyTransitive V G ↔ IsVarietyTransitive V H :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- In a `V`-transitive group, any two maximal `V`-subgroups with nontrivial intersection are
equal. -/
theorem IsVarietyTransitive.eq_of_maximal_of_inf_ne_bot {G : Type*} [Group G]
    (hG : IsVarietyTransitive V G) {M₁ M₂ : Subgroup G}
    (hM₁ : Maximal (fun K : Subgroup G ↦ V.Mem K) M₁)
    (hM₂ : Maximal (fun K : Subgroup G ↦ V.Mem K) M₂)
    (hinf : M₁ ⊓ M₂ ≠ ⊥) : M₁ = M₂ := by
  have hsup : V.Mem ↥(M₁ ⊔ M₂) := hG M₁ M₂ hM₁.prop hM₂.prop hinf
  have h1 : M₁ = M₁ ⊔ M₂ := hM₁.eq_of_le hsup le_sup_left
  have h2 : M₂ = M₁ ⊔ M₂ := hM₂.eq_of_le hsup le_sup_right
  exact h1.trans h2.symm

/-- Every group belonging to `V` is conjugate-separable for `V`. -/
theorem IsConjugateSeparable.of_mem {G : Type*} [Group G] (hG : V.Mem G) :
    IsConjugateSeparable V G := by
  intro M hM
  have htop : M = ⊤ := hM.eq_of_le (hG.subgroup ⊤) le_top
  rw [htop]
  exact TauCeti.IsTISubgroup.top

/-- Every group is conjugate-separable for `V` when `V` is not a proper variety. -/
theorem IsConjugateSeparable.of_not_isProper (hV : ¬ V.IsProper) (G : Type*) [Group G] :
    IsConjugateSeparable V G :=
  IsConjugateSeparable.of_mem (Variety.mem_all_of_not_isProper hV G)

/-- Conjugate-separability for `V` is inherited along injective group homomorphisms. -/
theorem IsConjugateSeparable.of_injective {G H : Type*} [Group G] [Group H]
    (hH : IsConjugateSeparable V H) (φ : G →* H) (hφ : Function.Injective φ) :
    IsConjugateSeparable V G := by
  intro M hM
  have hMmap : V.Mem ↥(M.map φ) :=
    (Variety.Mem.iff_of_mulEquiv (Subgroup.equivMapOfInjective M φ hφ)).mp hM.prop
  obtain ⟨N, hMN, hN⟩ := V.exists_maximal_subgroup_ge hMmap
  have hMle : M ≤ N.comap φ := Subgroup.map_le_iff_le_comap.mp hMN
  have hcomap : V.Mem ↥(N.comap φ) := mem_comap_of_mem hN.prop φ hφ
  have hMeq : M = N.comap φ := hM.eq_of_le hcomap hMle
  rw [hMeq]
  exact (hH N hN).comap φ hφ

/-- Every subgroup of a conjugate-separable group for `V` is conjugate-separable for `V`. -/
theorem IsConjugateSeparable.subgroup {G : Type*} [Group G] (hG : IsConjugateSeparable V G)
    (H : Subgroup G) : IsConjugateSeparable V H :=
  hG.of_injective H.subtype Subtype.val_injective

/-- Multiplicatively isomorphic groups have the same conjugate-separability property for `V`. -/
theorem IsConjugateSeparable.iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsConjugateSeparable V G ↔ IsConjugateSeparable V H :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

end Permanence

section DirectedUnions

variable {V : Variety}

/-- A directed union of `V`-transitive subgroups covering `G` is `V`-transitive. -/
theorem IsVarietyTransitive.of_directed_iSup {G : Type*} [Group G] {ι : Type*} [Nonempty ι]
    {K : ι → Subgroup G} (hd : Directed (· ≤ ·) K) (htop : ⨆ i, K i = ⊤)
    (hK : ∀ i, IsVarietyTransitive V (K i)) : IsVarietyTransitive V G := by
  intro A B hA hB hinf
  obtain ⟨⟨y, hyA, hyB⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf
  have hy_ne : y ≠ 1 := fun h ↦ hy1 (Subtype.ext h)
  have hy_iSup : y ∈ ⨆ i, K i := htop.symm ▸ Subgroup.mem_top y
  obtain ⟨i₀, hyi₀⟩ := (Subgroup.mem_iSup_of_directed hd).mp hy_iSup
  let J := {i : ι // y ∈ K i}
  have : Nonempty J := ⟨⟨i₀, hyi₀⟩⟩
  let S : J → Subgroup G := fun j ↦ (A ⊓ K j.1) ⊔ (B ⊓ K j.1)
  have hdS : Directed (· ≤ ·) S := by
    intro j₁ j₂
    obtain ⟨k, hk₁, hk₂⟩ := hd j₁.1 j₂.1
    refine ⟨⟨k, hk₁ j₁.2⟩, ?_, ?_⟩
    · exact sup_le_sup (inf_le_inf_left A hk₁) (inf_le_inf_left B hk₁)
    · exact sup_le_sup (inf_le_inf_left A hk₂) (inf_le_inf_left B hk₂)
  have hSmem : ∀ j : J, V.Mem ↥(S j) := by
    intro j
    let Aj : Subgroup (K j.1) := A.comap (K j.1).subtype
    let Bj : Subgroup (K j.1) := B.comap (K j.1).subtype
    have hAj : V.Mem Aj := mem_comap_of_mem hA (K j.1).subtype Subtype.val_injective
    have hBj : V.Mem Bj := mem_comap_of_mem hB (K j.1).subtype Subtype.val_injective
    have hinfj : Aj ⊓ Bj ≠ ⊥ := by
      intro hbot
      have hy0 : (⟨y, j.2⟩ : K j.1) = 1 :=
        (Subgroup.eq_bot_iff_forall _).mp hbot ⟨y, j.2⟩ ⟨hyA, hyB⟩
      exact hy_ne (congrArg Subtype.val hy0)
    have hsupj : V.Mem ↥(Aj ⊔ Bj) := hK j.1 Aj Bj hAj hBj hinfj
    have hmap : (Aj ⊔ Bj).map (K j.1).subtype = S j := by
      rw [Subgroup.map_sup, Subgroup.map_comap_eq, Subgroup.map_comap_eq,
        Subgroup.subtype_range, inf_comm (K j.1) A, inf_comm (K j.1) B]
    have heq :=
      (Variety.Mem.iff_of_mulEquiv
        (Subgroup.equivMapOfInjective (Aj ⊔ Bj) (K j.1).subtype Subtype.val_injective)).mp hsupj
    rwa [hmap] at heq
  have hUiSup : V.Mem ↥(⨆ j : J, S j) := Variety.Mem.iSup_of_directed hdS hSmem
  refine hUiSup.subgroup_of_le (sup_le ?_ ?_)
  · intro a ha
    have ha_iSup : a ∈ ⨆ i, K i := htop.symm ▸ Subgroup.mem_top a
    obtain ⟨i₁, hai₁⟩ := (Subgroup.mem_iSup_of_directed hd).mp ha_iSup
    obtain ⟨k, hk₀, hk₁⟩ := hd i₀ i₁
    have hmem : a ∈ S ⟨k, hk₀ hyi₀⟩ :=
      (le_sup_left : A ⊓ K k ≤ S ⟨k, hk₀ hyi₀⟩) ⟨ha, hk₁ hai₁⟩
    exact le_iSup S ⟨k, hk₀ hyi₀⟩ hmem
  · intro b hb
    have hb_iSup : b ∈ ⨆ i, K i := htop.symm ▸ Subgroup.mem_top b
    obtain ⟨i₁, hbi₁⟩ := (Subgroup.mem_iSup_of_directed hd).mp hb_iSup
    obtain ⟨k, hk₀, hk₁⟩ := hd i₀ i₁
    have hmem : b ∈ S ⟨k, hk₀ hyi₀⟩ :=
      (le_sup_right : B ⊓ K k ≤ S ⟨k, hk₀ hyi₀⟩) ⟨hb, hk₁ hbi₁⟩
    exact le_iSup S ⟨k, hk₀ hyi₀⟩ hmem

/-- A countable ascending union of `V`-transitive subgroups covering `G` is `V`-transitive. -/
theorem IsVarietyTransitive.of_monotone_iSup {G : Type*} [Group G] {K : ℕ → Subgroup G}
    (hm : Monotone K) (htop : ⨆ n, K n = ⊤) (hK : ∀ n, IsVarietyTransitive V (K n)) :
    IsVarietyTransitive V G :=
  IsVarietyTransitive.of_directed_iSup hm.directed_le htop hK

/-- **Ascending-union permanence for conjugate-separable groups**: a directed union of subgroups
that are both conjugate-separable for `V` and `V`-transitive is conjugate-separable for `V`. -/
theorem IsConjugateSeparable.of_directed_iSup {G : Type*} [Group G] {ι : Type*} [Nonempty ι]
    {K : ι → Subgroup G} (hd : Directed (· ≤ ·) K) (htop : ⨆ i, K i = ⊤)
    (hCS : ∀ i, IsConjugateSeparable V (K i)) (hVT : ∀ i, IsVarietyTransitive V (K i)) :
    IsConjugateSeparable V G := by
  have hVTG : IsVarietyTransitive V G := IsVarietyTransitive.of_directed_iSup hd htop hVT
  intro M hM
  rw [TauCeti.isTISubgroup_iff]
  intro g x hgM hxM hgxM
  by_contra hx1
  obtain ⟨i₁, hxi₁⟩ :=
    (Subgroup.mem_iSup_of_directed hd).mp (htop.symm ▸ Subgroup.mem_top x)
  obtain ⟨i₂, hgi₂⟩ :=
    (Subgroup.mem_iSup_of_directed hd).mp (htop.symm ▸ Subgroup.mem_top g)
  obtain ⟨i₀, hi₁, hi₂⟩ := hd i₁ i₂
  have hxK : x ∈ K i₀ := hi₁ hxi₁
  have hgK : g ∈ K i₀ := hi₂ hgi₂
  let M₀ : Subgroup (K i₀) := M.comap (K i₀).subtype
  have hM₀_mem : V.Mem M₀ := mem_comap_of_mem hM.prop (K i₀).subtype Subtype.val_injective
  have hM₀_max : Maximal (fun L : Subgroup (K i₀) ↦ V.Mem L) M₀ := by
    refine ⟨hM₀_mem, fun L hL hle ↦ ?_⟩
    let L' : Subgroup G := L.map (K i₀).subtype
    have hL' : V.Mem L' :=
      (Variety.Mem.iff_of_mulEquiv
        (Subgroup.equivMapOfInjective L (K i₀).subtype Subtype.val_injective)).mp hL
    have hxL' : x ∈ L' := ⟨⟨x, hxK⟩, hle hxM, rfl⟩
    have hinf : M ⊓ L' ≠ ⊥ := by
      intro hbot
      exact hx1 ((Subgroup.eq_bot_iff_forall _).mp hbot x ⟨hxM, hxL'⟩)
    have hsup : V.Mem ↥(M ⊔ L') := hVTG M L' hM.prop hL' hinf
    have hMeq : M = M ⊔ L' := hM.eq_of_le hsup le_sup_left
    have hL'le : L' ≤ M := hMeq ▸ le_sup_right
    intro z hz
    exact hL'le ⟨z, hz, rfl⟩
  have hTI : TauCeti.IsTISubgroup M₀ := hCS i₀ M₀ hM₀_max
  let g' : K i₀ := ⟨g, hgK⟩
  let x' : K i₀ := ⟨x, hxK⟩
  have hg'not : g' ∉ M₀ := hgM
  have hx'mem : x' ∈ M₀ := hxM
  have hconj' : g' * x' * g'⁻¹ ∈ M₀ := hgxM
  exact hx1 (congrArg Subtype.val (hTI.eq_one hg'not hx'mem hconj'))

/-- A countable ascending union of subgroups that are both conjugate-separable for `V` and
`V`-transitive is conjugate-separable for `V`. -/
theorem IsConjugateSeparable.of_monotone_iSup {G : Type*} [Group G] {K : ℕ → Subgroup G}
    (hm : Monotone K) (htop : ⨆ n, K n = ⊤) (hCS : ∀ n, IsConjugateSeparable V (K n))
    (hVT : ∀ n, IsVarietyTransitive V (K n)) : IsConjugateSeparable V G :=
  IsConjugateSeparable.of_directed_iSup hm.directed_le htop hCS hVT

end DirectedUnions

section Witnesses

/-- Nontrivial positive witness for `PaperLib.Group.IsConjugateSeparable`: `Multiplicative ℤ` is
conjugate-separable for `PaperLib.Group.Variety.abelian`. -/
theorem isConjugateSeparable_abelian_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ IsConjugateSeparable Variety.abelian (Multiplicative ℤ) :=
  ⟨inferInstance, IsConjugateSeparable.of_mem Variety.mem_abelian_multiplicative_int.2⟩

/-- Nontrivial positive witness for `PaperLib.Group.IsVarietyTransitive`: `Multiplicative ℤ` is
`PaperLib.Group.Variety.abelian`-transitive. -/
theorem isVarietyTransitive_abelian_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ IsVarietyTransitive Variety.abelian (Multiplicative ℤ) :=
  ⟨inferInstance, IsVarietyTransitive.of_mem Variety.mem_abelian_multiplicative_int.2⟩

private lemma not_isCommTransitive_dihedral_four :
    ¬ _root_.Group.IsCommTransitive (DihedralGroup 4) := by
  intro hCT
  have hy : DihedralGroup.r (2 : ZMod 4) ≠ 1 := by decide
  have hxy : Commute (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.r 2) := by
    rw [commute_iff_eq]
    decide
  have hyz : Commute (DihedralGroup.r (2 : ZMod 4)) (DihedralGroup.sr 0) := by
    rw [commute_iff_eq]
    decide
  have hxz : Commute (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.sr 0) :=
    (_root_.Group.isCommTransitive_iff _).mp hCT _ _ _ hy hxy hyz
  have hneq : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
  exact hneq hxz.eq

/-- Nontrivial negative witness for `PaperLib.Group.IsVarietyTransitive`: `DihedralGroup 4` is not
`PaperLib.Group.Variety.abelian`-transitive. -/
theorem not_isVarietyTransitive_abelian_dihedral_four :
    Nontrivial (DihedralGroup 4) ∧ ¬ IsVarietyTransitive Variety.abelian (DihedralGroup 4) := by
  refine ⟨⟨⟨DihedralGroup.r 0, DihedralGroup.r 1, by decide⟩⟩, ?_⟩
  rw [isVarietyTransitive_abelian_iff_isCommTransitive]
  exact not_isCommTransitive_dihedral_four

/-- Nontrivial negative witness for `PaperLib.Group.IsConjugateSeparable`: `DihedralGroup 4` is not
conjugate-separable for `PaperLib.Group.Variety.abelian`. -/
theorem not_isConjugateSeparable_abelian_dihedral_four :
    Nontrivial (DihedralGroup 4) ∧ ¬ IsConjugateSeparable Variety.abelian (DihedralGroup 4) := by
  refine ⟨⟨⟨DihedralGroup.r 0, DihedralGroup.r 1, by decide⟩⟩, ?_⟩
  rw [isConjugateSeparable_abelian_iff_isCSA]
  intro hCSA
  exact not_isCommTransitive_dihedral_four hCSA.isCommTransitive

end Witnesses

end Group

end PaperLib
