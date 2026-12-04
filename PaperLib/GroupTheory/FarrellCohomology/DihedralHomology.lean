module

public import PaperLib.GroupTheory.FarrellCohomology.KleinFourHomology
public import PaperLib.GroupTheory.FarrellCohomology.SmallGroupHomology
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.FarrellCohomology.ExtensionHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups

/-!
# Dihedral Group Homology and Coprime-Index Normal Invariants

Coprime-index normal-subgroup invariants equivalence in group homology, Wall's computation of the
mod-`ℓ` homology of finite dihedral groups `Dₙ` for odd primes `ℓ > 2`, explicit `𝔽₃`-homology
dimension formulas for `D₃ ≅ S₃`, and the Schwermer–Vogtmann lemma on induced maps for
`C₂ ↪ D₃` and `C₃ ↪ D₃`.

## Main declarations

* Coprime-index normal-subgroup invariants and transfer:
  `groupHomology.normalConjMap`, `groupHomology.normalInvariants`,
  `groupHomology.transferTrivial`, `groupHomology.normalInvariantsLinearEquiv`.
* Dihedral group mod-`ℓ` homology (odd prime `ℓ ≠ 2`):
  `groupHomology.dihedralSign`, `groupHomology.dihedralRotations`,
  `groupHomology.dihedralRotationsMulEquiv`, `groupHomology.dihedralRotations_index`,
  `groupHomology.dihedralThreeMulEquivPermFinThree`,
  `groupHomology.dihedralTrivialZModLinearEquivOfDvd`,
  `groupHomology.nontrivial_dihedral_zmod_of_dvd`, `groupHomology.subsingleton_dihedral_zmod`,
  `groupHomology.finrank_dihedral_zmod`, `groupHomology.finrank_dihedral_three_zmodThree`,
  `groupHomology.finrank_perm_fin_three_zmodThree`.
* Schwermer–Vogtmann lemma (`\label{inducedMaps}`, items 1 and 2):
  `groupHomology.map_injective_of_card_two_dihedralThree`,
  `groupHomology.map_injective_of_card_three_dihedralThree`,
  `groupHomology.map_eq_zero_of_card_three_dihedralThree`.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Rep Representation

namespace groupHomology

section NormalInvariants

variable {k : Type u} [CommRing k]

private theorem map_trivial_comp {G₁ G₂ G₃ : Type u} [Group G₁] [Group G₂] [Group G₃]
    (f : G₁ →* G₂) (g : G₂ →* G₃) (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map f (trivialResHom (k := k) f A) q ≫
        groupHomology.map g (trivialResHom (k := k) g A) q =
      groupHomology.map (g.comp f) (trivialResHom (k := k) (g.comp f) A) q := by
  rw [← groupHomology.map_comp]; refine groupHomology.map_congr rfl (LinearMap.ext fun a ↦ ?_) q
  change (trivialResHom (k := k) g A).hom ((trivialResHom (k := k) f A).hom a) =
    (trivialResHom (k := k) (g.comp f) A).hom a
  rw [trivialResHom_hom_apply, trivialResHom_hom_apply, trivialResHom_hom_apply]

private theorem map_trivial_id {G : Type u} [Group G] (f : G →* G) (hf : f = MonoidHom.id G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map f (trivialResHom (k := k) f A) q = 𝟙 (groupHomology (Rep.trivial k G A) q) :=
  (groupHomology.map_congr (B := Rep.trivial k G A) hf
    (LinearMap.ext fun a ↦ trivialResHom_hom_apply (k := k) f A a) q).trans
    (groupHomology.map_id (A := Rep.trivial k G A) (n := q))

private theorem map_trivial_congr {H G : Type u} [Group H] [Group G] {f g : H →* G} (h : f = g)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map f (trivialResHom (k := k) f A) q =
      groupHomology.map g (trivialResHom (k := k) g A) q :=
  groupHomology.map_congr h (LinearMap.ext fun a ↦
    (trivialResHom_hom_apply (k := k) f A a).trans
      (trivialResHom_hom_apply (k := k) g A a).symm) q

private theorem map_mulEquiv_injective {H G : Type u} [Group H] [Group G] (e : H ≃* G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    Function.Injective
      (groupHomology.map e.toMonoidHom (trivialResHom (k := k) e.toMonoidHom A) q) := fun _ _ h ↦
  (trivialMapLinearEquiv (k := k) e A q).injective
    (by simpa only [trivialMapLinearEquiv_apply] using h)

variable {G : Type u} [Group G]

/-- The `k`-linear automorphism of `H_q(N; A)` induced by conjugation by `g : G` on `N ◁ G`. -/
def normalConjMap (N : Subgroup G) [N.Normal] (g : G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology (Rep.trivial k N A) q →ₗ[k] groupHomology (Rep.trivial k N A) q :=
  (groupHomology.map (normalConjAut N g).toMonoidHom
    (trivialResHom (k := k) (normalConjAut N g).toMonoidHom A) q).hom

theorem normalConjMap_def (N : Subgroup G) [N.Normal] (g : G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    normalConjMap (k := k) N g A q =
      (groupHomology.map (normalConjAut N g).toMonoidHom
        (trivialResHom (k := k) (normalConjAut N g).toMonoidHom A) q).hom := by rfl

@[simp, grind =]
theorem normalConjMap_one (N : Subgroup G) [N.Normal]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    normalConjMap (k := k) N 1 A q = LinearMap.id :=
  congrArg ModuleCat.Hom.hom (map_trivial_id (k := k) _ (by ext x; simp) A q)

theorem normalConjMap_mul (N : Subgroup G) [N.Normal] (g h : G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    normalConjMap (k := k) N (g * h) A q =
      (normalConjMap (k := k) N g A q).comp (normalConjMap (k := k) N h A q) := by
  have hmul : (normalConjAut N (g * h)).toMonoidHom =
      (normalConjAut N g).toMonoidHom.comp (normalConjAut N h).toMonoidHom := by
    ext x; simp [mul_assoc]
  exact congrArg ModuleCat.Hom.hom ((map_trivial_congr (k := k) hmul A q).trans
    (map_trivial_comp (k := k) (normalConjAut N h).toMonoidHom
      (normalConjAut N g).toMonoidHom A q).symm)

theorem normalConjMap_mem (N : Subgroup G) [N.Normal] {n : G} (hn : n ∈ N)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    normalConjMap (k := k) N n A q = LinearMap.id := by
  let m : N := ⟨n, hn⟩
  have hconj : (normalConjAut N n).toMonoidHom = (MulAut.conj m).toMonoidHom := by ext x; simp [m]
  have hinner : innerConjHom (Rep.trivial k N A) m =
      trivialResHom (k := k) (MulAut.conj m).toMonoidHom A :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a ↦
      (innerConjHom_hom_apply (Rep.trivial k N A) m a).trans
        (trivialResHom_hom_apply (k := k) (MulAut.conj m).toMonoidHom A a).symm))
  have h1 : groupHomology.map (normalConjAut N n).toMonoidHom
        (trivialResHom (k := k) (normalConjAut N n).toMonoidHom A) q =
      groupHomology.map (MulAut.conj m).toMonoidHom (innerConjHom (Rep.trivial k N A) m) q := by
    rw [hinner]; exact map_trivial_congr (k := k) hconj A q
  exact congrArg ModuleCat.Hom.hom (h1.trans (map_innerConjHom_eq_id (Rep.trivial k N A) m q))

/-- Conjugation maps on `H_q(N; A)` depend only on the coset in `G ⧸ N`. -/
theorem normalConjMap_eq_of_mk_eq (N : Subgroup G) [N.Normal] {g₁ g₂ : G}
    (h : (g₁ : G ⧸ N) = (g₂ : G ⧸ N)) (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    normalConjMap (k := k) N g₁ A q = normalConjMap (k := k) N g₂ A q := by
  have hmem : g₂⁻¹ * g₁ ∈ N := QuotientGroup.eq.1 h.symm
  rw [show g₁ = g₂ * (g₂⁻¹ * g₁) by group, normalConjMap_mul, normalConjMap_mem N hmem,
    LinearMap.comp_id]

/-- The `k`-submodule of `H_q(N; A)` invariant under conjugation by all elements of `G`. -/
def normalInvariants (N : Subgroup G) [N.Normal]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    Submodule k (groupHomology (Rep.trivial k N A) q) :=
  ⨅ g : G, LinearMap.ker (normalConjMap (k := k) N g A q - LinearMap.id)

theorem normalInvariants_def (N : Subgroup G) [N.Normal]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    normalInvariants (k := k) N A q =
      ⨅ g : G, LinearMap.ker (normalConjMap (k := k) N g A q - LinearMap.id) := by rfl

@[simp, grind =]
theorem mem_normalInvariants_iff (N : Subgroup G) [N.Normal]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ)
    (x : groupHomology (Rep.trivial k N A) q) :
    x ∈ normalInvariants (k := k) N A q ↔ ∀ g : G, normalConjMap (k := k) N g A q x = x := by
  simp [normalInvariants, Submodule.mem_iInf, sub_eq_zero]

private def resToTrivialHom (N : Subgroup G) (A : Type u) [AddCommGroup A] [Module k A] :
    Rep.res N.subtype (Rep.trivial k G A) ⟶ Rep.res (MonoidHom.id N) (Rep.trivial k N A) :=
  Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }

private def trivialToResIdHom (N : Subgroup G) (A : Type u) [AddCommGroup A] [Module k A] :
    Rep.trivial k N A ⟶ Rep.res (MonoidHom.id N) (Rep.res N.subtype (Rep.trivial k G A)) :=
  Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }

/-- Transfer morphism `H_q(G; A) ⟶ H_q(N; A)` on trivial representations for a finite-index
subgroup `N ≤ G`. -/
def transferTrivial (N : Subgroup G) [N.FiniteIndex]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology (Rep.trivial k G A) q ⟶ groupHomology (Rep.trivial k N A) q :=
  TauCeti.groupHomology.transfer (Rep.trivial k G A) N q ≫
    groupHomology.map (MonoidHom.id N) (resToTrivialHom (k := k) N A) q

theorem transferTrivial_def (N : Subgroup G) [N.FiniteIndex]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    transferTrivial (k := k) N A q =
      TauCeti.groupHomology.transfer (Rep.trivial k G A) N q ≫
        groupHomology.map (MonoidHom.id N)
          (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
            Rep.res N.subtype (Rep.trivial k G A) ⟶
              Rep.res (MonoidHom.id N) (Rep.trivial k N A)) q := by rfl

/-- Corestriction after transfer on trivial representations equals multiplication by `[G : N]`. -/
theorem transferTrivial_comp_map (N : Subgroup G) [N.FiniteIndex]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    transferTrivial (k := k) N A q ≫
        groupHomology.map N.subtype (trivialResHom (k := k) N.subtype A) q =
      N.index • 𝟙 (groupHomology (Rep.trivial k G A) q) := by
  rw [transferTrivial, Category.assoc]
  have hmap : groupHomology.map (MonoidHom.id N) (resToTrivialHom (k := k) N A) q ≫
      groupHomology.map N.subtype (trivialResHom (k := k) N.subtype A) q =
      groupHomology.map N.subtype (𝟙 (Rep.res N.subtype (Rep.trivial k G A))) q := by
    rw [← groupHomology.map_comp]
    exact groupHomology.map_congr (by ext x; rfl)
      (LinearMap.ext fun a ↦ trivialResHom_hom_apply (k := k) N.subtype A a) q
  rw [hmap]; exact TauCeti.groupHomology.transfer_comp_map_subtype_id (Rep.trivial k G A) N q

/-- Transfer after corestriction on a finite-index normal subgroup `N ◁ G` equals the sum of
conjugation maps over coset representatives of `G ⧸ N`. -/
theorem map_comp_transferTrivial_apply (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [Fintype (G ⧸ N)] (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ)
    (y : groupHomology (Rep.trivial k N A) q) :
    transferTrivial (k := k) N A q
        (groupHomology.map N.subtype (trivialResHom (k := k) N.subtype A) q y) =
      ∑ c : G ⧸ N, normalConjMap (k := k) N c.out A q y := by
  let eInv := groupHomology.map (MonoidHom.id N) (trivialToResIdHom (k := k) N A) q
  let eHom := groupHomology.map (MonoidHom.id N) (resToTrivialHom (k := k) N A) q
  have h1 : groupHomology.map N.subtype (trivialResHom (k := k) N.subtype A) q ≫
      transferTrivial (k := k) N A q =
      eInv ≫ (groupHomology.map N.subtype (𝟙 (Rep.res N.subtype (Rep.trivial k G A))) q ≫
        TauCeti.groupHomology.transfer (Rep.trivial k G A) N q) ≫ eHom := by
    rw [transferTrivial, ← Category.assoc, ← Category.assoc]; congr 1
    rw [← Category.assoc]; congr 1; dsimp only [eInv]; rw [← groupHomology.map_comp]
    exact groupHomology.map_congr (by ext x; rfl)
      (LinearMap.ext fun a ↦ trivialResHom_hom_apply (k := k) N.subtype A a) q
  rw [map_subtype_comp_transfer_eq_sum_conj (k := k) N A q] at h1
  have htot : groupHomology.map N.subtype (trivialResHom (k := k) N.subtype A) q ≫
      transferTrivial (k := k) N A q =
      ∑ c : G ⧸ N, groupHomology.map (normalConjAut N c.out).toMonoidHom
        (trivialResHom (k := k) (normalConjAut N c.out).toMonoidHom A) q := by
    rw [h1, Preadditive.sum_comp, Preadditive.comp_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [eInv, eHom]; rw [← groupHomology.map_comp, ← groupHomology.map_comp]
    exact groupHomology.map_congr (by ext x; rfl) (LinearMap.ext fun a ↦
      (trivialResHom_hom_apply (k := k) (normalConjAut N c.out).toMonoidHom A a).symm) q
  simpa [normalConjMap] using ConcreteCategory.congr_hom htot y

/-- If `N ◁ G` has finite index which is a unit in `k`, transfer and corestriction yield a
`k`-linear equivalence between `H_q(G; A)` and the `(G ⧸ N)`-invariants of `H_q(N; A)`. -/
def normalInvariantsLinearEquiv (N : Subgroup G) [N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) (hu : IsUnit (N.index : k)) :
    groupHomology (Rep.trivial k G A) q ≃ₗ[k] normalInvariants (k := k) N A q := by
  let invIdx : k := ↑hu.unit⁻¹
  have hinv_smul {M : Type u} [AddCommGroup M] [Module k M] (x : M) :
      invIdx • (N.index • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, show invIdx * (N.index : k) = 1 from hu.val_inv_mul,
      one_smul]
  let iMap := (groupHomology.map N.subtype (trivialResHom (k := k) N.subtype A) q).hom
  let tMap := (transferTrivial (k := k) N A q).hom
  have hti (x : groupHomology (Rep.trivial k G A) q) : iMap (tMap x) = N.index • x := by
    simpa [iMap, tMap] using ConcreteCategory.congr_hom (transferTrivial_comp_map (k := k) N A q) x
  have hmem (x : groupHomology (Rep.trivial k G A) q) :
      tMap x ∈ normalInvariants (k := k) N A q := by
    rw [mem_normalInvariants_iff]; intro g
    let y : groupHomology (Rep.trivial k N A) q := invIdx • tMap x
    rw [show x = iMap y by dsimp only [y]; rw [map_smul, hti, hinv_smul],
      map_comp_transferTrivial_apply (k := k) N A q y, map_sum]
    refine Finset.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) (by simp) fun c _ ↦ ?_
    rw [← LinearMap.comp_apply, ← normalConjMap_mul]
    refine congrFun (congrArg DFunLike.coe (normalConjMap_eq_of_mk_eq (k := k) N ?_ A q)) y
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']; rfl
  refine LinearEquiv.ofLinearMap (tMap.codRestrict (normalInvariants (k := k) N A q) hmem)
    (invIdx • (iMap.comp (normalInvariants (k := k) N A q).subtype)) ?_ ?_
  · ext ⟨y, hy⟩; change tMap (invIdx • iMap y) = y
    rw [map_smul, map_comp_transferTrivial_apply (k := k) N A q y,
      Finset.sum_congr rfl fun c _ ↦ (mem_normalInvariants_iff (k := k) N A q y).1 hy c.out,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index, hinv_smul]
  · ext x; change invIdx • iMap (tMap x) = x; rw [hti, hinv_smul]

end NormalInvariants

section DihedralHomology

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; interval_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem cyclicTwo_eq_one_or (x : CyclicTwo) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rcases zmod2_cases (Multiplicative.toAdd x) with h | h
  · exact Or.inl (hx.trans (h ▸ rfl))
  · exact Or.inr (hx.trans (h ▸ rfl))

private theorem cyclicTwo_one_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : CyclicTwo) := by decide

/-- Parity homomorphism `DihedralGroup n →* CyclicTwo` sending rotations to `1` and reflections to
the nontrivial element. -/
def dihedralSign (n : ℕ) : DihedralGroup n →* CyclicTwo where
  toFun | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' := by
    rintro (a | a) (b | b)
    · rfl
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · exact (show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 by
        decide).symm

theorem dihedralSign_def (n : ℕ) (x : DihedralGroup n) :
    dihedralSign n x = match x with
      | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => Multiplicative.ofAdd (1 : ZMod 2) := by rfl

@[simp, grind =]
theorem dihedralSign_r (n : ℕ) (i : ZMod n) : dihedralSign n (DihedralGroup.r i) = 1 := by rfl

@[simp, grind =]
theorem dihedralSign_sr (n : ℕ) (i : ZMod n) :
    dihedralSign n (DihedralGroup.sr i) = Multiplicative.ofAdd (1 : ZMod 2) := by rfl

/-- The normal cyclic rotation subgroup `Cₙ ◁ Dₙ` of `DihedralGroup n`. -/
def dihedralRotations (n : ℕ) : Subgroup (DihedralGroup n) := (dihedralSign n).ker

theorem dihedralRotations_def (n : ℕ) : dihedralRotations n = (dihedralSign n).ker := by rfl

@[simp, grind =]
theorem mem_dihedralRotations_iff (n : ℕ) (x : DihedralGroup n) :
    x ∈ dihedralRotations n ↔ ∃ i : ZMod n, x = DihedralGroup.r i := by
  rcases x with i | i
  · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd (h : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne,
      fun ⟨_, hj⟩ ↦ by cases hj⟩

/-- The rotation subgroup `dihedralRotations n` is normal in `DihedralGroup n`. -/
instance instNormalDihedralRotations (n : ℕ) : (dihedralRotations n).Normal :=
  (dihedralSign n).normal_ker

/-- Canonical group isomorphism between `dihedralRotations n` and `Multiplicative (ZMod n)`. -/
def dihedralRotationsMulEquiv (n : ℕ) : dihedralRotations n ≃* Multiplicative (ZMod n) where
  toFun
    | ⟨DihedralGroup.r i, _⟩ => Multiplicative.ofAdd i
    | ⟨DihedralGroup.sr _, h⟩ => absurd (h : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne
  invFun x := ⟨DihedralGroup.r (Multiplicative.toAdd x), rfl⟩
  left_inv := by
    rintro ⟨i | i, hi⟩
    · rfl
    · exact absurd (hi : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne
  right_inv _ := rfl
  map_mul' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · rfl
    · exact absurd (hb : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne
    · exact absurd (ha : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne
    · exact absurd (ha : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne

/-- The rotation subgroup `dihedralRotations n` has index `2` in `DihedralGroup n`. -/
theorem dihedralRotations_index (n : ℕ) : (dihedralRotations n).index = 2 := by
  have hsurj : Function.Surjective (dihedralSign n) := fun y ↦ by
    rcases cyclicTwo_eq_one_or y with rfl | rfl
    · exact ⟨DihedralGroup.r 0, rfl⟩
    · exact ⟨DihedralGroup.sr 0, rfl⟩
  rw [dihedralRotations, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
  simp only [Subgroup.mem_top, Nat.card_eq_fintype_card, Fintype.card_subtype_true]; decide

private theorem dihedralRotations_normalConjAut_sr (n : ℕ) (j : ZMod n) :
    (normalConjAut (dihedralRotations n) (DihedralGroup.sr j)).toMonoidHom =
      (dihedralRotationsMulEquiv n).symm.toMonoidHom.comp
        ((MulEquiv.inv (Multiplicative (ZMod n))).toMonoidHom.comp
          (dihedralRotationsMulEquiv n).toMonoidHom) := by
  ext ⟨x | x, hx⟩
  · change (normalConjAut (dihedralRotations n) (DihedralGroup.sr j) ⟨DihedralGroup.r x, hx⟩ :
      DihedralGroup n) = DihedralGroup.r (-x)
    rw [normalConjAut_coe]; simp [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr]
  · exact absurd (hx : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne

private theorem dihedralRotations_normalConjAut_r (n : ℕ) (j : ZMod n) :
    (normalConjAut (dihedralRotations n) (DihedralGroup.r j)).toMonoidHom =
      MonoidHom.id (dihedralRotations n) := by
  ext ⟨x | x, hx⟩
  · change (normalConjAut (dihedralRotations n) (DihedralGroup.r j) ⟨DihedralGroup.r x, hx⟩ :
      DihedralGroup n) = DihedralGroup.r x
    rw [normalConjAut_coe]; simp [DihedralGroup.r_mul_r, DihedralGroup.inv_r]
  · exact absurd (hx : Multiplicative.ofAdd (1 : ZMod 2) = 1) cyclicTwo_one_ne

private theorem dihedralRotations_normalConjMap_sr {k : Type} [CommRing k]
    {n : ℕ} (hn : 0 < n) (j : ZMod n) (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    normalConjMap (k := k) (dihedralRotations n) (DihedralGroup.sr j) A q =
      (if q % 4 = 0 ∨ q % 4 = 3 then (1 : k) else -1) • LinearMap.id := by
  have : NeZero n := ⟨hn.ne'⟩
  let e := dihedralRotationsMulEquiv n
  let conjHom := (normalConjAut (dihedralRotations n) (DihedralGroup.sr j)).toMonoidHom
  have hmap : groupHomology.map conjHom (trivialResHom (k := k) conjHom A) q =
      (if q % 4 = 0 ∨ q % 4 = 3 then (1 : k) else -1) •
        𝟙 (groupHomology (Rep.trivial k (dihedralRotations n) A) q) := by
    calc groupHomology.map conjHom (trivialResHom (k := k) conjHom A) q
        = groupHomology.map e.toMonoidHom (trivialResHom (k := k) _ A) q ≫
            groupHomology.map (MulEquiv.inv (Multiplicative (ZMod n))).toMonoidHom
              (trivialResHom (k := k) _ A) q ≫
            groupHomology.map e.symm.toMonoidHom (trivialResHom (k := k) _ A) q := by
          rw [map_trivial_comp, map_trivial_comp]
          exact map_trivial_congr (k := k) (dihedralRotations_normalConjAut_sr n j) A q
      _ = (if q % 4 = 0 ∨ q % 4 = 3 then (1 : k) else -1) •
            𝟙 (groupHomology (Rep.trivial k (dihedralRotations n) A) q) := by
          rw [map_inv_cyclic (k := k) (G := Multiplicative (ZMod n)) A q, Linear.smul_comp,
            Category.id_comp, Linear.comp_smul, map_trivial_comp,
            map_trivial_id (k := k) _ (by ext x; simp) A q]
  exact congrArg ModuleCat.Hom.hom hmap

private theorem isUnit_two_zmod_of_odd_prime {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    IsUnit (2 : ZMod ℓ) :=
  (ZMod.isUnit_iff_coprime 2 ℓ).2
    (((Nat.Prime.coprime_iff_not_dvd ‹Fact ℓ.Prime›.out).2 fun hdvd ↦
      hℓ2 ((Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left ‹Fact ℓ.Prime›.out.ne_one)).symm)

private theorem natCard_multiplicative_zmod (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)

/-- For an odd prime `ℓ ≠ 2` and `n ≥ 1`, the mod-`ℓ` homology `H_q(Dₙ; 𝔽_ℓ)` is linearly
equivalent to `ZMod ℓ` whenever `q = 0` or both `ℓ ∣ n` and `q ≡ 0, 3 (mod 4)`. -/
def dihedralTrivialZModLinearEquivOfDvd {n ℓ : ℕ} (hn : 0 < n) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (q : ℕ) (hq : q = 0 ∨ (ℓ ∣ n ∧ (q % 4 = 0 ∨ q % 4 = 3))) :
    groupHomology (Rep.trivial (ZMod ℓ) (DihedralGroup n) (ZMod ℓ)) q ≃ₗ[ZMod ℓ] ZMod ℓ := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hmod : q % 4 = 0 ∨ q % 4 = 3 := hq.elim (fun h0 ↦ Or.inl (by simp [h0])) And.right
  have hidx : (dihedralRotations n).index = 2 := dihedralRotations_index n
  have : (dihedralRotations n).FiniteIndex := ⟨by omega⟩
  have : Fintype (DihedralGroup n ⧸ dihedralRotations n) := Fintype.ofFinite _
  have hu : IsUnit ((dihedralRotations n).index : ZMod ℓ) :=
    hidx ▸ isUnit_two_zmod_of_odd_prime hℓ2
  have htop : normalInvariants (k := ZMod ℓ) (dihedralRotations n) (ZMod ℓ) q = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_normalInvariants_iff]; rintro (j | j)
    · rw [show normalConjMap (k := ZMod ℓ) (dihedralRotations n) (DihedralGroup.r j) (ZMod ℓ) q =
        LinearMap.id from congrArg ModuleCat.Hom.hom
          (map_trivial_id (k := ZMod ℓ) _ (dihedralRotations_normalConjAut_r n j) (ZMod ℓ) q)]; rfl
    · rw [dihedralRotations_normalConjMap_sr hn j]; simp [hmod]
  let e1 := (normalInvariantsLinearEquiv (k := ZMod ℓ) (dihedralRotations n) (ZMod ℓ) q hu).trans
    ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)
  let e2 := trivialMapLinearEquiv (k := ZMod ℓ) (dihedralRotationsMulEquiv n) (ZMod ℓ) q
  by_cases hq0 : q = 0
  · subst hq0; exact e1.trans (e2.trans (H0TrivialLinearEquiv (Multiplicative (ZMod n)) (ZMod ℓ)))
  · have hcard : ℓ ∣ Nat.card (Multiplicative (ZMod n)) := by
      rw [natCard_multiplicative_zmod]; exact (hq.resolve_left hq0).1
    exact e1.trans (e2.trans (cyclicTrivialZModLinearEquiv ℓ hcard q))

/-- Non-vacuity witness: for an odd prime `ℓ ≠ 2` dividing `n ≥ 1`, `H_q(Dₙ; 𝔽_ℓ)` is nontrivial in
every degree `q ≡ 0, 3 (mod 4)`. -/
theorem nontrivial_dihedral_zmod_of_dvd {n ℓ : ℕ} (hn : 0 < n) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hdvd : ℓ ∣ n) (q : ℕ) (hq : q % 4 = 0 ∨ q % 4 = 3) :
    Nontrivial (groupHomology (Rep.trivial (ZMod ℓ) (DihedralGroup n) (ZMod ℓ)) q) :=
  (dihedralTrivialZModLinearEquivOfDvd hn hℓ2 q (Or.inr ⟨hdvd, hq⟩)).toEquiv.nontrivial

/-- For an odd prime `ℓ ≠ 2` and `n ≥ 1`, `H_q(Dₙ; 𝔽_ℓ)` vanishes whenever `q > 0` and either
`ℓ ∤ n` or `q ≡ 1, 2 (mod 4)`. -/
theorem subsingleton_dihedral_zmod {n ℓ : ℕ} (hn : 0 < n) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (q : ℕ) (hq : 0 < q) (h : ¬ ℓ ∣ n ∨ (q % 4 = 1 ∨ q % 4 = 2)) :
    Subsingleton (groupHomology (Rep.trivial (ZMod ℓ) (DihedralGroup n) (ZMod ℓ)) q) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hidx : (dihedralRotations n).index = 2 := dihedralRotations_index n
  have : (dihedralRotations n).FiniteIndex := ⟨by omega⟩
  have : Fintype (DihedralGroup n ⧸ dihedralRotations n) := Fintype.ofFinite _
  have hu2 : IsUnit (2 : ZMod ℓ) := isUnit_two_zmod_of_odd_prime hℓ2
  refine (normalInvariantsLinearEquiv (k := ZMod ℓ) (dihedralRotations n) (ZMod ℓ) q
    (hidx ▸ hu2)).toEquiv.subsingleton_congr.2 ?_
  rcases h with hndvd | hmod
  · have hcard : ¬ ℓ ∣ Nat.card (dihedralRotations n) := by
      rw [Nat.card_congr (dihedralRotationsMulEquiv n).toEquiv, natCard_multiplicative_zmod]
      exact hndvd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hsub : Subsingleton (groupHomology (Rep.trivial (ZMod ℓ) (dihedralRotations n) (ZMod ℓ))
        (m + 1)) := (hasTrivialHomology_def _ _).1 (hasTrivialHomology_zmod_of_not_dvd hcard) m
    exact inferInstance
  · refine subsingleton_of_forall_eq 0 fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    have hfix := (mem_normalInvariants_iff (k := ZMod ℓ) (dihedralRotations n) (ZMod ℓ) q x).1
      hx (DihedralGroup.sr 0)
    rw [dihedralRotations_normalConjMap_sr hn 0] at hfix
    have hnot : ¬ (q % 4 = 0 ∨ q % 4 = 3) := by omega
    simp only [hnot, ↓reduceIte, neg_smul, one_smul] at hfix
    have h2x : (2 : ZMod ℓ) • x = 0 := by
      rw [show (2 : ZMod ℓ) = 1 + 1 by ring, add_smul, one_smul]
      exact eq_neg_iff_add_eq_zero.1 hfix.symm
    have h0 := congrArg (fun z ↦ (↑hu2.unit⁻¹ : ZMod ℓ) • z) h2x
    rwa [smul_smul, hu2.val_inv_mul, one_smul, smul_zero] at h0

/-- For an odd prime `ℓ ≠ 2` and `n ≥ 1`, `dim_{𝔽_ℓ} H_q(Dₙ; 𝔽_ℓ) = 1` when `q = 0` or both
`ℓ ∣ n` and `q ≡ 0, 3 (mod 4)`, and `0` otherwise. -/
theorem finrank_dihedral_zmod {n ℓ : ℕ} (hn : 0 < n) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (q : ℕ) :
    Module.finrank (ZMod ℓ) (groupHomology (Rep.trivial (ZMod ℓ) (DihedralGroup n) (ZMod ℓ)) q) =
      if q = 0 ∨ (ℓ ∣ n ∧ (q % 4 = 0 ∨ q % 4 = 3)) then 1 else 0 := by
  split_ifs with h
  · rw [(dihedralTrivialZModLinearEquivOfDvd hn hℓ2 q h).finrank_eq, Module.finrank_self]
  · have hq : 0 < q := by by_contra h0; exact h (Or.inl (by omega))
    have := subsingleton_dihedral_zmod hn hℓ2 q hq
      (if hd : ℓ ∣ n then Or.inr (by omega) else Or.inl hd)
    exact Module.finrank_zero_of_subsingleton

/-- Explicit group isomorphism `D₃ ≃* S₃` (`DihedralGroup 3 ≃* Equiv.Perm (Fin 3)`). -/
def dihedralThreeMulEquivPermFinThree : DihedralGroup 3 ≃* Equiv.Perm (Fin 3) :=
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  { toFun := fun | DihedralGroup.r i => c ^ i.val | DihedralGroup.sr i => s * c ^ i.val
    invFun := fun p ↦
      if p = 1 then DihedralGroup.r 0 else if p = c then DihedralGroup.r 1
      else if p = c ^ 2 then DihedralGroup.r 2 else if p = s then DihedralGroup.sr 0
      else if p = s * c then DihedralGroup.sr 1 else DihedralGroup.sr 2
    left_inv := by decide, right_inv := by decide, map_mul' := by decide }

/-- Mod-3 homology dimensions of `D₃`: `dim_{𝔽₃} H_q(D₃; 𝔽₃) = 1` if `q ≡ 0, 3 (mod 4)`, else `0`.
-/
theorem finrank_dihedral_three_zmodThree (q : ℕ) :
    Module.finrank (ZMod 3) (groupHomology (Rep.trivial (ZMod 3) (DihedralGroup 3) (ZMod 3)) q) =
      if q % 4 = 0 ∨ q % 4 = 3 then 1 else 0 := by
  rw [finrank_dihedral_zmod (n := 3) (ℓ := 3) (by decide) (by decide) q]; congr 1
  exact propext ⟨fun h1 ↦ by rcases h1 with rfl | ⟨_, hm⟩ <;> omega, fun h2 ↦ Or.inr ⟨dvd_rfl, h2⟩⟩

/-- Mod-3 homology dimensions of `S₃`: `dim_{𝔽₃} H_q(S₃; 𝔽₃) = 1` if `q ≡ 0, 3 (mod 4)`, else `0`.
-/
theorem finrank_perm_fin_three_zmodThree (q : ℕ) :
    Module.finrank (ZMod 3)
        (groupHomology (Rep.trivial (ZMod 3) (Equiv.Perm (Fin 3)) (ZMod 3)) q) =
      if q % 4 = 0 ∨ q % 4 = 3 then 1 else 0 :=
  ((trivialMapLinearEquiv (k := ZMod 3) dihedralThreeMulEquivPermFinThree.symm (ZMod 3)
    q).finrank_eq).trans (finrank_dihedral_three_zmodThree q)

end DihedralHomology

section SchwermerVogtmannDihedral

private def mulEquivCyclicTwoOfCardTwo {C : Type} [Group C] (hC : Nat.card C = 2) :
    CyclicTwo ≃* C := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega); have : Fintype C := Fintype.ofFinite C
  have hCcard : Fintype.card C = 2 := by simpa [Nat.card_eq_fintype_card] using hC
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  let c : C := Classical.choose (exists_ne (1 : C))
  have hc : c ≠ 1 := Classical.choose_spec (exists_ne (1 : C))
  have hc_univ : ({c, (1 : C)} : Finset C) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hc, hCcard])
  have hc_mul : c * c = 1 := by
    rcases Finset.mem_insert.1 (hc_univ.symm ▸ Finset.mem_univ (c * c)) with h | h
    · exact absurd (mul_left_cancel (h.trans (mul_one c).symm)) hc
    · exact Finset.mem_singleton.1 h
  let g2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
  exact {
    toFun := fun x ↦ if x = 1 then 1 else c
    invFun := fun x ↦ if x = 1 then 1 else g2
    left_inv := fun x ↦ by rcases cyclicTwo_eq_one_or x with rfl | rfl <;> simp [hc, g2]
    right_inv := fun x ↦ by
      have hx : x ∈ ({c, (1 : C)} : Finset C) := hc_univ.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hc, g2]
    map_mul' := fun x y ↦ by
      have hg2_mul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      rcases cyclicTwo_eq_one_or x with rfl | rfl <;> rcases cyclicTwo_eq_one_or y with rfl | rfl
        <;> simp [hc_mul, hg2_mul] }

/-- Any injective homomorphism from an order-2 group into a group isomorphic to `D₃ ≅ S₃` induces
an injection on group homology with arbitrary trivial coefficients in every degree. -/
theorem map_injective_of_card_two_dihedralThree {k : Type} [CommRing k]
    {C D : Type} [Group C] [Group D]
    (hC : Nat.card C = 2) (eD : D ≃* DihedralGroup 3)
    (i : C →* D) (hi : Function.Injective i)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    Function.Injective (groupHomology.map i (trivialResHom (k := k) i A) q) := by
  let eC := mulEquivCyclicTwoOfCardTwo hC
  let g2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
  refine map_injective_of_leftInverse (k := k) i
    (eC.toMonoidHom.comp ((dihedralSign 3).comp eD.toMonoidHom)) ?_ A q
  ext x; rcases cyclicTwo_eq_one_or (eC.symm x) with hx | hx
  · simp [show x = 1 from eC.symm.injective (hx.trans (map_one eC.symm).symm)]
  · have hxg : x = eC g2 := eC.symm.injective (by simp [hx, g2])
    subst hxg
    have hsq : (eD (i (eC g2))) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_pow, show g2 ^ 2 = 1 by decide, map_one, map_one, map_one]
    have hne : eD (i (eC g2)) ≠ 1 := fun h ↦ cyclicTwo_one_ne <|
      eC.injective (hi (eD.injective (h.trans (map_one eD).symm) |>.trans
        (map_one i).symm) |>.trans (map_one eC).symm)
    have hsr : dihedralSign 3 (eD (i (eC g2))) = g2 := by
      rcases hval : eD (i (eC g2)) with a | a
      · exfalso; rw [hval] at hsq hne
        fin_cases a <;> first | exact hne rfl | exact absurd hsq (by decide)
      · rfl
    change eC (dihedralSign 3 (eD (i (eC g2)))) = eC g2; rw [hsr]

private theorem range_eq_dihedralRotations_of_card_three {C : Type} [Group C]
    (hC : Nat.card C = 3) (j : C →* DihedralGroup 3) (hj : Function.Injective j) :
    j.range = dihedralRotations 3 := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega); have : Fintype C := Fintype.ofFinite C
  have hle : j.range ≤ dihedralRotations 3 := by
    rintro _ ⟨x, rfl⟩
    have hx3 : x ^ 3 = 1 := by
      have h1 := pow_card_eq_one (x := x); rwa [← Nat.card_eq_fintype_card, hC] at h1
    have hcube : j x ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
    rcases hx : j x with a | a
    · exact (mem_dihedralRotations_iff 3 _).2 ⟨a, rfl⟩
    · rw [hx, pow_succ, pow_two, DihedralGroup.sr_mul_self, one_mul] at hcube; cases hcube
  apply Subgroup.eq_of_le_of_card_ge hle
  have hcardR : Nat.card (dihedralRotations 3) = 3 := by
    rw [Nat.card_congr (dihedralRotationsMulEquiv 3).toEquiv, natCard_multiplicative_zmod]
  have hcardJ : Nat.card j.range = 3 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hj).toEquiv.symm, hC]
  omega

private theorem map_card_three_dihedralThree_factor {k : Type} [CommRing k]
    {C D : Type} [Group C] [Group D]
    (hC : Nat.card C = 3) (eD : D ≃* DihedralGroup 3)
    (i : C →* D) (hi : Function.Injective i)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    ∃ eR : C ≃* dihedralRotations 3,
      groupHomology.map i (trivialResHom (k := k) i A) q =
        groupHomology.map eR.toMonoidHom (trivialResHom (k := k) eR.toMonoidHom A) q ≫
        groupHomology.map (dihedralRotations 3).subtype
          (trivialResHom (k := k) (dihedralRotations 3).subtype A) q ≫
        groupHomology.map eD.symm.toMonoidHom (trivialResHom (k := k) eD.symm.toMonoidHom A) q := by
  let j : C →* DihedralGroup 3 := eD.toMonoidHom.comp i
  have hj : Function.Injective j := eD.injective.comp hi
  refine ⟨(MonoidHom.ofInjective hj).trans
    (MulEquiv.subgroupCongr (range_eq_dihedralRotations_of_card_three hC j hj)), ?_⟩
  rw [map_trivial_comp, map_trivial_comp]
  exact map_trivial_congr (k := k) (by ext x; change i x = eD.symm (j x); simp [j]) A q

/-- Any injective homomorphism from an order-3 group into a group isomorphic to `D₃ ≅ S₃` induces
an injection on group homology with arbitrary trivial coefficients in every degree
`q ≡ 0, 3 (mod 4)`. -/
theorem map_injective_of_card_three_dihedralThree {k : Type} [CommRing k]
    {C D : Type} [Group C] [Group D]
    (hC : Nat.card C = 3) (eD : D ≃* DihedralGroup 3)
    (i : C →* D) (hi : Function.Injective i)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) (hq : q % 4 = 0 ∨ q % 4 = 3) :
    Function.Injective (groupHomology.map i (trivialResHom (k := k) i A) q) := by
  rcases q with _ | m
  · exact map_zero_trivial_injective (k := k) i A
  · classical
    obtain ⟨eR, hcomp⟩ := map_card_three_dihedralThree_factor (k := k) hC eD i hi A (m + 1)
    rw [hcomp]
    refine (map_mulEquiv_injective (k := k) eD.symm A (m + 1)).comp
      (Function.Injective.comp ?_ (map_mulEquiv_injective (k := k) eR A (m + 1)))
    have hidx : (dihedralRotations 3).index = 2 := dihedralRotations_index 3
    have : (dihedralRotations 3).FiniteIndex := ⟨by omega⟩
    have : Fintype (DihedralGroup 3 ⧸ dihedralRotations 3) := Fintype.ofFinite _
    have hcardR : Nat.card (dihedralRotations 3) = 3 := by
      rw [Nat.card_congr (dihedralRotationsMulEquiv 3).toEquiv, natCard_multiplicative_zmod]
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    have htr := map_comp_transferTrivial_apply (k := k) (dihedralRotations 3) A (m + 1) y
    have hy' : (groupHomology.map (dihedralRotations 3).subtype
        (trivialResHom (k := k) (dihedralRotations 3).subtype A) (m + 1)) y = 0 := hy
    rw [hy', map_zero] at htr
    have hfix (g : DihedralGroup 3) :
        normalConjMap (k := k) (dihedralRotations 3) g A (m + 1) y = y := by
      rcases g with a | a
      · rw [show normalConjMap (k := k) (dihedralRotations 3) (DihedralGroup.r a) A (m + 1) =
          LinearMap.id from congrArg ModuleCat.Hom.hom
            (map_trivial_id (k := k) _ (dihedralRotations_normalConjAut_r 3 a) A (m + 1))]; rfl
      · rw [dihedralRotations_normalConjMap_sr (n := 3) (by decide) a A (m + 1)]; simp [hq]
    have h2y : 2 • y = 0 := by
      have hsum : ∑ c : DihedralGroup 3 ⧸ dihedralRotations 3,
          normalConjMap (k := k) (dihedralRotations 3) c.out A (m + 1) y = 2 • y := by
        rw [Finset.sum_congr rfl fun c _ ↦ hfix c.out, Finset.sum_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card]; exact congrArg (· • y) hidx
      exact hsum.symm.trans htr.symm
    have h3y : 3 • y = 0 := by
      have h := groupHomology.natCard_nsmul_eq_zero y; rwa [hcardR] at h
    have h32 : 3 • y = 2 • y + y := succ_nsmul y 2
    rw [h3y, h2y, zero_add] at h32; exact h32.symm

/-- Any injective homomorphism from an order-3 group into a group isomorphic to `D₃ ≅ S₃` induces
the zero map on group homology with arbitrary trivial coefficients in every degree
`q ≡ 1, 2 (mod 4)`. -/
theorem map_eq_zero_of_card_three_dihedralThree {k : Type} [CommRing k]
    {C D : Type} [Group C] [Group D]
    (hC : Nat.card C = 3) (eD : D ≃* DihedralGroup 3)
    (i : C →* D) (hi : Function.Injective i)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) (hq : q % 4 = 1 ∨ q % 4 = 2) :
    groupHomology.map i (trivialResHom (k := k) i A) q = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  obtain ⟨eR, hcomp⟩ := map_card_three_dihedralThree_factor (k := k) hC eD i hi A (m + 1)
  rw [hcomp]
  suffices hsub : groupHomology.map (dihedralRotations 3).subtype
      (trivialResHom (k := k) (dihedralRotations 3).subtype A) (m + 1) = 0 by
    rw [hsub, Limits.zero_comp, Limits.comp_zero]
  have hcardR : Nat.card (dihedralRotations 3) = 3 := by
    rw [Nat.card_congr (dihedralRotationsMulEquiv 3).toEquiv, natCard_multiplicative_zmod]
  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  change groupHomology.map (dihedralRotations 3).subtype
      (trivialResHom (k := k) (dihedralRotations 3).subtype A) (m + 1) y = 0
  let srConj := (normalConjAut (dihedralRotations 3) (DihedralGroup.sr 0)).toMonoidHom
  have heq : groupHomology.map srConj (trivialResHom (k := k) srConj A) (m + 1) ≫
      groupHomology.map (dihedralRotations 3).subtype (trivialResHom (k := k) _ A) (m + 1) =
      groupHomology.map (dihedralRotations 3).subtype (trivialResHom (k := k) _ A) (m + 1) := by
    rw [map_trivial_comp]
    exact (map_trivial_congr (k := k) (by ext x; simp [srConj]) A (m + 1)).trans
      (map_eq_of_conj_trivial (k := k) (dihedralRotations 3).subtype (DihedralGroup.sr 0) A (m + 1))
  have hneg := ConcreteCategory.congr_hom heq y
  have hsr := congrArg (fun f ↦ f y)
    (dihedralRotations_normalConjMap_sr (k := k) (n := 3) (by decide) 0 A (m + 1))
  have hnot : ¬ ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 3) := by omega
  simp only [hnot, ↓reduceIte, neg_smul, one_smul] at hsr
  have hsr' : normalConjMap (k := k) (dihedralRotations 3) (DihedralGroup.sr 0) A (m + 1) y = -y :=
    hsr
  change groupHomology.map (dihedralRotations 3).subtype (trivialResHom (k := k) _ A) (m + 1)
      (normalConjMap (k := k) (dihedralRotations 3) (DihedralGroup.sr 0) A (m + 1) y) = _ at hneg
  rw [hsr', map_neg] at hneg
  set z := groupHomology.map (dihedralRotations 3).subtype (trivialResHom (k := k) _ A) (m + 1) y
  have h2z : 2 • z = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.1 hneg.symm
  have h3z : 3 • z = 0 := by
    have h3y : 3 • y = 0 := by have h := groupHomology.natCard_nsmul_eq_zero y; rwa [hcardR] at h
    change 3 • (groupHomology.map (dihedralRotations 3).subtype
      (trivialResHom (k := k) _ A) (m + 1) y) = 0
    rw [← map_nsmul, h3y, map_zero]
  have h32 : 3 • z = 2 • z + z := succ_nsmul z 2
  rw [h3z, h2z, zero_add] at h32; exact h32.symm

end SchwermerVogtmannDihedral

end groupHomology
