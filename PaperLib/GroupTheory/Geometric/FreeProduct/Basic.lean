module

public import PaperLib.GroupTheory.Quotient.NormalClosure
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.GroupTheory.CoprodI

import PaperLib.GroupTheory.SmallCancellation.FreeProduct
import TauCeti.GroupTheory.CoprodI

/-!
# Free Products of Groups: Internal Characterizations and Factor Retractions

Develops binary (`Monoid.Coprod`) and indexed (`Monoid.CoprodI`) internal free products,
structural equivalences, categorical coproducts in `GrpCat`, reduced-word uniqueness, factor
retractions, congruence extension, factor normal-closure quotients, and `[Nontrivial]` witnesses.

## Main declarations

* `PaperLib.Monoid.Coprod.IsInternal`, `PaperLib.Monoid.Coprod.IsInternal.mulEquiv`,
  `PaperLib.Monoid.Coprod.IsInternal.of_mulEquiv`, `PaperLib.Monoid.Coprod.IsInternal.comm`,
  `PaperLib.Monoid.Coprod.IsInternal.sup_eq_top`, `PaperLib.Monoid.Coprod.IsInternal.disjoint`,
  `PaperLib.Monoid.Coprod.IsInternal.map_mulEquiv`, `PaperLib.Monoid.Coprod.IsInternal.conj`,
  `PaperLib.Monoid.Coprod.isInternal_inl_inr_range`, `PaperLib.Monoid.Coprod.ker_snd`,
  `PaperLib.Monoid.Coprod.ker_fst`,
  `PaperLib.Monoid.Coprod.IsInternal.quotientNormalClosureLeftEquiv`,
  `PaperLib.Monoid.Coprod.IsInternal.quotientNormalClosureRightEquiv`,
  `PaperLib.Monoid.Coprod.IsInternal.mulEquivRightOfIsInternal`: binary internal free products.
* `PaperLib.Monoid.CoprodI.IsInternal`, `PaperLib.Monoid.CoprodI.IsInternal.mulEquiv`,
  `PaperLib.Monoid.CoprodI.IsInternal.of_mulEquiv`,
  `PaperLib.Monoid.CoprodI.IsInternal.iSup_eq_top`, `PaperLib.Monoid.CoprodI.IsInternal.disjoint`,
  `PaperLib.Monoid.CoprodI.IsInternal.map_mulEquiv`, `PaperLib.Monoid.CoprodI.IsInternal.conj`,
  `PaperLib.Monoid.CoprodI.isInternal_range_of`, `PaperLib.Monoid.CoprodI.mapMulEquivOfEquiv`,
  `PaperLib.Monoid.CoprodI.coprodEquivSingleErase`, `PaperLib.Monoid.CoprodI.coprodEquivSigma`,
  `PaperLib.Monoid.CoprodI.coprodEquivSum`, `PaperLib.Monoid.CoprodI.IsInternal.splitSingle`,
  `PaperLib.Monoid.CoprodI.IsInternal.sigma_factor`,
  `PaperLib.Monoid.CoprodI.IsInternal.sigma_outer`: indexed internal free products and
  structural isomorphisms.
* `PaperLib.Monoid.CoprodI.cofan`, `PaperLib.Monoid.CoprodI.isColimitCofan`,
  `PaperLib.Monoid.CoprodI.mulEquivOfWordEquiv`:
  categorical coproduct in `GrpCat` and uniqueness from reduced-word bijections.
* `PaperLib.Monoid.CoprodI.singleProj`,
  `PaperLib.Monoid.CoprodI.instHasCongruenceExtensionOfRange`,
  `PaperLib.Monoid.CoprodI.eraseIncl`, `PaperLib.Monoid.CoprodI.eraseProj`,
  `PaperLib.Monoid.CoprodI.ker_eraseProj`,
  `PaperLib.Monoid.CoprodI.inf_normalClosure_of_iSup_ne_eq_bot`,
  `PaperLib.Monoid.CoprodI.iSupNeMulEquiv`,
  `PaperLib.Monoid.CoprodI.quotientNormalClosureFactorEquiv`,
  `PaperLib.Monoid.CoprodI.not_normal_of_range`,
  `PaperLib.Monoid.CoprodI.singleProj_map_normalClosure_le`,
  `PaperLib.Monoid.CoprodI.normalClosure_of_inf_range_eq`: retractions and normal-closure
  quotients.
* `PaperLib.Monoid.Coprod.not_isInternal_prod_multiplicative_int`: non-internalness witness.

## References

* W. Magnus, A. Karrass, and D. Solitar, *Combinatorial Group Theory*, Section 4.1.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Chapter IV, Section 1.
-/

public section

universe u v

private lemma ker_eq_normalClosure_of_section {K L : Type*} [Group K] [Group L]
    (φ : K →* L) (s : L →* K) (S : Set K) (hS : S ⊆ φ.ker)
    (hcomp : ((QuotientGroup.mk' (Subgroup.normalClosure S)).comp s).comp φ =
      QuotientGroup.mk' (Subgroup.normalClosure S)) : φ.ker = Subgroup.normalClosure S := by
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal hS)
  intro w hw; rw [MonoidHom.mem_ker] at hw
  have hpi : QuotientGroup.mk' (Subgroup.normalClosure S) w = 1 := by
    have := DFunLike.congr_fun hcomp w; simpa [hw] using this.symm
  exact (QuotientGroup.eq_one_iff w).mp hpi

namespace PaperLib

namespace Monoid.Coprod

open _root_.Monoid.Coprod
open scoped _root_.Monoid.Coprod

/-! ### 1. Binary Internal Free Products -/

section BinaryInternal

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- `A, B ≤ G` form a binary internal free product when `lift A.subtype B.subtype` is bijective. -/
@[expose] def IsInternal (A B : Subgroup G) : Prop := Function.Bijective (lift A.subtype B.subtype)

/-- Definitional unfolding of `Monoid.Coprod.IsInternal`. -/
theorem isInternal_def (A B : Subgroup G) :
    IsInternal A B = Function.Bijective (lift A.subtype B.subtype) := by rfl

/-- Characterization of `Monoid.Coprod.IsInternal` via bijectivity of `lift A.subtype B.subtype`. -/
@[simp, grind =] theorem isInternal_iff (A B : Subgroup G) :
    IsInternal A B ↔ Function.Bijective (lift A.subtype B.subtype) := Iff.rfl

/-- Canonical isomorphism `A ∗ B ≃* G` induced by `IsInternal A B`. -/
@[expose] noncomputable def IsInternal.mulEquiv (h : IsInternal A B) : A ∗ B ≃* G :=
  MulEquiv.ofBijective (lift A.subtype B.subtype) h

/-- Definitional characterization of `Monoid.Coprod.IsInternal.mulEquiv`. -/
theorem IsInternal.mulEquiv_def (h : IsInternal A B) :
    (h.mulEquiv : A ∗ B →* G) = lift A.subtype B.subtype := by rfl

/-- Evaluating `h.mulEquiv` on `inl a` gives `(a : G)`. -/
@[simp, grind =] theorem IsInternal.mulEquiv_apply_inl (h : IsInternal A B) (a : A) :
    h.mulEquiv (inl a) = a := rfl

/-- Evaluating `h.mulEquiv` on `inr b` gives `(b : G)`. -/
@[simp, grind =] theorem IsInternal.mulEquiv_apply_inr (h : IsInternal A B) (b : B) :
    h.mulEquiv (inr b) = b := rfl

/-- Evaluating `h.mulEquiv.symm` on `(a : G)` (`a : A`) gives `inl a`. -/
@[simp, grind =] theorem IsInternal.mulEquiv_symm_apply_coe_left (h : IsInternal A B) (a : A) :
    h.mulEquiv.symm (a : G) = inl a := by apply h.mulEquiv.injective; simp

/-- Evaluating `h.mulEquiv.symm` on `(b : G)` (`b : B`) gives `inr b`. -/
@[simp, grind =] theorem IsInternal.mulEquiv_symm_apply_coe_right (h : IsInternal A B) (b : B) :
    h.mulEquiv.symm (b : G) = inr b := by apply h.mulEquiv.injective; simp

/-- If `e : A ∗ B ≃* G` restricts to subgroup inclusions on `inl` and `inr`, then `IsInternal A B`.
-/
theorem IsInternal.of_mulEquiv (e : A ∗ B ≃* G) (hl : ∀ a : A, e (inl a) = a)
    (hr : ∀ b : B, e (inr b) = b) : IsInternal A B := by
  have heq : lift A.subtype B.subtype = e.toMonoidHom :=
    hom_ext (MonoidHom.ext fun a ↦ (hl a).symm) (MonoidHom.ext fun b ↦ (hr b).symm)
  rw [isInternal_iff, heq]; exact e.bijective

/-- If `e : H ∗ K ≃* G` identifies `H` with `A` and `K` with `B`, then `IsInternal A B`. -/
theorem IsInternal.of_mulEquiv_congr {H K : Type*} [Group H] [Group K] (e : H ∗ K ≃* G)
    (eA : H ≃* A) (eB : K ≃* B) (hl : ∀ x : H, e (inl x) = eA x)
    (hr : ∀ y : K, e (inr y) = eB y) : IsInternal A B :=
  IsInternal.of_mulEquiv ((MulEquiv.coprodCongr eA.symm eB.symm).trans e)
    (fun a ↦ by simpa using hl (eA.symm a)) (fun b ↦ by simpa using hr (eB.symm b))

/-- Binary internal free products are symmetric in the two factors. -/
theorem IsInternal.comm (h : IsInternal A B) : IsInternal B A := by
  rw [isInternal_iff, ← lift_comp_swap A.subtype B.subtype]
  exact h.comp (swap_bijective (M := B) (N := A))

/-- In a binary internal free product `IsInternal A B`, `A ⊔ B = ⊤`. -/
theorem IsInternal.sup_eq_top (h : IsInternal A B) : A ⊔ B = ⊤ := by
  rw [← A.range_subtype, ← B.range_subtype, ← range_lift]; exact MonoidHom.range_eq_top.mpr h.2

/-- In a binary internal free product `IsInternal A B`, `A` and `B` intersect trivially. -/
theorem IsInternal.disjoint (h : IsInternal A B) : Disjoint A B := by
  rw [disjoint_iff, Subgroup.eq_bot_iff_forall]; intro x ⟨hxA, hxB⟩
  have heq : (inl ⟨x, hxA⟩ : A ∗ B) = inr ⟨x, hxB⟩ := h.1 rfl
  exact congrArg Subtype.val (by simpa using congrArg (fst : A ∗ B →* A) heq : (⟨x, hxA⟩ : A) = 1)

/-- Transport of `Monoid.Coprod.IsInternal` along a group isomorphism `e : G ≃* G'`. -/
theorem IsInternal.map_mulEquiv {G' : Type*} [Group G'] (h : IsInternal A B) (e : G ≃* G') :
    IsInternal (A.map (e : G →* G')) (B.map (e : G →* G')) :=
  IsInternal.of_mulEquiv_congr (h.mulEquiv.trans e) (e.subgroupMap A) (e.subgroupMap B)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Isomorphism invariance of `Monoid.Coprod.IsInternal`. -/
theorem isInternal_map_mulEquiv_iff {G' : Type*} [Group G'] (e : G ≃* G') :
    IsInternal (A.map (e : G →* G')) (B.map (e : G →* G')) ↔ IsInternal A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  simpa only [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans, MulEquiv.self_trans_symm,
    MulEquiv.toMonoidHom_refl, Subgroup.map_id] using h'

/-- Conjugating both factors of a binary internal free product preserves `IsInternal`. -/
theorem IsInternal.conj (h : IsInternal A B) (g : G) :
    IsInternal (A.map (MulAut.conj g : G →* G)) (B.map (MulAut.conj g : G →* G)) :=
  h.map_mulEquiv (MulAut.conj g)

/-- In `A ∗ B`, `inl.range` and `inr.range` form a binary internal free product. -/
theorem isInternal_inl_inr_range {A B : Type*} [Group A] [Group B] :
    IsInternal (inl : A →* A ∗ B).range (inr : B →* A ∗ B).range :=
  IsInternal.of_mulEquiv_congr (MulEquiv.refl (A ∗ B))
    (MonoidHom.ofLeftInverse fst_apply_inl) (MonoidHom.ofLeftInverse snd_apply_inr)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end BinaryInternal

section BinaryKernelsAndQuotients

/-- The kernel of `snd : A ∗ B →* B` is the normal closure of `inl.range`. -/
theorem ker_snd {A B : Type*} [Group A] [Group B] :
    (snd : A ∗ B →* B).ker = Subgroup.normalClosure ((inl : A →* A ∗ B).range : Set (A ∗ B)) :=
  ker_eq_normalClosure_of_section snd inr ((inl : A →* A ∗ B).range : Set (A ∗ B))
    (fun _ hx ↦ by obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp (SetLike.mem_coe.mp hx); simp) <| by
      refine hom_ext (MonoidHom.ext fun a ↦ ?_) rfl
      simp only [MonoidHom.comp_apply, snd_apply_inl, map_one, QuotientGroup.mk'_apply]
      exact ((QuotientGroup.eq_one_iff (inl a)).mpr
        (Subgroup.subset_normalClosure (Set.mem_range_self a))).symm

/-- The kernel of `fst : A ∗ B →* A` is the normal closure of `inr.range`. -/
theorem ker_fst {A B : Type*} [Group A] [Group B] :
    (fst : A ∗ B →* A).ker = Subgroup.normalClosure ((inr : B →* A ∗ B).range : Set (A ∗ B)) :=
  ker_eq_normalClosure_of_section fst inl ((inr : B →* A ∗ B).range : Set (A ∗ B))
    (fun _ hx ↦ by obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp (SetLike.mem_coe.mp hx); simp) <| by
      refine hom_ext rfl (MonoidHom.ext fun b ↦ ?_)
      simp only [MonoidHom.comp_apply, fst_apply_inr, map_one, QuotientGroup.mk'_apply]
      exact ((QuotientGroup.eq_one_iff (inr b)).mpr
        (Subgroup.subset_normalClosure (Set.mem_range_self b))).symm

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- In `IsInternal A B`, `Subgroup.normalClosure (A : Set G)` is the kernel of `snd ∘ mulEquiv⁻¹`.
-/
theorem IsInternal.normalClosure_left_eq_ker (h : IsInternal A B) :
    Subgroup.normalClosure (A : Set G) =
      ((snd : A ∗ B →* B).comp h.mulEquiv.symm.toMonoidHom).ker := by
  have himg : (h.mulEquiv : A ∗ B →* G) '' ((inl : A →* A ∗ B).range : Set (A ∗ B)) =
      (A : Set G) := by
    ext x; exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact a.2,
      fun hx ↦ ⟨inl ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
  rw [← himg, ← Subgroup.map_normalClosure _ (h.mulEquiv : A ∗ B →* G) h.mulEquiv.surjective,
    ← ker_snd]; ext x; simp

/-- Quotienting `G` by `Subgroup.normalClosure (A : Set G)` in `IsInternal A B` yields `B`. -/
@[expose] noncomputable def IsInternal.quotientNormalClosureLeftEquiv (h : IsInternal A B) :
    G ⧸ Subgroup.normalClosure (A : Set G) ≃* B :=
  (QuotientGroup.quotientMulEquivOfEq h.normalClosure_left_eq_ker).trans
    (QuotientGroup.quotientKerEquivOfRightInverse
      ((snd : A ∗ B →* B).comp h.mulEquiv.symm.toMonoidHom) B.subtype fun b ↦ by simp)

/-- Definitional unfolding of `Monoid.Coprod.IsInternal.quotientNormalClosureLeftEquiv`. -/
theorem IsInternal.quotientNormalClosureLeftEquiv_def (h : IsInternal A B) :
    h.quotientNormalClosureLeftEquiv =
      (QuotientGroup.quotientMulEquivOfEq h.normalClosure_left_eq_ker).trans
        (QuotientGroup.quotientKerEquivOfRightInverse
          ((snd : A ∗ B →* B).comp h.mulEquiv.symm.toMonoidHom) B.subtype fun b ↦ by simp) := rfl

/-- Evaluating `h.quotientNormalClosureLeftEquiv` on the coset of `(b : G)` (`b : B`) yields `b`.
-/
@[simp, grind =] theorem IsInternal.quotientNormalClosureLeftEquiv_apply_mk (h : IsInternal A B)
    (b : B) :
    h.quotientNormalClosureLeftEquiv ((b : G) : G ⧸ Subgroup.normalClosure (A : Set G)) = b := by
  change snd (h.mulEquiv.symm (b : G)) = b; simp

/-- Evaluating `h.quotientNormalClosureLeftEquiv` on the coset of `(a : G)` (`a : A`) yields `1`.
-/
@[simp, grind =] theorem IsInternal.quotientNormalClosureLeftEquiv_apply_coe_left
    (h : IsInternal A B) (a : A) :
    h.quotientNormalClosureLeftEquiv ((a : G) : G ⧸ Subgroup.normalClosure (A : Set G)) = 1 := by
  rw [(QuotientGroup.eq_one_iff (a : G)).mpr (Subgroup.subset_normalClosure a.2), map_one]

/-- Evaluating `h.quotientNormalClosureLeftEquiv.symm` on `b : B` yields the coset of `(b : G)`. -/
@[simp, grind =] theorem IsInternal.quotientNormalClosureLeftEquiv_symm_apply (h : IsInternal A B)
    (b : B) :
    h.quotientNormalClosureLeftEquiv.symm b =
      ((b : G) : G ⧸ Subgroup.normalClosure (A : Set G)) := rfl

/-- Quotienting `G` by `Subgroup.normalClosure (B : Set G)` in `IsInternal A B` yields `A`. -/
@[expose] noncomputable def IsInternal.quotientNormalClosureRightEquiv (h : IsInternal A B) :
    G ⧸ Subgroup.normalClosure (B : Set G) ≃* A := h.comm.quotientNormalClosureLeftEquiv

/-- Definitional unfolding of `Monoid.Coprod.IsInternal.quotientNormalClosureRightEquiv`. -/
theorem IsInternal.quotientNormalClosureRightEquiv_def (h : IsInternal A B) :
    h.quotientNormalClosureRightEquiv = h.comm.quotientNormalClosureLeftEquiv := rfl

/-- Evaluating `h.quotientNormalClosureRightEquiv` on the coset of `(a : G)` (`a : A`) yields `a`.
-/
@[simp, grind =] theorem IsInternal.quotientNormalClosureRightEquiv_apply_mk (h : IsInternal A B)
    (a : A) :
    h.quotientNormalClosureRightEquiv ((a : G) : G ⧸ Subgroup.normalClosure (B : Set G)) = a :=
  h.comm.quotientNormalClosureLeftEquiv_apply_mk a

/-- Evaluating `h.quotientNormalClosureRightEquiv` on the coset of `(b : G)` (`b : B`) yields `1`.
-/
@[simp, grind =] theorem IsInternal.quotientNormalClosureRightEquiv_apply_coe_right
    (h : IsInternal A B) (b : B) :
    h.quotientNormalClosureRightEquiv ((b : G) : G ⧸ Subgroup.normalClosure (B : Set G)) = 1 :=
  h.comm.quotientNormalClosureLeftEquiv_apply_coe_left b

/-- Evaluating `h.quotientNormalClosureRightEquiv.symm` on `a : A` yields the coset of `(a : G)`.
-/
@[simp, grind =] theorem IsInternal.quotientNormalClosureRightEquiv_symm_apply (h : IsInternal A B)
    (a : A) :
    h.quotientNormalClosureRightEquiv.symm a =
      ((a : G) : G ⧸ Subgroup.normalClosure (B : Set G)) := rfl

/-- Uniqueness of complements up to isomorphism: `IsInternal A B₁` and `IsInternal A B₂` yield a
canonical isomorphism `B₁ ≃* B₂`. -/
@[expose] noncomputable def IsInternal.mulEquivRightOfIsInternal {B₁ B₂ : Subgroup G}
    (h₁ : IsInternal A B₁) (h₂ : IsInternal A B₂) : B₁ ≃* B₂ :=
  h₁.quotientNormalClosureLeftEquiv.symm.trans h₂.quotientNormalClosureLeftEquiv

/-- Definitional unfolding of `Monoid.Coprod.IsInternal.mulEquivRightOfIsInternal`. -/
theorem IsInternal.mulEquivRightOfIsInternal_def {B₁ B₂ : Subgroup G}
    (h₁ : IsInternal A B₁) (h₂ : IsInternal A B₂) :
    h₁.mulEquivRightOfIsInternal h₂ =
      h₁.quotientNormalClosureLeftEquiv.symm.trans h₂.quotientNormalClosureLeftEquiv := rfl

/-- Symmetry of `Monoid.Coprod.IsInternal.mulEquivRightOfIsInternal`. -/
@[simp, grind =] theorem IsInternal.mulEquivRightOfIsInternal_symm {B₁ B₂ : Subgroup G}
    (h₁ : IsInternal A B₁) (h₂ : IsInternal A B₂) :
    (h₁.mulEquivRightOfIsInternal h₂).symm = h₂.mulEquivRightOfIsInternal h₁ := rfl

/-- Compatibility of `mulEquivRightOfIsInternal` with cosets modulo `normalClosure (A : Set G)`.
-/
theorem IsInternal.mk_mulEquivRightOfIsInternal {B₁ B₂ : Subgroup G}
    (h₁ : IsInternal A B₁) (h₂ : IsInternal A B₂) (b₁ : B₁) :
    (((h₁.mulEquivRightOfIsInternal h₂ b₁ : B₂) : G) :
        G ⧸ Subgroup.normalClosure (A : Set G)) =
      ((b₁ : G) : G ⧸ Subgroup.normalClosure (A : Set G)) := by
  have h : h₁.mulEquivRightOfIsInternal h₂ b₁ =
      h₂.quotientNormalClosureLeftEquiv ((b₁ : G) : G ⧸ Subgroup.normalClosure (A : Set G)) := rfl
  simpa using congrArg h₂.quotientNormalClosureLeftEquiv.symm h

end BinaryKernelsAndQuotients

end Monoid.Coprod

namespace Monoid.CoprodI

open _root_.Monoid (CoprodI)
open _root_.Monoid.CoprodI
open scoped _root_.Monoid.CoprodI
open scoped _root_.Monoid.Coprod

/-! ### 2. Indexed Internal Free Products and Structural Equivalences -/

section IndexedInternal

variable {ι G : Type*} [Group G] {A : ι → Subgroup G}

/-- `A : ι → Subgroup G` forms an indexed internal free product when `lift (fun i ↦ (A i).subtype)`
is bijective. -/
@[expose] def IsInternal (A : ι → Subgroup G) : Prop :=
  Function.Bijective (lift fun i ↦ (A i).subtype)

/-- Definitional unfolding of `Monoid.CoprodI.IsInternal`. -/
theorem isInternal_def (A : ι → Subgroup G) :
    IsInternal A = Function.Bijective (lift fun i ↦ (A i).subtype) := by rfl

/-- Characterization of `Monoid.CoprodI.IsInternal` via bijectivity of
`lift (fun i ↦ (A i).subtype)`. -/
@[simp, grind =] theorem isInternal_iff (A : ι → Subgroup G) :
    IsInternal A ↔ Function.Bijective (lift fun i ↦ (A i).subtype) := Iff.rfl

/-- Canonical isomorphism `CoprodI (fun i ↦ ↥(A i)) ≃* G` induced by `IsInternal A`. -/
@[expose] noncomputable def IsInternal.mulEquiv (h : IsInternal A) :
    CoprodI (fun i ↦ ↥(A i)) ≃* G := MulEquiv.ofBijective (lift fun i ↦ (A i).subtype) h

/-- Definitional characterization of `Monoid.CoprodI.IsInternal.mulEquiv`. -/
theorem IsInternal.mulEquiv_def (h : IsInternal A) :
    (h.mulEquiv : CoprodI (fun i ↦ ↥(A i)) →* G) = lift fun i ↦ (A i).subtype := by rfl

/-- Evaluating `h.mulEquiv` on `of x` (`x : A i`) gives `(x : G)`. -/
@[simp, grind =] theorem IsInternal.mulEquiv_apply_of (h : IsInternal A) {i : ι} (x : A i) :
    h.mulEquiv (of (M := fun j ↦ ↥(A j)) (i := i) x) = x := lift_of (fun j ↦ (A j).subtype) x

/-- Evaluating `h.mulEquiv.symm` on `(x : G)` (`x : A i`) gives `of x`. -/
@[simp, grind =] theorem IsInternal.mulEquiv_symm_apply_coe (h : IsInternal A) {i : ι} (x : A i) :
    h.mulEquiv.symm (x : G) = of (M := fun j ↦ ↥(A j)) (i := i) x := by
  apply h.mulEquiv.injective; simp

/-- If `e : CoprodI (fun i ↦ ↥(A i)) ≃* G` restricts to `(A i).subtype` on each factor, then
`IsInternal A`. -/
theorem IsInternal.of_mulEquiv (e : CoprodI (fun i ↦ ↥(A i)) ≃* G)
    (he : ∀ (i : ι) (x : A i), e (of x) = x) : IsInternal A := by
  have heq : lift (fun i ↦ (A i).subtype) = e.toMonoidHom :=
    ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ (he i x).symm
  rw [isInternal_iff, heq]; exact e.bijective

/-- If `e : CoprodI M ≃* G` identifies each `M i` with `A i` via `eM i`, then `IsInternal A`. -/
theorem IsInternal.of_mulEquiv_congr {M : ι → Type*} [∀ i, Group (M i)] (e : CoprodI M ≃* G)
    (eM : ∀ i, M i ≃* A i) (he : ∀ (i : ι) (x : M i), e (of x) = eM i x) : IsInternal A :=
  IsInternal.of_mulEquiv ((MulEquiv.coprodICongr fun i ↦ (eM i).symm).trans e)
    (fun i x ↦ by simpa using he i ((eM i).symm x))

/-- In an indexed internal free product `IsInternal A`, `⨆ i, A i = ⊤`. -/
theorem IsInternal.iSup_eq_top (h : IsInternal A) : ⨆ i, A i = ⊤ := by
  have hrange : (lift fun i ↦ (A i).subtype).range = ⨆ i, A i := by
    rw [range_eq_iSup (fun i ↦ ↥(A i)) (fun i ↦ (A i).subtype)]
    exact congrArg (iSup : (ι → Subgroup G) → Subgroup G) (funext fun i ↦ (A i).range_subtype)
  rw [← hrange]; exact MonoidHom.range_eq_top.mpr h.2

/-- Transport of `Monoid.CoprodI.IsInternal` along a group isomorphism `e : G ≃* G'`. -/
theorem IsInternal.map_mulEquiv {G' : Type*} [Group G'] (h : IsInternal A) (e : G ≃* G') :
    IsInternal (fun i ↦ (A i).map (e : G →* G')) :=
  IsInternal.of_mulEquiv_congr (h.mulEquiv.trans e) (fun i ↦ e.subgroupMap (A i)) (fun _ _ ↦ rfl)

/-- Isomorphism invariance of `Monoid.CoprodI.IsInternal`. -/
theorem isInternal_map_mulEquiv_iff {G' : Type*} [Group G'] (e : G ≃* G') :
    IsInternal (fun i ↦ (A i).map (e : G →* G')) ↔ IsInternal A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  simpa only [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans, MulEquiv.self_trans_symm,
    MulEquiv.toMonoidHom_refl, Subgroup.map_id] using h'

/-- Conjugating every factor of an indexed internal free product preserves `IsInternal`. -/
theorem IsInternal.conj (h : IsInternal A) (g : G) :
    IsInternal (fun i ↦ (A i).map (MulAut.conj g : G →* G)) := h.map_mulEquiv (MulAut.conj g)

/-- In `CoprodI H`, the factor ranges `(of (M := H) (i := i)).range` form an internal free product.
-/
theorem isInternal_range_of {H : ι → Type*} [∀ i, Group (H i)] :
    IsInternal (fun i ↦ (of (M := H) (i := i)).range) := by
  classical
  exact IsInternal.of_mulEquiv_congr (MulEquiv.refl (CoprodI H))
    (fun i ↦ MonoidHom.ofLeftInverse (of_leftInverse i)) (fun _ _ ↦ rfl)

end IndexedInternal

section StructuralEquivalences

private lemma of_rec_apply {α : Type*} {F : α → Type*} [∀ a, Group (F a)]
    {a b : α} (h : a = b) (x : F a) :
    of (M := F) (i := b) ((h.rec (motive := fun z _ ↦ F a →* F z) (MonoidHom.id (F a))) x) =
      of (M := F) (i := a) x := by subst h; rfl

private lemma of_equiv_symm_rec {ι ι' : Type*} (e : ι ≃ ι') (M : ι' → Type*)
    [∀ j, Group (M j)] (i : ι) (x : M (e i)) :
    of (M := fun k ↦ M (e k)) (i := e.symm (e i))
        (((e.apply_symm_apply (e i)).symm.rec
          (motive := fun z _ ↦ M (e i) →* M z) (MonoidHom.id _)) x) =
      of (M := fun k ↦ M (e k)) (i := i) x := by
  have h : ∀ {k : ι}, k = i → ∀ (hk' : e i = e k),
      of (M := fun t ↦ M (e t)) (i := k)
        ((hk'.rec (motive := fun z _ ↦ M (e i) →* M z) (MonoidHom.id _)) x) =
        of (M := fun t ↦ M (e t)) (i := i) x := by intro k hk _hk'; subst hk; rfl
  exact h (e.symm_apply_apply i) (e.apply_symm_apply (e i)).symm

section EquivReindex
variable {ι ι' : Type*} (e : ι ≃ ι') (M : ι' → Type*) [∀ j, Group (M j)]

/-- Reindexing an indexed free product along an equivalence of index types `e : ι ≃ ι'`. -/
@[expose] def mapMulEquivOfEquiv : CoprodI (fun i ↦ M (e i)) ≃* CoprodI M :=
  MonoidHom.toMulEquiv (lift fun i ↦ of (M := M) (i := e i))
    (lift fun j ↦ (of (M := fun i ↦ M (e i)) (i := e.symm j)).comp
      ((e.apply_symm_apply j).symm.rec (motive := fun z _ ↦ M j →* M z) (MonoidHom.id (M j))))
    (ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, lift_of, MonoidHom.id_apply]
      exact of_equiv_symm_rec e M i x)
    (ext_hom _ _ fun j ↦ MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, lift_of, MonoidHom.id_apply]
      exact of_rec_apply (e.apply_symm_apply j).symm x)

/-- Definitional unfolding of `Monoid.CoprodI.mapMulEquivOfEquiv`. -/
theorem mapMulEquivOfEquiv_def :
    (mapMulEquivOfEquiv e M).toMonoidHom = lift fun i ↦ of (M := M) (i := e i) := rfl

/-- Evaluating `mapMulEquivOfEquiv e M` on `of x` sends it to `of (i := e i) x`. -/
@[simp, grind =] theorem mapMulEquivOfEquiv_apply_of {i : ι} (x : M (e i)) :
    mapMulEquivOfEquiv e M (of (M := fun k ↦ M (e k)) (i := i) x) = of (M := M) (i := e i) x := rfl

/-- Evaluating `(mapMulEquivOfEquiv e M).symm` on `of (i := e i) x` recovers `of x`. -/
@[simp, grind =] theorem mapMulEquivOfEquiv_symm_apply_of {i : ι} (x : M (e i)) :
    (mapMulEquivOfEquiv e M).symm (of (M := M) (i := e i) x) =
      of (M := fun k ↦ M (e k)) (i := i) x := by
  apply (mapMulEquivOfEquiv e M).injective
  rw [MulEquiv.apply_symm_apply, mapMulEquivOfEquiv_apply_of]

end EquivReindex

section SingleErase
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Splitting a single factor `i₀` out of an indexed free product `CoprodI G`. -/
@[expose] noncomputable def coprodEquivSingleErase (i₀ : ι) :
    CoprodI G ≃* G i₀ ∗ CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1) := by
  classical
  let toFunHom : CoprodI G →* G i₀ ∗ CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1) :=
    lift fun i ↦ if h : i = i₀ then _root_.Monoid.Coprod.inl.comp (h ▸ MonoidHom.id (G i₀))
      else _root_.Monoid.Coprod.inr.comp (of (M := fun j : {j : ι // j ≠ i₀} ↦ G j.1) (i := ⟨i, h⟩))
  let invFunHom : G i₀ ∗ CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1) →* CoprodI G :=
    _root_.Monoid.Coprod.lift (of (M := G) (i := i₀))
      (lift fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1))
  refine MonoidHom.toMulEquiv toFunHom invFunHom ?_ ?_
  · refine ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ ?_
    change invFunHom (toFunHom (of x)) = of x
    by_cases h : i = i₀
    · subst h; simp [toFunHom, invFunHom]
    · simp [toFunHom, invFunHom, h]
  · refine _root_.Monoid.Coprod.hom_ext (by ext x; simp [toFunHom, invFunHom])
      (ext_hom _ _ fun j ↦ MonoidHom.ext fun x ↦ by simp [toFunHom, invFunHom, j.2])

/-- Definitional unfolding of `Monoid.CoprodI.coprodEquivSingleErase`. -/
theorem coprodEquivSingleErase_def (i₀ : ι) :
    (coprodEquivSingleErase (G := G) i₀).symm.toMonoidHom =
      _root_.Monoid.Coprod.lift (of (M := G) (i := i₀))
        (lift fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1)) := by rfl

/-- Evaluating `coprodEquivSingleErase i₀` on `of x` (`x : G i₀`) gives
`_root_.Monoid.Coprod.inl x`. -/
@[simp, grind =] theorem coprodEquivSingleErase_apply_of_self (i₀ : ι) (x : G i₀) :
    coprodEquivSingleErase i₀ (of x) = _root_.Monoid.Coprod.inl x := by
  apply (coprodEquivSingleErase (G := G) i₀).symm.injective; rw [MulEquiv.symm_apply_apply]
  change _root_.Monoid.Coprod.lift (of (M := G) (i := i₀))
    (lift fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1))
    (_root_.Monoid.Coprod.inl x) = of x; simp

/-- Evaluating `coprodEquivSingleErase i₀` on `of x` (`x : G j`, `j ≠ i₀`) gives
`_root_.Monoid.Coprod.inr (of x)`. -/
@[simp, grind =] theorem coprodEquivSingleErase_apply_of_ne {i₀ j : ι} (hij : j ≠ i₀) (x : G j) :
    coprodEquivSingleErase i₀ (of x) =
      _root_.Monoid.Coprod.inr (of (M := fun k : {k : ι // k ≠ i₀} ↦ G k.1) (i := ⟨j, hij⟩) x) := by
  apply (coprodEquivSingleErase (G := G) i₀).symm.injective; rw [MulEquiv.symm_apply_apply]
  change _root_.Monoid.Coprod.lift (of (M := G) (i := i₀))
    (lift fun k : {k : ι // k ≠ i₀} ↦ of (M := G) (i := k.1))
    (_root_.Monoid.Coprod.inr (of (i := ⟨j, hij⟩) x)) = of x; simp

/-- Evaluating `(coprodEquivSingleErase i₀).symm` on `_root_.Monoid.Coprod.inl x` gives `of x`. -/
@[simp, grind =] theorem coprodEquivSingleErase_symm_apply_inl (i₀ : ι) (x : G i₀) :
    (coprodEquivSingleErase (G := G) i₀).symm (_root_.Monoid.Coprod.inl x) = of x := by
  change _root_.Monoid.Coprod.lift (of (M := G) (i := i₀))
    (lift fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1))
    (_root_.Monoid.Coprod.inl x) = of x; simp

/-- Evaluating `(coprodEquivSingleErase i₀).symm` on `_root_.Monoid.Coprod.inr w`. -/
@[simp, grind =] theorem coprodEquivSingleErase_symm_apply_inr (i₀ : ι)
    (w : CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1)) :
    (coprodEquivSingleErase (G := G) i₀).symm (_root_.Monoid.Coprod.inr w) =
      lift (fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1)) w := by
  change _root_.Monoid.Coprod.lift (of (M := G) (i := i₀))
    (lift fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1)) (_root_.Monoid.Coprod.inr w) = _; simp

end SingleErase

section SigmaEquiv
variable {ι : Type*} {J : ι → Type*} (M : (i : ι) → J i → Type*) [∀ i j, Group (M i j)]

/-- Associativity of indexed free products over sigma types. -/
@[expose] def coprodEquivSigma :
    CoprodI (fun p : Σ i, J i ↦ M p.1 p.2) ≃* CoprodI (fun i ↦ CoprodI (M i)) :=
  MonoidHom.toMulEquiv
    (lift fun p : Σ i, J i ↦ (of (M := fun i ↦ CoprodI (M i)) (i := p.1)).comp
      (of (M := M p.1) (i := p.2)))
    (lift fun i ↦ lift fun j ↦ of (M := fun p : Σ i, J i ↦ M p.1 p.2) (i := ⟨i, j⟩))
    (ext_hom _ _ fun ⟨i, j⟩ ↦ MonoidHom.ext fun x ↦ by simp)
    (ext_hom _ _ fun i ↦ ext_hom _ _ fun j ↦ MonoidHom.ext fun x ↦ by simp)

/-- Definitional unfolding of `Monoid.CoprodI.coprodEquivSigma`. -/
theorem coprodEquivSigma_def :
    (coprodEquivSigma M).toMonoidHom =
      lift fun p : Σ i, J i ↦ (of (M := fun i ↦ CoprodI (M i)) (i := p.1)).comp
        (of (M := M p.1) (i := p.2)) := rfl

/-- Evaluating `coprodEquivSigma M` on `of (i := ⟨i, j⟩) x`. -/
@[simp, grind =] theorem coprodEquivSigma_apply_of (i : ι) (j : J i) (x : M i j) :
    coprodEquivSigma M (of (M := fun p : Σ i, J i ↦ M p.1 p.2) (i := ⟨i, j⟩) x) =
      of (M := fun k ↦ CoprodI (M k)) (i := i) (of (M := M i) (i := j) x) := rfl

/-- Evaluating `(coprodEquivSigma M).symm` on `of (i := i) (of (i := j) x)`. -/
@[simp, grind =] theorem coprodEquivSigma_symm_apply_of (i : ι) (j : J i) (x : M i j) :
    (coprodEquivSigma M).symm
        (of (M := fun k ↦ CoprodI (M k)) (i := i) (of (M := M i) (i := j) x)) =
      of (M := fun p : Σ i, J i ↦ M p.1 p.2) (i := ⟨i, j⟩) x := by
  apply (coprodEquivSigma M).injective; simp

end SigmaEquiv

section SumEquiv

/-- Factorwise group instance on `Sum.elim A B`. -/
@[instance_reducible]
scoped instance instGroupSumElim {α β : Type*} (A : α → Type u) (B : β → Type u)
    [instA : ∀ a, Group (A a)] [instB : ∀ b, Group (B b)] :
    ∀ x : α ⊕ β, Group (Sum.elim A B x) :=
  Sum.rec (motive := fun x ↦ Group (Sum.elim A B x)) instA instB

private def sumElimInlEquiv {α β : Type*} (A : α → Type u) (B : β → Type u)
    [∀ a, Group (A a)] [∀ b, Group (B b)] (a : α) : A a ≃* Sum.elim A B (Sum.inl a) where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

private def sumElimInrEquiv {α β : Type*} (A : α → Type u) (B : β → Type u)
    [∀ a, Group (A a)] [∀ b, Group (B b)] (b : β) : B b ≃* Sum.elim A B (Sum.inr b) where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Equivalence identifying `CoprodI (Sum.elim A B)` with `CoprodI A ∗ CoprodI B`. -/
noncomputable def coprodEquivSum {α β : Type*} (A : α → Type u) (B : β → Type u)
    [∀ a, Group (A a)] [∀ b, Group (B b)] : CoprodI (Sum.elim A B) ≃* CoprodI A ∗ CoprodI B := by
  let toFunHom : CoprodI (Sum.elim A B) →* CoprodI A ∗ CoprodI B :=
    lift (Sum.rec
      (fun a ↦ (_root_.Monoid.Coprod.inl.comp (of (M := A) (i := a))).comp
        (sumElimInlEquiv A B a).symm.toMonoidHom)
      (fun b ↦ (_root_.Monoid.Coprod.inr.comp (of (M := B) (i := b))).comp
        (sumElimInrEquiv A B b).symm.toMonoidHom))
  let invFunHom : CoprodI A ∗ CoprodI B →* CoprodI (Sum.elim A B) :=
    _root_.Monoid.Coprod.lift
      (lift (M := A) fun a ↦ (of (M := Sum.elim A B) (i := Sum.inl a)).comp
        (sumElimInlEquiv A B a).toMonoidHom)
      (lift (M := B) fun b ↦ (of (M := Sum.elim A B) (i := Sum.inr b)).comp
        (sumElimInrEquiv A B b).toMonoidHom)
  refine MonoidHom.toMulEquiv toFunHom invFunHom ?_ ?_
  · refine ext_hom _ _ fun x ↦ MonoidHom.ext fun g ↦ ?_
    cases x with
    | inl a =>
      have h1 : toFunHom (of (M := Sum.elim A B) (i := Sum.inl a) g) =
          _root_.Monoid.Coprod.inl (of (M := A) (i := a) ((sumElimInlEquiv A B a).symm g)) := by
        dsimp only [toFunHom]; rw [lift_of]; rfl
      have h2 : invFunHom (_root_.Monoid.Coprod.inl
          (of (M := A) (i := a) ((sumElimInlEquiv A B a).symm g))) =
          of (M := Sum.elim A B) (i := Sum.inl a) g := by
        dsimp only [invFunHom]; rw [_root_.Monoid.Coprod.lift_apply_inl, lift_of,
          MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, h1, h2]
    | inr b =>
      have h1 : toFunHom (of (M := Sum.elim A B) (i := Sum.inr b) g) =
          _root_.Monoid.Coprod.inr (of (M := B) (i := b) ((sumElimInrEquiv A B b).symm g)) := by
        dsimp only [toFunHom]; rw [lift_of]; rfl
      have h2 : invFunHom (_root_.Monoid.Coprod.inr
          (of (M := B) (i := b) ((sumElimInrEquiv A B b).symm g))) =
          of (M := Sum.elim A B) (i := Sum.inr b) g := by
        dsimp only [invFunHom]; rw [_root_.Monoid.Coprod.lift_apply_inr, lift_of,
          MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, h1, h2]
  · refine _root_.Monoid.Coprod.hom_ext (ext_hom _ _ fun a ↦ MonoidHom.ext fun x ↦ ?_)
      (ext_hom _ _ fun b ↦ MonoidHom.ext fun y ↦ ?_)
    · have h1 : invFunHom (_root_.Monoid.Coprod.inl (of (M := A) (i := a) x)) =
          of (M := Sum.elim A B) (i := Sum.inl a) (sumElimInlEquiv A B a x) := by
        dsimp only [invFunHom]; rw [_root_.Monoid.Coprod.lift_apply_inl, lift_of]; rfl
      have h2 : toFunHom (of (M := Sum.elim A B) (i := Sum.inl a) (sumElimInlEquiv A B a x)) =
          _root_.Monoid.Coprod.inl (of (M := A) (i := a) x) := by
        dsimp only [toFunHom]; rw [lift_of]; dsimp only [Sum.rec]; rw [MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; rfl
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, h1, h2]
    · have h1 : invFunHom (_root_.Monoid.Coprod.inr (of (M := B) (i := b) y)) =
          of (M := Sum.elim A B) (i := Sum.inr b) (sumElimInrEquiv A B b y) := by
        dsimp only [invFunHom]; rw [_root_.Monoid.Coprod.lift_apply_inr, lift_of]; rfl
      have h2 : toFunHom (of (M := Sum.elim A B) (i := Sum.inr b) (sumElimInrEquiv A B b y)) =
          _root_.Monoid.Coprod.inr (of (M := B) (i := b) y) := by
        dsimp only [toFunHom]; rw [lift_of]; dsimp only [Sum.rec]; rw [MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; rfl
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, h1, h2]

/-- Evaluating `coprodEquivSum A B` on `of (i := Sum.inl a) x` yields
`_root_.Monoid.Coprod.inl (of x)`. -/
theorem coprodEquivSum_apply_of_inl {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, Group (A a)] [∀ b, Group (B b)] (a : α) (x : A a) :
    coprodEquivSum A B (of (M := Sum.elim A B) (i := Sum.inl a) x) =
      _root_.Monoid.Coprod.inl (of (M := A) (i := a) x) := by
  dsimp only [coprodEquivSum]; rw [MonoidHom.toMulEquiv_apply]
  exact (lift_of (M := Sum.elim A B) (i := Sum.inl a) _ (x : Sum.elim A B (Sum.inl a))).trans rfl

/-- Evaluating `coprodEquivSum A B` on `of (i := Sum.inr b) y` yields
`_root_.Monoid.Coprod.inr (of y)`. -/
theorem coprodEquivSum_apply_of_inr {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, Group (A a)] [∀ b, Group (B b)] (b : β) (y : B b) :
    coprodEquivSum A B (of (M := Sum.elim A B) (i := Sum.inr b) y) =
      _root_.Monoid.Coprod.inr (of (M := B) (i := b) y) := by
  dsimp only [coprodEquivSum]; rw [MonoidHom.toMulEquiv_apply]
  exact (lift_of (M := Sum.elim A B) (i := Sum.inr b) _ (y : Sum.elim A B (Sum.inr b))).trans rfl

/-- Evaluating `(coprodEquivSum A B).symm` on `_root_.Monoid.Coprod.inl (of x)` yields
`of (i := .inl a) x`. -/
@[simp, grind =] theorem coprodEquivSum_symm_apply_inl_of {α β : Type*} {A : α → Type u}
    {B : β → Type u} [∀ a, Group (A a)] [∀ b, Group (B b)] (a : α) (x : A a) :
    (coprodEquivSum A B).symm (_root_.Monoid.Coprod.inl (of (M := A) (i := a) x)) =
      of (M := Sum.elim A B) (i := Sum.inl a) x := by
  apply (coprodEquivSum A B).injective
  rw [MulEquiv.apply_symm_apply, coprodEquivSum_apply_of_inl]

/-- Evaluating `(coprodEquivSum A B).symm` on `_root_.Monoid.Coprod.inr (of y)` yields
`of (i := .inr b) y`. -/
@[simp, grind =] theorem coprodEquivSum_symm_apply_inr_of {α β : Type*} {A : α → Type u}
    {B : β → Type u} [∀ a, Group (A a)] [∀ b, Group (B b)] (b : β) (y : B b) :
    (coprodEquivSum A B).symm (_root_.Monoid.Coprod.inr (of (M := B) (i := b) y)) =
      of (M := Sum.elim A B) (i := Sum.inr b) y := by
  apply (coprodEquivSum A B).injective
  rw [MulEquiv.apply_symm_apply, coprodEquivSum_apply_of_inr]

end SumEquiv

end StructuralEquivalences

section InternalSplitting

private lemma of_comp_rec_eq {κ ι : Type*} (M : ι → Type*) [∀ i, Group (M i)] (f : κ → ι)
    {k₁ k₂ : κ} (hk : k₁ = k₂) (hkf : f k₂ = f k₁) (g : M (f k₂)) :
    of (M := fun k ↦ M (f k)) (i := k₁)
        ((hkf.rec (motive := fun z _ ↦ M (f k₂) →* M z) (MonoidHom.id (M (f k₂)))) g) =
      of (M := fun k ↦ M (f k)) (i := k₂) g := by subst hk; rfl

private lemma lift_comp_of_injective_of_injective {ι κ : Type*} (M : ι → Type*)
    [∀ i, Group (M i)] {f : κ → ι} (hf : Function.Injective f) :
    Function.Injective (lift (M := fun k ↦ M (f k)) fun k ↦ of (M := M) (i := f k)) := by
  classical
  by_cases hne : IsEmpty κ
  · have : Subsingleton (CoprodI fun k : κ ↦ M (f k)) := ⟨fun x y ↦ by
      have h1 : ∀ z : CoprodI (fun k : κ ↦ M (f k)), z = 1 := fun z ↦ by
        induction z using induction_on with
        | one => rfl | of k => exact False.elim (hne.false k)
        | mul _ _ hx hy => rw [hx, hy, mul_one]
      rw [h1 x, h1 y]⟩
    exact Function.injective_of_subsingleton _
  · let ret : CoprodI M →* CoprodI (fun k ↦ M (f k)) := lift fun i ↦
      if h : ∃ k, f k = i then (of (M := fun k ↦ M (f k)) (i := Classical.choose h)).comp
        ((Classical.choose_spec h).symm.rec (motive := fun z _ ↦ M i →* M z) (MonoidHom.id _))
      else 1
    have hcomp : ret.comp (lift (M := fun k ↦ M (f k)) fun k ↦ of (M := M) (i := f k)) =
        MonoidHom.id _ := by
      refine ext_hom _ _ fun k ↦ MonoidHom.ext fun g ↦ ?_
      have hex : ∃ k', f k' = f k := ⟨k, rfl⟩
      simp only [MonoidHom.comp_apply, lift_of, MonoidHom.id_apply, ret, dite_eq_left hex]
      exact of_comp_rec_eq M f (hf (Classical.choose_spec hex)) (Classical.choose_spec hex).symm g
    exact (Function.LeftInverse.injective (DFunLike.congr_fun hcomp))

/-- Restricting `IsInternal A` along an injective `f : κ → ι` yields `IsInternal` in
`⨆ k, A (f k)`. -/
theorem IsInternal.subgroupOf_iSup {ι κ G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternal A) {f : κ → ι} (hf : Function.Injective f) :
    IsInternal (fun k : κ ↦ (A (f k)).subgroupOf (⨆ k' : κ, A (f k'))) := by
  let H : Subgroup G := ⨆ k' : κ, A (f k')
  let φ : CoprodI (fun k : κ ↦ ↥((A (f k)).subgroupOf H)) →* H :=
    lift fun k ↦ ((A (f k)).subgroupOf H).subtype
  refine ⟨?_, ?_⟩
  · let eFac : ∀ k : κ, ↥((A (f k)).subgroupOf H) ≃* ↥(A (f k)) := fun k ↦
      Subgroup.subgroupOfEquivOfLe (le_iSup (fun k' ↦ A (f k')) k)
    let eCongr : CoprodI (fun k : κ ↦ ↥((A (f k)).subgroupOf H)) ≃*
        CoprodI (fun k : κ ↦ ↥(A (f k))) := MulEquiv.coprodICongr eFac
    let incl : CoprodI (fun k : κ ↦ ↥(A (f k))) →* CoprodI (fun i : ι ↦ ↥(A i)) :=
      lift fun k ↦ of (M := fun i ↦ ↥(A i)) (i := f k)
    have hcomp : H.subtype.comp φ = (lift fun i ↦ (A i).subtype).comp (incl.comp eCongr) :=
      ext_hom _ _ fun k ↦ MonoidHom.ext fun x ↦ by simp [φ, incl, eCongr, eFac]
    intro x y hxy
    have hxy' : (H.subtype.comp φ) x = (H.subtype.comp φ) y := congrArg H.subtype hxy
    rw [hcomp] at hxy'
    exact eCongr.injective ((lift_comp_of_injective_of_injective (fun i ↦ ↥(A i)) hf) (h.1 hxy'))
  · rw [← MonoidHom.range_eq_top, range_eq_iSup]; simp_rw [Subgroup.range_subtype]
    apply Subgroup.map_injective H.subtype_injective
    rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype]
    exact congrArg iSup (funext fun k ↦
      Subgroup.map_subgroupOf_eq_of_le (le_iSup (fun k' ↦ A (f k')) k))

/-- Splitting off a single factor `A i₀` from `IsInternal A` gives
`Monoid.Coprod.IsInternal (A i₀) (⨆ j : {j // j ≠ i₀}, A j.1)`. -/
theorem IsInternal.splitSingle {ι G : Type*} [Group G] {A : ι → Subgroup G}
    (h : IsInternal A) (i₀ : ι) :
    Monoid.Coprod.IsInternal (A i₀) (⨆ j : {j : ι // j ≠ i₀}, A j.1) := by
  let H : Subgroup G := ⨆ j : {j : ι // j ≠ i₀}, A j.1
  let eFac : ∀ j : {j : ι // j ≠ i₀}, ↥(A j.1) ≃* ↥((A j.1).subgroupOf H) := fun j ↦
    (Subgroup.subgroupOfEquivOfLe (le_iSup (fun k : {k : ι // k ≠ i₀} ↦ A k.1) j)).symm
  let eRest : CoprodI (fun j : {j : ι // j ≠ i₀} ↦ ↥(A j.1)) ≃* H :=
    (MulEquiv.coprodICongr eFac).trans (h.subgroupOf_iSup Subtype.coe_injective).mulEquiv
  let e : A i₀ ∗ H ≃* G := (MulEquiv.coprodCongr (MulEquiv.refl _) eRest.symm).trans
    ((coprodEquivSingleErase i₀).symm.trans h.mulEquiv)
  refine Monoid.Coprod.IsInternal.of_mulEquiv e (fun a ↦ by simp [e]) fun b ↦ ?_
  obtain ⟨w, rfl⟩ := eRest.surjective b
  induction w using induction_on with
  | one => simp [e]
  | of j x =>
    have h1 : e (_root_.Monoid.Coprod.inr (eRest (of (i := j) x))) =
        h.mulEquiv ((coprodEquivSingleErase i₀).symm (_root_.Monoid.Coprod.inr (of (i :=
          j) x))) := by simp [e]
    rw [h1, coprodEquivSingleErase_symm_apply_inr, lift_of, mulEquiv_apply_of]; simp [eRest, eFac]
  | mul u v hu hv => simp only [map_mul, Subgroup.coe_mul] at hu hv ⊢; rw [hu, hv]

/-- Each inner family `d ↦ (B i d).subgroupOf (⨆ d', B i d')` of a sigma-indexed internal free
product is an internal free product of `⨆ d', B i d'`. -/
theorem IsInternal.sigma_factor {ι G : Type*} {J : ι → Type*} [Group G]
    {B : (i : ι) → J i → Subgroup G}
    (h : IsInternal (fun p : Σ i, J i ↦ B p.1 p.2)) (i : ι) :
    IsInternal (fun d : J i ↦ (B i d).subgroupOf (⨆ d' : J i, B i d')) :=
  h.subgroupOf_iSup (f := fun d : J i ↦ (⟨i, d⟩ : Σ k, J k)) fun _ _ hEq ↦
    eq_of_heq (Sigma.mk.inj_iff.mp hEq).2

/-- The outer joined subgroups `A i := ⨆ d : J i, B i d` of a sigma-indexed internal free product
form an internal free product of `G`. -/
theorem IsInternal.sigma_outer {ι G : Type*} {J : ι → Type*} [Group G]
    {B : (i : ι) → J i → Subgroup G} (h : IsInternal (fun p : Σ i, J i ↦ B p.1 p.2)) :
    IsInternal (fun i : ι ↦ ⨆ d : J i, B i d) := by
  let A : ι → Subgroup G := fun i ↦ ⨆ d : J i, B i d
  let eFac : ∀ i (d : J i), ↥(B i d) ≃* ↥((B i d).subgroupOf (A i)) := fun i d ↦
    (Subgroup.subgroupOfEquivOfLe (le_iSup (fun d' : J i ↦ B i d') d)).symm
  let eInner : ∀ i, CoprodI (fun d : J i ↦ ↥(B i d)) ≃* ↥(A i) := fun i ↦
    (MulEquiv.coprodICongr (eFac i)).trans (h.sigma_factor i).mulEquiv
  let e : CoprodI (fun i ↦ ↥(A i)) ≃* G :=
    (MulEquiv.coprodICongr fun i ↦ (eInner i).symm).trans
      ((coprodEquivSigma (fun i d ↦ ↥(B i d))).symm.trans h.mulEquiv)
  refine IsInternal.of_mulEquiv e fun i x ↦ ?_
  obtain ⟨w, rfl⟩ := (eInner i).surjective x
  induction w using induction_on with
  | one => simp [e]
  | of d y =>
    have h1 : e (of (i := i) (eInner i (of (i := d) y))) =
        h.mulEquiv ((coprodEquivSigma (fun i d ↦ ↥(B i d))).symm (of (i := i) (of (i := d) y))) :=
      by simp [e]
    rw [h1, coprodEquivSigma_symm_apply_of, mulEquiv_apply_of]; simp [eInner, eFac]
  | mul u v hu hv => simp only [map_mul, Subgroup.coe_mul] at hu hv ⊢; rw [hu, hv]

/-- In an indexed internal free product `IsInternal A`, the family `A` is supremum-independent. -/
theorem IsInternal.iSupIndep {ι G : Type*} [Group G] {A : ι → Subgroup G} (h : IsInternal A) :
    iSupIndep A := fun i₀ ↦ by rw [iSup_subtype']; exact (h.splitSingle i₀).disjoint

/-- In an indexed internal free product `IsInternal A`, distinct factors intersect trivially. -/
theorem IsInternal.disjoint {ι G : Type*} [Group G] {A : ι → Subgroup G} (h : IsInternal A)
    {i j : ι} (hij : i ≠ j) : Disjoint (A i) (A j) := h.iSupIndep.pairwiseDisjoint hij

end InternalSplitting

/-! ### 3. Categorical Coproduct in `GrpCat` and Uniqueness from Reduced Words -/

section CategoricalAndWordEquiv

section Cofan
variable {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)]

/-- Categorical cofan in `GrpCat.{u}` with apex `GrpCat.of (CoprodI G)` and factor inclusions. -/
@[expose] def cofan : CategoryTheory.Limits.Cofan (fun i ↦ GrpCat.of (G i)) :=
  CategoryTheory.Limits.Cofan.mk (GrpCat.of (CoprodI G))
    (fun i ↦ GrpCat.ofHom (of (M := G) (i := i)))

/-- Definitional unfolding of `Monoid.CoprodI.cofan`. -/
theorem cofan_def : cofan G = CategoryTheory.Limits.Cofan.mk (GrpCat.of (CoprodI G))
    (fun i ↦ GrpCat.ofHom (of (M := G) (i := i))) := rfl

/-- The apex of `Monoid.CoprodI.cofan G` is `GrpCat.of (CoprodI G)`. -/
@[simp, grind =] theorem cofan_pt : (cofan G).pt = GrpCat.of (CoprodI G) := rfl

/-- The `i`-th injection of `Monoid.CoprodI.cofan G` is `GrpCat.ofHom (CoprodI.of (i := i))`. -/
@[simp, grind =] theorem cofan_inj (i : ι) :
    (cofan G).inj i = GrpCat.ofHom (of (M := G) (i := i)) := rfl

/-- `Monoid.CoprodI.cofan G` is a colimit cofan in `GrpCat.{u}`. -/
@[expose] def isColimitCofan : CategoryTheory.Limits.IsColimit (cofan G) :=
  CategoryTheory.Limits.Cofan.IsColimit.mk (cofan G)
    (fun s ↦ GrpCat.ofHom (lift fun i ↦ (s.inj i).hom))
    (fun _s i ↦ GrpCat.hom_ext (lift_comp_of _ i))
    (fun _s _m hm ↦ GrpCat.hom_ext (ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦
      congrArg (fun φ : GrpCat.of (G i) ⟶ _s.pt ↦ φ x) (hm i)))

/-- The colimit descent morphism of `Monoid.CoprodI.isColimitCofan G` on a cofan `s`. -/
@[simp, grind =] theorem isColimitCofan_desc
    (s : CategoryTheory.Limits.Cofan (fun i ↦ GrpCat.of (G i))) :
    (isColimitCofan G).desc s = GrpCat.ofHom (lift fun i ↦ (s.inj i).hom) := rfl

end Cofan

private lemma lift_word_prod {ι K : Type*} {G : ι → Type*} [∀ i, Group (G i)] [Group K]
    (f : ∀ i, G i →* K) (w : Word G) :
    lift f w.prod = (w.toList.map fun l ↦ f l.1 l.2).prod := by
  rw [Word.prod, map_list_prod, List.map_map]; rfl

section WordEquiv
variable {ι K : Type*} {G : ι → Type*} [∀ i, Group (G i)] [Group K]
  (f : ∀ i, G i →* K) (e : Word G ≃ K)
  (he : ∀ w : Word G, e w = (w.toList.map fun l ↦ f l.1 l.2).prod)

/-- Constructs `CoprodI G ≃* K` (with explicit inverse `k ↦ (e.symm k).prod`) when `f` induces a
bijection `e : Word G ≃ K` via `w ↦ (w.toList.map fun l ↦ f l.1 l.2).prod`. -/
def mulEquivOfWordEquiv : CoprodI G ≃* K where
  toFun x := lift f x
  invFun k := (e.symm k).prod
  left_inv x := by
    dsimp only
    have hx : e (toWord x) = lift f x := by rw [he, ← lift_word_prod, prod_toWord]
    rw [e.symm_apply_eq.mpr hx.symm, prod_toWord]
  right_inv k := by dsimp only; rw [lift_word_prod, ← he, e.apply_symm_apply]
  map_mul' := (lift f).map_mul

/-- Definitional unfolding of `Monoid.CoprodI.mulEquivOfWordEquiv`. -/
theorem mulEquivOfWordEquiv_def : (mulEquivOfWordEquiv f e he).toMonoidHom = lift f := by rfl

/-- Evaluating `mulEquivOfWordEquiv f e he` on `of x` yields `f i x`. -/
@[simp, grind =] theorem mulEquivOfWordEquiv_apply_of {i : ι} (x : G i) :
    mulEquivOfWordEquiv f e he (of x) = f i x := lift_of f x

/-- Evaluating `mulEquivOfWordEquiv f e he` on `w.prod` yields `e w`. -/
@[simp, grind =] theorem mulEquivOfWordEquiv_apply_prod (w : Word G) :
    mulEquivOfWordEquiv f e he w.prod = e w := (lift_word_prod f w).trans (he w).symm

/-- Evaluating `(mulEquivOfWordEquiv f e he).symm` on `k : K` yields `(e.symm k).prod`. -/
@[simp, grind =] theorem mulEquivOfWordEquiv_symm_apply (k : K) :
    (mulEquivOfWordEquiv f e he).symm k = (e.symm k).prod := by rfl

end WordEquiv

end CategoricalAndWordEquiv

/-! ### 4. Factor Retractions, Congruence Extension, and Factor Normal-Closure Quotients -/

section FactorRetractionsAndQuotients

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- The retraction `CoprodI G →* G i₀` sending `of x` at `i₀` to `x` and others to `1`. -/
@[expose] noncomputable def singleProj (i₀ : ι) : CoprodI G →* G i₀ := by
  classical exact lift fun i ↦ if h : i = i₀ then h ▸ MonoidHom.id (G i₀) else 1

/-- Definitional unfolding of `Monoid.CoprodI.singleProj`. -/
theorem singleProj_def (i₀ : ι) :
    singleProj (G := G) i₀ = @lift ι G _ (G i₀) _ (fun i ↦
      @dite (G i →* G i₀) (i = i₀) (Classical.propDecidable _)
        (fun h ↦ h ▸ MonoidHom.id (G i₀)) (fun _ ↦ 1)) := by rfl

/-- Evaluating `singleProj i₀` on `of x` (`x : G i₀`) yields `x`. -/
@[simp, grind =] theorem singleProj_of_self (i₀ : ι) (x : G i₀) :
    singleProj (G := G) i₀ (of x) = x := by
  rw [singleProj_def, lift_of, dite_eq_left (rfl : i₀ = i₀)]; rfl

/-- Evaluating `singleProj i₀` on `of x` (`x : G j`, `j ≠ i₀`) yields `1`. -/
@[simp, grind =] theorem singleProj_of_ne {i₀ j : ι} (hij : j ≠ i₀) (x : G j) :
    singleProj (G := G) i₀ (of x) = 1 := by
  rw [singleProj_def, lift_of, dite_eq_right hij]; rfl

/-- The factor retraction `singleProj i₀ : CoprodI G →* G i₀` is surjective. -/
theorem singleProj_surjective (i₀ : ι) : Function.Surjective (singleProj (G := G) i₀) :=
  Function.RightInverse.surjective (singleProj_of_self i₀)

/-- Every canonical factor subgroup `(of (M := G) (i := i₀)).range ≤ CoprodI G` satisfies
`Subgroup.HasCongruenceExtension`. -/
instance instHasCongruenceExtensionOfRange (i₀ : ι) :
    (of (M := G) (i := i₀)).range.HasCongruenceExtension := by
  let r : CoprodI G →* (of (M := G) (i := i₀)).range :=
    (of (M := G) (i := i₀)).rangeRestrict.comp (singleProj i₀)
  refine Subgroup.HasCongruenceExtension.of_retract r fun x ↦ ?_
  obtain ⟨g, hg⟩ := x.2
  apply Subtype.ext; change of (singleProj i₀ (x : CoprodI G)) = (x : CoprodI G)
  rw [← hg, singleProj_of_self]

/-- Inclusion of the complementary free product (omitting index `i₀`) into `CoprodI G`. -/
@[expose] def eraseIncl (i₀ : ι) : CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1) →* CoprodI G :=
  lift fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1)

/-- Definitional unfolding of `Monoid.CoprodI.eraseIncl`. -/
theorem eraseIncl_def (i₀ : ι) :
    eraseIncl (G := G) i₀ = lift fun j : {j : ι // j ≠ i₀} ↦ of (M := G) (i := j.1) := rfl

/-- Evaluating `eraseIncl i₀` on `of x` yields `of x` in `CoprodI G`. -/
@[simp, grind =] theorem eraseIncl_of (i₀ : ι) (j : {j : ι // j ≠ i₀}) (x : G j.1) :
    eraseIncl (G := G) i₀ (of x) = of x := lift_of _ x

/-- The range of `eraseIncl i₀` is `⨆ j : {j : ι // j ≠ i₀}, (of j.1).range`. -/
@[simp, grind =] theorem eraseIncl_range (i₀ : ι) :
    (eraseIncl (G := G) i₀).range =
      ⨆ j : {j : ι // j ≠ i₀}, (of (M := G) (i := j.1)).range :=
  range_eq_iSup (fun j : {j : ι // j ≠ i₀} ↦ G j.1) (fun j ↦ of (M := G) (i := j.1))

/-- Projection `CoprodI G →* CoprodI (fun j : {j // j ≠ i₀} ↦ G j.1)` killing factor `i₀`. -/
@[expose] noncomputable def eraseProj (i₀ : ι) :
    CoprodI G →* CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1) := by
  classical exact lift fun i ↦
    if h : i = i₀ then 1 else of (M := fun j : {j : ι // j ≠ i₀} ↦ G j.1) (i := ⟨i, h⟩)

/-- Definitional unfolding of `Monoid.CoprodI.eraseProj`. -/
theorem eraseProj_def (i₀ : ι) :
    eraseProj (G := G) i₀ =
      @lift ι G _ (CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1)) _ (fun i ↦
        @dite (G i →* CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1)) (i = i₀)
          (Classical.propDecidable _) (fun _ ↦ 1)
          (fun h ↦ of (M := fun j : {j : ι // j ≠ i₀} ↦ G j.1) (i := ⟨i, h⟩))) := by rfl

/-- Evaluating `eraseProj i₀` on `of x` (`x : G i₀`) yields `1`. -/
@[simp, grind =] theorem eraseProj_of_self (i₀ : ι) (x : G i₀) :
    eraseProj (G := G) i₀ (of x) = 1 := by
  rw [eraseProj_def, lift_of, dite_eq_left (rfl : i₀ = i₀)]; rfl

/-- Evaluating `eraseProj i₀` on `of x` (`x : G j`, `j ≠ i₀`) yields `of (i := ⟨j, hij⟩) x`. -/
@[simp, grind =] theorem eraseProj_of_ne {i₀ j : ι} (hij : j ≠ i₀) (x : G j) :
    eraseProj (G := G) i₀ (of x) =
      of (M := fun k : {k : ι // k ≠ i₀} ↦ G k.1) (i := ⟨j, hij⟩) x := by
  rw [eraseProj_def, lift_of, dite_eq_right hij]

/-- `eraseProj i₀` is a left inverse to `eraseIncl i₀`. -/
@[simp, grind =] theorem eraseProj_comp_eraseIncl (i₀ : ι) :
    (eraseProj (G := G) i₀).comp (eraseIncl i₀) = MonoidHom.id _ :=
  ext_hom _ _ fun j ↦ MonoidHom.ext fun x ↦ by simp [j.2]

/-- `eraseProj i₀` is surjective. -/
theorem eraseProj_surjective (i₀ : ι) : Function.Surjective (eraseProj (G := G) i₀) :=
  Function.RightInverse.surjective (DFunLike.congr_fun (eraseProj_comp_eraseIncl i₀))

/-- `eraseIncl i₀` is injective. -/
theorem eraseIncl_injective (i₀ : ι) : Function.Injective (eraseIncl (G := G) i₀) :=
  Function.LeftInverse.injective (DFunLike.congr_fun (eraseProj_comp_eraseIncl i₀))

/-- The kernel of `eraseProj i₀` is `Subgroup.normalClosure ((of (i := i₀)).range : Set _)`. -/
theorem ker_eraseProj (i₀ : ι) :
    (eraseProj (G := G) i₀).ker =
      Subgroup.normalClosure ((of (M := G) (i := i₀)).range : Set (CoprodI G)) :=
  ker_eq_normalClosure_of_section (eraseProj i₀) (eraseIncl i₀) _
    (fun _ hx ↦ by rcases hx with ⟨x, rfl⟩; simp) <| by
      refine ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp only [MonoidHom.comp_apply, eraseProj_of_self, map_one, QuotientGroup.mk'_apply]
        have hx : of (M := G) (i := i) x ∈ (of (M := G) (i := i)).range := ⟨x, rfl⟩
        exact ((QuotientGroup.eq_one_iff (of (M := G) (i := i) x)).mpr
          (Subgroup.subset_normalClosure hx)).symm
      · simp only [MonoidHom.comp_apply, eraseProj_of_ne hi, eraseIncl_of]

/-- `Subgroup.normalClosure (of (i := i₀)).range` intersects the complementary join trivially. -/
theorem inf_normalClosure_of_iSup_ne_eq_bot (i₀ : ι) :
    Subgroup.normalClosure ((of (M := G) (i := i₀)).range : Set (CoprodI G)) ⊓
        (⨆ j : {j : ι // j ≠ i₀}, (of (M := G) (i := j.1)).range) = ⊥ := by
  rw [← ker_eraseProj i₀, ← eraseIncl_range i₀, Subgroup.eq_bot_iff_forall]
  rintro x ⟨hxker, y, rfl⟩
  have hxker' : eraseIncl i₀ y ∈ (eraseProj (G := G) i₀).ker := hxker
  rw [MonoidHom.mem_ker] at hxker'
  have hy : y = 1 := by
    have h := DFunLike.congr_fun (eraseProj_comp_eraseIncl (G := G) i₀) y
    rw [MonoidHom.comp_apply, hxker', MonoidHom.id_apply] at h; exact h.symm
  rw [hy, map_one]

/-- Isomorphism identifying `⨆ j : {j // j ≠ i₀}, (of j.1).range` with the erased free product.
-/
@[expose] noncomputable def iSupNeMulEquiv (i₀ : ι) :
    ↥(⨆ j : {j : ι // j ≠ i₀}, (of (M := G) (i := j.1)).range) ≃*
      CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1) :=
  (MulEquiv.subgroupCongr (eraseIncl_range i₀).symm).trans
    (MonoidHom.ofLeftInverse (fun x ↦ show eraseProj i₀ (eraseIncl i₀ x) = x from
      DFunLike.congr_fun (eraseProj_comp_eraseIncl i₀) x)).symm

/-- Definitional unfolding of `Monoid.CoprodI.iSupNeMulEquiv`. -/
theorem iSupNeMulEquiv_def (i₀ : ι) :
    iSupNeMulEquiv (G := G) i₀ =
      (MulEquiv.subgroupCongr (eraseIncl_range i₀).symm).trans
        (MonoidHom.ofLeftInverse (fun x ↦ show eraseProj i₀ (eraseIncl i₀ x) = x from
          DFunLike.congr_fun (eraseProj_comp_eraseIncl i₀) x)).symm := rfl

/-- Evaluating `iSupNeMulEquiv i₀` on `x` yields `eraseProj i₀ (x : CoprodI G)`. -/
@[simp, grind =] theorem iSupNeMulEquiv_apply_coe (i₀ : ι)
    (x : ↥(⨆ j : {j : ι // j ≠ i₀}, (of (M := G) (i := j.1)).range)) :
    iSupNeMulEquiv (G := G) i₀ x = eraseProj i₀ (x : CoprodI G) := rfl

/-- Coercing `(iSupNeMulEquiv i₀).symm w` to `CoprodI G` yields `eraseIncl i₀ w`. -/
@[simp, grind =] theorem iSupNeMulEquiv_symm_apply_coe (i₀ : ι)
    (w : CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1)) :
    ((iSupNeMulEquiv (G := G) i₀).symm w : CoprodI G) = eraseIncl i₀ w := rfl

/-- Quotienting `CoprodI G` by `Subgroup.normalClosure (Set.range (of (i := i₀)))` yields the
erased free product. -/
@[expose] noncomputable def quotientNormalClosureFactorEquiv (i₀ : ι) :
    (CoprodI G ⧸ Subgroup.normalClosure (Set.range (of (M := G) (i := i₀)))) ≃*
      CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_eraseProj i₀).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (eraseProj i₀) (eraseIncl i₀)
      (fun x ↦ DFunLike.congr_fun (eraseProj_comp_eraseIncl i₀) x))

/-- Definitional unfolding of `Monoid.CoprodI.quotientNormalClosureFactorEquiv`. -/
theorem quotientNormalClosureFactorEquiv_def (i₀ : ι) :
    quotientNormalClosureFactorEquiv (G := G) i₀ =
      (QuotientGroup.quotientMulEquivOfEq (ker_eraseProj i₀).symm).trans
        (QuotientGroup.quotientKerEquivOfRightInverse (eraseProj i₀) (eraseIncl i₀)
          (fun x ↦ DFunLike.congr_fun (eraseProj_comp_eraseIncl i₀) x)) := rfl

/-- Evaluating `quotientNormalClosureFactorEquiv i₀` on the coset of `w` gives `eraseProj i₀ w`. -/
@[simp, grind =] theorem quotientNormalClosureFactorEquiv_mk (i₀ : ι) (w : CoprodI G) :
    quotientNormalClosureFactorEquiv (G := G) i₀ (w : CoprodI G ⧸ _) = eraseProj i₀ w := rfl

/-- Evaluating `(quotientNormalClosureFactorEquiv i₀).symm` on `w` gives the coset of
`eraseIncl i₀ w`. -/
@[simp, grind =] theorem quotientNormalClosureFactorEquiv_symm_apply (i₀ : ι)
    (w : CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.1)) :
    (quotientNormalClosureFactorEquiv (G := G) i₀).symm w = (eraseIncl i₀ w : CoprodI G ⧸ _) :=
  rfl

/-- When `j₀ ≠ i₀` and both `G i₀` and `G j₀` are nontrivial, `(of (i := i₀)).range` is not normal.
-/
theorem not_normal_of_range {i₀ j₀ : ι} (hij : j₀ ≠ i₀) [Nontrivial (G i₀)] [Nontrivial (G j₀)] :
    ¬ (of (M := G) (i := i₀)).range.Normal := by
  intro hnorm
  obtain ⟨a, ha⟩ := exists_ne (1 : G i₀); obtain ⟨b, hb⟩ := exists_ne (1 : G j₀)
  obtain ⟨c, hc⟩ := hnorm.conj_mem (of a) ⟨a, rfl⟩ (of b)
  let wd : Word G :=
    { toList := [⟨j₀, b⟩, ⟨i₀, a⟩, ⟨j₀, b⁻¹⟩]
      ne_one := fun l hl ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl; exacts [hb, ha, inv_ne_one.mpr hb]
      chain_ne := List.isChain_cons_cons.mpr ⟨hij, List.isChain_pair.mpr hij.symm⟩ }
  have hlen3 : wordLen (of b * of a * (of b)⁻¹ : CoprodI G) = 3 := by
    rw [show (of b * of a * (of b)⁻¹ : CoprodI G) = wd.prod by simp [wd, Word.prod, mul_assoc],
      wordLen_def, toWord_prod]; rfl
  have hlen1 : wordLen (of c : CoprodI G) ≤ 1 := wordLen_le_one_iff.mpr (Or.inr ⟨i₀, c, rfl⟩)
  rw [hc] at hlen1; omega

/-- Pushing `Subgroup.normalClosure (of '' N)` along `singleProj i₀` lands in `N` when `N ◁ G i₀`.
-/
theorem singleProj_map_normalClosure_le {i₀ : ι} (N : Subgroup (G i₀)) [N.Normal] :
    (Subgroup.normalClosure ((of (M := G) (i := i₀)) '' (N : Set (G i₀)))).map (singleProj i₀) ≤
      N := by
  rw [Subgroup.map_le_iff_le_comap]
  exact Subgroup.normalClosure_le_normal (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)

/-- Pushing `Subgroup.normalClosure (of '' S)` along `singleProj i₀` equals
`Subgroup.normalClosure S`. -/
theorem singleProj_map_normalClosure_set_eq {i₀ : ι} (S : Set (G i₀)) :
    (Subgroup.normalClosure ((of (M := G) (i := i₀)) '' S)).map (singleProj i₀) =
      Subgroup.normalClosure S := by
  refine le_antisymm
    ((Subgroup.map_normalClosure_le _ _).trans (Subgroup.normalClosure_mono (by
      rintro x ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa using hs))) ?_
  have : ((Subgroup.normalClosure ((of (M := G) (i := i₀)) '' S)).map (singleProj i₀)).Normal :=
    Subgroup.Normal.map inferInstance _ (singleProj_surjective i₀)
  exact Subgroup.normalClosure_le_normal fun s hs ↦
    ⟨of s, Subgroup.subset_normalClosure ⟨s, hs, rfl⟩, singleProj_of_self i₀ s⟩

/-- For `N ◁ G i₀`, intersecting `Subgroup.normalClosure (of '' N)` with `(of (i := i₀)).range`
recovers `N.map (of (i := i₀))`. -/
theorem normalClosure_of_inf_range_eq {i₀ : ι} (N : Subgroup (G i₀)) [N.Normal] :
    Subgroup.normalClosure ((of (M := G) (i := i₀)) '' (N : Set (G i₀))) ⊓
        (of (M := G) (i := i₀)).range = N.map (of (M := G) (i := i₀)) := by
  refine le_antisymm ?_ (le_inf (Subgroup.map_le_iff_le_comap.mpr fun x hx ↦
    Subgroup.subset_normalClosure ⟨x, hx, rfl⟩) (by rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩))
  rintro _ ⟨hnc, g, rfl⟩
  exact Subgroup.mem_map.mpr
    ⟨g, by simpa using singleProj_map_normalClosure_le N ⟨of g, hnc, rfl⟩, rfl⟩

end FactorRetractionsAndQuotients

end Monoid.CoprodI

/-! ### 5. Binary Non-Normality and Active `[Nontrivial]` Witnesses -/

namespace Monoid.Coprod

open _root_.Monoid.Coprod
open scoped _root_.Monoid.Coprod

section Witnesses

private def boolULiftFamily (A : Type u) (B : Type v) : Bool → Type (max u v) :=
  Bool.rec (ULift.{v} A) (ULift.{u} B)

@[instance_reducible]
private instance instGroupBoolULiftFamily (A : Type u) (B : Type v) [Group A] [Group B] :
    ∀ b : Bool, Group (boolULiftFamily A B b) :=
  Bool.rec (motive := fun b ↦ Group (boolULiftFamily A B b))
    (inferInstance : Group (ULift.{v} A)) (inferInstance : Group (ULift.{u} B))

/-- In a binary free product `A ∗ B` of nontrivial groups, `inl.range` is not normal. -/
theorem not_normal_inl_range {A : Type u} {B : Type v} [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] : ¬ (inl : A →* A ∗ B).range.Normal := by
  let U := boolULiftFamily A B
  let toFalse : A →* U false := ⟨⟨ULift.up, rfl⟩, fun _ _ ↦ rfl⟩
  let toTrue : B →* U true := ⟨⟨ULift.up, rfl⟩, fun _ _ ↦ rfl⟩
  let ofFalse : U false →* A := ⟨⟨ULift.down, rfl⟩, fun _ _ ↦ rfl⟩
  let ofTrue : U true →* B := ⟨⟨ULift.down, rfl⟩, fun _ _ ↦ rfl⟩
  let e : A ∗ B ≃* _root_.Monoid.CoprodI U := MonoidHom.toMulEquiv
    (lift ((_root_.Monoid.CoprodI.of (M := U) (i := false)).comp toFalse)
      ((_root_.Monoid.CoprodI.of (M := U) (i := true)).comp toTrue))
    (_root_.Monoid.CoprodI.lift (Bool.rec (inl.comp ofFalse) (inr.comp ofTrue)))
    (hom_ext (MonoidHom.ext fun _ ↦ rfl) (MonoidHom.ext fun _ ↦ rfl))
    (_root_.Monoid.CoprodI.ext_hom _ _ fun b ↦ by
      cases b with
      | false => exact MonoidHom.ext fun ⟨_⟩ ↦ rfl
      | true => exact MonoidHom.ext fun ⟨_⟩ ↦ rfl)
  have himg : (inl : A →* A ∗ B).range.map (e : A ∗ B →* _root_.Monoid.CoprodI U) =
      (_root_.Monoid.CoprodI.of (M := U) (i := false)).range := by
    ext w; simp only [Subgroup.mem_map, MonoidHom.mem_range]
    exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨ULift.up a, rfl⟩,
      by rintro ⟨⟨a⟩, rfl⟩; exact ⟨inl a, ⟨a, rfl⟩, rfl⟩⟩
  intro hnorm
  have hntA : Nontrivial (U false) := by
    obtain ⟨a, ha⟩ := exists_ne (1 : A); exact ⟨⟨ULift.up a, 1, fun h ↦ ha (congrArg ULift.down h)⟩⟩
  have hntB : Nontrivial (U true) := by
    obtain ⟨b, hb⟩ := exists_ne (1 : B); exact ⟨⟨ULift.up b, 1, fun h ↦ hb (congrArg ULift.down h)⟩⟩
  exact Monoid.CoprodI.not_normal_of_range (G := U) (by decide : true ≠ false)
    (himg ▸ (MulEquiv.normal_map_iff.mpr hnorm))

/-- In a binary free product `A ∗ B` of nontrivial groups, `inr.range` is not normal. -/
theorem not_normal_inr_range {A B : Type*} [Group A] [Group B] [Nontrivial A] [Nontrivial B] :
    ¬ (inr : B →* A ∗ B).range.Normal := by
  intro hnorm
  have heq : (inr : B →* A ∗ B).range.map (swap A B) = (inl : B →* B ∗ A).range := by
    ext w; simp only [Subgroup.mem_map, MonoidHom.mem_range]
    exact ⟨by rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨b, rfl⟩,
      by rintro ⟨b, rfl⟩; exact ⟨inr b, ⟨b, rfl⟩, rfl⟩⟩
  exact not_normal_inl_range
    (heq ▸ (MulEquiv.normal_map_iff (f := MulEquiv.coprodComm A B)).mpr hnorm)

/-- Positive witness: `Multiplicative ℤ ∗ Multiplicative ℤ` decomposes internally via
`inl.range` and `inr.range`, with nontrivial quotient and non-normal left factor. -/
private theorem multiplicative_int_freeProduct_witness :
    Nontrivial (Multiplicative ℤ) ∧
      IsInternal (inl : Multiplicative ℤ →* Multiplicative ℤ ∗ Multiplicative ℤ).range
        (inr : Multiplicative ℤ →* Multiplicative ℤ ∗ Multiplicative ℤ).range ∧
      Nontrivial ((Multiplicative ℤ ∗ Multiplicative ℤ) ⧸
        Subgroup.normalClosure
          ((inl : Multiplicative ℤ →* Multiplicative ℤ ∗ Multiplicative ℤ).range :
            Set (Multiplicative ℤ ∗ Multiplicative ℤ))) ∧
      ¬ (inl : Multiplicative ℤ →* Multiplicative ℤ ∗ Multiplicative ℤ).range.Normal := by
  have : Nontrivial (Multiplicative ℤ) := ⟨⟨Multiplicative.ofAdd 1, 1, by decide⟩⟩
  have hint := isInternal_inl_inr_range (A := Multiplicative ℤ) (B := Multiplicative ℤ)
  have he : ((Multiplicative ℤ ∗ Multiplicative ℤ) ⧸
      Subgroup.normalClosure
        ((inl : Multiplicative ℤ →* Multiplicative ℤ ∗ Multiplicative ℤ).range :
          Set (Multiplicative ℤ ∗ Multiplicative ℤ))) ≃* Multiplicative ℤ :=
    hint.quotientNormalClosureLeftEquiv.trans
      (MonoidHom.ofLeftInverse
        (f := (inr : Multiplicative ℤ →* Multiplicative ℤ ∗ Multiplicative ℤ))
        (g := snd) snd_apply_inr).symm
  exact ⟨inferInstance, hint, Equiv.nontrivial he.toEquiv, not_normal_inl_range⟩

/-- Negative witness: `(Multiplicative ℤ) × (Multiplicative ℤ)` is not the internal free product
of `(MonoidHom.inl _ _).range` and `(MonoidHom.inr _ _).range`. -/
theorem not_isInternal_prod_multiplicative_int :
    ¬ IsInternal
      (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range
      (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).range := by
  intro hint
  let A := (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range
  let B := (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).range
  have : Nontrivial A := ⟨⟨⟨(Multiplicative.ofAdd 1, 1), Multiplicative.ofAdd 1, rfl⟩, 1,
    fun h ↦ (by decide : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1)
      (congrArg (fun x : A ↦ (x : Multiplicative ℤ × Multiplicative ℤ).1) h)⟩⟩
  have : Nontrivial B := ⟨⟨⟨(1, Multiplicative.ofAdd 1), Multiplicative.ofAdd 1, rfl⟩, 1,
    fun h ↦ (by decide : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1)
      (congrArg (fun x : B ↦ (x : Multiplicative ℤ × Multiplicative ℤ).2) h)⟩⟩
  have hnormA : A.Normal := Subgroup.normal_of_isMulCommutative A
  have hcomap : (inl : A →* A ∗ B).range = A.comap hint.mulEquiv.toMonoidHom := by
    ext w; rw [Subgroup.mem_comap, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    exact ⟨by rintro ⟨a, rfl⟩; exact a.2,
      fun hw ↦ ⟨⟨hint.mulEquiv w, hw⟩,
        hint.mulEquiv.injective (IsInternal.mulEquiv_apply_inl hint _)⟩⟩
  exact not_normal_inl_range (hcomap ▸ Subgroup.normal_comap _)

end Witnesses

end Monoid.Coprod

end PaperLib

end
