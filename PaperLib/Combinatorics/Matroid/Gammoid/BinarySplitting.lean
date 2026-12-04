module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Representable

import PaperLib.Combinatorics.Matroid.EsSplitting.Basic
import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Binary Matroid Splitting, Element Splitting, and Binary Quotients of $M(K_4)$

This module develops the binary splitting operation $M_T$ and element-splitting operation $M'_T$
on arbitrary binary matroids `M : Matroid α` (without `[Finite α]` hypotheses), proves
representation independence, deletion/contraction commutation, and element-splitting minor
identities, constructs the graphic matroids $M(G_1)$ (triangle with two doubled edges and one loop)
and $M(G_3)$ (doubled triangle), and classifies all single-element binary quotients $Q / a$ of
$M(K_4)$.

## Main declarations

- `PaperLib.Matroid.binarySplitVec`, `PaperLib.Matroid.binarySplitVectorMatroid`,
  `PaperLib.Matroid.binarySplit`: binary splitting operation $M_T$ on arbitrary binary matroids.
- `PaperLib.Matroid.binarySplit_delete`, `PaperLib.Matroid.binarySplit_contract`: commutation of
  binary splitting with deletion and with contraction disjoint from `T`.
- `PaperLib.Matroid.binaryElemSplitVec`, `PaperLib.Matroid.binaryElemSplitVectorMatroid`,
  `PaperLib.Matroid.binaryElemSplit`, `PaperLib.Matroid.binaryElemSplit_deleteElem`,
  `PaperLib.Matroid.binaryElemSplit_contractElem`: binary element splitting $M'_T$ and its
  recovery of $M_T$ and $M$ via deletion and contraction of the new element.
- `PaperLib.Graph.triangleTwoDoublesLoop`, `PaperLib.Graph.doubledTriangle`: canonical multigraph
  models for $G_1$ and $G_3$.
- `PaperLib.Matroid.exists_isIso_quotient_cycleMatroidK4`: any single-element binary quotient
  $Q / a$ with $Q \setminus a \cong M(K_4)$ is isomorphic to $M(K_4)$, $M(G_1)$, or $M(G_3)$.
- `PaperLib.Matroid.exists_binarySplit_nonempty_isBinary_and_ne`: non-vacuity and non-triviality
  witness.
-/

public section

open Set Function Submodule

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Binary Splitting and Element Splitting -/

section BinarySplitting

variable {α V : Type*}

/-- Augmented vector family `x ↦ (1_T(x), v x)` in `ZMod 2 × V` defining binary splitting
with respect to `T`. -/
@[expose] noncomputable def binarySplitVec (v : α → V) (T : Set α) (x : α) : ZMod 2 × V := by
  classical exact (if x ∈ T then 1 else 0, v x)

/-- Unfolded definition of `PaperLib.Matroid.binarySplitVec`. -/
theorem binarySplitVec_def (v : α → V) (T : Set α) (x : α) :
    binarySplitVec v T x =
      (by classical exact (if x ∈ T then (1 : ZMod 2) else 0, v x)) := rfl

/-- First coordinate of `binarySplitVec v T x` when `x ∈ T`. -/
@[simp, grind =] theorem binarySplitVec_fst_of_mem (v : α → V) {T : Set α} {x : α} (hx : x ∈ T) :
    (binarySplitVec v T x).1 = 1 := by
  classical simp [binarySplitVec_def, hx]

/-- First coordinate of `binarySplitVec v T x` when `x ∉ T`. -/
@[simp, grind =] theorem binarySplitVec_fst_of_notMem
    (v : α → V) {T : Set α} {x : α} (hx : x ∉ T) :
    (binarySplitVec v T x).1 = 0 := by
  classical simp [binarySplitVec_def, hx]

/-- Second coordinate of `binarySplitVec v T x`. -/
@[simp, grind =] theorem binarySplitVec_snd (v : α → V) (T : Set α) (x : α) :
    (binarySplitVec v T x).2 = v x := by
  classical simp [binarySplitVec_def]

/-- Vector matroid of `binarySplitVec v T` on ground set `E`. -/
@[expose] noncomputable def binarySplitVectorMatroid [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) : Matroid α :=
  vectorMatroid (ZMod 2) (binarySplitVec v T) E

/-- Unfolded definition of `PaperLib.Matroid.binarySplitVectorMatroid`. -/
theorem binarySplitVectorMatroid_def [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) :
    binarySplitVectorMatroid v E T = vectorMatroid (ZMod 2) (binarySplitVec v T) E := rfl

/-- Ground set of `binarySplitVectorMatroid v E T`. -/
@[simp, grind =] theorem binarySplitVectorMatroid_ground [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) : (binarySplitVectorMatroid v E T).E = E := rfl

/-- Every `binarySplitVectorMatroid` is binary. -/
theorem binarySplitVectorMatroid_isBinary [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) : (binarySplitVectorMatroid v E T).IsBinary :=
  vectorMatroid_isRepresentableOver (ZMod 2) _ E

/-- Representation independence of `binarySplitVectorMatroid`: distinct `ZMod 2`-representations
inducing the same vector matroid on `E` yield the same splitting matroid. -/
theorem binarySplitVectorMatroid_congr {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {v₁ : α → V₁} {v₂ : α → V₂} {E T : Set α}
    (hv : vectorMatroid (ZMod 2) v₁ E = vectorMatroid (ZMod 2) v₂ E) :
    binarySplitVectorMatroid v₁ E T = binarySplitVectorMatroid v₂ E T := by
  classical
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [binarySplitVectorMatroid_ground] at hIE
  rw [binarySplitVectorMatroid_def, binarySplitVectorMatroid_def,
    vectorMatroid_indep_iff_linearIndepOn, vectorMatroid_indep_iff_linearIndepOn,
    and_iff_right hIE, and_iff_right hIE,
    linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero,
    linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero]
  refine forall_congr' fun S ↦ forall_congr' fun hSI ↦ forall_congr' fun _ ↦ not_congr ?_
  have hSE : (↑S : Set α) ⊆ E := hSI.trans hIE
  have hfst : ∑ x ∈ S, (binarySplitVec v₁ T x).1 = ∑ x ∈ S, (binarySplitVec v₂ T x).1 :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ T <;> simp [binarySplitVec_def, hx]
  have hsnd : ∑ x ∈ S, (binarySplitVec v₁ T x).2 = 0 ↔
      ∑ x ∈ S, (binarySplitVec v₂ T x).2 = 0 := by
    simpa only [binarySplitVec_snd] using vectorMatroid_zmod2_sum_eq_zero_iff_of_eq hv hSE
  simp_rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero, hfst, hsnd]

/-- The binary splitting matroid $M_T$ of a matroid `M : Matroid α` with respect to `T : Set α`.
For binary `M`, it is defined from any `ZMod 2`-representation of `M` (independent of the choice);
otherwise it falls back to `freeOn M.E`. -/
@[expose] noncomputable def binarySplit (M : Matroid α) (T : Set α) : Matroid α :=
  @dite _ M.IsBinary (Classical.propDecidable _)
    (fun hM ↦
      binarySplitVectorMatroid
        (Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)))
        M.E T)
    (fun _ ↦ freeOn M.E)

/-- Unfolded definition of `PaperLib.Matroid.binarySplit`. -/
theorem binarySplit_def (M : Matroid α) (T : Set α) :
    binarySplit M T =
      @dite _ M.IsBinary (Classical.propDecidable _)
        (fun hM ↦
          binarySplitVectorMatroid
            (Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)))
            M.E T)
        (fun _ ↦ freeOn M.E) := rfl

/-- Ground set of `binarySplit M T`. -/
@[simp, grind =] theorem binarySplit_ground (M : Matroid α) (T : Set α) :
    (binarySplit M T).E = M.E := by
  rw [binarySplit_def]; split_ifs <;> simp

/-- `binarySplit M T` is always binary. -/
theorem binarySplit_isBinary (M : Matroid α) (T : Set α) : (binarySplit M T).IsBinary := by
  rw [binarySplit_def]; split_ifs
  · exact binarySplitVectorMatroid_isBinary _ _ _
  · exact isBinary_freeOn _

/-- `binarySplit M T` is always finitary. -/
theorem binarySplit_finitary (M : Matroid α) (T : Set α) : (binarySplit M T).Finitary :=
  (binarySplit_isBinary M T).finitary

/-- Finite ground set carries over to `binarySplit M T`. -/
instance instFiniteBinarySplit (M : Matroid α) [M.Finite] (T : Set α) :
    (binarySplit M T).Finite := ⟨by rw [binarySplit_ground]; exact M.ground_finite⟩

/-- If `M = vectorMatroid (ZMod 2) v M.E`, then `binarySplit M T` equals
`binarySplitVectorMatroid v M.E T`. -/
theorem binarySplit_eq_binarySplitVectorMatroid [AddCommGroup V] [Module (ZMod 2) V]
    {M : Matroid α} {v : α → V} (hM : M = vectorMatroid (ZMod 2) v M.E) (T : Set α) :
    binarySplit M T = binarySplitVectorMatroid v M.E T := by
  have hbin : M.IsBinary := isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid hM)
  rw [binarySplit_def, dite_eq_left_of_eq_true (eq_true hbin)]
  have hv₀ := Classical.choose_spec ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hbin))
  exact binarySplitVectorMatroid_congr (hv₀.symm.trans hM)

/-- Independence characterization of `binarySplit M T` from a `ZMod 2`-representation `v` of `M`. -/
theorem binarySplit_indep_iff_of_vectorMatroid [AddCommGroup V] [Module (ZMod 2) V]
    {M : Matroid α} {v : α → V} (hM : M = vectorMatroid (ZMod 2) v M.E) (T I : Set α) :
    (binarySplit M T).Indep I ↔
      I ⊆ M.E ∧ LinearIndepOn (ZMod 2) (binarySplitVec v T) I := by
  rw [binarySplit_eq_binarySplitVectorMatroid hM T, binarySplitVectorMatroid_def,
    vectorMatroid_indep_iff_linearIndepOn]

/-- Splitting with respect to `T` depends only on `T ∩ M.E`. -/
@[simp] theorem binarySplit_inter_ground (M : Matroid α) (T : Set α) :
    binarySplit M (T ∩ M.E) = binarySplit M T := by
  by_cases hM : M.IsBinary
  · obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
    rw [binarySplit_eq_binarySplitVectorMatroid hv, binarySplit_eq_binarySplitVectorMatroid hv,
      binarySplitVectorMatroid_def, binarySplitVectorMatroid_def]
    refine vectorMatroid_congr fun x hx ↦ ?_
    by_cases hxT : x ∈ T
    · have hmem : x ∈ T ∩ M.E := ⟨hxT, hx⟩
      ext <;> simp [binarySplitVec_def, hxT, hmem]
    · have hnot : x ∉ T ∩ M.E := fun h ↦ hxT h.1
      ext <;> simp [binarySplitVec_def, hxT, hnot]
  · rw [binarySplit_def]; conv_rhs => rw [binarySplit_def]
    simp only [dite_eq_right_of_eq_false (eq_false hM)]

/-- Binary splitting with respect to the empty set recovers `M` for any binary matroid `M`. -/
theorem binarySplit_empty {M : Matroid α} (hM : M.IsBinary) :
    binarySplit M ∅ = M := by
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  rw [binarySplit_eq_binarySplitVectorMatroid hv, binarySplitVectorMatroid_def]
  let f : (M.E →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2 × (M.E →₀ ZMod 2)) :=
    LinearMap.inr (ZMod 2) (ZMod 2) (M.E →₀ ZMod 2)
  have hcomp : f ∘ v = binarySplitVec v ∅ := funext fun x ↦ by
    classical simp [f, binarySplitVec_def]
  rw [← hcomp, vectorMatroid_comp_of_injective f LinearMap.inr_injective, ← hv]

/-- Commutation of binary splitting with deletion:
`(binarySplit M T) ＼ D = binarySplit (M ＼ D) (T \ D)` for every binary matroid `M` and `D`. -/
theorem binarySplit_delete {M : Matroid α} (hM : M.IsBinary) (T D : Set α) :
    (binarySplit M T) ＼ D = binarySplit (M ＼ D) (T \ D) := by
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  have hMD : M ＼ D = vectorMatroid (ZMod 2) v (M ＼ D).E := by
    rw [delete_ground]; nth_rw 1 [hv]; exact vectorMatroid_delete (ZMod 2) v M.E D
  rw [binarySplit_eq_binarySplitVectorMatroid hv T,
    binarySplit_eq_binarySplitVectorMatroid hMD (T \ D),
    binarySplitVectorMatroid_def, binarySplitVectorMatroid_def,
    vectorMatroid_delete, delete_ground]
  refine vectorMatroid_congr fun x hx ↦ ?_
  by_cases hxT : x ∈ T
  · have hxTD : x ∈ T \ D := ⟨hxT, hx.2⟩
    ext <;> simp [binarySplitVec_def, hxT, hxTD]
  · have hxTD : x ∉ T \ D := fun h ↦ hxT h.1
    ext <;> simp [binarySplitVec_def, hxT, hxTD]

/-- Equivalent form of deletion commutation:
`(binarySplit M T) ＼ D = binarySplit (M ＼ D) T`. -/
theorem binarySplit_delete' {M : Matroid α} (hM : M.IsBinary) (T D : Set α) :
    (binarySplit M T) ＼ D = binarySplit (M ＼ D) T := by
  rw [binarySplit_delete hM, ← binarySplit_inter_ground, ← binarySplit_inter_ground (M ＼ D) T]
  congr 1
  rw [delete_ground]
  ext x; simp only [mem_inter_iff, mem_sdiff]; tauto

/-- Commutation of binary splitting with contraction disjoint from `T`:
`(binarySplit M T) ／ C = binarySplit (M ／ C) T` whenever `Disjoint C T`. -/
theorem binarySplit_contract {M : Matroid α} (hM : M.IsBinary) {T C : Set α}
    (hCT : Disjoint C T) :
    (binarySplit M T) ／ C = binarySplit (M ／ C) T := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  let W : Submodule (ZMod 2) (M.E →₀ ZMod 2) := span (ZMod 2) (v '' (C ∩ M.E))
  have hMC : M ／ C = vectorMatroid (ZMod 2) (Submodule.mkQ W ∘ v) (M ／ C).E := by
    rw [contract_ground]; nth_rw 1 [hv]; exact vectorMatroid_contract (ZMod 2) v M.E C
  rw [binarySplit_eq_binarySplitVectorMatroid hv T,
    binarySplit_eq_binarySplitVectorMatroid hMC T,
    binarySplitVectorMatroid_def, binarySplitVectorMatroid_def,
    vectorMatroid_contract, contract_ground]
  let W' : Submodule (ZMod 2) (ZMod 2 × (M.E →₀ ZMod 2)) :=
    W.map (LinearMap.inr (ZMod 2) (ZMod 2) (M.E →₀ ZMod 2))
  have hW'_eq : span (ZMod 2) (binarySplitVec v T '' (C ∩ M.E)) = W' := by
    refine le_antisymm (span_le.mpr ?_) (Submodule.map_le_iff_le_comap.mpr (span_le.mpr ?_))
    · rintro _ ⟨c, ⟨hcC, hcE⟩, rfl⟩
      refine ⟨v c, subset_span (mem_image_of_mem v ⟨hcC, hcE⟩), ?_⟩
      ext <;> simp [disjoint_left.mp hCT hcC]
    · rintro _ ⟨c, ⟨hcC, hcE⟩, rfl⟩
      have hvec : (0, v c) = binarySplitVec v T c := by
        ext <;> simp [disjoint_left.mp hCT hcC]
      change (0, v c) ∈ span (ZMod 2) (binarySplitVec v T '' (C ∩ M.E))
      rw [hvec]
      exact subset_span (mem_image_of_mem _ ⟨hcC, hcE⟩)
  let ψ : (ZMod 2 × (M.E →₀ ZMod 2)) →ₗ[ZMod 2] (ZMod 2 × ((M.E →₀ ZMod 2) ⧸ W)) :=
    (LinearMap.id (R := ZMod 2) (M := ZMod 2)).prodMap (Submodule.mkQ W)
  have hker : LinearMap.ker ψ = W' := by
    ext ⟨a, u⟩
    simp only [LinearMap.mem_ker, ψ, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      W', Submodule.mem_map, LinearMap.inr_apply]
    constructor
    · rintro ⟨rfl, huW⟩; exact ⟨u, huW, rfl, rfl⟩
    · rintro ⟨y, hyW, hy0, hyu⟩
      exact ⟨hy0.symm, hyu ▸ hyW⟩
  let lift : ((ZMod 2 × (M.E →₀ ZMod 2)) ⧸ W') →ₗ[ZMod 2]
      (ZMod 2 × ((M.E →₀ ZMod 2) ⧸ W)) :=
    W'.liftQ ψ hker.ge
  have hlift_inj : Injective lift :=
    LinearMap.ker_eq_bot.mp (W'.ker_liftQ_eq_bot ψ hker.ge hker.le)
  rw [hW'_eq, ← vectorMatroid_comp_of_injective lift hlift_inj]
  refine vectorMatroid_congr fun x _ ↦ ?_
  change lift (Submodule.mkQ W' (binarySplitVec v T x)) = binarySplitVec (Submodule.mkQ W ∘ v) T x
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  by_cases hxT : x ∈ T <;> ext <;> simp [ψ, binarySplitVec_def, hxT]

/-- Binary splitting commutes with matroid isomorphism. -/
@[expose] noncomputable def Iso.binarySplit {β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (hM : M.IsBinary) (T : Set α) :
    (PaperLib.Matroid.binarySplit M T).Iso (PaperLib.Matroid.binarySplit N (e.image T)) := by
  classical
  let v := Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM))
  have hv : M = vectorMatroid (ZMod 2) v M.E :=
    Classical.choose_spec ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM))
  let w : β → (M.E →₀ ZMod 2) := fun b ↦ if hb : b ∈ N.E then v (e.toEquiv.symm ⟨b, hb⟩).1 else 0
  have hw : N = vectorMatroid (ZMod 2) w N.E := by
    refine ext_indep rfl fun J hJN ↦ ?_
    rw [← e.symm.indep_image_iff hJN]
    have himgE : e.symm.image J ⊆ M.E := e.symm.image_subset_ground J
    nth_rw 1 [hv]
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right himgE, and_iff_right hJN]
    let g : J ≃ ↑(e.symm.image J) :=
      { toFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.1, hJN y.2⟩).1,
          ⟨e.toEquiv.symm ⟨y.1, hJN y.2⟩, ⟨⟨y.1, hJN y.2⟩, y.2, rfl⟩, rfl⟩⟩
        invFun := fun x ↦ ⟨(e.toEquiv ⟨x.1, himgE x.2⟩).1, by
          obtain ⟨w', ⟨⟨b, hbN⟩, hbJ, h1⟩, hval⟩ := x.2
          have hbe : (⟨x.1, himgE x.2⟩ : M.E) = e.toEquiv.symm ⟨b, hbN⟩ :=
            Subtype.ext (hval.symm.trans (congrArg Subtype.val h1).symm)
          have hEq : e.toEquiv ⟨x.1, himgE x.2⟩ = ⟨b, hbN⟩ := by
            rw [hbe, Equiv.apply_symm_apply]
          change (e.toEquiv ⟨x.1, himgE x.2⟩).1 ∈ J
          rw [hEq]
          exact hbJ⟩
        left_inv := fun y ↦ Subtype.ext (by
          have h := congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y.1, hJN y.2⟩)
          exact h)
        right_inv := fun x ↦ Subtype.ext (by
          have h := congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨x.1, himgE x.2⟩)
          exact h) }
    have hcomp : (fun x : ↑(e.symm.image J) ↦ v x.1) ∘ g = fun y : J ↦ w y.1 := funext fun y ↦ by
      simp [w, hJN y.2, g]
    rw [← hcomp, linearIndependent_equiv g]
  let geq : (PaperLib.Matroid.binarySplit M T).E ≃ (PaperLib.Matroid.binarySplit N (e.image T)).E :=
    (Set.equivOfEq (binarySplit_ground M T)).trans
      (e.toEquiv.trans (Set.equivOfEq (binarySplit_ground N (e.image T)).symm))
  refine _root_.Matroid.Iso.ofForallIndep geq fun I ↦ ?_
  have hIE : ((↑) '' I : Set α) ⊆ M.E := by
    rintro _ ⟨x, _, rfl⟩; exact binarySplit_ground M T ▸ x.2
  have hImg : ((↑) '' (geq '' I) : Set β) = e.image ((↑) '' I) := by
    ext b; constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, hxI, rfl⟩, rfl⟩
      exact ⟨e.toEquiv ⟨x, binarySplit_ground M T ▸ hx⟩,
        ⟨⟨x, binarySplit_ground M T ▸ hx⟩, ⟨⟨x, hx⟩, hxI, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, hxM⟩, ⟨⟨x', hx'⟩, hxI, rfl⟩, rfl⟩, rfl⟩
      exact ⟨geq ⟨x', hx'⟩, ⟨⟨x', hx'⟩, hxI, rfl⟩, rfl⟩
  rw [hImg, binarySplit_indep_iff_of_vectorMatroid hv,
    binarySplit_indep_iff_of_vectorMatroid hw, and_iff_right hIE,
    and_iff_right (e.image_subset_ground _)]
  let eI : I ≃ ↑(e.image ((↑) '' I)) :=
    { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.1.1, binarySplit_ground M T ▸ x.1.2⟩).1,
        ⟨e.toEquiv ⟨x.1.1, binarySplit_ground M T ▸ x.1.2⟩,
          ⟨⟨x.1.1, binarySplit_ground M T ▸ x.1.2⟩, ⟨x.1, x.2, rfl⟩, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨(e.toEquiv.symm ⟨y.1, e.image_subset_ground _ y.2⟩).1,
        (Set.ext_iff.mp (binarySplit_ground M T) _).mpr
          (e.toEquiv.symm ⟨y.1, e.image_subset_ground _ y.2⟩).2⟩, by
        obtain ⟨w', ⟨⟨x, hxM⟩, ⟨x1, hxI, h0⟩, h1⟩, hval⟩ := y.2
        have hEq : (⟨y.1, e.image_subset_ground _ y.2⟩ : N.E) = e.toEquiv ⟨x, hxM⟩ :=
          Subtype.ext (hval.symm.trans (congrArg Subtype.val h1).symm)
        have hval_x : (e.toEquiv.symm ⟨y.1, e.image_subset_ground _ y.2⟩).1 = x1.1 := by
          rw [hEq, Equiv.symm_apply_apply]; exact h0.symm
        have hEq' : (⟨(e.toEquiv.symm ⟨y.1, e.image_subset_ground _ y.2⟩).1,
            (Set.ext_iff.mp (binarySplit_ground M T) _).mpr
              (e.toEquiv.symm ⟨y.1, e.image_subset_ground _ y.2⟩).2⟩ :
            (PaperLib.Matroid.binarySplit M T).E) = x1 := Subtype.ext hval_x
        rw [hEq']; exact hxI⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (by
        dsimp only
        rw [Subtype.eta, Equiv.symm_apply_apply]))
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        rw [Subtype.eta, Equiv.apply_symm_apply]) }
  have heI_val : ∀ x : I, (eI x : β) = (e.toEquiv ⟨x.1.1, binarySplit_ground M T ▸ x.1.2⟩).1 :=
    fun _ ↦ rfl
  have hcomp : (fun y : ↑(e.image ((↑) '' I)) ↦ binarySplitVec w (e.image T) y.1) ∘ eI =
      fun x : I ↦ binarySplitVec v T x.1.1 := by
    ext x
    · by_cases hxT : x.1.1 ∈ T
      · have hyT : (eI x : β) ∈ e.image T :=
          ⟨e.toEquiv ⟨x.1.1, binarySplit_ground M T ▸ x.1.2⟩,
            ⟨⟨x.1.1, binarySplit_ground M T ▸ x.1.2⟩, hxT, rfl⟩, rfl⟩
        rw [comp_apply, binarySplitVec_fst_of_mem _ hyT, binarySplitVec_fst_of_mem _ hxT]
      · have hyT : (eI x : β) ∉ e.image T := by
          rintro ⟨_, ⟨⟨z, hzM⟩, hzT, rfl⟩, hzx⟩
          rw [heI_val] at hzx
          have hzx' : z = x.1.1 :=
            congrArg Subtype.val (e.toEquiv.injective (Subtype.ext hzx))
          exact hxT (hzx' ▸ hzT)
        rw [comp_apply, binarySplitVec_fst_of_notMem _ hyT, binarySplitVec_fst_of_notMem _ hxT]
    · rw [comp_apply, binarySplitVec_snd, binarySplitVec_snd, heI_val]
      dsimp only [w]
      split_ifs with hb
      · rw [Subtype.eta, Equiv.symm_apply_apply]
      · exact (hb (e.toEquiv ⟨x.1.1, binarySplit_ground M T ▸ x.1.2⟩).2).elim
  change LinearIndependent (ZMod 2) (fun x : ↑((↑) '' I : Set α) ↦ binarySplitVec v T x.1) ↔
    LinearIndependent (ZMod 2) (fun y : ↑(e.image ((↑) '' I)) ↦ binarySplitVec w (e.image T) y.1)
  let eI0 : ↑((↑) '' I : Set α) ≃ I :=
    { toFun := fun x ↦ ⟨⟨x.1, (Set.ext_iff.mp (binarySplit_ground M T) _).mpr (hIE x.2)⟩, by
        obtain ⟨x', hx'I, hval⟩ := x.2
        have hEq : (⟨x.1, (Set.ext_iff.mp (binarySplit_ground M T) _).mpr (hIE x.2)⟩ :
            (PaperLib.Matroid.binarySplit M T).E) = x' := Subtype.ext hval.symm
        rw [hEq]; exact hx'I⟩
      invFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have heI0_val : ∀ x : ↑((↑) '' I : Set α), ((eI0 x).1 : α) = x.1 := by
    intro x; rfl
  have h0 : (fun x : ↑((↑) '' I : Set α) ↦ binarySplitVec v T x.1) =
      (fun x : I ↦ binarySplitVec v T x.1.1) ∘ eI0 := funext fun x ↦ by
    rw [comp_apply, heI0_val x]
  rw [h0, linearIndependent_equiv eI0, ← hcomp, linearIndependent_equiv eI]

/-! ### 2. Binary Element Splitting -/

/-- Element-splitting vector family on `ZMod 2 × V`, sending `a ↦ (1, 0)` and
`x ≠ a` to `binarySplitVec v T x`. -/
@[expose] noncomputable def binaryElemSplitVec [Zero V]
    (v : α → V) (T : Set α) (a x : α) : ZMod 2 × V := by
  classical exact if x = a then (1, 0) else binarySplitVec v T x

/-- Unfolded definition of `PaperLib.Matroid.binaryElemSplitVec`. -/
theorem binaryElemSplitVec_def [Zero V]
    (v : α → V) (T : Set α) (a x : α) :
    binaryElemSplitVec v T a x =
      (by classical exact if x = a then (1, 0) else binarySplitVec v T x) := rfl

/-- Value of `binaryElemSplitVec v T a` at `a`. -/
@[simp, grind =] theorem binaryElemSplitVec_self [Zero V]
    (v : α → V) (T : Set α) (a : α) : binaryElemSplitVec v T a a = (1, 0) := by
  classical simp [binaryElemSplitVec_def]

/-- Value of `binaryElemSplitVec v T a` away from `a`. -/
@[simp, grind =] theorem binaryElemSplitVec_of_ne [Zero V]
    (v : α → V) (T : Set α) {a x : α} (hxa : x ≠ a) :
    binaryElemSplitVec v T a x = binarySplitVec v T x := by
  classical simp [binaryElemSplitVec_def, hxa]

/-- Vector matroid of `binaryElemSplitVec v T a` on ground set `insert a E`. -/
@[expose] noncomputable def binaryElemSplitVectorMatroid
    [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) (a : α) : Matroid α :=
  vectorMatroid (ZMod 2) (binaryElemSplitVec v T a) (insert a E)

/-- Unfolded definition of `PaperLib.Matroid.binaryElemSplitVectorMatroid`. -/
theorem binaryElemSplitVectorMatroid_def [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) (a : α) :
    binaryElemSplitVectorMatroid v E T a =
      vectorMatroid (ZMod 2) (binaryElemSplitVec v T a) (insert a E) := rfl

/-- Ground set of `binaryElemSplitVectorMatroid v E T a`. -/
@[simp, grind =] theorem binaryElemSplitVectorMatroid_ground [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) (a : α) :
    (binaryElemSplitVectorMatroid v E T a).E = insert a E := rfl

/-- Every `binaryElemSplitVectorMatroid` is binary. -/
theorem binaryElemSplitVectorMatroid_isBinary [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E T : Set α) (a : α) :
    (binaryElemSplitVectorMatroid v E T a).IsBinary :=
  vectorMatroid_isRepresentableOver (ZMod 2) _ (insert a E)

/-- Representation independence of `binaryElemSplitVectorMatroid` whenever `a ∉ E`. -/
theorem binaryElemSplitVectorMatroid_congr {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {v₁ : α → V₁} {v₂ : α → V₂} {E T : Set α} {a : α} (haE : a ∉ E)
    (hv : vectorMatroid (ZMod 2) v₁ E = vectorMatroid (ZMod 2) v₂ E) :
    binaryElemSplitVectorMatroid v₁ E T a = binaryElemSplitVectorMatroid v₂ E T a := by
  classical
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [binaryElemSplitVectorMatroid_ground] at hIE
  rw [binaryElemSplitVectorMatroid_def, binaryElemSplitVectorMatroid_def,
    vectorMatroid_indep_iff_linearIndepOn, vectorMatroid_indep_iff_linearIndepOn,
    and_iff_right hIE, and_iff_right hIE,
    linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero,
    linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero]
  refine forall_congr' fun S ↦ forall_congr' fun hSI ↦ forall_congr' fun _ ↦ not_congr ?_
  have hSeE : (↑(S.erase a) : Set α) ⊆ E := fun x hx ↦ by
    rw [Finset.mem_coe, Finset.mem_erase] at hx
    exact (hIE (hSI hx.2)).resolve_left hx.1
  have hfst : ∑ x ∈ S, (binaryElemSplitVec v₁ T a x).1 =
      ∑ x ∈ S, (binaryElemSplitVec v₂ T a x).1 :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxT : x ∈ T <;> simp [hxa, hxT]
  have hsnd₁ : ∑ x ∈ S, (binaryElemSplitVec v₁ T a x).2 = ∑ x ∈ S.erase a, v₁ x := by
    have ha_step : ∑ x ∈ S, (binaryElemSplitVec v₁ T a x).2 =
        ∑ x ∈ S.erase a, (binaryElemSplitVec v₁ T a x).2 := by
      by_cases haS : a ∈ S
      · rw [← Finset.add_sum_erase S (fun x ↦ (binaryElemSplitVec v₁ T a x).2) haS,
          binaryElemSplitVec_self, show ((1 : ZMod 2), (0 : V₁)).2 = 0 from rfl, zero_add]
      · rw [Finset.erase_eq_of_notMem haS]
    rw [ha_step]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [binaryElemSplitVec_of_ne v₁ T (Finset.mem_erase.mp hx).1, binarySplitVec_snd]
  have hsnd₂ : ∑ x ∈ S, (binaryElemSplitVec v₂ T a x).2 = ∑ x ∈ S.erase a, v₂ x := by
    have ha_step : ∑ x ∈ S, (binaryElemSplitVec v₂ T a x).2 =
        ∑ x ∈ S.erase a, (binaryElemSplitVec v₂ T a x).2 := by
      by_cases haS : a ∈ S
      · rw [← Finset.add_sum_erase S (fun x ↦ (binaryElemSplitVec v₂ T a x).2) haS,
          binaryElemSplitVec_self, show ((1 : ZMod 2), (0 : V₂)).2 = 0 from rfl, zero_add]
      · rw [Finset.erase_eq_of_notMem haS]
    rw [ha_step]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [binaryElemSplitVec_of_ne v₂ T (Finset.mem_erase.mp hx).1, binarySplitVec_snd]
  have hsnd : ∑ x ∈ S, (binaryElemSplitVec v₁ T a x).2 = 0 ↔
      ∑ x ∈ S, (binaryElemSplitVec v₂ T a x).2 = 0 := by
    rw [hsnd₁, hsnd₂]
    exact vectorMatroid_zmod2_sum_eq_zero_iff_of_eq hv hSeE
  simp_rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero, hfst, hsnd]

/-- The binary element-splitting matroid $M'_T$ of `M : Matroid α` with respect to `T : Set α`
and new element `a : α`. When `M` is binary, it uses any `ZMod 2`-representation of `M`
(independent of choice when `a ∉ M.E`); otherwise it falls back to `freeOn (insert a M.E)`. -/
@[expose] noncomputable def binaryElemSplit (M : Matroid α) (T : Set α)
    (a : α) : Matroid α :=
  @dite _ M.IsBinary (Classical.propDecidable _)
    (fun hM ↦
      binaryElemSplitVectorMatroid
        (Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)))
        M.E T a)
    (fun _ ↦ freeOn (insert a M.E))

/-- Unfolded definition of `PaperLib.Matroid.binaryElemSplit`. -/
theorem binaryElemSplit_def (M : Matroid α) (T : Set α) (a : α) :
    binaryElemSplit M T a =
      @dite _ M.IsBinary (Classical.propDecidable _)
        (fun hM ↦
          binaryElemSplitVectorMatroid
            (Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)))
            M.E T a)
        (fun _ ↦ freeOn (insert a M.E)) := rfl

/-- Ground set of `binaryElemSplit M T a`. -/
@[simp, grind =] theorem binaryElemSplit_ground (M : Matroid α) (T : Set α) (a : α) :
    (binaryElemSplit M T a).E = insert a M.E := by
  rw [binaryElemSplit_def]; split_ifs <;> simp

/-- `binaryElemSplit M T a` is always binary. -/
theorem binaryElemSplit_isBinary (M : Matroid α) (T : Set α) (a : α) :
    (binaryElemSplit M T a).IsBinary := by
  rw [binaryElemSplit_def]; split_ifs
  · exact binaryElemSplitVectorMatroid_isBinary _ _ _ _
  · exact isBinary_freeOn _

/-- Finite ground set carries over to `binaryElemSplit M T a`. -/
instance instFiniteBinaryElemSplit (M : Matroid α) [M.Finite] (T : Set α) (a : α) :
    (binaryElemSplit M T a).Finite :=
  ⟨by rw [binaryElemSplit_ground]; exact M.ground_finite.insert a⟩

/-- If `M = vectorMatroid (ZMod 2) v M.E` and `a ∉ M.E`, then `binaryElemSplit M T a` equals
`binaryElemSplitVectorMatroid v M.E T a`. -/
theorem binaryElemSplit_eq_binaryElemSplitVectorMatroid [AddCommGroup V] [Module (ZMod 2) V]
    {M : Matroid α} {v : α → V} (hM : M = vectorMatroid (ZMod 2) v M.E)
    (T : Set α) {a : α} (haE : a ∉ M.E) :
    binaryElemSplit M T a = binaryElemSplitVectorMatroid v M.E T a := by
  have hbin : M.IsBinary := isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid hM)
  rw [binaryElemSplit_def, dite_eq_left_of_eq_true (eq_true hbin)]
  have hv₀ := Classical.choose_spec ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hbin))
  exact binaryElemSplitVectorMatroid_congr haE (hv₀.symm.trans hM)

/-- Deleting `a` from `binaryElemSplit M T a` recovers `binarySplit M T` whenever `M` is binary
and `a ∉ M.E`. -/
theorem binaryElemSplit_deleteElem {M : Matroid α} (hM : M.IsBinary)
    (T : Set α) {a : α} (haE : a ∉ M.E) :
    (binaryElemSplit M T a) ＼ {a} = binarySplit M T := by
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  rw [binaryElemSplit_eq_binaryElemSplitVectorMatroid hv T haE,
    binaryElemSplitVectorMatroid_def, binarySplit_eq_binarySplitVectorMatroid hv T,
    binarySplitVectorMatroid_def, vectorMatroid_delete,
    insert_sdiff_self_of_notMem haE]
  exact vectorMatroid_congr fun x hx ↦ binaryElemSplitVec_of_ne v T fun hxa ↦ haE (hxa ▸ hx)

/-- Contracting `a` from `binaryElemSplit M T a` recovers `M` whenever `M` is binary and
`a ∉ M.E`. -/
theorem binaryElemSplit_contractElem {M : Matroid α} (hM : M.IsBinary)
    (T : Set α) {a : α} (haE : a ∉ M.E) :
    (binaryElemSplit M T a) ／ {a} = M := by
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  rw [binaryElemSplit_eq_binaryElemSplitVectorMatroid hv T haE,
    binaryElemSplitVectorMatroid_def, vectorMatroid_contract]
  have hinter : ({a} ∩ insert a M.E : Set α) = {a} := by
    ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_insert_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩
  rw [hinter, image_singleton, binaryElemSplitVec_self, insert_sdiff_self_of_notMem haE]
  let W : Submodule (ZMod 2) (ZMod 2 × (M.E →₀ ZMod 2)) :=
    span (ZMod 2) {((1 : ZMod 2), (0 : M.E →₀ ZMod 2))}
  let sndMap : (ZMod 2 × (M.E →₀ ZMod 2)) →ₗ[ZMod 2] (M.E →₀ ZMod 2) :=
    LinearMap.snd (ZMod 2) (ZMod 2) (M.E →₀ ZMod 2)
  have hker : LinearMap.ker sndMap = W := by
    ext ⟨c, u⟩
    simp only [LinearMap.mem_ker, sndMap, LinearMap.snd_apply, W, Submodule.mem_span_singleton,
      Prod.ext_iff, smul_eq_mul, mul_one, Prod.smul_fst, Prod.smul_snd, smul_zero]
    exact ⟨fun hu ↦ ⟨c, rfl, hu.symm⟩, fun ⟨_, _, hu⟩ ↦ hu.symm⟩
  let lift : ((ZMod 2 × (M.E →₀ ZMod 2)) ⧸ W) →ₗ[ZMod 2] (M.E →₀ ZMod 2) :=
    W.liftQ sndMap hker.ge
  have hlift_inj : Injective lift :=
    LinearMap.ker_eq_bot.mp (W.ker_liftQ_eq_bot sndMap hker.ge hker.le)
  rw [← vectorMatroid_comp_of_injective lift hlift_inj]
  conv_rhs => rw [hv]
  refine vectorMatroid_congr fun x hx ↦ ?_
  change lift (Submodule.mkQ W (binaryElemSplitVec v T a x)) = v x
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply,
    binaryElemSplitVec_of_ne v T (a := a) (x := x) (fun hxa ↦ haE (hxa ▸ hx))]
  simp [sndMap]

/-- Non-vacuity and non-triviality witness: on `Fin 3`, splitting `unif 2 3` on `{0}` produces a
binary matroid strictly different from `unif 2 3` (turning `0` into a coloop). -/
theorem exists_binarySplit_nonempty_isBinary_and_ne :
    ∃ (M : Matroid (Fin 3)) (T : Set (Fin 3)),
      M.Nonempty ∧ M.IsBinary ∧ (binarySplit M T).IsBinary ∧ binarySplit M T ≠ M := by
  let v : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]
  let M : Matroid (Fin 3) := vectorMatroid (ZMod 2) v univ
  have hMbin : M.IsBinary := vectorMatroid_isRepresentableOver (ZMod 2) v univ
  refine ⟨M, {0}, ⟨⟨0, mem_univ 0⟩⟩, hMbin, binarySplit_isBinary M {0}, fun hEq ↦ ?_⟩
  have hind1 : (binarySplit M {0}).Indep univ := by
    rw [binarySplit_indep_iff_of_vectorMatroid (rfl : M = vectorMatroid (ZMod 2) v M.E) {0} univ,
      and_iff_right (by simp [M])]
    refine Fintype.linearIndependent_iff.mpr fun c hsum i ↦ ?_
    have h0 : c ⟨0, mem_univ 0⟩ = 0 := by
      have h := congrArg Prod.fst hsum
      simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, smul_eq_mul] at h
      have heq := Fintype.sum_equiv (Equiv.Set.univ (Fin 3))
        (fun j : (univ : Set (Fin 3)) ↦ c j * (binarySplitVec v {0} j.1).1)
        (fun j : Fin 3 ↦ c ⟨j, mem_univ j⟩ * (binarySplitVec v {0} j).1) (fun _ ↦ rfl)
      rw [heq, Fin.sum_univ_three] at h
      simpa [binarySplitVec_def] using h
    have hsum_snd := congrArg Prod.snd hsum
    simp only [Prod.snd_sum, Prod.snd_zero] at hsum_snd
    have hsum_univ :
        ((c ⟨0, mem_univ 0⟩ • binarySplitVec v {0} 0).2 +
          (c ⟨1, mem_univ 1⟩ • binarySplitVec v {0} 1).2) +
          (c ⟨2, mem_univ 2⟩ • binarySplitVec v {0} 2).2 = 0 := by
      have heq := Fintype.sum_equiv (Equiv.Set.univ (Fin 3))
        (fun j : (univ : Set (Fin 3)) ↦ (c j • binarySplitVec v {0} j.1).2)
        (fun j : Fin 3 ↦ (c ⟨j, mem_univ j⟩ • binarySplitVec v {0} j).2) (fun _ ↦ rfl)
      rw [heq, Fin.sum_univ_three] at hsum_snd
      exact hsum_snd
    have h1 : c ⟨1, mem_univ 1⟩ + c ⟨2, mem_univ 2⟩ = 0 := by
      have h := congr_fun hsum_univ 1
      simpa [binarySplitVec_def, v] using h
    have h2 : c ⟨0, mem_univ 0⟩ + c ⟨2, mem_univ 2⟩ = 0 := by
      have h := congr_fun hsum_univ 0
      simpa [binarySplitVec_def, v] using h
    rw [h0, zero_add] at h2
    rw [h2, add_zero] at h1
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [hEq, vectorMatroid_indep_iff, and_iff_right (subset_univ _)] at hind1
  have hsum : ∑ i : (univ : Set (Fin 3)), (1 : ZMod 2) • v i.1 = 0 := by
    have h := Fintype.sum_equiv (Equiv.Set.univ (Fin 3))
      (fun i : (univ : Set (Fin 3)) ↦ (1 : ZMod 2) • v i.1) (fun j : Fin 3 ↦ (1 : ZMod 2) • v j)
      (fun _ ↦ rfl)
    rw [h, Fin.sum_univ_three]
    ext k; fin_cases k <;> decide
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hind1 (fun _ ↦ 1) hsum ⟨0, mem_univ 0⟩)

end BinarySplitting

/-! ### 3. Canonical Graphs $G_1, G_3$ and Binary Quotients of $M(K_4)$ -/

section K4Quotients

private lemma graphIncVec_of_endpoints {V E : Type*} [DecidableEq V] {G : Graph V E}
    (f : E → V × V)
    (hlink : ∀ e u v, G.IsLink e u v ↔ (u = (f e).1 ∧ v = (f e).2) ∨ (u = (f e).2 ∧ v = (f e).1))
    (e : E) (v : V) :
    graphIncVec G e v =
      if (f e).1 = (f e).2 then 0
      else (if v = (f e).1 then 1 else 0) + (if v = (f e).2 then 1 else 0) := by
  have hl : G.IsLink e (f e).1 (f e).2 := (hlink e (f e).1 (f e).2).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [graphIncVec_of_isLink hl v]
  by_cases hloop : (f e).1 = (f e).2
  · simp only [hloop, ↓reduceIte]
    by_cases hv : v = (f e).2
    · simp only [hv, ↓reduceIte]; rfl
    · simp only [hv, ↓reduceIte, add_zero]
  · simp only [hloop, ↓reduceIte]; convert rfl

end K4Quotients

end PaperLib.Matroid

namespace PaperLib.Graph

open _root_.Graph

/-- Canonical multigraph $G_1$ on `Fin 3` vertices and `Fin 6` edges: a triangle with two doubled
edges and one loop at their shared vertex. -/
@[expose] def triangleTwoDoublesLoop : Graph (Fin 3) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = ((![(1, 1), (0, 1), (0, 1), (1, 2), (1, 2), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).1 ∧
      v = ((![(1, 1), (0, 1), (0, 1), (1, 2), (1, 2), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).2) ∨
    (u = ((![(1, 1), (0, 1), (0, 1), (1, 2), (1, 2), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).2 ∧
      v = ((![(1, 1), (0, 1), (0, 1), (1, 2), (1, 2), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3, h4]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Canonical multigraph $G_3$ on `Fin 3` vertices and `Fin 6` edges: a triangle with all three
edges doubled. -/
@[expose] def doubledTriangle : Graph (Fin 3) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = ((![(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).1 ∧
      v = ((![(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).2) ∨
    (u = ((![(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).2 ∧
      v = ((![(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)] :
        Fin 6 → Fin 3 × Fin 3) e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3, h4]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

end PaperLib.Graph

namespace PaperLib.Matroid

open _root_.Matroid

section K4Quotients

private lemma cycleMatroid_completeGraph_fin4_simple :
    let K4 := (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid
    K4.E.ncard = 6 ∧ K4.rank = 3 ∧
      (∀ e ∈ K4.E, ¬ K4.IsLoop e) ∧
      (∀ x ∈ K4.E, ∀ y ∈ K4.E, x ≠ y → K4.Indep ({x, y} : Set (Sym2 (Fin 4)))) := by
  classical
  let H := SimpleGraph.completeGraph (Fin 4)
  let G := Graph.ofSimpleGraph H
  let K4 := G.cycleMatroid
  have hE : K4.E = (Finset.univ.filter (fun e : Sym2 (Fin 4) ↦ ¬ e.IsDiag) : Set _) := by
    ext e; simp [K4, G, H, Graph.edgeSet_ofSimpleGraph]
  have hcard : K4.E.ncard = 6 := by rw [hE, ncard_coe_finset]; decide
  have hrk : K4.rank = 3 := by
    have hcomp : G.componentCount = 1 := by
      rw [Graph.componentCount_eq_natCard_toSimpleGraph]
      have : Unique G.toSimpleGraph.ConnectedComponent :=
        ⟨⟨G.toSimpleGraph.connectedComponentMk ⟨0, by simp [G]⟩⟩, fun C ↦ C.ind fun v ↦
          Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
            ((SimpleGraph.reachable_ofSimpleGraph_iff H v.1 0).mpr
              (SimpleGraph.connected_top v.1 0))⟩
      exact Nat.card_unique
    have h := G.cycleMatroid_rank_add_componentCount
    change K4.rank + G.componentCount = (Graph.vertexSet G).ncard at h
    rw [Graph.vertexSet_ofSimpleGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      hcomp] at h
    omega
  have hnl : ∀ e ∈ K4.E, ¬ K4.IsLoop e := by
    intro e _ hl
    rw [Graph.cycleMatroid_isLoop_iff_exists_isLoopAt] at hl
    obtain ⟨v, hv⟩ := hl
    exact G.not_isLoopAt e v hv
  have hind2 : ∀ x ∈ K4.E, ∀ y ∈ K4.E, x ≠ y → K4.Indep ({x, y} : Set (Sym2 (Fin 4))) := by
    intro x hx y hy hxy
    rw [Graph.cycleMatroid_ground] at hx hy
    rw [Graph.cycleMatroid_indep_iff, and_iff_right (pair_subset hx hy)]
    refine Graph.isForest_def.mpr fun u p hp ↦ ?_
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons e he r =>
      cases r with
      | nil => exact (G.not_isLoopAt e u (he.mono Graph.restrict_le)).elim
      | cons f hf r' =>
        cases r' with
        | nil =>
          exact (((Graph.Walk.cons_isCycle_iff e he _).mp hp).2
            (by simp [Graph.Simple.eq_of_isLink (he.mono Graph.restrict_le)
              (hf.mono Graph.restrict_le).symm])).elim
        | cons g hg r'' =>
          have hnodup : (e :: f :: g :: r''.edges).Nodup := by
            simpa using (Graph.Walk.isTrail_def _).mp hp.isTrail
          have hexy : e ≠ f ∧ e ≠ g ∧ f ≠ g := by
            have h1 := List.nodup_cons.mp hnodup
            have h2 := List.nodup_cons.mp h1.2
            exact ⟨fun h ↦ h1.1 (h ▸ by simp), fun h ↦ h1.1 (h ▸ by simp),
              fun h ↦ h2.1 (h ▸ by simp)⟩
          have he_mem : e ∈ ({x, y} : Set (Sym2 (Fin 4))) :=
            (Graph.edgeSet_restrict G {x, y} ▸ he.edge_mem).2
          have hf_mem : f ∈ ({x, y} : Set (Sym2 (Fin 4))) :=
            (Graph.edgeSet_restrict G {x, y} ▸ hf.edge_mem).2
          have hg_mem : g ∈ ({x, y} : Set (Sym2 (Fin 4))) :=
            (Graph.edgeSet_restrict G {x, y} ▸ hg.edge_mem).2
          rcases he_mem with rfl | rfl <;>
            rcases hf_mem with hfx | hfy <;>
            rcases hg_mem with hgx | hgy <;>
            simp_all
  exact ⟨hcard, hrk, hnl, hind2⟩

private def vectorMatroid_iso_of_equiv_linearEquiv {α β V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {E₁ : Set α} {E₂ : Set β} {v₁ : α → V} {v₂ : β → W}
    (e : (vectorMatroid (ZMod 2) v₁ E₁).E ≃ (vectorMatroid (ZMod 2) v₂ E₂).E)
    (L : V ≃ₗ[ZMod 2] W)
    (hL : ∀ x : (vectorMatroid (ZMod 2) v₁ E₁).E, L (v₁ x.1) = v₂ (e x).1) :
    (vectorMatroid (ZMod 2) v₁ E₁).Iso (vectorMatroid (ZMod 2) v₂ E₂) := by
  refine _root_.Matroid.Iso.ofForallIndep e fun I ↦ ?_
  have hsub1 : ((↑) '' I : Set α) ⊆ E₁ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hsub2 : ((↑) '' (e '' I) : Set β) ⊆ E₂ := by rintro _ ⟨y, _, rfl⟩; exact y.2
  let eI0 : I ≃ ↑((↑) '' I : Set α) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, hsub1 x.2⟩, by
        rcases x.2 with ⟨x', hx', hval⟩
        exact (Subtype.ext hval.symm : (⟨x.1, hsub1 x.2⟩ : _) = x') ▸ hx'⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eI1 : I ≃ ↑((↑) '' (e '' I) : Set β) :=
    { toFun := fun x ↦ ⟨(e x.1).1, ⟨e x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm ⟨y.1, hsub2 y.2⟩, by
        rcases y.2 with ⟨y', ⟨x', hx', rfl⟩, hval⟩
        have hy' : (⟨y.1, hsub2 y.2⟩ : (vectorMatroid (ZMod 2) v₂ E₂).E) = e x' :=
          Subtype.ext hval.symm
        have hx'' : e.symm ⟨y.1, hsub2 y.2⟩ = x' := by rw [hy', Equiv.symm_apply_apply]
        exact hx'' ▸ hx'⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val (e.symm_apply_apply x.1)))
      right_inv := fun y ↦ Subtype.ext (by
        have h := congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hsub2 y.2⟩)
        exact h) }
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hsub1, and_iff_right hsub2]
  have hLcomp : L.toLinearMap ∘ (fun x : I ↦ v₁ x.1.1) =
      (fun y : ↑((↑) '' (e '' I) : Set β) ↦ v₂ y.1) ∘ eI1 := funext fun x ↦ hL x.1
  have hv1comp : (fun x : ↑((↑) '' I : Set α) ↦ v₁ x.1) ∘ eI0 = fun x : I ↦ v₁ x.1.1 := rfl
  rw [← linearIndependent_equiv eI0, hv1comp, ← linearIndependent_equiv eI1, ← hLcomp,
    LinearMap.linearIndependent_iff L.toLinearMap L.ker]

private lemma triangleTwoDoublesLoop_vec_repr :
    PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid =
      vectorMatroid (ZMod 2)
        (fun e ↦ (![0, ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1]] :
          Fin 6 → Fin 2 → ZMod 2) e) univ := by
  classical
  let proj : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun f i ↦ if i = 0 then f 0 else f 2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  rw [cycleMatroid_eq_vectorMatroid_zmod_two]
  have hE : PaperLib.Graph.triangleTwoDoublesLoop.edgeSet = univ := rfl
  rw [hE]
  refine ext_indep rfl fun I _ ↦ ?_
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right (subset_univ _),
    and_iff_right (subset_univ _)]
  have hinj : InjOn proj
      (span (ZMod 2) (range (graphIncVec PaperLib.Graph.triangleTwoDoublesLoop))) := by
    intro u hu v hv huv
    have hsum0 : ∀ w ∈ span (ZMod 2) (range (graphIncVec PaperLib.Graph.triangleTwoDoublesLoop)),
        w 0 + w 1 + w 2 = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (by decide) (fun a b _ _ ha hb ↦ by
        simp only [Pi.add_apply]; linear_combination ha + hb)
        (fun c a _ ha ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ha) hw
      rintro _ ⟨e, rfl⟩
      have h : ∑ x : Fin 3, graphIncVec PaperLib.Graph.triangleTwoDoublesLoop e x = 0 := by
        let ev : (PaperLib.Graph.triangleTwoDoublesLoop.vertexSet : Set (Fin 3)) ≃ Fin 3 :=
          (Set.equivOfEq rfl).trans (Equiv.Set.univ (Fin 3))
        rw [← Fintype.sum_equiv ev _ _ (fun _ ↦ rfl)]
        exact graphIncVec_sum_over_verts (G := PaperLib.Graph.triangleTwoDoublesLoop) e
      rw [Fin.sum_univ_three] at h
      simpa [add_assoc] using h
    have hu0 := hsum0 u hu
    have hv0 := hsum0 v hv
    have h0 : u 0 = v 0 := by simpa [proj] using congr_fun huv 0
    have h2 : u 2 = v 2 := by simpa [proj] using congr_fun huv 1
    ext i
    fin_cases i
    · exact h0
    · change u 1 = v 1; linear_combination hu0 - hv0 - h0 - h2
    · exact h2
  let S := span (ZMod 2) (range (graphIncVec PaperLib.Graph.triangleTwoDoublesLoop))
  let f : S →ₗ[ZMod 2] (Fin 2 → ZMod 2) := proj.comp S.subtype
  have hf_inj : Injective f := fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext (hinj hu hv huv)
  let vS : Fin 6 → S := fun e ↦
    ⟨graphIncVec PaperLib.Graph.triangleTwoDoublesLoop e, subset_span ⟨e, rfl⟩⟩
  have hinc : ∀ e v, graphIncVec PaperLib.Graph.triangleTwoDoublesLoop e v =
      let p := (![(1, 1), (0, 1), (0, 1), (1, 2), (1, 2), (2, 0)] : Fin 6 → Fin 3 × Fin 3) e
      if p.1 = p.2 then 0
      else (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0) :=
    graphIncVec_of_endpoints _ fun _ _ _ ↦ by
      dsimp only [PaperLib.Graph.triangleTwoDoublesLoop]
      rfl
  have hfcomp : f ∘ vS = fun e ↦
      (![0, ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1]] : Fin 6 → Fin 2 → ZMod 2) e := by
    ext e i
    fin_cases e <;> fin_cases i <;>
      simp [f, vS, proj, hinc]
  have h1 : (fun x : I ↦ graphIncVec PaperLib.Graph.triangleTwoDoublesLoop x.1) =
      S.subtype ∘ (fun x : I ↦ vS x.1) := rfl
  have h2 : (fun x : I ↦
      (![0, ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1]] : Fin 6 → Fin 2 → ZMod 2) x.1) =
      f ∘ (fun x : I ↦ vS x.1) := funext fun x ↦ (congr_fun hfcomp x.1).symm
  rw [h1, h2, LinearMap.linearIndependent_iff S.subtype S.ker_subtype,
    LinearMap.linearIndependent_iff f (LinearMap.ker_eq_bot.mpr hf_inj)]

private lemma doubledTriangle_vec_repr :
    PaperLib.Graph.doubledTriangle.cycleMatroid =
      vectorMatroid (ZMod 2)
        (fun e ↦ (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] :
          Fin 6 → Fin 2 → ZMod 2) e) univ := by
  classical
  let proj : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun f i ↦ if i = 0 then f 0 else f 2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  rw [cycleMatroid_eq_vectorMatroid_zmod_two]
  have hE : PaperLib.Graph.doubledTriangle.edgeSet = univ := rfl
  rw [hE]
  refine ext_indep rfl fun I _ ↦ ?_
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right (subset_univ _),
    and_iff_right (subset_univ _)]
  have hinj : InjOn proj
      (span (ZMod 2) (range (graphIncVec PaperLib.Graph.doubledTriangle))) := by
    intro u hu v hv huv
    have hsum0 : ∀ w ∈ span (ZMod 2) (range (graphIncVec PaperLib.Graph.doubledTriangle)),
        w 0 + w 1 + w 2 = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (by decide) (fun a b _ _ ha hb ↦ by
        simp only [Pi.add_apply]; linear_combination ha + hb)
        (fun c a _ ha ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ha) hw
      rintro _ ⟨e, rfl⟩
      have h : ∑ x : Fin 3, graphIncVec PaperLib.Graph.doubledTriangle e x = 0 := by
        let ev : (PaperLib.Graph.doubledTriangle.vertexSet : Set (Fin 3)) ≃ Fin 3 :=
          (Set.equivOfEq rfl).trans (Equiv.Set.univ (Fin 3))
        rw [← Fintype.sum_equiv ev _ _ (fun _ ↦ rfl)]
        exact graphIncVec_sum_over_verts (G := PaperLib.Graph.doubledTriangle) e
      rw [Fin.sum_univ_three] at h
      simpa [add_assoc] using h
    have hu0 := hsum0 u hu
    have hv0 := hsum0 v hv
    have h0 : u 0 = v 0 := by simpa [proj] using congr_fun huv 0
    have h2 : u 2 = v 2 := by simpa [proj] using congr_fun huv 1
    ext i
    fin_cases i
    · exact h0
    · change u 1 = v 1; linear_combination hu0 - hv0 - h0 - h2
    · exact h2
  let S := span (ZMod 2) (range (graphIncVec PaperLib.Graph.doubledTriangle))
  let f : S →ₗ[ZMod 2] (Fin 2 → ZMod 2) := proj.comp S.subtype
  have hf_inj : Injective f := fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext (hinj hu hv huv)
  let vS : Fin 6 → S := fun e ↦
    ⟨graphIncVec PaperLib.Graph.doubledTriangle e, subset_span ⟨e, rfl⟩⟩
  have hinc : ∀ e v, graphIncVec PaperLib.Graph.doubledTriangle e v =
      let p := (![(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)] : Fin 6 → Fin 3 × Fin 3) e
      if p.1 = p.2 then 0
      else (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0) :=
    graphIncVec_of_endpoints _ fun _ _ _ ↦ by
      dsimp only [PaperLib.Graph.doubledTriangle]
      rfl
  have hfcomp : f ∘ vS = fun e ↦
      (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] : Fin 6 → Fin 2 → ZMod 2) e := by
    ext e i
    fin_cases e <;> fin_cases i <;>
      simp [f, vS, proj, hinc]
  have h1 : (fun x : I ↦ graphIncVec PaperLib.Graph.doubledTriangle x.1) =
      S.subtype ∘ (fun x : I ↦ vS x.1) := rfl
  have h2 : (fun x : I ↦
      (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] : Fin 6 → Fin 2 → ZMod 2) x.1) =
      f ∘ (fun x : I ↦ vS x.1) := funext fun x ↦ (congr_fun hfcomp x.1).symm
  rw [h1, h2, LinearMap.linearIndependent_iff S.subtype S.ker_subtype,
    LinearMap.linearIndependent_iff f (LinearMap.ker_eq_bot.mpr hf_inj)]

private lemma exists_fin3_vectorMatroid_of_rank_three {α : Type*} {Q : Matroid α}
    [hQfin : Q.Finite] (hQ : Q.IsBinary) (hrk_Q : Q.rank = 3) :
    ∃ w : α → (Fin 3 → ZMod 2), Q = vectorMatroid (ZMod 2) w Q.E := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) Q).mp (isBinary_iff.mp hQ)
  let S : Submodule (ZMod 2) (Q.E →₀ ZMod 2) := span (ZMod 2) (v '' Q.E)
  have hfinS : Module.Finite (ZMod 2) ↥S :=
    Module.Finite.span_of_finite (ZMod 2) (hQfin.ground_finite.image v)
  have hrank_S : Module.finrank (ZMod 2) ↥S = 3 := by
    have h := vectorMatroid_rank_eq_finrank (ZMod 2) v Q.E
    rw [← hv, hrk_Q] at h; exact h.symm
  have _ : Module.Free (ZMod 2) ↥S := Module.Free.of_divisionRing (ZMod 2) ↥S
  let φ : ↥S ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    LinearEquiv.ofFinrankEq ↥S (Fin 3 → ZMod 2) (by rw [hrank_S, Module.finrank_fin_fun])
  let w : α → (Fin 3 → ZMod 2) := fun x ↦
    if hx : x ∈ Q.E then φ ⟨v x, subset_span (mem_image_of_mem v hx)⟩ else 0
  refine ⟨w, ext_indep (by rw [vectorMatroid_ground]) fun I hIE ↦ ?_⟩
  nth_rw 1 [hv]
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  let fI : I → ↥S := fun x ↦ ⟨v x.1, subset_span (mem_image_of_mem v (hIE x.2))⟩
  have hS_inj : Injective S.subtype := Subtype.val_injective
  have hφ_inj : Injective φ.toLinearMap := φ.injective
  have hvI : (fun x : I ↦ v x.1) = S.subtype ∘ fI := rfl
  have hwI : (fun x : I ↦ w x.1) = φ.toLinearMap ∘ fI := funext fun x ↦ by
    simp [w, hIE x.2, fI]
  rw [hvI, hwI, S.subtype.linearIndependent_iff_of_injOn (fun _ _ _ _ h ↦ hS_inj h),
    φ.toLinearMap.linearIndependent_iff_of_injOn (fun _ _ _ _ h ↦ hφ_inj h)]

/-- **Binary quotients of $M(K_4)$**: if `Q` is a binary matroid and `a ∈ Q.E` satisfies
`(Q ＼ {a}).IsIso M(K_4)`, then `Q ／ {a}` is isomorphic to $M(K_4)$, $M(G_1)$
(`PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid`), or $M(G_3)$
(`PaperLib.Graph.doubledTriangle.cycleMatroid`). -/
theorem exists_isIso_quotient_cycleMatroidK4 {α : Type*} {Q : Matroid α}
    (hQ : Q.IsBinary) {a : α} (haQ : a ∈ Q.E)
    (hdel : (Q ＼ {a}).IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid) :
    (Q ／ {a}).IsIso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid ∨
      (Q ／ {a}).IsIso PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid ∨
      (Q ／ {a}).IsIso PaperLib.Graph.doubledTriangle.cycleMatroid := by
  classical
  let K4 := (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid
  obtain ⟨eK4⟩ := hdel
  have hdel_fin : (Q ＼ {a}).Finite := by
    have : Finite (Q ＼ {a}).E := Finite.of_equiv K4.E eK4.toEquiv.symm
    exact ⟨Set.toFinite _⟩
  have hQ_fin : Q.Finite := by
    have hE_eq : Q.E = insert a (Q ＼ {a}).E := by
      rw [delete_ground, insert_sdiff_singleton, insert_eq_of_mem haQ]
    exact ⟨hE_eq ▸ hdel_fin.ground_finite.insert a⟩
  by_cases hloop : Q.IsLoop a
  · left
    have hEq : Q ／ {a} = Q ＼ {a} := by
      have hb : Q.IsBasis ∅ {a} := by
        rw [empty_isBasis_iff, singleton_subset_iff]
        exact hloop.mem_closure ∅
      simpa using hb.contract_eq_contract_delete
    exact ⟨hEq ▸ eK4⟩
  · by_cases hcol : Q.IsColoop a
    · left
      have hEq : Q ／ {a} = Q ＼ {a} := by
        have hb : Q✶.IsBasis ∅ {a} := by
          rw [empty_isBasis_iff, singleton_subset_iff]
          exact hcol.dual_isLoop.mem_closure ∅
        have h1 := hb.contract_eq_contract_delete
        simp only [contract_empty, sdiff_empty] at h1
        rw [← dual_inj, dual_contract, dual_delete]
        exact h1.symm
      exact ⟨hEq ▸ eK4⟩
    · have hK4_props := cycleMatroid_completeGraph_fin4_simple
      have hE'_card : (Q.E \ {a}).ncard = 6 := by
        have h1 := eK4.ncard_image (Subset.rfl : (Q ＼ {a}).E ⊆ (Q ＼ {a}).E)
        rw [eK4.image_ground, delete_ground] at h1
        rw [← h1]; exact hK4_props.1
      have hrk_del : (Q ＼ {a}).rank = 3 := by rw [eK4.rank_eq]; exact hK4_props.2.1
      have hrk_Q : Q.rank = 3 := by rw [← deleteElem_rank_eq_of_not_isColoop hcol, hrk_del]
      obtain ⟨w, hw⟩ := exists_fin3_vectorMatroid_of_rank_three hQ hrk_Q
      have himg_sing : ∀ (z : α) (hz : z ∈ (Q ＼ {a}).E),
          eK4.image {z} = {(eK4.toEquiv ⟨z, hz⟩).1} := fun z hz ↦ by
        ext p
        simp only [_root_.Matroid.Iso.image_def, mem_image, mem_preimage, mem_singleton_iff,
          Subtype.exists]
        constructor
        · rintro ⟨_, hp, ⟨z', hz', rfl, heq⟩, rfl⟩
          exact congrArg Subtype.val heq.symm
        · rintro rfl
          exact ⟨_, (eK4.toEquiv ⟨z, hz⟩).2, ⟨z, hz, rfl, rfl⟩, rfl⟩
      have hw_nl : ∀ x ∈ Q.E \ {a}, w x ≠ 0 := fun x hx h0 ↦ by
        have hx_nl : ¬ (Q ＼ {a}).IsLoop x := by
          intro hl
          have hmem : x ∈ (Q ＼ {a}).E := hx
          have hhl : K4.IsLoop (eK4.toEquiv ⟨x, hmem⟩).1 := by
            rw [← singleton_dep, ← himg_sing x hmem,
              eK4.dep_image_iff (singleton_subset_iff.mpr hmem), singleton_dep]
            exact hl
          exact hK4_props.2.2.1 _ (eK4.toEquiv ⟨x, hmem⟩).2 hhl
        have hind : (Q ＼ {a}).Indep {x} := indep_singleton.mpr ⟨hx_nl, hx⟩
        rw [hw, vectorMatroid_delete, vectorMatroid_indep_iff] at hind
        exact (hind.2.ne_zero ⟨x, mem_singleton x⟩) h0
      have hw_inj : InjOn w (Q.E \ {a}) := by
        intro x hx y hy hxy
        by_contra hne
        have hind2 : (Q ＼ {a}).Indep ({x, y} : Set α) := by
          have hxE : x ∈ (Q ＼ {a}).E := hx
          have hyE : y ∈ (Q ＼ {a}).E := hy
          have hx' : (eK4.toEquiv ⟨x, hxE⟩).1 ∈ K4.E := (eK4.toEquiv ⟨x, hxE⟩).2
          have hy' : (eK4.toEquiv ⟨y, hyE⟩).1 ∈ K4.E := (eK4.toEquiv ⟨y, hyE⟩).2
          have hne' : (eK4.toEquiv ⟨x, hxE⟩).1 ≠ (eK4.toEquiv ⟨y, hyE⟩).1 := fun h ↦
            hne (Subtype.mk.inj (eK4.toEquiv.injective (Subtype.ext h)))
          have hK4ind := hK4_props.2.2.2 _ hx' _ hy' hne'
          have himg : eK4.image ({x, y} : Set α) =
              {(eK4.toEquiv ⟨x, hxE⟩).1, (eK4.toEquiv ⟨y, hyE⟩).1} := by
            rw [← singleton_union, eK4.image_union,
              himg_sing x hxE, himg_sing y hyE, singleton_union]
          rw [← eK4.indep_image_iff (pair_subset hx hy), himg]
          exact hK4ind
        rw [hw, vectorMatroid_delete, vectorMatroid_indep_iff] at hind2
        exact hne (Subtype.mk.inj (hind2.2.injective
          (a₁ := ⟨x, mem_insert x {y}⟩) (a₂ := ⟨y, mem_insert_of_mem x rfl⟩) hxy))
      have hwa_ne : w a ≠ 0 := fun h0 ↦ by
        have hind : Q.Indep {a} := indep_singleton.mpr ⟨hloop, haQ⟩
        rw [hw, vectorMatroid_indep_iff] at hind
        exact (hind.2.ne_zero ⟨a, mem_singleton a⟩) h0
      let E' := Q.E \ {a}
      have hE'_fin : E'.Finite := hQ_fin.ground_finite.subset sdiff_subset
      let imgFin : Finset (Fin 3 → ZMod 2) := (hE'_fin.image w).toFinset
      have himg_coe : (imgFin : Set (Fin 3 → ZMod 2)) = w '' E' :=
        (hE'_fin.image w).coe_toFinset
      have himg_card : imgFin.card = 6 := by
        rw [← ncard_coe_finset, himg_coe, hw_inj.ncard_image]; exact hE'_card
      let nzFin : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (· ≠ 0)
      have hnz_card : nzFin.card = 7 := by decide
      have himg_sub : imgFin ⊆ nzFin := fun u hu ↦ by
        have hu' : u ∈ w '' E' := himg_coe ▸ Finset.mem_coe.mpr hu
        obtain ⟨x, hx, rfl⟩ := hu'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nl x hx⟩
      have hsdiff_card : (nzFin \ imgFin).card = 1 := by
        rw [Finset.card_sdiff_of_subset himg_sub, hnz_card, himg_card]
      obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hu₀_mem : u₀ ∈ nzFin \ imgFin := hu₀_eq ▸ Finset.mem_singleton_self u₀
      have hu₀_nz : u₀ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₀_mem).1).2
      have hu₀_not : u₀ ∉ w '' E' := fun h ↦ by
        have h' : u₀ ∈ (imgFin : Set (Fin 3 → ZMod 2)) := himg_coe.symm ▸ h
        exact (Finset.mem_sdiff.mp hu₀_mem).2 (Finset.mem_coe.mp h')
      have hw_img_eq : ∀ u : Fin 3 → ZMod 2, u ∈ w '' E' ↔ u ≠ 0 ∧ u ≠ u₀ := fun u ↦ by
        constructor
        · intro hu
          have hu' : u ∈ imgFin := Finset.mem_coe.mp (himg_coe.symm ▸ hu)
          exact ⟨(Finset.mem_filter.mp (himg_sub hu')).2,
            fun h ↦ hu₀_not (h ▸ hu)⟩
        · rintro ⟨hunz, hu_u₀⟩
          by_contra hnot
          have hnot' : u ∉ imgFin := fun h ↦ hnot (himg_coe ▸ Finset.mem_coe.mpr h)
          have hu_sdiff : u ∈ nzFin \ imgFin :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunz⟩, hnot'⟩
          rw [hu₀_eq, Finset.mem_singleton] at hu_sdiff
          exact hu_u₀ hu_sdiff
      -- Quotient `(Fin 3 → ZMod 2) ⧸ span {w a}` ≃ `Fin 2 → ZMod 2`.
      let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) := span (ZMod 2) {w a}
      have hW_dim : Module.finrank (ZMod 2) ↥W = 1 := finrank_span_singleton hwa_ne
      have hQ_dim : Module.finrank (ZMod 2) ((Fin 3 → ZMod 2) ⧸ W) = 2 := by
        have h := Submodule.finrank_quotient_add_finrank W
        rw [Module.finrank_fin_fun, hW_dim] at h; omega
      let ψ : ((Fin 3 → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
        LinearEquiv.ofFinrankEq _ _ (by rw [hQ_dim, Module.finrank_fin_fun])
      let π : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := ψ.toLinearMap.comp (Submodule.mkQ W)
      have hQ_contract : Q ／ {a} = vectorMatroid (ZMod 2) (π ∘ w) E' := by
        nth_rw 1 [hw]
        rw [vectorMatroid_contract]
        have hinter : ({a} ∩ Q.E : Set α) = {a} := inter_eq_left.mpr (singleton_subset_iff.mpr haQ)
        rw [hinter, image_singleton]
        change vectorMatroid (ZMod 2) (Submodule.mkQ W ∘ w) E' = _
        rw [← vectorMatroid_comp_of_injective ψ.toLinearMap ψ.injective]
        rfl
      have hπ_ker : ∀ u : Fin 3 → ZMod 2, π u = 0 ↔ u = 0 ∨ u = w a := fun u ↦ by
        change ψ (Submodule.mkQ W u) = 0 ↔ _
        rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_span_singleton]
        constructor
        · rintro ⟨c, hc⟩
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
          · left; simpa using hc.symm
          · right; simpa using hc.symm
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
      have hπ_surj : Surjective π := ψ.surjective.comp (Submodule.mkQ_surjective W)
      have hπ_fiber : ∀ y : Fin 2 → ZMod 2, ∃ z : Fin 3 → ZMod 2,
          π z = y ∧ ∀ u, π u = y ↔ u = z ∨ u = z + w a := fun y ↦ by
        obtain ⟨z, hz⟩ := hπ_surj y
        refine ⟨z, hz, fun u ↦ ?_⟩
        rw [← hz, ← sub_eq_zero, ← map_sub, hπ_ker]
        have hadd : ∀ a b : Fin 3 → ZMod 2, a - b = 0 ↔ a = b := fun _ _ ↦ sub_eq_zero
        have hadd2 : ∀ a b c : Fin 3 → ZMod 2, a - b = c ↔ a = c + b :=
          fun _ _ _ ↦ sub_eq_iff_eq_add
        rw [hadd, hadd2, add_comm z (w a)]
      let fE : Fintype E' := hE'_fin.fintype
      let _ := fE
      by_cases hwa_u₀ : w a = u₀
      · -- Case 1: `w a = u₀`, giving `M(G_3)` (`doubledTriangle.cycleMatroid`).
        right; right
        let y₁ : Fin 2 → ZMod 2 := ![1, 0]
        let y₂ : Fin 2 → ZMod 2 := ![0, 1]
        let y₃ : Fin 2 → ZMod 2 := ![1, 1]
        obtain ⟨z₁, hz₁, _⟩ := hπ_fiber y₁
        obtain ⟨z₂, hz₂, _⟩ := hπ_fiber y₂
        obtain ⟨z₃, hz₃, _⟩ := hπ_fiber y₃
        have hz_ne : ∀ z : Fin 3 → ZMod 2,
            π z ≠ 0 → z ∈ w '' E' ∧ z + w a ∈ w '' E' ∧ z ≠ z + w a := by
          intro z hz
          have hzn0 : z ≠ 0 := fun h ↦ hz (by rw [h, map_zero])
          have hzw : z ≠ w a := fun h ↦ hz ((hπ_ker z).mpr (Or.inr h))
          have hzwa0 : z + w a ≠ 0 := fun h ↦ hzw <| by
            have h1 := congrArg (· + w a) h
            have hz2 : ∀ t : ZMod 2, t + t = 0 := by decide
            have hw2 : w a + w a = 0 := by ext i; exact hz2 _
            simpa [add_assoc, hw2] using h1
          have hzwaw : z + w a ≠ w a := fun h ↦ hzn0 (add_eq_right.mp h)
          refine ⟨(hw_img_eq z).mpr ⟨hzn0, hwa_u₀ ▸ hzw⟩,
            (hw_img_eq (z + w a)).mpr ⟨hzwa0, hwa_u₀ ▸ hzwaw⟩,
            fun h ↦ hwa_ne (add_eq_left.mp h.symm)⟩
        obtain ⟨hz₁_mem, hz₁'_mem, hz₁_ne⟩ := hz_ne z₁ (by rw [hz₁]; decide)
        obtain ⟨hz₂_mem, hz₂'_mem, hz₂_ne⟩ := hz_ne z₂ (by rw [hz₂]; decide)
        obtain ⟨hz₃_mem, hz₃'_mem, hz₃_ne⟩ := hz_ne z₃ (by rw [hz₃]; decide)
        obtain ⟨e₀, he₀, hwe₀⟩ := hz₁_mem
        obtain ⟨e₁, he₁, hwe₁⟩ := hz₁'_mem
        obtain ⟨e₂, he₂, hwe₂⟩ := hz₂_mem
        obtain ⟨e₃, he₃, hwe₃⟩ := hz₂'_mem
        obtain ⟨e₄, he₄, hwe₄⟩ := hz₃_mem
        obtain ⟨e₅, he₅, hwe₅⟩ := hz₃'_mem
        let f6 : Fin 6 → E' :=
          ![⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩, ⟨e₄, he₄⟩, ⟨e₅, he₅⟩]
        have hπ_vals : ∀ k : Fin 6, π (w (f6 k).1) = ![y₁, y₁, y₂, y₂, y₃, y₃] k := fun k ↦ by
          fin_cases k <;> simp [f6, hwe₀, hwe₁, hwe₂, hwe₃, hwe₄, hwe₅, hz₁, hz₂, hz₃,
            map_add, (hπ_ker (w a)).mpr (Or.inr rfl)]
        have hf6_inj : Injective f6 := by
          intro i j hij
          have hwe : w (f6 i).1 = w (f6 j).1 := congrArg (fun x : E' ↦ w x.1) hij
          have hπe : π (w (f6 i).1) = π (w (f6 j).1) := congrArg π hwe
          fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] at hwe hπe ⊢
          all_goals first
            | exact absurd (hwe₀.symm.trans (hwe.trans hwe₁)) hz₁_ne
            | exact absurd (hwe₁.symm.trans (hwe.trans hwe₀)) hz₁_ne.symm
            | exact absurd (hwe₂.symm.trans (hwe.trans hwe₃)) hz₂_ne
            | exact absurd (hwe₃.symm.trans (hwe.trans hwe₂)) hz₂_ne.symm
            | exact absurd (hwe₄.symm.trans (hwe.trans hwe₅)) hz₃_ne
            | exact absurd (hwe₅.symm.trans (hwe.trans hwe₄)) hz₃_ne.symm
            | (have h1 := (hπ_vals _).symm.trans (hπe.trans (hπ_vals _));
               exact absurd h1 (by decide))
        have hcardE' : Fintype.card E' = 6 := by
          rw [Set.fintypeCard_eq_ncard]; exact hE'_card
        let eBij : Fin 6 ≃ E' :=
          Equiv.ofBijective f6 ((Fintype.bijective_iff_injective_and_card f6).mpr
            ⟨hf6_inj, by rw [Fintype.card_fin, hcardE']⟩)
        let eEquiv : (vectorMatroid (ZMod 2) (π ∘ w) E').E ≃
            (vectorMatroid (ZMod 2)
              (fun e ↦ (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] :
                Fin 6 → Fin 2 → ZMod 2) e) univ).E :=
          eBij.symm.trans (Equiv.Set.univ (Fin 6)).symm
        have hiso : (vectorMatroid (ZMod 2) (π ∘ w) E').IsIso
            PaperLib.Graph.doubledTriangle.cycleMatroid := by
          rw [doubledTriangle_vec_repr]
          refine ⟨vectorMatroid_iso_of_equiv_linearEquiv eEquiv (LinearEquiv.refl (ZMod 2) _) ?_⟩
          intro x
          have hx_eq : x.1 = (f6 (eBij.symm x)).1 :=
            (congrArg Subtype.val (eBij.apply_symm_apply x)).symm
          have heEquiv : (eEquiv x).1 = eBij.symm x := rfl
          rw [heEquiv, LinearEquiv.refl_apply, comp_apply, hx_eq]
          change π (w (f6 (eBij.symm x)).1) = _
          have hπ_vals' : ∀ k : Fin 6, π (w (f6 k).1) =
              (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] :
                Fin 6 → Fin 2 → ZMod 2) k := fun k ↦ by
            fin_cases k <;> simp [f6, hwe₀, hwe₁, hwe₂, hwe₃, hwe₄, hwe₅, hz₁, hz₂, hz₃,
              map_add, (hπ_ker (w a)).mpr (Or.inr rfl), y₁, y₂, y₃]
          exact hπ_vals' (eBij.symm x)
        rw [hQ_contract]; exact hiso
      · -- Case 2: `w a ≠ u₀`, giving `M(G_1)` (`triangleTwoDoublesLoop.cycleMatroid`).
        right; left
        have hw_sum_ne0 : u₀ + w a ≠ 0 := fun h ↦ hwa_u₀ <| by
          have h1 := congrArg (· + w a) h
          have hz2 : ∀ t : ZMod 2, t + t = 0 := by decide
          have hw2 : w a + w a = 0 := by ext i; exact hz2 _
          simpa [add_assoc, hw2] using h1.symm
        have hw_sum_ne_u0 : u₀ + w a ≠ u₀ := fun h ↦ hwa_ne (add_eq_left.mp h)
        obtain ⟨e₀, he₀, hwe₀⟩ := (hw_img_eq (w a)).mpr ⟨hwa_ne, hwa_u₀⟩
        obtain ⟨e₅, he₅, hwe₅⟩ := (hw_img_eq (u₀ + w a)).mpr ⟨hw_sum_ne0, hw_sum_ne_u0⟩
        let y₃ : Fin 2 → ZMod 2 := π u₀
        have hy₃_nz : y₃ ≠ 0 := fun h0 ↦
          ((hπ_ker u₀).mp h0).elim hu₀_nz (fun h ↦ hwa_u₀ h.symm)
        have hpick : ∀ y : Fin 2 → ZMod 2, y ≠ 0 →
            ∃ y₁ y₂ : Fin 2 → ZMod 2,
              y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₁ ≠ y₂ ∧ y₁ ≠ y ∧ y₂ ≠ y ∧ y₁ + y₂ = y := by
          decide
        obtain ⟨y₁, y₂, hy₁_nz, hy₂_nz, hy₁₂, hy₁₃, hy₂₃, hy₁₂₃⟩ := hpick y₃ hy₃_nz
        obtain ⟨z₁, hz₁, _⟩ := hπ_fiber y₁
        obtain ⟨z₂, hz₂, _⟩ := hπ_fiber y₂
        have hz_pair : ∀ (z : Fin 3 → ZMod 2) (y : Fin 2 → ZMod 2),
            π z = y → y ≠ 0 → y ≠ y₃ →
            z ∈ w '' E' ∧ z + w a ∈ w '' E' ∧ z ≠ z + w a := by
          intro z y hzy hy0 hy3
          have hzn0 : z ≠ 0 := fun h ↦ hy0 (by rw [← hzy, h, map_zero])
          have hzw : z ≠ w a := fun h ↦ hy0 (by rw [← hzy, (hπ_ker z).mpr (Or.inr h)])
          have hzu : z ≠ u₀ := fun h ↦ hy3 (by rw [← hzy, h])
          have hzwa0 : z + w a ≠ 0 := fun h ↦ hzw <| by
            have h1 := congrArg (· + w a) h
            have hz2 : ∀ t : ZMod 2, t + t = 0 := by decide
            have hw2 : w a + w a = 0 := by ext i; exact hz2 _
            simpa [add_assoc, hw2] using h1
          have hzwau : z + w a ≠ u₀ := fun h ↦ hy3 <| by
            have h1 := congrArg π h
            rw [map_add, hzy, (hπ_ker (w a)).mpr (Or.inr rfl), add_zero] at h1
            exact h1
          exact ⟨(hw_img_eq z).mpr ⟨hzn0, hzu⟩, (hw_img_eq (z + w a)).mpr ⟨hzwa0, hzwau⟩,
            fun h ↦ hwa_ne (add_eq_left.mp h.symm)⟩
        obtain ⟨hz₁_mem, hz₁'_mem, hz₁_ne⟩ := hz_pair z₁ y₁ hz₁ hy₁_nz hy₁₃
        obtain ⟨hz₂_mem, hz₂'_mem, hz₂_ne⟩ := hz_pair z₂ y₂ hz₂ hy₂_nz hy₂₃
        obtain ⟨e₁, he₁, hwe₁⟩ := hz₁_mem
        obtain ⟨e₂, he₂, hwe₂⟩ := hz₁'_mem
        obtain ⟨e₃, he₃, hwe₃⟩ := hz₂_mem
        obtain ⟨e₄, he₄, hwe₄⟩ := hz₂'_mem
        let f6 : Fin 6 → E' :=
          ![⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩, ⟨e₄, he₄⟩, ⟨e₅, he₅⟩]
        have hπ_vals : ∀ k : Fin 6, π (w (f6 k).1) = ![0, y₁, y₁, y₂, y₂, y₃] k := fun k ↦ by
          fin_cases k <;> simp [f6, hwe₀, hwe₁, hwe₂, hwe₃, hwe₄, hwe₅, hz₁, hz₂, y₃,
            map_add, (hπ_ker (w a)).mpr (Or.inr rfl)]
        have hf6_inj : Injective f6 := by
          intro i j hij
          have hwe : w (f6 i).1 = w (f6 j).1 := congrArg (fun x : E' ↦ w x.1) hij
          have hπe : π (w (f6 i).1) = π (w (f6 j).1) := congrArg π hwe
          fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] at hwe hπe ⊢
          all_goals first
            | exact absurd (hwe₁.symm.trans (hwe.trans hwe₂)) hz₁_ne
            | exact absurd (hwe₂.symm.trans (hwe.trans hwe₁)) hz₁_ne.symm
            | exact absurd (hwe₃.symm.trans (hwe.trans hwe₄)) hz₂_ne
            | exact absurd (hwe₄.symm.trans (hwe.trans hwe₃)) hz₂_ne.symm
            | (have h1 := (hπ_vals _).symm.trans (hπe.trans (hπ_vals _));
               dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1;
               first
               | exact absurd h1 hy₁_nz.symm
               | exact absurd h1 hy₂_nz.symm
               | exact absurd h1 hy₃_nz.symm
               | exact absurd h1 hy₁_nz
               | exact absurd h1 hy₂_nz
               | exact absurd h1 hy₃_nz
               | exact absurd h1 hy₁₂
               | exact absurd h1 hy₁₂.symm
               | exact absurd h1 hy₁₃
               | exact absurd h1 hy₁₃.symm
               | exact absurd h1 hy₂₃
               | exact absurd h1 hy₂₃.symm)
        have hcardE' : Fintype.card E' = 6 := by
          rw [Set.fintypeCard_eq_ncard]; exact hE'_card
        let eBij : Fin 6 ≃ E' :=
          Equiv.ofBijective f6 ((Fintype.bijective_iff_injective_and_card f6).mpr
            ⟨hf6_inj, by rw [Fintype.card_fin, hcardE']⟩)
        let b12 : Fin 2 → Fin 2 → ZMod 2 := ![y₁, y₂]
        have hb12_li : LinearIndependent (ZMod 2) b12 := by
          rw [Fintype.linearIndependent_iff]
          intro c hsum i
          have hsum' : c 0 • y₁ + c 1 • y₂ = 0 := by simpa [b12, Fin.sum_univ_two] using hsum
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (c 0) with h0 | h0 <;>
            rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (c 1) with h1 | h1
          · fin_cases i <;> assumption
          · exfalso; rw [h0, h1, zero_smul, one_smul, zero_add] at hsum'; exact hy₂_nz hsum'
          · exfalso; rw [h0, h1, zero_smul, one_smul, add_zero] at hsum'; exact hy₁_nz hsum'
          · exfalso; rw [h0, h1, one_smul, one_smul, hy₁₂₃] at hsum'; exact hy₃_nz hsum'
        let B : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2) :=
          basisOfLinearIndependentOfCardEqFinrank hb12_li (by simp)
        let L : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          B.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin 2))
        have hB0 : B 0 = y₁ := by simp [B, b12]
        have hB1 : B 1 = y₂ := by simp [B, b12]
        have hLy₁ : L y₁ = ![1, 0] := by
          ext i
          have h := B.repr_self 0
          rw [hB0] at h
          fin_cases i <;> simp [L, h]
        have hLy₂ : L y₂ = ![0, 1] := by
          ext i
          have h := B.repr_self 1
          rw [hB1] at h
          fin_cases i <;> simp [L, h]
        have hLy₃ : L y₃ = ![1, 1] := by
          rw [← hy₁₂₃, map_add, hLy₁, hLy₂]; decide
        have hG1_repr := triangleTwoDoublesLoop_vec_repr
        let eEquiv : (vectorMatroid (ZMod 2) (π ∘ w) E').E ≃
            (vectorMatroid (ZMod 2)
              (fun e ↦ (![0, ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1]] :
                Fin 6 → Fin 2 → ZMod 2) e) univ).E :=
          eBij.symm.trans (Equiv.Set.univ (Fin 6)).symm
        have hiso : (vectorMatroid (ZMod 2) (π ∘ w) E').IsIso
            PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid := by
          rw [hG1_repr]
          refine ⟨vectorMatroid_iso_of_equiv_linearEquiv eEquiv L ?_⟩
          intro x
          have hx_eq : x.1 = (f6 (eBij.symm x)).1 :=
            (congrArg Subtype.val (eBij.apply_symm_apply x)).symm
          have heEquiv : (eEquiv x).1 = eBij.symm x := rfl
          rw [heEquiv, comp_apply, hx_eq]
          change L (π (w (f6 (eBij.symm x)).1)) = _
          rw [hπ_vals (eBij.symm x)]
          generalize hk : eBij.symm x = k
          fin_cases k <;> simp [hLy₁, hLy₂, hLy₃]
        rw [hQ_contract]; exact hiso

end K4Quotients

end PaperLib.Matroid
