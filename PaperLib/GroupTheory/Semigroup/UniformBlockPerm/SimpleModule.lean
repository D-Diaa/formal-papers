module

public import PaperLib.GroupTheory.Semigroup.UniformBlockPerm.Basic
public import PaperLib.Order.Partition.IntegerRefinement
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# Partition Types, $\mathcal{J}$-Class Cardinalities, and $W_{\mathcal{U}_k}^{\vec{\lambda}}$

Constructs the combinatorial partition invariants of the uniform block permutation monoid
$\mathcal{U}_k = \mathrm{UniformBlockPerm}\,(\mathrm{Fin}\,k)$ and the complex representation
spaces $W_{\mathcal{U}_k}^{\vec{\lambda}}$:

1. **Partition type and $\mathcal{J}$-class cardinality**: attaches `cokerFinpartition` and
   `type : Nat.Partition k` to elements of $\mathcal{U}_k$, characterizes Green's $\mathcal{J}$
   relation via `greenJ_iff_type_eq`, and proves the $\mathcal{J}$-class cardinality formula
   `card_jClass_eq`.
2. **Irreducible index tuples**: defines `IrrepIndex k`, its underlying partition
   `IrrepIndex.type`, and the fiber bijection `IrrepIndex.typeFiberEquiv`.
3. **The modules $W_{\mathcal{U}_k}^{\vec{\lambda}}$**: defines `SimpleModule k f`, canonical
   `Finset.min'` block-sorting permutations `SimpleModule.blockPermIrrep`, the monoid
   representation `SimpleModule.rep`, the $\mathbb{C}[\mathcal{U}_k]$-module structure, and the
   evaluation lemmas (`SimpleModule.smul_symEmb_single`, `SimpleModule.smul_idemSetoid_eq_single`,
   `SimpleModule.smul_idemSetoid_eq_zero_of_not_le`,
   `SimpleModule.exists_perm_eq_and_blockPerm`).

## Main declarations

- `Semigroup.UniformBlockPerm.cokerFinpartition`, `Semigroup.UniformBlockPerm.type`,
  `Semigroup.UniformBlockPerm.greenJ_iff_type_eq`, `Semigroup.UniformBlockPerm.jClass`,
  `Semigroup.UniformBlockPerm.card_jClass_eq`.
- `Semigroup.UniformBlockPerm.IrrepIndex`, `Semigroup.UniformBlockPerm.IrrepIndex.type`,
  `Semigroup.UniformBlockPerm.IrrepIndex.typeFiberEquiv`.
- `Semigroup.UniformBlockPerm.SimpleModule`, `Semigroup.UniformBlockPerm.SimpleModule.equivPi`,
  `Semigroup.UniformBlockPerm.SimpleModule.single`, `Semigroup.UniformBlockPerm.SimpleModule.rep`,
  `Semigroup.UniformBlockPerm.SimpleModule.smul_symEmb_single`,
  `Semigroup.UniformBlockPerm.SimpleModule.smul_idemSetoid_eq_single`,
  `Semigroup.UniformBlockPerm.SimpleModule.smul_idemSetoid_eq_zero_of_not_le`,
  `Semigroup.UniformBlockPerm.SimpleModule.exists_perm_eq_and_blockPerm`.
-/

public section
open scoped BigOperators Finset MonoidAlgebra Nat TensorProduct

namespace Semigroup.UniformBlockPerm

/-! ### 1. Partition Type and $\mathcal{J}$-Class Cardinality -/

section PartitionType

variable {k : ℕ}

/-- The finite set partition of `Finset.univ : Finset (Fin k)` corresponding to `a.coker`. -/
noncomputable def cokerFinpartition (a : UniformBlockPerm (Fin k)) :
    Finpartition (Finset.univ : Finset (Fin k)) :=
  Setoid.finpartitionOrderIso a.coker

/-- Definitional formula for `UniformBlockPerm.cokerFinpartition`. -/
theorem cokerFinpartition_def (a : UniformBlockPerm (Fin k)) :
    a.cokerFinpartition = Setoid.finpartitionOrderIso a.coker := by rfl

@[simp, grind =] theorem toUnivSetoid_cokerFinpartition (a : UniformBlockPerm (Fin k)) :
    a.cokerFinpartition.toUnivSetoid = a.coker :=
  Setoid.toUnivSetoid_finpartitionOrderIso a.coker

@[simp] theorem cokerFinpartition_idemSetoid (s : Setoid (Fin k)) :
    (idemSetoid s).cokerFinpartition = Setoid.finpartitionOrderIso s := by
  rw [cokerFinpartition_def, coker_idemSetoid]

@[simp] theorem cokerFinpartition_symEmb (σ : Equiv.Perm (Fin k)) :
    (symEmb (Fin k) σ).cokerFinpartition = ⊥ :=
  Finpartition.toUnivSetoid_injective (by simp)

@[simp] theorem cokerFinpartition_one (k : ℕ) :
    (1 : UniformBlockPerm (Fin k)).cokerFinpartition = ⊥ :=
  Finpartition.toUnivSetoid_injective (by simp)

/-- The integer partition `a.type : Nat.Partition k` recording the block sizes of `a.coker`. -/
noncomputable def type (a : UniformBlockPerm (Fin k)) : Nat.Partition k :=
  PaperLib.Finpartition.toNatPartition a.cokerFinpartition

/-- Definitional formula for `UniformBlockPerm.type`. -/
theorem type_def (a : UniformBlockPerm (Fin k)) :
    a.type = PaperLib.Finpartition.toNatPartition a.cokerFinpartition := by rfl

@[simp, grind =] theorem type_parts (a : UniformBlockPerm (Fin k)) :
    a.type.parts = a.cokerFinpartition.parts.val.map Finset.card := by
  rw [type_def, PaperLib.Finpartition.parts_toNatPartition]

@[simp] theorem type_idemSetoid (s : Setoid (Fin k)) :
    (idemSetoid s).type = PaperLib.Finpartition.toNatPartition (Setoid.finpartitionOrderIso s) := by
  rw [type_def, cokerFinpartition_idemSetoid]

@[simp] theorem type_symEmb (σ : Equiv.Perm (Fin k)) :
    (symEmb (Fin k) σ).type = TauCeti.Nat.Partition.ones k := by
  rw [type_def, cokerFinpartition_symEmb, Finpartition.toNatPartition_bot]

@[simp] theorem type_one (k : ℕ) :
    (1 : UniformBlockPerm (Fin k)).type = TauCeti.Nat.Partition.ones k := by
  simpa only [map_one] using type_symEmb (1 : Equiv.Perm (Fin k))

@[simp] theorem type_star (a : UniformBlockPerm (Fin k)) : (star a).type = a.type := by
  obtain ⟨τ, hτ⟩ := exists_symEmb_mul_idemSetoid a
  have hperm : (star a).cokerFinpartition = PaperLib.Finpartition.perm τ a.cokerFinpartition :=
    Finpartition.toUnivSetoid_injective (by
      rw [toUnivSetoid_cokerFinpartition, coker_star,
        ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hτ, Finpartition.toUnivSetoid_perm,
        toUnivSetoid_cokerFinpartition])
  rw [type_def, type_def, hperm, PaperLib.Finpartition.toNatPartition_perm]

/-- On `UniformBlockPerm (Fin k)`, two elements are $\mathcal{J}$-related iff they have the same
partition type. -/
theorem greenJ_iff_type_eq {a b : UniformBlockPerm (Fin k)} :
    Semigroup.GreenJ a b ↔ a.type = b.type := by
  rw [greenJ_iff_exists_perm_coker]; constructor
  · rintro ⟨τ, hτ⟩
    have hperm : PaperLib.Finpartition.perm τ⁻¹ a.cokerFinpartition = b.cokerFinpartition :=
      Finpartition.toUnivSetoid_injective (by
        rw [Finpartition.toUnivSetoid_perm, inv_inv, toUnivSetoid_cokerFinpartition,
          toUnivSetoid_cokerFinpartition, hτ])
    rw [type_def, type_def, ← hperm, PaperLib.Finpartition.toNatPartition_perm]
  · intro h
    obtain ⟨σ, hσ⟩ := PaperLib.Finpartition.exists_perm_eq_of_toNatPartition_eq h
    refine ⟨σ⁻¹, ?_⟩
    have hs := congrArg Finpartition.toUnivSetoid hσ
    rw [Finpartition.toUnivSetoid_perm, toUnivSetoid_cokerFinpartition,
      toUnivSetoid_cokerFinpartition] at hs
    simpa only [inv_inv] using hs.symm

/-- The $\mathcal{J}$-class of `UniformBlockPerm (Fin k)` indexed by `μ : Nat.Partition k`. -/
noncomputable def jClass (μ : Nat.Partition k) : Finset (UniformBlockPerm (Fin k)) :=
  Finset.univ.filter fun a : UniformBlockPerm (Fin k) ↦ a.type = μ

/-- Definitional formula for `UniformBlockPerm.jClass`. -/
theorem jClass_def (μ : Nat.Partition k) :
    jClass μ = Finset.univ.filter fun a : UniformBlockPerm (Fin k) ↦ a.type = μ := by rfl

@[simp, grind =] theorem mem_jClass_iff {μ : Nat.Partition k} {a : UniformBlockPerm (Fin k)} :
    a ∈ jClass μ ↔ a.type = μ := by
  rw [jClass_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma count_map_card_eq_card_filter {γ : Type*} (s : Finset (Finset γ)) (d : ℕ) :
    (s.val.map Finset.card).count d = #(s.filter fun B ↦ B.card = d) := by
  classical
  rw [← Finset.card_val, Finset.filter_val]
  induction s.val using Multiset.induction_on with
  | empty => simp
  | @cons B t ih => by_cases hB : B.card = d <;> simp [hB, Ne.symm, ih, add_comm]

private lemma symEmb_mul_idemSetoid_eq_idemSetoid_iff {X : Type*} (σ : Equiv.Perm X)
    (s : Setoid X) :
    symEmb X σ * idemSetoid s = idemSetoid s ↔ σ ∈ TauCeti.fiberSubgroup (Quotient.mk s) := by
  rw [TauCeti.mem_fiberSubgroup]; constructor
  · intro h y
    have hrel : (symEmb X σ * idemSetoid s).Rel (Sum.inl (σ y)) (Sum.inr y) := by
      rw [mul_rel_iff]
      let P := PartitionDiagram.prodGraphSetoid (symEmb X σ).toDiagram (idemSetoid s).toDiagram
      exact P.trans' ((PartitionDiagram.le_prodUpper _ _) ((symEmb_rel_inl_inr (σ := σ)).mpr rfl))
        ((PartitionDiagram.le_prodLower _ _) (idemSetoid_rel_inl_inr.mpr (s.refl' y)))
    rw [h, idemSetoid_rel_inl_inr] at hrel; exact Quotient.sound hrel
  · intro hσ
    have hrel_inv : ∀ x : X, s (σ⁻¹ x) x := fun x ↦ by
      have h := Quotient.exact (hσ (σ⁻¹ x))
      rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at h; exact s.symm h
    refine ext_rel_iff.mpr fun u v ↦ ?_; rw [mul_rel_iff, idemSetoid_rel_iff]
    let P := PartitionDiagram.prodGraphSetoid (symEmb X σ).toDiagram (idemSetoid s).toDiagram
    let L : Fin 3 × X → Quotient s := fun p ↦ Quotient.mk s p.2
    have hle : P ≤ Setoid.ker L := by
      dsimp only [P]; rw [PartitionDiagram.prodGraphSetoid_def]
      refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
      · rintro (x₁ | y₁) (x₂ | y₂) h
        · change Quotient.mk s x₁ = Quotient.mk s x₂; rw [symEmb_rel_inl_inl.mp h]
        · change Quotient.mk s x₁ = Quotient.mk s y₂; rw [← symEmb_rel_inl_inr.mp h]; exact hσ y₂
        · change Quotient.mk s y₁ = Quotient.mk s x₂
          rw [← symEmb_rel_inr_inl.mp h]; exact (hσ y₁).symm
        · change Quotient.mk s y₁ = Quotient.mk s y₂; rw [symEmb_rel_inr_inr.mp h]
      · rintro (_ | _) (_ | _) h <;> exact Quotient.sound (idemSetoid_rel_iff.mp h)
    have hconn : ∀ w : X ⊕ X, P (Sum.elim (0, ·) (2, ·) w) (1, Sum.elim id id w) := by
      rintro (x | z)
      · exact P.trans' ((PartitionDiagram.le_prodUpper _ _)
          (symEmb_rel_inl_inr.mpr (σ.apply_symm_apply x)))
          ((PartitionDiagram.le_prodLower _ _) (idemSetoid_rel_inl_inl.mpr (hrel_inv x)))
      · exact P.symm' ((PartitionDiagram.le_prodLower _ _)
          (idemSetoid_rel_inl_inr.mpr (s.refl' z)))
    refine ⟨fun h ↦ Quotient.exact (by
      have h' : L (Sum.elim (0, ·) (2, ·) u) = L (Sum.elim (0, ·) (2, ·) v) := hle h
      rcases u with _ | _ <;> rcases v with _ | _ <;> exact h'),
      fun h ↦ P.trans' (hconn u) (P.trans' ((PartitionDiagram.le_prodLower _ _)
        (idemSetoid_rel_inl_inl.mpr h)) (P.symm' (hconn v)))⟩

private lemma symEmb_mul_idemSetoid_eq_iff {X : Type*} {τ₁ τ₂ : Equiv.Perm X} {s : Setoid X} :
    symEmb X τ₁ * idemSetoid s = symEmb X τ₂ * idemSetoid s ↔
      (QuotientGroup.mk τ₁ : Equiv.Perm X ⧸ TauCeti.fiberSubgroup (Quotient.mk s)) =
        QuotientGroup.mk τ₂ := by
  have h1 : symEmb X τ₁ * idemSetoid s = symEmb X τ₂ * idemSetoid s ↔
      symEmb X (τ₂⁻¹ * τ₁) * idemSetoid s = idemSetoid s :=
    ⟨fun h ↦ by have h' := congrArg (symEmb X τ₂⁻¹ * ·) h; rwa [← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, inv_mul_cancel, map_one, one_mul] at h',
     fun h ↦ by have h' := congrArg (symEmb X τ₂ * ·) h; rwa [← mul_assoc, ← map_mul,
      mul_inv_cancel_left] at h'⟩
  rw [h1, symEmb_mul_idemSetoid_eq_idemSetoid_iff, eq_comm, QuotientGroup.eq]

private lemma card_fiberSubgroup_quotientMk (P : Finpartition (Finset.univ : Finset (Fin k))) :
    Nat.card (TauCeti.fiberSubgroup (Quotient.mk P.toUnivSetoid)) =
      ∏ i ∈ Finset.Icc 1 k, (i !) ^ ((PaperLib.Finpartition.toNatPartition P).parts.count i) := by
  classical
  let qEquiv : Quotient P.toUnivSetoid ≃ P.parts :=
    { toFun := Quotient.lift (fun x ↦ ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩)
        fun _ _ h ↦ Subtype.ext (Finpartition.toUnivSetoid_rel_iff.mp h)
      invFun := fun B ↦
        Quotient.mk P.toUnivSetoid (Classical.choose (P.nonempty_of_mem_parts B.2))
      left_inv := Quotient.ind fun x ↦ Quotient.sound <|
        Finpartition.toUnivSetoid_rel_iff_mem_part.mpr
          (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x))
            (Classical.choose_spec
              (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ x)))) ▸
            P.mem_part (Finset.mem_univ x))
      right_inv := fun B ↦ Subtype.ext <|
        P.part_eq_of_mem B.2 (Classical.choose_spec (P.nonempty_of_mem_parts B.2)) }
  rw [TauCeti.natCard_fiberSubgroup]
  have hq : ∏ q : Quotient P.toUnivSetoid, (#{a : Fin k | Quotient.mk P.toUnivSetoid a = q})! =
      ∏ B : P.parts, (#B.1)! := by
    refine Fintype.prod_equiv qEquiv _ _ fun q ↦ ?_
    induction q using Quotient.inductionOn with | _ x =>
    congr 1; refine Finset.card_nbij' (fun a ↦ a) (fun a ↦ a) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro a ha; rw [Finset.mem_coe, Finset.mem_filter] at ha
      exact Finpartition.toUnivSetoid_rel_iff_mem_part.mp (Quotient.exact ha.2.symm)
    · intro a ha; rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ a,
        Quotient.sound (Finpartition.toUnivSetoid_rel_iff_mem_part.mpr ha).symm⟩
  rw [hq, Finset.prod_coe_sort P.parts fun B ↦ (#B)!,
    ← Finset.prod_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 k) fun B hB ↦
      Finset.mem_Icc.mpr ⟨(P.nonempty_of_mem_parts hB).card_pos, by
        simpa using Finset.card_le_univ B⟩]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2], Finset.prod_const,
    PaperLib.Finpartition.parts_toNatPartition, count_map_card_eq_card_filter]

/-- **$\mathcal{J}$-class cardinality formula**: the size of the $\mathcal{J}$-class of
`UniformBlockPerm (Fin k)` indexed by `μ : Nat.Partition k` equals
`PaperLib.Nat.Partition.setPartitionCount μ ^ 2 * ∏ i ∈ Finset.Icc 1 k, (μ.parts.count i)!`. -/
theorem card_jClass_eq (μ : Nat.Partition k) :
    (jClass μ).card =
      PaperLib.Nat.Partition.setPartitionCount μ ^ 2 *
        ∏ i ∈ Finset.Icc 1 k, (μ.parts.count i)! := by
  classical
  let X := {P : Finpartition (Finset.univ : Finset (Fin k)) //
    PaperLib.Finpartition.toNatPartition P = μ}
  let g : UniformBlockPerm (Fin k) → X := fun a ↦
    if h : a.type = μ then ⟨a.cokerFinpartition, h⟩
    else ⟨μ.canonicalFinpartition, Nat.Partition.toNatPartition_canonicalFinpartition μ⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ P : X, #((jClass μ).filter fun a ↦ g a = P) =
      PaperLib.Nat.Partition.setPartitionCount μ *
        ∏ i ∈ Finset.Icc 1 k, (μ.parts.count i)! := fun P ↦ by
    let Q := Equiv.Perm (Fin k) ⧸ TauCeti.fiberSubgroup (Quotient.mk P.1.toUnivSetoid)
    let fQ : Q → UniformBlockPerm (Fin k) :=
      Quotient.lift (fun τ ↦ symEmb (Fin k) τ * idemSetoid P.1.toUnivSetoid) fun _ _ h ↦
        symEmb_mul_idemSetoid_eq_iff.mpr (Quotient.sound h)
    have hfQ_inj : Function.Injective fQ := fun q₁ q₂ ↦
      Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦ symEmb_mul_idemSetoid_eq_iff.mp h
    have hfQ_mem : ∀ q : Q, fQ q ∈ (jClass μ).filter fun a ↦ g a = P := fun q ↦ by
      induction q using Quotient.inductionOn with | _ τ =>
      have htype : (symEmb (Fin k) τ * idemSetoid P.1.toUnivSetoid).type = μ := by
        rw [type_def, cokerFinpartition_def, coker_symEmb_mul_idemSetoid,
          Setoid.finpartitionOrderIso_toUnivSetoid, P.2]
      rw [Finset.mem_filter, mem_jClass_iff]
      refine ⟨htype, by
        have hfq : fQ (QuotientGroup.mk τ) = symEmb (Fin k) τ * idemSetoid P.1.toUnivSetoid := rfl
        rw [hfq]; dsimp only [g]; rw [dite_eq_left htype]
        exact Subtype.ext (Finpartition.toUnivSetoid_injective (by
          rw [toUnivSetoid_cokerFinpartition, coker_symEmb_mul_idemSetoid]))⟩
    have hfQ_surj : ∀ a ∈ (jClass μ).filter fun a ↦ g a = P, ∃ q : Q, fQ q = a := fun a ha ↦ by
      rw [Finset.mem_filter, mem_jClass_iff] at ha; dsimp only [g] at ha
      rw [dite_eq_left ha.1] at ha
      have hcok : a.coker = P.1.toUnivSetoid := by
        simpa using congrArg (fun R : X ↦ R.1.toUnivSetoid) ha.2
      obtain ⟨τ, hτ⟩ := exists_symEmb_mul_idemSetoid a
      exact ⟨QuotientGroup.mk τ, by
        change symEmb (Fin k) τ * idemSetoid P.1.toUnivSetoid = a; rw [← hcok, ← hτ]⟩
    have hcard_eq : #((jClass μ).filter fun a ↦ g a = P) = Nat.card Q := by
      let e : Q ≃ {a : UniformBlockPerm (Fin k) // a ∈ (jClass μ).filter fun a ↦ g a = P} :=
        Equiv.ofBijective (fun q ↦ ⟨fQ q, hfQ_mem q⟩)
          ⟨fun _ _ h ↦ hfQ_inj (congrArg Subtype.val h),
            fun ⟨a, ha⟩ ↦ let ⟨q, hq⟩ := hfQ_surj a ha; ⟨q, Subtype.ext hq⟩⟩
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (TauCeti.fiberSubgroup (Quotient.mk P.1.toUnivSetoid))
    rw [Nat.card_perm, Nat.card_fin, card_fiberSubgroup_quotientMk P.1, P.2] at hlag
    have hprod_ne : (∏ i ∈ Finset.Icc 1 k, (i !) ^ (μ.parts.count i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Nat.factorial_ne_zero _)
    have hmul : Nat.card Q * ∏ i ∈ Finset.Icc 1 k, (i !) ^ (μ.parts.count i) =
        (PaperLib.Nat.Partition.setPartitionCount μ * ∏ i ∈ Finset.Icc 1 k, (μ.parts.count i)!) *
          ∏ i ∈ Finset.Icc 1 k, (i !) ^ (μ.parts.count i) := by
      rw [← hlag, ← Nat.Partition.setPartitionCount_mul_prod_eq_factorial μ, mul_assoc,
        ← Finset.prod_mul_distrib]
    rw [hcard_eq]; exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hprod_ne) hmul
  rw [Finset.sum_congr rfl fun P _ ↦ hfib P, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.Partition.setPartitionCount_eq_card_subtype μ, ← mul_assoc, ← sq]

end PartitionType

/-! ### 2. Irreducible Index Tuples -/

section IrrepIndex

/-- Index parameterizing the irreducible complex representations of `UniformBlockPerm (Fin k)`. -/
structure IrrepIndex (k : ℕ) where
  /-- Number of blocks of size `i.1 + 1`. -/
  size : Fin k → ℕ
  /-- Weighted sum of block multiplicities equals `k`. -/
  sum_mul : ∑ i : Fin k, (i.1 + 1) * size i = k
  /-- Young diagram partition of `size i` attached to blocks of size `i.1 + 1`. -/
  shape : ∀ i : Fin k, (size i).Partition

namespace IrrepIndex

/-- Extensionality for `UniformBlockPerm.IrrepIndex`. -/
@[ext (iff := false)] theorem ext {k : ℕ} {f g : IrrepIndex k}
    (hsize : f.size = g.size)
    (hshape : ∀ i : Fin k,
      Equiv.cast (congrArg Nat.Partition (congrFun hsize i)) (f.shape i) = g.shape i) :
    f = g := by
  rcases f with ⟨sf, hf, shf⟩; rcases g with ⟨sg, hg, shg⟩
  dsimp only at hsize hshape; subst hsize; congr 1; exact funext hshape

/-- The underlying integer partition `f.type : Nat.Partition k` of `f : IrrepIndex k`. -/
def type {k : ℕ} (f : IrrepIndex k) : Nat.Partition k where
  parts := ∑ i : Fin k, Multiset.replicate (f.size i) (i.1 + 1)
  parts_pos hd := by
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hd
    rw [Multiset.eq_of_mem_replicate hi]; exact Nat.succ_pos i.1
  parts_sum := by
    rw [Multiset.sum_sum]; simp_rw [Multiset.sum_replicate, smul_eq_mul, mul_comm (f.size _)]
    exact f.sum_mul

/-- Definitional formula for `IrrepIndex.type`. -/
theorem type_def {k : ℕ} (f : IrrepIndex k) :
    f.type =
      ⟨∑ i : Fin k, Multiset.replicate (f.size i) (i.1 + 1),
        (fun hd ↦ by
          obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hd
          rw [Multiset.eq_of_mem_replicate hi]; exact Nat.succ_pos i.1),
        (by
          rw [Multiset.sum_sum]; simp_rw [Multiset.sum_replicate, smul_eq_mul, mul_comm (f.size _)]
          exact f.sum_mul)⟩ := by rfl

@[simp, grind =] theorem type_parts {k : ℕ} (f : IrrepIndex k) :
    f.type.parts = ∑ i : Fin k, Multiset.replicate (f.size i) (i.1 + 1) := by rfl

@[grind =] theorem count_type_parts_succ {k : ℕ} (f : IrrepIndex k) (i : Fin k) :
    f.type.parts.count (i.1 + 1) = f.size i := by
  rw [type_parts, Multiset.count_sum', Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [Multiset.count_replicate, ite_eq_right]
    exact fun h ↦ hji (Fin.ext (Nat.succ.inj h))
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

theorem size_eq_of_type_eq {k : ℕ} {f g : IrrepIndex k} (h : f.type = g.type) :
    f.size = g.size :=
  funext fun i ↦ by rw [← f.count_type_parts_succ i, h, g.count_type_parts_succ i]

theorem type_eq_iff_size_eq {k : ℕ} {f g : IrrepIndex k} :
    f.type = g.type ↔ f.size = g.size :=
  ⟨size_eq_of_type_eq, fun h ↦ Nat.Partition.ext (by simp [type_parts, h])⟩

noncomputable instance instFintype (k : ℕ) : Fintype (IrrepIndex k) := by
  have hle : ∀ (f : IrrepIndex k) (i : Fin k), f.size i ≤ k := fun f i ↦
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)).trans
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq f.sum_mul)
  let S := Σ s : Fin k → Fin (k + 1), ∀ i : Fin k, (s i : ℕ).Partition
  refine Fintype.ofInjective (fun f : IrrepIndex k ↦
      (⟨fun i ↦ ⟨f.size i, Nat.lt_succ_of_le (hle f i)⟩, f.shape⟩ : S)) fun f g hfg ↦ ?_
  rcases f with ⟨sf, hf, shf⟩; rcases g with ⟨sg, hg, shg⟩
  dsimp only at hfg; injection hfg with hs hsh
  have hsf : sf = sg := funext fun i ↦ congrArg Fin.val (congrFun hs i)
  subst hsf; congr 1; exact eq_of_heq hsh

noncomputable instance instDecidableEq (k : ℕ) : DecidableEq (IrrepIndex k) := Classical.decEq _

private lemma parts_eq_sum_replicate_count {k : ℕ} (μ : Nat.Partition k) :
    μ.parts = ∑ i : Fin k, Multiset.replicate (μ.parts.count (i.1 + 1)) (i.1 + 1) := by
  have hle : ∀ d ∈ μ.parts, d ≤ k := fun d hd ↦ μ.parts_sum ▸ Multiset.le_sum_of_mem hd
  apply Multiset.ext.mpr; intro d; rw [Multiset.count_sum']
  by_cases hd0 : d = 0
  · subst hd0; rw [μ.count_parts_zero]
    exact (Finset.sum_eq_zero fun _ _ ↦ by simp [Multiset.count_replicate]).symm
  · by_cases hdk : d ≤ k
    · let i : Fin k := ⟨d - 1, by omega⟩
      rw [Finset.sum_eq_single i]
      · simp [i, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
      · intro j _ hji; rw [Multiset.count_replicate, ite_eq_right]
        intro h; apply hji; apply Fin.ext; dsimp only [i]; omega
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · rw [Multiset.count_eq_zero.mpr (fun hd ↦ hdk (hle d hd))]
      exact (Finset.sum_eq_zero fun j _ ↦ by
        rw [Multiset.count_replicate, ite_eq_right]; intro h; have := j.isLt; omega).symm

private lemma sum_mul_count_partition {k : ℕ} (μ : Nat.Partition k) :
    ∑ i : Fin k, (i.1 + 1) * μ.parts.count (i.1 + 1) = k := by
  calc ∑ i : Fin k, (i.1 + 1) * μ.parts.count (i.1 + 1)
      = (∑ i : Fin k, Multiset.replicate (μ.parts.count (i.1 + 1)) (i.1 + 1)).sum := by
        rw [Multiset.sum_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
    _ = μ.parts.sum := by rw [← parts_eq_sum_replicate_count μ]
    _ = k := μ.parts_sum

/-- Equivalence between `{f : IrrepIndex k // f.type = μ}` and tuples of Young shapes of sizes
`μ.parts.count (i.1 + 1)`. -/
def typeFiberEquiv {k : ℕ} (μ : Nat.Partition k) :
    {f : IrrepIndex k // f.type = μ} ≃ ∀ i : Fin k, (μ.parts.count (i.1 + 1)).Partition where
  toFun f i := Equiv.cast (congrArg Nat.Partition (by
    rw [← f.1.count_type_parts_succ i, f.2])) (f.1.shape i)
  invFun lam :=
    ⟨⟨fun i ↦ μ.parts.count (i.1 + 1), sum_mul_count_partition μ, lam⟩,
      Nat.Partition.ext (by
        rw [type_parts]; exact (parts_eq_sum_replicate_count μ).symm)⟩
  left_inv f := Subtype.ext (IrrepIndex.ext
    (funext fun i ↦ by rw [← f.1.count_type_parts_succ i, f.2]) fun i ↦ by simp [Equiv.cast])
  right_inv lam := funext fun i ↦ by simp [Equiv.cast]

@[simp] theorem typeFiberEquiv_apply {k : ℕ} (μ : Nat.Partition k)
    (f : {f : IrrepIndex k // f.type = μ}) (i : Fin k) :
    typeFiberEquiv μ f i = Equiv.cast (congrArg Nat.Partition (by
      rw [← f.1.count_type_parts_succ i, f.2])) (f.1.shape i) := by rfl

end IrrepIndex
end IrrepIndex

/-! ### 3. Block Sorting and the Modules $W_{\mathcal{U}_k}^{\vec{\lambda}}$ -/

section BlockSorting

variable {k : ℕ}

private def blocksOfCard (P : Finpartition (Finset.univ : Finset (Fin k))) (d : ℕ) :
    Finset (Finset (Fin k)) :=
  P.parts.filter fun B ↦ B.card = d

private lemma card_blocksOfCard (P : Finpartition (Finset.univ : Finset (Fin k))) (d : ℕ) :
    #(blocksOfCard P d) = (PaperLib.Finpartition.toNatPartition P).parts.count d := by
  rw [PaperLib.Finpartition.parts_toNatPartition, count_map_card_eq_card_filter]; rfl

private def blockMin (P : Finpartition (Finset.univ : Finset (Fin k))) (d : ℕ)
    (B : blocksOfCard P d) : Fin k :=
  B.1.min' (P.nonempty_of_mem_parts (Finset.mem_filter.mp B.2).1)

private lemma blockMin_injective (P : Finpartition (Finset.univ : Finset (Fin k))) (d : ℕ) :
    Function.Injective (blockMin P d) := by
  intro B₁ B₂ h
  have hx1 : blockMin P d B₁ ∈ B₁.1 :=
    Finset.min'_mem B₁.1 (P.nonempty_of_mem_parts (Finset.mem_filter.mp B₁.2).1)
  have hx2 : blockMin P d B₂ ∈ B₂.1 :=
    Finset.min'_mem B₂.1 (P.nonempty_of_mem_parts (Finset.mem_filter.mp B₂.2).1)
  rw [h] at hx1
  exact Subtype.ext (P.eq_of_mem_parts (Finset.mem_filter.mp B₁.2).1
    (Finset.mem_filter.mp B₂.2).1 hx1 hx2)

private noncomputable def blockSort (P : Finpartition (Finset.univ : Finset (Fin k))) (d : ℕ) :
    Fin ((PaperLib.Finpartition.toNatPartition P).parts.count d) ≃
      {B : Finset (Fin k) // B ∈ blocksOfCard P d} := by
  classical
  let s := (blocksOfCard P d).attach.image (blockMin P d)
  have hcard : s.card = (PaperLib.Finpartition.toNatPartition P).parts.count d := by
    rw [Finset.card_image_of_injective _ (blockMin_injective P d), Finset.card_attach,
      card_blocksOfCard]
  exact (Finset.orderIsoOfFin s hcard).toEquiv.trans
    (Equiv.ofBijective
      (fun B ↦ ⟨blockMin P d B, Finset.mem_image_of_mem _ (Finset.mem_attach _ B)⟩)
      ⟨fun _ _ h ↦ blockMin_injective P d (congrArg Subtype.val h),
        fun ⟨_, hx⟩ ↦ let ⟨B, _, hB⟩ := Finset.mem_image.mp hx; ⟨B, Subtype.ext hB⟩⟩).symm

private noncomputable def blocksMapEquiv (P : Finpartition (Finset.univ : Finset (Fin k)))
    (d : ℕ) (τ : Equiv.Perm (Fin k)) :
    {B : Finset (Fin k) // B ∈ blocksOfCard P d} ≃
      {B : Finset (Fin k) // B ∈ blocksOfCard (PaperLib.Finpartition.perm τ P) d} where
  toFun B := ⟨B.1.map τ.toEmbedding, Finset.mem_filter.mpr
    ⟨by
        rw [PaperLib.Finpartition.parts_perm, Finset.mem_map]
        exact ⟨B.1, (Finset.mem_filter.mp B.2).1, rfl⟩,
      (Finset.card_map _).trans (Finset.mem_filter.mp B.2).2⟩⟩
  invFun B := ⟨B.1.map (τ⁻¹ : Equiv.Perm (Fin k)).toEmbedding, Finset.mem_filter.mpr
    ⟨by
        have hmem : B.1.map (τ⁻¹ : Equiv.Perm (Fin k)).toEmbedding ∈
            (PaperLib.Finpartition.perm τ⁻¹ (PaperLib.Finpartition.perm τ P)).parts := by
          rw [PaperLib.Finpartition.parts_perm, Finset.mem_map]
          exact ⟨B.1, (Finset.mem_filter.mp B.2).1, rfl⟩
        rwa [← PaperLib.Finpartition.perm_mul, inv_mul_cancel,
          PaperLib.Finpartition.perm_one] at hmem,
      (Finset.card_map _).trans (Finset.mem_filter.mp B.2).2⟩⟩
  left_inv B := Subtype.ext <| by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, ⟨a, ha, hay⟩, hyx⟩ ↦ by subst hyx; subst hay; simpa using ha,
      fun hx ↦ ⟨τ x, ⟨x, hx, rfl⟩, by simp⟩⟩
  right_inv B := Subtype.ext <| by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, ⟨a, ha, hay⟩, hyx⟩ ↦ by subst hyx; subst hay; simpa using ha,
      fun hx ↦ ⟨τ⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩⟩

private noncomputable def blockSortOn (P : Finpartition (Finset.univ : Finset (Fin k)))
    (d m : ℕ) (hPm : (PaperLib.Finpartition.toNatPartition P).parts.count d = m) :
    Fin m ≃ {B : Finset (Fin k) // B ∈ blocksOfCard P d} :=
  (finCongr hPm.symm).trans (blockSort P d)

private lemma blockSortOn_congr {P Q : Finpartition (Finset.univ : Finset (Fin k))}
    (hPQ : P = Q) (d m : ℕ) (hPm : (PaperLib.Finpartition.toNatPartition P).parts.count d = m)
    (hQm : (PaperLib.Finpartition.toNatPartition Q).parts.count d = m) (j : Fin m) :
    (blockSortOn P d m hPm j).1 = (blockSortOn Q d m hQm j).1 := by subst hPQ; rfl

private noncomputable def blockPermOn (P : Finpartition (Finset.univ : Finset (Fin k)))
    (d m : ℕ) (hPm : (PaperLib.Finpartition.toNatPartition P).parts.count d = m)
    (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin m) :=
  (blockSortOn P d m hPm).trans ((blocksMapEquiv P d τ).trans
    (blockSortOn (PaperLib.Finpartition.perm τ P) d m
      (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm])).symm)

private lemma blockSortOn_blockPermOn_val (P : Finpartition (Finset.univ : Finset (Fin k)))
    (d m : ℕ) (hPm : (PaperLib.Finpartition.toNatPartition P).parts.count d = m)
    (τ : Equiv.Perm (Fin k)) (j : Fin m) :
    (blockSortOn (PaperLib.Finpartition.perm τ P) d m
      (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm])
      (blockPermOn P d m hPm τ j)).1 = (blockSortOn P d m hPm j).1.map τ.toEmbedding := by
  simp only [blockPermOn, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private lemma blockPermOn_one (P : Finpartition (Finset.univ : Finset (Fin k)))
    (d m : ℕ) (hPm : (PaperLib.Finpartition.toNatPartition P).parts.count d = m) :
    blockPermOn P d m hPm 1 = 1 := by
  ext j; refine congrArg Fin.val ((blockSortOn P d m hPm).injective (Subtype.ext ?_))
  have h1 := blockSortOn_blockPermOn_val P d m hPm 1 j
  rw [show (1 : Equiv.Perm (Fin k)).toEmbedding = Function.Embedding.refl _ from rfl,
    Finset.map_refl] at h1
  exact (blockSortOn_congr (PaperLib.Finpartition.perm_one P) d m _ hPm _).symm.trans h1

private lemma blockPermOn_mul (P : Finpartition (Finset.univ : Finset (Fin k)))
    (d m : ℕ) (hPm : (PaperLib.Finpartition.toNatPartition P).parts.count d = m)
    (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    blockPermOn P d m hPm (τ₁ * τ₂) =
      blockPermOn (PaperLib.Finpartition.perm τ₂ P) d m
        (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm]) τ₁ *
          blockPermOn P d m hPm τ₂ := by
  ext j
  refine congrArg Fin.val ((blockSortOn (PaperLib.Finpartition.perm (τ₁ * τ₂) P) d m
    (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm])).injective (Subtype.ext ?_))
  have hL := blockSortOn_blockPermOn_val P d m hPm (τ₁ * τ₂) j
  have hR1 := blockSortOn_blockPermOn_val (PaperLib.Finpartition.perm τ₂ P) d m
    (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm]) τ₁ (blockPermOn P d m hPm τ₂ j)
  have hR2 := blockSortOn_blockPermOn_val P d m hPm τ₂ j
  have hEq := blockSortOn_congr (PaperLib.Finpartition.perm_mul τ₁ τ₂ P) d m
    (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm])
    (by rw [PaperLib.Finpartition.toNatPartition_perm,
      PaperLib.Finpartition.toNatPartition_perm, hPm])
    (blockPermOn (PaperLib.Finpartition.perm τ₂ P) d m
      (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm]) τ₁
      (blockPermOn P d m hPm τ₂ j))
  rw [Equiv.Perm.mul_apply, hL, hEq, hR1, hR2, Finset.map_map]; rfl

private lemma blockPermOn_congr_size (P : Finpartition (Finset.univ : Finset (Fin k)))
    {d m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (hPm₁ : (PaperLib.Finpartition.toNatPartition P).parts.count d = m₁)
    (hPm₂ : (PaperLib.Finpartition.toNatPartition P).parts.count d = m₂) (τ : Equiv.Perm (Fin k)) :
    blockPermOn P d m₂ hPm₂ τ = (finCongr hm).permCongr (blockPermOn P d m₁ hPm₁ τ) := by
  subst hm; ext j; simp

private lemma perm_eq_self_of_mem_fiberSubgroup
    (P : Finpartition (Finset.univ : Finset (Fin k))) {σ : Equiv.Perm (Fin k)}
    (hσ : σ ∈ TauCeti.fiberSubgroup (Quotient.mk P.toUnivSetoid)) :
    PaperLib.Finpartition.perm σ P = P := by
  apply Finpartition.toUnivSetoid_injective; rw [Finpartition.toUnivSetoid_perm]; ext x y
  rw [Setoid.comap_rel]
  have hinv : ∀ z : Fin k, P.toUnivSetoid (σ⁻¹ z) z := fun z ↦ by
    have h : P.toUnivSetoid (σ (σ⁻¹ z)) (σ⁻¹ z) :=
      Quotient.exact (TauCeti.mem_fiberSubgroup.mp hσ (σ⁻¹ z))
    rw [show σ (σ⁻¹ z) = z from σ.apply_symm_apply z] at h; exact P.toUnivSetoid.symm h
  exact ⟨fun h ↦ P.toUnivSetoid.trans (P.toUnivSetoid.symm (hinv x))
      (P.toUnivSetoid.trans h (hinv y)),
    fun h ↦ P.toUnivSetoid.trans (hinv x)
      (P.toUnivSetoid.trans h (P.toUnivSetoid.symm (hinv y)))⟩

private lemma blockPermOn_eq_one_of_mem_fiberSubgroup
    (P : Finpartition (Finset.univ : Finset (Fin k))) (d m : ℕ)
    (hPm : (PaperLib.Finpartition.toNatPartition P).parts.count d = m) {σ : Equiv.Perm (Fin k)}
    (hσ : σ ∈ TauCeti.fiberSubgroup (Quotient.mk P.toUnivSetoid)) :
    blockPermOn P d m hPm σ = 1 := by
  have hperm := perm_eq_self_of_mem_fiberSubgroup P hσ
  ext j; refine congrArg Fin.val ((blockSortOn P d m hPm).injective (Subtype.ext ?_))
  have hL := blockSortOn_blockPermOn_val P d m hPm σ j
  have hEq := blockSortOn_congr hperm d m
    (by rw [PaperLib.Finpartition.toNatPartition_perm, hPm]) hPm (blockPermOn P d m hPm σ j)
  rw [← hEq, hL]; ext x; rw [Finset.mem_map]; simp only [Equiv.coe_toEmbedding]
  have hBmem := (Finset.mem_filter.mp (blockSortOn P d m hPm j).2).1
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨σ⁻¹ x, ?_, by simp⟩⟩
  · subst hyx
    have hrel : P.toUnivSetoid y (σ y) := (Quotient.exact (TauCeti.mem_fiberSubgroup.mp hσ y)).symm
    rwa [Finpartition.toUnivSetoid_rel_iff_mem_part, P.part_eq_of_mem hBmem hy] at hrel
  · have hrel : P.toUnivSetoid (σ (σ⁻¹ x)) (σ⁻¹ x) :=
      Quotient.exact (TauCeti.mem_fiberSubgroup.mp hσ (σ⁻¹ x))
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
      Finpartition.toUnivSetoid_rel_iff_mem_part, P.part_eq_of_mem hBmem hx] at hrel
    exact hrel

private def permOfPartsEquiv {P Q : Finpartition (Finset.univ : Finset (Fin k))}
    (e : P.parts ≃ Q.parts) (f : ∀ A : P.parts, A.1 ≃ (e A).1) : Equiv.Perm (Fin k) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans <| P.equivSigmaParts.trans <|
    (Equiv.sigmaCongr e f).trans <| Q.equivSigmaParts.symm.trans
      (Equiv.subtypeUnivEquiv Finset.mem_univ)

private lemma permOfPartsEquiv_apply {P Q : Finpartition (Finset.univ : Finset (Fin k))}
    (e : P.parts ≃ Q.parts) (f : ∀ A : P.parts, A.1 ≃ (e A).1)
    (A : P.parts) (x : Fin k) (hx : x ∈ A.1) : permOfPartsEquiv e f x = (f A ⟨x, hx⟩).1 := by
  have hsig : P.equivSigmaParts ⟨x, Finset.mem_univ x⟩ = ⟨A, ⟨x, hx⟩⟩ :=
    Sigma.ext (Subtype.ext (P.part_eq_of_mem A.2 hx))
      ((Subtype.heq_iff_coe_eq (Finset.ext_iff.mp (P.part_eq_of_mem A.2 hx))).mpr rfl)
  change (Equiv.subtypeUnivEquiv Finset.mem_univ) (Q.equivSigmaParts.symm
    ((Equiv.sigmaCongr e f) (P.equivSigmaParts ⟨x, Finset.mem_univ x⟩))) = (f A ⟨x, hx⟩).1
  rw [hsig]; simp [Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight,
    Finpartition.equivSigmaParts]

private lemma image_permOfPartsEquiv {P Q : Finpartition (Finset.univ : Finset (Fin k))}
    (e : P.parts ≃ Q.parts) (f : ∀ A : P.parts, A.1 ≃ (e A).1) (A : P.parts) :
    A.1.map (permOfPartsEquiv e f).toEmbedding = (e A).1 := by
  ext y; rw [Finset.mem_map]; simp only [Equiv.coe_toEmbedding]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ permOfPartsEquiv_apply e f A x hx ▸ (f A ⟨x, hx⟩).2,
    fun hy ↦ ⟨((f A).symm ⟨y, hy⟩).1, ((f A).symm ⟨y, hy⟩).2, by
      rw [permOfPartsEquiv_apply e f A _ ((f A).symm ⟨y, hy⟩).2]; simp⟩⟩

end BlockSorting

section SimpleModuleDef

/-- The complex representation space $W_{\mathcal{U}_k}^{\vec{\lambda}}$ attached to
`f : IrrepIndex k`: functions from set partitions of `Fin k` of block-size shape `f.type` to
$\bigotimes_{i : \mathrm{Fin}\,k} S_{\mathbb{C}}^{f.\mathrm{shape}\,i}$. -/
@[expose] def SimpleModule (k : ℕ) (f : IrrepIndex k) : Type :=
  {P : Finpartition (Finset.univ : Finset (Fin k)) //
    PaperLib.Finpartition.toNatPartition P = f.type} →
    ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V

namespace SimpleModule

noncomputable instance instAddCommGroup (k : ℕ) (f : IrrepIndex k) :
    AddCommGroup (SimpleModule k f) :=
  inferInstanceAs (AddCommGroup
    ({P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type} →
      ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V))

noncomputable instance instModuleComplex (k : ℕ) (f : IrrepIndex k) :
    Module ℂ (SimpleModule k f) :=
  inferInstanceAs (Module ℂ
    ({P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type} →
      ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V))

/-- Canonical $\mathbb{C}$-linear equivalence identifying `SimpleModule k f` with the function
space from partitions of shape `f.type` to the tensor product of complex Specht modules. -/
noncomputable def equivPi (k : ℕ) (f : IrrepIndex k) :
    SimpleModule k f ≃ₗ[ℂ]
      ({P : Finpartition (Finset.univ : Finset (Fin k)) //
        PaperLib.Finpartition.toNatPartition P = f.type} →
        ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :=
  LinearEquiv.refl ℂ _

@[ext] theorem ext {k : ℕ} {f : IrrepIndex k} {v w : SimpleModule k f}
    (h : ∀ P, equivPi k f v P = equivPi k f w P) : v = w := funext h

/-- The basis-component vector supported at partition `P` with tensor value `x`. -/
noncomputable def single {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (x : ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) : SimpleModule k f :=
  (equivPi k f).symm (Pi.single P x)

@[grind =] theorem equivPi_single {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (x : ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :
    equivPi k f (single f P x) = Pi.single P x := by rfl

@[simp] theorem single_zero {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type}) :
    single f P 0 = 0 :=
  SimpleModule.ext fun _ ↦ by rw [equivPi_single, map_zero, Pi.single_zero, Pi.zero_apply]

@[simp] theorem single_add {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (x y : ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :
    single f P (x + y) = single f P x + single f P y := SimpleModule.ext fun _ ↦ by
  rw [equivPi_single, map_add, equivPi_single, equivPi_single, Pi.single_add, Pi.add_apply]

@[simp] theorem single_smul {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (c : ℂ) (x : ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :
    single f P (c • x) = c • single f P x := SimpleModule.ext fun _ ↦ by
  rw [equivPi_single, map_smul, equivPi_single, Pi.single_smul, Pi.smul_apply]

/-- Transport of a shape-`f.type` set partition along a permutation `τ : Equiv.Perm (Fin k)`. -/
noncomputable def permPart {k : ℕ} {f : IrrepIndex k}
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (τ : Equiv.Perm (Fin k)) :
    {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type} :=
  ⟨PaperLib.Finpartition.perm τ P.1, (PaperLib.Finpartition.toNatPartition_perm τ P.1).trans P.2⟩

@[simp] theorem coe_permPart {k : ℕ} {f : IrrepIndex k}
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (τ : Equiv.Perm (Fin k)) : (permPart P τ).1 = PaperLib.Finpartition.perm τ P.1 := by rfl

@[simp] theorem permPart_one {k : ℕ} {f : IrrepIndex k}
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type}) :
    permPart P 1 = P := Subtype.ext (PaperLib.Finpartition.perm_one P.1)

@[simp] theorem permPart_mul {k : ℕ} {f : IrrepIndex k}
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    permPart P (τ₁ * τ₂) = permPart (permPart P τ₂) τ₁ :=
  Subtype.ext (PaperLib.Finpartition.perm_mul τ₁ τ₂ P.1)

/-- Tensor-factor action of `π : ∀ i : Fin k, Equiv.Perm (Fin (f.size i))` on
`⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V`. -/
noncomputable def tensorAct {k : ℕ} (f : IrrepIndex k)
    (π : ∀ i : Fin k, Equiv.Perm (Fin (f.size i))) :
    Module.End ℂ (⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :=
  PiTensorProduct.mapMonoidHom fun i ↦ (TauCeti.spechtModuleℂ (f.shape i)).ρ (π i)

@[grind =] theorem tensorAct_eq_map {k : ℕ} (f : IrrepIndex k)
    (π : ∀ i : Fin k, Equiv.Perm (Fin (f.size i))) :
    tensorAct f π = PiTensorProduct.map fun i ↦ (TauCeti.spechtModuleℂ (f.shape i)).ρ (π i) := by
  rfl

@[simp] theorem tensorAct_one {k : ℕ} (f : IrrepIndex k) : tensorAct f 1 = 1 := by
  rw [tensorAct_eq_map]; simp only [Pi.one_apply, map_one]; exact PiTensorProduct.map_one

@[simp] theorem tensorAct_mul {k : ℕ} (f : IrrepIndex k)
    (π₁ π₂ : ∀ i : Fin k, Equiv.Perm (Fin (f.size i))) :
    tensorAct f (π₁ * π₂) = tensorAct f π₁ * tensorAct f π₂ := by
  have h : (fun i ↦ (TauCeti.spechtModuleℂ (f.shape i)).ρ ((π₁ * π₂) i)) =
      (fun i ↦ (TauCeti.spechtModuleℂ (f.shape i)).ρ (π₁ i)) *
        (fun i ↦ (TauCeti.spechtModuleℂ (f.shape i)).ρ (π₂ i)) :=
    funext fun i ↦ by simp [map_mul]
  change PiTensorProduct.mapMonoidHom _ =
    PiTensorProduct.mapMonoidHom _ * PiTensorProduct.mapMonoidHom _
  rw [h, map_mul]

/-- Canonical permutation of the `f.size i` blocks of size `i.1 + 1` in `P` induced by `τ`. -/
noncomputable def blockPermIrrep {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (τ : Equiv.Perm (Fin k)) (i : Fin k) : Equiv.Perm (Fin (f.size i)) :=
  blockPermOn P.1 (i.1 + 1) (f.size i) (by rw [P.2, f.count_type_parts_succ i]) τ

theorem blockPermIrrep_congr_size {k : ℕ} {f₁ f₂ : IrrepIndex k} (htype : f₁.type = f₂.type)
    (P₁ : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f₁.type})
    (P₂ : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f₂.type})
    (hP : P₁.1 = P₂.1) (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    blockPermIrrep f₂ P₂ τ i =
      (finCongr (congrFun (IrrepIndex.size_eq_of_type_eq htype) i)).permCongr
        (blockPermIrrep f₁ P₁ τ i) := by
  rcases P₁ with ⟨P₁, hP₁⟩; rcases P₂ with ⟨P₂, hP₂⟩; dsimp only at hP; subst hP
  exact blockPermOn_congr_size P₁ (congrFun (IrrepIndex.size_eq_of_type_eq htype) i) _ _ τ

private noncomputable def repFunAux {k : ℕ} (f : IrrepIndex k)
    (u : UniformBlockPerm (Fin k)) (τ : Equiv.Perm (Fin k)) :
    Module.End ℂ (SimpleModule k f) := by
  classical
  exact
    { toFun := fun v ↦ (equivPi k f).symm fun Q ↦
        if u.ker ≤ Q.1.toUnivSetoid then
          tensorAct f (blockPermIrrep f (permPart Q τ⁻¹) τ) (equivPi k f v (permPart Q τ⁻¹))
        else 0
      map_add' := fun _ _ ↦ SimpleModule.ext fun _ ↦ by
        simp only [map_add, LinearEquiv.apply_symm_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ SimpleModule.ext fun _ ↦ by
        simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply]
        split_ifs <;> simp }

private lemma repFunAux_apply {k : ℕ} (f : IrrepIndex k) (u : UniformBlockPerm (Fin k))
    (τ : Equiv.Perm (Fin k)) (v : SimpleModule k f)
    (Q : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type}) :
    let _ := Classical.dec (u.ker ≤ Q.1.toUnivSetoid)
    equivPi k f (repFunAux f u τ v) Q = if u.ker ≤ Q.1.toUnivSetoid then
      tensorAct f (blockPermIrrep f (permPart Q τ⁻¹) τ) (equivPi k f v (permPart Q τ⁻¹))
    else 0 := by
  classical
  change equivPi k f ((equivPi k f).symm _) Q = _
  rw [LinearEquiv.apply_symm_apply]

private lemma repFunAux_eq_of_eq {k : ℕ} (f : IrrepIndex k)
    {u : UniformBlockPerm (Fin k)} {τ₁ τ₂ : Equiv.Perm (Fin k)}
    (h₁ : u = symEmb (Fin k) τ₁ * idemSetoid u.coker)
    (h₂ : u = symEmb (Fin k) τ₂ * idemSetoid u.coker) :
    repFunAux f u τ₁ = repFunAux f u τ₂ := by
  classical
  ext v Q; rw [repFunAux_apply, repFunAux_apply]; split_ifs with hker
  · have hfib : τ₁⁻¹ * τ₂ ∈ TauCeti.fiberSubgroup (Quotient.mk u.coker) :=
      (QuotientGroup.eq).mp ((symEmb_mul_idemSetoid_eq_iff (τ₁ := τ₁) (τ₂ := τ₂)
        (s := u.coker)).mp (h₁.symm.trans h₂))
    have hker₁ := ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid h₁
    let P := permPart Q τ₁⁻¹
    have hleP : u.coker ≤ P.1.toUnivSetoid := fun x y hxy ↦ by
      change (PaperLib.Finpartition.perm τ₁⁻¹ Q.1).toUnivSetoid x y
      rw [Finpartition.toUnivSetoid_perm, inv_inv, Setoid.comap_rel]
      exact hker (by rw [hker₁, Setoid.comap_rel]; simpa [Equiv.Perm.inv_def] using hxy)
    have hfibP : τ₁⁻¹ * τ₂ ∈ TauCeti.fiberSubgroup (Quotient.mk P.1.toUnivSetoid) := by
      rw [TauCeti.mem_fiberSubgroup] at hfib ⊢
      exact fun x ↦ Quotient.sound (hleP (Quotient.exact (hfib x)))
    have hPinv : permPart P (τ₁⁻¹ * τ₂)⁻¹ = P :=
      Subtype.ext (perm_eq_self_of_mem_fiberSubgroup P.1 (Subgroup.inv_mem _ hfibP))
    have hQτ₂ : permPart Q τ₂⁻¹ = P := by
      rw [show τ₂⁻¹ = (τ₁⁻¹ * τ₂)⁻¹ * τ₁⁻¹ by simp [mul_inv_rev], permPart_mul, hPinv]
    have hbp : blockPermIrrep f P τ₂ = blockPermIrrep f P τ₁ := by
      funext i; dsimp only [blockPermIrrep]
      rw [show τ₂ = τ₁ * (τ₁⁻¹ * τ₂) by simp, blockPermOn_mul,
        blockPermOn_eq_one_of_mem_fiberSubgroup P.1 _ _ _ hfibP, mul_one]
      congr 1; exact perm_eq_self_of_mem_fiberSubgroup P.1 hfibP
    change tensorAct f (blockPermIrrep f P τ₁) (equivPi k f v P) =
      tensorAct f (blockPermIrrep f (permPart Q τ₂⁻¹) τ₂) (equivPi k f v (permPart Q τ₂⁻¹))
    rw [hQτ₂, hbp]
  · rfl

private lemma le_comap_perm_iff {X : Type*} {s t : Setoid X} (τ : Equiv.Perm X) :
    s.comap ⇑(τ⁻¹) ≤ t ↔ s ≤ t.comap ⇑τ :=
  ⟨fun h x y hxy ↦ h (by rw [Setoid.comap_rel]; simpa [Equiv.Perm.inv_def] using hxy),
    fun h x y hxy ↦ by
      rw [Setoid.comap_rel] at hxy; have h' := h hxy; rw [Setoid.comap_rel] at h'; simpa using h'⟩

/-- The monoid representation `UniformBlockPerm (Fin k) →* Module.End ℂ (SimpleModule k f)`. -/
noncomputable def rep (k : ℕ) (f : IrrepIndex k) :
    UniformBlockPerm (Fin k) →* Module.End ℂ (SimpleModule k f) where
  toFun u := repFunAux f u (Classical.choose (exists_symEmb_mul_idemSetoid u))
  map_one' := by
    classical
    have h1 : (1 : UniformBlockPerm (Fin k)) =
        symEmb (Fin k) 1 * idemSetoid (1 : UniformBlockPerm (Fin k)).coker := by simp
    rw [repFunAux_eq_of_eq f (Classical.choose_spec (exists_symEmb_mul_idemSetoid 1)) h1]
    ext v Q; rw [repFunAux_apply]
    have hbot : (1 : UniformBlockPerm (Fin k)).ker ≤ Q.1.toUnivSetoid := by
      rw [ker_one]; exact bot_le
    rw [ite_eq_left hbot, inv_one, permPart_one,
      show blockPermIrrep f Q 1 = 1 from funext fun i ↦ blockPermOn_one Q.1 (i.1 + 1) (f.size i) _,
      tensorAct_one, one_apply_eq_self, one_apply_eq_self]
  map_mul' u₁ u₂ := by
    classical
    obtain ⟨τ₁, hτ₁⟩ := exists_symEmb_mul_idemSetoid u₁
    obtain ⟨τ₂, hτ₂⟩ := exists_symEmb_mul_idemSetoid u₂
    have hmul_eq : u₁ * u₂ =
        symEmb (Fin k) (τ₁ * τ₂) * idemSetoid (u₁.coker.comap ⇑τ₂ ⊔ u₂.coker) := by
      conv_lhs => rw [hτ₁, hτ₂]
      rw [mul_assoc, ← mul_assoc (idemSetoid u₁.coker), idemSetoid_mul_symEmb,
        mul_assoc, idemSetoid_mul_idemSetoid, ← mul_assoc, ← map_mul]
    have hcok : (u₁ * u₂).coker = u₁.coker.comap ⇑τ₂ ⊔ u₂.coker := by
      rw [hmul_eq, coker_symEmb_mul_idemSetoid]
    have hmul : u₁ * u₂ = symEmb (Fin k) (τ₁ * τ₂) * idemSetoid (u₁ * u₂).coker := by rwa [hcok]
    rw [repFunAux_eq_of_eq f (Classical.choose_spec (exists_symEmb_mul_idemSetoid (u₁ * u₂))) hmul,
      repFunAux_eq_of_eq f (Classical.choose_spec (exists_symEmb_mul_idemSetoid u₁)) hτ₁,
      repFunAux_eq_of_eq f (Classical.choose_spec (exists_symEmb_mul_idemSetoid u₂)) hτ₂]
    ext v Q; change equivPi k f (repFunAux f (u₁ * u₂) (τ₁ * τ₂) v) Q =
      equivPi k f (repFunAux f u₁ τ₁ (repFunAux f u₂ τ₂ v)) Q
    rw [repFunAux_apply, repFunAux_apply]
    have hker₁ := ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hτ₁
    have hker₂ := ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hτ₂
    have hker₁₂ := (ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hmul).trans (by rw [hcok])
    have hcond : (u₁ * u₂).ker ≤ Q.1.toUnivSetoid ↔
        u₁.ker ≤ Q.1.toUnivSetoid ∧ u₂.ker ≤ (permPart Q τ₁⁻¹).1.toUnivSetoid := by
      have hP1 : (permPart Q τ₁⁻¹).1.toUnivSetoid = Q.1.toUnivSetoid.comap ⇑τ₁ := by
        change (PaperLib.Finpartition.perm τ₁⁻¹ Q.1).toUnivSetoid = _
        rw [Finpartition.toUnivSetoid_perm, inv_inv]
      rw [hker₁₂, le_comap_perm_iff, hker₁, le_comap_perm_iff, hker₂, hP1, le_comap_perm_iff,
        sup_le_iff]
      refine and_congr_left' ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
      · have h' := h (show (u₁.coker.comap ⇑τ₂) (τ₂⁻¹ x) (τ₂⁻¹ y) by
          simpa [Setoid.comap_rel] using hxy)
        simpa [Setoid.comap_rel, Equiv.Perm.mul_apply] using h'
      · rw [Setoid.comap_rel] at hxy ⊢; exact h hxy
    by_cases h12 : (u₁ * u₂).ker ≤ Q.1.toUnivSetoid
    · obtain ⟨h1, h2⟩ := hcond.mp h12
      rw [ite_eq_left h12, ite_eq_left h1, repFunAux_apply, ite_eq_left h2]
      have hP12 : permPart Q (τ₁ * τ₂)⁻¹ = permPart (permPart Q τ₁⁻¹) τ₂⁻¹ := by
        rw [mul_inv_rev, permPart_mul]
      have hbp : blockPermIrrep f (permPart Q (τ₁ * τ₂)⁻¹) (τ₁ * τ₂) =
          blockPermIrrep f (permPart Q τ₁⁻¹) τ₁ *
            blockPermIrrep f (permPart (permPart Q τ₁⁻¹) τ₂⁻¹) τ₂ := by
        funext i; dsimp only [blockPermIrrep]; rw [hP12, blockPermOn_mul]; congr 2
        exact (PaperLib.Finpartition.perm_mul τ₂ τ₂⁻¹
            (PaperLib.Finpartition.perm τ₁⁻¹ Q.1)).symm.trans
          (by rw [mul_inv_cancel, PaperLib.Finpartition.perm_one]; rfl)
      rw [hbp, tensorAct_mul, mul_apply_eq_comp, hP12]
    · rw [ite_eq_right h12]
      by_cases h1 : u₁.ker ≤ Q.1.toUnivSetoid
      · rw [ite_eq_left h1, repFunAux_apply,
          ite_eq_right (fun h2 ↦ h12 (hcond.mpr ⟨h1, h2⟩)), map_zero]
      · rw [ite_eq_right h1]

private lemma rep_eq_of_eq {k : ℕ} {f : IrrepIndex k} {u : UniformBlockPerm (Fin k)}
    {τ : Equiv.Perm (Fin k)} (hτ : u = symEmb (Fin k) τ * idemSetoid u.coker) :
    rep k f u = repFunAux f u τ :=
  repFunAux_eq_of_eq f (Classical.choose_spec (exists_symEmb_mul_idemSetoid u)) hτ

/-- Action formula for `SimpleModule.rep` on any `u = symEmb (Fin k) τ * idemSetoid u.coker`. -/
theorem rep_apply_of_eq {k : ℕ} (f : IrrepIndex k) {u : UniformBlockPerm (Fin k)}
    {τ : Equiv.Perm (Fin k)} (hτ : u = symEmb (Fin k) τ * idemSetoid u.coker)
    (v : SimpleModule k f)
    (Q : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type}) :
    let _ := Classical.dec (u.ker ≤ Q.1.toUnivSetoid)
    equivPi k f (rep k f u v) Q = if u.ker ≤ Q.1.toUnivSetoid then
      tensorAct f (blockPermIrrep f (permPart Q τ⁻¹) τ) (equivPi k f v (permPart Q τ⁻¹))
    else 0 := by rw [rep_eq_of_eq hτ]; exact repFunAux_apply f u τ v Q

noncomputable instance instModuleMonoidAlgebra (k : ℕ) (f : IrrepIndex k) :
    Module (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) (SimpleModule k f) :=
  Module.compHom (SimpleModule k f) (Representation.asAlgebraHom (rep k f)).toRingHom

instance instIsScalarTower (k : ℕ) (f : IrrepIndex k) :
    IsScalarTower ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) (SimpleModule k f) :=
  IsScalarTower.of_algebraMap_smul fun r v ↦ by
    change Representation.asAlgebraHom (rep k f)
      (algebraMap ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) r) v = r • v
    rw [AlgHom.commutes]; rfl

@[simp] theorem smul_single_one_eq_rep {k : ℕ} {f : IrrepIndex k}
    (u : UniformBlockPerm (Fin k)) (v : SimpleModule k f) :
    (MonoidAlgebra.single u (1 : ℂ)) • v = rep k f u v := by
  change Representation.asAlgebraHom (rep k f) (MonoidAlgebra.single u 1) v = rep k f u v
  rw [Representation.asAlgebraHom_single_one]

/-- Action of a permutation generator `symEmb (Fin k) τ` on a component vector `single f P x`. -/
theorem smul_symEmb_single {k : ℕ} (f : IrrepIndex k) (τ : Equiv.Perm (Fin k))
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (x : ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :
    (MonoidAlgebra.single (symEmb (Fin k) τ) (1 : ℂ)) • single f P x =
      single f (permPart P τ) (tensorAct f (blockPermIrrep f P τ) x) := by
  classical
  have hτ : symEmb (Fin k) τ = symEmb (Fin k) τ * idemSetoid (symEmb (Fin k) τ).coker := by
    rw [coker_symEmb, idemSetoid_bot, mul_one]
  rw [smul_single_one_eq_rep, rep_eq_of_eq hτ]; ext Q
  rw [repFunAux_apply, ker_symEmb, ite_eq_left bot_le]
  by_cases hQ : Q = permPart P τ
  · subst hQ; rw [← permPart_mul, inv_mul_cancel, permPart_one, equivPi_single, equivPi_single,
      Pi.single_eq_same, Pi.single_eq_same]
  · have hP : permPart Q τ⁻¹ ≠ P := fun h ↦ hQ (by
      rw [← h, ← permPart_mul, mul_inv_cancel, permPart_one])
    rw [equivPi_single, equivPi_single, Pi.single_eq_of_ne hP, map_zero, Pi.single_eq_of_ne hQ]

/-- Projection action of `idemSetoid P.1.toUnivSetoid` on `SimpleModule k f`. -/
theorem smul_idemSetoid_eq_single {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (v : SimpleModule k f) :
    (MonoidAlgebra.single (idemSetoid P.1.toUnivSetoid) (1 : ℂ)) • v =
      single f P (equivPi k f v P) := by
  classical
  have h1 : idemSetoid P.1.toUnivSetoid =
      symEmb (Fin k) 1 * idemSetoid (idemSetoid P.1.toUnivSetoid).coker := by
    rw [map_one, one_mul, coker_idemSetoid]
  rw [smul_single_one_eq_rep, rep_eq_of_eq h1]; ext Q
  rw [repFunAux_apply, ker_idemSetoid, inv_one, permPart_one]
  by_cases hQ : Q = P
  · subst hQ; rw [ite_eq_left le_rfl, equivPi_single, Pi.single_eq_same,
      show blockPermIrrep f Q 1 = 1 from funext fun i ↦ blockPermOn_one Q.1 (i.1 + 1) (f.size i) _,
      tensorAct_one, one_apply_eq_self]
  · have hnot : ¬ (P.1.toUnivSetoid ≤ Q.1.toUnivSetoid) := fun hle ↦ hQ <| by
      have hp : #P.1.parts = f.type.parts.card := by
        rw [← PaperLib.Finpartition.card_parts_toNatPartition P.1, P.2]
      have hq : #Q.1.parts = f.type.parts.card := by
        rw [← PaperLib.Finpartition.card_parts_toNatPartition Q.1, Q.2]
      exact (Subtype.ext (Finpartition.eq_of_le_of_card_parts_le
        (Finpartition.toUnivSetoid_le_toUnivSetoid_iff.mp hle) (by omega))).symm
    rw [ite_eq_right hnot, equivPi_single, Pi.single_eq_of_ne hQ]

/-- Annihilation of `SimpleModule k f` by `idemSetoid s` when `s` refines no partition in the
orbit of `f.type`. -/
theorem smul_idemSetoid_eq_zero_of_not_le {k : ℕ} (f : IrrepIndex k) (s : Setoid (Fin k))
    (hs : ∀ Q : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type}, ¬ (s ≤ Q.1.toUnivSetoid))
    (v : SimpleModule k f) :
    (MonoidAlgebra.single (idemSetoid s) (1 : ℂ)) • v = 0 := by
  classical
  have h1 : idemSetoid s = symEmb (Fin k) 1 * idemSetoid (idemSetoid s).coker := by
    rw [map_one, one_mul, coker_idemSetoid]
  rw [smul_single_one_eq_rep, rep_eq_of_eq h1]; ext Q
  rw [repFunAux_apply, ker_idemSetoid, ite_eq_right (hs Q), map_zero, Pi.zero_apply]

/-- Surjectivity of the `P`-stabilizer onto `∀ i : Fin k, Equiv.Perm (Fin (f.size i))`. -/
theorem exists_perm_eq_and_blockPerm {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    (π : ∀ i : Fin k, Equiv.Perm (Fin (f.size i))) :
    ∃ σ : Equiv.Perm (Fin k), PaperLib.Finpartition.perm σ P.1 = P.1 ∧
      ∀ i : Fin k, blockPermIrrep f P σ i = π i := by
  let bSort (i : Fin k) :=
    blockSortOn P.1 (i.1 + 1) (f.size i) (by rw [P.2, f.count_type_parts_succ i])
  have hsymm_heq : ∀ {i' i : Fin k} (hi : i' = i)
      (B' : {B : Finset (Fin k) // B ∈ blocksOfCard P.1 (i'.1 + 1)}) (j : Fin (f.size i)),
      B'.1 = (bSort i j).1 → HEq ((bSort i').symm B') j := by
    rintro i' i rfl B' j hB; exact heq_of_eq ((bSort i').symm_apply_eq.mpr (Subtype.ext hB))
  let partsEquivSigma : P.1.parts ≃ Σ i : Fin k, Fin (f.size i) :=
    { toFun := fun B ↦
        have hpos : 1 ≤ #B.1 ∧ #B.1 ≤ k :=
          ⟨(P.1.nonempty_of_mem_parts B.2).card_pos, by simpa using Finset.card_le_univ B.1⟩
        let i : Fin k := ⟨#B.1 - 1, by omega⟩
        ⟨i, (bSort i).symm ⟨B.1, Finset.mem_filter.mpr ⟨B.2, by dsimp only [i]; omega⟩⟩⟩
      invFun := fun ⟨i, j⟩ ↦ ⟨(bSort i j).1, (Finset.mem_filter.mp (bSort i j).2).1⟩
      left_inv := fun B ↦ Subtype.ext (by dsimp only; rw [Equiv.apply_symm_apply])
      right_inv := fun ⟨i, j⟩ ↦ by
        have hcard : #(bSort i j).1 = i.1 + 1 := (Finset.mem_filter.mp (bSort i j).2).2
        have hle : #(bSort i j).1 ≤ k :=
          (Finset.card_le_univ (bSort i j).1).trans_eq (Finset.card_fin k)
        have hpos := (P.1.nonempty_of_mem_parts (Finset.mem_filter.mp (bSort i j).2).1).card_pos
        exact Sigma.ext (Fin.ext (by dsimp only; omega))
          (hsymm_heq (Fin.ext (by dsimp only; omega)) _ j rfl) }
  let eParts := partsEquivSigma.trans ((Equiv.sigmaCongrRight π).trans partsEquivSigma.symm)
  have hcard : ∀ B : P.1.parts, #(eParts B).1 = #B.1 := fun B ↦ by
    dsimp only [eParts, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
    have h1 := (Finset.mem_filter.mp (bSort (partsEquivSigma B).1 (π _ (partsEquivSigma B).2)).2).2
    have h2 : (partsEquivSigma B).1.1 + 1 = #B.1 := by
      have hp := (P.1.nonempty_of_mem_parts B.2).card_pos; change (#B.1 - 1) + 1 = #B.1; omega
    exact h1.trans h2
  let σ := permOfPartsEquiv eParts fun B ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (hcard B).symm)
  have hperm : PaperLib.Finpartition.perm σ P.1 = P.1 := by
    apply Finpartition.ext; ext B; rw [PaperLib.Finpartition.parts_perm, Finset.mem_map]
    refine ⟨fun ⟨A, hA, hAB⟩ ↦ ?_,
      fun hB ↦ ⟨(eParts.symm ⟨B, hB⟩).1, (eParts.symm ⟨B, hB⟩).2, ?_⟩⟩
    · have hAB' : A.map σ.toEmbedding = B := hAB
      rw [← hAB', image_permOfPartsEquiv eParts _ ⟨A, hA⟩]
      exact (eParts ⟨A, hA⟩).2
    · exact (image_permOfPartsEquiv eParts _ (eParts.symm ⟨B, hB⟩)).trans
        (congrArg Subtype.val (eParts.apply_symm_apply ⟨B, hB⟩))
  refine ⟨σ, hperm, fun i ↦ ?_⟩; ext j
  refine congrArg Fin.val ((bSort i).injective (Subtype.ext ?_))
  have hval := blockSortOn_blockPermOn_val P.1 (i.1 + 1) (f.size i)
    (by rw [P.2, f.count_type_parts_succ i]) σ j
  have hEq := blockSortOn_congr hperm (i.1 + 1) (f.size i)
    (by rw [PaperLib.Finpartition.toNatPartition_perm, P.2, f.count_type_parts_succ i])
    (by rw [P.2, f.count_type_parts_succ i]) (blockPermIrrep f P σ i j)
  dsimp only [blockPermIrrep] at hEq ⊢; rw [← hEq, hval]
  let B : P.1.parts := ⟨(bSort i j).1, (Finset.mem_filter.mp (bSort i j).2).1⟩
  have hB : partsEquivSigma B = ⟨i, j⟩ := partsEquivSigma.apply_symm_apply ⟨i, j⟩
  rw [image_permOfPartsEquiv eParts _ B]
  change (partsEquivSigma.symm (Equiv.sigmaCongrRight π (partsEquivSigma B))).1 = _
  rw [hB]; rfl

end SimpleModule
end SimpleModuleDef
end Semigroup.UniformBlockPerm
