module

public import PaperLib.GroupTheory.Semigroup.PartitionMonoid

import PaperLib.GroupTheory.Semigroup.PartitionIdempotent
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Uniform Block Permutation Monoid $\mathcal{U}_X$

Formalizes uniform partition diagrams (`Semigroup.PartitionDiagram.IsUniform`) and the uniform
block permutation monoid $\mathcal{U}_X$ (`Semigroup.UniformBlockPerm X` and
`Semigroup.uniformBlockPermSubmonoid X`) on an arbitrary type `X : Type u`, its regular
$*$-semigroup and inverse semigroup structure, the symmetric group embedding
`UniformBlockPerm.symEmb`, idempotent projections `UniformBlockPerm.idemSetoid` indexed by
`Setoid X`, Properties (1)–(4) (idempotent multiplication, symmetric group conjugation,
canonical factorization, and uniqueness of the cokernel factor), Green's relations ($\mathcal{R}$,
$\mathcal{L}$, $\mathcal{H}$, $\mathcal{D}$, and $\mathcal{J}$), and `[Nontrivial]` witnesses on
`Fin 3`.

## Main declarations

- `Semigroup.PartitionDiagram.IsUniform`, `isUniform_def`, `isUniform_iff`, `isUniform_one`,
  `IsUniform.star`, `IsUniform.mul`, `isUniform_iff_quotient`, `isUniform_iff_natCard_eq`,
  `isUniform_iff_card_eq`, `dom_eq_univ_of_isUniform`, `codom_eq_univ_of_isUniform`,
  `rank_eq_natCard_quotient_ker_of_isUniform`.
- `Semigroup.uniformBlockPermSubmonoid`, `Semigroup.UniformBlockPerm`, `toDiagram_injective`,
  `Rel`, `ext_rel_iff`, `instInverseSemigroup`, `toDiagramHom`, `submonoidMulEquiv`.
- `Semigroup.UniformBlockPerm.symEmb`, `symEmb_rel_inl_inr`, `symEmb_injective`, `symEmb_star`,
  `isUnit_iff_mem_range_symEmb`, `unitsMulEquivPerm`.
- `Semigroup.UniformBlockPerm.ker`, `coker`, `idemSetoid`, `isIdempotentElem_iff_exists_idemSetoid`,
  `idemSetoid_mul_idemSetoid`, `symEmb_mul_idemSetoid_mul_symEmb_inv`, `idemSetoid_mul_symEmb`,
  `symEmb_mul_idemSetoid`, `exists_symEmb_mul_idemSetoid`, `exists_idemSetoid_mul_symEmb`,
  `coker_eq_of_symEmb_mul_idemSetoid_eq`.
- `Semigroup.UniformBlockPerm.greenR_iff`, `greenL_iff`, `greenH_iff`, `greenD_iff_greenJ`,
  `greenJ_iff_exists_symEmb`, `greenJ_iff_exists_perm_coker`, `greenJ_iff_exists_perm_ker`,
  `greenJ_iff_idemSetoid_eq`.
- `Semigroup.UniformBlockPerm.nontrivial_fin3`, `exists_not_comm_fin3`, `exists_not_isUnit_fin3`,
  `exists_not_greenJ_fin3`, `exists_greenJ_ne_fin3`.
-/

@[expose] public section

open scoped Finset

universe u

namespace Semigroup

/-! ### 1. Uniform Partition Diagrams -/

namespace PartitionDiagram

section Uniform

variable {X : Type u}

/-- A partition diagram `a : PartitionDiagram X` is *uniform* if every block has equipotent upper
and lower traces: for every `u : X ⊕ X`, `{x // a.Rel (Sum.inl x) u}` and
`{y // a.Rel (Sum.inr y) u}` are in bijection. -/
def IsUniform (a : PartitionDiagram X) : Prop :=
  ∀ u : X ⊕ X, Nonempty ({x : X // a.Rel (Sum.inl x) u} ≃ {y : X // a.Rel (Sum.inr y) u})

/-- Definitional unfolding of `PartitionDiagram.IsUniform`. -/
lemma isUniform_def (a : PartitionDiagram X) :
    a.IsUniform =
      ∀ u : X ⊕ X, Nonempty ({x : X // a.Rel (Sum.inl x) u} ≃ {y : X // a.Rel (Sum.inr y) u}) :=
  rfl

/-- Simp characterization of `PartitionDiagram.IsUniform`. -/
@[grind =] theorem isUniform_iff {a : PartitionDiagram X} :
    a.IsUniform ↔
      ∀ u : X ⊕ X, Nonempty ({x : X // a.Rel (Sum.inl x) u} ≃ {y : X // a.Rel (Sum.inr y) u}) :=
  Iff.rfl

private def relClassEquivQuotFiber (a : PartitionDiagram X) (u : X ⊕ X) (s : X → X ⊕ X) :
    {z : X // a.Rel (s z) u} ≃ {z : X // Quotient.mk a.toSetoid (s z) = Quotient.mk a.toSetoid u} :=
  Equiv.subtypeEquivRight fun _ ↦ Quotient.eq.symm

/-- Quotient-block characterization of `PartitionDiagram.IsUniform`. -/
theorem isUniform_iff_quotient {a : PartitionDiagram X} :
    a.IsUniform ↔
      ∀ q : Quotient a.toSetoid,
        Nonempty ({x : X // Quotient.mk a.toSetoid (Sum.inl x) = q} ≃
          {y : X // Quotient.mk a.toSetoid (Sum.inr y) = q}) := by
  refine ⟨fun ha q ↦ ?_, fun hq u ↦ ?_⟩
  · induction q using Quotient.inductionOn with | _ u =>
    obtain ⟨e⟩ := ha u
    exact ⟨(relClassEquivQuotFiber a u Sum.inl).symm.trans
      (e.trans (relClassEquivQuotFiber a u Sum.inr))⟩
  · obtain ⟨e⟩ := hq (Quotient.mk a.toSetoid u)
    exact ⟨(relClassEquivQuotFiber a u Sum.inl).trans
      (e.trans (relClassEquivQuotFiber a u Sum.inr).symm)⟩

/-- Finite-type cardinality characterization of `PartitionDiagram.IsUniform` via `Nat.card`. -/
theorem isUniform_iff_natCard_eq [Finite X] {a : PartitionDiagram X} :
    a.IsUniform ↔
      ∀ u : X ⊕ X, Nat.card {x : X // a.Rel (Sum.inl x) u} =
        Nat.card {y : X // a.Rel (Sum.inr y) u} :=
  forall_congr' fun _ ↦ Finite.card_eq.symm

/-- `Fintype` filter-cardinality characterization of `PartitionDiagram.IsUniform`. -/
theorem isUniform_iff_card_eq [Fintype X] (a : PartitionDiagram X) [DecidableRel a.Rel] :
    a.IsUniform ↔ ∀ u : X ⊕ X, #{x | a.Rel (Sum.inl x) u} = #{y | a.Rel (Sum.inr y) u} := by
  simp only [isUniform_iff, ← Fintype.card_subtype, Fintype.card_eq]

/-- The identity partition diagram `(1 : PartitionDiagram X)` is uniform. -/
theorem isUniform_one (X : Type u) : (1 : PartitionDiagram X).IsUniform := fun _ ↦
  ⟨⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Adjoint involution `star` preserves `PartitionDiagram.IsUniform`. -/
theorem IsUniform.star {a : PartitionDiagram X} (ha : a.IsUniform) : (star a).IsUniform :=
  fun u ↦ let ⟨e⟩ := ha u.swap
    ⟨⟨fun ⟨x, hx⟩ ↦ ⟨(e.symm ⟨x, hx⟩).1, (e.symm ⟨x, hx⟩).2⟩,
      fun ⟨y, hy⟩ ↦ ⟨(e ⟨y, hy⟩).1, (e ⟨y, hy⟩).2⟩,
      fun ⟨x, hx⟩ ↦ Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)),
      fun ⟨y, hy⟩ ↦ Subtype.ext (congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩))⟩⟩

/-- `IsUniform` equivalence for `star a`. -/
@[simp] theorem isUniform_star_iff {a : PartitionDiagram X} : (star a).IsUniform ↔ a.IsUniform :=
  ⟨fun h ↦ star_star a ▸ h.star, IsUniform.star⟩

private def prodFiberSigmaEquiv {a : PartitionDiagram X} {P : Setoid (Fin 3 × X)}
    (f : Quotient a.toSetoid → Quotient P) (i : Fin 3) (s : X → X ⊕ X)
    (hf : ∀ x : X, f (Quotient.mk a.toSetoid (s x)) = Quotient.mk P (i, x))
    (q : Quotient P) :
    {x : X // Quotient.mk P (i, x) = q} ≃
      Σ c : {c : Quotient a.toSetoid // f c = q},
        {x : X // Quotient.mk a.toSetoid (s x) = c.1} where
  toFun p := ⟨⟨Quotient.mk a.toSetoid (s p.1), (hf p.1).trans p.2⟩, ⟨p.1, rfl⟩⟩
  invFun p := ⟨p.2.1, (hf p.2.1).symm.trans ((congrArg f p.2.2).trans p.1.2)⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, ⟨x, hx⟩⟩
    exact Sigma.ext (Subtype.ext hx)
      ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hx]).mpr rfl)

/-- Diagram multiplication preserves `PartitionDiagram.IsUniform` for any `X : Type u`. -/
theorem IsUniform.mul {a b : PartitionDiagram X} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a * b).IsUniform := by
  let P := prodGraphSetoid a b
  let fa : Quotient a.toSetoid → Quotient P :=
    Quotient.lift (fun w ↦ Quotient.mk P (Sum.elim (0, ·) (1, ·) w)) fun _ _ h ↦
      Quotient.sound ((le_prodUpper a b) h)
  let fb : Quotient b.toSetoid → Quotient P :=
    Quotient.lift (fun w ↦ Quotient.mk P (Sum.elim (1, ·) (2, ·) w)) fun _ _ h ↦
      Quotient.sound ((le_prodLower a b) h)
  have hqa := isUniform_iff_quotient.mp ha
  have hqb := isUniform_iff_quotient.mp hb
  intro u
  let q : Quotient P := Quotient.mk P (Sum.elim (0, ·) (2, ·) u)
  have e01 : {x : X // Quotient.mk P (0, x) = q} ≃ {y : X // Quotient.mk P (1, y) = q} :=
    (prodFiberSigmaEquiv fa 0 Sum.inl (fun _ ↦ rfl) q).trans
      ((Equiv.sigmaCongrRight fun (c : {c : Quotient a.toSetoid // fa c = q}) ↦
        Classical.choice (hqa c.1)).trans
        (prodFiberSigmaEquiv fa 1 Sum.inr (fun _ ↦ rfl) q).symm)
  have e12 : {y : X // Quotient.mk P (1, y) = q} ≃ {z : X // Quotient.mk P (2, z) = q} :=
    (prodFiberSigmaEquiv fb 1 Sum.inl (fun _ ↦ rfl) q).trans
      ((Equiv.sigmaCongrRight fun (c : {c : Quotient b.toSetoid // fb c = q}) ↦
        Classical.choice (hqb c.1)).trans
        (prodFiberSigmaEquiv fb 2 Sum.inr (fun _ ↦ rfl) q).symm)
  have e0 : {x : X // (a * b).Rel (Sum.inl x) u} ≃ {x : X // Quotient.mk P (0, x) = q} :=
    Equiv.subtypeEquivRight fun x ↦ by rw [mul_rel_iff]; exact Quotient.eq.symm
  have e2 : {z : X // (a * b).Rel (Sum.inr z) u} ≃ {z : X // Quotient.mk P (2, z) = q} :=
    Equiv.subtypeEquivRight fun z ↦ by rw [mul_rel_iff]; exact Quotient.eq.symm
  exact ⟨e0.trans ((e01.trans e12).trans e2.symm)⟩

/-- Every uniform partition diagram has full domain `Set.univ`. -/
theorem dom_eq_univ_of_isUniform {a : PartitionDiagram X} (ha : a.IsUniform) :
    a.dom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦
    let ⟨e⟩ := ha (Sum.inl x)
    let ⟨y, hy⟩ := e ⟨x, a.rel_refl (Sum.inl x)⟩
    mem_dom_iff.mpr ⟨y, a.rel_symm hy⟩

/-- Every uniform partition diagram has full codomain `Set.univ`. -/
theorem codom_eq_univ_of_isUniform {a : PartitionDiagram X} (ha : a.IsUniform) :
    a.codom = Set.univ := by rw [← dom_star]; exact dom_eq_univ_of_isUniform ha.star

/-- The rank of a uniform partition diagram equals `Nat.card (Quotient a.ker)`. -/
theorem rank_eq_natCard_quotient_ker_of_isUniform {a : PartitionDiagram X} (ha : a.IsUniform) :
    a.rank = Nat.card (Quotient a.ker) := by
  rw [rank_eq_natCard_dom_quotKer]
  have hdom : a.dom = Set.univ := dom_eq_univ_of_isUniform ha
  exact Nat.card_congr
    { toFun := Quotient.lift (fun x ↦ Quotient.mk a.ker x.1) fun _ _ h ↦ Quotient.sound h
      invFun := Quotient.lift (fun x ↦ Quotient.mk _ ⟨x, hdom.symm ▸ Set.mem_univ x⟩)
        fun _ _ h ↦ Quotient.sound h
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind fun _ ↦ rfl }

end Uniform

end PartitionDiagram

/-! ### 2. The Uniform Block Permutation Monoid $\mathcal{U}_X$ -/

/-- The submonoid of uniform partition diagrams inside `PartitionDiagram X`. -/
def uniformBlockPermSubmonoid (X : Type u) : Submonoid (PartitionDiagram X) where
  carrier := {a : PartitionDiagram X | a.IsUniform}
  one_mem' := PartitionDiagram.isUniform_one X
  mul_mem' ha hb := ha.mul hb

/-- Definitional unfolding of `Semigroup.uniformBlockPermSubmonoid`. -/
lemma uniformBlockPermSubmonoid_def (X : Type u) :
    uniformBlockPermSubmonoid X =
      { carrier := {a : PartitionDiagram X | a.IsUniform}
        one_mem' := PartitionDiagram.isUniform_one X
        mul_mem' := fun ha hb ↦ ha.mul hb } := rfl

/-- Membership characterization for `Semigroup.uniformBlockPermSubmonoid X`. -/
@[simp, grind =] theorem mem_uniformBlockPermSubmonoid_iff {X : Type u}
    {a : PartitionDiagram X} : a ∈ uniformBlockPermSubmonoid X ↔ a.IsUniform := Iff.rfl

/-- A uniform block permutation on `X`: a partition diagram `toDiagram : PartitionDiagram X`
whose blocks have equipotent upper and lower parts (`toDiagram.IsUniform`). -/
@[ext]
structure UniformBlockPerm (X : Type u) where
  /-- The underlying partition diagram in `PartitionDiagram X`. -/
  toDiagram : PartitionDiagram X
  /-- Proof that `toDiagram` is uniform. -/
  isUniform' : toDiagram.IsUniform

namespace UniformBlockPerm

section Basic

variable {X : Type u}

/-- The extractor `UniformBlockPerm.toDiagram` is injective. -/
theorem toDiagram_injective : Function.Injective (toDiagram (X := X)) :=
  fun _ _ h ↦ UniformBlockPerm.ext h

/-- Coercion from `UniformBlockPerm X` to `PartitionDiagram X`. -/
instance instCoeOut : CoeOut (UniformBlockPerm X) (PartitionDiagram X) := ⟨toDiagram⟩

/-- The underlying equivalence relation on `X ⊕ X` of a uniform block permutation. -/
def Rel (a : UniformBlockPerm X) (u v : X ⊕ X) : Prop := a.toDiagram.Rel u v

/-- Definitional unfolding of `UniformBlockPerm.Rel`. -/
lemma rel_def (a : UniformBlockPerm X) (u v : X ⊕ X) : a.Rel u v = a.toDiagram.Rel u v := rfl

@[refl] theorem rel_refl (a : UniformBlockPerm X) (u : X ⊕ X) : a.Rel u u := a.toDiagram.rel_refl u

@[symm] theorem rel_symm {a : UniformBlockPerm X} {u v : X ⊕ X} (h : a.Rel u v) : a.Rel v u :=
  a.toDiagram.rel_symm h

theorem rel_trans {a : UniformBlockPerm X} {u v w : X ⊕ X} (h₁ : a.Rel u v) (h₂ : a.Rel v w) :
    a.Rel u w := a.toDiagram.rel_trans h₁ h₂

/-- Relational extensionality for `UniformBlockPerm X`. -/
theorem ext_rel_iff {a b : UniformBlockPerm X} : a = b ↔ ∀ u v, a.Rel u v ↔ b.Rel u v :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, fun h ↦ UniformBlockPerm.ext (PartitionDiagram.ext_rel_iff.mpr h)⟩

private lemma ext_rel_three {a b : UniformBlockPerm X}
    (hll : ∀ x y, a.Rel (Sum.inl x) (Sum.inl y) ↔ b.Rel (Sum.inl x) (Sum.inl y))
    (hlr : ∀ x y, a.Rel (Sum.inl x) (Sum.inr y) ↔ b.Rel (Sum.inl x) (Sum.inr y))
    (hrr : ∀ x y, a.Rel (Sum.inr x) (Sum.inr y) ↔ b.Rel (Sum.inr x) (Sum.inr y)) : a = b :=
  ext_rel_iff.mpr fun u v ↦ by
    rcases u with x | x <;> rcases v with y | y
    · exact hll x y
    · exact hlr x y
    · exact ⟨fun h ↦ b.rel_symm ((hlr y x).mp (a.rel_symm h)),
        fun h ↦ a.rel_symm ((hlr y x).mpr (b.rel_symm h))⟩
    · exact hrr x y

/-- `UniformBlockPerm X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (UniformBlockPerm X) :=
  Finite.of_injective toDiagram toDiagram_injective

/-- `Fintype` instance on `UniformBlockPerm X` whenever `X` is a `Fintype`. -/
noncomputable instance instFintype [Fintype X] : Fintype (UniformBlockPerm X) :=
  Fintype.ofFinite _

/-- Classical decidable equality on `UniformBlockPerm X`. -/
noncomputable instance instDecidableEq : DecidableEq (UniformBlockPerm X) := Classical.decEq _

/-- Identity element `1 : UniformBlockPerm X`. -/
instance instOne : One (UniformBlockPerm X) where one := ⟨1, PartitionDiagram.isUniform_one X⟩

@[simp, grind =] theorem toDiagram_one : (1 : UniformBlockPerm X).toDiagram = 1 := rfl

@[simp, grind =] theorem one_rel_iff {u v : X ⊕ X} :
    (1 : UniformBlockPerm X).Rel u v ↔ Sum.elim id id u = Sum.elim id id v :=
  PartitionDiagram.one_rel_iff

/-- Diagram multiplication on `UniformBlockPerm X`. -/
instance instMul : Mul (UniformBlockPerm X) where
  mul a b := ⟨a.toDiagram * b.toDiagram, a.isUniform'.mul b.isUniform'⟩

@[simp, grind =] theorem toDiagram_mul (a b : UniformBlockPerm X) :
    (a * b).toDiagram = a.toDiagram * b.toDiagram := rfl

theorem mul_rel_iff {a b : UniformBlockPerm X} {u v : X ⊕ X} :
    (a * b).Rel u v ↔
      PartitionDiagram.prodGraphSetoid a.toDiagram b.toDiagram
        (Sum.elim (0, ·) (2, ·) u) (Sum.elim (0, ·) (2, ·) v) :=
  PartitionDiagram.mul_rel_iff

/-- Adjoint involution `star` on `UniformBlockPerm X`. -/
instance instStar : Star (UniformBlockPerm X) where
  star a := ⟨star a.toDiagram, a.isUniform'.star⟩

@[simp, grind =] theorem toDiagram_star (a : UniformBlockPerm X) :
    (star a).toDiagram = star a.toDiagram := rfl

@[simp, grind =] theorem star_rel_iff {a : UniformBlockPerm X} {u v : X ⊕ X} :
    (star a).Rel u v ↔ a.Rel u.swap v.swap := PartitionDiagram.star_rel_iff

/-- Monoid structure on `UniformBlockPerm X`. -/
instance instMonoid : Monoid (UniformBlockPerm X) where
  mul_assoc a b c := toDiagram_injective (mul_assoc a.toDiagram b.toDiagram c.toDiagram)
  one_mul a := toDiagram_injective (one_mul a.toDiagram)
  mul_one a := toDiagram_injective (mul_one a.toDiagram)

/-- Involutivity of `star` on `UniformBlockPerm X`. -/
instance instInvolutiveStar : InvolutiveStar (UniformBlockPerm X) where
  star_involutive a := toDiagram_injective (star_star a.toDiagram)

/-- Anti-multiplicativity of `star` on `UniformBlockPerm X`. -/
instance instStarMul : StarMul (UniformBlockPerm X) where
  star_mul a b := toDiagram_injective (star_mul a.toDiagram b.toDiagram)

private lemma mul_rel_of_rel_iff_ker {a b : UniformBlockPerm X}
    (ha : ∀ u v : X ⊕ X, a.Rel u v ↔ a.toDiagram.ker (Sum.elim id id u) (Sum.elim id id v))
    (hb : ∀ u v : X ⊕ X, b.Rel u v ↔ b.toDiagram.ker (Sum.elim id id u) (Sum.elim id id v))
    (u v : X ⊕ X) :
    (a * b).Rel u v ↔
      (a.toDiagram.ker ⊔ b.toDiagram.ker) (Sum.elim id id u) (Sum.elim id id v) := by
  let P := PartitionDiagram.prodGraphSetoid a.toDiagram b.toDiagram
  let S := a.toDiagram.ker ⊔ b.toDiagram.ker
  have hL : a.toDiagram.ker ≤ S := le_sup_left
  have hR : b.toDiagram.ker ≤ S := le_sup_right
  have hle : P ≤ S.comap Prod.snd := by
    dsimp only [P]
    rw [PartitionDiagram.prodGraphSetoid_def]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (x₁ | x₁) (x₂ | x₂) h <;> exact hL ((ha _ _).mp h)
    · rintro (x₁ | x₁) (x₂ | x₂) h <;> exact hR ((hb _ _).mp h)
  have hconn : ∀ w : X ⊕ X, P (Sum.elim (0, ·) (2, ·) w) (1, Sum.elim id id w) := by
    rintro (x | y)
    · exact (PartitionDiagram.le_prodUpper a.toDiagram b.toDiagram)
        ((ha (Sum.inl x) (Sum.inr x)).mpr (a.toDiagram.ker.refl' x))
    · exact P.symm' ((PartitionDiagram.le_prodLower a.toDiagram b.toDiagram)
        ((hb (Sum.inl y) (Sum.inr y)).mpr (b.toDiagram.ker.refl' y)))
  have hge : S ≤ P.comap (1, ·) := sup_le
    (fun x y h ↦ (PartitionDiagram.le_prodUpper a.toDiagram b.toDiagram)
      ((ha (Sum.inr x) (Sum.inr y)).mpr h))
    (fun x y h ↦ (PartitionDiagram.le_prodLower a.toDiagram b.toDiagram)
      ((hb (Sum.inl x) (Sum.inl y)).mpr h))
  rw [mul_rel_iff]
  exact ⟨fun h ↦ by rcases u with x | x <;> rcases v with y | y <;> exact hle h,
    fun h ↦ P.trans' (hconn u) (P.trans' (hge h) (P.symm' (hconn v)))⟩

private lemma rel_iff_ker_of_isIdempotent {g : UniformBlockPerm X} (hg : g * g = g)
    (u v : X ⊕ X) : g.Rel u v ↔ g.toDiagram.ker (Sum.elim id id u) (Sum.elim id id v) := by
  have hdiag : ∀ y : X, g.Rel (Sum.inl y) (Sum.inr y) := fun y ↦ by
    obtain ⟨hno, huniq⟩ :=
      PartitionDiagram.isIdempotentElem_iff_superKer_rel.mp (congrArg toDiagram hg)
    have hdom := PartitionDiagram.dom_eq_univ_of_isUniform g.isUniform'
    have hcod := PartitionDiagram.codom_eq_univ_of_isUniform g.isUniform'
    obtain ⟨z, hyz⟩ := PartitionDiagram.mem_dom_iff.mp (hdom ▸ Set.mem_univ y)
    obtain ⟨x₀, hx₀y⟩ := PartitionDiagram.mem_codom_iff.mp (hcod ▸ Set.mem_univ y)
    exact g.rel_trans (huniq hyz hx₀y (g.toDiagram.superKer.symm' (hno hx₀y))) hx₀y
  rcases u with x | x <;> rcases v with y | y
  · exact Iff.rfl
  · exact ⟨fun h ↦ g.rel_trans h (g.rel_symm (hdiag y)), fun h ↦ g.rel_trans h (hdiag y)⟩
  · exact ⟨fun h ↦ g.rel_trans (hdiag x) h, fun h ↦ g.rel_trans (g.rel_symm (hdiag x)) h⟩
  · exact ⟨fun h ↦ g.rel_trans (hdiag x) (g.rel_trans h (g.rel_symm (hdiag y))),
      fun h ↦ g.rel_trans (g.rel_symm (hdiag x)) (g.rel_trans h (hdiag y))⟩

/-- Any two idempotents in `UniformBlockPerm X` commute. -/
theorem comm_of_isIdempotent {e f : UniformBlockPerm X} (he : e * e = e) (hf : f * f = f) :
    e * f = f * e := ext_rel_iff.mpr fun u v ↦ by
  rw [mul_rel_of_rel_iff_ker (rel_iff_ker_of_isIdempotent he) (rel_iff_ker_of_isIdempotent hf),
    mul_rel_of_rel_iff_ker (rel_iff_ker_of_isIdempotent hf) (rel_iff_ker_of_isIdempotent he),
    sup_comm]

/-- Inverse semigroup structure on `UniformBlockPerm X`. -/
instance instInverseSemigroup : InverseSemigroup (UniformBlockPerm X) where
  mul_star_mul_self a := toDiagram_injective (PartitionDiagram.mul_star_mul_self_eq a.toDiagram)
  comm_of_idempotent := comm_of_isIdempotent

variable (X) in
/-- Canonical monoid embedding `UniformBlockPerm X →* PartitionDiagram X`. -/
def toDiagramHom : UniformBlockPerm X →* PartitionDiagram X where
  toFun := toDiagram
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem toDiagramHom_apply (a : UniformBlockPerm X) :
    toDiagramHom X a = a.toDiagram := rfl

/-- Injectivity of `UniformBlockPerm.toDiagramHom`. -/
theorem toDiagramHom_injective : Function.Injective (toDiagramHom X) := toDiagram_injective

@[simp] theorem toDiagramHom_star (a : UniformBlockPerm X) :
    toDiagramHom X (star a) = star (toDiagramHom X a) := rfl

variable (X) in
/-- Canonical monoid isomorphism `UniformBlockPerm X ≃* uniformBlockPermSubmonoid X`. -/
def submonoidMulEquiv : UniformBlockPerm X ≃* uniformBlockPermSubmonoid X where
  toFun a := ⟨a.toDiagram, a.isUniform'⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem submonoidMulEquiv_apply (a : UniformBlockPerm X) :
    (submonoidMulEquiv X a : PartitionDiagram X) = a.toDiagram := rfl

@[simp] theorem submonoidMulEquiv_symm_apply (a : uniformBlockPermSubmonoid X) :
    ((submonoidMulEquiv X).symm a).toDiagram = a.1 := rfl

end Basic

/-! ### 3. Symmetric Group Embedding and Group of Units -/

section SymEmb

variable {X : Type u}

/-- Every permutation diagram `star (PartitionDiagram.ofFun (σ : X → X))` is uniform. -/
theorem isUniform_star_ofFun_perm (σ : Equiv.Perm X) :
    (star (PartitionDiagram.ofFun (σ : X → X))).IsUniform := fun u ↦ by
  have hrel : ∀ w₁ w₂ : X ⊕ X,
      (star (PartitionDiagram.ofFun (σ : X → X))).Rel w₁ w₂ ↔
        Sum.elim id (σ : X → X) w₁ = Sum.elim id (σ : X → X) w₂ := by
    rintro (x | y) (x' | y') <;>
      simp only [PartitionDiagram.star_rel_iff, Sum.swap_inl, Sum.swap_inr,
        PartitionDiagram.ofFun_rel_iff, Sum.elim_inl, Sum.elim_inr, id_eq, eq_comm]
  let z : X := Sum.elim id (σ : X → X) u
  refine ⟨⟨fun _ ↦ ⟨σ⁻¹ z, (hrel (Sum.inr (σ⁻¹ z)) u).mpr (σ.apply_symm_apply z)⟩,
    fun _ ↦ ⟨z, (hrel (Sum.inl z) u).mpr rfl⟩,
    fun ⟨x, hx⟩ ↦ Subtype.ext ((hrel (Sum.inl x) u).mp hx).symm,
    fun ⟨y, hy⟩ ↦ Subtype.ext (σ.injective ((σ.apply_symm_apply z).trans
      ((hrel (Sum.inr y) u).mp hy).symm))⟩⟩

variable (X) in
/-- Covariant monoid embedding `Equiv.Perm X →* UniformBlockPerm X` sending `σ` to
`star (PartitionDiagram.ofFun (σ : X → X))` (whose blocks are `{σ y, y'}`). -/
def symEmb : Equiv.Perm X →* UniformBlockPerm X where
  toFun σ := ⟨star (PartitionDiagram.ofFun (σ : X → X)), isUniform_star_ofFun_perm σ⟩
  map_one' := toDiagram_injective (by simp)
  map_mul' σ τ := toDiagram_injective (by
    change star (PartitionDiagram.ofFun ((σ : X → X) ∘ (τ : X → X))) =
      star (PartitionDiagram.ofFun (σ : X → X)) * star (PartitionDiagram.ofFun (τ : X → X))
    rw [PartitionDiagram.ofFun_mul (τ : X → X) (σ : X → X), star_mul])

/-- Underlying diagram of `symEmb X σ`. -/
theorem toDiagram_symEmb (σ : Equiv.Perm X) :
    (symEmb X σ).toDiagram = star (PartitionDiagram.ofFun (σ : X → X)) := rfl

theorem symEmb_rel_iff {σ : Equiv.Perm X} {u v : X ⊕ X} :
    (symEmb X σ).Rel u v ↔ Sum.elim id (σ : X → X) u = Sum.elim id (σ : X → X) v := by
  rcases u with x | y <;> rcases v with x' | y' <;>
    simp only [rel_def, toDiagram_symEmb, PartitionDiagram.star_rel_iff, Sum.swap_inl,
      Sum.swap_inr, PartitionDiagram.ofFun_rel_iff, Sum.elim_inl, Sum.elim_inr, id_eq, eq_comm]

@[simp] theorem symEmb_rel_inl_inl {σ : Equiv.Perm X} {x x' : X} :
    (symEmb X σ).Rel (Sum.inl x) (Sum.inl x') ↔ x = x' := symEmb_rel_iff

@[simp] theorem symEmb_rel_inl_inr {σ : Equiv.Perm X} {x y : X} :
    (symEmb X σ).Rel (Sum.inl x) (Sum.inr y) ↔ σ y = x := symEmb_rel_iff.trans eq_comm

@[simp] theorem symEmb_rel_inr_inl {σ : Equiv.Perm X} {y x : X} :
    (symEmb X σ).Rel (Sum.inr y) (Sum.inl x) ↔ σ y = x := symEmb_rel_iff

@[simp] theorem symEmb_rel_inr_inr {σ : Equiv.Perm X} {y y' : X} :
    (symEmb X σ).Rel (Sum.inr y) (Sum.inr y') ↔ y = y' :=
  symEmb_rel_iff.trans σ.injective.eq_iff

/-- `UniformBlockPerm.symEmb X` is injective. -/
theorem symEmb_injective : Function.Injective (symEmb X) := fun σ τ h ↦ Equiv.ext fun y ↦ by
  have hrel : (symEmb X τ).Rel (Sum.inl (σ y)) (Sum.inr y) := by
    rw [← h, symEmb_rel_inl_inr]
  exact (symEmb_rel_inl_inr.mp hrel).symm

@[simp] theorem symEmb_star (σ : Equiv.Perm X) : star (symEmb X σ) = symEmb X σ⁻¹ := by
  refine ext_rel_three (fun _ _ ↦ ?_) (fun x y ↦ ?_) (fun _ _ ↦ ?_)
  · simp [star_rel_iff]
  · simp [star_rel_iff, σ.eq_symm_apply, eq_comm]
  · simp [star_rel_iff]

/-- An element of `UniformBlockPerm X` is a unit if and only if it lies in the range of
`UniformBlockPerm.symEmb X`. -/
theorem isUnit_iff_mem_range_symEmb {a : UniformBlockPerm X} :
    IsUnit a ↔ a ∈ Set.range (symEmb X) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ⟨⟨symEmb X σ, symEmb X σ⁻¹,
      by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩, hσ⟩⟩
  have hker : a.toDiagram.ker = ⊥ := le_bot_iff.mp <| by
    have h1 := PartitionDiagram.ker_le_ker_mul a.toDiagram (↑u⁻¹ : UniformBlockPerm X).toDiagram
    simpa only [← hu, ← toDiagram_mul, Units.mul_inv, toDiagram_one,
      PartitionDiagram.ker_one] using h1
  have hdom : (star a.toDiagram).dom = Set.univ :=
    (PartitionDiagram.dom_star a.toDiagram).trans
      (PartitionDiagram.codom_eq_univ_of_isUniform a.isUniform')
  have hcok : (star a.toDiagram).coker = ⊥ := (PartitionDiagram.coker_star a.toDiagram).trans hker
  obtain ⟨f, hf⟩ := PartitionDiagram.mem_range_ofFun_iff.mpr ⟨hdom, hcok⟩
  have hinj : Function.Injective f := fun y₁ y₂ hy ↦ by
    have h2 : a.toDiagram.coker y₁ y₂ := by rw [← PartitionDiagram.ker_star, ← hf]; exact hy
    have h3 := PartitionDiagram.coker_le_coker_mul (↑u⁻¹ : UniformBlockPerm X).toDiagram a.toDiagram
    have hbot : a.toDiagram.coker = ⊥ := le_bot_iff.mp <| by
      simpa only [← hu, ← toDiagram_mul, Units.inv_mul, toDiagram_one,
        PartitionDiagram.coker_one] using h3
    exact (Setoid.ext_iff.mp hbot y₁ y₂).mp h2
  have hsurj : Function.Surjective f := by
    rw [← Set.range_eq_univ, ← PartitionDiagram.codom_ofFun f, hf, PartitionDiagram.codom_star]
    exact PartitionDiagram.dom_eq_univ_of_isUniform a.isUniform'
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, toDiagram_injective ?_⟩
  rw [toDiagram_symEmb, ← star_star a.toDiagram, ← hf]; rfl

variable (X) in
/-- Group isomorphism `(UniformBlockPerm X)ˣ ≃* Equiv.Perm X` identifying the group of units
of `UniformBlockPerm X` with `Equiv.Perm X`. -/
noncomputable def unitsMulEquivPerm : (UniformBlockPerm X)ˣ ≃* Equiv.Perm X where
  toFun u := Classical.choose (isUnit_iff_mem_range_symEmb.mp u.isUnit)
  invFun σ := ⟨symEmb X σ, symEmb X σ⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩
  left_inv u := Units.ext (Classical.choose_spec (isUnit_iff_mem_range_symEmb.mp u.isUnit))
  right_inv σ := symEmb_injective
    (Classical.choose_spec (isUnit_iff_mem_range_symEmb.mp
      (isUnit_iff_mem_range_symEmb.mpr ⟨σ, rfl⟩ : IsUnit (symEmb X σ))))
  map_mul' u v := symEmb_injective <| by
    have hu := Classical.choose_spec (isUnit_iff_mem_range_symEmb.mp u.isUnit)
    have hv := Classical.choose_spec (isUnit_iff_mem_range_symEmb.mp v.isUnit)
    have huv := Classical.choose_spec (isUnit_iff_mem_range_symEmb.mp (u * v).isUnit)
    rw [map_mul, hu, hv, huv]; rfl

@[simp] theorem unitsMulEquivPerm_symm_apply (σ : Equiv.Perm X) :
    ((unitsMulEquivPerm X).symm σ : UniformBlockPerm X) = symEmb X σ := rfl

@[simp] theorem symEmb_unitsMulEquivPerm (u : (UniformBlockPerm X)ˣ) :
    symEmb X (unitsMulEquivPerm X u) = u :=
  Classical.choose_spec (isUnit_iff_mem_range_symEmb.mp u.isUnit)

end SymEmb

/-! ### 4. Kernels, Idempotents, and Factorization Properties (1)–(4) -/

section IdempotentsAndFactorization

variable {X : Type u}

/-- The kernel equivalence relation `a.ker : Setoid X` on upper vertices of `a`. -/
def ker (a : UniformBlockPerm X) : Setoid X := a.toDiagram.ker

lemma ker_def (a : UniformBlockPerm X) : a.ker = a.toDiagram.ker := rfl

@[simp] theorem ker_rel_iff {a : UniformBlockPerm X} {x₁ x₂ : X} :
    a.ker x₁ x₂ ↔ a.Rel (Sum.inl x₁) (Sum.inl x₂) := Iff.rfl

/-- The cokernel equivalence relation `a.coker : Setoid X` on lower vertices of `a`. -/
def coker (a : UniformBlockPerm X) : Setoid X := a.toDiagram.coker

lemma coker_def (a : UniformBlockPerm X) : a.coker = a.toDiagram.coker := rfl

@[simp] theorem coker_rel_iff {a : UniformBlockPerm X} {y₁ y₂ : X} :
    a.coker y₁ y₂ ↔ a.Rel (Sum.inr y₁) (Sum.inr y₂) := Iff.rfl

@[simp] theorem ker_symEmb (σ : Equiv.Perm X) : (symEmb X σ).ker = ⊥ :=
  Setoid.ext fun _ _ ↦ symEmb_rel_inl_inl

@[simp] theorem coker_symEmb (σ : Equiv.Perm X) : (symEmb X σ).coker = ⊥ :=
  Setoid.ext fun _ _ ↦ symEmb_rel_inr_inr

@[simp] theorem ker_star (a : UniformBlockPerm X) : (star a).ker = a.coker := rfl

@[simp] theorem coker_star (a : UniformBlockPerm X) : (star a).coker = a.ker := rfl

@[simp] theorem ker_one (X : Type u) : (1 : UniformBlockPerm X).ker = ⊥ := rfl

@[simp] theorem coker_one (X : Type u) : (1 : UniformBlockPerm X).coker = ⊥ := rfl

/-- Diagram `⟨Setoid.ker (Quotient.mk s ∘ Sum.elim id id)⟩` is uniform for any `s : Setoid X`. -/
theorem isUniform_idemSetoid (s : Setoid X) :
    (⟨Setoid.ker (Quotient.mk s ∘ Sum.elim id id)⟩ : PartitionDiagram X).IsUniform := fun _ ↦
  ⟨⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Canonical idempotent `idemSetoid s : UniformBlockPerm X` associated with `s : Setoid X`,
whose blocks have the form `B ⊔ B'` as `B` ranges over the `s`-equivalence classes. -/
def idemSetoid (s : Setoid X) : UniformBlockPerm X :=
  ⟨⟨Setoid.ker (Quotient.mk s ∘ Sum.elim id id)⟩, isUniform_idemSetoid s⟩

lemma idemSetoid_def (s : Setoid X) :
    idemSetoid s = ⟨⟨Setoid.ker (Quotient.mk s ∘ Sum.elim id id)⟩, isUniform_idemSetoid s⟩ := rfl

theorem idemSetoid_rel_iff {s : Setoid X} {u v : X ⊕ X} :
    (idemSetoid s).Rel u v ↔ s (Sum.elim id id u) (Sum.elim id id v) := Quotient.eq

@[simp] theorem idemSetoid_rel_inl_inl {s : Setoid X} {x y : X} :
    (idemSetoid s).Rel (Sum.inl x) (Sum.inl y) ↔ s x y := idemSetoid_rel_iff

@[simp] theorem idemSetoid_rel_inl_inr {s : Setoid X} {x y : X} :
    (idemSetoid s).Rel (Sum.inl x) (Sum.inr y) ↔ s x y := idemSetoid_rel_iff

@[simp] theorem idemSetoid_rel_inr_inl {s : Setoid X} {x y : X} :
    (idemSetoid s).Rel (Sum.inr x) (Sum.inl y) ↔ s x y := idemSetoid_rel_iff

@[simp] theorem idemSetoid_rel_inr_inr {s : Setoid X} {x y : X} :
    (idemSetoid s).Rel (Sum.inr x) (Sum.inr y) ↔ s x y := idemSetoid_rel_iff

@[simp] theorem ker_idemSetoid (s : Setoid X) : (idemSetoid s).ker = s :=
  Setoid.ext fun _ _ ↦ idemSetoid_rel_inl_inl

@[simp] theorem coker_idemSetoid (s : Setoid X) : (idemSetoid s).coker = s :=
  Setoid.ext fun _ _ ↦ idemSetoid_rel_inr_inr

@[simp] theorem idemSetoid_star (s : Setoid X) : star (idemSetoid s) = idemSetoid s :=
  ext_rel_three (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

@[simp] theorem idemSetoid_bot (X : Type u) : idemSetoid (⊥ : Setoid X) = 1 :=
  ext_rel_three (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- `UniformBlockPerm.idemSetoid` is injective. -/
theorem idemSetoid_injective : Function.Injective (idemSetoid (X := X)) := fun _ _ h ↦
  (ker_idemSetoid _).symm.trans ((congrArg ker h).trans (ker_idemSetoid _))

/-- Property (1): `idemSetoid s * idemSetoid t = idemSetoid (s ⊔ t)`. -/
@[simp] theorem idemSetoid_mul_idemSetoid (s t : Setoid X) :
    idemSetoid s * idemSetoid t = idemSetoid (s ⊔ t) := ext_rel_iff.mpr fun u v ↦ by
  have hs : ∀ u v : X ⊕ X, (idemSetoid s).Rel u v ↔
      (idemSetoid s).toDiagram.ker (Sum.elim id id u) (Sum.elim id id v) := fun _ _ ↦ by
    rw [← ker_def, ker_idemSetoid, idemSetoid_rel_iff]
  have ht : ∀ u v : X ⊕ X, (idemSetoid t).Rel u v ↔
      (idemSetoid t).toDiagram.ker (Sum.elim id id u) (Sum.elim id id v) := fun _ _ ↦ by
    rw [← ker_def, ker_idemSetoid, idemSetoid_rel_iff]
  rw [mul_rel_of_rel_iff_ker hs ht, ← ker_def, ← ker_def, ker_idemSetoid, ker_idemSetoid,
    idemSetoid_rel_iff]

/-- Every `idemSetoid s` is idempotent. -/
theorem isIdempotentElem_idemSetoid (s : Setoid X) : IsIdempotentElem (idemSetoid s) := by
  rw [IsIdempotentElem, idemSetoid_mul_idemSetoid, sup_idem]

/-- Every idempotent in `UniformBlockPerm X` equals `idemSetoid a.ker`. -/
theorem eq_idemSetoid_ker_of_isIdempotentElem {a : UniformBlockPerm X}
    (ha : IsIdempotentElem a) : a = idemSetoid a.ker := by
  have hsa : star a = a :=
    InverseSemigroup.star_eq_self_of_mem_idempotents
      (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr ha)
  have hproj : a.toDiagram ∈ RegularStarSemigroup.projections (PartitionDiagram X) :=
    RegularStarSemigroup.mem_projections_iff.mpr ⟨congrArg toDiagram ha, congrArg toDiagram hsa⟩
  obtain ⟨hkc, -, hdiag⟩ := PartitionDiagram.mem_projections_iff.mp hproj
  have hdom : ∀ x : X, a.Rel (Sum.inl x) (Sum.inr x) := fun x ↦
    hdiag x ((PartitionDiagram.dom_eq_univ_of_isUniform a.isUniform').symm ▸ Set.mem_univ x)
  refine ext_rel_three (fun _ _ ↦ by simp) (fun x y ↦ ?_) (fun x y ↦ ?_)
  · rw [idemSetoid_rel_inl_inr, ker_rel_iff]
    exact ⟨fun h ↦ a.rel_trans h (a.rel_symm (hdom y)), fun h ↦ a.rel_trans h (hdom y)⟩
  · rw [idemSetoid_rel_inr_inr, ← coker_rel_iff, coker_def, ← hkc, ← ker_def, ker_rel_iff]

/-- Idempotents in `UniformBlockPerm X` are precisely the elements `idemSetoid s`. -/
theorem isIdempotentElem_iff_exists_idemSetoid {a : UniformBlockPerm X} :
    IsIdempotentElem a ↔ ∃ s : Setoid X, a = idemSetoid s :=
  ⟨fun ha ↦ ⟨a.ker, eq_idemSetoid_ker_of_isIdempotentElem ha⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ isIdempotentElem_idemSetoid s⟩

@[simp] theorem mul_star_eq_idemSetoid_ker (a : UniformBlockPerm X) :
    a * star a = idemSetoid a.ker := by
  have hk : (a * star a).ker = a.ker := PartitionDiagram.ker_mul_star a.toDiagram
  exact (eq_idemSetoid_ker_of_isIdempotentElem
    (InverseSemigroup.mul_star_self_mem_idempotents a)).trans (congrArg idemSetoid hk)

@[simp] theorem star_mul_eq_idemSetoid_coker (a : UniformBlockPerm X) :
    star a * a = idemSetoid a.coker := by
  simpa only [star_star, ker_star] using mul_star_eq_idemSetoid_ker (star a)

private lemma symEmb_mul_rel_inl_inl {τ : Equiv.Perm X} {a : UniformBlockPerm X} {x x' : X} :
    (symEmb X τ * a).Rel (Sum.inl x) (Sum.inl x') ↔ a.Rel (Sum.inl (τ⁻¹ x)) (Sum.inl (τ⁻¹ x')) := by
  rw [rel_def, toDiagram_mul, PartitionDiagram.mul_rel_inl_inl_iff, ← coker_def, coker_symEmb,
    bot_sup_eq]
  refine ⟨Or.rec (fun h ↦ by have h' : x = x' := h; rw [h']) fun ⟨y, y', h1, h2, hm⟩ ↦ ?_,
    fun h ↦ Or.inr ⟨τ⁻¹ x, τ⁻¹ x', (symEmb_rel_inl_inr (σ := τ)).mpr (τ.apply_symm_apply x),
      (symEmb_rel_inl_inr (σ := τ)).mpr (τ.apply_symm_apply x'), h⟩⟩
  have hy : τ y = x := (symEmb_rel_inl_inr (σ := τ)).mp h1
  have hy' : τ y' = x' := (symEmb_rel_inl_inr (σ := τ)).mp h2
  rw [← hy, ← hy']
  simpa only [Equiv.Perm.inv_def, τ.symm_apply_apply] using (ker_rel_iff (a := a)).mp hm

private lemma symEmb_mul_rel_inl_inr {τ : Equiv.Perm X} {a : UniformBlockPerm X} {x z : X} :
    (symEmb X τ * a).Rel (Sum.inl x) (Sum.inr z) ↔ a.Rel (Sum.inl (τ⁻¹ x)) (Sum.inr z) := by
  rw [rel_def, toDiagram_mul, PartitionDiagram.mul_rel_inl_inr_iff, ← coker_def, coker_symEmb,
    bot_sup_eq]
  refine ⟨fun ⟨y, y', h1, h2, hm⟩ ↦ ?_, fun h ↦ ⟨τ⁻¹ x, τ⁻¹ x,
    (symEmb_rel_inl_inr (σ := τ)).mpr (τ.apply_symm_apply x), h, a.rel_refl _⟩⟩
  have hy : τ y = x := (symEmb_rel_inl_inr (σ := τ)).mp h1
  rw [← hy]
  simpa only [Equiv.Perm.inv_def, τ.symm_apply_apply] using a.rel_trans hm h2

private lemma symEmb_mul_rel_inr_inr {τ : Equiv.Perm X} {a : UniformBlockPerm X} {z z' : X} :
    (symEmb X τ * a).Rel (Sum.inr z) (Sum.inr z') ↔ a.Rel (Sum.inr z) (Sum.inr z') := by
  rw [rel_def, toDiagram_mul, PartitionDiagram.mul_rel_inr_inr_iff, ← coker_def (symEmb X τ),
    coker_symEmb, bot_sup_eq]
  exact ⟨Or.rec id fun ⟨_, _, h1, h2, hm⟩ ↦ a.rel_trans (a.rel_symm h1) (a.rel_trans hm h2),
    Or.inl⟩

private lemma mul_symEmb_rel_inl_inl {a : UniformBlockPerm X} {τ : Equiv.Perm X} {x x' : X} :
    (a * symEmb X τ).Rel (Sum.inl x) (Sum.inl x') ↔ a.Rel (Sum.inl x) (Sum.inl x') := by
  have h := symEmb_mul_rel_inr_inr (τ := τ⁻¹) (a := star a) (z := x) (z' := x')
  rwa [← symEmb_star, ← star_mul, star_rel_iff, Sum.swap_inr, Sum.swap_inr,
    star_rel_iff, Sum.swap_inr, Sum.swap_inr] at h

private lemma mul_symEmb_rel_inl_inr {a : UniformBlockPerm X} {τ : Equiv.Perm X} {x z : X} :
    (a * symEmb X τ).Rel (Sum.inl x) (Sum.inr z) ↔ a.Rel (Sum.inl x) (Sum.inr (τ z)) := by
  have h := symEmb_mul_rel_inl_inr (τ := τ⁻¹) (a := star a) (x := z) (z := x)
  rw [← symEmb_star, ← star_mul, inv_inv, star_rel_iff, Sum.swap_inl, Sum.swap_inr,
    star_rel_iff, Sum.swap_inl, Sum.swap_inr] at h
  exact ⟨fun h' ↦ a.rel_symm (h.mp ((a * symEmb X τ).rel_symm h')),
    fun h' ↦ (a * symEmb X τ).rel_symm (h.mpr (a.rel_symm h'))⟩

private lemma mul_symEmb_rel_inr_inr {a : UniformBlockPerm X} {τ : Equiv.Perm X} {z z' : X} :
    (a * symEmb X τ).Rel (Sum.inr z) (Sum.inr z') ↔ a.Rel (Sum.inr (τ z)) (Sum.inr (τ z')) := by
  have h := symEmb_mul_rel_inl_inl (τ := τ⁻¹) (a := star a) (x := z) (x' := z')
  rwa [← symEmb_star, ← star_mul, inv_inv, star_rel_iff, Sum.swap_inl, Sum.swap_inl,
    star_rel_iff, Sum.swap_inl, Sum.swap_inl] at h

/-- Property (2): conjugation of an idempotent by a symmetric group element gives
`symEmb X τ * idemSetoid s * symEmb X τ⁻¹ = idemSetoid (s.comap ⇑(τ⁻¹))`. -/
theorem symEmb_mul_idemSetoid_mul_symEmb_inv (τ : Equiv.Perm X) (s : Setoid X) :
    symEmb X τ * idemSetoid s * symEmb X τ⁻¹ = idemSetoid (s.comap ⇑(τ⁻¹)) := by
  refine ext_rel_three (fun x x' ↦ ?_) (fun x z ↦ ?_) (fun z z' ↦ ?_)
  · rw [mul_symEmb_rel_inl_inl, symEmb_mul_rel_inl_inl, idemSetoid_rel_inl_inl,
      idemSetoid_rel_inl_inl]; rfl
  · rw [mul_symEmb_rel_inl_inr, symEmb_mul_rel_inl_inr, idemSetoid_rel_inl_inr,
      idemSetoid_rel_inl_inr]; rfl
  · rw [mul_symEmb_rel_inr_inr, symEmb_mul_rel_inr_inr, idemSetoid_rel_inr_inr,
      idemSetoid_rel_inr_inr]; rfl

/-- Property (2a): moving a symmetric group element past an idempotent on the left. -/
theorem idemSetoid_mul_symEmb (s : Setoid X) (τ : Equiv.Perm X) :
    idemSetoid s * symEmb X τ = symEmb X τ * idemSetoid (s.comap ⇑τ) := by
  have h := symEmb_mul_idemSetoid_mul_symEmb_inv τ⁻¹ s
  rw [inv_inv] at h
  calc idemSetoid s * symEmb X τ
      = (symEmb X τ * symEmb X τ⁻¹) * idemSetoid s * symEmb X τ := by
        rw [← map_mul, mul_inv_cancel, map_one, one_mul]
    _ = symEmb X τ * (symEmb X τ⁻¹ * idemSetoid s * symEmb X τ) := by simp only [mul_assoc]
    _ = symEmb X τ * idemSetoid (s.comap ⇑τ) := by rw [h]

/-- Property (2b): moving a symmetric group element past an idempotent on the right. -/
theorem symEmb_mul_idemSetoid (τ : Equiv.Perm X) (s : Setoid X) :
    symEmb X τ * idemSetoid s = idemSetoid (s.comap ⇑(τ⁻¹)) * symEmb X τ := by
  rw [← symEmb_mul_idemSetoid_mul_symEmb_inv, mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    mul_one]

@[simp] theorem coker_symEmb_mul_idemSetoid (τ : Equiv.Perm X) (s : Setoid X) :
    (symEmb X τ * idemSetoid s).coker = s :=
  Setoid.ext fun _ _ ↦ symEmb_mul_rel_inr_inr.trans idemSetoid_rel_inr_inr

@[simp] theorem ker_symEmb_mul_idemSetoid (τ : Equiv.Perm X) (s : Setoid X) :
    (symEmb X τ * idemSetoid s).ker = s.comap ⇑(τ⁻¹) :=
  Setoid.ext fun _ _ ↦ symEmb_mul_rel_inl_inl.trans idemSetoid_rel_inl_inl

@[simp] theorem ker_idemSetoid_mul_symEmb (s : Setoid X) (τ : Equiv.Perm X) :
    (idemSetoid s * symEmb X τ).ker = s :=
  Setoid.ext fun _ _ ↦ mul_symEmb_rel_inl_inl.trans idemSetoid_rel_inl_inl

@[simp] theorem coker_idemSetoid_mul_symEmb (s : Setoid X) (τ : Equiv.Perm X) :
    (idemSetoid s * symEmb X τ).coker = s.comap ⇑τ :=
  Setoid.ext fun _ _ ↦ mul_symEmb_rel_inr_inr.trans idemSetoid_rel_inr_inr

/-- Property (3): every element `a : UniformBlockPerm X` factors as
`symEmb X τ * idemSetoid a.coker` for some `τ : Equiv.Perm X`. -/
theorem exists_symEmb_mul_idemSetoid (a : UniformBlockPerm X) :
    ∃ τ : Equiv.Perm X, a = symEmb X τ * idemSetoid a.coker := by
  classical
  have hq := PartitionDiagram.isUniform_iff_quotient.mp a.isUniform'
  let eqv := fun q ↦ Classical.choice (hq q)
  let inlEquiv : X ≃ Σ q : Quotient a.toDiagram.toSetoid,
      {x : X // Quotient.mk a.toDiagram.toSetoid (Sum.inl x) = q} :=
    ⟨fun x ↦ ⟨Quotient.mk _ (Sum.inl x), ⟨x, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl,
      fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl⟩
  let inrEquiv : X ≃ Σ q : Quotient a.toDiagram.toSetoid,
      {y : X // Quotient.mk a.toDiagram.toSetoid (Sum.inr y) = q} :=
    ⟨fun y ↦ ⟨Quotient.mk _ (Sum.inr y), ⟨y, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl,
      fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl⟩
  let τ : Equiv.Perm X := (inlEquiv.trans ((Equiv.sigmaCongrRight eqv).trans inrEquiv.symm)).symm
  have hτ : ∀ y : X, a.Rel (Sum.inl (τ y)) (Sum.inr y) := fun y ↦
    Quotient.exact ((eqv (Quotient.mk a.toDiagram.toSetoid (Sum.inr y))).symm ⟨y, rfl⟩).2
  have hτ_inv : ∀ x : X, a.Rel (Sum.inl x) (Sum.inr (τ⁻¹ x)) := fun x ↦ by
    simpa only [Equiv.Perm.inv_def, τ.apply_symm_apply] using hτ (τ⁻¹ x)
  refine ⟨τ, ext_rel_three (fun x x' ↦ ?_) (fun x z ↦ ?_) (fun z z' ↦ ?_)⟩
  · rw [symEmb_mul_rel_inl_inl, idemSetoid_rel_inl_inl, coker_rel_iff]
    exact ⟨fun h ↦ a.rel_trans (a.rel_symm (hτ_inv x)) (a.rel_trans h (hτ_inv x')),
      fun h ↦ a.rel_trans (hτ_inv x) (a.rel_trans h (a.rel_symm (hτ_inv x')))⟩
  · rw [symEmb_mul_rel_inl_inr, idemSetoid_rel_inl_inr, coker_rel_iff]
    exact ⟨fun h ↦ a.rel_trans (a.rel_symm (hτ_inv x)) h, fun h ↦ a.rel_trans (hτ_inv x) h⟩
  · rw [symEmb_mul_rel_inr_inr, idemSetoid_rel_inr_inr, coker_rel_iff]

/-- Kernel-cokernel relation forced by `a = symEmb X τ * idemSetoid s`. -/
theorem ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid {a : UniformBlockPerm X}
    {τ : Equiv.Perm X} {s : Setoid X} (h : a = symEmb X τ * idemSetoid s) :
    a.ker = a.coker.comap ⇑(τ⁻¹) := by subst h; simp

/-- Dual of Property (3): every element `a : UniformBlockPerm X` factors as
`idemSetoid a.ker * symEmb X τ` for some `τ : Equiv.Perm X`. -/
theorem exists_idemSetoid_mul_symEmb (a : UniformBlockPerm X) :
    ∃ τ : Equiv.Perm X, a = idemSetoid a.ker * symEmb X τ := by
  obtain ⟨τ, hτ⟩ := exists_symEmb_mul_idemSetoid a
  have hc : a.coker = a.ker.comap ⇑τ := by
    rw [ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hτ]
    exact Setoid.ext fun x y ↦ by
      simp only [Setoid.comap_rel, Equiv.Perm.inv_def, τ.symm_apply_apply]
  refine ⟨τ, ?_⟩
  calc a = symEmb X τ * idemSetoid a.coker := hτ
    _ = symEmb X τ * idemSetoid (a.ker.comap ⇑τ) := by rw [hc]
    _ = idemSetoid a.ker * symEmb X τ := (idemSetoid_mul_symEmb a.ker τ).symm

/-- Property (4): equality `symEmb X τ₁ * idemSetoid s = symEmb X τ₂ * idemSetoid t` forces
`s = t`. -/
theorem coker_eq_of_symEmb_mul_idemSetoid_eq {τ₁ τ₂ : Equiv.Perm X} {s t : Setoid X}
    (h : symEmb X τ₁ * idemSetoid s = symEmb X τ₂ * idemSetoid t) : s = t := by
  simpa only [coker_symEmb_mul_idemSetoid] using congrArg coker h

end IdempotentsAndFactorization

/-! ### 5. Green's Relations in $\mathcal{U}_X$ -/

section GreenRelations

variable {X : Type u}

/-- Characterization of `Semigroup.GreenR` in `UniformBlockPerm X`: `GreenR a b ↔ a.ker = b.ker`. -/
theorem greenR_iff {a b : UniformBlockPerm X} : Semigroup.GreenR a b ↔ a.ker = b.ker := by
  rw [InverseSemigroup.greenR_iff_mul_star_eq, mul_star_eq_idemSetoid_ker,
    mul_star_eq_idemSetoid_ker]
  exact ⟨fun h ↦ idemSetoid_injective h, congrArg idemSetoid⟩

/-- Characterization of `Semigroup.GreenL` in `UniformBlockPerm X`:
`GreenL a b ↔ a.coker = b.coker`. -/
theorem greenL_iff {a b : UniformBlockPerm X} : Semigroup.GreenL a b ↔ a.coker = b.coker := by
  rw [InverseSemigroup.greenL_iff_star_mul_eq, star_mul_eq_idemSetoid_coker,
    star_mul_eq_idemSetoid_coker]
  exact ⟨fun h ↦ idemSetoid_injective h, congrArg idemSetoid⟩

/-- Characterization of `Semigroup.GreenH` in `UniformBlockPerm X`:
`GreenH a b ↔ a.ker = b.ker ∧ a.coker = b.coker`. -/
theorem greenH_iff {a b : UniformBlockPerm X} :
    Semigroup.GreenH a b ↔ a.ker = b.ker ∧ a.coker = b.coker := by
  rw [Semigroup.greenH_iff, greenL_iff, greenR_iff]; exact and_comm

private lemma comap_perm_comp {s : Setoid X} (σ τ : Equiv.Perm X) :
    (s.comap ⇑σ).comap ⇑τ = s.comap ⇑(σ * τ : Equiv.Perm X) := Setoid.ext fun _ _ ↦ Iff.rfl

private lemma comap_perm_cancel {s t : Setoid X} (σ : Equiv.Perm X) (h : s.comap ⇑σ = t) :
    s = t.comap ⇑(σ⁻¹) := by rw [← h, comap_perm_comp, mul_inv_cancel]; rfl

/-- Characterization of `Semigroup.GreenD` in `UniformBlockPerm X` via cokernel permutation
conjugation (valid for arbitrary `X : Type u`). -/
theorem greenD_iff_exists_perm_coker {a b : UniformBlockPerm X} :
    Semigroup.GreenD a b ↔ ∃ τ : Equiv.Perm X, b.coker = a.coker.comap ⇑τ := by
  refine ⟨fun ⟨c, hac, hcb⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · rw [greenL_iff] at hac; rw [greenR_iff] at hcb
    obtain ⟨σ₁, hc⟩ := exists_symEmb_mul_idemSetoid c
    obtain ⟨σ₂, hb⟩ := exists_symEmb_mul_idemSetoid b
    have hk₁ : c.ker = a.coker.comap ⇑(σ₁⁻¹) := by
      rw [ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hc, hac]
    have hcomp : b.coker.comap ⇑(σ₂⁻¹) = a.coker.comap ⇑(σ₁⁻¹) :=
      (ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hb).symm.trans (hcb.symm.trans hk₁)
    refine ⟨σ₁⁻¹ * σ₂, ?_⟩
    rw [comap_perm_cancel σ₂⁻¹ hcomp, inv_inv, comap_perm_comp]
  · obtain ⟨σ, hb⟩ := exists_symEmb_mul_idemSetoid b
    refine ⟨symEmb X (σ * τ⁻¹) * idemSetoid a.coker,
      greenL_iff.mpr (coker_symEmb_mul_idemSetoid (σ * τ⁻¹) a.coker).symm, greenR_iff.mpr ?_⟩
    rw [ker_symEmb_mul_idemSetoid, mul_inv_rev, inv_inv, ← comap_perm_comp, ← hτ,
      ← ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hb]

/-- Characterization of `Semigroup.GreenD` in `UniformBlockPerm X` via `symEmb` two-sided
equivalence with `idemSetoid a.coker` (valid for arbitrary `X : Type u`). -/
theorem greenD_iff_idemSetoid_eq {a b : UniformBlockPerm X} :
    Semigroup.GreenD a b ↔
      ∃ σ τ : Equiv.Perm X, b = symEmb X σ * idemSetoid a.coker * symEmb X τ := by
  refine ⟨fun hD ↦ ?_, fun ⟨σ, τ, hb⟩ ↦ ?_⟩
  · obtain ⟨τ, hτ⟩ := greenD_iff_exists_perm_coker.mp hD
    obtain ⟨σ, hb⟩ := exists_symEmb_mul_idemSetoid b
    refine ⟨σ * τ⁻¹, τ, ?_⟩
    rw [hb, hτ, ← inv_inv τ, ← symEmb_mul_idemSetoid_mul_symEmb_inv τ⁻¹ a.coker, inv_inv,
      map_mul]; simp only [mul_assoc]
  · rw [hb, mul_assoc, idemSetoid_mul_symEmb, ← mul_assoc, ← map_mul]
    exact greenD_iff_exists_perm_coker.mpr ⟨τ, by rw [coker_symEmb_mul_idemSetoid]⟩

/-- Characterization of `Semigroup.GreenD` in `UniformBlockPerm X` via `symEmb` two-sided
multiplication (valid for arbitrary `X : Type u`). -/
theorem greenD_iff_exists_symEmb {a b : UniformBlockPerm X} :
    Semigroup.GreenD a b ↔ ∃ σ τ : Equiv.Perm X, b = symEmb X σ * a * symEmb X τ := by
  rw [greenD_iff_idemSetoid_eq]
  obtain ⟨ρ, ha⟩ := exists_symEmb_mul_idemSetoid a
  refine ⟨fun ⟨σ, τ, hb⟩ ↦ ⟨σ * ρ⁻¹, τ, ?_⟩, fun ⟨σ, τ, hb⟩ ↦ ⟨σ * ρ, τ, ?_⟩⟩
  · calc b = symEmb X σ * ((symEmb X ρ⁻¹ * symEmb X ρ) * idemSetoid a.coker) * symEmb X τ := by
          rw [← map_mul, inv_mul_cancel, map_one, one_mul, hb]
      _ = symEmb X (σ * ρ⁻¹) * a * symEmb X τ := by
          rw [map_mul]; simp only [mul_assoc, ← ha]
  · calc b = symEmb X σ * a * symEmb X τ := hb
      _ = symEmb X (σ * ρ) * idemSetoid a.coker * symEmb X τ := by
          conv_lhs => rw [ha]
          rw [map_mul]; simp only [mul_assoc]

/-- Characterization of `Semigroup.GreenD` in `UniformBlockPerm X` via kernel permutation
conjugation (valid for arbitrary `X : Type u`). -/
theorem greenD_iff_exists_perm_ker {a b : UniformBlockPerm X} :
    Semigroup.GreenD a b ↔ ∃ τ : Equiv.Perm X, b.ker = a.ker.comap ⇑τ := by
  rw [greenD_iff_exists_perm_coker]
  obtain ⟨ρ, ha⟩ := exists_symEmb_mul_idemSetoid a
  obtain ⟨π, hb⟩ := exists_symEmb_mul_idemSetoid b
  have hka := ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid ha
  have hkb := ker_eq_coker_comap_of_eq_symEmb_mul_idemSetoid hb
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨ρ * τ * π⁻¹, ?_⟩, fun ⟨τ, hτ⟩ ↦ ⟨ρ⁻¹ * τ * π, ?_⟩⟩
  · rw [hkb, hτ, hka, comap_perm_comp, comap_perm_comp]
    simp only [mul_assoc, inv_mul_cancel_left]
  · have h1 : b.coker.comap ⇑(π⁻¹) = a.coker.comap ⇑(ρ⁻¹ * τ) := by
      rw [← hkb, hτ, hka, comap_perm_comp]
    rw [comap_perm_cancel π⁻¹ h1, inv_inv, comap_perm_comp]

/-- On finite `X`, Green's $\mathcal{D}$ and $\mathcal{J}$ relations coincide in
`UniformBlockPerm X`. -/
theorem greenD_iff_greenJ [Finite X] {a b : UniformBlockPerm X} :
    Semigroup.GreenD a b ↔ Semigroup.GreenJ a b :=
  Semigroup.isStable_of_finite.greenD_iff_greenJ

/-- On finite `X`, `GreenJ a b` holds iff `b = symEmb X σ * a * symEmb X τ`. -/
theorem greenJ_iff_exists_symEmb [Finite X] {a b : UniformBlockPerm X} :
    Semigroup.GreenJ a b ↔ ∃ σ τ : Equiv.Perm X, b = symEmb X σ * a * symEmb X τ :=
  greenD_iff_greenJ.symm.trans greenD_iff_exists_symEmb

/-- On finite `X`, `GreenJ a b` holds iff `b.coker = a.coker.comap ⇑τ`. -/
theorem greenJ_iff_exists_perm_coker [Finite X] {a b : UniformBlockPerm X} :
    Semigroup.GreenJ a b ↔ ∃ τ : Equiv.Perm X, b.coker = a.coker.comap ⇑τ :=
  greenD_iff_greenJ.symm.trans greenD_iff_exists_perm_coker

/-- On finite `X`, `GreenJ a b` holds iff `b.ker = a.ker.comap ⇑τ`. -/
theorem greenJ_iff_exists_perm_ker [Finite X] {a b : UniformBlockPerm X} :
    Semigroup.GreenJ a b ↔ ∃ τ : Equiv.Perm X, b.ker = a.ker.comap ⇑τ :=
  greenD_iff_greenJ.symm.trans greenD_iff_exists_perm_ker

/-- On finite `X`, `GreenJ a b` holds iff `b = symEmb X σ * idemSetoid a.coker * symEmb X τ`. -/
theorem greenJ_iff_idemSetoid_eq [Finite X] {a b : UniformBlockPerm X} :
    Semigroup.GreenJ a b ↔
      ∃ σ τ : Equiv.Perm X, b = symEmb X σ * idemSetoid a.coker * symEmb X τ :=
  greenD_iff_greenJ.symm.trans greenD_iff_idemSetoid_eq

end GreenRelations

/-! ### 6. `[Nontrivial]` Non-Vacuity and Separation Witnesses on `Fin 3` -/

section Witnesses

private def fin3Block0 : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 ↦ decide (i = 0))

private def fin3Block1 : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 ↦ decide (i = 1))

/-- `UniformBlockPerm (Fin 3)` is nontrivial. -/
theorem nontrivial_fin3 : Nontrivial (UniformBlockPerm (Fin 3)) :=
  ⟨⟨1, idemSetoid (⊤ : Setoid (Fin 3)), fun h ↦ by
    have hrel : (1 : UniformBlockPerm (Fin 3)).Rel (Sum.inl 0) (Sum.inr 1) := by
      rw [h, idemSetoid_rel_inl_inr]; trivial
    exact absurd (one_rel_iff.mp hrel) (by decide)⟩⟩

/-- Multiplication in `UniformBlockPerm (Fin 3)` is noncommutative. -/
theorem exists_not_comm_fin3 : ∃ a b : UniformBlockPerm (Fin 3), a * b ≠ b * a :=
  ⟨symEmb (Fin 3) (Equiv.swap 0 1), symEmb (Fin 3) (Equiv.swap 1 2), fun h ↦ by
    have hperm := symEmb_injective (by simpa only [← map_mul] using h)
    exact absurd (DFunLike.congr_fun hperm 0) (by decide)⟩

/-- `UniformBlockPerm (Fin 3)` contains non-unit elements. -/
theorem exists_not_isUnit_fin3 : ∃ a : UniformBlockPerm (Fin 3), ¬ IsUnit a :=
  ⟨idemSetoid (⊤ : Setoid (Fin 3)), fun h ↦ by
    obtain ⟨σ, hσ⟩ := isUnit_iff_mem_range_symEmb.mp h
    have hk := congrArg ker hσ
    rw [ker_symEmb, ker_idemSetoid] at hk
    have h01 : (0 : Fin 3) = 1 := (Setoid.ext_iff.mp hk.symm 0 1).mp trivial
    exact absurd h01 (by decide)⟩

/-- `UniformBlockPerm (Fin 3)` has non-$\mathcal{J}$-related elements. -/
theorem exists_not_greenJ_fin3 : ∃ a b : UniformBlockPerm (Fin 3), ¬ Semigroup.GreenJ a b :=
  ⟨1, idemSetoid (⊤ : Setoid (Fin 3)), fun hJ ↦ by
    obtain ⟨τ, hτ⟩ := greenJ_iff_exists_perm_coker.mp hJ
    rw [coker_idemSetoid, coker_one] at hτ
    have h01 : (⊥ : Setoid (Fin 3)).comap ⇑τ 0 1 := by rw [← hτ]; trivial
    exact absurd (τ.injective h01) (by decide)⟩

/-- `UniformBlockPerm (Fin 3)` has distinct $\mathcal{J}$-related non-unit elements. -/
theorem exists_greenJ_ne_fin3 :
    ∃ a b : UniformBlockPerm (Fin 3), Semigroup.GreenJ a b ∧ a ≠ b := by
  refine ⟨idemSetoid fin3Block0, idemSetoid fin3Block1, greenJ_iff_exists_perm_coker.mpr ?_,
    fun h ↦ ?_⟩
  · refine ⟨Equiv.swap 0 1, Setoid.ext fun i j ↦ ?_⟩
    rw [coker_idemSetoid, coker_idemSetoid, Setoid.comap_rel]
    change (decide (i = 1) = decide (j = 1)) ↔
      (decide (Equiv.swap (0 : Fin 3) 1 i = 0) = decide (Equiv.swap (0 : Fin 3) 1 j = 0))
    fin_cases i <;> fin_cases j <;> decide
  · have hker := congrArg ker h
    rw [ker_idemSetoid, ker_idemSetoid] at hker
    have h02 : fin3Block0 0 2 ↔ fin3Block1 0 2 := Setoid.ext_iff.mp hker 0 2
    change (decide ((0 : Fin 3) = 0) = decide ((2 : Fin 3) = 0)) ↔
      (decide ((0 : Fin 3) = 1) = decide ((2 : Fin 3) = 1)) at h02
    exact absurd (h02.mpr (by decide)) (by decide)

end Witnesses

end UniformBlockPerm

end Semigroup
