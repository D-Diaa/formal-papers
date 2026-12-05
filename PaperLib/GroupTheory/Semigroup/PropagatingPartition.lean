module

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import PaperLib.GroupTheory.Semigroup.PartitionEhresmann
public import Mathlib.LinearAlgebra.Trace

/-!
# The Propagating Partition Monoid and Steinberg Generalized Conjugacy

Formalizes the propagating partition monoid $\mathrm{PP}_X$ (`Semigroup.PropagatingPartition X`,
the dual symmetric inverse monoid $\mathcal{I}_X^*$), its inverse monoid structure, block count
(`numBlocks`), FitzGerald–Leech Green's relations, canonical idempotents (`canonicalIdem`) and
maximal subgroup isomorphisms (`embedPerm`, `embedPermMulEquiv`) on `PropagatingPartition (Fin k)`,
together with Steinberg's generalized conjugacy (`Monoid.idempotentPow`, `Monoid.groupPart`,
`Monoid.IsGenConj`, `Monoid.genConjSetoid`), representation trace invariance
(`Monoid.trace_eq_of_isGenConj`), and Proposition 7.4
(`InverseSemigroup.genConjQuotientEquivSigmaConjClasses`).

## Main declarations

- `Semigroup.PartitionDiagram.IsPropagating`, `Semigroup.PropagatingPartition`,
  `Semigroup.PropagatingPartition.ofSetoid`, `Semigroup.PropagatingPartition.mem_idempotents_iff`,
  `Semigroup.PropagatingPartition.instInverseSemigroup`,
  `Semigroup.PropagatingPartition.instInverseMonoid`.
- `Semigroup.PropagatingPartition.numBlocks`,
  `Semigroup.PropagatingPartition.numBlocks_eq_card_quotient`,
  `Semigroup.PropagatingPartition.numBlocks_mul_le_min`,
  `Semigroup.PropagatingPartition.greenR_iff`, `Semigroup.PropagatingPartition.greenL_iff`,
  `Semigroup.PropagatingPartition.greenH_iff`,
  `Semigroup.PropagatingPartition.greenD_iff_numBlocks_eq`,
  `Semigroup.PropagatingPartition.greenJ_iff_numBlocks_eq`.
- `Semigroup.PropagatingPartition.canonicalIdem`, `Semigroup.PropagatingPartition.embedPerm`,
  `Semigroup.PropagatingPartition.embedPermMulEquiv`.
- `Monoid.idempotentPow`, `Monoid.groupPart`, `Monoid.IsGenConj`, `Monoid.isGenConj_equivalence`,
  `Monoid.genConjSetoid`, `Monoid.trace_eq_of_isGenConj`,
  `InverseSemigroup.genConjQuotientEquivSigmaConjClasses`,
  `Semigroup.PropagatingPartition.genConjQuotientEquivSigmaPermConjClasses`.
- `Semigroup.PropagatingPartition.nontrivial_fin3`,
  `Semigroup.PropagatingPartition.exists_not_comm_fin3`,
  `Semigroup.PropagatingPartition.exists_greenR_not_greenL_fin3`,
  `Semigroup.PropagatingPartition.exists_isGenConj_not_greenJ_fin3`.
-/

@[expose] public section
universe u
namespace Semigroup
/-! ### 1. Propagating Partition Diagrams -/
namespace PartitionDiagram
section PropagatingDiagrams
variable {X : Type u}
/-- Canonical `Fintype` structure on the block quotient `Quotient a.toSetoid` for finite `X`. -/
noncomputable instance instFintypeQuotient [Fintype X] (a : PartitionDiagram X) :
    Fintype (Quotient a.toSetoid) := Fintype.ofFinite _

/-- A partition diagram `a` is *propagating* if `a.dom = Set.univ ∧ a.codom = Set.univ`. -/
def IsPropagating (a : PartitionDiagram X) : Prop := a.dom = Set.univ ∧ a.codom = Set.univ

lemma isPropagating_def (a : PartitionDiagram X) :
    a.IsPropagating = (a.dom = Set.univ ∧ a.codom = Set.univ) := rfl

@[simp, grind =] theorem isPropagating_iff {a : PartitionDiagram X} :
    a.IsPropagating ↔ a.dom = Set.univ ∧ a.codom = Set.univ := Iff.rfl

theorem IsPropagating.dom_eq_univ {a : PartitionDiagram X} (ha : a.IsPropagating) :
    a.dom = Set.univ := ha.1

theorem IsPropagating.codom_eq_univ {a : PartitionDiagram X} (ha : a.IsPropagating) :
    a.codom = Set.univ := ha.2

/-- A partition diagram `a` is propagating iff every equivalence class of `a.toSetoid` contains at
least one upper vertex `Sum.inl x` and at least one lower vertex `Sum.inr y`. -/
theorem isPropagating_iff_forall_quotient {a : PartitionDiagram X} :
    a.IsPropagating ↔ ∀ q : Quotient a.toSetoid,
      (∃ x : X, Quotient.mk a.toSetoid (Sum.inl x) = q) ∧
        (∃ y : X, Quotient.mk a.toSetoid (Sum.inr y) = q) := by
  rw [isPropagating_iff]; refine ⟨fun ⟨hdom, hcodom⟩ q ↦ ?_, fun hq ↦ ?_⟩
  · induction q using Quotient.inductionOn with | _ u =>
    rcases u with x | y
    · obtain ⟨y, hxy⟩ := mem_dom_iff.mp (hdom ▸ Set.mem_univ x)
      exact ⟨⟨x, rfl⟩, ⟨y, Quotient.sound (a.rel_symm hxy)⟩⟩
    · obtain ⟨x, hxy⟩ := mem_codom_iff.mp (hcodom ▸ Set.mem_univ y)
      exact ⟨⟨x, Quotient.sound hxy⟩, ⟨y, rfl⟩⟩
  · refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (hq (Quotient.mk a.toSetoid (Sum.inl x))).2
      exact mem_dom_iff.mpr ⟨y, a.rel_symm (Quotient.exact hy)⟩
    · obtain ⟨x, hx⟩ := (hq (Quotient.mk a.toSetoid (Sum.inr y))).1
      exact mem_codom_iff.mpr ⟨x, Quotient.exact hx⟩

/-- The identity partition diagram `1` is propagating. -/
theorem isPropagating_one : (1 : PartitionDiagram X).IsPropagating :=
  ⟨dom_one X, codom_one X⟩

/-- Propagating partition diagrams are closed under diagram multiplication. -/
theorem IsPropagating.mul {a b : PartitionDiagram X}
    (ha : a.IsPropagating) (hb : b.IsPropagating) : (a * b).IsPropagating := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  · obtain ⟨y, hxy⟩ := mem_dom_iff.mp (ha.1 ▸ Set.mem_univ x)
    obtain ⟨z, hyz⟩ := mem_dom_iff.mp (hb.1 ▸ Set.mem_univ y)
    exact mem_dom_iff.mpr ⟨z, mul_rel_inl_inr_iff.mpr ⟨y, y, hxy, hyz, (a.coker ⊔ b.ker).refl' y⟩⟩
  · obtain ⟨y, hyz⟩ := mem_codom_iff.mp (hb.2 ▸ Set.mem_univ z)
    obtain ⟨x, hxy⟩ := mem_codom_iff.mp (ha.2 ▸ Set.mem_univ y)
    exact mem_codom_iff.mpr ⟨x, mul_rel_inl_inr_iff.mpr ⟨y, y, hxy, hyz, (a.coker ⊔ b.ker).refl' y⟩⟩

/-- Propagating partition diagrams are closed under `star`. -/
theorem IsPropagating.star {a : PartitionDiagram X} (ha : a.IsPropagating) :
    (star a).IsPropagating := ⟨(dom_star a).trans ha.2, (codom_star a).trans ha.1⟩

@[grind =] theorem isPropagating_star_iff {a : PartitionDiagram X} :
    (star a).IsPropagating ↔ a.IsPropagating :=
  ⟨fun h ↦ by simpa only [star_star] using h.star, IsPropagating.star⟩

/-- Every full-domain symmetric projection `projOfSetoid σ` is propagating. -/
theorem isPropagating_projOfSetoid (σ : Setoid X) : (projOfSetoid σ).IsPropagating :=
  ⟨projOfSetoid_dom σ, projOfSetoid_codom σ⟩
end PropagatingDiagrams
end PartitionDiagram

/-! ### 2. `PropagatingPartition X` and Its Inverse Monoid Structure -/
/-- The *propagating partition monoid* $\mathrm{PP}_X$ (dual symmetric inverse monoid
$\mathcal{I}_X^*$) of partition diagrams on `X` with full domain and full codomain. -/
@[ext] structure PropagatingPartition (X : Type u) where
  /-- The underlying partition diagram in `PartitionDiagram X`. -/
  toDiagram : PartitionDiagram X
  /-- Witness that every block meets both upper and lower vertices. -/
  isPropagating : toDiagram.IsPropagating

namespace PropagatingPartition
section AlgebraicStructure
variable {X : Type u}
theorem toDiagram_injective : Function.Injective (toDiagram (X := X)) :=
  fun _ _ h ↦ PropagatingPartition.ext h

theorem ext_rel_iff {a b : PropagatingPartition X} :
    a = b ↔ ∀ u v, a.toDiagram.Rel u v ↔ b.toDiagram.Rel u v :=
  (PropagatingPartition.ext_iff).trans PartitionDiagram.ext_rel_iff

/-- Finiteness of `PropagatingPartition X` for finite `X`. -/
instance instFinite [Finite X] : Finite (PropagatingPartition X) :=
  Finite.of_injective toDiagram toDiagram_injective

/-- `Fintype` structure on `PropagatingPartition X` for `Fintype X`. -/
noncomputable instance instFintype [Fintype X] : Fintype (PropagatingPartition X) :=
  Fintype.ofFinite _

/-- Classical decidable equality on `PropagatingPartition X`. -/
noncomputable instance instDecidableEq : DecidableEq (PropagatingPartition X) := Classical.decEq _

/-- Multiplicative identity `1 : PropagatingPartition X`. -/
instance instOne : One (PropagatingPartition X) := ⟨⟨1, PartitionDiagram.isPropagating_one⟩⟩

@[simp, grind =] theorem toDiagram_one : (1 : PropagatingPartition X).toDiagram = 1 := rfl

/-- Diagram multiplication on `PropagatingPartition X`. -/
instance instMul : Mul (PropagatingPartition X) :=
  ⟨fun a b ↦ ⟨a.toDiagram * b.toDiagram, a.isPropagating.mul b.isPropagating⟩⟩

@[simp, grind =] theorem toDiagram_mul (a b : PropagatingPartition X) :
    (a * b).toDiagram = a.toDiagram * b.toDiagram := rfl

/-- Diagram involution `star` on `PropagatingPartition X`. -/
instance instStar : Star (PropagatingPartition X) :=
  ⟨fun a ↦ ⟨star a.toDiagram, a.isPropagating.star⟩⟩

@[simp, grind =] theorem toDiagram_star (a : PropagatingPartition X) :
    (star a).toDiagram = star a.toDiagram := rfl

/-- Monoid structure on `PropagatingPartition X` induced from `PartitionDiagram X`. -/
instance instMonoid : Monoid (PropagatingPartition X) where
  mul_assoc a b c := PropagatingPartition.ext (mul_assoc a.toDiagram b.toDiagram c.toDiagram)
  one_mul a := PropagatingPartition.ext (one_mul a.toDiagram)
  mul_one a := PropagatingPartition.ext (mul_one a.toDiagram)

@[simp, grind =] theorem toDiagram_pow (a : PropagatingPartition X) (n : ℕ) :
    (a ^ n).toDiagram = a.toDiagram ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, toDiagram_mul, ih]

/-- Involutive anti-automorphism structure `StarMul` on `PropagatingPartition X`. -/
instance instStarMul : StarMul (PropagatingPartition X) where
  star_involutive a := PropagatingPartition.ext (star_star a.toDiagram)
  star_mul a b := PropagatingPartition.ext (star_mul a.toDiagram b.toDiagram)

/-- Regular $*$-semigroup structure on `PropagatingPartition X`. -/
instance instRegularStarSemigroup : RegularStarSemigroup (PropagatingPartition X) where
  mul_star_mul_self a :=
    PropagatingPartition.ext (RegularStarSemigroup.mul_star_mul_self a.toDiagram)

/-- Canonical injective monoid homomorphism `PropagatingPartition X →* PartitionDiagram X`. -/
def toDiagramHom : PropagatingPartition X →* PartitionDiagram X where
  toFun := toDiagram; map_one' := rfl; map_mul' _ _ := rfl

lemma toDiagramHom_def : (toDiagramHom (X := X)) = ⟨⟨toDiagram, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem toDiagramHom_apply (a : PropagatingPartition X) :
    toDiagramHom a = a.toDiagram := rfl

/-- Symmetric propagating idempotent $\mathrm{id}_\sigma \in \mathrm{PP}_X$ for `σ : Setoid X`. -/
def ofSetoid (σ : Setoid X) : PropagatingPartition X :=
  ⟨PartitionDiagram.projOfSetoid σ, PartitionDiagram.isPropagating_projOfSetoid σ⟩

lemma ofSetoid_def (σ : Setoid X) :
    ofSetoid σ = ⟨PartitionDiagram.projOfSetoid σ, PartitionDiagram.isPropagating_projOfSetoid σ⟩ :=
  rfl

@[simp, grind =] theorem toDiagram_ofSetoid (σ : Setoid X) :
    (ofSetoid σ).toDiagram = PartitionDiagram.projOfSetoid σ := rfl

@[grind =] theorem ofSetoid_rel_iff {σ : Setoid X} {u v : X ⊕ X} :
    (ofSetoid σ).toDiagram.Rel u v ↔ σ (Sum.elim id id u) (Sum.elim id id v) :=
  PartitionDiagram.projOfSetoid_rel_iff

theorem ofSetoid_injective : Function.Injective (ofSetoid (X := X)) := fun _ _ h ↦ by
  have hk := congrArg (PartitionDiagram.ker ∘ toDiagram) h
  simpa only [Function.comp_apply, toDiagram_ofSetoid, PartitionDiagram.projOfSetoid_ker] using hk

@[simp, grind =] theorem ofSetoid_inj {σ τ : Setoid X} : ofSetoid σ = ofSetoid τ ↔ σ = τ :=
  ofSetoid_injective.eq_iff

@[simp, grind =] theorem ofSetoid_bot : ofSetoid (⊥ : Setoid X) = 1 :=
  PropagatingPartition.ext PartitionDiagram.projOfSetoid_bot

@[simp, grind =] theorem ofSetoid_star (σ : Setoid X) : star (ofSetoid σ) = ofSetoid σ :=
  PropagatingPartition.ext (PartitionDiagram.projOfSetoid_star σ)

@[simp, grind =] theorem ofSetoid_mul (σ τ : Setoid X) :
    ofSetoid σ * ofSetoid τ = ofSetoid (σ ⊔ τ) :=
  PropagatingPartition.ext (PartitionDiagram.projOfSetoid_mul σ τ)

/-- Every `ofSetoid σ` is an idempotent element of `PropagatingPartition X`. -/
theorem isIdempotentElem_ofSetoid (σ : Setoid X) : IsIdempotentElem (ofSetoid σ) :=
  PropagatingPartition.ext (PartitionDiagram.projOfSetoid_isIdempotentElem σ)

/-- Every idempotent `e : PropagatingPartition X` equals `ofSetoid e.toDiagram.ker`. -/
theorem eq_ofSetoid_ker_of_isIdempotentElem {e : PropagatingPartition X}
    (he : IsIdempotentElem e) : e = ofSetoid e.toDiagram.ker := by
  obtain ⟨hno, huniq⟩ :=
    PartitionDiagram.isIdempotentElem_iff_superKer_rel.mp (congrArg toDiagram he.eq)
  have hdiag : ∀ x : X, e.toDiagram.Rel (Sum.inl x) (Sum.inr x) := fun x ↦ by
    obtain ⟨y₁, hy₁⟩ := PartitionDiagram.mem_dom_iff.mp (e.isPropagating.1 ▸ Set.mem_univ x)
    obtain ⟨x₂, hx₂⟩ := PartitionDiagram.mem_codom_iff.mp (e.isPropagating.2 ▸ Set.mem_univ x)
    exact e.toDiagram.rel_trans (PartitionDiagram.ker_rel_iff.mp
      (huniq hy₁ hx₂ (e.toDiagram.superKer.symm' (hno hx₂)))) hx₂
  refine PropagatingPartition.ext (PartitionDiagram.ext_rel_three
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_))
  · simp only [toDiagram_ofSetoid, PartitionDiagram.projOfSetoid_rel_iff, Sum.elim_inl, id_eq,
      PartitionDiagram.ker_rel_iff]
  · simp only [toDiagram_ofSetoid, PartitionDiagram.projOfSetoid_rel_iff, Sum.elim_inl,
      Sum.elim_inr, id_eq, PartitionDiagram.ker_rel_iff]
    exact ⟨fun hxy ↦ e.toDiagram.rel_trans hxy (e.toDiagram.rel_symm (hdiag y)),
      fun hxy ↦ e.toDiagram.rel_trans hxy (hdiag y)⟩
  · simp only [toDiagram_ofSetoid, PartitionDiagram.projOfSetoid_rel_iff, Sum.elim_inr, id_eq,
      PartitionDiagram.ker_rel_iff]
    exact ⟨fun hxy ↦ e.toDiagram.rel_trans (hdiag x)
        (e.toDiagram.rel_trans hxy (e.toDiagram.rel_symm (hdiag y))),
      fun hxy ↦ e.toDiagram.rel_trans (e.toDiagram.rel_symm (hdiag x))
        (e.toDiagram.rel_trans hxy (hdiag y))⟩

/-- Characterization of idempotents in `PropagatingPartition X`: `e` is idempotent iff upper-lower
connectivity coincides with upper-upper connectivity and `star e = e`. -/
theorem mem_idempotents_iff {e : PropagatingPartition X} :
    e ∈ InverseSemigroup.idempotents (PropagatingPartition X) ↔
      (∀ x y : X, e.toDiagram.Rel (Sum.inl x) (Sum.inr y) ↔
        e.toDiagram.Rel (Sum.inl x) (Sum.inl y)) ∧ star e = e := by
  rw [InverseSemigroup.mem_idempotents_iff_isIdempotentElem]; refine ⟨fun he ↦ ?_, ?_⟩
  · rw [eq_ofSetoid_ker_of_isIdempotentElem he]
    exact ⟨fun x y ↦ by rw [ofSetoid_rel_iff, ofSetoid_rel_iff]; rfl, ofSetoid_star _⟩
  · rintro ⟨hlr, hstar⟩
    have hdiag : ∀ x : X, e.toDiagram.Rel (Sum.inl x) (Sum.inr x) :=
      fun x ↦ (hlr x x).mpr (e.toDiagram.rel_refl (Sum.inl x))
    have hkc : e.toDiagram.ker = e.toDiagram.coker := by
      rw [← PartitionDiagram.ker_star, ← toDiagram_star, hstar]
    have hproj : e.toDiagram ∈ RegularStarSemigroup.projections (PartitionDiagram X) :=
      PartitionDiagram.mem_projections_iff.mpr
        ⟨hkc, e.isPropagating.1.trans e.isPropagating.2.symm, fun x _ ↦ hdiag x⟩
    exact PropagatingPartition.ext (RegularStarSemigroup.mem_projections_iff.mp hproj).1

theorem isIdempotentElem_iff {e : PropagatingPartition X} :
    IsIdempotentElem e ↔ (∀ x y : X, e.toDiagram.Rel (Sum.inl x) (Sum.inr y) ↔
      e.toDiagram.Rel (Sum.inl x) (Sum.inl y)) ∧ star e = e :=
  InverseSemigroup.mem_idempotents_iff_isIdempotentElem.symm.trans mem_idempotents_iff

/-- `e : PropagatingPartition X` is idempotent iff `e = ofSetoid σ` for some `σ : Setoid X`. -/
theorem mem_idempotents_iff_exists_setoid {e : PropagatingPartition X} :
    e ∈ InverseSemigroup.idempotents (PropagatingPartition X) ↔ ∃ σ : Setoid X, e = ofSetoid σ :=
  ⟨fun he ↦ ⟨e.toDiagram.ker, eq_ofSetoid_ker_of_isIdempotentElem
      (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp he)⟩,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr
      (isIdempotentElem_ofSetoid σ)⟩

/-- Any two idempotents in `PropagatingPartition X` commute. -/
theorem mul_comm_of_isIdempotentElem {e f : PropagatingPartition X}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e * f = f * e := by
  rw [eq_ofSetoid_ker_of_isIdempotentElem he, eq_ofSetoid_ker_of_isIdempotentElem hf,
    ofSetoid_mul, ofSetoid_mul, sup_comm]

/-- Canonical `InverseSemigroup` structure on `PropagatingPartition X`. -/
instance instInverseSemigroup : InverseSemigroup (PropagatingPartition X) where
  mul_star_mul_self := RegularStarSemigroup.mul_star_mul_self
  comm_of_idempotent he hf := mul_comm_of_isIdempotentElem
    (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp he)
    (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp hf)

/-- Canonical diamond-free `InverseMonoid` structure on `PropagatingPartition X`. -/
instance instInverseMonoid : InverseMonoid (PropagatingPartition X) := {}

@[simp, grind =] theorem mul_star_self_eq_ofSetoid_ker (a : PropagatingPartition X) :
    a * star a = ofSetoid a.toDiagram.ker := by
  have he : IsIdempotentElem (a * star a) :=
    InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
      (InverseSemigroup.mul_star_self_mem_idempotents a)
  calc a * star a = ofSetoid (a * star a).toDiagram.ker := eq_ofSetoid_ker_of_isIdempotentElem he
    _ = ofSetoid a.toDiagram.ker := by
        rw [toDiagram_mul, toDiagram_star, PartitionDiagram.ker_mul_star]

@[simp, grind =] theorem star_mul_self_eq_ofSetoid_coker (a : PropagatingPartition X) :
    star a * a = ofSetoid a.toDiagram.coker := by
  simpa only [star_star, toDiagram_star, PartitionDiagram.ker_star] using
    mul_star_self_eq_ofSetoid_ker (star a)
end AlgebraicStructure

/-! ### 3. Block Count `numBlocks` and FitzGerald–Leech Green's Relations -/
section NumBlocksAndGreen
variable {X : Type u}
/-- Number of blocks $\ell(a) = \mathrm{rank}(a)$ of `a : PropagatingPartition X`. -/
noncomputable def numBlocks (a : PropagatingPartition X) : ℕ := a.toDiagram.rank

lemma numBlocks_def (a : PropagatingPartition X) :
    a.numBlocks = a.toDiagram.rank := rfl

/-- `a.numBlocks` equals `Fintype.card (Quotient a.toDiagram.toSetoid)`. -/
theorem numBlocks_eq_card_quotient [Fintype X] (a : PropagatingPartition X) :
    a.numBlocks = Fintype.card (Quotient a.toDiagram.toSetoid) := by
  rw [numBlocks_def, PartitionDiagram.rank_def, ← Nat.card_eq_fintype_card]
  have hprop := PartitionDiagram.isPropagating_iff_forall_quotient.mp a.isPropagating
  exact Nat.card_congr { toFun := Subtype.val, invFun := fun q ↦ ⟨q, hprop q⟩
                         left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- `a.numBlocks` equals `Nat.card (Quotient a.toDiagram.ker)`. -/
theorem numBlocks_eq_natCard_quotient_ker [Finite X] (a : PropagatingPartition X) :
    a.numBlocks = Nat.card (Quotient a.toDiagram.ker) := by
  cases nonempty_fintype X
  have h := a.toDiagram.ntu_add_rank
  rwa [PartitionDiagram.ntu_eq_zero_iff_dom_eq_univ.mpr a.isPropagating.1, zero_add] at h

/-- `a.numBlocks` equals `Nat.card (Quotient a.toDiagram.coker)`. -/
theorem numBlocks_eq_natCard_quotient_coker [Finite X] (a : PropagatingPartition X) :
    a.numBlocks = Nat.card (Quotient a.toDiagram.coker) := by
  cases nonempty_fintype X
  have h := a.toDiagram.ntd_add_rank
  rwa [PartitionDiagram.ntd_eq_zero_iff_codom_eq_univ.mpr a.isPropagating.2, zero_add] at h

@[simp, grind =] theorem numBlocks_one [Fintype X] :
    (1 : PropagatingPartition X).numBlocks = Fintype.card X := PartitionDiagram.rank_one_eq_card X

@[simp, grind =] theorem numBlocks_star (a : PropagatingPartition X) :
    (star a).numBlocks = a.numBlocks := PartitionDiagram.rank_star a.toDiagram

@[simp, grind =] theorem numBlocks_ofSetoid (σ : Setoid X) :
    (ofSetoid σ).numBlocks = Nat.card (Quotient σ) := PartitionDiagram.projOfSetoid_rank σ

theorem numBlocks_mul_le_left [Finite X] (a b : PropagatingPartition X) :
    (a * b).numBlocks ≤ a.numBlocks := by
  cases nonempty_fintype X; exact PartitionDiagram.rank_mul_le_left a.toDiagram b.toDiagram

theorem numBlocks_mul_le_right [Finite X] (a b : PropagatingPartition X) :
    (a * b).numBlocks ≤ b.numBlocks := by
  cases nonempty_fintype X; exact PartitionDiagram.rank_mul_le_right a.toDiagram b.toDiagram

/-- Two-sided block-count monotonicity $\ell(a b) \le \min(\ell(a), \ell(b))$. -/
theorem numBlocks_mul_le_min [Finite X] (a b : PropagatingPartition X) :
    (a * b).numBlocks ≤ min a.numBlocks b.numBlocks :=
  le_min (numBlocks_mul_le_left a b) (numBlocks_mul_le_right a b)

/-- On any nonempty finite type `X`, every propagating partition has at least one block. -/
theorem one_le_numBlocks [Finite X] [Nonempty X] (a : PropagatingPartition X) :
    1 ≤ a.numBlocks := by
  cases nonempty_fintype X
  rw [numBlocks_eq_card_quotient]; let ⟨x₀⟩ := ‹Nonempty X›
  have _ : Nonempty (Quotient a.toDiagram.toSetoid) :=
    ⟨Quotient.mk a.toDiagram.toSetoid (Sum.inl x₀)⟩
  exact Fintype.card_pos

/-- Every propagating partition on `X` has at most `Fintype.card X` blocks. -/
theorem numBlocks_le_card [Fintype X] (a : PropagatingPartition X) :
    a.numBlocks ≤ Fintype.card X := PartitionDiagram.rank_le_card a.toDiagram

/-- Characterization of Green's $\mathcal{R}$-relation on `PropagatingPartition X`. -/
theorem greenR_iff {a b : PropagatingPartition X} :
    GreenR a b ↔ a.toDiagram.ker = b.toDiagram.ker := by
  rw [InverseSemigroup.greenR_iff_mul_star_eq, mul_star_self_eq_ofSetoid_ker,
    mul_star_self_eq_ofSetoid_ker, ofSetoid_inj]

/-- Characterization of Green's $\mathcal{L}$-relation on `PropagatingPartition X`. -/
theorem greenL_iff {a b : PropagatingPartition X} :
    GreenL a b ↔ a.toDiagram.coker = b.toDiagram.coker := by
  rw [InverseSemigroup.greenL_iff_star_mul_eq, star_mul_self_eq_ofSetoid_coker,
    star_mul_self_eq_ofSetoid_coker, ofSetoid_inj]

/-- Characterization of Green's $\mathcal{H}$-relation on `PropagatingPartition X`. -/
theorem greenH_iff {a b : PropagatingPartition X} :
    GreenH a b ↔ a.toDiagram.ker = b.toDiagram.ker ∧ a.toDiagram.coker = b.toDiagram.coker := by
  rw [Semigroup.greenH_iff, greenL_iff, greenR_iff, and_comm]

theorem greenR_toDiagram_iff {a b : PropagatingPartition X} :
    GreenR a.toDiagram b.toDiagram ↔ GreenR a b := by
  rw [PartitionDiagram.greenR_iff, greenR_iff, a.isPropagating.1, b.isPropagating.1]
  simp only [true_and]

theorem greenL_toDiagram_iff {a b : PropagatingPartition X} :
    GreenL a.toDiagram b.toDiagram ↔ GreenL a b := by
  rw [PartitionDiagram.greenL_iff, greenL_iff, a.isPropagating.2, b.isPropagating.2]
  simp only [true_and]

theorem greenH_toDiagram_iff {a b : PropagatingPartition X} :
    GreenH a.toDiagram b.toDiagram ↔ GreenH a b := by
  rw [Semigroup.greenH_iff, Semigroup.greenH_iff, greenL_toDiagram_iff, greenR_toDiagram_iff]

/-- FitzGerald–Leech characterization of Green's $\mathcal{D}$-relation on finite
`PropagatingPartition X`: `GreenD a b ↔ a.numBlocks = b.numBlocks`. -/
theorem greenD_iff_numBlocks_eq [Finite X] {a b : PropagatingPartition X} :
    GreenD a b ↔ a.numBlocks = b.numBlocks := by
  cases nonempty_fintype X
  refine ⟨fun hD ↦ PartitionDiagram.greenD_iff.mp (hD.map toDiagramHom.toMulHom), fun hnum ↦ ?_⟩
  let Kb := Quotient (b.toDiagram.ker.comap (Subtype.val : b.toDiagram.dom → X))
  let Ca := Quotient (a.toDiagram.coker.comap (Subtype.val : a.toDiagram.codom → X))
  let _ : Fintype Kb := Fintype.ofFinite Kb; let _ : Fintype Ca := Fintype.ofFinite Ca
  have hcard : Fintype.card Kb = Fintype.card Ca := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← PartitionDiagram.rank_eq_natCard_dom_quotKer,
      ← PartitionDiagram.rank_eq_natCard_codom_quotCoker]; exact hnum.symm
  let e := Fintype.equivOfCardEq hcard
  obtain ⟨hdom, hker, hcodom, hcoker⟩ :=
    PartitionDiagram.diagramOfTransversalEquiv_params a.toDiagram b.toDiagram e
  exact ⟨⟨PartitionDiagram.diagramOfTransversalEquiv a.toDiagram b.toDiagram e,
      ⟨hdom.trans b.isPropagating.1, hcodom.trans a.isPropagating.2⟩⟩,
    greenL_iff.mpr hcoker.symm, greenR_iff.mpr hker⟩

/-- FitzGerald–Leech characterization of Green's $\mathcal{J}$-relation on finite
`PropagatingPartition X`: `GreenJ a b ↔ a.numBlocks = b.numBlocks`. -/
theorem greenJ_iff_numBlocks_eq [Finite X] {a b : PropagatingPartition X} :
    GreenJ a b ↔ a.numBlocks = b.numBlocks :=
  isStable_of_finite.greenD_iff_greenJ.symm.trans greenD_iff_numBlocks_eq
end NumBlocksAndGreen

/-! ### 4. Canonical Idempotents, Permutation Lifts, and Maximal Subgroups on `Fin k` -/
section MaximalSubgroupsFin
/-- Clamping map $\pi_{k, i} : \mathrm{Fin}\,k \to \mathrm{Fin}\,i$ ($x \mapsto \min(x, i - 1)$). -/
def clampFin (k i : ℕ) (hi1 : 1 ≤ i) (x : Fin k) : Fin i := ⟨min x.1 (i - 1), by omega⟩

lemma clampFin_def (k i : ℕ) (hi1 : 1 ≤ i) (x : Fin k) :
    clampFin k i hi1 x = ⟨min x.1 (i - 1), by omega⟩ := rfl

@[simp, grind =] theorem val_clampFin (k i : ℕ) (hi1 : 1 ≤ i) (x : Fin k) :
    (clampFin k i hi1 x).1 = min x.1 (i - 1) := rfl

private lemma clampFin_castLE {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (r : Fin i) :
    clampFin k i hi1 ⟨r.1, Nat.lt_of_lt_of_le r.2 hik⟩ = r := by
  change (⟨min r.1 (i - 1), _⟩ : Fin i) = r; exact Fin.ext (Nat.min_eq_left (by have := r.2; omega))

/-- Block-labeling map `Fin k ⊕ Fin k → Fin i` for $\sigma[k] \in \mathrm{PP}_k$. -/
def embedPermLabel (k i : ℕ) (hi1 : 1 ≤ i) (σ : Equiv.Perm (Fin i)) : Fin k ⊕ Fin k → Fin i :=
  Sum.elim (fun x ↦ σ.symm (clampFin k i hi1 x)) (clampFin k i hi1)

lemma embedPermLabel_def (k i : ℕ) (hi1 : 1 ≤ i) (σ : Equiv.Perm (Fin i)) :
    embedPermLabel k i hi1 σ =
      Sum.elim (fun x ↦ σ.symm (clampFin k i hi1 x)) (clampFin k i hi1) := rfl

@[simp, grind =] theorem embedPermLabel_inl (k i : ℕ) (hi1 : 1 ≤ i) (σ : Equiv.Perm (Fin i))
    (x : Fin k) : embedPermLabel k i hi1 σ (Sum.inl x) = σ.symm (clampFin k i hi1 x) := rfl

@[simp, grind =] theorem embedPermLabel_inr (k i : ℕ) (hi1 : 1 ≤ i) (σ : Equiv.Perm (Fin i))
    (y : Fin k) : embedPermLabel k i hi1 σ (Sum.inr y) = clampFin k i hi1 y := rfl

/-- The underlying diagram of `embedPermLabel` is propagating whenever `1 ≤ i ≤ k`. -/
theorem isPropagating_embedPermLabel (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ : Equiv.Perm (Fin i)) :
    (⟨Setoid.ker (embedPermLabel k i hi1 σ)⟩ : PartitionDiagram (Fin k)).IsPropagating := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  · let r : Fin i := σ.symm (clampFin k i hi1 x)
    refine PartitionDiagram.mem_dom_iff.mpr ⟨⟨r.1, Nat.lt_of_lt_of_le r.2 hik⟩, ?_⟩
    change embedPermLabel k i hi1 σ (Sum.inl x) = embedPermLabel k i hi1 σ (Sum.inr _)
    rw [embedPermLabel_inl, embedPermLabel_inr, clampFin_castLE hi1 hik r]
  · let s : Fin i := σ (clampFin k i hi1 y)
    refine PartitionDiagram.mem_codom_iff.mpr ⟨⟨s.1, Nat.lt_of_lt_of_le s.2 hik⟩, ?_⟩
    change embedPermLabel k i hi1 σ (Sum.inl _) = embedPermLabel k i hi1 σ (Sum.inr y)
    rw [embedPermLabel_inl, embedPermLabel_inr, clampFin_castLE hi1 hik s, Equiv.symm_apply_apply]

/-- The propagating lift $\sigma[k] \in \mathrm{PP}_k$ of `σ : Equiv.Perm (Fin i)` ($1 \le i \le
k$), adjoining $\{i, \dots, k - 1\}$ to the block containing upper $i - 1$ and
$\{\overline{i}, \dots, \overline{k - 1}\}$ to the block containing lower $\overline{i - 1}$. -/
def embedPerm (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) (σ : Equiv.Perm (Fin i)) :
    PropagatingPartition (Fin k) :=
  ⟨⟨Setoid.ker (embedPermLabel k i hi1 σ)⟩, isPropagating_embedPermLabel k i hi1 hik σ⟩

lemma embedPerm_def (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) (σ : Equiv.Perm (Fin i)) :
    embedPerm k i hi1 hik σ =
      ⟨⟨Setoid.ker (embedPermLabel k i hi1 σ)⟩, isPropagating_embedPermLabel k i hi1 hik σ⟩ := rfl

@[simp, grind =] theorem embedPerm_rel_iff {k i : ℕ} {hi1 : 1 ≤ i} {hik : i ≤ k}
    {σ : Equiv.Perm (Fin i)} {u v : Fin k ⊕ Fin k} :
    (embedPerm k i hi1 hik σ).toDiagram.Rel u v ↔
      embedPermLabel k i hi1 σ u = embedPermLabel k i hi1 σ v := Iff.rfl

@[simp, grind =] theorem embedPerm_ker (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ : Equiv.Perm (Fin i)) :
    (embedPerm k i hi1 hik σ).toDiagram.ker = Setoid.ker (clampFin k i hi1) :=
  Setoid.ext fun _ _ ↦ σ.symm.injective.eq_iff

@[simp, grind =] theorem embedPerm_coker (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ : Equiv.Perm (Fin i)) :
    (embedPerm k i hi1 hik σ).toDiagram.coker = Setoid.ker (clampFin k i hi1) :=
  Setoid.ext fun _ _ ↦ Iff.rfl

/-- Multiplicativity `(σ * τ)[k] = σ[k] * τ[k]` of `PropagatingPartition.embedPerm`. -/
@[simp, grind =] theorem embedPerm_mul (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ τ : Equiv.Perm (Fin i)) :
    embedPerm k i hi1 hik (σ * τ) = embedPerm k i hi1 hik σ * embedPerm k i hi1 hik τ := by
  let a := (embedPerm k i hi1 hik σ).toDiagram; let b := (embedPerm k i hi1 hik τ).toDiagram
  let P := PartitionDiagram.prodGraphSetoid a b
  let η : Fin 3 × Fin k → Fin i := fun p ↦ match p.1 with
    | 0 => τ.symm (σ.symm (clampFin k i hi1 p.2))
    | 1 => τ.symm (clampFin k i hi1 p.2) | 2 => clampFin k i hi1 p.2
  have hle : P ≤ Setoid.ker η := by
    dsimp only [P]; rw [PartitionDiagram.prodGraphSetoid_def]
    refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
    · rintro (x | y) (x' | y') h <;> exact congrArg τ.symm h
    · rintro (y | z) (y' | z') h <;> exact h
  refine ext_rel_iff.mpr fun u v ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · have hconn : ∀ w : Fin k ⊕ Fin k, P (Sum.elim (0, ·) (2, ·) w)
        (2, ⟨(embedPermLabel k i hi1 (σ * τ) w).1,
          Nat.lt_of_lt_of_le (embedPermLabel k i hi1 (σ * τ) w).2 hik⟩) := by
      rintro (x | z)
      · let r₁ : Fin i := σ.symm (clampFin k i hi1 x); let r₂ : Fin i := τ.symm r₁
        let y : Fin k := ⟨r₁.1, Nat.lt_of_lt_of_le r₁.2 hik⟩
        let z' : Fin k := ⟨r₂.1, Nat.lt_of_lt_of_le r₂.2 hik⟩
        have h01 : a.Rel (Sum.inl x) (Sum.inr y) := (clampFin_castLE hi1 hik r₁).symm
        have h12 : b.Rel (Sum.inl y) (Sum.inr z') := by
          change τ.symm (clampFin k i hi1 y) = clampFin k i hi1 z'
          rw [clampFin_castLE hi1 hik r₁, clampFin_castLE hi1 hik r₂]
        exact P.trans' ((PartitionDiagram.le_prodUpper a b) h01)
          ((PartitionDiagram.le_prodLower a b) h12)
      · let r : Fin i := clampFin k i hi1 z
        exact (PartitionDiagram.le_prodLower a b) (show b.Rel (Sum.inr z)
          (Sum.inr ⟨r.1, Nat.lt_of_lt_of_le r.2 hik⟩) from (clampFin_castLE hi1 hik r).symm)
    have heq : embedPermLabel k i hi1 (σ * τ) u = embedPermLabel k i hi1 (σ * τ) v := huv
    have hcv := hconn v; rw [← heq] at hcv; exact P.trans' (hconn u) (P.symm' hcv)
  · have h' := hle huv
    have h02 : ∀ w : Fin k ⊕ Fin k, η (Sum.elim (0, ·) (2, ·) w) =
        embedPermLabel k i hi1 (σ * τ) w := by rintro (x | z) <;> rfl
    change η (Sum.elim (0, ·) (2, ·) u) = η (Sum.elim (0, ·) (2, ·) v) at h'
    rwa [h02 u, h02 v] at h'

/-- Involution compatibility `star (σ[k]) = (σ⁻¹)[k]` of `PropagatingPartition.embedPerm`. -/
@[simp, grind =] theorem embedPerm_star (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ : Equiv.Perm (Fin i)) :
    star (embedPerm k i hi1 hik σ) = embedPerm k i hi1 hik σ⁻¹ :=
  ext_rel_iff.mpr fun u v ↦ by
    rcases u with x | x <;> rcases v with y | y
    · exact σ.injective.eq_iff.symm
    · simp only [toDiagram_star, PartitionDiagram.star_rel_iff, Sum.swap_inl, Sum.swap_inr,
        embedPerm_rel_iff, embedPermLabel_inl, embedPermLabel_inr, Equiv.Perm.inv_def,
        Equiv.symm_symm]; exact Equiv.eq_symm_apply σ
    · simp only [toDiagram_star, PartitionDiagram.star_rel_iff, Sum.swap_inl, Sum.swap_inr,
        embedPerm_rel_iff, embedPermLabel_inl, embedPermLabel_inr, Equiv.Perm.inv_def,
        Equiv.symm_symm]; exact Equiv.symm_apply_eq σ
    · exact σ.symm.injective.eq_iff

/-- Every permutation lift `σ[k]` has `i` blocks. -/
@[simp, grind =] theorem numBlocks_embedPerm (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ : Equiv.Perm (Fin i)) : (embedPerm k i hi1 hik σ).numBlocks = i := by
  rw [numBlocks_eq_natCard_quotient_coker, embedPerm_coker]
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.lift (clampFin k i hi1) fun _ _ h ↦ h)
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ x₁ =>
      induction q₂ using Quotient.inductionOn with | _ x₂ => exact Quotient.sound h,
    fun r ↦ ⟨Quotient.mk _ ⟨r.1, Nat.lt_of_lt_of_le r.2 hik⟩, clampFin_castLE hi1 hik r⟩⟩)).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

/-- `PropagatingPartition.embedPerm` is injective on `Equiv.Perm (Fin i)`. -/
theorem embedPerm_injective (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    Function.Injective (embedPerm k i hi1 hik) := fun σ τ h ↦ by
  ext r; let x : Fin k := ⟨(σ r).1, Nat.lt_of_lt_of_le (σ r).2 hik⟩
  let y : Fin k := ⟨r.1, Nat.lt_of_lt_of_le r.2 hik⟩
  have hσ : (embedPerm k i hi1 hik σ).toDiagram.Rel (Sum.inl x) (Sum.inr y) := by
    rw [embedPerm_rel_iff, embedPermLabel_inl, embedPermLabel_inr,
      clampFin_castLE hi1 hik (σ r), clampFin_castLE hi1 hik r, Equiv.symm_apply_apply]
  have hτ : (embedPerm k i hi1 hik τ).toDiagram.Rel (Sum.inl x) (Sum.inr y) := h ▸ hσ
  rw [embedPerm_rel_iff, embedPermLabel_inl, embedPermLabel_inr,
    clampFin_castLE hi1 hik (σ r), clampFin_castLE hi1 hik r] at hτ
  exact congrArg Fin.val ((Equiv.symm_apply_eq τ).mp hτ)

/-- Canonical idempotent $e_i \in J_i \subseteq \mathrm{PP}_k$ ($1 \le i \le k$). -/
def canonicalIdem (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) : PropagatingPartition (Fin k) :=
  embedPerm k i hi1 hik 1

lemma canonicalIdem_def (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    canonicalIdem k i hi1 hik = embedPerm k i hi1 hik 1 := rfl

/-- The identity permutation lifts to `canonicalIdem`: `1[k] = canonicalIdem`. -/
@[simp, grind =] theorem embedPerm_one (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    embedPerm k i hi1 hik 1 = canonicalIdem k i hi1 hik := rfl

/-- `canonicalIdem k i hi1 hik` equals `ofSetoid (Setoid.ker (clampFin k i hi1))`. -/
theorem canonicalIdem_eq_ofSetoid (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    canonicalIdem k i hi1 hik = ofSetoid (Setoid.ker (clampFin k i hi1)) :=
  ext_rel_iff.mpr fun u v ↦ by
    rw [canonicalIdem_def, embedPerm_rel_iff, ofSetoid_rel_iff]
    rcases u with x | x <;> rcases v with y | y <;> rfl

@[simp, grind =] theorem canonicalIdem_rel_iff {k i : ℕ} {hi1 : 1 ≤ i} {hik : i ≤ k}
    {u v : Fin k ⊕ Fin k} :
    (canonicalIdem k i hi1 hik).toDiagram.Rel u v ↔
      clampFin k i hi1 (Sum.elim id id u) = clampFin k i hi1 (Sum.elim id id v) := by
  rw [canonicalIdem_eq_ofSetoid, ofSetoid_rel_iff]; rfl

/-- `canonicalIdem k i hi1 hik` is an idempotent element of `PropagatingPartition (Fin k)`. -/
theorem isIdempotentElem_canonicalIdem (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    IsIdempotentElem (canonicalIdem k i hi1 hik) := by
  rw [canonicalIdem_eq_ofSetoid]; exact isIdempotentElem_ofSetoid _

/-- `canonicalIdem k i hi1 hik` has block count `i`. -/
@[simp, grind =] theorem numBlocks_canonicalIdem (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (canonicalIdem k i hi1 hik).numBlocks = i := numBlocks_embedPerm k i hi1 hik 1

theorem greenH_embedPerm_canonicalIdem (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ : Equiv.Perm (Fin i)) : GreenH (embedPerm k i hi1 hik σ) (canonicalIdem k i hi1 hik) := by
  rw [greenH_iff, canonicalIdem_def, embedPerm_ker, embedPerm_ker, embedPerm_coker, embedPerm_coker]
  exact ⟨rfl, rfl⟩

/-- Group isomorphism $\mathfrak{S}_i \simeq^* G_{e_i}$ (`σ ↦ σ[k]`) between `Equiv.Perm (Fin i)`
and the maximal subgroup of `PropagatingPartition (Fin k)` at `canonicalIdem k i hi1 hik`. -/
noncomputable def embedPermMulEquiv (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    Equiv.Perm (Fin i) ≃* InverseSemigroup.MaximalSubgroup
      ⟨canonicalIdem k i hi1 hik, isIdempotentElem_canonicalIdem k i hi1 hik⟩ :=
  MulEquiv.ofBijective
    ({ toFun := fun σ ↦ ⟨embedPerm k i hi1 hik σ, greenH_embedPerm_canonicalIdem k i hi1 hik σ⟩
       map_one' := InverseSemigroup.MaximalSubgroup.ext (embedPerm_one k i hi1 hik)
       map_mul' := fun σ τ ↦
         InverseSemigroup.MaximalSubgroup.ext (embedPerm_mul k i hi1 hik σ τ) } :
      Equiv.Perm (Fin i) →* InverseSemigroup.MaximalSubgroup
        ⟨canonicalIdem k i hi1 hik, isIdempotentElem_canonicalIdem k i hi1 hik⟩)
    ⟨fun σ τ h ↦ embedPerm_injective k i hi1 hik (congrArg Subtype.val h), fun aSub ↦ by
      let a : PropagatingPartition (Fin k) := aSub
      have ha : GreenH a (canonicalIdem k i hi1 hik) := aSub.2
      rw [greenH_iff, canonicalIdem_def, embedPerm_ker, embedPerm_coker] at ha
      rcases ha with ⟨hker, hcoker⟩
      let ι : Fin i → Fin k := fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.2 hik⟩
      have hclamp_ι : ∀ r : Fin i, clampFin k i hi1 (ι r) = r := clampFin_castLE hi1 hik
      have hex_top : ∀ r : Fin i, ∃ x : Fin k, a.toDiagram.Rel (Sum.inl x) (Sum.inr (ι r)) :=
        fun r ↦ PartitionDiagram.mem_codom_iff.mp (a.isPropagating.2 ▸ Set.mem_univ (ι r))
      have hex_bot : ∀ s : Fin i, ∃ y : Fin k, a.toDiagram.Rel (Sum.inl (ι s)) (Sum.inr y) :=
        fun s ↦ PartitionDiagram.mem_dom_iff.mp (a.isPropagating.1 ▸ Set.mem_univ (ι s))
      let f : Fin i → Fin i := fun r ↦ clampFin k i hi1 (Classical.choose (hex_top r))
      let g : Fin i → Fin i := fun s ↦ clampFin k i hi1 (Classical.choose (hex_bot s))
      have hf_rel : ∀ r : Fin i, a.toDiagram.Rel (Sum.inl (ι (f r))) (Sum.inr (ι r)) := fun r ↦
        a.toDiagram.rel_trans (PartitionDiagram.ker_rel_iff.mp
          ((Setoid.ext_iff.mp hker _ _).mpr (hclamp_ι (f r)))) (Classical.choose_spec (hex_top r))
      have hg_rel : ∀ s : Fin i, a.toDiagram.Rel (Sum.inl (ι s)) (Sum.inr (ι (g s))) := fun s ↦
        a.toDiagram.rel_trans (Classical.choose_spec (hex_bot s)) (PartitionDiagram.coker_rel_iff.mp
          ((Setoid.ext_iff.mp hcoker _ _).mpr (hclamp_ι (g s)).symm))
      let σ : Equiv.Perm (Fin i) :=
        { toFun := f, invFun := g
          left_inv := fun r ↦ by
            have h' : clampFin k i hi1 (ι (g (f r))) = clampFin k i hi1 (ι r) :=
              (Setoid.ext_iff.mp hcoker _ _).mp
                (a.toDiagram.rel_trans (a.toDiagram.rel_symm (hg_rel (f r))) (hf_rel r))
            rwa [hclamp_ι, hclamp_ι] at h'
          right_inv := fun s ↦ by
            have h' : clampFin k i hi1 (ι (f (g s))) = clampFin k i hi1 (ι s) :=
              (Setoid.ext_iff.mp hker _ _).mp
                (a.toDiagram.rel_trans (hf_rel (g s)) (a.toDiagram.rel_symm (hg_rel s)))
            rwa [hclamp_ι, hclamp_ι] at h' }
      refine ⟨σ, InverseSemigroup.MaximalSubgroup.ext
        (show embedPerm k i hi1 hik σ = a from PropagatingPartition.ext
          (PartitionDiagram.ext_rel_three
            (fun x y ↦ Setoid.ext_iff.mp ((embedPerm_ker k i hi1 hik σ).trans hker.symm) x y)
            (fun x y ↦ ?_)
            (fun x y ↦ Setoid.ext_iff.mp ((embedPerm_coker k i hi1 hik σ).trans hcoker.symm) x y)))⟩
      rw [embedPerm_rel_iff, embedPermLabel_inl, embedPermLabel_inr]
      have hkx : a.toDiagram.ker x (ι (clampFin k i hi1 x)) :=
        (Setoid.ext_iff.mp hker _ _).mpr (hclamp_ι _).symm
      have hcy : a.toDiagram.coker (ι (clampFin k i hi1 y)) y :=
        (Setoid.ext_iff.mp hcoker _ _).mpr (hclamp_ι _)
      refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
      · have h1 : clampFin k i hi1 x = σ (clampFin k i hi1 y) := (Equiv.symm_apply_eq σ).mp hxy
        exact a.toDiagram.rel_trans (PartitionDiagram.ker_rel_iff.mp hkx)
          (a.toDiagram.rel_trans (h1 ▸ hf_rel (clampFin k i hi1 y))
            (PartitionDiagram.coker_rel_iff.mp hcy))
      · have hmid : a.toDiagram.Rel (Sum.inl (ι (clampFin k i hi1 x)))
            (Sum.inr (ι (clampFin k i hi1 y))) :=
          a.toDiagram.rel_trans (a.toDiagram.rel_symm (PartitionDiagram.ker_rel_iff.mp hkx))
            (a.toDiagram.rel_trans hxy (a.toDiagram.rel_symm
              (PartitionDiagram.coker_rel_iff.mp hcy)))
        have h' : clampFin k i hi1 (ι (σ.symm (clampFin k i hi1 x))) =
            clampFin k i hi1 (ι (clampFin k i hi1 y)) := (Setoid.ext_iff.mp hcoker _ _).mp
              (a.toDiagram.rel_trans (a.toDiagram.rel_symm (hg_rel (clampFin k i hi1 x))) hmid)
        rwa [hclamp_ι, hclamp_ι] at h'⟩

@[simp, grind =] theorem coe_embedPermMulEquiv_apply (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (σ : Equiv.Perm (Fin i)) :
    ((embedPermMulEquiv k i hi1 hik σ : InverseSemigroup.MaximalSubgroup
      ⟨canonicalIdem k i hi1 hik, isIdempotentElem_canonicalIdem k i hi1 hik⟩) :
      PropagatingPartition (Fin k)) = embedPerm k i hi1 hik σ := rfl
end MaximalSubgroupsFin
end PropagatingPartition
end Semigroup

/-! ### 5. Steinberg Generalized Conjugacy and Trace Invariance for Finite Monoids -/
namespace Monoid
section FiniteMonoidGenConj
variable {M : Type*} [Monoid M] [Finite M]
/-- Every element `x` of a finite monoid `M` has a unique idempotent positive power $x^\omega$. -/
theorem existsUnique_idempotent_pow (x : M) :
    ∃! e : M, (∃ n : ℕ, 0 < n ∧ x ^ n = e) ∧ IsIdempotentElem e := by
  obtain ⟨e, ⟨he_mem, he_idem⟩, huniq⟩ :=
    Semigroup.existsUnique_isIdempotentElem_mem_closure_singleton (x := x) Subtype.finite
  have hiff : ∀ y : M, y ∈ Subsemigroup.closure ({x} : Set M) ↔ ∃ n : ℕ, 0 < n ∧ x ^ n = y :=
    fun y ↦ Semigroup.mem_closure_singleton_iff_exists_ppow.trans
      ⟨fun ⟨n, hn⟩ ↦ ⟨(n : ℕ), n.pos, (Semigroup.ppow_eq_pow x n).symm.trans hn⟩,
        fun ⟨n, hn_pos, hn⟩ ↦ ⟨⟨n, hn_pos⟩, (Semigroup.ppow_eq_pow x ⟨n, hn_pos⟩).trans hn⟩⟩
  exact ⟨e, ⟨(hiff e).mp he_mem, he_idem⟩, fun y ⟨hy_pow, hy_idem⟩ ↦
    huniq y ⟨(hiff y).mpr hy_pow, hy_idem⟩⟩

/-- The unique idempotent positive power $x^\omega$ of an element `x` in a finite monoid `M`. -/
noncomputable def idempotentPow (x : M) : M :=
  Classical.choose (existsUnique_idempotent_pow x).exists

lemma idempotentPow_def (x : M) :
    idempotentPow x = Classical.choose (existsUnique_idempotent_pow x).exists := rfl

/-- `idempotentPow x` is a positive natural power `x ^ n` ($n > 0$). -/
theorem exists_pos_pow_eq_idempotentPow (x : M) : ∃ n : ℕ, 0 < n ∧ x ^ n = idempotentPow x :=
  (Classical.choose_spec (existsUnique_idempotent_pow x).exists).1

/-- `idempotentPow x` is idempotent. -/
theorem isIdempotentElem_idempotentPow (x : M) : IsIdempotentElem (idempotentPow x) :=
  (Classical.choose_spec (existsUnique_idempotent_pow x).exists).2

/-- Uniqueness characterization of `Monoid.idempotentPow`. -/
theorem eq_idempotentPow_of_pow_eq {x e : M} {n : ℕ} (hn : 0 < n) (hpow : x ^ n = e)
    (he : IsIdempotentElem e) : e = idempotentPow x :=
  (existsUnique_idempotent_pow x).unique ⟨⟨n, hn, hpow⟩, he⟩
    (Classical.choose_spec (existsUnique_idempotent_pow x).exists)

@[simp, grind =] theorem idempotentPow_of_isIdempotentElem {e : M} (he : IsIdempotentElem e) :
    idempotentPow e = e := (eq_idempotentPow_of_pow_eq Nat.one_pos (pow_one e) he).symm

@[simp, grind =] theorem idempotentPow_one : idempotentPow (1 : M) = 1 :=
  idempotentPow_of_isIdempotentElem IsIdempotentElem.one

/-- `x` commutes with its idempotent power `idempotentPow x`. -/
theorem mul_idempotentPow_comm (x : M) : x * idempotentPow x = idempotentPow x * x := by
  obtain ⟨n, _, hn⟩ := exists_pos_pow_eq_idempotentPow x
  rw [← hn]; exact (Commute.refl x).pow_right n

@[simp, grind =] theorem idempotentPow_idempotentPow (x : M) :
    idempotentPow (idempotentPow x) = idempotentPow x :=
  idempotentPow_of_isIdempotentElem (isIdempotentElem_idempotentPow x)

/-- Monoid homomorphisms between finite monoids preserve `idempotentPow`. -/
theorem map_idempotentPow {N : Type*} [Monoid N] [Finite N] (f : M →* N) (x : M) :
    f (idempotentPow x) = idempotentPow (f x) := by
  obtain ⟨n, hn_pos, hn⟩ := exists_pos_pow_eq_idempotentPow x
  refine eq_idempotentPow_of_pow_eq hn_pos (by rw [← map_pow, hn]) ?_
  change f (idempotentPow x) * f (idempotentPow x) = _
  rw [← map_mul, (isIdempotentElem_idempotentPow x).eq]

/-- The group part $x^{\omega + 1} = x x^\omega$ of an element `x` in a finite monoid `M`. -/
noncomputable def groupPart (x : M) : M := x * idempotentPow x

lemma groupPart_def (x : M) : groupPart x = x * idempotentPow x := rfl

theorem groupPart_eq_idempotentPow_mul (x : M) : groupPart x = idempotentPow x * x :=
  mul_idempotentPow_comm x

@[simp, grind =] theorem groupPart_mul_idempotentPow (x : M) :
    groupPart x * idempotentPow x = groupPart x := by
  rw [groupPart_def, mul_assoc, (isIdempotentElem_idempotentPow x).eq]

@[simp, grind =] theorem idempotentPow_mul_groupPart (x : M) :
    idempotentPow x * groupPart x = groupPart x := by
  rw [groupPart_eq_idempotentPow_mul, ← mul_assoc, (isIdempotentElem_idempotentPow x).eq]

@[simp, grind =] theorem groupPart_of_isIdempotentElem {e : M} (he : IsIdempotentElem e) :
    groupPart e = e := by rw [groupPart_def, idempotentPow_of_isIdempotentElem he, he.eq]

@[simp, grind =] theorem groupPart_one : groupPart (1 : M) = 1 :=
  groupPart_of_isIdempotentElem IsIdempotentElem.one

@[simp, grind =] theorem idempotentPow_groupPart (x : M) :
    idempotentPow (groupPart x) = idempotentPow x := by
  obtain ⟨n, hn_pos, hn⟩ := exists_pos_pow_eq_idempotentPow x
  have hcomm : Commute x (idempotentPow x) := mul_idempotentPow_comm x
  have hpow_idem : ∀ k : ℕ, 0 < k → (idempotentPow x) ^ k = idempotentPow x := fun k hk ↦ by
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact pow_one _
      · rw [pow_succ, ih hm, (isIdempotentElem_idempotentPow x).eq]
  have hgn : (groupPart x) ^ n = idempotentPow x := by
    rw [groupPart_def, hcomm.mul_pow, hn, hpow_idem n hn_pos, (isIdempotentElem_idempotentPow x).eq]
  exact (eq_idempotentPow_of_pow_eq hn_pos hgn (isIdempotentElem_idempotentPow x)).symm

@[simp, grind =] theorem groupPart_groupPart (x : M) : groupPart (groupPart x) = groupPart x := by
  rw [groupPart_def, idempotentPow_groupPart, groupPart_mul_idempotentPow]

/-- Monoid homomorphisms between finite monoids preserve `groupPart`. -/
theorem map_groupPart {N : Type*} [Monoid N] [Finite N] (f : M →* N) (x : M) :
    f (groupPart x) = groupPart (f x) := by
  rw [groupPart_def, groupPart_def, map_mul, map_idempotentPow]

/-- For every `x : M`, `groupPart x` belongs to the maximal subgroup of `idempotentPow x`. -/
theorem greenH_groupPart_idempotentPow (x : M) :
    Semigroup.GreenH (groupPart x) (idempotentPow x) := by
  obtain ⟨n, hn_pos, hn⟩ := exists_pos_pow_eq_idempotentPow x
  let w : M := x ^ (n - 1) * idempotentPow x
  have hcx : Commute (idempotentPow x) (x ^ (n - 1)) :=
    (Commute.symm (mul_idempotentPow_comm x)).pow_right (n - 1)
  have hgw : groupPart x * w = idempotentPow x := by
    calc (x * idempotentPow x) * (x ^ (n - 1) * idempotentPow x)
        = (x * x ^ (n - 1)) * (idempotentPow x * idempotentPow x) := by
          rw [mul_assoc x (idempotentPow x), ← mul_assoc (idempotentPow x) (x ^ (n - 1)), hcx.eq]
          simp only [mul_assoc]
      _ = x ^ n * idempotentPow x := by
          rw [← pow_succ', show n - 1 + 1 = n by omega, (isIdempotentElem_idempotentPow x).eq]
      _ = idempotentPow x := by rw [hn, (isIdempotentElem_idempotentPow x).eq]
  have hwg : w * groupPart x = idempotentPow x := by
    calc (x ^ (n - 1) * idempotentPow x) * (x * idempotentPow x)
        = (x ^ (n - 1) * x) * (idempotentPow x * idempotentPow x) := by
          rw [mul_assoc (x ^ (n - 1)), ← mul_assoc (idempotentPow x) x,
            (mul_idempotentPow_comm x).symm]; simp only [mul_assoc]
      _ = x ^ n * idempotentPow x := by
          rw [← pow_succ, show n - 1 + 1 = n by omega, (isIdempotentElem_idempotentPow x).eq]
      _ = idempotentPow x := by rw [hn, (isIdempotentElem_idempotentPow x).eq]
  refine ⟨Semigroup.greenL_monoid_iff.mpr ⟨⟨groupPart x, groupPart_mul_idempotentPow x⟩, ⟨w, hwg⟩⟩,
    Semigroup.greenR_monoid_iff.mpr ⟨⟨groupPart x, idempotentPow_mul_groupPart x⟩, ⟨w, hgw⟩⟩⟩

/-- If `x` lies in the $\mathcal{H}$-class of an idempotent `f`, then `idempotentPow x = f`. -/
theorem idempotentPow_eq_of_greenH_isIdempotentElem {x f : M}
    (hH : Semigroup.GreenH x f) (hf : IsIdempotentElem f) : idempotentPow x = f := by
  obtain ⟨n, hn_pos, hn⟩ := exists_pos_pow_eq_idempotentPow x
  rcases Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem hf with ⟨_, _, _, _, hmul, _⟩
  have hx_mem : x ∈ Semigroup.greenHClass f := Semigroup.mem_greenHClass_iff.mpr hH
  have hpow_mem : ∀ k : ℕ, 0 < k → x ^ k ∈ Semigroup.greenHClass f := fun k hk ↦ by
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa only [zero_add, pow_one] using hx_mem
      · rw [pow_succ]; exact hmul _ (ih hm) x hx_mem
  exact Semigroup.eq_of_mem_greenHClass_of_isIdempotentElem hf (hn ▸ hpow_mem n hn_pos)
    (isIdempotentElem_idempotentPow x)

/-- If `x` lies in the $\mathcal{H}$-class of an idempotent `f`, then `groupPart x = x`. -/
theorem groupPart_eq_self_of_greenH_isIdempotentElem {x f : M}
    (hH : Semigroup.GreenH x f) (hf : IsIdempotentElem f) : groupPart x = x := by
  rw [groupPart_def, idempotentPow_eq_of_greenH_isIdempotentElem hH hf]
  exact hf.mul_eq_left_of_greenLLE hH.greenL.1

/-- **Steinberg's generalized conjugacy relation** $x \sim_M y$ on a finite monoid `M`. -/
def IsGenConj (x y : M) : Prop :=
  ∃ u v : M, u * v = idempotentPow x ∧ v * u = idempotentPow y ∧ u * groupPart y * v = groupPart x

lemma isGenConj_def (x y : M) :
    IsGenConj x y = ∃ u v : M,
      u * v = idempotentPow x ∧ v * u = idempotentPow y ∧ u * groupPart y * v = groupPart x := rfl

@[simp, grind =] theorem isGenConj_iff {x y : M} :
    IsGenConj x y ↔ ∃ u v : M,
      u * v = idempotentPow x ∧ v * u = idempotentPow y ∧ u * groupPart y * v = groupPart x :=
  Iff.rfl

/-- Normalized witness `(u', v')` for `IsGenConj x y` absorbed on both sides by `x^ω` and `y^ω`. -/
theorem IsGenConj.exists_normalized {x y : M} (h : IsGenConj x y) :
    ∃ u' v' : M, u' * v' = idempotentPow x ∧ v' * u' = idempotentPow y ∧
      idempotentPow x * u' = u' ∧ u' * idempotentPow y = u' ∧
      idempotentPow y * v' = v' ∧ v' * idempotentPow x = v' ∧
      u' * groupPart y * v' = groupPart x ∧ v' * groupPart x * u' = groupPart y := by
  obtain ⟨u, v, huv, hvu, hconj⟩ := h
  have hex : idempotentPow x * idempotentPow x = idempotentPow x :=
    (isIdempotentElem_idempotentPow x).eq
  have hey : idempotentPow y * idempotentPow y = idempotentPow y :=
    (isIdempotentElem_idempotentPow y).eq
  let u' := idempotentPow x * u * idempotentPow y; let v' := idempotentPow y * v * idempotentPow x
  have hu'v' : u' * v' = idempotentPow x := by
    calc (idempotentPow x * u * idempotentPow y) * (idempotentPow y * v * idempotentPow x)
        = idempotentPow x * u * (idempotentPow y * idempotentPow y) * v * idempotentPow x := by
          simp only [mul_assoc]
      _ = idempotentPow x * (u * (v * u) * v) * idempotentPow x := by
          rw [hey, ← hvu]; simp only [mul_assoc]
      _ = idempotentPow x * ((u * v) * (u * v)) * idempotentPow x := by simp only [mul_assoc]
      _ = idempotentPow x := by rw [huv, hex, hex, hex]
  have hv'u' : v' * u' = idempotentPow y := by
    calc (idempotentPow y * v * idempotentPow x) * (idempotentPow x * u * idempotentPow y)
        = idempotentPow y * v * (idempotentPow x * idempotentPow x) * u * idempotentPow y := by
          simp only [mul_assoc]
      _ = idempotentPow y * (v * (u * v) * u) * idempotentPow y := by
          rw [hex, ← huv]; simp only [mul_assoc]
      _ = idempotentPow y * ((v * u) * (v * u)) * idempotentPow y := by simp only [mul_assoc]
      _ = idempotentPow y := by rw [hvu, hey, hey, hey]
  have hugv : u' * groupPart y * v' = groupPart x := by
    calc (idempotentPow x * u * idempotentPow y) * groupPart y *
            (idempotentPow y * v * idempotentPow x)
        = idempotentPow x *
            (u * ((idempotentPow y * groupPart y) * idempotentPow y) * v) * idempotentPow x := by
          simp only [mul_assoc]
      _ = groupPart x := by
          rw [idempotentPow_mul_groupPart, groupPart_mul_idempotentPow, hconj,
            idempotentPow_mul_groupPart, groupPart_mul_idempotentPow]
  have hvgu : v' * groupPart x * u' = groupPart y := by
    calc v' * groupPart x * u' = (v' * u') * groupPart y * (v' * u') := by
          rw [← hugv]; simp only [mul_assoc]
      _ = groupPart y := by rw [hv'u', idempotentPow_mul_groupPart, groupPart_mul_idempotentPow]
  exact ⟨u', v', hu'v', hv'u',
    by calc idempotentPow x * (idempotentPow x * u * idempotentPow y)
          = (idempotentPow x * idempotentPow x) * u * idempotentPow y := by simp only [mul_assoc]
        _ = u' := by rw [hex],
    by change (idempotentPow x * u * idempotentPow y) * idempotentPow y = _; rw [mul_assoc, hey],
    by calc idempotentPow y * (idempotentPow y * v * idempotentPow x)
          = (idempotentPow y * idempotentPow y) * v * idempotentPow x := by simp only [mul_assoc]
        _ = v' := by rw [hey],
    by change (idempotentPow y * v * idempotentPow x) * idempotentPow x = _; rw [mul_assoc, hex],
    hugv, hvgu⟩

@[refl] theorem IsGenConj.refl (x : M) : IsGenConj x x :=
  ⟨idempotentPow x, idempotentPow x, (isIdempotentElem_idempotentPow x).eq,
    (isIdempotentElem_idempotentPow x).eq,
    by rw [idempotentPow_mul_groupPart, groupPart_mul_idempotentPow]⟩

@[symm] theorem IsGenConj.symm {x y : M} (h : IsGenConj x y) : IsGenConj y x :=
  let ⟨u', v', hu'v', hv'u', _, _, _, _, _, hvgu⟩ := h.exists_normalized
  ⟨v', u', hv'u', hu'v', hvgu⟩

theorem IsGenConj.trans {x y z : M} (hxy : IsGenConj x y) (hyz : IsGenConj y z) :
    IsGenConj x z := by
  obtain ⟨u₁, v₁, hu₁v₁, hv₁u₁, _, hu₁y, _, _, hc₁, _⟩ := hxy.exists_normalized
  obtain ⟨u₂, v₂, hu₂v₂, hv₂u₂, _, _, _, hv₂y, hc₂, _⟩ := hyz.exists_normalized
  refine ⟨u₁ * u₂, v₂ * v₁, ?_, ?_, ?_⟩
  · calc (u₁ * u₂) * (v₂ * v₁) = (u₁ * (u₂ * v₂)) * v₁ := by simp only [mul_assoc]
      _ = idempotentPow x := by rw [hu₂v₂, hu₁y, hu₁v₁]
  · calc (v₂ * v₁) * (u₁ * u₂) = (v₂ * (v₁ * u₁)) * u₂ := by simp only [mul_assoc]
      _ = idempotentPow z := by rw [hv₁u₁, hv₂y, hv₂u₂]
  · calc (u₁ * u₂) * groupPart z * (v₂ * v₁) = u₁ * (u₂ * groupPart z * v₂) * v₁ := by
          simp only [mul_assoc]
      _ = groupPart x := by rw [hc₂, hc₁]

/-- `Monoid.IsGenConj` is an equivalence relation on any finite monoid `M`. -/
theorem isGenConj_equivalence : Equivalence (IsGenConj (M := M)) :=
  ⟨IsGenConj.refl, IsGenConj.symm, IsGenConj.trans⟩

variable (M) in
/-- Setoid of Steinberg generalized conjugacy classes on a finite monoid `M`. -/
def genConjSetoid : Setoid M := ⟨IsGenConj, isGenConj_equivalence⟩

variable (M) in
lemma genConjSetoid_def : genConjSetoid M = ⟨IsGenConj, isGenConj_equivalence⟩ := rfl

@[simp, grind =] theorem genConjSetoid_rel_iff {x y : M} :
    (genConjSetoid M) x y ↔ IsGenConj x y := Iff.rfl

/-- Every element `x : M` is generalized conjugate to its group part `groupPart x`. -/
theorem isGenConj_groupPart (x : M) : IsGenConj x (groupPart x) :=
  ⟨idempotentPow x, idempotentPow x, (isIdempotentElem_idempotentPow x).eq,
    (idempotentPow_groupPart x).symm ▸ (isIdempotentElem_idempotentPow x).eq,
    by rw [groupPart_groupPart, idempotentPow_mul_groupPart, groupPart_mul_idempotentPow]⟩

/-- On a finite group `G`, Steinberg generalized conjugacy coincides with `IsConj`. -/
theorem isGenConj_iff_isConj_of_group {G : Type*} [Group G] [Finite G] {x y : G} :
    IsGenConj x y ↔ IsConj x y := by
  have hid : ∀ g : G, idempotentPow g = 1 := fun g ↦
    idempotentPow_eq_of_greenH_isIdempotentElem (Semigroup.Group.greenH g 1) IsIdempotentElem.one
  have hgp : ∀ g : G, groupPart g = g := fun g ↦ by rw [groupPart_def, hid g, mul_one]
  rw [isGenConj_iff, hid x, hid y, hgp x, hgp y, isConj_iff]
  refine ⟨fun ⟨u, v, huv, _, hc⟩ ↦ ⟨u⁻¹, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c⁻¹, c, inv_mul_cancel c, mul_inv_cancel c, by rw [← hc]; group⟩⟩
  rw [eq_inv_of_mul_eq_one_right huv] at hc
  calc u⁻¹ * x * (u⁻¹)⁻¹ = u⁻¹ * (u * y * u⁻¹) * u := by rw [hc, inv_inv]
    _ = y := by group
end FiniteMonoidGenConj

section RepresentationTrace
/-- For any finite-dimensional representation `ρ : M →* (V →ₗ[K] V)` of a finite monoid `M` over a
field `K`, `ρ x` and `ρ (groupPart x)` have equal trace. -/
theorem trace_eq_trace_groupPart {M K V : Type*} [Finite M] [Monoid M] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : M →* (V →ₗ[K] V)) (x : M) :
    LinearMap.trace K V (ρ x) = LinearMap.trace K V (ρ (groupPart x)) := by
  obtain ⟨n, hn_pos, hn⟩ := exists_pos_pow_eq_idempotentPow x
  let T : V →ₗ[K] V := ρ x; let P : V →ₗ[K] V := ρ (idempotentPow x); let Q : V →ₗ[K] V := 1 - P
  have hPP : P * P = P := by
    change ρ (idempotentPow x) * ρ (idempotentPow x) = _
    rw [← map_mul, (isIdempotentElem_idempotentPow x).eq]
  have hTP : Commute T P := by
    change ρ x * ρ (idempotentPow x) = _; rw [← map_mul, ← map_mul, mul_idempotentPow_comm]
  have hQQ : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hPP, sub_self, sub_zero]
  have hQn : ∀ k : ℕ, 0 < k → Q ^ k = Q := fun k hk ↦ by
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact pow_one Q
      · rw [pow_succ, ih hm, hQQ]
  have hTQ : Commute T Q := (Commute.one_right T).sub_right hTP
  have hnil : IsNilpotent (T * Q) := ⟨n, by
    rw [hTQ.mul_pow, hQn n hn_pos]; change ρ x ^ n * (1 - P) = 0; rw [← map_pow, hn]
    change P * (1 - P) = 0; rw [mul_sub, mul_one, hPP, sub_self]⟩
  let b := Module.Free.chooseBasis K V
  have hmat_nil : IsNilpotent (LinearMap.toMatrix b b (T * Q)) :=
    let ⟨m, hm⟩ := hnil
    ⟨m, by change (LinearMap.toMatrixAlgEquiv b (T * Q)) ^ m = 0; rw [← map_pow, hm, map_zero]⟩
  have htr_zero : LinearMap.trace K V (T * Q) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K b (T * Q)]
    exact isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hmat_nil)
  have hdecomp : T = ρ (groupPart x) + T * Q := by
    change T = ρ (x * idempotentPow x) + T * (1 - P); rw [map_mul, mul_sub, mul_one, add_sub_cancel]
  rw [show ρ x = T from rfl, hdecomp, map_add, htr_zero, add_zero]

/-- **Character trace invariance under generalized conjugacy**: if `Monoid.IsGenConj x y` in a
finite monoid `M`, then `LinearMap.trace K V (ρ x) = LinearMap.trace K V (ρ y)`. -/
theorem trace_eq_of_isGenConj {M K V : Type*} [Finite M] [Monoid M] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : M →* (V →ₗ[K] V))
    {x y : M} (h : IsGenConj x y) :
    LinearMap.trace K V (ρ x) = LinearMap.trace K V (ρ y) := by
  obtain ⟨u, v, _, hvu, hconj⟩ := h
  rw [trace_eq_trace_groupPart ρ x, trace_eq_trace_groupPart ρ y, ← hconj, map_mul ρ, map_mul ρ,
    LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul ρ, ← map_mul ρ, hvu,
    idempotentPow_mul_groupPart]
end RepresentationTrace
end Monoid

/-! ### 6. Steinberg Proposition 7.4 for Finite Inverse Monoids -/
namespace InverseSemigroup
section SteinbergGenConj
variable {M : Type*} [InverseMonoid M] [Finite M]
/-- Conjugacy inside `MaximalSubgroup e` implies Steinberg generalized conjugacy in `M`. -/
theorem isGenConj_of_isConj_maximalSubgroup {e : Semigroup.IdempotentPoset M}
    {g₁ g₂ : MaximalSubgroup e} (h : IsConj g₁ g₂) :
    Monoid.IsGenConj (g₁ : M) (g₂ : M) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h.symm
  refine ⟨(c : M), ((c⁻¹ : MaximalSubgroup e) : M), ?_, ?_, ?_⟩
  · rw [Monoid.idempotentPow_eq_of_greenH_isIdempotentElem g₁.2 e.isIdempotent,
      ← MaximalSubgroup.coe_mul, mul_inv_cancel, MaximalSubgroup.coe_one]
  · rw [Monoid.idempotentPow_eq_of_greenH_isIdempotentElem g₂.2 e.isIdempotent,
      ← MaximalSubgroup.coe_mul, inv_mul_cancel, MaximalSubgroup.coe_one]
  · rw [Monoid.groupPart_eq_self_of_greenH_isIdempotentElem g₁.2 e.isIdempotent,
      Monoid.groupPart_eq_self_of_greenH_isIdempotentElem g₂.2 e.isIdempotent]
    exact congrArg Subtype.val hc

/-- **Steinberg's Proposition 7.4**: for any finite inverse monoid `M` and complete irredundant
family `e : ι → M` of idempotent $\mathcal{J}$-class representatives, generalized conjugacy classes
`Quotient (Monoid.genConjSetoid M)` correspond bijectively to
`(i : ι) × ConjClasses (InverseSemigroup.MaximalSubgroup ⟨e i, he i⟩)`. -/
noncomputable def genConjQuotientEquivSigmaConjClasses {ι : Type*} {e : ι → M}
    (he : ∀ i : ι, IsIdempotentElem (e i))
    (hdisj : ∀ ⦃i j : ι⦄, Semigroup.GreenJ (e i) (e j) → i = j)
    (hcov : ∀ f : M, IsIdempotentElem f → ∃ i : ι, Semigroup.GreenJ f (e i)) :
    Quotient (Monoid.genConjSetoid M) ≃
      (i : ι) × ConjClasses (MaximalSubgroup ⟨e i, he i⟩) :=
  (Equiv.ofBijective
    (fun (p : (i : ι) × ConjClasses (MaximalSubgroup ⟨e i, he i⟩)) ↦
      Quotient.lift (fun g : MaximalSubgroup ⟨e p.1, he p.1⟩ ↦
          Quotient.mk (Monoid.genConjSetoid M) (g : M))
        (fun _ _ h ↦ Quotient.sound (isGenConj_of_isConj_maximalSubgroup h)) p.2)
    ⟨by
      rintro ⟨i, C₁⟩ ⟨j, C₂⟩ hEq
      obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep C₁; obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep C₂
      have hgen : Monoid.IsGenConj (g₁ : M) (g₂ : M) := Quotient.exact hEq
      obtain ⟨u', v', hu'v', hv'u', hlu', hru', hlv', hrv', hugv, _⟩ := hgen.exists_normalized
      rw [Monoid.idempotentPow_eq_of_greenH_isIdempotentElem g₁.2 (he i)] at hu'v' hlu' hrv'
      rw [Monoid.idempotentPow_eq_of_greenH_isIdempotentElem g₂.2 (he j)] at hv'u' hru' hlv'
      rw [Monoid.groupPart_eq_self_of_greenH_isIdempotentElem g₁.2 (he i),
        Monoid.groupPart_eq_self_of_greenH_isIdempotentElem g₂.2 (he j)] at hugv
      change u' * v' = e i at hu'v'; change v' * u' = e j at hv'u'
      change e i * u' = u' at hlu'; change u' * e j = u' at hru'
      change e j * v' = v' at hlv'; change v' * e i = v' at hrv'
      have hJ : Semigroup.GreenJ (e i) (e j) := Semigroup.greenJ_monoid_iff.mpr
        ⟨⟨u', v', by rw [hru', hu'v']⟩, ⟨v', u', by rw [hrv', hv'u']⟩⟩
      obtain rfl : i = j := hdisj hJ
      refine congrArg (Sigma.mk i) (ConjClasses.mk_eq_mk_iff_isConj.mpr ?_)
      let uG : MaximalSubgroup ⟨e i, he i⟩ := ⟨u',
        ⟨Semigroup.greenL_monoid_iff.mpr ⟨⟨u', hru'⟩, ⟨v', hv'u'⟩⟩,
         Semigroup.greenR_monoid_iff.mpr ⟨⟨u', hlu'⟩, ⟨v', hu'v'⟩⟩⟩⟩
      let vG : MaximalSubgroup ⟨e i, he i⟩ := ⟨v',
        ⟨Semigroup.greenL_monoid_iff.mpr ⟨⟨v', hrv'⟩, ⟨u', hu'v'⟩⟩,
         Semigroup.greenR_monoid_iff.mpr ⟨⟨v', hlv'⟩, ⟨u', hv'u'⟩⟩⟩⟩
      have hv_inv : vG = uG⁻¹ := eq_inv_of_mul_eq_one_right (MaximalSubgroup.ext hu'v')
      have hconj' : uG * g₂ * vG = g₁ := MaximalSubgroup.ext hugv
      rw [hv_inv] at hconj'; exact isConj_iff.mpr ⟨uG⁻¹, by rw [← hconj']; group⟩,
    by
      intro q; induction q using Quotient.inductionOn with | _ x =>
      let f : M := Monoid.idempotentPow x
      have hf : IsIdempotentElem f := Monoid.isIdempotentElem_idempotentPow x
      let g : MaximalSubgroup ⟨f, hf⟩ :=
        ⟨Monoid.groupPart x, Monoid.greenH_groupPart_idempotentPow x⟩
      obtain ⟨i, hJ⟩ := hcov f hf
      obtain ⟨c, hcf, hce⟩ := (greenD_idempotents_iff hf (he i)).mp
        (Semigroup.isStable_of_finite.greenD_iff_greenJ.mpr hJ)
      let g' : MaximalSubgroup ⟨e i, he i⟩ := maximalSubgroupConjEquiv c hcf hce g
      refine ⟨⟨i, ConjClasses.mk g'⟩, Quotient.sound ((Monoid.isGenConj_groupPart x).trans ?_).symm⟩
      refine ⟨c, star c,
        (Monoid.idempotentPow_eq_of_greenH_isIdempotentElem g.2 hf).symm ▸ hcf,
        (Monoid.idempotentPow_eq_of_greenH_isIdempotentElem g'.2 (he i)).symm ▸ hce, ?_⟩
      rw [Monoid.groupPart_eq_self_of_greenH_isIdempotentElem g.2 hf,
        Monoid.groupPart_eq_self_of_greenH_isIdempotentElem g'.2 (he i),
        maximalSubgroupConjEquiv_apply]
      calc c * (star c * (g : M) * c) * star c
          = (c * star c) * (g : M) * (c * star c) := by simp only [mul_assoc]
        _ = (g : M) := by rw [hcf, g.idempotent_mul_coe, g.coe_mul_idempotent]⟩).symm

@[simp, grind =] theorem genConjQuotientEquivSigmaConjClasses_symm_mk {ι : Type*} {e : ι → M}
    (he : ∀ i : ι, IsIdempotentElem (e i))
    (hdisj : ∀ ⦃i j : ι⦄, Semigroup.GreenJ (e i) (e j) → i = j)
    (hcov : ∀ f : M, IsIdempotentElem f → ∃ i : ι, Semigroup.GreenJ f (e i))
    (i : ι) (g : MaximalSubgroup ⟨e i, he i⟩) :
    (genConjQuotientEquivSigmaConjClasses he hdisj hcov).symm ⟨i, ConjClasses.mk g⟩ =
      Quotient.mk (Monoid.genConjSetoid M) (g : M) := rfl

/-- Forward characterization of `InverseSemigroup.genConjQuotientEquivSigmaConjClasses`. -/
theorem genConjQuotientEquivSigmaConjClasses_mk_eq_iff {ι : Type*} {e : ι → M}
    (he : ∀ i : ι, IsIdempotentElem (e i))
    (hdisj : ∀ ⦃i j : ι⦄, Semigroup.GreenJ (e i) (e j) → i = j)
    (hcov : ∀ f : M, IsIdempotentElem f → ∃ i : ι, Semigroup.GreenJ f (e i))
    {x : M} {i : ι} {g : MaximalSubgroup ⟨e i, he i⟩} :
    genConjQuotientEquivSigmaConjClasses he hdisj hcov
        (Quotient.mk (Monoid.genConjSetoid M) x) = ⟨i, ConjClasses.mk g⟩ ↔
      Monoid.IsGenConj x (g : M) := by
  rw [← Equiv.eq_symm_apply, genConjQuotientEquivSigmaConjClasses_symm_mk,
    Quotient.eq, Monoid.genConjSetoid_rel_iff]
end SteinbergGenConj
end InverseSemigroup

/-! ### 7. Generalized Conjugacy of $\mathrm{PP}_k$ and Separation Witnesses on `Fin 3` -/
namespace Semigroup.PropagatingPartition
section GenConjPPk
/-- Bijection on conjugacy classes induced by a group isomorphism `φ : G ≃* H`. -/
def conjClassesMulEquiv {G H : Type*} [Group G] [Group H] (φ : G ≃* H) :
    ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map φ.toMonoidHom
  invFun := ConjClasses.map φ.symm.toMonoidHom
  left_inv C := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    change ConjClasses.mk (φ.symm (φ g)) = ConjClasses.mk g; rw [φ.symm_apply_apply]
  right_inv D := by
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep D
    change ConjClasses.mk (φ (φ.symm h)) = ConjClasses.mk h; rw [φ.apply_symm_apply]

/-- For $k \ge 1$, the generalized conjugacy classes of `PropagatingPartition (Fin k)` are in
canonical bijection with `(r : Fin k) × ConjClasses (Equiv.Perm (Fin (r.1 + 1)))`. -/
noncomputable def genConjQuotientEquivSigmaPermConjClasses (k : ℕ) (hk : 1 ≤ k) :
    Quotient (Monoid.genConjSetoid (PropagatingPartition (Fin k))) ≃
      (r : Fin k) × ConjClasses (Equiv.Perm (Fin (r.1 + 1))) :=
  let e : Fin k → PropagatingPartition (Fin k) :=
    fun r ↦ canonicalIdem k (r.1 + 1) (Nat.succ_pos r.1) (Nat.succ_le_of_lt r.2)
  have he : ∀ r : Fin k, IsIdempotentElem (e r) :=
    fun r ↦ isIdempotentElem_canonicalIdem k (r.1 + 1) (Nat.succ_pos r.1) (Nat.succ_le_of_lt r.2)
  have hdisj : ∀ ⦃r s : Fin k⦄, GreenJ (e r) (e s) → r = s := fun r s hJ ↦ by
    have hnum := greenJ_iff_numBlocks_eq.mp hJ
    rw [numBlocks_canonicalIdem, numBlocks_canonicalIdem] at hnum; exact Fin.ext (Nat.succ.inj hnum)
  have hcov : ∀ f : PropagatingPartition (Fin k), IsIdempotentElem f →
      ∃ r : Fin k, GreenJ f (e r) := fun f _ ↦ by
    have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hf1 : 1 ≤ f.numBlocks := one_le_numBlocks f
    have hfk : f.numBlocks ≤ k := by simpa only [Fintype.card_fin] using numBlocks_le_card f
    exact ⟨⟨f.numBlocks - 1, by omega⟩,
      greenJ_iff_numBlocks_eq.mpr (by rw [numBlocks_canonicalIdem]; dsimp; omega)⟩
  (InverseSemigroup.genConjQuotientEquivSigmaConjClasses he hdisj hcov).trans
    (Equiv.sigmaCongrRight fun r ↦ conjClassesMulEquiv
      (embedPermMulEquiv k (r.1 + 1) (Nat.succ_pos r.1) (Nat.succ_le_of_lt r.2)).symm)

/-- Evaluating `(genConjQuotientEquivSigmaPermConjClasses k hk).symm` on `⟨r, ConjClasses.mk σ⟩`
yields the generalized conjugacy class of `embedPerm k (r.1 + 1) _ _ σ`. -/
theorem genConjQuotientEquivSigmaPermConjClasses_symm_mk (k : ℕ) (hk : 1 ≤ k) (r : Fin k)
    (σ : Equiv.Perm (Fin (r.1 + 1))) :
    (genConjQuotientEquivSigmaPermConjClasses k hk).symm ⟨r, ConjClasses.mk σ⟩ =
      Quotient.mk (Monoid.genConjSetoid (PropagatingPartition (Fin k)))
        (embedPerm k (r.1 + 1) (Nat.succ_pos r.1) (Nat.succ_le_of_lt r.2) σ) :=
  congrArg (Quotient.mk _)
    (coe_embedPermMulEquiv_apply k (r.1 + 1) (Nat.succ_pos r.1) (Nat.succ_le_of_lt r.2) σ)

end GenConjPPk

section Fin3Witnesses
private abbrev fin3E1 : PropagatingPartition (Fin 3) := canonicalIdem 3 1 (by omega) (by omega)

private abbrev fin3E2 : PropagatingPartition (Fin 3) := canonicalIdem 3 2 (by omega) (by omega)

private def fin3AsymLabel : Fin 3 ⊕ Fin 3 → Bool
  | Sum.inl 0 => false | Sum.inl _ => true | Sum.inr 2 => true | Sum.inr _ => false

private def fin3Asym : PropagatingPartition (Fin 3) where
  toDiagram := ⟨Setoid.ker fin3AsymLabel⟩
  isPropagating := by
    refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · fin_cases x
      exacts [PartitionDiagram.mem_dom_iff.mpr ⟨0, rfl⟩,
        PartitionDiagram.mem_dom_iff.mpr ⟨2, rfl⟩, PartitionDiagram.mem_dom_iff.mpr ⟨2, rfl⟩]
    · fin_cases y
      exacts [PartitionDiagram.mem_codom_iff.mpr ⟨0, rfl⟩,
        PartitionDiagram.mem_codom_iff.mpr ⟨0, rfl⟩, PartitionDiagram.mem_codom_iff.mpr ⟨1, rfl⟩]

private lemma greenR_fin3E2_fin3Asym : GreenR fin3E2 fin3Asym :=
  greenR_iff.mpr (Setoid.ext fun x y ↦ by
    change clampFin 3 2 (by omega) x = clampFin 3 2 (by omega) y ↔
      fin3AsymLabel (Sum.inl x) = fin3AsymLabel (Sum.inl y)
    fin_cases x <;> fin_cases y <;> decide)

/-- `PropagatingPartition (Fin 3)` is nontrivial. -/
theorem nontrivial_fin3 : Nontrivial (PropagatingPartition (Fin 3)) :=
  ⟨⟨fin3E1, fin3E2, fun h ↦ by
    have hnum := congrArg numBlocks h
    dsimp only [fin3E1, fin3E2] at hnum
    rw [numBlocks_canonicalIdem, numBlocks_canonicalIdem] at hnum; omega⟩⟩

/-- `PropagatingPartition (Fin 3)` is non-commutative (`a * b ≠ b * a`), even though its idempotents
commute. -/
theorem exists_not_comm_fin3 : ∃ a b : PropagatingPartition (Fin 3), a * b ≠ b * a := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨embedPerm 3 3 (by omega) (by omega) σ, embedPerm 3 3 (by omega) (by omega) τ, fun h ↦ ?_⟩
  have hστ : σ * τ = τ * σ := embedPerm_injective 3 3 (by omega) (by omega)
    ((embedPerm_mul 3 3 (by omega) (by omega) σ τ).trans
      (h.trans (embedPerm_mul 3 3 (by omega) (by omega) τ σ).symm))
  exact absurd (congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hστ) (by decide)

/-- Witness of $\mathcal{R}$-related elements in `PropagatingPartition (Fin 3)` that are not
$\mathcal{L}$-related (hence `PropagatingPartition (Fin 3)` is not a Clifford semigroup). -/
theorem exists_greenR_not_greenL_fin3 :
    ∃ a b : PropagatingPartition (Fin 3), GreenR a b ∧ ¬ GreenL a b := by
  refine ⟨fin3E2, fin3Asym, greenR_fin3E2_fin3Asym, fun hL ↦ ?_⟩
  have hc : clampFin 3 2 (by omega) 0 = clampFin 3 2 (by omega) 1 ↔
      fin3AsymLabel (Sum.inr 0) = fin3AsymLabel (Sum.inr 1) :=
    Setoid.ext_iff.mp (greenL_iff.mp hL) 0 1
  exact absurd (hc.mpr rfl) (by decide)

/-- Separation witness on `PropagatingPartition (Fin 3)`: there exist generalized conjugate elements
`a, b` that lie in distinct $\mathcal{J}$-classes (`¬ GreenJ a b`), together with non-conjugate
idempotents (`¬ Monoid.IsGenConj e₁ e₂`). -/
theorem exists_isGenConj_not_greenJ_fin3 :
    (∃ a b : PropagatingPartition (Fin 3), Monoid.IsGenConj a b ∧ ¬ GreenJ a b) ∧
      ∃ e₁ e₂ : PropagatingPartition (Fin 3), ¬ Monoid.IsGenConj e₁ e₂ := by
  refine ⟨⟨fin3Asym, fin3E1, ?_, ?_⟩, ⟨fin3E1, fin3E2, fun h12 ↦ ?_⟩⟩
  · have hsq : fin3Asym ^ 2 = fin3E1 := by
      rw [sq]; refine ext_rel_iff.mpr fun u v ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · dsimp only [fin3E1]; rw [canonicalIdem_rel_iff]; exact Fin.ext (by omega)
      · let d := fin3Asym.toDiagram; let P := PartitionDiagram.prodGraphSetoid d d
        have h0_10 : P (0, 0) (1, 0) :=
          PartitionDiagram.le_prodUpper d d (x := Sum.inl 0) (y := Sum.inr 0) rfl
        have h0_11 : P (0, 0) (1, 1) :=
          PartitionDiagram.le_prodUpper d d (x := Sum.inl 0) (y := Sum.inr 1) rfl
        have h1_12 : P (1, 1) (1, 2) :=
          PartitionDiagram.le_prodLower d d (x := Sum.inl 1) (y := Sum.inl 2) rfl
        have hall : ∀ w : Fin 3 ⊕ Fin 3, P (Sum.elim (0, ·) (2, ·) w) (0, 0) := by
          rintro (x | y)
          · fin_cases x
            exacts [P.refl' _, P.symm' (P.trans' h0_11 (P.trans' h1_12 (P.symm'
              (PartitionDiagram.le_prodUpper d d (x := Sum.inl 1) (y := Sum.inr 2) rfl)))),
              P.symm' (P.trans' h0_11 (P.trans' h1_12 (P.symm'
                (PartitionDiagram.le_prodUpper d d (x := Sum.inl 2) (y := Sum.inr 2) rfl))))]
          · fin_cases y
            exacts [P.symm' (P.trans' h0_10
                (PartitionDiagram.le_prodLower d d (x := Sum.inl 0) (y := Sum.inr 0) rfl)),
              P.symm' (P.trans' h0_10
                (PartitionDiagram.le_prodLower d d (x := Sum.inl 0) (y := Sum.inr 1) rfl)),
              P.symm' (P.trans' h0_11
                (PartitionDiagram.le_prodLower d d (x := Sum.inl 1) (y := Sum.inr 2) rfl))]
        exact P.trans' (hall u) (P.symm' (hall v))
    have hid : Monoid.idempotentPow fin3Asym = fin3E1 := (Monoid.eq_idempotentPow_of_pow_eq
      (by omega : 0 < 2) hsq (isIdempotentElem_canonicalIdem 3 1 (by omega) (by omega))).symm
    have hH : GreenH (Monoid.groupPart fin3Asym)
        (⟨fin3E1, isIdempotentElem_canonicalIdem 3 1 (by omega) (by omega)⟩ :
          IdempotentPoset (PropagatingPartition (Fin 3))).val := by
      change GreenH (Monoid.groupPart fin3Asym) fin3E1
      rw [← hid]; exact Monoid.greenH_groupPart_idempotentPow fin3Asym
    let gSub : InverseSemigroup.MaximalSubgroup
        ⟨fin3E1, isIdempotentElem_canonicalIdem 3 1 (by omega) (by omega)⟩ :=
      ⟨Monoid.groupPart fin3Asym, hH⟩
    have hg1 : gSub = 1 :=
      (embedPermMulEquiv 3 1 (by omega) (by omega)).symm.injective (Subsingleton.elim _ _)
    have hgp : Monoid.groupPart fin3Asym = fin3E1 := congrArg Subtype.val hg1
    exact hgp ▸ Monoid.isGenConj_groupPart fin3Asym
  · intro hJ
    have hnum := greenJ_iff_numBlocks_eq.mp (greenR_fin3E2_fin3Asym.greenD.greenJ.trans hJ)
    dsimp only [fin3E1, fin3E2] at hnum
    rw [numBlocks_canonicalIdem, numBlocks_canonicalIdem] at hnum; omega
  · rcases h12 with ⟨u, v, huv, hvu, _⟩
    dsimp only [fin3E1] at huv; dsimp only [fin3E2] at hvu
    rw [Monoid.idempotentPow_of_isIdempotentElem
      (isIdempotentElem_canonicalIdem 3 1 (by omega) (by omega))] at huv
    rw [Monoid.idempotentPow_of_isIdempotentElem
      (isIdempotentElem_canonicalIdem 3 2 (by omega) (by omega))] at hvu
    have he2 : fin3E2 = (v * fin3E1) * u := by
      calc fin3E2 = fin3E2 * fin3E2 :=
            (isIdempotentElem_canonicalIdem 3 2 (by omega) (by omega)).eq.symm
        _ = (v * u) * (v * u) := by dsimp only [fin3E2]; rw [hvu]
        _ = (v * (u * v)) * u := by simp only [mul_assoc]
        _ = (v * fin3E1) * u := by dsimp only [fin3E1]; rw [huv]
    have hle : fin3E2.numBlocks ≤ fin3E1.numBlocks := by
      rw [he2]; exact le_trans (numBlocks_mul_le_left _ u) (numBlocks_mul_le_right v _)
    dsimp only [fin3E1, fin3E2] at hle
    rw [numBlocks_canonicalIdem, numBlocks_canonicalIdem] at hle; omega
end Fin3Witnesses
end Semigroup.PropagatingPartition
