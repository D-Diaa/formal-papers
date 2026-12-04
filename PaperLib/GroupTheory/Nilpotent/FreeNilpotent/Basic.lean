module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Quotient.Hopfian
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import PaperLib.NumberTheory.ExponentialSum.TwoStepNilpotent.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Free Nilpotent Groups, Universal Property, and Finite Simple-Commutator Presentations

Free nilpotent groups `PaperLib.Group.FreeNilpotent X c := FreeGroup X ⧸ γ_c(FreeGroup X)` of
nilpotency class at most `c` over an arbitrary generator type `X`, their universal property among
groups of nilpotency class at most `c`, nilpotency, finite generation, Hirsch residual finiteness,
Mal'cev Hopficity, Noetherian subgroup lattices (`WellFoundedGT`), finite simple-commutator
presentations via `PaperLib.FreeGroup.simpleNilpotentRelators`, exact nilpotency class computation
in rank at least `2`, and the rank-two class-two surjection onto `TauCeti.HeisenbergGroup ℤ` versus
abelian `PaperLib.Group.FreeNilpotent (Fin 1) 2`.

## Main definitions

* `PaperLib.FreeGroup.simpleNilpotentRelators`: the `(c + 1)`-fold simple left-normed commutator
  relators on generators of `FreeGroup X`.
* `PaperLib.Group.FreeNilpotent`, `PaperLib.Group.FreeNilpotent.mk`,
  `PaperLib.Group.FreeNilpotent.of`, `PaperLib.Group.FreeNilpotent.lift`,
  `PaperLib.Group.FreeNilpotent.liftEquiv`: free nilpotent groups and their universal property.
* `PaperLib.Group.FreeNilpotent.equivPresentedGroup`: canonical isomorphism with
  `PresentedGroup (PaperLib.FreeGroup.simpleNilpotentRelators X c)`.
* `PaperLib.Group.FreeNilpotent.mulEquivFreeGroupOfSubsingleton`,
  `PaperLib.Group.FreeNilpotent.mulEquivIntOfUnique`,
  `PaperLib.Group.FreeNilpotent.heisenbergHom`: rank-one identifications and surjection onto
  `TauCeti.HeisenbergGroup ℤ`.

## Main results

* `PaperLib.Group.lowerCentralSeries_eq_bot_of_closure_range_eq_top`,
  `PaperLib.FreeGroup.finite_simpleNilpotentRelators`,
  `PaperLib.FreeGroup.normalClosure_simpleNilpotentRelators`,
  `PaperLib.Group.verbalSubgroup_singleton_nilpotentWord_freeGroup`: finite simple-commutator
  generation of `γ_c(FreeGroup X)` and identification with the verbal subgroup of
  `FreeGroup.nilpotentWord c`.
* `PaperLib.Group.FreeNilpotent.lowerCentralSeries_top_eq_bot`,
  `PaperLib.Group.FreeNilpotent.instIsNilpotent`,
  `PaperLib.Group.FreeNilpotent.nilpotencyClass_le`,
  `PaperLib.Group.FreeNilpotent.instFG`,
  `PaperLib.Group.FreeNilpotent.instResiduallyFinite`,
  `PaperLib.Group.FreeNilpotent.instWellFoundedGT`,
  `PaperLib.Group.FreeNilpotent.instIsHopfian`,
  `PaperLib.Group.FreeNilpotent.satisfiesIdentity_nilpotentWord`: structural and finiteness
  properties of free nilpotent groups.
* `PaperLib.Group.FreeNilpotent.nilpotencyClass_eq`,
  `PaperLib.Group.FreeNilpotent.heisenbergHom_surjective`,
  `PaperLib.Group.FreeNilpotent.infinite_fin_two_two`,
  `PaperLib.Group.FreeNilpotent.not_isMulCommutative_fin_two_two`,
  `PaperLib.Group.FreeNilpotent.nilpotencyClass_fin_two_two`,
  `PaperLib.Group.FreeNilpotent.isMulCommutative_fin_one`,
  `PaperLib.Group.FreeNilpotent.nilpotencyClass_fin_one_two`: exact nilpotency class computation in
  rank at least `2` and rank-two versus rank-one contrasts.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer-Verlag, New York, 1996. DOI: `10.1007/978-1-4419-8594-1`, ISBN: `978-0-387-94461-6`.
* D. Segal, *Polycyclic Groups*, Cambridge Tracts in Mathematics 82, Cambridge University Press,
  Cambridge, 1983. DOI: `10.1017/cbo9780511565953`, ISBN: `0-521-24146-4`.
* K. A. Hirsch, *On Infinite Soluble Groups (III)*, Proc. London Math. Soc. (2) 49 (1946), 184–194.
  DOI: `10.1112/plms/s2-49.3.184`.
-/

public section

open scoped commutatorElement

namespace PaperLib

/-! ### Simple Commutator Relators and Lower Central Series -/

namespace FreeGroup

/-- The set of `(c + 1)`-fold simple left-normed commutator words in the free generators
`FreeGroup.of x` (`x : X`), representing the defining relations for nilpotency of class at most
`c`. -/
def simpleNilpotentRelators (X : Type*) (c : ℕ) : Set (_root_.FreeGroup X) :=
  Set.range fun g : Fin (c + 1) → X ↦
    _root_.FreeGroup.evalWord (_root_.FreeGroup.nilpotentWord c) (_root_.FreeGroup.of ∘ g)

/-- A word `w : FreeGroup X` belongs to `PaperLib.FreeGroup.simpleNilpotentRelators X c` if and
only if it is the evaluation of `FreeGroup.nilpotentWord c` on some `(c + 1)`-tuple of
generators. -/
theorem mem_simpleNilpotentRelators_iff {X : Type*} {c : ℕ} {w : _root_.FreeGroup X} :
    w ∈ simpleNilpotentRelators X c ↔
      ∃ g : Fin (c + 1) → X,
        _root_.FreeGroup.evalWord (_root_.FreeGroup.nilpotentWord c) (_root_.FreeGroup.of ∘ g) =
          w :=
  Iff.rfl

/-- Whenever the generator alphabet `X` is finite, `PaperLib.FreeGroup.simpleNilpotentRelators X c`
is a finite set of relators. -/
theorem finite_simpleNilpotentRelators (X : Type*) (c : ℕ) [Finite X] :
    (simpleNilpotentRelators X c).Finite :=
  Set.finite_range _

end FreeGroup

namespace Group

/-- A group `G` generated by the range of `f : X → G` satisfies `(⊤ : Subgroup G).lowerCentralSeries
c = ⊥` whenever all `(c + 1)`-fold simple left-normed commutators of elements in the range of `f`
vanish. -/
theorem lowerCentralSeries_eq_bot_of_closure_range_eq_top {X : Type*} :
    ∀ (c : ℕ) {G : Type*} [Group G] {f : X → G},
      Subgroup.closure (Set.range f) = ⊤ →
      (∀ g : Fin (c + 1) → X, FreeGroup.evalWord (FreeGroup.nilpotentWord c) (f ∘ g) = 1) →
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥
  | 0, G, _, f, hf, hrel => by
    have hle : Subgroup.closure (Set.range f) ≤ ⊥ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      simpa using hrel fun _ ↦ x
    rw [hf] at hle
    simpa using le_bot_iff.mp hle
  | c + 1, G, _, f, hf, hrel => by
    have hcent : ∀ h : Fin (c + 1) → X,
        FreeGroup.evalWord (FreeGroup.nilpotentWord c) (f ∘ h) ∈ Subgroup.center G := by
      intro h
      let z : G := FreeGroup.evalWord (FreeGroup.nilpotentWord c) (f ∘ h)
      have hcz : Subgroup.closure (Set.range f) ≤ Subgroup.centralizer {z} := by
        rw [Subgroup.closure_le]
        rintro _ ⟨x, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        rintro _ rfl
        have hsnoc := hrel (Fin.snoc h x)
        rw [FreeGroup.evalWord_nilpotentWord_succ] at hsnoc
        have hcast : (f ∘ Fin.snoc h x) ∘ Fin.castSucc = f ∘ h := by
          funext i
          simp [Function.comp_apply]
        have hlast : (f ∘ Fin.snoc h x) (Fin.last (c + 1)) = f x := by
          simp [Function.comp_apply]
        rw [hcast, hlast, commutatorElement_eq_one_iff_mul_comm] at hsnoc
        exact hsnoc
      rw [hf, top_le_iff] at hcz
      exact Subgroup.mem_center_iff.mpr fun y ↦
        (Subgroup.mem_centralizer_iff.mp (hcz ▸ Subgroup.mem_top y) z rfl).symm
    let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
    have hπ_closure : Subgroup.closure (Set.range (π ∘ f)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hf,
        Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _)]
    have hπ_rel : ∀ g : Fin (c + 1) → X,
        FreeGroup.evalWord (FreeGroup.nilpotentWord c) ((π ∘ f) ∘ g) = 1 := by
      intro g
      rw [Function.comp_assoc, ← FreeGroup.map_evalWord, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact hcent g
    have hQ : (⊤ : Subgroup (G ⧸ Subgroup.center G)).lowerCentralSeries c = ⊥ :=
      lowerCentralSeries_eq_bot_of_closure_range_eq_top c hπ_closure hπ_rel
    have hle : (⊤ : Subgroup G).lowerCentralSeries c ≤ Subgroup.center G := by
      rw [← QuotientGroup.ker_mk' (Subgroup.center G), ← Subgroup.map_eq_bot_iff]
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _)]
      exact hQ
    exact (⊤ : Subgroup G).lowerCentralSeries_succ_eq_bot hle

end Group

namespace FreeGroup

/-- The normal closure of `PaperLib.FreeGroup.simpleNilpotentRelators X c` in `FreeGroup X`
coincides with the `c`-th term `(⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c` of the lower
central series. -/
theorem normalClosure_simpleNilpotentRelators (X : Type*) (c : ℕ) :
    Subgroup.normalClosure (simpleNilpotentRelators X c) =
      (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c := by
  refine le_antisymm ?_ ?_
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨g, rfl⟩
    exact _root_.FreeGroup.evalWord_nilpotentWord_mem_lowerCentralSeries
      (_root_.FreeGroup X) c (_root_.FreeGroup.of ∘ g)
  · let N : Subgroup (_root_.FreeGroup X) := Subgroup.normalClosure (simpleNilpotentRelators X c)
    let π : _root_.FreeGroup X →* _root_.FreeGroup X ⧸ N := QuotientGroup.mk' N
    have hcl : Subgroup.closure (Set.range (π ∘ _root_.FreeGroup.of)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, _root_.FreeGroup.closure_range_of,
        Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)]
    have hrel : ∀ g : Fin (c + 1) → X,
        _root_.FreeGroup.evalWord (_root_.FreeGroup.nilpotentWord c)
          ((π ∘ _root_.FreeGroup.of) ∘ g) = 1 := by
      intro g
      rw [Function.comp_assoc, ← _root_.FreeGroup.map_evalWord, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨g, rfl⟩
    have hQ : (⊤ : Subgroup (_root_.FreeGroup X ⧸ N)).lowerCentralSeries c = ⊥ :=
      Group.lowerCentralSeries_eq_bot_of_closure_range_eq_top c hcl hrel
    have hker : π.ker = Subgroup.normalClosure (simpleNilpotentRelators X c) :=
      QuotientGroup.ker_mk' N
    rw [← hker, ← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)]
    exact hQ

end FreeGroup

namespace Group

/-- In any free group `FreeGroup X`, the verbal subgroup generated by `FreeGroup.nilpotentWord c`
coincides with the normal closure of the simple generator commutators
`PaperLib.FreeGroup.simpleNilpotentRelators X c`. -/
theorem verbalSubgroup_singleton_nilpotentWord_freeGroup (X : Type*) (c : ℕ) :
    _root_.Group.verbalSubgroup (_root_.FreeGroup X) {_root_.FreeGroup.nilpotentWord c} =
      Subgroup.normalClosure (FreeGroup.simpleNilpotentRelators X c) :=
  (_root_.Group.verbalSubgroup_singleton_nilpotentWord (_root_.FreeGroup X) c).trans
    (FreeGroup.normalClosure_simpleNilpotentRelators X c).symm

/-! ### Free Nilpotent Groups and Universal Property -/

/-- The free nilpotent group of class at most `c` on generator type `X`, defined as the quotient
`FreeGroup X ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c`. -/
abbrev FreeNilpotent (X : Type*) (c : ℕ) :=
  _root_.FreeGroup X ⧸ (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c

namespace FreeNilpotent

/-- The canonical quotient homomorphism from `FreeGroup X` onto `FreeNilpotent X c`. -/
def mk (X : Type*) (c : ℕ) : _root_.FreeGroup X →* FreeNilpotent X c :=
  QuotientGroup.mk' ((⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c)

/-- The canonical quotient homomorphism `PaperLib.Group.FreeNilpotent.mk X c` equals
`QuotientGroup.mk'` of the `c`-th lower central subgroup. -/
theorem mk_eq_quotientGroup_mk' (X : Type*) (c : ℕ) :
    mk X c = QuotientGroup.mk' ((⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c) := by
  rfl

/-- The canonical quotient homomorphism `PaperLib.Group.FreeNilpotent.mk X c` is surjective. -/
theorem mk_surjective (X : Type*) (c : ℕ) : Function.Surjective (mk X c) :=
  QuotientGroup.mk'_surjective _

/-- The kernel of `PaperLib.Group.FreeNilpotent.mk X c` is
`(⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c`. -/
theorem ker_mk (X : Type*) (c : ℕ) :
    (mk X c).ker = (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c :=
  QuotientGroup.ker_mk' _

/-- A free-group word `w` maps to `1` in `FreeNilpotent X c` if and only if it belongs to
`(⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c`. -/
theorem mk_eq_one_iff {X : Type*} {c : ℕ} {w : _root_.FreeGroup X} :
    mk X c w = 1 ↔ w ∈ (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c :=
  QuotientGroup.eq_one_iff w

/-- The canonical insertion of generators `X → FreeNilpotent X c`. -/
def of {X : Type*} {c : ℕ} (x : X) : FreeNilpotent X c :=
  mk X c (_root_.FreeGroup.of x)

/-- Evaluating `PaperLib.Group.FreeNilpotent.mk X c` on a free generator `FreeGroup.of x` yields
the canonical generator `PaperLib.Group.FreeNilpotent.of x`. -/
@[simp, grind =]
theorem mk_of (X : Type*) (c : ℕ) (x : X) :
    mk X c (_root_.FreeGroup.of x) = (of x : FreeNilpotent X c) := by
  rfl

/-- The canonical generators `PaperLib.Group.FreeNilpotent.of x` (`x : X`) generate
`FreeNilpotent X c`. -/
theorem closure_range_of_eq_top (X : Type*) (c : ℕ) :
    Subgroup.closure (Set.range (of : X → FreeNilpotent X c)) = ⊤ := by
  have hcomp : (of : X → FreeNilpotent X c) = mk X c ∘ _root_.FreeGroup.of := rfl
  rw [hcomp, Set.range_comp, ← MonoidHom.map_closure, _root_.FreeGroup.closure_range_of,
    Subgroup.map_top_of_surjective (mk X c) (mk_surjective X c)]

/-- Two group homomorphisms out of `FreeNilpotent X c` coincide if and only if they agree on all
canonical generators `PaperLib.Group.FreeNilpotent.of x`. -/
theorem hom_ext {X : Type*} {c : ℕ} {G : Type*} [_root_.Group G]
    {φ ψ : FreeNilpotent X c →* G} (h : ∀ x : X, φ (of x) = ψ (of x)) : φ = ψ := by
  rw [← MonoidHom.cancel_right (mk_surjective X c)]
  exact _root_.FreeGroup.ext_hom _ _ fun x ↦ h x

/-- Whenever `(⊤ : Subgroup G).lowerCentralSeries c = ⊥`, every `FreeGroup.lift f` annihilates
`(⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c`. -/
theorem lowerCentralSeries_le_ker_lift {X : Type*} {c : ℕ} {G : Type*} [_root_.Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : X → G) :
    (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c ≤ (_root_.FreeGroup.lift f).ker := by
  rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries, ← le_bot_iff, ← hG]
  exact Subgroup.lowerCentralSeries_mono c le_top

/-- **Universal Property of Free Nilpotent Groups**: for any group `G` satisfying
`(⊤ : Subgroup G).lowerCentralSeries c = ⊥`, every function `f : X → G` extends uniquely to a
group homomorphism `FreeNilpotent X c →* G`. -/
def lift {X : Type*} {c : ℕ} {G : Type*} [_root_.Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : X → G) : FreeNilpotent X c →* G :=
  QuotientGroup.lift ((⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries c)
    (_root_.FreeGroup.lift f)
    fun _ hw ↦ MonoidHom.mem_ker.mp (lowerCentralSeries_le_ker_lift hG f hw)

/-- Evaluating `FreeNilpotent.lift hG f` on a quotient word `FreeNilpotent.mk X c w` yields
`FreeGroup.lift f w`. -/
@[simp, grind =]
theorem lift_mk {X : Type*} {c : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : X → G) (w : FreeGroup X) :
    lift hG f (mk X c w) = FreeGroup.lift f w := by
  rfl

/-- Evaluating `FreeNilpotent.lift hG f` on a canonical generator `FreeNilpotent.of x` yields
`f x`. -/
@[simp, grind =]
theorem lift_of {X : Type*} {c : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : X → G) (x : X) :
    lift hG f (of x) = f x :=
  FreeGroup.lift_apply_of

/-- Composing `FreeNilpotent.lift hG f` with `FreeNilpotent.mk X c` recovers `FreeGroup.lift f`. -/
theorem lift_comp_mk {X : Type*} {c : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : X → G) :
    (lift hG f).comp (mk X c) = FreeGroup.lift f :=
  FreeGroup.ext_hom _ _ fun x ↦ by simp

/-- Uniqueness of the universal extension `FreeNilpotent.lift hG f`. -/
theorem lift_unique {X : Type*} {c : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : X → G)
    (φ : FreeNilpotent X c →* G) (hφ : ∀ x : X, φ (of x) = f x) :
    φ = lift hG f :=
  hom_ext fun x ↦ (hφ x).trans (lift_of hG f x).symm

/-- Canonical bijection `(X → G) ≃ (FreeNilpotent X c →* G)` whenever
`(⊤ : Subgroup G).lowerCentralSeries c = ⊥`. -/
def liftEquiv {X : Type*} {c : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) :
    (X → G) ≃ (FreeNilpotent X c →* G) where
  toFun := lift hG
  invFun φ := φ ∘ of
  left_inv f := funext fun x ↦ lift_of hG f x
  right_inv φ := (lift_unique hG (φ ∘ of) φ fun _ ↦ rfl).symm

/-- Applying `FreeNilpotent.liftEquiv hG` to `f : X → G` gives `FreeNilpotent.lift hG f`. -/
@[simp, grind =]
theorem liftEquiv_apply {X : Type*} {c : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : X → G) :
    liftEquiv hG f = lift hG f := by
  rfl

/-- Applying the inverse of `FreeNilpotent.liftEquiv hG` to `φ : FreeNilpotent X c →* G` gives
`φ ∘ FreeNilpotent.of`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply {X : Type*} {c : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (φ : FreeNilpotent X c →* G) :
    (liftEquiv hG).symm φ = φ ∘ of := by
  rfl

/-! ### Algebraic Structure and Finite Presentation -/

/-- The `c`-th term of the lower central series of `FreeNilpotent X c` is trivial. -/
theorem lowerCentralSeries_top_eq_bot (X : Type*) (c : ℕ) :
    (⊤ : Subgroup (FreeNilpotent X c)).lowerCentralSeries c = ⊥ := by
  rw [← Subgroup.map_top_of_surjective (mk X c) (mk_surjective X c),
    ← Subgroup.map_lowerCentralSeries, Subgroup.map_eq_bot_iff, ker_mk]

/-- Every free nilpotent group `FreeNilpotent X c` is nilpotent. -/
instance instIsNilpotent (X : Type*) (c : ℕ) : Group.IsNilpotent (FreeNilpotent X c) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c, lowerCentralSeries_top_eq_bot X c⟩

/-- The nilpotency class of `FreeNilpotent X c` is at most `c`. -/
theorem nilpotencyClass_le (X : Type*) (c : ℕ) :
    Group.nilpotencyClass (FreeNilpotent X c) ≤ c :=
  Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (lowerCentralSeries_top_eq_bot X c)

/-- Every free nilpotent group on a finite generator type `X` is finitely generated. -/
instance instFG (X : Type*) (c : ℕ) [Finite X] : Group.FG (FreeNilpotent X c) :=
  Group.fg_of_surjective (mk_surjective X c)

/-- By Hirsch's residual finiteness theorem, every free nilpotent group on a finite generator type
`X` is residually finite. -/
instance instResiduallyFinite (X : Type*) (c : ℕ) [Finite X] :
    Group.ResiduallyFinite (FreeNilpotent X c) :=
  Group.residuallyFinite_of_fg_of_isNilpotent

/-- Every free nilpotent group on a finite generator type `X` has a Noetherian subgroup lattice
(`WellFoundedGT (Subgroup (FreeNilpotent X c))`). -/
instance instWellFoundedGT (X : Type*) (c : ℕ) [Finite X] :
    WellFoundedGT (Subgroup (FreeNilpotent X c)) :=
  Subgroup.wellFoundedGT_of_fg_of_isNilpotent

/-- By Mal'cev's theorem, every free nilpotent group on a finite generator type `X` is Hopfian. -/
instance instIsHopfian (X : Type*) (c : ℕ) [Finite X] : Group.IsHopfian (FreeNilpotent X c) :=
  Group.isHopfian_of_fg_of_isNilpotent

/-- `FreeNilpotent X c` satisfies the `(c + 1)`-variable nilpotency identity
`FreeGroup.nilpotentWord c`. -/
theorem satisfiesIdentity_nilpotentWord (X : Type*) (c : ℕ) :
    _root_.Group.SatisfiesIdentity (FreeNilpotent X c) (_root_.FreeGroup.nilpotentWord c) :=
  (_root_.Group.satisfiesIdentity_nilpotentWord_iff (FreeNilpotent X c) c).mpr
    (lowerCentralSeries_top_eq_bot X c)

/-- In the presented group `PresentedGroup (FreeGroup.simpleNilpotentRelators X c)`, the `c`-th
term of the lower central series vanishes. -/
theorem lowerCentralSeries_presentedGroup_simpleNilpotentRelators (X : Type*) (c : ℕ) :
    (⊤ : Subgroup (PresentedGroup (FreeGroup.simpleNilpotentRelators X c))).lowerCentralSeries c =
      ⊥ := by
  refine Group.lowerCentralSeries_eq_bot_of_closure_range_eq_top c
    (PresentedGroup.closure_range_of _) fun g ↦ ?_
  have hcomp :
      (PresentedGroup.of : X → PresentedGroup (FreeGroup.simpleNilpotentRelators X c)) ∘ g =
        PresentedGroup.mk (FreeGroup.simpleNilpotentRelators X c) ∘ (FreeGroup.of ∘ g) :=
    rfl
  rw [hcomp, ← FreeGroup.map_evalWord]
  exact PresentedGroup.one_of_mem ⟨g, rfl⟩

/-- Every simple commutator relator in `FreeGroup.simpleNilpotentRelators X c` vanishes under
`FreeGroup.lift FreeNilpotent.of`. -/
theorem lift_of_mem_simpleNilpotentRelators (X : Type*) (c : ℕ)
    {r : FreeGroup X} (hr : r ∈ FreeGroup.simpleNilpotentRelators X c) :
    FreeGroup.lift (of : X → FreeNilpotent X c) r = 1 := by
  rcases hr with ⟨g, rfl⟩
  have hcomp : FreeGroup.lift (of : X → FreeNilpotent X c) = mk X c :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  rw [hcomp, mk_eq_one_iff]
  exact FreeGroup.evalWord_nilpotentWord_mem_lowerCentralSeries (FreeGroup X) c (FreeGroup.of ∘ g)

/-- Canonical group isomorphism between `FreeNilpotent X c` and the presented group
`PresentedGroup (FreeGroup.simpleNilpotentRelators X c)`. -/
def equivPresentedGroup (X : Type*) (c : ℕ) :
    FreeNilpotent X c ≃* PresentedGroup (FreeGroup.simpleNilpotentRelators X c) :=
  let toPres : FreeNilpotent X c →* PresentedGroup (FreeGroup.simpleNilpotentRelators X c) :=
    lift (lowerCentralSeries_presentedGroup_simpleNilpotentRelators X c) PresentedGroup.of
  let fromPres : PresentedGroup (FreeGroup.simpleNilpotentRelators X c) →* FreeNilpotent X c :=
    PresentedGroup.toGroup fun _ hr ↦ lift_of_mem_simpleNilpotentRelators X c hr
  have hleft : fromPres.comp toPres = MonoidHom.id (FreeNilpotent X c) :=
    hom_ext fun x ↦ by
      simp only [MonoidHom.comp_apply, toPres, lift_of, fromPres, PresentedGroup.toGroup.of,
        MonoidHom.id_apply]
  have hright :
      toPres.comp fromPres =
        MonoidHom.id (PresentedGroup (FreeGroup.simpleNilpotentRelators X c)) :=
    PresentedGroup.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, fromPres, PresentedGroup.toGroup.of, toPres, lift_of,
        MonoidHom.id_apply]
  { toFun := toPres
    invFun := fromPres
    left_inv := fun x ↦ DFunLike.congr_fun hleft x
    right_inv := fun y ↦ DFunLike.congr_fun hright y
    map_mul' := toPres.map_mul }

/-- `FreeNilpotent.equivPresentedGroup` maps each generator `FreeNilpotent.of x` to
`PresentedGroup.of x`. -/
@[simp, grind =]
theorem equivPresentedGroup_of (X : Type*) (c : ℕ) (x : X) :
    equivPresentedGroup X c (of x) = PresentedGroup.of x :=
  lift_of (lowerCentralSeries_presentedGroup_simpleNilpotentRelators X c) PresentedGroup.of x

/-- `FreeNilpotent.equivPresentedGroup` maps `FreeNilpotent.mk X c w` to `PresentedGroup.mk _ w`.
-/
@[simp, grind =]
theorem equivPresentedGroup_mk (X : Type*) (c : ℕ) (w : FreeGroup X) :
    equivPresentedGroup X c (mk X c w) =
      PresentedGroup.mk (FreeGroup.simpleNilpotentRelators X c) w := by
  have hcomp : (equivPresentedGroup X c).toMonoidHom.comp (mk X c) =
      PresentedGroup.mk (FreeGroup.simpleNilpotentRelators X c) :=
    FreeGroup.ext_hom _ _ fun x ↦ equivPresentedGroup_of X c x
  exact DFunLike.congr_fun hcomp w

/-- The inverse of `FreeNilpotent.equivPresentedGroup` maps `PresentedGroup.of x` to
`FreeNilpotent.of x`. -/
@[simp, grind =]
theorem equivPresentedGroup_symm_of (X : Type*) (c : ℕ) (x : X) :
    (equivPresentedGroup X c).symm (PresentedGroup.of x) = of x :=
  PresentedGroup.toGroup.of fun _ hr ↦ lift_of_mem_simpleNilpotentRelators X c hr

/-- The inverse of `FreeNilpotent.equivPresentedGroup` maps `PresentedGroup.mk _ w` to
`FreeNilpotent.mk X c w`. -/
@[simp, grind =]
theorem equivPresentedGroup_symm_mk (X : Type*) (c : ℕ) (w : FreeGroup X) :
    (equivPresentedGroup X c).symm
        (PresentedGroup.mk (FreeGroup.simpleNilpotentRelators X c) w) =
      mk X c w := by
  have hcomp : (equivPresentedGroup X c).symm.toMonoidHom.comp
      (PresentedGroup.mk (FreeGroup.simpleNilpotentRelators X c)) = mk X c :=
    FreeGroup.ext_hom _ _ fun x ↦ equivPresentedGroup_symm_of X c x
  exact DFunLike.congr_fun hcomp w

/-! ### Exact Nilpotency Class, Rank-One Abelianity, and Heisenberg Witnesses -/

/-- When `X` has at most one element (`Subsingleton X`), `FreeNilpotent X c` is commutative for
every `c : ℕ`. -/
theorem isMulCommutative_of_subsingleton (X : Type*) [Subsingleton X] (c : ℕ) :
    IsMulCommutative (FreeNilpotent X c) := by
  rw [isMulCommutative_iff]
  intro a b
  obtain ⟨u, rfl⟩ := mk_surjective X c a
  obtain ⟨v, rfl⟩ := mk_surjective X c b
  rw [← map_mul, ← map_mul, mul_comm' u v]

/-- For `[Subsingleton X]` and `1 ≤ c`, `FreeNilpotent X c` is canonically isomorphic to
`FreeGroup X`. -/
def mulEquivFreeGroupOfSubsingleton (X : Type*) [Subsingleton X] {c : ℕ} (hc : 1 ≤ c) :
    FreeNilpotent X c ≃* FreeGroup X := by
  have htriv : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c = ⊥ := by
    rw [eq_bot_iff]
    refine ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries_antitone hc).trans ?_
    rw [le_bot_iff, Subgroup.lowerCentralSeries_one_eq_bot_iff]
    infer_instance
  exact (QuotientGroup.quotientMulEquivOfEq htriv).trans
    (QuotientGroup.quotientBot (G := FreeGroup X))

/-- For `[Unique X]` and `1 ≤ c`, `FreeNilpotent X c` is canonically isomorphic to
`Multiplicative ℤ`. -/
def mulEquivIntOfUnique (X : Type*) [Unique X] {c : ℕ} (hc : 1 ≤ c) :
    FreeNilpotent X c ≃* Multiplicative ℤ :=
  (mulEquivFreeGroupOfSubsingleton X hc).trans FreeGroup.mulEquivIntOfUnique

/-- The rank-`1` free nilpotent group `FreeNilpotent (Fin 1) c` is commutative for every
`c : ℕ`. -/
theorem isMulCommutative_fin_one (c : ℕ) : IsMulCommutative (FreeNilpotent (Fin 1) c) :=
  isMulCommutative_of_subsingleton (Fin 1) c

/-- The rank-`1`, class-`2` free nilpotent group `FreeNilpotent (Fin 1) 2` has nilpotency class `1`
(as it is infinite and abelian). -/
theorem nilpotencyClass_fin_one_two : Group.nilpotencyClass (FreeNilpotent (Fin 1) 2) = 1 := by
  have hle : Group.nilpotencyClass (FreeNilpotent (Fin 1) 2) ≤ 1 :=
    Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr (isMulCommutative_fin_one 2)
  have hnt : Nontrivial (FreeNilpotent (Fin 1) 2) :=
    (mulEquivIntOfUnique (Fin 1) (by decide : 1 ≤ 2)).symm.injective.nontrivial
  have hne : Group.nilpotencyClass (FreeNilpotent (Fin 1) 2) ≠ 0 := by
    rw [ne_eq, Group.nilpotencyClass_zero_iff_subsingleton]
    exact not_subsingleton (FreeNilpotent (Fin 1) 2)
  omega

private def dihedralTwoPowSubgroup (c : ℕ) : ℕ → Subgroup (DihedralGroup (2 ^ c))
  | 0 => ⊤
  | k + 1 =>
    { carrier := { x | ∃ t : ZMod (2 ^ c), x = DihedralGroup.r ((2 : ZMod (2 ^ c)) ^ (k + 1) * t) }
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
        exact ⟨t₁ + t₂, by simp [mul_add]⟩
      inv_mem' := by
        rintro _ ⟨t, rfl⟩
        exact ⟨-t, by simp [mul_neg]⟩ }

private lemma dihedralTwoPow_descending (c : ℕ) :
    Subgroup.IsDescendingCentralSeries (dihedralTwoPowSubgroup c) := by
  refine ⟨rfl, fun x k hx g ↦ ?_⟩
  cases k with
  | zero =>
    rcases x with a | a <;> rcases g with b | b
    · exact ⟨0, by simp [commutatorElement_def]⟩
    · refine ⟨a, ?_⟩
      rw [pow_one, commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1
      ring
    · refine ⟨-b, ?_⟩
      rw [pow_one, commutatorElement_def, DihedralGroup.inv_sr, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r]
      congr 1
      ring
    · refine ⟨b - a, ?_⟩
      rw [pow_one, commutatorElement_def, DihedralGroup.inv_sr, DihedralGroup.inv_sr,
        DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr]
      congr 1
      ring
  | succ m =>
    obtain ⟨t, rfl⟩ := hx
    rcases g with b | b
    · exact ⟨0, by simp [commutatorElement_def]⟩
    · refine ⟨t, ?_⟩
      rw [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1
      rw [pow_succ']
      ring

private lemma lowerCentralSeries_dihedralTwoPow_eq_bot (c : ℕ) (hc : 1 ≤ c) :
    (⊤ : Subgroup (DihedralGroup (2 ^ c))).lowerCentralSeries c = ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  rw [eq_bot_iff]
  refine (Subgroup.descending_central_series_ge_lower (dihedralTwoPowSubgroup (m + 1))
    (dihedralTwoPow_descending (m + 1)) (m + 1)).trans ?_
  intro x hx
  obtain ⟨t, rfl⟩ := hx
  have hzero : (2 : ZMod (2 ^ (m + 1))) ^ (m + 1) = 0 := by
    norm_cast
    exact ZMod.natCast_self _
  simp [hzero]

private lemma evalWord_nilpotentWord_dihedralTwoPow {X : Type*} {i j : X} (hij : i ≠ j) :
    ∀ (m n : ℕ),
      let f : X → DihedralGroup (2 ^ n) := fun k ↦
        let _ : Decidable (k = i) := Classical.propDecidable (k = i)
        if k = i then DihedralGroup.r 1 else DihedralGroup.sr 0
      FreeGroup.evalWord (FreeGroup.nilpotentWord m)
          (f ∘ fun a : Fin (m + 1) ↦ if a = 0 then i else j) =
        DihedralGroup.r ((2 : ZMod (2 ^ n)) ^ m)
  | 0, n => by simp
  | m + 1, n => by
    dsimp only
    have hcast :
        (fun a : Fin (m + 2) ↦ if a = 0 then i else j) ∘ Fin.castSucc =
          fun a : Fin (m + 1) ↦ if a = 0 then i else j := by
      funext a
      by_cases ha : a = 0
      · subst ha
        simp
      · have hne : a.castSucc ≠ 0 := fun h ↦ ha (Fin.ext (by simpa using congrArg Fin.val h))
        simp [ha, hne]
    rw [FreeGroup.evalWord_nilpotentWord_succ, Function.comp_assoc, hcast]
    have ih := evalWord_nilpotentWord_dihedralTwoPow hij m n
    dsimp only at ih
    rw [ih]
    have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by simp
    have hfj :
        (let _ : Decidable (j = i) := Classical.propDecidable (j = i)
        if j = i then (DihedralGroup.r 1 : DihedralGroup (2 ^ n)) else DihedralGroup.sr 0) =
          DihedralGroup.sr 0 := by
      split_ifs with h
      · exact (hij h.symm).elim
      · rfl
    have hflast :
        ((fun k ↦
            let _ : Decidable (k = i) := Classical.propDecidable (k = i)
            if k = i then (DihedralGroup.r 1 : DihedralGroup (2 ^ n)) else DihedralGroup.sr 0) ∘
          fun a : Fin (m + 2) ↦ if a = 0 then i else j) (Fin.last (m + 1)) =
          DihedralGroup.sr 0 := by
      simp only [Function.comp_apply, ite_eq_right_iff.mpr fun h ↦ (hlast h).elim]
      exact hfj
    rw [hflast, commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1
    rw [pow_succ']
    ring

/-- For any nontrivial generator type `X` (`Nontrivial X`) and any `c : ℕ`, the nilpotency class
of `FreeNilpotent X c` is exactly `c`. -/
theorem nilpotencyClass_eq (X : Type*) [Nontrivial X] (c : ℕ) :
    Group.nilpotencyClass (FreeNilpotent X c) = c := by
  cases c with
  | zero => exact Nat.eq_zero_of_le_zero (nilpotencyClass_le X 0)
  | succ m =>
    refine le_antisymm (nilpotencyClass_le X (m + 1)) ?_
    by_contra! hlt
    have hm_le : Group.nilpotencyClass (FreeNilpotent X (m + 1)) ≤ m := Nat.lt_succ_iff.mp hlt
    have hm_bot : (⊤ : Subgroup (FreeNilpotent X (m + 1))).lowerCentralSeries m = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hm_le
    obtain ⟨i, j, hij⟩ := exists_pair_ne X
    let f : X → DihedralGroup (2 ^ (m + 1)) := fun k ↦
      let _ : Decidable (k = i) := Classical.propDecidable (k = i)
      if k = i then DihedralGroup.r 1 else DihedralGroup.sr 0
    let φ : FreeNilpotent X (m + 1) →* DihedralGroup (2 ^ (m + 1)) :=
      lift (lowerCentralSeries_dihedralTwoPow_eq_bot (m + 1) (Nat.succ_pos m)) f
    let g : Fin (m + 1) → X := fun a ↦ if a = 0 then i else j
    let w : FreeNilpotent X (m + 1) :=
      FreeGroup.evalWord (FreeGroup.nilpotentWord m) (of ∘ g)
    have hw_mem : w ∈ (⊤ : Subgroup (FreeNilpotent X (m + 1))).lowerCentralSeries m :=
      FreeGroup.evalWord_nilpotentWord_mem_lowerCentralSeries (FreeNilpotent X (m + 1)) m (of ∘ g)
    rw [hm_bot, Subgroup.mem_bot] at hw_mem
    have hmap : φ w = 1 := by rw [hw_mem, map_one]
    have hval : φ w = FreeGroup.evalWord (FreeGroup.nilpotentWord m) (f ∘ g) := by
      dsimp only [w]
      rw [FreeGroup.map_evalWord]
      have hcomp : φ ∘ of = f := funext fun x ↦ lift_of _ f x
      rw [← Function.comp_assoc, hcomp]
    rw [hval, evalWord_nilpotentWord_dihedralTwoPow hij m (m + 1)] at hmap
    have hpow : (2 : ZMod (2 ^ (m + 1))) ^ m = 0 := by
      simpa [DihedralGroup.one_def] using DihedralGroup.r.inj hmap
    have hcast : ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = 0 := by simpa using hpow
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have hpow_pos : 0 < 2 ^ m := pow_pos (by decide : 0 < 2) m
    have hpow_lt : 2 ^ m < 2 ^ (m + 1) := by
      rw [pow_succ']
      omega
    exact Nat.not_dvd_of_pos_of_lt hpow_pos hpow_lt hcast

/-- The canonical homomorphism from `FreeNilpotent (Fin 2) 2` onto the integral Heisenberg group
`TauCeti.HeisenbergGroup ℤ`, sending the two generators to `(1, 0, 0)` and `(0, 1, 0)`. -/
def heisenbergHom : FreeNilpotent (Fin 2) 2 →* TauCeti.HeisenbergGroup ℤ :=
  lift PaperLib.Group.IsTwoStepNilpotent.lowerCentralSeries_two_eq_bot
    ![(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ), ⟨0, 1, 0⟩]

/-- `FreeNilpotent.heisenbergHom` maps the first generator `of 0` to `(1, 0, 0)`. -/
@[simp, grind =]
theorem heisenbergHom_of_zero :
    heisenbergHom (of 0) = (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) := by
  change lift PaperLib.Group.IsTwoStepNilpotent.lowerCentralSeries_two_eq_bot
    ![(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ), ⟨0, 1, 0⟩] (of 0) = ⟨1, 0, 0⟩
  rw [lift_of]
  rfl

/-- `FreeNilpotent.heisenbergHom` maps the second generator `of 1` to `(0, 1, 0)`. -/
@[simp, grind =]
theorem heisenbergHom_of_one :
    heisenbergHom (of 1) = (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) := by
  change lift PaperLib.Group.IsTwoStepNilpotent.lowerCentralSeries_two_eq_bot
    ![(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ), ⟨0, 1, 0⟩] (of 1) = ⟨0, 1, 0⟩
  rw [lift_of]
  rfl

private lemma heisenberg_zpow_x (x : ℤ) :
    (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ x = ⟨x, 0, 0⟩ := by
  have hp : ∀ n : ℕ, (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ n = ⟨(n : ℤ), 0, 0⟩ := fun n ↦ by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    simp
  cases x with
  | ofNat n => simpa using hp n
  | negSucc n =>
    rw [zpow_negSucc, hp (n + 1)]
    ext <;> simp [Int.negSucc_eq]

private lemma heisenberg_zpow_y (y : ℤ) :
    (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ y = ⟨0, y, 0⟩ := by
  have hp : ∀ n : ℕ, (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ n = ⟨0, (n : ℤ), 0⟩ := fun n ↦ by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    simp
  cases y with
  | ofNat n => simpa using hp n
  | negSucc n =>
    rw [zpow_negSucc, hp (n + 1)]
    ext <;> simp [Int.negSucc_eq]

private lemma heisenberg_zpow_z (z : ℤ) :
    (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ z = ⟨0, 0, z⟩ := by
  have hp : ∀ n : ℕ, (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ n = ⟨0, 0, (n : ℤ)⟩ := fun n ↦ by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    simp
  cases z with
  | ofNat n => simpa using hp n
  | negSucc n =>
    rw [zpow_negSucc, hp (n + 1)]
    ext <;> simp [Int.negSucc_eq]

/-- `FreeNilpotent.heisenbergHom : FreeNilpotent (Fin 2) 2 →* TauCeti.HeisenbergGroup ℤ` is
surjective. -/
theorem heisenbergHom_surjective : Function.Surjective heisenbergHom := by
  intro ⟨x, y, z⟩
  let a : FreeNilpotent (Fin 2) 2 := of 0
  let b : FreeNilpotent (Fin 2) 2 := of 1
  refine ⟨a ^ x * b ^ y * ⁅a, b⁆ ^ (z - x * y), ?_⟩
  simp only [a, b, map_mul, map_zpow, map_commutatorElement, heisenbergHom_of_zero,
    heisenbergHom_of_one]
  rw [TauCeti.HeisenbergGroup.commutatorElement_eq]
  have hcomm : (⟨0, 0, 1 * 1 - 0 * 0⟩ : TauCeti.HeisenbergGroup ℤ) = ⟨0, 0, 1⟩ := by
    ext <;> simp
  rw [hcomm, heisenberg_zpow_x, heisenberg_zpow_y, heisenberg_zpow_z]
  ext <;> simp

/-- `FreeNilpotent (Fin 2) 2` is infinite (since it surjects onto `TauCeti.HeisenbergGroup ℤ`). -/
theorem infinite_fin_two_two : Infinite (FreeNilpotent (Fin 2) 2) := by
  have : Infinite (TauCeti.HeisenbergGroup ℤ) :=
    TauCeti.HeisenbergGroup.equivProd.symm.infinite_iff.mp inferInstance
  exact Infinite.of_surjective heisenbergHom heisenbergHom_surjective

/-- `FreeNilpotent (Fin 2) 2` is non-abelian. -/
theorem not_isMulCommutative_fin_two_two : ¬ IsMulCommutative (FreeNilpotent (Fin 2) 2) := by
  intro hcomm
  have hHeis : IsMulCommutative (TauCeti.HeisenbergGroup ℤ) :=
    { is_comm := ⟨fun a b ↦ by
        obtain ⟨u, rfl⟩ := heisenbergHom_surjective a
        obtain ⟨v, rfl⟩ := heisenbergHom_surjective b
        rw [← map_mul, ← map_mul, mul_comm' u v]⟩ }
  exact PaperLib.HeisenbergGroup.not_isMulCommutative ℤ hHeis

/-- `FreeNilpotent (Fin 2) 2` has nilpotency class exactly `2`. -/
theorem nilpotencyClass_fin_two_two : Group.nilpotencyClass (FreeNilpotent (Fin 2) 2) = 2 := by
  have hle : Group.nilpotencyClass (FreeNilpotent (Fin 2) 2) ≤ 2 := nilpotencyClass_le (Fin 2) 2
  have h2 : Group.nilpotencyClass (TauCeti.HeisenbergGroup ℤ) = 2 :=
    PaperLib.HeisenbergGroup.nilpotencyClass_eq_two ℤ
  have hge := Group.nilpotencyClass_le_of_surjective heisenbergHom heisenbergHom_surjective
  omega

example :
    Infinite (FreeNilpotent (Fin 2) 2) ∧
      ¬ IsMulCommutative (FreeNilpotent (Fin 2) 2) ∧
      _root_.Group.nilpotencyClass (FreeNilpotent (Fin 2) 2) = 2 ∧
      _root_.Group.ResiduallyFinite (FreeNilpotent (Fin 2) 2) ∧
      WellFoundedGT (Subgroup (FreeNilpotent (Fin 2) 2)) ∧
      Infinite (FreeNilpotent (Fin 1) 2) ∧
      IsMulCommutative (FreeNilpotent (Fin 1) 2) ∧
      _root_.Group.nilpotencyClass (FreeNilpotent (Fin 1) 2) = 1 :=
  ⟨infinite_fin_two_two, not_isMulCommutative_fin_two_two, nilpotencyClass_fin_two_two,
    inferInstance, inferInstance,
    (mulEquivIntOfUnique (Fin 1) (by decide : 1 ≤ 2)).symm.infinite_iff.mp inferInstance,
    isMulCommutative_fin_one 2, nilpotencyClass_fin_one_two⟩

end FreeNilpotent

end Group

end PaperLib
