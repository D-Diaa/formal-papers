module

public import PaperLib.AlgebraicTopology.SimplicialSet.OrderComplexNerve
public import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW
public import PaperLib.Topology.Convenient.AlexandroffPoset
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated

/-!
# Poset-Filtered Simplicial Sets, Nerve Stratum Projections, and Admissible Horns

Foundational bridges between simplicial sets `SSet.{u}`, poset nerves `CategoryTheory.nerve P`, and
the category `DeltaGenerated.{u}` of delta-generated topological spaces:

1. **Delta-generated geometric realization–singular adjunction**: every geometric realization `|X|`
   is a `DeltaGeneratedSpace` (`SSet.instDeltaGeneratedSpaceToTopObj`), yielding the functor
   `SSet.toDeltaGenerated : SSet.{u} ⥤ DeltaGenerated.{u}` left adjoint to
   `DeltaGenerated.toSSet : DeltaGenerated.{u} ⥤ SSet.{u}` (`SSet.toDeltaGeneratedAdj`).
2. **Canonical stratum projection `|nerve P| → WithUpperSet P`**: every point of
   `Realization (orderComplex P)` has a nonempty finite chain support with a unique greatest
   element (`CategoryTheory.nerve.orderComplexStratum`), inducing a natural continuous stratum map
   `CategoryTheory.nerve.stratumContinuousMap : C(|nerve P|, WithUpperSet P)` and a natural
   transformation
   `PartOrd.nerveToDeltaGenerated : PartOrd.nerveFunctor ⋙ SSet.toDeltaGenerated ⟶
   PartOrd.toDeltaGenerated`.
3. **Filtered standard simplices, horns, and admissibility**: degenerate flags
   `SSet.FilteredSimplex P n` (`Fin (n + 1) →o P`), over-objects `overObj` ($\Delta^{\mathcal{J}}$),
   `boundaryOverObj` ($\partial\Delta^{\mathcal{J}}$), and `hornOverObj` ($\Lambda^{\mathcal{J}}_k$)
   in `Over (nerve P)`, adjacent-repetition characterizations of `IsAdmissible` and
   `IsStrictlyAdmissible`, discrete-poset universality (`isStrictlyAdmissible_of_eq_of_le`), and
   sharpness witnesses on `Fin 2`.

## Main declarations

- `SSet.instDeltaGeneratedSpaceToTopObj`, `SSet.toDeltaGenerated`, `DeltaGenerated.toSSet`,
  `SSet.toDeltaGeneratedAdj`.
- `CategoryTheory.nerve.orderComplexStratum`,
  `CategoryTheory.nerve.orderComplexStratum_mem_upperSet_iff`,
  `CategoryTheory.nerve.orderComplexStratumContinuousMap`,
  `CategoryTheory.nerve.stratumContinuousMap`,
  `CategoryTheory.nerve.isGreatest_stratumContinuousMap_toTopObjMk`,
  `CategoryTheory.nerve.stratumContinuousMap_naturality`,
  `PartOrd.nerveToDeltaGenerated`.
- `SSet.FilteredSimplex`, `SSet.FilteredSimplex.toNerve`, `SSet.FilteredSimplex.overObj`,
  `SSet.FilteredSimplex.boundaryOverObj`, `SSet.FilteredSimplex.hornOverObj`,
  `SSet.FilteredSimplex.boundaryInclusion`, `SSet.FilteredSimplex.hornInclusion`,
  `SSet.FilteredSimplex.IsAdmissible`, `SSet.FilteredSimplex.isAdmissible_iff_prev_or_next`,
  `SSet.FilteredSimplex.IsStrictlyAdmissible`,
  `SSet.FilteredSimplex.isStrictlyAdmissible_iff_eq_last`,
  `SSet.FilteredSimplex.isStrictlyAdmissible_of_eq_of_le`,
  `SSet.FilteredSimplex.finTwoLowerFlag`, `SSet.FilteredSimplex.finTwoUpperFlag`,
  `SSet.FilteredSimplex.isAdmissible_finTwoLowerFlag_zero`,
  `SSet.FilteredSimplex.not_isStrictlyAdmissible_finTwoLowerFlag_zero`,
  `SSet.FilteredSimplex.not_isAdmissible_finTwoLowerFlag_two`,
  `SSet.FilteredSimplex.isStrictlyAdmissible_finTwoUpperFlag_two`,
  `SSet.FilteredSimplex.not_isAdmissible_finTwoUpperFlag_zero`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Set Topology Convexity

namespace DeltaGenerated

/-- Singular simplicial set functor `DeltaGenerated.{u} ⥤ SSet.{u}` restricting `TopCat.toSSet`
along the forgetful inclusion `deltaGeneratedToTop`. -/
abbrev toSSet : DeltaGenerated.{u} ⥤ SSet.{u} :=
  deltaGeneratedToTop.{u} ⋙ TopCat.toSSet.{u}

end DeltaGenerated

namespace SSet

/-- The geometric realization `|X|` of every simplicial set `X : SSet.{u}` is a delta-generated
topological space. -/
instance instDeltaGeneratedSpaceToTopObj (X : SSet.{u}) : DeltaGeneratedSpace |X| := by
  let _ := SSet.toTopClassicalCWComplex X
  exact TauCeti.instDeltaGeneratedSpaceOfCWComplexUniv

/-- Geometric realization valued in the Cartesian closed category `DeltaGenerated.{u}` of
delta-generated topological spaces. -/
abbrev toDeltaGenerated : SSet.{u} ⥤ DeltaGenerated.{u} where
  obj X := DeltaGenerated.of |X|
  map f := ObjectProperty.homMk (SSet.toTop.map f)
  map_id X := by ext x; simp
  map_comp f g := by ext x; simp

/-- Geometric realization `SSet.toDeltaGenerated` is left adjoint to `DeltaGenerated.toSSet`. -/
def toDeltaGeneratedAdj : toDeltaGenerated.{u} ⊣ DeltaGenerated.toSSet.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X T ↦
        { toFun := fun f ↦ sSetTopAdj.homEquiv X T.obj f.hom
          invFun := fun g ↦ ObjectProperty.homMk ((sSetTopAdj.homEquiv X T.obj).symm g)
          left_inv := fun f ↦
            ObjectProperty.hom_ext _ ((sSetTopAdj.homEquiv X T.obj).symm_apply_apply f.hom)
          right_inv := fun g ↦ (sSetTopAdj.homEquiv X T.obj).apply_symm_apply g }
      homEquiv_naturality_left_symm := fun h g ↦
        ObjectProperty.hom_ext _ (sSetTopAdj.homEquiv_naturality_left_symm h g)
      homEquiv_naturality_right := fun f k ↦
        sSetTopAdj.homEquiv_naturality_right f.hom k.hom }

end SSet

namespace CategoryTheory.nerve

section StratumProjection

open AbstractSimplicialComplex

variable (P : Type u) [PartialOrder P]

/-- Greatest element in `P` of the supporting chain of a point in
`Realization (orderComplex P)`. -/
def orderComplexStratum
    (z : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) : P :=
  maxOrderHom P (carrier (TauCeti.AbstractSimplicialComplex.orderComplex P) z)

variable {P}

/-- `orderComplexStratum P z` belongs to the support of `z`. -/
theorem orderComplexStratum_mem_support
    (z : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    orderComplexStratum P z ∈ z.1.support := by
  have hm := maxOrderHom_mem (carrier (TauCeti.AbstractSimplicialComplex.orderComplex P) z)
  rwa [carrier_val] at hm

/-- Every element in the support of `z` is bounded above by `orderComplexStratum P z`. -/
theorem le_orderComplexStratum
    {z : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)} {p : P}
    (hp : p ∈ z.1.support) : p ≤ orderComplexStratum P z := by
  have hp' : p ∈ (carrier (TauCeti.AbstractSimplicialComplex.orderComplex P) z).1 := by
    rwa [carrier_val]
  exact le_maxOrderHom hp'

/-- `orderComplexStratum P z` is the greatest element of `z.1.support`. -/
theorem isGreatest_support_orderComplexStratum
    (z : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    IsGreatest (z.1.support : Set P) (orderComplexStratum P z) :=
  ⟨orderComplexStratum_mem_support z, fun _ hp ↦ le_orderComplexStratum hp⟩

/-- For any upper set `U ⊆ P`, `orderComplexStratum P z ∈ U` holds if and only if some vertex in
`U` has strictly positive barycentric weight in `z`. -/
theorem orderComplexStratum_mem_upperSet_iff {U : Set P} (hU : _root_.IsUpperSet U)
    (z : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    orderComplexStratum P z ∈ U ↔ ∃ p ∈ U, 0 < z.1 p := by
  let K := TauCeti.AbstractSimplicialComplex.orderComplex P
  constructor
  · intro hzU
    refine ⟨orderComplexStratum P z, hzU, K.mem_openStarRealization.mp ?_⟩
    exact K.mem_openStarRealization_iff_mem_support.mpr (orderComplexStratum_mem_support z)
  · rintro ⟨p, hpU, hpPos⟩
    have hpSupp : p ∈ z.1.support :=
      K.mem_openStarRealization_iff_mem_support.mp (K.mem_openStarRealization.mpr hpPos)
    exact hU (le_orderComplexStratum hpSupp) hpU

variable (P)

/-- Continuous stratum map `Realization (orderComplex P) → WithUpperSet P` sending each point to
the greatest element of its supporting chain. -/
def orderComplexStratumContinuousMap :
    C(Realization (TauCeti.AbstractSimplicialComplex.orderComplex P),
      Topology.WithUpperSet P) where
  toFun z := Topology.WithUpperSet.toUpperSet (orderComplexStratum P z)
  continuous_toFun := by
    rw [continuous_def]
    intro V hV
    have hUpperV : _root_.IsUpperSet V := (Topology.IsUpperSet.isOpen_iff_isUpperSet).mp hV
    have hUpperU : _root_.IsUpperSet (Topology.WithUpperSet.toUpperSet ⁻¹' V) := by
      intro a b hab ha
      exact hUpperV (Topology.WithUpperSet.toUpperSet_le_iff.mpr hab) ha
    have heq :
        (fun z ↦ Topology.WithUpperSet.toUpperSet (orderComplexStratum P z)) ⁻¹' V =
          ⋃ p ∈ (Topology.WithUpperSet.toUpperSet ⁻¹' V),
            (TauCeti.AbstractSimplicialComplex.orderComplex P).openStarRealization p := by
      ext z
      simp only [mem_preimage, mem_iUnion, exists_prop,
        AbstractSimplicialComplex.mem_openStarRealization]
      exact orderComplexStratum_mem_upperSet_iff hUpperU z
    rw [heq]
    exact isOpen_biUnion fun p _ ↦
      (TauCeti.AbstractSimplicialComplex.orderComplex P).isOpen_openStarRealization p

/-- Pointwise evaluation of `orderComplexStratumContinuousMap`. -/
@[simp, grind =]
lemma orderComplexStratumContinuousMap_apply
    (z : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    orderComplexStratumContinuousMap P z =
      Topology.WithUpperSet.toUpperSet (orderComplexStratum P z) :=
  rfl

/-- Canonical continuous stratum projection `|nerve P| → WithUpperSet P` sending a realized point
to the maximum of its active simplex vertices in `P`. -/
def stratumContinuousMap : C(|nerve P|, Topology.WithUpperSet P) :=
  (orderComplexStratumContinuousMap P).comp
    (ContinuousMap.ofClass (toTopOrderComplexHomeomorph P))

/-- Pointwise formula for `stratumContinuousMap`. -/
lemma stratumContinuousMap_apply (x : |nerve P|) :
    stratumContinuousMap P x =
      Topology.WithUpperSet.toUpperSet (orderComplexStratum P (toTopOrderComplexHomeomorph P x)) :=
  rfl

variable {P}

/-- On a point `SSet.toTopObjMk c w` in `|nerve P|`, `stratumContinuousMap P` selects the unique
greatest vertex `c.obj i` among indices `i` with strictly positive barycentric coordinate
`0 < w.weights i`. -/
theorem isGreatest_stratumContinuousMap_toTopObjMk {n : ℕ} (c : (nerve P) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    IsGreatest (Set.ofPred fun p : P ↦ ∃ i : Fin (n + 1), 0 < w.weights i ∧ c.obj i = p)
      (Topology.WithUpperSet.ofUpperSet (stratumContinuousMap P (SSet.toTopObjMk c w))) := by
  let z := toTopOrderComplexHomeomorph P (SSet.toTopObjMk c w)
  have hz_val : (z : P →₀ ℝ) = Finsupp.mapDomain c.obj w.weights :=
    toTopOrderComplexHomeomorph_toTopObjMk_val c w
  have hsupp_eq :
      (z.1.support : Set P) =
        Set.ofPred fun p : P ↦ ∃ i : Fin (n + 1), 0 < w.weights i ∧ c.obj i = p := by
    classical
    ext p
    simp only [Finset.mem_coe, hz_val, mem_ofPred_eq]
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
      have hnn : 0 ≤ w.weights i := w.nonneg i
      exact ⟨i, lt_of_le_of_ne hnn (Finsupp.mem_support_iff.mp hi).symm, rfl⟩
    · rintro ⟨i, hpos, rfl⟩
      rw [Finsupp.mem_support_iff]
      let g : Fin (n + 1) → P := c.obj
      have hsum :
          (Finsupp.mapDomain g w.weights) (g i) =
            ∑ j : Fin (n + 1), (Finsupp.single (g j) (w.weights j)) (g i) := by
        rw [Finsupp.mapDomain_fintype, Finset.sum_apply']
      change (Finsupp.mapDomain g w.weights) (g i) ≠ 0
      rw [hsum]
      refine ne_of_gt (Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩)
      · simp only [Finsupp.single_apply]
        split_ifs
        · exact w.nonneg j
        · exact le_rfl
      · simp [hpos]
  simpa only [stratumContinuousMap_apply, Topology.WithUpperSet.ofUpperSet_toUpperSet, ← hsupp_eq]
    using isGreatest_support_orderComplexStratum z

/-- Naturality of `stratumContinuousMap` along any order-preserving map `f : P →o Q`. -/
theorem stratumContinuousMap_naturality {Q : Type u} [PartialOrder Q] (f : P →o Q)
    (x : |nerve P|) :
    stratumContinuousMap Q (SSet.toTop.map (nerveMap f.monotone.functor) x) =
      Preord.upperSetContinuousMap f (stratumContinuousMap P x) := by
  let lhs : |nerve P| ⟶ TopCat.of (Topology.WithUpperSet Q) :=
    SSet.toTop.map (nerveMap f.monotone.functor) ≫ TopCat.ofHom (stratumContinuousMap Q)
  let rhs : |nerve P| ⟶ TopCat.of (Topology.WithUpperSet Q) :=
    TopCat.ofHom ((Preord.upperSetContinuousMap f).comp (stratumContinuousMap P))
  have hEq : lhs = rhs := by
    refine SSet.toTop_hom_ext fun n c w ↦ ?_
    change stratumContinuousMap Q
        (SSet.toTop.map (nerveMap f.monotone.functor) (SSet.toTopObjMk c w)) =
      Preord.upperSetContinuousMap f (stratumContinuousMap P (SSet.toTopObjMk c w))
    rw [SSet.toTop_map_toTopObjMk]
    apply Topology.WithUpperSet.ofUpperSet_inj.mp
    have hL := isGreatest_stratumContinuousMap_toTopObjMk
      ((nerveMap f.monotone.functor).app (op ⦋n⦌) c) w
    have hP := isGreatest_stratumContinuousMap_toTopObjMk c w
    have hset :
        (Set.ofPred fun q : Q ↦ ∃ i : Fin (n + 1), 0 < w.weights i ∧
          ((nerveMap f.monotone.functor).app (op ⦋n⦌) c).obj i = q) =
        (Set.ofPred fun q : Q ↦ ∃ i : Fin (n + 1), 0 < w.weights i ∧ f (c.obj i) = q) := rfl
    rw [hset] at hL
    have hR :
        IsGreatest (Set.ofPred fun q : Q ↦ ∃ i : Fin (n + 1), 0 < w.weights i ∧ f (c.obj i) = q)
          (f (Topology.WithUpperSet.ofUpperSet
            (stratumContinuousMap P (SSet.toTopObjMk c w)))) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i, hi, heq⟩ := hP.1
        exact ⟨i, hi, congrArg f heq⟩
      · rintro q ⟨i, hi, rfl⟩
        exact f.monotone (hP.2 ⟨i, hi, rfl⟩)
    simpa only [Preord.upperSetContinuousMap_apply,
      Topology.WithUpperSet.ofUpperSet_toUpperSet] using hL.unique hR
  exact ConcreteCategory.congr_hom hEq x

end StratumProjection

end CategoryTheory.nerve

namespace PartOrd

/-- Natural transformation `|nerve (-)| ⟶ (-)` in `DeltaGenerated` sending each realized point of a
poset nerve to its maximal active vertex in the Alexandroff upper-set space. -/
def nerveToDeltaGenerated :
    PartOrd.nerveFunctor.{u} ⋙ SSet.toDeltaGenerated.{u} ⟶ PartOrd.toDeltaGenerated.{u} where
  app P := ObjectProperty.homMk (TopCat.ofHom (CategoryTheory.nerve.stratumContinuousMap P))
  naturality {P Q} f := by
    ext x
    exact CategoryTheory.nerve.stratumContinuousMap_naturality f.hom x

/-- Componentwise evaluation of `PartOrd.nerveToDeltaGenerated`. -/
@[simp, grind =]
lemma nerveToDeltaGenerated_app_hom_apply (P : PartOrd.{u}) (x : |CategoryTheory.nerve P|) :
    dsimp% (nerveToDeltaGenerated.app P).hom x = CategoryTheory.nerve.stratumContinuousMap P x :=
  rfl

end PartOrd

namespace SSet

/-- A degenerate flag (`d`-flag) of length `n` in a partially ordered set `P`: an order-preserving
map `Fin (n + 1) →o P`, representing a `P`-filtered `n`-simplex. -/
abbrev FilteredSimplex (P : Type u) [PartialOrder P] (n : ℕ) : Type u :=
  Fin (n + 1) →o P

namespace FilteredSimplex

section General

variable {P : Type u} [PartialOrder P] {n : ℕ}

/-- Simplicial filtration morphism `Δ[n] ⟶ nerve P` associated via Yoneda to `J`. -/
def toNerve (J : FilteredSimplex P n) : (Δ[n] : SSet.{u}) ⟶ CategoryTheory.nerve P :=
  SSet.yonedaEquiv.symm J.monotone.functor

/-- `P`-filtered standard `n`-simplex `Δ^J` in `Over (nerve P)`. -/
def overObj (J : FilteredSimplex P n) : Over (CategoryTheory.nerve P) :=
  Over.mk J.toNerve

/-- Underlying simplicial set of `J.overObj` is `Δ[n]`. -/
@[simp, grind =]
lemma overObj_left (J : FilteredSimplex P n) : J.overObj.left = (Δ[n] : SSet.{u}) :=
  rfl

/-- Structure morphism of `J.overObj` is `J.toNerve`. -/
@[simp, grind =]
lemma overObj_hom (J : FilteredSimplex P n) : J.overObj.hom = J.toNerve :=
  rfl

/-- `P`-filtered boundary `∂Δ^J` in `Over (nerve P)`. -/
def boundaryOverObj (J : FilteredSimplex P n) : Over (CategoryTheory.nerve P) :=
  Over.mk ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ J.toNerve)

/-- `P`-filtered `k`-horn `Λ^J_k` in `Over (nerve P)`. -/
def hornOverObj (J : FilteredSimplex P n) (k : Fin (n + 1)) : Over (CategoryTheory.nerve P) :=
  Over.mk ((Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ J.toNerve)

/-- Canonical boundary inclusion `∂Δ^J ⟶ Δ^J` in `Over (nerve P)`. -/
def boundaryInclusion (J : FilteredSimplex P n) : J.boundaryOverObj ⟶ J.overObj :=
  Over.homMk (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι rfl

/-- Canonical horn inclusion `Λ^J_k ⟶ Δ^J` in `Over (nerve P)`. -/
def hornInclusion (J : FilteredSimplex P n) (k : Fin (n + 1)) : J.hornOverObj k ⟶ J.overObj :=
  Over.homMk (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι rfl

@[simp, grind =]
lemma boundaryInclusion_left (J : FilteredSimplex P n) :
    J.boundaryInclusion.left = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι :=
  rfl

@[simp, grind =]
lemma hornInclusion_left (J : FilteredSimplex P n) (k : Fin (n + 1)) :
    (J.hornInclusion k).left = (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι :=
  rfl

/-- Every filtered boundary inclusion `∂Δ^J ⟶ Δ^J` is a monomorphism in `Over (nerve P)`. -/
instance instMonoBoundaryInclusion (J : FilteredSimplex P n) : Mono J.boundaryInclusion :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (∂Δ[n]).ι))

/-- Every filtered horn inclusion `Λ^J_k ⟶ Δ^J` is a monomorphism in `Over (nerve P)`. -/
instance instMonoHornInclusion (J : FilteredSimplex P n) (k : Fin (n + 1)) :
    Mono (J.hornInclusion k) :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (Λ[n, k]).ι))

/-- A horn index `k : Fin (n + 1)` is `J`-admissible when the stratum value `J k` is repeated at
some distinct vertex of `J`. -/
def IsAdmissible (J : FilteredSimplex P n) (k : Fin (n + 1)) : Prop :=
  ∃ i : Fin (n + 1), i ≠ k ∧ J i = J k

/-- Unfolding formula for `IsAdmissible`. -/
lemma isAdmissible_def (J : FilteredSimplex P n) (k : Fin (n + 1)) :
    J.IsAdmissible k ↔ ∃ i : Fin (n + 1), i ≠ k ∧ J i = J k :=
  Iff.rfl

/-- By monotonicity and antisymmetry, `k` is `J`-admissible if and only if `J k` equals its
immediate predecessor `J (k - 1)` or its immediate successor `J (k + 1)`. -/
theorem isAdmissible_iff_prev_or_next (J : FilteredSimplex P n) (k : Fin (n + 1)) :
    J.IsAdmissible k ↔
      (∃ hk : 0 < k.val, J ⟨k.val - 1, by omega⟩ = J k) ∨
        (∃ hk : k.val + 1 < n + 1, J k = J ⟨k.val + 1, by omega⟩) := by
  constructor
  · rintro ⟨i, hne, heq⟩
    rcases lt_trichotomy i.val k.val with hlt | hval | hgt
    · left
      refine ⟨by omega, le_antisymm (J.monotone (by change k.val - 1 ≤ k.val; omega)) ?_⟩
      rw [← heq]
      exact J.monotone (by change i.val ≤ k.val - 1; omega)
    · exact False.elim (hne (Fin.ext hval))
    · right
      refine ⟨by omega, le_antisymm (J.monotone (by change k.val ≤ k.val + 1; omega)) ?_⟩
      rw [← heq]
      exact J.monotone (by change k.val + 1 ≤ i.val; omega)
  · rintro (⟨hk, hprev⟩ | ⟨hk, hnext⟩)
    · exact ⟨⟨k.val - 1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        hprev⟩
    · exact ⟨⟨k.val + 1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        hnext.symm⟩

/-- A horn index `k : Fin (n + 1)` is strictly `J`-admissible when it is `J`-admissible and `J k`
is maximal among all vertices of `J`. -/
def IsStrictlyAdmissible (J : FilteredSimplex P n) (k : Fin (n + 1)) : Prop :=
  J.IsAdmissible k ∧ ∀ i : Fin (n + 1), J i ≤ J k

/-- Unfolding formula for `IsStrictlyAdmissible`. -/
lemma isStrictlyAdmissible_def (J : FilteredSimplex P n) (k : Fin (n + 1)) :
    J.IsStrictlyAdmissible k ↔ J.IsAdmissible k ∧ ∀ i : Fin (n + 1), J i ≤ J k :=
  Iff.rfl

/-- Every strictly `J`-admissible horn index is `J`-admissible. -/
theorem IsStrictlyAdmissible.isAdmissible {J : FilteredSimplex P n} {k : Fin (n + 1)}
    (h : J.IsStrictlyAdmissible k) : J.IsAdmissible k :=
  h.1

/-- Since `J` is monotone, `k` is strictly `J`-admissible if and only if `k` is `J`-admissible and
`J k = J (Fin.last n)`. -/
theorem isStrictlyAdmissible_iff_eq_last (J : FilteredSimplex P n) (k : Fin (n + 1)) :
    J.IsStrictlyAdmissible k ↔ J.IsAdmissible k ∧ J k = J (Fin.last n) := by
  refine and_congr_right fun _ ↦ ⟨fun hmax ↦ ?_, fun hlast i ↦ ?_⟩
  · exact le_antisymm (J.monotone (Fin.le_last k)) (hmax (Fin.last n))
  · rw [hlast]
    exact J.monotone (Fin.le_last i)

/-- Over any discretely ordered poset (`∀ p q, p ≤ q → p = q`), every positive-dimensional horn
inclusion (`1 ≤ n`) is strictly `J`-admissible. -/
theorem isStrictlyAdmissible_of_eq_of_le (hdisc : ∀ ⦃p q : P⦄, p ≤ q → p = q) (hn : 1 ≤ n)
    (J : FilteredSimplex P n) (k : Fin (n + 1)) :
    J.IsStrictlyAdmissible k := by
  rw [isStrictlyAdmissible_iff_eq_last]
  have hconst : ∀ i : Fin (n + 1), J i = J 0 := fun i ↦
    (hdisc (J.monotone (Fin.zero_le i))).symm
  refine ⟨?_, (hconst k).trans (hconst (Fin.last n)).symm⟩
  by_cases hk : k = 0
  · refine ⟨⟨1, by omega⟩, ?_, (hconst ⟨1, by omega⟩).trans (hconst k).symm⟩
    rw [hk]
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  · exact ⟨0, Ne.symm hk, (hconst 0).trans (hconst k).symm⟩

end General

section FinTwoWitnesses

/-- The degenerate `2`-flag `(0 ≤ 0 ≤ 1)` in `Fin 2`. -/
def finTwoLowerFlag : FilteredSimplex (Fin 2) 2 where
  toFun i := if i.val ≤ 1 then 0 else 1
  monotone' i j hij := by
    dsimp
    split_ifs with hi hj hj
    · exact le_rfl
    · decide
    · omega
    · exact le_rfl

/-- The degenerate `2`-flag `(0 ≤ 1 ≤ 1)` in `Fin 2`. -/
def finTwoUpperFlag : FilteredSimplex (Fin 2) 2 where
  toFun i := if i.val = 0 then 0 else 1
  monotone' i j hij := by
    dsimp
    split_ifs with hi hj hj
    · exact le_rfl
    · decide
    · omega
    · exact le_rfl

/-- Index `0` of `(0 ≤ 0 ≤ 1)` is admissible. -/
theorem isAdmissible_finTwoLowerFlag_zero : finTwoLowerFlag.IsAdmissible 0 :=
  ⟨1, by decide, rfl⟩

/-- Index `0` of `(0 ≤ 0 ≤ 1)` is not strictly admissible. -/
theorem not_isStrictlyAdmissible_finTwoLowerFlag_zero :
    ¬ finTwoLowerFlag.IsStrictlyAdmissible 0 := by
  rw [isStrictlyAdmissible_iff_eq_last]
  rintro ⟨_, hlast⟩
  exact absurd hlast (by decide)

/-- Index `2` of `(0 ≤ 0 ≤ 1)` is not admissible. -/
theorem not_isAdmissible_finTwoLowerFlag_two : ¬ finTwoLowerFlag.IsAdmissible 2 := by
  rintro ⟨i, hne, heq⟩
  fin_cases i
  · exact absurd heq (by decide)
  · exact absurd heq (by decide)
  · exact hne rfl

/-- Index `2` of `(0 ≤ 1 ≤ 1)` is strictly admissible. -/
theorem isStrictlyAdmissible_finTwoUpperFlag_two :
    finTwoUpperFlag.IsStrictlyAdmissible 2 := by
  rw [isStrictlyAdmissible_iff_eq_last]
  exact ⟨⟨1, by decide, rfl⟩, rfl⟩

/-- Index `0` of `(0 ≤ 1 ≤ 1)` is not admissible. -/
theorem not_isAdmissible_finTwoUpperFlag_zero : ¬ finTwoUpperFlag.IsAdmissible 0 := by
  rintro ⟨i, hne, heq⟩
  fin_cases i
  · exact hne rfl
  · exact absurd heq (by decide)
  · exact absurd heq (by decide)

end FinTwoWitnesses

end FilteredSimplex

end SSet
