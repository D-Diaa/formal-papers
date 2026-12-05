module

public import PaperLib.GroupTheory.InverseSemigroup.PatersonUniversalGroupoid.FinitePatersonClifford
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basis

import PaperLib.Algebra.Group.InverseSemigroup
import PaperLib.Algebra.Algebra.SteinbergAlgebra.Basic
import PaperLib.GroupTheory.Semigroup.GreenRelations
import PaperLib.GroupTheory.Semigroup.Stability
import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Monoid
import PaperLib.Topology.CategoryTheory.Basic
import PaperLib.Topology.EtaleGroupoid.GermGroupoid
import PaperLib.Topology.EtaleGroupoid.PartialAction
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Basic.PEquiv
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset

/-!
# Steinberg Algebra Isomorphism and Matrix Decomposition for Finite Inverse Semigroups

This module establishes Steinberg's groupoid-algebra isomorphism and the Munn–Ponizovskiĭ–Steinberg
$\mathcal{D}$-class matrix decomposition for finite inverse semigroups over arbitrary commutative
rings, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Arrow basis (`arrowBasis`)**: singleton sets `{a}` in `Quiver.Total (PatersonGroupoid S)`
   are compact open bisections when `S` is finite, giving an `R`-basis with multiplication
   `arrowBasis_mul`, basis expansion `eq_sum_arrowBasis`, and unit decomposition
   `one_eq_sum_idempotent_arrowBasis`.
2. **Stage 1 (`monoidAlgebraEquivSteinbergAlgebra`)**: extending `patersonSliceMagmaHom` yields
   `MonoidAlgebra R S ≃ₙₐ[R] SteinbergAlgebra R (PatersonGroupoid S)` with explicit Möbius
   inversion inverse (`naturalOrderMu`) on the natural partial order of `S`.
3. **Stage 2 (`steinbergAlgebraEquivMatrixProduct`)**: coordinatizing each $\mathcal{D}$-class `d`
   over a base idempotent `dBaseIdem S d` gives `SteinbergAlgebra R (PatersonGroupoid S) ≃ₐ[R]
   ∀ d, Matrix (IdemInDClass S d) (IdemInDClass S d) (MonoidAlgebra R (MaximalSubgroup
   (dBaseIdem S d).1))` (with `IdempotentPoset.MaximalSubgroup`), yielding
   `monoidAlgebraEquivMatrixProduct` and `steinbergBooleanAlgebra_finiteInverse_matrixIso`.
4. **Private non-vacuity and non-commutativity check**: on `SymmetricInverseMonoid 3` over
   `ℤ`, we certify privately that `Fintype.card = 34`, that both algebras are non-commutative,
   and that the four $\mathcal{D}$-classes have idempotent counts `1, 3, 3, 1` and maximal
   subgroup orders `1, 1, 2, 6`.
-/

public section

namespace PaperLib.GroupTheory.SteinbergEilenbergWreath

open _root_.InverseSemigroup _root_.CategoryTheory Set

universe u v

/-! ### 1. Arrow Basis of `SteinbergAlgebra R (PatersonGroupoid S)` -/

section ArrowBasis

/-- Every singleton subset `{a}` of total arrows of `PatersonGroupoid S` is an open bisection when
`S` is finite. -/
theorem isOpenBisection_singleton_paterson {S : Type u} [InverseSemigroup S] [Finite S]
    (a : Quiver.Total (PatersonGroupoid S)) :
    PaperLib.CategoryTheory.IsOpenBisection ({a} : Set (Quiver.Total (PatersonGroupoid S))) := by
  have hopen (f : ({a} : Set (Quiver.Total (PatersonGroupoid S))) → PatersonGroupoid S) :
      Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap continuous_of_discreteTopology
      (fun x y _ ↦ Subtype.ext (x.2.trans y.2.symm)) fun s _ ↦ isOpen_discrete _
  exact ⟨isOpen_discrete {a}, hopen _, hopen _⟩

/-- Pointwise arrow-basis element `1_{a} ∈ SteinbergAlgebra R (PatersonGroupoid S)` for a finite
inverse semigroup `S`. -/
noncomputable def arrowBasis (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    (a : Quiver.Total (PatersonGroupoid S)) :
    PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) :=
  PaperLib.Algebra.SteinbergAlgebra.indicator R {a} isCompact_singleton
    (isOpenBisection_singleton_paterson a)

/-- Definitional unfolding of `arrowBasis`. -/
theorem arrowBasis_def (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    (a : Quiver.Total (PatersonGroupoid S)) :
    arrowBasis R S a =
      PaperLib.Algebra.SteinbergAlgebra.indicator R {a} isCompact_singleton
        (isOpenBisection_singleton_paterson a) := by
  unfold arrowBasis; rfl

/-- Evaluation of `arrowBasis R S a` at an arbitrary total arrow `b`. -/
@[grind =]
theorem arrowBasis_apply (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    (a b : Quiver.Total (PatersonGroupoid S)) [Decidable (b = a)] :
    arrowBasis R S a b = if b = a then 1 else 0 := by
  rw [arrowBasis_def, PaperLib.Algebra.SteinbergAlgebra.indicator_apply]
  by_cases h : b = a
  · simp [h]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h),
      ite_eq_right_iff.mpr fun hb ↦ (h hb).elim]

/-- Evaluation of `arrowBasis R S a` at its own arrow `a` equals `1`. -/
@[simp, grind =]
theorem arrowBasis_self (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    (a : Quiver.Total (PatersonGroupoid S)) : arrowBasis R S a a = 1 := by
  let _ := Classical.decEq (Quiver.Total (PatersonGroupoid S))
  rw [arrowBasis_apply, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim]

/-- Evaluation of `arrowBasis R S a` at any arrow `b ≠ a` equals `0`. -/
@[simp, grind =]
theorem arrowBasis_ne (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    {a b : Quiver.Total (PatersonGroupoid S)} (h : b ≠ a) : arrowBasis R S a b = 0 := by
  let _ := Classical.decEq (Quiver.Total (PatersonGroupoid S))
  rw [arrowBasis_apply, ite_eq_right_iff.mpr fun hn ↦ (h hn).elim]

/-- Finite basis expansion of any element of `SteinbergAlgebra R (PatersonGroupoid S)` along
`arrowBasis`. -/
theorem eq_sum_arrowBasis (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    [Fintype (Quiver.Total (PatersonGroupoid S))]
    (f : PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S)) :
    f = ∑ a, f a • arrowBasis R S a := by
  ext b; rw [PaperLib.Algebra.SteinbergAlgebra.sum_apply, Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [arrowBasis_ne R S hab.symm]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

/-- Arrow-basis multiplication when `domIdem s = ranIdem t`. -/
theorem arrowBasis_mul_of_eq (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    {s t : S} (h : domIdem s = ranIdem t) :
    arrowBasis R S ((patersonTotalEquiv S).symm s) *
      arrowBasis R S ((patersonTotalEquiv S).symm t) =
      arrowBasis R S ((patersonTotalEquiv S).symm (s * t)) := by
  let a := (patersonTotalEquiv S).symm s; let b := (patersonTotalEquiv S).symm t
  have hba : b.right = a.left := GermGroupoid.ext <|
    (congrArg GermGroupoid.toObj (patersonTotalEquiv_symm_right t)).trans
      ((congrArg FilterSpectrum.principal h.symm).trans
        (congrArg GermGroupoid.toObj (patersonTotalEquiv_symm_left s)).symm)
  have hcomp : b.comp a hba = (patersonTotalEquiv S).symm (s * t) := by
    apply (patersonTotalEquiv S).injective
    rw [patersonTotalEquiv_comp, (patersonTotalEquiv S).apply_symm_apply,
      (patersonTotalEquiv S).apply_symm_apply, (patersonTotalEquiv S).apply_symm_apply]
  have hset : PaperLib.CategoryTheory.bisectionMul ({a} : Set _) ({b} : Set _) =
      {(patersonTotalEquiv S).symm (s * t)} := by
    ext γ; simp only [PaperLib.CategoryTheory.mem_bisectionMul_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu, v, hv, _, hγ⟩ ↦ hγ ▸ (by subst hu hv; exact hcomp),
      fun hγ ↦ ⟨a, rfl, b, rfl, hba, hcomp.trans hγ.symm⟩⟩
  rw [arrowBasis_def, arrowBasis_def, arrowBasis_def,
    PaperLib.Algebra.SteinbergAlgebra.indicator_mul_indicator]
  ext γ; simp only [PaperLib.Algebra.SteinbergAlgebra.coe_indicator]; rw [hset]

/-- Arrow-basis multiplication when `domIdem s ≠ ranIdem t` vanishes. -/
theorem arrowBasis_mul_of_ne (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    {s t : S} (h : domIdem s ≠ ranIdem t) :
    arrowBasis R S ((patersonTotalEquiv S).symm s) *
      arrowBasis R S ((patersonTotalEquiv S).symm t) = 0 := by
  let a := (patersonTotalEquiv S).symm s; let b := (patersonTotalEquiv S).symm t
  have hset : PaperLib.CategoryTheory.bisectionMul ({a} : Set _) ({b} : Set _) = ∅ := by
    ext γ; simp only [PaperLib.CategoryTheory.mem_bisectionMul_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, v, hv, hvu, _⟩; subst hu hv
    exact h (FilterSpectrum.principal_injective
      ((congrArg GermGroupoid.toObj (patersonTotalEquiv_symm_right t)).symm.trans
        ((congrArg GermGroupoid.toObj hvu).trans
          (congrArg GermGroupoid.toObj (patersonTotalEquiv_symm_left s))))).symm
  rw [arrowBasis_def, arrowBasis_def, PaperLib.Algebra.SteinbergAlgebra.indicator_mul_indicator]
  ext γ
  simp only [PaperLib.Algebra.SteinbergAlgebra.coe_indicator,
    PaperLib.Algebra.SteinbergAlgebra.zero_apply]
  rw [hset]; simp

/-- Multiplication law for arrow-basis elements of `SteinbergAlgebra R (PatersonGroupoid S)`. -/
@[simp, grind =]
theorem arrowBasis_mul (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    (s t : S) [Decidable (domIdem s = ranIdem t)] :
    arrowBasis R S ((patersonTotalEquiv S).symm s) *
      arrowBasis R S ((patersonTotalEquiv S).symm t) =
      if domIdem s = ranIdem t then
        arrowBasis R S ((patersonTotalEquiv S).symm (s * t)) else 0 := by
  split_ifs with h
  · exact arrowBasis_mul_of_eq R S h
  · exact arrowBasis_mul_of_ne R S h

private lemma symm_idempotent_eq_unit {S : Type u} [InverseSemigroup S] [Finite S]
    (e : Semigroup.IdempotentPoset S) :
    (patersonTotalEquiv S).symm e.val = Quiver.Total.unit ⟨FilterSpectrum.principal e⟩ := by
  let θ := (patersonAction S).toPartialAction
  apply (GermGroupoid.totalEquiv θ).injective
  rw [patersonTotalEquiv_symm_apply, (GermGroupoid.totalEquiv θ).apply_symm_apply,
    GermGroupoid.totalEquiv_unit]
  have hde : domIdem e.val = e := domIdem_of_idempotent e
  have hdom_d : FilterSpectrum.principal (domIdem e.val) ∈ θ.dom e.val := by
    rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]
  have hdom : FilterSpectrum.principal e ∈ θ.dom e.val := by
    rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff, hde]
  have hmk : θ.germMk e.val (FilterSpectrum.principal (domIdem e.val)) hdom_d =
      θ.germMk e.val (FilterSpectrum.principal e) hdom :=
    WeakPartialAction.germMk_eq_germMk_iff.mpr
      ⟨congrArg FilterSpectrum.principal hde, e.val, hdom_d, NaturalLE.refl _, NaturalLE.refl _⟩
  exact hmk.trans (θ.germUnit_eq_germMk_of_mem_idempotents e.isIdempotent hdom).symm

/-- Decomposition of `1 : SteinbergAlgebra R (PatersonGroupoid S)` as the sum of the idempotent
arrow-basis elements. -/
theorem one_eq_sum_idempotent_arrowBasis (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] [Fintype (Semigroup.IdempotentPoset S)] :
    (1 : PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S)) =
      ∑ e : Semigroup.IdempotentPoset S, arrowBasis R S ((patersonTotalEquiv S).symm e.val) := by
  classical
  ext a
  rw [PaperLib.Algebra.SteinbergAlgebra.one_apply, PaperLib.Algebra.SteinbergAlgebra.sum_apply]
  have hinj : Function.Injective
      (fun e : Semigroup.IdempotentPoset S ↦ (patersonTotalEquiv S).symm e.val) :=
    fun _ _ h ↦ Semigroup.IdempotentPoset.ext ((patersonTotalEquiv S).symm.injective h)
  by_cases ha : a ∈ PaperLib.CategoryTheory.unitArrowSet (PatersonGroupoid S)
  · obtain ⟨x, rfl⟩ := ha
    let e : Semigroup.IdempotentPoset S := (FilterSpectrum.principalEquiv S).symm x.toObj
    have hax : (⟨x, x, 𝟙 x⟩ : Quiver.Total (PatersonGroupoid S)) =
        (patersonTotalEquiv S).symm e.val := by
      have hx : x = ⟨FilterSpectrum.principal e⟩ := GermGroupoid.ext
        (FilterSpectrum.principal_principalEquiv_symm S x.toObj).symm
      rw [symm_idempotent_eq_unit, Quiver.Total.unit_def]
      exact congrArg (fun z : PatersonGroupoid S ↦ (⟨z, z, 𝟙 z⟩ : Quiver.Total _)) hx
    have hxmem : (⟨x, x, 𝟙 x⟩ : Quiver.Total (PatersonGroupoid S)) ∈
        PaperLib.CategoryTheory.unitArrowSet (PatersonGroupoid S) := ⟨x, rfl⟩
    rw [Set.indicator_of_mem hxmem, Pi.one_apply, Finset.sum_eq_single e]
    · rw [← hax, arrowBasis_self]
    · intro f _ hfe; exact arrowBasis_ne R S (fun heq ↦ hinj.ne hfe (heq.symm.trans hax))
    · intro he; exact False.elim (he (Finset.mem_univ e))
  · rw [Set.indicator_of_notMem ha]; symm
    refine Finset.sum_eq_zero fun e _ ↦ arrowBasis_ne R S fun h ↦ ha ?_
    rw [h, symm_idempotent_eq_unit]; exact ⟨⟨FilterSpectrum.principal e⟩, rfl⟩

end ArrowBasis

/-! ### 2. Stage 1: Semigroup Algebra Isomorphism via Möbius Inversion -/

section StageOne

/-- Canonical semigroup homomorphism sending `s : S` to the indicator of the compact open
bisection `patersonSlice S s` in `SteinbergAlgebra R (PatersonGroupoid S)`. -/
noncomputable def patersonSliceMagmaHom (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] : S →ₙ* PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) where
  toFun s := PaperLib.Algebra.SteinbergAlgebra.indicator R (patersonSlice S s)
    (isCompact_patersonSlice S s) (isOpenBisection_patersonSlice S s)
  map_mul' s t := by
    rw [PaperLib.Algebra.SteinbergAlgebra.indicator_mul_indicator]
    ext γ; simp only [PaperLib.Algebra.SteinbergAlgebra.coe_indicator, patersonSlice_mul]

/-- Definitional unfolding of `patersonSliceMagmaHom`. -/
theorem patersonSliceMagmaHom_def (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S]
    (s : S) :
    patersonSliceMagmaHom R S s =
      PaperLib.Algebra.SteinbergAlgebra.indicator R (patersonSlice S s)
        (isCompact_patersonSlice S s) (isOpenBisection_patersonSlice S s) := by
  unfold patersonSliceMagmaHom; rfl

/-- Evaluation of `patersonSliceMagmaHom` at `s`. -/
@[simp, grind =]
theorem patersonSliceMagmaHom_apply (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S]
    (s : S) :
    patersonSliceMagmaHom R S s =
      PaperLib.Algebra.SteinbergAlgebra.indicator R (patersonSlice S s)
        (isCompact_patersonSlice S s) (isOpenBisection_patersonSlice S s) :=
  patersonSliceMagmaHom_def R S s

@[ext]
private structure NaturalPoset (S : Type u) where
  val : S

private instance instPartialOrderNaturalPoset {S : Type u} [InverseSemigroup S] :
    PartialOrder (NaturalPoset S) where
  le a b := NaturalLE a.val b.val
  le_refl a := NaturalLE.refl a.val
  le_trans _ _ _ := NaturalLE.trans
  le_antisymm _ _ hab hba := NaturalPoset.ext (NaturalLE.antisymm hab hba)

private noncomputable instance {S : Type u} : DecidableEq (NaturalPoset S) := Classical.decEq _

private noncomputable instance {S : Type u} [InverseSemigroup S] :
    DecidableLE (NaturalPoset S) := fun _ _ ↦ Classical.propDecidable _

private lemma finite_naturalPoset {S : Type u} [Finite S] : Finite (NaturalPoset S) :=
  Finite.of_equiv S ⟨NaturalPoset.mk, NaturalPoset.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable instance {S : Type u} [InverseSemigroup S] [Finite S] :
    LocallyFiniteOrder (NaturalPoset S) :=
  have _ := finite_naturalPoset (S := S)
  LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

private noncomputable instance {S : Type u} [Finite S] : Fintype (NaturalPoset S) :=
  have _ := finite_naturalPoset (S := S); Fintype.ofFinite _

/-- Möbius function $\mu_S(t, s)$ of the natural partial order on a finite inverse semigroup `S`,
valued in `R`. -/
noncomputable def naturalOrderMu (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S]
    [Finite S] (t s : S) : R := IncidenceAlgebra.mu R (⟨t⟩ : NaturalPoset S) ⟨s⟩

/-- Diagonal value of `naturalOrderMu R S` is `1`. -/
@[simp, grind =]
theorem naturalOrderMu_self (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] [Finite S]
    (s : S) : naturalOrderMu R S s s = 1 := by
  unfold naturalOrderMu; exact IncidenceAlgebra.mu_self _

/-- `naturalOrderMu R S t s` vanishes unless `NaturalLE t s`. -/
theorem naturalOrderMu_eq_zero_of_not_naturalLE (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] {t s : S} (h : ¬ NaturalLE t s) :
    naturalOrderMu R S t s = 0 := by
  unfold naturalOrderMu; exact IncidenceAlgebra.apply_eq_zero_of_not_le h _

/-- Right interval sum identity for `naturalOrderMu R S`. -/
theorem sum_naturalOrderMu_right (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S]
    [Fintype S] (t s : S) [Decidable (t = s)] [∀ x : S, Decidable (NaturalLE x s)] :
    (∑ x : S, if NaturalLE x s then naturalOrderMu R S t x else 0) = if t = s then 1 else 0 := by
  classical
  let e : S ≃ NaturalPoset S := ⟨NaturalPoset.mk, NaturalPoset.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : (∑ x : S, if NaturalLE x s then naturalOrderMu R S t x else 0) =
      ∑ x : NaturalPoset S, if x ≤ ⟨s⟩ then IncidenceAlgebra.mu R ⟨t⟩ x else 0 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hIcc : (∑ x : NaturalPoset S, if x ≤ ⟨s⟩ then IncidenceAlgebra.mu R ⟨t⟩ x else 0) =
      ∑ x ∈ Finset.Icc (⟨t⟩ : NaturalPoset S) ⟨s⟩, IncidenceAlgebra.mu R ⟨t⟩ x := by
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_subset
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_Icc.mp hx).2⟩)
      fun x hxf hx ↦ IncidenceAlgebra.apply_eq_zero_of_not_le
        (fun htx ↦ hx (Finset.mem_Icc.mpr ⟨htx, (Finset.mem_filter.mp hxf).2⟩)) _
  rw [hsum, hIcc, IncidenceAlgebra.sum_Icc_mu_right]; simp only [NaturalPoset.ext_iff]

/-- Left interval sum identity for `naturalOrderMu R S`. -/
theorem sum_naturalOrderMu_left (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S]
    [Fintype S] (t s : S) [Decidable (t = s)] [∀ x : S, Decidable (NaturalLE t x)] :
    (∑ x : S, if NaturalLE t x then naturalOrderMu R S x s else 0) = if t = s then 1 else 0 := by
  classical
  let e : S ≃ NaturalPoset S := ⟨NaturalPoset.mk, NaturalPoset.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : (∑ x : S, if NaturalLE t x then naturalOrderMu R S x s else 0) =
      ∑ x : NaturalPoset S, if ⟨t⟩ ≤ x then IncidenceAlgebra.mu R x ⟨s⟩ else 0 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hIcc : (∑ x : NaturalPoset S, if ⟨t⟩ ≤ x then IncidenceAlgebra.mu R x ⟨s⟩ else 0) =
      ∑ x ∈ Finset.Icc (⟨t⟩ : NaturalPoset S) ⟨s⟩, IncidenceAlgebra.mu R x ⟨s⟩ := by
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_subset
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_Icc.mp hx).1⟩)
      fun x hxf hx ↦ IncidenceAlgebra.apply_eq_zero_of_not_le
        (fun hxs ↦ hx (Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hxf).2, hxs⟩)) _
  rw [hsum, hIcc, IncidenceAlgebra.sum_Icc_mu_left]; simp only [NaturalPoset.ext_iff]

private lemma patersonSliceMagmaHom_eq_sum_arrowBasis {R : Type v} {S : Type u} [CommRing R]
    [InverseSemigroup S] [Fintype S] (s : S) [∀ t : S, Decidable (NaturalLE t s)] :
    patersonSliceMagmaHom R S s =
      ∑ t : S, (if NaturalLE t s then (1 : R) else 0) •
        arrowBasis R S ((patersonTotalEquiv S).symm t) := by
  let _ : Fintype (Quiver.Total (PatersonGroupoid S)) := Fintype.ofFinite _
  rw [eq_sum_arrowBasis R S (patersonSliceMagmaHom R S s)]
  refine Fintype.sum_equiv (patersonTotalEquiv S) _ _ fun a ↦ ?_
  rw [(patersonTotalEquiv S).symm_apply_apply a, patersonSliceMagmaHom_apply,
    PaperLib.Algebra.SteinbergAlgebra.indicator_apply]
  by_cases hmem : a ∈ patersonSlice S s
  · have hle : NaturalLE (patersonTotalEquiv S a) s := mem_patersonSlice_iff_finite.mp hmem
    rw [Set.indicator_of_mem hmem, Pi.one_apply, ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
  · have hle : ¬ NaturalLE (patersonTotalEquiv S a) s :=
      fun h ↦ hmem (mem_patersonSlice_iff_finite.mpr h)
    rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ (hle h).elim]

private noncomputable def moebiusInv (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S]
    [Fintype S] :
    PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) →ₗ[R] MonoidAlgebra R S where
  toFun f := ∑ s : S, f ((patersonTotalEquiv S).symm s) •
    ∑ t : S, naturalOrderMu R S t s • MonoidAlgebra.single t 1
  map_add' f g := by
    simp only [PaperLib.Algebra.SteinbergAlgebra.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [PaperLib.Algebra.SteinbergAlgebra.smul_apply, Finset.smul_sum, smul_smul,
      smul_eq_mul, mul_assoc, RingHom.id_apply]

private lemma liftMagma_slice_single (R : Type v) {S : Type u} [CommRing R] [InverseSemigroup S]
    (s : S) (r : R) :
    MonoidAlgebra.liftMagma R (patersonSliceMagmaHom R S) (MonoidAlgebra.single s r) =
      r • patersonSliceMagmaHom R S s := by
  have hs : MonoidAlgebra.single s r = r • MonoidAlgebra.ofMagma R S s := by
    rw [MonoidAlgebra.ofMagma_apply, MonoidAlgebra.smul_single', mul_one]
  rw [hs, map_smul]
  exact congrArg (r • ·)
    (DFunLike.congr_fun ((MonoidAlgebra.liftMagma R).left_inv (patersonSliceMagmaHom R S)) s)

private lemma moebiusInv_liftMagma_single {R : Type v} {S : Type u} [CommRing R]
    [InverseSemigroup S] [Fintype S] (u : S) :
    moebiusInv R S (MonoidAlgebra.liftMagma R (patersonSliceMagmaHom R S)
      (MonoidAlgebra.single u 1)) = MonoidAlgebra.single u 1 := by
  classical
  rw [liftMagma_slice_single, one_smul]
  change (∑ s : S, _) = _
  simp_rw [patersonSliceMagmaHom_apply, PaperLib.Algebra.SteinbergAlgebra.indicator_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ t s : S,
      (patersonSlice S u).indicator (1 : Quiver.Total (PatersonGroupoid S) → R)
        ((patersonTotalEquiv S).symm s) •
        (naturalOrderMu R S t s • MonoidAlgebra.single t (1 : R)) =
      (if NaturalLE s u then naturalOrderMu R S t s else 0) •
        MonoidAlgebra.single t (1 : R) := fun t s ↦ by
    rw [smul_smul]; congr 1
    by_cases hsu : NaturalLE s u
    · rw [Set.indicator_of_mem (symm_mem_patersonSlice_iff.mpr hsu), Pi.one_apply, one_mul,
        ite_eq_left_iff.mpr fun h ↦ (h hsu).elim]
    · rw [Set.indicator_of_notMem (fun h ↦ hsu (symm_mem_patersonSlice_iff.mp h)), zero_mul,
        ite_eq_right_iff.mpr fun h ↦ (hsu h).elim]
  have hsum : (∑ t : S, ∑ s : S,
      (patersonSlice S u).indicator (1 : Quiver.Total (PatersonGroupoid S) → R)
        ((patersonTotalEquiv S).symm s) •
        (naturalOrderMu R S t s • MonoidAlgebra.single t (1 : R))) =
      ∑ t : S, (if t = u then (1 : R) else 0) • MonoidAlgebra.single t (1 : R) :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp_rw [hinner t, ← Finset.sum_smul, sum_naturalOrderMu_right R S t u]
  rw [hsum]; simp [ite_smul]

private lemma liftMagma_moebiusInv_arrowBasis {R : Type v} {S : Type u} [CommRing R]
    [InverseSemigroup S] [Fintype S] (u : S) :
    MonoidAlgebra.liftMagma R (patersonSliceMagmaHom R S)
      (moebiusInv R S (arrowBasis R S ((patersonTotalEquiv S).symm u))) =
      arrowBasis R S ((patersonTotalEquiv S).symm u) := by
  classical
  have hinv_ab : moebiusInv R S (arrowBasis R S ((patersonTotalEquiv S).symm u)) =
      ∑ t : S, naturalOrderMu R S t u • MonoidAlgebra.single t 1 := by
    change (∑ s : S, _) = _
    rw [Finset.sum_eq_single u]
    · rw [arrowBasis_self, one_smul]
    · intro s _ hsu; rw [arrowBasis_ne R S ((patersonTotalEquiv S).symm.injective.ne hsu),
        zero_smul]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  rw [hinv_ab, map_sum]
  simp_rw [map_smul, liftMagma_slice_single, one_smul, patersonSliceMagmaHom_eq_sum_arrowBasis,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsum : (∑ s : S, ∑ x : S, naturalOrderMu R S x u • (if NaturalLE s x then (1 : R) else 0) •
      arrowBasis R S ((patersonTotalEquiv S).symm s)) =
      ∑ s : S, (if s = u then (1 : R) else 0) • arrowBasis R S ((patersonTotalEquiv S).symm s) :=
    Finset.sum_congr rfl fun s _ ↦ by
      simp_rw [smul_smul, ← Finset.sum_smul, mul_ite, mul_one, mul_zero,
        sum_naturalOrderMu_left R S s u]
  rw [hsum]; simp [ite_smul]

/-- **Stage 1 isomorphism (Steinberg 2010)**: for any finite inverse semigroup `S` and commutative
ring `R`, the semigroup algebra `MonoidAlgebra R S` is canonically isomorphic as a non-unital
`R`-algebra to `SteinbergAlgebra R (PatersonGroupoid S)`. -/
noncomputable def monoidAlgebraEquivSteinbergAlgebra (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] :
    MonoidAlgebra R S ≃ₙₐ[R] PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Quiver.Total (PatersonGroupoid S)) := Fintype.ofFinite _
  let fwd := MonoidAlgebra.liftMagma R (patersonSliceMagmaHom R S)
  exact
    { toFun := fwd, invFun := moebiusInv R S, map_mul' := fwd.map_mul',
      map_add' := fwd.map_add', map_smul' := fwd.map_smul',
      left_inv := fun x ↦ by
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp only [map_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | single s r =>
          have hsr : MonoidAlgebra.single s r = r • MonoidAlgebra.single s (1 : R) := by
            rw [MonoidAlgebra.smul_single', mul_one]
          rw [hsr, map_smul, map_smul, moebiusInv_liftMagma_single]
      right_inv := fun f ↦ by
        conv_lhs => rw [eq_sum_arrowBasis R S f, map_sum]
        rw [map_sum]; simp_rw [map_smul]
        refine (Finset.sum_congr rfl fun a _ ↦
          congrArg (fun g : PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) ↦
            f a • g) ?_).trans
          (eq_sum_arrowBasis R S f).symm
        rw [← (patersonTotalEquiv S).symm_apply_apply a]
        exact liftMagma_moebiusInv_arrowBasis (R := R) (patersonTotalEquiv S a) }

/-- Forward evaluation of `monoidAlgebraEquivSteinbergAlgebra` on a monomial `single s r`. -/
@[simp, grind =]
theorem monoidAlgebraEquivSteinbergAlgebra_single (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] (s : S) (r : R) :
    monoidAlgebraEquivSteinbergAlgebra R S (MonoidAlgebra.single s r) =
      r • PaperLib.Algebra.SteinbergAlgebra.indicator R (patersonSlice S s)
        (isCompact_patersonSlice S s) (isOpenBisection_patersonSlice S s) := by
  classical
  change MonoidAlgebra.liftMagma R (patersonSliceMagmaHom R S) (MonoidAlgebra.single s r) = _
  rw [liftMagma_slice_single, patersonSliceMagmaHom_apply]

/-- Inverse evaluation of `monoidAlgebraEquivSteinbergAlgebra` on a slice indicator `1_{U_s}`. -/
@[simp, grind =]
theorem monoidAlgebraEquivSteinbergAlgebra_symm_patersonSlice (R : Type v) (S : Type u)
    [CommRing R] [InverseSemigroup S] [Finite S] (s : S) :
    (monoidAlgebraEquivSteinbergAlgebra R S).symm
      (PaperLib.Algebra.SteinbergAlgebra.indicator R (patersonSlice S s)
        (isCompact_patersonSlice S s) (isOpenBisection_patersonSlice S s)) =
      MonoidAlgebra.single s 1 := by
  apply EquivLike.injective (monoidAlgebraEquivSteinbergAlgebra R S)
  rw [NonUnitalAlgEquiv.apply_symm_apply, monoidAlgebraEquivSteinbergAlgebra_single, one_smul]

/-- Inverse evaluation of `monoidAlgebraEquivSteinbergAlgebra` on an arrow-basis element
`arrowBasis R S ((patersonTotalEquiv S).symm s)` via Möbius inversion. -/
@[simp, grind =]
theorem monoidAlgebraEquivSteinbergAlgebra_symm_arrowBasis (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Fintype S] (s : S) :
    (monoidAlgebraEquivSteinbergAlgebra R S).symm
      (arrowBasis R S ((patersonTotalEquiv S).symm s)) =
      ∑ t : S, naturalOrderMu R S t s • MonoidAlgebra.single t 1 := by
  classical
  apply EquivLike.injective (monoidAlgebraEquivSteinbergAlgebra R S)
  rw [NonUnitalAlgEquiv.apply_symm_apply, map_sum]
  simp_rw [map_smul, monoidAlgebraEquivSteinbergAlgebra_single, one_smul]
  have h1 : ∀ t : S, PaperLib.Algebra.SteinbergAlgebra.indicator R (patersonSlice S t)
        (isCompact_patersonSlice S t) (isOpenBisection_patersonSlice S t) =
      ∑ u : S, (if NaturalLE u t then (1 : R) else 0) •
        arrowBasis R S ((patersonTotalEquiv S).symm u) :=
    fun t ↦ patersonSliceMagmaHom_eq_sum_arrowBasis t
  simp_rw [h1, Finset.smul_sum]; rw [Finset.sum_comm]
  have hsum : (∑ u : S, ∑ t : S, naturalOrderMu R S t s • (if NaturalLE u t then (1 : R) else 0) •
      arrowBasis R S ((patersonTotalEquiv S).symm u)) =
      ∑ u : S, (if u = s then (1 : R) else 0) • arrowBasis R S ((patersonTotalEquiv S).symm u) :=
    Finset.sum_congr rfl fun u _ ↦ by
      simp_rw [smul_smul, ← Finset.sum_smul, mul_ite, mul_one, mul_zero,
        sum_naturalOrderMu_left R S u s]
  symm; rw [hsum]; simp [ite_smul]

/-- Coefficient formula for the Möbius inverse of an arrow-basis element without requiring
`Fintype S`. -/
theorem coeff_monoidAlgebraEquivSteinbergAlgebra_symm_arrowBasis (R : Type v) (S : Type u)
    [CommRing R] [InverseSemigroup S] [Finite S] (s t : S) :
    ((monoidAlgebraEquivSteinbergAlgebra R S).symm
      (arrowBasis R S ((patersonTotalEquiv S).symm s))).coeff t = naturalOrderMu R S t s := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [monoidAlgebraEquivSteinbergAlgebra_symm_arrowBasis]
  simp [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]

end StageOne

/-! ### 3. Stage 2: $\mathcal{D}$-Class Matrix Decomposition -/

section StageTwo

/-- An idempotent `e : Semigroup.IdempotentPoset S` belonging to a given $\mathcal{D}$-class
`d : Quotient (Semigroup.greenDSetoid S)`. -/
@[ext]
structure IdemInDClass (S : Type u) [InverseSemigroup S]
    (d : Quotient (Semigroup.greenDSetoid S)) : Type u where
  /-- Underlying idempotent in `S`. -/
  val : Semigroup.IdempotentPoset S
  /-- Proof that `val` lies in the $\mathcal{D}$-class `d`. -/
  mem : Quotient.mk (Semigroup.greenDSetoid S) val.val = d

/-- Finiteness of `IdemInDClass S d` when `S` is finite. -/
instance instFiniteIdemInDClass (S : Type u) [InverseSemigroup S] [Finite S]
    (d : Quotient (Semigroup.greenDSetoid S)) : Finite (IdemInDClass S d) :=
  Finite.of_injective (fun f : IdemInDClass S d ↦ f.1.val) fun _ _ h ↦
    IdemInDClass.ext (Semigroup.IdempotentPoset.ext h)

/-- `Fintype` instance on `IdemInDClass S d` when `S` is finite. -/
noncomputable instance instFintypeIdemInDClass (S : Type u) [InverseSemigroup S] [Finite S]
    (d : Quotient (Semigroup.greenDSetoid S)) : Fintype (IdemInDClass S d) := Fintype.ofFinite _

/-- `DecidableEq` instance on `IdemInDClass S d`. -/
noncomputable instance instDecidableEqIdemInDClass (S : Type u) [InverseSemigroup S]
    (d : Quotient (Semigroup.greenDSetoid S)) : DecidableEq (IdemInDClass S d) := Classical.decEq _

/-- The domain idempotent `domIdem s` lies in the same $\mathcal{D}$-class as `s`. -/
theorem mk_domIdem {S : Type u} [InverseSemigroup S] (s : S) :
    Quotient.mk (Semigroup.greenDSetoid S) (domIdem s).val =
      Quotient.mk (Semigroup.greenDSetoid S) s :=
  Quotient.sound (InverseSemigroup.greenL_star_mul_self s).greenD.symm

/-- The range idempotent `ranIdem s` lies in the same $\mathcal{D}$-class as `s`. -/
theorem mk_ranIdem {S : Type u} [InverseSemigroup S] (s : S) :
    Quotient.mk (Semigroup.greenDSetoid S) (ranIdem s).val =
      Quotient.mk (Semigroup.greenDSetoid S) s :=
  Quotient.sound (InverseSemigroup.greenR_mul_star_self s).greenD.symm

/-- Every $\mathcal{D}$-class of an inverse semigroup contains at least one idempotent. -/
instance instNonemptyIdemInDClass (S : Type u) [InverseSemigroup S]
    (d : Quotient (Semigroup.greenDSetoid S)) : Nonempty (IdemInDClass S d) :=
  Quotient.inductionOn d fun s ↦ ⟨⟨domIdem s, mk_domIdem s⟩⟩

/-- Chosen base idempotent `dBaseIdem S d` in the $\mathcal{D}$-class `d`. -/
noncomputable def dBaseIdem (S : Type u) [InverseSemigroup S]
    (d : Quotient (Semigroup.greenDSetoid S)) : IdemInDClass S d := Classical.arbitrary _

private lemma exists_dBridge {S : Type u} [InverseSemigroup S]
    {d : Quotient (Semigroup.greenDSetoid S)} (f : IdemInDClass S d) :
    ∃ a : S, a * star a = f.1.val ∧ star a * a = (dBaseIdem S d).1.val :=
  (InverseSemigroup.greenD_idempotents_iff f.1.isIdempotent (dBaseIdem S d).1.isIdempotent).mp
    (Quotient.exact (f.2.trans (dBaseIdem S d).2.symm))

/-- Chosen connecting element `p_f ∈ S` for `f : IdemInDClass S d` satisfying
`p_f * star p_f = f.1.val` and `star p_f * p_f = (dBaseIdem S d).1.val`. -/
noncomputable def dClassBridge {S : Type u} [InverseSemigroup S]
    {d : Quotient (Semigroup.greenDSetoid S)} (f : IdemInDClass S d) : S :=
  Classical.choose (exists_dBridge f)

/-- Right idempotent relation `dClassBridge f * star (dClassBridge f) = f.1.val`. -/
theorem dClassBridge_mul_star {S : Type u} [InverseSemigroup S]
    {d : Quotient (Semigroup.greenDSetoid S)} (f : IdemInDClass S d) :
    dClassBridge f * star (dClassBridge f) = f.1.val := (Classical.choose_spec (exists_dBridge f)).1

/-- Left idempotent relation `star (dClassBridge f) * dClassBridge f = (dBaseIdem S d).1.val`. -/
theorem star_mul_dClassBridge {S : Type u} [InverseSemigroup S]
    {d : Quotient (Semigroup.greenDSetoid S)} (f : IdemInDClass S d) :
    star (dClassBridge f) * dClassBridge f = (dBaseIdem S d).1.val :=
  (Classical.choose_spec (exists_dBridge f)).2

/-- Range idempotent of `dClassBridge f` is `f.1`. -/
@[simp]
theorem ranIdem_dClassBridge {S : Type u} [InverseSemigroup S]
    {d : Quotient (Semigroup.greenDSetoid S)} (f : IdemInDClass S d) :
    ranIdem (dClassBridge f) = f.1 := Semigroup.IdempotentPoset.ext (dClassBridge_mul_star f)

/-- Domain idempotent of `dClassBridge f` is `(dBaseIdem S d).1`. -/
@[simp]
theorem domIdem_dClassBridge {S : Type u} [InverseSemigroup S]
    {d : Quotient (Semigroup.greenDSetoid S)} (f : IdemInDClass S d) :
    domIdem (dClassBridge f) = (dBaseIdem S d).1 :=
  Semigroup.IdempotentPoset.ext (star_mul_dClassBridge f)

private lemma mem_greenHClass_iff_dom_ran {S : Type u} [InverseSemigroup S]
    {e : Semigroup.IdempotentPoset S} {x : S} :
    x ∈ Semigroup.greenHClass e.val ↔ domIdem x = e ∧ ranIdem x = e := by
  rw [Semigroup.mem_greenHClass_iff, Semigroup.greenH_iff,
    InverseSemigroup.greenL_iff_star_mul_eq, InverseSemigroup.greenR_iff_mul_star_eq,
    InverseSemigroup.star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]
  simp only [Semigroup.IdempotentPoset.ext_iff, val_domIdem, val_ranIdem, and_comm]

/-- Membership of the $\mathcal{H}$-class coordinate `star p_{ran} * s * p_{dom}` in the
maximal subgroup at `dBaseIdem S d`. -/
theorem dCoord_mem_greenHClass_at {S : Type u} [InverseSemigroup S] (s : S)
    {d : Quotient (Semigroup.greenDSetoid S)}
    (hs : Quotient.mk (Semigroup.greenDSetoid S) s = d) :
    star (dClassBridge ⟨ranIdem s, (mk_ranIdem s).trans hs⟩) * s *
      dClassBridge ⟨domIdem s, (mk_domIdem s).trans hs⟩ ∈
        Semigroup.greenHClass (dBaseIdem S d).1.val := by
  let rf : IdemInDClass S d := ⟨ranIdem s, (mk_ranIdem s).trans hs⟩
  let df : IdemInDClass S d := ⟨domIdem s, (mk_domIdem s).trans hs⟩
  rw [mem_greenHClass_iff_dom_ran]
  have h1 : domIdem (star (dClassBridge rf) * s) = domIdem s :=
    domIdem_mul_of_dom_eq_ran (by rw [domIdem_star, ranIdem_dClassBridge])
  have hstar_s : domIdem (star (dClassBridge df) * star s) = ranIdem s :=
    (domIdem_mul_of_dom_eq_ran (by rw [domIdem_star, ranIdem_dClassBridge, ranIdem_star])).trans
      (domIdem_star s)
  refine ⟨(domIdem_mul_of_dom_eq_ran (by rw [h1, ranIdem_dClassBridge])).trans
    (domIdem_dClassBridge df), ?_⟩
  rw [← domIdem_star, star_mul, star_mul, star_star, ← mul_assoc]
  exact (domIdem_mul_of_dom_eq_ran (by rw [hstar_s, ranIdem_dClassBridge])).trans
    (domIdem_dClassBridge rf)

private noncomputable def dHCoord {S : Type u} [InverseSemigroup S] (s : S)
    {d : Quotient (Semigroup.greenDSetoid S)} (hs : Quotient.mk (Semigroup.greenDSetoid S) s = d) :
    Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1 :=
  ⟨star (dClassBridge ⟨ranIdem s, (mk_ranIdem s).trans hs⟩) * s *
    dClassBridge ⟨domIdem s, (mk_domIdem s).trans hs⟩, dCoord_mem_greenHClass_at s hs⟩

private lemma dReconstruct_props {S : Type u} [InverseSemigroup S]
    {d : Quotient (Semigroup.greenDSetoid S)} (f₁ f₂ : IdemInDClass S d)
    (h : Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1) :
    let x := dClassBridge f₁ * h.val * star (dClassBridge f₂)
    Quotient.mk (Semigroup.greenDSetoid S) x = d ∧
    ranIdem x = f₁.1 ∧ domIdem x = f₂.1 ∧ star (dClassBridge f₁) * x * dClassBridge f₂ = h.val := by
  intro x; obtain ⟨hdom_h, hran_h⟩ := mem_greenHClass_iff_dom_ran.mp h.mem
  have hdom1 : domIdem (dClassBridge f₁ * h.val) = (dBaseIdem S d).1 :=
    (domIdem_mul_of_dom_eq_ran (by rw [domIdem_dClassBridge, hran_h])).trans hdom_h
  have hdomx : domIdem x = f₂.1 :=
    (domIdem_mul_of_dom_eq_ran (by rw [hdom1, ranIdem_star, domIdem_dClassBridge])).trans
      (by rw [domIdem_star, ranIdem_dClassBridge])
  have hranx : ranIdem x = f₁.1 := by
    rw [← domIdem_star]; dsimp only [x]; rw [star_mul, star_mul, star_star, ← mul_assoc]
    have hd2 : domIdem (dClassBridge f₂ * star h.val) = (dBaseIdem S d).1 :=
      (domIdem_mul_of_dom_eq_ran (by rw [domIdem_dClassBridge, ranIdem_star, hdom_h])).trans
        (by rw [domIdem_star, hran_h])
    exact (domIdem_mul_of_dom_eq_ran (by rw [hd2, ranIdem_star, domIdem_dClassBridge])).trans
      (by rw [domIdem_star, ranIdem_dClassBridge])
  refine ⟨by rw [← mk_domIdem x, hdomx]; exact f₂.2, hranx, hdomx, ?_⟩
  dsimp only [x]
  calc star (dClassBridge f₁) * (dClassBridge f₁ * h.val * star (dClassBridge f₂)) * dClassBridge f₂
      = (star (dClassBridge f₁) * dClassBridge f₁) * h.val *
          (star (dClassBridge f₂) * dClassBridge f₂) := by simp only [mul_assoc]
    _ = h.val := by rw [star_mul_dClassBridge, star_mul_dClassBridge,
          (dBaseIdem S d).1.isIdempotent.mul_eq_right_of_greenRLE h.mem.greenR.1,
          (dBaseIdem S d).1.isIdempotent.mul_eq_left_of_greenLLE h.mem.greenL.1]

private abbrev DMatrixProd (R : Type v) (S : Type u) [CommRing R] [InverseSemigroup S] :=
  ∀ d : Quotient (Semigroup.greenDSetoid S),
    Matrix (IdemInDClass S d) (IdemInDClass S d)
      (MonoidAlgebra R (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1))

private noncomputable def singleDMatrix (R : Type v) {S : Type u} [CommRing R] [InverseSemigroup S]
    (s : S) : DMatrixProd R S := by
  classical
  exact fun d ↦ if hs : Quotient.mk (Semigroup.greenDSetoid S) s = d then
    Matrix.single ⟨ranIdem s, (mk_ranIdem s).trans hs⟩ ⟨domIdem s, (mk_domIdem s).trans hs⟩
      (MonoidAlgebra.single (dHCoord s hs) 1)
  else 0

private lemma singleDMatrix_of_eq (R : Type v) {S : Type u} [CommRing R] [InverseSemigroup S]
    {s : S} {d : Quotient (Semigroup.greenDSetoid S)}
    (hs : Quotient.mk (Semigroup.greenDSetoid S) s = d) :
    singleDMatrix R s d = Matrix.single ⟨ranIdem s, (mk_ranIdem s).trans hs⟩
      ⟨domIdem s, (mk_domIdem s).trans hs⟩ (MonoidAlgebra.single (dHCoord s hs) 1) := by
  classical
  simp only [singleDMatrix, hs, ↓reduceDIte]

private lemma singleDMatrix_of_ne (R : Type v) {S : Type u} [CommRing R] [InverseSemigroup S]
    {s : S} {d : Quotient (Semigroup.greenDSetoid S)}
    (hs : Quotient.mk (Semigroup.greenDSetoid S) s ≠ d) : singleDMatrix R s d = 0 := by
  classical
  simp only [singleDMatrix, hs, ↓reduceDIte]

private lemma matrix_single_mul_single_of_eq {m : Type u} {α : Type v} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring α] {i j j' k : m} (h : j = j') (a b : α) :
    Matrix.single i j a * Matrix.single j' k b = Matrix.single i k (a * b) := by
  subst h; exact Matrix.single_mul_single_same a i j k b

private lemma matrix_single_congr {m : Type u} {α : Type v} [DecidableEq m] [Zero α]
    {i i' j j' : m} {a b : α} (hi : i = i') (hj : j = j') (hab : a = b) :
    Matrix.single i j a = Matrix.single i' j' b := by subst hi hj hab; rfl

private lemma monoidAlgebra_single_congr {R : Type v} {G : Type u} [CommRing R] {g₁ g₂ : G}
    (h : g₁ = g₂) (r : R) : MonoidAlgebra.single g₁ r = MonoidAlgebra.single g₂ r := by subst h; rfl

private lemma ranIdem_mul_of_dom_eq_ran {S : Type u} [InverseSemigroup S] {s t : S}
    (h : domIdem s = ranIdem t) : ranIdem (s * t) = ranIdem s := by
  rw [← domIdem_star, star_mul]
  exact (domIdem_mul_of_dom_eq_ran (by rw [domIdem_star, ranIdem_star, h])).trans (domIdem_star s)

private lemma singleDMatrix_mul (R : Type v) {S : Type u} [CommRing R] [InverseSemigroup S]
    [Finite S] (s t : S) [Decidable (domIdem s = ranIdem t)] :
    singleDMatrix R s * singleDMatrix R t =
      if domIdem s = ranIdem t then singleDMatrix R (s * t) else 0 := by
  classical
  by_cases hst : domIdem s = ranIdem t
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hst).elim]
    have hd_eq : Quotient.mk (Semigroup.greenDSetoid S) s =
        Quotient.mk (Semigroup.greenDSetoid S) t := by rw [← mk_domIdem s, hst, mk_ranIdem t]
    have hd_st : Quotient.mk (Semigroup.greenDSetoid S) (s * t) =
        Quotient.mk (Semigroup.greenDSetoid S) s := by
      rw [← mk_ranIdem (s * t), ranIdem_mul_of_dom_eq_ran hst, mk_ranIdem s]
    funext d; rw [Pi.mul_apply]
    by_cases hs : Quotient.mk (Semigroup.greenDSetoid S) s = d
    · have ht : Quotient.mk (Semigroup.greenDSetoid S) t = d := hd_eq.symm.trans hs
      have hst_d : Quotient.mk (Semigroup.greenDSetoid S) (s * t) = d := hd_st.trans hs
      let rf_s : IdemInDClass S d := ⟨ranIdem s, (mk_ranIdem s).trans hs⟩
      let df_s : IdemInDClass S d := ⟨domIdem s, (mk_domIdem s).trans hs⟩
      let rf_t : IdemInDClass S d := ⟨ranIdem t, (mk_ranIdem t).trans ht⟩
      let df_t : IdemInDClass S d := ⟨domIdem t, (mk_domIdem t).trans ht⟩
      let rf_st : IdemInDClass S d := ⟨ranIdem (s * t), (mk_ranIdem (s * t)).trans hst_d⟩
      let df_st : IdemInDClass S d := ⟨domIdem (s * t), (mk_domIdem (s * t)).trans hst_d⟩
      rw [singleDMatrix_of_eq R hs, singleDMatrix_of_eq R ht, singleDMatrix_of_eq R hst_d]
      have hmid : df_s = rf_t := IdemInDClass.ext hst
      rw [matrix_single_mul_single_of_eq hmid, MonoidAlgebra.single_mul_single, mul_one]
      refine matrix_single_congr (IdemInDClass.ext (ranIdem_mul_of_dom_eq_ran hst).symm)
        (IdemInDClass.ext (domIdem_mul_of_dom_eq_ran hst).symm)
        (monoidAlgebra_single_congr (Semigroup.IdempotentPoset.MaximalSubgroup.ext ?_) 1)
      rw [Semigroup.IdempotentPoset.MaximalSubgroup.val_mul]
      change (star (dClassBridge rf_s) * s * dClassBridge df_s) *
          (star (dClassBridge rf_t) * t * dClassBridge df_t) =
        star (dClassBridge rf_st) * (s * t) * dClassBridge df_st
      have hbr_mid : dClassBridge df_s = dClassBridge rf_t := congrArg dClassBridge hmid
      have hbr_r : dClassBridge rf_st = dClassBridge rf_s :=
        congrArg dClassBridge (IdemInDClass.ext (ranIdem_mul_of_dom_eq_ran hst))
      have hbr_d : dClassBridge df_st = dClassBridge df_t :=
        congrArg dClassBridge (IdemInDClass.ext (domIdem_mul_of_dom_eq_ran hst))
      have hbridge_s : dClassBridge rf_t * star (dClassBridge rf_t) = (domIdem s).val :=
        (dClassBridge_mul_star rf_t).trans (congrArg Semigroup.IdempotentPoset.val hst.symm)
      rw [hbr_mid, hbr_r, hbr_d]
      calc (star (dClassBridge rf_s) * s * dClassBridge rf_t) *
            (star (dClassBridge rf_t) * t * dClassBridge df_t)
          = star (dClassBridge rf_s) * (s * (dClassBridge rf_t * star (dClassBridge rf_t))) * t *
              dClassBridge df_t := by simp only [mul_assoc]
        _ = star (dClassBridge rf_s) * (s * t) * dClassBridge df_t := by
              rw [hbridge_s, val_domIdem, ← mul_assoc s (star s) s,
                InverseSemigroup.mul_star_mul_self s]; simp only [mul_assoc]
    · rw [singleDMatrix_of_ne R hs, zero_mul, singleDMatrix_of_ne R fun h ↦ hs (hd_st.symm.trans h)]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hst h).elim]; funext d; rw [Pi.mul_apply, Pi.zero_apply]
    by_cases hs : Quotient.mk (Semigroup.greenDSetoid S) s = d
    · by_cases ht : Quotient.mk (Semigroup.greenDSetoid S) t = d
      · rw [singleDMatrix_of_eq R hs, singleDMatrix_of_eq R ht]
        exact Matrix.single_mul_single_of_ne _ _ _ _
          (fun heq ↦ hst (congrArg IdemInDClass.val heq)) _
      · rw [singleDMatrix_of_ne R ht, mul_zero]
    · rw [singleDMatrix_of_ne R hs, zero_mul]

private lemma finite_idempotentPoset (S : Type u) [InverseSemigroup S] [Finite S] :
    Finite (Semigroup.IdempotentPoset S) :=
  Finite.of_injective (fun e : Semigroup.IdempotentPoset S ↦ e.val) fun _ _ h ↦
    Semigroup.IdempotentPoset.ext h

private lemma finite_maximalSubgroup {S : Type u} [InverseSemigroup S] [Finite S]
    (e : Semigroup.IdempotentPoset S) : Finite (Semigroup.IdempotentPoset.MaximalSubgroup e) :=
  Finite.of_injective (fun h : Semigroup.IdempotentPoset.MaximalSubgroup e ↦ h.val) fun _ _ h ↦
    Semigroup.IdempotentPoset.MaximalSubgroup.ext h

private lemma sum_idempotent_singleDMatrix (R : Type v) {S : Type u} [CommRing R]
    [InverseSemigroup S] [Finite S] [Fintype (Semigroup.IdempotentPoset S)] :
    (∑ e : Semigroup.IdempotentPoset S, singleDMatrix R e.val) = 1 := by
  classical
  funext d; rw [Finset.sum_apply, Pi.one_apply]
  have hsplit : (∑ e : Semigroup.IdempotentPoset S, singleDMatrix R e.val d) =
      ∑ e ∈ Finset.univ.filter (fun e : Semigroup.IdempotentPoset S ↦
        Quotient.mk (Semigroup.greenDSetoid S) e.val = d), singleDMatrix R e.val d := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
    rw [Finset.mem_filter, not_and] at he; exact singleDMatrix_of_ne R (he (Finset.mem_univ e))
  rw [hsplit, ← Matrix.sum_single_one (α := MonoidAlgebra R
    (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1)) (m := IdemInDClass S d)]
  refine Finset.sum_bij' (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩) (fun f _ ↦ f.1)
    (fun _ _ ↦ Finset.mem_univ _) (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ IdemInDClass.ext rfl) fun e he ↦ ?_
  have hed : Quotient.mk (Semigroup.greenDSetoid S) e.val = d := (Finset.mem_filter.mp he).2
  let f : IdemInDClass S d := ⟨e, hed⟩
  have hrr : (⟨ranIdem e.val, (mk_ranIdem e.val).trans hed⟩ : IdemInDClass S d) = f :=
    IdemInDClass.ext (ranIdem_of_idempotent e)
  have hdd : (⟨domIdem e.val, (mk_domIdem e.val).trans hed⟩ : IdemInDClass S d) = f :=
    IdemInDClass.ext (domIdem_of_idempotent e)
  rw [singleDMatrix_of_eq R hed]
  refine matrix_single_congr hrr hdd
    (monoidAlgebra_single_congr (Semigroup.IdempotentPoset.MaximalSubgroup.ext ?_) 1)
  rw [Semigroup.IdempotentPoset.MaximalSubgroup.val_one]
  change star (dClassBridge ⟨ranIdem e.val, _⟩) * e.val * dClassBridge ⟨domIdem e.val, _⟩ =
    (dBaseIdem S d).1.val
  rw [congrArg dClassBridge hrr, congrArg dClassBridge hdd]
  calc star (dClassBridge f) * e.val * dClassBridge f
      = star (dClassBridge f) * (dClassBridge f * star (dClassBridge f)) * dClassBridge f := by
        rw [dClassBridge_mul_star f]
    _ = (star (dClassBridge f) * dClassBridge f) * (star (dClassBridge f) * dClassBridge f) := by
        simp only [mul_assoc]
    _ = (dBaseIdem S d).1.val := by rw [star_mul_dClassBridge f, (dBaseIdem S d).1.isIdempotent.eq]

private noncomputable def steinbergToMatrixProd (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] [Fintype (Quiver.Total (PatersonGroupoid S))] :
    PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) →ₗ[R] DMatrixProd R S where
  toFun f := ∑ a : Quiver.Total (PatersonGroupoid S), f a • singleDMatrix R (patersonTotalEquiv S a)
  map_add' f g := by
    simp only [PaperLib.Algebra.SteinbergAlgebra.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [PaperLib.Algebra.SteinbergAlgebra.smul_apply, Finset.smul_sum, smul_smul,
      smul_eq_mul, RingHom.id_apply]

private noncomputable def matrixProdToSteinberg (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] [Fintype (Quotient (Semigroup.greenDSetoid S))]
    [∀ d, Fintype (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1)] :
    DMatrixProd R S →ₗ[R] PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) where
  toFun M := ∑ d : Quotient (Semigroup.greenDSetoid S), ∑ f₁ : IdemInDClass S d,
    ∑ f₂ : IdemInDClass S d, ∑ h : Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1,
      (M d f₁ f₂).coeff h • arrowBasis R S
        ((patersonTotalEquiv S).symm (dClassBridge f₁ * h.val * star (dClassBridge f₂)))
  map_add' M₁ M₂ := by
    simp only [Pi.add_apply, Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      add_smul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp only [Pi.smul_apply, Matrix.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

private lemma steinbergToMatrixProd_arrowBasis {R : Type v} {S : Type u} [CommRing R]
    [InverseSemigroup S] [Finite S] [Fintype (Quiver.Total (PatersonGroupoid S))] (s : S) :
    steinbergToMatrixProd R S (arrowBasis R S ((patersonTotalEquiv S).symm s)) =
      singleDMatrix R s := by
  change (∑ a : Quiver.Total (PatersonGroupoid S),
    arrowBasis R S ((patersonTotalEquiv S).symm s) a • singleDMatrix R (patersonTotalEquiv S a)) = _
  rw [Finset.sum_eq_single ((patersonTotalEquiv S).symm s)]
  · rw [arrowBasis_self, one_smul, (patersonTotalEquiv S).apply_symm_apply]
  · intro a _ ha; rw [arrowBasis_ne R S ha, zero_smul]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

private lemma steinbergToMatrixProd_mul {R : Type v} {S : Type u} [CommRing R] [InverseSemigroup S]
    [Finite S] [Fintype (Quiver.Total (PatersonGroupoid S))]
    (f g : PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S)) :
    steinbergToMatrixProd R S (f * g) =
      steinbergToMatrixProd R S f * steinbergToMatrixProd R S g := by
  classical
  conv_lhs => rw [eq_sum_arrowBasis R S f, eq_sum_arrowBasis R S g, Finset.sum_mul, map_sum]
  conv_rhs =>
    rw [eq_sum_arrowBasis R S f, eq_sum_arrowBasis R S g, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul, map_smul, smul_mul_assoc,
    mul_smul_comm]
  refine congrArg (f a • ·) (congrArg (g b • ·) ?_)
  conv_lhs =>
    rw [← (patersonTotalEquiv S).symm_apply_apply a, ← (patersonTotalEquiv S).symm_apply_apply b]
  conv_rhs =>
    rw [← (patersonTotalEquiv S).symm_apply_apply a, ← (patersonTotalEquiv S).symm_apply_apply b]
  rw [arrowBasis_mul, steinbergToMatrixProd_arrowBasis, steinbergToMatrixProd_arrowBasis,
    singleDMatrix_mul]
  split_ifs
  · exact steinbergToMatrixProd_arrowBasis _
  · exact map_zero (steinbergToMatrixProd R S)

private lemma matrixProdToSteinberg_singleDMatrix {R : Type v} {S : Type u} [CommRing R]
    [InverseSemigroup S] [Finite S] [Fintype (Quotient (Semigroup.greenDSetoid S))]
    [∀ d, Fintype (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1)] (s : S) :
    matrixProdToSteinberg R S (singleDMatrix R s) =
      arrowBasis R S ((patersonTotalEquiv S).symm s) := by
  classical
  let d₀ := Quotient.mk (Semigroup.greenDSetoid S) s
  let rf₀ : IdemInDClass S d₀ := ⟨ranIdem s, mk_ranIdem s⟩
  let df₀ : IdemInDClass S d₀ := ⟨domIdem s, mk_domIdem s⟩
  let h₀ := dHCoord s (rfl : Quotient.mk (Semigroup.greenDSetoid S) s = d₀)
  change (∑ d : Quotient (Semigroup.greenDSetoid S), _) = _
  rw [Finset.sum_eq_single d₀]
  · rw [singleDMatrix_of_eq R rfl, Finset.sum_eq_single rf₀]
    · rw [Finset.sum_eq_single df₀]
      · rw [Finset.sum_eq_single h₀]
        · rw [Matrix.single_apply_same, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
            one_smul]
          congr 2
          change dClassBridge rf₀ * (star (dClassBridge rf₀) * s * dClassBridge df₀) *
              star (dClassBridge df₀) = s
          calc dClassBridge rf₀ * (star (dClassBridge rf₀) * s * dClassBridge df₀) *
                star (dClassBridge df₀)
              = (dClassBridge rf₀ * star (dClassBridge rf₀)) * s *
                  (dClassBridge df₀ * star (dClassBridge df₀)) := by simp only [mul_assoc]
            _ = s := by rw [dClassBridge_mul_star rf₀, dClassBridge_mul_star df₀, val_ranIdem,
                val_domIdem, InverseSemigroup.mul_star_mul_self s, ← mul_assoc,
                InverseSemigroup.mul_star_mul_self s]
        · intro h _ hh; dsimp only [h₀] at hh
          rw [Matrix.single_apply_same, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hh,
            zero_smul]
        · intro hh; exact False.elim (hh (Finset.mem_univ _))
      · intro f₂ _ hf₂
        simp [show (⟨domIdem s, _⟩ : IdemInDClass S d₀) ≠ f₂ from hf₂.symm]
      · intro hf₂; exact False.elim (hf₂ (Finset.mem_univ _))
    · intro f₁ _ hf₁
      simp [show (⟨ranIdem s, _⟩ : IdemInDClass S d₀) ≠ f₁ from hf₁.symm]
    · intro hf₁; exact False.elim (hf₁ (Finset.mem_univ _))
  · intro d _ hd; rw [singleDMatrix_of_ne R hd.symm]
    simp only [Matrix.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_smul,
      Finset.sum_const_zero]
  · intro hd; exact False.elim (hd (Finset.mem_univ _))

private lemma steinbergToMatrixProd_matrixProdToSteinberg {R : Type v} {S : Type u} [CommRing R]
    [InverseSemigroup S] [Finite S] [Fintype (Quiver.Total (PatersonGroupoid S))]
    [Fintype (Quotient (Semigroup.greenDSetoid S))]
    [∀ d, Fintype (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1)]
    (M : DMatrixProd R S) : steinbergToMatrixProd R S (matrixProdToSteinberg R S M) = M := by
  classical
  funext d₀
  change steinbergToMatrixProd R S (∑ d : Quotient (Semigroup.greenDSetoid S), _) d₀ = M d₀
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single d₀]
  · rw [map_sum, Finset.sum_apply]
    refine (Finset.sum_congr rfl fun f₁ _ ↦ ?_).trans (Matrix.matrix_eq_sum_single (M d₀)).symm
    rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ h : Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d₀).1,
        steinbergToMatrixProd R S ((M d₀ f₁ f₂).coeff h • arrowBasis R S
          ((patersonTotalEquiv S).symm (dClassBridge f₁ * h.val * star (dClassBridge f₂)))) d₀ =
        Matrix.singleAddMonoidHom f₁ f₂ (MonoidAlgebra.single h ((M d₀ f₁ f₂).coeff h)) :=
      fun h ↦ by
        rw [map_smul, steinbergToMatrixProd_arrowBasis, Pi.smul_apply]
        have hpr := dReconstruct_props f₁ f₂ h; rw [singleDMatrix_of_eq R hpr.1]
        have hf1 : (⟨ranIdem (dClassBridge f₁ * h.val * star (dClassBridge f₂)),
            (mk_ranIdem _).trans hpr.1⟩ : IdemInDClass S d₀) = f₁ := IdemInDClass.ext hpr.2.1
        have hf2 : (⟨domIdem (dClassBridge f₁ * h.val * star (dClassBridge f₂)),
            (mk_domIdem _).trans hpr.1⟩ : IdemInDClass S d₀) = f₂ := IdemInDClass.ext hpr.2.2.1
        rw [Matrix.smul_single, MonoidAlgebra.smul_single', mul_one]
        refine matrix_single_congr hf1 hf2 (monoidAlgebra_single_congr ?_ _)
        exact Semigroup.IdempotentPoset.MaximalSubgroup.ext <| by
          change star (dClassBridge ⟨ranIdem _, _⟩) * _ * dClassBridge ⟨domIdem _, _⟩ = h.val
          rw [congrArg dClassBridge hf1, congrArg dClassBridge hf2]; exact hpr.2.2.2
    have hcoeff : (∑ h : Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d₀).1,
        MonoidAlgebra.single h ((M d₀ f₁ f₂).coeff h)) = M d₀ f₁ f₂ := by
      ext h; simp [MonoidAlgebra.coeff_sum]
    simp_rw [hterm, ← map_sum, hcoeff]; rfl
  · intro d _ hdd
    simp only [map_sum, Finset.sum_apply, map_smul, steinbergToMatrixProd_arrowBasis, Pi.smul_apply]
    refine Finset.sum_eq_zero fun f₁ _ ↦ Finset.sum_eq_zero fun f₂ _ ↦
      Finset.sum_eq_zero fun h _ ↦ ?_
    rw [singleDMatrix_of_ne R (fun heq ↦ hdd ((dReconstruct_props f₁ f₂ h).1.symm.trans heq)),
      smul_zero]
  · intro hd₀; exact False.elim (hd₀ (Finset.mem_univ _))

/-- **Stage 2 isomorphism (Munn–Ponizovskiĭ–Steinberg)**: for any finite inverse semigroup `S`
and commutative ring `R`, `SteinbergAlgebra R (PatersonGroupoid S)` is isomorphic as a unital
`R`-algebra to the product over $\mathcal{D}$-classes `d` of matrix algebras over the maximal
subgroup algebra `MonoidAlgebra R (MaximalSubgroup (dBaseIdem S d).1)`. -/
noncomputable def steinbergAlgebraEquivMatrixProduct (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] :
    PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) ≃ₐ[R]
      ∀ d : Quotient (Semigroup.greenDSetoid S),
        Matrix (IdemInDClass S d) (IdemInDClass S d)
          (MonoidAlgebra R (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1)) := by
  classical
  let _ : Fintype (Quiver.Total (PatersonGroupoid S)) := Fintype.ofFinite _
  let _ : Finite (Semigroup.IdempotentPoset S) := finite_idempotentPoset S
  let _ : Fintype (Semigroup.IdempotentPoset S) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Semigroup.greenDSetoid S)) := Fintype.ofFinite _
  let _ (d : _) : Finite (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1) :=
    finite_maximalSubgroup _
  let _ (d : _) : Fintype (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1) :=
    Fintype.ofFinite _
  exact
    { toFun := steinbergToMatrixProd R S, invFun := matrixProdToSteinberg R S,
      right_inv := steinbergToMatrixProd_matrixProdToSteinberg,
      map_mul' := steinbergToMatrixProd_mul, map_add' := map_add (steinbergToMatrixProd R S),
      left_inv := fun f ↦ by
        conv_lhs => rw [eq_sum_arrowBasis R S f]
        rw [map_sum, map_sum]
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (eq_sum_arrowBasis R S f).symm
        rw [map_smul, map_smul]; congr 1
        conv_lhs => rw [← (patersonTotalEquiv S).symm_apply_apply a]
        rw [steinbergToMatrixProd_arrowBasis, matrixProdToSteinberg_singleDMatrix,
          (patersonTotalEquiv S).symm_apply_apply]
      commutes' := fun r ↦ by
        rw [_root_.Algebra.algebraMap_eq_smul_one, _root_.Algebra.algebraMap_eq_smul_one,
          map_smul]
        congr 1
        rw [one_eq_sum_idempotent_arrowBasis R S, map_sum]
        simp_rw [steinbergToMatrixProd_arrowBasis]; exact sum_idempotent_singleDMatrix R }

/-- Evaluation of `steinbergAlgebraEquivMatrixProduct R S` on an arrow-basis element
`arrowBasis R S ((patersonTotalEquiv S).symm s)` at its own $\mathcal{D}$-class `⟦s⟧`. -/
@[simp, grind =]
theorem steinbergAlgebraEquivMatrixProduct_arrowBasis_self (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] (s : S) :
    steinbergAlgebraEquivMatrixProduct R S (arrowBasis R S ((patersonTotalEquiv S).symm s))
      (Quotient.mk (Semigroup.greenDSetoid S) s) =
      Matrix.single ⟨ranIdem s, mk_ranIdem s⟩ ⟨domIdem s, mk_domIdem s⟩
        (MonoidAlgebra.single
          ⟨star (dClassBridge ⟨ranIdem s, mk_ranIdem s⟩) * s *
            dClassBridge ⟨domIdem s, mk_domIdem s⟩,
            dCoord_mem_greenHClass_at s rfl⟩ 1) := by
  classical
  let _ : Fintype (Quiver.Total (PatersonGroupoid S)) := Fintype.ofFinite _
  unfold steinbergAlgebraEquivMatrixProduct
  dsimp only [AlgEquiv.coe_mk, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [steinbergToMatrixProd_arrowBasis, singleDMatrix_of_eq R rfl]; rfl

/-- Evaluation of `steinbergAlgebraEquivMatrixProduct R S` on an arrow-basis element vanishes
outside its $\mathcal{D}$-class. -/
@[simp, grind =]
theorem steinbergAlgebraEquivMatrixProduct_arrowBasis_ne (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] {s : S} {d : Quotient (Semigroup.greenDSetoid S)}
    (hd : Quotient.mk (Semigroup.greenDSetoid S) s ≠ d) :
    steinbergAlgebraEquivMatrixProduct R S (arrowBasis R S ((patersonTotalEquiv S).symm s)) d =
      0 := by
  classical
  let _ : Fintype (Quiver.Total (PatersonGroupoid S)) := Fintype.ofFinite _
  unfold steinbergAlgebraEquivMatrixProduct
  dsimp only [AlgEquiv.coe_mk, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [steinbergToMatrixProd_arrowBasis, singleDMatrix_of_ne R hd]

/-- Direct non-unital `R`-algebra equivalence from the semigroup algebra `MonoidAlgebra R S` to
the $\mathcal{D}$-class matrix algebra product. -/
noncomputable def monoidAlgebraEquivMatrixProduct (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] :
    MonoidAlgebra R S ≃ₙₐ[R]
      ∀ d : Quotient (Semigroup.greenDSetoid S),
        Matrix (IdemInDClass S d) (IdemInDClass S d)
          (MonoidAlgebra R (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1)) :=
  (monoidAlgebraEquivSteinbergAlgebra R S).trans
    { toRingEquiv := (steinbergAlgebraEquivMatrixProduct R S).toRingEquiv
      map_smul' := map_smul (steinbergAlgebraEquivMatrixProduct R S) }

/-- Forward evaluation of `monoidAlgebraEquivMatrixProduct R S` via
`monoidAlgebraEquivSteinbergAlgebra` and `steinbergAlgebraEquivMatrixProduct`. -/
@[simp, grind =]
theorem monoidAlgebraEquivMatrixProduct_apply (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] (x : MonoidAlgebra R S) :
    monoidAlgebraEquivMatrixProduct R S x =
      steinbergAlgebraEquivMatrixProduct R S (monoidAlgebraEquivSteinbergAlgebra R S x) := by
  unfold monoidAlgebraEquivMatrixProduct
  rfl

/-- Inverse evaluation of `monoidAlgebraEquivMatrixProduct R S` via
`steinbergAlgebraEquivMatrixProduct` and `monoidAlgebraEquivSteinbergAlgebra`. -/
@[simp, grind =]
theorem monoidAlgebraEquivMatrixProduct_symm_apply (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S]
    (y : ∀ d : Quotient (Semigroup.greenDSetoid S),
      Matrix (IdemInDClass S d) (IdemInDClass S d)
        (MonoidAlgebra R (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1))) :
    (monoidAlgebraEquivMatrixProduct R S).symm y =
      (monoidAlgebraEquivSteinbergAlgebra R S).symm
        ((steinbergAlgebraEquivMatrixProduct R S).symm y) := by
  unfold monoidAlgebraEquivMatrixProduct
  rfl

/-- **Combined Steinberg–Munn–Ponizovskiĭ theorem for finite inverse semigroups**: for any finite
inverse semigroup `S` and commutative ring `R`, `MonoidAlgebra R S` is isomorphic to
`SteinbergAlgebra R (PatersonGroupoid S)` as a non-unital `R`-algebra, `SteinbergAlgebra R
(PatersonGroupoid S)` is isomorphic as a unital `R`-algebra to the finite product of matrix
algebras over maximal subgroup algebras `MonoidAlgebra R (MaximalSubgroup (dBaseIdem S d).1)`, and
hence `MonoidAlgebra R S` is isomorphic to that matrix product as a non-unital `R`-algebra. -/
theorem steinbergBooleanAlgebra_finiteInverse_matrixIso (R : Type v) (S : Type u) [CommRing R]
    [InverseSemigroup S] [Finite S] :
    Nonempty (MonoidAlgebra R S ≃ₙₐ[R] PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S)) ∧
    Nonempty (PaperLib.Algebra.SteinbergAlgebra R (PatersonGroupoid S) ≃ₐ[R]
      ∀ d : Quotient (Semigroup.greenDSetoid S),
        Matrix (IdemInDClass S d) (IdemInDClass S d)
          (MonoidAlgebra R (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1))) ∧
    Nonempty (MonoidAlgebra R S ≃ₙₐ[R]
      ∀ d : Quotient (Semigroup.greenDSetoid S),
        Matrix (IdemInDClass S d) (IdemInDClass S d)
          (MonoidAlgebra R (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem S d).1))) :=
  ⟨⟨monoidAlgebraEquivSteinbergAlgebra R S⟩,
   ⟨steinbergAlgebraEquivMatrixProduct R S⟩,
   ⟨monoidAlgebraEquivMatrixProduct R S⟩⟩

end StageTwo

/-! ### 4. Concrete Non-Commutative Witness on $\mathcal{I}_3$ over $\mathbb{Z}$ -/

section ConcreteWitness

private def symmInvEquivPartialInj (n : ℕ) :
    SymmetricInverseMonoid n ≃
      {f : Fin n → Option (Fin n) // ∀ x y z : Fin n, f x = some z → f y = some z → x = y} where
  toFun α := ⟨α.toPEquiv.toFun, fun _ _ _ hx hy ↦ α.toPEquiv.inj hx hy⟩
  invFun p :=
    ⟨{ toFun := p.1, invFun := fun y ↦ Fin.find? (fun x ↦ decide (p.1 x = some y)),
       inv := fun x y ↦ ⟨fun h ↦ of_decide_eq_true (Fin.eq_true_of_find?_eq_some h), fun hx ↦ by
         have his : (Fin.find? (fun x' ↦ decide (p.1 x' = some y))).isSome :=
           Fin.isSome_find?_of_eq_true (p := fun x' ↦ decide (p.1 x' = some y))
             (decide_eq_true hx)
         obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp his
         exact (p.2 x' x y (of_decide_eq_true (Fin.eq_true_of_find?_eq_some hx')) hx) ▸ hx'⟩ }⟩
  left_inv _ := SymmetricInverseMonoid.ext (PEquiv.ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

private noncomputable def domFinset3 (α : SymmetricInverseMonoid 3) : Finset (Fin 3) :=
  let _ : DecidablePred (· ∈ α.dom) := Classical.decPred _
  Finset.univ.filter (· ∈ α.dom)

private lemma mem_domFinset3_iff {α : SymmetricInverseMonoid 3} {x : Fin 3} :
    x ∈ domFinset3 α ↔ x ∈ α.dom := by
  classical
  simp [domFinset3]

private lemma idempotent_eq_partialId_dom3
    (e : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)) :
    e.val = SymmetricInverseMonoid.partialId e.val.dom := by
  calc e.val = e.val * e.val := e.isIdempotent.eq.symm
    _ = e.val * star e.val := by rw [star_eq_self_of_mem_idempotents e.isIdempotent]
    _ = SymmetricInverseMonoid.partialId e.val.dom :=
      SymmetricInverseMonoid.mul_star_self_eq_partialId_dom e.val

private noncomputable def partialBijection3 {A B : Finset (Fin 3)}
    (φ : {x : Fin 3 // x ∈ A} ≃ {y : Fin 3 // y ∈ B}) : SymmetricInverseMonoid 3 := by
  classical
  exact
    ⟨{ toFun := fun x ↦ if hx : x ∈ A then some (φ ⟨x, hx⟩).1 else none
       invFun := fun y ↦ if hy : y ∈ B then some (φ.symm ⟨y, hy⟩).1 else none
       inv := fun x y ↦
         ⟨(by intro hy; split_ifs at hy with hyB; obtain rfl := Option.some.inj hy
              split_ifs with hx
              · exact congrArg (some ∘ Subtype.val) (φ.apply_symm_apply ⟨y, hyB⟩)
              · exact False.elim (hx (φ.symm ⟨y, hyB⟩).2)),
          (by intro hx; split_ifs at hx with hxA; obtain rfl := Option.some.inj hx
              split_ifs with hy
              · exact congrArg (some ∘ Subtype.val) (φ.symm_apply_apply ⟨x, hxA⟩)
              · exact False.elim (hy (φ ⟨x, hxA⟩).2))⟩ }⟩

private lemma partialBijection3_dom {A B : Finset (Fin 3)}
    (φ : {x : Fin 3 // x ∈ A} ≃ {y : Fin 3 // y ∈ B}) :
    (partialBijection3 φ).dom = (A : Set (Fin 3)) := by
  classical
  ext x; rw [SymmetricInverseMonoid.mem_dom_iff, Finset.mem_coe]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨(φ ⟨x, hx⟩).1, ?_⟩⟩
  · change (if hx : x ∈ A then some (φ ⟨x, hx⟩).1 else none) = some y at hy
    split_ifs at hy with hx; exact hx
  · change (if hx' : x ∈ A then some (φ ⟨x, hx'⟩).1 else none) = some (φ ⟨x, hx⟩).1
    rw [dite_eq_left hx]

private lemma partialBijection3_ran {A B : Finset (Fin 3)}
    (φ : {x : Fin 3 // x ∈ A} ≃ {y : Fin 3 // y ∈ B}) :
    (partialBijection3 φ).ran = (B : Set (Fin 3)) := by
  classical
  ext y; rw [SymmetricInverseMonoid.mem_ran_iff, Finset.mem_coe]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨(φ.symm ⟨y, hy⟩).1, ?_⟩⟩
  · change (if hx' : x ∈ A then some (φ ⟨x, hx'⟩).1 else none) = some y at hx
    split_ifs at hx with hxA; obtain rfl := Option.some.inj hx; exact (φ ⟨x, hxA⟩).2
  · change (if hx' : (φ.symm ⟨y, hy⟩).1 ∈ A then
      some (φ ⟨(φ.symm ⟨y, hy⟩).1, hx'⟩).1 else none) = some y
    rw [dite_eq_left (φ.symm ⟨y, hy⟩).2]
    exact congrArg (some ∘ Subtype.val) (φ.apply_symm_apply ⟨y, hy⟩)

private lemma card_domFinset3_eq_of_greenD
    {e f : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)}
    (h : Semigroup.GreenD e.val f.val) : (domFinset3 e.val).card = (domFinset3 f.val).card := by
  obtain ⟨α, hae, haf⟩ :=
    (InverseSemigroup.greenD_idempotents_iff e.isIdempotent f.isIdempotent).mp h
  have he_dom : e.val.dom = α.dom := by
    rw [← hae, SymmetricInverseMonoid.mul_star_self_eq_partialId_dom,
      SymmetricInverseMonoid.dom_partialId]
  have hf_dom : f.val.dom = α.ran := by
    rw [← haf, SymmetricInverseMonoid.star_mul_self_eq_partialId_ran,
      SymmetricInverseMonoid.dom_partialId]
  let φ : {x : Fin 3 // x ∈ domFinset3 e.val} ≃ {y : Fin 3 // y ∈ domFinset3 f.val} :=
    Equiv.ofBijective
      (fun x ↦ have hxd : x.1 ∈ α.dom := he_dom ▸ mem_domFinset3_iff.mp x.2
        ⟨(α.toPEquiv x.1).get hxd, mem_domFinset3_iff.mpr (hf_dom ▸
          SymmetricInverseMonoid.mem_ran_iff.mpr
            ⟨x.1, Option.mem_def.mpr (Option.some_get hxd).symm⟩)⟩)
      ⟨fun x₁ x₂ hx ↦ Subtype.ext <| by
        have h₁ : x₁.1 ∈ α.dom := he_dom ▸ mem_domFinset3_iff.mp x₁.2
        have h₂ : x₂.1 ∈ α.dom := he_dom ▸ mem_domFinset3_iff.mp x₂.2
        have hv : (α.toPEquiv x₁.1).get h₁ = (α.toPEquiv x₂.1).get h₂ := congrArg Subtype.val hx
        exact α.toPEquiv.inj (hv ▸ Option.mem_def.mpr (Option.some_get h₁).symm)
          (Option.mem_def.mpr (Option.some_get h₂).symm),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨x, hx⟩ := SymmetricInverseMonoid.mem_ran_iff.mp
           (hf_dom ▸ mem_domFinset3_iff.mp hy)
         have hxd : x ∈ α.dom := SymmetricInverseMonoid.mem_dom_iff.mpr ⟨y, hx⟩
         exact ⟨⟨x, mem_domFinset3_iff.mpr (he_dom ▸ hxd)⟩, Subtype.ext
           (Option.some.inj ((Option.some_get hxd).trans hx))⟩⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr φ

private lemma greenD_of_card_domFinset3_eq
    {e f : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)}
    (h : (domFinset3 e.val).card = (domFinset3 f.val).card) : Semigroup.GreenD e.val f.val := by
  classical
  have hcard : Fintype.card {x : Fin 3 // x ∈ domFinset3 e.val} =
      Fintype.card {y : Fin 3 // y ∈ domFinset3 f.val} := by simpa only [Fintype.card_coe] using h
  let α := partialBijection3 (Fintype.equivOfCardEq hcard)
  have hdom : α.dom = e.val.dom := by
    rw [partialBijection3_dom]; ext x; rw [Finset.mem_coe, mem_domFinset3_iff]
  have hran : α.ran = f.val.dom := by
    rw [partialBijection3_ran]; ext y; rw [Finset.mem_coe, mem_domFinset3_iff]
  refine (InverseSemigroup.greenD_idempotents_iff e.isIdempotent f.isIdempotent).mpr ⟨α, ?_, ?_⟩
  · rw [SymmetricInverseMonoid.mul_star_self_eq_partialId_dom, hdom]
    exact (idempotent_eq_partialId_dom3 e).symm
  · rw [SymmetricInverseMonoid.star_mul_self_eq_partialId_ran, hran]
    exact (idempotent_eq_partialId_dom3 f).symm

private noncomputable def idemInDClassEquivFinsetCard
    (e₀ : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)) (k : ℕ)
    (hk : (domFinset3 e₀.val).card = k) :
    IdemInDClass (SymmetricInverseMonoid 3) (Quotient.mk (Semigroup.greenDSetoid _) e₀.val) ≃
      {A : Finset (Fin 3) // A.card = k} where
  toFun f := ⟨domFinset3 f.1.val, (card_domFinset3_eq_of_greenD (Quotient.exact f.2)).trans hk⟩
  invFun A :=
    let e : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3) :=
      ⟨SymmetricInverseMonoid.partialId (A.1 : Set (Fin 3)), by
        rw [IsIdempotentElem, SymmetricInverseMonoid.partialId_mul_partialId, Set.inter_self]⟩
    have hdom : domFinset3 e.val = A.1 := by
      ext x; rw [mem_domFinset3_iff, SymmetricInverseMonoid.dom_partialId, Finset.mem_coe]
    ⟨e, Quotient.sound (greenD_of_card_domFinset3_eq ((congrArg Finset.card hdom).trans
      (A.2.trans hk.symm)))⟩
  left_inv f := IdemInDClass.ext <| Semigroup.IdempotentPoset.ext <| by
    dsimp only
    rw [show ((domFinset3 f.1.val : Finset (Fin 3)) : Set (Fin 3)) = f.1.val.dom from
      by ext x; rw [Finset.mem_coe, mem_domFinset3_iff], ← idempotent_eq_partialId_dom3 f.1]
  right_inv A := Subtype.ext <| by
    ext x; rw [mem_domFinset3_iff, SymmetricInverseMonoid.dom_partialId, Finset.mem_coe]

private lemma maximalSubgroup_dom_ran {A : Finset (Fin 3)}
    {e : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)}
    (he : e.val = SymmetricInverseMonoid.partialId (A : Set (Fin 3)))
    (g : Semigroup.IdempotentPoset.MaximalSubgroup e) :
    g.val.dom = (A : Set (Fin 3)) ∧ g.val.ran = (A : Set (Fin 3)) := by
  have hr := InverseSemigroup.greenR_iff_mul_star_eq.mp g.mem.greenR
  have hl := InverseSemigroup.greenL_iff_star_mul_eq.mp g.mem.greenL
  rw [he, SymmetricInverseMonoid.star_partialId, SymmetricInverseMonoid.partialId_mul_partialId,
    Set.inter_self, SymmetricInverseMonoid.mul_star_self_eq_partialId_dom] at hr
  rw [he, SymmetricInverseMonoid.star_partialId, SymmetricInverseMonoid.partialId_mul_partialId,
    Set.inter_self, SymmetricInverseMonoid.star_mul_self_eq_partialId_ran] at hl
  exact ⟨by simpa using congrArg SymmetricInverseMonoid.dom hr,
    by simpa using congrArg SymmetricInverseMonoid.dom hl⟩

private noncomputable def maximalSubgroupPartialIdEquivPerm (A : Finset (Fin 3))
    (e : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3))
    (he : e.val = SymmetricInverseMonoid.partialId (A : Set (Fin 3))) :
    Semigroup.IdempotentPoset.MaximalSubgroup e ≃ Equiv.Perm {x : Fin 3 // x ∈ A} where
  toFun g :=
    have hdom := (maximalSubgroup_dom_ran he g).1
    have hran := (maximalSubgroup_dom_ran he g).2
    { toFun := fun x ↦ have hxd : x.1 ∈ g.val.dom := by rw [hdom]; exact x.2
        ⟨(g.val.toPEquiv x.1).get hxd, by
          rw [← Finset.mem_coe, ← hran, SymmetricInverseMonoid.mem_ran_iff]
          exact ⟨x.1, Option.mem_def.mpr (Option.some_get hxd).symm⟩⟩
      invFun := fun y ↦ have hyr : y.1 ∈ g.val.ran := by rw [hran]; exact y.2
        ⟨(g.val.toPEquiv.symm y.1).get hyr, by
          rw [← Finset.mem_coe, ← hdom, SymmetricInverseMonoid.mem_dom_iff]
          exact ⟨y.1, (PEquiv.mem_iff_mem g.val.toPEquiv).mp
            (Option.mem_def.mpr (Option.some_get hyr).symm)⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hxd : x.1 ∈ g.val.dom := by rw [hdom]; exact x.2
        exact Option.some.inj ((Option.some_get _).trans ((PEquiv.mem_iff_mem g.val.toPEquiv).mpr
          (Option.mem_def.mpr (Option.some_get hxd).symm)))
      right_inv := fun y ↦ Subtype.ext <| by
        have hyr : y.1 ∈ g.val.ran := by rw [hran]; exact y.2
        exact Option.some.inj ((Option.some_get _).trans ((PEquiv.mem_iff_mem g.val.toPEquiv).mp
          (Option.mem_def.mpr (Option.some_get hyr).symm))) }
  invFun σ := ⟨partialBijection3 σ, by
    rw [Semigroup.mem_greenHClass_iff, Semigroup.greenH_iff,
      InverseSemigroup.greenL_iff_star_mul_eq, InverseSemigroup.greenR_iff_mul_star_eq,
      InverseSemigroup.star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq, he,
      SymmetricInverseMonoid.star_mul_self_eq_partialId_ran,
      SymmetricInverseMonoid.mul_star_self_eq_partialId_dom,
      partialBijection3_ran, partialBijection3_dom]
    exact ⟨rfl, rfl⟩⟩
  left_inv g := Semigroup.IdempotentPoset.MaximalSubgroup.ext <|
    SymmetricInverseMonoid.ext_mem_iff fun x y ↦ by
      classical
      have hdom := (maximalSubgroup_dom_ran he g).1
      change (if hx : x ∈ A then some _ else none) = some y ↔ y ∈ g.val.toPEquiv x
      split_ifs with hxA
      · have hxd : x ∈ g.val.dom := by rw [hdom]; exact hxA
        rw [Option.some.injEq]
        exact ⟨fun hy ↦ hy ▸ Option.mem_def.mpr (Option.some_get hxd).symm,
          fun hy ↦ Option.some.inj ((Option.some_get hxd).trans hy)⟩
      · exact ⟨(by intro h; cases h), (by intro hy; exact False.elim (hxA (by
          rw [← Finset.mem_coe, ← hdom, SymmetricInverseMonoid.mem_dom_iff]; exact ⟨y, hy⟩)))⟩
  right_inv σ := Equiv.ext fun x ↦ Subtype.ext <| by
    classical
    have hget : (partialBijection3 σ).toPEquiv x.1 = some (σ x).1 := by
      change (if hx : x.1 ∈ A then some (σ ⟨x.1, hx⟩).1 else none) = some (σ x).1
      rw [dite_eq_left x.2]
    exact Option.some.inj ((Option.some_get _).trans hget)

/-- Concrete non-commutative witness on `SymmetricInverseMonoid 3` over `ℤ`:
`SymmetricInverseMonoid 3` has `34` elements, non-commutative semigroup and Steinberg algebras,
four distinct $\mathcal{D}$-classes with idempotent counts `1, 3, 3, 1` and maximal subgroup orders
`1, 1, 2, 6`, and satisfies both the Steinberg groupoid-algebra isomorphism and the
$\mathcal{D}$-class matrix product decomposition. -/
private theorem symmetricInverseI3_matrixSteinberg_witness :
    Nontrivial (SymmetricInverseMonoid 3) ∧ Finite (SymmetricInverseMonoid 3) ∧
    Fintype.card (SymmetricInverseMonoid 3) = 34 ∧
    (∃ a b : PaperLib.Algebra.SteinbergAlgebra ℤ (PatersonGroupoid (SymmetricInverseMonoid 3)),
      a * b ≠ b * a) ∧
    (∃ x y : MonoidAlgebra ℤ (SymmetricInverseMonoid 3), x * y ≠ y * x) ∧
    (let e₀ : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3) :=
       ⟨SymmetricInverseMonoid.partialId ∅, by
         rw [IsIdempotentElem, SymmetricInverseMonoid.partialId_mul_partialId, Set.inter_self]⟩
     let e₁ : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3) :=
       ⟨SymmetricInverseMonoid.partialId {(0 : Fin 3)}, by
         rw [IsIdempotentElem, SymmetricInverseMonoid.partialId_mul_partialId, Set.inter_self]⟩
     let e₂ : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3) :=
       ⟨SymmetricInverseMonoid.partialId ({0, 1} : Set (Fin 3)), by
         rw [IsIdempotentElem, SymmetricInverseMonoid.partialId_mul_partialId, Set.inter_self]⟩
     let e₃ : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3) := ⟨1, mul_one 1⟩
     ¬ Semigroup.GreenD e₀.val e₁.val ∧ ¬ Semigroup.GreenD e₀.val e₂.val ∧
     ¬ Semigroup.GreenD e₀.val e₃.val ∧ ¬ Semigroup.GreenD e₁.val e₂.val ∧
     ¬ Semigroup.GreenD e₁.val e₃.val ∧ ¬ Semigroup.GreenD e₂.val e₃.val ∧
     Fintype.card (IdemInDClass (SymmetricInverseMonoid 3)
       (Quotient.mk (Semigroup.greenDSetoid _) e₀.val)) = 1 ∧
     Fintype.card (IdemInDClass (SymmetricInverseMonoid 3)
       (Quotient.mk (Semigroup.greenDSetoid _) e₁.val)) = 3 ∧
     Fintype.card (IdemInDClass (SymmetricInverseMonoid 3)
       (Quotient.mk (Semigroup.greenDSetoid _) e₂.val)) = 3 ∧
     Fintype.card (IdemInDClass (SymmetricInverseMonoid 3)
       (Quotient.mk (Semigroup.greenDSetoid _) e₃.val)) = 1 ∧
     Nat.card (Semigroup.IdempotentPoset.MaximalSubgroup e₀) = 1 ∧
     Nat.card (Semigroup.IdempotentPoset.MaximalSubgroup e₁) = 1 ∧
     Nat.card (Semigroup.IdempotentPoset.MaximalSubgroup e₂) = 2 ∧
     Nat.card (Semigroup.IdempotentPoset.MaximalSubgroup e₃) = 6) ∧
    Nonempty (MonoidAlgebra ℤ (SymmetricInverseMonoid 3) ≃ₙₐ[ℤ]
      PaperLib.Algebra.SteinbergAlgebra ℤ (PatersonGroupoid (SymmetricInverseMonoid 3))) ∧
    Nonempty
      (PaperLib.Algebra.SteinbergAlgebra ℤ (PatersonGroupoid (SymmetricInverseMonoid 3)) ≃ₐ[ℤ]
      ∀ d : Quotient (Semigroup.greenDSetoid (SymmetricInverseMonoid 3)),
        Matrix (IdemInDClass (SymmetricInverseMonoid 3) d)
          (IdemInDClass (SymmetricInverseMonoid 3) d)
          (MonoidAlgebra ℤ (Semigroup.IdempotentPoset.MaximalSubgroup (dBaseIdem _ d).1))) := by
  have hcard : Fintype.card (SymmetricInverseMonoid 3) = 34 := by
    rw [Fintype.card_congr (symmInvEquivPartialInj 3)]; decide
  let α : SymmetricInverseMonoid 3 := ⟨PEquiv.single 0 1⟩
  let β : SymmetricInverseMonoid 3 := ⟨PEquiv.single 1 0⟩
  have hαβ : α * β ≠ β * α := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ (α * β).dom := SymmetricInverseMonoid.mem_dom_iff.mpr
      ⟨0, SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mpr ⟨1,
        (PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩,
        (PEquiv.mem_single_iff 1 1 0 0).mpr ⟨rfl, rfl⟩⟩⟩
    rw [h, SymmetricInverseMonoid.mem_dom_iff] at h0
    obtain ⟨_, hy⟩ := h0; obtain ⟨z, hz, _⟩ := SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mp hy
    exact absurd ((PEquiv.mem_single_iff 0 1 z 0).mp hz).1 (by decide)
  have hmon_nc : ∃ x y : MonoidAlgebra ℤ (SymmetricInverseMonoid 3), x * y ≠ y * x :=
    ⟨MonoidAlgebra.single α 1, MonoidAlgebra.single β 1, fun h ↦ hαβ <| by
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at h
      exact (MonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ))).mp h⟩
  have hst_nc : ∃ a b : PaperLib.Algebra.SteinbergAlgebra ℤ
      (PatersonGroupoid (SymmetricInverseMonoid 3)), a * b ≠ b * a :=
    let ⟨x, y, hxy⟩ := hmon_nc
    ⟨monoidAlgebraEquivSteinbergAlgebra ℤ _ x, monoidAlgebraEquivSteinbergAlgebra ℤ _ y,
      fun h ↦ hxy <| EquivLike.injective (monoidAlgebraEquivSteinbergAlgebra ℤ _)
        (by rw [map_mul, map_mul, h])⟩
  refine ⟨inferInstance, inferInstance, hcard, hst_nc, hmon_nc, ?_,
    ⟨monoidAlgebraEquivSteinbergAlgebra ℤ _⟩, ⟨steinbergAlgebraEquivMatrixProduct ℤ _⟩⟩
  intro e₀ e₁ e₂ e₃
  have hdom_eq : ∀ (e : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3))
      (A : Finset (Fin 3)), e.val.dom = (A : Set (Fin 3)) → domFinset3 e.val = A :=
    fun e A hA ↦ by ext x; rw [mem_domFinset3_iff, hA, Finset.mem_coe]
  have hc0 : (domFinset3 e₀.val).card = 0 := by rw [hdom_eq e₀ ∅ (by simp [e₀])]; decide
  have hc1 : (domFinset3 e₁.val).card = 1 := by rw [hdom_eq e₁ {0} (by simp [e₁])]; decide
  have hc2 : (domFinset3 e₂.val).card = 2 := by rw [hdom_eq e₂ {0, 1} (by simp [e₂])]; decide
  have hc3 : (domFinset3 e₃.val).card = 3 := by
    rw [hdom_eq e₃ Finset.univ (by simp [e₃])]; decide
  have hnd : ∀ {e f : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)},
      (domFinset3 e.val).card ≠ (domFinset3 f.val).card → ¬ Semigroup.GreenD e.val f.val :=
    fun hne hd ↦ hne (card_domFinset3_eq_of_greenD hd)
  have hid_eq : ∀ (e : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)) (k : ℕ),
      (domFinset3 e.val).card = k → Fintype.card (IdemInDClass (SymmetricInverseMonoid 3)
        (Quotient.mk (Semigroup.greenDSetoid _) e.val)) =
      Fintype.card {A : Finset (Fin 3) // A.card = k} := fun e k hk ↦
    Fintype.card_congr (idemInDClassEquivFinsetCard e k hk)
  have hmg_eq : ∀ (A : Finset (Fin 3)) (e : Semigroup.IdempotentPoset (SymmetricInverseMonoid 3)),
      e.val = SymmetricInverseMonoid.partialId (A : Set (Fin 3)) →
      Nat.card (Semigroup.IdempotentPoset.MaximalSubgroup e) =
        (Fintype.card {x : Fin 3 // x ∈ A}).factorial := fun A e he ↦ by
    rw [Nat.card_congr (maximalSubgroupPartialIdEquivPerm A e he),
      Nat.card_eq_fintype_card, Fintype.card_perm]
  exact ⟨hnd (by omega), hnd (by omega), hnd (by omega), hnd (by omega), hnd (by omega),
    hnd (by omega), by rw [hid_eq e₀ 0 hc0]; decide, by rw [hid_eq e₁ 1 hc1]; decide,
    by rw [hid_eq e₂ 2 hc2]; decide, by rw [hid_eq e₃ 3 hc3]; decide,
    by rw [hmg_eq ∅ e₀ (by simp [e₀])]; decide, by rw [hmg_eq {0} e₁ (by simp [e₁])]; decide,
    by rw [hmg_eq {0, 1} e₂ (by simp [e₂])]; decide, by rw [hmg_eq Finset.univ e₃ (by
      simp [e₃, SymmetricInverseMonoid.partialId_univ])]; decide⟩
end ConcreteWitness
end PaperLib.GroupTheory.SteinbergEilenbergWreath
