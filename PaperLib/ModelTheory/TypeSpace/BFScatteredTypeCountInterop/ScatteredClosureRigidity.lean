module

public import TauCeti.ModelTheory.Counting.Scattered.Concentration
public import PaperLib.ModelTheory.Definability.DclAclFiberCardInterop.ClosureFiberBounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.ModelTheory.Graph
import TauCeti.Data.Setoid.Isolation
import TauCeti.ModelTheory.BackAndForth.AtomicType
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.Karp
import TauCeti.ModelTheory.BackAndForth.Presentation
import TauCeti.ModelTheory.BackAndForth.TupleSystem
import TauCeti.ModelTheory.Counting.EquivalenceRelation
import TauCeti.ModelTheory.Counting.Scattered.Thin
import TauCeti.ModelTheory.Infinitary.QuantifierRank
import TauCeti.ModelTheory.Infinitary.Semantics
import TauCeti.ModelTheory.RelationalConfiguration.Structure

/-!
# Back-and-Forth Scatteredness, Concentration, Closure Rigidity, and Type-Count Bridge

This module bridges `TauCeti.BFScattered`, `TauCeti.ConcentratedAtBFLevels`, ordinal
back-and-forth equivalence `TauCeti.BFEquiv`, and `TauCeti.BFSmall` with the definable and
algebraic closure operators (`FirstOrder.Language.dcl` and `FirstOrder.Language.acl`) and
complete tuple types under standard Lean axioms.

## Main results

- `PaperLib.ModelTheory.BFScatteredClosureInterop.concentratedAtBFLevels_to_bfScattered_mono`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.bfScattered_union_iff`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.bfScattered_isoSaturation_iff`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.concentratedAtBFLevels_isoSaturation_iff`:
  lattice, countable-union, countable-difference, and isomorphism-saturation invariance laws
  linking `TauCeti.ConcentratedAtBFLevels` and `TauCeti.BFScattered`.
- `PaperLib.ModelTheory.BFScatteredClosureInterop.bfEquiv_omega0_forall_realize_iff`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.bfEquiv_omega0_realize_fiberCardLeFormula_iff`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.bfEquivSetoid_omega0_elementarilyEquivalent`:
  preservation of finitary formulas, fiber-cardinality formulas, and elementary equivalence at
  level `ω₀`.
- `PaperLib.ModelTheory.BFScatteredClosureInterop.dclGenerated_equiv_of_forall_realize_iff`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.aclGenerated_equiv_of_forall_realize_iff`,
  `comap_isoSetoid_eq_bfEquivSetoid_omega0_of_dclEmpty`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.bfScattered_dclGenerated_countableIso`:
  isomorphism rigidity for `dcl`- and `acl`-generated structures (`ω₀` collapse over `∅` and
  `ω₀ + ω₀` collapse over finite parameter tuples), yielding countably many isomorphism classes
  on any back-and-forth scattered or concentrated class and under countable realized type counts.
- `PaperLib.ModelTheory.BFScatteredClosureInterop.finite_autFixing_orbit_of_mem_acl`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.finite_tuple_orbit_of_mem_acl`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.bfScattered_of_bfSmall_decoded`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.bfSmall_single_of_aclEmpty`:
  finiteness of automorphism-stabilizer and `BFEquiv`-all orbits of algebraic tuples, and the
  bridge between `TauCeti.BFSmall` and `TauCeti.BFScattered`.
- `PaperLib.ModelTheory.BFScatteredClosureInterop.dcl_empty_toStructure_eq_empty_of_infinite`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.acl_empty_toStructure_eq_empty_of_infinite`,
  `PaperLib.ModelTheory.BFScatteredClosureInterop.pureEquality_emptyTheory_bfScattered`:
  trivial `dcl`/`acl` on infinite pure-equality structures and back-and-forth scatteredness of
  pure-equality configuration classes.

## References

* C. R. Karp, *Finite-quantifier equivalence*, in *The Theory of Models*, North-Holland, 1965,
  doi:10.1016/b978-0-7204-2233-7.50043-5.
* M. Morley, *The number of countable models*, Journal of Symbolic Logic, 1970,
  doi:10.1017/s0022481200092173.
* H. J. Keisler, *Model Theory For Infinitary Logic*, North-Holland, 1971,
  doi:10.1016/s0049-237x(08)x7034-x.
* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42, Cambridge
  University Press, 1993, doi:10.1017/cbo9780511551574.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217,
  Springer-Verlag, New York, 2002, doi:10.1007/b98860.
-/

public section

open Cardinal FirstOrder FirstOrder.Language Ordinal Set TauCeti TauCeti.RelationalConfiguration
open ModelTheory.BFScatteredClosureInterop

namespace PaperLib.ModelTheory.BFScatteredClosureInterop

section ScatteredAndConcentrationLattice

universe u v

variable {L : Language.{u, v}} [L.IsRelational]

/-- Any subset `K ⊆ C` of a class `C` concentrated at back-and-forth levels is back-and-forth
scattered. -/
theorem concentratedAtBFLevels_to_bfScattered_mono {K C : Set (RelationalConfiguration L ℕ)}
    (hKC : K ⊆ C) (hC : ConcentratedAtBFLevels C) : BFScattered K :=
  (hC.mono hKC).bfScattered

/-- The empty class of configurations is back-and-forth scattered. -/
@[scoped simp]
theorem bfScattered_empty : BFScattered (∅ : Set (RelationalConfiguration L ℕ)) :=
  bfScattered_iff_countable_image.mpr fun _ _ ↦ by simp

/-- The empty class of configurations is concentrated at back-and-forth levels. -/
@[scoped simp]
theorem concentratedAtBFLevels_empty :
    ConcentratedAtBFLevels (∅ : Set (RelationalConfiguration L ℕ)) :=
  @ConcentratedAtBFLevels.of_countable_isoClasses L _ ∅ (by
    rw [Setoid.countable_quotient_comap_val_iff]
    simp)

/-- Any singleton `{c}` of configurations is back-and-forth scattered. -/
@[scoped simp]
theorem bfScattered_singleton (c : RelationalConfiguration L ℕ) :
    BFScattered ({c} : Set (RelationalConfiguration L ℕ)) :=
  bfScattered_iff_countable_image.mpr fun _ _ ↦ by simp

/-- Any singleton `{c}` of configurations is concentrated at back-and-forth levels. -/
@[scoped simp]
theorem concentratedAtBFLevels_singleton (c : RelationalConfiguration L ℕ) :
    ConcentratedAtBFLevels ({c} : Set (RelationalConfiguration L ℕ)) :=
  @ConcentratedAtBFLevels.of_countable_isoClasses L _ {c} (by
    rw [Setoid.countable_quotient_comap_val_iff]
    simp)

/-- Any countable set of configurations is back-and-forth scattered. -/
theorem bfScattered_of_countable {K : Set (RelationalConfiguration L ℕ)} (hK : K.Countable) :
    BFScattered K :=
  bfScattered_iff_countable_image.mpr fun _ _ ↦ hK.image _

/-- Any countable set of configurations is concentrated at back-and-forth levels. -/
theorem concentratedAtBFLevels_of_countable {K : Set (RelationalConfiguration L ℕ)}
    (hK : K.Countable) : ConcentratedAtBFLevels K :=
  @ConcentratedAtBFLevels.of_countable_isoClasses L _ K (by
    rw [Setoid.countable_quotient_comap_val_iff]
    exact hK.image _)

/-- A binary union `K ∪ C` is back-and-forth scattered iff both `K` and `C` are. -/
@[scoped simp]
theorem bfScattered_union_iff {K C : Set (RelationalConfiguration L ℕ)} :
    BFScattered (K ∪ C) ↔ BFScattered K ∧ BFScattered C := by
  simp only [bfScattered_iff_countable_image, image_union, Set.countable_union]
  exact ⟨fun h ↦ ⟨fun α hα ↦ (h α hα).1, fun α hα ↦ (h α hα).2⟩,
    fun ⟨hK, hC⟩ α hα ↦ ⟨hK α hα, hC α hα⟩⟩

/-- Countable indexed unions of back-and-forth scattered sets remain back-and-forth scattered. -/
theorem bfScattered_iUnion {ι : Sort*} [Countable ι]
    {K : ι → Set (RelationalConfiguration L ℕ)} (hK : ∀ i, BFScattered (K i)) :
    BFScattered (⋃ i, K i) := by
  rw [bfScattered_iff_countable_image]
  intro α hα
  rw [image_iUnion]
  exact Set.countable_iUnion fun i ↦ (bfScattered_iff_countable_image.mp (hK i)) α hα

/-- Countable sUnions of back-and-forth scattered sets remain back-and-forth scattered. -/
theorem bfScattered_sUnion {S : Set (Set (RelationalConfiguration L ℕ))} (hS : S.Countable)
    (hmem : ∀ K ∈ S, BFScattered K) : BFScattered (⋃₀ S) := by
  rw [bfScattered_iff_countable_image]
  intro α hα
  have : Quotient.mk (bfEquivSetoid L ℕ α) '' ⋃₀ S =
      ⋃ K ∈ S, Quotient.mk (bfEquivSetoid L ℕ α) '' K := by
    ext q
    simp only [Set.mem_image, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨c, ⟨K, hKS, hcK⟩, hcq⟩ ↦ ⟨K, hKS, c, hcK, hcq⟩,
      fun ⟨K, hKS, c, hcK, hcq⟩ ↦ ⟨c, ⟨K, hKS, hcK⟩, hcq⟩⟩
  rw [this]
  exact hS.biUnion fun K hK ↦ (bfScattered_iff_countable_image.mp (hmem K hK)) α hα

/-- Extending a concentrated set `C` to `K` by adding at most countably many isomorphism classes
preserves concentration at back-and-forth levels. -/
theorem concentratedAtBFLevels_of_sdiff_countable_isoClasses
    {K C : Set (RelationalConfiguration L ℕ)} (hC : ConcentratedAtBFLevels C)
    (hdiff : (Quotient.mk (isoSetoid L ℕ) '' (K \ C)).Countable) :
    ConcentratedAtBFLevels K := by
  rw [concentratedAtBFLevels_iff] at hC ⊢
  intro α hα
  obtain ⟨k, hk⟩ := hC α hα
  refine ⟨k, ?_⟩
  have hsub : {c ∈ K | ¬ bfEquivSetoid L ℕ α c k} ⊆
      {c ∈ C | ¬ bfEquivSetoid L ℕ α c k} ∪ (K \ C) := by
    intro c ⟨hcK, hnc⟩
    by_cases hcC : c ∈ C <;> [exact Or.inl ⟨hcC, hnc⟩; exact Or.inr ⟨hcK, hcC⟩]
  exact (hk.union hdiff).mono (by rw [← image_union]; exact image_mono hsub)

/-- Taking the union with a class meeting countably many isomorphism classes preserves
concentration at back-and-forth levels. -/
theorem concentratedAtBFLevels_union_of_countable_isoClasses_iff
    {B C : Set (RelationalConfiguration L ℕ)}
    (hB : (Quotient.mk (isoSetoid L ℕ) '' B).Countable) :
    ConcentratedAtBFLevels (B ∪ C) ↔ ConcentratedAtBFLevels C := by
  refine ⟨fun hBC ↦ hBC.mono subset_union_right, fun hC ↦ ?_⟩
  refine concentratedAtBFLevels_of_sdiff_countable_isoClasses hC ?_
  exact hB.mono (image_mono fun _ ⟨hx, hnx⟩ ↦ hx.elim id fun hc ↦ absurd hc hnx)

/-- Back-and-forth scatteredness is invariant under isomorphism saturation. -/
@[scoped simp]
theorem bfScattered_isoSaturation_iff (K : Set (RelationalConfiguration L ℕ)) :
    BFScattered (Quotient.mk (isoSetoid L ℕ) ⁻¹' (Quotient.mk (isoSetoid L ℕ) '' K)) ↔
      BFScattered K := by
  let S : Set (RelationalConfiguration L ℕ) :=
    Quotient.mk (isoSetoid L ℕ) ⁻¹' (Quotient.mk (isoSetoid L ℕ) '' K)
  have hKS : K ⊆ S := subset_preimage_image _ _
  refine ⟨fun hS ↦ hS.mono hKS, fun hK ↦ ?_⟩
  rw [bfScattered_iff_countable_image] at hK ⊢
  intro α hα
  have himg : Quotient.mk (bfEquivSetoid L ℕ α) '' S =
      Quotient.mk (bfEquivSetoid L ℕ α) '' K := by
    refine Subset.antisymm ?_ (image_mono hKS)
    rintro _ ⟨c, hcS, rfl⟩
    obtain ⟨d, hdK, hdq⟩ := hcS
    have hiso : isoSetoid L ℕ d c := Quotient.exact hdq
    have hbf : bfEquivSetoid L ℕ α d c := isoSetoid_le_bfEquivSetoid α hiso
    exact ⟨d, hdK, @Quotient.sound _ (bfEquivSetoid L ℕ α) _ _ hbf⟩
  rw [himg]
  exact hK α hα

/-- Concentration at back-and-forth levels is invariant under isomorphism saturation. -/
@[scoped simp]
theorem concentratedAtBFLevels_isoSaturation_iff (K : Set (RelationalConfiguration L ℕ)) :
    ConcentratedAtBFLevels
        (Quotient.mk (isoSetoid L ℕ) ⁻¹' (Quotient.mk (isoSetoid L ℕ) '' K)) ↔
      ConcentratedAtBFLevels K := by
  let S : Set (RelationalConfiguration L ℕ) :=
    Quotient.mk (isoSetoid L ℕ) ⁻¹' (Quotient.mk (isoSetoid L ℕ) '' K)
  have hKS : K ⊆ S := subset_preimage_image _ _
  refine ⟨fun hS ↦ hS.mono hKS, fun hK ↦ ?_⟩
  rw [concentratedAtBFLevels_iff] at hK ⊢
  intro α hα
  obtain ⟨k, hk⟩ := hK α hα
  refine ⟨k, ?_⟩
  have himg : Quotient.mk (isoSetoid L ℕ) '' {c ∈ S | ¬ bfEquivSetoid L ℕ α c k} =
      Quotient.mk (isoSetoid L ℕ) '' {d ∈ K | ¬ bfEquivSetoid L ℕ α d k} := by
    refine Subset.antisymm ?_ (image_mono fun d ⟨hdK, hd⟩ ↦ ⟨hKS hdK, hd⟩)
    rintro _ ⟨c, ⟨hcS, hc⟩, rfl⟩
    obtain ⟨d, hdK, hdq⟩ := hcS
    have hiso : isoSetoid L ℕ d c := Quotient.exact hdq
    have hbf : bfEquivSetoid L ℕ α d c := isoSetoid_le_bfEquivSetoid α hiso
    refine ⟨d, ⟨hdK, fun hdk ↦ hc ((bfEquivSetoid L ℕ α).trans ((bfEquivSetoid L ℕ α).symm hbf)
      hdk)⟩, hdq⟩
  rw [himg]
  exact hk

end ScatteredAndConcentrationLattice

section OmegaLevelAndClosureRigidity

universe u v w w' o

private noncomputable def formulaIExs {L : Language.{u, v}} {α γ : Type*} [Finite γ]
    (φ : L.Formula (α ⊕ γ)) : L.Formula α :=
  (Formula.iAlls γ φ.not).not

private lemma realize_formulaIExs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α γ : Type*} [Finite γ] (φ : L.Formula (α ⊕ γ)) (u : α → M) :
    (formulaIExs φ).Realize u ↔ ∃ z : γ → M, φ.Realize (Sum.elim u z) := by
  simp only [formulaIExs, Formula.realize_not, Formula.realize_iAlls, not_forall, not_not]

private lemma nonempty_of_forall_formula_fin_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ} {a : Fin k → M} {b : Fin k → N}
    (htp : ∀ φ : L.Formula (Fin k), φ.Realize a ↔ φ.Realize b) :
    Nonempty M ↔ Nonempty N := by
  have h1 := htp (formulaIExs (⊤ : L.Formula (Fin k ⊕ Fin 1)))
  rw [realize_formulaIExs, realize_formulaIExs] at h1
  exact ⟨fun ⟨x⟩ ↦ let ⟨z, _⟩ := h1.mp ⟨fun _ ↦ x, by simp⟩; ⟨z 0⟩,
    fun ⟨y⟩ ↦ let ⟨z, _⟩ := h1.mpr ⟨fun _ ↦ y, by simp⟩; ⟨z 0⟩⟩

/-- Back-and-forth equivalence at level `ω₀` preserves and reflects all finitary bounded
formulas `L.BoundedFormula Empty n`. -/
theorem bfEquiv_omega0_forall_realize_iff {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    {a : Fin n → M} {b : Fin n → N}
    (hab : BFEquiv (L := L) (Ordinal.omega0 : Ordinal.{o}) n a b)
    (φ : L.BoundedFormula Empty n) :
    φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b := by
  have hrank : Ordinal.lift.{o} (BoundedFormula.toInf (ι := PUnit.{1}) φ).qrank ≤
      Ordinal.lift.{0} (Ordinal.omega0 : Ordinal.{o}) := by
    rw [Ordinal.lift_omega0]
    exact (Ordinal.lift_lt.mpr (BoundedFormulaInf.qrank_toInf_lt_omega0 φ)).le.trans_eq
      Ordinal.lift_omega0
  rw [← BoundedFormula.realize_toInf (ι := PUnit.{1}) φ Empty.elim a,
    ← BoundedFormula.realize_toInf (ι := PUnit.{1}) φ Empty.elim b]
  exact hab.realize_iff_of_qrank_le (BoundedFormula.toInf (ι := PUnit.{1}) φ) hrank
    Empty.elim Empty.elim

/-- Back-and-forth equivalence at level `ω₀` preserves and reflects all finitary formulas
`L.Formula (Fin n)`. -/
theorem bfEquiv_omega0_realize_formula_iff {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    {a : Fin n → M} {b : Fin n → N}
    (hab : BFEquiv (L := L) (Ordinal.omega0 : Ordinal.{o}) n a b) (φ : L.Formula (Fin n)) :
    φ.Realize a ↔ φ.Realize b := by
  have h := bfEquiv_omega0_forall_realize_iff hab (BoundedFormula.relabel Sum.inr φ)
  rwa [Formula.realize_relabel_sumInr, Formula.realize_relabel_sumInr] at h

/-- Back-and-forth equivalence at level `ω₀` preserves and reflects `fiberCardLeFormula` at any
parameter tuple. -/
theorem bfEquiv_omega0_realize_fiberCardLeFormula_iff {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    {a : Fin n → M} {b : Fin n → N}
    (hab : BFEquiv (L := L) (Ordinal.omega0 : Ordinal.{o}) n a b)
    (φ : L.Formula (Fin n ⊕ Fin 1)) (k : ℕ) :
    (fiberCardLeFormula φ k).Realize a ↔ (fiberCardLeFormula φ k).Realize b :=
  bfEquiv_omega0_realize_formula_iff hab (fiberCardLeFormula φ k)

/-- Configurations equivalent under `bfEquivSetoid L V ω₀` decode to elementarily equivalent
structures. -/
theorem bfEquivSetoid_omega0_elementarilyEquivalent {L : Language.{u, v}} [L.IsRelational]
    {V : Type w} {c d : RelationalConfiguration L V}
    (h : bfEquivSetoid L V (Ordinal.omega0 : Ordinal.{o}) c d) :
    @FirstOrder.Language.ElementarilyEquivalent L V V c.toStructure d.toStructure :=
  @BFEquiv.elementarilyEquivalent L V V c.toStructure d.toStructure _ (bfEquivSetoid_apply.mp h)

private lemma exists_formula_fin_isolating_of_mem_dcl {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} {a : Fin k → M} {x : M} (hx : x ∈ L.dcl M (Set.range a)) :
    ∃ φ : L.Formula (Fin k ⊕ Fin 1),
      ∀ z : M, φ.Realize (Sum.elim a (fun _ ↦ z)) ↔ z = x := by
  obtain ⟨ψ, hxψ, hcard⟩ := fiberCardLeFormula_dcl_mem_iff.mp hx
  let idx : ↥(Set.range a) → Fin k := fun p ↦ Classical.choose p.2
  have hidx (p : ↥(Set.range a)) : a (idx p) = p.1 := Classical.choose_spec p.2
  let φ : L.Formula (Fin k ⊕ Fin 1) := ψ.relabel (Sum.map idx id)
  refine ⟨φ, fun z ↦ ?_⟩
  have hrelab : ∀ y : M, φ.Realize (Sum.elim a (fun _ ↦ y)) ↔
      ψ.Realize (Sum.elim (Subtype.val : Set.range a → M) (fun _ ↦ y)) := fun y ↦ by
    simp only [φ, Formula.realize_relabel]
    exact Eq.to_iff (congr_arg ψ.Realize (funext fun q ↦ match q with
      | .inl p => hidx p
      | .inr _ => rfl))
  have hD : {y : M | ψ.Realize (Sum.elim (Subtype.val : Set.range a → M) (fun _ ↦ y))}.encard ≤
      (1 : ℕ) := (realize_fiberCardLeFormula_iff_encard_le ψ 1 _).mp hcard
  rw [hrelab z]
  exact ⟨fun hy ↦ Set.encard_le_one_iff.mp hD z x hy hxψ, fun hzx ↦ hzx ▸ hxψ⟩

private lemma exists_formula_fin_cardLe_of_mem_acl {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} {a : Fin k → M} {x : M} (hx : x ∈ L.acl M (Set.range a)) :
    ∃ (φ : L.Formula (Fin k ⊕ Fin 1)) (m : ℕ),
      φ.Realize (Sum.elim a (fun _ ↦ x)) ∧ (fiberCardLeFormula φ m).Realize a := by
  obtain ⟨ψ, m, hxψ, hcard⟩ := fiberCardLeFormula_acl_mem_iff.mp hx
  let idx : ↥(Set.range a) → Fin k := fun p ↦ Classical.choose p.2
  have hidx (p : ↥(Set.range a)) : a (idx p) = p.1 := Classical.choose_spec p.2
  let φ : L.Formula (Fin k ⊕ Fin 1) := ψ.relabel (Sum.map idx id)
  have hu : a ∘ idx = (Subtype.val : Set.range a → M) := funext hidx
  refine ⟨φ, m, ?_, ?_⟩
  · rw [Formula.realize_relabel]
    have harg : Sum.elim a (fun _ : Fin 1 ↦ x) ∘ Sum.map idx id =
        Sum.elim (Subtype.val : Set.range a → M) (fun _ : Fin 1 ↦ x) := by
      ext (p | _) <;> [exact hidx p; rfl]
    rwa [harg]
  · rw [realize_fiberCardLeFormula_relabel, hu]
    exact hcard

private lemma realize_iInf_isolating_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k n : ℕ} {a : Fin k → M} (φ_iso : Fin n → L.Formula (Fin k ⊕ Fin 1))
    (g : Fin n → M) (hg : ∀ i z, (φ_iso i).Realize (Sum.elim a (fun _ ↦ z)) ↔ z = g i)
    (w : Fin n → M) :
    (Formula.iInf fun i : Fin n ↦ (φ_iso i).relabel (Sum.map id (fun _ ↦ i))).Realize
      (Sum.elim a w) ↔ w = g := by
  simp only [Formula.realize_iInf, Formula.realize_relabel]
  have harg (u : Fin n → M) (i : Fin n) :
      Sum.elim a u ∘ Sum.map id (fun _ : Fin 1 ↦ i) = Sum.elim a (fun _ : Fin 1 ↦ u i) := by
    ext (_ | _) <;> rfl
  exact ⟨fun h ↦ funext fun i ↦ (hg i (w i)).mp (by simpa only [harg] using h i),
    fun hw i ↦ by subst hw; rw [harg]; exact (hg i (w i)).mpr rfl⟩

/-- **Definable-closure generated rigidity**: if two `L`-structures `M` and `N` satisfy the same
formulas at finite parameter tuples `a : Fin k → M` and `b : Fin k → N` generating their
respective models under definable closure (`L.dcl`), then `M` and `N` are isomorphic. -/
theorem dclGenerated_equiv_of_forall_realize_iff {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ}
    {a : Fin k → M} {b : Fin k → N}
    (htp : ∀ φ : L.Formula (Fin k), φ.Realize a ↔ φ.Realize b)
    (hM : L.dcl M (Set.range a) = Set.univ) (hN : L.dcl N (Set.range b) = Set.univ) :
    Nonempty (M ≃[L] N) := by
  classical
  have hne : Nonempty M ↔ Nonempty N := nonempty_of_forall_formula_fin_iff htp
  by_cases hMe : IsEmpty M
  · have hNe : IsEmpty N := not_nonempty_iff.mp fun h ↦ (not_nonempty_iff.mpr hMe) (hne.mpr h)
    refine ⟨⟨@Equiv.equivOfIsEmpty M N hMe hNe, fun {n} f v ↦ ?_, fun {n} R v ↦ ?_⟩⟩
    · exact False.elim (hNe.false (Structure.funMap f (@Equiv.equivOfIsEmpty M N hMe hNe ∘ v)))
    · cases n with
      | zero =>
        have hL : ((@Equiv.equivOfIsEmpty M N hMe hNe).toFun ∘ v) = Fin.elim0 :=
          Subsingleton.elim _ _
        have hR : v = Fin.elim0 := Subsingleton.elim _ _
        rw [hL, hR]
        let θ : L.Formula (Fin k) := R.formula Fin.elim0
        have h1 := htp θ
        have hM_arg : (fun i : Fin 0 ↦ Term.realize a (Fin.elim0 i : L.Term (Fin k))) = Fin.elim0 :=
          Subsingleton.elim _ _
        have hN_arg : (fun i : Fin 0 ↦ Term.realize b (Fin.elim0 i : L.Term (Fin k))) = Fin.elim0 :=
          Subsingleton.elim _ _
        simp only [θ, Formula.realize_rel, hM_arg, hN_arg] at h1
        exact h1.symm
      | succ n => exact False.elim (hMe.false (v 0))
  · rw [not_isEmpty_iff] at hMe
    have _ : Nonempty N := hne.mp hMe
    choose φ_iso hφ_iso using fun x : M ↦
      exists_formula_fin_isolating_of_mem_dcl (hM ▸ mem_univ x)
    have hN_ex (x : M) : ∃ y : N, (φ_iso x).Realize (Sum.elim b (fun _ ↦ y)) := by
      have hMx : (formulaIExs (φ_iso x)).Realize a := by
        rw [realize_formulaIExs]
        exact ⟨fun _ ↦ x, (hφ_iso x x).mpr rfl⟩
      obtain ⟨z, hz⟩ := (realize_formulaIExs (φ_iso x) b).mp ((htp (formulaIExs (φ_iso x))).mp hMx)
      have hz' : z = (fun _ : Fin 1 ↦ z 0) := funext fun i ↦ by rw [Subsingleton.elim i 0]
      exact ⟨z 0, hz'.symm ▸ hz⟩
    have hN_card (x : M) :
        {y : N | (φ_iso x).Realize (Sum.elim b (fun _ ↦ y))}.encard ≤ (1 : ℕ) := by
      rw [← realize_fiberCardLeFormula_iff_encard_le]
      refine (htp (fiberCardLeFormula (φ_iso x) 1)).mp ?_
      rw [realize_fiberCardLeFormula_iff_encard_le]
      have hset : {z : M | (φ_iso x).Realize (Sum.elim a (fun _ ↦ z))} = {x} :=
        Set.ext fun z ↦ hφ_iso x z
      simp [hset]
    let f : M → N := fun x ↦ Classical.choose (hN_ex x)
    have hf_real (x : M) : (φ_iso x).Realize (Sum.elim b (fun _ ↦ f x)) :=
      Classical.choose_spec (hN_ex x)
    have hf_iso (x : M) (w : N) :
        (φ_iso x).Realize (Sum.elim b (fun _ ↦ w)) ↔ w = f x :=
      ⟨fun hw ↦ Set.encard_le_one_iff.mp (hN_card x) w (f x) hw (hf_real x),
        fun hwf ↦ hwf ▸ hf_real x⟩
    have hf_comp {n : ℕ} (v : Fin n → M) (θ : L.Formula (Fin k ⊕ Fin n)) :
        θ.Realize (Sum.elim a v) ↔ θ.Realize (Sum.elim b (f ∘ v)) := by
      let Ψ : L.Formula (Fin k ⊕ Fin n) :=
        Formula.iInf fun i : Fin n ↦ (φ_iso (v i)).relabel (Sum.map id (fun _ ↦ i))
      have hΨM (w : Fin n → M) : Ψ.Realize (Sum.elim a w) ↔ w = v :=
        realize_iInf_isolating_iff (fun i ↦ φ_iso (v i)) v (fun i ↦ hφ_iso (v i)) w
      have hΨN (w : Fin n → N) : Ψ.Realize (Sum.elim b w) ↔ w = f ∘ v :=
        realize_iInf_isolating_iff (fun i ↦ φ_iso (v i)) (f ∘ v) (fun i ↦ hf_iso (v i)) w
      have hex := htp (formulaIExs (Ψ ⊓ θ))
      simp only [realize_formulaIExs, Formula.realize_inf] at hex
      constructor
      · intro hθM
        obtain ⟨w, hwΨ, hwθ⟩ := hex.mp ⟨v, (hΨM v).mpr rfl, hθM⟩
        rwa [(hΨN w).mp hwΨ] at hwθ
      · intro hθN
        obtain ⟨w, hwΨ, hwθ⟩ := hex.mpr ⟨f ∘ v, (hΨN (f ∘ v)).mpr rfl, hθN⟩
        rwa [(hΨM w).mp hwΨ] at hwθ
    have hfinj : Function.Injective f := by
      intro x₁ x₂ hfx
      let θ : L.Formula (Fin k ⊕ Fin 2) :=
        (Term.var (Sum.inr 0)).equal (Term.var (Sum.inr 1))
      have h1 := hf_comp ![x₁, x₂] θ
      simp only [θ, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Function.comp_apply] at h1
      exact h1.mpr hfx
    have hfsurj : Function.Surjective f := by
      intro y
      obtain ⟨ψ, hψ⟩ := exists_formula_fin_isolating_of_mem_dcl (hN ▸ mem_univ y)
      have hyN : (formulaIExs ψ).Realize b := by
        rw [realize_formulaIExs]
        exact ⟨fun _ ↦ y, (hψ y).mpr rfl⟩
      obtain ⟨z, hz⟩ := (realize_formulaIExs ψ a).mp ((htp (formulaIExs ψ)).mpr hyN)
      have hz' : z = (fun _ : Fin 1 ↦ z 0) := funext fun i ↦ by rw [Subsingleton.elim i 0]
      have hxM : ψ.Realize (Sum.elim a (fun _ ↦ z 0)) := hz'.symm ▸ hz
      have hfx : ψ.Realize (Sum.elim b (fun _ ↦ f (z 0))) := by
        simpa [Function.comp_def] using (hf_comp (fun _ : Fin 1 ↦ z 0) ψ).mp hxM
      exact ⟨z 0, (hψ (f (z 0))).mp hfx⟩
    refine ⟨{
      toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
      map_fun' := fun {n} g v ↦ ?_
      map_rel' := fun {n} R v ↦ ?_
    }⟩
    · change f (Structure.funMap g v) = Structure.funMap g (f ∘ v)
      let substMap : Fin k ⊕ Fin 1 → L.Term (Fin k ⊕ Fin n) :=
        Sum.elim (fun j ↦ Term.var (Sum.inl j))
          (fun _ ↦ Term.func g (fun i ↦ Term.var (Sum.inr i)))
      let θ' : L.Formula (Fin k ⊕ Fin n) := (φ_iso (Structure.funMap g v)).subst substMap
      have hθM : θ'.Realize (Sum.elim a v) := by
        simp only [θ', Formula.Realize, BoundedFormula.realize_subst]
        have harg : (fun p : Fin k ⊕ Fin 1 ↦ (substMap p).realize (Sum.elim a v)) =
            Sum.elim a (fun _ : Fin 1 ↦ Structure.funMap g v) := by
          ext (j | _) <;> [rfl; (simp [substMap, Term.realize_func, Term.realize_var])]
        rw [harg]
        exact (hφ_iso _ _).mpr rfl
      have hθN := (hf_comp v θ').mp hθM
      simp only [θ', Formula.Realize, BoundedFormula.realize_subst] at hθN
      have hargN : (fun p : Fin k ⊕ Fin 1 ↦ (substMap p).realize (Sum.elim b (f ∘ v))) =
          Sum.elim b (fun _ : Fin 1 ↦ Structure.funMap g (f ∘ v)) := by
        ext (j | _) <;> [rfl; (simp [substMap, Term.realize_func, Term.realize_var]; rfl)]
      rw [hargN] at hθN
      exact ((hf_iso (Structure.funMap g v) (Structure.funMap g (f ∘ v))).mp hθN).symm
    · change Structure.RelMap R (f ∘ v) ↔ Structure.RelMap R v
      let θ : L.Formula (Fin k ⊕ Fin n) := R.formula (fun i ↦ Term.var (Sum.inr i))
      simpa only [θ, Formula.realize_rel, Term.realize_var, Sum.elim_inr, Function.comp_def] using
        (hf_comp v θ).symm

private lemma realize_finZero_iff_of_elementarilyEquivalent {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (hee : M ≅[L] N) (φ : L.Formula (Fin 0)) :
    @Formula.Realize L M _ (Fin 0) φ Fin.elim0 ↔ @Formula.Realize L N _ (Fin 0) φ Fin.elim0 := by
  let σ : L.Sentence := φ.relabel finZeroElim
  have hσ := (elementarilyEquivalent_iff.mp hee) σ
  have h1 : ((default : Empty → M) ∘ finZeroElim : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  have h2 : ((default : Empty → N) ∘ finZeroElim : Fin 0 → N) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [σ, Sentence.Realize, Formula.realize_relabel, h1, h2] using hσ

/-- Elementary equivalence implies isomorphism for `dcl(∅)`-generated structures in any
first-order language. -/
theorem dclEmpty_equiv_of_elementarilyEquivalent {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (hee : M ≅[L] N) (hM : L.dcl M ∅ = Set.univ) (hN : L.dcl N ∅ = Set.univ) :
    Nonempty (M ≃[L] N) := by
  refine dclGenerated_equiv_of_forall_realize_iff (a := Fin.elim0) (b := Fin.elim0)
    (realize_finZero_iff_of_elementarilyEquivalent hee) ?_ ?_
  · rw [Set.range_eq_empty]; exact hM
  · rw [Set.range_eq_empty]; exact hN

private lemma aclGenerated_extend_step {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k r : ℕ}
    {a : Fin k → M} {b : Fin k → N} {x : Fin r → M} {y : Fin r → N}
    (hM : L.acl M (Set.range a) = Set.univ)
    (hxy : ∀ φ : L.Formula (Fin k ⊕ Fin r),
      φ.Realize (Sum.elim a x) ↔ φ.Realize (Sum.elim b y))
    (m₀ : M) :
    ∃ n₀ : N, ∀ θ : L.Formula (Fin k ⊕ Fin (r + 1)),
      θ.Realize (Sum.elim a (Fin.snoc x m₀)) ↔ θ.Realize (Sum.elim b (Fin.snoc y n₀)) := by
  classical
  obtain ⟨φ, m, hm₀, hcardM⟩ :=
    exists_formula_fin_cardLe_of_mem_acl (hM ▸ mem_univ m₀)
  have hcardN : (fiberCardLeFormula φ m).Realize b := by
    have harg1 : Sum.elim a x ∘ (Sum.inl : Fin k → Fin k ⊕ Fin r) = a := rfl
    have harg2 : Sum.elim b y ∘ (Sum.inl : Fin k → Fin k ⊕ Fin r) = b := rfl
    have h' := (hxy ((fiberCardLeFormula φ m).relabel Sum.inl)).mp
      (by rwa [Formula.realize_relabel, harg1])
    rwa [Formula.realize_relabel, harg2] at h'
  have hG_fin : {n₀ : N | φ.Realize (Sum.elim b (fun _ ↦ n₀))}.Finite :=
    finite_of_encard_le_coe ((realize_fiberCardLeFormula_iff_encard_le φ m b).mp hcardN)
  by_contra hnone
  push Not at hnone
  have hsep : ∀ n₀ : hG_fin.toFinset, ∃ θ : L.Formula (Fin k ⊕ Fin (r + 1)),
      θ.Realize (Sum.elim a (Fin.snoc x m₀)) ∧ ¬ θ.Realize (Sum.elim b (Fin.snoc y n₀.1)) := by
    intro ⟨n₀, hn₀⟩
    obtain ⟨θ, hθ⟩ := hnone n₀
    rcases hθ with ⟨hm, hn⟩ | ⟨hn, hm⟩
    · exact ⟨θ, hm, hn⟩
    · exact ⟨θ.not, by simpa using hn, by simpa using hm⟩
  choose θ_sep hθM hθN using hsep
  let Θ : L.Formula (Fin k ⊕ Fin (r + 1)) := Formula.iInf θ_sep
  let φ_last : L.Formula (Fin k ⊕ Fin (r + 1)) :=
    φ.relabel (Sum.map id (fun _ ↦ Fin.last r))
  let pack : Fin k ⊕ Fin (r + 1) → (Fin k ⊕ Fin r) ⊕ Fin 1 :=
    Sum.elim (fun j ↦ Sum.inl (Sum.inl j))
      (Fin.snoc (fun i ↦ Sum.inl (Sum.inr i)) (Sum.inr 0))
  let χ : L.Formula (Fin k ⊕ Fin r) := formulaIExs ((φ_last ⊓ Θ).relabel pack)
  have hpack_M (z : Fin 1 → M) :
      Sum.elim (Sum.elim a x) z ∘ pack = Sum.elim a (Fin.snoc x (z 0)) := by
    ext (j | i) <;> [rfl; (induction i using Fin.lastCases <;> simp [pack])]
  have hpack_N (z : Fin 1 → N) :
      Sum.elim (Sum.elim b y) z ∘ pack = Sum.elim b (Fin.snoc y (z 0)) := by
    ext (j | i) <;> [rfl; (induction i using Fin.lastCases <;> simp [pack])]
  have hχM : χ.Realize (Sum.elim a x) := by
    rw [realize_formulaIExs]
    refine ⟨fun _ ↦ m₀, ?_⟩
    simp only [Formula.realize_relabel, hpack_M, Formula.realize_inf, φ_last, Θ,
      Formula.realize_iInf]
    refine ⟨?_, fun n₀ ↦ hθM n₀⟩
    have harg : Sum.elim a (Fin.snoc x m₀) ∘ Sum.map id (fun _ : Fin 1 ↦ Fin.last r) =
        Sum.elim a (fun _ : Fin 1 ↦ m₀) := by
      ext (j | _) <;> simp [Fin.snoc_last]
    rwa [harg]
  have hχN := (hxy χ).mp hχM
  rw [realize_formulaIExs] at hχN
  obtain ⟨z, hz⟩ := hχN
  simp only [Formula.realize_relabel, hpack_N, Formula.realize_inf, φ_last, Θ,
    Formula.realize_iInf] at hz
  have hz_in : z 0 ∈ hG_fin.toFinset := by
    rw [hG_fin.mem_toFinset]
    have harg : Sum.elim b (Fin.snoc y (z 0)) ∘ Sum.map id (fun _ : Fin 1 ↦ Fin.last r) =
        Sum.elim b (fun _ : Fin 1 ↦ z 0) := by
      ext (j | _) <;> simp [Fin.snoc_last]
    simpa only [Set.mem_ofPred_eq, harg] using hz.1
  exact hθN ⟨z 0, hz_in⟩ (hz.2 ⟨z 0, hz_in⟩)

private lemma isTupleBFSystemOfAclGenerated {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ}
    {a : Fin k → M} {b : Fin k → N}
    (htp : ∀ φ : L.Formula (Fin k), φ.Realize a ↔ φ.Realize b)
    (hM : L.acl M (Set.range a) = Set.univ) (hN : L.acl N (Set.range b) = Set.univ) :
    IsTupleBFSystem (L := L)
      {p : Σ r : ℕ, (Fin r → M) × (Fin r → N) |
        ∀ φ : L.Formula (Fin k ⊕ Fin p.1),
          φ.Realize (Sum.elim a p.2.1) ↔ φ.Realize (Sum.elim b p.2.2)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ
    let f₀ : Fin k ⊕ Fin 0 → Fin k := Sum.elim id finZeroElim
    have h := htp (φ.relabel f₀)
    have hM' : Sum.elim a Fin.elim0 = a ∘ f₀ := by ext (j | i) <;> [rfl; exact Fin.elim0 i]
    have hN' : Sum.elim b Fin.elim0 = b ∘ f₀ := by ext (j | i) <;> [rfl; exact Fin.elim0 i]
    simpa [Formula.realize_relabel, hM', hN'] using h
  · intro r x y hxy
    rw [sameAtomicType_iff]
    refine ⟨fun i j ↦ ?_, fun {m} R f ↦ ?_⟩
    · have h := hxy ((Term.var (Sum.inr i)).equal (Term.var (Sum.inr j)))
      simpa only [Formula.realize_equal, Term.realize_var, Sum.elim_inr] using h
    · have h := hxy (R.formula (fun t ↦ Term.var (Sum.inr (f t))))
      simpa only [Formula.realize_rel, Term.realize_var, Sum.elim_inr, Function.comp_def] using h
  · intro r x y hxy m₀
    exact aclGenerated_extend_step hM hxy m₀
  · intro r x y hxy n₀
    obtain ⟨m₀, hm₀⟩ := aclGenerated_extend_step hN (fun φ ↦ (hxy φ).symm) n₀
    exact ⟨m₀, fun θ ↦ (hm₀ θ).symm⟩

/-- **Potential isomorphism of finitely `acl`-generated structures**: in any relational language,
two models whose generating tuples realize the same first-order formulas are potentially
isomorphic. -/
theorem aclGenerated_potentialIso_of_forall_realize_iff {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ}
    {a : Fin k → M} {b : Fin k → N}
    (htp : ∀ φ : L.Formula (Fin k), φ.Realize a ↔ φ.Realize b)
    (hM : L.acl M (Set.range a) = Set.univ) (hN : L.acl N (Set.range b) = Set.univ) :
    PotentialIso (L := L) M N :=
  (isTupleBFSystemOfAclGenerated htp hM hN).potentialIso

/-- **Countable isomorphism of finitely `acl`-generated structures**: if two countable relational
structures realize the same formulas at finite parameter tuples generating them under `L.acl`,
then they are isomorphic. -/
theorem aclGenerated_equiv_of_forall_realize_iff {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    {k : ℕ} {a : Fin k → M} {b : Fin k → N}
    (htp : ∀ φ : L.Formula (Fin k), φ.Realize a ↔ φ.Realize b)
    (hM : L.acl M (Set.range a) = Set.univ) (hN : L.acl N (Set.range b) = Set.univ) :
    Nonempty (M ≃[L] N) :=
  countable_potentialIso_iff_iso.mp (aclGenerated_potentialIso_of_forall_realize_iff htp hM hN)

/-- Collapse at level `ω₀` for `dcl(∅)`-generated configurations on `ℕ`. -/
theorem comap_isoSetoid_eq_bfEquivSetoid_omega0_of_dclEmpty {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, @FirstOrder.Language.dcl L ℕ c.toStructure ∅ = Set.univ) :
    (isoSetoid L ℕ).comap (Subtype.val : K → _) =
      (bfEquivSetoid L ℕ (Ordinal.omega0 : Ordinal.{o})).comap (Subtype.val : K → _) := by
  refine le_antisymm (fun c d hcd ↦ isoSetoid_le_bfEquivSetoid (Ordinal.omega0 : Ordinal.{o}) hcd)
    ?_
  intro c d hcd
  rw [Setoid.comap_rel, isoSetoid_apply]
  have hee := bfEquivSetoid_omega0_elementarilyEquivalent (c := c.1) (d := d.1) hcd
  exact @dclEmpty_equiv_of_elementarilyEquivalent L ℕ ℕ c.1.toStructure d.1.toStructure hee
    (hgen c.1 c.2) (hgen d.1 d.2)

/-- Collapse at level `ω₀` for `acl(∅)`-generated configurations on `ℕ`. -/
theorem comap_isoSetoid_eq_bfEquivSetoid_omega0_of_aclEmpty {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, @FirstOrder.Language.acl L ℕ c.toStructure ∅ = Set.univ) :
    (isoSetoid L ℕ).comap (Subtype.val : K → _) =
      (bfEquivSetoid L ℕ (Ordinal.omega0 : Ordinal.{o})).comap (Subtype.val : K → _) := by
  refine le_antisymm (fun c d hcd ↦ isoSetoid_le_bfEquivSetoid (Ordinal.omega0 : Ordinal.{o}) hcd)
    ?_
  intro c d hcd
  rw [Setoid.comap_rel, isoSetoid_apply]
  have hee := bfEquivSetoid_omega0_elementarilyEquivalent (c := c.1) (d := d.1) hcd
  refine @aclGenerated_equiv_of_forall_realize_iff L _ ℕ ℕ c.1.toStructure d.1.toStructure
    _ _ 0 Fin.elim0 Fin.elim0
    (@realize_finZero_iff_of_elementarilyEquivalent L ℕ ℕ c.1.toStructure d.1.toStructure hee)
    ?_ ?_
  · rw [Set.range_eq_empty]; exact hgen c.1 c.2
  · rw [Set.range_eq_empty]; exact hgen d.1 d.2

/-- **Level `ω₀ + ω₀` back-and-forth collapse for finitely `acl`-generated configurations**:
if every `c ∈ K` satisfies `L.acl c.toStructure (A₀ : Set ℕ) = Set.univ` for some finite parameter
set `A₀ : Finset ℕ`, then isomorphism on `K` coincides with `bfEquivSetoid L ℕ (ω₀ + ω₀)`. -/
theorem comap_isoSetoid_eq_bfEquivSetoid_omega0_add_omega0_of_aclGenerated {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.acl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ) :
    (isoSetoid L ℕ).comap (Subtype.val : K → _) =
      (bfEquivSetoid L ℕ (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{o})).comap
        (Subtype.val : K → _) := by
  refine le_antisymm
    (fun c d hcd ↦ isoSetoid_le_bfEquivSetoid (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{o}) hcd)
    ?_
  intro c d hcd
  rw [Setoid.comap_rel, isoSetoid_apply]
  obtain ⟨A₀, hA₀⟩ := hgen c.1 c.2
  obtain ⟨B₀, hB₀⟩ := hgen d.1 d.2
  let k := A₀.card
  let m := B₀.card
  let a : Fin k → ℕ := fun i ↦ (A₀.equivFin.symm i).1
  let b : Fin m → ℕ := fun j ↦ (B₀.equivFin.symm j).1
  have hrange_a : Set.range a = (A₀ : Set ℕ) :=
    Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (A₀.equivFin.symm i).2,
      fun hx ↦ ⟨A₀.equivFin ⟨x, hx⟩, congr_arg Subtype.val (A₀.equivFin.symm_apply_apply _)⟩⟩
  have hrange_b : Set.range b = (B₀ : Set ℕ) :=
    Set.ext fun x ↦ ⟨fun ⟨j, hj⟩ ↦ hj ▸ (B₀.equivFin.symm j).2,
      fun hx ↦ ⟨B₀.equivFin ⟨x, hx⟩, congr_arg Subtype.val (B₀.equivFin.symm_apply_apply _)⟩⟩
  have hbf : @BFEquiv L _ ℕ ℕ c.1.toStructure d.1.toStructure
      (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{o}) 0 Fin.elim0 Fin.elim0 :=
    bfEquivSetoid_apply.mp hcd
  have hlt : ((Ordinal.omega0 + (m : Ordinal.{o})) + (k : Ordinal.{o})) ≤
      (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{o}) := by
    rw [add_assoc, ← Nat.cast_add]
    exact (add_lt_add_right (Ordinal.natCast_lt_omega0 (m + k)) Ordinal.omega0).le
  have h1 : @BFEquiv L _ ℕ ℕ c.1.toStructure d.1.toStructure
      ((Ordinal.omega0 + (m : Ordinal.{o})) + (k : Ordinal.{o})) 0 Fin.elim0 Fin.elim0 :=
    @BFEquiv.mono L _ ℕ ℕ c.1.toStructure d.1.toStructure 0 Fin.elim0 Fin.elim0
      ((Ordinal.omega0 + (m : Ordinal.{o})) + (k : Ordinal.{o}))
      (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{o}) hbf hlt
  obtain ⟨a', ha'⟩ := @BFEquiv.exists_bfEquiv_append L _ ℕ ℕ c.1.toStructure d.1.toStructure
    (Ordinal.omega0 + (m : Ordinal.{o})) 0 Fin.elim0 Fin.elim0 k h1 a
  have ha'_symm : @BFEquiv L _ ℕ ℕ d.1.toStructure c.1.toStructure
      (Ordinal.omega0 + (m : Ordinal.{o})) (0 + k) (Fin.append Fin.elim0 a')
      (Fin.append Fin.elim0 a) :=
    @BFEquiv.symm L _ ℕ ℕ c.1.toStructure d.1.toStructure (0 + k)
      (Fin.append Fin.elim0 a) (Fin.append Fin.elim0 a')
      (Ordinal.omega0 + (m : Ordinal.{o})) ha'
  obtain ⟨b', hb'⟩ := @BFEquiv.exists_bfEquiv_append L _ ℕ ℕ d.1.toStructure c.1.toStructure
    (Ordinal.omega0 : Ordinal.{o}) (0 + k) (Fin.append Fin.elim0 a') (Fin.append Fin.elim0 a)
    m ha'_symm b
  have hjoint := @BFEquiv.symm L _ ℕ ℕ d.1.toStructure c.1.toStructure ((0 + k) + m)
    (Fin.append (Fin.append Fin.elim0 a') b) (Fin.append (Fin.append Fin.elim0 a) b')
    (Ordinal.omega0 : Ordinal.{o}) hb'
  let u : Fin ((0 + k) + m) → ℕ := Fin.append (Fin.append Fin.elim0 a) b'
  let v : Fin ((0 + k) + m) → ℕ := Fin.append (Fin.append Fin.elim0 a') b
  have htp : ∀ φ : L.Formula (Fin ((0 + k) + m)),
      @Formula.Realize L ℕ c.1.toStructure (Fin ((0 + k) + m)) φ u ↔
        @Formula.Realize L ℕ d.1.toStructure (Fin ((0 + k) + m)) φ v :=
    fun φ ↦ @bfEquiv_omega0_realize_formula_iff L _ ℕ ℕ c.1.toStructure d.1.toStructure
      ((0 + k) + m) u v hjoint φ
  have hsub_u : (A₀ : Set ℕ) ⊆ Set.range u :=
    hrange_a ▸ Set.range_subset_iff.mpr fun i ↦ ⟨Fin.castAdd m (Fin.natAdd 0 i), by
      change Fin.append (Fin.append Fin.elim0 a) b' (Fin.castAdd m (Fin.natAdd 0 i)) = a i
      rw [Fin.append_left, Fin.append_right]⟩
  have hsub_v : (B₀ : Set ℕ) ⊆ Set.range v :=
    hrange_b ▸ Set.range_subset_iff.mpr fun j ↦ ⟨Fin.natAdd (0 + k) j, by
      change Fin.append (Fin.append Fin.elim0 a') b (Fin.natAdd (0 + k) j) = b j
      rw [Fin.append_right]⟩
  have hu_gen : @FirstOrder.Language.acl L ℕ c.1.toStructure (Set.range u) = Set.univ :=
    eq_univ_of_univ_subset (hA₀ ▸ (@FirstOrder.Language.acl L ℕ c.1.toStructure).monotone hsub_u)
  have hv_gen : @FirstOrder.Language.acl L ℕ d.1.toStructure (Set.range v) = Set.univ :=
    eq_univ_of_univ_subset (hB₀ ▸ (@FirstOrder.Language.acl L ℕ d.1.toStructure).monotone hsub_v)
  exact @aclGenerated_equiv_of_forall_realize_iff L _ ℕ ℕ c.1.toStructure d.1.toStructure
    _ _ ((0 + k) + m) u v htp hu_gen hv_gen

/-- **Level `ω₀ + ω₀` back-and-forth collapse for finitely `dcl`-generated configurations**. -/
theorem comap_isoSetoid_eq_bfEquivSetoid_omega0_add_omega0_of_dclGenerated {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.dcl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ) :
    (isoSetoid L ℕ).comap (Subtype.val : K → _) =
      (bfEquivSetoid L ℕ (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{o})).comap
        (Subtype.val : K → _) := by
  refine comap_isoSetoid_eq_bfEquivSetoid_omega0_add_omega0_of_aclGenerated fun c hc ↦ ?_
  obtain ⟨A₀, hA₀⟩ := hgen c hc
  exact ⟨A₀, eq_univ_of_univ_subset (hA₀ ▸ @dcl_subset_acl L ℕ c.toStructure (A₀ : Set ℕ))⟩

private lemma omega0_add_omega0_lt_omega_one :
    (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{0}) < ω₁ := by
  have hcard : ((Ordinal.omega0 + Ordinal.omega0 : Ordinal.{0})).card < ℵ₁ := by
    rw [Ordinal.card_add, Ordinal.card_omega0, Cardinal.add_eq_left le_rfl le_rfl]
    exact Cardinal.aleph0_lt_aleph_one
  exact (Cardinal.lt_ord.mpr hcard).trans_eq (Cardinal.ord_aleph 1)

/-- **Back-and-forth scatteredness yields countably many isomorphism classes on `dcl`-generated
classes**: if `K` is back-and-forth scattered and every `c ∈ K` is finitely `dcl`-generated, then
`K` meets at most countably many isomorphism classes. -/
theorem bfScattered_dclGenerated_countableIso {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)} (hK : BFScattered K)
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.dcl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) := by
  rw [comap_isoSetoid_eq_bfEquivSetoid_omega0_add_omega0_of_dclGenerated.{u, v, 0} hgen]
  exact hK.countable_quotient omega0_add_omega0_lt_omega_one

/-- **Back-and-forth scatteredness yields countably many isomorphism classes on `acl`-generated
classes**. -/
theorem bfScattered_aclGenerated_countableIso {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)} (hK : BFScattered K)
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.acl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) := by
  rw [comap_isoSetoid_eq_bfEquivSetoid_omega0_add_omega0_of_aclGenerated.{u, v, 0} hgen]
  exact hK.countable_quotient omega0_add_omega0_lt_omega_one

/-- Specialization of `bfScattered_dclGenerated_countableIso` to `dcl(∅)`-generated
configurations. -/
theorem bfScattered_dclEmpty_countableIso {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)} (hK : BFScattered K)
    (hgen : ∀ c ∈ K, @FirstOrder.Language.dcl L ℕ c.toStructure ∅ = Set.univ) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) :=
  bfScattered_dclGenerated_countableIso hK fun c hc ↦ ⟨∅, by simpa using hgen c hc⟩

/-- Concentrated classes of finitely `dcl`-generated configurations meet countably many
isomorphism classes. -/
theorem concentratedAtBFLevels_dclGenerated_countableIso {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)} (hK : ConcentratedAtBFLevels K)
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.dcl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) :=
  bfScattered_dclGenerated_countableIso hK.bfScattered hgen

private lemma aclGenerated_iso_of_same_type_pair {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)} {F : K → Finset ℕ}
    (hF : ∀ c : K, @FirstOrder.Language.acl L ℕ c.1.toStructure (F c : Set ℕ) = Set.univ)
    {c d : K}
    (heq : (⟨(F c).card, ⟨{φ : L.Formula (Fin (F c).card) |
        @Formula.Realize L ℕ c.1.toStructure (Fin (F c).card) φ
          (fun i ↦ ((F c).equivFin.symm i).1)},
      c.1, c.2, (fun i ↦ ((F c).equivFin.symm i).1), rfl⟩⟩ :
      Σ k : ℕ, {S : Set (L.Formula (Fin k)) //
        ∃ e ∈ K, ∃ u : Fin k → ℕ,
          S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ e.toStructure (Fin k) φ u}}) =
      ⟨(F d).card, ⟨{φ : L.Formula (Fin (F d).card) |
        @Formula.Realize L ℕ d.1.toStructure (Fin (F d).card) φ
          (fun i ↦ ((F d).equivFin.symm i).1)},
      d.1, d.2, (fun i ↦ ((F d).equivFin.symm i).1), rfl⟩⟩) :
    (isoSetoid L ℕ).comap (Subtype.val : K → _) c d := by
  let Fam : ℕ → Type (max u v) := fun k ↦ {S : Set (L.Formula (Fin k)) //
    ∃ e ∈ K, ∃ u : Fin k → ℕ,
      S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ e.toStructure (Fin k) φ u}}
  have hcard : (F c).card = (F d).card := congrArg Sigma.fst heq
  let u_c : Fin (F c).card → ℕ := fun i ↦ ((F c).equivFin.symm i).1
  let u_d : Fin (F d).card → ℕ := fun i ↦ ((F d).equivFin.symm i).1
  have hset : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
      (v₁ : Fin k₁ → ℕ) (v₂ : Fin k₂ → ℕ)
      (s₁ : Fam k₁) (s₂ : Fam k₂)
      (_ : (⟨k₁, s₁⟩ : Σ k : ℕ, Fam k) = ⟨k₂, s₂⟩)
      (_ : s₁.1 = {φ | @Formula.Realize L ℕ c.1.toStructure (Fin k₁) φ v₁})
      (_ : s₂.1 = {φ | @Formula.Realize L ℕ d.1.toStructure (Fin k₂) φ v₂}),
      ∀ φ : L.Formula (Fin k₁),
        @Formula.Realize L ℕ c.1.toStructure (Fin k₁) φ v₁ ↔
          @Formula.Realize L ℕ d.1.toStructure (Fin k₁) φ (v₂ ∘ Fin.cast hk) := by
    intro k₁ k₂ hk
    cases hk
    intro v₁ v₂ s₁ s₂ hpair hs₁ hs₂ φ
    have hss : s₁.1 = s₂.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hpair).2)
    rw [hs₁, hs₂] at hss
    have hmem : (φ ∈ {φ | @Formula.Realize L ℕ c.1.toStructure (Fin k₁) φ v₁}) ↔
        (φ ∈ {φ | @Formula.Realize L ℕ d.1.toStructure (Fin k₁) φ v₂}) :=
      Eq.to_iff (congrArg (φ ∈ ·) hss)
    simpa only [Set.mem_ofPred_eq, Fin.cast_refl, Function.comp_id] using hmem
  have htp := hset (F c).card (F d).card hcard u_c u_d
    ⟨{φ | @Formula.Realize L ℕ c.1.toStructure (Fin (F c).card) φ u_c}, c.1, c.2, u_c, rfl⟩
    ⟨{φ | @Formula.Realize L ℕ d.1.toStructure (Fin (F d).card) φ u_d}, d.1, d.2, u_d, rfl⟩
    heq rfl rfl
  have hrc : Set.range u_c = (F c : Set ℕ) :=
    Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((F c).equivFin.symm i).2,
      fun hx ↦ ⟨(F c).equivFin ⟨x, hx⟩, congr_arg Subtype.val ((F c).equivFin.symm_apply_apply _)⟩⟩
  have hrd : Set.range (u_d ∘ Fin.cast hcard) = (F d : Set ℕ) :=
    Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((F d).equivFin.symm _).2,
      fun hx ↦ ⟨Fin.cast hcard.symm ((F d).equivFin ⟨x, hx⟩), by
        change ((F d).equivFin.symm (Fin.cast hcard (Fin.cast hcard.symm ((F d).equivFin ⟨x,
          hx⟩)))).1 = x; simp⟩⟩
  rw [Setoid.comap_rel, isoSetoid_apply]
  exact @aclGenerated_equiv_of_forall_realize_iff L _ ℕ ℕ c.1.toStructure d.1.toStructure
    _ _ (F c).card u_c (u_d ∘ Fin.cast hcard) htp (hrc ▸ hF c) (hrd ▸ hF d)

/-- **Small realized type space implies countably many isomorphism classes under finite
`acl`-generation**: if every `c ∈ K` is finitely `acl`-generated and `K` realizes countably many
complete `k`-types for each `k : ℕ`, then `K` meets countably many isomorphism classes. -/
theorem countable_isoClasses_of_aclGenerated_of_countable_types {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.acl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ)
    (htypes : ∀ k : ℕ, Countable {S : Set (L.Formula (Fin k)) //
      ∃ c ∈ K, ∃ u : Fin k → ℕ,
        S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ c.toStructure (Fin k) φ u}}) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) := by
  classical
  let Tgt := Σ k : ℕ, {S : Set (L.Formula (Fin k)) //
    ∃ c ∈ K, ∃ u : Fin k → ℕ,
      S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ c.toStructure (Fin k) φ u}}
  have : Countable Tgt := @instCountableSigma ℕ _ _ htypes
  choose F hF using fun c : K ↦ hgen c.1 c.2
  let inv : K → Tgt := fun c ↦
    ⟨(F c).card, ⟨{φ | @Formula.Realize L ℕ c.1.toStructure (Fin (F c).card) φ
        (fun i ↦ ((F c).equivFin.symm i).1)},
      c.1, c.2, (fun i ↦ ((F c).equivFin.symm i).1), rfl⟩⟩
  let qmap : Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _)) → Tgt :=
    fun q ↦ inv q.out
  have hqinj : Function.Injective qmap := fun q₁ q₂ hq ↦
    Quotient.out_eq q₁ ▸ Quotient.out_eq q₂ ▸
      Quotient.sound (aclGenerated_iso_of_same_type_pair hF hq)
  exact hqinj.countable

/-- **Small realized type space implies back-and-forth scatteredness under finite
`acl`-generation**. -/
theorem bfScattered_of_aclGenerated_of_countable_types {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.acl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ)
    (htypes : ∀ k : ℕ, Countable {S : Set (L.Formula (Fin k)) //
      ∃ c ∈ K, ∃ u : Fin k → ℕ,
        S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ c.toStructure (Fin k) φ u}}) :
    BFScattered K := by
  have := countable_isoClasses_of_aclGenerated_of_countable_types hgen htypes
  exact BFScattered.of_countable_isoClasses

/-- **Small realized type space implies countably many isomorphism classes under finite
`dcl`-generation**. -/
theorem countable_isoClasses_of_dclGenerated_of_countable_types {L : Language.{u, v}}
    [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.dcl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ)
    (htypes : ∀ k : ℕ, Countable {S : Set (L.Formula (Fin k)) //
      ∃ c ∈ K, ∃ u : Fin k → ℕ,
        S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ c.toStructure (Fin k) φ u}}) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) :=
  countable_isoClasses_of_aclGenerated_of_countable_types
    (fun c hc ↦ let ⟨A₀, hA₀⟩ := hgen c hc
      ⟨A₀, eq_univ_of_univ_subset (hA₀ ▸ @dcl_subset_acl L ℕ c.toStructure (A₀ : Set ℕ))⟩)
    htypes

/-- **Small realized type space implies back-and-forth scatteredness under finite
`dcl`-generation**. -/
theorem bfScattered_of_dclGenerated_of_countable_types {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)}
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.dcl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ)
    (htypes : ∀ k : ℕ, Countable {S : Set (L.Formula (Fin k)) //
      ∃ c ∈ K, ∃ u : Fin k → ℕ,
        S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ c.toStructure (Fin k) φ u}}) :
    BFScattered K := by
  have := countable_isoClasses_of_dclGenerated_of_countable_types hgen htypes
  exact BFScattered.of_countable_isoClasses

/-- Over any first-order theory `T` realizing countably many `n`-types over countable models in
universe `w` for each `n : ℕ` (a small theory), any finitely `acl`-generated class of models of
`T` on `ℕ` has countably many isomorphism classes and is back-and-forth scattered. -/
theorem bfScattered_of_aclGenerated_of_small_theory {L : Language.{u, v}} [L.IsRelational]
    {T : L.Theory}
    (hsmall : ∀ n : ℕ, Countable {S : Set (L.Formula (Fin n)) //
      ∃ (M : Type w) (_ : Countable M) (_ : L.Structure M) (_ : M ⊨ T) (u : Fin n → M),
        S = {φ : L.Formula (Fin n) | φ.Realize u}})
    {K : Set (RelationalConfiguration L ℕ)}
    (hmod : ∀ c ∈ K, @Theory.Model L ℕ c.toStructure T)
    (hgen : ∀ c ∈ K, ∃ A₀ : Finset ℕ,
      @FirstOrder.Language.acl L ℕ c.toStructure (A₀ : Set ℕ) = Set.univ) :
    BFScattered K ∧ Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) := by
  have htypes : ∀ k : ℕ, Countable {S : Set (L.Formula (Fin k)) //
      ∃ c ∈ K, ∃ u : Fin k → ℕ,
        S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ c.toStructure (Fin k) φ u}} := fun k ↦ by
    have _ := hsmall k
    let Cod := {S : Set (L.Formula (Fin k)) //
      ∃ (M : Type w) (_ : Countable M) (_ : L.Structure M) (_ : M ⊨ T) (u : Fin k → M),
        S = {φ : L.Formula (Fin k) | φ.Realize u}}
    let f : {S : Set (L.Formula (Fin k)) //
        ∃ c ∈ K, ∃ u : Fin k → ℕ,
          S = {φ : L.Formula (Fin k) | @Formula.Realize L ℕ c.toStructure (Fin k) φ u}} → Cod :=
      fun s ↦
        let S₀ : L.Structure ℕ := s.2.choose.toStructure
        let S₁ : L.Structure (ULift.{w} ℕ) :=
          @Equiv.inducedStructure L ℕ (ULift.{w} ℕ) S₀ Equiv.ulift.symm
        let iso : @Language.Equiv L ℕ (ULift.{w} ℕ) S₀ S₁ :=
          @Equiv.inducedStructureEquiv L ℕ (ULift.{w} ℕ) S₀ Equiv.ulift.symm
        let emb := @Equiv.toElementaryEmbedding L ℕ (ULift.{w} ℕ) S₀ S₁ iso
        ⟨s.1, ULift.{w} ℕ, inferInstance, S₁, (@Theory.model_iff L (ULift.{w} ℕ) S₁ T).mpr
          fun σ hσ ↦ (@ElementaryEmbedding.map_sentence L ℕ (ULift.{w} ℕ) S₀ S₁ emb σ).mp
            ((@Theory.model_iff L ℕ S₀ T).mp (hmod _ s.2.choose_spec.1) σ hσ),
          iso ∘ s.2.choose_spec.2.choose, s.2.choose_spec.2.choose_spec.trans (Set.ext fun φ ↦ by
            have hmap := @ElementaryEmbedding.map_formula L ℕ (ULift.{w} ℕ) S₀ S₁ emb (Fin k) φ
              s.2.choose_spec.2.choose
            rw [@Equiv.coe_toElementaryEmbedding L ℕ (ULift.{w} ℕ) S₀ S₁ iso] at hmap
            simpa only [Set.mem_ofPred_eq] using hmap.symm)⟩
    exact Function.Injective.countable (f := f) fun s₁ s₂ h ↦
      Subtype.ext (congr_arg (Subtype.val : Cod → _) h)
  exact ⟨bfScattered_of_aclGenerated_of_countable_types hgen htypes,
    countable_isoClasses_of_aclGenerated_of_countable_types hgen htypes⟩

end OmegaLevelAndClosureRigidity

section AlgebraicClosureTupleOrbitsAndSmallness

universe u v w w'

/-- Every element `b ∈ L.acl M A` has a finite orbit under automorphisms of `M` fixing `A`
pointwise. -/
theorem finite_autFixing_orbit_of_mem_acl {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {b : M} (hb : b ∈ L.acl M A) :
    {y : M | ∃ e : M ≃[L] M, (∀ a ∈ A, e a = a) ∧ e b = y}.Finite := by
  obtain ⟨D, hD_def, hD_fin, hbD⟩ := mem_acl_iff.mp hb
  refine hD_fin.subset ?_
  rintro y ⟨e, heA, rfl⟩
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD_def
  obtain ⟨φ, hφ⟩ := hD_def
  have hmem (z : M) : z ∈ D ↔ φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ z)) := by
    have h0 := congrArg ((fun _ : Fin 1 ↦ z) ∈ ·) hφ
    simpa only [Set.mem_ofPred_eq] using h0.to_iff
  have hb_real := (hmem b).mp hbD
  have he_real : φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ e b)) := by
    have hcomp : Sum.elim (Subtype.val : A → M) (fun _ : Fin 1 ↦ e b) =
        e ∘ Sum.elim (Subtype.val : A → M) (fun _ : Fin 1 ↦ b) := by
      ext (a | _)
      · exact (heA a.1 a.2).symm
      · rfl
    rw [hcomp, ← e.coe_toElementaryEmbedding, e.toElementaryEmbedding.map_formula]
    exact hb_real
  exact (hmem (e b)).mpr he_real

/-- Any finite tuple `b : Fin k → M` whose coordinates lie in `L.acl M (Set.range a)` has finite
orbit under `L`-automorphisms fixing `a` pointwise. -/
theorem finite_tuple_orbit_of_mem_acl {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n k : ℕ} {a : Fin n → M} {b : Fin k → M} (hb : ∀ i : Fin k, b i ∈ L.acl M (Set.range a)) :
    {b' : Fin k → M | ∃ e : M ≃[L] M, (∀ j : Fin n, e (a j) = a j) ∧ e ∘ b = b'}.Finite := by
  let O : Fin k → Set M := fun i ↦
    {y : M | ∃ e : M ≃[L] M, (∀ x ∈ Set.range a, e x = x) ∧ e (b i) = y}
  have hO_fin (i : Fin k) : (O i).Finite := finite_autFixing_orbit_of_mem_acl (hb i)
  have hpi : (Set.univ.pi O).Finite := Set.Finite.pi hO_fin
  refine hpi.subset ?_
  rintro b' ⟨e, he, rfl⟩ i _
  refine ⟨e, ?_, rfl⟩
  rintro _ ⟨j, rfl⟩
  exact he j

/-- In a countable relational structure, any finite tuple `b` algebraic over `Set.range a` has a
finite class of extensions `b'` sharing all ordinal back-and-forth equivalence levels with `b`
over `a`. -/
theorem finite_bfEquiv_all_orbit_of_mem_acl {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} [L.Structure M] [Countable M] {n k : ℕ} {a : Fin n → M} {b : Fin k → M}
    (hb : ∀ i : Fin k, b i ∈ L.acl M (Set.range a)) :
    {b' : Fin k → M | ∀ α : Ordinal.{w},
      BFEquiv (L := L) α (n + k) (Fin.append a b) (Fin.append a b')}.Finite := by
  refine (finite_tuple_orbit_of_mem_acl hb).subset ?_
  intro b' hb'
  obtain ⟨e, he⟩ := bfEquiv_all_iff_exists_equiv_comp_eq.mp hb'
  refine ⟨e, ?_, ?_⟩
  · intro j
    have hj := congrFun he (Fin.castAdd k j)
    simpa [Fin.append_left] using hj
  · ext i
    have hi := congrFun he (Fin.natAdd n i)
    simpa [Fin.append_right] using hi

/-- Isomorphisms preserve `L.acl`-closed sets. -/
theorem equiv_isClosed_acl_image {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (A : Set M) :
    (L.acl M).IsClosed A ↔ (L.acl N).IsClosed (e '' A) := by
  rw [isClosed_acl_iff, isClosed_acl_iff, e.image_acl]
  refine ⟨fun h ↦ by rw [h], fun h ↦ Set.ext fun x ↦ ?_⟩
  have hx := congrArg (e x ∈ ·) h
  simpa only [e.injective.mem_set_image] using hx.to_iff

/-- Any class `K : Set (RelationalConfiguration L ℕ)` whose decoded structures satisfy `BFSmall`
is back-and-forth scattered. -/
theorem bfScattered_of_bfSmall_decoded {L : Language.{u, v}} [L.IsRelational]
    {K : Set (RelationalConfiguration L ℕ)}
    (h : @BFSmall L _ K (fun _ ↦ ℕ) fun c ↦ c.1.toStructure) : BFScattered K := by
  rw [bfScattered_iff]
  intro α hα
  have := @BFSmall.countable_quotient L _ K (fun _ ↦ ℕ) (fun c ↦ c.1.toStructure) h α hα 0
  have hcomap : (bfEquivSetoid L ℕ α).comap (Subtype.val : K → _) =
      (@bfTupleSetoid L _ K (fun _ ↦ ℕ) (fun c ↦ c.1.toStructure) α 0).comap
        fun c ↦ ⟨c, Fin.elim0⟩ :=
    Setoid.ext fun c d ↦ by
      simp only [Setoid.comap_rel]
      exact bfEquivSetoid_apply.trans (@bfTupleSetoid_apply L _ K (fun _ ↦ ℕ)
        (fun c ↦ c.1.toStructure) α 0 ⟨c, Fin.elim0⟩ ⟨d, Fin.elim0⟩).symm
  rw [hcomap]
  exact Countable.of_equiv _ (Setoid.comapQuotientEquiv _ _).symm

/-- Any countable relational structure generated by `L.acl M ∅ = Set.univ` is level-by-level
small (`BFSmall`). -/
theorem bfSmall_single_of_aclEmpty {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} [L.Structure M] [Countable M] (hacl : L.acl M ∅ = Set.univ) :
    BFSmall L (fun _ : Unit ↦ M) := by
  classical
  let F : Unit → Type w := fun _ ↦ M
  let _ : ∀ i : Unit, L.Structure (F i) := fun _ ↦ inferInstance
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have : Countable (Σ i : Unit, Fin n → F i) := inferInstance
    exact Quotient.mk_surjective.countable
  · intro α _ n
    have hsub : bfExtensionSpectra L F α n ⊆ Set.range (bfExtensionSpectrum L F α n) := by
      intro s hs
      exact mem_bfExtensionSpectra.mp hs
    exact (Set.countable_range _).mono hsub
  · intro α _ hlim n
    rw [Setoid.isolatedBy_iff]
    rintro ⟨⟨⟩, a⟩
    choose φ_a k_a hφa hcarda using fun i : Fin n ↦
      fiberCardLeFormula_acl_mem_iff.mp (hacl ▸ mem_univ (a i))
    let D : Fin n → Set M := fun i ↦
      {z : M | (φ_a i).Realize (Sum.elim (Subtype.val : (∅ : Set M) → M) (fun _ ↦ z))}
    have hD_fin (i : Fin n) : (D i).Finite :=
      finite_of_encard_le_coe ((realize_fiberCardLeFormula_iff_encard_le (φ_a i) (k_a i) _).mp
        (hcarda i))
    let Φ_fin : L.Formula (Fin n) :=
      Formula.iInf fun i : Fin n ↦
        (φ_a i).relabel (Sum.elim (fun p ↦ False.elim (Set.notMem_empty p.1 p.2)) (fun _ ↦ i))
    let Φ : L.BoundedFormula Empty n := BoundedFormula.relabel Sum.inr Φ_fin
    have hΦ_real (b : Fin n → M) : Φ.Realize Empty.elim b ↔ ∀ i : Fin n, b i ∈ D i := by
      simp only [Φ, Formula.realize_relabel_sumInr, Φ_fin, Formula.realize_iInf,
        Formula.realize_relabel]
      refine forall_congr' fun i ↦ Eq.to_iff (congr_arg (φ_a i).Realize (funext fun q ↦ ?_))
      rcases q with p | j
      · exact False.elim (Set.notMem_empty p.1 p.2)
      · rfl
    have hΦ_a : Φ.Realize Empty.elim a := (hΦ_real a).mpr fun i ↦ hφa i
    let q0 : Ordinal.{0} := (BoundedFormula.toInf (ι := PUnit.{1}) Φ).qrank
    obtain ⟨m0, hm0⟩ := Ordinal.lt_omega0.mp (BoundedFormulaInf.qrank_toInf_lt_omega0 Φ)
    have hnat_lt : ∀ k : ℕ, (k : Ordinal.{0}) < α := by
      intro k
      induction k with
      | zero => simpa using hlim.bot_lt
      | succ k ih => simpa [Order.succ_eq_add_one] using hlim.succ_lt ih
    have hq0_lt : q0 < α := by
      dsimp [q0]
      rw [hm0]
      exact hnat_lt m0
    let B : Set (Fin n → M) := Set.univ.pi D
    have hB_fin : B.Finite := Set.Finite.pi hD_fin
    let Bad : Set (Fin n → M) := {b ∈ B | ¬ BFEquiv (L := L) α n a b}
    have hBad_fin : Bad.Finite := hB_fin.subset fun _ hb ↦ hb.1
    have hsep : ∀ b : hBad_fin.toFinset, ∃ β : Ordinal.{0}, β < α ∧
        ¬ BFEquiv (L := L) β n a b.1 := by
      intro ⟨b, hb⟩
      have hnot : ¬ BFEquiv (L := L) α n a b := (hBad_fin.mem_toFinset.mp hb).2
      rw [BFEquiv.limit hlim] at hnot
      push Not at hnot
      exact hnot
    choose β_b hβ_lt hβ_not using hsep
    let β : Ordinal.{0} := max q0 (hBad_fin.toFinset.attach.sup β_b)
    have hβ_lt_α : β < α :=
      max_lt hq0_lt ((Finset.sup_lt_iff hlim.bot_lt).mpr fun x _ ↦ hβ_lt x)
    refine ⟨⟨β, hβ_lt_α⟩, ?_⟩
    rintro ⟨⟨⟩, b⟩ hxy
    rw [bfTupleSetoid_apply] at hxy ⊢
    have hq0_le : q0 ≤ β := le_max_left _ _
    have hbB : b ∈ B := by
      intro i _
      have hreal := (hxy.realize_iff_of_qrank_le (BoundedFormula.toInf (ι := PUnit.{1}) Φ)
        (by simpa using hq0_le) Empty.elim Empty.elim).mp
        ((BoundedFormula.realize_toInf Φ Empty.elim a).mpr hΦ_a)
      exact (hΦ_real b).mp ((BoundedFormula.realize_toInf Φ Empty.elim b).mp hreal) i
    by_contra hnot_α
    have hb_in : b ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr ⟨hbB, hnot_α⟩
    exact hβ_not ⟨b, hb_in⟩
      (hxy.mono ((Finset.le_sup (Finset.mem_attach _ ⟨b, hb_in⟩)).trans (le_max_right _ _)))

end AlgebraicClosureTupleOrbitsAndSmallness

section PureEqualityAndCantorAntichainWitnesses

universe u v w

/-- In any infinite pure-equality structure (`Language.empty`), `dcl ∅ = ∅`. -/
theorem dcl_empty_toStructure_eq_empty_of_infinite (M : Type w) [Infinite M]
    [Language.empty.Structure M] :
    Language.empty.dcl M ∅ = ∅ :=
  dcl_empty_eq_empty M

/-- In any infinite pure-equality structure (`Language.empty`), `acl ∅ = ∅`. -/
theorem acl_empty_toStructure_eq_empty_of_infinite (M : Type w) [Infinite M]
    [Language.empty.Structure M] :
    Language.empty.acl M ∅ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨D, hD_def, hD_fin, hxD⟩ := mem_acl_iff.mp hx
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD_def
  obtain ⟨φ, hφ⟩ := hD_def
  have hmem (z : M) : z ∈ D ↔ φ.Realize (Sum.elim (Subtype.val : (∅ : Set M) → M) (fun _ ↦ z)) := by
    have h0 := congrArg ((fun _ : Fin 1 ↦ z) ∈ ·) hφ
    simpa only [Set.mem_ofPred_eq] using h0.to_iff
  have huniv : D = Set.univ := by
    classical
    refine eq_univ_of_forall fun y ↦ ?_
    let e : M ≃[Language.empty] M :=
      { toEquiv := _root_.Equiv.swap x y
        map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun R ↦ Empty.elim R }
    have hx_real := (hmem x).mp hxD
    have hy_real : φ.Realize (Sum.elim (Subtype.val : (∅ : Set M) → M) (fun _ ↦ y)) := by
      have hcomp : Sum.elim (Subtype.val : (∅ : Set M) → M) (fun _ : Fin 1 ↦ y) =
          e ∘ Sum.elim (Subtype.val : (∅ : Set M) → M) (fun _ : Fin 1 ↦ x) := by
        ext (p | _)
        · exact False.elim (Set.notMem_empty p.1 p.2)
        · exact (_root_.Equiv.swap_apply_left x y).symm
      rw [hcomp, ← e.coe_toElementaryEmbedding, e.toElementaryEmbedding.map_formula]
      exact hx_real
    exact (hmem y).mpr hy_real
  rw [huniv] at hD_fin
  exact Set.infinite_univ hD_fin

/-- Pure equality on any set of configurations on `ℕ` is both concentrated at back-and-forth
levels and back-and-forth scattered. -/
theorem pureEquality_emptyTheory_bfScattered (K : Set (RelationalConfiguration Language.empty ℕ)) :
    ConcentratedAtBFLevels K ∧ BFScattered K := by
  have hsub : Subsingleton (RelationalConfiguration Language.empty ℕ) :=
    ⟨fun c d ↦ by ext ⟨_, R, _⟩; exact Empty.elim R⟩
  have hc : K.Countable := Set.Subsingleton.countable (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨concentratedAtBFLevels_of_countable hc, bfScattered_of_countable hc⟩

/-- **Positive pure-equality witness**: the full space of pure-equality configurations
(`Language.empty`) on `ℕ` is concentrated at back-and-forth levels and back-and-forth
scattered, has a unique isomorphism class (`#(Quotient (isoSetoid Language.empty ℕ)) = 1`),
and satisfies `dcl ∅ = ∅` and `acl ∅ = ∅` at every configuration. -/
private theorem pureEqualityTheory_bfScattered_witness :
    ConcentratedAtBFLevels (Set.univ : Set (RelationalConfiguration Language.empty ℕ)) ∧
      BFScattered (Set.univ : Set (RelationalConfiguration Language.empty ℕ)) ∧
        #(Quotient (isoSetoid Language.empty ℕ)) = 1 ∧
          (∀ c : RelationalConfiguration Language.empty ℕ,
            @FirstOrder.Language.dcl Language.empty ℕ c.toStructure ∅ = ∅ ∧
              @FirstOrder.Language.acl Language.empty ℕ c.toStructure ∅ = ∅) := by
  have h1 := pureEquality_emptyTheory_bfScattered
    (Set.univ : Set (RelationalConfiguration Language.empty ℕ))
  have hsub : Subsingleton (RelationalConfiguration Language.empty ℕ) :=
    ⟨fun c d ↦ by ext ⟨_, R, _⟩; exact Empty.elim R⟩
  have hq_sub : Subsingleton (Quotient (isoSetoid Language.empty ℕ)) :=
    Quotient.mk_surjective.subsingleton
  have hq_ne : Nonempty (Quotient (isoSetoid Language.empty ℕ)) :=
    ⟨Quotient.mk _ (@ofStructure Language.empty ℕ emptyStructure)⟩
  have hcard : #(Quotient (isoSetoid Language.empty ℕ)) = 1 := Cardinal.mk_eq_one _
  refine ⟨h1.1, h1.2, hcard, fun c ↦ ?_⟩
  let _ : Language.empty.Structure ℕ := c.toStructure
  exact ⟨dcl_empty_toStructure_eq_empty_of_infinite ℕ,
    acl_empty_toStructure_eq_empty_of_infinite ℕ⟩

private noncomputable def markedRayConfig (k : ℕ) : RelationalConfiguration Language.graph ℕ :=
  @ofStructure Language.graph ℕ
    { funMap := fun f ↦ Empty.elim f
      RelMap := fun {_} R v ↦ match R with
        | .adj => v 0 + 1 = v 1 ∨ (v 0 = v 1 ∧ (v 0 = 0 ∨ v 0 = k + 1)) }

private lemma markedRayConfig_relMap (k x y : ℕ) :
    @Structure.RelMap Language.graph ℕ (markedRayConfig k).toStructure 2 Language.adj ![x, y] ↔
      x + 1 = y ∨ (x = y ∧ (x = 0 ∨ x = k + 1)) := by
  rw [markedRayConfig, toStructure_ofStructure]
  rfl

private noncomputable def markedRayZeroFormula : Language.graph.Formula (Fin 1) :=
  Formula.iAlls (Fin 1)
    ((Language.adj.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))).imp
      ((Term.var (Sum.inr 0)).equal (Term.var (Sum.inl 0))))

private lemma markedRayZeroFormula_realize' (S : Language.graph.Structure ℕ) {k : ℕ}
    (hS : ∀ x y : ℕ, @Structure.RelMap Language.graph ℕ S 2 Language.adj ![x, y] ↔
      x + 1 = y ∨ (x = y ∧ (x = 0 ∨ x = k + 1))) (z : ℕ) :
    @Formula.Realize Language.graph ℕ S (Fin 1) markedRayZeroFormula (fun _ ↦ z) ↔ z = 0 := by
  let _ : Language.graph.Structure ℕ := S
  have hS' : ∀ x y : ℕ, Structure.RelMap (L := Language.graph) Language.adj ![x, y] ↔
      x + 1 = y ∨ (x = y ∧ (x = 0 ∨ x = k + 1)) := hS
  change markedRayZeroFormula.Realize (fun _ ↦ z) ↔ z = 0
  simp only [markedRayZeroFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hz
    cases z with
    | zero => rfl
    | succ m =>
      have hmeq : m = m + 1 := hz (fun _ ↦ m) ((hS' m (m + 1)).mpr (Or.inl rfl))
      omega
  · rintro rfl u hu
    rw [hS'] at hu
    omega

private lemma markedRayZeroFormula_realize (k z : ℕ) :
    @Formula.Realize Language.graph ℕ (markedRayConfig k).toStructure (Fin 1)
        markedRayZeroFormula (fun _ ↦ z) ↔ z = 0 :=
  markedRayZeroFormula_realize' (markedRayConfig k).toStructure (markedRayConfig_relMap k) z

private noncomputable def markedRayNodeFormula : ℕ → Language.graph.Formula (Fin 1)
  | 0 => markedRayZeroFormula
  | n + 1 =>
    formulaIExs
      (((markedRayNodeFormula n).relabel (fun _ ↦ Sum.inr (0 : Fin 1))) ⊓
        Language.adj.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
        ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0))).not)

private lemma markedRayNodeFormula_realize' (S : Language.graph.Structure ℕ) {k : ℕ}
    (hS : ∀ x y : ℕ, @Structure.RelMap Language.graph ℕ S 2 Language.adj ![x, y] ↔
      x + 1 = y ∨ (x = y ∧ (x = 0 ∨ x = k + 1))) (n z : ℕ) :
    @Formula.Realize Language.graph ℕ S (Fin 1) (markedRayNodeFormula n) (fun _ ↦ z) ↔
      z = n := by
  let _ : Language.graph.Structure ℕ := S
  have hS' : ∀ x y : ℕ, Structure.RelMap (L := Language.graph) Language.adj ![x, y] ↔
      x + 1 = y ∨ (x = y ∧ (x = 0 ∨ x = k + 1)) := hS
  change (markedRayNodeFormula n).Realize (fun _ ↦ z) ↔ z = n
  induction n generalizing z with
  | zero => exact markedRayZeroFormula_realize' S hS z
  | succ n ih =>
    simp only [markedRayNodeFormula, realize_formulaIExs, Formula.realize_inf,
      Formula.realize_relabel, Formula.realize_not, Formula.realize_rel₂,
      Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨x, ⟨hx, hadj⟩, hne⟩
      have harg : (Sum.elim (fun _ : Fin 1 ↦ z) x ∘ fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) =
          (fun _ : Fin 1 ↦ x 0) := rfl
      have hx0 : x 0 = n := (ih (x 0)).mp (by rwa [harg] at hx)
      rw [hS'] at hadj
      omega
    · rintro rfl
      refine ⟨fun _ ↦ n, ⟨⟨?_, (hS' n (n + 1)).mpr (Or.inl rfl)⟩, by dsimp only; omega⟩⟩
      have harg : (Sum.elim (fun _ : Fin 1 ↦ n + 1) (fun _ : Fin 1 ↦ n) ∘
          fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) = (fun _ : Fin 1 ↦ n) := rfl
      rw [harg]
      exact (ih n).mpr rfl

private lemma markedRayNodeFormula_realize (k n z : ℕ) :
    @Formula.Realize Language.graph ℕ (markedRayConfig k).toStructure (Fin 1)
        (markedRayNodeFormula n) (fun _ ↦ z) ↔ z = n :=
  markedRayNodeFormula_realize' (markedRayConfig k).toStructure (markedRayConfig_relMap k) n z

private lemma markedRaySelfLoop_realize_iff (S : Language.graph.Structure ℕ) (m : ℕ) :
    @Sentence.Realize Language.graph ℕ S
      (formulaIExs
        (((markedRayNodeFormula (m + 1)).relabel (fun _ ↦ Sum.inr (0 : Fin 1))) ⊓
          Language.adj.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))) ↔
      ∃ z : ℕ, @Formula.Realize Language.graph ℕ S (Fin 1)
        (markedRayNodeFormula (m + 1)) (fun _ ↦ z) ∧
        @Structure.RelMap Language.graph ℕ S 2 Language.adj ![z, z] := by
  let _ : Language.graph.Structure ℕ := S
  change Sentence.Realize ℕ _ ↔
    ∃ z : ℕ, (markedRayNodeFormula (m + 1)).Realize (fun _ ↦ z) ∧
      Structure.RelMap (L := Language.graph) Language.adj ![z, z]
  simp only [Sentence.Realize, realize_formulaIExs, Formula.realize_inf,
    Formula.realize_relabel, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have harg (u : Empty → ℕ) :
        (Sum.elim u z ∘ fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) = (fun _ : Fin 1 ↦ z 0) := rfl
    exact ⟨z 0, by rwa [harg _] at hz1, hz2⟩
  · rintro ⟨z, hz1, hz2⟩
    refine ⟨fun _ ↦ z, ?_, hz2⟩
    have harg (u : Empty → ℕ) :
        (Sum.elim u (fun _ : Fin 1 ↦ z) ∘ fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) =
          (fun _ : Fin 1 ↦ z) := rfl
    rwa [harg _]

/-- **Positive non-degenerate `dcl`-generated scattered witness**: there exists an infinite,
pairwise non-isomorphic family of `Language.graph`-configurations on `ℕ` that is concentrated at
back-and-forth levels, back-and-forth scattered, and finitely (in fact `∅`-) `dcl`-generated at
every member, with countably infinite isomorphism classes. -/
private theorem exists_infinite_dclGenerated_bfScattered_witness :
    ∃ (L₀ : Language.{0, 0}) (_ : L₀.IsRelational) (_ : ∀ n, Countable (L₀.Relations n))
      (K : Set (RelationalConfiguration L₀ ℕ)),
      ConcentratedAtBFLevels K ∧ BFScattered K ∧
        (∀ c ∈ K, @FirstOrder.Language.dcl L₀ ℕ c.toStructure ∅ = Set.univ) ∧
        Countable (Quotient ((isoSetoid L₀ ℕ).comap (Subtype.val : K → _))) ∧
        Infinite (Quotient ((isoSetoid L₀ ℕ).comap (Subtype.val : K → _))) := by
  let K : Set (RelationalConfiguration Language.graph ℕ) := Set.range markedRayConfig
  have hK_count : K.Countable := Set.countable_range markedRayConfig
  have hK_conc : ConcentratedAtBFLevels K := concentratedAtBFLevels_of_countable hK_count
  have hK_dcl : ∀ c ∈ K, @FirstOrder.Language.dcl Language.graph ℕ c.toStructure ∅ = Set.univ := by
    rintro _ ⟨k, rfl⟩
    let _ : Language.graph.Structure ℕ := (markedRayConfig k).toStructure
    refine eq_univ_of_forall fun n ↦ ?_
    rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
    let φ : Language.graph.Formula ((∅ : Set ℕ) ⊕ Fin 1) :=
      (markedRayNodeFormula n).relabel (fun _ ↦ Sum.inr 0)
    refine ⟨φ, Set.ext fun v ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, φ, Formula.realize_relabel]
    have harg : (Sum.elim (Subtype.val : (∅ : Set ℕ) → ℕ) v ∘
        fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) = (fun _ : Fin 1 ↦ v 0) := rfl
    rw [harg, markedRayNodeFormula_realize]
  have hK_iso_count : Countable (Quotient ((isoSetoid Language.graph ℕ).comap (Subtype.val : K →
    _))) :=
    bfScattered_dclEmpty_countableIso hK_conc.bfScattered hK_dcl
  have hinj : Function.Injective (fun k : ℕ ↦
      Quotient.mk ((isoSetoid Language.graph ℕ).comap (Subtype.val : K → _))
        ⟨markedRayConfig k, k, rfl⟩) := by
    intro k m hkm
    dsimp only at hkm
    by_contra hne
    have hiso : isoSetoid Language.graph ℕ (markedRayConfig k) (markedRayConfig m) :=
      @Quotient.exact _ ((isoSetoid Language.graph ℕ).comap (Subtype.val : K → _)) _ _ hkm
    obtain ⟨e⟩ := isoSetoid_apply.mp hiso
    have hee : @FirstOrder.Language.ElementarilyEquivalent Language.graph ℕ ℕ
        (markedRayConfig k).toStructure (markedRayConfig m).toStructure :=
      @ElementaryEmbedding.elementarilyEquivalent Language.graph ℕ ℕ
        (markedRayConfig k).toStructure (markedRayConfig m).toStructure
        (@Equiv.toElementaryEmbedding Language.graph ℕ ℕ
          (markedRayConfig k).toStructure (markedRayConfig m).toStructure e)
    let σ : Language.graph.Sentence :=
      formulaIExs
        (((markedRayNodeFormula (k + 1)).relabel (fun _ ↦ Sum.inr (0 : Fin 1))) ⊓
          Language.adj.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))
    have hσM : @Sentence.Realize Language.graph ℕ (markedRayConfig k).toStructure σ :=
      (markedRaySelfLoop_realize_iff (markedRayConfig k).toStructure k).mpr
        ⟨k + 1, (markedRayNodeFormula_realize k (k + 1) (k + 1)).mpr rfl,
          (markedRayConfig_relMap k (k + 1) (k + 1)).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩
    have hσN : @Sentence.Realize Language.graph ℕ (markedRayConfig m).toStructure σ :=
      ((@elementarilyEquivalent_iff Language.graph ℕ ℕ
        (markedRayConfig k).toStructure (markedRayConfig m).toStructure).mp hee σ).mp hσM
    obtain ⟨z, hz1, hz2⟩ :=
      (markedRaySelfLoop_realize_iff (markedRayConfig m).toStructure k).mp hσN
    have hz_eq : z = k + 1 := (markedRayNodeFormula_realize m (k + 1) z).mp hz1
    rw [hz_eq, markedRayConfig_relMap] at hz2
    omega
  exact ⟨Language.graph, inferInstance, inferInstance, K, hK_conc, hK_conc.bfScattered,
    hK_dcl, hK_iso_count, Infinite.of_injective _ hinj⟩

/-- **Negative non-scattered witness**: the model class of `equivalenceRelationSentence` over
`Language.graph` admits a continuous Cantor family of pairwise non-isomorphic countable models
(`equivalenceRelationCantorFamily`), hence forms a Cantor antichain and is neither back-and-forth
scattered nor concentrated at back-and-forth levels. -/
private theorem exists_not_bfScattered_cantorAntichain_witness :
    ∃ (L₀ : Language.{0, 0}) (_ : L₀.IsRelational) (_ : ∀ n, Countable (L₀.Relations n))
      (K : Set (RelationalConfiguration L₀ ℕ))
      (f : (ℕ → Bool) → RelationalConfiguration L₀ ℕ),
      Continuous f ∧ (∀ z, f z ∈ K) ∧
        (∀ z z', isoSetoid L₀ ℕ (f z) (f z') ↔ z = z') ∧
        (isoSetoid L₀ ℕ).HasCantorAntichainOn K ∧
        ¬ BFScattered K ∧ ¬ ConcentratedAtBFLevels K := by
  let K : Set (RelationalConfiguration Language.graph ℕ) :=
    modelsOf (V := ℕ) equivalenceRelationSentence
  have hnot : ¬ BFScattered K := fun h ↦
    h.not_hasCantorAntichainOn hasCantorAntichainOn_modelsOf_equivalenceRelationSentence
  exact ⟨Language.graph, inferInstance, inferInstance, K, equivalenceRelationCantorFamily,
    continuous_equivalenceRelationCantorFamily, equivalenceRelationCantorFamily_mem_modelsOf,
    fun _ _ ↦ isoSetoid_equivalenceRelationCantorFamily_iff,
    hasCantorAntichainOn_modelsOf_equivalenceRelationSentence,
    hnot, fun hconc ↦ hnot hconc.bfScattered⟩

end PureEqualityAndCantorAntichainWitnesses

end PaperLib.ModelTheory.BFScatteredClosureInterop
