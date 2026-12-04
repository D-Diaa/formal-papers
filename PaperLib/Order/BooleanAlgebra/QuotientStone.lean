module

public import PaperLib.Order.BooleanAlgebra.OperatorDuality
public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.StoneDuality

/-!
# Quotient Stone Spectra, Closed Spectral Subspaces, and Non-Principal Ultrafilters

This module develops Stone duality for Boolean algebra quotients `Order.Ideal.BooleanQuotient I`
along `I.mkBooleanQuotient : B → B / I`:
- `StoneSpectrum.comap I.mkBooleanQuotient` is a closed embedding inducing
  `StoneSpectrum.quotientHomeomorphRange` onto
  `{U : StoneSpectrum B | Disjoint (U : Set B) (I : Set B)}`, characterized by
  `∀ x ∈ I, x ∉ U` and `∀ x ∈ I, xᶜ ∈ U`.
- For `BooleanAlgebra.finiteSetIdeal X` (finite subsets of `X`), the quotient spectral range is
  `{U : StoneSpectrum (Set X) | ∀ x : X, {x} ∉ U}`, canonically equivalent to
  `{u : Ultrafilter X | ∀ x : X, u ≠ pure x}`.
- General `[Infinite X]` and `[Finite X]` corollaries for the quotient `Set X / finiteSetIdeal X`
  and existence of non-principal ultrafilters, together with specializations to `ℕ` and `Fin 2`.

## Main declarations

- `StoneSpectrum.comap_mkBooleanQuotient_injective`,
  `StoneSpectrum.isClosedEmbedding_comap_mkBooleanQuotient`,
  `StoneSpectrum.mem_range_comap_mkBooleanQuotient_iff`,
  `StoneSpectrum.mem_range_comap_mkBooleanQuotient_iff_compl`,
  `StoneSpectrum.range_comap_mkBooleanQuotient`, `StoneSpectrum.quotientHomeomorphRange`
- `BooleanAlgebra.finiteSetIdeal`, `BooleanAlgebra.mem_finiteSetIdeal_iff`,
  `BooleanAlgebra.nontrivial_booleanQuotient_finiteSetIdeal_iff`,
  `BooleanAlgebra.nontrivial_booleanQuotient_finiteSetIdeal`,
  `BooleanAlgebra.subsingleton_booleanQuotient_finiteSetIdeal_iff`,
  `BooleanAlgebra.subsingleton_booleanQuotient_finiteSetIdeal`,
  `StoneSpectrum.range_comap_mkBooleanQuotient_finiteSetIdeal`,
  `StoneSpectrum.nonprincipalEquivNonprincipalUltrafilter`,
  `StoneSpectrum.quotientFiniteSetIdealEquivNonprincipalUltrafilter`,
  `StoneSpectrum.nonempty_nonprincipal_ultrafilter_iff`,
  `StoneSpectrum.nonempty_nonprincipal_ultrafilter`
- `BooleanAlgebra.nontrivial_booleanQuotient_finiteSetIdeal_nat`,
  `StoneSpectrum.nonempty_nonprincipal_ultrafilter_nat`,
  `BooleanAlgebra.subsingleton_booleanQuotient_finiteSetIdeal_fin_two`
-/

public section

open scoped symmDiff

/-! ### Closed spectral embeddings of Boolean ideal quotients -/

namespace StoneSpectrum

variable {B : Type*} [BooleanAlgebra B]

/-- The spectral pullback `StoneSpectrum.comap I.mkBooleanQuotient` is injective for every order
ideal `I : Order.Ideal B`. -/
theorem comap_mkBooleanQuotient_injective (I : Order.Ideal B) :
    Function.Injective (StoneSpectrum.comap I.mkBooleanQuotient) :=
  (injective_comap_iff_surjective I.mkBooleanQuotient).mpr I.mkBooleanQuotient_surjective

/-- The spectral pullback `StoneSpectrum.comap I.mkBooleanQuotient` is a closed topological
embedding from `StoneSpectrum I.BooleanQuotient` into `StoneSpectrum B`. -/
theorem isClosedEmbedding_comap_mkBooleanQuotient (I : Order.Ideal B) :
    Topology.IsClosedEmbedding (StoneSpectrum.comap I.mkBooleanQuotient) :=
  (StoneSpectrum.comap I.mkBooleanQuotient).continuous.isClosedEmbedding
    (comap_mkBooleanQuotient_injective I)

private def liftPFilterOfDisjoint (I : Order.Ideal B) (U : StoneSpectrum B)
    (hU : ∀ x ∈ I, x ∉ U) : StoneSpectrum I.BooleanQuotient :=
  let F : Order.PFilter I.BooleanQuotient := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {q : I.BooleanQuotient | Quotient.lift (fun x : B ↦ x ∈ U) (fun x y hxy ↦ propext
      ⟨fun hx ↦ (U.sup_mem_iff.mp (U.mem_of_le (le_symmDiff_sup_right x y) hx)).resolve_left
        (hU _ (Order.Ideal.symmDiffSetoid_rel_iff.mp hxy)),
       fun hy ↦ (U.sup_mem_iff.mp (U.mem_of_le (le_symmDiff_sup_left x y) hy)).resolve_left
        (hU _ (Order.Ideal.symmDiffSetoid_rel_iff.mp hxy))⟩) q})
    ⟨⊤, U.top_mem⟩
    (Order.Ideal.BooleanQuotient.ind fun x hx ↦ Order.Ideal.BooleanQuotient.ind fun y hy ↦
      ⟨I.mkBooleanQuotient (x ⊓ y), U.inf_mem_iff.mpr ⟨hx, hy⟩,
        OrderHomClass.mono I.mkBooleanQuotient inf_le_left,
        OrderHomClass.mono I.mkBooleanQuotient inf_le_right⟩)
    (fun {q₁ q₂} hle hq₁ ↦ by
      induction q₁ using Order.Ideal.BooleanQuotient.ind with | h x =>
      induction q₂ using Order.Ideal.BooleanQuotient.ind with | h y =>
      exact (U.sup_mem_iff.mp (U.mem_of_le le_sup_sdiff hq₁)).resolve_right
        (hU _ (Order.Ideal.mkBooleanQuotient_le_iff.mp hle)))
  ⟨F, by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun {_ _} hle hny hx ↦ hny (F.mem_of_le hle hx), ⟨⊥, U.bot_notMem⟩,
      Order.Ideal.BooleanQuotient.ind fun x hx ↦ Order.Ideal.BooleanQuotient.ind fun y hy ↦
        ⟨I.mkBooleanQuotient (x ⊔ y), fun hsup ↦ (U.sup_mem_iff.mp hsup).elim hx hy,
          OrderHomClass.mono I.mkBooleanQuotient le_sup_left,
          OrderHomClass.mono I.mkBooleanQuotient le_sup_right⟩⟩⟩

private lemma comap_liftPFilterOfDisjoint (I : Order.Ideal B) (U : StoneSpectrum B)
    (hU : ∀ x ∈ I, x ∉ U) :
    StoneSpectrum.comap I.mkBooleanQuotient (liftPFilterOfDisjoint I U hU) = U :=
  StoneSpectrum.ext <| SetLike.ext fun _ ↦ Iff.rfl

/-- An ultrafilter `U : StoneSpectrum B` lies in the image of
`StoneSpectrum.comap I.mkBooleanQuotient` if and only if `U` is disjoint from `I`. -/
theorem mem_range_comap_mkBooleanQuotient_iff (I : Order.Ideal B) (U : StoneSpectrum B) :
    U ∈ Set.range (StoneSpectrum.comap I.mkBooleanQuotient) ↔ ∀ x ∈ I, x ∉ U := by
  refine ⟨?_, fun hU ↦ ⟨liftPFilterOfDisjoint I U hU, comap_liftPFilterOfDisjoint I U hU⟩⟩
  rintro ⟨V, rfl⟩ x hxI hxV
  have hbot : (⊥ : I.BooleanQuotient) ∈ V := by
    rw [← Order.Ideal.mkBooleanQuotient_eq_bot_iff.mpr hxI]; exact hxV
  exact V.bot_notMem hbot

/-- Complement form of `mem_range_comap_mkBooleanQuotient_iff`: `U` lies in the spectral image
of `B / I` if and only if `xᶜ ∈ U` for every `x ∈ I`. -/
theorem mem_range_comap_mkBooleanQuotient_iff_compl (I : Order.Ideal B) (U : StoneSpectrum B) :
    U ∈ Set.range (StoneSpectrum.comap I.mkBooleanQuotient) ↔ ∀ x ∈ I, xᶜ ∈ U := by
  simp only [mem_range_comap_mkBooleanQuotient_iff, StoneSpectrum.compl_mem_iff]

/-- The spectral image of `B / I` in `StoneSpectrum B` equals the set of ultrafilters disjoint
from `I`. -/
theorem range_comap_mkBooleanQuotient (I : Order.Ideal B) :
    Set.range (StoneSpectrum.comap I.mkBooleanQuotient) =
      {U : StoneSpectrum B | Disjoint (U : Set B) (I : Set B)} := by
  ext U; rw [mem_range_comap_mkBooleanQuotient_iff, Set.mem_ofPred_eq, Set.disjoint_right]; rfl

/-- Canonical homeomorphism between `StoneSpectrum I.BooleanQuotient` and the closed subspace of
`StoneSpectrum B` consisting of ultrafilters disjoint from `I`. -/
def quotientHomeomorphRange (I : Order.Ideal B) :
    StoneSpectrum I.BooleanQuotient ≃ₜ
      {U : StoneSpectrum B | Disjoint (U : Set B) (I : Set B)} where
  toFun V := ⟨StoneSpectrum.comap I.mkBooleanQuotient V,
    Set.disjoint_right.mpr ((mem_range_comap_mkBooleanQuotient_iff I _).mp ⟨V, rfl⟩)⟩
  invFun U := liftPFilterOfDisjoint I U.1 (Set.disjoint_right.mp U.2)
  left_inv V := comap_mkBooleanQuotient_injective I
    (comap_liftPFilterOfDisjoint I (StoneSpectrum.comap I.mkBooleanQuotient V) _)
  right_inv U := Subtype.ext (comap_liftPFilterOfDisjoint I U.1 _)
  continuous_toFun := (StoneSpectrum.comap I.mkBooleanQuotient).continuous.subtype_mk _
  continuous_invFun :=
    (isClosedEmbedding_comap_mkBooleanQuotient I).isEmbedding.continuous_iff.mpr <| by
      change Continuous (fun U : {U : StoneSpectrum B | Disjoint (U : Set B) (I : Set B)} ↦
        StoneSpectrum.comap I.mkBooleanQuotient (liftPFilterOfDisjoint I U.1 _))
      simpa only [comap_liftPFilterOfDisjoint] using continuous_subtype_val

@[simp, grind =] theorem coe_quotientHomeomorphRange_apply (I : Order.Ideal B)
    (V : StoneSpectrum I.BooleanQuotient) :
    (quotientHomeomorphRange I V : StoneSpectrum B) =
      StoneSpectrum.comap I.mkBooleanQuotient V := by rfl

@[simp, grind =] theorem comap_quotientHomeomorphRange_symm (I : Order.Ideal B)
    (U : {U : StoneSpectrum B | Disjoint (U : Set B) (I : Set B)}) :
    StoneSpectrum.comap I.mkBooleanQuotient ((quotientHomeomorphRange I).symm U) = U.1 :=
  comap_liftPFilterOfDisjoint I U.1 (Set.disjoint_right.mp U.2)

@[simp, grind =] theorem mem_quotientHomeomorphRange_symm_mk (I : Order.Ideal B)
    (U : {U : StoneSpectrum B | Disjoint (U : Set B) (I : Set B)}) (x : B) :
    I.mkBooleanQuotient x ∈ (quotientHomeomorphRange I).symm U ↔ x ∈ U.1 := by exact Iff.rfl

end StoneSpectrum

/-! ### Finite-subset ideal quotient and non-principal ultrafilters -/

namespace BooleanAlgebra

/-- The order ideal of finite subsets of `X` in the power-set Boolean algebra `Set X`. -/
def finiteSetIdeal (X : Type*) : Order.Ideal (Set X) where
  carrier := {s : Set X | s.Finite}
  lower' {_ _} hst ht := ht.subset hst
  nonempty' := ⟨∅, Set.finite_empty⟩
  directed' s hs t ht := ⟨s ∪ t, hs.union ht, Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional carrier characterization of `BooleanAlgebra.finiteSetIdeal`. -/
theorem finiteSetIdeal_def (X : Type*) :
    (finiteSetIdeal X : Set (Set X)) = {s : Set X | s.Finite} := by rfl

@[simp, grind =] lemma mem_finiteSetIdeal_iff {X : Type*} {s : Set X} :
    s ∈ finiteSetIdeal X ↔ s.Finite := by exact Iff.rfl

/-- The quotient `Set X / finiteSetIdeal X` is nontrivial if and only if `X` is infinite. -/
theorem nontrivial_booleanQuotient_finiteSetIdeal_iff (X : Type*) :
    Nontrivial (finiteSetIdeal X).BooleanQuotient ↔ Infinite X := by
  rw [Order.Ideal.nontrivial_booleanQuotient_iff_isProper, Order.Ideal.isProper_iff_top_notMem,
    Set.top_eq_univ, mem_finiteSetIdeal_iff, Set.finite_univ_iff, not_finite_iff_infinite]

/-- For any infinite type `X`, the quotient `Set X / finiteSetIdeal X` is nontrivial. -/
theorem nontrivial_booleanQuotient_finiteSetIdeal (X : Type*) [Infinite X] :
    Nontrivial (finiteSetIdeal X).BooleanQuotient :=
  (nontrivial_booleanQuotient_finiteSetIdeal_iff X).mpr inferInstance

/-- The quotient `Set X / finiteSetIdeal X` is a subsingleton if and only if `X` is finite. -/
theorem subsingleton_booleanQuotient_finiteSetIdeal_iff (X : Type*) :
    Subsingleton (finiteSetIdeal X).BooleanQuotient ↔ Finite X := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_booleanQuotient_finiteSetIdeal_iff,
    ← not_finite_iff_infinite, Classical.not_not]

/-- For any finite type `X`, the quotient `Set X / finiteSetIdeal X` is a subsingleton. -/
theorem subsingleton_booleanQuotient_finiteSetIdeal (X : Type*) [Finite X] :
    Subsingleton (finiteSetIdeal X).BooleanQuotient :=
  (subsingleton_booleanQuotient_finiteSetIdeal_iff X).mpr inferInstance

end BooleanAlgebra

namespace StoneSpectrum

/-- The spectral image of `Set X / finiteSetIdeal X` inside `StoneSpectrum (Set X)` is
precisely the set of ultrafilters containing no singleton `{x}`. -/
theorem range_comap_mkBooleanQuotient_finiteSetIdeal (X : Type*) :
    Set.range (StoneSpectrum.comap (BooleanAlgebra.finiteSetIdeal X).mkBooleanQuotient) =
      {U : StoneSpectrum (Set X) | ∀ x : X, {x} ∉ U} := by
  ext U
  rw [mem_range_comap_mkBooleanQuotient_iff, Set.mem_ofPred_eq]
  refine ⟨fun h x ↦ h {x} (Set.finite_singleton x), fun h s hs ↦ ?_⟩
  rw [BooleanAlgebra.mem_finiteSetIdeal_iff] at hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact U.bot_notMem
  | @insert a t _ _ ih =>
    intro hmem
    rcases U.sup_mem_iff.mp (Set.insert_eq a t ▸ hmem) with hsing | ht
    · exact h a hsing
    · exact ih ht

/-- An ultrafilter `U : StoneSpectrum (Set X)` omits `{x}` if and only if the corresponding
`Ultrafilter X` is not equal to `pure x`. -/
theorem singleton_notMem_iff_equivUltrafilter_ne_pure {X : Type*} (U : StoneSpectrum (Set X))
    (x : X) : ({x} : Set X) ∉ U ↔ equivUltrafilter X U ≠ pure x := by
  refine not_congr ⟨fun hx ↦ Ultrafilter.eq_of_le
    (Filter.le_pure_iff.mpr (mem_equivUltrafilter_iff.mpr hx)), fun h ↦ ?_⟩
  rw [← mem_equivUltrafilter_iff, h, Ultrafilter.mem_pure]; rfl

/-- Canonical bijection between `{U : StoneSpectrum (Set X) | ∀ x : X, {x} ∉ U}` and
non-principal ultrafilters `{u : Ultrafilter X | ∀ x : X, u ≠ pure x}`. -/
noncomputable def nonprincipalEquivNonprincipalUltrafilter (X : Type*) :
    {U : StoneSpectrum (Set X) | ∀ x : X, {x} ∉ U} ≃
      {u : Ultrafilter X | ∀ x : X, u ≠ pure x} :=
  Equiv.subtypeEquiv (equivUltrafilter X) fun U ↦
    forall_congr' fun x ↦ singleton_notMem_iff_equivUltrafilter_ne_pure U x

@[simp, grind =] theorem coe_nonprincipalEquivNonprincipalUltrafilter_apply (X : Type*)
    (U : {U : StoneSpectrum (Set X) | ∀ x : X, {x} ∉ U}) :
    (nonprincipalEquivNonprincipalUltrafilter X U : Ultrafilter X) = equivUltrafilter X U.1 :=
  by rfl

@[simp, grind =] theorem coe_nonprincipalEquivNonprincipalUltrafilter_symm_apply (X : Type*)
    (u : {u : Ultrafilter X | ∀ x : X, u ≠ pure x}) :
    ((nonprincipalEquivNonprincipalUltrafilter X).symm u : StoneSpectrum (Set X)) =
      (equivUltrafilter X).symm u.1 := by rfl

/-- Canonical bijection between `StoneSpectrum (BooleanAlgebra.finiteSetIdeal X).BooleanQuotient`
and `{u : Ultrafilter X | ∀ x : X, u ≠ pure x}` of non-principal ultrafilters on `X`. -/
noncomputable def quotientFiniteSetIdealEquivNonprincipalUltrafilter (X : Type*) :
    StoneSpectrum (BooleanAlgebra.finiteSetIdeal X).BooleanQuotient ≃
      {u : Ultrafilter X | ∀ x : X, u ≠ pure x} :=
  ((quotientHomeomorphRange (BooleanAlgebra.finiteSetIdeal X)).toEquiv.trans
    (Equiv.subtypeEquivRight fun U ↦ (congrArg (U ∈ ·)
      ((range_comap_mkBooleanQuotient (BooleanAlgebra.finiteSetIdeal X)).symm.trans
        (range_comap_mkBooleanQuotient_finiteSetIdeal X))).to_iff)).trans
    (nonprincipalEquivNonprincipalUltrafilter X)

@[simp, grind =] theorem mem_quotientFiniteSetIdealEquivNonprincipalUltrafilter_iff {X : Type*}
    (V : StoneSpectrum (BooleanAlgebra.finiteSetIdeal X).BooleanQuotient) (s : Set X) :
    s ∈ (quotientFiniteSetIdealEquivNonprincipalUltrafilter X V).1 ↔
      (BooleanAlgebra.finiteSetIdeal X).mkBooleanQuotient s ∈ V := by
  simp [quotientFiniteSetIdealEquivNonprincipalUltrafilter,
    nonprincipalEquivNonprincipalUltrafilter]

@[simp, grind =] theorem mem_quotientFiniteSetIdealEquivNonprincipalUltrafilter_symm_mk
    {X : Type*} (u : {u : Ultrafilter X | ∀ x : X, u ≠ pure x}) (s : Set X) :
    (BooleanAlgebra.finiteSetIdeal X).mkBooleanQuotient s ∈
        (quotientFiniteSetIdealEquivNonprincipalUltrafilter X).symm u ↔ s ∈ u.1 := by
  simp [quotientFiniteSetIdealEquivNonprincipalUltrafilter,
    nonprincipalEquivNonprincipalUltrafilter]

/-- A type `X` admits a non-principal ultrafilter if and only if `X` is infinite. -/
theorem nonempty_nonprincipal_ultrafilter_iff (X : Type*) :
    Nonempty {u : Ultrafilter X | ∀ x : X, u ≠ pure x} ↔ Infinite X := by
  rw [← BooleanAlgebra.nontrivial_booleanQuotient_finiteSetIdeal_iff X,
    ← StoneSpectrum.nonempty_iff_nontrivial]
  exact ⟨fun ⟨u⟩ ↦ ⟨(quotientFiniteSetIdealEquivNonprincipalUltrafilter X).symm u⟩,
    fun ⟨V⟩ ↦ ⟨quotientFiniteSetIdealEquivNonprincipalUltrafilter X V⟩⟩

/-- Every infinite type `X` admits a non-principal ultrafilter, obtained via the Stone spectrum of
`Set X / finiteSetIdeal X`. -/
theorem nonempty_nonprincipal_ultrafilter (X : Type*) [Infinite X] :
    Nonempty {u : Ultrafilter X | ∀ x : X, u ≠ pure x} :=
  (nonempty_nonprincipal_ultrafilter_iff X).mpr inferInstance

end StoneSpectrum

/-! ### Specializations to `ℕ` and `Fin 2` -/

/-- The quotient `Set ℕ / finiteSetIdeal ℕ` is nontrivial. -/
theorem BooleanAlgebra.nontrivial_booleanQuotient_finiteSetIdeal_nat :
    Nontrivial (BooleanAlgebra.finiteSetIdeal ℕ).BooleanQuotient :=
  BooleanAlgebra.nontrivial_booleanQuotient_finiteSetIdeal ℕ

/-- `ℕ` admits non-principal ultrafilters, obtained via the Stone spectrum of
`Set ℕ / finiteSetIdeal ℕ`. -/
theorem StoneSpectrum.nonempty_nonprincipal_ultrafilter_nat :
    Nonempty {u : Ultrafilter ℕ | ∀ n : ℕ, u ≠ pure n} :=
  StoneSpectrum.nonempty_nonprincipal_ultrafilter ℕ

/-- The quotient `Set (Fin 2) / finiteSetIdeal (Fin 2)` collapses to a subsingleton. -/
theorem BooleanAlgebra.subsingleton_booleanQuotient_finiteSetIdeal_fin_two :
    Subsingleton (BooleanAlgebra.finiteSetIdeal (Fin 2)).BooleanQuotient :=
  BooleanAlgebra.subsingleton_booleanQuotient_finiteSetIdeal (Fin 2)
