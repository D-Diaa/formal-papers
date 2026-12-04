/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.AreComplementary

/-!
# Connective Cover Truncations and Postnikov Sequences on Integer Chain Complexes

Upward connective covers `τ_{≥ p} K` and downward coconnective truncations `τ_{≤ q} K` on
`ChainComplex C ℤ`, universal cycle-factorization, and the abelian Postnikov short exact sequence,
developed in `namespace PaperLib` (`PaperLib.ComplexShape` and `PaperLib.ChainComplex`).
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ComplexShape.embeddingDownIntGE`, `PaperLib.ComplexShape.embeddingDownIntLE`:
  upward (`n ↦ p + n`) and downward (`n ↦ q - n`) shape embeddings into `ComplexShape.down ℤ`.
* `PaperLib.ChainComplex.IsStrictlyGE`, `PaperLib.ChainComplex.IsStrictlyLE`,
  `PaperLib.ChainComplex.IsGE`, `PaperLib.ChainComplex.IsLE`: strict and homological degree-bound
  classes on `ChainComplex C ℤ`.
* `PaperLib.ChainComplex.truncGE`, `PaperLib.ChainComplex.iotaTruncGE`,
  `PaperLib.ChainComplex.truncGEFunctor`, `PaperLib.ChainComplex.iotaTruncGENatTrans`:
  connective cover truncations `τ_{≥ p} K`, canonical monomorphic inclusions, and endofunctors.
* `PaperLib.ChainComplex.truncLE`, `PaperLib.ChainComplex.piTruncLE`,
  `PaperLib.ChainComplex.truncLEFunctor`, `PaperLib.ChainComplex.piTruncLENatTrans`: coconnective
  quotient truncations `τ_{≤ q} K`, canonical epimorphic projections, and endofunctors.
* `PaperLib.ChainComplex.truncGEHomologyIso`, `PaperLib.ChainComplex.truncLEHomologyIso`,
  `PaperLib.ChainComplex.liftTruncGE`: homology isomorphisms and universal cycle factorization
  through `iotaTruncGE`.
* `PaperLib.ChainComplex.shortComplexTruncGE`, `PaperLib.ChainComplex.cokernelIotaTruncGEToTruncLE`,
  `PaperLib.ChainComplex.homologyIsoCokernelIotaTruncGE`: abelian Postnikov short exact sequence and
  canonical cokernel-to-truncation comparison.

## Main results

* `PaperLib.ComplexShape.Embedding.embeddingDownInt_areComplementary`: complementarity of
  `embeddingDownIntGE p` and `embeddingDownIntLE q` when `q + 1 = p`.
* `PaperLib.ChainComplex.quasiIsoAt_iotaTruncGE`, `PaperLib.ChainComplex.isZero_truncGE_homology`,
  `PaperLib.ChainComplex.quasiIsoAt_piTruncLE`, `PaperLib.ChainComplex.isZero_truncLE_homology`:
  degreewise quasi-isomorphism and homology vanishing for `truncGE` and `truncLE`.
* `PaperLib.ChainComplex.existsUnique_liftTruncGE`,
  `PaperLib.ChainComplex.exists_comp_iotaTruncGE_eq_iff`,
  `PaperLib.ChainComplex.existsUnique_liftTruncGE_of_isStrictlyGE`: universal factorization of chain
  maps through `iotaTruncGE`.
* `PaperLib.ChainComplex.shortComplexTruncGE_shortExact`,
  `PaperLib.ChainComplex.iotaTruncGE_comp_piTruncLE`,
  `PaperLib.ChainComplex.cokernelIotaTruncGEToTruncLE_def`,
  `PaperLib.ChainComplex.instQuasiIsoCokernelIotaTruncGEToTruncLE`,
  `PaperLib.ChainComplex.isZero_homology_cokernel_iotaTruncGE`: short exactness, cokernel descent
  characterization, and Postnikov quasi-isomorphism `cokernel (iotaTruncGE K p) ⟶ truncLE K q` for
  `q + 1 = p`.
* `PaperLib.ChainComplex.exists_nontrivial_isGE_and_isLE_zero`,
  `PaperLib.ChainComplex.exists_nontrivial_not_isGE_zero`: nontrivial `ModuleCat ℤ` chain complex
  witnesses separating truncated complexes from unbounded ones.

## References

* [C. A. Weibel, *An Introduction to Homological Algebra*][weibel1994] (1994), Cambridge Studies in
  Advanced Mathematics **38**, Cambridge University Press, Chapter 1, Section 1.2 (Truncation),
  ISBN 0-521-43500-5, doi:10.1017/CBO9781139644136, MR1269324.
* S. I. Gelfand and Yu. I. Manin, *Methods of Homological Algebra*, 2nd ed. (2003), Springer
  Monographs in Mathematics, Springer-Verlag, Berlin, Chapter III, Section 3, ISBN 3-540-43583-2,
  doi:10.1007/978-3-662-12492-5, MR1950475.
* S. Mac Lane, *Homology* (1995), Classics in Mathematics, Springer-Verlag, Berlin, Chapter II,
  ISBN 3-540-58662-8, doi:10.1007/978-3-642-62029-4.

## Tags

chain complex, connective cover, Postnikov truncation, homological truncation, abelian category
-/

public section

open CategoryTheory Category Limits

namespace PaperLib

namespace ComplexShape

open _root_.ComplexShape

/-- The upward degree-`p` embedding of `ComplexShape.down ℕ` into `ComplexShape.down ℤ`
sending `n : ℕ` to `p + n`, preserving downward differentials `n + 1 → n`. -/
@[expose, simps]
def embeddingDownIntGE (p : ℤ) : Embedding (down ℕ) (down ℤ) where
  f n := p + n
  injective_f _ _ h := by dsimp at h; omega
  rel {i₁ i₂} h := by simp only [down_Rel] at h ⊢; omega

/-- `PaperLib.ComplexShape.embeddingDownIntGE p` reflects the downward differential relation. -/
instance instIsRelIffEmbeddingDownIntGE (p : ℤ) : (embeddingDownIntGE p).IsRelIff where
  rel' _ _ h := by simp only [down_Rel, embeddingDownIntGE_f] at h ⊢; omega

/-- `PaperLib.ComplexShape.embeddingDownIntGE p` is closed under incoming downward differentials
(`prev`). -/
instance instIsTruncLEEmbeddingDownIntGE (p : ℤ) : (embeddingDownIntGE p).IsTruncLE where
  mem_prev {_ j} h := ⟨j + 1, by simp only [down_Rel, embeddingDownIntGE_f] at h ⊢; omega⟩

/-- An integer degree `n` lies outside the image of `PaperLib.ComplexShape.embeddingDownIntGE p`
iff `n < p`. -/
lemma notMem_range_embeddingDownIntGE_iff (p n : ℤ) :
    (∀ i : ℕ, (embeddingDownIntGE p).f i ≠ n) ↔ n < p := by
  refine ⟨fun h ↦ ?_, fun h i ↦ by simp only [embeddingDownIntGE_f]; omega⟩
  by_contra hnp
  exact h (n - p).natAbs (by simp only [embeddingDownIntGE_f]; omega)

/-- The unique boundary index of `PaperLib.ComplexShape.embeddingDownIntGE p` is `0 : ℕ`
(degree `p`). -/
@[simp, grind =]
lemma boundaryLE_embeddingDownIntGE_iff (p : ℤ) (n : ℕ) :
    (embeddingDownIntGE p).BoundaryLE n ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨by simp [down_Rel],
    fun k hk ↦ by simp only [down_Rel, embeddingDownIntGE_f] at hk; omega⟩⟩
  rcases n with _ | m; · rfl
  exact (h.2 m (by simp only [down_Rel, embeddingDownIntGE_f]; omega)).elim

/-- The downward degree-`q` embedding of `ComplexShape.up ℕ` into `ComplexShape.down ℤ`
sending `n : ℕ` to `q - n`, sending `n → n + 1` to downward differentials `q - n → q - n - 1`. -/
@[expose, simps]
def embeddingDownIntLE (q : ℤ) : Embedding (up ℕ) (down ℤ) where
  f n := q - n
  injective_f _ _ h := by dsimp at h; omega
  rel {i₁ i₂} h := by simp only [up_Rel, down_Rel] at h ⊢; omega

/-- `PaperLib.ComplexShape.embeddingDownIntLE q` reflects the differential relation. -/
instance instIsRelIffEmbeddingDownIntLE (q : ℤ) : (embeddingDownIntLE q).IsRelIff where
  rel' _ _ h := by simp only [up_Rel, down_Rel, embeddingDownIntLE_f] at h ⊢; omega

/-- `PaperLib.ComplexShape.embeddingDownIntLE q` is closed under outgoing downward differentials
(`next`). -/
instance instIsTruncGEEmbeddingDownIntLE (q : ℤ) : (embeddingDownIntLE q).IsTruncGE where
  mem_next {j _} h := ⟨j + 1, by simp only [down_Rel, embeddingDownIntLE_f] at h ⊢; omega⟩

/-- An integer degree `n` lies outside the image of `PaperLib.ComplexShape.embeddingDownIntLE q`
iff `q < n`. -/
lemma notMem_range_embeddingDownIntLE_iff (q n : ℤ) :
    (∀ i : ℕ, (embeddingDownIntLE q).f i ≠ n) ↔ q < n := by
  refine ⟨fun h ↦ ?_, fun h i ↦ by simp only [embeddingDownIntLE_f]; omega⟩
  by_contra hqn
  exact h (q - n).natAbs (by simp only [embeddingDownIntLE_f]; omega)

/-- The unique boundary index of `PaperLib.ComplexShape.embeddingDownIntLE q` is `0 : ℕ`
(degree `q`). -/
@[simp, grind =]
lemma boundaryGE_embeddingDownIntLE_iff (q : ℤ) (n : ℕ) :
    (embeddingDownIntLE q).BoundaryGE n ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨by simp [down_Rel],
    fun i hi ↦ by simp only [down_Rel, embeddingDownIntLE_f] at hi; omega⟩⟩
  rcases n with _ | m; · rfl
  exact (h.2 m (by simp only [down_Rel, embeddingDownIntLE_f]; omega)).elim

/-- When `q + 1 = p`, `PaperLib.ComplexShape.embeddingDownIntGE p` (`{k : ℤ | p ≤ k}`) and
`PaperLib.ComplexShape.embeddingDownIntLE q` (`{k : ℤ | k ≤ q}`) partition `ℤ` disjointly. -/
lemma Embedding.embeddingDownInt_areComplementary (p q : ℤ) (h : q + 1 = p) :
    _root_.ComplexShape.Embedding.AreComplementary
      (embeddingDownIntGE p) (embeddingDownIntLE q) where
  disjoint i₁ i₂ := by simp only [embeddingDownIntGE_f, embeddingDownIntLE_f]; omega
  union k := by
    by_cases hk : p ≤ k
    · exact Or.inl ⟨(k - p).natAbs, by simp only [embeddingDownIntGE_f]; omega⟩
    · exact Or.inr ⟨(q - k).natAbs, by simp only [embeddingDownIntLE_f]; omega⟩

end ComplexShape

namespace ChainComplex

open _root_.ComplexShape _root_.HomologicalComplex _root_.ChainComplex
open PaperLib.ComplexShape

section Support

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (K : ChainComplex C ℤ)

/-- A `ℤ`-graded chain complex `K` is strictly `≥ p` if `K.X k` is zero for all `k < p`. -/
abbrev IsStrictlyGE (p : ℤ) : Prop := K.IsStrictlySupported (embeddingDownIntGE p)

/-- A `ℤ`-graded chain complex `K` is strictly `≤ q` if `K.X k` is zero for all `k > q`. -/
abbrev IsStrictlyLE (q : ℤ) : Prop := K.IsStrictlySupported (embeddingDownIntLE q)

/-- A `ℤ`-graded chain complex `K` is homologically `≥ p` if `K` is exact in all degrees `< p`. -/
abbrev IsGE (p : ℤ) : Prop := K.IsSupported (embeddingDownIntGE p)

/-- A `ℤ`-graded chain complex `K` is homologically `≤ q` if `K` is exact in all degrees `> q`. -/
abbrev IsLE (q : ℤ) : Prop := K.IsSupported (embeddingDownIntLE q)

/-- If `K` is strictly `≥ p`, then `K.X k` is a zero object for every `k < p`. -/
lemma isZero_of_isStrictlyGE (p k : ℤ) (hk : k < p) [IsStrictlyGE K p] : IsZero (K.X k) :=
  isZero_X_of_isStrictlySupported K (embeddingDownIntGE p) k
    ((notMem_range_embeddingDownIntGE_iff p k).mpr hk)

/-- If `K` is strictly `≤ q`, then `K.X k` is a zero object for every `k > q`. -/
lemma isZero_of_isStrictlyLE (q k : ℤ) (hk : q < k) [IsStrictlyLE K q] : IsZero (K.X k) :=
  isZero_X_of_isStrictlySupported K (embeddingDownIntLE q) k
    ((notMem_range_embeddingDownIntLE_iff q k).mpr hk)

/-- If `K` is homologically `≥ p`, then `K` is exact at every degree `k < p`. -/
lemma exactAt_of_isGE (p k : ℤ) (hk : k < p) [IsGE K p] : K.ExactAt k :=
  exactAt_of_isSupported K (embeddingDownIntGE p) k
    ((notMem_range_embeddingDownIntGE_iff p k).mpr hk)

/-- If `K` is homologically `≤ q`, then `K` is exact at every degree `k > q`. -/
lemma exactAt_of_isLE (q k : ℤ) (hk : q < k) [IsLE K q] : K.ExactAt k :=
  exactAt_of_isSupported K (embeddingDownIntLE q) k
    ((notMem_range_embeddingDownIntLE_iff q k).mpr hk)

/-- If `K` is homologically `≥ p`, then `K.homology k` is a zero object for every `k < p`. -/
lemma isZero_of_isGE (p k : ℤ) (hk : k < p) [IsGE K p] [K.HasHomology k] :
    IsZero (K.homology k) := (exactAt_of_isGE K p k hk).isZero_homology

/-- If `K` is homologically `≤ q`, then `K.homology k` is a zero object for every `k > q`. -/
lemma isZero_of_isLE (q k : ℤ) (hk : q < k) [IsLE K q] [K.HasHomology k] :
    IsZero (K.homology k) := (exactAt_of_isLE K q k hk).isZero_homology

/-- `K` is strictly `≥ p` iff `K.X k` is a zero object for all `k < p`. -/
@[grind =]
lemma isStrictlyGE_iff (p : ℤ) : IsStrictlyGE K p ↔ ∀ k < p, IsZero (K.X k) :=
  ⟨fun _ k hk ↦ isZero_of_isStrictlyGE K p k hk, fun h ↦
    ⟨fun k hk ↦ h k ((notMem_range_embeddingDownIntGE_iff p k).mp hk)⟩⟩

/-- `K` is strictly `≤ q` iff `K.X k` is a zero object for all `k > q`. -/
@[grind =]
lemma isStrictlyLE_iff (q : ℤ) : IsStrictlyLE K q ↔ ∀ k > q, IsZero (K.X k) :=
  ⟨fun _ k hk ↦ isZero_of_isStrictlyLE K q k hk, fun h ↦
    ⟨fun k hk ↦ h k ((notMem_range_embeddingDownIntLE_iff q k).mp hk)⟩⟩

/-- `K` is homologically `≥ p` iff `K` is exact at every degree `k < p`. -/
@[grind =]
lemma isGE_iff (p : ℤ) : IsGE K p ↔ ∀ k < p, K.ExactAt k :=
  ⟨fun _ k hk ↦ exactAt_of_isGE K p k hk, fun h ↦
    ⟨fun k hk ↦ h k ((notMem_range_embeddingDownIntGE_iff p k).mp hk)⟩⟩

/-- `K` is homologically `≤ q` iff `K` is exact at every degree `k > q`. -/
@[grind =]
lemma isLE_iff (q : ℤ) : IsLE K q ↔ ∀ k > q, K.ExactAt k :=
  ⟨fun _ k hk ↦ exactAt_of_isLE K q k hk, fun h ↦
    ⟨fun k hk ↦ h k ((notMem_range_embeddingDownIntLE_iff q k).mp hk)⟩⟩

/-- A single-degree chain complex concentrated at `n` is strictly `≥ n`. -/
instance instIsStrictlyGESingleObj [HasZeroObject C] (A : C) (n : ℤ) :
    IsStrictlyGE ((HomologicalComplex.single C (down ℤ) n).obj A) n :=
  (isStrictlyGE_iff _ n).mpr fun _ hk ↦ isZero_single_obj_X _ _ _ _ (ne_of_lt hk)

/-- A single-degree chain complex concentrated at `n` is strictly `≤ n`. -/
instance instIsStrictlyLESingleObj [HasZeroObject C] (A : C) (n : ℤ) :
    IsStrictlyLE ((HomologicalComplex.single C (down ℤ) n).obj A) n :=
  (isStrictlyLE_iff _ n).mpr fun _ hk ↦ isZero_single_obj_X _ _ _ _ (ne_of_gt hk)

end Support

section Truncations

private lemma πTruncGE_f_eq_of_not_boundary {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (K : HomologicalComplex D c') (e : c.Embedding c') [e.IsTruncGE] [∀ i', K.HasHomology i']
    {i : ι} {i' : ι'} (hi' : e.f i = i') (hi : ¬ e.BoundaryGE i) :
    (K.πTruncGE e).f i' = (K.truncGEXIso e hi' hi).inv := by
  dsimp only [HomologicalComplex.πTruncGE, HomologicalComplex.truncGEXIso,
    HomologicalComplex.truncGE]
  rw [e.liftExtend_f _ _ hi', K.restrictionToTruncGE'_f_eq_iso_hom_iso_inv e hi' hi]
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]

private lemma πTruncGE_f_eq_of_boundary {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (K : HomologicalComplex D c') (e : c.Embedding c') [e.IsTruncGE] [∀ i', K.HasHomology i']
    {i : ι} {i' : ι'} (hi' : e.f i = i') (hi : e.BoundaryGE i) :
    (K.πTruncGE e).f i' = K.pOpcycles i' ≫ (K.truncGEXIsoOpcycles e hi' hi).inv := by
  dsimp only [HomologicalComplex.πTruncGE, HomologicalComplex.truncGEXIsoOpcycles,
    HomologicalComplex.truncGE]
  rw [e.liftExtend_f _ _ hi', K.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e hi' hi]
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

section FixedComplex

variable (K : ChainComplex C ℤ) [∀ i, K.HasHomology i]

/-- The `p`-connective cover `τ_{≥ p} K` along `PaperLib.ComplexShape.embeddingDownIntGE p`. -/
@[expose]
noncomputable def truncGE (p : ℤ) : ChainComplex C ℤ :=
  HomologicalComplex.truncLE K (embeddingDownIntGE p)

/-- Definitional expansion of `PaperLib.ChainComplex.truncGE K p` via
`HomologicalComplex.truncLE`. -/
lemma truncGE_def (p : ℤ) : truncGE K p = HomologicalComplex.truncLE K (embeddingDownIntGE p) := rfl

/-- The canonical monomorphic chain inclusion `ι_{≥ p}^K : τ_{≥ p} K ⟶ K`. -/
@[expose]
noncomputable def iotaTruncGE (p : ℤ) : truncGE K p ⟶ K :=
  HomologicalComplex.ιTruncLE K (embeddingDownIntGE p)

/-- Definitional expansion of `PaperLib.ChainComplex.iotaTruncGE K p` via
`HomologicalComplex.ιTruncLE`. -/
lemma iotaTruncGE_def (p : ℤ) : iotaTruncGE K p = K.ιTruncLE (embeddingDownIntGE p) := rfl

/-- The `q`-coconnective truncation `τ_{≤ q} K` along
`PaperLib.ComplexShape.embeddingDownIntLE q`. -/
@[expose]
noncomputable def truncLE (q : ℤ) : ChainComplex C ℤ :=
  HomologicalComplex.truncGE K (embeddingDownIntLE q)

/-- Definitional expansion of `PaperLib.ChainComplex.truncLE K q` via
`HomologicalComplex.truncGE`. -/
lemma truncLE_def (q : ℤ) : truncLE K q = HomologicalComplex.truncGE K (embeddingDownIntLE q) := rfl

/-- The canonical epimorphic chain projection `π_{≤ q}^K : K ⟶ τ_{≤ q} K`. -/
@[expose]
noncomputable def piTruncLE (q : ℤ) : K ⟶ truncLE K q :=
  HomologicalComplex.πTruncGE K (embeddingDownIntLE q)

/-- Definitional expansion of `PaperLib.ChainComplex.piTruncLE K q` via
`HomologicalComplex.πTruncGE`. -/
lemma piTruncLE_def (q : ℤ) : piTruncLE K q = K.πTruncGE (embeddingDownIntLE q) := rfl

/-- Every degree of `truncGE K p` admits homology whenever `K` admits homology in all degrees. -/
instance instHasHomologyTruncGE (p k : ℤ) : (truncGE K p).HasHomology k :=
  inferInstanceAs ((HomologicalComplex.truncLE K (embeddingDownIntGE p)).HasHomology k)

/-- Every degree of `truncLE K q` admits homology whenever `K` admits homology in all degrees. -/
instance instHasHomologyTruncLE (q k : ℤ) : (truncLE K q).HasHomology k :=
  inferInstanceAs ((HomologicalComplex.truncGE K (embeddingDownIntLE q)).HasHomology k)

/-- `truncGE K p` is strictly `≥ p`. -/
instance instIsStrictlyGETruncGE (p : ℤ) : IsStrictlyGE (truncGE K p) p :=
  inferInstanceAs ((HomologicalComplex.truncLE K (embeddingDownIntGE p)).IsStrictlySupported _)

/-- `truncLE K q` is strictly `≤ q`. -/
instance instIsStrictlyLETruncLE (q : ℤ) : IsStrictlyLE (truncLE K q) q :=
  inferInstanceAs ((HomologicalComplex.truncGE K (embeddingDownIntLE q)).IsStrictlySupported _)

/-- In degrees `k < p`, `(truncGE K p).X k` is a zero object. -/
lemma isZero_truncGE_X (p k : ℤ) (hk : k < p) : IsZero ((truncGE K p).X k) :=
  isZero_of_isStrictlyGE (truncGE K p) p k hk

/-- In degrees `k < p`, the degree-`k` component of `iotaTruncGE K p` is zero. -/
lemma iotaTruncGE_f_eq_zero (p k : ℤ) (hk : k < p) : (iotaTruncGE K p).f k = 0 :=
  (isZero_truncGE_X K p k hk).eq_of_src _ _

/-- In boundary degree `p`, `(truncGE K p).X p` is canonically isomorphic to `K.cycles p`. -/
noncomputable def truncGEXIsoCycles (p : ℤ) : (truncGE K p).X p ≅ K.cycles p :=
  HomologicalComplex.truncLEXIsoCycles K (embeddingDownIntGE p) (i := 0) (by simp)
    ((boundaryLE_embeddingDownIntGE_iff p 0).mpr rfl)

/-- In boundary degree `p`, `(iotaTruncGE K p).f p` factors through `K.cycles p` as
`(truncGEXIsoCycles K p).hom ≫ K.iCycles p`. -/
lemma iotaTruncGE_f_eq_cycles (p : ℤ) :
    (iotaTruncGE K p).f p = (truncGEXIsoCycles K p).hom ≫ K.iCycles p := by
  have h : K.op.pOpcycles p ≫ (K.opcyclesOpIso p).hom = (K.iCycles p).op :=
    (K.sc p).op_pOpcycles_opcyclesOpIso_hom
  have h₁ : (K.opcyclesOpIso p).inv.unop ≫ K.iCycles p = (K.op.pOpcycles p).unop := by
    rw [← Quiver.Hom.unop_op (K.iCycles p), ← h, ← unop_comp]; simp
  refine (congrArg Quiver.Hom.unop (πTruncGE_f_eq_of_boundary K.op (embeddingDownIntGE p).op
    (i := 0) (by simp) (by simp))).trans ?_
  rw [unop_comp, ← h₁, ← Category.assoc]; rfl

/-- Composing `(truncGEXIsoCycles K p).inv` with `(iotaTruncGE K p).f p` recovers `K.iCycles p`. -/
@[reassoc (attr := simp), grind =]
lemma truncGEXIsoCycles_inv_iotaTruncGE_f (p : ℤ) :
    (truncGEXIsoCycles K p).inv ≫ (iotaTruncGE K p).f p = K.iCycles p := by
  rw [iotaTruncGE_f_eq_cycles K p, Iso.inv_hom_id_assoc]

/-- Composing `(iotaTruncGE K p).f p` with any outgoing differential `K.d p j` vanishes. -/
@[reassoc, grind =]
lemma iotaTruncGE_f_comp_d (p j : ℤ) : (iotaTruncGE K p).f p ≫ K.d p j = 0 := by
  rw [iotaTruncGE_f_eq_cycles K p, Category.assoc, iCycles_d, comp_zero]

/-- Outgoing differentials of `truncGE K p` from boundary degree `p` vanish after `iotaTruncGE`. -/
@[reassoc (attr := simp), grind =]
lemma truncGE_d_comp_iotaTruncGE_f (p j : ℤ) :
    (truncGE K p).d p j ≫ (iotaTruncGE K p).f j = 0 := by
  rw [← (iotaTruncGE K p).comm p j, iotaTruncGE_f_comp_d K p j]

/-- In interior degrees `k > p`, `(truncGE K p).X k` is canonically isomorphic to `K.X k`. -/
noncomputable def truncGEXIso (p k : ℤ) (hk : p < k) : (truncGE K p).X k ≅ K.X k :=
  HomologicalComplex.truncLEXIso K (embeddingDownIntGE p) (i := (k - p).natAbs)
    (by simp only [embeddingDownIntGE_f]; omega)
    (by rw [boundaryLE_embeddingDownIntGE_iff, Int.natAbs_eq_zero]; omega)

/-- In interior degrees `k > p`, `(iotaTruncGE K p).f k` equals `(truncGEXIso K p k hk).hom`. -/
lemma iotaTruncGE_f_eq (p k : ℤ) (hk : p < k) :
    (iotaTruncGE K p).f k = (truncGEXIso K p k hk).hom :=
  congrArg Quiver.Hom.unop (πTruncGE_f_eq_of_not_boundary K.op (embeddingDownIntGE p).op
    (i := (k - p).natAbs) (by simp only [Embedding.op_f, embeddingDownIntGE_f]; omega)
    (by simp only [Embedding.op_boundaryGE_iff, boundaryLE_embeddingDownIntGE_iff,
      Int.natAbs_eq_zero]; omega))

/-- In interior degrees `k > p`, `(truncGEXIso K p k hk).inv ≫ (iotaTruncGE K p).f k = 𝟙`. -/
@[reassoc (attr := simp), grind =]
lemma truncGEXIso_inv_iotaTruncGE_f (p k : ℤ) (hk : p < k) :
    (truncGEXIso K p k hk).inv ≫ (iotaTruncGE K p).f k = 𝟙 (K.X k) := by
  rw [iotaTruncGE_f_eq K p k hk, Iso.inv_hom_id]

/-- In interior degrees `k < q`, `(truncLE K q).X k` is canonically isomorphic to `K.X k`. -/
noncomputable def truncLEXIso (q k : ℤ) (hk : k < q) : (truncLE K q).X k ≅ K.X k :=
  HomologicalComplex.truncGEXIso K (embeddingDownIntLE q) (i := (q - k).natAbs)
    (by simp only [embeddingDownIntLE_f]; omega)
    (by rw [boundaryGE_embeddingDownIntLE_iff, Int.natAbs_eq_zero]; omega)

/-- In interior degrees `k < q`, `(piTruncLE K q).f k` equals `(truncLEXIso K q k hk).inv`. -/
lemma piTruncLE_f_eq (q k : ℤ) (hk : k < q) :
    (piTruncLE K q).f k = (truncLEXIso K q k hk).inv :=
  πTruncGE_f_eq_of_not_boundary K (embeddingDownIntLE q) (i := (q - k).natAbs)
    (by simp only [embeddingDownIntLE_f]; omega)
    (by rw [boundaryGE_embeddingDownIntLE_iff, Int.natAbs_eq_zero]; omega)

/-- In interior degrees `k < q`, `(piTruncLE K q).f k ≫ (truncLEXIso K q k hk).hom = 𝟙`. -/
@[reassoc (attr := simp), grind =]
lemma piTruncLE_f_truncLEXIso_hom (q k : ℤ) (hk : k < q) :
    (piTruncLE K q).f k ≫ (truncLEXIso K q k hk).hom = 𝟙 (K.X k) := by
  rw [piTruncLE_f_eq K q k hk, Iso.inv_hom_id]

/-- In boundary degree `q`, `(truncLE K q).X q` is canonically isomorphic to `K.opcycles q`. -/
noncomputable def truncLEXIsoOpcycles (q : ℤ) : (truncLE K q).X q ≅ K.opcycles q :=
  HomologicalComplex.truncGEXIsoOpcycles K (embeddingDownIntLE q) (i := 0) (by simp)
    ((boundaryGE_embeddingDownIntLE_iff q 0).mpr rfl)

/-- In boundary degree `q`, `(piTruncLE K q).f q` factors through `K.opcycles q` as
`K.pOpcycles q ≫ (truncLEXIsoOpcycles K q).inv`. -/
lemma piTruncLE_f_eq_opcycles (q : ℤ) :
    (piTruncLE K q).f q = K.pOpcycles q ≫ (truncLEXIsoOpcycles K q).inv :=
  πTruncGE_f_eq_of_boundary K (embeddingDownIntLE q) (by simp)
    ((boundaryGE_embeddingDownIntLE_iff q 0).mpr rfl)

/-- Composing `(piTruncLE K q).f q` with `(truncLEXIsoOpcycles K q).hom` recovers
`K.pOpcycles q`. -/
@[reassoc (attr := simp), grind =]
lemma piTruncLE_f_truncLEXIsoOpcycles_hom (q : ℤ) :
    (piTruncLE K q).f q ≫ (truncLEXIsoOpcycles K q).hom = K.pOpcycles q := by
  rw [piTruncLE_f_eq_opcycles K q, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Incoming differentials `K.d i q` vanish upon composition with `(piTruncLE K q).f q`. -/
@[reassoc (attr := simp), grind =]
lemma d_comp_piTruncLE_f (q i : ℤ) : K.d i q ≫ (piTruncLE K q).f q = 0 := by
  rw [piTruncLE_f_eq_opcycles K q, d_pOpcycles_assoc, zero_comp]

/-- In degrees `k > q`, `(truncLE K q).X k` is a zero object. -/
lemma isZero_truncLE_X (q k : ℤ) (hk : q < k) : IsZero ((truncLE K q).X k) :=
  isZero_of_isStrictlyLE (truncLE K q) q k hk

/-- In degrees `k > q`, the degree-`k` component of `piTruncLE K q` is zero. -/
lemma piTruncLE_f_eq_zero (q k : ℤ) (hk : q < k) : (piTruncLE K q).f k = 0 :=
  (isZero_truncLE_X K q k hk).eq_of_tgt _ _

/-- Every degree component of `iotaTruncGE K p` is a monomorphism. -/
instance instMonoIotaTruncGEF (p k : ℤ) : Mono ((iotaTruncGE K p).f k) :=
  inferInstanceAs (Mono ((HomologicalComplex.ιTruncLE K (embeddingDownIntGE p)).f k))

/-- The connective cover inclusion `iotaTruncGE K p : truncGE K p ⟶ K` is a monomorphism. -/
instance instMonoIotaTruncGE (p : ℤ) : Mono (iotaTruncGE K p) :=
  inferInstanceAs (Mono (HomologicalComplex.ιTruncLE K (embeddingDownIntGE p)))

/-- Every degree component of `piTruncLE K q` is an epimorphism. -/
instance instEpiPiTruncLEF (q k : ℤ) : Epi ((piTruncLE K q).f k) :=
  inferInstanceAs (Epi ((HomologicalComplex.πTruncGE K (embeddingDownIntLE q)).f k))

/-- The coconnective truncation projection `piTruncLE K q : K ⟶ truncLE K q` is an epimorphism. -/
instance instEpiPiTruncLE (q : ℤ) : Epi (piTruncLE K q) :=
  inferInstanceAs (Epi (HomologicalComplex.πTruncGE K (embeddingDownIntLE q)))

/-- `iotaTruncGE K p` is a quasi-isomorphism in all degrees `n ≥ p`. -/
theorem quasiIsoAt_iotaTruncGE (p n : ℤ) (hn : p ≤ n) : QuasiIsoAt (iotaTruncGE K p) n :=
  HomologicalComplex.quasiIsoAt_ιTruncLE K (embeddingDownIntGE p) (j := (n - p).natAbs)
    (by simp only [embeddingDownIntGE_f]; omega)

/-- `iotaTruncGE K p` is a quasi-isomorphism at the cutoff degree `p`. -/
instance instQuasiIsoAtIotaTruncGESelf (p : ℤ) : QuasiIsoAt (iotaTruncGE K p) p :=
  quasiIsoAt_iotaTruncGE K p p le_rfl

/-- Canonical homology isomorphism `H_n(τ_{≥ p} K) ≅ H_n(K)` induced by `iotaTruncGE K p` for
`n ≥ p`. -/
@[expose]
noncomputable def truncGEHomologyIso (p n : ℤ) (hn : p ≤ n) :
    (truncGE K p).homology n ≅ K.homology n :=
  have := quasiIsoAt_iotaTruncGE K p n hn
  isoOfQuasiIsoAt (iotaTruncGE K p) n

/-- The forward map of `truncGEHomologyIso K p n hn` is `homologyMap (iotaTruncGE K p) n`. -/
@[simp, grind =]
lemma truncGEHomologyIso_hom (p n : ℤ) (hn : p ≤ n) :
    (truncGEHomologyIso K p n hn).hom = homologyMap (iotaTruncGE K p) n := rfl

/-- Homology of the `p`-connective cover `τ_{≥ p} K` vanishes in all degrees `n < p`. -/
theorem isZero_truncGE_homology (p n : ℤ) (hn : n < p) : IsZero ((truncGE K p).homology n) :=
  isZero_of_isGE (truncGE K p) p n hn

/-- `piTruncLE K q` is a quasi-isomorphism in all degrees `n ≤ q`. -/
theorem quasiIsoAt_piTruncLE (q n : ℤ) (hn : n ≤ q) : QuasiIsoAt (piTruncLE K q) n :=
  HomologicalComplex.quasiIsoAt_πTruncGE K (embeddingDownIntLE q) (j := (q - n).natAbs)
    (by simp only [embeddingDownIntLE_f]; omega)

/-- `piTruncLE K q` is a quasi-isomorphism at the cutoff degree `q`. -/
instance instQuasiIsoAtPiTruncLESelf (q : ℤ) : QuasiIsoAt (piTruncLE K q) q :=
  quasiIsoAt_piTruncLE K q q le_rfl

/-- Canonical homology isomorphism `H_n(K) ≅ H_n(τ_{≤ q} K)` induced by `piTruncLE K q` for
`n ≤ q`. -/
@[expose]
noncomputable def truncLEHomologyIso (q n : ℤ) (hn : n ≤ q) :
    K.homology n ≅ (truncLE K q).homology n :=
  have := quasiIsoAt_piTruncLE K q n hn
  isoOfQuasiIsoAt (piTruncLE K q) n

/-- The forward map of `truncLEHomologyIso K q n hn` is `homologyMap (piTruncLE K q) n`. -/
@[simp, grind =]
lemma truncLEHomologyIso_hom (q n : ℤ) (hn : n ≤ q) :
    (truncLEHomologyIso K q n hn).hom = homologyMap (piTruncLE K q) n := rfl

/-- Homology of the `q`-coconnective truncation `τ_{≤ q} K` vanishes in all degrees `n > q`. -/
theorem isZero_truncLE_homology (q n : ℤ) (hn : q < n) : IsZero ((truncLE K q).homology n) :=
  isZero_of_isLE (truncLE K q) q n hn

/-- `iotaTruncGE K p` is a global quasi-isomorphism iff `K` is homologically `≥ p`. -/
lemma quasiIso_iotaTruncGE_iff (p : ℤ) : QuasiIso (iotaTruncGE K p) ↔ IsGE K p :=
  quasiIso_ιTruncLE_iff_isSupported K (embeddingDownIntGE p)

/-- `piTruncLE K q` is a global quasi-isomorphism iff `K` is homologically `≤ q`. -/
lemma quasiIso_piTruncLE_iff (q : ℤ) : QuasiIso (piTruncLE K q) ↔ IsLE K q :=
  quasiIso_πTruncGE_iff_isSupported K (embeddingDownIntLE q)

/-- `iotaTruncGE K p` is a global quasi-isomorphism when `[IsGE K p]`. -/
instance instQuasiIsoIotaTruncGE (p : ℤ) [IsGE K p] : QuasiIso (iotaTruncGE K p) :=
  (quasiIso_iotaTruncGE_iff K p).mpr inferInstance

/-- `piTruncLE K q` is a global quasi-isomorphism when `[IsLE K q]`. -/
instance instQuasiIsoPiTruncLE (q : ℤ) [IsLE K q] : QuasiIso (piTruncLE K q) :=
  (quasiIso_piTruncLE_iff K q).mpr inferInstance

/-- When `q + 1 = p`, the composite `iotaTruncGE K p ≫ piTruncLE K q : τ_{≥ p} K ⟶ τ_{≤ q} K`
vanishes by disjointness of their strict supports. -/
@[reassoc]
theorem iotaTruncGE_comp_piTruncLE (p q : ℤ) (h : q + 1 = p) :
    iotaTruncGE K p ≫ piTruncLE K q = 0 :=
  (Embedding.embeddingDownInt_areComplementary p q h).hom_ext (iotaTruncGE K p ≫ piTruncLE K q)

end FixedComplex

section Maps

variable {K L M : ChainComplex C ℤ} [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
  [∀ i, M.HasHomology i]

/-- Functorial action of `p`-connective cover truncation on a chain morphism `φ : K ⟶ L`. -/
@[expose]
noncomputable def truncGEMap (φ : K ⟶ L) (p : ℤ) : truncGE K p ⟶ truncGE L p :=
  HomologicalComplex.truncLEMap φ (embeddingDownIntGE p)

/-- Definitional expansion of `truncGEMap φ p` via `HomologicalComplex.truncLEMap`. -/
lemma truncGEMap_def (φ : K ⟶ L) (p : ℤ) :
    truncGEMap φ p = HomologicalComplex.truncLEMap φ (embeddingDownIntGE p) := rfl

/-- `PaperLib.ChainComplex.truncGEMap` preserves identity chain morphisms. -/
@[simp, grind =]
lemma truncGEMap_id (X : ChainComplex C ℤ) [∀ i, X.HasHomology i] (p : ℤ) :
    truncGEMap (𝟙 X) p = 𝟙 (truncGE X p) :=
  HomologicalComplex.truncLEMap_id X (embeddingDownIntGE p)

/-- `PaperLib.ChainComplex.truncGEMap` preserves composition of chain morphisms. -/
@[reassoc, simp, grind =]
lemma truncGEMap_comp (φ : K ⟶ L) (φ' : L ⟶ M) (p : ℤ) :
    truncGEMap (φ ≫ φ') p = truncGEMap φ p ≫ truncGEMap φ' p :=
  HomologicalComplex.truncLEMap_comp φ φ' (embeddingDownIntGE p)

/-- Naturality of the connective cover inclusion `PaperLib.ChainComplex.iotaTruncGE`. -/
@[reassoc (attr := simp), grind =]
lemma iotaTruncGE_naturality (φ : K ⟶ L) (p : ℤ) :
    truncGEMap φ p ≫ iotaTruncGE L p = iotaTruncGE K p ≫ φ :=
  HomologicalComplex.ιTruncLE_naturality φ (embeddingDownIntGE p)

/-- Functorial action of `q`-coconnective quotient truncation on a chain morphism `φ : K ⟶ L`. -/
@[expose]
noncomputable def truncLEMap (φ : K ⟶ L) (q : ℤ) : truncLE K q ⟶ truncLE L q :=
  HomologicalComplex.truncGEMap φ (embeddingDownIntLE q)

/-- Definitional expansion of `truncLEMap φ q` via `HomologicalComplex.truncGEMap`. -/
lemma truncLEMap_def (φ : K ⟶ L) (q : ℤ) :
    truncLEMap φ q = HomologicalComplex.truncGEMap φ (embeddingDownIntLE q) := rfl

/-- `PaperLib.ChainComplex.truncLEMap` preserves identity chain morphisms. -/
@[simp, grind =]
lemma truncLEMap_id (X : ChainComplex C ℤ) [∀ i, X.HasHomology i] (q : ℤ) :
    truncLEMap (𝟙 X) q = 𝟙 (truncLE X q) :=
  HomologicalComplex.truncGEMap_id X (embeddingDownIntLE q)

/-- `PaperLib.ChainComplex.truncLEMap` preserves composition of chain morphisms. -/
@[reassoc, simp, grind =]
lemma truncLEMap_comp (φ : K ⟶ L) (φ' : L ⟶ M) (q : ℤ) :
    truncLEMap (φ ≫ φ') q = truncLEMap φ q ≫ truncLEMap φ' q :=
  HomologicalComplex.truncGEMap_comp φ φ' (embeddingDownIntLE q)

/-- Naturality of the coconnective truncation projection `PaperLib.ChainComplex.piTruncLE`. -/
@[reassoc (attr := simp), grind =]
lemma piTruncLE_naturality (φ : K ⟶ L) (q : ℤ) :
    piTruncLE K q ≫ truncLEMap φ q = φ ≫ piTruncLE L q :=
  HomologicalComplex.πTruncGE_naturality φ (embeddingDownIntLE q)

end Maps

end Truncations

section Functors

variable (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C] [CategoryWithHomology C]

/-- The `p`-connective cover endofunctor `τ_{≥ p} : ChainComplex C ℤ ⥤ ChainComplex C ℤ`. -/
@[expose, simps]
noncomputable def truncGEFunctor (p : ℤ) : ChainComplex C ℤ ⥤ ChainComplex C ℤ where
  obj K := truncGE K p
  map φ := truncGEMap φ p

/-- The natural transformation `ι_{≥ p} : τ_{≥ p} ⟶ 𝟭 (ChainComplex C ℤ)`. -/
@[expose, simps]
noncomputable def iotaTruncGENatTrans (p : ℤ) : truncGEFunctor C p ⟶ 𝟭 (ChainComplex C ℤ) where
  app K := iotaTruncGE K p
  naturality _ _ φ := iotaTruncGE_naturality φ p

/-- The `q`-coconnective truncation endofunctor `τ_{≤ q} : ChainComplex C ℤ ⥤ ChainComplex C ℤ`. -/
@[expose, simps]
noncomputable def truncLEFunctor (q : ℤ) : ChainComplex C ℤ ⥤ ChainComplex C ℤ where
  obj K := truncLE K q
  map φ := truncLEMap φ q

/-- The natural transformation `π_{≤ q} : 𝟭 (ChainComplex C ℤ) ⟶ τ_{≤ q}`. -/
@[expose, simps]
noncomputable def piTruncLENatTrans (q : ℤ) : 𝟭 (ChainComplex C ℤ) ⟶ truncLEFunctor C q where
  app K := piTruncLE K q
  naturality _ _ φ := (piTruncLE_naturality φ q).symm

end Functors

section UniversalProperty

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {A K : ChainComplex C ℤ} [∀ i, K.HasHomology i] (φ : A ⟶ K) (p : ℤ)

private noncomputable def liftTruncGEF (hφ_d : φ.f p ≫ K.d p (p - 1) = 0) (k : ℤ) :
    A.X k ⟶ (truncGE K p).X k :=
  if hk : k < p then 0
  else if hkp : k = p then
    eqToHom (by rw [hkp]) ≫ K.liftCycles (φ.f p) (p - 1) (by simp) hφ_d ≫
      (truncGEXIsoCycles K p).inv ≫ eqToHom (by rw [hkp])
  else φ.f k ≫ (truncGEXIso K p k (by omega)).inv

private lemma liftTruncGEF_comp (hφ_lt : ∀ k < p, φ.f k = 0)
    (hφ_d : φ.f p ≫ K.d p (p - 1) = 0) (k : ℤ) :
    liftTruncGEF φ p hφ_d k ≫ (iotaTruncGE K p).f k = φ.f k := by
  dsimp only [liftTruncGEF]; split_ifs with hk hkp
  · rw [zero_comp, hφ_lt k hk]
  · subst hkp
    simp only [eqToHom_refl, id_comp, Category.assoc, truncGEXIsoCycles_inv_iotaTruncGE_f,
      liftCycles_i]
  · rw [Category.assoc, truncGEXIso_inv_iotaTruncGE_f K p k (by omega), Category.comp_id]

/-- Canonical lift `ψ : A ⟶ truncGE K p` of a chain morphism `φ : A ⟶ K` vanishing in degrees
`< p` whose degree-`p` component lands in `p`-cycles (`φ.f p ≫ K.d p (p - 1) = 0`). -/
noncomputable def liftTruncGE (hφ_lt : ∀ k < p, φ.f k = 0)
    (hφ_d : φ.f p ≫ K.d p (p - 1) = 0) : A ⟶ truncGE K p where
  f := liftTruncGEF φ p hφ_d
  comm' i j _ := (cancel_mono ((iotaTruncGE K p).f j)).mp <| by
    rw [Category.assoc, ← (iotaTruncGE K p).comm, ← Category.assoc,
      liftTruncGEF_comp φ p hφ_lt hφ_d i, φ.comm i j, Category.assoc,
      liftTruncGEF_comp φ p hφ_lt hφ_d j]

/-- In degrees `k < p`, `liftTruncGE` vanishes. -/
@[simp, grind =]
lemma liftTruncGE_f_of_lt (hφ_lt : ∀ k < p, φ.f k = 0) (hφ_d : φ.f p ≫ K.d p (p - 1) = 0)
    (k : ℤ) (hk : k < p) : (liftTruncGE φ p hφ_lt hφ_d).f k = 0 :=
  (isZero_truncGE_X K p k hk).eq_of_tgt _ _

/-- In boundary degree `p`, `liftTruncGE` lifts `φ.f p` into `K.cycles p` and applies
`(truncGEXIsoCycles K p).inv`. -/
@[simp, grind =]
lemma liftTruncGE_f_self (hφ_lt : ∀ k < p, φ.f k = 0) (hφ_d : φ.f p ≫ K.d p (p - 1) = 0) :
    (liftTruncGE φ p hφ_lt hφ_d).f p =
      K.liftCycles (φ.f p) (p - 1) (by simp) hφ_d ≫ (truncGEXIsoCycles K p).inv := by
  dsimp only [liftTruncGE, liftTruncGEF]
  simp only [lt_irrefl, not_false_eq_true, dite_eq_right, dite_eq_left, eqToHom_refl, id_comp,
    comp_id]

/-- In interior degrees `k > p`, `liftTruncGE` acts as `φ.f k ≫ (truncGEXIso K p k hk).inv`. -/
@[simp, grind =]
lemma liftTruncGE_f_of_gt (hφ_lt : ∀ k < p, φ.f k = 0) (hφ_d : φ.f p ≫ K.d p (p - 1) = 0)
    (k : ℤ) (hk : p < k) :
    (liftTruncGE φ p hφ_lt hφ_d).f k = φ.f k ≫ (truncGEXIso K p k hk).inv := by
  dsimp only [liftTruncGE, liftTruncGEF]
  rw [dite_eq_right (not_lt_of_gt hk), dite_eq_right (ne_of_gt hk)]

/-- Defining factorization identity `liftTruncGE φ p hφ_lt hφ_d ≫ iotaTruncGE K p = φ`. -/
@[reassoc (attr := simp), grind =]
lemma liftTruncGE_comp_iotaTruncGE (hφ_lt : ∀ k < p, φ.f k = 0)
    (hφ_d : φ.f p ≫ K.d p (p - 1) = 0) : liftTruncGE φ p hφ_lt hφ_d ≫ iotaTruncGE K p = φ := by
  ext k; exact liftTruncGEF_comp φ p hφ_lt hφ_d k

/-- Universal factorization property of the `p`-connective cover: every chain morphism `φ : A ⟶ K`
vanishing in degrees `< p` with `φ.f p ≫ K.d p (p - 1) = 0` factors uniquely through
`iotaTruncGE K p : truncGE K p ⟶ K`. -/
theorem existsUnique_liftTruncGE (hφ_lt : ∀ k < p, φ.f k = 0)
    (hφ_d : φ.f p ≫ K.d p (p - 1) = 0) : ∃! ψ : A ⟶ truncGE K p, ψ ≫ iotaTruncGE K p = φ :=
  ⟨liftTruncGE φ p hφ_lt hφ_d, liftTruncGE_comp_iotaTruncGE φ p hφ_lt hφ_d, fun _ hψ ↦
    (cancel_mono (iotaTruncGE K p)).mp
      (hψ.trans (liftTruncGE_comp_iotaTruncGE φ p hφ_lt hφ_d).symm)⟩

/-- Necessary and sufficient condition for a chain morphism `φ : A ⟶ K` to factor through
`iotaTruncGE K p`. -/
theorem exists_comp_iotaTruncGE_eq_iff :
    (∃ ψ : A ⟶ truncGE K p, ψ ≫ iotaTruncGE K p = φ) ↔
      (∀ k < p, φ.f k = 0) ∧ φ.f p ≫ K.d p (p - 1) = 0 := by
  refine ⟨?_, fun ⟨hφ_lt, hφ_d⟩ ↦
    ⟨liftTruncGE φ p hφ_lt hφ_d, liftTruncGE_comp_iotaTruncGE _ _ _ _⟩⟩
  rintro ⟨ψ, rfl⟩
  exact ⟨fun k hk ↦ by simp only [comp_f, iotaTruncGE_f_eq_zero K p k hk, comp_zero],
    by simp only [comp_f, Category.assoc, iotaTruncGE_f_comp_d, comp_zero]⟩

/-- Every chain morphism `φ : A ⟶ K` from a chain complex `A` whose objects vanish in all degrees
`< p` factors uniquely through `iotaTruncGE K p : truncGE K p ⟶ K`. -/
theorem existsUnique_liftTruncGE_of_isZero (hA : ∀ k < p, IsZero (A.X k)) :
    ∃! ψ : A ⟶ truncGE K p, ψ ≫ iotaTruncGE K p = φ :=
  existsUnique_liftTruncGE φ p (fun k hk ↦ (hA k hk).eq_of_src _ _) (by
    rw [φ.comm p (p - 1), (hA (p - 1) (by omega)).eq_of_src (φ.f (p - 1)) 0, comp_zero])

/-- Any chain morphism `φ : A ⟶ K` with `[IsStrictlyGE A p]` factors uniquely through
`iotaTruncGE K p`. -/
theorem existsUnique_liftTruncGE_of_isStrictlyGE [IsStrictlyGE A p] :
    ∃! ψ : A ⟶ truncGE K p, ψ ≫ iotaTruncGE K p = φ :=
  existsUnique_liftTruncGE_of_isZero φ p fun k hk ↦ isZero_of_isStrictlyGE A p k hk

end UniversalProperty

section PostnikovSequence

variable {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℤ)

/-- The Postnikov short complex `0 ⟶ τ_{≥ p} K ⟶ K ⟶ coker(ι_{≥ p}^K) ⟶ 0` attached to the
monomorphic `p`-connective cover inclusion `iotaTruncGE K p`. -/
@[expose, simps]
noncomputable def shortComplexTruncGE (p : ℤ) : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk (iotaTruncGE K p) (cokernel.π (iotaTruncGE K p))
    (cokernel.condition (iotaTruncGE K p))

/-- Definitional expansion of `shortComplexTruncGE K p` via
`HomologicalComplex.shortComplexTruncLE`. -/
lemma shortComplexTruncGE_def (p : ℤ) :
    shortComplexTruncGE K p = K.shortComplexTruncLE (embeddingDownIntGE p) := rfl

/-- In an abelian category, `0 ⟶ τ_{≥ p} K ⟶ K ⟶ coker(ι_{≥ p}^K) ⟶ 0` is short exact in
`ChainComplex C ℤ`. -/
theorem shortComplexTruncGE_shortExact (p : ℤ) : (shortComplexTruncGE K p).ShortExact :=
  HomologicalComplex.shortComplexTruncLE_shortExact K (embeddingDownIntGE p)

/-- When `q + 1 = p`, the vanishing `iotaTruncGE K p ≫ piTruncLE K q = 0` descends to the canonical
comparison chain morphism `coker(ι_{≥ p}^K) ⟶ τ_{≤ q} K`. -/
@[expose]
noncomputable def cokernelIotaTruncGEToTruncLE (p q : ℤ) (h : q + 1 = p) :
    cokernel (iotaTruncGE K p) ⟶ truncLE K q :=
  HomologicalComplex.shortComplexTruncLEX₃ToTruncGE K
    (Embedding.embeddingDownInt_areComplementary p q h)

/-- Explicit cokernel descent formula for `PaperLib.ChainComplex.cokernelIotaTruncGEToTruncLE`. -/
lemma cokernelIotaTruncGEToTruncLE_def (p q : ℤ) (h : q + 1 = p) :
    cokernelIotaTruncGEToTruncLE K p q h =
      cokernel.desc (iotaTruncGE K p) (piTruncLE K q) (iotaTruncGE_comp_piTruncLE K p q h) := rfl

/-- Composing `cokernel.π (iotaTruncGE K p)` with `cokernelIotaTruncGEToTruncLE K p q h` yields
`piTruncLE K q`. -/
@[reassoc (attr := simp), grind =]
lemma pi_cokernelIotaTruncGEToTruncLE (p q : ℤ) (h : q + 1 = p) :
    cokernel.π (iotaTruncGE K p) ≫ cokernelIotaTruncGEToTruncLE K p q h = piTruncLE K q :=
  cokernel.π_desc _ _ _

/-- When `q + 1 = p`, the canonical comparison `coker(ι_{≥ p}^K) ⟶ τ_{≤ q} K` is a
quasi-isomorphism of chain complexes. -/
instance instQuasiIsoCokernelIotaTruncGEToTruncLE (p q : ℤ) (h : q + 1 = p) :
    QuasiIso (cokernelIotaTruncGEToTruncLE K p q h) :=
  inferInstanceAs (QuasiIso (HomologicalComplex.shortComplexTruncLEX₃ToTruncGE K
    (Embedding.embeddingDownInt_areComplementary p q h)))

/-- Homology of `cokernel (iotaTruncGE K p)` vanishes in all degrees `n ≥ p`. -/
theorem isZero_homology_cokernel_iotaTruncGE (p n : ℤ) (hn : p ≤ n) :
    IsZero ((cokernel (iotaTruncGE K p)).homology n) := by
  have hex :=
    (K.shortComplexTruncLE_X₃_isSupportedOutside (embeddingDownIntGE p)).exactAt (n - p).natAbs
  rw [show (embeddingDownIntGE p).f (n - p).natAbs = n by
    simp only [embeddingDownIntGE_f]; omega] at hex
  exact hex.isZero_homology

/-- The cokernel projection `K ⟶ cokernel (iotaTruncGE K p)` is a quasi-isomorphism in all degrees
`n < p`. -/
theorem quasiIsoAt_cokernel_pi_iotaTruncGE (p n : ℤ) (hn : n < p) :
    QuasiIsoAt (cokernel.π (iotaTruncGE K p)) n :=
  K.quasiIsoAt_shortComplexTruncLE_g (embeddingDownIntGE p) n
    ((notMem_range_embeddingDownIntGE_iff p n).mpr hn)

/-- Canonical homology isomorphism `H_n(K) ≅ H_n(coker(ι_{≥ p}^K))` induced by
`cokernel.π (iotaTruncGE K p)` in all degrees `n < p`. -/
@[expose]
noncomputable def homologyIsoCokernelIotaTruncGE (p n : ℤ) (hn : n < p) :
    K.homology n ≅ (cokernel (iotaTruncGE K p)).homology n :=
  have := quasiIsoAt_cokernel_pi_iotaTruncGE K p n hn
  isoOfQuasiIsoAt (cokernel.π (iotaTruncGE K p)) n

/-- The forward map of `homologyIsoCokernelIotaTruncGE K p n hn` is
`homologyMap (cokernel.π (iotaTruncGE K p)) n`. -/
@[simp, grind =]
lemma homologyIsoCokernelIotaTruncGE_hom (p n : ℤ) (hn : n < p) :
    (homologyIsoCokernelIotaTruncGE K p n hn).hom =
      homologyMap (cokernel.π (iotaTruncGE K p)) n := rfl

end PostnikovSequence

section Witnesses

private def zeroDiffIntComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0

private noncomputable def zeroDiffIntHomologyIso (k : ℤ) :
    zeroDiffIntComplex.homology k ≅ ModuleCat.of ℤ ℤ :=
  (ShortComplex.HomologyData.ofZeros (zeroDiffIntComplex.sc k) rfl rfl).left.homologyIso

private lemma not_isZero_zeroDiffInt_homology (k : ℤ) :
    ¬ IsZero (zeroDiffIntComplex.homology k) := fun hzero ↦ by
  have hM : IsZero (ModuleCat.of ℤ ℤ) := hzero.of_iso (zeroDiffIntHomologyIso k).symm
  exact Int.one_ne_zero (by
    simpa using ConcreteCategory.congr_hom (hM.eq_of_tgt (𝟙 (ModuleCat.of ℤ ℤ)) 0) (1 : ℤ))

/-- Existence of nontrivial `ChainComplex (ModuleCat ℤ) ℤ` objects satisfying
`PaperLib.ChainComplex.IsStrictlyGE 0` / `PaperLib.ChainComplex.IsGE 0` (with nontrivial degree-`0`
homology and zero degree-`-1` homology) and `PaperLib.ChainComplex.IsStrictlyLE 0` /
`PaperLib.ChainComplex.IsLE 0` (with nontrivial degree-`0` homology and zero degree-`1`
homology). -/
theorem exists_nontrivial_isGE_and_isLE_zero :
    (∃ K : ChainComplex (ModuleCat.{0} ℤ) ℤ,
      IsStrictlyGE K 0 ∧ IsGE K 0 ∧ Nontrivial (K.homology 0) ∧ IsZero (K.homology (-1))) ∧
    (∃ L : ChainComplex (ModuleCat.{0} ℤ) ℤ,
      IsStrictlyLE L 0 ∧ IsLE L 0 ∧ Nontrivial (L.homology 0) ∧ IsZero (L.homology 1)) := by
  refine ⟨⟨truncGE zeroDiffIntComplex 0, inferInstance, inferInstance,
      ((truncGEHomologyIso zeroDiffIntComplex 0 0 le_rfl).trans
        (zeroDiffIntHomologyIso 0)).toLinearEquiv.toEquiv.nontrivial,
      isZero_truncGE_homology zeroDiffIntComplex 0 (-1) (by omega)⟩,
    ⟨truncLE zeroDiffIntComplex 0, inferInstance, inferInstance,
      ((truncLEHomologyIso zeroDiffIntComplex 0 0 le_rfl).symm.trans
        (zeroDiffIntHomologyIso 0)).toLinearEquiv.toEquiv.nontrivial,
      isZero_truncLE_homology zeroDiffIntComplex 0 1 (by omega)⟩⟩

/-- Existence of a `ChainComplex (ModuleCat ℤ) ℤ` object failing both
`PaperLib.ChainComplex.IsGE 0` and `PaperLib.ChainComplex.IsLE 0` whose Postnikov sequence at
`p = 0` simultaneously has nontrivial connective-cover homology in degree `0` and nontrivial
Postnikov cokernel homology in degree `-1`. -/
theorem exists_nontrivial_not_isGE_zero :
    ∃ K : ChainComplex (ModuleCat.{0} ℤ) ℤ,
      ¬ IsGE K 0 ∧ ¬ IsLE K 0 ∧
        Nontrivial ((truncGE K 0).homology 0) ∧
        Nontrivial ((cokernel (iotaTruncGE K 0)).homology (-1)) := by
  refine ⟨zeroDiffIntComplex,
    fun hGE ↦ not_isZero_zeroDiffInt_homology (-1)
      (let _ : IsGE zeroDiffIntComplex 0 := hGE
      isZero_of_isGE zeroDiffIntComplex 0 (-1) (by omega)),
    fun hLE ↦ not_isZero_zeroDiffInt_homology 1
      (let _ : IsLE zeroDiffIntComplex 0 := hLE
      isZero_of_isLE zeroDiffIntComplex 0 1 (by omega)),
    ((truncGEHomologyIso zeroDiffIntComplex 0 0 le_rfl).trans
      (zeroDiffIntHomologyIso 0)).toLinearEquiv.toEquiv.nontrivial,
    ((homologyIsoCokernelIotaTruncGE zeroDiffIntComplex 0 (-1) (by omega)).symm.trans
      (zeroDiffIntHomologyIso (-1))).toLinearEquiv.toEquiv.nontrivial⟩

end Witnesses

end ChainComplex

end PaperLib
