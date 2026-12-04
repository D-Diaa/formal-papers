/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.Embedding.ExtendSubobject
public import TauCeti.Algebra.Homology.Embedding.UpNatAdd
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.FirstPage
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
import Mathlib.CategoryTheory.GradedObject.Monoidal

/-!
# First-Quadrant Cochain Bicomplexes and Row-Filtration First Page

This file develops the row filtration and associated first-page spectral sequence of a
first-quadrant cochain bicomplex `K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)`
in an abelian category `C`, under standard Lean axioms.

Because differentials in `ComplexShape.up ℕ` increase indices, the rows `≥ s` form a subcomplex
`HomologicalComplex₂.cochainTotalRowsGE K s` of the total complex `K.total (ComplexShape.up ℕ)`,
and row `s` appears as a quotient `HomologicalComplex₂.cochainTotalRow K s`. Reindexing along
`ComplexShape.embeddingUpNat` yields a decreasing filtration
`HomologicalComplex₂.cochainRowFiltration` of `(K.total (ComplexShape.up ℕ)).extend
ComplexShape.embeddingUpNat` and a cohomological spectral sequence starting on page `1`.

## Main declarations

* `HomologicalComplex₂.CochainBicomplex.instTensorSignsUpNat`,
  `HomologicalComplex₂.CochainBicomplex.ε_up_ℕ`,
  `HomologicalComplex₂.CochainBicomplex.instHasTotalUpNat`,
  `HomologicalComplex₂.CochainBicomplex.instTotalComplexShapeSymmetryUpNat`: scoped instances and
  Koszul signs for first-quadrant cochain bicomplexes and their total complexes.
* `HomologicalComplex₂.cochainRowsSucc`, `HomologicalComplex₂.cochainRowZeroπ`,
  `HomologicalComplex₂.cochainRowsSuccι`, `HomologicalComplex₂.cochainRowZeroShortComplex`,
  `HomologicalComplex₂.cochainRowZeroShortComplex_shortExact`: degreewise split short exact
  sequence separating row `0` as a quotient of `K.total (ComplexShape.up ℕ)`.
* `HomologicalComplex₂.cochainTotalRowsGE`, `HomologicalComplex₂.cochainTotalRowsGEι`,
  `HomologicalComplex₂.cochainTotalRowsGEMap`, `HomologicalComplex₂.cochainTotalRow`,
  `HomologicalComplex₂.cochainTotalRowπ`, `HomologicalComplex₂.cochainTotalRowXIso`,
  `HomologicalComplex₂.ιTotalCochainRowsGE`, `HomologicalComplex₂.cochainTotalRowShortComplex`,
  `HomologicalComplex₂.cochainTotalRowShortComplex_shortExact`,
  `HomologicalComplex₂.cochainTotalRowHomologyIso`: inductive subcomplexes of rows `≥ s`, row
  quotients, and cohomology identifications.
* `HomologicalComplex₂.cochainRowFiltration`, `HomologicalComplex₂.antitone_cochainRowFiltration`,
  `HomologicalComplex₂.cochainRowFiltration_zero`,
  `HomologicalComplex₂.isZero_cochainRowFiltration_homology_of_lt`,
  `HomologicalComplex₂.cochainRowFiltrationSubIso`,
  `HomologicalComplex₂.cochainRowFiltrationGradedIso`: decreasing row filtration and graded pieces.
* `HomologicalComplex₂.cochainRowFiltrationSpectralSequence`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequencePageXIso`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequenceFirstPageXIsoCokernel`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequenceFirstPageXIsoTotalRow`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequenceFirstPageXIso`,
  `HomologicalComplex₂.isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_fst`,
  `HomologicalComplex₂.isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_snd`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequence_page_one_d`: decreasing row-filtration
  spectral sequence, first-page cohomology identification, off-quadrant vanishing, and `d₁`
  differential formula with vertical sign `(-1) ^ k`.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

namespace HomologicalComplex₂

namespace CochainBicomplex

/-- Tensor signs for `ComplexShape.up ℕ`: `ε n = (-1) ^ n`. -/
scoped instance instTensorSignsUpNat : TensorSigns (ComplexShape.up ℕ) where
  ε' :=
    { toFun := fun n => (-1 : ℤˣ) ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun x y => by simp [pow_add] }
  rel_add p q r (hpq : p + 1 = q) := by
    change (p + r) + 1 = q + r
    omega
  add_rel p q r (hpq : p + 1 = q) := by
    change (r + p) + 1 = r + q
    omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    rw [pow_add, pow_one, mul_neg, mul_one]

/-- The vertical sign `(ComplexShape.up ℕ).ε n` equals `(-1 : ℤˣ) ^ n`. -/
@[scoped simp]
lemma ε_up_ℕ (n : ℕ) : (ComplexShape.up ℕ).ε n = (-1 : ℤˣ) ^ n := by
  rfl

/-- A first-quadrant cochain bicomplex has a total complex whenever finite coproducts exist. -/
scoped instance instHasTotalUpNat {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteCoproducts C]
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    K.HasTotal (ComplexShape.up ℕ) := fun n ↦
  have : Finite (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) ⁻¹' {n}) :=
    inferInstanceAs (Finite ((fun i : ℕ × ℕ ↦ i.1 + i.2) ⁻¹' {n}))
  inferInstance

/-- Symmetry of the total complex of a first-quadrant cochain bicomplex with Koszul sign
`(-1) ^ (p * q)` in bidegree `(p, q)`. -/
scoped instance instTotalComplexShapeSymmetryUpNat :
    TotalComplexShapeSymmetry (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    dsimp [ε_up_ℕ]
    rw [ε_up_ℕ, mul_one, Nat.add_mul, one_mul, pow_add, ← mul_assoc, mul_comm ((-1 : ℤˣ) ^ q),
      mul_assoc, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    dsimp [ε_up_ℕ]
    rw [ε_up_ℕ, one_mul, Nat.mul_add, Nat.mul_one, pow_add]

end CochainBicomplex

open scoped HomologicalComplex₂.CochainBicomplex

section Preadditive

open HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C]
variable (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))

/-- The bicomplex of rows `≥ 1` of `K`, reindexed so that row `q + 1` of `K` becomes row `q`. -/
abbrev cochainRowsSucc : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) where
  X p :=
    { X q := (K.X p).X (q + 1)
      d q q' := (K.X p).d (q + 1) (q' + 1)
      shape q q' h := (K.X p).shape _ _ (by simp at h ⊢; omega) }
  d p p' := { f q := (K.d p p').f (q + 1) }
  shape p p' h := by ext q; exact HomologicalComplex.congr_hom (K.shape _ _ h) (q + 1)
  d_comp_d' p p' p'' _ _ := by
    ext q; exact HomologicalComplex.congr_hom (K.d_comp_d p p' p'') (q + 1)

/-- The projection of the total complex onto row `0` in degree `n`. -/
private def cochainRowZeroπX (n : ℕ) :
    (K.total (ComplexShape.up ℕ)).X n ⟶ (K.X n).X 0 :=
  K.totalDesc fun p q h ↦ match q, h with
    | 0, h => (K.XXIsoOfEq _ _ _ (by simpa using h) rfl).hom
    | _ + 1, _ => 0

@[reassoc (attr := simp)]
private lemma ιTotal_cochainRowZeroπX_zero (p n : ℕ) (h) :
    K.ιTotal (ComplexShape.up ℕ) p 0 n h ≫ cochainRowZeroπX K n =
      (K.XXIsoOfEq _ _ _ (by simpa using h) rfl).hom := by
  simp [cochainRowZeroπX]

@[reassoc (attr := simp)]
private lemma ιTotal_cochainRowZeroπX_succ (p q n : ℕ) (h) :
    K.ιTotal (ComplexShape.up ℕ) p (q + 1) n h ≫ cochainRowZeroπX K n = 0 := by
  simp [cochainRowZeroπX]

/-- The projection of the total complex `K.total (up ℕ)` onto row `0`. -/
def cochainRowZeroπ :
    K.total (ComplexShape.up ℕ) ⟶
      ((eval C (ComplexShape.up ℕ) 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj K where
  f n := cochainRowZeroπX K n
  comm' := by
    rintro n _ rfl
    refine total.hom_ext _ fun p q h ↦ ?_
    rw [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc]
    rcases q with _ | q
    · obtain rfl : n = p := by simpa using h.symm
      rw [d₁_eq K _ (ComplexShape.up_mk _ _ rfl) 0 (n + 1) (by simp),
        d₂_eq K _ n (ComplexShape.up_mk _ _ rfl) (n + 1) (by simp)]
      simp
    · rw [d₁_eq K _ (ComplexShape.up_mk _ _ rfl) (q + 1) (n + 1) (by simp at h ⊢; omega),
        d₂_eq K _ p (ComplexShape.up_mk _ _ rfl) (n + 1) (by simp at h ⊢; omega)]
      simp

/-- Component formula for `cochainRowZeroπ` on row `0`. -/
@[reassoc (attr := simp)]
lemma ιTotal_cochainRowZeroπ_f_zero (p n : ℕ) (h) :
    K.ιTotal (ComplexShape.up ℕ) p 0 n h ≫ (K.cochainRowZeroπ).f n =
      (K.XXIsoOfEq _ _ _ (by simpa using h) rfl).hom :=
  ιTotal_cochainRowZeroπX_zero K p n h

/-- Component formula for `cochainRowZeroπ` on rows `≥ 1`. -/
@[reassoc (attr := simp)]
lemma ιTotal_cochainRowZeroπ_f_succ (p q n : ℕ) (h) :
    K.ιTotal (ComplexShape.up ℕ) p (q + 1) n h ≫ (K.cochainRowZeroπ).f n = 0 :=
  ιTotal_cochainRowZeroπX_succ K p q n h

/-- The inclusion of the total complex of `K.cochainRowsSucc` in degree `n` into `K.total`
in degree `n + 1`. -/
private def cochainRowsSuccιX (n : ℕ) :
    ((cochainRowsSucc K).total (ComplexShape.up ℕ)).X n ⟶
      (K.total (ComplexShape.up ℕ)).X (n + 1) :=
  (cochainRowsSucc K).totalDesc fun p q h ↦
    K.ιTotal (ComplexShape.up ℕ) p (q + 1) (n + 1) (by simp at h ⊢; omega)

@[reassoc (attr := simp)]
private lemma ιTotal_cochainRowsSuccιX (p q n : ℕ) (h) :
    (cochainRowsSucc K).ιTotal (ComplexShape.up ℕ) p q n h ≫ cochainRowsSuccιX K n =
      K.ιTotal (ComplexShape.up ℕ) p (q + 1) (n + 1) (by simp at h ⊢; omega) := by
  simp [cochainRowsSuccιX]

private lemma d₁_cochainRowsSuccιX (p q n : ℕ) :
    (cochainRowsSucc K).d₁ (ComplexShape.up ℕ) p q (n + 1) ≫ cochainRowsSuccιX K (n + 1) =
      K.d₁ (ComplexShape.up ℕ) p (q + 1) (n + 2) := by
  rw [d₁_eq' _ _ (ComplexShape.up_mk _ _ rfl), d₁_eq' K _ (ComplexShape.up_mk _ _ rfl),
    Linear.units_smul_comp, Category.assoc]
  by_cases h : p + 1 + q = n + 1
  · rw [ιTotalOrZero_eq _ _ _ _ _ (by simp; omega),
      ιTotalOrZero_eq K _ _ _ _ (by simp; omega), ιTotal_cochainRowsSuccιX]
    rfl
  · rw [ιTotalOrZero_eq_zero (K.cochainRowsSucc) (ComplexShape.up ℕ) (p + 1) q (n + 1)
        (by simp; omega),
      ιTotalOrZero_eq_zero K (ComplexShape.up ℕ) (p + 1) (q + 1) (n + 2) (by simp; omega)]
    simp only [comp_zero, zero_comp, smul_zero]

private lemma d₂_cochainRowsSuccιX (p q n : ℕ) :
    (cochainRowsSucc K).d₂ (ComplexShape.up ℕ) p q (n + 1) ≫ cochainRowsSuccιX K (n + 1) =
      K.d₂ (ComplexShape.up ℕ) p (q + 1) (n + 2) := by
  rw [d₂_eq' _ _ _ (ComplexShape.up_mk _ _ rfl), d₂_eq' K _ _ (ComplexShape.up_mk _ _ rfl),
    Linear.units_smul_comp, Category.assoc]
  by_cases h : p + (q + 1) = n + 1
  · rw [ιTotalOrZero_eq _ _ _ _ _ (by simp; omega),
      ιTotalOrZero_eq K _ _ _ _ (by simp; omega), ιTotal_cochainRowsSuccιX]
    rfl
  · rw [ιTotalOrZero_eq_zero (K.cochainRowsSucc) (ComplexShape.up ℕ) p (q + 1) (n + 1)
        (by simp; omega),
      ιTotalOrZero_eq_zero K (ComplexShape.up ℕ) p (q + 1 + 1) (n + 2) (by simp; omega)]
    simp only [comp_zero, zero_comp, smul_zero]

private lemma cochainRowsSuccιX_comm (n : ℕ) :
    cochainRowsSuccιX K n ≫ (K.total (ComplexShape.up ℕ)).d (n + 1) (n + 2) =
      ((cochainRowsSucc K).total (ComplexShape.up ℕ)).d n (n + 1) ≫
        cochainRowsSuccιX K (n + 1) := by
  refine total.hom_ext _ fun p q h ↦ ?_
  simp only [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc,
    ιTotal_cochainRowsSuccιX_assoc, ι_D₁, ι_D₂, d₁_cochainRowsSuccιX, d₂_cochainRowsSuccιX]

/-- The retraction of `K.total` in degree `n + 1` onto `K.cochainRowsSucc.total` in degree `n`. -/
private def cochainRowsSuccπX (n : ℕ) :
    (K.total (ComplexShape.up ℕ)).X (n + 1) ⟶
      ((cochainRowsSucc K).total (ComplexShape.up ℕ)).X n :=
  K.totalDesc fun p q h ↦ match q, h with
    | 0, _ => 0
    | q + 1, h => (cochainRowsSucc K).ιTotal (ComplexShape.up ℕ) p q n (by simp at h ⊢; omega)

@[reassoc (attr := simp)]
private lemma ιTotal_cochainRowsSuccπX_zero (p n : ℕ) (h) :
    K.ιTotal (ComplexShape.up ℕ) p 0 (n + 1) h ≫ cochainRowsSuccπX K n = 0 := by
  simp [cochainRowsSuccπX]

@[reassoc (attr := simp)]
private lemma ιTotal_cochainRowsSuccπX_succ (p q n : ℕ) (h) :
    K.ιTotal (ComplexShape.up ℕ) p (q + 1) (n + 1) h ≫ cochainRowsSuccπX K n =
      (cochainRowsSucc K).ιTotal (ComplexShape.up ℕ) p q n (by simp at h ⊢; omega) := by
  simp [cochainRowsSuccπX]

section HasZeroObject

variable [HasZeroObject C]

/-- The inclusion of the total complex of rows `≥ 1`, shifted one degree higher, into `K.total`. -/
def cochainRowsSuccι :
    ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extend (embeddingUpNatAdd 1)) ⟶
      K.total (ComplexShape.up ℕ) where
  f
    | 0 => 0
    | n + 1 =>
      (((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extendXIso (embeddingUpNatAdd 1)
        (embeddingUpNatAdd_f 1 n)).hom ≫ cochainRowsSuccιX K n)
  comm' := by
    rintro i _ rfl
    rcases i with _ | n
    · exact ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).isZero_extend_X
        (embeddingUpNatAdd 1) 0 (fun _ ↦ by simp)).eq_of_src _ _
    · rw [extend_d_eq _ (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 n)
        (embeddingUpNatAdd_f 1 (n + 1))]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg (_ ≫ ·) (cochainRowsSuccιX_comm K n)

@[reassoc]
private lemma extendXIso_inv_cochainRowsSuccι_f (n : ℕ) :
    (((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extendXIso (embeddingUpNatAdd 1)
        (embeddingUpNatAdd_f 1 n)).inv ≫ K.cochainRowsSuccι.f (n + 1)) =
      cochainRowsSuccιX K n := by
  simp [cochainRowsSuccι]

/-- Component formula for `cochainRowsSuccι` on a summand `(p, q)` with `p + q = n`. -/
@[reassoc (attr := simp)]
lemma ιTotal_extendXIso_inv_cochainRowsSuccι_f (p q n : ℕ) (h) :
    K.cochainRowsSucc.ιTotal (ComplexShape.up ℕ) p q n h ≫
        ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extendXIso (embeddingUpNatAdd 1)
          (embeddingUpNatAdd_f 1 n)).inv ≫ K.cochainRowsSuccι.f (n + 1) =
      K.ιTotal (ComplexShape.up ℕ) p (q + 1) (n + 1) (by simp at h ⊢; omega) := by
  rw [extendXIso_inv_cochainRowsSuccι_f, ιTotal_cochainRowsSuccιX]

/-- The composite `cochainRowsSuccι K ≫ cochainRowZeroπ K` vanishes. -/
@[reassoc (attr := simp)]
lemma cochainRowsSuccι_comp_cochainRowZeroπ :
    K.cochainRowsSuccι ≫ K.cochainRowZeroπ = 0 := by
  ext (_ | n)
  · exact ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).isZero_extend_X
      (embeddingUpNatAdd 1) 0 (fun _ ↦ by simp)).eq_of_src _ _
  · rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
      ← cancel_epi ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extendXIso
        (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 n)).inv,
      extendXIso_inv_cochainRowsSuccι_f_assoc, comp_zero]
    refine total.hom_ext _ fun p q h ↦ ?_
    simp

/-- The short complex `Tot (rows ≥ 1)[+1] ⟶ Tot K ⟶ row 0`. -/
abbrev cochainRowZeroShortComplex : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk K.cochainRowsSuccι K.cochainRowZeroπ K.cochainRowsSuccι_comp_cochainRowZeroπ

private abbrev cochainRowZeroShortComplexX (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (K.cochainRowsSuccι.f n) (K.cochainRowZeroπ.f n)
    (by rw [← HomologicalComplex.comp_f, cochainRowsSuccι_comp_cochainRowZeroπ,
      HomologicalComplex.zero_f])

private def cochainRowZeroShortComplexXSplitting (n : ℕ) :
    (cochainRowZeroShortComplexX K n).Splitting :=
  match n with
  | 0 =>
    { r := 0
      s := K.ιTotal (ComplexShape.up ℕ) 0 0 0 (zero_add 0)
      f_r := ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).isZero_extend_X
        (embeddingUpNatAdd 1) 0 (fun _ ↦ by simp)).eq_of_src _ _
      s_g := by simp
      id := by
        refine total.hom_ext _ fun p q h ↦ ?_
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simp at h; omega
        simp }
  | n + 1 =>
    { r := cochainRowsSuccπX K n ≫
        ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extendXIso (embeddingUpNatAdd 1)
          (embeddingUpNatAdd_f 1 n)).inv
      s := K.ιTotal (ComplexShape.up ℕ) (n + 1) 0 (n + 1) (add_zero (n + 1))
      f_r := by
        rw [← cancel_epi ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extendXIso
          (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 n)).inv,
          extendXIso_inv_cochainRowsSuccι_f_assoc, Category.comp_id]
        refine total.hom_ext _ fun p q h ↦ ?_
        simp
      s_g := by simp
      id := by
        refine total.hom_ext _ fun p q h ↦ ?_
        rcases q with _ | q
        · obtain rfl : p = n + 1 := by simpa using h
          simp
        · simp [cochainRowsSuccι] }

/-- The total complex of the rows `≥ s` of `K`, placed in the degrees they occupy in `K.total`.
It is a subcomplex of `K.total (up ℕ)`. -/
abbrev cochainTotalRowsGE (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    ℕ → CochainComplex C ℕ
  | 0 => K.total (ComplexShape.up ℕ)
  | s + 1 => (cochainTotalRowsGE K.cochainRowsSucc s).extend (embeddingUpNatAdd 1)

/-- The inclusion of the total complex of rows `≥ s` into `K.total (up ℕ)`. -/
def cochainTotalRowsGEι (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (s : ℕ) → K.cochainTotalRowsGE s ⟶ K.total (ComplexShape.up ℕ)
  | 0 => 𝟙 _
  | s + 1 => HomologicalComplex.extendMap (cochainTotalRowsGEι K.cochainRowsSucc s)
      (embeddingUpNatAdd 1) ≫ K.cochainRowsSuccι

/-- The inclusion of the total complex of rows `≥ s + 1` into that of rows `≥ s`. -/
def cochainTotalRowsGEMap (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (s : ℕ) → K.cochainTotalRowsGE (s + 1) ⟶ K.cochainTotalRowsGE s
  | 0 => K.cochainRowsSuccι
  | s + 1 => HomologicalComplex.extendMap (cochainTotalRowsGEMap K.cochainRowsSucc s)
      (embeddingUpNatAdd 1)

/-- The row `s` of `K`, placed in the degrees it occupies in `K.total (up ℕ)`. -/
abbrev cochainTotalRow (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    ℕ → CochainComplex C ℕ
  | 0 => ((eval C (ComplexShape.up ℕ) 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  | s + 1 => (cochainTotalRow K.cochainRowsSucc s).extend (embeddingUpNatAdd 1)

/-- The quotient projection from the total complex of rows `≥ s` onto row `s`. -/
def cochainTotalRowπ (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (s : ℕ) → K.cochainTotalRowsGE s ⟶ K.cochainTotalRow s
  | 0 => K.cochainRowZeroπ
  | s + 1 => HomologicalComplex.extendMap (cochainTotalRowπ K.cochainRowsSucc s)
      (embeddingUpNatAdd 1)

/-- Identification of `(K.cochainTotalRow s).X (p + s)` with `(K.X p).X s`. -/
def cochainTotalRowXIso (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (s p : ℕ) → (K.cochainTotalRow s).X (p + s) ≅ (K.X p).X s
  | 0, _ => Iso.refl _
  | s + 1, p =>
    (K.cochainRowsSucc.cochainTotalRow s).extendXIso (embeddingUpNatAdd 1)
        (embeddingUpNatAdd_f 1 (p + s)) ≪≫
      cochainTotalRowXIso K.cochainRowsSucc s p

/-- The inclusion of the summand `(K.X p).X q` (`s ≤ q`, `p + q = n`) into
`(K.cochainTotalRowsGE s).X n`. -/
def ιTotalCochainRowsGE (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (s p q n : ℕ) → s ≤ q → p + q = n → ((K.X p).X q ⟶ (K.cochainTotalRowsGE s).X n)
  | 0, p, q, n, _, h => K.ιTotal (ComplexShape.up ℕ) p q n h
  | s + 1, p, q + 1, n + 1, _, h =>
    K.cochainRowsSucc.ιTotalCochainRowsGE s p q n (by omega) (by omega) ≫
      ((K.cochainRowsSucc.cochainTotalRowsGE s).extendXIso (embeddingUpNatAdd 1)
        (embeddingUpNatAdd_f 1 n)).inv
  | _ + 1, _, 0, _, hs, _ => absurd hs (by omega)
  | _ + 1, _, _ + 1, 0, _, h => absurd h (by omega)

/-- At stage `0`, the inclusion of rows `≥ 0` into `K.total (up ℕ)` is the identity. -/
@[simp]
lemma cochainTotalRowsGEι_zero : K.cochainTotalRowsGEι 0 = 𝟙 _ := by
  rfl

/-- The inclusions of rows `≥ s + 1` and rows `≥ s` commute with `cochainTotalRowsGEMap`. -/
@[reassoc (attr := simp)]
lemma cochainTotalRowsGEMap_comp_cochainTotalRowsGEι (s : ℕ) :
    K.cochainTotalRowsGEMap s ≫ K.cochainTotalRowsGEι s = K.cochainTotalRowsGEι (s + 1) := by
  induction s generalizing K with
  | zero => simp [cochainTotalRowsGEMap, cochainTotalRowsGEι]
  | succ s ih =>
    change HomologicalComplex.extendMap (K.cochainRowsSucc.cochainTotalRowsGEMap s)
          (embeddingUpNatAdd 1) ≫
        (HomologicalComplex.extendMap (K.cochainRowsSucc.cochainTotalRowsGEι s)
          (embeddingUpNatAdd 1) ≫ K.cochainRowsSuccι) =
      HomologicalComplex.extendMap (K.cochainRowsSucc.cochainTotalRowsGEι (s + 1))
        (embeddingUpNatAdd 1) ≫ K.cochainRowsSuccι
    rw [← Category.assoc, ← HomologicalComplex.extendMap_comp, ih]

/-- The summand inclusion into `cochainTotalRowsGE s` followed by `cochainTotalRowsGEι s` is the
summand inclusion into `K.total (up ℕ)`. -/
@[reassoc (attr := simp)]
lemma ιTotalCochainRowsGE_comp_cochainTotalRowsGEι_f (s p q n : ℕ) (hs : s ≤ q) (h : p + q = n) :
    K.ιTotalCochainRowsGE s p q n hs h ≫ (K.cochainTotalRowsGEι s).f n =
      K.ιTotal (ComplexShape.up ℕ) p q n h := by
  induction s generalizing K q n with
  | zero => simp [ιTotalCochainRowsGE]
  | succ s ih =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    dsimp only [ιTotalCochainRowsGE, cochainTotalRowsGEι]
    rw [HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f _ (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (K.cochainRowsSucc.ιTotalCochainRowsGE _ _ _ _ _ _),
      ih K.cochainRowsSucc q n (by omega) (by omega), ιTotal_extendXIso_inv_cochainRowsSuccι_f]

/-- `cochainTotalRowsGEMap s` maps rows `≥ s + 1` identically into rows `≥ s`. -/
@[reassoc (attr := simp)]
lemma ιTotalCochainRowsGE_cochainTotalRowsGEMap_f (s p q n : ℕ) (hs : s + 1 ≤ q)
    (h : p + q = n) :
    K.ιTotalCochainRowsGE (s + 1) p q n hs h ≫ (K.cochainTotalRowsGEMap s).f n =
      K.ιTotalCochainRowsGE s p q n (by omega) h := by
  induction s generalizing K q n with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    dsimp only [ιTotalCochainRowsGE, cochainTotalRowsGEMap]
    rw [Category.assoc, ιTotal_extendXIso_inv_cochainRowsSuccι_f]
  | succ s ih =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    dsimp only [ιTotalCochainRowsGE, cochainTotalRowsGEMap]
    rw [HomologicalComplex.extendMap_f _ (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 n),
      Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% (ih K.cochainRowsSucc q n (by omega) (by omega))]

/-- The projection `cochainTotalRowπ s` identifies the summands of row `s` with `cochainTotalRow s`.
-/
@[reassoc (attr := simp)]
lemma ιTotalCochainRowsGE_cochainTotalRowπ_f (s p : ℕ) :
    K.ιTotalCochainRowsGE s p s (p + s) le_rfl rfl ≫ (K.cochainTotalRowπ s).f (p + s) =
      (K.cochainTotalRowXIso s p).inv := by
  induction s generalizing K with
  | zero => simp [ιTotalCochainRowsGE, cochainTotalRowπ, cochainTotalRowXIso]
  | succ s ih =>
    dsimp only [ιTotalCochainRowsGE, cochainTotalRowπ, cochainTotalRowXIso, Iso.trans_inv]
    rw [HomologicalComplex.extendMap_f _ (embeddingUpNatAdd 1) (i' := p + (s + 1))
        (embeddingUpNatAdd_f 1 (p + s)),
      Category.assoc, Iso.inv_hom_id_assoc]
    erw [reassoc_of% (ih K.cochainRowsSucc)]

/-- The projection `cochainTotalRowπ s` vanishes on rows `> s`. -/
@[reassoc (attr := simp)]
lemma ιTotalCochainRowsGE_cochainTotalRowπ_f_of_lt (s p q n : ℕ) (hq : s < q) (h : p + q = n) :
    K.ιTotalCochainRowsGE s p q n (by omega) h ≫ (K.cochainTotalRowπ s).f n = 0 := by
  induction s generalizing K q n with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp [ιTotalCochainRowsGE, cochainTotalRowπ]
  | succ s ih =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    dsimp only [ιTotalCochainRowsGE, cochainTotalRowπ]
    rw [HomologicalComplex.extendMap_f _ (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 n),
      Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% (ih K.cochainRowsSucc q n (by omega) (by omega)), zero_comp]

/-- The inclusion of rows `≥ s + 1` is killed by the projection onto row `s`. -/
@[reassoc (attr := simp)]
lemma cochainTotalRowsGEMap_comp_cochainTotalRowπ (s : ℕ) :
    K.cochainTotalRowsGEMap s ≫ K.cochainTotalRowπ s = 0 := by
  induction s generalizing K with
  | zero => exact K.cochainRowsSuccι_comp_cochainRowZeroπ
  | succ s ih =>
    simp [cochainTotalRowsGEMap, cochainTotalRowπ, ← HomologicalComplex.extendMap_comp, ih]

/-- The total complex of the rows `≥ s` vanishes below degree `s`. -/
lemma isZero_cochainTotalRowsGE_X (s n : ℕ) (hn : n < s) :
    IsZero ((K.cochainTotalRowsGE s).X n) := by
  induction s generalizing K n with
  | zero => omega
  | succ s ih =>
    rcases n with _ | n
    · exact (K.cochainRowsSucc.cochainTotalRowsGE s).isZero_extend_X (embeddingUpNatAdd 1) 0
        (fun _ ↦ by simp)
    · exact (ih K.cochainRowsSucc n (by omega)).of_iso
        ((K.cochainRowsSucc.cochainTotalRowsGE s).extendXIso (embeddingUpNatAdd 1)
          (embeddingUpNatAdd_f 1 n))

/-- The short complex `Tot (rows ≥ s + 1) ⟶ Tot (rows ≥ s) ⟶ row s`. -/
abbrev cochainTotalRowShortComplex (s : ℕ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (K.cochainTotalRowsGEMap s) (K.cochainTotalRowπ s)
    (K.cochainTotalRowsGEMap_comp_cochainTotalRowπ s)

end HasZeroObject

end Preadditive

section Abelian

variable {C : Type*} [Category* C] [Abelian C]
variable (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))

/-- The short complex `Tot (rows ≥ 1)[+1] ⟶ Tot K ⟶ row 0` is short exact; it is split in each
degree. -/
lemma cochainRowZeroShortComplex_shortExact :
    (K.cochainRowZeroShortComplex).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    fun n ↦ (cochainRowZeroShortComplexXSplitting K n).shortExact

/-- The short complex `Tot (rows ≥ s + 1) ⟶ Tot (rows ≥ s) ⟶ row s` is short exact; it is split
in each degree. -/
lemma cochainTotalRowShortComplex_shortExact (s : ℕ) :
    (K.cochainTotalRowShortComplex s).ShortExact := by
  induction s generalizing K with
  | zero => exact K.cochainRowZeroShortComplex_shortExact
  | succ s ih => exact (ih K.cochainRowsSucc).extend (embeddingUpNatAdd 1)

/-- The transition morphism `cochainTotalRowsGEMap K s` is a monomorphism. -/
instance mono_cochainTotalRowsGEMap (s : ℕ) : Mono (K.cochainTotalRowsGEMap s) :=
  (K.cochainTotalRowShortComplex_shortExact s).mono_f

/-- The quotient projection `cochainTotalRowπ K s` onto row `s` is an epimorphism. -/
instance epi_cochainTotalRowπ (s : ℕ) : Epi (K.cochainTotalRowπ s) :=
  (K.cochainTotalRowShortComplex_shortExact s).epi_g

/-- The inclusion `cochainTotalRowsGEι K s` into `K.total (up ℕ)` is a monomorphism. -/
instance mono_cochainTotalRowsGEι (s : ℕ) : Mono (K.cochainTotalRowsGEι s) := by
  induction s with
  | zero => rw [cochainTotalRowsGEι_zero]; infer_instance
  | succ s ih =>
    rw [← K.cochainTotalRowsGEMap_comp_cochainTotalRowsGEι s]
    infer_instance

/-- The homology of row `s` placed in total degrees: in degree `k + s`, it is
`(K.flip.X s).homology k`. -/
def cochainTotalRowHomologyIso (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (s k : ℕ) → (K.cochainTotalRow s).homology (k + s) ≅ (K.flip.X s).homology k
  | 0, _ => Iso.refl _
  | s + 1, k =>
    (K.cochainRowsSucc.cochainTotalRow s).extendHomologyIso (embeddingUpNatAdd 1)
        (embeddingUpNatAdd_f 1 (k + s)) ≪≫
      cochainTotalRowHomologyIso K.cochainRowsSucc s k

/-- The row `s` placed in total degrees has no homology below degree `s`. -/
lemma isZero_cochainTotalRow_homology (s n : ℕ) (hn : n < s) :
    IsZero ((K.cochainTotalRow s).homology n) := by
  induction s generalizing K n with
  | zero => omega
  | succ s ih =>
    rcases n with _ | n
    · exact ((K.cochainRowsSucc.cochainTotalRow s).extend_exactAt (embeddingUpNatAdd 1) 0
        (fun _ ↦ by simp)).isZero_homology
    · exact (ih K.cochainRowsSucc n (by omega)).of_iso
        ((K.cochainRowsSucc.cochainTotalRow s).extendHomologyIso (embeddingUpNatAdd 1)
          (embeddingUpNatAdd_f 1 n))

/-! ### The decreasing row filtration and spectral sequence -/

/-- The decreasing filtration of `(K.total (up ℕ)).extend embeddingUpNat` by rows `≥ q`. -/
def cochainRowFiltration (q : ℤ) :
    Subobject ((K.total (ComplexShape.up ℕ)).extend embeddingUpNat) :=
  imageSubobject (HomologicalComplex.extendMap (K.cochainTotalRowsGEι q.toNat) embeddingUpNat)

/-- Unapplied definitional unfolding of `cochainRowFiltration`. -/
theorem cochainRowFiltration_def :
    K.cochainRowFiltration = fun q : ℤ ↦
      imageSubobject (HomologicalComplex.extendMap (K.cochainTotalRowsGEι q.toNat)
        embeddingUpNat) := by
  rfl

/-- Characterization of `cochainRowFiltration K q` as `Subobject.mk` of the extended row inclusion.
-/
lemma cochainRowFiltration_eq_mk (q : ℤ) :
    K.cochainRowFiltration q =
      Subobject.mk (HomologicalComplex.extendMap (K.cochainTotalRowsGEι q.toNat) embeddingUpNat) :=
  imageSubobject_mono _

/-- `cochainRowFiltration K q` depends only on `q.toNat`. -/
lemma cochainRowFiltration_toNat (q : ℤ) :
    K.cochainRowFiltration q = K.cochainRowFiltration q.toNat := by
  simp [cochainRowFiltration]

/-- The row filtration is decreasing. -/
lemma antitone_cochainRowFiltration : Antitone K.cochainRowFiltration := by
  have hnat : Antitone fun s : ℕ ↦ K.cochainRowFiltration s :=
    antitone_nat_of_succ_le fun s ↦ by
      rw [cochainRowFiltration_eq_mk, cochainRowFiltration_eq_mk]
      refine Subobject.mk_le_mk_of_comm
        (HomologicalComplex.extendMap (K.cochainTotalRowsGEMap s) embeddingUpNat) ?_
      simp [← HomologicalComplex.extendMap_comp]
  intro a b hab
  rw [cochainRowFiltration_toNat K a, cochainRowFiltration_toNat K b]
  exact hnat (Int.toNat_le_toNat hab)

/-- The decreasing row filtration at degree `0` is the whole complex. -/
@[simp]
lemma cochainRowFiltration_zero : K.cochainRowFiltration 0 = ⊤ := by
  rw [cochainRowFiltration_eq_mk]
  change Subobject.mk (HomologicalComplex.extendMap (K.cochainTotalRowsGEι 0) embeddingUpNat) = ⊤
  simp only [cochainTotalRowsGEι_zero, HomologicalComplex.extendMap_id]
  exact Subobject.mk_eq_top_of_isIso _

/-- The decreasing row filtration is the whole complex for nonpositive filtration degrees. -/
lemma cochainRowFiltration_of_nonpos (q : ℤ) (hq : q ≤ 0) :
    K.cochainRowFiltration q = ⊤ := by
  rw [cochainRowFiltration_toNat, show q.toNat = 0 by omega, Nat.cast_zero,
    K.cochainRowFiltration_zero]

/-- `K.cochainRowFiltration q` vanishes in degrees `< q`. -/
lemma isZero_cochainRowFiltration_X_of_lt (q n : ℤ) (hn : n < q) :
    IsZero ((K.cochainRowFiltration q : CochainComplex C ℤ).X n) := by
  by_cases hn0 : n < 0
  · have hzero : IsZero (((K.total (ComplexShape.up ℕ)).extend embeddingUpNat).X n) :=
      (K.total (ComplexShape.up ℕ)).isZero_extend_X embeddingUpNat n
        (fun m hm ↦ by simp at hm; omega)
    exact hzero.of_mono ((K.cochainRowFiltration q).arrow.f n)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    have hm : m < q.toNat := by omega
    have e : (K.cochainRowFiltration q : CochainComplex C ℤ) ≅
        (K.cochainTotalRowsGE q.toNat).extend embeddingUpNat := by
      rw [cochainRowFiltration_eq_mk]
      exact Subobject.underlyingIso _
    exact ((K.isZero_cochainTotalRowsGE_X q.toNat m hm).of_iso
      ((K.cochainTotalRowsGE q.toNat).extendXIso embeddingUpNat (by simp))).of_iso
      ((HomologicalComplex.eval C (ComplexShape.up ℤ) m).mapIso e)

/-- `K.cochainRowFiltration q` has vanishing cohomology in degrees `< q`. -/
lemma isZero_cochainRowFiltration_homology_of_lt (q n : ℤ) (hn : n < q) :
    IsZero ((K.cochainRowFiltration q : CochainComplex C ℤ).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (K.isZero_cochainRowFiltration_X_of_lt q n hn)

/-- Identification of the `s`th stage `K.cochainRowFiltration s` with
`(K.cochainTotalRowsGE s).extend embeddingUpNat`. -/
def cochainRowFiltrationSubIso (s : ℕ) :
    (K.cochainRowFiltration (s : ℤ) : CochainComplex C ℤ) ≅
      (K.cochainTotalRowsGE s).extend embeddingUpNat :=
  (Subobject.isoOfEq _ _ (by rw [K.cochainRowFiltration_eq_mk]; simp)).trans
    (Subobject.underlyingIso (HomologicalComplex.extendMap (K.cochainTotalRowsGEι s)
      embeddingUpNat))

/-- Compatibility of `cochainRowFiltrationSubIso` with inclusions into `K.total`. -/
@[reassoc (attr := simp)]
lemma cochainRowFiltrationSubIso_hom_comp (s : ℕ) :
    (K.cochainRowFiltrationSubIso s).hom ≫
      HomologicalComplex.extendMap (K.cochainTotalRowsGEι s) embeddingUpNat =
      (K.cochainRowFiltration (s : ℤ)).arrow := by
  simp [cochainRowFiltrationSubIso]

/-- Each stage `s + 1` of the row filtration is contained in stage `s`. -/
lemma cochainRowFiltration_succ_le (s : ℕ) :
    K.cochainRowFiltration (s + 1) ≤ K.cochainRowFiltration s :=
  K.antitone_cochainRowFiltration (by lia)

private lemma cochainRowFiltration_ofLE_comp_subIso (s : ℕ) :
    Subobject.ofLE (K.cochainRowFiltration (s + 1)) (K.cochainRowFiltration s)
        (K.cochainRowFiltration_succ_le s) ≫
      (K.cochainRowFiltrationSubIso s).hom =
    ((Subobject.isoOfEq _ _ (by rw [← Nat.cast_succ])).trans
        (K.cochainRowFiltrationSubIso (s + 1))).hom ≫
      HomologicalComplex.extendMap (K.cochainTotalRowsGEMap s) embeddingUpNat := by
  rw [Iso.trans_hom, Category.assoc,
    ← cancel_mono (HomologicalComplex.extendMap (K.cochainTotalRowsGEι s) embeddingUpNat),
    Category.assoc, Category.assoc, Category.assoc, cochainRowFiltrationSubIso_hom_comp,
    Subobject.ofLE_arrow, ← HomologicalComplex.extendMap_comp,
    K.cochainTotalRowsGEMap_comp_cochainTotalRowsGEι, cochainRowFiltrationSubIso_hom_comp,
    Subobject.isoOfEq_hom, Subobject.ofLE_arrow]

/-- The `s`th graded piece `F^s / F^{s+1}` of `cochainRowFiltration` is row `s` placed in total
degrees. -/
def cochainRowFiltrationGradedIso (s : ℕ) :
    cokernel (Subobject.ofLE (K.cochainRowFiltration (s + 1)) (K.cochainRowFiltration s)
      (K.cochainRowFiltration_succ_le s)) ≅
      (K.cochainTotalRow s).extend embeddingUpNat :=
  cokernel.mapIso _
      (((K.cochainTotalRowShortComplex s).map (embeddingUpNat.extendFunctor C)).f)
      ((Subobject.isoOfEq _ _ (by rw [← Nat.cast_succ])).trans
        (K.cochainRowFiltrationSubIso (s + 1)))
      (K.cochainRowFiltrationSubIso s) (cochainRowFiltration_ofLE_comp_subIso K s) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso
      ((K.cochainTotalRowShortComplex_shortExact s).extend embeddingUpNat).gIsCokernel

/-- Under `cochainRowFiltrationGradedIso`, the cokernel projection identifies with
`cochainTotalRowπ`. -/
@[reassoc (attr := simp)]
lemma π_cochainRowFiltrationGradedIso_hom (s : ℕ) :
    cokernel.π (Subobject.ofLE (K.cochainRowFiltration (s + 1)) (K.cochainRowFiltration s)
        (K.cochainRowFiltration_succ_le s)) ≫
      (K.cochainRowFiltrationGradedIso s).hom =
    (K.cochainRowFiltrationSubIso s).hom ≫
      HomologicalComplex.extendMap (K.cochainTotalRowπ s) embeddingUpNat := by
  dsimp only [cochainRowFiltrationGradedIso]
  refine (congrArg _ (Iso.trans_hom _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (cokernel.π_desc _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  congr 1
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    ((K.cochainTotalRowShortComplex_shortExact s).extend embeddingUpNat).gIsCokernel
    WalkingParallelPair.one

/-! ### First page and first differential of the row-filtration spectral sequence -/

/-- Reversing filtration indices turns `cochainRowFiltration` into an increasing filtration. -/
lemma monotone_cochainRowFiltration_neg :
    Monotone fun t : ℤ ↦ K.cochainRowFiltration (-t) :=
  K.antitone_cochainRowFiltration.comp fun _ _ h ↦ neg_le_neg h

private def rowFiltrationBidegreeEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun pq := (2 * pq.1 + pq.2 + 1, -pq.1 - 1)
  invFun ab := (-ab.2 - 1, ab.1 + 2 * ab.2 + 1)
  left_inv pq := by ext <;> dsimp <;> lia
  right_inv ab := by ext <;> dsimp <;> lia

private lemma rowFiltrationBidegreeEquiv_rel_iff (r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j ↔
      (ComplexShape.up' (⟨r + 1, 1 - (r + 1)⟩ : ℤ × ℤ)).Rel
        (rowFiltrationBidegreeEquiv i) (rowFiltrationBidegreeEquiv j) := by
  obtain ⟨p, q⟩ := i
  obtain ⟨p', q'⟩ := j
  simp only [ComplexShape.up', rowFiltrationBidegreeEquiv, Equiv.coe_fn_mk, Prod.mk_add_mk,
    Prod.mk.injEq]
  lia

/-- The spectral sequence of the decreasing row filtration of a first-quadrant cochain bicomplex.
It starts on page `1`, with differentials `d_r : E_r^{s,k} ⟶ E_r^{s+r,k-r+1}` and first page
`E_1^{s,k} ≅ H^k(K^{•, s})`. -/
def cochainRowFiltrationSpectralSequence : CohomologicalSpectralSequence C 1 :=
  (CochainComplex.spectralSequence
    (CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
      K.monotone_cochainRowFiltration_neg)).reindex 1
    rowFiltrationBidegreeEquiv rowFiltrationBidegreeEquiv_rel_iff (by lia)

/-- Identification of `(p, q)` on page `r` (`1 ≤ r`) of `cochainRowFiltrationSpectralSequence`
with `(2p + q + 1, -p - 1)` on page `r + 1` of the underlying increasing-filtration spectral
sequence. -/
def cochainRowFiltrationSpectralSequencePageXIso (r r' : ℤ) (hr : 1 ≤ r) (hr' : r + 1 = r')
    (p q a b : ℤ) (ha : a = 2 * p + q + 1) (hb : b = -p - 1) :
    (K.cochainRowFiltrationSpectralSequence.page r hr).X (p, q) ≅
      ((CochainComplex.spectralSequence
        (CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
          K.monotone_cochainRowFiltration_neg)).page r' (by lia)).X (a, b) :=
  eqToIso (by subst hr' ha hb; rfl)

/-- Identification of `(p, q)` on page `1` of `cochainRowFiltrationSpectralSequence` with the
`(p + q)`th cohomology of the graded piece `F^p / F^{p+1}`. -/
def cochainRowFiltrationSpectralSequenceFirstPageXIsoCokernel (p q : ℤ) :
    (K.cochainRowFiltrationSpectralSequence.page 1).X (p, q) ≅
      (cokernel (Subobject.ofLE (K.cochainRowFiltration (p + 1)) (K.cochainRowFiltration p)
        (K.antitone_cochainRowFiltration (by lia)))).homology (p + q) :=
  K.cochainRowFiltrationSpectralSequencePageXIso 1 2 le_rfl rfl p q _ _ rfl rfl ≪≫
    CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (2 * p + q + 1, -p - 1)
      (-p - 1) (-p) rfl (by lia) (p + q) (by dsimp; lia) ≪≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (p + q)).mapIso
      (CochainComplex.cokernelFiltrationFunctorMapIso _ _ _ ≪≫
        Subobject.cokernelOfLEIsoOfEq
          (by simp only [CochainComplex.filtrationEInt_coe]; congr 1; lia)
          (by simp only [CochainComplex.filtrationEInt_coe]; congr 1; lia) _ _)

private def cochainRowCokernelIso (s : ℕ) :
    cokernel ((CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
      K.monotone_cochainRowFiltration_neg).map
      (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
        (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
        (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia)))) ≅
      (K.cochainTotalRow s).extend embeddingUpNat :=
  CochainComplex.cokernelFiltrationFunctorMapIso _ _ _ ≪≫
    cokernel.mapIso _ _
      (Subobject.isoOfEq _ _ (by simp [CochainComplex.filtrationEInt_coe]))
      (Subobject.isoOfEq _ _ (by simp [CochainComplex.filtrationEInt_coe]))
      (by simp only [Subobject.isoOfEq_hom, Subobject.ofLE_comp_ofLE]) ≪≫
    K.cochainRowFiltrationGradedIso s

private lemma π_cochainRowCokernelIso_hom (s : ℕ) :
    cokernel.π ((CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
        K.monotone_cochainRowFiltration_neg).map
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
          (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
          (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia)))) ≫
      (K.cochainRowCokernelIso s).hom =
    (CochainComplex.filtrationFunctorObjIso (fun t ↦ K.cochainRowFiltration (-t))
        K.monotone_cochainRowFiltration_neg (WithBotTop.coe (-(s : ℤ)))).hom ≫
      (Subobject.isoOfEq _ _ (by simp [CochainComplex.filtrationEInt_coe])).hom ≫
      (K.cochainRowFiltrationSubIso s).hom ≫
      HomologicalComplex.extendMap (K.cochainTotalRowπ s) embeddingUpNat := by
  dsimp only [cochainRowCokernelIso]
  rw [Iso.trans_hom, Iso.trans_hom, CochainComplex.π_cokernelFiltrationFunctorMapIso_hom_assoc,
    cokernel.mapIso_hom, cokernel.π_desc_assoc, Category.assoc, π_cochainRowFiltrationGradedIso_hom]

/-- The object at `(s, k)` on the first page of `cochainRowFiltrationSpectralSequence` is the
`(s + k)`th cohomology of row `s` placed in total degrees. -/
def cochainRowFiltrationSpectralSequenceFirstPageXIsoTotalRow (s : ℕ) (k : ℤ) :
    (K.cochainRowFiltrationSpectralSequence.page 1).X (s, k) ≅
      ((K.cochainTotalRow s).extend embeddingUpNat).homology (s + k) :=
  K.cochainRowFiltrationSpectralSequencePageXIso 1 2 le_rfl rfl s k _ _ rfl rfl ≪≫
    CochainComplex.spectralSequenceFirstPageXIsoCokernel _
      (2 * (s : ℤ) + k + 1, -(s : ℤ) - 1)
      (-((s + 1 : ℕ) : ℤ)) (-(s : ℤ)) (by dsimp; lia) (by dsimp; lia)
      ((s : ℤ) + k) (by dsimp; lia) ≪≫
    HomologicalComplex.homologyMapIso (K.cochainRowCokernelIso s) ((s : ℤ) + k)

/-- **The first page of the row-filtration spectral sequence**: at `(s, k)` (`s, k : ℕ`), it is
the degree-`k` cohomology of row `s` (`K.flip.X s`). -/
def cochainRowFiltrationSpectralSequenceFirstPageXIso (s k : ℕ) :
    (K.cochainRowFiltrationSpectralSequence.page 1).X (s, k) ≅ (K.flip.X s).homology k :=
  K.cochainRowFiltrationSpectralSequenceFirstPageXIsoTotalRow s k ≪≫
    (K.cochainTotalRow s).extendHomologyIso embeddingUpNat (j := k + s)
      (by simp [add_comm]) ≪≫
    K.cochainTotalRowHomologyIso s k

/-- The first page of `cochainRowFiltrationSpectralSequence` vanishes when the row index `p` is
negative. -/
lemma isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_fst (p q : ℤ)
    (hp : p < 0) :
    IsZero ((K.cochainRowFiltrationSpectralSequence.page 1).X (p, q)) := by
  refine IsZero.of_iso ?_ (K.cochainRowFiltrationSpectralSequenceFirstPageXIsoCokernel p q)
  have h0 : K.cochainRowFiltration (p + 1) = ⊤ := K.cochainRowFiltration_of_nonpos _ (by lia)
  have h1 : K.cochainRowFiltration p = ⊤ := K.cochainRowFiltration_of_nonpos _ (by lia)
  have hiz : IsZero (cokernel (Subobject.ofLE (K.cochainRowFiltration (p + 1))
      (K.cochainRowFiltration p) (K.antitone_cochainRowFiltration (by lia)))) := by
    refine IsZero.of_iso ?_ (Subobject.cokernelOfLEIsoOfEq h0 h1 _ le_rfl)
    rw [Subobject.ofLE_refl]
    exact isZero_cokernel_of_epi _
  exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (p + q)).map_isZero hiz

/-- The first page of `cochainRowFiltrationSpectralSequence` vanishes when the column index `q` is
negative. -/
lemma isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_snd (p q : ℤ)
    (hq : q < 0) :
    IsZero ((K.cochainRowFiltrationSpectralSequence.page 1).X (p, q)) := by
  by_cases hp : p < 0
  · exact K.isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_fst p q hp
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, p = s := ⟨p.toNat, by omega⟩
    refine IsZero.of_iso ?_ (K.cochainRowFiltrationSpectralSequenceFirstPageXIsoTotalRow s q)
    by_cases hsq : (s : ℤ) + q < 0
    · exact ((K.cochainTotalRow s).extend_exactAt embeddingUpNat _
        (fun n hn ↦ by simp at hn; omega)).isZero_homology
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (s : ℤ) + q = n := ⟨((s : ℤ) + q).toNat, by omega⟩
      exact (K.isZero_cochainTotalRow_homology s n (by omega)).of_iso
        ((K.cochainTotalRow s).extendHomologyIso embeddingUpNat (by simp [hn]))

private lemma cochainTotalRowShortComplex_δ_comp_cochainTotalRowπ
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (s k : ℕ) :
    (K.cochainTotalRowHomologyIso s k).inv ≫
        (K.cochainTotalRowShortComplex_shortExact s).δ (k + s) (k + s + 1) rfl ≫
        HomologicalComplex.homologyMap (K.cochainTotalRowπ (s + 1)) (k + s + 1) ≫
        (K.cochainTotalRowHomologyIso (s + 1) k).hom =
      ((-1 : ℤˣ) ^ k) • HomologicalComplex.homologyMap (K.flip.d s (s + 1)) k := by
  induction s generalizing K with
  | zero =>
    let R₀ := K.cochainTotalRow 0
    let R₁ := K.cochainRowsSucc.cochainTotalRow 0
    let d₀₁ : R₀ ⟶ R₁ := { f p := (K.X p).d 0 1, comm' := (K.flip.d 0 1).comm' }
    change 𝟙 (R₀.homology k) ≫
        (K.cochainRowZeroShortComplex_shortExact).δ k (k + 1)
          (ComplexShape.up_mk k (k + 1) rfl) ≫
        HomologicalComplex.homologyMap (K.cochainTotalRowπ 1) (k + 1) ≫
        ((R₁.extendHomologyIso (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 k)).hom ≫
          𝟙 (R₁.homology k)) =
      ((-1 : ℤˣ) ^ k) • HomologicalComplex.homologyMap d₀₁ k
    rw [Category.id_comp, Category.comp_id, ← cancel_epi (R₀.homologyπ k)]
    let x₃ : R₀.cycles k ⟶ R₀.X k := R₀.iCycles k
    have hx₃ : x₃ ≫ R₀.d k (k + 1) = 0 := R₀.iCycles_d k (k + 1)
    let x₂ : R₀.cycles k ⟶ (K.total (ComplexShape.up ℕ)).X k :=
      x₃ ≫ K.ιTotal (ComplexShape.up ℕ) k 0 k (add_zero k)
    have hx₂ : x₂ ≫ (K.cochainRowZeroShortComplex).g.f k = x₃ := by
      dsimp only [x₂, x₃, cochainRowZeroShortComplex]
      rw [Category.assoc, ιTotal_cochainRowZeroπ_f_zero]
      exact Category.comp_id x₃
    let x₁ : R₀.cycles k ⟶
        ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extend (embeddingUpNatAdd 1)).X (k + 1) :=
      ((-1 : ℤˣ) ^ k) • (x₃ ≫ (K.X k).d 0 1 ≫
        K.cochainRowsSucc.ιTotal (ComplexShape.up ℕ) k 0 k (add_zero k) ≫
        ((K.cochainRowsSucc.total (ComplexShape.up ℕ)).extendXIso (embeddingUpNatAdd 1)
          (embeddingUpNatAdd_f 1 k)).inv)
    have hx₁ : x₁ ≫ K.cochainRowsSuccι.f (k + 1) =
        x₂ ≫ (K.total (ComplexShape.up ℕ)).d k (k + 1) := by
      have h1 : x₃ ≫ (K.d k (k + 1)).f 0 = 0 := hx₃
      dsimp only [x₁, x₂]
      rw [Linear.units_smul_comp, Category.assoc, Category.assoc, Category.assoc,
        ιTotal_extendXIso_inv_cochainRowsSuccι_f]
      rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
        HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Preadditive.comp_add,
        HomologicalComplex₂.d₁_eq K _ (ComplexShape.up_mk k (k + 1) rfl) 0 (k + 1) (by simp),
        HomologicalComplex₂.d₂_eq K _ k (ComplexShape.up_mk 0 1 rfl) (k + 1) (by simp),
        Linear.comp_units_smul, Linear.comp_units_smul, reassoc_of% h1, zero_comp, smul_zero]
      simp only [Nat.reduceAdd, zero_add]
      rfl
    have hδ := (K.cochainRowZeroShortComplex_shortExact).δ_eq k (k + 1)
      (ComplexShape.up_mk k (k + 1) rfl) x₃ hx₃ x₂ hx₂ x₁ hx₁ (k + 2) (by simp)
    have hlift : R₀.liftCycles x₃ (k + 1) (by simp) hx₃ = 𝟙 (R₀.cycles k) := by
      rw [← cancel_mono (R₀.iCycles k), HomologicalComplex.liftCycles_i, Category.id_comp]
    rw [hlift, Category.id_comp] at hδ
    rw [← Category.assoc, ← Category.assoc, hδ, Category.assoc, Category.assoc,
      HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
      HomologicalComplex.homologyπ_extendHomologyIso_hom, Linear.comp_units_smul,
      HomologicalComplex.homologyπ_naturality, ← Linear.units_smul_comp, ← Category.assoc]
    refine congrArg (· ≫ R₁.homologyπ k) ?_
    rw [← cancel_mono (R₁.iCycles k), Category.assoc,
      HomologicalComplex.extendCyclesIso_hom_iCycles,
      HomologicalComplex.liftCycles_i_assoc,
      Linear.units_smul_comp ((-1 : ℤˣ) ^ k) (HomologicalComplex.cyclesMap d₀₁ k),
      HomologicalComplex.cyclesMap_i]
    dsimp only [x₁, cochainTotalRowπ]
    rw [Linear.units_smul_comp, Category.assoc, Category.assoc, Category.assoc,
      Linear.units_smul_comp, Category.assoc,
      HomologicalComplex.extendMap_f _ (embeddingUpNatAdd 1) (embeddingUpNatAdd_f 1 k)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      ιTotal_cochainRowZeroπ_f_zero]
    erw [Category.comp_id]
  | succ s ih =>
    have hext := CategoryTheory.ShortComplex.ShortExact.extend_δ_comp_extendHomologyIso_hom
      (K.cochainRowsSucc.cochainTotalRowShortComplex_shortExact s) (embeddingUpNatAdd 1)
      (ComplexShape.up_mk (k + s) (k + s + 1) rfl)
      (embeddingUpNatAdd_f 1 (k + s)) (embeddingUpNatAdd_f 1 (k + s + 1)) rfl
    have hδ : ((K.cochainRowsSucc.cochainTotalRow s).extendHomologyIso (embeddingUpNatAdd 1)
          (embeddingUpNatAdd_f 1 (k + s))).inv ≫
        (K.cochainTotalRowShortComplex_shortExact (s + 1)).δ (k + (s + 1)) (k + (s + 1) + 1) rfl =
      (K.cochainRowsSucc.cochainTotalRowShortComplex_shortExact s).δ (k + s) (k + s + 1) rfl ≫
        ((K.cochainRowsSucc.cochainTotalRowsGE (s + 1)).extendHomologyIso (embeddingUpNatAdd 1)
          (embeddingUpNatAdd_f 1 (k + s + 1))).inv :=
      (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 hext).trans (Category.assoc _ _ _))
    change ((K.cochainRowsSucc.cochainTotalRowHomologyIso s k).inv ≫
          ((K.cochainRowsSucc.cochainTotalRow s).extendHomologyIso (embeddingUpNatAdd 1)
            (embeddingUpNatAdd_f 1 (k + s))).inv) ≫
        (K.cochainTotalRowShortComplex_shortExact (s + 1)).δ (k + (s + 1)) (k + (s + 1) + 1) rfl ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap (K.cochainRowsSucc.cochainTotalRowπ (s + 1))
            (embeddingUpNatAdd 1)) (k + (s + 1) + 1) ≫
        (((K.cochainRowsSucc.cochainTotalRow (s + 1)).extendHomologyIso (embeddingUpNatAdd 1)
            (embeddingUpNatAdd_f 1 (k + (s + 1)))).hom ≫
          (K.cochainRowsSucc.cochainTotalRowHomologyIso (s + 1) k).hom) =
      ((-1 : ℤˣ) ^ k) • HomologicalComplex.homologyMap (K.cochainRowsSucc.flip.d s (s + 1)) k
    rw [Category.assoc, reassoc_of% hδ,
      HomologicalComplex.extendHomologyIso_hom_naturality_assoc, Iso.inv_hom_id_assoc]
    exact ih K.cochainRowsSucc

private def cochainRowStageIso (s : ℕ) :
    (CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
      K.monotone_cochainRowFiltration_neg).obj (WithBotTop.coe (-(s : ℤ))) ≅
      (K.cochainTotalRowsGE s).extend embeddingUpNat :=
  CochainComplex.filtrationFunctorObjIso _ _ _ ≪≫
    Subobject.isoOfEq _ _ (by simp [CochainComplex.filtrationEInt_coe]) ≪≫
    K.cochainRowFiltrationSubIso s

private lemma π_cochainRowCokernelIso_hom' (s : ℕ) :
    cokernel.π ((CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
        K.monotone_cochainRowFiltration_neg).map
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
          (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
          (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia)))) ≫
      (K.cochainRowCokernelIso s).hom =
    (K.cochainRowStageIso s).hom ≫
      HomologicalComplex.extendMap (K.cochainTotalRowπ s) embeddingUpNat := by
  dsimp only [cochainRowStageIso, Iso.trans_hom]
  rw [Category.assoc, Category.assoc]
  exact K.π_cochainRowCokernelIso_hom s

private lemma cochainRowStageIso_inv_comp_map (s : ℕ) :
    (K.cochainRowStageIso (s + 1)).inv ≫
      (CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
        K.monotone_cochainRowFiltration_neg).map
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
          (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
          (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia))) =
    HomologicalComplex.extendMap (K.cochainTotalRowsGEMap s) embeddingUpNat ≫
      (K.cochainRowStageIso s).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  dsimp only [cochainRowStageIso, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, CochainComplex.filtrationFunctor_map_comp_objIso_hom]
  rw [← cancel_mono (HomologicalComplex.extendMap (K.cochainTotalRowsGEι s) embeddingUpNat)]
  simp only [Category.assoc, cochainRowFiltrationSubIso_hom_comp, Subobject.isoOfEq_hom,
    Subobject.ofLE_arrow, ← HomologicalComplex.extendMap_comp,
    K.cochainTotalRowsGEMap_comp_cochainTotalRowsGEι]

private def cochainRowShortComplexToSnakeInputL₃ (s : ℕ) :
    (K.cochainTotalRowShortComplex s).map (embeddingUpNat.extendFunctor C) ⟶
      (kernelCokernelCompSequence.snakeInput
        ((CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
          K.monotone_cochainRowFiltration_neg).map
          (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
            (show (-(((s + 1) + 1 : ℕ) : ℤ)) = -((s + 1 : ℕ) : ℤ) - 1 by lia)
            (show (-((s + 1 : ℕ) : ℤ)) = (-((s + 1 : ℕ) : ℤ) - 1) + 1 by lia))))
        ((CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
          K.monotone_cochainRowFiltration_neg).map
          (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
            (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
            (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia))))).L₃ :=
  let F := CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
    K.monotone_cochainRowFiltration_neg
  let a := F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
    (show (-(((s + 1) + 1 : ℕ) : ℤ)) = -((s + 1 : ℕ) : ℤ) - 1 by lia)
    (show (-((s + 1 : ℕ) : ℤ)) = (-((s + 1 : ℕ) : ℤ) - 1) + 1 by lia)))
  let b := F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
    (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
    (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia)))
  { τ₁ := HomologicalComplex.extendMap (K.cochainTotalRowπ (s + 1)) embeddingUpNat ≫
      (K.cochainRowCokernelIso (s + 1)).inv
    τ₂ := (K.cochainRowStageIso s).inv ≫ cokernel.π (a ≫ b)
    τ₃ := (K.cochainRowCokernelIso s).inv
    comm₁₂ := by
      have h1 : HomologicalComplex.extendMap (K.cochainTotalRowπ (s + 1)) embeddingUpNat ≫
          (K.cochainRowCokernelIso (s + 1)).inv =
          (K.cochainRowStageIso (s + 1)).inv ≫ cokernel.π a := by
        rw [Iso.comp_inv_eq, Category.assoc, K.π_cochainRowCokernelIso_hom' (s + 1),
          Iso.inv_hom_id_assoc]
      have hLf : cokernel.π a ≫ (kernelCokernelCompSequence.snakeInput a b).L₃.f =
          b ≫ cokernel.π (a ≫ b) :=
        cokernel.π_desc a _ _
      exact (congrArg (· ≫ (kernelCokernelCompSequence.snakeInput a b).L₃.f) h1).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLf).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (K.cochainRowStageIso_inv_comp_map s)).trans
              (Category.assoc _ _ _)))))
    comm₂₃ := by
      have h2 : (K.cochainRowStageIso s).inv ≫ cokernel.π b =
          HomologicalComplex.extendMap (K.cochainTotalRowπ s) embeddingUpNat ≫
          (K.cochainRowCokernelIso s).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact K.π_cochainRowCokernelIso_hom' s
      have hLg : cokernel.π (a ≫ b) ≫ (kernelCokernelCompSequence.snakeInput a b).L₃.g =
          cokernel.π b :=
        (cokernel.π_desc (a ≫ b) (𝟙 _ ≫ cokernel.π b) _).trans (Category.id_comp _)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLg).trans h2) }

omit [Abelian C] in
private lemma eq_hom_comp_comp_inv {X₁ X₂ Y₁ Y₂ Z : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    {f₁ : X₁ ⟶ Z} {f₂ : Z ⟶ X₂} {g : Y₁ ⟶ Y₂}
    (h : e₁.inv ≫ f₁ ≫ f₂ ≫ e₂.hom = g) :
    f₁ ≫ f₂ = e₁.hom ≫ g ≫ e₂.inv := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa only [Category.assoc] using h

private lemma snakeInput_L₃_cochainRow_δ (s k : ℕ) :
    (TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact
      ((CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
        K.monotone_cochainRowFiltration_neg).map
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
          (show (-(((s + 1) + 1 : ℕ) : ℤ)) = -((s + 1 : ℕ) : ℤ) - 1 by lia)
          (show (-((s + 1 : ℕ) : ℤ)) = (-((s + 1 : ℕ) : ℤ) - 1) + 1 by lia))))
      ((CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
        K.monotone_cochainRowFiltration_neg).map
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
          (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
          (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia))))).δ
        ((s : ℤ) + k) (((s + 1 : ℕ) : ℤ) + k) (by simp; lia) =
      HomologicalComplex.homologyMap (K.cochainRowCokernelIso s).hom ((s : ℤ) + k) ≫
        ((K.cochainTotalRow s).extendHomologyIso embeddingUpNat
          (j := k + s) (by simp [add_comm])).hom ≫
        (K.cochainTotalRowHomologyIso s k).hom ≫
        (((-1 : ℤˣ) ^ k) • HomologicalComplex.homologyMap (K.flip.d s (s + 1)) k) ≫
        (K.cochainTotalRowHomologyIso (s + 1) k).inv ≫
        ((K.cochainTotalRow (s + 1)).extendHomologyIso embeddingUpNat
          (j := k + (s + 1)) (by simp [add_comm])).inv ≫
        HomologicalComplex.homologyMap (K.cochainRowCokernelIso (s + 1)).inv
          (((s + 1 : ℕ) : ℤ) + k) := by
  let F := CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
    K.monotone_cochainRowFiltration_neg
  let f₀ : WithBotTop.coe (-(((s + 1) + 1 : ℕ) : ℤ)) ⟶ WithBotTop.coe (-((s + 1 : ℕ) : ℤ)) :=
    homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
      (show (-(((s + 1) + 1 : ℕ) : ℤ)) = -((s + 1 : ℕ) : ℤ) - 1 by lia)
      (show (-((s + 1 : ℕ) : ℤ)) = (-((s + 1 : ℕ) : ℤ) - 1) + 1 by lia))
  let g₀ : WithBotTop.coe (-((s + 1 : ℕ) : ℤ)) ⟶ WithBotTop.coe (-(s : ℤ)) :=
    homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
      (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
      (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia))
  let n₀ : ℤ := (s : ℤ) + k
  let n₁ : ℤ := ((s + 1 : ℕ) : ℤ) + k
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (K.cochainRowShortComplexToSnakeInputL₃ s)
    ((K.cochainTotalRowShortComplex_shortExact s).extend embeddingUpNat)
    (TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact (F.map f₀) (F.map g₀))
    n₀ n₁ (by simp [n₀, n₁]; lia)
  have hext := CategoryTheory.ShortComplex.ShortExact.extend_δ_comp_extendHomologyIso_hom
    (K.cochainTotalRowShortComplex_shortExact s) embeddingUpNat
    (ComplexShape.up_mk (k + s) (k + (s + 1)) rfl)
    (show embeddingUpNat.f (k + s) = n₀ by simp [n₀, add_comm])
    (show embeddingUpNat.f (k + (s + 1)) = n₁ by simp [n₁, add_comm]) (by simp [n₀, n₁]; lia)
  have hrow := eq_hom_comp_comp_inv
    (K.cochainTotalRowHomologyIso s k) (K.cochainTotalRowHomologyIso (s + 1) k)
    (K.cochainTotalRowShortComplex_δ_comp_cochainTotalRowπ s k)
  refine (Iso.inv_comp_eq (HomologicalComplex.homologyMapIso (K.cochainRowCokernelIso s) n₀)).1 ?_
  change HomologicalComplex.homologyMap (K.cochainRowShortComplexToSnakeInputL₃ s).τ₃ n₀ ≫ _ = _
  rw [← hnat]
  have hτ₁ : HomologicalComplex.homologyMap (K.cochainRowShortComplexToSnakeInputL₃ s).τ₁ n₁ =
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap (K.cochainTotalRowπ (s + 1)) embeddingUpNat) n₁ ≫
        HomologicalComplex.homologyMap (K.cochainRowCokernelIso (s + 1)).inv n₁ :=
    HomologicalComplex.homologyMap_comp _ _ n₁
  rw [hτ₁]
  simp only [← Category.assoc]
  refine (Category.assoc _ _ _).symm.trans (congrArg
    (fun x : ((K.cochainTotalRow s).extend embeddingUpNat).homology n₀ ⟶
        ((K.cochainTotalRow (s + 1)).extend embeddingUpNat).homology n₁ ↦
      x ≫ HomologicalComplex.homologyMap (K.cochainRowCokernelIso (s + 1)).inv n₁) ?_)
  refine (Iso.eq_comp_inv ((K.cochainTotalRow (s + 1)).extendHomologyIso embeddingUpNat
    (j := k + (s + 1)) (j' := n₁) (by simp [n₁]; omega))).2 ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (HomologicalComplex.extendHomologyIso_hom_naturality
    (K.cochainTotalRowπ (s + 1)) embeddingUpNat (j := k + (s + 1)) (j' := n₁)
    (by simp [n₁]; omega))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hext).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hrow).trans ?_)
  simp only [Category.assoc]
  rfl

omit [Abelian C] in
private lemma iso_trans₅_hom {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃) (e₃ : X₃ ≅ X₄) (e₄ : X₄ ≅ X₅) (e₅ : X₅ ≅ X₆) :
    (((e₁ ≪≫ e₂) ≪≫ e₃) ≪≫ e₄ ≪≫ e₅).hom =
      e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ e₄.hom ≫ e₅.hom := by
  simp only [Iso.trans_hom, Category.assoc]

omit [Abelian C] in
private lemma iso_trans₅_inv {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃) (e₃ : X₃ ≅ X₄) (e₄ : X₄ ≅ X₅) (e₅ : X₅ ≅ X₆) :
    (((e₁ ≪≫ e₂) ≪≫ e₃) ≪≫ e₄ ≪≫ e₅).inv =
      e₅.inv ≫ e₄.inv ≫ e₃.inv ≫ e₂.inv ≫ e₁.inv := by
  simp only [Iso.trans_inv, Category.assoc]

omit [Abelian C] in
private lemma assoc₅ {X₁ X₂ X₃ X₄ X₅ X₆ Y : C}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅) (f₅ : X₅ ⟶ X₆)
    (g : X₆ ⟶ Y) :
    (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ g = f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ g := by
  simp only [Category.assoc]

/-- **The `d_1` differential of `cochainRowFiltrationSpectralSequence`**: under
`cochainRowFiltrationSpectralSequenceFirstPageXIso`, `d_1 : E_1^{s,k} ⟶ E_1^{s+1,k}` equals
`((-1) ^ k) • H^k(d_v : K^{•,s} ⟶ K^{•,s+1})`. -/
theorem cochainRowFiltrationSpectralSequence_page_one_d (s k : ℕ) :
    ((K.cochainRowFiltrationSpectralSequence.page 1).d (s, k) (s + 1, k)) =
      (K.cochainRowFiltrationSpectralSequenceFirstPageXIso s k).hom ≫
        (((-1 : ℤˣ) ^ k) • HomologicalComplex.homologyMap (K.flip.d s (s + 1)) k) ≫
        (K.cochainRowFiltrationSpectralSequenceFirstPageXIso (s + 1) k).inv := by
  let F := CochainComplex.filtrationFunctor (fun t ↦ K.cochainRowFiltration (-t))
    K.monotone_cochainRowFiltration_neg
  let pq₀ : ℤ × ℤ := (2 * (s : ℤ) + (k : ℤ) + 1, -(s : ℤ) - 1)
  let pq₁ : ℤ × ℤ := (2 * ((s + 1 : ℕ) : ℤ) + (k : ℤ) + 1, -((s + 1 : ℕ) : ℤ) - 1)
  let f₀ : WithBotTop.coe (-(((s + 1) + 1 : ℕ) : ℤ)) ⟶ WithBotTop.coe (-((s + 1 : ℕ) : ℤ)) :=
    homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
      (show (-(((s + 1) + 1 : ℕ) : ℤ)) = -((s + 1 : ℕ) : ℤ) - 1 by lia)
      (show (-((s + 1 : ℕ) : ℤ)) = (-((s + 1 : ℕ) : ℤ) - 1) + 1 by lia))
  let g₀ : WithBotTop.coe (-((s + 1 : ℕ) : ℤ)) ⟶ WithBotTop.coe (-(s : ℤ)) :=
    homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
      (show (-((s + 1 : ℕ) : ℤ)) = -(s : ℤ) - 1 by lia)
      (show (-(s : ℤ)) = (-(s : ℤ) - 1) + 1 by lia))
  let n₀ : ℤ := (s : ℤ) + k
  let n₁ : ℤ := ((s + 1 : ℕ) : ℤ) + k
  change ((CochainComplex.spectralSequence F).page 2).d pq₀ pq₁ = _
  have key := ((Iso.eq_comp_inv _).2
    (CochainComplex.spectralObject_δ_comp_spectralObjectHIsoCokernel_hom F f₀ g₀ n₀ n₁
      (by lia))).trans (Category.assoc _ _ _)
  rw [Abelian.SpectralObject.spectralSequence_first_page_d_eq (CochainComplex.spectralObject F)
    Abelian.SpectralObject.coreE₂Cohomological pq₀ pq₁ (by simp [ComplexShape.up', pq₀, pq₁]; lia)
    (WithBotTop.coe (-(((s + 1) + 1 : ℕ) : ℤ))) (WithBotTop.coe (-((s + 1 : ℕ) : ℤ)))
    (WithBotTop.coe (-(s : ℤ)))
    (by simp [pq₁]; lia) (by simp [pq₀]; lia) (by simp [pq₀])
    n₀ n₁ (by simp [pq₀, n₀]; lia) (by lia), key, K.snakeInput_L₃_cochainRow_δ s k]
  have hp₀ : K.cochainRowFiltrationSpectralSequenceFirstPageXIsoTotalRow s k =
      CochainComplex.spectralSequenceFirstPageXIsoCokernel F pq₀
        (-((s + 1 : ℕ) : ℤ)) (-(s : ℤ)) (by dsimp [pq₀]; lia) (by dsimp [pq₀]; lia)
        n₀ (by dsimp [pq₀, n₀]; lia) ≪≫
        HomologicalComplex.homologyMapIso (K.cochainRowCokernelIso s) n₀ :=
    Iso.refl_trans _
  have hp₁ : K.cochainRowFiltrationSpectralSequenceFirstPageXIsoTotalRow (s + 1) k =
      CochainComplex.spectralSequenceFirstPageXIsoCokernel F pq₁
        (-(((s + 1) + 1 : ℕ) : ℤ)) (-((s + 1 : ℕ) : ℤ))
        (by dsimp [pq₁]; lia) (by dsimp [pq₁]; lia)
        n₁ (by dsimp [pq₁, n₁]; lia) ≪≫
        HomologicalComplex.homologyMapIso (K.cochainRowCokernelIso (s + 1)) n₁ :=
    Iso.refl_trans _
  have hiso₀ : (K.cochainRowFiltrationSpectralSequenceFirstPageXIso s k).hom =
      ((CochainComplex.spectralObject F).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological pq₀
        (WithBotTop.coe (-((s + 1 : ℕ) : ℤ))) (WithBotTop.coe (-(s : ℤ)))
        (by simp [pq₀]; lia) (by simp [pq₀]) n₀ (by simp [pq₀, n₀]; lia)).hom ≫
      (CochainComplex.spectralObjectHIsoCokernel F g₀ n₀).hom ≫
      HomologicalComplex.homologyMap (K.cochainRowCokernelIso s).hom n₀ ≫
      ((K.cochainTotalRow s).extendHomologyIso embeddingUpNat
        (j := k + s) (by simp [n₀, add_comm])).hom ≫
      (K.cochainTotalRowHomologyIso s k).hom := by
    dsimp only [cochainRowFiltrationSpectralSequenceFirstPageXIso]
    rw [hp₀, CochainComplex.spectralSequenceFirstPageXIsoCokernel_eq]
    exact iso_trans₅_hom _ _ _ _ _
  have hiso₁ : (K.cochainRowFiltrationSpectralSequenceFirstPageXIso (s + 1) k).inv =
      (K.cochainTotalRowHomologyIso (s + 1) k).inv ≫
      ((K.cochainTotalRow (s + 1)).extendHomologyIso embeddingUpNat
        (j := k + (s + 1)) (by simp [n₁, add_comm])).inv ≫
      HomologicalComplex.homologyMap (K.cochainRowCokernelIso (s + 1)).inv n₁ ≫
      (CochainComplex.spectralObjectHIsoCokernel F f₀ n₁).inv ≫
      ((CochainComplex.spectralObject F).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological pq₁
        (WithBotTop.coe (-(((s + 1) + 1 : ℕ) : ℤ))) (WithBotTop.coe (-((s + 1 : ℕ) : ℤ)))
        (by simp [pq₁]; lia) (by simp [pq₁]) n₁ (by simp [pq₁, n₁]; lia)).inv := by
    dsimp only [cochainRowFiltrationSpectralSequenceFirstPageXIso]
    rw [hp₁, CochainComplex.spectralSequenceFirstPageXIsoCokernel_eq]
    exact iso_trans₅_inv _ _ _ _ _
  rw [hiso₀, hiso₁]
  simp only [Category.assoc]
  exact (assoc₅ _ _ _ _ _ _).symm

end Abelian

end HomologicalComplex₂
