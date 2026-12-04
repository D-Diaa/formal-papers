/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.SpectralSequence.CochainBicomplex
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
public import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.QuotientRing

/-!
# Second Page, Convergence, and Column Symmetry of Cochain Bicomplexes

This file completes the spectral sequence theory of first-quadrant cochain bicomplexes
`K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)` in an abelian category `C`,
under standard Lean axioms.

Building on the row-filtration spectral sequence `cochainRowFiltrationSpectralSequence` and its
first-page differential formula from `CochainBicomplex`, we identify the `E₂`-page with iterated
cohomology `H_v^s(H_h^k(K))` via a sign-twisting isomorphism, establish unconditional strong
convergence in every total degree `t : ℕ` with an explicit finite decreasing filtration on
`(K.total (ComplexShape.up ℕ)).homology t`, prove Serre-class transfer and single-row degeneration,
derive the symmetric column-filtration spectral sequence via `K.flip`, and exhibit a concrete
`ModuleCat ℤ` bicomplex with nontrivial `d₁` cancellation and 2-torsion survival.

## Main declarations

* `HomologicalComplex₂.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_fst`,
  `HomologicalComplex₂.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_snd`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequenceSecondPageXIso`: off-quadrant vanishing
  and iterated-cohomology identification of the `E₂`-page of `cochainRowFiltrationSpectralSequence`.
* `HomologicalComplex₂.cochainRowFiltrationAbutmentIso`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequencePageXIsoEInfty`,
  `HomologicalComplex₂.cochainRowFiltrationTotalHomologyFiltration`,
  `HomologicalComplex₂.antitone_cochainRowFiltrationTotalHomologyFiltration`,
  `HomologicalComplex₂.cochainRowFiltrationTotalHomologyFiltration_zero`,
  `HomologicalComplex₂.cochainRowFiltrationTotalHomologyFiltration_succ_self`,
  `HomologicalComplex₂.cochainRowFiltrationSpectralSequencePageXIsoGraded`: strong convergence and
  finite decreasing filtration `0 = φ^{t+1} ≤ ⋯ ≤ φ^0 = H^t(Tot K)` with graded quotients
  `E_∞^{i,j}`.
* `HomologicalComplex₂.prop_total_homology_of_rowFiltration_page_two`,
  `HomologicalComplex₂.cochainRowFiltrationSingleRowTotalHomologyIso`: Serre-class transfer from
  `E₂` to `H^t(Tot K)` and collapse isomorphism when `E₂` is concentrated in a single row `j₀`.
* `HomologicalComplex₂.cochainColumnFiltrationSpectralSequence`,
  `HomologicalComplex₂.cochainColumnFiltrationSpectralSequenceFirstPageXIso`,
  `HomologicalComplex₂.cochainColumnFiltrationSpectralSequence_page_one_d`,
  `HomologicalComplex₂.cochainColumnFiltrationSpectralSequenceSecondPageXIso`,
  `HomologicalComplex₂.cochainColumnFiltrationTotalHomologyFiltration`,
  `HomologicalComplex₂.cochainColumnFiltrationSpectralSequencePageXIsoGraded`,
  `HomologicalComplex₂.prop_total_homology_of_columnFiltration_page_two`,
  `HomologicalComplex₂.cochainColumnFiltrationSingleColumnTotalHomologyIso`: symmetric
  column-filtration spectral sequence, finite filtration on `H^t(Tot K)`, Serre-class transfer, and
  single-column collapse.
* `HomologicalComplex₂.mulTwoShiftedColumnBicomplex`,
  `HomologicalComplex₂.not_isZero_mulTwoShiftedColumnBicomplex_page_one_zero_one`,
  `HomologicalComplex₂.isZero_mulTwoShiftedColumnBicomplex_page_two_zero_one`,
  `HomologicalComplex₂.not_isZero_mulTwoShiftedColumnBicomplex_page_two_one_one`,
  `HomologicalComplex₂.isZero_mulTwoShiftedColumnBicomplex_total_homology_zero`,
  `HomologicalComplex₂.isZero_mulTwoShiftedColumnBicomplex_total_homology_one`,
  `HomologicalComplex₂.not_isZero_mulTwoShiftedColumnBicomplex_total_homology_two`: concrete
  `ModuleCat ℤ` bicomplex witnessing nontrivial `d₁` cancellation and 2-torsion total cohomology.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape
open scoped HomologicalComplex₂.CochainBicomplex

namespace HomologicalComplex₂

section Abelian

variable {C : Type*} [Category* C] [Abelian C]
variable (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))

/-! ### 1. Second page of the row-filtration spectral sequence -/

/-- The second page of `cochainRowFiltrationSpectralSequence` vanishes when the first index `p` is
negative. -/
lemma isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_fst (p q : ℤ)
    (hp : p < 0) :
    IsZero ((K.cochainRowFiltrationSpectralSequence.page 2).X (p, q)) :=
  K.cochainRowFiltrationSpectralSequence.isZero_page_X_of_le le_rfl
    (K.isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_fst p q hp) 2 (by lia)

/-- The second page of `cochainRowFiltrationSpectralSequence` vanishes when the second index `q` is
negative. -/
lemma isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_snd (p q : ℤ)
    (hq : q < 0) :
    IsZero ((K.cochainRowFiltrationSpectralSequence.page 2).X (p, q)) :=
  K.cochainRowFiltrationSpectralSequence.isZero_page_X_of_le le_rfl
    (K.isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_snd p q hq) 2 (by lia)

private def rowSliceEmbedding (k : ℤ) :
    ComplexShape.Embedding (ComplexShape.up ℤ) (ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)) where
  f p := (p, k)
  injective_f _ _ h := by injection h
  rel h := by simpa [ComplexShape.up'] using h

private instance instIsRelIffRowSliceEmbedding (k : ℤ) : (rowSliceEmbedding k).IsRelIff where
  rel' _ _ h := by simpa [rowSliceEmbedding, ComplexShape.up'] using h

private def signedCompIso {X₁ X₂ X₃ : C}
    (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃) (u : ℤˣ) : X₁ ≅ X₃ where
  hom := u • (e₁.hom ≫ e₂.hom)
  inv := u • (e₂.inv ≫ e₁.inv)
  hom_inv_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
      one_smul, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
      one_smul, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

private lemma signedCompIso_comm {A₁ B₁ D₁ E₁ A₂ B₂ D₂ E₂ : C}
    (r₁ : A₁ ≅ B₁) (f₁ : B₁ ≅ D₁) (x₁ : D₁ ≅ E₁)
    (r₂ : A₂ ≅ B₂) (f₂ : B₂ ≅ D₂) (x₂ : D₂ ≅ E₂)
    (u₁ u₂ v : ℤˣ) {dA : A₁ ⟶ A₂} {dB : B₁ ⟶ B₂} {dD : D₁ ⟶ D₂} {dE : E₁ ⟶ E₂}
    (hdA : dA = r₁.hom ≫ dB ≫ r₂.inv)
    (hdB : dB = f₁.hom ≫ (v • dD) ≫ f₂.inv)
    (hdE : dE = x₁.inv ≫ dD ≫ x₂.hom)
    (hu : u₁ = u₂ * v) :
    (signedCompIso r₁ (f₁ ≪≫ x₁) u₁).hom ≫ dE =
      dA ≫ (signedCompIso r₂ (f₂ ≪≫ x₂) u₂).hom := by
  subst hdA hdB hdE hu
  dsimp only [signedCompIso]
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]

private def rowFirstPageExtendXIso (k s : ℕ) :
    (K.flip.X s).homology k ≅
      ((((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K.flip).extend embeddingUpNat).X (Int.ofNat s) where
  hom := ((((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj K.flip).extendXIso embeddingUpNat
    (i := s) (i' := Int.ofNat s) (by simp [Int.ofNat_eq_natCast])).inv
  inv := ((((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj K.flip).extendXIso embeddingUpNat
    (i := s) (i' := Int.ofNat s) (by simp [Int.ofNat_eq_natCast])).hom
  hom_inv_id := Iso.inv_hom_id _
  inv_hom_id := Iso.hom_inv_id _

private def rowFirstPageSliceXIso (k : ℕ) : (p : ℤ) →
    ((K.cochainRowFiltrationSpectralSequence.page 1).restriction (rowSliceEmbedding k)).X p ≅
      ((((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K.flip).extend embeddingUpNat).X p
  | Int.ofNat s =>
    signedCompIso
      ((K.cochainRowFiltrationSpectralSequence.page 1).restrictionXIso
        (rowSliceEmbedding k) (i := Int.ofNat s) (i' := ((s : ℤ), (k : ℤ))) rfl)
      (K.cochainRowFiltrationSpectralSequenceFirstPageXIso s k ≪≫ K.rowFirstPageExtendXIso k s)
      ((-1 : ℤˣ) ^ (s * k))
  | Int.negSucc n =>
    IsZero.iso
      (IsZero.of_iso
        (K.isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_fst
          (Int.negSucc n) k (Int.negSucc_lt_zero n))
        ((K.cochainRowFiltrationSpectralSequence.page 1).restrictionXIso (rowSliceEmbedding k) rfl))
      ((((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K.flip).isZero_extend_X embeddingUpNat (Int.negSucc n)
        (fun m hm ↦ by simp at hm))

private def rowFirstPageSliceIso (k : ℕ) :
    (K.cochainRowFiltrationSpectralSequence.page 1).restriction (rowSliceEmbedding k) ≅
      (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K.flip).extend embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (K.rowFirstPageSliceXIso k) (by
    rintro (s | n) p' hp'
    · obtain rfl : p' = Int.ofNat (s + 1) := by simp [Int.ofNat_eq_natCast] at hp' ⊢; lia
      exact signedCompIso_comm
        ((K.cochainRowFiltrationSpectralSequence.page 1).restrictionXIso
          (rowSliceEmbedding k) (i := Int.ofNat s) (i' := ((s : ℤ), (k : ℤ))) rfl)
        (K.cochainRowFiltrationSpectralSequenceFirstPageXIso s k)
        (K.rowFirstPageExtendXIso k s)
        ((K.cochainRowFiltrationSpectralSequence.page 1).restrictionXIso
          (rowSliceEmbedding k) (i := Int.ofNat (s + 1)) (i' := ((s : ℤ) + 1, (k : ℤ)))
          (by simp [rowSliceEmbedding, Int.ofNat_eq_natCast]))
        (K.cochainRowFiltrationSpectralSequenceFirstPageXIso (s + 1) k)
        (K.rowFirstPageExtendXIso k (s + 1))
        ((-1 : ℤˣ) ^ (s * k)) ((-1 : ℤˣ) ^ ((s + 1) * k)) ((-1 : ℤˣ) ^ k)
        (HomologicalComplex.restriction_d_eq _ (rowSliceEmbedding k)
          (i' := ((s : ℤ), (k : ℤ))) (j' := ((s : ℤ) + 1, (k : ℤ)))
          rfl (by simp [rowSliceEmbedding, Int.ofNat_eq_natCast]))
        (K.cochainRowFiltrationSpectralSequence_page_one_d s k)
        (HomologicalComplex.extend_d_eq _ embeddingUpNat (i := s) (j := s + 1)
          (by simp [Int.ofNat_eq_natCast]) (by simp [Int.ofNat_eq_natCast]))
        (by rw [Nat.succ_mul, pow_add, mul_assoc, Int.units_mul_self, mul_one])
    · have hzero : IsZero
          (((K.cochainRowFiltrationSpectralSequence.page 1).restriction
            (rowSliceEmbedding k)).X (Int.negSucc n)) :=
        IsZero.of_iso
          (K.isZero_cochainRowFiltrationSpectralSequence_page_one_X_of_neg_fst
            (Int.negSucc n) k (Int.negSucc_lt_zero n))
          ((K.cochainRowFiltrationSpectralSequence.page 1).restrictionXIso
            (rowSliceEmbedding k) rfl)
      exact hzero.eq_of_src _ _)

/-- **The second page of the row-filtration spectral sequence**: at `(s, k)` (`s, k : ℕ`), it is
the degree-`s` vertical cohomology of the degree-`k` horizontal cohomology `H_v^s(H_h^k(K))`. -/
def cochainRowFiltrationSpectralSequenceSecondPageXIso (s k : ℕ) :
    (K.cochainRowFiltrationSpectralSequence.page 2).X (s, k) ≅
      (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K.flip).homology s :=
  (K.cochainRowFiltrationSpectralSequence.iso 1 2 (s, k)).symm ≪≫
    ((K.cochainRowFiltrationSpectralSequence.page 1).restrictionHomologyIso
      (rowSliceEmbedding k) ((s : ℤ) - 1) (s : ℤ) ((s : ℤ) + 1)
      ((ComplexShape.up ℤ).prev_eq' (by simp))
      ((ComplexShape.up ℤ).next_eq' (by simp))
      (i' := ((s : ℤ) - 1, (k : ℤ))) (j' := ((s : ℤ), (k : ℤ))) (k' := ((s : ℤ) + 1, (k : ℤ)))
      rfl rfl rfl
      ((ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)).prev_eq' (by simp [ComplexShape.up']))
      ((ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)).next_eq' (by simp [ComplexShape.up']))).symm ≪≫
    HomologicalComplex.homologyMapIso (K.rowFirstPageSliceIso k) (s : ℤ) ≪≫
    ((((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) k).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K.flip).extendHomologyIso embeddingUpNat
      (j := s) (j' := (s : ℤ)) (by simp))

/-! ### 2. Convergence and finite abutment filtration -/

/-- The abutment of the row filtration in degree `t : ℕ` identifies with the `t`-th cohomology of
the total complex `K.total (ComplexShape.up ℕ)`. -/
def cochainRowFiltrationAbutmentIso (t : ℕ) :
    (CochainComplex.spectralObject
      (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
        K.monotone_cochainRowFiltration_neg)).abutment t ≅
      (K.total (ComplexShape.up ℕ)).homology t :=
  CochainComplex.filtrationAbutmentIso (fun m ↦ K.cochainRowFiltration (-m))
      K.monotone_cochainRowFiltration_neg t ≪≫
    ((K.total (ComplexShape.up ℕ)).extendHomologyIso embeddingUpNat
      (j := t) (j' := (t : ℤ)) (by simp))

/-- **Stabilization of the row-filtration spectral sequence**: on every page `r ≥ 1` with
`p + 1 ≤ r` and `q + 2 ≤ r`, the `(p, q)` term identifies with the limit object
`E_∞^{-p-1, p+q}`. -/
def cochainRowFiltrationSpectralSequencePageXIsoEInfty (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hp : p + 1 ≤ r) (hq : q + 2 ≤ r) :
    (K.cochainRowFiltrationSpectralSequence.page r hr).X (p, q) ≅
      (CochainComplex.spectralObject
        (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
          K.monotone_cochainRowFiltration_neg)).EInfty (-p - 1) (p + q) :=
  K.cochainRowFiltrationSpectralSequencePageXIso r (r + 1) hr rfl p q
      (2 * p + q + 1) (-p - 1) rfl rfl ≪≫
    CochainComplex.filtrationSpectralSequencePageXIsoEInfty
      (fun m ↦ K.cochainRowFiltration (-m)) K.monotone_cochainRowFiltration_neg
      (r + 1) (by lia) (2 * p + q + 1, -p - 1) (p + q) (by dsimp; lia)
      (by
        dsimp only
        exact K.isZero_cochainRowFiltration_homology_of_lt _ (p + q + 1) (by lia))
      (by
        dsimp only
        exact (K.cochainRowFiltration _).isZero_homology_cokernel_of_eq_top
          (K.cochainRowFiltration_of_nonpos _ (by lia)) (p + q - 1))

/-- The decreasing filtration on `(K.total (ComplexShape.up ℕ)).homology t` induced by the row
filtration of `K`. -/
def cochainRowFiltrationTotalHomologyFiltration (t : ℕ) (p : ℤ) :
    Subobject ((K.total (ComplexShape.up ℕ)).homology t) :=
  Subobject.mk
    ((CochainComplex.spectralObject
      (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
        K.monotone_cochainRowFiltration_neg)).abutmentFiltrationι (-p) t ≫
      (K.cochainRowFiltrationAbutmentIso t).hom)

/-- Unapplied definitional unfolding of `cochainRowFiltrationTotalHomologyFiltration`. -/
theorem cochainRowFiltrationTotalHomologyFiltration_def (t : ℕ) :
    K.cochainRowFiltrationTotalHomologyFiltration t = fun p : ℤ ↦
      Subobject.mk
        ((CochainComplex.spectralObject
          (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
            K.monotone_cochainRowFiltration_neg)).abutmentFiltrationι (-p) t ≫
          (K.cochainRowFiltrationAbutmentIso t).hom) := by
  rfl

private lemma eqToHom_abutmentFiltrationι (X : Abelian.SpectralObject C EInt) {a b : ℤ}
    (hab : a = b) (n : ℤ) :
    eqToHom (congrArg (fun z ↦ X.abutmentFiltration z n) hab) ≫ X.abutmentFiltrationι b n =
      X.abutmentFiltrationι a n := by
  subst hab
  simp

private lemma abutmentFiltrationι_le_of_le (t : ℕ) {a b : ℤ} (hab : a ≤ b) :
    Subobject.mk
      ((CochainComplex.spectralObject
        (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
          K.monotone_cochainRowFiltration_neg)).abutmentFiltrationι a t ≫
        (K.cochainRowFiltrationAbutmentIso t).hom) ≤
      Subobject.mk
        ((CochainComplex.spectralObject
          (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
            K.monotone_cochainRowFiltration_neg)).abutmentFiltrationι b t ≫
          (K.cochainRowFiltrationAbutmentIso t).hom) := by
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
      K.monotone_cochainRowFiltration_neg)
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction d with
  | zero =>
    rw [Nat.cast_zero, add_zero]
  | succ d ih =>
    have hadd : a + (d : ℤ) + 1 = a + ((d + 1 : ℕ) : ℤ) := by lia
    refine ih.trans (Subobject.mk_le_mk_of_comm
      (X.abutmentFiltrationMap (a + d) t ≫
        eqToHom (congrArg (fun z ↦ X.abutmentFiltration z t) hadd)) ?_)
    rw [Category.assoc, reassoc_of% (eqToHom_abutmentFiltrationι X hadd t),
      reassoc_of% (X.abutmentFiltrationMap_ι (a + d) t)]

/-- The induced filtration on `(K.total (ComplexShape.up ℕ)).homology t` is decreasing. -/
lemma antitone_cochainRowFiltrationTotalHomologyFiltration (t : ℕ) :
    Antitone (K.cochainRowFiltrationTotalHomologyFiltration t) :=
  fun _ _ hpq ↦ K.abutmentFiltrationι_le_of_le t (neg_le_neg hpq)

/-- For `p ≤ 0`, stage `p` of `cochainRowFiltrationTotalHomologyFiltration K t` is `⊤`. -/
lemma cochainRowFiltrationTotalHomologyFiltration_of_nonpos (t : ℕ) (p : ℤ) (hp : p ≤ 0) :
    K.cochainRowFiltrationTotalHomologyFiltration t p = ⊤ := by
  have htop : (fun m : ℤ ↦ K.cochainRowFiltration (-m)) (-p) = ⊤ := by
    simpa using K.cochainRowFiltration_of_nonpos p hp
  have := CochainComplex.isIso_filtrationAbutmentFiltrationι
    (fun m ↦ K.cochainRowFiltration (-m)) K.monotone_cochainRowFiltration_neg htop t
  exact Subobject.mk_eq_top_of_isIso _

/-- At filtration degree `0`, `cochainRowFiltrationTotalHomologyFiltration K t 0` is `⊤`. -/
@[simp]
lemma cochainRowFiltrationTotalHomologyFiltration_zero (t : ℕ) :
    K.cochainRowFiltrationTotalHomologyFiltration t 0 = ⊤ :=
  K.cochainRowFiltrationTotalHomologyFiltration_of_nonpos t 0 le_rfl

/-- For `t < p`, stage `p` of `cochainRowFiltrationTotalHomologyFiltration K t` vanishes (`⊥`). -/
lemma cochainRowFiltrationTotalHomologyFiltration_of_gt (t : ℕ) (p : ℤ) (hp : (t : ℤ) < p) :
    K.cochainRowFiltrationTotalHomologyFiltration t p = ⊥ := by
  have hzero : IsZero
      ((CochainComplex.spectralObject
        (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
          K.monotone_cochainRowFiltration_neg)).abutmentFiltration (-p) t) :=
    Abelian.SpectralObject.isZero_abutmentFiltration _
      (CochainComplex.isZero_spectralObject_H_bot
        (fun m ↦ K.cochainRowFiltration (-m)) K.monotone_cochainRowFiltration_neg (-p) t
        (by simpa using K.isZero_cochainRowFiltration_homology_of_lt p t hp))
  exact Subobject.mk_eq_bot_iff_zero.2 (hzero.eq_of_src _ _)

/-- At filtration degree `t + 1`, `cochainRowFiltrationTotalHomologyFiltration K t (t + 1)` is `⊥`.
-/
@[simp]
lemma cochainRowFiltrationTotalHomologyFiltration_succ_self (t : ℕ) :
    K.cochainRowFiltrationTotalHomologyFiltration t (t + 1) = ⊥ :=
  K.cochainRowFiltrationTotalHomologyFiltration_of_gt t (t + 1) (by lia)

omit [Abelian C] in
private def cokernelMapIsoSubobjectMk {X₁ X₂ Y₁ Y₂ Z : C} [HasCokernels C]
    (m : X₁ ⟶ X₂) {ι₁ : Y₁ ⟶ Z} {ι₂ : Y₂ ⟶ Z} [Mono ι₁] [Mono ι₂]
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    (hm : m ≫ e₂.hom ≫ ι₂ = e₁.hom ≫ ι₁)
    (hle : Subobject.mk ι₁ ≤ Subobject.mk ι₂) :
    cokernel m ≅ cokernel (Subobject.ofLE (Subobject.mk ι₁) (Subobject.mk ι₂) hle) :=
  cokernel.mapIso m _
    (e₁ ≪≫ (Subobject.underlyingIso ι₁).symm)
    (e₂ ≪≫ (Subobject.underlyingIso ι₂).symm)
    (by
      rw [← cancel_mono (Subobject.mk ι₂).arrow]
      simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, Subobject.ofLE_arrow,
        Subobject.underlyingIso_arrow, hm])

/-- **Strong convergence to the graded pieces of total cohomology**: for `i + j = t` and any page
`r ≥ 1` with `i + 1 ≤ r` and `j + 2 ≤ r`, `(K.cochainRowFiltrationSpectralSequence.page r).X (i, j)`
is canonically isomorphic to the `i`-th graded piece `φ^i / φ^{i+1}` of
`cochainRowFiltrationTotalHomologyFiltration K t`. -/
def cochainRowFiltrationSpectralSequencePageXIsoGraded (r : ℤ) (hr : 1 ≤ r) (i j t : ℕ)
    (hij : i + j = t) (hi : (i : ℤ) + 1 ≤ r) (hj : (j : ℤ) + 2 ≤ r) :
    (K.cochainRowFiltrationSpectralSequence.page r hr).X (i, j) ≅
      cokernel (Subobject.ofLE
        (K.cochainRowFiltrationTotalHomologyFiltration t ((i : ℤ) + 1))
        (K.cochainRowFiltrationTotalHomologyFiltration t (i : ℤ))
        (K.antitone_cochainRowFiltrationTotalHomologyFiltration t (by lia))) := by
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor (fun m ↦ K.cochainRowFiltration (-m))
      K.monotone_cochainRowFiltration_neg)
  let eA := K.cochainRowFiltrationAbutmentIso t
  have hneg : -(i : ℤ) - 1 = -((i : ℤ) + 1) := by lia
  have hpos : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by lia
  exact K.cochainRowFiltrationSpectralSequencePageXIsoEInfty r hr i j hi hj ≪≫
    eqToIso (by subst hij; push_cast; rfl) ≪≫
    X.EInftyIsoCokernel (-(i : ℤ) - 1) t ≪≫
    cokernelMapIsoSubobjectMk (X.abutmentFiltrationMap (-(i : ℤ) - 1) t)
      (eqToIso (congrArg (fun z ↦ X.abutmentFiltration z t) hneg))
      (eqToIso (congrArg (fun z ↦ X.abutmentFiltration z t) hpos))
      (by
        rw [eqToIso.hom, eqToIso.hom,
          reassoc_of% (eqToHom_abutmentFiltrationι X hpos t),
          reassoc_of% (eqToHom_abutmentFiltrationι X hneg t),
          reassoc_of% (X.abutmentFiltrationMap_ι (-(i : ℤ) - 1) t)])
      (K.antitone_cochainRowFiltrationTotalHomologyFiltration t (by lia))

/-! ### 3. Serre-class transfer and single-row collapse -/

private lemma isZero_subobject_of_eq_bot {A : C} {S : Subobject A} (hS : S = ⊥) :
    IsZero (S : C) := by
  subst hS
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (⊥ : Subobject A).arrow, Category.id_comp,
    zero_comp]
  exact Subobject.mk_eq_bot_iff_zero.1 (Subobject.mk_arrow (⊥ : Subobject A))

private def subobjectIsoTargetOfEqTop {A : C} {S : Subobject A} (hS : S = ⊤) :
    (S : C) ≅ A :=
  Subobject.isoOfEq S ⊤ hS ≪≫ asIso (⊤ : Subobject A).arrow

/-- **Serre-class transfer from `E₂` to total cohomology**: if `P` is a Serre class on `C` and
every `E₂^{i, j}` on the total-degree-`t` diagonal (`i + j = t`) belongs to `P`, then
`(K.total (ComplexShape.up ℕ)).homology t` belongs to `P`. -/
theorem prop_total_homology_of_rowFiltration_page_two (P : ObjectProperty C) [P.IsSerreClass]
    (t : ℕ)
    (h : ∀ i j : ℕ, i + j = t →
      P ((K.cochainRowFiltrationSpectralSequence.page 2).X (i, j))) :
    P ((K.total (ComplexShape.up ℕ)).homology t) := by
  let φ := K.cochainRowFiltrationTotalHomologyFiltration t
  let r : ℤ := (t : ℤ) + 2
  have hcok : ∀ i : ℕ, i ≤ t →
      P (cokernel (Subobject.ofLE (φ ((i : ℤ) + 1)) (φ (i : ℤ))
        (K.antitone_cochainRowFiltrationTotalHomologyFiltration t (by lia)))) := by
    intro i hi
    have hij : i + (t - i) = t := Nat.add_sub_of_le hi
    have hpr : P ((K.cochainRowFiltrationSpectralSequence.page r (by lia)).X
        ((i : ℤ), ((t - i : ℕ) : ℤ))) :=
      K.cochainRowFiltrationSpectralSequence.prop_page_X_of_le P (by lia : 1 ≤ (2 : ℤ))
        (h i (t - i) hij) r (by lia)
    exact P.prop_of_iso
      (K.cochainRowFiltrationSpectralSequencePageXIsoGraded r (by lia) i (t - i) t hij
        (by lia) (by lia)) hpr
  have hstep : ∀ m : ℕ, m ≤ t + 1 → P (φ (((t + 1 - m : ℕ) : ℤ)) : C) := by
    intro m hm
    induction m with
    | zero =>
      refine P.prop_of_isZero (isZero_subobject_of_eq_bot ?_)
      rw [show (((t + 1 - 0 : ℕ) : ℤ)) = (t : ℤ) + 1 by omega]
      exact K.cochainRowFiltrationTotalHomologyFiltration_succ_self t
    | succ m ih =>
      have hi : t - m ≤ t := Nat.sub_le t m
      have eq1 : ((t + 1 - (m + 1) : ℕ) : ℤ) = ((t - m : ℕ) : ℤ) := by omega
      have eq2 : ((t + 1 - m : ℕ) : ℤ) = ((t - m : ℕ) : ℤ) + 1 := by omega
      have hp1 : P (φ (((t - m : ℕ) : ℤ) + 1) : C) := by
        simpa only [eq2] using ih (by omega)
      have hse := TauCeti.cokernelSequence_shortExact
        (Subobject.ofLE (φ (((t - m : ℕ) : ℤ) + 1)) (φ ((t - m : ℕ) : ℤ))
          (K.antitone_cochainRowFiltrationTotalHomologyFiltration t (by lia)))
      have hp0 : P (φ ((t - m : ℕ) : ℤ) : C) :=
        (P.prop_iff_of_shortExact hse).2 ⟨hp1, hcok (t - m) hi⟩
      simpa only [eq1] using hp0
  have h0 : P (φ 0 : C) := by simpa using hstep (t + 1) le_rfl
  exact P.prop_of_iso (subobjectIsoTargetOfEqTop
    (K.cochainRowFiltrationTotalHomologyFiltration_zero t)) h0

private lemma isZero_page_two_of_ne_row (j₀ : ℕ)
    (h : ∀ i j : ℕ, j ≠ j₀ →
      IsZero ((K.cochainRowFiltrationSpectralSequence.page 2).X (i, j)))
    (pq : ℤ × ℤ) (hq : pq.2 ≠ j₀) :
    IsZero ((K.cochainRowFiltrationSpectralSequence.page 2).X pq) := by
  rcases pq with ⟨p, q⟩
  by_cases hp : p < 0
  · exact K.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_fst p q hp
  · by_cases hq0 : q < 0
    · exact K.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_snd p q hq0
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, p = i := ⟨p.toNat, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = j := ⟨q.toNat, by omega⟩
      exact h i j (fun hij ↦ hq (by simp [hij]))

/-- **Single-row collapse on `E₂`**: if `E₂^{i, j} = 0` for all `j ≠ j₀`, then in every degree
`t + j₀` (`t : ℕ`) the total cohomology `(K.total (ComplexShape.up ℕ)).homology (t + j₀)` is
canonically isomorphic to `(K.cochainRowFiltrationSpectralSequence.page 2).X (t, j₀)`. -/
def cochainRowFiltrationSingleRowTotalHomologyIso (j₀ : ℕ)
    (h : ∀ i j : ℕ, j ≠ j₀ →
      IsZero ((K.cochainRowFiltrationSpectralSequence.page 2).X (i, j)))
    (t : ℕ) :
    (K.total (ComplexShape.up ℕ)).homology (t + j₀) ≅
      (K.cochainRowFiltrationSpectralSequence.page 2).X (t, j₀) := by
  let φ := K.cochainRowFiltrationTotalHomologyFiltration (t + j₀)
  let r : ℤ := ((t + j₀ : ℕ) : ℤ) + 2
  have hcok_zero : ∀ i : ℕ, i ≤ t + j₀ → i ≠ t →
      IsZero (cokernel (Subobject.ofLE (φ ((i : ℤ) + 1)) (φ (i : ℤ))
        (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia)))) := by
    intro i hi hit
    have hij : i + (t + j₀ - i) = t + j₀ := Nat.add_sub_of_le hi
    have hjne : t + j₀ - i ≠ j₀ := by omega
    have hzr : IsZero
        ((K.cochainRowFiltrationSpectralSequence.page r (by lia)).X
          ((i : ℤ), ((t + j₀ - i : ℕ) : ℤ))) :=
      K.cochainRowFiltrationSpectralSequence.isZero_page_X_of_le (by lia : 1 ≤ (2 : ℤ))
        (h i (t + j₀ - i) hjne) r (by lia)
    exact hzr.of_iso
      (K.cochainRowFiltrationSpectralSequencePageXIsoGraded r (by lia) i (t + j₀ - i) (t + j₀)
        hij (by lia) (by lia)).symm
  let hiso_lt : (i : ℕ) → i ≤ t → ((φ (i : ℤ) : C) ≅ (φ 0 : C)) := fun i hi ↦ by
    induction i with
    | zero => exact Iso.refl _
    | succ i ih =>
      have hse := TauCeti.cokernelSequence_shortExact
        (Subobject.ofLE (φ ((i : ℤ) + 1)) (φ (i : ℤ))
          (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia)))
      have : IsIso (Subobject.ofLE (φ ((i : ℤ) + 1)) (φ (i : ℤ))
          (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia))) :=
        hse.isIso_f_iff.2 (hcok_zero i (by omega) (by omega))
      exact Subobject.isoOfEq (φ ((i + 1 : ℕ) : ℤ)) (φ ((i : ℤ) + 1)) (by push_cast; rfl) ≪≫
        asIso (Subobject.ofLE (φ ((i : ℤ) + 1)) (φ (i : ℤ))
          (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia))) ≪≫
        ih (by omega)
  have hzero_gt : ∀ m : ℕ, m ≤ j₀ → IsZero (φ (((t + j₀ + 1 - m : ℕ) : ℤ)) : C) := by
    intro m hm
    induction m with
    | zero =>
      refine isZero_subobject_of_eq_bot ?_
      rw [show (((t + j₀ + 1 - 0 : ℕ) : ℤ)) = ((t + j₀ : ℕ) : ℤ) + 1 by omega]
      exact K.cochainRowFiltrationTotalHomologyFiltration_succ_self (t + j₀)
    | succ m ih =>
      have i_le : t + j₀ - m ≤ t + j₀ := Nat.sub_le (t + j₀) m
      have i_ne : t + j₀ - m ≠ t := by omega
      have hse := TauCeti.cokernelSequence_shortExact
        (Subobject.ofLE (φ (((t + j₀ - m : ℕ) : ℤ) + 1)) (φ ((t + j₀ - m : ℕ) : ℤ))
          (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia)))
      have : IsIso (Subobject.ofLE (φ (((t + j₀ - m : ℕ) : ℤ) + 1))
          (φ ((t + j₀ - m : ℕ) : ℤ))
          (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia))) :=
        hse.isIso_f_iff.2 (hcok_zero (t + j₀ - m) i_le i_ne)
      have hz1 : IsZero (φ (((t + j₀ - m : ℕ) : ℤ) + 1) : C) :=
        (ih (by omega)).of_iso (Subobject.isoOfEq _ _ (by congr 1; omega))
      exact (hz1.of_iso (asIso (Subobject.ofLE (φ (((t + j₀ - m : ℕ) : ℤ) + 1))
        (φ ((t + j₀ - m : ℕ) : ℤ))
        (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia)))).symm).of_iso
        (Subobject.isoOfEq _ _ (by congr 1; omega))
  have hz_succ : IsZero (φ ((t : ℤ) + 1) : C) :=
    (hzero_gt j₀ le_rfl).of_iso (Subobject.isoOfEq _ _ (by congr 1; omega))
  have hse_t := TauCeti.cokernelSequence_shortExact
    (Subobject.ofLE (φ ((t : ℤ) + 1)) (φ (t : ℤ))
      (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia)))
  have : IsIso (cokernel.π (Subobject.ofLE (φ ((t : ℤ) + 1)) (φ (t : ℤ))
      (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia)))) :=
    hse_t.isIso_g_iff.2 hz_succ
  have hdeg : ∀ s : ℤ, 2 ≤ s → ∀ pq' : ℤ × ℤ,
      (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel (t, j₀) pq' ∨
        (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq' (t, j₀) →
      IsZero ((K.cochainRowFiltrationSpectralSequence.page 2).X pq') := by
    intro s hs ⟨p', q'⟩ hrel
    apply K.isZero_page_two_of_ne_row j₀ h (p', q')
    simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hrel
    lia
  exact (subobjectIsoTargetOfEqTop
      (K.cochainRowFiltrationTotalHomologyFiltration_zero (t + j₀))).symm ≪≫
    (hiso_lt t le_rfl).symm ≪≫
    asIso (cokernel.π (Subobject.ofLE (φ ((t : ℤ) + 1)) (φ (t : ℤ))
      (K.antitone_cochainRowFiltrationTotalHomologyFiltration (t + j₀) (by lia)))) ≪≫
    (K.cochainRowFiltrationSpectralSequencePageXIsoGraded r (by lia) t j₀ (t + j₀) rfl
      (by lia) (by lia)).symm ≪≫
    K.cochainRowFiltrationSpectralSequence.pageXIsoOfLEOfIsZero (by lia : 1 ≤ (2 : ℤ))
      hdeg r (by lia)

/-! ### 4. Symmetric column-filtration spectral sequence (`K.flip`) -/

/-- The decreasing column-filtration spectral sequence of `K`, defined via `K.flip`. It starts on
page `1` with `E_1^{i, j} ≅ H_v^j(K^{i, •})` and `E_2^{i, j} ≅ H_h^i(H_v^j(K))`. -/
abbrev cochainColumnFiltrationSpectralSequence : CohomologicalSpectralSequence C 1 :=
  K.flip.cochainRowFiltrationSpectralSequence

/-- **First page of the column-filtration spectral sequence**: at `(i, j)` (`i, j : ℕ`), it is the
degree-`j` vertical cohomology of column `i` (`K.X i`). -/
def cochainColumnFiltrationSpectralSequenceFirstPageXIso (i j : ℕ) :
    (K.cochainColumnFiltrationSpectralSequence.page 1).X (i, j) ≅ (K.X i).homology j :=
  K.flip.cochainRowFiltrationSpectralSequenceFirstPageXIso i j

/-- **First differential of the column-filtration spectral sequence**: under
`cochainColumnFiltrationSpectralSequenceFirstPageXIso`, `d_1 : E_1^{i, j} ⟶ E_1^{i+1, j}` equals
`((-1) ^ j) • H^j(d_h : K^{i, •} ⟶ K^{i+1, •})`. -/
theorem cochainColumnFiltrationSpectralSequence_page_one_d (i j : ℕ) :
    (K.cochainColumnFiltrationSpectralSequence.page 1).d (i, j) (i + 1, j) =
      (K.cochainColumnFiltrationSpectralSequenceFirstPageXIso i j).hom ≫
        (((-1 : ℤˣ) ^ j) • HomologicalComplex.homologyMap (K.d i (i + 1)) j) ≫
        (K.cochainColumnFiltrationSpectralSequenceFirstPageXIso (i + 1) j).inv :=
  K.flip.cochainRowFiltrationSpectralSequence_page_one_d i j

/-- **Second page of the column-filtration spectral sequence**: at `(i, j)` (`i, j : ℕ`), it is
the degree-`i` horizontal cohomology of the degree-`j` vertical cohomology `H_h^i(H_v^j(K))`. -/
def cochainColumnFiltrationSpectralSequenceSecondPageXIso (i j : ℕ) :
    (K.cochainColumnFiltrationSpectralSequence.page 2).X (i, j) ≅
      (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) j).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K).homology i :=
  K.flip.cochainRowFiltrationSpectralSequenceSecondPageXIso i j

/-- The second page of `cochainColumnFiltrationSpectralSequence` vanishes when `p < 0`. -/
lemma isZero_cochainColumnFiltrationSpectralSequence_page_two_X_of_neg_fst (p q : ℤ)
    (hp : p < 0) :
    IsZero ((K.cochainColumnFiltrationSpectralSequence.page 2).X (p, q)) :=
  K.flip.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_fst p q hp

/-- The second page of `cochainColumnFiltrationSpectralSequence` vanishes when `q < 0`. -/
lemma isZero_cochainColumnFiltrationSpectralSequence_page_two_X_of_neg_snd (p q : ℤ)
    (hq : q < 0) :
    IsZero ((K.cochainColumnFiltrationSpectralSequence.page 2).X (p, q)) :=
  K.flip.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_snd p q hq

/-- The decreasing column filtration on `(K.total (ComplexShape.up ℕ)).homology t`, transported
from `K.flip` along `HomologicalComplex.homologyMapIso (K.totalFlipIso (ComplexShape.up ℕ)) t`. -/
def cochainColumnFiltrationTotalHomologyFiltration (t : ℕ) (p : ℤ) :
    Subobject ((K.total (ComplexShape.up ℕ)).homology t) :=
  Subobject.mapIsoToOrderIso
    (HomologicalComplex.homologyMapIso (K.totalFlipIso (ComplexShape.up ℕ)) t)
    (K.flip.cochainRowFiltrationTotalHomologyFiltration t p)

/-- Unapplied definitional unfolding of `cochainColumnFiltrationTotalHomologyFiltration`. -/
theorem cochainColumnFiltrationTotalHomologyFiltration_def (t : ℕ) :
    K.cochainColumnFiltrationTotalHomologyFiltration t = fun p : ℤ ↦
      Subobject.mapIsoToOrderIso
        (HomologicalComplex.homologyMapIso (K.totalFlipIso (ComplexShape.up ℕ)) t)
        (K.flip.cochainRowFiltrationTotalHomologyFiltration t p) := by
  rfl

/-- The induced column filtration on `(K.total (ComplexShape.up ℕ)).homology t` is decreasing. -/
lemma antitone_cochainColumnFiltrationTotalHomologyFiltration (t : ℕ) :
    Antitone (K.cochainColumnFiltrationTotalHomologyFiltration t) :=
  (Subobject.mapIsoToOrderIso _).monotone.comp_antitone
    (K.flip.antitone_cochainRowFiltrationTotalHomologyFiltration t)

/-- For `p ≤ 0`, stage `p` of `cochainColumnFiltrationTotalHomologyFiltration K t` is `⊤`. -/
lemma cochainColumnFiltrationTotalHomologyFiltration_of_nonpos (t : ℕ) (p : ℤ) (hp : p ≤ 0) :
    K.cochainColumnFiltrationTotalHomologyFiltration t p = ⊤ := by
  simp [cochainColumnFiltrationTotalHomologyFiltration,
    K.flip.cochainRowFiltrationTotalHomologyFiltration_of_nonpos t p hp]

/-- At filtration degree `0`, `cochainColumnFiltrationTotalHomologyFiltration K t 0` is `⊤`. -/
@[simp]
lemma cochainColumnFiltrationTotalHomologyFiltration_zero (t : ℕ) :
    K.cochainColumnFiltrationTotalHomologyFiltration t 0 = ⊤ :=
  K.cochainColumnFiltrationTotalHomologyFiltration_of_nonpos t 0 le_rfl

/-- For `t < p`, stage `p` of `cochainColumnFiltrationTotalHomologyFiltration K t` vanishes (`⊥`).
-/
lemma cochainColumnFiltrationTotalHomologyFiltration_of_gt (t : ℕ) (p : ℤ) (hp : (t : ℤ) < p) :
    K.cochainColumnFiltrationTotalHomologyFiltration t p = ⊥ := by
  simp [cochainColumnFiltrationTotalHomologyFiltration,
    K.flip.cochainRowFiltrationTotalHomologyFiltration_of_gt t p hp]

/-- At degree `t + 1`, `cochainColumnFiltrationTotalHomologyFiltration K t (t + 1)` is `⊥`. -/
@[simp]
lemma cochainColumnFiltrationTotalHomologyFiltration_succ_self (t : ℕ) :
    K.cochainColumnFiltrationTotalHomologyFiltration t (t + 1) = ⊥ :=
  K.cochainColumnFiltrationTotalHomologyFiltration_of_gt t (t + 1) (by lia)

omit [Abelian C] in
private def cokernelMapIsoOfLE {X Y : C} [HasCokernels C] (e : X ≅ Y) {S T : Subobject X}
    (hST : S ≤ T) :
    cokernel (Subobject.ofLE S T hST) ≅
      cokernel (Subobject.ofLE (Subobject.mapIsoToOrderIso e S)
        (Subobject.mapIsoToOrderIso e T) ((Subobject.mapIsoToOrderIso e).monotone hST)) := by
  have hS : Subobject.mapIsoToOrderIso e S = Subobject.mk (S.arrow ≫ e.hom) := by
    change (Subobject.map e.hom).obj S = _
    conv_lhs => rw [← Subobject.mk_arrow S]
    rfl
  have hT : Subobject.mapIsoToOrderIso e T = Subobject.mk (T.arrow ≫ e.hom) := by
    change (Subobject.map e.hom).obj T = _
    conv_lhs => rw [← Subobject.mk_arrow T]
    rfl
  exact cokernel.mapIso (Subobject.ofLE S T hST)
    (Subobject.ofLE (Subobject.mapIsoToOrderIso e S)
      (Subobject.mapIsoToOrderIso e T) ((Subobject.mapIsoToOrderIso e).monotone hST))
    (Subobject.isoOfEq _ _ hS ≪≫ Subobject.underlyingIso (S.arrow ≫ e.hom)).symm
    (Subobject.isoOfEq _ _ hT ≪≫ Subobject.underlyingIso (T.arrow ≫ e.hom)).symm
    (by
      rw [← cancel_mono (Subobject.mapIsoToOrderIso e T).arrow]
      simp only [Category.assoc, Subobject.ofLE_arrow, Iso.trans_symm, Iso.trans_hom,
        Iso.symm_hom, Subobject.isoOfEq_inv, Subobject.underlyingIso_arrow]
      rw [← Category.assoc, Subobject.ofLE_arrow])

/-- **Strong convergence of the column-filtration spectral sequence**: for `i + j = t` and any page
`r ≥ 1` with `i + 1 ≤ r` and `j + 2 ≤ r`,
`(K.cochainColumnFiltrationSpectralSequence.page r).X (i, j)` is canonically isomorphic to the
`i`-th graded piece of `cochainColumnFiltrationTotalHomologyFiltration K t`. -/
def cochainColumnFiltrationSpectralSequencePageXIsoGraded (r : ℤ) (hr : 1 ≤ r) (i j t : ℕ)
    (hij : i + j = t) (hi : (i : ℤ) + 1 ≤ r) (hj : (j : ℤ) + 2 ≤ r) :
    (K.cochainColumnFiltrationSpectralSequence.page r hr).X (i, j) ≅
      cokernel (Subobject.ofLE
        (K.cochainColumnFiltrationTotalHomologyFiltration t ((i : ℤ) + 1))
        (K.cochainColumnFiltrationTotalHomologyFiltration t (i : ℤ))
        (K.antitone_cochainColumnFiltrationTotalHomologyFiltration t (by lia))) :=
  K.flip.cochainRowFiltrationSpectralSequencePageXIsoGraded r hr i j t hij hi hj ≪≫
    cokernelMapIsoOfLE
      (HomologicalComplex.homologyMapIso (K.totalFlipIso (ComplexShape.up ℕ)) t)
      (K.flip.antitone_cochainRowFiltrationTotalHomologyFiltration t (by lia))

/-- **Serre-class transfer for the column-filtration spectral sequence**: if `P` is a Serre class
on `C` and every `E₂^{i, j}` of `cochainColumnFiltrationSpectralSequence` with `i + j = t` belongs
to `P`, then `(K.total (ComplexShape.up ℕ)).homology t` belongs to `P`. -/
theorem prop_total_homology_of_columnFiltration_page_two (P : ObjectProperty C) [P.IsSerreClass]
    (t : ℕ)
    (h : ∀ i j : ℕ, i + j = t →
      P ((K.cochainColumnFiltrationSpectralSequence.page 2).X (i, j))) :
    P ((K.total (ComplexShape.up ℕ)).homology t) :=
  P.prop_of_iso (HomologicalComplex.homologyMapIso (K.totalFlipIso (ComplexShape.up ℕ)) t)
    (K.flip.prop_total_homology_of_rowFiltration_page_two P t h)

/-- **Single-column collapse on `E₂`**: if `E₂^{i, j} = 0` in
`cochainColumnFiltrationSpectralSequence` for all `j ≠ j₀`, then in every degree `t + j₀` (`t : ℕ`)
the total cohomology `(K.total (ComplexShape.up ℕ)).homology (t + j₀)` is canonically isomorphic to
`(K.cochainColumnFiltrationSpectralSequence.page 2).X (t, j₀)`. -/
def cochainColumnFiltrationSingleColumnTotalHomologyIso (j₀ : ℕ)
    (h : ∀ i j : ℕ, j ≠ j₀ →
      IsZero ((K.cochainColumnFiltrationSpectralSequence.page 2).X (i, j)))
    (t : ℕ) :
    (K.total (ComplexShape.up ℕ)).homology (t + j₀) ≅
      (K.cochainColumnFiltrationSpectralSequence.page 2).X (t, j₀) :=
  (HomologicalComplex.homologyMapIso (K.totalFlipIso (ComplexShape.up ℕ)) (t + j₀)).symm ≪≫
    K.flip.cochainRowFiltrationSingleRowTotalHomologyIso j₀ h t

end Abelian

/-! ### 5. Concrete non-vacuity witness in `ModuleCat ℤ` -/

section Witness

private def mulTwoTwoTermCochain : CochainComplex (ModuleCat.{0} ℤ) ℕ where
  X
    | 0 => ModuleCat.of ℤ ℤ
    | 1 => ModuleCat.of ℤ ℤ
    | _ + 2 => ModuleCat.of ℤ PUnit
  d
    | 0, 1 => ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
    | _, _ => 0
  shape i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hij <;> rfl
  d_comp_d' i j k _ _ := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> rcases k with _ | _ | k <;> rfl

/-- Concrete first-quadrant cochain bicomplex in `ModuleCat ℤ` concentrated in column `1` and rows
`0, 1`, with vertical differential `× 2 : ℤ ⟶ ℤ` (`K^{1,0} = ℤ ⟶ K^{1,1} = ℤ`). -/
def mulTwoShiftedColumnBicomplex :
    HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  HomologicalComplex₂.flip
    (((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 1).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj mulTwoTwoTermCochain)

private lemma not_isZero_int_module : ¬ IsZero (ModuleCat.of ℤ ℤ) := by
  intro h
  have hid := h.eq_of_src (𝟙 (ModuleCat.of ℤ ℤ)) 0
  have h1 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f.hom 1) hid
  exact one_ne_zero h1

private lemma mono_mulTwo_hom : Mono (mulTwoTwoTermCochain.d 0 1) := by
  change Mono (ModuleCat.ofHom ((2 : ℤ) • LinearMap.id (R := ℤ) (M := ℤ)))
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  change (2 : ℤ) * x = (2 : ℤ) * y at hxy
  lia

private lemma isZero_mulTwoTwoTermCochain_homology_zero :
    IsZero (mulTwoTwoTermCochain.homology 0) := by
  refine IsZero.of_iso ?_ mulTwoTwoTermCochain.isoHomologyπ₀.symm
  rw [IsZero.iff_id_eq_zero]
  have := mono_mulTwo_hom
  have hi : mulTwoTwoTermCochain.iCycles 0 = 0 := by
    rw [← cancel_mono (mulTwoTwoTermCochain.d 0 1), mulTwoTwoTermCochain.iCycles_d, zero_comp]
  rw [← cancel_mono (mulTwoTwoTermCochain.iCycles 0), Category.id_comp, zero_comp, hi]

private lemma not_isZero_mulTwoTwoTermCochain_homology_one :
    ¬ IsZero (mulTwoTwoTermCochain.homology 1) := by
  have hz2 : IsZero (mulTwoTwoTermCochain.X 2) := by
    rw [IsZero.iff_id_eq_zero]
    ext ⟨⟩
    rfl
  have hd12 : mulTwoTwoTermCochain.d 1 2 = 0 := hz2.eq_of_tgt _ _
  have e1 : mulTwoTwoTermCochain.homology 1 ≅ mulTwoTwoTermCochain.opcycles 1 :=
    mulTwoTwoTermCochain.isoHomologyι 1 2 (by simp) hd12
  have hcok := mulTwoTwoTermCochain.opcyclesIsCokernel (i := 0) (j := 1)
    ((ComplexShape.up ℕ).prev_eq' (by simp))
  let q : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap
  have hfq : mulTwoTwoTermCochain.d 0 1 ≫ q = 0 := by
    ext
    change (((2 : ℤ) : ZMod 2) * (1 : ZMod 2)) = 0
    decide
  intro hiz
  have hop : IsZero (mulTwoTwoTermCochain.opcycles 1) := hiz.of_iso e1.symm
  have hπ : mulTwoTwoTermCochain.pOpcycles 1 = 0 := hop.eq_of_tgt _ _
  let desc : mulTwoTwoTermCochain.opcycles 1 ⟶ ModuleCat.of ℤ (ZMod 2) :=
    hcok.desc (CokernelCofork.ofπ q hfq)
  have hcomp : mulTwoTwoTermCochain.pOpcycles 1 ≫ desc = q :=
    hcok.fac (CokernelCofork.ofπ q hfq) WalkingParallelPair.one
  rw [hπ, zero_comp] at hcomp
  have h10 : (1 : ZMod 2) = 0 :=
    congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) ↦ f.hom 1) hcomp.symm
  exact absurd h10 (by decide)

private def mulTwoFirstPageColOneIso :
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 1)
      |>.mapHomologicalComplex (ComplexShape.up ℕ)).obj mulTwoShiftedColumnBicomplex.flip) ≅
    mulTwoTwoTermCochain :=
  HomologicalComplex.Hom.isoOfComponents
    (fun s ↦ HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 1
      (mulTwoTwoTermCochain.X s))
    (fun s s' _ ↦ (HomologicalComplex.singleObjHomologySelfIso_hom_naturality
      (ComplexShape.up ℕ) 1 (mulTwoTwoTermCochain.d s s')).symm)

private lemma isZero_mulTwo_page_two_of_ne_one (i j : ℕ) (hj : j ≠ 1) :
    IsZero ((mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequence.page 2).X (i, j)) :=
  mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequence.isZero_page_X_of_le le_rfl
    (IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℕ) 1
        (mulTwoTwoTermCochain.X i) j hj)
      (mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequenceFirstPageXIso i j))
    2 (by lia)

/-- On page `1`, `E₁^{0, 1}` of `mulTwoShiftedColumnBicomplex` is nonzero (`≅ ℤ`). -/
theorem not_isZero_mulTwoShiftedColumnBicomplex_page_one_zero_one :
    ¬ IsZero
      ((mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequence.page 1).X (0, 1)) := by
  intro h
  exact not_isZero_int_module (h.of_iso
    (mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequenceFirstPageXIso 0 1 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 1 (ModuleCat.of ℤ ℤ)).symm)

/-- On page `2`, `E₂^{0, 1}` of `mulTwoShiftedColumnBicomplex` vanishes, killed by `d₁ = -2`. -/
theorem isZero_mulTwoShiftedColumnBicomplex_page_two_zero_one :
    IsZero
      ((mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequence.page 2).X (0, 1)) :=
  isZero_mulTwoTwoTermCochain_homology_zero.of_iso
    (mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequenceSecondPageXIso 0 1 ≪≫
      HomologicalComplex.homologyMapIso mulTwoFirstPageColOneIso 0)

/-- On page `2`, `E₂^{1, 1}` of `mulTwoShiftedColumnBicomplex` is nonzero (`≅ ℤ / 2ℤ`). -/
theorem not_isZero_mulTwoShiftedColumnBicomplex_page_two_one_one :
    ¬ IsZero
      ((mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequence.page 2).X (1, 1)) := by
  intro h
  exact not_isZero_mulTwoTwoTermCochain_homology_one (h.of_iso
    (mulTwoShiftedColumnBicomplex.cochainRowFiltrationSpectralSequenceSecondPageXIso 1 1 ≪≫
      HomologicalComplex.homologyMapIso mulTwoFirstPageColOneIso 1).symm)

/-- The degree-`0` total cohomology of `mulTwoShiftedColumnBicomplex` vanishes. -/
theorem isZero_mulTwoShiftedColumnBicomplex_total_homology_zero :
    IsZero ((mulTwoShiftedColumnBicomplex.total (ComplexShape.up ℕ)).homology 0) := by
  refine mulTwoShiftedColumnBicomplex.prop_total_homology_of_rowFiltration_page_two
    (IsZero (C := ModuleCat.{0} ℤ)) 0 ?_
  intro i j hij
  exact isZero_mulTwo_page_two_of_ne_one i j (by omega)

/-- The degree-`1` total cohomology of `mulTwoShiftedColumnBicomplex` vanishes. -/
theorem isZero_mulTwoShiftedColumnBicomplex_total_homology_one :
    IsZero ((mulTwoShiftedColumnBicomplex.total (ComplexShape.up ℕ)).homology 1) :=
  isZero_mulTwoShiftedColumnBicomplex_page_two_zero_one.of_iso
    (mulTwoShiftedColumnBicomplex.cochainRowFiltrationSingleRowTotalHomologyIso 1
      isZero_mulTwo_page_two_of_ne_one 0)

/-- The degree-`2` total cohomology of `mulTwoShiftedColumnBicomplex` is nonzero (`≅ ℤ / 2ℤ`). -/
theorem not_isZero_mulTwoShiftedColumnBicomplex_total_homology_two :
    ¬ IsZero ((mulTwoShiftedColumnBicomplex.total (ComplexShape.up ℕ)).homology 2) := by
  intro h
  exact not_isZero_mulTwoShiftedColumnBicomplex_page_two_one_one (h.of_iso
    (mulTwoShiftedColumnBicomplex.cochainRowFiltrationSingleRowTotalHomologyIso 1
      isZero_mulTwo_page_two_of_ne_one 1).symm)

end Witness

end HomologicalComplex₂
