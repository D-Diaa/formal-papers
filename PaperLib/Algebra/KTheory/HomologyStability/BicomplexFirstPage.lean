/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.SpectralSequence.Reindex

import TauCeti.Algebra.Homology.ModuleCat.ShortExact
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.FirstPage

/-!
# First-Quadrant Bicomplex Spectral Sequence: Homological Reindexing, Vanishing, and `d¹`

This module equips `HomologicalComplex₂.columnFiltrationSpectralSequence` and
`HomologicalComplex₂.rowFiltrationSpectralSequence` (from
`TauCeti.Algebra.Homology.SpectralSequence.Bicomplex`) with classical homological bidegrees,
row-acyclicity abutment vanishing, page-two vanishing from vanishing abutment and incoming pages,
and the explicit signed identification of the first-page differential `d¹` in `ModuleCat k`.

## Main definitions

* `PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage.homologicalIdxEquiv`: affine
  reindexing `(p, q) ↦ (-q - 2p, p)` into Mathlib's `coreE₂Cohomological` coordinates.
* `PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage.columnHomologicalSS`: classical
  first-quadrant homological spectral sequence `E¹_{p, q} ≅ H_q(K_p)` with
  `d^r : (p, q) ⟶ (p - r, q + r - 1)`.
* `PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage.columnHomologicalSSFirstPageXIso`:
  exposed identification `((columnHomologicalSS K).page 1).X (p, q) ≅ (K.X p).homology q`.

## Main results

* `isZero_total_homology_of_rows_exact`: if every row of `K` has vanishing homology in degrees
  `p ≤ D`, then `H_n(Tot K) = 0` for all `n ≤ D`.
* `isZero_columnHomologicalSS_page_two_of_abutment_zero`: if `p₀ < 2`, `H_{p₀ + q₀}(Tot K) = 0`,
  and all incoming `r ≥ 2` differentials originate at zero `E²` terms, then `E²_{p₀, q₀} = 0`.
* `columnHomologicalSS_page_one_d`: in `ModuleCat k`, under `columnHomologicalSSFirstPageXIso`,
  `d¹ : E¹_{p + 1, q} ⟶ E¹_{p, q}` equals `(-1)^q • H_q(K.d (p + 1) p)`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics **87**, Springer, 1982,
  Chapter VII.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  **38**, Cambridge University Press, 1994, Chapter 5.
-/

public noncomputable section

open CategoryTheory Limits ComplexShape

namespace PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage

universe u

private abbrev rowComplex {C : Type*} [Category* C] [Preadditive C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) : ChainComplex C ℕ :=
  ((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K

private abbrev filtMap {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (r : ℕ) :=
  (CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration).map
    (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (show (r : ℤ) = r from rfl) rfl))

/-- Affine bijection `(p, q) ↦ (-q - 2p, p)` translating classical homological bidegrees `(p, q)`
into Mathlib's `coreE₂Cohomological` coordinates on a bicomplex filtration. -/
@[expose] def homologicalIdxEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun pq := (-pq.2 - 2 * pq.1, pq.1)
  invFun uv := (uv.2, -uv.1 - 2 * uv.2)
  left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by dsimp; omega)
  right_inv := fun ⟨_, _⟩ => Prod.ext (by dsimp; omega) rfl

@[simp] lemma homologicalIdxEquiv_apply (p q : ℤ) :
    homologicalIdxEquiv (p, q) = (-q - 2 * p, p) := rfl

@[simp] lemma homologicalIdxEquiv_symm_apply (u v : ℤ) :
    homologicalIdxEquiv.symm (u, v) = (v, -u - 2 * v) := rfl

lemma homologicalIdxEquiv_rel_iff (r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' (-r, r - 1)).Rel i j ↔
      (ComplexShape.up' (r + 1, 1 - (r + 1))).Rel (homologicalIdxEquiv i)
        (homologicalIdxEquiv j) := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
  simp only [ComplexShape.up'_Rel, homologicalIdxEquiv, Equiv.coe_fn_mk, Prod.mk_add_mk,
    Prod.mk.injEq]
  omega

/-- Classical homological `E¹` spectral sequence of the column filtration of a first-quadrant
bicomplex `K`: page `r ≥ 1` has `d^r : (p, q) ⟶ (p - r, q + r - 1)` and `E¹_{p, q} ≅ H_q(K_p)`. -/
def columnHomologicalSS {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    SpectralSequence C (fun r => ComplexShape.up' (-r, r - 1)) 1 :=
  K.columnFiltrationSpectralSequence.reindex 1 homologicalIdxEquiv homologicalIdxEquiv_rel_iff
    (by omega)

private lemma isZero_totalRow_X {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s n : ℕ) (hn : n < s) :
    IsZero ((K.totalRow s).X n) := by
  induction s generalizing K n with
  | zero => omega
  | succ s ih =>
    rcases n with _ | n
    · exact (K.rowsSucc.totalRow s).isZero_extend_X (embeddingDownNatAdd 1) 0 (fun _ => by simp)
    · exact (ih K.rowsSucc n (by omega)).of_iso
        ((K.rowsSucc.totalRow s).extendXIso (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n))

private lemma totalRowXIso_inv_comm_d {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s m : ℕ) :
    (K.totalRowXIso s (m + 1)).inv ≫ (K.totalRow s).d (m + 1 + s) (m + s) =
      (K.d (m + 1) m).f s ≫ (K.totalRowXIso s m).inv := by
  have : Mono (K.totalRowι s) := (K.totalRowShortComplex_shortExact s).mono_f
  rw [← cancel_mono ((K.totalRowι s).f (m + s)), Category.assoc,
    ← (K.totalRowι s).comm (m + 1 + s) (m + s), K.totalRowXIso_inv_totalRowι_f_assoc s (m + 1),
    Category.assoc, K.totalRowXIso_inv_totalRowι_f s m,
    ← K.ιTotal_toTotalRowsGE_f_assoc s (m + 1) s (m + 1 + s) le_rfl rfl,
    ← K.ιTotal_toTotalRowsGE_f s m s (m + s) le_rfl rfl,
    (K.toTotalRowsGE s).comm (m + 1 + s) (m + s), HomologicalComplex₂.total_d,
    Preadditive.comp_add_assoc, Preadditive.add_comp, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂]
  have hd2 : K.d₂ (down ℕ) (m + 1) s (m + s) ≫ (K.toTotalRowsGE s).f (m + s) = 0 := by
    rcases s with _ | s
    · rw [K.d₂_eq_zero (down ℕ) (m + 1) 0 (m + 0) (by simp), zero_comp]
    · rw [K.d₂_eq (down ℕ) (m + 1) (ComplexShape.down_mk (s + 1) s rfl) (m + (s + 1))
        (by simp; omega), Linear.units_smul_comp, Category.assoc,
        K.ιTotal_toTotalRowsGE_f_of_lt (s + 1) (m + 1) s (m + (s + 1)) (by omega) (by omega),
        comp_zero, smul_zero]
  rw [hd2, add_zero, K.d₁_eq (down ℕ) (ComplexShape.down_mk (m + 1) m rfl) s (m + s) (by simp),
    show ComplexShape.ε₁ (down ℕ) (down ℕ) (down ℕ) (m + 1, s) = 1 from rfl, one_smul,
    Category.assoc]

private def rowExtendIsoTotalRow {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    (rowComplex K s).extend (embeddingDownNatAdd s) ≅ K.totalRow s := by
  let R := rowComplex K s
  refine HomologicalComplex.Hom.isoOfComponents (fun n => ?_) (fun i j hij => ?_)
  · by_cases h : s ≤ n
    · exact R.extendXIso (embeddingDownNatAdd s) (by simp; omega) ≪≫
        (K.totalRowXIso s (n - s)).symm ≪≫ (K.totalRow s).XIsoOfEq (by omega)
    · exact (R.isZero_extend_X (embeddingDownNatAdd s) n (fun m hm => by simp at hm; omega)).iso
        (isZero_totalRow_X K s n (by omega))
  · rw [ComplexShape.down_Rel] at hij
    by_cases hj : s ≤ j
    · have hi : s ≤ i := by omega
      have hmi : i - s = (j - s) + 1 := by omega
      simp only [hi, hj, ↓reduceDIte, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [R.extend_d_eq (embeddingDownNatAdd s) (i := i - s) (j := j - s) (i' := i) (j' := j)
        (by simp; omega) (by simp; omega), Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      have h1 : (K.totalRow s).XIsoOfEq (show i - s + s = i by omega) =
          (K.totalRow s).XIsoOfEq (show i - s + s = (j - s) + 1 + s by omega) ≪≫
            (K.totalRow s).XIsoOfEq (show (j - s) + 1 + s = i by omega) := by ext; simp
      rw [h1, Iso.trans_hom, Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d,
        ← HomologicalComplex.d_comp_XIsoOfEq_hom (K.totalRow s) (show j - s + s = j by omega)
          ((j - s) + 1 + s)]
      have h3 : R.d (i - s) (j - s) ≫ (K.totalRowXIso s (j - s)).inv =
          (R.XIsoOfEq hmi).hom ≫ (K.totalRowXIso s ((j - s) + 1)).inv ≫
            (K.totalRow s).d ((j - s) + 1 + s) (j - s + s) := by
        rw [totalRowXIso_inv_comm_d K s (j - s)]
        exact (HomologicalComplex.XIsoOfEq_hom_comp_d_assoc R hmi (j - s) _).symm
      rw [reassoc_of% h3]; congr 1
      have h4 : (K.totalRowXIso s (i - s)).inv ≫
          ((K.totalRow s).XIsoOfEq (show i - s + s = (j - s) + 1 + s by omega)).hom =
          (R.XIsoOfEq hmi).hom ≫ (K.totalRowXIso s ((j - s) + 1)).inv := by
        have aux : ∀ (a : ℕ) (ha : a = (j - s) + 1) (hb : a + s = (j - s) + 1 + s),
            (K.totalRowXIso s a).inv ≫ ((K.totalRow s).XIsoOfEq hb).hom =
              (R.XIsoOfEq ha).hom ≫ (K.totalRowXIso s ((j - s) + 1)).inv := by rintro _ rfl _; simp
        exact aux (i - s) hmi _
      rw [← Category.assoc, h4, Category.assoc]
    · exact (isZero_totalRow_X K s j (by omega)).eq_of_tgt _ _

private lemma rowExtendIsoTotalRow_hom_f {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s m : ℕ) :
    ((rowExtendIsoTotalRow K s).hom.f (m + s)) =
      ((rowComplex K s).extendXIso (embeddingDownNatAdd s) (embeddingDownNatAdd_f s m)).hom ≫
        (K.totalRowXIso s m).inv := by
  have h : s ≤ m + s := Nat.le_add_left s m
  simp only [rowExtendIsoTotalRow, HomologicalComplex.Hom.isoOfComponents_hom_f, h, ↓reduceDIte,
    Iso.trans_hom, Iso.symm_hom]
  have aux : ∀ (k : ℕ) (hk : k = m) (h1 : (embeddingDownNatAdd s).f k = m + s)
      (h2 : k + s = m + s),
      ((rowComplex K s).extendXIso (embeddingDownNatAdd s) h1).hom ≫ (K.totalRowXIso s k).inv ≫
        ((K.totalRow s).XIsoOfEq h2).hom =
      ((rowComplex K s).extendXIso (embeddingDownNatAdd s) (embeddingDownNatAdd_f s m)).hom ≫
        (K.totalRowXIso s m).inv := by rintro _ rfl _ _; simp
  exact aux (m + s - s) (Nat.add_sub_cancel m s) _ _

private def totalRowCycIso {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s m : ℕ) :
    (K.totalRow s).cycles (m + s) ≅ (rowComplex K s).cycles m :=
  HomologicalComplex.cyclesMapIso (rowExtendIsoTotalRow K s).symm (m + s) ≪≫
    (rowComplex K s).extendCyclesIso (embeddingDownNatAdd s) (embeddingDownNatAdd_f s m)

private def totalRowHomIso {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s m : ℕ) :
    (K.totalRow s).homology (m + s) ≅ (rowComplex K s).homology m :=
  HomologicalComplex.homologyMapIso (rowExtendIsoTotalRow K s).symm (m + s) ≪≫
    (rowComplex K s).extendHomologyIso (embeddingDownNatAdd s) (embeddingDownNatAdd_f s m)

@[reassoc]
private lemma totalRowCycIso_inv_iCycles {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s m : ℕ) :
    (totalRowCycIso K s m).inv ≫ (K.totalRow s).iCycles (m + s) =
      (rowComplex K s).iCycles m ≫ (K.totalRowXIso s m).inv := by
  simp only [totalRowCycIso, Iso.trans_inv, Category.assoc, HomologicalComplex.cyclesMapIso_inv,
    Iso.symm_inv, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.extendCyclesIso_inv_iCycles_assoc, rowExtendIsoTotalRow_hom_f,
    Iso.inv_hom_id_assoc]

private lemma homologyπ_totalRowHomIso_hom {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s m : ℕ) :
    (K.totalRow s).homologyπ (m + s) ≫ (totalRowHomIso K s m).hom =
      (totalRowCycIso K s m).hom ≫ (rowComplex K s).homologyπ m := by
  simp only [totalRowHomIso, totalRowCycIso, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.cyclesMapIso_hom, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_hom, Category.assoc]

private def cokernelToRowCycIso {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (r m : ℕ) (a : ℤ)
    (ha : a = -((m + r : ℕ) : ℤ)) :
    (cokernel (filtMap K r)).cycles a ≅ (rowComplex K r).cycles m :=
  HomologicalComplex.cyclesMapIso (K.rowFiltrationGradedIso r) a ≪≫
    (K.totalRow r).extendCyclesIso embeddingDownNat (j := m + r) (by simp [ha]) ≪≫
    totalRowCycIso K r m

private def cokernelToRowIso {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (r m : ℕ) (a : ℤ)
    (ha : a = -((m + r : ℕ) : ℤ)) :
    (cokernel (filtMap K r)).homology a ≅ (rowComplex K r).homology m :=
  HomologicalComplex.homologyMapIso (K.rowFiltrationGradedIso r) a ≪≫
    (K.totalRow r).extendHomologyIso embeddingDownNat (j := m + r) (by simp [ha]) ≪≫
    totalRowHomIso K r m

/-- Exposed first-page identification for `K.rowFiltrationSpectralSequence` at `(p, s)` with
`p + 2s + m = 0`. -/
def rowFirstPageXIso {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (p : ℤ) (s m : ℕ) (hp : p + 2 * s + m = 0) :
    (K.rowFiltrationSpectralSequence.page 2).X (p, s) ≅
      (((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).homology m :=
  CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, s) s (s + 1) rfl rfl (p + s) rfl ≪≫
    cokernelToRowIso K s m (p + s) (by omega)

/-- Identification of the `E¹` page of `columnHomologicalSS K` at `(p, q)` (`p, q : ℕ`) with the
column homology `(K.X p).homology q`. -/
def columnHomologicalSSFirstPageXIso {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (p q : ℕ) :
    ((columnHomologicalSS K).page 1).X (p, q) ≅ (K.X p).homology q :=
  rowFirstPageXIso K.flip (-(q : ℤ) - 2 * p) p q (by omega)

/-- The `E¹` page of `columnHomologicalSS K` vanishes in negative columns `p < 0`. -/
lemma isZero_columnHomologicalSS_page_one_of_neg_fst {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) {p q : ℤ} (hp : p < 0) :
    IsZero (((columnHomologicalSS K).page 1).X (p, q)) :=
  K.flip.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg (-q - 2 * p) p hp

/-- The `E¹` page of `columnHomologicalSS K` vanishes in negative rows `q < 0`. -/
lemma isZero_columnHomologicalSS_page_one_of_neg_snd {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) {p q : ℤ} (hq : q < 0) :
    IsZero (((columnHomologicalSS K).page 1).X (p, q)) := by
  by_cases hp : p < 0
  · exact isZero_columnHomologicalSS_page_one_of_neg_fst K hp
  · obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' := ⟨p.toNat, by omega⟩
    exact K.flip.isZero_rowFiltrationSpectralSequence_page_two_X_of_pos (-q - 2 * p') p' (by omega)

/-- If every row of a first-quadrant bicomplex `K` has vanishing homology in all degrees `p ≤ D`,
then the homology of the total complex `Tot K` vanishes in all degrees `n ≤ D`. -/
theorem isZero_total_homology_of_rows_exact {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (D : ℕ)
    (hrow : ∀ (q p : ℕ), p ≤ D →
      IsZero ((((HomologicalComplex.eval C (down ℕ) q).mapHomologicalComplex (down ℕ)).obj
        K).homology p))
    (n : ℕ) (hn : n ≤ D) :
    IsZero ((K.total (down ℕ)).homology n) := by
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration)
  have hfilt : ∀ s : ℕ, s ≤ n + 1 → IsZero (X.abutmentFiltration s (-n)) := by
    intro s hs
    induction s with
    | zero => exact K.isZero_rowFiltration_abutmentFiltration (-n)
    | succ s ih =>
      have ih0 : IsZero (X.abutmentFiltration s (-n)) := ih (by omega)
      let r : ℤ := max (s + 2) (n + 3)
      have hrs : (s : ℤ) + 2 ≤ r := le_max_left _ _
      have hrn : (n : ℤ) + 3 ≤ r := le_max_right _ _
      have hr2 : (2 : ℤ) ≤ r := by omega
      have hpageR : IsZero ((K.rowFiltrationSpectralSequence.page r).X (-(n : ℤ) - s, s)) :=
        K.rowFiltrationSpectralSequence.isZero_page_X_of_le le_rfl
          ((hrow s (n - s) (by omega)).of_iso
            (K.rowFiltrationSpectralSequenceFirstPageXIso (-(n : ℤ) - s) s (n - s) (by omega)))
          r hr2
      have hEInf : IsZero (X.EInfty s (-n)) := by
        have h1 := K.rowFiltrationSpectralSequencePageXIsoEInfty r hr2 (-(n : ℤ) - s, s) hrs
          (by dsimp; omega)
        exact hpageR.of_iso (eqToIso (by dsimp; congr 1; omega) ≪≫ h1.symm)
      have hcok : IsZero (cokernel (X.abutmentFiltrationMap s (-n))) :=
        hEInf.of_iso (X.EInftyIsoCokernel s (-n)).symm
      exact hcok.of_iso ((cokernelIsoOfEq (ih0.eq_of_src _ _) ≪≫
        cokernelZeroIsoTarget (X := X.abutmentFiltration s (-n))
          (Y := X.abutmentFiltration (s + 1) (-n))).symm)
  have := K.isIso_rowFiltration_abutmentFiltrationι (n + 1) (-n) (by omega)
  exact ((hfilt (n + 1) le_rfl).of_iso (asIso (X.abutmentFiltrationι (n + 1) (-n))).symm).of_iso
    (K.rowFiltrationAbutmentIso n).symm

/-- If `H_{p₀ + q₀}(Tot K) = 0`, `p₀ < 2`, and all incoming `r ≥ 2` differentials into `(p₀, q₀)`
originate at zero `E²` terms, then `E²_{p₀, q₀} = 0`. -/
theorem isZero_columnHomologicalSS_page_two_of_abutment_zero {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) {p₀ q₀ : ℕ} (hp₀ : p₀ < 2)
    (habut : IsZero ((K.total (down ℕ)).homology (p₀ + q₀)))
    (hin : ∀ r : ℕ, 2 ≤ r → r ≤ q₀ + 1 →
      IsZero (((columnHomologicalSS K).page 2).X (p₀ + r, q₀ - r + 1))) :
    IsZero (((columnHomologicalSS K).page 2).X (p₀, q₀)) := by
  let E := columnHomologicalSS K
  have hneigh : ∀ s : ℤ, (2 : ℤ) ≤ s → ∀ pq' : ℤ × ℤ,
      (ComplexShape.up' (-s, s - 1)).Rel (p₀, q₀) pq' ∨
        (ComplexShape.up' (-s, s - 1)).Rel pq' (p₀, q₀) → IsZero ((E.page 2).X pq') := by
    intro s hs ⟨a, b⟩ hrel
    rcases hrel with hrel | hrel
    · simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq] at hrel
      exact E.isZero_page_X_of_le le_rfl
        (isZero_columnHomologicalSS_page_one_of_neg_fst K (by omega)) 2 (by omega)
    · simp only [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq] at hrel
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, s = r := ⟨s.toNat, by omega⟩
      by_cases hrq : r ≤ q₀ + 1
      · have hpq : (a, b) = ((p₀ : ℤ) + (r : ℤ), (q₀ : ℤ) - (r : ℤ) + 1) := by
          ext <;> dsimp <;> omega
        rw [hpq]; exact hin r (by omega) hrq
      · exact E.isZero_page_X_of_le le_rfl
          (isZero_columnHomologicalSS_page_one_of_neg_snd K (by omega)) 2 (by omega)
  let r' : ℤ := max (p₀ + 2) (q₀ + 3)
  have hr'p : (p₀ : ℤ) + 2 ≤ r' := le_max_left _ _
  have hr'q : (q₀ : ℤ) + 3 ≤ r' := le_max_right _ _
  have hr'2 : (2 : ℤ) ≤ r' := by omega
  have hsurv := E.pageXIsoOfLEOfIsZero (by omega) hneigh r' hr'2
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor K.flip.rowFiltration K.flip.monotone_rowFiltration)
  have hEInf_iso : (E.page r').X (p₀, q₀) ≅ X.EInfty p₀ (-((p₀ + q₀ : ℕ) : ℤ)) :=
    K.flip.rowFiltrationSpectralSequencePageXIsoEInfty (r' + 1) (by omega)
      (-(q₀ : ℤ) - 2 * p₀, p₀) (by dsimp; omega) (by dsimp; omega) ≪≫
      eqToIso (by dsimp; congr 1; omega)
  have habutX := habut.of_iso (K.columnFiltrationAbutmentIso (p₀ + q₀))
  have hfilt := IsZero.of_mono (X.abutmentFiltrationι (p₀ + 1) (-((p₀ + q₀ : ℕ) : ℤ))) habutX
  have hcok := IsZero.of_epi (cokernel.π (X.abutmentFiltrationMap p₀ (-((p₀ + q₀ : ℕ) : ℤ)))) hfilt
  exact ((hcok.of_iso (X.EInftyIsoCokernel p₀ (-((p₀ + q₀ : ℕ) : ℤ)))).of_iso hEInf_iso).of_iso
    hsurv.symm

/-- Chain map from row `s + 1` to row `s` of a first-quadrant bicomplex induced by the vertical
differentials `(K.X m).d (s + 1) s`. -/
def rowVertMap {C : Type*} [Category* C] [Preadditive C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    ((HomologicalComplex.eval C (down ℕ) (s + 1)).mapHomologicalComplex (down ℕ)).obj K ⟶
      ((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K where
  f m := (K.X m).d (s + 1) s
  comm' i j _ := ((K.d i j).comm (s + 1) s).symm

@[simp] lemma rowVertMap_f {C : Type*} [Category* C] [Preadditive C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s m : ℕ) :
    (rowVertMap K s).f m = (K.X m).d (s + 1) s := by rfl

private lemma spectralSequence_first_page_d_eq_nat {C : Type*} [Category* C] [Abelian C]
    (F : EInt ⥤ CochainComplex C ℤ) (p : ℤ) (s : ℕ)
    [Mono (F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (show (s : ℤ) = s from rfl)
      rfl)))]
    [Mono (F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
      (show ((s + 1 : ℕ) : ℤ) = (s + 1 : ℕ) from rfl) rfl)))] :
    ((CochainComplex.spectralSequence F).page 2).d (p, (s + 1 : ℕ)) (p + 2, (s : ℕ)) =
      (CochainComplex.spectralSequenceFirstPageXIsoCokernel F (p, (s + 1 : ℕ)) ((s + 1 : ℕ) : ℤ)
        (((s + 1 : ℕ) : ℤ) + 1) rfl rfl (p + (s + 1 : ℕ)) rfl).hom ≫
        (TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact
          (F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (show (s : ℤ) = s from rfl)
            rfl)))
          (F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
            (show ((s + 1 : ℕ) : ℤ) = (s + 1 : ℕ) from rfl) rfl)))).δ
            (p + (s + 1 : ℕ)) (p + (s + 1 : ℕ) + 1) rfl ≫
        (CochainComplex.spectralSequenceFirstPageXIsoCokernel F (p + 2, (s : ℕ)) (s : ℤ)
          ((s : ℤ) + 1) rfl rfl (p + (s + 1 : ℕ) + 1) (by omega)).inv := by
  have key := (Iso.eq_comp_inv _).2 <|
    CochainComplex.spectralObject_δ_comp_spectralObjectHIsoCokernel_hom F
      (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (show (s : ℤ) = s from rfl) rfl))
      (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
        (show ((s + 1 : ℕ) : ℤ) = (s + 1 : ℕ) from rfl) rfl))
      (p + (s + 1 : ℕ)) (p + (s + 1 : ℕ) + 1) rfl
  rw [Abelian.SpectralObject.spectralSequence_first_page_d_eq (CochainComplex.spectralObject F)
    Abelian.SpectralObject.coreE₂Cohomological (p, (s + 1 : ℕ)) (p + 2, (s : ℕ))
    (by simp [ComplexShape.up']) ((s : ℤ) : EInt) (((s + 1 : ℕ) : ℤ) : EInt)
    ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt) (by simp) rfl (by simp)
    (p + (s + 1 : ℕ)) (p + (s + 1 : ℕ) + 1) rfl, key,
    CochainComplex.spectralSequenceFirstPageXIsoCokernel_eq,
    CochainComplex.spectralSequenceFirstPageXIsoCokernel_eq, Iso.trans_hom, Iso.trans_inv,
    Category.assoc]
  congr 1; exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

private lemma hom_comm_XIsoOfEq {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} {X Y : HomologicalComplex C c} (φ : X ⟶ Y) {i j : ι} (h : i = j) :
    (X.XIsoOfEq h).hom ≫ φ.f j = φ.f i ≫ (Y.XIsoOfEq h).hom := by subst h; simp

private lemma extendXIso_inv_comp_XIsoOfEq_hom {C : Type*} [Category* C] [HasZeroObject C]
    [HasZeroMorphisms C] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (e : c.Embedding c') {j : ι} {i₁ i₂ : ι'}
    (h₁ : e.f j = i₁) (h₂ : i₁ = i₂) :
    (K.extendXIso e h₁).inv ≫ ((K.extend e).XIsoOfEq h₂).hom =
      (K.extendXIso e (h₁.trans h₂)).inv := by subst h₂; simp

private lemma hc_apply_eq {k : Type u} [CommRing k] {A B : ModuleCat.{u} k}
    {f g : A ⟶ B} (h : f = g) (x : A) : f.hom x = g.hom x := congrArg (fun φ => φ.hom x) h

private lemma hc_f_apply_eq {k : Type u} [CommRing k] {ι : Type*} {c : ComplexShape ι}
    {X Y : HomologicalComplex (ModuleCat.{u} k) c} {f g : X ⟶ Y} (h : f = g) (i : ι)
    (x : X.X i) : (f.f i).hom x = (g.f i).hom x := congrArg (fun φ => (φ.f i).hom x) h

private lemma subobject_mapIso_eqToIso_hom_arrow {C : Type*} [Category* C] {X : C}
    {A B : Subobject X} (h : A = B) :
    (Subobject.underlying.mapIso (eqToIso h)).hom ≫ B.arrow = A.arrow := by subst h; simp

private lemma subobject_mapIso_eqToIso_inv_arrow {C : Type*} [Category* C] {X : C}
    {A B : Subobject X} (h : A = B) :
    (Subobject.underlying.mapIso (eqToIso h)).inv ≫ A.arrow = B.arrow := by subst h; simp

private def filtObjIso {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (q : ℤ) :
    (CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration).obj (q : EInt) ≅
      (K.rowFiltration q : CochainComplex C ℤ) :=
  CochainComplex.filtrationFunctorObjIso K.rowFiltration K.monotone_rowFiltration (q : EInt) ≪≫
    Subobject.underlying.mapIso (eqToIso (CochainComplex.filtrationEInt_coe K.rowFiltration q))

private lemma cokernelToRowIso_homologyπ {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (r m : ℕ) (a : ℤ)
    (ha : a = -((m + r : ℕ) : ℤ)) :
    (cokernel (filtMap K r)).homologyπ a ≫ (cokernelToRowIso K r m a ha).hom =
      (cokernelToRowCycIso K r m a ha).hom ≫ (rowComplex K r).homologyπ m := by
  simp only [cokernelToRowIso, cokernelToRowCycIso, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.cyclesMapIso_hom,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc, homologyπ_totalRowHomIso_hom,
    Category.assoc]

private lemma cokernelToRowCycIso_inv_iCycles {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (r m : ℕ) (a : ℤ)
    (ha : a = -((m + r : ℕ) : ℤ)) :
    (cokernelToRowCycIso K r m a ha).inv ≫ (cokernel (filtMap K r)).iCycles a ≫
      (K.rowFiltrationGradedIso r).hom.f a =
      (rowComplex K r).iCycles m ≫ (K.totalRowXIso r m).inv ≫
        ((K.totalRow r).extendXIso embeddingDownNat (i := m + r) (by simp)).inv ≫
        (((K.totalRow r).extend embeddingDownNat).XIsoOfEq ha.symm).hom := by
  simp only [cokernelToRowCycIso, Iso.trans_inv, Category.assoc,
    HomologicalComplex.cyclesMapIso_inv, HomologicalComplex.cyclesMap_i_assoc]
  have hinv := congrArg (fun φ => φ.f a) (K.rowFiltrationGradedIso r).inv_hom_id
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hinv
  rw [hinv, Category.comp_id, HomologicalComplex.extendCyclesIso_inv_iCycles,
    totalRowCycIso_inv_iCycles_assoc]
  congr 1; congr 1
  exact (extendXIso_inv_comp_XIsoOfEq_hom (K.totalRow r) embeddingDownNat (by simp) ha.symm).symm

private lemma rowFiltration_proj_lift {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (r m : ℕ)
    (g : (K.X m).X r ⟶ (K.rowFiltration ((r : ℤ) + 1) : CochainComplex _ ℤ).X (-(m + r : ℕ)))
    (hg : g ≫ (K.rowFiltration ((r : ℤ) + 1)).arrow.f (-(m + r : ℕ)) =
      K.ιTotal (down ℕ) m r (m + r) rfl ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv) :
    g ≫ (filtObjIso K ((r : ℤ) + 1)).inv.f (-(m + r : ℕ)) ≫
      (cokernel.π (filtMap K r)).f (-(m + r : ℕ)) ≫
      (K.rowFiltrationGradedIso r).hom.f (-(m + r : ℕ)) =
    (K.totalRowXIso r m).inv ≫
      ((K.totalRow r).extendXIso embeddingDownNat (i := m + r) (by simp)).inv := by
  have : Mono (K.totalRowι r) := (K.totalRowShortComplex_shortExact r).mono_f
  have : Mono (HomologicalComplex.extendMap (K.totalRowι r) embeddingDownNat) :=
    ((K.totalRowShortComplex_shortExact r).extend embeddingDownNat).mono_f
  rw [← cancel_mono ((HomologicalComplex.extendMap (K.totalRowι r) embeddingDownNat).f
    (-(m + r : ℕ)))]
  simp only [Category.assoc]
  have hπ := congrArg (fun φ => φ.f (-(m + r : ℕ))) (K.π_rowFiltrationGradedIso_hom_totalRowι r)
  simp only [HomologicalComplex.comp_f] at hπ
  rw [hπ]
  have hfa : (filtObjIso K ((r : ℤ) + 1)).inv.f (-(m + r : ℕ)) ≫
      (CochainComplex.filtrationFunctorObjIso K.rowFiltration K.monotone_rowFiltration
        (((r : ℤ) + 1 : ℤ) : EInt)).hom.f (-(m + r : ℕ)) ≫
      (CochainComplex.filtrationEInt K.rowFiltration
        (((r : ℤ) + 1 : ℤ) : EInt)).arrow.f (-(m + r : ℕ)) =
      (K.rowFiltration ((r : ℤ) + 1)).arrow.f (-(m + r : ℕ)) := by
    have h := congrArg (fun φ => φ.f (-(m + r : ℕ))) (show (filtObjIso K ((r : ℤ) + 1)).inv ≫
      (CochainComplex.filtrationFunctorObjIso K.rowFiltration K.monotone_rowFiltration
        (((r : ℤ) + 1 : ℤ) : EInt)).hom ≫
      (CochainComplex.filtrationEInt K.rowFiltration (((r : ℤ) + 1 : ℤ) : EInt)).arrow =
      (K.rowFiltration ((r : ℤ) + 1)).arrow by
      simp only [filtObjIso, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
      exact subobject_mapIso_eqToIso_inv_arrow
        (CochainComplex.filtrationEInt_coe K.rowFiltration ((r : ℤ) + 1)))
    simpa only [HomologicalComplex.comp_f] using h
  rw [reassoc_of% hfa, reassoc_of% hg,
    HomologicalComplex.extendMap_f _ embeddingDownNat (i := m + r) (i' := -(m + r : ℕ)) (by simp),
    HomologicalComplex.extendMap_f _ embeddingDownNat (i := m + r) (i' := -(m + r : ℕ)) (by simp),
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, K.ιTotal_toTotalRowsGE_f_assoc r m r (m + r)
      le_rfl rfl, K.totalRowXIso_inv_totalRowι_f_assoc r m]

private lemma rowFiltration_gradedIso_apply {k : Type u} [CommRing k]
    (K : HomologicalComplex₂ (ModuleCat.{u} k) (down ℕ) (down ℕ)) (r m : ℕ) (a : ℤ)
    (ha : a = -((m + r : ℕ) : ℤ))
    (g : (K.X m).X r ⟶ (K.rowFiltration ((r : ℤ) + 1) : CochainComplex _ ℤ).X (-(m + r : ℕ)))
    (hg : g ≫ (K.rowFiltration ((r : ℤ) + 1)).arrow.f (-(m + r : ℕ)) =
      K.ιTotal (down ℕ) m r (m + r) rfl ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv)
    (v : (K.X m).X r) :
    ((K.rowFiltrationGradedIso r).hom.f a).hom
      (((cokernel.π (filtMap K r)).f a).hom
        ((((CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration).obj
          (((r : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq ha.symm).hom.hom
          (((filtObjIso K ((r : ℤ) + 1)).inv.f (-(m + r : ℕ))).hom (g.hom v)))) =
      (((K.totalRow r).extend embeddingDownNat).XIsoOfEq ha.symm).hom.hom
        ((((K.totalRow r).extendXIso embeddingDownNat (i := m + r) (by simp)).inv.hom)
          ((K.totalRowXIso r m).inv.hom v)) := by
  let F := CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration
  change (((F.obj _).XIsoOfEq ha.symm).hom ≫
    (cokernel.π (filtMap K r) ≫ (K.rowFiltrationGradedIso r).hom).f a).hom _ = _
  rw [hc_apply_eq (hom_comm_XIsoOfEq (cokernel.π (filtMap K r) ≫
    (K.rowFiltrationGradedIso r).hom) ha.symm)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1; exact hc_apply_eq (rowFiltration_proj_lift K r m g hg) v

private lemma rowFiltration_diff_eq {k : Type u} [CommRing k]
    (K : HomologicalComplex₂ (ModuleCat.{u} k) (down ℕ) (down ℕ))
    (s m : ℕ) (a : ℤ) (ha₁ : a = -((m + (s + 1) : ℕ) : ℤ))
    (g₁ : (K.X m).X (s + 1) ⟶
      (K.rowFiltration (((s + 1 : ℕ) : ℤ) + 1) : CochainComplex _ ℤ).X (-(m + (s + 1) : ℕ)))
    (hg₁ : g₁ ≫ (K.rowFiltration (((s + 1 : ℕ) : ℤ) + 1)).arrow.f (-(m + (s + 1) : ℕ)) =
      K.ιTotal (down ℕ) m (s + 1) (m + (s + 1)) rfl ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv)
    (g₀ : (K.X m).X s ⟶ (K.rowFiltration ((s : ℤ) + 1) : CochainComplex _ ℤ).X (-(m + s : ℕ)))
    (hg₀ : g₀ ≫ (K.rowFiltration ((s : ℤ) + 1)).arrow.f (-(m + s : ℕ)) =
      K.ιTotal (down ℕ) m s (m + s) rfl ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv)
    (x : (K.X m).X (s + 1)) (hx : ∀ l, ((K.d m l).f (s + 1)).hom x = 0) :
    let F := CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration
    let y : (K.X m).X s := ((-1 : ℤ) ^ m) • ((K.X m).d (s + 1) s).hom x
    ((filtMap K (s + 1)).f (a + 1)).hom
      (((F.obj (((s : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq
        (show -((m + s : ℕ) : ℤ) = a + 1 by omega)).hom.hom
        (((filtObjIso K ((s : ℤ) + 1)).inv.f (-(m + s : ℕ))).hom (g₀.hom y))) =
      ((F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).d a (a + 1)).hom
        (((F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq ha₁.symm).hom.hom
          (((filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).inv.f (-(m + (s + 1) : ℕ))).hom
            (g₁.hom x))) := by
  intro F y
  have ha₀ : a + 1 = -((m + s : ℕ) : ℤ) := by omega
  let arr : F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt) ⟶
      (K.total (down ℕ)).extend embeddingDownNat :=
    (filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).hom ≫ (K.rowFiltration (((s + 1 : ℕ) : ℤ) + 1)).arrow
  have : Mono arr := inferInstance
  apply (ModuleCat.mono_iff_injective (arr.f (a + 1))).1 inferInstance
  have hf₁_arr : filtMap K (s + 1) ≫ arr =
      (filtObjIso K ((s : ℤ) + 1)).hom ≫ (K.rowFiltration ((s : ℤ) + 1)).arrow := by
    dsimp only [arr, filtObjIso]
    simp only [Iso.trans_hom, Category.assoc]
    rw [subobject_mapIso_eqToIso_hom_arrow
        (CochainComplex.filtrationEInt_coe K.rowFiltration (((s + 1 : ℕ) : ℤ) + 1)),
      subobject_mapIso_eqToIso_hom_arrow
        (CochainComplex.filtrationEInt_coe K.rowFiltration ((s : ℤ) + 1)),
      reassoc_of% (CochainComplex.filtrationFunctor_map_comp_objIso_hom K.rowFiltration
        K.monotone_rowFiltration _), Subobject.ofLE_arrow]
    congr 1
  have hlhs : (arr.f (a + 1)).hom (((filtMap K (s + 1)).f (a + 1)).hom
      (((F.obj (((s : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq ha₀.symm).hom.hom
        (((filtObjIso K ((s : ℤ) + 1)).inv.f (-(m + s : ℕ))).hom (g₀.hom y)))) =
      (((K.total (down ℕ)).extend embeddingDownNat).XIsoOfEq ha₀.symm).hom.hom
        ((((K.total (down ℕ)).extendXIso embeddingDownNat (i := m + s) (by simp)).inv.hom)
          ((K.ιTotal (down ℕ) m s (m + s) rfl).hom y)) := by
    change ((filtMap K (s + 1) ≫ arr).f (a + 1)).hom _ = _
    rw [hc_f_apply_eq hf₁_arr]
    change (((F.obj _).XIsoOfEq ha₀.symm).hom ≫
      ((filtObjIso K ((s : ℤ) + 1)).hom ≫
        (K.rowFiltration ((s : ℤ) + 1)).arrow).f (a + 1)).hom _ = _
    rw [hc_apply_eq (hom_comm_XIsoOfEq
      ((filtObjIso K ((s : ℤ) + 1)).hom ≫ (K.rowFiltration ((s : ℤ) + 1)).arrow) ha₀.symm)]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]; congr 1
    change ((K.rowFiltration ((s : ℤ) + 1)).arrow.f (-(m + s : ℕ))).hom
      ((((filtObjIso K ((s : ℤ) + 1)).inv ≫ (filtObjIso K ((s : ℤ) + 1)).hom).f
        (-(m + s : ℕ))).hom (g₀.hom y)) = _
    rw [(filtObjIso K ((s : ℤ) + 1)).inv_hom_id]; exact hc_apply_eq hg₀ y
  have hrhs : (arr.f (a + 1)).hom
      (((F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).d a (a + 1)).hom
        (((F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq ha₁.symm).hom.hom
          (((filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).inv.f (-(m + (s + 1) : ℕ))).hom
            (g₁.hom x)))) =
      (((K.total (down ℕ)).extend embeddingDownNat).XIsoOfEq ha₀.symm).hom.hom
        ((((K.total (down ℕ)).extendXIso embeddingDownNat (i := m + s) (by simp)).inv.hom)
          ((K.ιTotal (down ℕ) m s (m + s) rfl).hom y)) := by
    rw [← HomologicalComplex.Hom.comm_apply arr]
    have hs_img : (arr.f a).hom
        (((F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq ha₁.symm).hom.hom
          (((filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).inv.f (-(m + (s + 1) : ℕ))).hom
            (g₁.hom x))) =
        (((K.total (down ℕ)).extend embeddingDownNat).XIsoOfEq ha₁.symm).hom.hom
          ((((K.total (down ℕ)).extendXIso embeddingDownNat (i := m + (s + 1)) (by simp)).inv.hom)
            ((K.ιTotal (down ℕ) m (s + 1) (m + (s + 1)) rfl).hom x)) := by
      change (((F.obj _).XIsoOfEq ha₁.symm).hom ≫ arr.f a).hom _ = _
      rw [hc_apply_eq (hom_comm_XIsoOfEq arr ha₁.symm)]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]; congr 1
      change ((K.rowFiltration (((s + 1 : ℕ) : ℤ) + 1)).arrow.f (-(m + (s + 1) : ℕ))).hom
        ((((filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).inv ≫
          (filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).hom).f (-(m + (s + 1) : ℕ))).hom
          (g₁.hom x)) = _
      rw [(filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).inv_hom_id]; exact hc_apply_eq hg₁ x
    rw [hs_img]
    have hd_eq : (((K.total (down ℕ)).extend embeddingDownNat).XIsoOfEq ha₁.symm).hom ≫
        ((K.total (down ℕ)).extend embeddingDownNat).d a (a + 1) =
        ((K.total (down ℕ)).extend embeddingDownNat).d (-(m + (s + 1) : ℕ)) (-(m + s : ℕ)) ≫
          (((K.total (down ℕ)).extend embeddingDownNat).XIsoOfEq ha₀.symm).hom := by
      simp [HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_d]
    change ((((K.total (down ℕ)).extend embeddingDownNat).XIsoOfEq ha₁.symm).hom ≫
      ((K.total (down ℕ)).extend embeddingDownNat).d a (a + 1)).hom _ = _
    rw [hc_apply_eq hd_eq]; simp only [ModuleCat.hom_comp, LinearMap.comp_apply]; congr 1
    have hext_eq : ((K.total (down ℕ)).extendXIso embeddingDownNat (i := m + (s + 1))
          (by simp)).inv ≫
        ((K.total (down ℕ)).extend embeddingDownNat).d (-(m + (s + 1) : ℕ)) (-(m + s : ℕ)) =
        (K.total (down ℕ)).d (m + (s + 1)) (m + s) ≫
          ((K.total (down ℕ)).extendXIso embeddingDownNat (i := m + s) (by simp)).inv := by
      rw [(K.total (down ℕ)).extend_d_eq embeddingDownNat (i := m + (s + 1)) (j := m + s)
        (i' := -(m + (s + 1) : ℕ)) (j' := -(m + s : ℕ)) (by simp) (by simp), Iso.inv_hom_id_assoc]
    change (((K.total (down ℕ)).extendXIso embeddingDownNat (i := m + (s + 1)) (by simp)).inv ≫
      ((K.total (down ℕ)).extend embeddingDownNat).d (-(m + (s + 1) : ℕ)) (-(m + s : ℕ))).hom _ = _
    rw [hc_apply_eq hext_eq]; simp only [ModuleCat.hom_comp, LinearMap.comp_apply]; congr 1
    have hdtot : K.ιTotal (down ℕ) m (s + 1) (m + (s + 1)) rfl ≫
          (K.total (down ℕ)).d (m + (s + 1)) (m + s) =
        K.d₁ (down ℕ) m (s + 1) (m + s) + K.d₂ (down ℕ) m (s + 1) (m + s) := by
      rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
        HomologicalComplex₂.ι_D₂]
    change (K.ιTotal (down ℕ) m (s + 1) (m + (s + 1)) rfl ≫
      (K.total (down ℕ)).d (m + (s + 1)) (m + s)).hom x = _
    rw [hc_apply_eq hdtot, ModuleCat.hom_add, LinearMap.add_apply]
    have hd1_zero : (K.d₁ (down ℕ) m (s + 1) (m + s)).hom x = 0 := by
      rcases m with _ | m'
      · rw [K.d₁_eq_zero (down ℕ) 0 (s + 1) (0 + s) (by simp)]; rfl
      · rw [K.d₁_eq (down ℕ) (ComplexShape.down_mk (m' + 1) m' rfl) (s + 1) (m' + 1 + s)
          (by simp; omega),
          show ComplexShape.ε₁ (down ℕ) (down ℕ) (down ℕ) (m' + 1, s + 1) = 1 from rfl, one_smul]
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]; rw [hx m', map_zero]
    rw [hd1_zero, zero_add, K.d₂_eq (down ℕ) m (ComplexShape.down_mk (s + 1) s rfl) (m + s) rfl,
      show ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (m, s + 1) = (-1 : ℤˣ) ^ m from rfl]
    simp only [Units.smul_def, ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.smul_apply,
      LinearMap.comp_apply, y, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_zsmul]
  exact hlhs.trans hrhs.symm

/-- **First differential of the row-filtration spectral sequence of a first-quadrant bicomplex of
modules.** Under `rowFirstPageXIso`, `d¹ : (p, s + 1) ⟶ (p + 2, s)` is
`(-1)^m • H_m(rowVertMap K s)`. -/
theorem rowFirstPageXIso_page_two_d {k : Type u} [CommRing k]
    (K : HomologicalComplex₂ (ModuleCat.{u} k) (down ℕ) (down ℕ))
    (p : ℤ) (s m : ℕ) (hp : p + 2 * (s + 1 : ℕ) + m = 0) :
    (rowFirstPageXIso K p (s + 1) m hp).inv ≫
      (K.rowFiltrationSpectralSequence.page 2).d (p, (s + 1 : ℕ)) (p + 2, (s : ℕ)) ≫
      (rowFirstPageXIso K (p + 2) s m (by omega)).hom =
    ((-1 : ℤ) ^ m) • HomologicalComplex.homologyMap (rowVertMap K s) m := by
  let F := CochainComplex.filtrationFunctor K.rowFiltration K.monotone_rowFiltration
  have hn₁ : p + (s + 1 : ℕ) = -((m + (s + 1) : ℕ) : ℤ) := by omega
  have hn₀ : p + (s + 1 : ℕ) + 1 = -((m + s : ℕ) : ℤ) := by omega
  have hcomp_eq : (rowFirstPageXIso K p (s + 1) m hp).inv ≫
      (K.rowFiltrationSpectralSequence.page 2).d (p, (s + 1 : ℕ)) (p + 2, (s : ℕ)) ≫
      (rowFirstPageXIso K (p + 2) s m (by omega)).hom =
      (cokernelToRowIso K (s + 1) m (p + (s + 1 : ℕ)) hn₁).inv ≫
        (TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact
          (filtMap K s) (filtMap K (s + 1))).δ (p + (s + 1 : ℕ)) (p + (s + 1 : ℕ) + 1) rfl ≫
        (cokernelToRowIso K s m (p + (s + 1 : ℕ) + 1) hn₀).hom := by
    rw [spectralSequence_first_page_d_eq_nat F p s]
    simp only [rowFirstPageXIso, Iso.trans_inv, Iso.trans_hom, Category.assoc]
    dsimp only [F]; rw [Iso.inv_hom_id_assoc]; congr 1
    have hsub : ∀ (a : ℤ) (ha : a = (p + 2, (s : ℤ)).1 + (p + 2, (s : ℤ)).2)
        (h1 : a = -((m + s : ℕ) : ℤ)),
        (CochainComplex.spectralSequenceFirstPageXIsoCokernel F (p + 2, (s : ℕ))
          (s : ℤ) ((s : ℤ) + 1) rfl rfl a ha).inv ≫
        (CochainComplex.spectralSequenceFirstPageXIsoCokernel F (p + 2, (s : ℕ))
          (s : ℤ) ((s : ℤ) + 1) rfl rfl (p + 2 + (s : ℤ)) rfl).hom ≫
        (cokernelToRowIso K s m (p + 2 + (s : ℤ)) (by omega)).hom =
        (cokernelToRowIso K s m a h1).hom := by rintro _ rfl _; simp
    exact congrArg (_ ≫ ·) (hsub (p + (s + 1 : ℕ) + 1) (by dsimp; omega) hn₀)
  rw [hcomp_eq, ← cancel_epi ((rowComplex K (s + 1)).homologyπ m)]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  set x : (K.X m).X (s + 1) := ((rowComplex K (s + 1)).iCycles m).hom z
  have hx : ∀ l, ((K.d m l).f (s + 1)).hom x = 0 := fun l =>
    (rowComplex K (s + 1)).moduleCat_d_iCycles_apply m l z
  obtain ⟨g₁, hg₁⟩ := K.exists_lift_ιTotal_rowFiltration (((s + 1 : ℕ) : ℤ) + 1) m (s + 1)
    (m + (s + 1)) (by omega) rfl
  obtain ⟨g₀, hg₀⟩ := K.exists_lift_ιTotal_rowFiltration ((s : ℤ) + 1) m s (m + s) (by omega) rfl
  let y : (K.X m).X s := ((-1 : ℤ) ^ m) • ((K.X m).d (s + 1) s).hom x
  let s_elem : (F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).X (p + (s + 1 : ℕ)) :=
    ((F.obj ((((s + 1 : ℕ) : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq hn₁.symm).hom.hom
      (((filtObjIso K (((s + 1 : ℕ) : ℤ) + 1)).inv.f (-(m + (s + 1) : ℕ))).hom (g₁.hom x))
  let t_elem : (F.obj (((s : ℤ) + 1 : ℤ) : EInt)).X (p + (s + 1 : ℕ) + 1) :=
    ((F.obj (((s : ℤ) + 1 : ℤ) : EInt)).XIsoOfEq hn₀.symm).hom.hom
      (((filtObjIso K ((s : ℤ) + 1)).inv.f (-(m + s : ℕ))).hom (g₀.hom y))
  have hst := rowFiltration_diff_eq K s m (p + (s + 1 : ℕ)) hn₁ g₁ hg₁ g₀ hg₀ x hx
  let x_cok : (cokernel (filtMap K (s + 1))).X (p + (s + 1 : ℕ)) :=
    ((cokernel.π (filtMap K (s + 1))).f (p + (s + 1 : ℕ))).hom s_elem
  have hgr₁ := rowFiltration_gradedIso_apply K (s + 1) m (p + (s + 1 : ℕ)) hn₁ g₁ hg₁ x
  set c₁ := (cokernelToRowCycIso K (s + 1) m (p + (s + 1 : ℕ)) hn₁).inv z
  have hz_lift : ((cokernelToRowIso K (s + 1) m (p + (s + 1 : ℕ)) hn₁).inv).hom
      (((rowComplex K (s + 1)).homologyπ m).hom z) =
      ((cokernel (filtMap K (s + 1))).homologyπ (p + (s + 1 : ℕ))).hom c₁ :=
    hc_apply_eq (by
      rw [Iso.comp_inv_eq, Category.assoc,
        cokernelToRowIso_homologyπ K (s + 1) m (p + (s + 1 : ℕ)) hn₁, Iso.inv_hom_id_assoc]) z
  have hc₁_val : ((cokernel (filtMap K (s + 1))).iCycles (p + (s + 1 : ℕ))).hom c₁ = x_cok := by
    apply (ModuleCat.mono_iff_injective ((K.rowFiltrationGradedIso (s + 1)).hom.f _)).1
      inferInstance
    exact (hc_apply_eq (cokernelToRowCycIso_inv_iCycles K (s + 1) m (p + (s + 1 : ℕ)) hn₁) z).trans
      hgr₁.symm
  have hx_cyc : ((cokernel (filtMap K (s + 1))).d (p + (s + 1 : ℕ)) (p + (s + 1 : ℕ) + 1)).hom
      x_cok = 0 := by
    rw [← hc₁_val]; exact (cokernel (filtMap K (s + 1))).moduleCat_d_iCycles_apply _ _ c₁
  have hc₁_eq : c₁ = (cokernel (filtMap K (s + 1))).moduleCatCyclesMk x_cok (p + (s + 1 : ℕ) + 1)
      (by simp) hx_cyc :=
    (cokernel (filtMap K (s + 1))).moduleCat_iCycles_injective _ (hc₁_val.trans
      (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm)
  obtain ⟨hc₀, hδ⟩ := TauCeti.exists_δ_kernelCokernelSequence_L₃_eq
    (filtMap K s) (filtMap K (s + 1)) (p + (s + 1 : ℕ)) s_elem t_elem hst x_cok hx_cyc rfl
  change ((cokernelToRowIso K s m (p + (s + 1 : ℕ) + 1) hn₀).hom).hom
    (((TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact
      (filtMap K s) (filtMap K (s + 1))).δ (p + (s + 1 : ℕ)) (p + (s + 1 : ℕ) + 1) rfl).hom
      (((cokernelToRowIso K (s + 1) m (p + (s + 1 : ℕ)) hn₁).inv).hom
        (((rowComplex K (s + 1)).homologyπ m).hom z))) =
    (((-1 : ℤ) ^ m) • HomologicalComplex.homologyMap (rowVertMap K s) m).hom
      (((rowComplex K (s + 1)).homologyπ m).hom z)
  rw [hz_lift, hc₁_eq, hδ]
  change (((cokernel (filtMap K s)).homologyπ (p + (s + 1 : ℕ) + 1) ≫
    (cokernelToRowIso K s m (p + (s + 1 : ℕ) + 1) hn₀).hom).hom _) = _
  rw [hc_apply_eq (cokernelToRowIso_homologyπ K s m (p + (s + 1 : ℕ) + 1) hn₀),
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    HomologicalComplex.moduleCat_homologyMap_homologyπ, ← map_zsmul]
  congr 1
  apply (ModuleCat.mono_iff_injective (cokernelToRowCycIso K s m (p + (s + 1 : ℕ) + 1) hn₀).inv).1
    inferInstance
  apply (ModuleCat.mono_iff_injective ((cokernel (filtMap K s)).iCycles (p + (s + 1 : ℕ) + 1))).1
    inferInstance
  apply (ModuleCat.mono_iff_injective ((K.rowFiltrationGradedIso s).hom.f _)).1 inferInstance
  have hcyc_rhs : ((rowComplex K s).iCycles m).hom (((-1 : ℤ) ^ m) •
      HomologicalComplex.cyclesMap (rowVertMap K s) m z) = y := by
    rw [map_zsmul, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]; rfl
  change (((cokernelToRowCycIso K s m (p + (s + 1 : ℕ) + 1) hn₀).hom ≫
    (cokernelToRowCycIso K s m (p + (s + 1 : ℕ) + 1) hn₀).inv).hom _ |>
    ((cokernel (filtMap K s)).iCycles (p + (s + 1 : ℕ) + 1)).hom |>
    ((K.rowFiltrationGradedIso s).hom.f (p + (s + 1 : ℕ) + 1)).hom) =
    (((cokernelToRowCycIso K s m (p + (s + 1 : ℕ) + 1) hn₀).inv ≫
      (cokernel (filtMap K s)).iCycles (p + (s + 1 : ℕ) + 1) ≫
      (K.rowFiltrationGradedIso s).hom.f (p + (s + 1 : ℕ) + 1)).hom _)
  rw [(cokernelToRowCycIso K s m (p + (s + 1 : ℕ) + 1) hn₀).hom_inv_id, ModuleCat.hom_id,
    LinearMap.id_apply, HomologicalComplex.iCycles_moduleCatCyclesMk,
    hc_apply_eq (cokernelToRowCycIso_inv_iCycles K s m (p + (s + 1 : ℕ) + 1) hn₀),
    ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hcyc_rhs]
  exact rowFiltration_gradedIso_apply K s m (p + (s + 1 : ℕ) + 1) hn₀ g₀ hg₀ y

/-- **First differential of `columnHomologicalSS K` for a first-quadrant bicomplex of modules.**
Under `columnHomologicalSSFirstPageXIso`, `d¹ : E¹_{p + 1, q} ⟶ E¹_{p, q}` is
`(-1)^q • H_q(K.d (p + 1) p)`. -/
theorem columnHomologicalSS_page_one_d {k : Type u} [CommRing k]
    (K : HomologicalComplex₂ (ModuleCat.{u} k) (down ℕ) (down ℕ)) (p q : ℕ) :
    (columnHomologicalSSFirstPageXIso K (p + 1) q).inv ≫
      ((columnHomologicalSS K).page 1).d ((p + 1 : ℕ), (q : ℕ)) ((p : ℕ), (q : ℕ)) ≫
      (columnHomologicalSSFirstPageXIso K p q).hom =
    ((-1 : ℤ) ^ q) • HomologicalComplex.homologyMap (K.d (p + 1) p) q := by
  have hflip := rowFirstPageXIso_page_two_d K.flip (-(q : ℤ) - 2 * (p + 1 : ℕ)) p q (by omega)
  have aux : ∀ (a : ℤ) (ha : a + 2 * (p : ℕ) + (q : ℕ) = 0)
      (h : (-(q : ℤ) - 2 * (p + 1 : ℕ)) + 2 = a),
      (rowFirstPageXIso K.flip (-(q : ℤ) - 2 * (p + 1 : ℕ)) (p + 1) q (by omega)).inv ≫
        (K.flip.rowFiltrationSpectralSequence.page 2).d
          (-(q : ℤ) - 2 * (p + 1 : ℕ), (p + 1 : ℕ)) (a, (p : ℕ)) ≫
        (rowFirstPageXIso K.flip a p q ha).hom =
      ((-1 : ℤ) ^ q) • HomologicalComplex.homologyMap (rowVertMap K.flip p) q := by
    rintro _ ha rfl; exact hflip
  exact aux (-(q : ℤ) - 2 * (p : ℕ)) (by omega) (by omega)

end PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage
