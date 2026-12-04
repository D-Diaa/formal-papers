/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BicomplexSpectralNaturality

import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologySequence
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.FirstPage

/-!
# First-Page Vertical Differential `d¹` of a First-Quadrant Bicomplex

For any first-quadrant bicomplex `K : HomologicalComplex₂ C (down ℕ) (down ℕ)` in an abelian
category `C`, this module identifies the first-page differential
`d¹ : E²_{-k-2(s+1), s+1} → E²_{-k-2s, s}` of the row-filtration spectral sequence
`bicomplexRowSS K` with `ε₂(k, s + 1) • H_k(rowVertDiff K s)`, where `rowVertDiff K s` is the
vertical differential chain map from row `s + 1` to row `s`.

## Main definitions

* `rowVertDiff`: vertical differential chain map
  between consecutive rows of a first-quadrant bicomplex.

## Main results

* `bicomplexRow_pageTwo_d_eq`: identification of `d¹`
  under `bicomplexRowFirstPageXIso` with `ε₂(k, s + 1) • H_k(rowVertDiff K s)`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.6.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 2.15.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open ComplexShape (down up embeddingDownNat embeddingDownNatAdd embeddingDownNatAdd_f)
open Abelian.SpectralObject

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section FirstPageDifferential

variable {C : Type*} [Category* C] [Abelian C]

/-- The vertical differential chain map `row (s + 1) ⟶ row s` of a first-quadrant bicomplex `K`. -/
def rowVertDiff (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    (((eval C (down ℕ) (s + 1)).mapHomologicalComplex (down ℕ)).obj K) ⟶
      (((eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K) where
  f p := (K.X p).d (s + 1) s
  comm' p p' _ := ((K.d p p').comm (s + 1) s).symm

@[simp]
theorem rowVertDiff_f (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s p : ℕ) :
    (rowVertDiff K s).f p = (K.X p).d (s + 1) s := by rfl

private theorem exists_rowCyclesIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (t k : ℕ) :
    ∃ e : (K.totalRow t).cycles (k + t) ≅
        (((eval C (down ℕ) t).mapHomologicalComplex (down ℕ)).obj K).cycles k,
      e.inv ≫ (K.totalRow t).iCycles (k + t) =
        (((eval C (down ℕ) t).mapHomologicalComplex (down ℕ)).obj K).iCycles k ≫
          (rowXIso K t k).inv ∧
      (((eval C (down ℕ) t).mapHomologicalComplex (down ℕ)).obj K).homologyπ k ≫
        (rowHomologyIso K t k).inv = e.inv ≫ (K.totalRow t).homologyπ (k + t) := by
  induction t generalizing K with
  | zero => refine ⟨Iso.refl _, by simp [rowXIso_zero], by simp [rowHomologyIso_zero]⟩
  | succ t ih =>
    obtain ⟨e', hi', hπ'⟩ := ih K.rowsSucc
    let eExt := (K.rowsSucc.totalRow t).extendCyclesIso (embeddingDownNatAdd 1)
      (show (embeddingDownNatAdd 1).f (k + t) = k + (t + 1) by
        simp
        omega)
    refine ⟨eExt ≪≫ e', ?_, ?_⟩
    · simp only [Iso.trans_inv, Category.assoc, eExt, extendCyclesIso_inv_iCycles,
        reassoc_of% hi', rowXIso_succ]
      rfl
    · simp only [Iso.trans_inv, rowHomologyIso_succ, Category.assoc, eExt]
      change (((eval C (down ℕ) t).mapHomologicalComplex (down ℕ)).obj K.rowsSucc).homologyπ k ≫
          (rowHomologyIso K.rowsSucc t k).inv ≫
            ((K.rowsSucc.totalRow t).extendHomologyIso (embeddingDownNatAdd 1)
              (show (embeddingDownNatAdd 1).f (k + t) = k + (t + 1) by
        simp
        omega)).inv = _
      rw [reassoc_of% hπ', homologyπ_extendHomologyIso_inv]

private theorem eqToHom_comp_f {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
    (f : K ⟶ L) {i j : ι} (h : i = j) :
    eqToHom (congrArg K.X h) ≫ f.f j = f.f i ≫ eqToHom (congrArg L.X h) := by
  subst h
  simp

private theorem extendXIso_inv_eqToHom {K : ChainComplex C ℕ} {i : ℕ} {j₁ j₂ : ℤ}
    (h₁ : embeddingDownNat.f i = j₁) (h₂ : embeddingDownNat.f i = j₂) (hj : j₁ = j₂) :
    (K.extendXIso embeddingDownNat h₁).inv ≫
        eqToHom (congrArg (K.extend embeddingDownNat).X hj) =
      (K.extendXIso embeddingDownNat h₂).inv := by
  subst hj
  simp

private theorem extendHomologyIso_eqToHom_hom {K : ChainComplex C ℕ} {i : ℕ} {j₁ j₂ : ℤ}
    (h₁ : embeddingDownNat.f i = j₁) (h₂ : embeddingDownNat.f i = j₂) (hj : j₁ = j₂) :
    eqToHom (congrArg (fun j : ℤ ↦ (K.extend embeddingDownNat).homology j) hj) ≫
        (K.extendHomologyIso embeddingDownNat h₂).hom =
      (K.extendHomologyIso embeddingDownNat h₁).hom := by
  subst hj
  simp

private theorem bicomplexRowFirstPage_eqToHom_graded
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (k s : ℕ)
    {p1 i1 i2 n1 : ℤ} (hp : p1 = -(k : ℤ) - 2 * s) (hi1 : i1 = s) (hi2 : i2 = (s : ℤ) + 1)
    (hn : n1 = -(k : ℤ) - 2 * s + s) (hadd : i2 = i1 + 1) (hsum : n1 = p1 + i1) :
    (CochainComplex.spectralSequenceFirstPageXIsoCokernel
          (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
            (monotone_bicomplexRowFiltration K))
          (p1, i1) i1 i2 rfl hadd n1 hsum).inv ≫
        eqToHom (congrArg ((bicomplexRowSS K).page 2).X (Prod.ext hp hi1)) ≫
        (CochainComplex.spectralSequenceFirstPageXIsoCokernel
          (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
            (monotone_bicomplexRowFiltration K))
          (-(k : ℤ) - 2 * s, s) s ((s : ℤ) + 1) rfl rfl (-(k : ℤ) - 2 * s + s) rfl).hom ≫
        homologyMap (bicomplexRowGradedIso K s).hom (-(k : ℤ) - 2 * s + s) =
      homologyMap (bicomplexRowGradedIsoOfEq K s i1 i2 hi1 hi2).hom n1 ≫
        eqToHom (congrArg
          (fun i : ℤ ↦ ((K.totalRow s).extend embeddingDownNat).homology i) hn) := by
  subst hp
  subst hi1
  subst hi2
  subst hn
  simp

private theorem bicomplexRow_pageTwo_d_eq_δ_aux
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (k s : ℕ)
    {d1 d0 : ℤ} (hd1 : -(k : ℤ) - 2 * (s + 1 : ℕ) + (s + 1 : ℕ) = d1)
    (hd0 : -(k : ℤ) - 2 * (s + 1 : ℕ) + (s + 1 : ℕ) + 1 = d0) :
    let F := CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K)
    let q1 : ℤ := ((s + 1 : ℕ) : ℤ)
    let a := F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
      (i₁ := q1 - 1) (i₂ := q1) (q := (s : ℤ)) (by
      dsimp [q1]
      omega) (Nat.cast_succ s)))
    let b := F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
      (i₁ := q1) (i₂ := q1 + 1) (q := q1) rfl rfl))
    let hL₃ : (kernelCokernelCompSequence.snakeInput a b).L₃.ShortExact :=
      TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact a b
    let gr0 := bicomplexRowGradedIsoOfEq K s (q1 - 1) q1 (by
      dsimp [q1]
      omega) (Nat.cast_succ s)
    let gr1 := bicomplexRowGradedIso K (s + 1)
    (bicomplexRowFirstPageXIso K (-(k : ℤ) - 2 * (s + 1 : ℕ)) (s + 1) k (by omega)).inv ≫
      (((bicomplexRowSS K).page 2).d
        (-(k : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ))
        (-(k : ℤ) - 2 * (s + 1 : ℕ) + 2, (s + 1 : ℕ) - 1)) ≫
      eqToHom (congrArg ((bicomplexRowSS K).page 2).X (Prod.ext (by omega) (by omega))) ≫
      (bicomplexRowFirstPageXIso K (-(k : ℤ) - 2 * s) s k (by omega)).hom =
    (rowHomologyIso K (s + 1) k).inv ≫
      ((K.totalRow (s + 1)).extendHomologyIso embeddingDownNat
        (show embeddingDownNat.f (k + (s + 1)) = d1 by
        simp
        omega)).inv ≫
      homologyMap gr1.inv d1 ≫
      hL₃.δ d1 d0 (by
        simp
        omega) ≫
      homologyMap gr0.hom d0 ≫
      ((K.totalRow s).extendHomologyIso embeddingDownNat
        (show embeddingDownNat.f (k + s) = d0 by
        simp
        omega)).hom ≫
      (rowHomologyIso K s k).hom := by
  subst hd1
  subst hd0
  intro F q1 a b hL₃ gr0 gr1
  have hfirst := CochainComplex.spectralSequence_first_page_d_eq F
    (-(k : ℤ) - 2 * (s + 1 : ℕ)) q1
  let δMap : (cokernel b).homology (-(k : ℤ) - 2 * (s + 1 : ℕ) + q1) ⟶
      (cokernel a).homology (-(k : ℤ) - 2 * (s + 1 : ℕ) + q1 + 1) :=
    hL₃.δ (-(k : ℤ) - 2 * (s + 1 : ℕ) + q1) (-(k : ℤ) - 2 * (s + 1 : ℕ) + q1 + 1) (by simp)
  have hfirst' : (CochainComplex.spectralSequenceFirstPageXIsoCokernel F
        (-(k : ℤ) - 2 * (s + 1 : ℕ), q1) q1 (q1 + 1) rfl rfl
        (-(k : ℤ) - 2 * (s + 1 : ℕ) + q1) rfl).inv ≫
      (((bicomplexRowSS K).page 2).d
        (-(k : ℤ) - 2 * (s + 1 : ℕ), q1)
        (-(k : ℤ) - 2 * (s + 1 : ℕ) + 2, q1 - 1)) =
      δMap ≫
        (CochainComplex.spectralSequenceFirstPageXIsoCokernel F
          (-(k : ℤ) - 2 * (s + 1 : ℕ) + 2, q1 - 1) (q1 - 1) q1 rfl (by ring)
          (-(k : ℤ) - 2 * (s + 1 : ℕ) + q1 + 1) (by ring)).inv := by
    rw [Iso.inv_comp_eq]
    exact hfirst
  have hgr0_eq := bicomplexRowFirstPage_eqToHom_graded K k s
    (p1 := -(k : ℤ) - 2 * (s + 1 : ℕ) + 2) (i1 := q1 - 1) (i2 := q1)
    (n1 := -(k : ℤ) - 2 * (s + 1 : ℕ) + q1 + 1)
    (by omega) (by
      dsimp [q1]
      omega) (Nat.cast_succ s) (by
      dsimp [q1]
      omega) (by ring) (by ring)
  simp only [bicomplexRowFirstPageXIso_eq, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, homologyFunctor_map, Category.assoc]
  rw [reassoc_of% hfirst']
  change (rowHomologyIso K (s + 1) k).inv ≫
      ((K.totalRow (s + 1)).extendHomologyIso embeddingDownNat _).inv ≫
      homologyMap gr1.inv _ ≫ δMap ≫ _ =
    (rowHomologyIso K (s + 1) k).inv ≫
      ((K.totalRow (s + 1)).extendHomologyIso embeddingDownNat _).inv ≫
      homologyMap gr1.inv _ ≫ δMap ≫ _
  congr 4
  rw [reassoc_of% hgr0_eq]
  rw [reassoc_of% (extendHomologyIso_eqToHom_hom (K := K.totalRow s) (i := k + s)
    (j₁ := -(k : ℤ) - 2 * (s + 1 : ℕ) + q1 + 1) (j₂ := -(k : ℤ) - 2 * s + s)
    (by
      simp [q1]
      omega) (by
      simp
      omega) (by
      dsimp [q1]
      omega))]
  rfl

omit [Abelian C] in
private theorem comp_assoc_three_eq {A B D E G : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (t : E ⟶ G) (u : A ⟶ E) (hu : u = f ≫ g ≫ h) :
    f ≫ g ≫ h ≫ t = u ≫ t := by
  rw [hu, Category.assoc, Category.assoc]

omit [Abelian C] in
private theorem comp_four_to_three_one {A B D E G : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (t : E ⟶ G) :
    f ≫ g ≫ h ≫ t = (f ≫ g ≫ h) ≫ t := by
  simp only [Category.assoc]

/-- **Identification of `d¹` on page `2`**: at `(p, s + 1)` with `p + 2*(s + 1) + k = 0`, the
differential `d¹ : E²_{p, s+1} → E²_{p+2, s}` agrees under `bicomplexRowFirstPageXIso` with
`ε₂(k, s + 1) • H_k(rowVertDiff K s)`. -/
theorem bicomplexRow_pageTwo_d_eq (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (k s : ℕ) :
    (bicomplexRowFirstPageXIso K (-(k : ℤ) - 2 * (s + 1 : ℕ)) (s + 1) k (by omega)).inv ≫
      (((bicomplexRowSS K).page 2).d
        (-(k : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ))
        (-(k : ℤ) - 2 * (s + 1 : ℕ) + 2, (s + 1 : ℕ) - 1)) ≫
      eqToHom (congrArg ((bicomplexRowSS K).page 2).X (Prod.ext (by omega) (by omega))) ≫
      (bicomplexRowFirstPageXIso K (-(k : ℤ) - 2 * s) s k (by omega)).hom =
    ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (k, s + 1) •
      homologyMap (rowVertDiff K s) k := by
  let F := CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
    (monotone_bicomplexRowFiltration K)
  let R1 := ((eval C (down ℕ) (s + 1)).mapHomologicalComplex (down ℕ)).obj K
  let q1 : ℤ := ((s + 1 : ℕ) : ℤ)
  have hq0 : q1 - 1 = (s : ℤ) := by
    dsimp [q1]
    omega
  have hq1 : q1 = (s : ℤ) + 1 := Nat.cast_succ s
  let a := F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
    (i₁ := q1 - 1) (i₂ := q1) (q := (s : ℤ)) hq0 hq1))
  let b := F.map (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one
    (i₁ := q1) (i₂ := q1 + 1) (q := q1) rfl rfl))
  let gr0 := bicomplexRowGradedIsoOfEq K s (q1 - 1) q1 hq0 hq1
  let gr1 := bicomplexRowGradedIso K (s + 1)
  let L₃ := (kernelCokernelCompSequence.snakeInput a b).L₃
  have hL₃ : L₃.ShortExact := TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact a b
  let d1 := -(k : ℤ) - (s + 1 : ℕ)
  let d0 := -(k : ℤ) - s
  have hd10 : (up ℤ).Rel d1 d0 := by
    simp [d1, d0]
    omega
  have hd1_eq : (-(k + s + 1 : ℕ) : ℤ) = d1 := by
    dsimp [d1]
    omega
  have hd0_eq : (-(k + s : ℕ) : ℤ) = d0 := by
    dsimp [d0]
    omega
  obtain ⟨g₁, hg₁⟩ := exists_lift_iotaTotal_bicomplexRowFiltration K (q1 + 1) k (s + 1)
    (k + s + 1) (by
      dsimp [q1]
      omega) (show k + (s + 1) = k + s + 1 by omega)
  let ofSub2 := Subobject.ofLE (bicomplexRowFiltration K (q1 + 1))
    (CochainComplex.filtrationEInt (bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt))
    (CochainComplex.filtrationEInt_coe (bicomplexRowFiltration K) (q1 + 1)).symm.le
  let lift1 : R1.cycles k ⟶ (F.obj ((q1 + 1 : ℤ) : EInt)).X d1 :=
    R1.iCycles k ≫ g₁ ≫ eqToHom (congrArg _ hd1_eq) ≫ ofSub2.f d1 ≫
      ((CochainComplex.filtrationFunctorObjIso (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt)).inv.f d1)
  have hlift1_arr : lift1 ≫ (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt)).f d1 =
      R1.iCycles k ≫ K.ιTotal (down ℕ) k (s + 1) (k + s + 1)
          (show (down ℕ).π (down ℕ) (down ℕ) (k, s + 1) = k + s + 1 by
        simp
        omega) ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (show embeddingDownNat.f (k + s + 1) = d1 by
          simpa using hd1_eq)).inv := by
    dsimp only [lift1]
    simp only [Category.assoc, CochainComplex.filtrationFunctorArrow, comp_f]
    rw [← Category.assoc ((CochainComplex.filtrationFunctorObjIso _ _ _).inv.f d1), ← comp_f,
      Iso.inv_hom_id, id_f, Category.id_comp, ← comp_f,
      Subobject.ofLE_arrow, eqToHom_comp_f _ hd1_eq, reassoc_of% hg₁]
    congr 2
    exact extendXIso_inv_eqToHom _ _ hd1_eq
  obtain ⟨g₀, hg₀⟩ := exists_lift_iotaTotal_bicomplexRowFiltration K q1 k s (k + s)
    (by
      dsimp [q1]
      omega) rfl
  let ofSub1 := Subobject.ofLE (bicomplexRowFiltration K q1)
    (CochainComplex.filtrationEInt (bicomplexRowFiltration K) (q1 : EInt))
    (CochainComplex.filtrationEInt_coe (bicomplexRowFiltration K) q1).symm.le
  let ε := ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (k, s + 1)
  let lift0 : R1.cycles k ⟶ (F.obj (q1 : EInt)).X d0 :=
    ε • (R1.iCycles k ≫ (K.X k).d (s + 1) s ≫ g₀ ≫ eqToHom (congrArg _ hd0_eq) ≫ ofSub1.f d0 ≫
      ((CochainComplex.filtrationFunctorObjIso (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) (q1 : EInt)).inv.f d0))
  have hlift0_arr : lift0 ≫ (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) (q1 : EInt)).f d0 =
      ε • (R1.iCycles k ≫ (K.X k).d (s + 1) s ≫ K.ιTotal (down ℕ) k s (k + s) rfl ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (show embeddingDownNat.f (k + s) = d0 by
          simpa using hd0_eq)).inv) := by
    dsimp only [lift0]
    rw [Linear.units_smul_comp]
    congr 1
    simp only [Category.assoc, CochainComplex.filtrationFunctorArrow, comp_f]
    rw [← Category.assoc ((CochainComplex.filtrationFunctorObjIso _ _ _).inv.f d0), ← comp_f,
      Iso.inv_hom_id, id_f, Category.id_comp, ← comp_f,
      Subobject.ofLE_arrow, eqToHom_comp_f _ hd0_eq, reassoc_of% hg₀]
    congr 3
    exact extendXIso_inv_eqToHom _ _ hd0_eq
  have hd_eq : lift0 ≫ b.f d0 = lift1 ≫ (F.obj ((q1 + 1 : ℤ) : EInt)).d d1 d0 := by
    have : Mono ((CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt)).f d0) := inferInstance
    apply (cancel_mono ((CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt)).f d0)).1
    have hb_arr : b.f d0 ≫ (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt)).f d0 =
        (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) (q1 : EInt)).f d0 := by
      rw [← comp_f, CochainComplex.filtrationFunctor_map_comp_arrow]
    rw [Category.assoc, hb_arr, hlift0_arr, Category.assoc,
      ← (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt)).comm d1 d0,
      reassoc_of% hlift1_arr]
    have hext := (K.total (down ℕ)).extend_d_eq embeddingDownNat (i := k + s + 1) (j := k + s)
      (i' := d1) (j' := d0) (show embeddingDownNat.f (k + s + 1) = d1 by simpa using hd1_eq)
      (show embeddingDownNat.f (k + s) = d0 by simpa using hd0_eq)
    rw [hext, Iso.inv_hom_id_assoc, HomologicalComplex₂.total_d, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.comp_add, HomologicalComplex₂.ι_D₁_assoc,
      HomologicalComplex₂.ι_D₂_assoc]
    have hd1_zero : R1.iCycles k ≫ K.d₁ (down ℕ) k (s + 1) (k + s) = 0 := by
      rcases k with _ | k'
      · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), comp_zero]
      · rw [HomologicalComplex₂.d₁_eq K (down ℕ) (ComplexShape.down_mk _ _ rfl) (s + 1)
          (k' + 1 + s) (by
      simp
      omega), Linear.comp_units_smul]
        have hcyc : R1.iCycles (k' + 1) ≫ (K.d (k' + 1) k').f (s + 1) = 0 :=
          R1.iCycles_d (k' + 1) k'
        rw [reassoc_of% hcyc, zero_comp, smul_zero]
    rw [reassoc_of% hd1_zero, zero_comp, zero_add,
      HomologicalComplex₂.d₂_eq K (down ℕ) k (ComplexShape.down_mk _ _ rfl) (k + s) (by simp),
      Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  have hproj1 : lift1 ≫ (cokernel.π b).f d1 ≫ gr1.hom.f d1 =
      R1.iCycles k ≫ (rowXIso K (s + 1) k).inv ≫
        ((K.totalRow (s + 1)).extendXIso embeddingDownNat
          (show embeddingDownNat.f (k + (s + 1)) = d1 by
        simp [d1]
        omega)).inv := by
    have : Mono ((extendMap (rowIncl K (s + 1)) embeddingDownNat).f d1) :=
      (((rowShortComplex_shortExact K (s + 1)).extend embeddingDownNat).map_of_exact
        (eval C (up ℤ) d1)).mono_f
    apply (cancel_mono ((extendMap (rowIncl K (s + 1)) embeddingDownNat).f d1)).1
    have hgr_f := congrArg (fun ξ ↦ ξ.f d1) (pi_bicomplexRowGradedIso_hom_rowIncl K (s + 1))
    simp only [comp_f] at hgr_f
    rw [Category.assoc lift1, Category.assoc ((cokernel.π b).f d1)]
    change lift1 ≫ ((cokernel.π b).f d1 ≫ gr1.hom.f d1 ≫
        (extendMap (rowIncl K (s + 1)) embeddingDownNat).f d1) = _
    rw [hgr_f, ← Category.assoc ((CochainComplex.filtrationFunctorObjIso _ _ _).hom.f d1),
      ← comp_f]
    change lift1 ≫ (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ((q1 + 1 : ℤ) : EInt)).f d1 ≫
        (extendMap (toRowsGE K (s + 1)) embeddingDownNat).f d1 = _
    rw [reassoc_of% hlift1_arr,
      extendMap_f _ embeddingDownNat (show embeddingDownNat.f (k + s + 1) = d1 by
        simpa using hd1_eq),
      Iso.inv_hom_id_assoc, iotaTotal_toRowsGE_f_assoc K _ _ _ _ le_rfl (by omega),
      extendMap_f _ embeddingDownNat (show embeddingDownNat.f (k + (s + 1)) = d1 by
        simp [d1]
        omega),
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, rowXIso_inv_rowIncl_f_assoc]
    rfl
  have hproj0 : lift0 ≫ (cokernel.π a).f d0 ≫ gr0.hom.f d0 =
      ε • (R1.iCycles k ≫ (K.X k).d (s + 1) s ≫ (rowXIso K s k).inv ≫
        ((K.totalRow s).extendXIso embeddingDownNat (show embeddingDownNat.f (k + s) = d0 by
          simpa using hd0_eq)).inv) := by
    have : Mono ((extendMap (rowIncl K s) embeddingDownNat).f d0) :=
      (((rowShortComplex_shortExact K s).extend embeddingDownNat).map_of_exact
        (eval C (up ℤ) d0)).mono_f
    apply (cancel_mono ((extendMap (rowIncl K s) embeddingDownNat).f d0)).1
    have hgr_f := congrArg (fun ξ ↦ ξ.f d0)
      (pi_bicomplexRowGradedIsoOfEq_hom_rowIncl K s (q1 - 1) q1 hq0 hq1)
    simp only [comp_f] at hgr_f
    rw [Category.assoc lift0, Category.assoc ((cokernel.π a).f d0)]
    change lift0 ≫ ((cokernel.π a).f d0 ≫ gr0.hom.f d0 ≫
        (extendMap (rowIncl K s) embeddingDownNat).f d0) = _
    rw [hgr_f, ← Category.assoc ((CochainComplex.filtrationFunctorObjIso _ _ _).hom.f d0),
      ← comp_f]
    change lift0 ≫ (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) (q1 : EInt)).f d0 ≫
        (extendMap (toRowsGE K s) embeddingDownNat).f d0 = _
    rw [reassoc_of% hlift0_arr, Linear.units_smul_comp, Linear.units_smul_comp,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    congr 1
    rw [extendMap_f _ embeddingDownNat (show embeddingDownNat.f (k + s) = d0 by simpa using hd0_eq),
      Iso.inv_hom_id_assoc, iotaTotal_toRowsGE_f_assoc K _ _ _ _ le_rfl rfl,
      extendMap_f _ embeddingDownNat (show embeddingDownNat.f (k + s) = d0 by simpa using hd0_eq),
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, rowXIso_inv_rowIncl_f_assoc]
  have hx3_cyc : lift1 ≫ (cokernel.π b).f d1 ≫ (cokernel b).d d1 d0 = 0 := by
    have hcomm := (cokernel.π b).comm d1 d0
    rw [hcomm, reassoc_of% hd_eq.symm, ← comp_f, cokernel.condition, zero_f, comp_zero]
  have hδ := hL₃.δ_eq d1 d0 hd10 (lift1 ≫ (cokernel.π b).f d1) (by
      dsimp only [L₃, kernelCokernelCompSequence.snakeInput]
      rw [Category.assoc]
      exact hx3_cyc)
    (lift1 ≫ (cokernel.π (a ≫ b)).f d1)
    (by
      have hLg : cokernel.π (a ≫ b) ≫ L₃.g = cokernel.π b := by
        simp [L₃, kernelCokernelCompSequence.snakeInput]
      dsimp only [L₃, kernelCokernelCompSequence.snakeInput] at hLg ⊢
      rw [Category.assoc, ← comp_f, hLg])
    (lift0 ≫ (cokernel.π a).f d0)
    (by
      have hLf : cokernel.π a ≫ L₃.f = b ≫ cokernel.π (a ≫ b) := by
        simp [L₃, kernelCokernelCompSequence.snakeInput]
      dsimp only [L₃, kernelCokernelCompSequence.snakeInput] at hLf ⊢
      rw [Category.assoc, ← comp_f, hLf, comp_f, reassoc_of% hd_eq,
        ← (cokernel.π (a ≫ b)).comm d1 d0]
      dsimp only [lift1]
      simp only [Category.assoc])
    (d0 + 1) (by simp)
  obtain ⟨e1, he1i, he1π⟩ := exists_rowCyclesIso K (s + 1) k
  obtain ⟨e0, he0i, he0π⟩ := exists_rowCyclesIso K s k
  let eExt1 := (K.totalRow (s + 1)).extendCyclesIso embeddingDownNat
    (show embeddingDownNat.f (k + (s + 1)) = d1 by
        simp [d1]
        omega)
  let eExt0 := (K.totalRow s).extendCyclesIso embeddingDownNat
    (show embeddingDownNat.f (k + s) = d0 by
        simp [d0]
        omega)
  have hcyc1 : (cokernel b).liftCycles (lift1 ≫ (cokernel.π b).f d1) d0 (by simpa using hd10)
        (by simpa [L₃] using hx3_cyc) =
      e1.inv ≫ eExt1.inv ≫ cyclesMap gr1.inv d1 := by
    apply (cancel_mono ((cokernel b).iCycles d1)).1
    apply (cancel_mono (gr1.hom.f d1)).1
    have hcm : cyclesMap gr1.inv d1 ≫ (cokernel b).iCycles d1 =
        ((K.totalRow (s + 1)).extend embeddingDownNat).iCycles d1 ≫ gr1.inv.f d1 :=
      HomologicalComplex.cyclesMap_i gr1.inv d1
    calc ((cokernel b).liftCycles (lift1 ≫ (cokernel.π b).f d1) d0 (by simpa using hd10)
            (by simpa [L₃] using hx3_cyc) ≫ (cokernel b).iCycles d1) ≫ gr1.hom.f d1
        = lift1 ≫ (cokernel.π b).f d1 ≫ gr1.hom.f d1 := by
            rw [Category.assoc, HomologicalComplex.liftCycles_i_assoc, Category.assoc]
      _ = R1.iCycles k ≫ (rowXIso K (s + 1) k).inv ≫
            ((K.totalRow (s + 1)).extendXIso embeddingDownNat
              (show embeddingDownNat.f (k + (s + 1)) = d1 by
        simp [d1]
        omega)).inv := hproj1
      _ = e1.inv ≫ eExt1.inv ≫ ((K.totalRow (s + 1)).extend embeddingDownNat).iCycles d1 := by
            dsimp only [eExt1]
            rw [extendCyclesIso_inv_iCycles, reassoc_of% he1i]
      _ = ((e1.inv ≫ eExt1.inv ≫ cyclesMap gr1.inv d1) ≫ (cokernel b).iCycles d1) ≫
            gr1.hom.f d1 := by
            simp only [Category.assoc, reassoc_of% hcm, ← comp_f, Iso.inv_hom_id, id_f,
              Category.comp_id]
  have hx1_cyc : (lift0 ≫ (cokernel.π a).f d0) ≫ (cokernel a).d d0 (d0 + 1) = 0 := by
    let fMap : cokernel a ⟶ cokernel (a ≫ b) := L₃.f
    have : Mono (fMap.f (d0 + 1)) :=
      (hL₃.map_of_exact (eval C (up ℤ) (d0 + 1))).mono_f
    apply (cancel_mono (fMap.f (d0 + 1))).1
    have hLf : cokernel.π a ≫ fMap = b ≫ cokernel.π (a ≫ b) := by
      simp [fMap, L₃]
    simp only [zero_comp, Category.assoc]
    rw [← fMap.comm d0 (d0 + 1), ← Category.assoc ((cokernel.π a).f d0), ← comp_f, hLf, comp_f,
      Category.assoc, ← Category.assoc lift0, hd_eq, Category.assoc,
      ← Category.assoc ((F.obj _).d d1 d0), ← (cokernel.π (a ≫ b)).comm d1 d0]
    simp only [Category.assoc, (cokernel (a ≫ b)).d_comp_d d1 d0 (d0 + 1), comp_zero]
  have hcyc0 : (cokernel a).liftCycles (lift0 ≫ (cokernel.π a).f d0) (d0 + 1) (by simp) hx1_cyc ≫
        cyclesMap gr0.hom d0 =
      ε • (cyclesMap (rowVertDiff K s) k ≫ e0.inv ≫ eExt0.inv) := by
    apply (cancel_mono (((K.totalRow s).extend embeddingDownNat).iCycles d0)).1
    have hcm0 : cyclesMap gr0.hom d0 ≫ ((K.totalRow s).extend embeddingDownNat).iCycles d0 =
        (cokernel a).iCycles d0 ≫ gr0.hom.f d0 :=
      HomologicalComplex.cyclesMap_i gr0.hom d0
    calc ((cokernel a).liftCycles (lift0 ≫ (cokernel.π a).f d0) (d0 + 1) (by simp) hx1_cyc ≫
            cyclesMap gr0.hom d0) ≫ ((K.totalRow s).extend embeddingDownNat).iCycles d0
        = lift0 ≫ (cokernel.π a).f d0 ≫ gr0.hom.f d0 := by
            rw [Category.assoc, hcm0, HomologicalComplex.liftCycles_i_assoc, Category.assoc]
      _ = ε • (R1.iCycles k ≫ (K.X k).d (s + 1) s ≫ (rowXIso K s k).inv ≫
            ((K.totalRow s).extendXIso embeddingDownNat (show embeddingDownNat.f (k + s) = d0 by
              simpa using hd0_eq)).inv) := hproj0
      _ = (ε • (cyclesMap (rowVertDiff K s) k ≫ e0.inv ≫ eExt0.inv)) ≫
            ((K.totalRow s).extend embeddingDownNat).iCycles d0 := by
            dsimp only [eExt0]
            rw [Linear.units_smul_comp, Category.assoc, Category.assoc,
              extendCyclesIso_inv_iCycles, reassoc_of% he0i, HomologicalComplex.cyclesMap_i_assoc]
            rfl
  apply (cancel_epi (R1.homologyπ k)).1
  have hsp := bicomplexRow_pageTwo_d_eq_δ_aux K k s (d1 := d1) (d0 := d0)
    (by
      dsimp [d1]
      omega)
    (by
      dsimp [d0]
      omega)
  let tail0 := homologyMap gr0.hom d0 ≫
    ((K.totalRow s).extendHomologyIso embeddingDownNat
      (show embeddingDownNat.f (k + s) = d0 by
        simp [d0]
        omega)).hom ≫
    (rowHomologyIso K s k).hom
  have hL : R1.homologyπ k ≫
      (bicomplexRowFirstPageXIso K (-(k : ℤ) - 2 * (s + 1 : ℕ)) (s + 1) k (by omega)).inv ≫
      (((bicomplexRowSS K).page 2).d
        (-(k : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ))
        (-(k : ℤ) - 2 * (s + 1 : ℕ) + 2, (s + 1 : ℕ) - 1)) ≫
      eqToHom (congrArg ((bicomplexRowSS K).page 2).X (Prod.ext (by omega) (by omega))) ≫
      (bicomplexRowFirstPageXIso K (-(k : ℤ) - 2 * s) s k (by omega)).hom =
      ((cokernel b).liftCycles (lift1 ≫ (cokernel.π b).f d1) d0 (by simpa using hd10)
        (by simpa [L₃] using hx3_cyc) ≫ (cokernel b).homologyπ d1 ≫ hL₃.δ d1 d0 hd10) ≫
        tail0 := by
    rw [hsp, reassoc_of% he1π, homologyπ_extendHomologyIso_inv_assoc, homologyπ_naturality_assoc]
    exact (comp_assoc_three_eq e1.inv eExt1.inv (cyclesMap gr1.inv d1)
        ((cokernel b).homologyπ d1 ≫ hL₃.δ d1 d0 hd10 ≫ tail0) _ hcyc1).trans
      (comp_four_to_three_one _ ((cokernel b).homologyπ d1) (hL₃.δ d1 d0 hd10) tail0)
  have hδ' : (cokernel b).liftCycles (lift1 ≫ (cokernel.π b).f d1) d0 (by simpa using hd10)
        (by simpa [L₃] using hx3_cyc) ≫ (cokernel b).homologyπ d1 ≫ hL₃.δ d1 d0 hd10 =
      (cokernel a).liftCycles (lift0 ≫ (cokernel.π a).f d0) (d0 + 1) (by simp) hx1_cyc ≫
        (cokernel a).homologyπ d0 := hδ
  have heExt0 : eExt0.inv ≫ ((K.totalRow s).extend embeddingDownNat).homologyπ d0 ≫
      ((K.totalRow s).extendHomologyIso embeddingDownNat
        (show embeddingDownNat.f (k + s) = d0 by
        simp [d0]
        omega)).hom =
      (K.totalRow s).homologyπ (k + s) := by
    dsimp only [eExt0]
    rw [← Category.assoc, ← homologyπ_extendHomologyIso_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have he0 : e0.inv ≫ (K.totalRow s).homologyπ (k + s) ≫ (rowHomologyIso K s k).hom =
      (((eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).homologyπ k := by
    rw [← Category.assoc, ← he0π, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (hL.trans (congrArg (· ≫ tail0) hδ')).trans ?_
  dsimp only [tail0]
  rw [Category.assoc, homologyπ_naturality_assoc, reassoc_of% hcyc0,
    Linear.units_smul_comp, Category.assoc, Category.assoc, reassoc_of% heExt0, he0,
    ← homologyπ_naturality, Linear.comp_units_smul]

end FirstPageDifferential

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
