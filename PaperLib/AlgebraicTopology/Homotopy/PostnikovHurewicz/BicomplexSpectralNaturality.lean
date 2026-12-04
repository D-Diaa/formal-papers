/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Naturality

import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import TauCeti.Algebra.Homology.SpectralObject.Comparison
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

/-!
# Naturality, Filtration Nilpotence, and Single-Survivor Comparison for Bicomplex Spectral Sequences

For any first-quadrant bicomplex `K : HomologicalComplex₂ C (down ℕ) (down ℕ)` in an abelian
category `C`, this module constructs the row-filtration spectral sequence `bicomplexRowSS K`
(with `E²_{-k-2s, s} ≅ H_k(row s)` converging to `H_{k+s}(Tot K)`) together with:

1. **Functoriality**: every morphism `f : K ⟶ L` of bicomplexes induces a morphism of spectral
   objects `bicomplexRowSpectralObjectMap f`, compatible with abutment, first page, and
   stabilization `E_r ≅ E_∞`.
2. **Filtration nilpotence**: if an endomorphism `f : K ⟶ K` in `ModuleCat R` vanishes on row
   homology `(q - s, s)` or has `E³_{-q-s, s} = 0` for every `0 ≤ s ≤ q`, then
   `(H_q(Tot f))^{q+1} = 0`.
3. **Single-survivor comparison**: if only a single row `s₀ ≤ q` has nonzero `E^∞` in total
   degree `q`, then `H_q(Tot K) ≅ E^r_{-q-s₀, s₀}`, and if `f` acts as `c • 𝟙` on row `s₀`
   in degree `q - s₀` then `H_q(Tot f) = c • 𝟙`.

(The identification of the first-page vertical differential `d¹` with the row vertical
differential is developed in the companion module `BicomplexPageDiff`.)

## Main definitions

* `bicomplexRowFiltration`: increasing row filtration
  of `(K.total (down ℕ)).extend embeddingDownNat`.
* `bicomplexRowSS`: row-filtration spectral sequence.
* `bicomplexRowFirstPageXIso`: canonical isomorphism
  `E²_{p, s} ≅ H_k(row s)` when `p + 2s + k = 0`.
* `bicomplexRowSingleSurvivorIso`: identification of
  `H_q(Tot K)` with a unique surviving `E^r`-entry.

## Main results

* `pow_homologyMap_total_eq_zero_of_row_or_pageThree`:
  filtration nilpotence on `H_q(Tot K)`.
* `homologyMap_total_eq_smul_of_single_survivor`:
  scalar action transfer from a unique surviving `E²`-entry to `H_q(Tot K)`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.6.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 2.15.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open ComplexShape (down up embeddingDownNat embeddingDownNatAdd embeddingDownNatAdd_f)
open ComposableArrows Abelian.SpectralObject

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section BicomplexRowFiltration

variable {C : Type*} [Category* C] [Abelian C]

/-! ### 1. Transparent row-filtration construction and naturality -/

/-- Projection from `K.total (down ℕ)` onto the truncated complex `K.totalRowsGE s`
of rows `≥ s`. -/
def toRowsGE (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s : ℕ) → K.total (down ℕ) ⟶ K.totalRowsGE s
  | 0 => 𝟙 _
  | s + 1 => K.dropRowZero ≫ extendMap (toRowsGE K.rowsSucc s) (embeddingDownNatAdd 1)

/-- Truncation transition map `K.totalRowsGE s ⟶ K.totalRowsGE (s + 1)`. -/
def rowsGEMap (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s : ℕ) → K.totalRowsGE s ⟶ K.totalRowsGE (s + 1)
  | 0 => K.dropRowZero
  | s + 1 => extendMap (rowsGEMap K.rowsSucc s) (embeddingDownNatAdd 1)

/-- Inclusion of the `s`-th row `K.totalRow s` into `K.totalRowsGE s`. -/
def rowIncl (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s : ℕ) → K.totalRow s ⟶ K.totalRowsGE s
  | 0 => K.rowZeroι
  | s + 1 => extendMap (rowIncl K.rowsSucc s) (embeddingDownNatAdd 1)

/-- Degreewise identification `(K.totalRow s).X (p + s) ≅ (K.X p).X s`. -/
def rowXIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s p : ℕ) → (K.totalRow s).X (p + s) ≅ (K.X p).X s
  | 0, _ => Iso.refl _
  | s + 1, p =>
    (K.rowsSucc.totalRow s).extendXIso (embeddingDownNatAdd 1)
      (embeddingDownNatAdd_f 1 (p + s)) ≪≫ rowXIso K.rowsSucc s p

theorem rowXIso_zero (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (p : ℕ) :
    rowXIso K 0 p = Iso.refl _ := by rfl

theorem rowXIso_succ (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s p : ℕ) :
    rowXIso K (s + 1) p =
      (K.rowsSucc.totalRow s).extendXIso (embeddingDownNatAdd 1)
        (embeddingDownNatAdd_f 1 (p + s)) ≪≫ rowXIso K.rowsSucc s p := by rfl

/-- Homology identification `(K.totalRow s).homology (k + s) ≅ H_k(row s)`. -/
def rowHomologyIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s k : ℕ) → (K.totalRow s).homology (k + s) ≅
      (((eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).homology k
  | 0, _ => Iso.refl _
  | s + 1, k =>
    (K.rowsSucc.totalRow s).extendHomologyIso (embeddingDownNatAdd 1)
      (embeddingDownNatAdd_f 1 (k + s)) ≪≫ rowHomologyIso K.rowsSucc s k

theorem rowHomologyIso_zero (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (k : ℕ) :
    rowHomologyIso K 0 k = Iso.refl _ := by rfl

theorem rowHomologyIso_succ (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s k : ℕ) :
    rowHomologyIso K (s + 1) k =
      (K.rowsSucc.totalRow s).extendHomologyIso (embeddingDownNatAdd 1)
        (embeddingDownNatAdd_f 1 (k + s)) ≪≫ rowHomologyIso K.rowsSucc s k := by rfl

/-- Inclusion of `(K.X p).X q` into `(K.totalRowsGE s).X n` when `s ≤ q` and `p + q = n`. -/
def iotaRowsGE (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    (s p q n : ℕ) → s ≤ q → p + q = n → ((K.X p).X q ⟶ (K.totalRowsGE s).X n)
  | 0, p, q, n, _, h => K.ιTotal (down ℕ) p q n h
  | s + 1, p, q + 1, n + 1, _, h =>
    iotaRowsGE K.rowsSucc s p q n (by omega) (by omega) ≫
      ((K.rowsSucc.totalRowsGE s).extendXIso (embeddingDownNatAdd 1)
        (embeddingDownNatAdd_f 1 n)).inv
  | _ + 1, _, 0, _, hs, _ => absurd hs (by omega)
  | _ + 1, _, _ + 1, 0, _, h => absurd h (by omega)

@[reassoc]
theorem iotaTotal_toRowsGE_f (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (s p q n : ℕ) (hs : s ≤ q) (h : p + q = n) :
    K.ιTotal (down ℕ) p q n h ≫ (toRowsGE K s).f n = iotaRowsGE K s p q n hs h := by
  induction s generalizing K q n with
  | zero => simp [toRowsGE, iotaRowsGE]
  | succ s ih =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [toRowsGE, iotaRowsGE, extendMap_f _ (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n),
      reassoc_of% (ih K.rowsSucc q n (by omega) (by omega))]

@[reassoc]
private theorem ιTotal_toRowsGE_f_of_lt (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (s p q n : ℕ) (hq : q < s) (h : p + q = n) :
    K.ιTotal (down ℕ) p q n h ≫ (toRowsGE K s).f n = 0 := by
  induction s generalizing K q n with
  | zero => omega
  | succ s ih =>
    rcases q with _ | q
    · simp [toRowsGE]
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [toRowsGE, extendMap_f _ (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n),
        reassoc_of% (ih K.rowsSucc q n (by omega) (by omega))]

@[reassoc]
theorem rowXIso_inv_rowIncl_f (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s p : ℕ) :
    (rowXIso K s p).inv ≫ (rowIncl K s).f (p + s) = iotaRowsGE K s p s (p + s) le_rfl rfl := by
  induction s generalizing K with
  | zero => simp [rowXIso, rowIncl, iotaRowsGE]
  | succ s ih =>
    simp [rowXIso, rowIncl, iotaRowsGE,
      extendMap_f _ (embeddingDownNatAdd 1) (i' := p + (s + 1)) (embeddingDownNatAdd_f 1 (p + s)),
      reassoc_of% (ih K.rowsSucc)]

@[reassoc]
private theorem toRowsGE_comp_rowsGEMap (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    toRowsGE K s ≫ rowsGEMap K s = toRowsGE K (s + 1) := by
  induction s generalizing K with
  | zero => simp [toRowsGE, rowsGEMap]
  | succ s ih => simp [toRowsGE, rowsGEMap, ← extendMap_comp, ih]

@[reassoc]
theorem rowIncl_comp_rowsGEMap (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    rowIncl K s ≫ rowsGEMap K s = 0 := by
  induction s generalizing K with
  | zero => exact K.rowZeroι_dropRowZero
  | succ s ih => simp [rowIncl, rowsGEMap, ← extendMap_comp, ih]

theorem rowShortComplex_shortExact (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    (ShortComplex.mk (rowIncl K s) (rowsGEMap K s) (rowIncl_comp_rowsGEMap K s)).ShortExact := by
  induction s generalizing K with
  | zero => exact K.rowZeroShortComplex_shortExact
  | succ s ih => exact (ih K.rowsSucc).extend (embeddingDownNatAdd 1)

private instance epi_toRowsGE (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    Epi (toRowsGE K s) := by
  induction s with
  | zero =>
    simp only [toRowsGE]
    infer_instance
  | succ s ih =>
    have := (rowShortComplex_shortExact K s).epi_g
    rw [← toRowsGE_comp_rowsGEMap]
    infer_instance

/-- Increasing row filtration of `(K.total (down ℕ)).extend embeddingDownNat`. -/
def bicomplexRowFiltration (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (q : ℤ) :
    Subobject ((K.total (down ℕ)).extend embeddingDownNat) :=
  kernelSubobject (extendMap (toRowsGE K q.toNat) embeddingDownNat)

theorem monotone_bicomplexRowFiltration (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :
    Monotone (bicomplexRowFiltration K) := by
  have hnat : Monotone fun s : ℕ ↦
      kernelSubobject (extendMap (toRowsGE K s) embeddingDownNat) :=
    monotone_nat_of_le_succ fun s ↦ (kernelSubobject_comp_le _
      (extendMap (rowsGEMap K s) embeddingDownNat)).trans_eq (by
        rw [← extendMap_comp, toRowsGE_comp_rowsGEMap])
  exact hnat.comp fun _ _ h ↦ Int.toNat_le_toNat h

private theorem bicomplexRowFiltration_eq_bot_aux (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (n : ℕ) (hn : n = 0) :
    kernelSubobject (extendMap (toRowsGE K n) embeddingDownNat) = ⊥ := by
  subst hn
  have hEq : extendMap (toRowsGE K 0) embeddingDownNat = 𝟙 _ := extendMap_id _ _
  have : Mono (extendMap (toRowsGE K 0) embeddingDownNat) := by
    rw [hEq]
    infer_instance
  exact Subobject.mk_eq_bot_iff_zero.2 (kernel.ι_of_mono _)

private theorem bicomplexRowFiltration_eq_bot (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (q : ℤ) (hq : q ≤ 0) : bicomplexRowFiltration K q = ⊥ :=
  bicomplexRowFiltration_eq_bot_aux K q.toNat (by omega)

theorem exists_lift_iotaTotal_bicomplexRowFiltration
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (b : ℤ) (p q n : ℕ)
    (hq : (q : ℤ) < b) (h : p + q = n) :
    ∃ g : (K.X p).X q ⟶ (bicomplexRowFiltration K b : CochainComplex C ℤ).X (-n),
      g ≫ (bicomplexRowFiltration K b).arrow.f (-n) = K.ιTotal (down ℕ) p q n h ≫
        ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv := by
  let a := extendMap (toRowsGE K b.toNat) embeddingDownNat
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift'
    (KernelFork.mapIsLimit _ (kernelIsKernel a) (eval C (up ℤ) (-n)))
    (K.ιTotal (down ℕ) p q n h ≫ ((K.total (down ℕ)).extendXIso embeddingDownNat (by simp)).inv)
    (by
      simp [a, extendMap_f _ embeddingDownNat (i := n) (i' := -n) (by simp),
        ιTotal_toRowsGE_f_of_lt_assoc K b.toNat p q n (by omega) h])
  refine ⟨l ≫ (kernelSubobjectIso a).inv.f (-n), ?_⟩
  simpa [bicomplexRowFiltration, a, ← comp_f] using hl

private theorem isZero_homology_cokernel_bicomplexRowFiltration_arrow
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (b m : ℤ) (hm : -b < m) :
    IsZero ((cokernel (bicomplexRowFiltration K b).arrow).homology m) := by
  have hX : IsZero (((K.totalRowsGE b.toNat).extend embeddingDownNat).X m) := by
    by_cases hm' : 0 < m
    · exact (K.totalRowsGE b.toNat).isZero_extend_X embeddingDownNat m
        (fun n hn ↦ by
          simp at hn
          omega)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -n := ⟨(-m).toNat, by omega⟩
      exact (K.isZero_totalRowsGE_X b.toNat n (by omega)).of_iso
        ((K.totalRowsGE b.toNat).extendXIso embeddingDownNat (by simp))
  exact ((homologyFunctor C (up ℤ) m).mapIso
    (TauCeti.cokernelKernelSubobjectArrowIso (extendMap (toRowsGE K b.toNat) embeddingDownNat)
      rfl)).symm.isZero_iff.1 (ShortComplex.isZero_homology_of_isZero_X₂ _ hX)

/-- The row-filtration spectral sequence of a first-quadrant bicomplex `K`. -/
abbrev bicomplexRowSS (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) :=
  CochainComplex.spectralSequence
    (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K))

private def kernelRowsGEMapIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :
    kernel (extendMap (rowsGEMap K s) embeddingDownNat) ≅
      (K.totalRow s).extend embeddingDownNat :=
  (kernelIsKernel _).conePointUniqueUpToIso
    ((rowShortComplex_shortExact K s).extend embeddingDownNat).fIsKernel

@[reassoc (attr := simp)]
private theorem kernelRowsGEMapIso_hom_rowIncl (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (s : ℕ) :
    (kernelRowsGEMapIso K s).hom ≫ extendMap (rowIncl K s) embeddingDownNat = kernel.ι _ :=
  (kernelIsKernel _).conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero

/-- Graded quotient isomorphism `F_{i₂} / F_{i₁} ≅ (K.totalRow s).extend embeddingDownNat` when
`i₁ = s` and `i₂ = s + 1`. -/
def bicomplexRowGradedIsoOfEq (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (s : ℕ) (i₁ i₂ : ℤ) (hi₁ : i₁ = s) (hi₂ : i₂ = (s : ℤ) + 1) :
    cokernel ((CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K)).map
      (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (q := (s : ℤ)) hi₁ hi₂))) ≅
      (K.totalRow s).extend embeddingDownNat :=
  CochainComplex.cokernelFiltrationFunctorMapIso _ _ _ ≪≫
    TauCeti.cokernelOfLEKernelSubobjectIso
      (extendMap (toRowsGE K s) embeddingDownNat)
      (extendMap (rowsGEMap K s) embeddingDownNat)
      (by
        rw [CochainComplex.filtrationEInt_coe, hi₁, bicomplexRowFiltration]
        simp)
      (by
        rw [CochainComplex.filtrationEInt_coe, hi₂, bicomplexRowFiltration,
          ← extendMap_comp, toRowsGE_comp_rowsGEMap]
        congr 2) _ ≪≫
    kernelRowsGEMapIso K s

@[reassoc]
theorem pi_bicomplexRowGradedIsoOfEq_hom_rowIncl
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (s : ℕ) (i₁ i₂ : ℤ) (hi₁ : i₁ = s) (hi₂ : i₂ = (s : ℤ) + 1) :
    cokernel.π _ ≫ (bicomplexRowGradedIsoOfEq K s i₁ i₂ hi₁ hi₂).hom ≫
        extendMap (rowIncl K s) embeddingDownNat =
      (CochainComplex.filtrationFunctorObjIso (bicomplexRowFiltration K)
          (monotone_bicomplexRowFiltration K) (i₂ : EInt)).hom ≫
        (CochainComplex.filtrationEInt (bicomplexRowFiltration K) (i₂ : EInt)).arrow ≫
        extendMap (toRowsGE K s) embeddingDownNat := by
  simp [bicomplexRowGradedIsoOfEq]

/-- Graded quotient isomorphism `F_{s+1} / F_s ≅ (K.totalRow s).extend embeddingDownNat`. -/
abbrev bicomplexRowGradedIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (s : ℕ) :=
  bicomplexRowGradedIsoOfEq K s s ((s : ℤ) + 1) rfl rfl

@[reassoc]
theorem pi_bicomplexRowGradedIso_hom_rowIncl (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (s : ℕ) :
    cokernel.π _ ≫ (bicomplexRowGradedIso K s).hom ≫ extendMap (rowIncl K s) embeddingDownNat =
      (CochainComplex.filtrationFunctorObjIso (bicomplexRowFiltration K)
          (monotone_bicomplexRowFiltration K) ((s + 1 : ℤ) : EInt)).hom ≫
        (CochainComplex.filtrationEInt (bicomplexRowFiltration K) ((s + 1 : ℤ) : EInt)).arrow ≫
        extendMap (toRowsGE K s) embeddingDownNat :=
  pi_bicomplexRowGradedIsoOfEq_hom_rowIncl K s s ((s : ℤ) + 1) rfl rfl

/-- Abutment isomorphism `abutment (-n) ≅ H_n(Tot K)`. -/
def bicomplexRowAbutmentIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (n : ℕ) :
    (CochainComplex.spectralObject (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K))).abutment (-n) ≅ (K.total (down ℕ)).homology n :=
  CochainComplex.filtrationAbutmentIso _ _ _ ≪≫
    (K.total (down ℕ)).extendHomologyIso embeddingDownNat (by simp)

/-- First-page isomorphism `E²_{p, s} ≅ H_k(row s)` when `p + 2s + k = 0`. -/
def bicomplexRowFirstPageXIso (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (p : ℤ) (s k : ℕ) (hp : p + 2 * s + k = 0) :
    ((bicomplexRowSS K).page 2).X (p, s) ≅
      (((eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj K).homology k :=
  CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, s) s (s + 1) rfl rfl (p + s) rfl ≪≫
    (homologyFunctor C (up ℤ) (p + s)).mapIso (bicomplexRowGradedIso K s) ≪≫
    (K.totalRow s).extendHomologyIso embeddingDownNat (j := k + s) (by
      change -((k + s : ℕ) : ℤ) = p + (s : ℤ)
      omega) ≪≫
    rowHomologyIso K s k

theorem bicomplexRowFirstPageXIso_eq (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (p : ℤ) (s k : ℕ) (hp : p + 2 * s + k = 0) :
    bicomplexRowFirstPageXIso K p s k hp =
      CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, s) s (s + 1) rfl rfl (p + s) rfl ≪≫
        (homologyFunctor C (up ℤ) (p + s)).mapIso (bicomplexRowGradedIso K s) ≪≫
        (K.totalRow s).extendHomologyIso embeddingDownNat (j := k + s) (by
          change -((k + s : ℕ) : ℤ) = p + (s : ℤ)
          omega) ≪≫
        rowHomologyIso K s k := by rfl

/-- Stabilization isomorphism `E^r_{pq} ≅ E^∞_{pq.2, pq.1 + pq.2}` for large `r`. -/
def bicomplexRowPageXIsoEInfty (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (h₀ : pq.2 + 2 ≤ r) (h₃ : 2 < pq.1 + 2 * pq.2 + r) :
    ((bicomplexRowSS K).page r).X pq ≅
      (CochainComplex.spectralObject (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K))).EInfty pq.2 (pq.1 + pq.2) :=
  CochainComplex.filtrationSpectralSequencePageXIsoEInfty _ _ r hr pq _ rfl
    (Subobject.isZero_homology_of_eq_bot _ (bicomplexRowFiltration_eq_bot K _ (by omega)) _)
    (isZero_homology_cokernel_bicomplexRowFiltration_arrow K _ _ (by omega))

theorem isZero_bicomplexRowSS_page_two_X_of_pos (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (p : ℤ) (s : ℕ) (h : 0 < p + 2 * s) : IsZero (((bicomplexRowSS K).page 2).X (p, s)) := by
  refine IsZero.of_iso ?_
    (CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, s) s (s + 1) rfl rfl (p + s) rfl ≪≫
      (homologyFunctor C (up ℤ) (p + s)).mapIso (bicomplexRowGradedIso K s))
  by_cases hps : 0 < p + s
  · exact ((K.totalRow s).extend_exactAt embeddingDownNat _
      (fun n hn ↦ by
          simp at hn
          omega)).isZero_homology
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, p + s = -n := ⟨(-(p + s)).toNat, by omega⟩
    exact (K.isZero_totalRow_homology s n (by omega)).of_iso
      ((K.totalRow s).extendHomologyIso embeddingDownNat (by simp [hn]))

theorem isZero_bicomplexRowSS_page_two_X_of_neg (K : HomologicalComplex₂ C (down ℕ) (down ℕ))
    (p q : ℤ) (hq : q < 0) : IsZero (((bicomplexRowSS K).page 2).X (p, q)) := by
  refine ((homologyFunctor C (up ℤ) (p + q)).map_isZero
    ((IsZero.of_epi (cokernel.π _) ?_).of_iso
      (CochainComplex.cokernelFiltrationFunctorMapIso _ _ _))).of_iso
    (CochainComplex.spectralSequenceFirstPageXIsoCokernel _ (p, q) q (q + 1) rfl rfl (p + q) rfl)
  rw [CochainComplex.filtrationEInt_coe, bicomplexRowFiltration_eq_bot K _ (by omega)]
  exact IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero

/-! ### 2. Functoriality in bicomplex morphisms -/

private abbrev rowsSuccMap {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L) :
    K.rowsSucc ⟶ L.rowsSucc where
  f p := { f q := (f.f p).f (q + 1) }

@[reassoc]
private theorem dropRowZero_naturality {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L) :
    HomologicalComplex₂.total.map f (down ℕ) ≫ L.dropRowZero =
      K.dropRowZero ≫
        extendMap (HomologicalComplex₂.total.map (rowsSuccMap f) (down ℕ))
          (embeddingDownNatAdd 1) := by
  ext n : 1
  rcases n with _ | n
  · exact (isZero_extend_X _ _ 0 fun _ ↦ by simp).eq_of_tgt _ _
  · refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    rcases q with _ | q
    · simp only [comp_f, HomologicalComplex₂.ιTotal_map_assoc,
        HomologicalComplex₂.ιTotal_dropRowZero_f_zero, comp_zero,
        HomologicalComplex₂.ιTotal_dropRowZero_f_zero_assoc, zero_comp]
    · simp only [comp_f, HomologicalComplex₂.ιTotal_map_assoc,
        HomologicalComplex₂.ιTotal_dropRowZero_f_succ,
        HomologicalComplex₂.ιTotal_dropRowZero_f_succ_assoc,
        extendMap_f _ (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n),
        Iso.inv_hom_id_assoc]

private def totalRowsGEMapOfHom {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L) :
    (s : ℕ) → K.totalRowsGE s ⟶ L.totalRowsGE s
  | 0 => HomologicalComplex₂.total.map f (down ℕ)
  | s + 1 => extendMap (totalRowsGEMapOfHom (rowsSuccMap f) s) (embeddingDownNatAdd 1)

private theorem toRowsGE_naturality {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)}
    (f : K ⟶ L) (s : ℕ) :
    HomologicalComplex₂.total.map f (down ℕ) ≫ toRowsGE L s =
      toRowsGE K s ≫ totalRowsGEMapOfHom f s := by
  induction s generalizing K L with
  | zero => simp [toRowsGE, totalRowsGEMapOfHom]
  | succ s ih =>
    simp only [toRowsGE, totalRowsGEMapOfHom, dropRowZero_naturality_assoc, Category.assoc,
      ← extendMap_comp, ih]

private def totalRowMapOfHom {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L) :
    (s : ℕ) → K.totalRow s ⟶ L.totalRow s
  | 0 => ((eval C (down ℕ) 0).mapHomologicalComplex (down ℕ)).map f
  | s + 1 => extendMap (totalRowMapOfHom (rowsSuccMap f) s) (embeddingDownNatAdd 1)

private theorem rowIncl_naturality {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)}
    (f : K ⟶ L) (s : ℕ) :
    totalRowMapOfHom f s ≫ rowIncl L s = rowIncl K s ≫ totalRowsGEMapOfHom f s := by
  induction s generalizing K L with
  | zero =>
    ext n : 1
    simp [rowIncl, totalRowMapOfHom, totalRowsGEMapOfHom]
  | succ s ih =>
    simp only [rowIncl, totalRowMapOfHom, totalRowsGEMapOfHom, ← extendMap_comp, ih]

private theorem rowHomologyIso_naturality {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)}
    (f : K ⟶ L) (s k : ℕ) :
    homologyMap (totalRowMapOfHom f s) (k + s) ≫ (rowHomologyIso L s k).hom =
      (rowHomologyIso K s k).hom ≫
        homologyMap (((eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).map f) k := by
  induction s generalizing K L with
  | zero => simp [rowHomologyIso, totalRowMapOfHom]
  | succ s ih =>
    simp only [rowHomologyIso, totalRowMapOfHom, Iso.trans_hom, ← Category.assoc]
    rw [extendHomologyIso_hom_naturality _ (embeddingDownNatAdd 1)
      (show (embeddingDownNatAdd 1).f (k + s) = k + (s + 1) by
        simp only [embeddingDownNatAdd_f]
        omega),
      Category.assoc, ih (rowsSuccMap f)]
    exact (Category.assoc _ _ _).symm

private theorem bicomplexRowFiltration_factors {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)}
    (f : K ⟶ L) (n : ℤ) :
    (bicomplexRowFiltration L n).Factors
      ((bicomplexRowFiltration K n).arrow ≫
        extendMap (HomologicalComplex₂.total.map f (down ℕ)) embeddingDownNat) := by
  unfold bicomplexRowFiltration
  refine kernelSubobject_factors _ _ ?_
  rw [Category.assoc, ← extendMap_comp, toRowsGE_naturality, extendMap_comp,
    ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]

/-- Morphism of row-filtration functors induced by a bicomplex morphism `f : K ⟶ L`. -/
def bicomplexRowFiltrationFunctorMap {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L) :
    CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K) ⟶
      CochainComplex.filtrationFunctor (bicomplexRowFiltration L)
        (monotone_bicomplexRowFiltration L) :=
  CochainComplex.filtrationFunctorMap (monotone_bicomplexRowFiltration K)
    (monotone_bicomplexRowFiltration L)
    (extendMap (HomologicalComplex₂.total.map f (down ℕ)) embeddingDownNat)
    (bicomplexRowFiltration_factors f)

/-- Morphism of row-filtration spectral objects induced by a bicomplex morphism `f : K ⟶ L`. -/
def bicomplexRowSpectralObjectMap {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L) :
    CochainComplex.spectralObject
        (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
          (monotone_bicomplexRowFiltration K)) ⟶
      CochainComplex.spectralObject
        (CochainComplex.filtrationFunctor (bicomplexRowFiltration L)
          (monotone_bicomplexRowFiltration L)) :=
  CochainComplex.spectralObjectMap (bicomplexRowFiltrationFunctorMap f)

theorem bicomplexRowSpectralObjectMap_abutment_naturality
    {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L) (n : ℕ) :
    ((bicomplexRowSpectralObjectMap f).hom (-n)).app (mk₁ (homOfLE bot_le)) ≫
        (bicomplexRowAbutmentIso L n).hom =
      (bicomplexRowAbutmentIso K n).hom ≫
        homologyMap (HomologicalComplex₂.total.map f (down ℕ)) n := by
  simp only [bicomplexRowAbutmentIso, bicomplexRowSpectralObjectMap, Iso.trans_hom,
    CochainComplex.filtrationAbutmentIso_hom, Category.assoc]
  rw [← Category.assoc (((CochainComplex.spectralObjectMap _).hom (-n)).app _),
    CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom, Category.assoc,
    ← homologyMap_comp_assoc]
  have hdesc :
      cokernel.map
            ((CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
              (monotone_bicomplexRowFiltration K)).map (homOfLE bot_le))
            ((CochainComplex.filtrationFunctor (bicomplexRowFiltration L)
              (monotone_bicomplexRowFiltration L)).map (homOfLE bot_le))
            ((bicomplexRowFiltrationFunctorMap f).app ⊥)
            ((bicomplexRowFiltrationFunctorMap f).app ⊤)
            ((bicomplexRowFiltrationFunctorMap f).naturality (homOfLE bot_le)) ≫
          cokernel.desc _ (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration L)
            (monotone_bicomplexRowFiltration L) ⊤)
            (by
              have hz : IsZero ((CochainComplex.filtrationFunctor (bicomplexRowFiltration L)
                  (monotone_bicomplexRowFiltration L)).obj ⊥) :=
                (IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero).of_iso
                  (CochainComplex.filtrationFunctorObjIso _ _ ⊥ ≪≫
                    Subobject.isoOfEq _ _ (CochainComplex.filtrationEInt_bot _))
              exact hz.eq_of_src _ _) =
        cokernel.desc _ (CochainComplex.filtrationFunctorArrow (bicomplexRowFiltration K)
            (monotone_bicomplexRowFiltration K) ⊤)
            (by
              have hz : IsZero ((CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
                  (monotone_bicomplexRowFiltration K)).obj ⊥) :=
                (IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero).of_iso
                  (CochainComplex.filtrationFunctorObjIso _ _ ⊥ ≪≫
                    Subobject.isoOfEq _ _ (CochainComplex.filtrationEInt_bot _))
              exact hz.eq_of_src _ _) ≫
          extendMap (HomologicalComplex₂.total.map f (down ℕ)) embeddingDownNat := by
    apply (cancel_epi (cokernel.π ((CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
        (monotone_bicomplexRowFiltration K)).map
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))).1
    simp only [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
      CochainComplex.filtrationFunctorArrow]
    exact CochainComplex.filtrationFunctorMap_app_comp
      (hF := monotone_bicomplexRowFiltration K) (hG := monotone_bicomplexRowFiltration L)
      (extendMap (HomologicalComplex₂.total.map f (down ℕ)) embeddingDownNat)
      (bicomplexRowFiltration_factors f) ⊤
  rw [hdesc, homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality _ embeddingDownNat (by simp)]

theorem bicomplexRowSpectralObjectMap_firstPage_naturality
    {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ L)
    (p : ℤ) (s k : ℕ) (hp : p + 2 * s + k = 0) :
    (spectralSequencePageMap coreE₂Cohomological (bicomplexRowSpectralObjectMap f) 2 le_rfl).f
          (p, s) ≫
        (bicomplexRowFirstPageXIso L p s k hp).hom =
      (bicomplexRowFirstPageXIso K p s k hp).hom ≫
        homologyMap (((eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).map f) k := by
  simp only [bicomplexRowFirstPageXIso, bicomplexRowSpectralObjectMap, Iso.trans_hom,
    Functor.mapIso_hom, homologyFunctor_map, Category.assoc]
  have h1 := CochainComplex.spectralSequenceFirstPageXIsoCokernel_hom_naturality
    (bicomplexRowFiltrationFunctorMap f) (p, s) s (s + 1) rfl rfl (p + s) rfl
  simp only [spectralSequenceMap_hom] at h1
  rw [reassoc_of% h1, ← homologyMap_comp_assoc]
  let g := homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : (s : ℤ) = s) rfl)
  have hgr :
      cokernel.map
            ((CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
              (monotone_bicomplexRowFiltration K)).map g)
            ((CochainComplex.filtrationFunctor (bicomplexRowFiltration L)
              (monotone_bicomplexRowFiltration L)).map g)
            ((bicomplexRowFiltrationFunctorMap f).app ((s : ℤ) : EInt))
            ((bicomplexRowFiltrationFunctorMap f).app (((s : ℤ) + 1 : ℤ) : EInt))
            ((bicomplexRowFiltrationFunctorMap f).naturality g) ≫
          (bicomplexRowGradedIso L s).hom =
        (bicomplexRowGradedIso K s).hom ≫ extendMap (totalRowMapOfHom f s) embeddingDownNat := by
    have : Mono (extendMap (rowIncl L s) embeddingDownNat) :=
      ((rowShortComplex_shortExact L s).extend embeddingDownNat).mono_f
    apply (cancel_mono (extendMap (rowIncl L s) embeddingDownNat)).1
    apply coequalizer.hom_ext
    simp only [Category.assoc, cokernel.π_desc_assoc, ← extendMap_comp, rowIncl_naturality]
    rw [extendMap_comp, pi_bicomplexRowGradedIso_hom_rowIncl,
      pi_bicomplexRowGradedIso_hom_rowIncl_assoc]
    have happ := CochainComplex.filtrationFunctorMap_app_comp
      (hF := monotone_bicomplexRowFiltration K) (hG := monotone_bicomplexRowFiltration L)
      (extendMap (HomologicalComplex₂.total.map f (down ℕ)) embeddingDownNat)
      (bicomplexRowFiltration_factors f) ((s + 1 : ℤ) : EInt)
    dsimp only [bicomplexRowFiltrationFunctorMap]
    rw [reassoc_of% happ, ← extendMap_comp, toRowsGE_naturality, extendMap_comp]
  rw [hgr, homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality_assoc _ embeddingDownNat (j := k + s) (by
      change -((k + s : ℕ) : ℤ) = p + (s : ℤ)
      omega),
    rowHomologyIso_naturality]

/-- Naturality of stabilization `spectralSequencePageXIsoEInfty` under any spectral object
morphism `φ : X ⟶ Y`, proved purely via `mapFourδ₁Toδ₀'_comp_spectralSequencePageXIsoEInfty_hom`.
-/
theorem spectralSequencePageMap_comp_pageXIsoEInfty_hom
    {X Y : Abelian.SpectralObject C EInt} (φ : X ⟶ Y) (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2)
    (hX₀ : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hX₃ : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((pq.2 + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hY₀ : IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hY₃ : IsZero ((Y.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((pq.2 + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    (spectralSequencePageMap coreE₂Cohomological φ r hr).f pq ≫
        (Y.spectralSequencePageXIsoEInfty r hr pq n hn hY₀ hY₃).hom =
      (X.spectralSequencePageXIsoEInfty r hr pq n hn hX₀ hX₃).hom ≫
        EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
          (homOfLE (coe_le_coe_add_one pq.2))
          (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
          (n - 1) n (n + 1) (sub_add_cancel n 1) rfl := by
  rw [spectralSequencePageMap_f]
  exact spectralSequencePageXMap_comp_pageXIsoEInfty_hom φ r hr pq n hn hX₀ hX₃ hY₀ hY₃

/-- If a spectral-sequence morphism vanishes at `pq` on page `r₀`, it vanishes on every page
`r ≥ r₀`. -/
theorem spectralSequencePageMap_f_eq_zero_of_le
    {X Y : Abelian.SpectralObject C EInt} (φ : X ⟶ Y) {r₀ r : ℤ} (hr₀ : 2 ≤ r₀) (hrr : r₀ ≤ r)
    (pq : ℤ × ℤ) (h0 : (spectralSequencePageMap coreE₂Cohomological φ r₀ hr₀).f pq = 0) :
    (spectralSequencePageMap coreE₂Cohomological φ r (hr₀.trans hrr)).f pq = 0 := by
  induction r, hrr using Int.leInduction with
  | base => exact h0
  | succ r hrr ih =>
    have hr : 2 ≤ r := hr₀.trans hrr
    have hr' : 2 ≤ r + 1 := hr₀.trans (Int.le_add_one hrr)
    have hnat := homologyMap_spectralSequencePageMap_comp_iso_hom coreE₂Cohomological φ
      r (r + 1) rfl hr hr' pq
    have hH : homologyMap (spectralSequencePageMap coreE₂Cohomological φ r hr) pq = 0 := by
      apply (cancel_epi (((X.spectralSequence coreE₂Cohomological).page r hr).homologyπ pq)).1
      rw [homologyπ_naturality, comp_zero]
      have hc : cyclesMap (spectralSequencePageMap coreE₂Cohomological φ r hr) pq = 0 := by
        apply (cancel_mono (((Y.spectralSequence coreE₂Cohomological).page r hr).iCycles pq)).1
        rw [HomologicalComplex.cyclesMap_i, ih, comp_zero, zero_comp]
      rw [hc, zero_comp]
    rw [hH, zero_comp] at hnat
    exact (cancel_epi _).1 (by
      rw [comp_zero]
      exact hnat.symm)

/-- In `ModuleCat R`, if a spectral-sequence endomorphism acts as `c • 𝟙` at `pq` on page `r₀`, it
acts as `c • 𝟙` at `pq` on every page `r ≥ r₀`. -/
theorem spectralSequencePageMap_f_eq_smul_of_le {R : Type u} [CommRing R]
    {X : Abelian.SpectralObject (ModuleCat.{u} R) EInt} (φ : X ⟶ X) {r₀ r : ℤ}
    (hr₀ : 2 ≤ r₀) (hrr : r₀ ≤ r) (pq : ℤ × ℤ) (c : R)
    (hc : (spectralSequencePageMap coreE₂Cohomological φ r₀ hr₀).f pq = c • 𝟙 _) :
    (spectralSequencePageMap coreE₂Cohomological φ r (hr₀.trans hrr)).f pq = c • 𝟙 _ := by
  induction r, hrr using Int.leInduction with
  | base => exact hc
  | succ r hrr ih =>
    have hr : 2 ≤ r := hr₀.trans hrr
    have hr' : 2 ≤ r + 1 := hr₀.trans (Int.le_add_one hrr)
    have hnat := homologyMap_spectralSequencePageMap_comp_iso_hom coreE₂Cohomological φ
      r (r + 1) rfl hr hr' pq
    have hH : homologyMap (spectralSequencePageMap coreE₂Cohomological φ r hr) pq = c • 𝟙 _ := by
      apply (cancel_epi (((X.spectralSequence coreE₂Cohomological).page r hr).homologyπ pq)).1
      rw [homologyπ_naturality, Linear.comp_smul, Category.comp_id]
      have hcy : cyclesMap (spectralSequencePageMap coreE₂Cohomological φ r hr) pq = c • 𝟙 _ := by
        apply (cancel_mono (((X.spectralSequence coreE₂Cohomological).page r hr).iCycles pq)).1
        rw [HomologicalComplex.cyclesMap_i, ih, Linear.comp_smul, Linear.smul_comp,
          Category.comp_id, Category.id_comp]
      rw [hcy, Linear.smul_comp, Category.id_comp]
    apply (cancel_epi (((X.spectralSequence coreE₂Cohomological).iso r (r + 1) pq rfl hr).hom)).1
    rw [← hnat, hH, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]

/-! ### 3. Filtration nilpotence and single-survivor comparison -/

/-- **Bicomplex filtration nilpotence**: if an endomorphism `f : K ⟶ K` in `ModuleCat R` satisfies,
for every `0 ≤ s ≤ q`, either vanishing on row-`s` homology in degree `q - s` or
`E³_{-q-s, s} = 0`, then `(H_q(Tot f))^{q+1} = 0`. -/
theorem pow_homologyMap_total_eq_zero_of_row_or_pageThree {R : Type u} [CommRing R]
    (K : HomologicalComplex₂ (ModuleCat.{u} R) (down ℕ) (down ℕ)) (f : K ⟶ K) (q : ℕ)
    (h : ∀ s : ℕ, s ≤ q →
      homologyMap (((eval (ModuleCat.{u} R) (down ℕ) s).mapHomologicalComplex (down ℕ)).map f)
          (q - s) = 0 ∨
        IsZero (((bicomplexRowSS K).page 3).X (-(q : ℤ) - s, s))) :
    (homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q).hom ^ (q + 1) = 0 := by
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K))
  let φ : X ⟶ X := bicomplexRowSpectralObjectMap f
  have hEInfty : ∀ s : ℕ, s ≤ q →
      EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ ((s : ℤ) : EInt)))
        (homOfLE (coe_le_coe_add_one (s : ℤ)))
        (homOfLE (le_top : (((s : ℤ) + 1 : ℤ) : EInt) ≤ ⊤)) (-q - 1) (-q) (-q + 1)
        (sub_add_cancel (-q : ℤ) 1) rfl = 0 := by
    intro s hs
    let pq : ℤ × ℤ := (-(q : ℤ) - s, s)
    let r : ℤ := (q : ℤ) + 3
    have hpr : (spectralSequencePageMap coreE₂Cohomological φ r (by omega)).f pq = 0 := by
      rcases h s hs with hrow | hz3
      · have hp2 : (spectralSequencePageMap coreE₂Cohomological φ 2 le_rfl).f pq = 0 := by
          have hnat := bicomplexRowSpectralObjectMap_firstPage_naturality f (-(q : ℤ) - s) s
            (q - s) (by omega)
          rw [hrow, comp_zero] at hnat
          exact (cancel_mono (bicomplexRowFirstPageXIso K (-(q : ℤ) - s) s (q - s)
            (by omega)).hom).1 (by
      rw [zero_comp]
      exact hnat)
        exact spectralSequencePageMap_f_eq_zero_of_le φ le_rfl (by omega) pq hp2
      · have hp3 : (spectralSequencePageMap coreE₂Cohomological φ 3 (by omega)).f pq = 0 :=
          hz3.eq_of_src _ _
        exact spectralSequencePageMap_f_eq_zero_of_le φ (by omega) (by omega) pq hp3
    have hX0 := CochainComplex.isZero_spectralObject_H_bot (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K) (pq.2 - r + 2) (-(q : ℤ) + 1)
      (Subobject.isZero_homology_of_eq_bot _ (bicomplexRowFiltration_eq_bot K _ (by
        dsimp [pq, r]
        omega)) _)
    have hX3 := CochainComplex.isZero_spectralObject_H_top (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K) (pq.2 + r - 1) (-(q : ℤ) - 1)
      (isZero_homology_cokernel_bicomplexRowFiltration_arrow K _ _ (by
        dsimp [pq, r]
        omega))
    have hnat := spectralSequencePageMap_comp_pageXIsoEInfty_hom φ r (by omega) pq (-q)
      (by
        dsimp [pq]
        omega) hX0 hX3 hX0 hX3
    rw [hpr, zero_comp] at hnat
    exact (cancel_epi (X.spectralSequencePageXIsoEInfty r (by omega) pq (-q)
      (by
        dsimp [pq]
        omega) hX0 hX3).hom).1 (by
      rw [comp_zero]
      exact hnat.symm)
  have hfil : ∀ m : ℕ, m ≤ q + 1 →
      (opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ ((m : ℤ) : EInt)))
        (homOfLE (le_top : ((m : ℤ) : EInt) ≤ ⊤)) (-q)).hom ^ m = 0 := by
    intro m hm
    induction m with
    | zero =>
      have hz0 : IsZero (X.abutmentFiltration 0 (-q)) :=
        CochainComplex.isZero_filtrationAbutmentFiltration _ _
          (bicomplexRowFiltration_eq_bot K 0 le_rfl) (-q)
      have hid : 𝟙 (X.abutmentFiltration 0 (-q)) = 0 := hz0.eq_of_src _ _
      exact (congrArg ModuleCat.Hom.hom hid).trans (ModuleCat.hom_zero ..)
    | succ m ih =>
      have hm' : m ≤ q := by omega
      let f₁ := homOfLE (bot_le : (⊥ : EInt) ≤ ((m : ℤ) : EInt))
      let f₂ := homOfLE (coe_le_coe_add_one (m : ℤ))
      let f₃ := homOfLE (le_top : (((m : ℤ) + 1 : ℤ) : EInt) ≤ ⊤)
      have hsc := X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact f₁ f₂ f₃
        (homOfLE bot_le) (homOfLE le_top)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
      let iMap : X.abutmentFiltration (m : ℤ) (-q) ⟶ X.abutmentFiltration ((m : ℤ) + 1) (-q) :=
        X.opcyclesMap f₁ (homOfLE le_top) (homOfLE bot_le) f₃
          (threeδ₂Toδ₁ f₁ f₂ f₃ (homOfLE bot_le) (homOfLE le_top)
            (Subsingleton.elim _ _) (Subsingleton.elim _ _)) (-q)
      let pMap : X.abutmentFiltration ((m : ℤ) + 1) (-q) ⟶ X.EInfty (m : ℤ) (-q) :=
        X.opcyclesToE f₁ f₂ f₃ (homOfLE bot_le) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
          (sub_add_cancel (-q : ℤ) 1) rfl
      let ψ₁ := opcyclesMapOfHom φ f₁ (homOfLE le_top) (-q)
      let ψ₂ := opcyclesMapOfHom φ (homOfLE bot_le) f₃ (-q)
      have hcomm : iMap ≫ ψ₂ = ψ₁ ≫ iMap := opcyclesMap_opcyclesMapOfHom φ _ _ (-q) _ _ _
      have hcomm_lin : ψ₂.hom.comp iMap.hom = iMap.hom.comp ψ₁.hom :=
        (ModuleCat.hom_comp _ _).symm.trans
          ((congrArg ModuleCat.Hom.hom hcomm).trans (ModuleCat.hom_comp _ _))
      have hcomm_pow : ∀ k : ℕ, (ψ₂.hom ^ k).comp iMap.hom = iMap.hom.comp (ψ₁.hom ^ k) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
            LinearMap.id_comp, LinearMap.comp_id]
        | succ k ihk =>
          calc (ψ₂.hom ^ (k + 1)).comp iMap.hom
              = (ψ₂.hom ^ k).comp (ψ₂.hom.comp iMap.hom) := by
                rw [pow_succ]
                rfl
            _ = ((ψ₂.hom ^ k).comp iMap.hom).comp ψ₁.hom := by
                rw [hcomm_lin]
                rfl
            _ = iMap.hom.comp (ψ₁.hom ^ (k + 1)) := by
                rw [ihk, pow_succ]
                rfl
      have hkill : ψ₂ ≫ pMap = 0 := by
        dsimp only [ψ₂, pMap]
        rw [opcyclesMapOfHom_opcyclesToE, hEInfty m hm', comp_zero]
      obtain ⟨g0, hg0⟩ := KernelFork.IsLimit.lift' hsc.fIsKernel ψ₂ hkill
      let g : X.abutmentFiltration ((m : ℤ) + 1) (-q) ⟶ X.abutmentFiltration (m : ℤ) (-q) := g0
      have hg_lin : iMap.hom.comp g.hom = ψ₂.hom :=
        (ModuleCat.hom_comp _ _).symm.trans (congrArg ModuleCat.Hom.hom hg0)
      have hpow_succ : ψ₂.hom ^ (m + 1) = 0 := by
        have h1 : ψ₂.hom ^ (m + 1) = ((ψ₂.hom ^ m).comp iMap.hom).comp g.hom := by
          rw [pow_succ, Module.End.mul_eq_comp, ← hg_lin, LinearMap.comp_assoc]
        rw [h1, hcomm_pow m, ih (by omega), LinearMap.comp_zero, LinearMap.zero_comp]
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_succ _
      simpa [ψ₂, f₃, hcast] using hpow_succ
  have : IsIso (X.abutmentFiltrationι ((q : ℤ) + 1) (-q)) :=
    Abelian.SpectralObject.isIso_abutmentFiltrationι _
      (CochainComplex.isZero_spectralObject_H_top _ _ ((q : ℤ) + 1) (-q)
        (isZero_homology_cokernel_bicomplexRowFiltration_arrow K ((q : ℤ) + 1) (-q) (by omega)))
  let e : X.abutmentFiltration ((q : ℤ) + 1) (-q) ≅ (K.total (down ℕ)).homology q :=
    asIso (X.abutmentFiltrationι ((q : ℤ) + 1) (-q)) ≪≫ bicomplexRowAbutmentIso K q
  let ψq := opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ (((q : ℤ) + 1 : ℤ) : EInt)))
    (homOfLE (le_top : (((q : ℤ) + 1 : ℤ) : EInt) ≤ ⊤)) (-q)
  have hconj : ψq ≫ e.hom = e.hom ≫ homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q := by
    dsimp only [e, Iso.trans_hom, asIso_hom]
    rw [← Category.assoc, Abelian.SpectralObject.abutmentFiltrationι_eq,
      opcyclesMapOfHom_fromOpcycles, Category.assoc,
      bicomplexRowSpectralObjectMap_abutment_naturality f q, Category.assoc]
  have hconj_lin : (homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q).hom.comp e.hom.hom =
      e.hom.hom.comp ψq.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hconj.symm).trans (ModuleCat.hom_comp _ _))
  have hconj_pow : ∀ k : ℕ,
      ((homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q).hom ^ k).comp e.hom.hom =
        e.hom.hom.comp (ψq.hom ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
        LinearMap.id_comp, LinearMap.comp_id]
    | succ k ihk =>
      calc ((homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q).hom ^ (k + 1)).comp
              e.hom.hom
          = ((homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q).hom ^ k).comp
              ((homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q).hom.comp e.hom.hom) := by
            rw [pow_succ]
            rfl
        _ = (((homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q).hom ^ k).comp
              e.hom.hom).comp ψq.hom := by
          rw [hconj_lin]
          rfl
        _ = e.hom.hom.comp (ψq.hom ^ (k + 1)) := by
          rw [ihk, pow_succ]
          rfl
  have h0 := hconj_pow (q + 1)
  have hfilq : ψq.hom ^ (q + 1) = 0 := by
    have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := Nat.cast_succ _
    simpa [ψq, hcast] using hfil (q + 1) le_rfl
  rw [hfilq, LinearMap.comp_zero] at h0
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).1 inferInstance y
  exact LinearMap.congr_fun h0 x

/-- **Single-survivor abutment comparison**: if every row `s ≤ q` with `s ≠ s₀` has
`E³_{-q-s, s} = 0`, then `H_q(Tot K) ≅ E^r_{-q-s₀, s₀}` for every stabilized page `r`. -/
def bicomplexRowSingleSurvivorIso
    (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (q s₀ : ℕ) (hs₀ : s₀ ≤ q)
    (r : ℤ) (hr : 2 ≤ r) (h₀ : (s₀ : ℤ) + 2 ≤ r) (h₃ : 2 < -(q : ℤ) + s₀ + r)
    (hvan : ∀ s : ℕ, s ≤ q → s ≠ s₀ →
      IsZero (((bicomplexRowSS K).page 3).X (-(q : ℤ) - s, s))) :
    (K.total (down ℕ)).homology q ≅ ((bicomplexRowSS K).page r).X (-(q : ℤ) - s₀, s₀) := by
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K))
  have hvanE : ∀ s : ℕ, s ≤ q → s ≠ s₀ → IsZero (X.EInfty s (-q)) := by
    intro s hs hne
    let rs : ℤ := (q : ℤ) + 3
    have hz := (bicomplexRowSS K).isZero_page_X_of_le (r := 3) (by omega) (hvan s hs hne) rs
      (by
      dsimp [rs]
      omega)
    have hstab := bicomplexRowPageXIsoEInfty K rs (by
      dsimp [rs]
      omega) (-(q : ℤ) - s, s)
      (by
      dsimp [rs]
      omega) (by
      dsimp [rs]
      omega)
    exact hz.of_iso (hstab ≪≫ eqToIso (congrArg (X.EInfty s) (by
      dsimp
      omega))).symm
  have hbelow : ∀ m : ℕ, m ≤ s₀ → IsZero (X.abutmentFiltration m (-q)) := by
    intro m hm
    induction m with
    | zero =>
      exact CochainComplex.isZero_filtrationAbutmentFiltration _ _
        (bicomplexRowFiltration_eq_bot K 0 le_rfl) (-q)
    | succ m ih =>
      have hsc := X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((m : ℤ) : EInt)))
        (homOfLE (coe_le_coe_add_one (m : ℤ)))
        (homOfLE (le_top : (((m : ℤ) + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE bot_le) (homOfLE le_top)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
      have hz2 := hsc.exact.isZero_X₂ ((ih (by omega)).eq_of_src _ _)
        ((hvanE m (by omega) (by omega)).eq_of_tgt _ _)
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_succ _
      simpa [hcast] using hz2
  have : IsIso (X.abutmentFiltrationι ((q : ℤ) + 1) (-q)) :=
    Abelian.SpectralObject.isIso_abutmentFiltrationι _
      (CochainComplex.isZero_spectralObject_H_top _ _ ((q : ℤ) + 1) (-q)
        (isZero_homology_cokernel_bicomplexRowFiltration_arrow K ((q : ℤ) + 1) (-q) (by omega)))
  let hstepIso : ∀ m : ℕ, s₀ + 1 ≤ m → m ≤ q →
      (X.abutmentFiltration (m : ℤ) (-q) ≅ X.abutmentFiltration ((m : ℤ) + 1) (-q)) := by
    intro m hm1 hm2
    let sc := X.shortComplexOpcyclesThreeδ₂Toδ₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((m : ℤ) : EInt)))
      (homOfLE (coe_le_coe_add_one (m : ℤ)))
      (homOfLE (le_top : (((m : ℤ) + 1 : ℤ) : EInt) ≤ ⊤))
      (homOfLE bot_le) (homOfLE le_top)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
    have hsc : sc.ShortExact := X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact ..
    have : Mono sc.f := hsc.mono_f
    have : Epi sc.f := hsc.exact.epi_f ((hvanE m (by omega) (by omega)).eq_of_tgt _ _)
    exact @asIso _ _ _ _ sc.f (isIso_of_mono_of_epi sc.f)
  let hchain : ∀ d : ℕ, s₀ + 1 + d ≤ q + 1 →
      (X.abutmentFiltration ((s₀ + 1 : ℕ) : ℤ) (-q) ≅
        X.abutmentFiltration ((s₀ + 1 + d : ℕ) : ℤ) (-q)) := by
    intro d hd
    induction d with
    | zero => exact Iso.refl _
    | succ d ih =>
      exact ih (by omega) ≪≫ hstepIso (s₀ + 1 + d) (by omega) (by omega) ≪≫
        eqToIso (congrArg (fun z : ℤ ↦ X.abutmentFiltration z (-q)) (by
          push_cast
          ring))
  let sc₀ := X.shortComplexOpcyclesThreeδ₂Toδ₁
    (homOfLE (bot_le : (⊥ : EInt) ≤ ((s₀ : ℤ) : EInt)))
    (homOfLE (coe_le_coe_add_one (s₀ : ℤ)))
    (homOfLE (le_top : (((s₀ : ℤ) + 1 : ℤ) : EInt) ≤ ⊤))
    (homOfLE bot_le) (homOfLE le_top)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
  have hsc₀ : sc₀.ShortExact := X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact ..
  have : Epi sc₀.g := hsc₀.epi_g
  have : Mono sc₀.g := hsc₀.exact.mono_g ((hbelow s₀ le_rfl).eq_of_src _ _)
  have hstab := bicomplexRowPageXIsoEInfty K r hr (-(q : ℤ) - s₀, s₀) h₀ (by
      dsimp
      omega)
  exact (bicomplexRowAbutmentIso K q).symm ≪≫
    (asIso (X.abutmentFiltrationι ((q : ℤ) + 1) (-q))).symm ≪≫
    eqToIso (congrArg (fun z : ℤ ↦ X.abutmentFiltration z (-q)) (by omega)) ≪≫
    (hchain (q - s₀) (by omega)).symm ≪≫
    eqToIso (congrArg (fun z : ℤ ↦ X.abutmentFiltration z (-q)) (by
          push_cast
          ring)) ≪≫
    @asIso _ _ _ _ sc₀.g (isIso_of_mono_of_epi sc₀.g) ≪≫
    eqToIso (congrArg (X.EInfty s₀) (by
      dsimp
      omega)) ≪≫
    hstab.symm

/-- If a bicomplex endomorphism `f : K ⟶ K` in `ModuleCat R` acts as `c • 𝟙` on the unique
surviving `E²`-entry `(q - s₀, s₀)`, then `H_q(Tot f) = c • 𝟙`. -/
theorem homologyMap_total_eq_smul_of_single_survivor {R : Type u} [CommRing R]
    (K : HomologicalComplex₂ (ModuleCat.{u} R) (down ℕ) (down ℕ)) (f : K ⟶ K)
    (q s₀ : ℕ) (hs₀ : s₀ ≤ q) (c : R)
    (hvan : ∀ s : ℕ, s ≤ q → s ≠ s₀ →
      IsZero (((bicomplexRowSS K).page 3).X (-(q : ℤ) - s, s)))
    (hact : homologyMap (((eval (ModuleCat.{u} R) (down ℕ) s₀).mapHomologicalComplex
      (down ℕ)).map f) (q - s₀) = c • 𝟙 _) :
    homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q = c • 𝟙 _ := by
  let X := CochainComplex.spectralObject
    (CochainComplex.filtrationFunctor (bicomplexRowFiltration K)
      (monotone_bicomplexRowFiltration K))
  let φ : X ⟶ X := bicomplexRowSpectralObjectMap f
  let r : ℤ := (q : ℤ) + 3
  have hp2 : (spectralSequencePageMap coreE₂Cohomological φ 2 le_rfl).f (-(q : ℤ) - s₀, s₀) =
      c • 𝟙 _ := by
    have hnat := bicomplexRowSpectralObjectMap_firstPage_naturality f (-(q : ℤ) - s₀) s₀ (q - s₀)
      (by omega)
    rw [hact, Linear.comp_smul, Category.comp_id, ← Category.id_comp
      (bicomplexRowFirstPageXIso K (-(q : ℤ) - s₀) s₀ (q - s₀) (by omega)).hom,
      ← Linear.smul_comp] at hnat
    exact (cancel_mono (bicomplexRowFirstPageXIso K (-(q : ℤ) - s₀) s₀ (q - s₀)
      (by omega)).hom).1 hnat
  have hpr := spectralSequencePageMap_f_eq_smul_of_le φ le_rfl (by
      dsimp [r]
      omega : (2 : ℤ) ≤ r)
    (-(q : ℤ) - s₀, s₀) c hp2
  have hX0 := CochainComplex.isZero_spectralObject_H_bot (bicomplexRowFiltration K)
    (monotone_bicomplexRowFiltration K) ((s₀ : ℤ) - r + 2) (-(q : ℤ) + 1)
    (Subobject.isZero_homology_of_eq_bot _ (bicomplexRowFiltration_eq_bot K _ (by
      dsimp [r]
      omega)) _)
  have hX3 := CochainComplex.isZero_spectralObject_H_top (bicomplexRowFiltration K)
    (monotone_bicomplexRowFiltration K) ((s₀ : ℤ) + r - 1) (-(q : ℤ) - 1)
    (isZero_homology_cokernel_bicomplexRowFiltration_arrow K _ _ (by
      dsimp [r]
      omega))
  have hEInfty_s₀ :
      EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ ((s₀ : ℤ) : EInt)))
        (homOfLE (coe_le_coe_add_one (s₀ : ℤ)))
        (homOfLE (le_top : (((s₀ : ℤ) + 1 : ℤ) : EInt) ≤ ⊤)) (-q - 1) (-q) (-q + 1)
        (sub_add_cancel (-q : ℤ) 1) rfl = c • 𝟙 _ := by
    have hnat := spectralSequencePageMap_comp_pageXIsoEInfty_hom φ r (by
      dsimp [r]
      omega)
      (-(q : ℤ) - s₀, s₀) (-q) (by omega) hX0 hX3 hX0 hX3
    rw [hpr, Linear.smul_comp, Category.id_comp, ← Category.comp_id
      (X.spectralSequencePageXIsoEInfty r (by
      dsimp [r]
      omega) (-(q : ℤ) - s₀, s₀) (-q) (by omega)
        hX0 hX3).hom, ← Linear.comp_smul] at hnat
    exact (cancel_epi (X.spectralSequencePageXIsoEInfty r (by
      dsimp [r]
      omega)
      (-(q : ℤ) - s₀, s₀) (-q) (by omega) hX0 hX3).hom).1 hnat.symm
  have hvanE : ∀ s : ℕ, s ≤ q → s ≠ s₀ → IsZero (X.EInfty s (-q)) := by
    intro s hs hne
    have hz := (bicomplexRowSS K).isZero_page_X_of_le (r := 3) (by omega) (hvan s hs hne) r
      (by
      dsimp [r]
      omega)
    have hstab := bicomplexRowPageXIsoEInfty K r (by
      dsimp [r]
      omega) (-(q : ℤ) - s, s)
      (by
      dsimp [r]
      omega) (by
      dsimp [r]
      omega)
    exact hz.of_iso (hstab ≪≫ eqToIso (congrArg (X.EInfty s) (by
      dsimp
      omega))).symm
  have hbelow : ∀ m : ℕ, m ≤ s₀ → IsZero (X.abutmentFiltration m (-q)) := by
    intro m hm
    induction m with
    | zero =>
      exact CochainComplex.isZero_filtrationAbutmentFiltration _ _
        (bicomplexRowFiltration_eq_bot K 0 le_rfl) (-q)
    | succ m ih =>
      have hsc := X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((m : ℤ) : EInt)))
        (homOfLE (coe_le_coe_add_one (m : ℤ)))
        (homOfLE (le_top : (((m : ℤ) + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE bot_le) (homOfLE le_top)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
      have hz2 := hsc.exact.isZero_X₂ ((ih (by omega)).eq_of_src _ _)
        ((hvanE m (by omega) (by omega)).eq_of_tgt _ _)
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_succ _
      simpa [hcast] using hz2
  have hfil : ∀ m : ℕ, m ≤ q + 1 →
      opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ ((m : ℤ) : EInt)))
        (homOfLE (le_top : ((m : ℤ) : EInt) ≤ ⊤)) (-q) = c • 𝟙 _ := by
    intro m hm
    induction m with
    | zero =>
      exact (CochainComplex.isZero_filtrationAbutmentFiltration _ _
        (bicomplexRowFiltration_eq_bot K 0 le_rfl) (-q)).eq_of_src _ _
    | succ m ih =>
      let f₁ := homOfLE (bot_le : (⊥ : EInt) ≤ ((m : ℤ) : EInt))
      let f₂ := homOfLE (coe_le_coe_add_one (m : ℤ))
      let f₃ := homOfLE (le_top : (((m : ℤ) + 1 : ℤ) : EInt) ≤ ⊤)
      have hsc := X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact f₁ f₂ f₃
        (homOfLE bot_le) (homOfLE le_top)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
      let iMap : X.abutmentFiltration (m : ℤ) (-q) ⟶ X.abutmentFiltration ((m : ℤ) + 1) (-q) :=
        X.opcyclesMap f₁ (homOfLE le_top) (homOfLE bot_le) f₃
          (threeδ₂Toδ₁ f₁ f₂ f₃ (homOfLE bot_le) (homOfLE le_top)
            (Subsingleton.elim _ _) (Subsingleton.elim _ _)) (-q)
      let pMap : X.abutmentFiltration ((m : ℤ) + 1) (-q) ⟶ X.EInfty (m : ℤ) (-q) :=
        X.opcyclesToE f₁ f₂ f₃ (homOfLE bot_le) (Subsingleton.elim _ _) (-q - 1) (-q) (-q + 1)
          (sub_add_cancel (-q : ℤ) 1) rfl
      let ψ₁ := opcyclesMapOfHom φ f₁ (homOfLE le_top) (-q)
      let ψ₂ := opcyclesMapOfHom φ (homOfLE bot_le) f₃ (-q)
      have hres : ψ₂ = c • 𝟙 _ := by
        by_cases hm_eq : m = s₀
        · subst hm_eq
          have : Mono pMap := hsc.exact.mono_g ((hbelow m le_rfl).eq_of_src _ _)
          have htop : ψ₂ ≫ pMap = pMap ≫ EMap φ f₁ f₂ f₃ (-q - 1) (-q) (-q + 1)
              (sub_add_cancel (-q : ℤ) 1) rfl :=
            opcyclesMapOfHom_opcyclesToE φ ..
          apply (cancel_mono pMap).1
          rw [htop, hEInfty_s₀, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
            Category.id_comp]
        · have : Epi iMap := hsc.exact.epi_f ((hvanE m (by omega) hm_eq).eq_of_tgt _ _)
          have hcomm : iMap ≫ ψ₂ = ψ₁ ≫ iMap := opcyclesMap_opcyclesMapOfHom φ _ _ (-q) _ _ _
          apply (cancel_epi iMap).1
          rw [hcomm, show ψ₁ = c • 𝟙 _ from ih (by omega), Linear.smul_comp, Category.id_comp,
            Linear.comp_smul, Category.comp_id]
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_succ _
      simpa [ψ₂, f₃, hcast] using hres
  have : IsIso (X.abutmentFiltrationι ((q : ℤ) + 1) (-q)) :=
    Abelian.SpectralObject.isIso_abutmentFiltrationι _
      (CochainComplex.isZero_spectralObject_H_top _ _ ((q : ℤ) + 1) (-q)
        (isZero_homology_cokernel_bicomplexRowFiltration_arrow K ((q : ℤ) + 1) (-q) (by omega)))
  let e : X.abutmentFiltration ((q : ℤ) + 1) (-q) ≅ (K.total (down ℕ)).homology q :=
    asIso (X.abutmentFiltrationι ((q : ℤ) + 1) (-q)) ≪≫ bicomplexRowAbutmentIso K q
  have hconj : opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ (((q : ℤ) + 1 : ℤ) : EInt)))
        (homOfLE (le_top : (((q : ℤ) + 1 : ℤ) : EInt) ≤ ⊤)) (-q) ≫ e.hom =
      e.hom ≫ homologyMap (HomologicalComplex₂.total.map f (down ℕ)) q := by
    dsimp only [e, Iso.trans_hom, asIso_hom]
    rw [← Category.assoc, Abelian.SpectralObject.abutmentFiltrationι_eq,
      opcyclesMapOfHom_fromOpcycles, Category.assoc,
      bicomplexRowSpectralObjectMap_abutment_naturality f q, Category.assoc]
  have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := Nat.cast_succ _
  have hfilq := hfil (q + 1) le_rfl
  rw [hcast] at hfilq
  rw [hfilq, Linear.smul_comp, Category.id_comp, ← Category.comp_id e.hom, ← Linear.comp_smul]
    at hconj
  exact (cancel_epi e.hom).1 hconj.symm

end BicomplexRowFiltration

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
