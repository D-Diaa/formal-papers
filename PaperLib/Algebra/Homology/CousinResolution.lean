/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.Ext.AcyclicResolution

/-!
# Spliced Cousin Resolutions, Even-Degree Staircases, and Finite-Strip Spectral Sequence Collapse

General homological algebra infrastructure for splicing short exact sequences into finite acyclic
resolutions (Cousin complexes), deducing exactness of even-degree staircases in low rank, and
proving finite-strip and even-internal-degree collapse of spectral sequences. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.splicedCousinObj`, `PaperLib.CategoryTheory.splicedCousinDiff`,
  `PaperLib.CategoryTheory.splicedCousinComplex`, `PaperLib.CategoryTheory.splicedCousinAug`:
  spliced Cousin cochain complex of length `r` and its augmentation `M r ⟶ K.X 0`.
* `PaperLib.CategoryTheory.splicedCousinExtAddEquivHomology`: additive equivalence computing
  `Extⁿ(P, M r)` as `Hⁿ(G(K))` for a `Hom(P, -)`-acyclic spliced Cousin resolution.
* `PaperLib.CategoryTheory.SpectralSequence.adamsShape`,
  `PaperLib.CategoryTheory.SpectralSequence.cohomSpectralShape`: Adams and cohomological
  `ℤ × ℤ`-indexed spectral sequence differential shapes.
* `PaperLib.CategoryTheory.SpectralSequence.pageXIsoOfVanishingD`,
  `PaperLib.CategoryTheory.SpectralSequence.stripCollapsePageXIso`,
  `PaperLib.CategoryTheory.SpectralSequence.stripCollapseNonnegPageXIso`,
  `PaperLib.CategoryTheory.SpectralSequence.e2CollapsePageXIso`: canonical page stabilization
  isomorphisms from vanishing differentials, finite vertical strip support, and width-`≤ 2`
  even-internal-degree collapse at `E₂`.

## Main results

* `PaperLib.CategoryTheory.splicedCousinComplex_isZero_of_gt`,
  `PaperLib.CategoryTheory.splicedCousinAug_comp_d`,
  `PaperLib.CategoryTheory.mono_splicedCousinAug`,
  `PaperLib.CategoryTheory.splicedCousinAug_exact`,
  `PaperLib.CategoryTheory.splicedCousinComplex_exactAt_succ`,
  `PaperLib.CategoryTheory.subsingleton_ext_of_splicedCousin_gt`: exactness of spliced Cousin
  resolutions and cohomological dimension vanishing above length `r`.
* `PaperLib.CategoryTheory.evenStaircase_exact_of_even_modules`,
  `PaperLib.CategoryTheory.evenStaircase_subsingleton_castSucc_of_injective`,
  `PaperLib.CategoryTheory.evenStaircase_subsingleton_succ_of_surjective`,
  `PaperLib.CategoryTheory.evenStaircase_exact_of_injective`,
  `PaperLib.CategoryTheory.evenStaircase_exact_rank_one`,
  `PaperLib.CategoryTheory.evenStaircase_exact_rank_two`,
  `PaperLib.CategoryTheory.evenStaircase_exact_rank_three`,
  `PaperLib.CategoryTheory.evenStaircase_shortExact_moduleCat`: parity splitting, propagation, and
  automatic low-rank (`r ≤ 3`) short exactness for `ℤ`-graded staircases.
* `PaperLib.CategoryTheory.SpectralSequence.strip_collapse_page_d_eq_zero`,
  `PaperLib.CategoryTheory.SpectralSequence.strip_collapse_nonneg_page_d_eq_zero`,
  `PaperLib.CategoryTheory.SpectralSequence.even_page_d_eq_zero_of_even_support`,
  `PaperLib.CategoryTheory.SpectralSequence.e2_collapse_d_eq_zero_of_width_le_two_and_even_support`:
  differential vanishing on finite strips and even-internal-degree spectral sequences.

## References

* R. Hartshorne, *Residues and Duality*, Lecture Notes in Mathematics **20**, Springer-Verlag,
  Berlin, 1966, `doi:10.1007/bfb0080482`.
* R. Y. Sharp, *The cousin complex for a module over a commutative Noetherian ring*, Math. Z.
  **112** (1969), no. 5, 340–356, `doi:10.1007/bf01110229`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, ISBN `0-521-43500-5`,
  `doi:10.1017/cbo9781139644136`.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics **58**, Cambridge University Press, 2000, ISBN `0-521-56759-9`,
  `doi:10.1017/cbo9780511626289`.

## Tags

homological algebra, Cousin resolution, acyclic resolution, Ext, spectral sequence,
finite-strip collapse
-/

public section

open CategoryTheory

universe t w v u

namespace PaperLib.CategoryTheory

/-! ### 1. Spliced Cousin Resolutions from Short Exact Sequences -/

section SplicedCousin

open Category Limits Abelian ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C]

section ComplexDef

variable {r : ℕ} {M A : Fin (r + 1) → C}

/-- The degree-`k` object of the spliced Cousin resolution of length `r`:
`A ⟨r - k, _⟩` for `k ≤ r`, and the zero object `0` for `k > r`. -/
@[expose] noncomputable def splicedCousinObj (A : Fin (r + 1) → C) (k : ℕ) : C :=
  if h : k ≤ r then A ⟨r - k, by omega⟩ else 0

lemma splicedCousinObj_def (A : Fin (r + 1) → C) (k : ℕ) :
    splicedCousinObj A k = if h : k ≤ r then A ⟨r - k, by omega⟩ else 0 :=
  rfl

@[simp]
lemma splicedCousinObj_of_le (A : Fin (r + 1) → C) {k : ℕ} (hk : k ≤ r) :
    splicedCousinObj A k = A ⟨r - k, by omega⟩ :=
  dite_eq_left hk

@[simp]
lemma splicedCousinObj_of_gt (A : Fin (r + 1) → C) {k : ℕ} (hk : r < k) :
    splicedCousinObj A k = 0 :=
  dite_eq_right (by omega)

variable (ι : ∀ i : Fin (r + 1), M i ⟶ A i) (π : ∀ i : Fin r, A i.succ ⟶ M i.castSucc)

/-- The degree-`k` differential of the spliced Cousin complex: for `k < r`, the composite
`A (r - k) --π--> M (r - k - 1) --ι--> A (r - k - 1)` transported along object equalities;
for `k ≥ r`, the zero morphism. -/
@[expose] noncomputable def splicedCousinDiff (k : ℕ) :
    splicedCousinObj A k ⟶ splicedCousinObj A (k + 1) :=
  if h : k < r then
    let j : Fin r := ⟨r - 1 - k, by omega⟩
    eqToHom (by rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp [j]; omega) ≫
      π j ≫ ι j.castSucc ≫
      eqToHom (by rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp [j]; omega)
  else
    0

lemma splicedCousinDiff_def (k : ℕ) :
    splicedCousinDiff ι π k =
      if h : k < r then
        let j : Fin r := ⟨r - 1 - k, by omega⟩
        eqToHom (by rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp [j]; omega) ≫
          π j ≫ ι j.castSucc ≫
          eqToHom (by rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp [j]; omega)
      else
        0 :=
  rfl

lemma splicedCousinDiff_of_lt {k : ℕ} (hk : k < r) :
    splicedCousinDiff ι π k =
      eqToHom (by rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp; omega) ≫
        π ⟨r - 1 - k, by omega⟩ ≫ ι (⟨r - 1 - k, by omega⟩ : Fin r).castSucc ≫
        eqToHom (by rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp; omega) :=
  dite_eq_left hk

@[simp]
lemma splicedCousinDiff_of_ge {k : ℕ} (hk : r ≤ k) :
    splicedCousinDiff ι π k = 0 :=
  dite_eq_right (by omega)

omit [Abelian C] in
private lemma eqToHom_comp_ι {a b : Fin (r + 1)} (h : a = b) :
    eqToHom (congrArg M h) ≫ ι b = ι a ≫ eqToHom (congrArg A h) := by
  subst h
  simp

private lemma eqToHom_comp_pi_of_fin_eq (hzero : ∀ i : Fin r, ι i.succ ≫ π i = 0)
    {a : Fin (r + 1)} {j : Fin r} (haj : a = j.succ) :
    ι a ≫ eqToHom (congrArg A haj) ≫ π j = 0 := by
  subst haj
  simpa using hzero j

private lemma ι_comp_eqToHom_comp_pi (hzero : ∀ i : Fin r, ι i.succ ≫ π i = 0)
    {a : Fin (r + 1)} {X : C} {j : Fin r}
    (h₁ : A a = X) (h₂ : X = A j.succ) (haj : a = j.succ) :
    ι a ≫ eqToHom h₁ ≫ eqToHom h₂ ≫ π j = 0 := by
  rw [← assoc (eqToHom h₁), eqToHom_trans]
  exact eqToHom_comp_pi_of_fin_eq ι π hzero haj

@[reassoc]
lemma splicedCousinDiff_comp (hzero : ∀ i : Fin r, ι i.succ ≫ π i = 0) (k : ℕ) :
    splicedCousinDiff ι π k ≫ splicedCousinDiff ι π (k + 1) = 0 := by
  by_cases h₂ : k + 1 < r
  · have h₁ : k < r := by omega
    rw [splicedCousinDiff_of_lt ι π h₁, splicedCousinDiff_of_lt ι π h₂]
    let j₁ : Fin r := ⟨r - 1 - k, by omega⟩
    let j₂ : Fin r := ⟨r - 1 - (k + 1), by omega⟩
    have hj : j₁.castSucc = j₂.succ := by ext; dsimp [j₁, j₂]; omega
    have hA₁ : A j₁.castSucc = splicedCousinObj A (k + 1) := by
      rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp [j₁]; omega
    have hA₂ : splicedCousinObj A (k + 1) = A j₂.succ := by
      rw [splicedCousinObj_of_le A (by omega)]; congr 1; ext; dsimp [j₂]; omega
    simp only [assoc]
    have hmid := ι_comp_eqToHom_comp_pi ι π hzero hA₁ hA₂ hj
    rw [reassoc_of% hmid, zero_comp, comp_zero, comp_zero]
  · rw [splicedCousinDiff_of_ge ι π (k := k + 1) (by omega), comp_zero]

/-- **Spliced Cousin cochain complex** associated to composable maps
`M (i + 1) --ι--> A (i + 1) --π--> M i` with `ι (i + 1) ≫ π i = 0`. In degree `k ≤ r` it has
object `A (r - k)`, and in degrees `k > r` it is zero. -/
@[expose] noncomputable def splicedCousinComplex (hzero : ∀ i : Fin r, ι i.succ ≫ π i = 0) :
    CochainComplex C ℕ :=
  CochainComplex.of (splicedCousinObj A) (splicedCousinDiff ι π)
    (splicedCousinDiff_comp ι π hzero)

variable (hzero : ∀ i : Fin r, ι i.succ ≫ π i = 0)

lemma splicedCousinComplex_X (k : ℕ) :
    (splicedCousinComplex ι π hzero).X k = splicedCousinObj A k :=
  rfl

@[simp]
lemma splicedCousinComplex_X_of_le {k : ℕ} (hk : k ≤ r) :
    (splicedCousinComplex ι π hzero).X k = A ⟨r - k, by omega⟩ :=
  splicedCousinObj_of_le A hk

@[simp]
lemma splicedCousinComplex_X_of_gt {k : ℕ} (hk : r < k) :
    (splicedCousinComplex ι π hzero).X k = 0 :=
  splicedCousinObj_of_gt A hk

@[simp]
lemma splicedCousinComplex_d_succ (k : ℕ) :
    (splicedCousinComplex ι π hzero).d k (k + 1) = splicedCousinDiff ι π k :=
  CochainComplex.of_d (splicedCousinObj A) (splicedCousinDiff ι π) k

lemma splicedCousinComplex_d_of_lt {k : ℕ} (hk : k < r) :
    (splicedCousinComplex ι π hzero).d k (k + 1) =
      eqToHom (by
        rw [splicedCousinComplex_X_of_le ι π hzero (by omega)]
        congr 1; ext; dsimp; omega) ≫
        π ⟨r - 1 - k, by omega⟩ ≫ ι (⟨r - 1 - k, by omega⟩ : Fin r).castSucc ≫
        eqToHom (by
          rw [splicedCousinComplex_X_of_le ι π hzero (by omega)]
          congr 1; ext; dsimp; omega) :=
  (splicedCousinComplex_d_succ ι π hzero k).trans (splicedCousinDiff_of_lt ι π hk)

lemma splicedCousinComplex_d_of_ge {k : ℕ} (hk : r ≤ k) :
    (splicedCousinComplex ι π hzero).d k (k + 1) = 0 :=
  (splicedCousinComplex_d_succ ι π hzero k).trans (splicedCousinDiff_of_ge ι π hk)

/-- All terms of `splicedCousinComplex` strictly above degree `r` are zero objects. -/
theorem splicedCousinComplex_isZero_of_gt {k : ℕ} (hk : r < k) :
    IsZero ((splicedCousinComplex ι π hzero).X k) := by
  rw [splicedCousinComplex_X_of_gt ι π hzero hk]
  exact isZero_zero C

/-- The augmentation morphism `M r ⟶ (splicedCousinComplex ι π hzero).X 0`. -/
@[expose] noncomputable def splicedCousinAug :
    M ⟨r, Nat.lt_succ_self r⟩ ⟶ (splicedCousinComplex ι π hzero).X 0 :=
  ι ⟨r, Nat.lt_succ_self r⟩ ≫ eqToHom (splicedCousinComplex_X_of_le ι π hzero (Nat.zero_le r)).symm

lemma splicedCousinAug_def :
    splicedCousinAug ι π hzero =
      ι ⟨r, Nat.lt_succ_self r⟩ ≫
        eqToHom (splicedCousinComplex_X_of_le ι π hzero (Nat.zero_le r)).symm :=
  rfl

/-- The augmentation composes to zero with the first differential `d 0 1`. -/
@[reassoc]
theorem splicedCousinAug_comp_d :
    splicedCousinAug ι π hzero ≫ (splicedCousinComplex ι π hzero).d 0 1 = 0 := by
  by_cases hr : 0 < r
  · rw [splicedCousinAug_def, splicedCousinComplex_d_of_lt ι π hzero hr]
    let j : Fin r := ⟨r - 1 - 0, by omega⟩
    have hj : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = j.succ := by ext; dsimp [j]; omega
    have hA₁ : A ⟨r, Nat.lt_succ_self r⟩ = (splicedCousinComplex ι π hzero).X 0 :=
      (splicedCousinComplex_X_of_le ι π hzero (Nat.zero_le r)).symm
    have hA₂ : (splicedCousinComplex ι π hzero).X 0 = A j.succ := by
      rw [splicedCousinComplex_X_of_le ι π hzero (Nat.zero_le r)]; congr 1
    simp only [assoc]
    have hmid := ι_comp_eqToHom_comp_pi ι π hzero hA₁ hA₂ hj
    rw [reassoc_of% hmid, zero_comp]
  · rw [splicedCousinComplex_d_of_ge ι π hzero (k := 0) (by omega), comp_zero]

end ComplexDef

private lemma exact_epi_comp_mono {W X₁ X₂ X₃ Y : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).Exact)
    (e : W ⟶ X₁) [Epi e] (m : X₃ ⟶ Y) [Mono m] :
    (ShortComplex.mk (e ≫ f) (g ≫ m)
      (by rw [assoc, reassoc_of% hfg, zero_comp, comp_zero])).Exact := by
  let S₁ := ShortComplex.mk (e ≫ f) g (by rw [assoc, hfg, comp_zero])
  let S₂ := ShortComplex.mk (e ≫ f) (g ≫ m)
    (by rw [assoc, reassoc_of% hfg, zero_comp, comp_zero])
  let φ₁ : S₁ ⟶ ShortComplex.mk f g hfg := { τ₁ := e, τ₂ := 𝟙 X₂, τ₃ := 𝟙 X₃ }
  have : Epi φ₁.τ₁ := by dsimp [φ₁]; infer_instance
  have : IsIso φ₁.τ₂ := by dsimp [φ₁]; infer_instance
  have : Mono φ₁.τ₃ := by dsimp [φ₁]; infer_instance
  have hS₁ : S₁.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).2 hS
  let φ₂ : S₁ ⟶ S₂ := { τ₁ := 𝟙 W, τ₂ := 𝟙 X₂, τ₃ := m }
  have : Epi φ₂.τ₁ := by dsimp [φ₂]; infer_instance
  have : IsIso φ₂.τ₂ := by dsimp [φ₂]; infer_instance
  have : Mono φ₂.τ₃ := by dsimp [φ₂]; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).1 hS₁

private lemma exact_of_eqToHom_conj {X₁ X₂ X₃ X₁' X₂' X₃' : C}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {hfg : f ≫ g = 0}
    (h₁ : X₁ = X₁') (h₂ : X₂ = X₂') (h₃ : X₃ = X₃')
    {f' : X₁' ⟶ X₂'} {g' : X₂' ⟶ X₃'} {hf'g' : f' ≫ g' = 0}
    (hf : f ≫ eqToHom h₂ = eqToHom h₁ ≫ f')
    (hg : g ≫ eqToHom h₃ = eqToHom h₂ ≫ g')
    (hS : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk f' g' hf'g').Exact := by
  let e : ShortComplex.mk f g hfg ≅ ShortComplex.mk f' g' hf'g' :=
    ShortComplex.isoMk (eqToIso h₁) (eqToIso h₂) (eqToIso h₃) hf.symm hg.symm
  exact ShortComplex.exact_of_iso e hS

section ResolutionExact

variable {r : ℕ} {M A : Fin (r + 1) → C}
  (ι : ∀ i : Fin (r + 1), M i ⟶ A i) (π : ∀ i : Fin r, A i.succ ⟶ M i.castSucc)
  (hzero : ∀ i : Fin r, ι i.succ ≫ π i = 0)

/-- Every `ι i` is a monomorphism when `ι 0` is an isomorphism and each step is short exact. -/
lemma mono_iota_of_shortExact (hiso : IsIso (ι 0))
    (hse : ∀ i : Fin r, (ShortComplex.mk (ι i.succ) (π i) (hzero i)).ShortExact)
    (i : Fin (r + 1)) : Mono (ι i) := by
  refine Fin.cases ?_ ?_ i
  · exact inferInstance
  · intro j
    exact (hse j).mono_f

/-- The augmentation `splicedCousinAug` is a monomorphism. -/
theorem mono_splicedCousinAug (hiso : IsIso (ι 0))
    (hse : ∀ i : Fin r, (ShortComplex.mk (ι i.succ) (π i) (hzero i)).ShortExact) :
    Mono (splicedCousinAug ι π hzero) := by
  have := mono_iota_of_shortExact ι π hzero hiso hse ⟨r, Nat.lt_succ_self r⟩
  dsimp [splicedCousinAug]
  infer_instance

/-- Exactness of the augmented degree-`0` segment
`M r --splicedCousinAug--> K.X 0 --d 0 1--> K.X 1`. -/
theorem splicedCousinAug_exact (hiso : IsIso (ι 0))
    (hse : ∀ i : Fin r, (ShortComplex.mk (ι i.succ) (π i) (hzero i)).ShortExact) :
    (ShortComplex.mk (splicedCousinAug ι π hzero) ((splicedCousinComplex ι π hzero).d 0 1)
      (splicedCousinAug_comp_d ι π hzero)).Exact := by
  by_cases hr : 0 < r
  · let j : Fin r := ⟨r - 1 - 0, by omega⟩
    have hj : j.succ = ⟨r, Nat.lt_succ_self r⟩ := by ext; dsimp [j]; omega
    have := mono_iota_of_shortExact ι π hzero hiso hse j.castSucc
    have hex := exact_epi_comp_mono (hse j).exact (𝟙 (M j.succ)) (ι j.castSucc)
    have h₁ : M j.succ = M ⟨r, Nat.lt_succ_self r⟩ := congrArg M hj
    have h₂ : A j.succ = (splicedCousinComplex ι π hzero).X 0 := by
      rw [splicedCousinComplex_X_of_le ι π hzero (Nat.zero_le r)]; congr 1
    have h₃ : A j.castSucc = (splicedCousinComplex ι π hzero).X 1 := by
      rw [splicedCousinComplex_X_of_le ι π hzero (by omega)]; congr 1
    refine exact_of_eqToHom_conj h₁ h₂ h₃ ?_ ?_ hex
    · rw [id_comp, splicedCousinAug_def, ← assoc, eqToHom_comp_ι ι hj, assoc, eqToHom_trans]
    · rw [splicedCousinComplex_d_of_lt ι π hzero hr,
        ← assoc (eqToHom h₂), eqToHom_trans, eqToHom_refl, id_comp, assoc]
  · have hr0 : r = 0 := by omega
    subst hr0
    have hd0 : (splicedCousinComplex ι π hzero).d 0 1 = 0 :=
      splicedCousinComplex_d_of_ge ι π hzero (k := 0) le_rfl
    have hepi : Epi (splicedCousinAug ι π hzero) := by
      dsimp [splicedCousinAug]
      have : IsIso (ι ⟨0, Nat.lt_succ_self 0⟩) := hiso
      infer_instance
    exact ((ShortComplex.mk (splicedCousinAug ι π hzero) _
      (splicedCousinAug_comp_d ι π hzero)).exact_iff_epi hd0).2 hepi

/-- The spliced Cousin complex is exact in every positive degree `k + 1`. -/
theorem splicedCousinComplex_exactAt_succ (hiso : IsIso (ι 0))
    (hse : ∀ i : Fin r, (ShortComplex.mk (ι i.succ) (π i) (hzero i)).ShortExact) (k : ℕ) :
    (splicedCousinComplex ι π hzero).ExactAt (k + 1) := by
  by_cases hgt : r < k + 1
  · exact HomologicalComplex.ExactAt.of_isZero (splicedCousinComplex_isZero_of_gt ι π hzero hgt)
  · rw [HomologicalComplex.exactAt_iff' _ k (k + 1) (k + 2)
      (CochainComplex.prev_nat_succ k) (CochainComplex.next ℕ (k + 1))]
    by_cases heq : k + 1 = r
    · have hklt : k < r := by omega
      have hd0 : (splicedCousinComplex ι π hzero).d (k + 1) (k + 2) = 0 :=
        splicedCousinComplex_d_of_ge ι π hzero (k := k + 1) (by omega)
      have hepi : Epi ((splicedCousinComplex ι π hzero).d k (k + 1)) := by
        rw [splicedCousinComplex_d_of_lt ι π hzero hklt]
        have hj0 : (⟨r - 1 - k, by omega⟩ : Fin r).castSucc = 0 := by ext; dsimp; omega
        have : Epi (π ⟨r - 1 - k, by omega⟩) := (hse _).epi_g
        have : IsIso (ι (⟨r - 1 - k, by omega⟩ : Fin r).castSucc) := by rw [hj0]; exact hiso
        infer_instance
      exact (((splicedCousinComplex ι π hzero).sc' k (k + 1) (k + 2)).exact_iff_epi hd0).2 hepi
    · have hk1 : k + 1 < r := by omega
      have hk0 : k < r := by omega
      let j₁ : Fin r := ⟨r - 1 - k, by omega⟩
      let j₂ : Fin r := ⟨r - 1 - (k + 1), by omega⟩
      have hj : j₁.castSucc = j₂.succ := by ext; dsimp [j₁, j₂]; omega
      have : Epi (π j₁) := (hse j₁).epi_g
      have := mono_iota_of_shortExact ι π hzero hiso hse j₂.castSucc
      have hex := exact_epi_comp_mono (hse j₂).exact
        (π j₁ ≫ eqToHom (congrArg M hj)) (ι j₂.castSucc)
      have h₁ : A j₁.succ = (splicedCousinComplex ι π hzero).X k := by
        rw [splicedCousinComplex_X_of_le ι π hzero (by omega)]; congr 1; ext; dsimp [j₁]; omega
      have h₂ : A j₂.succ = (splicedCousinComplex ι π hzero).X (k + 1) := by
        rw [splicedCousinComplex_X_of_le ι π hzero (by omega)]; congr 1; ext; dsimp [j₂]; omega
      have h₃ : A j₂.castSucc = (splicedCousinComplex ι π hzero).X (k + 2) := by
        rw [splicedCousinComplex_X_of_le ι π hzero (by omega)]; congr 1; ext; dsimp [j₂]; omega
      refine exact_of_eqToHom_conj h₁ h₂ h₃ ?_ ?_ hex
      · rw [splicedCousinComplex_d_of_lt ι π hzero hk0,
          ← assoc (eqToHom h₁), eqToHom_trans, eqToHom_refl, id_comp, assoc, assoc,
          reassoc_of% (eqToHom_comp_ι ι hj), eqToHom_trans]
      · rw [splicedCousinComplex_d_of_lt ι π hzero hk1,
          ← assoc (eqToHom h₂), eqToHom_trans, eqToHom_refl, id_comp, assoc]

section AcyclicExt

variable [HasExt.{w} C]

/-- Acyclicity of each `A i` for `Hom(P, -)` extends to all terms of `splicedCousinComplex`. -/
lemma subsingleton_ext_splicedCousinComplex (P : C)
    (hP : ∀ (i : Fin (r + 1)) (k : ℕ), Subsingleton (Ext.{w} P (A i) (k + 1))) (j k : ℕ) :
    Subsingleton (Ext.{w} P ((splicedCousinComplex ι π hzero).X j) (k + 1)) := by
  by_cases hj : j ≤ r
  · rw [splicedCousinComplex_X_of_le ι π hzero hj]
    exact hP ⟨r - j, by omega⟩ k
  · exact TauCeti.subsingleton_ext_of_isZero_right P
      (splicedCousinComplex_isZero_of_gt ι π hzero (by omega)) (k + 1)

/-- **`Ext` computation via a spliced Cousin resolution.** If each term `A i` is `Hom(P, -)`-acyclic
and `G : C ⥤ Ab` is an additive functor corepresented by `P`, then `Extⁿ(P, M r)` is canonically
additively equivalent to the `n`-th cohomology of `G(splicedCousinComplex)`. -/
noncomputable def splicedCousinExtAddEquivHomology (hiso : IsIso (ι 0))
    (hse : ∀ i : Fin r, (ShortComplex.mk (ι i.succ) (π i) (hzero i)).ShortExact)
    {P : C} (hP : ∀ (i : Fin (r + 1)) (k : ℕ), Subsingleton (Ext.{w} P (A i) (k + 1)))
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive]
    (R : (G ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy P) (n : ℕ) :
    Ext.{w} P (M ⟨r, Nat.lt_succ_self r⟩) n ≃+
      ((G.mapHomologicalComplex _).obj (splicedCousinComplex ι π hzero)).homology n :=
  have := mono_splicedCousinAug ι π hzero hiso hse
  CochainComplex.extAddEquivHomologyOfResolution (splicedCousinAug ι π hzero)
    (splicedCousinAug_comp_d ι π hzero) (splicedCousinAug_exact ι π hzero hiso hse)
    (splicedCousinComplex_exactAt_succ ι π hzero hiso hse)
    (subsingleton_ext_splicedCousinComplex ι π hzero P hP) G R n

/-- **Cohomological dimension bound from a length-`r` acyclic spliced Cousin resolution:**
`Extⁿ(P, M r) = 0` for all `n > r`. -/
theorem subsingleton_ext_of_splicedCousin_gt (hiso : IsIso (ι 0))
    (hse : ∀ i : Fin r, (ShortComplex.mk (ι i.succ) (π i) (hzero i)).ShortExact)
    {P : C} (hP : ∀ (i : Fin (r + 1)) (k : ℕ), Subsingleton (Ext.{w} P (A i) (k + 1)))
    {n : ℕ} (hn : r < n) :
    Subsingleton (Ext.{w} P (M ⟨r, Nat.lt_succ_self r⟩) n) := by
  have := mono_splicedCousinAug ι π hzero hiso hse
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨f, hf, rfl⟩ := CochainComplex.extMk_surjective (splicedCousinAug ι π hzero)
    (splicedCousinAug_comp_d ι π hzero) (splicedCousinAug_exact ι π hzero hiso hse)
    (splicedCousinComplex_exactAt_succ ι π hzero hiso hse)
    (subsingleton_ext_splicedCousinComplex ι π hzero P hP) α
  have hf0 : f = 0 := (splicedCousinComplex_isZero_of_gt ι π hzero hn).eq_of_tgt f 0
  subst hf0
  exact CochainComplex.extMk_zero _ _ _ _

end AcyclicExt

end ResolutionExact

end SplicedCousin

/-! ### 2. Even-Degree Staircase Exactness & Rank `≤ 3` Automatic Exactness -/

section EvenStaircase

variable {R : Type u} [Ring R]

section LinearExactHelpers

variable {X Y Z : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z}

private lemma linearMap_injective_of_exact_subsingleton (h : Function.Exact f g) [Subsingleton X] :
    Function.Injective g :=
  (injective_iff_map_eq_zero g).2 fun y hy ↦ by
    obtain ⟨x, rfl⟩ := (h y).1 hy
    rw [Subsingleton.elim x 0, map_zero]

private lemma linearMap_surjective_of_exact_subsingleton (h : Function.Exact f g) [Subsingleton Z] :
    Function.Surjective f :=
  fun y ↦ (h y).1 (Subsingleton.elim _ _)

private lemma linearMap_exact_eq_zero_of_injective (h : Function.Exact f g)
    (hg : Function.Injective g) (x : X) : f x = 0 :=
  hg (by rw [map_zero]; exact (h (f x)).2 ⟨x, rfl⟩)

private lemma linearMap_exact_eq_zero_of_surjective (h : Function.Exact f g)
    (hf : Function.Surjective f) (y : Y) : g y = 0 := by
  obtain ⟨x, rfl⟩ := hf y
  exact (h (f x)).2 ⟨x, rfl⟩

/-- Bridge from algebraic staircase exactness to categorical `ShortComplex.ShortExact` in
`ModuleCat R`, enabling direct splicing via `splicedCousinComplex`. -/
theorem evenStaircase_shortExact_moduleCat
    (hinj : Function.Injective f) (hsurj : Function.Surjective g) (hex : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)).ShortExact :=
  ModuleCat.shortComplex_shortExact _ hex hinj hsurj

end LinearExactHelpers

section GeneralStaircase

variable {r : ℕ} {M A : Fin (r + 1) → ℤ → Type v}
  [∀ i n, AddCommGroup (M i n)] [∀ i n, Module R (M i n)]
  [∀ i n, AddCommGroup (A i n)] [∀ i n, Module R (A i n)]
  (ι : ∀ i n, M i n →ₗ[R] A i n)
  (π : ∀ (i : Fin r) (n : ℤ), A i.succ n →ₗ[R] M i.castSucc n)
  (δ : ∀ (i : Fin r) (n : ℤ), M i.castSucc (n + 1) →ₗ[R] M i.succ n)

/-- If every module `M i` in a `ℤ`-graded exact staircase is concentrated in even degrees, then
each `0 → M (i + 1) → A (i + 1) → M i → 0` is short exact in every degree `n : ℤ`.

Here the connecting homomorphism `δ i n : M i.castSucc (n + 1) →ₗ[R] M i.succ n` is indexed by
its target degree `n` (corresponding to degree `-1` shift from `n + 1` to `n`). -/
theorem evenStaircase_exact_of_even_modules
    (hδi : ∀ (i : Fin r) (n : ℤ), Function.Exact (δ i n) (ι i.succ n))
    (hιπ : ∀ (i : Fin r) (n : ℤ), Function.Exact (ι i.succ n) (π i n))
    (hπδ : ∀ (i : Fin r) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n))
    (hEvenM : ∀ (i : Fin (r + 1)) (n : ℤ), Odd n → Subsingleton (M i n))
    (i : Fin r) (n : ℤ) :
    Function.Injective (ι i.succ n) ∧ Function.Surjective (π i n) ∧
      Function.Exact (ι i.succ n) (π i n) := by
  refine ⟨?_, ?_, hιπ i n⟩
  · rcases Int.even_or_odd n with hn | hn
    · have := hEvenM i.castSucc (n + 1) hn.add_one
      exact linearMap_injective_of_exact_subsingleton (hδi i n)
    · have := hEvenM i.succ n hn
      exact Function.injective_of_subsingleton _
  · rcases Int.even_or_odd n with hn | hn
    · have hodd : Odd (n - 1) := by obtain ⟨k, hk⟩ := hn; exact ⟨k - 1, by omega⟩
      have := hEvenM i.succ (n - 1) hodd
      exact (sub_add_cancel n 1) ▸ linearMap_surjective_of_exact_subsingleton (hπδ i (n - 1))
    · have := hEvenM i.castSucc n hn
      exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- **Downward parity step in a staircase**: if `A (i + 1)` vanishes in odd degree `n` and
`ι (i + 1)` is injective in even degree `n - 1`, then `M i` vanishes in odd degree `n`. -/
theorem evenStaircase_subsingleton_castSucc_of_injective
    (hδi : ∀ (i : Fin r) (n : ℤ), Function.Exact (δ i n) (ι i.succ n))
    (hπδ : ∀ (i : Fin r) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n))
    (i : Fin r) {n : ℤ} (hA : Subsingleton (A i.succ n))
    (hinj : Function.Injective (ι i.succ (n - 1))) :
    Subsingleton (M i.castSucc n) := by
  have hδ0 : ∀ x, δ i (n - 1) x = 0 :=
    linearMap_exact_eq_zero_of_injective (hδi i (n - 1)) hinj
  have hsurj : Function.Surjective (π i n) :=
    (sub_add_cancel n 1) ▸ fun y ↦ (hπδ i (n - 1) y).1 (hδ0 y)
  exact subsingleton_of_forall_eq 0 fun y ↦ by
    obtain ⟨a, rfl⟩ := hsurj y
    rw [Subsingleton.elim a 0, map_zero]

/-- **Upward parity step in a staircase**: if `A (i + 1)` vanishes in odd degree `n` and
`π i` is surjective in even degree `n + 1`, then `M (i + 1)` vanishes in odd degree `n`. -/
theorem evenStaircase_subsingleton_succ_of_surjective
    (hδi : ∀ (i : Fin r) (n : ℤ), Function.Exact (δ i n) (ι i.succ n))
    (hπδ : ∀ (i : Fin r) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n))
    (i : Fin r) {n : ℤ} (hA : Subsingleton (A i.succ n))
    (hsurj : Function.Surjective (π i (n + 1))) :
    Subsingleton (M i.succ n) := by
  have hδ0 : ∀ x, δ i n x = 0 := linearMap_exact_eq_zero_of_surjective (hπδ i n) hsurj
  have hinj : Function.Injective (ι i.succ n) :=
    (injective_iff_map_eq_zero (ι i.succ n)).2 fun y hy ↦ by
      obtain ⟨x, rfl⟩ := (hδi i n y).1 hy
      exact hδ0 x
  exact subsingleton_of_forall_eq 0 fun y ↦ hinj (Subsingleton.elim _ _)

/-- **General staircase exactness theorem**: in a `ℤ`-graded exact staircase where every `A i`
and the top module `M r` vanish in odd degrees, if every `ι (i + 1)` is injective in even degrees,
then every `M i` vanishes in odd degrees and every sequence `0 → M (i + 1) → A (i + 1) → M i → 0`
is short exact in all degrees. -/
theorem evenStaircase_exact_of_injective
    (hδi : ∀ (i : Fin r) (n : ℤ), Function.Exact (δ i n) (ι i.succ n))
    (hιπ : ∀ (i : Fin r) (n : ℤ), Function.Exact (ι i.succ n) (π i n))
    (hπδ : ∀ (i : Fin r) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n))
    (hEvenA : ∀ (i : Fin (r + 1)) (n : ℤ), Odd n → Subsingleton (A i n))
    (hEvenTop : ∀ (n : ℤ), Odd n → Subsingleton (M ⟨r, Nat.lt_succ_self r⟩ n))
    (hInj : ∀ (i : Fin r) (n : ℤ), Even n → Function.Injective (ι i.succ n)) :
    (∀ (i : Fin (r + 1)) (n : ℤ), Odd n → Subsingleton (M i n)) ∧
      ∀ (i : Fin r) (n : ℤ), Function.Injective (ι i.succ n) ∧ Function.Surjective (π i n) ∧
        Function.Exact (ι i.succ n) (π i n) := by
  have hEvenM : ∀ (i : Fin (r + 1)) (n : ℤ), Odd n → Subsingleton (M i n) := by
    intro i n hn
    by_cases hir : i.val < r
    · let j : Fin r := ⟨i.val, hir⟩
      have hj : j.castSucc = i := by ext; rfl
      rw [← hj]
      have hev : Even (n - 1) := Int.even_sub_one.mpr (Int.not_even_iff_odd.mpr hn)
      exact evenStaircase_subsingleton_castSucc_of_injective ι π δ hδi hπδ j
        (hEvenA j.succ n hn) (hInj j (n - 1) hev)
    · rw [show i = ⟨r, Nat.lt_succ_self r⟩ from Fin.ext (by dsimp; omega)]
      exact hEvenTop n hn
  exact ⟨hEvenM, evenStaircase_exact_of_even_modules ι π δ hδi hιπ hπδ hEvenM⟩

end GeneralStaircase

/-- **Rank `1` automatic exactness**: when `r = 1` and both `M 1` and `M 0` vanish in odd degrees,
injectivity of `ι 1`, surjectivity of `π 0`, and short exactness of `0 → M 1 → A 1 → M 0 → 0`
hold automatically in all degrees without any extra injectivity hypothesis. -/
theorem evenStaircase_exact_rank_one
    {M A : Fin 2 → ℤ → Type v}
    [∀ i n, AddCommGroup (M i n)] [∀ i n, Module R (M i n)]
    [∀ i n, AddCommGroup (A i n)] [∀ i n, Module R (A i n)]
    (ι : ∀ i n, M i n →ₗ[R] A i n)
    (π : ∀ (i : Fin 1) (n : ℤ), A i.succ n →ₗ[R] M i.castSucc n)
    (δ : ∀ (i : Fin 1) (n : ℤ), M i.castSucc (n + 1) →ₗ[R] M i.succ n)
    (hδi : ∀ (i : Fin 1) (n : ℤ), Function.Exact (δ i n) (ι i.succ n))
    (hιπ : ∀ (i : Fin 1) (n : ℤ), Function.Exact (ι i.succ n) (π i n))
    (hπδ : ∀ (i : Fin 1) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n))
    (hEvenTop : ∀ (n : ℤ), Odd n → Subsingleton (M 1 n))
    (hEvenBot : ∀ (n : ℤ), Odd n → Subsingleton (M 0 n)) :
    ∀ (n : ℤ), Function.Injective (ι 1 n) ∧ Function.Surjective (π 0 n) ∧
      Function.Exact (ι 1 n) (π 0 n) :=
  evenStaircase_exact_of_even_modules ι π δ hδi hιπ hπδ
    (fun i n hn ↦ by fin_cases i; exacts [hEvenBot n hn, hEvenTop n hn]) 0

/-- **Rank `2` automatic exactness**: when `r = 2`, all `A i`, `M 2`, and `M 0` vanish in odd
degrees, and `ι 2` is injective in even degrees, then all `M i` vanish in odd degrees and both
sequences `0 → M (i + 1) → A (i + 1) → M i → 0` (`i = 0, 1`) are short exact in all degrees. -/
theorem evenStaircase_exact_rank_two
    {M A : Fin 3 → ℤ → Type v}
    [∀ i n, AddCommGroup (M i n)] [∀ i n, Module R (M i n)]
    [∀ i n, AddCommGroup (A i n)] [∀ i n, Module R (A i n)]
    (ι : ∀ i n, M i n →ₗ[R] A i n)
    (π : ∀ (i : Fin 2) (n : ℤ), A i.succ n →ₗ[R] M i.castSucc n)
    (δ : ∀ (i : Fin 2) (n : ℤ), M i.castSucc (n + 1) →ₗ[R] M i.succ n)
    (hδi : ∀ (i : Fin 2) (n : ℤ), Function.Exact (δ i n) (ι i.succ n))
    (hιπ : ∀ (i : Fin 2) (n : ℤ), Function.Exact (ι i.succ n) (π i n))
    (hπδ : ∀ (i : Fin 2) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n))
    (hEvenA : ∀ (i : Fin 3) (n : ℤ), Odd n → Subsingleton (A i n))
    (hEvenTop : ∀ (n : ℤ), Odd n → Subsingleton (M 2 n))
    (hEvenBot : ∀ (n : ℤ), Odd n → Subsingleton (M 0 n))
    (hInjTop : ∀ (n : ℤ), Even n → Function.Injective (ι 2 n)) :
    (∀ (i : Fin 3) (n : ℤ), Odd n → Subsingleton (M i n)) ∧
      ∀ (i : Fin 2) (n : ℤ), Function.Injective (ι i.succ n) ∧ Function.Surjective (π i n) ∧
        Function.Exact (ι i.succ n) (π i n) := by
  have hEvenM : ∀ (i : Fin 3) (n : ℤ), Odd n → Subsingleton (M i n) := by
    intro i n hn
    fin_cases i
    · exact hEvenBot n hn
    · have hev : Even (n - 1) := Int.even_sub_one.mpr (Int.not_even_iff_odd.mpr hn)
      exact evenStaircase_subsingleton_castSucc_of_injective ι π δ hδi hπδ (1 : Fin 2)
        (hEvenA 2 n hn) (hInjTop (n - 1) hev)
    · exact hEvenTop n hn
  exact ⟨hEvenM, evenStaircase_exact_of_even_modules ι π δ hδi hιπ hπδ hEvenM⟩

/-- **Rank `3` automatic exactness**: when `r = 3`, all `A i`, `M 3`, and `M 0` vanish in odd
degrees, `ι 3` is injective in even degrees, and `π 0` is surjective in even degrees, then all
`M i` vanish in odd degrees and all three sequences `0 → M (i + 1) → A (i + 1) → M i → 0`
(`i = 0, 1, 2`) are short exact in all degrees. -/
theorem evenStaircase_exact_rank_three
    {M A : Fin 4 → ℤ → Type v}
    [∀ i n, AddCommGroup (M i n)] [∀ i n, Module R (M i n)]
    [∀ i n, AddCommGroup (A i n)] [∀ i n, Module R (A i n)]
    (ι : ∀ i n, M i n →ₗ[R] A i n)
    (π : ∀ (i : Fin 3) (n : ℤ), A i.succ n →ₗ[R] M i.castSucc n)
    (δ : ∀ (i : Fin 3) (n : ℤ), M i.castSucc (n + 1) →ₗ[R] M i.succ n)
    (hδi : ∀ (i : Fin 3) (n : ℤ), Function.Exact (δ i n) (ι i.succ n))
    (hιπ : ∀ (i : Fin 3) (n : ℤ), Function.Exact (ι i.succ n) (π i n))
    (hπδ : ∀ (i : Fin 3) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n))
    (hEvenA : ∀ (i : Fin 4) (n : ℤ), Odd n → Subsingleton (A i n))
    (hEvenTop : ∀ (n : ℤ), Odd n → Subsingleton (M 3 n))
    (hEvenBot : ∀ (n : ℤ), Odd n → Subsingleton (M 0 n))
    (hInjTop : ∀ (n : ℤ), Even n → Function.Injective (ι 3 n))
    (hSurjBot : ∀ (n : ℤ), Even n → Function.Surjective (π 0 n)) :
    (∀ (i : Fin 4) (n : ℤ), Odd n → Subsingleton (M i n)) ∧
      ∀ (i : Fin 3) (n : ℤ), Function.Injective (ι i.succ n) ∧ Function.Surjective (π i n) ∧
        Function.Exact (ι i.succ n) (π i n) := by
  have hEvenM : ∀ (i : Fin 4) (n : ℤ), Odd n → Subsingleton (M i n) := by
    intro i n hn
    fin_cases i
    · exact hEvenBot n hn
    · exact evenStaircase_subsingleton_succ_of_surjective ι π δ hδi hπδ (0 : Fin 3)
        (hEvenA 1 n hn) (hSurjBot (n + 1) hn.add_one)
    · have hev : Even (n - 1) := Int.even_sub_one.mpr (Int.not_even_iff_odd.mpr hn)
      exact evenStaircase_subsingleton_castSucc_of_injective ι π δ hδi hπδ (2 : Fin 3)
        (hEvenA 3 n hn) (hInjTop (n - 1) hev)
    · exact hEvenTop n hn
  exact ⟨hEvenM, evenStaircase_exact_of_even_modules ι π δ hδi hιπ hπδ hEvenM⟩

end EvenStaircase

/-! ### 3. Finite-Strip Spectral Sequence Collapse & Even-Degree Degeneration -/

namespace SpectralSequence

section Shapes

/-- Standard Adams spectral sequence page-`r` complex shape on `ℤ × ℤ`, with differential
bidegree `(r, r - 1)` sending `(s, t)` to `(s + r, t + r - 1)`. -/
@[expose] def adamsShape (r : ℤ) : ComplexShape (ℤ × ℤ) :=
  ComplexShape.up' (r, r - 1)

lemma adamsShape_def (r : ℤ) : adamsShape r = ComplexShape.up' (r, r - 1) :=
  rfl

@[grind =]
lemma adamsShape_rel_iff (r : ℤ) (a b : ℤ × ℤ) :
    (adamsShape r).Rel a b ↔ a.1 + r = b.1 ∧ a.2 + r - 1 = b.2 := by
  simp only [adamsShape, ComplexShape.up'_Rel, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

lemma adamsShape_rel_fst (r : ℤ) {a b : ℤ × ℤ} (h : (adamsShape r).Rel a b) :
    b.1 = a.1 + r := by
  have := (adamsShape_rel_iff r a b).1 h
  omega

lemma adamsShape_rel_snd (r : ℤ) {a b : ℤ × ℤ} (h : (adamsShape r).Rel a b) :
    b.2 = a.2 + r - 1 := by
  have := (adamsShape_rel_iff r a b).1 h
  omega

lemma adamsShape_rel_snd_parity (r : ℤ) {a b : ℤ × ℤ} (h : (adamsShape r).Rel a b) :
    Even (b.2 - a.2) ↔ Odd r := by
  have h₂ : b.2 - a.2 = r - 1 := by have := adamsShape_rel_snd r h; omega
  rw [h₂]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩

/-- Standard cohomological spectral sequence page-`r` complex shape on `ℤ × ℤ`, with differential
bidegree `(r, 1 - r)` sending `(p, q)` to `(p + r, q - r + 1)`. -/
@[expose] def cohomSpectralShape (r : ℤ) : ComplexShape (ℤ × ℤ) :=
  ComplexShape.up' (r, 1 - r)

lemma cohomSpectralShape_def (r : ℤ) : cohomSpectralShape r = ComplexShape.up' (r, 1 - r) :=
  rfl

@[grind =]
lemma cohomSpectralShape_rel_iff (r : ℤ) (a b : ℤ × ℤ) :
    (cohomSpectralShape r).Rel a b ↔ a.1 + r = b.1 ∧ a.2 - r + 1 = b.2 := by
  simp only [cohomSpectralShape, ComplexShape.up'_Rel, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

lemma cohomSpectralShape_rel_fst (r : ℤ) {a b : ℤ × ℤ} (h : (cohomSpectralShape r).Rel a b) :
    b.1 = a.1 + r := by
  have := (cohomSpectralShape_rel_iff r a b).1 h
  omega

lemma cohomSpectralShape_rel_snd (r : ℤ) {a b : ℤ × ℤ} (h : (cohomSpectralShape r).Rel a b) :
    b.2 = a.2 - r + 1 := by
  have := (cohomSpectralShape_rel_iff r a b).1 h
  omega

lemma cohomSpectralShape_rel_snd_parity (r : ℤ) {a b : ℤ × ℤ}
    (h : (cohomSpectralShape r).Rel a b) :
    Even (b.2 - a.2) ↔ Odd r := by
  have h₂ : b.2 - a.2 = 1 - r := by have := cohomSpectralShape_rel_snd r h; omega
  rw [h₂]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩⟩

end Shapes

section Collapse

open Category Limits Abelian ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Canonical page stabilization isomorphism `E_{r'}^{pq} ≅ E_{r₁}^{pq}` whenever all
differentials on pages `s ≥ r₁` vanish. -/
@[expose] noncomputable def pageXIsoOfVanishingD {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}
    (E : _root_.CategoryTheory.SpectralSequence C c r₀) (hr₀ : r₀ ≤ r₁)
    (hd : ∀ (s : ℤ) (hs : r₁ ≤ s) (i j : κ), (E.page s (hr₀.trans hs)).d i j = 0)
    (pq : κ) (r' : ℤ) (hrr' : r₁ ≤ r') :
    (E.page r' (hr₀.trans hrr')).X pq ≅ (E.page r₁ hr₀).X pq :=
  Int.leInduction
    (motive := fun r' hrr' ↦ (E.page r' (hr₀.trans hrr')).X pq ≅ (E.page r₁ hr₀).X pq)
    (Iso.refl _)
    (fun s hrs e ↦
      (E.iso s (s + 1) pq rfl (hr₀.trans hrs)).symm ≪≫
        ((E.page s (hr₀.trans hrs)).isoHomologyπ _ pq rfl (hd s hrs _ pq)).symm ≪≫
        (E.page s (hr₀.trans hrs)).iCyclesIso pq _ rfl (hd s hrs pq _) ≪≫ e)
    r' hrr'

@[simp]
lemma pageXIsoOfVanishingD_self {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}
    (E : _root_.CategoryTheory.SpectralSequence C c r₀) (hr₀ : r₀ ≤ r₁)
    (hd : ∀ (s : ℤ) (hs : r₁ ≤ s) (i j : κ), (E.page s (hr₀.trans hs)).d i j = 0) (pq : κ) :
    pageXIsoOfVanishingD E hr₀ hd pq r₁ le_rfl = Iso.refl _ :=
  Int.leInduction_base _ _

lemma pageXIsoOfVanishingD_add_one {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}
    (E : _root_.CategoryTheory.SpectralSequence C c r₀) (hr₀ : r₀ ≤ r₁)
    (hd : ∀ (s : ℤ) (hs : r₁ ≤ s) (i j : κ), (E.page s (hr₀.trans hs)).d i j = 0) (pq : κ)
    (s : ℤ) (hrs : r₁ ≤ s) :
    pageXIsoOfVanishingD E hr₀ hd pq (s + 1) (Int.le_add_one hrs) =
      (E.iso s (s + 1) pq rfl (hr₀.trans hrs)).symm ≪≫
        ((E.page s (hr₀.trans hrs)).isoHomologyπ _ pq rfl (hd s hrs _ pq)).symm ≪≫
        (E.page s (hr₀.trans hrs)).iCyclesIso pq _ rfl (hd s hrs pq _) ≪≫
        pageXIsoOfVanishingD E hr₀ hd pq s hrs :=
  Int.leInduction_add_one _ _ s hrs

section GeneralCollapse

variable {c : ℤ → ComplexShape (ℤ × ℤ)} {r₀ : ℤ}
  (E : _root_.CategoryTheory.SpectralSequence C c r₀)

/-- **Finite-strip differential vanishing**: if page `r₀` is supported in the vertical strip
`a ≤ p ≤ b` and page-`s` differentials shift the first coordinate by `s`, then every differential
on every page `r ≥ max r₀ (b - a + 1)` vanishes. -/
theorem strip_collapse_page_d_eq_zero
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (a b : ℤ) (hstrip : ∀ p q : ℤ, p < a ∨ b < p → IsZero ((E.page r₀).X (p, q)))
    (r : ℤ) (hr : max r₀ (b - a + 1) ≤ r) (pq pq' : ℤ × ℤ) :
    (E.page r ((le_max_left r₀ (b - a + 1)).trans hr)).d pq pq' = 0 := by
  by_cases hrel : (c r).Rel pq pq'
  · have hp : pq'.1 = pq.1 + r := hc r pq.1 pq.2 pq'.1 pq'.2 hrel
    have hrba : b - a + 1 ≤ r := (le_max_right r₀ (b - a + 1)).trans hr
    have hout : (pq.1 < a ∨ b < pq.1) ∨ (pq'.1 < a ∨ b < pq'.1) := by omega
    exact E.page_d_eq_zero_of_le le_rfl
      (hout.imp (hstrip pq.1 pq.2) (hstrip pq'.1 pq'.2)) r
      ((le_max_left r₀ (b - a + 1)).trans hr)
  · exact (E.page r ((le_max_left r₀ (b - a + 1)).trans hr)).shape pq pq' hrel

/-- **Finite-strip page stabilization**: under strip support `a ≤ p ≤ b` at page `r₀`, every page
`r' ≥ max r₀ (b - a + 1)` is canonically isomorphic at every bidegree to page
`max r₀ (b - a + 1)`. -/
@[expose] noncomputable def stripCollapsePageXIso
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (a b : ℤ) (hstrip : ∀ p q : ℤ, p < a ∨ b < p → IsZero ((E.page r₀).X (p, q)))
    (pq : ℤ × ℤ) (r' : ℤ) (hrr' : max r₀ (b - a + 1) ≤ r') :
    (E.page r' ((le_max_left r₀ (b - a + 1)).trans hrr')).X pq ≅
      (E.page (max r₀ (b - a + 1)) (le_max_left r₀ (b - a + 1))).X pq :=
  pageXIsoOfVanishingD E (le_max_left r₀ (b - a + 1))
    (strip_collapse_page_d_eq_zero E hc a b hstrip) pq r' hrr'

@[simp]
lemma stripCollapsePageXIso_self
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (a b : ℤ) (hstrip : ∀ p q : ℤ, p < a ∨ b < p → IsZero ((E.page r₀).X (p, q)))
    (pq : ℤ × ℤ) :
    stripCollapsePageXIso E hc a b hstrip pq (max r₀ (b - a + 1)) le_rfl = Iso.refl _ :=
  pageXIsoOfVanishingD_self E _ _ pq

/-- **Injective-dimension strip collapse (`a = 0`, `b = rMax`)**: a spectral sequence supported
in `0 ≤ p ≤ rMax` on page `r₀ ≤ rMax + 1` has vanishing differentials from page `rMax + 1`
onward. -/
theorem strip_collapse_nonneg_page_d_eq_zero
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (rMax : ℕ) (hr₀ : r₀ ≤ (rMax : ℤ) + 1)
    (hstrip : ∀ p q : ℤ, p < 0 ∨ (rMax : ℤ) < p → IsZero ((E.page r₀).X (p, q)))
    (r : ℤ) (hr : (rMax : ℤ) + 1 ≤ r) (pq pq' : ℤ × ℤ) :
    (E.page r (hr₀.trans hr)).d pq pq' = 0 := by
  have hmax : max r₀ ((rMax : ℤ) - 0 + 1) ≤ r := by omega
  simpa using strip_collapse_page_d_eq_zero E hc 0 rMax hstrip r hmax pq pq'

/-- **Injective-dimension page stabilization (`a = 0`, `b = rMax`)**: for every `r' ≥ rMax + 1`,
`E_{r'}^{p, q} ≅ E_{rMax + 1}^{p, q}`. -/
@[expose] noncomputable def stripCollapseNonnegPageXIso
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (rMax : ℕ) (hr₀ : r₀ ≤ (rMax : ℤ) + 1)
    (hstrip : ∀ p q : ℤ, p < 0 ∨ (rMax : ℤ) < p → IsZero ((E.page r₀).X (p, q)))
    (pq : ℤ × ℤ) (r' : ℤ) (hrr' : (rMax : ℤ) + 1 ≤ r') :
    (E.page r' (hr₀.trans hrr')).X pq ≅ (E.page ((rMax : ℤ) + 1) hr₀).X pq :=
  pageXIsoOfVanishingD E hr₀
    (strip_collapse_nonneg_page_d_eq_zero E hc rMax hr₀ hstrip) pq r' hrr'

@[simp]
lemma stripCollapseNonnegPageXIso_self
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (rMax : ℕ) (hr₀ : r₀ ≤ (rMax : ℤ) + 1)
    (hstrip : ∀ p q : ℤ, p < 0 ∨ (rMax : ℤ) < p → IsZero ((E.page r₀).X (p, q)))
    (pq : ℤ × ℤ) :
    stripCollapseNonnegPageXIso E hc rMax hr₀ hstrip pq ((rMax : ℤ) + 1) le_rfl =
      Iso.refl _ :=
  pageXIsoOfVanishingD_self E _ _ pq

/-- **Even-page differential vanishing from even-internal-degree support**: if page-`s`
differentials satisfy `Even (q₂ - q₁) ↔ Odd s` (as for both `adamsShape` and
`cohomSpectralShape`) and page `r₀` vanishes in all odd internal degrees `q`, then every
even-page differential `d_{2k}` (`2k ≥ r₀`) vanishes. -/
theorem even_page_d_eq_zero_of_even_support
    (hpar : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → (Even (q₂ - q₁) ↔ Odd s))
    (heven : ∀ p q : ℤ, Odd q → IsZero ((E.page r₀).X (p, q)))
    (r : ℤ) (hr : r₀ ≤ r) (he : Even r) (pq pq' : ℤ × ℤ) :
    (E.page r hr).d pq pq' = 0 := by
  by_cases hrel : (c r).Rel pq pq'
  · have hnot : ¬ Even (pq'.2 - pq.2) := by
      rw [hpar r pq.1 pq.2 pq'.1 pq'.2 hrel]
      exact Int.not_odd_iff_even.2 he
    have hodd : Odd pq.2 ∨ Odd pq'.2 := by
      rcases Int.even_or_odd pq.2 with h1 | h1
      · rcases Int.even_or_odd pq'.2 with h2 | h2
        · exact False.elim (hnot (h2.sub h1))
        · exact Or.inr h2
      · exact Or.inl h1
    exact E.page_d_eq_zero_of_le le_rfl
      (hodd.imp (heven pq.1 pq.2) (heven pq'.1 pq'.2)) r hr
  · exact (E.page r hr).shape pq pq' hrel

end GeneralCollapse

section E2Collapse

variable {c : ℤ → ComplexShape (ℤ × ℤ)}

/-- **`E₂`-collapse for width `≤ 2` and even internal degrees**: an `E₂` spectral sequence
supported in a strip `a ≤ p ≤ b` of width `b - a ≤ 2` and concentrated in even internal degrees
has `d_r = 0` for all `r ≥ 2` (`d_2 = 0` by parity and `d_{≥ 3} = 0` by strip width). -/
theorem e2_collapse_d_eq_zero_of_width_le_two_and_even_support
    (E₂ : _root_.CategoryTheory.SpectralSequence C c 2)
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (hpar : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → (Even (q₂ - q₁) ↔ Odd s))
    (a b : ℤ) (hwidth : b - a ≤ 2)
    (hstrip : ∀ p q : ℤ, p < a ∨ b < p → IsZero ((E₂.page 2).X (p, q)))
    (heven : ∀ p q : ℤ, Odd q → IsZero ((E₂.page 2).X (p, q)))
    (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ) :
    (E₂.page r hr).d pq pq' = 0 := by
  by_cases hr2 : r = 2
  · subst hr2
    exact even_page_d_eq_zero_of_even_support E₂ hpar heven 2 le_rfl ⟨1, rfl⟩ pq pq'
  · have hmax : max (2 : ℤ) (b - a + 1) ≤ r := by omega
    simpa using strip_collapse_page_d_eq_zero E₂ hc a b hstrip r hmax pq pq'

/-- **`E₂`-page stabilization for width `≤ 2` and even internal degrees**: for all `r' ≥ 2`,
`E_{r'}^{p, q} ≅ E_2^{p, q}`. -/
@[expose] noncomputable def e2CollapsePageXIso
    (E₂ : _root_.CategoryTheory.SpectralSequence C c 2)
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (hpar : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → (Even (q₂ - q₁) ↔ Odd s))
    (a b : ℤ) (hwidth : b - a ≤ 2)
    (hstrip : ∀ p q : ℤ, p < a ∨ b < p → IsZero ((E₂.page 2).X (p, q)))
    (heven : ∀ p q : ℤ, Odd q → IsZero ((E₂.page 2).X (p, q)))
    (pq : ℤ × ℤ) (r' : ℤ) (hrr' : 2 ≤ r') :
    (E₂.page r' hrr').X pq ≅ (E₂.page 2 le_rfl).X pq :=
  pageXIsoOfVanishingD E₂ le_rfl
    (e2_collapse_d_eq_zero_of_width_le_two_and_even_support E₂ hc hpar a b hwidth hstrip heven)
    pq r' hrr'

@[simp]
lemma e2CollapsePageXIso_self
    (E₂ : _root_.CategoryTheory.SpectralSequence C c 2)
    (hc : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → p₂ = p₁ + s)
    (hpar : ∀ s p₁ q₁ p₂ q₂, (c s).Rel (p₁, q₁) (p₂, q₂) → (Even (q₂ - q₁) ↔ Odd s))
    (a b : ℤ) (hwidth : b - a ≤ 2)
    (hstrip : ∀ p q : ℤ, p < a ∨ b < p → IsZero ((E₂.page 2).X (p, q)))
    (heven : ∀ p q : ℤ, Odd q → IsZero ((E₂.page 2).X (p, q)))
    (pq : ℤ × ℤ) :
    e2CollapsePageXIso E₂ hc hpar a b hwidth hstrip heven
      pq 2 le_rfl = Iso.refl _ :=
  pageXIsoOfVanishingD_self E₂ _ _ pq

end E2Collapse

end Collapse

end SpectralSequence

/-! ### 4. Concrete `[Nontrivial]` Examples over `ModuleCat ℚ` -/

section Examples

open Category Limits Abelian ZeroObject

private lemma cancel_eqToHom_mid_zero {X₁ X₂ Y₁ Y₂ : ModuleCat.{0} ℚ}
    (h₁ : X₁ = X₂) (h₂ : Y₁ = Y₂) {f : X₂ ⟶ Y₁}
    (h : eqToHom h₁ ≫ f ≫ eqToHom h₂ = 0) : f = 0 :=
  (cancel_mono (eqToHom h₂)).1 ((cancel_epi (eqToHom h₁)).1 (by simpa [assoc] using h))

private def ratTwoStepM : Fin 3 → ModuleCat.{0} ℚ :=
  fun _ ↦ ModuleCat.of ℚ ℚ

private def ratTwoStepA : Fin 3 → ModuleCat.{0} ℚ
  | 0 => ModuleCat.of ℚ ℚ
  | 1 => ModuleCat.of ℚ (ℚ × ℚ)
  | 2 => ModuleCat.of ℚ (ℚ × ℚ)

private def ratTwoStepι : ∀ i : Fin 3, ratTwoStepM i ⟶ ratTwoStepA i
  | 0 => 𝟙 (ModuleCat.of ℚ ℚ)
  | 1 => ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
  | 2 => ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)

private def ratTwoStepπ : ∀ i : Fin 2, ratTwoStepA i.succ ⟶ ratTwoStepM i.castSucc
  | 0 => ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)
  | 1 => ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)

private lemma ratTwoStep_zero (i : Fin 2) : ratTwoStepι i.succ ≫ ratTwoStepπ i = 0 := by
  fin_cases i <;> exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private lemma ratTwoStep_shortExact (i : Fin 2) :
    (ShortComplex.mk (ratTwoStepι i.succ) (ratTwoStepπ i) (ratTwoStep_zero i)).ShortExact := by
  fin_cases i <;>
    exact ModuleCat.shortComplex_shortExact _
      (fun (p : ℚ × ℚ) ↦ ⟨fun hp ↦ ⟨p.1, _root_.Prod.ext rfl hp.symm⟩,
        fun ⟨x, hx⟩ ↦ by subst hx; rfl⟩)
      (fun (x y : ℚ) (h : ((x, (0 : ℚ)) : ℚ × ℚ) = (y, 0)) ↦ congrArg (·.1) h)
      (fun (y : ℚ) ↦ ⟨((0 : ℚ), y), rfl⟩)

private def ratForgetCorepresentable :
    (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0} ⋙
      CategoryTheory.forget AddCommGrpCat).CorepresentableBy (ModuleCat.of ℚ ℚ) where
  homEquiv {X} :=
    { toFun := fun f ↦ f (1 : ℚ)
      invFun := fun x ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)
      left_inv := fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        change q • f (1 : ℚ) = f q
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun (x : X) ↦ one_smul ℚ x }
  homEquiv_comp {X Y} f g := rfl

-- Positive `[Nontrivial]` Cousin resolution example over `ModuleCat ℚ`: a length-`2` spliced
-- Cousin resolution of `ℚ` (`0 → ℚ → ℚ × ℚ → ℚ × ℚ → ℚ → 0`) with nonzero differentials
-- `d 0 1` and `d 1 2`, computing `Extⁿ(ℚ, ℚ)` as `Hⁿ` with `Ext⁰(ℚ, ℚ) ≠ 0` and `Extⁿ(ℚ, ℚ) = 0`
-- for `n > 2`.
example :
    let G := forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}
    ∃ (K : CochainComplex (ModuleCat.{0} ℚ) ℕ),
      K.d 0 1 ≠ 0 ∧ K.d 1 2 ≠ 0 ∧
      Nontrivial (Ext.{0} (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) 0) ∧
      Nontrivial (((G.mapHomologicalComplex _).obj K).homology 0) ∧
      (∀ n : ℕ, 2 < n → Subsingleton (Ext.{0} (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) n)) := by
  intro G
  let K := splicedCousinComplex ratTwoStepι ratTwoStepπ ratTwoStep_zero
  have hiso : IsIso (ratTwoStepι 0) := inferInstanceAs (IsIso (𝟙 (ModuleCat.of ℚ ℚ)))
  have hP : ∀ (i : Fin 3) (k : ℕ),
      Subsingleton (Ext.{0} (ModuleCat.of ℚ ℚ) (ratTwoStepA i) (k + 1)) :=
    fun i k ↦ Ext.subsingleton_of_projective (ModuleCat.of ℚ ℚ) (ratTwoStepA i) k
  have hExt0 : Nontrivial (Ext.{0} (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) 0) := by
    refine ⟨0, Ext.mk₀ (𝟙 (ModuleCat.of ℚ ℚ)), fun h ↦ ?_⟩
    have hid : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := (Ext.mk₀_eq_zero_iff _).1 h.symm
    exact one_ne_zero (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ↦ f (1 : ℚ)) hid)
  refine ⟨K, ?_, ?_, hExt0, ?_, ?_⟩
  · intro h0
    rw [splicedCousinComplex_d_of_lt _ _ _ (by omega), ← assoc (ratTwoStepπ _)] at h0
    have h0' := cancel_eqToHom_mid_zero _ _ h0
    have hval := congrArg (fun f : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) ↦
      f ((0 : ℚ), (1 : ℚ))) h0'
    exact one_ne_zero (congrArg (·.1) hval)
  · intro h0
    rw [splicedCousinComplex_d_of_lt _ _ _ (by omega), ← assoc (ratTwoStepπ _)] at h0
    have h0' := cancel_eqToHom_mid_zero _ _ h0
    have hval := congrArg (fun f : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ ↦
      f ((0 : ℚ), (1 : ℚ))) h0'
    exact (one_ne_zero : (1 : ℚ) ≠ 0) hval
  · have hEq : Ext.{0} (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) 0 ≃+
        ((G.mapHomologicalComplex _).obj K).homology 0 :=
      splicedCousinExtAddEquivHomology ratTwoStepι ratTwoStepπ ratTwoStep_zero hiso
        ratTwoStep_shortExact hP G ratForgetCorepresentable 0
    have : Nontrivial (Ext.{0} (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) 0) := hExt0
    exact hEq.symm.toEquiv.nontrivial
  · exact fun n hn ↦ subsingleton_ext_of_splicedCousin_gt ratTwoStepι ratTwoStepπ
      ratTwoStep_zero hiso ratTwoStep_shortExact hP hn

private def sharpStaircaseM (i : Fin 3) (n : ℤ) : ModuleCat.{0} ℚ :=
  if (i.val : ℤ) + n = 2 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit

private def sharpStaircaseA (i : Fin 3) (n : ℤ) : ModuleCat.{0} ℚ :=
  if i = 0 ∧ n = 2 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit

private lemma sharpStaircase_zero (n : ℤ) : sharpStaircaseM 0 n = sharpStaircaseA 0 n := by
  dsimp [sharpStaircaseM, sharpStaircaseA]
  by_cases hn : n = 2
  · subst hn; simp
  · rw [ite_eq_right (by omega), ite_eq_right (fun h ↦ hn h.2)]

private def sharpStaircaseι (i : Fin 3) (n : ℤ) :
    (sharpStaircaseM i n) →ₗ[ℚ] (sharpStaircaseA i n) :=
  if h : i = 0 then
    (eqToHom (show sharpStaircaseM i n = sharpStaircaseA i n by
      subst h; exact sharpStaircase_zero n)).hom
  else
    0

private def sharpStaircaseπ (i : Fin 2) (n : ℤ) :
    (sharpStaircaseA i.succ n) →ₗ[ℚ] (sharpStaircaseM i.castSucc n) :=
  0

private lemma sharpStaircaseM_shift (i : Fin 2) (n : ℤ) :
    sharpStaircaseM i.castSucc (n + 1) = sharpStaircaseM i.succ n := by
  dsimp [sharpStaircaseM]
  by_cases h₁ : (i.val : ℤ) + (n + 1) = 2
  · rw [ite_eq_left h₁, ite_eq_left (by omega)]
  · rw [ite_eq_right h₁, ite_eq_right (by omega)]

private def sharpStaircaseδ (i : Fin 2) (n : ℤ) :
    (sharpStaircaseM i.castSucc (n + 1)) →ₗ[ℚ] (sharpStaircaseM i.succ n) :=
  (eqToHom (sharpStaircaseM_shift i n)).hom

-- Sharpness example for rank-`2` even-degree staircases: an exact rank-`2` `ℚ`-module staircase
-- where all `A i`, `M 2`, and `M 0` vanish in odd degrees, yet `ι 2 0` fails to be injective and
-- `M 1 1 ≃ ℚ` is nontrivial in odd degree `1`.
example :
    ∃ (M A : Fin 3 → ℤ → ModuleCat.{0} ℚ)
      (ι : ∀ i n, M i n →ₗ[ℚ] A i n)
      (π : ∀ (i : Fin 2) (n : ℤ), A i.succ n →ₗ[ℚ] M i.castSucc n)
      (δ : ∀ (i : Fin 2) (n : ℤ), M i.castSucc (n + 1) →ₗ[ℚ] M i.succ n),
      (∀ (i : Fin 2) (n : ℤ), Function.Exact (δ i n) (ι i.succ n)) ∧
      (∀ (i : Fin 2) (n : ℤ), Function.Exact (ι i.succ n) (π i n)) ∧
      (∀ (i : Fin 2) (n : ℤ), Function.Exact (π i (n + 1)) (δ i n)) ∧
      (∀ (i : Fin 3) (n : ℤ), Odd n → Subsingleton (A i n)) ∧
      (∀ (n : ℤ), Odd n → Subsingleton (M 2 n)) ∧
      (∀ (n : ℤ), Odd n → Subsingleton (M 0 n)) ∧
      ¬ Function.Injective (ι 2 0) ∧
      Nontrivial (M 1 1) := by
  refine ⟨sharpStaircaseM, sharpStaircaseA, sharpStaircaseι, sharpStaircaseπ, sharpStaircaseδ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i n y
    have hsurj : Function.Surjective (sharpStaircaseδ i n) :=
      (ModuleCat.epi_iff_surjective (eqToHom (sharpStaircaseM_shift i n))).1 inferInstance
    have hι0 : sharpStaircaseι i.succ n = 0 := by dsimp [sharpStaircaseι]
    exact ⟨fun _ ↦ hsurj y, fun _ ↦ by rw [hι0]; rfl⟩
  · intro i n y
    have : Subsingleton (sharpStaircaseA i.succ n) := by dsimp [sharpStaircaseA]; infer_instance
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩
  · intro i n y
    have hinj : Function.Injective (sharpStaircaseδ i n) :=
      (ModuleCat.mono_iff_injective (eqToHom (sharpStaircaseM_shift i n))).1 inferInstance
    refine ⟨fun hy ↦ ⟨0, ?_⟩, fun ⟨_, ha⟩ ↦ by subst ha; exact map_zero _⟩
    exact (hinj (hy.trans (map_zero _).symm)).symm
  · intro i n hn
    have hne : ¬ (i = 0 ∧ n = 2) := by rintro ⟨_, rfl⟩; obtain ⟨k, hk⟩ := hn; omega
    dsimp [sharpStaircaseA]; rw [ite_eq_right hne]; infer_instance
  · intro n hn
    have hne : (2 : ℤ) + n ≠ 2 := by obtain ⟨k, hk⟩ := hn; omega
    dsimp [sharpStaircaseM]; rw [ite_eq_right hne]; infer_instance
  · intro n hn
    have hne : (0 : ℤ) + n ≠ 2 := by obtain ⟨k, hk⟩ := hn; omega
    dsimp [sharpStaircaseM]; rw [ite_eq_right hne]; infer_instance
  · intro hinj
    have h01 : (0 : ℚ) = 1 := hinj (by dsimp [sharpStaircaseι]; rfl)
    exact zero_ne_one h01
  · exact ⟨(0 : ℚ), (1 : ℚ), (zero_ne_one : (0 : ℚ) ≠ 1)⟩

private def ratD1X (pq : ℤ × ℤ) : ModuleCat.{0} ℚ :=
  if pq = (0, 0) ∨ pq = (1, 0) then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit

private def ratD1Page1 :
    HomologicalComplex (ModuleCat.{0} ℚ) (SpectralSequence.cohomSpectralShape 1) where
  X := ratD1X
  d pq pq' :=
    if h : pq = (0, 0) ∧ pq' = (1, 0) then
      eqToHom (by dsimp [ratD1X]; rw [ite_eq_left (Or.inl h.1)]) ≫ 𝟙 (ModuleCat.of ℚ ℚ) ≫
        eqToHom (by dsimp [ratD1X]; rw [ite_eq_left (Or.inr h.2)])
    else
      0
  shape pq pq' hrel := by
    rw [dite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hrel ((SpectralSequence.cohomSpectralShape_rel_iff 1 (0, 0) (1, 0)).2 ⟨rfl, rfl⟩)
  d_comp_d' pq₁ pq₂ pq₃ _ _ := by
    by_cases h₁ : pq₁ = (0, 0) ∧ pq₂ = (1, 0)
    · have h₂ : ¬ (pq₂ = (0, 0) ∧ pq₃ = (1, 0)) := fun h ↦ by
        have : (1 : ℤ) = 0 := congrArg (·.1) (h₁.2.symm.trans h.1); omega
      rw [dite_eq_right h₂, comp_zero]
    · rw [dite_eq_right h₁, zero_comp]

private lemma ratD1Page1_d_eq (pq pq' : ℤ × ℤ) :
    ratD1Page1.d pq pq' =
      if h : pq = (0, 0) ∧ pq' = (1, 0) then
        eqToHom (by change ratD1X pq = _; dsimp [ratD1X]; rw [ite_eq_left (Or.inl h.1)]) ≫
          𝟙 (ModuleCat.of ℚ ℚ) ≫
          eqToHom (by change _ = ratD1X pq'; dsimp [ratD1X]; rw [ite_eq_left (Or.inr h.2)])
      else
        0 :=
  rfl

private lemma ratD1Page1_isZero_homology (pq : ℤ × ℤ) : IsZero (ratD1Page1.homology pq) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases h0 : pq = (0, 0)
  · subst h0
    have hprev : (SpectralSequence.cohomSpectralShape 1).prev (0, 0) = (-1, 0) :=
      (SpectralSequence.cohomSpectralShape 1).prev_eq'
        ((SpectralSequence.cohomSpectralShape_rel_iff 1 (-1, 0) (0, 0)).2 ⟨by omega, by omega⟩)
    have hnext : (SpectralSequence.cohomSpectralShape 1).next (0, 0) = (1, 0) :=
      (SpectralSequence.cohomSpectralShape 1).next_eq'
        ((SpectralSequence.cohomSpectralShape_rel_iff 1 (0, 0) (1, 0)).2 ⟨rfl, rfl⟩)
    rw [HomologicalComplex.exactAt_iff' _ (-1, 0) (0, 0) (1, 0) hprev hnext]
    have hd0 : ratD1Page1.d (-1, 0) (0, 0) = 0 := by
      rw [ratD1Page1_d_eq, dite_eq_right]
      exact fun h ↦ absurd (congrArg (·.1) h.1) (by omega)
    have hmono : Mono (ratD1Page1.d (0, 0) (1, 0)) := by
      rw [ratD1Page1_d_eq, dite_eq_left ⟨rfl, rfl⟩]; infer_instance
    exact ((ratD1Page1.sc' (-1, 0) (0, 0) (1, 0)).exact_iff_mono hd0).2 hmono
  · by_cases h1 : pq = (1, 0)
    · subst h1
      have hprev : (SpectralSequence.cohomSpectralShape 1).prev (1, 0) = (0, 0) :=
        (SpectralSequence.cohomSpectralShape 1).prev_eq'
          ((SpectralSequence.cohomSpectralShape_rel_iff 1 (0, 0) (1, 0)).2 ⟨rfl, rfl⟩)
      have hnext : (SpectralSequence.cohomSpectralShape 1).next (1, 0) = (2, 0) :=
        (SpectralSequence.cohomSpectralShape 1).next_eq'
          ((SpectralSequence.cohomSpectralShape_rel_iff 1 (1, 0) (2, 0)).2 ⟨by omega, by omega⟩)
      rw [HomologicalComplex.exactAt_iff' _ (0, 0) (1, 0) (2, 0) hprev hnext]
      have hd0 : ratD1Page1.d (1, 0) (2, 0) = 0 := by
        rw [ratD1Page1_d_eq, dite_eq_right]
        exact fun h ↦ absurd (congrArg (·.1) h.1) (by omega)
      have hepi : Epi (ratD1Page1.d (0, 0) (1, 0)) := by
        rw [ratD1Page1_d_eq, dite_eq_left ⟨rfl, rfl⟩]; infer_instance
      exact ((ratD1Page1.sc' (0, 0) (1, 0) (2, 0)).exact_iff_epi hd0).2 hepi
    · refine HomologicalComplex.ExactAt.of_isZero ?_
      change IsZero (ratD1X pq); dsimp [ratD1X]
      rw [ite_eq_right (not_or.2 ⟨h0, h1⟩)]
      exact ModuleCat.isZero_of_subsingleton _

private noncomputable def ratD1SpectralSequence :
    _root_.CategoryTheory.SpectralSequence (ModuleCat.{0} ℚ)
      SpectralSequence.cohomSpectralShape 1 where
  page r _ := if h : r = 1 then h ▸ ratD1Page1 else 0
  iso r r' pq hrr' hr := by
    have hr' : r' ≠ 1 := by omega
    have hzeroR' :
        IsZero ((if h : r' = 1 then h ▸ ratD1Page1
          else (0 : HomologicalComplex (ModuleCat.{0} ℚ)
            (SpectralSequence.cohomSpectralShape r'))).X pq) := by
      rw [dite_eq_right hr']
      exact (HomologicalComplex.eval _ _ pq).map_isZero (isZero_zero _)
    by_cases hr1 : r = 1
    · subst hr1
      exact IsZero.iso (by simpa using ratD1Page1_isZero_homology pq) hzeroR'
    · refine IsZero.iso ?_ hzeroR'
      rw [dite_eq_right hr1]
      exact (HomologicalComplex.ExactAt.of_isZero
        ((HomologicalComplex.eval _ _ pq).map_isZero (isZero_zero _))).isZero_homology

-- Sharpness example for even-internal-degree spectral sequences (`d₁ ≠ 0`): a cohomological
-- `E₁` spectral sequence in `ModuleCat ℚ` supported in `0 ≤ p ≤ 1` and `q = 0` with
-- `d₁ : E₁^{0, 0} → E₁^{1, 0}` nonzero while all differentials on pages `r ≥ 2` vanish.
example :
    ∃ (E : _root_.CategoryTheory.SpectralSequence (ModuleCat.{0} ℚ)
        SpectralSequence.cohomSpectralShape 1),
      (∀ p q : ℤ, p < 0 ∨ 1 < p → IsZero ((E.page 1 le_rfl).X (p, q))) ∧
      (∀ p q : ℤ, Odd q → IsZero ((E.page 1 le_rfl).X (p, q))) ∧
      (E.page 1 le_rfl).d (0, 0) (1, 0) ≠ 0 ∧
      (∀ (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ), (E.page r (by omega)).d pq pq' = 0) := by
  have hstrip : ∀ p q : ℤ, p < 0 ∨ 1 < p →
      IsZero ((ratD1SpectralSequence.page 1 le_rfl).X (p, q)) := by
    intro p q hp
    have hne : ¬ ((p, q) = (0, 0) ∨ (p, q) = (1, 0)) := by
      rintro (h | h) <;> have := congrArg (·.1) h <;> omega
    change IsZero (ratD1X (p, q)); dsimp [ratD1X]; rw [ite_eq_right hne]
    exact ModuleCat.isZero_of_subsingleton _
  refine ⟨ratD1SpectralSequence, hstrip, ?_, ?_, ?_⟩
  · intro p q hq
    have hne : ¬ ((p, q) = (0, 0) ∨ (p, q) = (1, 0)) := by
      rintro (h | h) <;> have h0 : q = 0 := congrArg (·.2) h <;>
        obtain ⟨k, hk⟩ := hq <;> omega
    change IsZero (ratD1X (p, q)); dsimp [ratD1X]; rw [ite_eq_right hne]
    exact ModuleCat.isZero_of_subsingleton _
  · intro h0
    have h0' : ratD1Page1.d (0, 0) (1, 0) = 0 := h0
    rw [ratD1Page1_d_eq, dite_eq_left ⟨rfl, rfl⟩] at h0'
    have hid := cancel_eqToHom_mid_zero _ _ h0'
    exact one_ne_zero (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ↦ f (1 : ℚ)) hid)
  · exact fun r hr pq pq' ↦ SpectralSequence.strip_collapse_nonneg_page_d_eq_zero
      ratD1SpectralSequence
      (fun s _ _ _ _ hrel ↦ SpectralSequence.cohomSpectralShape_rel_fst s hrel) 1 (by omega)
      hstrip r hr pq pq'

end Examples

end PaperLib.CategoryTheory
