/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.AlphaComplex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Filtration Betti Curves, Total Simplicial Persistence, and Geometric Evaluations

This module develops degree-`k` filtration Betti curves, Lebesgue-integrated total simplicial
persistence for monotone simplicial filtrations on finite point sets, total Vietoris–Rips and
Alpha persistence, vanishing on configurations of cardinality at most `2`, and exact degree-`1`
total persistence evaluations on the four-vertex unit square, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PreAbstractSimplicialComplex.filtrationBettiCurve`: scale-indexed degree-`k` Betti curve in
  unoriented `ZMod 2` simplicial homology, extended by `0` for `r ≤ 0`.
- `PreAbstractSimplicialComplex.totalSimplicialPersistence`: Lebesgue integral of the degree-`k`
  filtration Betti curve over `(0, ∞)`.
- `AbstractSimplicialComplex.vietorisRipsTotalPersistence`: degree-`k` total Vietoris–Rips
  persistence of a finite point set in a pseudometric space.
- `AbstractSimplicialComplex.alphaTotalPersistence`: degree-`k` total Alpha persistence of a
  finite point set in a pseudometric space.
- `AbstractSimplicialComplex.unitSquareFour`: the four-vertex unit square
  `{(0, 0), (1, 0), (0, 1), (1, 1)}` in `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PreAbstractSimplicialComplex.filtrationBettiCurve_def`,
  `PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos`,
  `PreAbstractSimplicialComplex.filtrationBettiCurve_of_nonpos`,
  `PreAbstractSimplicialComplex.filtrationBettiCurve_nonneg`: evaluation and nonnegativity API
  for filtration Betti curves.
- `PreAbstractSimplicialComplex.totalSimplicialPersistence_def`,
  `PreAbstractSimplicialComplex.totalSimplicialPersistence_bot`,
  `PreAbstractSimplicialComplex.totalSimplicialPersistence_nonneg`,
  `PreAbstractSimplicialComplex.integrableOn_filtrationBettiCurve_Ioi`: nonnegativity, vanishing on
  the empty filtration, and Lebesgue integrability on `(0, ∞)` for monotone filtrations on finite
  vertex sets.
- `AbstractSimplicialComplex.vietorisRipsTotalPersistence_def`,
  `AbstractSimplicialComplex.vietorisRipsTotalPersistence_empty`,
  `AbstractSimplicialComplex.vietorisRipsTotalPersistence_nonneg`,
  `AbstractSimplicialComplex.integrableOn_filtrationBettiCurve_vietorisRipsComplex`,
  `AbstractSimplicialComplex.vietorisRipsTotalPersistence_eq_zero_of_card_le_two`,
  `AbstractSimplicialComplex.alphaTotalPersistence_def`,
  `AbstractSimplicialComplex.alphaTotalPersistence_empty`,
  `AbstractSimplicialComplex.alphaTotalPersistence_nonneg`,
  `AbstractSimplicialComplex.integrableOn_filtrationBettiCurve_alphaComplex`,
  `AbstractSimplicialComplex.alphaTotalPersistence_eq_zero_of_card_le_two`: nonnegativity,
  integrability in positive degrees, empty-set vanishing, and degree-`1` vanishing on point sets
  of cardinality at most `2` for total Vietoris–Rips and Alpha persistence.
- `AbstractSimplicialComplex.unitSquareFour_def`,
  `AbstractSimplicialComplex.mem_unitSquareFour_iff`,
  `AbstractSimplicialComplex.unitSquareFour_card`,
  `AbstractSimplicialComplex.vietorisRipsTotalPersistence_unitSquareFour_one`,
  `AbstractSimplicialComplex.vietorisRipsTotalPersistence_unitSquareFour_one_pos`,
  `AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one`,
  `AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one_pos`: exact degree-`1`
  total Vietoris–Rips and Alpha persistence evaluations and strict positivity on `unitSquareFour`.

## References

- D. Cohen-Steiner, H. Edelsbrunner, J. Harer, and Y. Mileyko, *Lipschitz Functions Have
  $L_p$-Stable Persistence*, Foundations of Computational Mathematics **10** (2010), 127–139,
  `doi:10.1007/s10208-010-9060-6`.
- Y.-M. Chung and A. Lawson, *Persistence Curves: A canonical framework for summarizing persistence
  diagrams*, Advances in Computational Mathematics **48** (2022),
  `doi:10.1007/s10444-021-09893-4`, `arXiv:1904.07768`.
- H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*, American Mathematical
  Society, 2010.

## Tags

persistent homology, Betti curve, total persistence, Vietoris-Rips complex, Alpha complex
-/

public section

open CategoryTheory
open scoped Pointwise

universe u

/-! ### 1. Filtration Betti Curves and Total Simplicial Persistence -/

namespace PreAbstractSimplicialComplex

section TotalPersistence

variable {V : Type*}

/-- Degree-`k` Betti curve `r ↦ dim_{ZMod 2} H_k(K(r); ZMod 2)` (extended by `0` for `r ≤ 0`) of
a scale-indexed family `K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V`. -/
@[expose]
noncomputable def filtrationBettiCurve
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) (r : ℝ) : ℝ :=
  if hr : 0 < r then
    (Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj (K r hr)) : ℝ)
  else 0

/-- Definitional unfolding of `PreAbstractSimplicialComplex.filtrationBettiCurve`. -/
theorem filtrationBettiCurve_def
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) (r : ℝ) :
    filtrationBettiCurve K k r =
      if hr : 0 < r then
        (Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj (K r hr)) : ℝ)
      else 0 := rfl

/-- Evaluation of `PreAbstractSimplicialComplex.filtrationBettiCurve` at positive scale `0 < r`. -/
@[simp, grind =]
theorem filtrationBettiCurve_of_pos
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    filtrationBettiCurve K k r =
      (Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj (K r hr)) : ℝ) :=
  dite_eq_left hr

/-- Evaluation of `PreAbstractSimplicialComplex.filtrationBettiCurve` at nonpositive scale
`¬ 0 < r`. -/
@[simp, grind =]
theorem filtrationBettiCurve_of_nonpos
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) {r : ℝ} (hr : ¬ 0 < r) :
    filtrationBettiCurve K k r = 0 :=
  dite_eq_right hr

/-- The filtration Betti curve is everywhere nonnegative. -/
theorem filtrationBettiCurve_nonneg
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) (r : ℝ) :
    0 ≤ filtrationBettiCurve K k r := by
  rw [filtrationBettiCurve_def]; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Degree-`k` total simplicial persistence `∫ r in Ioi 0, filtrationBettiCurve K k r` of a
scale-indexed simplicial filtration `K`. -/
@[expose]
noncomputable def totalSimplicialPersistence
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), filtrationBettiCurve K k r

/-- Definitional unfolding of `PreAbstractSimplicialComplex.totalSimplicialPersistence`. -/
theorem totalSimplicialPersistence_def
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) :
    totalSimplicialPersistence K k = ∫ r in Set.Ioi (0 : ℝ), filtrationBettiCurve K k r := rfl

private lemma totalSimplicialPersistence_eq_zero_of_pointwise
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ)
    (h : ∀ r (hr : 0 < r),
      Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj (K r hr)) = 0) :
    totalSimplicialPersistence K k = 0 := by
  rw [totalSimplicialPersistence_def]
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans
    ((MeasureTheory.setIntegral_const (0 : ℝ)).trans (smul_zero _))
  rw [filtrationBettiCurve_of_pos _ k hr, h r hr, Nat.cast_zero]

/-- Total persistence of the constant empty filtration `fun _ _ ↦ ⊥` vanishes in every degree. -/
@[simp, grind =]
theorem totalSimplicialPersistence_bot (k : ℕ) :
    totalSimplicialPersistence (fun (_ : ℝ) (_ : 0 < _) ↦ (⊥ : PreAbstractSimplicialComplex V))
      k = 0 :=
  totalSimplicialPersistence_eq_zero_of_pointwise _ k fun _ _ ↦ finrank_zmodTwoHomology_bot V k

/-- Degree-`k` total simplicial persistence is always nonnegative. -/
theorem totalSimplicialPersistence_nonneg
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V) (k : ℕ) :
    0 ≤ totalSimplicialPersistence K k :=
  MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun r _ ↦ filtrationBettiCurve_nonneg K k r

/-- Lebesgue integrability of the degree-`k` Betti curve on `(0, ∞)` for any monotone simplicial
filtration on a finite vertex set `V` whose degree-`k` homology vanishes above some scale `R > 0`.
-/
theorem integrableOn_filtrationBettiCurve_Ioi [Finite V]
    (K : (r : ℝ) → 0 < r → PreAbstractSimplicialComplex V)
    (hmono : ∀ r₁ r₂ hr₁ hr₂, r₁ ≤ r₂ → K r₁ hr₁ ≤ K r₂ hr₂) (k : ℕ)
    (hvanish : ∃ R > 0, ∀ r (hr : 0 < r), R < r →
      Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj (K r hr)) = 0) :
    MeasureTheory.IntegrableOn (filtrationBettiCurve K k) (Set.Ioi (0 : ℝ)) := by
  classical
  obtain ⟨R, hR_pos, hvanish⟩ := hvanish
  have : Finite (PreAbstractSimplicialComplex V) :=
    Finite.of_injective (fun L : PreAbstractSimplicialComplex V ↦ L.faces)
      (fun _ _ h ↦ PreAbstractSimplicialComplex.ext h)
  let : Fintype (PreAbstractSimplicialComplex V) := Fintype.ofFinite _
  let B : PreAbstractSimplicialComplex V → Set ℝ := fun L ↦ {r : ℝ | ∃ hr : 0 < r, K r hr = L}
  have hord : ∀ L : PreAbstractSimplicialComplex V, Set.OrdConnected (B L) := by
    intro L; refine ⟨fun r₁ hr₁ r₂ hr₂ r hr ↦ ?_⟩
    obtain ⟨h1, rfl⟩ := hr₁; obtain ⟨h2, hK2⟩ := hr₂
    have h0 : 0 < r := lt_of_lt_of_le h1 hr.1
    exact ⟨h0, le_antisymm (hK2 ▸ hmono r r₂ h0 h2 hr.2) (hmono r₁ r h1 h0 hr.1)⟩
  have hpiece : ∀ L : PreAbstractSimplicialComplex V,
      MeasureTheory.IntegrableOn (filtrationBettiCurve K k) (Set.Ioc (0 : ℝ) R ∩ B L) := by
    intro L
    have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) R ∩ B L) :=
      measurableSet_Ioc.inter (hord L).measurableSet
    have hfin_meas : MeasureTheory.volume (Set.Ioc (0 : ℝ) R ∩ B L) ≠ ⊤ :=
      ((MeasureTheory.measure_mono Set.inter_subset_left).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
    have hconst : MeasureTheory.IntegrableOn
        (fun _ : ℝ ↦ (Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj L) : ℝ))
        (Set.Ioc (0 : ℝ) R ∩ B L) :=
      MeasureTheory.integrableOn_const hfin_meas
    refine hconst.congr_fun (fun r hr ↦ ?_) hmeas
    obtain ⟨hr0, rfl⟩ := hr.2; exact (filtrationBettiCurve_of_pos K k hr0).symm
  have hunion_eq : (⋃ L ∈ (Finset.univ : Finset (PreAbstractSimplicialComplex V)),
      (Set.Ioc (0 : ℝ) R ∩ B L)) = Set.Ioc (0 : ℝ) R := by
    ext r; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ ⟨K r hr.1, hr, hr.1, rfl⟩⟩
  have hint_Ioc : MeasureTheory.IntegrableOn (filtrationBettiCurve K k) (Set.Ioc (0 : ℝ) R) := by
    rw [← hunion_eq]; exact MeasureTheory.integrableOn_finset_iUnion.mpr fun L _ ↦ hpiece L
  have hint_Ioi : MeasureTheory.IntegrableOn (filtrationBettiCurve K k) (Set.Ioi R) := by
    refine MeasureTheory.integrableOn_zero.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := lt_trans hR_pos hr
    rw [filtrationBettiCurve_of_pos K k hr0, hvanish r hr0 hr, Nat.cast_zero]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR_pos.le]
  exact hint_Ioc.union hint_Ioi

private lemma subsingleton_zmodTwoHomology_of_isEmpty_simplex
    (K : PreAbstractSimplicialComplex V) (k : ℕ) (h : IsEmpty (K.Simplex k)) :
    Subsingleton ((zmodTwoHomologyFunctor V k).obj K) := by
  let S := K.zmodTwoChainComplex.sc k
  have : Subsingleton S.X₂ := inferInstanceAs (Subsingleton (K.ZModTwoChain k))
  have : Subsingleton S.moduleCatLeftHomologyData.H := by
    change Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

private lemma subsingleton_zmodTwoHomology_one_of_card_le_two [Fintype V]
    (hcard : Fintype.card V ≤ 2) (K : PreAbstractSimplicialComplex V) :
    Subsingleton ((zmodTwoHomologyFunctor V 1).obj K) := by
  classical
  let eX := fun m ↦ (eqToIso (K.zmodTwoChainComplex_X m)).toLinearEquiv
  have hexact : K.zmodTwoChainComplex.ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro z hz
    refine ⟨0, ?_⟩
    rw [map_zero]; symm
    rcases isEmpty_or_nonempty (K.Simplex 1) with hempty | ⟨⟨σ⟩⟩
    · have : Subsingleton (K.zmodTwoChainComplex.sc' 2 1 0).X₂ :=
        inferInstanceAs (Subsingleton (K.ZModTwoChain 1))
      exact Subsingleton.elim z 0
    · have hσ_univ : σ.1 = Finset.univ :=
        Finset.eq_univ_of_card σ.1
          (by have _hle := Finset.card_le_univ σ.1; have _hc := σ.2.2; omega)
      have huniq : ∀ τ : K.Simplex 1, τ = σ := fun τ ↦
        Subtype.ext ((Finset.eq_univ_of_card τ.1
          (by have _hle := Finset.card_le_univ τ.1; have _hc := τ.2.2; omega)).trans hσ_univ.symm)
      let z' : K.ZModTwoChain 1 := eX 1 z
      have hz_eq : z' = Finsupp.single σ (z' σ) := by
        ext τ; rw [huniq τ, Finsupp.single_eq_same]
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [σ.2.2]; omega : 0 < σ.1.card)
      let v₀ : K.Simplex 0 :=
        ⟨{u}, (K.isRelLowerSet_faces σ.2.1).2 (Finset.singleton_subset_iff.mpr hu)
          (Finset.singleton_nonempty u), Finset.card_singleton u⟩
      have hz' : K.zmodTwoBoundary 0 z' = 0 := by
        have h0 := congrArg (eX 0) hz
        change eX 0 ((K.zmodTwoChainComplex.d 1 0).hom z) = eX 0 0 at h0
        rwa [zmodTwoChainComplex_d_apply, map_zero] at h0
      rw [hz_eq, zmodTwoBoundary_single] at hz'
      have hv₀ := congrArg (fun f : K.ZModTwoChain 0 ↦ f v₀) hz'
      rw [Finsupp.smul_apply,
        zmodTwoBoundaryCell_apply_of_subset (Finset.singleton_subset_iff.mpr hu),
        smul_eq_mul, mul_one, Finsupp.coe_zero, Pi.zero_apply] at hv₀
      apply (eX 1).injective
      rw [map_zero]
      change z' = 0
      rw [hz_eq, hv₀, Finsupp.single_zero]
  exact ModuleCat.isZero_iff_subsingleton.mp hexact.isZero_homology

private noncomputable def zmodTwoChainComplexIsoOfEquiv {α β : Type u} (e : α ≃ β)
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (hKL : ∀ σ : Finset α, σ ∈ K ↔ σ.map e.toEmbedding ∈ L) :
    K.zmodTwoChainComplex ≅ L.zmodTwoChainComplex := by
  classical
  let hbij : ∀ n : ℕ, K.Simplex n ≃ L.Simplex n := fun n ↦
    { toFun := fun σ ↦ ⟨σ.1.map e.toEmbedding, (hKL σ.1).mp σ.2.1, by simp [σ.2.2]⟩
      invFun := fun τ ↦ ⟨τ.1.map e.symm.toEmbedding, (hKL _).mpr (by
        have hmap : (τ.1.map e.symm.toEmbedding).map e.toEmbedding = τ.1 := by ext x; simp
        rw [hmap]; exact τ.2.1), by simp [τ.2.2]⟩
      left_inv := fun σ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun τ ↦ Subtype.ext (by ext x; simp) }
  have hbij_val : ∀ (n : ℕ) (σ : K.Simplex n), ((hbij n) σ).1 = σ.1.map e.toEmbedding :=
    fun _ _ ↦ rfl
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (K.zmodTwoChainComplex_X n) ≪≫
      (Finsupp.domLCongr (hbij n)).toModuleIso ≪≫
        eqToIso (L.zmodTwoChainComplex_X n).symm) ?_
  rintro _ n rfl
  simp only [zmodTwoChainComplex_d, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, zmodTwoBoundary_single, one_smul, zmodTwoBoundaryCell_def, map_sum,
    LinearEquiv.toModuleIso_hom, LinearEquiv.coe_coe, Finsupp.domLCongr_single]
  refine Finset.sum_bij'
    (fun w _ ↦ ⟨e.symm w.1, by
      have hw : w.1 ∈ σ.1.map e.toEmbedding := (hbij_val (n + 1) σ) ▸ w.2
      obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw
      simpa [← hvw] using hv⟩)
    (fun v _ ↦ ⟨e v.1, (hbij_val (n + 1) σ).symm ▸ Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun w _ ↦ Subtype.ext (e.apply_symm_apply w.1))
    (fun v _ ↦ Subtype.ext (e.symm_apply_apply v.1)) (fun w _ ↦ ?_)
  congr 1; apply Subtype.ext
  have hw : w.1 ∈ σ.1.map e.toEmbedding := (hbij_val (n + 1) σ) ▸ w.2
  obtain ⟨_v, _hv, hvw⟩ := Finset.mem_map.mp hw
  change (σ.1.map e.toEmbedding).erase w.1 = (σ.1.erase (e.symm w.1)).map e.toEmbedding
  simp [← hvw]

end TotalPersistence

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section MetricTotalPersistence

variable {V : Type*} [PseudoMetricSpace V]

omit [PseudoMetricSpace V] in
private lemma preComplex_empty_eq_bot
    {K : PreAbstractSimplicialComplex ↥(↑(∅ : Finset V) : Set V)} :
    K = ⊥ := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩)
  · obtain ⟨⟨x, hx⟩, _⟩ := (K.isRelLowerSet_faces hσ).1
    simp at hx
  · exfalso
    change σ ∈ ({_s | False} : Set _) at hσ
    exact hσ

omit [PseudoMetricSpace V] in
private lemma finrank_zmodTwoHomology_empty
    (K : PreAbstractSimplicialComplex ↥(↑(∅ : Finset V) : Set V)) (k : ℕ) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ k).obj K) = 0 := by
  rw [preComplex_empty_eq_bot (K := K), PreAbstractSimplicialComplex.finrank_zmodTwoHomology_bot]

/-- Degree-`k` total Vietoris–Rips persistence of a finite point set `P : Finset V`. -/
@[expose]
noncomputable def vietorisRipsTotalPersistence (P : Finset V) (k : ℕ) : ℝ :=
  PreAbstractSimplicialComplex.totalSimplicialPersistence
    (fun r hr ↦ (vietorisRipsComplex (P : Set V) r hr).toPreAbstractSimplicialComplex) k

/-- Definitional unfolding of `AbstractSimplicialComplex.vietorisRipsTotalPersistence`. -/
theorem vietorisRipsTotalPersistence_def (P : Finset V) (k : ℕ) :
    vietorisRipsTotalPersistence P k =
      PreAbstractSimplicialComplex.totalSimplicialPersistence
        (fun r hr ↦ (vietorisRipsComplex (P : Set V) r hr).toPreAbstractSimplicialComplex) k :=
  rfl

/-- Total Vietoris–Rips persistence of the empty point set vanishes in every degree. -/
@[simp, grind =]
theorem vietorisRipsTotalPersistence_empty (k : ℕ) :
    vietorisRipsTotalPersistence (∅ : Finset V) k = 0 :=
  PreAbstractSimplicialComplex.totalSimplicialPersistence_eq_zero_of_pointwise _ k
    fun _ _ ↦ finrank_zmodTwoHomology_empty _ k

/-- Degree-`k` total Vietoris–Rips persistence is nonnegative for every `P : Finset V`. -/
theorem vietorisRipsTotalPersistence_nonneg (P : Finset V) (k : ℕ) :
    0 ≤ vietorisRipsTotalPersistence P k :=
  PreAbstractSimplicialComplex.totalSimplicialPersistence_nonneg _ k

/-- Lebesgue integrability of the Vietoris–Rips Betti curve on `(0, ∞)` in every positive degree
`k + 1` for any `P : Finset V`. -/
theorem integrableOn_filtrationBettiCurve_vietorisRipsComplex (P : Finset V) (k : ℕ) :
    MeasureTheory.IntegrableOn
      (PreAbstractSimplicialComplex.filtrationBettiCurve
        (fun r hr ↦ (vietorisRipsComplex (P : Set V) r hr).toPreAbstractSimplicialComplex)
        (k + 1))
      (Set.Ioi (0 : ℝ)) := by
  refine PreAbstractSimplicialComplex.integrableOn_filtrationBettiCurve_Ioi _
    (fun _ _ hr₁ hr₂ h ↦ vietorisRipsComplex_mono (P : Set V) hr₁ hr₂ h) (k + 1) ?_
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ _ _ ↦ finrank_zmodTwoHomology_empty _ (k + 1)⟩
  · refine ⟨max 1 (Metric.diam (P : Set V)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro r hr hlt
    exact finrank_zmodTwoHomology_vietorisRipsComplex_of_diam_lt (P : Set V) P.finite_toSet
      hne hr (lt_of_le_of_lt (le_max_right _ _) hlt) k

/-- Degree-`1` total Vietoris–Rips persistence vanishes whenever `P.card ≤ 2`. -/
theorem vietorisRipsTotalPersistence_eq_zero_of_card_le_two (P : Finset V) (hcard : P.card ≤ 2) :
    vietorisRipsTotalPersistence P 1 = 0 := by
  refine PreAbstractSimplicialComplex.totalSimplicialPersistence_eq_zero_of_pointwise _ 1
    fun r hr ↦ ?_
  have hcard' : Fintype.card ↥(P : Set V) ≤ 2 := by simpa using hcard
  have := PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_one_of_card_le_two hcard'
    (vietorisRipsComplex (P : Set V) r hr).toPreAbstractSimplicialComplex
  exact Module.finrank_zero_of_subsingleton

/-- Degree-`k` total Alpha persistence of a finite point set `P : Finset V`. -/
@[expose]
noncomputable def alphaTotalPersistence (P : Finset V) (k : ℕ) : ℝ :=
  PreAbstractSimplicialComplex.totalSimplicialPersistence
    (fun r hr ↦ (alphaComplex (P : Set V) r hr).toPreAbstractSimplicialComplex) k

/-- Definitional unfolding of `AbstractSimplicialComplex.alphaTotalPersistence`. -/
theorem alphaTotalPersistence_def (P : Finset V) (k : ℕ) :
    alphaTotalPersistence P k =
      PreAbstractSimplicialComplex.totalSimplicialPersistence
        (fun r hr ↦ (alphaComplex (P : Set V) r hr).toPreAbstractSimplicialComplex) k :=
  rfl

/-- Total Alpha persistence of the empty point set vanishes in every degree. -/
@[simp, grind =]
theorem alphaTotalPersistence_empty (k : ℕ) :
    alphaTotalPersistence (∅ : Finset V) k = 0 :=
  PreAbstractSimplicialComplex.totalSimplicialPersistence_eq_zero_of_pointwise _ k
    fun _ _ ↦ finrank_zmodTwoHomology_empty _ k

/-- Degree-`k` total Alpha persistence is nonnegative for every `P : Finset V`. -/
theorem alphaTotalPersistence_nonneg (P : Finset V) (k : ℕ) :
    0 ≤ alphaTotalPersistence P k :=
  PreAbstractSimplicialComplex.totalSimplicialPersistence_nonneg _ k

/-- Lebesgue integrability of the Alpha Betti curve on `(0, ∞)` in every positive degree `k + 1`
for any `P : Finset E` in a real inner product space. -/
theorem integrableOn_filtrationBettiCurve_alphaComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Finset E) (k : ℕ) :
    MeasureTheory.IntegrableOn
      (PreAbstractSimplicialComplex.filtrationBettiCurve
        (fun r hr ↦ (alphaComplex (P : Set E) r hr).toPreAbstractSimplicialComplex) (k + 1))
      (Set.Ioi (0 : ℝ)) := by
  refine PreAbstractSimplicialComplex.integrableOn_filtrationBettiCurve_Ioi _
    (fun _ _ hr₁ hr₂ h ↦ alphaComplex_mono (P : Set E) hr₁ hr₂ h) (k + 1) ?_
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ _ _ ↦ finrank_zmodTwoHomology_empty _ (k + 1)⟩
  · refine ⟨max 1 (Metric.diam (P : Set E)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro r hr hlt
    exact finrank_zmodTwoHomology_alphaComplex_of_diam_le (P : Set E) P.finite_toSet
      hne hr ((le_max_right _ _).trans hlt.le) k

/-- Degree-`1` total Alpha persistence vanishes whenever `P.card ≤ 2`. -/
theorem alphaTotalPersistence_eq_zero_of_card_le_two (P : Finset V) (hcard : P.card ≤ 2) :
    alphaTotalPersistence P 1 = 0 := by
  refine PreAbstractSimplicialComplex.totalSimplicialPersistence_eq_zero_of_pointwise _ 1
    fun r hr ↦ ?_
  have hcard' : Fintype.card ↥(P : Set V) ≤ 2 := by simpa using hcard
  have := PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_one_of_card_le_two hcard'
    (alphaComplex (P : Set V) r hr).toPreAbstractSimplicialComplex
  exact Module.finrank_zero_of_subsingleton

end MetricTotalPersistence

/-! ### 2. Exact Total Persistence on the Four-Vertex Unit Square -/

section UnitSquareWitness

/-- The four-vertex unit square `{(0, 0), (1, 0), (0, 1), (1, 1)}` in `EuclideanSpace ℝ (Fin 2)`.
-/
@[expose]
noncomputable def unitSquareFour : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]}

/-- Definitional unfolding of `AbstractSimplicialComplex.unitSquareFour`. -/
theorem unitSquareFour_def :
    unitSquareFour = {!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]} := rfl

/-- Membership characterization for `AbstractSimplicialComplex.unitSquareFour`. -/
@[simp, grind =]
theorem mem_unitSquareFour_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareFour ↔
      x = !₂[(0 : ℝ), 0] ∨ x = !₂[1, 0] ∨ x = !₂[0, 1] ∨ x = !₂[1, 1] := by
  simp [unitSquareFour_def]

private noncomputable abbrev unitSquareSet : Set (EuclideanSpace ℝ (Fin 2)) := unitSquareFour

private lemma vec2_ne_of_zero {a₁ a₂ b₁ b₂ : ℝ} (h : a₁ ≠ b₁) :
    (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b₁, b₂] :=
  fun heq ↦ h (congrFun (congrArg WithLp.ofLp heq) 0)

private lemma vec2_ne_of_one {a₁ a₂ b₁ b₂ : ℝ} (h : a₂ ≠ b₂) :
    (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b₁, b₂] :=
  fun heq ↦ h (congrFun (congrArg WithLp.ofLp heq) 1)

/-- `unitSquareFour` has cardinality `4`. -/
theorem unitSquareFour_card : unitSquareFour.card = 4 := by
  rw [unitSquareFour_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [vec2_ne_of_zero (by norm_num : (0 : ℝ) ≠ 1)]
  · simp [vec2_ne_of_zero (by norm_num : (1 : ℝ) ≠ 0)]
  · simp [vec2_ne_of_zero (by norm_num : (0 : ℝ) ≠ 1),
      vec2_ne_of_one (by norm_num : (0 : ℝ) ≠ 1)]

private lemma dist_vec2 (a₁ a₂ b₁ b₂ : ℝ) :
    dist (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) !₂[b₁, b₂] =
      Real.sqrt ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma dist_sq_ofLp_vec2 (y : EuclideanSpace ℝ (Fin 2)) (b₁ b₂ : ℝ) :
    dist y !₂[b₁, b₂] ^ 2 = (y.ofLp 0 - b₁) ^ 2 + (y.ofLp 1 - b₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

private def sqPt : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1, 1]
  | 3 => !₂[0, 1]

private lemma sqPt_mem (i : Fin 4) : sqPt i ∈ unitSquareFour := by
  fin_cases i <;> simp [sqPt]

private lemma sqPt_injective : Function.Injective sqPt := by
  intro i j hij
  have h0 := congrFun (congrArg WithLp.ofLp hij) 0
  have h1 := congrFun (congrArg WithLp.ofLp hij) 1
  fin_cases i <;> fin_cases j <;> simp [sqPt] at h0 h1 ⊢

private noncomputable def sqEquiv : Fin 4 ≃ ↥unitSquareSet :=
  Equiv.ofBijective (fun i ↦ ⟨sqPt i, sqPt_mem i⟩)
    ⟨fun _ _ h ↦ sqPt_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      rw [Finset.mem_coe, mem_unitSquareFour_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩⟩

private def finFourCycle : PreAbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ σ.card ≤ 2 ∧ ¬ ({0, 2} ⊆ σ) ∧ ¬ ({1, 3} ⊆ σ)}
  isRelLowerSet_faces := fun {_} ⟨hσ, hcard, h02, h13⟩ ↦
    ⟨hσ, fun {_} hτσ hτ ↦ ⟨hτ, (Finset.card_le_card hτσ).trans hcard,
      fun h ↦ h02 (h.trans hτσ), fun h ↦ h13 (h.trans hτσ)⟩⟩

private lemma mem_finFourCycle_iff {σ : Finset (Fin 4)} :
    σ ∈ finFourCycle ↔ σ.Nonempty ∧ σ.card ≤ 2 ∧ ¬ ({0, 2} ⊆ σ) ∧ ¬ ({1, 3} ⊆ σ) :=
  Iff.rfl

private lemma fin4_card_one_cases (s : Finset (Fin 4)) (hc : s.card = 1) :
    s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} := by decide +revert

private lemma fin4_card_two_cycle_cases (s : Finset (Fin 4)) (hc : s.card = 2)
    (h02 : ¬ ({0, 2} ⊆ s)) (h13 : ¬ ({1, 3} ⊆ s)) :
    s = {0, 1} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {3, 0} := by decide +revert

private lemma fin4_cycle_cases (s : Finset (Fin 4)) (hne : s.Nonempty) (hc : s.card ≤ 2)
    (h02 : ¬ ({0, 2} ⊆ s)) (h13 : ¬ ({1, 3} ⊆ s)) :
    (∃ i : Fin 4, s = {i}) ∨ s = {0, 1} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {3, 0} := by
  decide +revert

private lemma zmodTwo_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  have ha : a + a = 0 := by
    rw [← one_smul (ZMod 2) a, ← add_smul]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_smul]
  calc b = 0 + b := (zero_add b).symm
    _ = (a + a) + b := by rw [ha]
    _ = a + (a + b) := add_assoc a a b
    _ = a := by rw [h, add_zero]

private lemma finrank_zmodTwoHomology_finFourCycle_one :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 4) 1).obj finFourCycle) = 1 := by
  classical
  have hempty2 : IsEmpty (finFourCycle.Simplex 2) :=
    ⟨fun σ ↦ by have := σ.2.1.2.1; have := σ.2.2; omega⟩
  let S := finFourCycle.zmodTwoChainComplex.sc' 2 1 0
  let eX := fun m ↦ (eqToIso (finFourCycle.zmodTwoChainComplex_X m)).toLinearEquiv
  have hiso : ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 4) 1).obj finFourCycle) ≅
      S.moduleCatLeftHomologyData.H :=
    ShortComplex.homologyMapIso (finFourCycle.zmodTwoChainComplex.isoSc' 2 1 0 (by simp) (by simp))
      ≪≫ S.moduleCatHomologyIso
  have hsub1 : Subsingleton S.X₁ := inferInstanceAs (Subsingleton (finFourCycle.ZModTwoChain 2))
  have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  let e₀₁ : finFourCycle.Simplex 1 := ⟨{0, 1}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  let e₁₂ : finFourCycle.Simplex 1 := ⟨{1, 2}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  let e₂₃ : finFourCycle.Simplex 1 := ⟨{2, 3}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  let e₃₀ : finFourCycle.Simplex 1 := ⟨{3, 0}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  let v₀ : finFourCycle.Simplex 0 := ⟨{0}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  let v₁ : finFourCycle.Simplex 0 := ⟨{1}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  let v₂ : finFourCycle.Simplex 0 := ⟨{2}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  let v₃ : finFourCycle.Simplex 0 := ⟨{3}, mem_finFourCycle_iff.mpr (by decide), by decide⟩
  have hne01_12 : e₀₁ ≠ e₁₂ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne01_23 : e₀₁ ≠ e₂₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne01_30 : e₀₁ ≠ e₃₀ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne12_23 : e₁₂ ≠ e₂₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne12_30 : e₁₂ ≠ e₃₀ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne23_30 : e₂₃ ≠ e₃₀ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  let c₀ : finFourCycle.ZModTwoChain 1 :=
    Finsupp.single e₀₁ 1 + Finsupp.single e₁₂ 1 + Finsupp.single e₂₃ 1 + Finsupp.single e₃₀ 1
  have hker_eq : ∀ z : LinearMap.ker (finFourCycle.zmodTwoBoundary 0), z.1 = z.1 e₀₁ • c₀ := by
    intro z; obtain ⟨z₀, hz⟩ := z; change z₀ = z₀ e₀₁ • c₀
    have hz' : finFourCycle.zmodTwoBoundary 0 z₀ = 0 := LinearMap.mem_ker.mp hz
    have hsum_z : z₀ = Finsupp.single e₀₁ (z₀ e₀₁) + Finsupp.single e₁₂ (z₀ e₁₂) +
        Finsupp.single e₂₃ (z₀ e₂₃) + Finsupp.single e₃₀ (z₀ e₃₀) := by
      ext σ
      have hσ_mem := mem_finFourCycle_iff.mp σ.2.1
      rcases fin4_card_two_cycle_cases σ.1 σ.2.2 hσ_mem.2.2.1 hσ_mem.2.2.2 with h | h | h | h
      · have hσ : σ = e₀₁ := Subtype.ext h
        rw [hσ]; simp [Finsupp.single_eq_same, hne01_12.symm, hne01_23.symm, hne01_30.symm]
      · have hσ : σ = e₁₂ := Subtype.ext h
        rw [hσ]; simp [Finsupp.single_eq_same, hne01_12, hne12_23.symm, hne12_30.symm]
      · have hσ : σ = e₂₃ := Subtype.ext h
        rw [hσ]; simp [Finsupp.single_eq_same, hne01_23, hne12_23, hne23_30.symm]
      · have hσ : σ = e₃₀ := Subtype.ext h
        rw [hσ]; simp [Finsupp.single_eq_same, hne01_30, hne12_30, hne23_30]
    have hbd_apply : ∀ v : finFourCycle.Simplex 0, (finFourCycle.zmodTwoBoundary 0 z₀) v =
        z₀ e₀₁ * finFourCycle.zmodTwoBoundaryCell e₀₁ v +
          z₀ e₁₂ * finFourCycle.zmodTwoBoundaryCell e₁₂ v +
          z₀ e₂₃ * finFourCycle.zmodTwoBoundaryCell e₂₃ v +
          z₀ e₃₀ * finFourCycle.zmodTwoBoundaryCell e₃₀ v := by
      intro v; conv_lhs => rw [hsum_z]
      simp [PreAbstractSimplicialComplex.zmodTwoBoundary_single, add_assoc]
    have h12 : z₀ e₁₂ = z₀ e₀₁ := by
      have hv := hbd_apply v₁
      rw [hz', Finsupp.coe_zero, Pi.zero_apply,
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₁.1 ⊆ e₀₁.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₁.1 ⊆ e₁₂.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₁.1 ⊆ e₂₃.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₁.1 ⊆ e₃₀.1)] at hv
      simp only [mul_one, mul_zero, add_zero] at hv
      exact zmodTwo_eq_of_add_eq_zero hv.symm
    have h23 : z₀ e₂₃ = z₀ e₁₂ := by
      have hv := hbd_apply v₂
      rw [hz', Finsupp.coe_zero, Pi.zero_apply,
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₂.1 ⊆ e₀₁.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₂.1 ⊆ e₁₂.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₂.1 ⊆ e₂₃.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₂.1 ⊆ e₃₀.1)] at hv
      simp only [mul_one, mul_zero, zero_add, add_zero] at hv
      exact zmodTwo_eq_of_add_eq_zero hv.symm
    have h30 : z₀ e₃₀ = z₀ e₂₃ := by
      have hv := hbd_apply v₃
      rw [hz', Finsupp.coe_zero, Pi.zero_apply,
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₃.1 ⊆ e₀₁.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₃.1 ⊆ e₁₂.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₃.1 ⊆ e₂₃.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₃.1 ⊆ e₃₀.1)] at hv
      simp only [mul_one, mul_zero, zero_add] at hv
      exact zmodTwo_eq_of_add_eq_zero hv.symm
    conv_lhs => rw [hsum_z, h30, h23, h12]
    simp [c₀, smul_add, Finsupp.smul_single]
  have hc₀_ker : finFourCycle.zmodTwoBoundary 0 c₀ = 0 := by
    ext v
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [c₀, map_add, PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul,
      Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    rcases fin4_card_one_cases v.1 v.2.2 with h | h | h | h
    · have hv : v = v₀ := Subtype.ext h
      rw [hv, finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₀.1 ⊆ e₀₁.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₀.1 ⊆ e₁₂.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₀.1 ⊆ e₂₃.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₀.1 ⊆ e₃₀.1)]
      simpa using h11
    · have hv : v = v₁ := Subtype.ext h
      rw [hv, finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₁.1 ⊆ e₀₁.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₁.1 ⊆ e₁₂.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₁.1 ⊆ e₂₃.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₁.1 ⊆ e₃₀.1)]
      simpa using h11
    · have hv : v = v₂ := Subtype.ext h
      rw [hv, finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₂.1 ⊆ e₀₁.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₂.1 ⊆ e₁₂.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₂.1 ⊆ e₂₃.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₂.1 ⊆ e₃₀.1)]
      simpa using h11
    · have hv : v = v₃ := Subtype.ext h
      rw [hv, finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₃.1 ⊆ e₀₁.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_not_subset (by decide : ¬ v₃.1 ⊆ e₁₂.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₃.1 ⊆ e₂₃.1),
        finFourCycle.zmodTwoBoundaryCell_apply_of_subset (by decide : v₃.1 ⊆ e₃₀.1)]
      simpa using h11
  let eKerS : LinearMap.ker S.g.hom ≃ₗ[ZMod 2] LinearMap.ker (finFourCycle.zmodTwoBoundary 0) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨eX 1 z, by
        rw [LinearMap.mem_ker]
        have h0 := congrArg (eX 0) (LinearMap.mem_ker.mp hz)
        change eX 0 ((finFourCycle.zmodTwoChainComplex.d 1 0).hom z) = eX 0 0 at h0
        rwa [PreAbstractSimplicialComplex.zmodTwoChainComplex_d_apply, map_zero] at h0⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      invFun := fun ⟨w, hw⟩ ↦ ⟨(eX 1).symm w, by
        rw [LinearMap.mem_ker]
        apply (eX 0).injective
        change eX 0 ((finFourCycle.zmodTwoChainComplex.d 1 0).hom ((eX 1).symm w)) = eX 0 0
        rw [PreAbstractSimplicialComplex.zmodTwoChainComplex_d_apply, LinearEquiv.apply_symm_apply,
          map_zero]
        exact LinearMap.mem_ker.mp hw⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext ((eX 1).symm_apply_apply z)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext ((eX 1).apply_symm_apply w) }
  let eKer : LinearMap.ker (finFourCycle.zmodTwoBoundary 0) ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ z.1 e₀₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun a ↦ ⟨a • c₀, by rw [LinearMap.mem_ker, map_smul, hc₀_ker, smul_zero]⟩
      left_inv := fun z ↦ Subtype.ext (hker_eq z).symm
      right_inv := fun a ↦ by
        simp [c₀, Finsupp.single_eq_same, hne01_12.symm, hne01_23.symm, hne01_30.symm] }
  let eTot := ((hiso.toLinearEquiv.trans (Submodule.quotEquivOfEqBot _ hrange)).trans eKerS).trans
    eKer
  rw [eTot.finrank_eq]
  exact CommSemiring.finrank_self (ZMod 2)

private lemma sqPt_dist_adj {i j : Fin 4}
    (hadj : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3)) :
    dist (sqPt i) (sqPt j) = 1 := by
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [sqPt, dist_vec2]; norm_num

private lemma sqPt_dist_diag {i j : Fin 4}
    (hdiag : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) :
    dist (sqPt i) (sqPt j) = Real.sqrt 2 := by
  rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [sqPt, dist_vec2]; norm_num

private lemma fin4_pair_cases (i j : Fin 4) :
    i = j ∨
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3)) ∨
    ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin4_no_diag_card_le_two {τ : Finset (Fin 4)} (h02 : ¬ ({0, 2} ⊆ τ))
    (h13 : ¬ ({1, 3} ⊆ τ)) : τ.card ≤ 2 := by decide +revert

private lemma finrank_unitSquareFour_of_cycle_edges
    (K : AbstractSimplicialComplex ↥unitSquareSet)
    (hadj : ({sqEquiv 0, sqEquiv 1} : Finset _) ∈ K ∧
      ({sqEquiv 1, sqEquiv 2} : Finset _) ∈ K ∧
      ({sqEquiv 2, sqEquiv 3} : Finset _) ∈ K ∧
      ({sqEquiv 3, sqEquiv 0} : Finset _) ∈ K)
    (hdiag : ({sqEquiv 0, sqEquiv 2} : Finset _) ∉ K ∧
      ({sqEquiv 1, sqEquiv 3} : Finset _) ∉ K) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        K.toPreAbstractSimplicialComplex) = 1 := by
  have hiso := PreAbstractSimplicialComplex.zmodTwoChainComplexIsoOfEquiv sqEquiv
    finFourCycle K.toPreAbstractSimplicialComplex (fun τ ↦ by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
      refine ⟨fun hτ ↦ ?_, fun hK ↦ ?_⟩
      · obtain ⟨hne, hcard, h02, h13⟩ := mem_finFourCycle_iff.mp hτ
        rcases fin4_cycle_cases τ hne hcard h02 h13 with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [Finset.map_singleton]; exact K.singleton_mem (sqEquiv i)
        · simpa [Finset.map_insert] using hadj.1
        · simpa [Finset.map_insert] using hadj.2.1
        · simpa [Finset.map_insert] using hadj.2.2.1
        · simpa [Finset.map_insert] using hadj.2.2.2
      · have hne : τ.Nonempty := Finset.map_nonempty.mp (K.isRelLowerSet_faces hK).1
        have hnot_pair : ∀ a b : Fin 4, ({sqEquiv a, sqEquiv b} : Finset _) ∉ K →
            ¬ ({a, b} ⊆ τ) := fun a b hnot h ↦
          hnot ((K.isRelLowerSet_faces hK).2 (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_map_of_mem _ (h (by simp)))
            (Finset.insert_nonempty _ _))
        have h02 : ¬ ({0, 2} ⊆ τ) := hnot_pair 0 2 hdiag.1
        have h13 : ¬ ({1, 3} ⊆ τ) := hnot_pair 1 3 hdiag.2
        exact mem_finFourCycle_iff.mpr ⟨hne, fin4_no_diag_card_le_two h02 h13, h02, h13⟩)
  have hhom : ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj finFourCycle) ≅
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        K.toPreAbstractSimplicialComplex) :=
    (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) (ComplexShape.down ℕ) 1).mapIso hiso
  exact hhom.toLinearEquiv.finrank_eq.symm.trans finrank_zmodTwoHomology_finFourCycle_one

private lemma finrank_vr_unitSquareFour_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        (vietorisRipsComplex unitSquareSet r hr).toPreAbstractSimplicialComplex) = 0 := by
  have hempty : IsEmpty ((vietorisRipsComplex unitSquareSet r
      hr).toPreAbstractSimplicialComplex.Simplex 1) := by
    refine ⟨fun ⟨σ, hσ, hcard⟩ ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.card)
    have hdist : dist x y < r := hσ.2 x hx y hy
    rw [Subtype.dist_eq] at hdist
    let i := sqEquiv.symm x; let j := sqEquiv.symm y
    have hij : i ≠ j := fun h ↦ hxy (sqEquiv.symm.injective h)
    have hx_eq : (x : EuclideanSpace ℝ (Fin 2)) = sqPt i :=
      congrArg Subtype.val (sqEquiv.apply_symm_apply x).symm
    have hy_eq : (y : EuclideanSpace ℝ (Fin 2)) = sqPt j :=
      congrArg Subtype.val (sqEquiv.apply_symm_apply y).symm
    rw [hx_eq, hy_eq] at hdist
    rcases fin4_pair_cases i j with heq | hadj | hdiag
    · exact hij heq
    · rw [sqPt_dist_adj hadj] at hdist; linarith
    · rw [sqPt_dist_diag hdiag] at hdist
      have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
  have := PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_of_isEmpty_simplex _ 1 hempty
  exact Module.finrank_zero_of_subsingleton

private lemma vr_pair_mem_of_lt {r : ℝ} (hr : 0 < r) (i j : Fin 4)
    (hd : dist (sqPt i) (sqPt j) < r) :
    ({sqEquiv i, sqEquiv j} : Finset ↥unitSquareSet) ∈ vietorisRipsComplex unitSquareSet r hr := by
  refine ⟨Finset.insert_nonempty _ _, fun x hx y hy ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [dist_self]; exact hr
  · exact hd
  · rw [dist_comm]; exact hd
  · rw [dist_self]; exact hr

private lemma finrank_vr_unitSquareFour_mid {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ Real.sqrt 2) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        (vietorisRipsComplex unitSquareSet r
          (zero_lt_one.trans hr1)).toPreAbstractSimplicialComplex) = 1 := by
  have hr := zero_lt_one.trans hr1
  refine finrank_unitSquareFour_of_cycle_edges _
    ⟨vr_pair_mem_of_lt hr 0 1 ((sqPt_dist_adj (by decide)).trans_lt hr1),
     vr_pair_mem_of_lt hr 1 2 ((sqPt_dist_adj (by decide)).trans_lt hr1),
     vr_pair_mem_of_lt hr 2 3 ((sqPt_dist_adj (by decide)).trans_lt hr1),
     vr_pair_mem_of_lt hr 3 0 ((sqPt_dist_adj (by decide)).trans_lt hr1)⟩
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd := h.2 (sqEquiv 0) (by simp) (sqEquiv 2) (by simp)
    rw [Subtype.dist_eq] at hd
    change dist (sqPt 0) (sqPt 2) < r at hd
    rw [sqPt_dist_diag (by decide)] at hd; linarith
  · have hd := h.2 (sqEquiv 1) (by simp) (sqEquiv 3) (by simp)
    rw [Subtype.dist_eq] at hd
    change dist (sqPt 1) (sqPt 3) < r at hd
    rw [sqPt_dist_diag (by decide)] at hd; linarith

private lemma finrank_vr_unitSquareFour_gt {r : ℝ} (hr2 : Real.sqrt 2 < r) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        (vietorisRipsComplex unitSquareSet r
          (lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr2)).toPreAbstractSimplicialComplex) = 0 := by
  have htop : vietorisRipsComplex unitSquareSet r
      (lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr2) = ⊤ := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_vietorisRipsComplex_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
    refine ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, fun x _ y _ ↦ ?_⟩⟩
    rw [Subtype.dist_eq]
    have hx_eq : (x : EuclideanSpace ℝ (Fin 2)) = sqPt (sqEquiv.symm x) :=
      congrArg Subtype.val (sqEquiv.apply_symm_apply x).symm
    have hy_eq : (y : EuclideanSpace ℝ (Fin 2)) = sqPt (sqEquiv.symm y) :=
      congrArg Subtype.val (sqEquiv.apply_symm_apply y).symm
    rw [hx_eq, hy_eq]
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rcases fin4_pair_cases (sqEquiv.symm x) (sqEquiv.symm y) with heq | hadj | hdiag
    · rw [heq, dist_self]; exact lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr2
    · rw [sqPt_dist_adj hadj]; linarith
    · rw [sqPt_dist_diag hdiag]; exact hr2
  have : Nonempty ↥unitSquareSet := ⟨sqEquiv 0⟩
  rw [htop, top_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.finrank_zmodTwoHomology_top_succ ↥unitSquareSet 0

private lemma mem_voronoiCell_unitSquareFour_iff (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    y ∈ Metric.voronoiCell unitSquareSet (sqPt i) ↔
      match i with
      | 0 => y.ofLp 0 ≤ 1 / 2 ∧ y.ofLp 1 ≤ 1 / 2
      | 1 => 1 / 2 ≤ y.ofLp 0 ∧ y.ofLp 1 ≤ 1 / 2
      | 2 => 1 / 2 ≤ y.ofLp 0 ∧ 1 / 2 ≤ y.ofLp 1
      | 3 => y.ofLp 0 ≤ 1 / 2 ∧ 1 / 2 ≤ y.ofLp 1 := by
  have hsq : ∀ a b : EuclideanSpace ℝ (Fin 2), dist y a ≤ dist y b ↔ dist y a ^ 2 ≤ dist y b ^ 2 :=
    fun a b ↦ ⟨fun h ↦ pow_le_pow_left₀ dist_nonneg h 2,
      fun h ↦ le_of_sq_le_sq h dist_nonneg⟩
  fin_cases i <;> simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, mem_unitSquareFour_iff,
    forall_eq_or_imp, forall_eq, sqPt, hsq, dist_sq_ofLp_vec2]
  · exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨le_rfl, by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨by linarith, le_rfl, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith, le_rfl⟩⟩
  · exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, le_rfl, by linarith⟩⟩

private lemma finrank_alpha_unitSquareFour_lt_half {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        (alphaComplex unitSquareSet r hr).toPreAbstractSimplicialComplex) = 0 := by
  have hempty :
      IsEmpty ((alphaComplex unitSquareSet r hr).toPreAbstractSimplicialComplex.Simplex 1) := by
    refine ⟨fun ⟨σ, hσ, hcard⟩ ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.card)
    obtain ⟨_, z, hz⟩ := hσ
    have hzx := Set.mem_iInter₂.mp hz x hx
    have hzy := Set.mem_iInter₂.mp hz y hy
    generalize hi : sqEquiv.symm x = i
    generalize hj : sqEquiv.symm y = j
    have hij : i ≠ j := fun h ↦ hxy (sqEquiv.symm.injective (hi.trans (h.trans hj.symm)))
    have hx_eq : (x : EuclideanSpace ℝ (Fin 2)) = sqPt i := by
      rw [← hi]; exact congrArg Subtype.val (sqEquiv.apply_symm_apply x).symm
    have hy_eq : (y : EuclideanSpace ℝ (Fin 2)) = sqPt j := by
      rw [← hj]; exact congrArg Subtype.val (sqEquiv.apply_symm_apply y).symm
    rw [mem_alphaCell_iff, hx_eq] at hzx
    rw [mem_alphaCell_iff, hy_eq] at hzy
    have hzx_v : z ∈ Metric.voronoiCell unitSquareSet (sqPt i) :=
      Metric.mem_voronoiCell_iff.mpr hzx.2
    have hzy_v : z ∈ Metric.voronoiCell unitSquareSet (sqPt j) :=
      Metric.mem_voronoiCell_iff.mpr hzy.2
    rw [mem_voronoiCell_unitSquareFour_iff] at hzx_v hzy_v
    have hd_sq : dist z (sqPt i) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hzx.1 2
    fin_cases i <;> fin_cases j <;>
      first
      | exact hij rfl
      | (dsimp only at hzx_v hzy_v; simp only [sqPt] at hd_sq; rw [dist_sq_ofLp_vec2] at hd_sq;
          nlinarith)
  have := PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_of_isEmpty_simplex _ 1 hempty
  exact Module.finrank_zero_of_subsingleton

private lemma alpha_pair_mem_of_mid {r : ℝ} (hr : 0 < r) (hr1 : 1 / 2 ≤ r) (i j : Fin 4)
    (w : EuclideanSpace ℝ (Fin 2))
    (hdi : (w.ofLp 0 - (sqPt i).ofLp 0) ^ 2 + (w.ofLp 1 - (sqPt i).ofLp 1) ^ 2 = (1 / 2) ^ 2)
    (hdj : (w.ofLp 0 - (sqPt j).ofLp 0) ^ 2 + (w.ofLp 1 - (sqPt j).ofLp 1) ^ 2 = (1 / 2) ^ 2)
    (hvi : w ∈ Metric.voronoiCell unitSquareSet (sqPt i))
    (hvj : w ∈ Metric.voronoiCell unitSquareSet (sqPt j)) :
    ({sqEquiv i, sqEquiv j} : Finset ↥unitSquareSet) ∈ alphaComplex unitSquareSet r hr := by
  refine ⟨Finset.insert_nonempty _ _, w, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · refine ⟨?_, hvi⟩
    change dist w (sqPt i) ≤ r
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rw [hdi, Real.sqrt_sq (by norm_num)]; exact hr1
  · refine ⟨?_, hvj⟩
    change dist w (sqPt j) ≤ r
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rw [hdj, Real.sqrt_sq (by norm_num)]; exact hr1

private lemma not_alpha_unitSquareFour_pair_of_sq_lt {r : ℝ} (hr : 0 < r) (hr_sq_lt : r ^ 2 < 1 / 2)
    (i j : Fin 4) (hdiag : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)) :
    ({sqEquiv i, sqEquiv j} : Finset ↥unitSquareSet) ∉ alphaComplex unitSquareSet r hr := by
  rintro ⟨_, z, hz⟩
  have hzi := Set.mem_iInter₂.mp hz (sqEquiv i) (by simp)
  have hzj := Set.mem_iInter₂.mp hz (sqEquiv j) (by simp)
  rw [mem_alphaCell_iff] at hzi hzj
  have hvi : z ∈ Metric.voronoiCell unitSquareSet (sqPt i) := Metric.mem_voronoiCell_iff.mpr hzi.2
  have hvj : z ∈ Metric.voronoiCell unitSquareSet (sqPt j) := Metric.mem_voronoiCell_iff.mpr hzj.2
  rw [mem_voronoiCell_unitSquareFour_iff] at hvi hvj
  have hd_sq : dist z (sqPt i) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hzi.1 2
  rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (dsimp only at hvi hvj; simp only [sqPt] at hd_sq; rw [dist_sq_ofLp_vec2] at hd_sq; nlinarith)

private lemma finrank_alpha_unitSquareFour_mid {r : ℝ} (hr1 : 1 / 2 ≤ r)
    (hr2 : r < Real.sqrt 2 / 2) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        (alphaComplex unitSquareSet r
          (lt_of_lt_of_le (by norm_num) hr1)).toPreAbstractSimplicialComplex) = 1 := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
  have hr_sq_lt : r ^ 2 < 1 / 2 := by
    have hlt := pow_lt_pow_left₀ hr2 hr_pos.le (by norm_num : 2 ≠ 0)
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hd_mid : ∀ a b : ℝ, (a = 1 / 2 ∨ a = -1 / 2 ∨ a = 0) → (b = 1 / 2 ∨ b = -1 / 2 ∨ b = 0) →
      (a = 0 ↔ b ≠ 0) → a ^ 2 + b ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) h <;> simp at h <;> norm_num
  refine finrank_unitSquareFour_of_cycle_edges _
    ⟨alpha_pair_mem_of_mid hr_pos hr1 0 1 !₂[1 / 2, 0]
       (hd_mid _ _ (by simp [sqPt]) (by simp [sqPt]) (by simp [sqPt]))
       (hd_mid _ _ (by simp [sqPt]; norm_num) (by simp [sqPt]) (by simp [sqPt]; norm_num))
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num)
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num),
     alpha_pair_mem_of_mid hr_pos hr1 1 2 !₂[1, 1 / 2]
       (hd_mid _ _ (by simp [sqPt]) (by simp [sqPt]) (by simp [sqPt]))
       (hd_mid _ _ (by simp [sqPt]) (by simp [sqPt]; norm_num) (by simp [sqPt]; norm_num))
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num)
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num),
     alpha_pair_mem_of_mid hr_pos hr1 2 3 !₂[1 / 2, 1]
       (hd_mid _ _ (by simp [sqPt]; norm_num) (by simp [sqPt]) (by simp [sqPt]; norm_num))
       (hd_mid _ _ (by simp [sqPt]) (by simp [sqPt]) (by simp [sqPt]))
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num)
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num),
     alpha_pair_mem_of_mid hr_pos hr1 3 0 !₂[0, 1 / 2]
       (hd_mid _ _ (by simp [sqPt]) (by simp [sqPt]; norm_num) (by simp [sqPt]; norm_num))
       (hd_mid _ _ (by simp [sqPt]) (by simp [sqPt]) (by simp [sqPt]))
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num)
       (by rw [mem_voronoiCell_unitSquareFour_iff]; norm_num)⟩
    ⟨not_alpha_unitSquareFour_pair_of_sq_lt hr_pos hr_sq_lt 0 2 (by decide),
     not_alpha_unitSquareFour_pair_of_sq_lt hr_pos hr_sq_lt 1 3 (by decide)⟩

private lemma finrank_alpha_unitSquareFour_ge {r : ℝ} (hr2 : Real.sqrt 2 / 2 ≤ r) :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor _ 1).obj
        (alphaComplex unitSquareSet r
          (lt_of_lt_of_le (by positivity) hr2)).toPreAbstractSimplicialComplex) = 0 := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr2
  have htop : alphaComplex unitSquareSet r hr_pos = ⊤ := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_alphaComplex_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
    refine ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, !₂[1 / 2, 1 / 2], Set.mem_iInter₂.mpr fun x _ ↦ ?_⟩⟩
    generalize hk : sqEquiv.symm x = k
    have hx_eq : (x : EuclideanSpace ℝ (Fin 2)) = sqPt k := by
      rw [← hk]; exact congrArg Subtype.val (sqEquiv.apply_symm_apply x).symm
    rw [mem_alphaCell_iff, hx_eq]
    have hdist : dist (!₂[(1 / 2 : ℝ), 1 / 2]) (sqPt k) = Real.sqrt 2 / 2 := by
      have hsq : dist (!₂[(1 / 2 : ℝ), 1 / 2]) (sqPt k) ^ 2 = 2 / 4 := by
        fin_cases k <;> (dsimp only [sqPt]; rw [dist_sq_ofLp_vec2]; norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_div (by norm_num), h4]
    have hvor : !₂[(1 / 2 : ℝ), 1 / 2] ∈ Metric.voronoiCell unitSquareSet (sqPt k) := by
      rw [mem_voronoiCell_unitSquareFour_iff]; fin_cases k <;> norm_num
    exact ⟨hdist.trans_le hr2, Metric.mem_voronoiCell_iff.mp hvor⟩
  have : Nonempty ↥unitSquareSet := ⟨sqEquiv 0⟩
  rw [htop, top_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.finrank_zmodTwoHomology_top_succ ↥unitSquareSet 0

private lemma integral_Ioi_of_three_pieces {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)))
    (h1 : ∀ r, 0 < r → r < a → f r = 0)
    (h2 : ∀ r, a < r → r < b → f r = 1)
    (h3 : ∀ r, b < r → f r = 0) :
    ∫ r in Set.Ioi (0 : ℝ), f r = b - a := by
  have hf1 : MeasureTheory.IntegrableOn f (Set.Ioc 0 a) := hf.mono_set Set.Ioc_subset_Ioi_self
  have hf_rest : MeasureTheory.IntegrableOn f (Set.Ioi a) :=
    hf.mono_set (Set.Ioi_subset_Ioi ha.le)
  have hf2 : MeasureTheory.IntegrableOn f (Set.Ioc a b) :=
    hf_rest.mono_set Set.Ioc_subset_Ioi_self
  have hf3 : MeasureTheory.IntegrableOn f (Set.Ioi b) := hf_rest.mono_set (Set.Ioi_subset_Ioi hab)
  have hint1 : ∫ r in Set.Ioc 0 a, f r = 0 := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ h1 r hr.1 hr.2,
      MeasureTheory.setIntegral_const, smul_zero]
  have hint2 : ∫ r in Set.Ioc a b, f r = b - a := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ))
        fun r hr ↦ h2 r hr.1 hr.2,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hint3 : ∫ r in Set.Ioi b, f r = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ h3 r hr,
      MeasureTheory.setIntegral_const, smul_zero]
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf1 hf_rest,
    ← Set.Ioc_union_Ioi_eq_Ioi hab,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf2 hf3,
    hint1, hint2, hint3, zero_add, add_zero]

/-- Exact degree-`1` total Vietoris–Rips persistence of the four-vertex unit square:
`vietorisRipsTotalPersistence unitSquareFour 1 = Real.sqrt 2 - 1`. -/
theorem vietorisRipsTotalPersistence_unitSquareFour_one :
    vietorisRipsTotalPersistence unitSquareFour 1 = Real.sqrt 2 - 1 := by
  rw [vietorisRipsTotalPersistence_def,
    PreAbstractSimplicialComplex.totalSimplicialPersistence_def]
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine integral_Ioi_of_three_pieces zero_lt_one h1le
    (integrableOn_filtrationBettiCurve_vietorisRipsComplex unitSquareFour 0)
    (fun r hr hr1 ↦ ?_) (fun r hr1 hr2 ↦ ?_) (fun r hr2 ↦ ?_)
  · rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ 1 hr,
      finrank_vr_unitSquareFour_le_one hr hr1.le, Nat.cast_zero]
  · rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ 1 (zero_lt_one.trans hr1),
      finrank_vr_unitSquareFour_mid hr1 hr2.le, Nat.cast_one]
  · rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ 1
        (lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr2),
      finrank_vr_unitSquareFour_gt hr2, Nat.cast_zero]

/-- Strict positivity of degree-`1` total Vietoris–Rips persistence on `unitSquareFour`. -/
theorem vietorisRipsTotalPersistence_unitSquareFour_one_pos :
    0 < vietorisRipsTotalPersistence unitSquareFour 1 := by
  rw [vietorisRipsTotalPersistence_unitSquareFour_one]
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- Exact degree-`1` total Alpha persistence of the four-vertex unit square:
`alphaTotalPersistence unitSquareFour 1 = Real.sqrt 2 / 2 - 1 / 2`. -/
theorem alphaTotalPersistence_unitSquareFour_one :
    alphaTotalPersistence unitSquareFour 1 = Real.sqrt 2 / 2 - 1 / 2 := by
  rw [alphaTotalPersistence_def, PreAbstractSimplicialComplex.totalSimplicialPersistence_def]
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by linarith
  refine integral_Ioi_of_three_pieces (by norm_num) hhalf_lt.le
    (integrableOn_filtrationBettiCurve_alphaComplex unitSquareFour 0)
    (fun r hr hr1 ↦ ?_) (fun r hr1 hr2 ↦ ?_) (fun r hr2 ↦ ?_)
  · rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ 1 hr,
      finrank_alpha_unitSquareFour_lt_half hr hr1, Nat.cast_zero]
  · rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ 1
        (lt_of_lt_of_le (by norm_num) hr1.le),
      finrank_alpha_unitSquareFour_mid hr1.le hr2, Nat.cast_one]
  · rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ 1
        (lt_of_lt_of_le (by positivity) hr2.le),
      finrank_alpha_unitSquareFour_ge hr2.le, Nat.cast_zero]

/-- Strict positivity of degree-`1` total Alpha persistence on `unitSquareFour`. -/
theorem alphaTotalPersistence_unitSquareFour_one_pos :
    0 < alphaTotalPersistence unitSquareFour 1 := by
  rw [alphaTotalPersistence_unitSquareFour_one]
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

end UnitSquareWitness

end AbstractSimplicialComplex
