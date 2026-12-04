/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.StanleyReisner.MonomialSize

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.RingTheory.StanleyReisner.FiberPartitionBound

/-!
# Herzog–Vlădoiu–Popescu and Bigsize Lower Bounds on Stanley Depth

Variable-support reduction for `monomialSize` and `monomialBigsize`, the Herzog–Vlădoiu–Popescu
size lower bound `1 + monomialSize I ≤ stanleyDepth I` for proper squarefree monomial
ideals, Popescu's graded-depth `1` and `stanleyDepth` inequalities for `monomialBigsize ≤ 1`,
and the Popescu–Qureshi graded-depth formula and Stanley conjecture inequality for intersections
of two coordinate primes, proved under standard Lean axioms.

## Main results

- `PaperLib.MvPolynomial.map_rename_coordVarIdeal`,
  `PaperLib.MvPolynomial.comap_rename_coordVarIdeal`,
  `PaperLib.MvPolynomial.eq_map_rename_comap_minPrimeVarUnion`,
  `PaperLib.MvPolynomial.bijOn_comap_rename_minimalPrimes_minPrimeVarUnion`,
  `PaperLib.MvPolynomial.natCard_minimalPrimes_comap_minPrimeVarUnion`,
  `PaperLib.MvPolynomial.minPrimeVarUnion_comap_minPrimeVarUnion`,
  `PaperLib.MvPolynomial.minPrimeCoverNum_comap_minPrimeVarUnion`,
  `PaperLib.MvPolynomial.minPrimeAllCoverNum_comap_minPrimeVarUnion`,
  `PaperLib.MvPolynomial.monomialSize_eq_monomialSize_comap_add_card`,
  `PaperLib.MvPolynomial.monomialBigsize_eq_monomialBigsize_comap_add_card`,
  `PaperLib.MvPolynomial.one_le_monomialSize_iff`: variable-support reduction of minimal primes,
  covering numbers, `monomialSize`, and `monomialBigsize`.
- `PaperLib.MvPolynomial.one_add_monomialSize_le_stanleyDepth_ideal`: the
  Herzog–Vlădoiu–Popescu lower bound `1 + monomialSize I ≤ stanleyDepth I` for proper squarefree
  monomial ideals.
- `PaperLib.MvPolynomial.mvPolyGradedDepth_quotient_eq_one_of_pairwise_sup_univ`,
  `PaperLib.MvPolynomial.mvPolyGradedDepth_quotient_eq_one_of_monomialBigsize_eq_one`,
  `PaperLib.MvPolynomial.mvPolyGradedDepth_ideal_le_stanleyDepth_of_monomialBigsize_le_one`:
  Popescu's graded-depth characterization and `mvPolyGradedDepth K σ I ≤ stanleyDepth I` when
  `monomialBigsize I ≤ 1`.
- `PaperLib.MvPolynomial.mvPolyGradedDepth_quotient_inf_coordVarIdeal`,
  `PaperLib.MvPolynomial.mvPolyGradedDepth_ideal_inf_coordVarIdeal`,
  `PaperLib.MvPolynomial.mvPolyGradedDepth_ideal_inf_coordVarIdeal_le_stanleyDepth`,
  `PaperLib.MvPolynomial.mvPolyGradedDepth_le_stanleyDepth_ideal_map_rename_subtype_iff`,
  `PaperLib.MvPolynomial.mvPolyGradedDepth_le_stanleyDepth_ideal_iff_comap_minPrimeVarUnion`:
  graded depth and Stanley's conjecture for intersections of two coordinate primes and
  variable-extension invariance.

## References

- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, rev. ed., Cambridge Studies in Advanced
  Mathematics **39**, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`,
  ISBN `0-521-56674-6`.
- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics **260**, Springer,
  London, 2011, `doi:10.1007/978-0-85729-106-6`.
- J. Herzog, M. Vlădoiu, and X. Zheng, "How to compute the Stanley depth of a monomial ideal",
  *J. Algebra* **322** (2009), `doi:10.1016/j.jalgebra.2008.01.006`.
- G. Lyubeznik, "The minimal non-Cohen-Macaulay monomial ideals", *J. Pure Appl. Algebra* **51**
  (1988), `doi:10.1016/0022-4049(88)90065-5`.
- R. Okazaki, "A lower bound of Stanley depth of monomial ideals", *J. Commut. Algebra* **3**
  (2011), 83–88, `doi:10.1216/jca-2011-3-1-83`.
- D. Popescu, "Stanley depth of multigraded modules", *J. Algebra* **321** (2009),
  `doi:10.1016/j.jalgebra.2009.03.009`.

## Tags

Stanley–Reisner, Stanley depth, monomial size, bigsize, graded depth, squarefree monomial ideal
-/

public section

open MvPolynomial

namespace PaperLib.MvPolynomial

universe u v

/-! ### 1. Variable-support reduction of `monomialSize` and `monomialBigsize` -/

section VarSupportReduction

/-- Pushing a coordinate variable ideal forward along `MvPolynomial.rename f` yields the
coordinate variable ideal on the image `f '' B`. -/
theorem map_rename_coordVarIdeal (R : Type*) [CommSemiring R] {σ τ : Type*} (f : τ → σ)
    (B : Set τ) :
    Ideal.map (rename f).toRingHom (coordVarIdeal R B) = coordVarIdeal R (f '' B) := by
  rw [coordVarIdeal_def, Ideal.map_span, coordVarIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, exists_exists_and_eq_and]
  exact exists_congr fun b ↦ and_congr_right fun _ ↦ by rw [rename_X]

/-- Pulling a coordinate variable ideal back along an injective `MvPolynomial.rename f` yields
the coordinate variable ideal on the preimage `f ⁻¹' A`. -/
theorem comap_rename_coordVarIdeal (R : Type*) [CommSemiring R] [Nontrivial R] {σ τ : Type*}
    {f : τ → σ} (hf : Function.Injective f) (A : Set σ) :
    Ideal.comap (rename f).toRingHom (coordVarIdeal R A) = coordVarIdeal R (f ⁻¹' A) := by
  classical
  have hL : IsMonomialIdeal (Ideal.comap (rename f).toRingHom (coordVarIdeal R A)) :=
    isMonomialIdeal_comap_rename hf (isMonomialIdeal_coordVarIdeal R A)
  have hR : IsMonomialIdeal (coordVarIdeal R (f ⁻¹' A)) :=
    isMonomialIdeal_coordVarIdeal R (f ⁻¹' A)
  rw [hL.ext_iff hR]
  intro γ
  rw [monomial_one_mem_comap_rename_iff, mem_coordVarIdeal_iff, mem_coordVarIdeal_iff]
  simp only [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq,
    Set.mem_preimage]
  refine ⟨fun ⟨i, hiA, hne⟩ ↦ ?_, fun ⟨t, htA, hne⟩ ↦ ?_⟩
  · have hir : i ∈ Set.range f := by
      by_contra hnot
      exact hne (Finsupp.mapDomain_of_notMem_range γ i hnot)
    obtain ⟨t, rfl⟩ := hir
    rw [Finsupp.mapDomain_apply_of_injective hf] at hne
    exact ⟨t, hiA, hne⟩
  · exact ⟨f t, htA, by rwa [Finsupp.mapDomain_apply_of_injective hf]⟩

private lemma finite_minimalPrimes_of_isSquarefree {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    I.minimalPrimes.Finite := by
  have hmin : I.minimalPrimes =
      (fun S : Set σ ↦ coordVarIdeal R Sᶜ) '' (stanleyReisnerComplex I).facets := by
    conv_lhs => rw [← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI]
    exact minimalPrimes_stanleyReisnerIdeal R (stanleyReisnerComplex I)
  rw [hmin]
  exact Set.Finite.image _ (Set.toFinite _)

private lemma exists_irredundant_iInf_coordVarIdeal {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I)
    (hI_top : I ≠ ⊤) :
    ∃ (s : ℕ) (A : Fin s → Set σ),
      1 ≤ s ∧ s = Nat.card I.minimalPrimes ∧
      (∀ i j : Fin s, i ≠ j → ¬ A i ⊆ A j) ∧
      I = ⨅ i : Fin s, coordVarIdeal R (A i) ∧
      I.minimalPrimes = Set.range (fun i : Fin s ↦ coordVarIdeal R (A i)) := by
  classical
  have hfin := finite_minimalPrimes_of_isSquarefree hI
  have hne : I.minimalPrimes.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt (Ideal.minimalPrimes_eq_empty_iff I).mp hI_top)
  let Pset := hfin.toFinset
  have hPset_coe : (↑Pset : Set (Ideal (MvPolynomial σ R))) = I.minimalPrimes :=
    Set.Finite.coe_toFinset hfin
  have hcard_eq : Pset.card = Nat.card I.minimalPrimes := by
    rw [← hPset_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hs : 1 ≤ Pset.card :=
    Finset.one_le_card.mpr ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  let eqv : Fin Pset.card ≃ ↥Pset := (Fintype.equivFinOfCardEq (Fintype.card_coe Pset)).symm
  let A : Fin Pset.card → Set σ := fun i ↦ {v : σ | (X v : MvPolynomial σ R) ∈ (eqv i).1}
  have hP_eq : ∀ i, (eqv i).1 = coordVarIdeal R (A i) := fun i ↦
    eq_coordVarIdeal_of_mem_minimalPrimes hI (hPset_coe ▸ (eqv i).2)
  have hirr : ∀ i j, i ≠ j → ¬ A i ⊆ A j := fun i j hij hsub ↦ by
    have hle : (eqv i).1 ≤ (eqv j).1 := hP_eq i ▸ hP_eq j ▸ coordVarIdeal_mono R hsub
    have hmin_i : (eqv i).1 ∈ I.minimalPrimes := hPset_coe ▸ (eqv i).2
    have hmin_j : (eqv j).1 ∈ I.minimalPrimes := hPset_coe ▸ (eqv j).2
    exact hij (eqv.injective (Subtype.ext (le_antisymm hle (hmin_j.2 hmin_i.1 hle))))
  have hI_eq : I = ⨅ i, coordVarIdeal R (A i) := by
    rw [← hI.isRadical.radical, ← Ideal.sInf_minimalPrimes, ← hPset_coe, sInf_eq_iInf]
    refine le_antisymm (le_iInf fun i ↦ hP_eq i ▸ iInf₂_le (eqv i).1 (eqv i).2)
      (le_iInf₂ fun P hP ↦ ?_)
    let i := eqv.symm ⟨P, hP⟩
    have hi : (eqv i).1 = P := congrArg Subtype.val (eqv.apply_symm_apply ⟨P, hP⟩)
    exact (iInf_le _ i).trans (by rw [← hP_eq i, hi])
  have hmin_eq : I.minimalPrimes = Set.range (fun i ↦ coordVarIdeal R (A i)) := by
    rw [hI_eq]
    exact (minimalPrimes_iInf_coordVarIdeal (R := R) hirr).2
  exact ⟨Pset.card, A, hs, hcard_eq, hirr, hI_eq, hmin_eq⟩

/-- Every squarefree monomial ideal over a domain on finitely many variables is extended from its
contraction to `minPrimeVarUnion I`. -/
theorem eq_map_rename_comap_minPrimeVarUnion {R : Type u} {σ : Type v} [CommRing R] [IsDomain R]
    [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    I = Ideal.map (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom
      (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I) := by
  classical
  let T := minPrimeVarUnion I
  let f : ↥T → σ := Subtype.val
  let I_T := Ideal.comap (rename (R := R) f).toRingHom I
  have hI_T : IsMonomialIdeal I_T :=
    isMonomialIdeal_comap_rename Subtype.val_injective hI.isMonomialIdeal
  refine le_antisymm ?_ Ideal.map_comap_le
  conv_lhs => rw [hI.isMonomialIdeal.eq_span_monomial]
  rw [Ideal.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  dsimp only at hγ ⊢
  rw [SetLike.mem_coe, monomial_one_mem_map_rename_iff Subtype.val_injective hI_T,
    monomial_one_mem_comap_rename_iff]
  change monomial ((γ.comapDomain f Subtype.val_injective.injOn).mapDomain f) (1 : R) ∈ I
  rw [← hI.isRadical.radical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro P hP
  have hP_eq := eq_coordVarIdeal_of_mem_minimalPrimes hI hP
  have hγP : monomial γ (1 : R) ∈ P := by
    have hγI : monomial γ (1 : R) ∈ I := hγ
    rw [← hI.isRadical.radical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf] at hγI
    exact hγI hP
  rw [hP_eq, mem_coordVarIdeal_iff] at hγP ⊢
  simp only [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq]
    at hγP ⊢
  obtain ⟨i, hiP, hγi⟩ := hγP
  have hiT : i ∈ T := (mem_minPrimeVarUnion_iff).mpr ⟨P, hP, hiP⟩
  refine ⟨i, hiP, ?_⟩
  change ((γ.comapDomain f Subtype.val_injective.injOn).mapDomain f) (f ⟨i, hiT⟩) ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.comapDomain_apply]
  exact hγi

private lemma comap_minPrimeVarUnion_irredundant_family {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] {I : Ideal (MvPolynomial σ R)} {s : ℕ} {A : Fin s → Set σ}
    (hirr : ∀ i j : Fin s, i ≠ j → ¬ A i ⊆ A j)
    (hI_eq : I = ⨅ i : Fin s, coordVarIdeal R (A i))
    (hmin_I : I.minimalPrimes = Set.range (fun i : Fin s ↦ coordVarIdeal R (A i))) :
    let f : ↥(minPrimeVarUnion I) → σ := Subtype.val
    let A_T : Fin s → Set ↥(minPrimeVarUnion I) := fun i ↦ f ⁻¹' A i
    (∀ i : Fin s, f '' A_T i = A i) ∧
      (∀ i j : Fin s, i ≠ j → ¬ A_T i ⊆ A_T j) ∧
      Ideal.comap (rename f).toRingHom I = ⨅ i : Fin s, coordVarIdeal R (A_T i) := by
  intro f A_T
  have hsub_T : ∀ i : Fin s, A i ⊆ minPrimeVarUnion I := fun i x hx ↦
    (mem_minPrimeVarUnion_iff).mpr ⟨coordVarIdeal R (A i), hmin_I ▸ ⟨i, rfl⟩,
      (X_mem_coordVarIdeal_iff R).mpr hx⟩
  have himg_eq : ∀ i : Fin s, f '' A_T i = A i := fun i ↦
    Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hsub_T i)
  have hirr_T : ∀ i j : Fin s, i ≠ j → ¬ A_T i ⊆ A_T j := fun i j hij hsub ↦
    hirr i j hij (by rw [← himg_eq i, ← himg_eq j]; exact Set.image_mono hsub)
  have hI_T_eq : Ideal.comap (rename f).toRingHom I = ⨅ i : Fin s, coordVarIdeal R (A_T i) := by
    rw [congrArg (Ideal.comap (rename f).toRingHom) hI_eq, Ideal.comap_iInf]
    exact iInf_congr fun i ↦ comap_rename_coordVarIdeal R Subtype.val_injective (A i)
  exact ⟨himg_eq, hirr_T, hI_T_eq⟩

/-- Restricting along `minPrimeVarUnion I` induces a bijection from `I.minimalPrimes` onto
`(I.comap (rename Subtype.val)).minimalPrimes`. -/
theorem bijOn_comap_rename_minimalPrimes_minPrimeVarUnion {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    Set.BijOn
      (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom)
      I.minimalPrimes
      (Ideal.comap
        (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I).minimalPrimes := by
  let T := minPrimeVarUnion I
  let f : ↥T → σ := Subtype.val
  let φ : MvPolynomial ↥T R →+* MvPolynomial σ R := (rename f).toRingHom
  let I_T := Ideal.comap φ I
  by_cases hI_top : I = ⊤
  · subst hI_top
    rw [Ideal.minimalPrimes_top, Ideal.comap_top, Ideal.minimalPrimes_top]
    exact Set.bijOn_empty _
  obtain ⟨s, A, _, _, hirr, hI_eq, hmin_I⟩ := exists_irredundant_iInf_coordVarIdeal hI hI_top
  obtain ⟨_, hirr_T, hI_T_eq⟩ := comap_minPrimeVarUnion_irredundant_family hirr hI_eq hmin_I
  obtain ⟨hinj_T, hmin_T⟩ := minimalPrimes_iInf_coordVarIdeal (R := R) hirr_T
  rw [← hI_T_eq] at hmin_T
  refine ⟨fun P hP ↦ ?_, fun P₁ hP₁ P₂ hP₂ hcomap ↦ ?_, fun Q hQ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hmin_I ▸ hP
    change Ideal.comap φ (coordVarIdeal R (A i)) ∈ I_T.minimalPrimes
    rw [comap_rename_coordVarIdeal R Subtype.val_injective, hmin_T]
    exact ⟨i, rfl⟩
  · obtain ⟨i₁, rfl⟩ := hmin_I ▸ hP₁
    obtain ⟨i₂, rfl⟩ := hmin_I ▸ hP₂
    change Ideal.comap φ (coordVarIdeal R (A i₁)) =
      Ideal.comap φ (coordVarIdeal R (A i₂)) at hcomap
    rw [comap_rename_coordVarIdeal R Subtype.val_injective,
      comap_rename_coordVarIdeal R Subtype.val_injective] at hcomap
    exact congrArg (fun i ↦ coordVarIdeal R (A i)) (hinj_T hcomap)
  · obtain ⟨i, rfl⟩ := hmin_T ▸ hQ
    refine ⟨coordVarIdeal R (A i), hmin_I ▸ ⟨i, rfl⟩, ?_⟩
    exact comap_rename_coordVarIdeal R Subtype.val_injective (A i)

/-- Contraction to `minPrimeVarUnion I` preserves the number of minimal primes of a squarefree
monomial ideal. -/
theorem natCard_minimalPrimes_comap_minPrimeVarUnion {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    Nat.card
        (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom
          I).minimalPrimes =
      Nat.card I.minimalPrimes :=
  (Nat.card_congr (bijOn_comap_rename_minimalPrimes_minPrimeVarUnion hI).equiv).symm

/-- The minimal-prime variable support of the contraction of `I` to `minPrimeVarUnion I` is all
of `minPrimeVarUnion I`. -/
theorem minPrimeVarUnion_comap_minPrimeVarUnion {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    minPrimeVarUnion
        (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I) =
      Set.univ := by
  ext ⟨x, hx⟩
  rw [mem_minPrimeVarUnion_iff] at hx
  simp only [Set.mem_univ, iff_true, mem_minPrimeVarUnion_iff]
  obtain ⟨P, hP, _⟩ := hx
  refine ⟨Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom P, ?_, ?_⟩
  · exact (bijOn_comap_rename_minimalPrimes_minPrimeVarUnion hI).mapsTo hP
  · change rename (Subtype.val : ↥(minPrimeVarUnion I) → σ) (X ⟨x, _⟩) ∈ P
    rwa [rename_X]

private lemma minPrimeCoverNum_top {R : Type*} [CommRing R] {σ : Type*} :
    minPrimeCoverNum (⊤ : Ideal (MvPolynomial σ R)) = 0 := by
  rw [minPrimeCoverNum_def]
  have hS : {t : ℕ | 1 ≤ t ∧ ∃ Ps : Finset (Ideal (MvPolynomial σ R)),
      (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ (⊤ : Ideal (MvPolynomial σ R)).minimalPrimes ∧
      Ps.card = t ∧ ⨆ P ∈ Ps, P = sSup (⊤ : Ideal (MvPolynomial σ R)).minimalPrimes} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      Ideal.minimalPrimes_top, Set.subset_empty_iff, Finset.coe_eq_empty]
    rintro ht ⟨Ps, rfl, rfl, _⟩
    simp at ht
  rw [hS, Nat.sInf_empty]

private lemma minPrimeAllCoverNum_top {R : Type*} [CommRing R] {σ : Type*} :
    minPrimeAllCoverNum (⊤ : Ideal (MvPolynomial σ R)) = 1 := by
  rw [minPrimeAllCoverNum_def]
  have h1 : 1 ∈ {e : ℕ | 1 ≤ e ∧ ∀ Ps : Finset (Ideal (MvPolynomial σ R)),
      (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ (⊤ : Ideal (MvPolynomial σ R)).minimalPrimes →
      Ps.card = e → ⨆ P ∈ Ps, P = sSup (⊤ : Ideal (MvPolynomial σ R)).minimalPrimes} := by
    refine ⟨le_rfl, fun Ps hPs hcard ↦ ?_⟩
    rw [Ideal.minimalPrimes_top, Set.subset_empty_iff, Finset.coe_eq_empty] at hPs
    subst hPs
    simp at hcard
  have hmem := Nat.sInf_mem ⟨1, h1⟩
  exact le_antisymm (Nat.sInf_le h1) hmem.1

private lemma minPrimeInvariants_comap_minPrimeVarUnion {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    let I_T := Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I
    minPrimeCoverNum I_T = minPrimeCoverNum I ∧
      minPrimeAllCoverNum I_T = minPrimeAllCoverNum I := by
  classical
  intro I_T
  by_cases hI_top : I = ⊤
  · subst hI_top
    have hI_T_top : I_T = ⊤ := Ideal.comap_top
    rw [hI_T_top, minPrimeCoverNum_top, minPrimeCoverNum_top, minPrimeAllCoverNum_top,
      minPrimeAllCoverNum_top]
    exact ⟨rfl, rfl⟩
  obtain ⟨s, A, _, _, hirr, hI_eq, hmin_I⟩ := exists_irredundant_iInf_coordVarIdeal hI hI_top
  obtain ⟨himg_eq, hirr_T, hI_T_eq⟩ := comap_minPrimeVarUnion_irredundant_family hirr hI_eq hmin_I
  obtain ⟨_, hcov_I, hall_I⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := R) hirr
  obtain ⟨_, hcov_T, hall_T⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := R) hirr_T
  rw [← hI_eq] at hcov_I hall_I
  rw [← hI_T_eq] at hcov_T hall_T
  have hU_iff : ∀ U : Finset (Fin s),
      (⋃ i ∈ U, (Subtype.val : ↥(minPrimeVarUnion I) → σ) ⁻¹' A i) =
        (⋃ i : Fin s, (Subtype.val : ↥(minPrimeVarUnion I) → σ) ⁻¹' A i) ↔
      (⋃ i ∈ U, A i) = (⋃ i : Fin s, A i) := by
    intro U
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have him := congrArg (Set.image (Subtype.val : ↥(minPrimeVarUnion I) → σ)) h
      simpa only [Set.image_iUnion, himg_eq] using him
    · ext ⟨x, hx⟩
      have hx_iff := congrArg (x ∈ ·) h
      simpa only [Set.mem_preimage, Set.mem_iUnion] using eq_iff_iff.mp hx_iff
  rw [hcov_I, hcov_T, hall_I, hall_T]
  simp only [hU_iff, and_self]

/-- Contracting a squarefree monomial ideal to `minPrimeVarUnion I` preserves
`minPrimeCoverNum`. -/
theorem minPrimeCoverNum_comap_minPrimeVarUnion {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    minPrimeCoverNum
        (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I) =
      minPrimeCoverNum I :=
  (minPrimeInvariants_comap_minPrimeVarUnion hI).1

/-- Contracting a squarefree monomial ideal to `minPrimeVarUnion I` preserves
`minPrimeAllCoverNum`. -/
theorem minPrimeAllCoverNum_comap_minPrimeVarUnion {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    minPrimeAllCoverNum
        (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I) =
      minPrimeAllCoverNum I :=
  (minPrimeInvariants_comap_minPrimeVarUnion hI).2

private lemma card_mem_finite_family_allCover {σ : Type*} {s : ℕ} (hs : 1 ≤ s)
    (A : Fin s → Set σ) :
    s ∈ {e : ℕ | 1 ≤ e ∧ ∀ T : Finset (Fin s), T.card = e → (⋃ i ∈ T, A i) = ⋃ i, A i} :=
  ⟨hs, fun T hcard ↦ by rw [Finset.eq_univ_of_card T (by simpa using hcard)]; simp⟩

private lemma finite_family_allCover_nonempty {σ : Type*} {s : ℕ} (hs : 1 ≤ s) (A : Fin s → Set σ) :
    {e : ℕ | 1 ≤ e ∧ ∀ T : Finset (Fin s), T.card = e → (⋃ i ∈ T, A i) = ⋃ i, A i}.Nonempty :=
  ⟨s, card_mem_finite_family_allCover hs A⟩

private lemma one_le_minPrimeCoverNum_and_allCoverNum_of_isSquarefree {R : Type u} {σ : Type v}
    [CommRing R] [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)}
    (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) :
    1 ≤ minPrimeCoverNum I ∧ minPrimeCoverNum I ≤ minPrimeAllCoverNum I := by
  classical
  obtain ⟨s, A, hs, _, hirr, hI_eq, _⟩ := exists_irredundant_iInf_coordVarIdeal hI hI_top
  obtain ⟨_, hcov, hall⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := R) hirr
  rw [← hI_eq] at hcov hall
  let Scov : Set ℕ :=
    {t : ℕ | 1 ≤ t ∧ ∃ T : Finset (Fin s), T.card = t ∧ (⋃ i ∈ T, A i) = ⋃ i, A i}
  have he_mem := Nat.sInf_mem (finite_family_allCover_nonempty hs A)
  obtain ⟨T, _, hT_card⟩ := Finset.exists_subset_card_eq
    ((Nat.sInf_le (card_mem_finite_family_allCover hs A)).trans_eq (Finset.card_fin s).symm)
  have hcov_mem : sInf _ ∈ Scov := ⟨he_mem.1, T, hT_card, he_mem.2 T hT_card⟩
  have hcov_sInf := Nat.sInf_mem ⟨_, hcov_mem⟩
  rw [hcov, hall]
  exact ⟨hcov_sInf.1, Nat.sInf_le hcov_mem⟩

/-- Variable-support decomposition of `monomialSize` for a proper squarefree monomial ideal `I`:
`monomialSize I = monomialSize I_T + Nat.card ↥(minPrimeVarUnion I)ᶜ`. -/
theorem monomialSize_eq_monomialSize_comap_add_card {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I)
    (hI_top : I ≠ ⊤) :
    monomialSize I =
      monomialSize (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I) +
        Nat.card ↥(minPrimeVarUnion I)ᶜ := by
  have h1 := (one_le_minPrimeCoverNum_and_allCoverNum_of_isSquarefree hI hI_top).1
  have h_empty : Nat.card ↥(∅ : Set ↥(minPrimeVarUnion I)) = 0 := by
    rw [Nat.card_coe_set_eq, Set.ncard_empty]
  rw [monomialSize_def, monomialSize_def, minPrimeVarUnion_comap_minPrimeVarUnion hI,
    Set.compl_univ, h_empty, add_zero, minPrimeCoverNum_comap_minPrimeVarUnion hI]
  omega

/-- Variable-support decomposition of `monomialBigsize` for a proper squarefree monomial ideal
`I`: `monomialBigsize I = monomialBigsize I_T + Nat.card ↥(minPrimeVarUnion I)ᶜ`. -/
theorem monomialBigsize_eq_monomialBigsize_comap_add_card {R : Type u} {σ : Type v} [CommRing R]
    [IsDomain R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I)
    (hI_top : I ≠ ⊤) :
    monomialBigsize I =
      monomialBigsize
          (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I) +
        Nat.card ↥(minPrimeVarUnion I)ᶜ := by
  have h12 := one_le_minPrimeCoverNum_and_allCoverNum_of_isSquarefree hI hI_top
  have h1 : 1 ≤ minPrimeAllCoverNum I := h12.1.trans h12.2
  have h_empty : Nat.card ↥(∅ : Set ↥(minPrimeVarUnion I)) = 0 := by
    rw [Nat.card_coe_set_eq, Set.ncard_empty]
  rw [monomialBigsize_def, monomialBigsize_def, minPrimeVarUnion_comap_minPrimeVarUnion hI,
    Set.compl_univ, h_empty, add_zero, minPrimeAllCoverNum_comap_minPrimeVarUnion hI]
  omega

/-- For a proper squarefree monomial ideal `I ≠ ⊤`, `1 ≤ monomialSize I` iff
`I ≠ coordVarIdeal K Set.univ`. -/
theorem one_le_monomialSize_iff {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) :
    1 ≤ monomialSize I ↔ I ≠ coordVarIdeal K (Set.univ : Set σ) := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, monomialSize_eq_zero_iff hI hI_top]

end VarSupportReduction

/-! ### 2. Herzog–Vlădoiu–Popescu lower bound on Stanley depth -/

section HerzogVladoiuPopescu

private lemma one_add_monomialSize_le_stanleyDepth_ideal_of_minPrimeVarUnion_univ
    {K : Type u} {σ : Type v} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤)
    (hT_univ : minPrimeVarUnion I = Set.univ)
    (ih : ∀ s' < Nat.card I.minimalPrimes, ∀ {σ' : Type v} [Finite σ']
      {I' : Ideal (MvPolynomial σ' K)},
      IsSquarefreeMonomialIdeal I' → I' ≠ ⊤ →
      Nat.card I'.minimalPrimes ≤ s' →
      1 + (monomialSize I' : ℕ∞) ≤
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ')
          (I' : Submodule (MvPolynomial σ' K) (MvPolynomial σ' K)))) :
    1 + (monomialSize I : ℕ∞) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  -- Step 1: Decompose `I` irredundantly into `m` coordinate primes and handle `m = 1`
  obtain ⟨m, A, hm_pos, hm_card, hirr, hI_eq, _⟩ :=
    exists_irredundant_iInf_coordVarIdeal hI hI_top
  obtain ⟨hunion_A, hcov_I, _⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := K) hirr
  rw [← hI_eq] at hunion_A hcov_I
  have huniv_A : (⋃ i : Fin m, A i) = Set.univ := hunion_A.symm.trans hT_univ
  have hcompl_zero : Nat.card ↥(minPrimeVarUnion I)ᶜ = 0 := by
    rw [hT_univ, Set.compl_univ, Nat.card_coe_set_eq, Set.ncard_empty]
  by_cases hm1 : m = 1
  · subst hm1
    have hA0 : A 0 = Set.univ := by
      ext x; simpa using congrArg (x ∈ ·) huniv_A
    have hI_univ : I = coordVarIdeal K (Set.univ : Set σ) := by
      rw [hI_eq, ciInf_unique, Fin.default_eq_zero, hA0]
    have hsz0 : monomialSize I = 0 := (monomialSize_eq_zero_iff hI hI_top).mpr hI_univ
    rw [hsz0, Nat.cast_zero, add_zero]
    exact one_le_stanleyDepth_ideal_of_isSquarefree hI hI_top
  · -- Step 2: Apply Popescu's fiber-partition bound at `p₀ = 0`
    have hm2 : 2 ≤ m := by omega
    let p₀ : Fin m := ⟨0, by omega⟩
    let I₀ : Ideal (MvPolynomial ↥(A p₀) K) :=
      Ideal.comap (rename (Subtype.val : ↥(A p₀) → σ)).toRingHom I
    refine coordDecomposition_le_stanleyDepth p₀ I hI_eq I₀ rfl
      (1 + (monomialSize I : ℕ∞)) ?_ ?_
    · -- Step 3: Check the `τ = ∅` branch via a cover of `(A p₀)ᶜ`
      intro _
      have hI₀_sq : IsSquarefreeMonomialIdeal I₀ :=
        isSquarefreeMonomialIdeal_comap_rename Subtype.val_injective hI
      have hI₀_top : I₀ ≠ ⊤ := fun htop ↦ hI_top ((Ideal.eq_top_iff_one I).mpr (by
        have h1 : (1 : MvPolynomial ↥(A p₀) K) ∈ I₀ := htop ▸ Submodule.mem_top
        rw [Ideal.mem_comap, map_one] at h1
        exact h1))
      have h1_I₀ : 1 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥(A p₀))
          (I₀ : Submodule (MvPolynomial ↥(A p₀) K) (MvPolynomial ↥(A p₀) K))) :=
        one_le_stanleyDepth_ideal_of_isSquarefree hI₀_sq hI₀_top
      let C : Finset σ := (Set.toFinite (A p₀)ᶜ).toFinset
      have hC_card : C.card = Nat.card ↥(A p₀)ᶜ := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_eq_toFinset_card (A p₀)ᶜ (Set.toFinite _)]
      have hex_C : ∀ x : ↥C, ∃ i : Fin m, x.1 ∈ A i := fun x ↦
        Set.mem_iUnion.mp (huniv_A ▸ Set.mem_univ x.1)
      choose idx hidx using hex_C
      let U : Finset (Fin m) := insert p₀ (C.attach.image idx)
      have hU_cov : (⋃ i ∈ U, A i) = ⋃ i : Fin m, A i := by
        rw [huniv_A]
        refine Set.eq_univ_of_forall fun x ↦ ?_
        by_cases hx : x ∈ A p₀
        · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hx
        · have hxC : x ∈ C := (Set.Finite.mem_toFinset _).mpr hx
          exact Set.mem_biUnion
            (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem idx (Finset.mem_attach C ⟨x, hxC⟩)))
            (hidx ⟨x, hxC⟩)
      have hU_le : U.card ≤ 1 + C.card := by
        calc U.card ≤ 1 + (C.attach.image idx).card := by
              simpa [add_comm] using Finset.card_insert_le p₀ (C.attach.image idx)
          _ ≤ 1 + C.attach.card := Nat.add_le_add_left Finset.card_image_le 1
          _ = 1 + C.card := by simp
      have hcov_le : minPrimeCoverNum I ≤ 1 + Nat.card ↥(A p₀)ᶜ := by
        rw [hcov_I]
        have hU_mem : U.card ∈ {t : ℕ | 1 ≤ t ∧ ∃ T : Finset (Fin m), T.card = t ∧
            (⋃ i ∈ T, A i) = ⋃ i : Fin m, A i} :=
          ⟨Finset.one_le_card.mpr ⟨p₀, Finset.mem_insert_self _ _⟩, U, rfl, hU_cov⟩
        exact (Nat.sInf_le hU_mem).trans (by omega)
      have hsz_le : monomialSize I ≤ Nat.card ↥(A p₀)ᶜ := by
        rw [monomialSize_def, hcompl_zero, add_zero]
        omega
      have hle_cast : (monomialSize I : ℕ∞) ≤ (Nat.card ↥(A p₀)ᶜ : ℕ∞) :=
        Nat.cast_le.mpr hsz_le
      exact add_le_add h1_I₀ hle_cast
    · -- Step 4: Check nonempty `τ` branches using `1 ≤ sdepth Jτ` and induction on `Lτ`
      intro τ hp₀ hτ_ne Vτ Jτ Lτ _ _
      have hJ_sq : IsSquarefreeMonomialIdeal Jτ :=
        isSquarefreeMonomialIdeal_iInf fun _ ↦ isSquarefreeMonomialIdeal_iInf fun _ ↦
          isSquarefreeMonomialIdeal_coordVarIdeal K _
      have hJ_top : Jτ ≠ ⊤ := fun htop ↦ by
        have hle : Jτ ≤ coordVarIdeal K (Set.univ : Set ↥Vτ) :=
          (iInf₂_le p₀ hp₀).trans (coordVarIdeal_mono K (Set.subset_univ _))
        rw [htop, top_le_iff] at hle
        exact (isMaximal_coordVarIdeal_univ K ↥Vτ).ne_top hle
      have h1_Jτ : 1 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥Vτ)
          (Jτ : Submodule (MvPolynomial ↥Vτ K) (MvPolynomial ↥Vτ K))) :=
        one_le_stanleyDepth_ideal_of_isSquarefree hJ_sq hJ_top
      have hL_sq : IsSquarefreeMonomialIdeal Lτ :=
        isSquarefreeMonomialIdeal_iInf fun _ ↦ isSquarefreeMonomialIdeal_iInf fun _ ↦
          isSquarefreeMonomialIdeal_coordVarIdeal K _
      obtain ⟨j₀, hj₀⟩ := hτ_ne
      have hL_top : Lτ ≠ ⊤ := fun htop ↦ by
        have hle : Lτ ≤ coordVarIdeal K (Set.univ : Set ↥(A p₀)ᶜ) :=
          (iInf₂_le j₀ hj₀).trans (coordVarIdeal_mono K (Set.subset_univ _))
        rw [htop, top_le_iff] at hle
        exact (isMaximal_coordVarIdeal_univ K ↥(A p₀)ᶜ).ne_top hle
      have hL_min_sub : Lτ.minimalPrimes ⊆
          (fun j : Fin m ↦ coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}) '' (τ : Set (Fin m)) := by
        intro Q hQ
        have hle : (⨅ j ∈ τ, coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}) ≤ Q := hQ.1.2
        have hex_j : ∃ j ∈ τ, coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j} ≤ Q := by
          by_contra! hnot
          have hex_f : ∀ x : ↥τ, ∃ f : MvPolynomial ↥(A p₀)ᶜ K,
              f ∈ coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A x.1} ∧ f ∉ Q := fun x ↦
            Set.not_subset.mp (hnot x.1 x.2)
          choose f hf_mem hfQ using hex_f
          have hprod : (∏ x ∈ τ.attach, f x) ∈
              ⨅ j ∈ τ, coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j} := by
            rw [Ideal.mem_iInf]; intro j; rw [Ideal.mem_iInf]; intro hj
            obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem f (Finset.mem_attach τ ⟨j, hj⟩)
            exact hq ▸ Ideal.mul_mem_right q _ (hf_mem ⟨j, hj⟩)
          obtain ⟨x, _, hxQ⟩ := hQ.1.1.prod_mem_iff.mp (hle hprod)
          exact hfQ x hxQ
        obtain ⟨j, hjτ, hjQ⟩ := hex_j
        refine ⟨j, hjτ, le_antisymm hjQ ?_⟩
        exact hQ.2 ⟨isPrime_coordVarIdeal K _, biInf_le _ hjτ⟩ hjQ
      have hcard_L_lt : Nat.card Lτ.minimalPrimes < Nat.card I.minimalPrimes := by
        have hle1 : Nat.card Lτ.minimalPrimes ≤
            Nat.card ((fun j : Fin m ↦
              coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}) '' (τ : Set (Fin m))) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard hL_min_sub ((Finset.finite_toSet τ).image _)
        have hle2 : Nat.card ((fun j : Fin m ↦
              coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}) '' (τ : Set (Fin m))) ≤
            τ.card := by
          rw [Nat.card_coe_set_eq]
          calc ((fun j : Fin m ↦
                  coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}) '' (τ : Set (Fin m))).ncard
              ≤ (τ : Set (Fin m)).ncard := Set.ncard_image_le (Finset.finite_toSet τ)
            _ = τ.card := Set.ncard_coe_finset τ
        have htau_lt : τ.card < m := by
          have hsub : τ ⊆ Finset.univ.erase p₀ :=
            fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hp₀ (heq ▸ hj), Finset.mem_univ j⟩
          have hle_er := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]
            at hle_er
          omega
        omega
      have hih_L := ih (Nat.card Lτ.minimalPrimes) hcard_L_lt hL_sq hL_top le_rfl
      -- Step 5: Lift a minimal-prime cover of `minPrimeVarUnion Lτ` to bound `monomialSize I`
      have hL_min_fin : Lτ.minimalPrimes.Finite := finite_minimalPrimes_of_isSquarefree hL_sq
      have hL_min_ne : Lτ.minimalPrimes.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr (mt (Ideal.minimalPrimes_eq_empty_iff Lτ).mp hL_top)
      let P_all := hL_min_fin.toFinset
      have hP_all_coe : (↑P_all : Set _) = Lτ.minimalPrimes := Set.Finite.coe_toFinset hL_min_fin
      have hS_ne : {t : ℕ | 1 ≤ t ∧ ∃ Ps : Finset (Ideal (MvPolynomial ↥(A p₀)ᶜ K)),
          (↑Ps : Set _) ⊆ Lτ.minimalPrimes ∧ Ps.card = t ∧
          ⨆ P ∈ Ps, P = sSup Lτ.minimalPrimes}.Nonempty :=
        ⟨P_all.card, Finset.one_le_card.mpr ((Set.Finite.toFinset_nonempty hL_min_fin).mpr
          hL_min_ne), P_all, hP_all_coe.subset, rfl, by rw [sSup_eq_iSup]; simp [P_all]⟩
      obtain ⟨h1_covL, Ps, hPs_sub, hPs_card, hPs_sup⟩ := Nat.sInf_mem hS_ne
      rw [← minPrimeCoverNum_def Lτ] at h1_covL hPs_card
      have hex_j : ∀ Q : ↥Ps, ∃ j ∈ τ,
          Q.1 = coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j} := fun Q ↦ by
        obtain ⟨j, hjτ, hjQ⟩ := hL_min_sub (hPs_sub Q.2)
        exact ⟨j, hjτ, hjQ.symm⟩
      choose jOf _ hjOf_eq using hex_j
      have hPs_union : minPrimeVarUnion Lτ =
          ⋃ Q : ↥Ps, {u : ↥(A p₀)ᶜ | u.1 ∈ A (jOf Q)} := by
        have hsup_eq : (⨆ Q ∈ Ps, Q) =
            coordVarIdeal K (⋃ Q : ↥Ps, {u : ↥(A p₀)ᶜ | u.1 ∈ A (jOf Q)}) := by
          rw [coordVarIdeal_iUnion]
          refine le_antisymm (iSup₂_le fun Q hQ ↦ ?_) (iSup_le fun Q ↦ ?_)
          · have hQ_eq : Q = coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A (jOf ⟨Q, hQ⟩)} :=
              hjOf_eq ⟨Q, hQ⟩
            rw [hQ_eq]
            exact le_iSup_of_le ⟨Q, hQ⟩ le_rfl
          · exact le_iSup₂_of_le Q.1 Q.2 (hjOf_eq Q ▸ le_rfl)
        rw [hPs_sup, sSup_minimalPrimes_eq_coordVarIdeal_minPrimeVarUnion hL_sq] at hsup_eq
        exact (coordVarIdeal_inj K).mp hsup_eq
      let D : Finset ↥(A p₀)ᶜ := (Set.toFinite (minPrimeVarUnion Lτ)ᶜ).toFinset
      have hD_card : D.card = Nat.card ↥(minPrimeVarUnion Lτ)ᶜ := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      have hex_D : ∀ u : ↥D, ∃ i : Fin m, u.1.1 ∈ A i := fun u ↦
        Set.mem_iUnion.mp (huniv_A ▸ Set.mem_univ u.1.1)
      choose idxD hidxD using hex_D
      let U : Finset (Fin m) := insert p₀ (Ps.attach.image jOf ∪ D.attach.image idxD)
      have hU_cov : (⋃ i ∈ U, A i) = ⋃ i : Fin m, A i := by
        rw [huniv_A]
        refine Set.eq_univ_of_forall fun x ↦ ?_
        by_cases hx0 : x ∈ A p₀
        · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hx0
        · let u : ↥(A p₀)ᶜ := ⟨x, hx0⟩
          by_cases hu : u ∈ minPrimeVarUnion Lτ
          · rw [hPs_union] at hu
            obtain ⟨Q, hQu⟩ := Set.mem_iUnion.mp hu
            exact Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image_of_mem jOf (Finset.mem_attach Ps Q)))) hQu
          · have huD : u ∈ D := (Set.Finite.mem_toFinset _).mpr hu
            exact Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image_of_mem idxD (Finset.mem_attach D ⟨u, huD⟩)))) (hidxD ⟨u, huD⟩)
      have hU_le : U.card ≤ 1 + minPrimeCoverNum Lτ + Nat.card ↥(minPrimeVarUnion Lτ)ᶜ := by
        have h1 : U.card ≤ 1 + (Ps.attach.image jOf ∪ D.attach.image idxD).card :=
          (Finset.card_insert_le p₀ (Ps.attach.image jOf ∪ D.attach.image idxD)).trans
            (Nat.add_comm _ 1).le
        have h2 : (Ps.attach.image jOf ∪ D.attach.image idxD).card ≤
            (Ps.attach.image jOf).card + (D.attach.image idxD).card := Finset.card_union_le _ _
        have h3 : (Ps.attach.image jOf).card ≤ Ps.card := by
          simpa using (Finset.card_image_le (f := jOf) (s := Ps.attach))
        have h4 : (D.attach.image idxD).card ≤ D.card := by
          simpa using (Finset.card_image_le (f := idxD) (s := D.attach))
        omega
      have hcov_I_le : minPrimeCoverNum I ≤
          1 + minPrimeCoverNum Lτ + Nat.card ↥(minPrimeVarUnion Lτ)ᶜ := by
        rw [hcov_I]
        have hU_mem : U.card ∈ {t : ℕ | 1 ≤ t ∧ ∃ T : Finset (Fin m), T.card = t ∧
            (⋃ i ∈ T, A i) = ⋃ i : Fin m, A i} :=
          ⟨Finset.one_le_card.mpr ⟨p₀, Finset.mem_insert_self _ _⟩, U, rfl, hU_cov⟩
        exact (Nat.sInf_le hU_mem).trans hU_le
      have hsz_le : monomialSize I ≤ monomialSize Lτ + 1 := by
        rw [monomialSize_def, monomialSize_def, hcompl_zero, add_zero]
        omega
      have hle_enat : 1 + (monomialSize I : ℕ∞) ≤ 1 + (1 + (monomialSize Lτ : ℕ∞)) := by
        exact_mod_cast (by omega : 1 + monomialSize I ≤ 1 + (1 + monomialSize Lτ))
      exact hle_enat.trans (add_le_add h1_Jτ hih_L)

private lemma one_add_monomialSize_le_stanleyDepth_ideal_aux (K : Type u) [Field K] :
    ∀ (s : ℕ) {σ : Type v} [Finite σ] {I : Ideal (MvPolynomial σ K)},
      IsSquarefreeMonomialIdeal I → I ≠ ⊤ →
      Nat.card I.minimalPrimes ≤ s →
      1 + (monomialSize I : ℕ∞) ≤
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  intro s
  induction s using Nat.strong_induction_on with | ind s ih =>
  intro σ _ I hI hI_top hs_le
  let T := minPrimeVarUnion I
  let I_T := Ideal.comap (rename (Subtype.val : ↥T → σ)).toRingHom I
  have hI_eq : I = Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I_T :=
    eq_map_rename_comap_minPrimeVarUnion hI
  have hI_T : IsSquarefreeMonomialIdeal I_T :=
    isSquarefreeMonomialIdeal_comap_rename Subtype.val_injective hI
  have hI_T_top : I_T ≠ ⊤ := fun htop ↦ by
    apply hI_top
    rw [hI_eq, htop, Ideal.map_top]
  have hcard_T : Nat.card I_T.minimalPrimes ≤ s := by
    rwa [natCard_minimalPrimes_comap_minPrimeVarUnion hI]
  have hT_univ : minPrimeVarUnion I_T = Set.univ := minPrimeVarUnion_comap_minPrimeVarUnion hI
  have hih_T : ∀ s' < Nat.card I_T.minimalPrimes, ∀ {σ' : Type v} [Finite σ']
      {I' : Ideal (MvPolynomial σ' K)},
      IsSquarefreeMonomialIdeal I' → I' ≠ ⊤ →
      Nat.card I'.minimalPrimes ≤ s' →
      1 + (monomialSize I' : ℕ∞) ≤
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ')
          (I' : Submodule (MvPolynomial σ' K) (MvPolynomial σ' K))) :=
    fun s' hs' ↦ ih s' (lt_of_lt_of_le hs' hcard_T)
  have hbound_T := one_add_monomialSize_le_stanleyDepth_ideal_of_minPrimeVarUnion_univ
    hI_T hI_T_top hT_univ hih_T
  have hsz_eq := monomialSize_eq_monomialSize_comap_add_card hI hI_top
  have hsdepth_eq := stanleyDepth_ideal_map_rename_subtype T hI_T.isMonomialIdeal
  rw [← hI_eq] at hsdepth_eq
  rw [hsdepth_eq, hsz_eq]
  push_cast
  rw [← add_assoc]
  change 1 + (monomialSize I_T : ℕ∞) + (Nat.card ↥Tᶜ : ℕ∞) ≤ _
  exact add_le_add hbound_T le_rfl

/-- **Herzog–Vlădoiu–Popescu Lower Bound**: for every proper squarefree monomial ideal `I`
over a field `K` on finitely many variables `σ`, `1 + monomialSize I ≤ stanleyDepth I`. -/
theorem one_add_monomialSize_le_stanleyDepth_ideal {K : Type u} {σ : Type v}
    [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) :
    1 + (monomialSize I : ℕ∞) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :=
  one_add_monomialSize_le_stanleyDepth_ideal_aux K (Nat.card I.minimalPrimes)
    hI hI_top le_rfl

end HerzogVladoiuPopescu

/-! ### 3. Popescu's bigsize ≤ 1 criteria and graded-depth bound -/

section BigsizeLeOne

private lemma card_compl_pos_of_not_subset {σ : Type*} [Finite σ] {A B : Set σ}
    (hnot : ¬ B ⊆ A) : 0 < Nat.card ↥Aᶜ := by
  obtain ⟨x, _, hx⟩ := Set.not_subset.mp hnot
  have : Nonempty ↥Aᶜ := ⟨⟨x, hx⟩⟩
  exact Nat.card_pos

private lemma mvPolyGradedDepth_quotient_eq_one_of_pairwise_sup_univ_aux (K : Type u) [Field K] :
    ∀ (n : ℕ) {σ : Type v} [Finite σ] {A : Fin (n + 2) → Set σ},
      (∀ i j : Fin (n + 2), i ≠ j → ¬ A i ⊆ A j) →
      (∀ i j : Fin (n + 2), i ≠ j → A i ∪ A j = Set.univ) →
      mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ ⨅ i : Fin (n + 2), coordVarIdeal K (A i)) = 1
  | 0, σ, _, A, hirr, hpair => by
    have hI_eq : (⨅ i : Fin 2, coordVarIdeal K (A i)) =
        coordVarIdeal K (A 0) ⊓ coordVarIdeal K (A 1) := by
      ext f; simp [Fin.forall_fin_two]
    let P₀ := coordVarIdeal K (A 0)
    let P₁ := coordVarIdeal K (A 1)
    have hsup : P₀ ⊔ P₁ = coordVarIdeal K (Set.univ : Set σ) := by
      change coordVarIdeal K (A 0) ⊔ coordVarIdeal K (A 1) = _
      rw [← coordVarIdeal_union, hpair 0 1 (by decide)]
    have h01 : 0 < (Nat.card ↥(A 0)ᶜ : ℕ∞) :=
      Nat.cast_pos.mpr (card_compl_pos_of_not_subset (hirr 1 0 (by decide)))
    have h10 : 0 < (Nat.card ↥(A 1)ᶜ : ℕ∞) :=
      Nat.cast_pos.mpr (card_compl_pos_of_not_subset (hirr 0 1 (by decide)))
    have hlt : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (P₀ ⊔ P₁)) <
        mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ P₀) ⊓
          mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ P₁) := by
      rw [hsup, mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero,
        mvPolyGradedDepth_quotient_coordVarIdeal, mvPolyGradedDepth_quotient_coordVarIdeal]
      exact lt_min h01 h10
    rw [hI_eq, mvPolyGradedDepth_quotient_inf_eq_succ_of_lt P₀ P₁ hlt, hsup,
      mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero, zero_add]
  | k + 1, σ, _, A, hirr, hpair => by
    let m := k + 2
    let A' : Fin m → Set σ := fun i ↦ A i.castSucc
    let I₁ : Ideal (MvPolynomial σ K) := ⨅ i : Fin m, coordVarIdeal K (A' i)
    let P : Ideal (MvPolynomial σ K) := coordVarIdeal K (A (Fin.last m))
    have hI_eq : (⨅ i : Fin (m + 1), coordVarIdeal K (A i)) = I₁ ⊓ P := by
      ext f
      simp only [Ideal.mem_iInf, Ideal.mem_inf, I₁, P, A', Fin.forall_fin_succ', and_comm]
    have hirr' : ∀ i j : Fin m, i ≠ j → ¬ A' i ⊆ A' j := fun i j hij ↦
      hirr i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_inj.mp h))
    have hpair' : ∀ i j : Fin m, i ≠ j → A' i ∪ A' j = Set.univ := fun i j hij ↦
      hpair i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_inj.mp h))
    have hdepth_I₁ : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I₁) = 1 :=
      mvPolyGradedDepth_quotient_eq_one_of_pairwise_sup_univ_aux K k hirr' hpair'
    have hsup : I₁ ⊔ P = coordVarIdeal K (Set.univ : Set σ) := by
      change (⨅ i : Fin m, coordVarIdeal K (A' i)) ⊔ coordVarIdeal K (A (Fin.last m)) = _
      rw [iInf_sup_eq_of_isMonomialIdeal (fun i ↦ isMonomialIdeal_coordVarIdeal K (A' i))
        (isMonomialIdeal_coordVarIdeal K _)]
      have hconst : ∀ i : Fin m,
          coordVarIdeal K (A' i) ⊔ coordVarIdeal K (A (Fin.last m)) =
            coordVarIdeal K (Set.univ : Set σ) := fun i ↦ by
        rw [← coordVarIdeal_union, hpair i.castSucc (Fin.last m) (Fin.castSucc_ne_last i)]
      simp_rw [hconst]
      exact iInf_const
    have hpos_P : (1 : ℕ∞) ≤ mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ P) := by
      rw [mvPolyGradedDepth_quotient_coordVarIdeal]
      exact_mod_cast card_compl_pos_of_not_subset
        (hirr ⟨0, by omega⟩ (Fin.last m) (Fin.castSucc_ne_last ⟨0, by omega⟩))
    have hlt : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (I₁ ⊔ P)) <
        mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I₁) ⊓
          mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ P) := by
      rw [hsup, mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero, hdepth_I₁]
      exact lt_min zero_lt_one (lt_of_lt_of_le zero_lt_one hpos_P)
    rw [hI_eq, mvPolyGradedDepth_quotient_inf_eq_succ_of_lt I₁ P hlt, hsup,
      mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero, zero_add]

/-- **Popescu's Pairwise-Cover Depth-One Criterion**: for an irredundant intersection
`I = ⨅ i : Fin s, coordVarIdeal K (A i)` with `2 ≤ s` such that `A i ∪ A j = Set.univ` for all
`i ≠ j`, the quotient `MvPolynomial σ K ⧸ I` has graded depth `1`. -/
theorem mvPolyGradedDepth_quotient_eq_one_of_pairwise_sup_univ {K : Type u} {σ : Type v}
    [Field K] [Finite σ] {s : ℕ} (hs : 2 ≤ s) {A : Fin s → Set σ}
    (hirr : ∀ i j : Fin s, i ≠ j → ¬ A i ⊆ A j)
    (hpair : ∀ i j : Fin s, i ≠ j → A i ∪ A j = Set.univ) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ ⨅ i : Fin s, coordVarIdeal K (A i)) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact mvPolyGradedDepth_quotient_eq_one_of_pairwise_sup_univ_aux K k hirr hpair

/-- Every proper squarefree monomial ideal `I` with `monomialBigsize I = 1` satisfies
`mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) = 1`. -/
theorem mvPolyGradedDepth_quotient_eq_one_of_monomialBigsize_eq_one {K : Type u} {σ : Type v}
    [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hI_top : I ≠ ⊤) (hbig : monomialBigsize I = 1) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) = 1 := by
  classical
  obtain ⟨s, A, hs, _, hirr, hI_eq, _⟩ := exists_irredundant_iInf_coordVarIdeal hI hI_top
  obtain ⟨hunion, _, hall⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := K) hirr
  rw [← hI_eq] at hunion hall
  have h1_all : 1 ≤ minPrimeAllCoverNum I :=
    (one_le_minPrimeCoverNum_and_le_allCoverNum hI_top).1.trans
      (one_le_minPrimeCoverNum_and_le_allCoverNum hI_top).2
  rw [monomialBigsize_def] at hbig
  by_cases hc0 : Nat.card ↥(minPrimeVarUnion I)ᶜ = 0
  · -- Case 1: `minPrimeVarUnion I = Set.univ` and `minPrimeAllCoverNum I = 2`
    have hall2 : minPrimeAllCoverNum I = 2 := by omega
    have hT_univ : minPrimeVarUnion I = Set.univ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (mt Set.compl_empty_iff.mp hne)
      have : Nonempty ↥(minPrimeVarUnion I)ᶜ := ⟨⟨x, hx⟩⟩
      have hpos : 0 < Nat.card ↥(minPrimeVarUnion I)ᶜ := Nat.card_pos
      omega
    have huniv_A : (⋃ i : Fin s, A i) = Set.univ := hunion.symm.trans hT_univ
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs1 : s = 1 := by omega
      subst hs1
      have hmem1 : 1 ∈ {e : ℕ | 1 ≤ e ∧ ∀ T : Finset (Fin 1), T.card = e →
          (⋃ i ∈ T, A i) = ⋃ i, A i} := ⟨le_rfl, fun T hT ↦ by
        rw [Finset.eq_univ_of_card T (by simpa using hT)]
        ext x; simp⟩
      have hall_le1 : minPrimeAllCoverNum I ≤ 1 := by rw [hall]; exact Nat.sInf_le hmem1
      omega
    have hmem2 := Nat.sInf_mem (finite_family_allCover_nonempty hs A)
    rw [← hall, hall2] at hmem2
    have hpair : ∀ i j : Fin s, i ≠ j → A i ∪ A j = Set.univ := fun i j hij ↦ by
      have hcov := hmem2.2 {i, j} (Finset.card_pair hij)
      simpa [Set.biUnion_pair, huniv_A] using hcov
    rw [hI_eq]
    exact mvPolyGradedDepth_quotient_eq_one_of_pairwise_sup_univ hs2 hirr hpair
  · -- Case 2: one variable outside `minPrimeVarUnion I` and `minPrimeAllCoverNum I = 1`
    have hc1 : Nat.card ↥(minPrimeVarUnion I)ᶜ = 1 := by omega
    have hall1 : minPrimeAllCoverNum I = 1 := by omega
    have hmem1 := Nat.sInf_mem (finite_family_allCover_nonempty hs A)
    rw [← hall, hall1] at hmem1
    have hs1 : s = 1 := by
      by_contra hne
      have hs2 : 2 ≤ s := by omega
      let i₀ : Fin s := ⟨0, by omega⟩
      let i₁ : Fin s := ⟨1, by omega⟩
      have hcov := hmem1.2 {i₀} (by simp)
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at hcov
      exact hirr i₁ i₀ (by simp [i₀, i₁]) (hcov ▸ Set.subset_iUnion A i₁)
    subst hs1
    have hI_p : I = coordVarIdeal K (A 0) := by
      rw [hI_eq, ciInf_unique, Fin.default_eq_zero]
    have hT_eq : minPrimeVarUnion I = A 0 := by rw [hunion]; ext x; simp
    rw [hI_p, mvPolyGradedDepth_quotient_coordVarIdeal, ← hT_eq, hc1, Nat.cast_one]

private lemma monomialBigsize_coordVarIdeal_univ (K : Type u) (σ : Type v) [Field K] [Finite σ] :
    monomialBigsize (coordVarIdeal K (Set.univ : Set σ)) = 0 := by
  rw [monomialBigsize_def]
  have hm_max := isMaximal_coordVarIdeal_univ K σ
  have hmin_sing : (coordVarIdeal K (Set.univ : Set σ)).minimalPrimes =
      {coordVarIdeal K (Set.univ : Set σ)} := by
    ext Q
    refine ⟨fun hQ ↦ le_antisymm (hQ.2 ⟨hm_max.isPrime, le_rfl⟩ hQ.1.2) hQ.1.2, ?_⟩
    rintro rfl
    exact ⟨⟨hm_max.isPrime, le_rfl⟩, fun _ hR _ ↦ hR.2⟩
  have hunion : minPrimeVarUnion (coordVarIdeal K (Set.univ : Set σ)) = Set.univ := by
    ext v
    rw [mem_minPrimeVarUnion_iff, hmin_sing]
    exact iff_of_true ⟨coordVarIdeal K (Set.univ : Set σ), rfl,
      (X_mem_coordVarIdeal_iff K).mpr trivial⟩ trivial
  have hall1 : minPrimeAllCoverNum (coordVarIdeal K (Set.univ : Set σ)) = 1 := by
    have h1_mem : 1 ∈ {e : ℕ | 1 ≤ e ∧
        ∀ Ps : Finset (Ideal (MvPolynomial σ K)),
          (↑Ps : Set _) ⊆ (coordVarIdeal K (Set.univ : Set σ)).minimalPrimes →
          Ps.card = e →
          ⨆ P ∈ Ps, P = sSup (coordVarIdeal K (Set.univ : Set σ)).minimalPrimes} := by
      refine ⟨le_rfl, fun Ps hPs hcard ↦ ?_⟩
      obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hcard
      have hP_eq : P = coordVarIdeal K (Set.univ : Set σ) :=
        Set.mem_singleton_iff.mp (hmin_sing ▸ hPs (Finset.mem_singleton_self P))
      rw [hP_eq, hmin_sing, sSup_singleton, Finset.iSup_singleton]
    exact le_antisymm
      (by rw [minPrimeAllCoverNum_def]; exact Nat.sInf_le h1_mem)
      ((one_le_minPrimeCoverNum_and_le_allCoverNum hm_max.ne_top).1.trans
        (one_le_minPrimeCoverNum_and_le_allCoverNum hm_max.ne_top).2)
  rw [hunion, Set.compl_univ, Nat.card_coe_set_eq, Set.ncard_empty, hall1]

/-- **Popescu's Bigsize-One Stanley Depth Theorem**: every proper nonzero squarefree monomial
ideal `I` with `monomialBigsize I ≤ 1` satisfies `mvPolyGradedDepth K σ I ≤ stanleyDepth I`. -/
theorem mvPolyGradedDepth_ideal_le_stanleyDepth_of_monomialBigsize_le_one
    {K : Type u} {σ : Type v} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤)
    (hbig : monomialBigsize I ≤ 1) :
    mvPolyGradedDepth K σ I ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  have hle_size := one_add_monomialSize_le_stanleyDepth_ideal hI hI_top
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbig with hbig0 | hbig1
  · have hsz0 : monomialSize I = 0 :=
      Nat.eq_zero_of_le_zero ((monomialSize_le_monomialBigsize hI_top).trans_eq hbig0)
    have hI_univ := (monomialSize_eq_zero_iff hI hI_top).mp hsz0
    conv_lhs =>
      rw [hI.isMonomialIdeal.mvPolyGradedDepth_eq_quotient_add_one hI_bot hI_top, hI_univ,
        mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero, zero_add]
    exact one_le_stanleyDepth_ideal_of_isSquarefree hI hI_top
  · have hdepth_quot :=
      mvPolyGradedDepth_quotient_eq_one_of_monomialBigsize_eq_one hI hI_top hbig1
    have hI_ne_univ : I ≠ coordVarIdeal K (Set.univ : Set σ) := fun h_eq ↦ by
      have h0 : monomialBigsize I = 0 := h_eq ▸ monomialBigsize_coordVarIdeal_univ K σ
      omega
    have hsz1 : 1 ≤ monomialSize I := (one_le_monomialSize_iff hI hI_top).mpr hI_ne_univ
    rw [hI.isMonomialIdeal.mvPolyGradedDepth_eq_quotient_add_one hI_bot hI_top, hdepth_quot]
    have h2 : (2 : ℕ∞) ≤ 1 + (monomialSize I : ℕ∞) := by
      exact_mod_cast (by omega : 2 ≤ 1 + monomialSize I)
    exact (le_of_eq (by norm_num)).trans (h2.trans hle_size)

end BigsizeLeOne

/-! ### 4. Two-prime ideals and variable-extension invariance -/

section TwoPrimeAndExtension

/-- Graded depth of the quotient by an irredundant intersection of two coordinate prime ideals
`coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂` equals `1 + Nat.card ↥(A₁ ∪ A₂)ᶜ`. -/
theorem mvPolyGradedDepth_quotient_inf_coordVarIdeal {K : Type u} {σ : Type v}
    [Field K] [Finite σ] {A₁ A₂ : Set σ} (h₁₂ : ¬ A₁ ⊆ A₂) (h₂₁ : ¬ A₂ ⊆ A₁) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂)) =
      1 + (Nat.card ↥(A₁ ∪ A₂)ᶜ : ℕ∞) := by
  let P₁ := coordVarIdeal K A₁
  let P₂ := coordVarIdeal K A₂
  have hsup : P₁ ⊔ P₂ = coordVarIdeal K (A₁ ∪ A₂) := (coordVarIdeal_union K A₁ A₂).symm
  have hlt₁ : Nat.card ↥(A₁ ∪ A₂)ᶜ < Nat.card ↥A₁ᶜ := by
    obtain ⟨x, hx₂, hx₁⟩ := Set.not_subset.mp h₂₁
    have hss : (A₁ ∪ A₂)ᶜ ⊂ A₁ᶜ :=
      ⟨Set.compl_subset_compl.mpr Set.subset_union_left, fun h ↦ h hx₁ (Or.inr hx₂)⟩
    have hnc := Set.ncard_lt_ncard hss (Set.toFinite _)
    rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hnc
  have hlt₂ : Nat.card ↥(A₁ ∪ A₂)ᶜ < Nat.card ↥A₂ᶜ := by
    obtain ⟨y, hy₁, hy₂⟩ := Set.not_subset.mp h₁₂
    have hss : (A₁ ∪ A₂)ᶜ ⊂ A₂ᶜ :=
      ⟨Set.compl_subset_compl.mpr Set.subset_union_right, fun h ↦ h hy₂ (Or.inl hy₁)⟩
    have hnc := Set.ncard_lt_ncard hss (Set.toFinite _)
    rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hnc
  have hlt : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (P₁ ⊔ P₂)) <
      mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ P₁) ⊓
        mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ P₂) := by
    rw [hsup, mvPolyGradedDepth_quotient_coordVarIdeal, mvPolyGradedDepth_quotient_coordVarIdeal,
      mvPolyGradedDepth_quotient_coordVarIdeal]
    exact lt_min (Nat.cast_lt.mpr hlt₁) (Nat.cast_lt.mpr hlt₂)
  rw [mvPolyGradedDepth_quotient_inf_eq_succ_of_lt P₁ P₂ hlt, hsup,
    mvPolyGradedDepth_quotient_coordVarIdeal, add_comm]

/-- Graded depth of an irredundant intersection of two coordinate prime ideals
`coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂` equals `2 + Nat.card ↥(A₁ ∪ A₂)ᶜ`. -/
theorem mvPolyGradedDepth_ideal_inf_coordVarIdeal {K : Type u} {σ : Type v}
    [Field K] [Finite σ] {A₁ A₂ : Set σ} (h₁₂ : ¬ A₁ ⊆ A₂) (h₂₁ : ¬ A₂ ⊆ A₁) :
    mvPolyGradedDepth K σ
        (coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂ : Ideal (MvPolynomial σ K)) =
      2 + (Nat.card ↥(A₁ ∪ A₂)ᶜ : ℕ∞) := by
  let I := coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂
  have hI_sq : IsSquarefreeMonomialIdeal I :=
    (isSquarefreeMonomialIdeal_coordVarIdeal K A₁).inf
      (isSquarefreeMonomialIdeal_coordVarIdeal K A₂)
  obtain ⟨x₁, hx₁, _⟩ := Set.not_subset.mp h₁₂
  obtain ⟨x₂, hx₂, _⟩ := Set.not_subset.mp h₂₁
  have hI_bot : I ≠ ⊥ := fun h0 ↦ by
    have hmem : (X x₁ * X x₂ : MvPolynomial σ K) ∈ I :=
      ⟨Ideal.mul_mem_right _ _ ((X_mem_coordVarIdeal_iff K).mpr hx₁),
        Ideal.mul_mem_left _ _ ((X_mem_coordVarIdeal_iff K).mpr hx₂)⟩
    rw [h0, Ideal.mem_bot] at hmem
    exact mul_ne_zero (X_ne_zero x₁) (X_ne_zero x₂) hmem
  have hI_top : I ≠ ⊤ := fun htop ↦ by
    have hle : I ≤ coordVarIdeal K (Set.univ : Set σ) :=
      inf_le_left.trans (coordVarIdeal_mono K (Set.subset_univ _))
    rw [htop, top_le_iff] at hle
    exact (isMaximal_coordVarIdeal_univ K σ).ne_top hle
  change mvPolyGradedDepth K σ I = _
  rw [hI_sq.isMonomialIdeal.mvPolyGradedDepth_eq_quotient_add_one hI_bot hI_top,
    mvPolyGradedDepth_quotient_inf_coordVarIdeal h₁₂ h₂₁]
  ac_rfl

private lemma mvPolyGradedDepth_coordVarIdeal_le_stanleyDepth {K : Type u} {σ : Type v} [Field K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI_sq : IsSquarefreeMonomialIdeal I)
    (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤) {A : Set σ} (hI_eq : I = coordVarIdeal K A) :
    mvPolyGradedDepth K σ I ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  have hA : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hI_bot (by rw [hI_eq, hemp, coordVarIdeal_empty])
  have hdepth : mvPolyGradedDepth K σ I = 1 + (Nat.card ↥Aᶜ : ℕ∞) := by
    rw [hI_eq, mvPolyGradedDepth_coordVarIdeal hA]
  have hsz : monomialSize I = Nat.card ↥Aᶜ := by
    have hirr : ∀ i j : Fin 1, i ≠ j → ¬ ![A] i ⊆ ![A] j := fun i j hij ↦
      absurd (Subsingleton.elim i j) hij
    obtain ⟨hunion, hcov, _⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := K) hirr
    have hiInf : (⨅ i : Fin 1, coordVarIdeal K (![A] i)) = I := by
      rw [ciInf_unique, Fin.default_eq_zero, hI_eq]; rfl
    rw [hiInf] at hunion hcov
    have hcov1 : minPrimeCoverNum I = 1 := by
      rw [hcov]
      have hS_ne : {t : ℕ | 1 ≤ t ∧ ∃ T : Finset (Fin 1), T.card = t ∧
          (⋃ i ∈ T, ![A] i) = ⋃ i, ![A] i}.Nonempty :=
        ⟨1, le_rfl, {0}, by simp, by ext x; simp⟩
      exact le_antisymm (Nat.sInf_le ⟨le_rfl, {0}, by simp, by ext x; simp⟩)
        (Nat.sInf_mem hS_ne).1
    rw [monomialSize_def, hunion, hcov1]
    have huniv1 : (⋃ i : Fin 1, ![A] i) = A := by ext x; simp
    rw [huniv1]; omega
  rw [hdepth, ← hsz]
  exact one_add_monomialSize_le_stanleyDepth_ideal hI_sq hI_top

/-- Every intersection of two coordinate prime ideals satisfies
`mvPolyGradedDepth K σ (coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂) ≤ stanleyDepth (...)`. -/
theorem mvPolyGradedDepth_ideal_inf_coordVarIdeal_le_stanleyDepth
    {K : Type u} {σ : Type v} [Field K] [Finite σ] (A₁ A₂ : Set σ) :
    mvPolyGradedDepth K σ
        (coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂ : Ideal (MvPolynomial σ K)) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        ((coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂ : Ideal (MvPolynomial σ K)) :
          Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  let I : Ideal (MvPolynomial σ K) := coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂
  -- Step 1: Handle the zero ideal `I = ⊥`
  by_cases hI_bot : I = ⊥
  · have hbot :
        (coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂ : Ideal (MvPolynomial σ K)) = ⊥ := hI_bot
    have : Subsingleton ↥(coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂ :
        Ideal (MvPolynomial σ K)) := by
      rw [hbot]; exact inferInstance
    have : Subsingleton ↥((coordVarIdeal K A₁ ⊓ coordVarIdeal K A₂ :
        Ideal (MvPolynomial σ K)) : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
      rw [hbot]; exact inferInstance
    rw [mvPolyGradedDepth_of_subsingleton, stanleyDepth_of_subsingleton]
  have hI_sq : IsSquarefreeMonomialIdeal I :=
    (isSquarefreeMonomialIdeal_coordVarIdeal K A₁).inf
      (isSquarefreeMonomialIdeal_coordVarIdeal K A₂)
  have hI_top : I ≠ ⊤ := fun htop ↦ by
    have hle : I ≤ coordVarIdeal K (Set.univ : Set σ) :=
      inf_le_left.trans (coordVarIdeal_mono K (Set.subset_univ _))
    rw [htop, top_le_iff] at hle
    exact (isMaximal_coordVarIdeal_univ K σ).ne_top hle
  -- Step 2: Reduce comparable pairs `A₁ ⊆ A₂` or `A₂ ⊆ A₁` to a single coordinate prime
  by_cases h₁₂ : A₁ ⊆ A₂
  · exact mvPolyGradedDepth_coordVarIdeal_le_stanleyDepth hI_sq hI_bot hI_top
      (inf_of_le_left (coordVarIdeal_mono K h₁₂))
  by_cases h₂₁ : A₂ ⊆ A₁
  · exact mvPolyGradedDepth_coordVarIdeal_le_stanleyDepth hI_sq hI_bot hI_top
      (inf_of_le_right (coordVarIdeal_mono K h₂₁))
  -- Step 3: For incomparable pairs, match `2 + |(A₁ ∪ A₂)ᶜ|` with `1 + monomialSize I`
  · have hle_sz := one_add_monomialSize_le_stanleyDepth_ideal hI_sq hI_top
    let F : Fin 2 → Set σ := ![A₁, A₂]
    have hirr : ∀ i j : Fin 2, i ≠ j → ¬ F i ⊆ F j := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [F]
    obtain ⟨hunion, hcov, _⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := K) hirr
    have hiInf : (⨅ i : Fin 2, coordVarIdeal K (F i)) = I := by
      ext f; simp [I, F, Fin.forall_fin_two]
    rw [hiInf] at hunion hcov
    have hcov2 : minPrimeCoverNum I = 2 := by
      rw [hcov]
      have huniv2 : (⋃ i : Fin 2, F i) = A₁ ∪ A₂ := by
        ext x; simp [F, Fin.exists_fin_two]
      let S : Set ℕ :=
        {t : ℕ | 1 ≤ t ∧ ∃ T : Finset (Fin 2), T.card = t ∧ (⋃ i ∈ T, F i) = ⋃ i, F i}
      have h1_not : 1 ∉ S := by
        rintro ⟨_, T, hT_card, hT_cov⟩
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hT_card
        fin_cases i
        · have hsub : A₂ ⊆ A₁ := fun x hx ↦ by
            have := congrArg (x ∈ ·) hT_cov
            simpa [F, huniv2, hx] using this
          exact h₂₁ hsub
        · have hsub : A₁ ⊆ A₂ := fun x hx ↦ by
            have := congrArg (x ∈ ·) hT_cov
            simpa [F, huniv2, hx] using this
          exact h₁₂ hsub
      have h2_mem : 2 ∈ S := ⟨by decide, Finset.univ, by simp, by simp⟩
      have hmem : sInf S ∈ S := Nat.sInf_mem ⟨2, h2_mem⟩
      have hle2 : sInf S ≤ 2 := Nat.sInf_le h2_mem
      have hne1 : sInf S ≠ 1 := fun heq ↦ h1_not (heq ▸ hmem)
      have hge1 : 1 ≤ sInf S := hmem.1
      change sInf S = 2
      omega
    have hsz : monomialSize I = 1 + Nat.card ↥(A₁ ∪ A₂)ᶜ := by
      rw [monomialSize_def, hunion, hcov2]
      have huniv2 : (⋃ i : Fin 2, F i) = A₁ ∪ A₂ := by
        ext x; simp [F, Fin.exists_fin_two]
      rw [huniv2]; omega
    rw [mvPolyGradedDepth_ideal_inf_coordVarIdeal h₁₂ h₂₁]
    have heq_rhs : (2 : ℕ∞) + (Nat.card ↥(A₁ ∪ A₂)ᶜ : ℕ∞) = 1 + (monomialSize I : ℕ∞) := by
      rw [hsz]; push_cast; ring
    rw [heq_rhs]
    exact hle_sz

/-- Stanley's inequality `depth ≤ stanleyDepth` for a proper nonzero monomial ideal is invariant
under extending variables from `↥T` to `σ`. -/
theorem mvPolyGradedDepth_le_stanleyDepth_ideal_map_rename_subtype_iff
    {K : Type u} {σ : Type v} [Field K] [Finite σ] (T : Set σ)
    {I : Ideal (MvPolynomial ↥T K)} (hI : IsMonomialIdeal I) (hI_bot : I ≠ ⊥)
    (hI_top : I ≠ ⊤) :
    mvPolyGradedDepth K σ (Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I) ≤
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
          ((Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I :
            Ideal (MvPolynomial σ K)) : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ↔
      mvPolyGradedDepth K ↥T I ≤
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥T)
          (I : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K))) := by
  rw [mvPolyGradedDepth_ideal_map_rename_subtype T hI hI_bot hI_top,
    stanleyDepth_ideal_map_rename_subtype T hI]
  exact ENat.add_le_add_iff_right (ENat.natCast_ne_top (Nat.card ↥Tᶜ))

/-- Stanley's inequality `depth ≤ stanleyDepth` for a proper nonzero squarefree monomial ideal `I`
is equivalent to the same inequality for its contraction to `minPrimeVarUnion I`. -/
theorem mvPolyGradedDepth_le_stanleyDepth_ideal_iff_comap_minPrimeVarUnion
    {K : Type u} {σ : Type v} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤) :
    mvPolyGradedDepth K σ I ≤
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ↔
      mvPolyGradedDepth K ↥(minPrimeVarUnion I)
          (Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I) ≤
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥(minPrimeVarUnion I))
          ((Ideal.comap (rename (Subtype.val : ↥(minPrimeVarUnion I) → σ)).toRingHom I :
            Ideal (MvPolynomial ↥(minPrimeVarUnion I) K)) :
            Submodule (MvPolynomial ↥(minPrimeVarUnion I) K)
              (MvPolynomial ↥(minPrimeVarUnion I) K))) := by
  let T := minPrimeVarUnion I
  let I_T := Ideal.comap (rename (Subtype.val : ↥T → σ)).toRingHom I
  have hI_eq : I = Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I_T :=
    eq_map_rename_comap_minPrimeVarUnion hI
  have hI_T : IsSquarefreeMonomialIdeal I_T :=
    isSquarefreeMonomialIdeal_comap_rename Subtype.val_injective hI
  have hI_T_bot : I_T ≠ ⊥ := fun hbot ↦ by
    apply hI_bot; rw [hI_eq, hbot, Ideal.map_bot]
  have hI_T_top : I_T ≠ ⊤ := fun htop ↦ by
    apply hI_top; rw [hI_eq, htop, Ideal.map_top]
  conv_lhs => rw [hI_eq]
  exact mvPolyGradedDepth_le_stanleyDepth_ideal_map_rename_subtype_iff T hI_T.isMonomialIdeal
    hI_T_bot hI_T_top

end TwoPrimeAndExtension

end PaperLib.MvPolynomial
