module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.SelmerFittingBound
public import PaperLib.NumberTheory.ReducibleGMARibetExtension.DivisibleSelmerDuality

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Block-GMA Determinants, Sah's Lemma, and Eisenstein-Congruence Finite Lattice Extraction

Determinant congruence modulo the reducibility ideal for block GMAs, Sah's lemma in group,
profinite, and condensed cohomology, unconditional minimal-prime faithfulness/finiteness, and the
mod-`ϖ^m` Eisenstein-congruence finite Selmer lattice theorem (for two-block and multi-block GMAs,
cyclic quotients, Selmer structures, profinite/condensed cohomology, Pontryagin duals, and
dual-Selmer direction asymmetry), proved under standard Lean axioms.

## Main declarations

* `GaloisDeformation.blockGMA_det_sub_mul_mem_mul`,
  `GaloisDeformation.blockGMA_det_mem_range`,
  `GaloisDeformation.blockGMADet`,
  `GaloisDeformation.algebraMap_blockGMADet`,
  `GaloisDeformation.blockGMADet_sub_mul_mem_reducibilityIdeal`,
  `GaloisDeformation.blockGMAMk_det_sub_mul_mem_reducibilityIdeal`,
  `GaloisDeformation.quotientMk_blockGMADet_eq_mul`.
* `GaloisDeformation.subsingleton_firstCohomology_of_central_smul`,
  `GaloisDeformation.subsingleton_contH1_of_central_smul`,
  `GaloisDeformation.isZero_continuousCohomology_one_of_central_smul`,
  `GaloisDeformation.subsingleton_firstCohomology_blockGMAAdjoint_of_central_scalar`,
  `GaloisDeformation.firstCohomologyRes`.
* `GaloisDeformation.blockGMA_faithful_and_finite_of_minimalPrimes`,
  `GaloisDeformation.blockGMA_eisenstein_finite_lattice`,
  `GaloisDeformation.blockGMA_eisenstein_cyclic_lattice`,
  `GaloisDeformation.blockGMA_eisenstein_pontryagin_length`,
  `GaloisDeformation.blockGMA_eisenstein_selmer_lattice`,
  `GaloisDeformation.blockGMA_eisenstein_profinite_contH1_lattice`,
  `GaloisDeformation.blockGMA_eisenstein_continuousCohomology_lattice`,
  `GaloisDeformation.multiBlockGMA_eisenstein_finite_lattice`,
  `GaloisDeformation.blockGMA_dual_selmer_asymmetry`.
-/

universe u

public section

open IsLocalRing Matrix NumberTheory NumberTheory.CrystallineGMASelmerFitting
open scoped MonoidAlgebra TensorProduct

namespace GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

/-! ### 1. Determinant congruence modulo `reducibilityIdeal` and Sah's lemma -/

section BlockGMADeterminant

private lemma mul_le_range_of_hBC {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B C : Submodule R K} (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    B * C ≤ LinearMap.range (Algebra.linearMap R K) :=
  Submodule.mul_le.mpr fun b hb c hc ↦ hBC b hb c hc

private lemma prod_mul_mem_mul {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B C : Submodule R K} (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ B * C) :
    ∏ i ∈ s, f i ∈ B * C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · rw [Finset.prod_empty, mul_one]; exact hf a (Finset.mem_insert_self a ∅)
    · obtain ⟨r, hr⟩ := mul_le_range_of_hBC hBC (hf a (Finset.mem_insert_self a s))
      rw [← hr, Algebra.linearMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma card_cross_eq {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (σ : Equiv.Perm (d₁ ⊕ d₂)) :
    let _ := Classical.decEq d₁; let _ := Classical.decEq d₂
    (Finset.univ.filter fun i : d₁ ↦ (σ (Sum.inl i)).isRight).card =
      (Finset.univ.filter fun j : d₂ ↦ (σ (Sum.inr j)).isLeft).card := by
  classical
  have h1 : (∑ i : d₁, if (σ (Sum.inl i)).isLeft then (1 : ℕ) else 0) +
      (∑ j : d₂, if (σ (Sum.inr j)).isLeft then 1 else 0) = Fintype.card d₁ := by
    rw [← Fintype.sum_sum_type (fun t : d₁ ⊕ d₂ ↦ if (σ t).isLeft then (1 : ℕ) else 0),
      Equiv.sum_comp σ (fun y : d₁ ⊕ d₂ ↦ if y.isLeft then (1 : ℕ) else 0),
      Fintype.sum_sum_type]
    simp
  have h2 : (∑ i : d₁, if (σ (Sum.inl i)).isLeft then (1 : ℕ) else 0) +
      (∑ i : d₁, if (σ (Sum.inl i)).isRight then 1 else 0) = Fintype.card d₁ := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : d₁, (if (σ (Sum.inl i)).isLeft then (1 : ℕ) else 0) +
        (if (σ (Sum.inl i)).isRight then 1 else 0) = 1 :=
      fun i ↦ by cases σ (Sum.inl i) <;> simp
    simp [hpt]
  simp only [Finset.card_filter]; omega

private lemma cross_term_mem_mul {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) (σ : Equiv.Perm (d₁ ⊕ d₂))
    (hcross : ¬ ∀ i : d₁, (σ (Sum.inl i)).isLeft) :
    (Equiv.Perm.sign σ : K) * ∏ t : d₁ ⊕ d₂, x.1 (σ t) t ∈ B * C := by
  classical
  let T₁ := Finset.univ.filter fun i : d₁ ↦ (σ (Sum.inl i)).isRight
  let T₂ := Finset.univ.filter fun j : d₂ ↦ (σ (Sum.inr j)).isLeft
  have hne : T₁.Nonempty := by
    by_contra hemp; apply hcross; intro i
    cases h : σ (Sum.inl i) with
    | inl _ => rfl
    | inr _ =>
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [h]⟩)
        (Finset.not_nonempty_iff_eq_empty.mp hemp ▸ Finset.notMem_empty _)
  let e : T₁ ≃ T₂ := Finset.equivOfCardEq (card_cross_eq σ)
  let S₁ := Finset.univ.filter fun i : d₁ ↦ ¬ (σ (Sum.inl i)).isRight
  let S₂ := Finset.univ.filter fun j : d₂ ↦ ¬ (σ (Sum.inr j)).isLeft
  have hprod : ∏ t : d₁ ⊕ d₂, x.1 (σ t) t =
      ((∏ i ∈ S₁, x.1 (σ (Sum.inl i)) (Sum.inl i)) *
        (∏ j ∈ S₂, x.1 (σ (Sum.inr j)) (Sum.inr j))) *
        ∏ i : T₁, (x.1 (σ (Sum.inr (e i).1)) (Sum.inr (e i).1) *
          x.1 (σ (Sum.inl i.1)) (Sum.inl i.1)) := by
    rw [Fintype.prod_sum_type,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : d₁ ↦ (σ (Sum.inl i)).isRight),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : d₂ ↦ (σ (Sum.inr j)).isLeft)]
    have hpair : (∏ i ∈ T₁, x.1 (σ (Sum.inl i)) (Sum.inl i)) *
        (∏ j ∈ T₂, x.1 (σ (Sum.inr j)) (Sum.inr j)) =
        ∏ i : T₁, (x.1 (σ (Sum.inr (e i).1)) (Sum.inr (e i).1) *
          x.1 (σ (Sum.inl i.1)) (Sum.inl i.1)) := by
      rw [← Finset.prod_coe_sort T₁, ← Finset.prod_coe_sort T₂,
        (Fintype.prod_equiv e (fun i : T₁ ↦ x.1 (σ (Sum.inr (e i).1)) (Sum.inr (e i).1))
          (fun j : T₂ ↦ x.1 (σ (Sum.inr j.1)) (Sum.inr j.1)) fun _ ↦ rfl).symm,
        Finset.prod_mul_distrib, mul_comm]
    calc ((∏ i ∈ T₁, x.1 (σ (Sum.inl i)) (Sum.inl i)) *
          ∏ i ∈ S₁, x.1 (σ (Sum.inl i)) (Sum.inl i)) *
          ((∏ j ∈ T₂, x.1 (σ (Sum.inr j)) (Sum.inr j)) *
            ∏ j ∈ S₂, x.1 (σ (Sum.inr j)) (Sum.inr j))
        = ((∏ i ∈ S₁, x.1 (σ (Sum.inl i)) (Sum.inl i)) *
            ∏ j ∈ S₂, x.1 (σ (Sum.inr j)) (Sum.inr j)) *
            ((∏ i ∈ T₁, x.1 (σ (Sum.inl i)) (Sum.inl i)) *
              ∏ j ∈ T₂, x.1 (σ (Sum.inr j)) (Sum.inr j)) := by ring
      _ = _ := by rw [hpair]
  have hS₁ : ∏ i ∈ S₁, x.1 (σ (Sum.inl i)) (Sum.inl i) ∈ (Algebra.ofId R K).range :=
    Subalgebra.prod_mem _ fun i hi ↦ by
      have hnot : ¬ (σ (Sum.inl i)).isRight := (Finset.mem_filter.mp hi).2
      cases hσ : σ (Sum.inl i) with
      | inl i' => exact x.2.1 i' i
      | inr _ => simp [hσ] at hnot
  have hS₂ : ∏ j ∈ S₂, x.1 (σ (Sum.inr j)) (Sum.inr j) ∈ (Algebra.ofId R K).range :=
    Subalgebra.prod_mem _ fun j hj ↦ by
      have hnot : ¬ (σ (Sum.inr j)).isLeft := (Finset.mem_filter.mp hj).2
      cases hσ : σ (Sum.inr j) with
      | inl _ => simp [hσ] at hnot
      | inr j' => exact x.2.2.2.2 j' j
  have hpair_mem : ∏ i : T₁, (x.1 (σ (Sum.inr (e i).1)) (Sum.inr (e i).1) *
      x.1 (σ (Sum.inl i.1)) (Sum.inl i.1)) ∈ B * C := by
    have : Nonempty T₁ := hne.to_subtype
    refine prod_mul_mem_mul hBC Finset.univ Finset.univ_nonempty _ fun i _ ↦ ?_
    have hi₁ : (σ (Sum.inl i.1)).isRight := (Finset.mem_filter.mp i.2).2
    have hi₂ : (σ (Sum.inr (e i).1)).isLeft := (Finset.mem_filter.mp (e i).2).2
    cases h₂ : σ (Sum.inr (e i).1) with
    | inr _ => simp [h₂] at hi₂
    | inl p =>
      cases h₁ : σ (Sum.inl i.1) with
      | inl _ => simp [h₁] at hi₁
      | inr q => exact Submodule.mul_mem_mul (x.2.2.1 p (e i).1) (x.2.2.2.1 q i.1)
  obtain ⟨r₁, hr₁⟩ := hS₁; obtain ⟨r₂, hr₂⟩ := hS₂
  rw [hprod, ← hr₁, ← hr₂, show (Algebra.ofId R K).toRingHom r₁ = algebraMap R K r₁ from rfl,
    show (Algebra.ofId R K).toRingHom r₂ = algebraMap R K r₂ from rfl, ← map_mul,
    show (Equiv.Perm.sign σ : K) = algebraMap R K ((Equiv.Perm.sign σ : ℤ) : R) by simp,
    ← mul_assoc, ← map_mul, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hpair_mem

private lemma diag_sum_eq_mul_det {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (d₁ ⊕ d₂) ↦ ∀ i : d₁, (σ (Sum.inl i)).isLeft),
      (Equiv.Perm.sign σ : K) * ∏ t : d₁ ⊕ d₂, x.1 (σ t) t) =
      algebraMap R K ((blockGMADiagLeft x).det * (blockGMADiagRight x).det) := by
  classical
  let f : Equiv.Perm d₁ × Equiv.Perm d₂ → Equiv.Perm (d₁ ⊕ d₂) := fun p ↦ p.1.sumCongr p.2
  have hf_inj : Function.Injective f := fun p q hpq ↦ Prod.ext
    (Equiv.ext fun i ↦ by simpa [f] using Equiv.Perm.ext_iff.mp hpq (Sum.inl i))
    (Equiv.ext fun j ↦ by simpa [f] using Equiv.Perm.ext_iff.mp hpq (Sum.inr j))
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun σ : Equiv.Perm (d₁ ⊕ d₂) ↦ ∀ i : d₁, (σ (Sum.inl i)).isLeft) := by
    ext σ; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ₁, σ₂⟩, rfl⟩ i; simp [f]
    · intro hL
      have hT1 : (Finset.univ.filter fun i : d₁ ↦ (σ (Sum.inl i)).isRight).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _
        cases h : σ (Sum.inl i) <;> [simp; exact absurd (hL i) (by simp [h])]
      have hcard := (card_cross_eq σ).symm.trans hT1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      have hR : ∀ j : d₂, (σ (Sum.inr j)).isRight := fun j ↦ by
        cases h : σ (Sum.inr j) with
        | inl _ => exact absurd (hcard (Finset.mem_univ j) (by simp [h])) (by decide)
        | inr _ => rfl
      let σ₁ : Equiv.Perm d₁ := Equiv.ofBijective (fun i ↦ (σ (Sum.inl i)).getLeft (hL i))
        (Finite.injective_iff_bijective.mp fun a b hab ↦ by
          have ha := Sum.inl_getLeft _ (hL a); have hb := Sum.inl_getLeft _ (hL b)
          exact Sum.inl.inj (σ.injective (ha.symm.trans (by rw [hab]; exact hb))))
      let σ₂ : Equiv.Perm d₂ := Equiv.ofBijective (fun j ↦ (σ (Sum.inr j)).getRight (hR j))
        (Finite.injective_iff_bijective.mp fun a b hab ↦ by
          have ha := Sum.inr_getRight _ (hR a); have hb := Sum.inr_getRight _ (hR b)
          exact Sum.inr.inj (σ.injective (ha.symm.trans (by rw [hab]; exact hb))))
      refine ⟨(σ₁, σ₂), Equiv.ext fun t ↦ ?_⟩
      cases t with
      | inl i => exact (Sum.inl_getLeft _ (hL i)).symm ▸ rfl
      | inr j => exact (Sum.inr_getRight _ (hR j)).symm ▸ rfl
  rw [← himg, Finset.sum_image (fun p _ q _ hpq ↦ hf_inj hpq), Fintype.sum_prod_type]
  simp only [f, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul, Fintype.prod_sum_type,
    Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    ← algebraMap_blockGMADiagLeft x, ← algebraMap_blockGMADiagRight x]
  simp_rw [← map_prod, map_mul, Matrix.det_apply', map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  have h1 : ((Equiv.Perm.sign σ₁ : ℤ) : K) = algebraMap R K (Equiv.Perm.sign σ₁ : ℤ) := by simp
  have h2 : ((Equiv.Perm.sign σ₂ : ℤ) : K) = algebraMap R K (Equiv.Perm.sign σ₂ : ℤ) := by simp
  rw [h1, h2]; ring

section BlockGMADetAPI
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}

/-- **Block GMA Determinant Congruence in `K`**:
`x.1.det - algebraMap R K ((blockGMADiagLeft x).det * (blockGMADiagRight x).det) ∈ B * C`. -/
theorem blockGMA_det_sub_mul_mem_mul (x : blockGMA d₁ d₂ B C hBC) :
    x.1.det - algebraMap R K ((blockGMADiagLeft x).det * (blockGMADiagRight x).det) ∈ B * C := by
  classical
  rw [Matrix.det_apply', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (d₁ ⊕ d₂) ↦ ∀ i : d₁, (σ (Sum.inl i)).isLeft), diag_sum_eq_mul_det x,
    add_sub_cancel_left]
  exact Submodule.sum_mem _ fun σ hσ ↦ cross_term_mem_mul x σ (Finset.mem_filter.mp hσ).2

/-- Every element of `blockGMA d₁ d₂ B C hBC` has determinant in `Set.range (algebraMap R K)`. -/
theorem blockGMA_det_mem_range (x : blockGMA d₁ d₂ B C hBC) :
    x.1.det ∈ Set.range (algebraMap R K) := by
  obtain ⟨r, hr⟩ := mul_le_range_of_hBC hBC (blockGMA_det_sub_mul_mem_mul x)
  refine ⟨r + (blockGMADiagLeft x).det * (blockGMADiagRight x).det, ?_⟩
  rw [map_add, Algebra.linearMap_apply] at *; rw [hr, sub_add_cancel]

/-- Multiplicative determinant homomorphism `blockGMA d₁ d₂ B C hBC →* R` when `algebraMap R K`
is injective. -/
noncomputable def blockGMADet (hinj : Function.Injective (algebraMap R K)) :
    blockGMA d₁ d₂ B C hBC →* R where
  toFun x := (blockGMA_det_mem_range x).choose
  map_one' := hinj (by
    rw [(blockGMA_det_mem_range (1 : blockGMA d₁ d₂ B C hBC)).choose_spec, map_one]
    exact Matrix.det_one)
  map_mul' x y := hinj (by
    rw [map_mul, (blockGMA_det_mem_range (x * y)).choose_spec,
      (blockGMA_det_mem_range x).choose_spec, (blockGMA_det_mem_range y).choose_spec]
    exact Matrix.det_mul x.1 y.1)

@[simp, grind =]
theorem algebraMap_blockGMADet (hinj : Function.Injective (algebraMap R K))
    (x : blockGMA d₁ d₂ B C hBC) :
    algebraMap R K (blockGMADet hinj x) = x.1.det :=
  (blockGMA_det_mem_range x).choose_spec

/-- **Block GMA Determinant Congruence mod `reducibilityIdeal`**:
`blockGMADet hinj x - (blockGMADiagLeft x).det * (blockGMADiagRight x).det ∈ reducibilityIdeal B C`.
-/
theorem blockGMADet_sub_mul_mem_reducibilityIdeal (hinj : Function.Injective (algebraMap R K))
    (x : blockGMA d₁ d₂ B C hBC) :
    blockGMADet hinj x - (blockGMADiagLeft x).det * (blockGMADiagRight x).det ∈
      reducibilityIdeal B C := by
  rw [mem_reducibilityIdeal_iff, map_sub, algebraMap_blockGMADet hinj x]
  exact blockGMA_det_sub_mul_mem_mul x

/-- Block-matrix determinant congruence for `blockGMAMk A X Y D`. -/
theorem blockGMAMk_det_sub_mul_mem_reducibilityIdeal (hinj : Function.Injective (algebraMap R K))
    (A : Matrix d₁ d₁ R) (X : Matrix d₁ d₂ B) (Y : Matrix d₂ d₁ C) (D : Matrix d₂ d₂ R) :
    blockGMADet hinj (blockGMAMk (hBC := hBC) A X Y D) - A.det * D.det ∈
      reducibilityIdeal B C := by
  have h := blockGMADet_sub_mul_mem_reducibilityIdeal hinj (blockGMAMk (hBC := hBC) A X Y D)
  rwa [blockGMADiagLeft_blockGMAMk hinj, blockGMADiagRight_blockGMAMk hinj] at h

/-- Quotient determinant matching modulo any ideal `I ≥ reducibilityIdeal B C`. -/
theorem quotientMk_blockGMADet_eq_mul (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (x : blockGMA d₁ d₂ B C hBC) :
    Ideal.Quotient.mk I (blockGMADet hinj x) =
      (blockGMADiagLeftMod hinj hI x).det * (blockGMADiagRightMod hinj hI x).det := by
  have hsub : Ideal.Quotient.mk I
      (blockGMADet hinj x - (blockGMADiagLeft x).det * (blockGMADiagRight x).det) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI (blockGMADet_sub_mul_mem_reducibilityIdeal hinj x))
  rw [map_sub, sub_eq_zero, map_mul] at hsub
  have hL : blockGMADiagLeftMod hinj hI x =
      (Ideal.Quotient.mk I).mapMatrix (blockGMADiagLeft x) := by
    ext i j; exact blockGMADiagLeftMod_apply hinj hI x i j
  have hR : blockGMADiagRightMod hinj hI x =
      (Ideal.Quotient.mk I).mapMatrix (blockGMADiagRight x) := by
    ext i j; exact blockGMADiagRightMod_apply hinj hI x i j
  rwa [hL, hR, ← RingHom.map_det, ← RingHom.map_det]

end BlockGMADetAPI

end BlockGMADeterminant

section SahsLemma

private lemma sah_cocycle_eq_coboundary {R G M : Type*} [Ring R] [Monoid G] [AddCommGroup M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (z₀ : G) (hz : ∀ g : G, z₀ * g = g * z₀) (lam : R) (hact : ∀ m : M, z₀ • m = lam • m)
    (hunit : IsUnit (lam - 1)) (c : G → M) (hc : ∀ g h : G, c (g * h) = c g + g • c h) :
    ∃ m₀ : M, ∀ g : G, c g = g • m₀ - m₀ := by
  obtain ⟨u, hu⟩ := hunit
  refine ⟨(↑u⁻¹ : R) • c z₀, fun g ↦ ?_⟩
  have hcomm : c z₀ + z₀ • c g = c g + g • c z₀ :=
    (hc z₀ g).symm.trans (by rw [hz g]; exact hc g z₀)
  have hdiff : (lam - 1) • c g = g • c z₀ - c z₀ := by
    rw [sub_smul, one_smul, ← hact (c g)]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (c z₀), hcomm, add_comm])
  rw [← hu] at hdiff
  have hmul := congrArg (fun x ↦ (↑u⁻¹ : R) • x) hdiff
  rw [← mul_smul, Units.inv_mul, one_smul, smul_sub, ← smul_comm g (↑u⁻¹ : R) (c z₀)] at hmul
  exact hmul

/-- **Sah's Lemma (`FirstCohomology`)**: if a central element `z₀ : G` acts on `M` as a scalar
`lam : R` with `IsUnit (lam - 1)`, then `H^1(G, M) = 0`. -/
theorem subsingleton_firstCohomology_of_central_smul {R G M : Type*} [Ring R] [Monoid G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (z₀ : G) (hz : ∀ g : G, z₀ * g = g * z₀) (lam : R) (hact : ∀ m : M, z₀ • m = lam • m)
    (hunit : IsUnit (lam - 1)) :
    Subsingleton (NumberTheory.FirstCohomology G M) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := M) x
  obtain ⟨c₂, rfl⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := M) y
  have h0 : ∀ c : NumberTheory.oneCocycleAddSubgroup G M, NumberTheory.firstCohomologyMk G M c =
      0 :=
    fun c ↦ NumberTheory.firstCohomologyMk_eq_zero_iff_exists.mpr
      (sah_cocycle_eq_coboundary z₀ hz lam hact hunit c.1 c.2)
  rw [h0 c₁, h0 c₂]

/-- **Sah's Lemma (`TauCeti.ContCohomology.H1`)**: under central-scalar separation
`IsUnit (lam - 1)`, `TauCeti.ContCohomology.H1 G M` is subsingleton. -/
theorem subsingleton_contH1_of_central_smul {R G M : Type*} [Ring R] [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [SMulCommClass G R M]
    (z₀ : G) (hz : ∀ g : G, z₀ * g = g * z₀) (lam : R) (hact : ∀ m : M, z₀ • m = lam • m)
    (hunit : IsUnit (lam - 1)) :
    Subsingleton (TauCeti.ContCohomology.H1 G M) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨c₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  have h0 : ∀ c : TauCeti.ContCohomology.Z1 G M, (c : TauCeti.ContCohomology.H1 G M) = 0 :=
    fun c ↦ TauCeti.ContCohomology.H1pi_eq_zero_iff.mpr <|
      TauCeti.ContCohomology.mem_B1_iff.mpr <| by
        obtain ⟨m₀, hm₀⟩ := sah_cocycle_eq_coboundary z₀ hz lam hact hunit c.1
          (NumberTheory.isOneCocycle_iff_isCocycle₁.mpr
            (TauCeti.ContCohomology.mem_Z1_iff.mp c.2).2)
        exact ⟨m₀, fun g ↦ (hm₀ g).symm⟩
  change (c₁ : TauCeti.ContCohomology.H1 G M) = (c₂ : TauCeti.ContCohomology.H1 G M)
  rw [h0 c₁, h0 c₂]

/-- **Sah's Lemma (`continuousCohomology 1`)**: for discrete topological coefficients `M`,
central-scalar separation implies `Limits.IsZero (continuousCohomology 1 ...)`. -/
theorem isZero_continuousCohomology_one_of_central_smul {R G M : Type u} [Ring R] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    [SMulCommClass G R M] (z₀ : G) (hz : ∀ g : G, z₀ * g = g * z₀) (lam : R)
    (hact : ∀ m : M, z₀ • m = lam • m) (hunit : IsUnit (lam - 1)) :
    CategoryTheory.Limits.IsZero (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G M)) :=
  @TauCeti.ContCohomology.isZero_continuousCohomology_one_of_subsingleton G M _ _ _ _ _ _ _ _
    (subsingleton_contH1_of_central_smul z₀ hz lam hact hunit)

/-- **Sah's Lemma on `BlockGMAAdjoint`**: if a central element `z₀ : G` acts on `ρ₁` and `ρ₂` by
scalars `α₁ : S` and `α₂ : Sˣ` with `IsUnit (α₁ - (α₂ : S))`, then
`Subsingleton (FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ M))`. -/
theorem subsingleton_firstCohomology_blockGMAAdjoint_of_central_scalar {S G M : Type*} [CommRing S]
    [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S)
    [AddCommGroup M] [Module S M] (z₀ : G) (hz : ∀ g : G, z₀ * g = g * z₀) (α₁ : S) (α₂ : Sˣ)
    (hρ₁ : (ρ₁ z₀ : Matrix d₁ d₁ S) = α₁ • 1) (hρ₂ : (ρ₂ z₀ : Matrix d₂ d₂ S) = (α₂ : S) • 1)
    (hsep : IsUnit (α₁ - (α₂ : S))) :
    Subsingleton (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ M)) := by
  have hinv₂ : (↑(ρ₂ z₀)⁻¹ : Matrix d₂ d₂ S) = (↑α₂⁻¹ : S) • 1 := by
    have hmul : ((↑α₂⁻¹ : S) • (1 : Matrix d₂ d₂ S)) * (ρ₂ z₀ : Matrix d₂ d₂ S) = 1 := by
      rw [hρ₂, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, α₂.inv_mul, one_smul]
    calc (↑(ρ₂ z₀)⁻¹ : Matrix d₂ d₂ S) = 1 * (↑(ρ₂ z₀)⁻¹ : Matrix d₂ d₂ S) := (one_mul _).symm
      _ = ((↑α₂⁻¹ : S) • (1 : Matrix d₂ d₂ S)) * (ρ₂ z₀ : Matrix d₂ d₂ S) *
          (↑(ρ₂ z₀)⁻¹ : Matrix d₂ d₂ S) := by rw [hmul]
      _ = (↑α₂⁻¹ : S) • 1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hact : ∀ X : BlockGMAAdjoint ρ₁ ρ₂ M, z₀ • X = (α₁ * (↑α₂⁻¹ : S)) • X := fun X ↦ by
    apply BlockGMAAdjoint.ext; ext p q
    rw [BlockGMAAdjoint.toMatrix_smul_group, BlockGMAAdjoint.toMatrix_smul, Matrix.smul_apply,
      matMulRight_apply, hinv₂]
    rw [Finset.sum_eq_single q (fun l _ hlq ↦ by simp [hlq])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    rw [matMulLeft_apply, hρ₁]
    rw [Finset.sum_eq_single p (fun k _ hkp ↦ by simp [hkp.symm])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, smul_smul,
      mul_comm (↑α₂⁻¹ : S) α₁]
  have hunit : IsUnit (α₁ * (↑α₂⁻¹ : S) - 1) := by
    rw [show α₁ * (↑α₂⁻¹ : S) - 1 = (α₁ - (α₂ : S)) * (↑α₂⁻¹ : S) by
      rw [sub_mul, Units.mul_inv]]
    exact hsep.mul α₂⁻¹.isUnit
  exact subsingleton_firstCohomology_of_central_smul z₀ hz (α₁ * (↑α₂⁻¹ : S)) hact hunit

/-- `R`-linear restriction map `H^1(G, M) →ₗ[R] H^1(H, M)` along a monoid homomorphism
`φ : H →* G`. -/
noncomputable def firstCohomologyRes {R H G M : Type*} [Ring R] [Monoid H] [Monoid G]
    (φ : H →* G) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    let _ : DistribMulAction H M := DistribMulAction.compHom M φ
    let _ : SMulCommClass H R M :=
      { smul_comm := fun h r m ↦ smul_comm (φ h) r m }
    NumberTheory.FirstCohomology G M →ₗ[R] NumberTheory.FirstCohomology H M :=
  let _ : DistribMulAction H M := DistribMulAction.compHom M φ
  let _ : SMulCommClass H R M :=
    { smul_comm := fun h r m ↦ smul_comm (φ h) r m }
  let resZ1 : NumberTheory.oneCocycleSubmodule R G M →ₗ[R]
      NumberTheory.oneCocycleSubmodule R H M :=
    { toFun := fun c ↦ ⟨fun h ↦ c.1 (φ h), by
        rw [NumberTheory.mem_oneCocycleSubmodule_iff]; intro a b
        change c.1 (φ (a * b)) = c.1 (φ a) + (φ a) • c.1 (φ b)
        rw [map_mul, c.2 (φ a) (φ b)]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ rfl }
  let mkG := NumberTheory.firstCohomologyLinearMk R G M
  let mkH := NumberTheory.firstCohomologyLinearMk R H M
  (Submodule.liftQ (LinearMap.ker mkG) (mkH.comp resZ1) fun c hc ↦ by
    rw [NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
      Submodule.coe_subtype, NumberTheory.mem_oneCoboundarySubmodule_iff] at hc
    obtain ⟨m₀, hm₀⟩ := hc; rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change NumberTheory.firstCohomologyMk H M ⟨fun h ↦ c.1 (φ h), _⟩ = 0
    rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists]; refine ⟨m₀, fun h ↦ ?_⟩
    have hcg := congrFun hm₀ (φ h); rw [NumberTheory.principalOneCoboundary_apply] at hcg
    exact hcg.symm).comp
    (LinearMap.quotKerEquivOfSurjective mkG
      NumberTheory.firstCohomologyLinearMk_surjective).symm.toLinearMap

end SahsLemma

/-! ### 2. Unconditional minimal-prime faithfulness & mod-`ϖ^m` Eisenstein lattice theorem -/

section EisensteinLatticeTheorem

/-- **Unconditional Minimal-Prime Faithfulness and Finiteness**: over a reduced Noetherian ring
`T`, faithfulness of the trace on `blockGMA d₁ d₂ B C hBC` over the total product of residue
fraction fields `∀ η : minimalPrimes T, FractionRing (T ⧸ η.1)` together with generic
irreducibility (`∃ b ∈ B, b η ≠ 0` for every minimal prime `η`) implies BOTH `FaithfulSMul T B`
and `Module.Finite T B ∧ Module.Finite T C`. -/
theorem blockGMA_faithful_and_finite_of_minimalPrimes
    {T : Type*} [CommRing T] [IsNoetherianRing T] [IsReduced T]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T (∀ η : minimalPrimes T, FractionRing (T ⧸ η.1))}
    {hBC : ∀ b ∈ B, ∀ c ∈ C,
      b * c ∈ Set.range (algebraMap T (∀ η : minimalPrimes T, FractionRing (T ⧸ η.1)))}
    (hfaith : IsFaithfulTrace (blockGMATrace (R := T)
      (K := ∀ η : minimalPrimes T, FractionRing (T ⧸ η.1)) (d₁ := d₁) (d₂ := d₂)
      (B := B) (C := C) hBC (by
        have halg : algebraMap T (∀ η : minimalPrimes T, FractionRing (T ⧸ η.1)) =
            minimalPrimeTotalRingHom T := by
          ext r η
          simp [Pi.algebraMap_apply, IsScalarTower.algebraMap_apply T (T ⧸ η.1),
            Ideal.Quotient.algebraMap_eq, minimalPrimeTotalRingHom_apply]
        exact halg ▸ (minimalPrimeSeparation_fractionRing T).1)))
    (hsupp : ∀ η : minimalPrimes T, ∃ b ∈ B, b η ≠ 0) :
    FaithfulSMul T B ∧ Module.Finite T B ∧ Module.Finite T C := by
  let _ : Finite (minimalPrimes T) := (minimalPrimes.finite_of_isNoetherianRing T).to_subtype
  have halg : algebraMap T (∀ η : minimalPrimes T, FractionRing (T ⧸ η.1)) =
      minimalPrimeTotalRingHom T := by
    ext r η
    simp [Pi.algebraMap_apply, IsScalarTower.algebraMap_apply T (T ⧸ η.1),
      Ideal.Quotient.algebraMap_eq, minimalPrimeTotalRingHom_apply]
  obtain ⟨hinj0, hsep0⟩ := minimalPrimeSeparation_fractionRing T
  have hinj : Function.Injective
      (algebraMap T (∀ η : minimalPrimes T, FractionRing (T ⧸ η.1))) := halg ▸ hinj0
  have hsep : ∀ η : minimalPrimes T, ∃ x : T,
      (algebraMap T (∀ η' : minimalPrimes T, FractionRing (T ⧸ η'.1)) x) η ≠ 0 ∧
        ∀ η', η' ≠ η →
          (algebraMap T (∀ η'' : minimalPrimes T, FractionRing (T ⧸ η''.1)) x) η' = 0 :=
    fun η ↦ by simpa [halg] using hsep0 η
  have hfaithSMul : FaithfulSMul T B := ⟨fun {t₁ t₂} ht ↦ by
    apply hinj; funext η
    obtain ⟨b, hbB, hbη⟩ := hsupp η
    have hdiff := congrArg Subtype.val (ht ⟨b, hbB⟩)
    change t₁ • b = t₂ • b at hdiff
    have hη := congrFun hdiff η
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def] at hη
    have hmul : (algebraMap T (FractionRing (T ⧸ η.1)) t₁ -
        algebraMap T (FractionRing (T ⧸ η.1)) t₂) * b η = 0 := by
      rw [sub_mul, hη, sub_self]
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_right hbη)⟩
  exact ⟨hfaithSMul, module_finite_of_isFaithfulTrace hinj hsep hfaith⟩

/-- **Mod-`ϖ^m` Eisenstein-Congruence Finite Lattice Theorem (`FirstCohomology`)**:
under Burnside–Nakayama surjectivity `T[G] ↠ blockGMA`, mod-`I` factorization `T ⧸ I →ₐ[O] Q`,
diagonal compatibility with `ρ₁, ρ₂` having non-isomorphic irreducible residual reductions
`ρbar₁, ρbar₂`, faithful finitely generated off-diagonal `B`, there exists a finite `O`-submodule
`M_sub ≤ H^1(G, Ad(ρ₁, ρ₂; K_O ⧸ O))` satisfying:
1. `Fitt_0^O(M_sub) ≤ maximalIdeal O ^ m`,
2. `(m : ℕ∞) ≤ Module.length O M_sub`,
3. `∀ x ∈ M_sub, (ϖ ^ m) • x = 0`,
4. `(m : ℕ∞) ≤ Module.length O (PontryaginDual H^1(G, Ad(ρ₁, ρ₂; K_O ⧸ O)))`. -/
theorem blockGMA_eisenstein_finite_lattice {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    [Module.Finite T B] [FaithfulSMul T B] {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    ∃ (M_sub : Submodule O
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))))
        (_ : Module.Finite O M_sub),
      TauCeti.fittingIdeal O M_sub 0 ≤ maximalIdeal O ^ m ∧
      (m : ℕ∞) ≤ Module.length O M_sub ∧
      (∀ x ∈ M_sub, (ϖ ^ m) • x = 0) ∧
      (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) := by
  let Q := O ⧸ maximalIdeal O ^ m
  let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  obtain ⟨f, hf_inj, hf_tor⟩ := blockGMAQuotientDualEmbedding (K_O := K_O) hϖ hinj hI π ρ hsurj
    ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  let eImg : (Q ⊗[T] B) ≃ₗ[O] LinearMap.range f := LinearEquiv.ofInjective f hf_inj
  have _ : Module.Finite Q (Q ⊗[T] B) := inferInstance
  have _ : Module.Finite O (Q ⊗[T] B) :=
    ⟨(Module.Finite.fg_top (R := Q) (M := Q ⊗[T] B)).restrictScalars_of_surjective
      Ideal.Quotient.mk_surjective⟩
  have hRange_fin : Module.Finite O (LinearMap.range f) := Module.Finite.equiv eImg
  have hfit_and_len := fittingIdeal_zero_le_pow_of_surjective_to_faithful_quotient
    (O := O) (T := T) (B := B) (M := LinearMap.range f) m eImg.symm.toLinearMap
    eImg.symm.surjective
  have hpont : (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
      (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) :=
    (le_length_of_fittingIdeal_zero_le_pow_maximalIdeal hfit_and_len.1).trans
      (eImg.symm.length_eq.symm ▸ (length_le_length_pontryaginDual_of_injective f hf_inj))
  refine ⟨LinearMap.range f, hRange_fin, hfit_and_len.1, hfit_and_len.2, ?_, hpont⟩
  rintro x ⟨y, rfl⟩; exact hf_tor y

/-- **Cyclic Rank-1 Lattice Extraction**: when `φ₀ : B →ₗ[T] Q` is surjective, embeds `Q`
directly into `H^1(G, Ad(ρ₁, ρ₂; K_O ⧸ O))` without needing `Module.Finite T B` or
`FaithfulSMul T B`. -/
theorem blockGMA_eisenstein_cyclic_lattice {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    (φ₀ : let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
      (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
      B →ₗ[T] (O ⧸ maximalIdeal O ^ m))
    (hφ₀ : Function.Surjective φ₀)
    [Group G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    ∃ j : (O ⧸ maximalIdeal O ^ m) →ₗ[O]
        NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)),
      Function.Injective j ∧
      TauCeti.fittingIdeal O (LinearMap.range j) 0 = maximalIdeal O ^ m ∧
      Module.length O (LinearMap.range j) = (m : ℕ∞) ∧
      (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) := by
  let Q := O ⧸ maximalIdeal O ^ m
  let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  have hcomp : ∀ o : O, algebraMap T Q (algebraMap O T o) = algebraMap O Q o := fun o ↦ by
    change π (Ideal.Quotient.mk I (algebraMap O T o)) = _
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply O T (T ⧸ I),
      π.commutes]
  have hIQ : ∀ r ∈ I, algebraMap T Q r = 0 := fun r hr ↦ by
    change π (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  let lineQ : Q →ₗ[O] (B →ₗ[T] Q) :=
    { toFun := fun q ↦ q • φ₀
      map_add' := fun _ _ ↦ add_smul _ _ φ₀
      map_smul' := fun o q ↦ by
        ext b; change (o • q) * φ₀ b = o • (q * φ₀ b)
        rw [← algebraMap_smul Q o q, Algebra.smul_def, mul_assoc, ← Algebra.smul_def,
          algebraMap_smul] }
  have hline_inj : Function.Injective lineQ := fun q₁ q₂ hq ↦ by
    obtain ⟨b₀, hb₀⟩ := hφ₀ 1
    have h0 := LinearMap.congr_fun hq b₀
    change q₁ * φ₀ b₀ = q₂ * φ₀ b₀ at h0
    have hb1 : φ₀ b₀ = (1 : Q) := hb₀
    rw [hb1, mul_one, mul_one] at h0
    exact h0
  let cocClassT := gmaCocycleClass Q hinj hI hIQ ρ
  let cocO : (B →ₗ[T] Q) →ₗ[O] NumberTheory.FirstCohomology G
      (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
        (blockGMADiagRightRep hinj hI hIQ ρ) Q) :=
    { toFun := cocClassT
      map_add' := cocClassT.map_add
      map_smul' := fun o φ ↦ by
        change cocClassT (o • φ) = o • cocClassT φ
        have hsm : o • φ = (algebraMap O T o) • φ := LinearMap.ext fun b ↦ by
          change o • φ b = (algebraMap T Q (algebraMap O T o)) * φ b
          rw [hcomp o, ← Algebra.smul_def]
        rw [hsm, cocClassT.map_smul]
        obtain ⟨c, hc⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := _)
          (cocClassT φ)
        rw [← hc]
        have hL : (algebraMap O T o) • NumberTheory.firstCohomologyMk G _ c =
            NumberTheory.firstCohomologyLinearMk T G _ ((algebraMap O T o) • ⟨c.1, c.2⟩) :=
          ((NumberTheory.firstCohomologyLinearMk T G _).map_smul (algebraMap O T o)
            ⟨c.1, c.2⟩).symm
        have hR : o • NumberTheory.firstCohomologyMk G _ c =
            NumberTheory.firstCohomologyLinearMk O G _ (o • ⟨c.1, c.2⟩) :=
          ((NumberTheory.firstCohomologyLinearMk O G _).map_smul o ⟨c.1, c.2⟩).symm
        rw [hL, hR]
        change NumberTheory.firstCohomologyMk G _ ⟨fun g ↦ (algebraMap O T o) • c.1 g, _⟩ =
          NumberTheory.firstCohomologyMk G _ ⟨fun g ↦ o • c.1 g, _⟩
        congr 1; apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext; ext p q
        change (algebraMap T Q (algebraMap O T o)) * (c.1 g).toMatrix p q =
          o • (c.1 g).toMatrix p q
        rw [hcomp o, ← Algebra.smul_def] }
  have hcoc_inj : Function.Injective cocO :=
    gmaCocycleClass_injective (M := Q) hinj hI hIQ ρ hsurj
  have hEq₁ : ∀ (g : G) (p q : d₁),
      (blockGMADiagLeftRep hinj hI hIQ ρ g : Matrix d₁ d₁ Q) p q =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ Q) p q := fun g p q ↦ by
    rw [coe_blockGMADiagLeftRep]
    change π (Ideal.Quotient.mk I (blockGMADiagLeft (ρ g).1 p q)) = _
    rw [← blockGMADiagLeftMod_apply hinj hI]; exact hdiag₁ g p q
  have hEq₂ : ∀ (g : G) (p q : d₂),
      (blockGMADiagRightRep hinj hI hIQ ρ g : Matrix d₂ d₂ Q) p q =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ Q) p q := fun g p q ↦ by
    rw [coe_blockGMADiagRightRep]
    change π (Ideal.Quotient.mk I (blockGMADiagRight (ρ g).1 p q)) = _
    rw [← blockGMADiagRightMod_apply hinj hI]; exact hdiag₂ g p q
  let eCongr := firstCohomologyBlockAdjointCongrOfEq (R := O) hEq₁ hEq₂ Q
  have hH0 := subsingleton_fixedPoints_blockGMAAdjoint_divisibleQuotient (K_O := K_O)
    hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  let divMap := firstCohomologyQuotientToDivisible K_O ρ₁ ρ₂ hϖ m
  have hdiv_inj := firstCohomologyQuotientToDivisible_injective K_O ρ₁ ρ₂ hϖ m hH0
  let j : Q →ₗ[O]
      NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)) :=
    divMap.comp (eCongr.toLinearMap.comp (cocO.comp lineQ))
  have hj_inj : Function.Injective j :=
    hdiv_inj.comp (eCongr.injective.comp (hcoc_inj.comp hline_inj))
  let eImg : Q ≃ₗ[O] LinearMap.range j := LinearEquiv.ofInjective j hj_inj
  have hlenQ : Module.length O (LinearMap.range j) = (m : ℕ∞) := by
    rw [← eImg.length_eq, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := O) m]
  have hfitQ : TauCeti.fittingIdeal O (LinearMap.range j) 0 = maximalIdeal O ^ m := by
    rw [← TauCeti.fittingIdeal_congr eImg 0, TauCeti.fittingIdeal_quotient_zero]
  have hpont : (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
      (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) := by
    rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := O) m]
    exact length_le_length_pontryaginDual_of_injective j hj_inj
  exact ⟨j, hj_inj, hfitQ, hlenQ, hpont⟩

/-- **Pontryagin Dual Length Corollary** of `blockGMA_eisenstein_finite_lattice`. -/
theorem blockGMA_eisenstein_pontryagin_length {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    [Module.Finite T B] [FaithfulSMul T B] {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
      (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) := by
  obtain ⟨_, _, _, _, _, h⟩ := blockGMA_eisenstein_finite_lattice (K_O := K_O) hϖ hinj hI π ρ
    hsurj ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  exact h

/-- **Selmer-Structure Lattice Extraction via Sah's Lemma**: if every local subgroup
`φ v : H v →* G` possesses a central element `z v : H v` acting on `ρ₁, ρ₂` by scalars
`α₁ v, α₂ v : O` with `IsUnit (α₁ v - α₂ v)`, then every class in the extracted finite submodule
`M_sub` vanishes locally (`selmerModule loc ⊥`), yielding a finite submodule of `selmerModule loc F`
for every `LinearSelmerStructure` `F` with `Fitt_0^O(M_sub) ≤ maximalIdeal O ^ m`, length `≥ m`,
and Pontryagin-dual length `≥ m`. -/
theorem blockGMA_eisenstein_selmer_lattice {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    [Module.Finite T B] [FaithfulSMul T B] {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁)))
    {V : Type*} {H : V → Type*} [∀ v, Group (H v)] (φ : ∀ v, H v →* G)
    (z : ∀ v, H v) (hz : ∀ v (h : H v), z v * h = h * z v)
    (α₁ : V → O) (α₂ : V → Oˣ)
    (hα₁ : ∀ v, (ρ₁ (φ v (z v)) : Matrix d₁ d₁ O) = α₁ v • 1)
    (hα₂ : ∀ v, (ρ₂ (φ v (z v)) : Matrix d₂ d₂ O) = (α₂ v : O) • 1)
    (hsep : ∀ v, IsUnit (α₁ v - (α₂ v : O))) :
    let M := BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)
    let _ (v : V) : DistribMulAction (H v) M := DistribMulAction.compHom M (φ v)
    let _ (v : V) : SMulCommClass (H v) O M :=
      { smul_comm := fun h r x ↦ smul_comm (φ v h) r x }
    let loc : ∀ v : V, NumberTheory.FirstCohomology G M →ₗ[O]
        NumberTheory.FirstCohomology (H v) M := fun v ↦ firstCohomologyRes (φ v)
    ∀ (F : NumberTheory.LinearSelmerStructure O (fun v ↦ NumberTheory.FirstCohomology (H v) M)),
    ∃ (M_sub : Submodule O (NumberTheory.selmerModule loc F)) (_ : Module.Finite O M_sub),
      TauCeti.fittingIdeal O M_sub 0 ≤ maximalIdeal O ^ m ∧
      (m : ℕ∞) ≤ Module.length O M_sub ∧
      (∀ x ∈ M_sub, (ϖ ^ m) • x = 0) ∧
      (m : ℕ∞) ≤ Module.length O
        (AddCommGroup.PontryaginDual (NumberTheory.selmerModule loc F)) := by
  intro M _ _ loc F
  have hsubLoc : ∀ v : V, Subsingleton (NumberTheory.FirstCohomology (H v) M) := fun v ↦ by
    have hinv₂ : (↑(ρ₂ (φ v (z v)))⁻¹ : Matrix d₂ d₂ O) = (↑(α₂ v)⁻¹ : O) • 1 := by
      have hmul : ((↑(α₂ v)⁻¹ : O) • (1 : Matrix d₂ d₂ O)) *
          (ρ₂ (φ v (z v)) : Matrix d₂ d₂ O) = 1 := by
        rw [hα₂ v, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, (α₂ v).inv_mul, one_smul]
      calc (↑(ρ₂ (φ v (z v)))⁻¹ : Matrix d₂ d₂ O)
          = 1 * (↑(ρ₂ (φ v (z v)))⁻¹ : Matrix d₂ d₂ O) := (one_mul _).symm
        _ = ((↑(α₂ v)⁻¹ : O) • (1 : Matrix d₂ d₂ O)) * (ρ₂ (φ v (z v)) : Matrix d₂ d₂ O) *
            (↑(ρ₂ (φ v (z v)))⁻¹ : Matrix d₂ d₂ O) := by rw [hmul]
        _ = (↑(α₂ v)⁻¹ : O) • 1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hact : ∀ X : M, z v • X = (α₁ v * (↑(α₂ v)⁻¹ : O)) • X := fun X ↦ by
      apply BlockGMAAdjoint.ext; ext p q
      change (φ v (z v) • X).toMatrix p q = ((α₁ v * (↑(α₂ v)⁻¹ : O)) • X).toMatrix p q
      rw [BlockGMAAdjoint.toMatrix_smul_group, BlockGMAAdjoint.toMatrix_smul, Matrix.smul_apply,
        matMulRight_apply, hinv₂]
      rw [Finset.sum_eq_single q (fun l _ hlq ↦ by simp [hlq])
        (fun hq ↦ absurd (Finset.mem_univ q) hq)]
      rw [matMulLeft_apply, hα₁ v]
      rw [Finset.sum_eq_single p (fun k _ hkp ↦ by simp [hkp.symm])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, smul_smul,
        mul_comm (↑(α₂ v)⁻¹ : O) (α₁ v)]
    have hunit : IsUnit (α₁ v * (↑(α₂ v)⁻¹ : O) - 1) := by
      rw [show α₁ v * (↑(α₂ v)⁻¹ : O) - 1 = (α₁ v - (α₂ v : O)) * (↑(α₂ v)⁻¹ : O) by
        rw [sub_mul, Units.mul_inv]]
      exact (hsep v).mul (α₂ v)⁻¹.isUnit
    exact subsingleton_firstCohomology_of_central_smul (z v) (hz v)
      (α₁ v * (↑(α₂ v)⁻¹ : O)) hact hunit
  have htop : NumberTheory.selmerModule loc F = ⊤ :=
    eq_top_iff.mpr fun ξ _ ↦ NumberTheory.mem_selmerModule_iff.mpr fun v ↦ by
      have : Subsingleton (NumberTheory.FirstCohomology (H v) M) := hsubLoc v
      rw [Subsingleton.elim (loc v ξ) 0]; exact (F.localCond v).zero_mem
  obtain ⟨M₀, hM₀_fin, hM₀_fit, hM₀_len, hM₀_tor, hM₀_pont⟩ :=
    blockGMA_eisenstein_finite_lattice (K_O := K_O) hϖ hinj hI π ρ hsurj ρ₁ ρ₂ hdiag₁ hdiag₂
      hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  let eTop : NumberTheory.FirstCohomology G M ≃ₗ[O] NumberTheory.selmerModule loc F :=
    (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq ⊤ (NumberTheory.selmerModule loc F) htop.symm)
  let M_sub : Submodule O (NumberTheory.selmerModule loc F) := M₀.map eTop.toLinearMap
  let eM : M₀ ≃ₗ[O] M_sub := (LinearEquiv.ofInjective
    (eTop.toLinearMap.comp M₀.subtype) (eTop.injective.comp M₀.subtype_injective)).trans
    (LinearEquiv.ofEq _ M_sub (by rw [LinearMap.range_comp, Submodule.range_subtype]))
  refine ⟨M_sub, Module.Finite.equiv eM, ?_, ?_, ?_, ?_⟩
  · rw [← TauCeti.fittingIdeal_congr eM 0]; exact hM₀_fit
  · rw [← eM.length_eq]; exact hM₀_len
  · rintro x ⟨y, hy, rfl⟩; rw [← map_smul]; exact congrArg eTop (hM₀_tor y hy)
  · exact hM₀_pont.trans (Module.length_le_of_surjective (CharacterModule.dual eTop.toLinearMap)
      ((AddCommGroup.PontryaginDual.precomp_surjective_iff_injective eTop.toAddMonoidHom).mpr
        eTop.injective))

private lemma gmaCocycle_dvrMod_isOneCocycle {O T K G : Type*} [CommRing O] [IsLocalRing O]
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    {m : ℕ} (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Algebra T (O ⧸ maximalIdeal O ^ m)]
    (hIQ : ∀ r ∈ I, algebraMap T (O ⧸ maximalIdeal O ^ m) r = 0)
    [Group G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (halg : algebraMap T (O ⧸ maximalIdeal O ^ m) = π.toRingHom.comp (Ideal.Quotient.mk I))
    (φ : B →ₗ[T] (O ⧸ maximalIdeal O ^ m)) :
    NumberTheory.IsOneCocycle G _
      (fun g : G ↦ (⟨(gmaCocycle hinj hI hIQ ρ φ g).toMatrix⟩ :
        BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m))) := by
  have hEq₁ : ∀ g : G, blockGMADiagLeftRep hinj hI hIQ ρ g = dvrModRep m ρ₁ g := fun g ↦ by
    apply Units.ext; ext p q
    rw [coe_blockGMADiagLeftRep, halg]
    change π (Ideal.Quotient.mk I (blockGMADiagLeft (ρ g).1 p q)) = _
    rw [← blockGMADiagLeftMod_apply hinj hI]; exact hdiag₁ g p q
  have hEq₂ : ∀ g : G, blockGMADiagRightRep hinj hI hIQ ρ g = dvrModRep m ρ₂ g := fun g ↦ by
    apply Units.ext; ext p q
    rw [coe_blockGMADiagRightRep, halg]
    change π (Ideal.Quotient.mk I (blockGMADiagRight (ρ g).1 p q)) = _
    rw [← blockGMADiagRightMod_apply hinj hI]; exact hdiag₂ g p q
  intro g h
  have hOrig := isOneCocycle_gmaCocycle hinj hI hIQ ρ φ g h
  apply BlockGMAAdjoint.ext; ext p q
  have hpq := congrArg (fun M : Matrix d₁ d₂ _ ↦ M p q) (congrArg BlockGMAAdjoint.toMatrix hOrig)
  simp only [BlockGMAAdjoint.toMatrix_add, Matrix.add_apply,
    BlockGMAAdjoint.toMatrix_smul_group, hEq₁ g, hEq₂ g] at hpq ⊢
  exact hpq

/-- **Profinite `TauCeti.ContCohomology.H1` Lattice Extraction**: under profinite continuity of
the GMA cocycles modulo `I`, embeds `Q ⊗[T] B` injectively as an `AddCommGroup` into
`TauCeti.ContCohomology.H1 G (Ad(ρ₁, ρ₂; K_O ⧸ O))`, whose image is isomorphic to `Q ⊗[T] B` and
represented by continuous cocycles valued in `ϖ^m`-torsion. -/
theorem blockGMA_eisenstein_profinite_contH1_lattice {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    [Module.Finite T B] {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] [TopologicalSpace G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁)))
    [TopologicalSpace (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
      (O ⧸ maximalIdeal O ^ m))]
    [DiscreteTopology (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
      (O ⧸ maximalIdeal O ^ m))]
    [ContinuousSMul G (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
      (O ⧸ maximalIdeal O ^ m))]
    [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
    [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
    [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
    (hcont : let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
      (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
      let hIQ : ∀ r ∈ I, algebraMap T (O ⧸ maximalIdeal O ^ m) r = 0 := fun r hr ↦ by
        change π (Ideal.Quotient.mk I r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      ∀ φ : B →ₗ[T] (O ⧸ maximalIdeal O ^ m),
        Continuous (fun g : G ↦ (⟨(gmaCocycle hinj hI hIQ ρ φ g).toMatrix⟩ :
          BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m)))) :
    let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
      (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
    ∃ f : ((O ⧸ maximalIdeal O ^ m) ⊗[T] B) →+
        TauCeti.ContCohomology.H1 G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)),
      Function.Injective f ∧
      (∀ x, ∃ c : TauCeti.ContCohomology.Z1 G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)),
        (c : TauCeti.ContCohomology.H1 G _) = f x ∧ ∀ g, (ϖ ^ m) • c.1 g = 0) := by
  let Q := O ⧸ maximalIdeal O ^ m
  let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  have halg : algebraMap T Q = π.toRingHom.comp (Ideal.Quotient.mk I) := rfl
  have hIQ : ∀ r ∈ I, algebraMap T Q r = 0 := fun r hr ↦ by
    change π (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  obtain ⟨eDual⟩ := dvrQuotient_linearEquiv_dual_of_finite (O := O) (N := Q ⊗[T] B) m
  let eAdj := (homAlgebraQuotientEquivDualTensor (T := T) (Q := Q) (B := B)).symm
  let toZ1 (φ : B →ₗ[T] Q) :
      TauCeti.ContCohomology.Z1 G (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q) :=
    ⟨fun g ↦ ⟨(gmaCocycle hinj hI hIQ ρ φ g).toMatrix⟩,
      TauCeti.ContCohomology.mem_Z1_iff.mpr ⟨by convert hcont φ,
        NumberTheory.isOneCocycle_iff_isCocycle₁.mp
          (gmaCocycle_dvrMod_isOneCocycle hinj hI π hIQ ρ ρ₁ ρ₂ hdiag₁ hdiag₂ halg φ)⟩⟩
  let toH1 : (B →ₗ[T] Q) →+
      TauCeti.ContCohomology.H1 G (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q) :=
    { toFun := fun φ ↦ (toZ1 φ : TauCeti.ContCohomology.H1 G _)
      map_zero' := by
        rw [TauCeti.ContCohomology.H1pi_eq_zero_iff, TauCeti.ContCohomology.mem_B1_iff]
        refine ⟨0, fun g ↦ ?_⟩
        apply BlockGMAAdjoint.ext; ext p q
        simp [toZ1, toMatrix_gmaCocycle]
      map_add' := fun φ₁ φ₂ ↦ by
        change QuotientAddGroup.mk' _ (toZ1 (φ₁ + φ₂)) =
          QuotientAddGroup.mk' _ (toZ1 φ₁) + QuotientAddGroup.mk' _ (toZ1 φ₂)
        rw [← map_add]
        congr 1; apply Subtype.ext; funext g
        apply BlockGMAAdjoint.ext; ext p q
        have hadd := (gmaCocycleLinearMap Q hinj hI hIQ ρ).map_add φ₁ φ₂
        have hpq := congrArg (fun M : Matrix d₁ d₂ Q ↦ M p q)
          (congrArg BlockGMAAdjoint.toMatrix (congrArg (fun c ↦ c.1 g) hadd))
        exact hpq }
  have htoH1_inj : Function.Injective toH1 := by
    rw [injective_iff_map_eq_zero]; intro φ hφ
    rw [show toH1 φ = (toZ1 φ : TauCeti.ContCohomology.H1 G _) from rfl,
      TauCeti.ContCohomology.H1pi_eq_zero_iff, TauCeti.ContCohomology.mem_B1_iff] at hφ
    obtain ⟨Y, hY⟩ := hφ
    have hEq₁ : ∀ (g : G) (p q : d₁),
        (blockGMADiagLeftRep hinj hI hIQ ρ g : Matrix d₁ d₁ Q) p q =
          (dvrModRep m ρ₁ g : Matrix d₁ d₁ Q) p q := fun g p q ↦ by
      rw [coe_blockGMADiagLeftRep]
      change π (Ideal.Quotient.mk I (blockGMADiagLeft (ρ g).1 p q)) = _
      rw [← blockGMADiagLeftMod_apply hinj hI]; exact hdiag₁ g p q
    have hEq₂ : ∀ (g : G) (p q : d₂),
        (blockGMADiagRightRep hinj hI hIQ ρ g : Matrix d₂ d₂ Q) p q =
          (dvrModRep m ρ₂ g : Matrix d₂ d₂ Q) p q := fun g p q ↦ by
      rw [coe_blockGMADiagRightRep]
      change π (Ideal.Quotient.mk I (blockGMADiagRight (ρ g).1 p q)) = _
      rw [← blockGMADiagRightMod_apply hinj hI]; exact hdiag₂ g p q
    let Y' : BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
        (blockGMADiagRightRep hinj hI hIQ ρ) Q := ⟨Y.toMatrix⟩
    have hcoc0 : gmaCocycleClass Q hinj hI hIQ ρ φ = 0 := by
      rw [gmaCocycleClass_apply, NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨Y', fun g ↦ ?_⟩
      have hg := hY g
      apply BlockGMAAdjoint.ext; ext p q
      have hpq := congrArg (fun M : Matrix d₁ d₂ Q ↦ M p q) (congrArg BlockGMAAdjoint.toMatrix hg)
      have hU₁ : blockGMADiagLeftRep hinj hI hIQ ρ g = dvrModRep m ρ₁ g :=
        Units.ext <| Matrix.ext fun a b ↦ hEq₁ g a b
      have hU₂ : blockGMADiagRightRep hinj hI hIQ ρ g = dvrModRep m ρ₂ g :=
        Units.ext <| Matrix.ext fun a b ↦ hEq₂ g a b
      simp only [toZ1, BlockGMAAdjoint.toMatrix_sub, Matrix.sub_apply,
        BlockGMAAdjoint.toMatrix_smul_group, hU₁, hU₂] at hpq ⊢
      exact hpq.symm
    exact gmaCocycleClass_injective (M := Q) hinj hI hIQ ρ hsurj
      (hcoc0.trans (map_zero _).symm)
  have hH0 := subsingleton_fixedPoints_blockGMAAdjoint_divisibleQuotient (K_O := K_O)
    hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  let divMap := contH1QuotientToDivisible K_O ρ₁ ρ₂ hϖ m
  have hdiv_inj := contH1QuotientToDivisible_injective K_O ρ₁ ρ₂ hϖ m hH0
  let f : (Q ⊗[T] B) →+
      TauCeti.ContCohomology.H1 G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)) :=
    divMap.comp (toH1.comp (eAdj.toAddMonoidHom.comp eDual.toAddMonoidHom))
  refine ⟨f, hdiv_inj.comp (htoH1_inj.comp (eAdj.injective.comp eDual.injective)), fun x ↦ ?_⟩
  let φ := eAdj (eDual x)
  have hcontZ1 : Continuous (toZ1 φ : G → BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q) :=
    (TauCeti.ContCohomology.mem_Z1_iff.mp (toZ1 φ).2).1
  let cDiv : TauCeti.ContCohomology.Z1 G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)) :=
    ⟨fun g ↦ blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m) ((toZ1 φ).1 g),
      TauCeti.ContCohomology.mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp hcontZ1, by
        intro g h
        have h1 := (gmaCocycle_dvrMod_isOneCocycle hinj hI π hIQ ρ ρ₁ ρ₂ hdiag₁ hdiag₂ halg φ)
          g h
        let fDiv := dvrQuotientToDivisibleQuotient K_O hϖ m
        have hsmul : ∀ (r : O) (q₀ : Q), fDiv ((algebraMap O Q r) • q₀) = r • fDiv q₀ :=
          fun r q₀ ↦ by rw [smul_eq_mul, ← Algebra.smul_def, map_smul]
        have hL₁ : ∀ a b : d₁, (dvrModRep m ρ₁ g : Matrix d₁ d₁ Q) a b =
            algebraMap O Q ((ρ₁ g : Matrix d₁ d₁ O) a b) := fun _ _ ↦ rfl
        have hL₂ : ∀ a b : d₂, (↑(dvrModRep m ρ₂ g)⁻¹ : Matrix d₂ d₂ Q) a b =
            algebraMap O Q ((↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ O) a b) := fun a b ↦ by
          rw [show (↑(dvrModRep m ρ₂ g)⁻¹ : Matrix d₂ d₂ Q) =
              (dvrModRep m ρ₂ g⁻¹ : Matrix d₂ d₂ Q) by rw [map_inv],
            show (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ O) = (ρ₂ g⁻¹ : Matrix d₂ d₂ O) by rw [map_inv]]; rfl
        apply BlockGMAAdjoint.ext; ext p q
        have hpq := congrArg (fun M : Matrix d₁ d₂ Q ↦ M p q) (congrArg BlockGMAAdjoint.toMatrix h1)
        simp only [BlockGMAAdjoint.toMatrix_add, Matrix.add_apply,
          BlockGMAAdjoint.toMatrix_smul_group, matMulRight_apply, matMulLeft_apply, hL₁, hL₂] at hpq
        have hf := congrArg fDiv hpq
        simp only [map_add, map_sum, hsmul] at hf
        simp only [blockGMAAdjointCoeffMap_toMatrix, BlockGMAAdjoint.toMatrix_add, Matrix.add_apply,
          BlockGMAAdjoint.toMatrix_smul_group, Matrix.map_apply, matMulRight_apply,
          matMulLeft_apply]
        rw [hf, add_comm]⟩⟩
  refine ⟨cDiv, ?_, fun g ↦ ?_⟩
  · change (cDiv : TauCeti.ContCohomology.H1 G _) = divMap (toH1 φ)
    rw [show divMap (toH1 φ) = contH1QuotientToDivisible K_O ρ₁ ρ₂ hϖ m (toZ1 φ :
      TauCeti.ContCohomology.H1 G _) from rfl, contH1QuotientToDivisible_mk]
  · apply BlockGMAAdjoint.ext; ext p q
    simp only [cDiv, BlockGMAAdjoint.toMatrix_smul, Matrix.smul_apply,
      blockGMAAdjointCoeffMap_toMatrix, Matrix.map_apply, BlockGMAAdjoint.toMatrix_zero,
      Matrix.zero_apply]
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (((toZ1 φ).1 g).toMatrix p q)
    rw [← ho, ← map_smul]
    have hq0 : (ϖ ^ m) • Ideal.Quotient.mk (maximalIdeal O ^ m) o = 0 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [hq0, map_zero]

/-- **Condensed `continuousCohomology 1` Lattice Extraction**: transfers
`blockGMA_eisenstein_profinite_contH1_lattice` via
`TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology`. -/
theorem blockGMA_eisenstein_continuousCohomology_lattice {O : Type u} (K_O : Type u)
    {T K G d₁ d₂ : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    [Module.Finite T B] {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁)))
    [TopologicalSpace (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
      (O ⧸ maximalIdeal O ^ m))]
    [DiscreteTopology (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
      (O ⧸ maximalIdeal O ^ m))]
    [ContinuousSMul G (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
      (O ⧸ maximalIdeal O ^ m))]
    [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
    [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
    [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
    (hcont : let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
      (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
      let hIQ : ∀ r ∈ I, algebraMap T (O ⧸ maximalIdeal O ^ m) r = 0 := fun r hr ↦ by
        change π (Ideal.Quotient.mk I r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      ∀ φ : B →ₗ[T] (O ⧸ maximalIdeal O ^ m),
        Continuous (fun g : G ↦ (⟨(gmaCocycle hinj hI hIQ ρ φ g).toMatrix⟩ :
          BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m)))) :
    let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
      (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
    ∃ f : ((O ⧸ maximalIdeal O ^ m) ⊗[T] B) →+
        continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
          (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))),
      Function.Injective f := by
  let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
    (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  obtain ⟨fH1, hf_inj, _⟩ := blockGMA_eisenstein_profinite_contH1_lattice (K_O := K_O) hϖ hinj hI
    π ρ hsurj ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne hcont
  let e := TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G
    (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))
  exact ⟨e.toAddMonoidHom.comp fH1, e.injective.comp hf_inj⟩

/-- **Multi-Block GMA Mod-`ϖ^m` Finite Lattice Theorem**: extracts a finite `O`-submodule
`M_sub ≤ H^1(G, Ad(ρ₁, ρ₂; K_O ⧸ O))` isomorphic to `Q ⊗[T] (Aij i j ⧸ J_{i,j})` satisfying
`Fitt_0^O(M_sub) ≤ maximalIdeal O ^ m`, `m ≤ Module.length O M_sub`, `ϖ^m • M_sub = 0`, and
`m ≤ Module.length O (PontryaginDual H^1)`. -/
theorem multiBlockGMA_eisenstein_finite_lattice {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    {Aij : ι → ι → Submodule T K}
    {hdiag : ∀ k, Aij k k = LinearMap.range (Algebra.linearMap T K)}
    {hmul : ∀ a b c, Aij a b * Aij b c ≤ Aij a c}
    {i j : ι} (hij : i ≠ j) [Nonempty (d i)] [Nonempty (d j)]
    [Module.Finite T (Aij i j ⧸ compositeSubmodule Aij i j)]
    [FaithfulSMul T (Aij i j ⧸ compositeSubmodule Aij i j)]
    {I : Ideal T} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup (d i) O)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (d j) O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup (d i) (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup (d j) (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d i),
      π (multiBlockGMADiagMod hinj i hIi (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix (d i) (d i) (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d j),
      π (multiBlockGMADiagMod hinj j hIj (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix (d j) (d j) (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d i),
      (ρbar₁ g : Matrix (d i) (d i) (ResidueField O)) p q =
        residue O ((ρ₁ g : Matrix (d i) (d i) O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d j),
      (ρbar₂ g : Matrix (d j) (d j) (ResidueField O)) p q =
        residue O ((ρ₂ g : Matrix (d j) (d j) O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    ∃ (M_sub : Submodule O
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))))
        (_ : Module.Finite O M_sub),
      TauCeti.fittingIdeal O M_sub 0 ≤ maximalIdeal O ^ m ∧
      (m : ℕ∞) ≤ Module.length O M_sub ∧
      (∀ x ∈ M_sub, (ϖ ^ m) • x = 0) ∧
      (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) := by
  let Q := O ⧸ maximalIdeal O ^ m
  let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  let Bbar := Aij i j ⧸ compositeSubmodule Aij i j
  obtain ⟨f, hf_inj, hf_tor⟩ := multiBlockGMAQuotientDualEmbedding (K_O := K_O) hϖ hinj hij hIi hIj
    π ρ hsurj ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  let eImg : (Q ⊗[T] Bbar) ≃ₗ[O] LinearMap.range f := LinearEquiv.ofInjective f hf_inj
  have _ : Module.Finite Q (Q ⊗[T] Bbar) := inferInstance
  have _ : Module.Finite O (Q ⊗[T] Bbar) :=
    ⟨(Module.Finite.fg_top (R := Q) (M := Q ⊗[T] Bbar)).restrictScalars_of_surjective
      Ideal.Quotient.mk_surjective⟩
  have hRange_fin : Module.Finite O (LinearMap.range f) := Module.Finite.equiv eImg
  have hfit_and_len := fittingIdeal_zero_le_pow_of_surjective_to_faithful_quotient
    (O := O) (T := T) (B := Bbar) (M := LinearMap.range f) m eImg.symm.toLinearMap
    eImg.symm.surjective
  have hpont : (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual
      (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) :=
    (le_length_of_fittingIdeal_zero_le_pow_maximalIdeal hfit_and_len.1).trans
      (eImg.symm.length_eq.symm ▸ (length_le_length_pontryaginDual_of_injective f hf_inj))
  refine ⟨LinearMap.range f, hRange_fin, hfit_and_len.1, hfit_and_len.2, ?_, hpont⟩
  rintro x ⟨y, rfl⟩; exact hf_tor y

/-- **Dual-Selmer Direction Asymmetry (Direction Elimination)**: when the `(i, j)` GMA quotient
`Aij i j ⧸ J_{i,j}` is faithful and finitely generated while the reverse `(j, i)` direction has
`Aij j i = J_{j,i}` (composite), the `(i, j)` direction produces a `ϖ^m`-torsion finite lattice
`M_sub ≤ H^1(G, Ad(ρ₁, ρ₂; K_O ⧸ O))` of `O`-length `≥ m` and `Fitt_0^O ≤ m_O^m`, whereas the
reverse `(j, i)` `FactorsThroughMultiBlockGMASubmodule` over any `T ⧸ I`-module `M` is `⊥`. -/
theorem blockGMA_dual_selmer_asymmetry {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    {Aij : ι → ι → Submodule T K}
    {hdiag : ∀ k, Aij k k = LinearMap.range (Algebra.linearMap T K)}
    {hmul : ∀ a b c, Aij a b * Aij b c ≤ Aij a c}
    {i j : ι} (hij : i ≠ j) (hk_ne : ∀ k : ι, Nonempty (d k))
    [Module.Finite T (Aij i j ⧸ compositeSubmodule Aij i j)]
    [FaithfulSMul T (Aij i j ⧸ compositeSubmodule Aij i j)]
    (hrev : compositeSubmodule Aij j i = ⊤)
    {I : Ideal T} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup (d i) O)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (d j) O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup (d i) (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup (d j) (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d i),
      π (multiBlockGMADiagMod hinj i hIi (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix (d i) (d i) (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d j),
      π (multiBlockGMADiagMod hinj j hIj (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix (d j) (d j) (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d i),
      (ρbar₁ g : Matrix (d i) (d i) (ResidueField O)) p q =
        residue O ((ρ₁ g : Matrix (d i) (d i) O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d j),
      (ρbar₂ g : Matrix (d j) (d j) (ResidueField O)) p q =
        residue O ((ρ₂ g : Matrix (d j) (d j) O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁)))
    {S : Type*} [CommRing S] [Algebra T S] (hIS : ∀ r ∈ I, algebraMap T S r = 0)
    (M : Type*) [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower T S M] :
    (∃ (M_sub : Submodule O
        (NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))))
        (_ : Module.Finite O M_sub),
      TauCeti.fittingIdeal O M_sub 0 ≤ maximalIdeal O ^ m ∧
      (m : ℕ∞) ≤ Module.length O M_sub ∧
      (∀ x ∈ M_sub, (ϖ ^ m) • x = 0)) ∧
    factorsThroughMultiBlockGMASubmodule (M := M) hinj hIj hIi hIS ρ hij.symm hk_ne = ⊥ := by
  have hfwd := multiBlockGMA_eisenstein_finite_lattice (K_O := K_O) hϖ hinj hij hIi hIj π ρ hsurj
    ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  refine ⟨?_, ?_⟩
  · obtain ⟨M_sub, hfin, hfit, hlen, htor, _⟩ := hfwd
    exact ⟨M_sub, hfin, hfit, hlen, htor⟩
  · have hsub : Subsingleton (Aij j i ⧸ compositeSubmodule Aij j i) := by
      rw [hrev]; infer_instance
    let e := multiBlockGMACocycleEquivFactorsThrough (M := M) hinj hIj hIi hIS ρ hij.symm
      hk_ne hsurj
    have hsubHom : Subsingleton ((Aij j i ⧸ compositeSubmodule Aij j i) →ₗ[T] M) :=
      ⟨fun f g ↦ LinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have h0 : e.symm ⟨x, hx⟩ = e.symm 0 := @Subsingleton.elim _ hsubHom _ _
    exact congrArg Subtype.val (e.symm.injective h0)

end EisensteinLatticeTheorem

end GaloisDeformation
