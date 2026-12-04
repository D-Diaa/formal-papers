module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Vector-Lattice Operations and Riesz Decomposition in the Cone of Measures

This module develops the explicit measurable-partition evaluation formulas, unconditional algebraic
and functorial lattice identities, Radon–Nikodym density homomorphisms, distributive laws, Riesz
decomposition and finite-sum / $2 \times 2$ refinement properties, and total-variation join–meet
identities for the complete lattice `MeasureTheory.Measure X`.

## Main declarations

- **Measurable partition formulas for meet and join**:
  `MeasureTheory.Measure.inf_apply_measurable`, `MeasureTheory.Measure.inf_apply_subset`,
  `MeasureTheory.Measure.inf_apply_outer`, `MeasureTheory.Measure.sup_apply`,
  `MeasureTheory.Measure.sup_apply_subset`, `MeasureTheory.Measure.inf_apply_eq_zero_iff`.
- **Unconditional algebraic and functorial lattice identities**:
  `MeasureTheory.Measure.inf_add_sup`, `MeasureTheory.Measure.sup_add_inf`,
  `MeasureTheory.Measure.add_inf_add_right`, `MeasureTheory.Measure.add_inf_add_left`,
  `MeasureTheory.Measure.add_sup_add_right`, `MeasureTheory.Measure.add_sup_add_left`,
  `MeasureTheory.Measure.smul_inf`, `MeasureTheory.Measure.smul_sup`,
  `MeasureTheory.Measure.nnreal_smul_inf`, `MeasureTheory.Measure.nnreal_smul_sup`,
  `MeasureTheory.Measure.restrict_inf`, `MeasureTheory.Measure.restrict_sup`,
  `MeasureTheory.Measure.MutuallySingular.sup_eq_add`,
  `MeasureTheory.Measure.sup_eq_add_iff_of_sup_univ_ne_top`,
  `MeasureTheory.Measure.sup_eq_add_iff`.
- **Radon–Nikodym density realization, Hahn-set attainment, and distributivity**:
  `MeasureTheory.Measure.withDensity_inf_and_sup_apply_le`,
  `MeasureTheory.Measure.withDensity_inf`, `MeasureTheory.Measure.withDensity_sup`,
  `MeasureTheory.Measure.withDensity_inf_of_aemeasurable`,
  `MeasureTheory.Measure.withDensity_sup_of_aemeasurable`,
  `MeasureTheory.Measure.exists_measurableSet_inf_and_sup_apply`,
  `MeasureTheory.Measure.inf_sup_left`, `MeasureTheory.Measure.inf_sup_right`,
  `MeasureTheory.Measure.sup_inf_left`, `MeasureTheory.Measure.sup_inf_right`.
- **Riesz decomposition, $2 \times 2$ refinement, and total-variation join–meet formulas**:
  `MeasureTheory.Measure.exists_add_eq_of_le_add`,
  `MeasureTheory.Measure.exists_finset_sum_eq_of_le_sum`,
  `MeasureTheory.Measure.exists_refinement_of_add_eq_add`,
  `MeasureTheory.Measure.mutuallySingular_sub_inf`,
  `MeasureTheory.Measure.sup_eq_inf_add_sub_inf_add_sub_inf`,
  `MeasureTheory.Measure.sup_univ_eq_inf_univ_add_etvDist`,
  `MeasureTheory.Measure.etvDist_eq_sup_univ_sub_inf_univ`,
  `MeasureTheory.Measure.tvDist_eq_sup_real_univ_sub_inf_real_univ`.
- **Concrete witnesses and sharpness counterexamples on `ℝ`**:
  `MeasureTheory.Measure.inf_dirac_zero_dirac_one_real`,
  `MeasureTheory.Measure.sup_dirac_zero_dirac_one_real`,
  `MeasureTheory.Measure.sup_dirac_zero_dirac_one_real_univ`,
  `MeasureTheory.Measure.top_sup_top_eq_add_and_not_mutuallySingular_real`,
  `MeasureTheory.Measure.exists_finite_measures_nontrivial_inf_and_sup_real`.
-/

public section

noncomputable section

open Function Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### 1. Measurable partition formulas for `μ ⊓ ν` and `μ ⊔ ν` -/

section PartitionFormulas

variable {X : Type*} [MeasurableSpace X]

/-- On any measurable set `A`, the lattice meet `μ ⊓ ν` is the infimum of `μ (E ∩ A) + ν (A \ E)`
over all measurable sets `E`. -/
theorem inf_apply_measurable (μ ν : Measure X) {A : Set X} (hA : MeasurableSet A) :
    (μ ⊓ ν) A = ⨅ (E : Set X) (_ : MeasurableSet E), μ (E ∩ A) + ν (A \ E) := by
  rw [Measure.inf_apply hA]
  refine le_antisymm (le_iInf₂ fun E _ ↦ sInf_le ⟨E, by rw [sdiff_eq_compl_inter]⟩) ?_
  refine le_sInf fun m ⟨t, hm⟩ ↦ ?_
  subst hm
  let E : Set X := toMeasurable μ (t ∩ A)
  have hE : MeasurableSet E := measurableSet_toMeasurable μ (t ∩ A)
  have htE : t ∩ A ⊆ E := subset_toMeasurable μ (t ∩ A)
  have hdiff : A \ E ⊆ tᶜ ∩ A := fun x ⟨hxA, hxE⟩ ↦ ⟨fun hxt ↦ hxE (htE ⟨hxt, hxA⟩), hxA⟩
  calc
    (⨅ (E : Set X) (_ : MeasurableSet E), μ (E ∩ A) + ν (A \ E))
      ≤ μ (E ∩ A) + ν (A \ E) := iInf₂_le E hE
    _ ≤ μ E + ν (tᶜ ∩ A) := add_le_add (measure_mono inter_subset_left) (measure_mono hdiff)
    _ = μ (t ∩ A) + ν (tᶜ ∩ A) := by rw [measure_toMeasurable]

/-- Outer-hull invariance of the meet: on any measurable set `A`, `(μ ⊓ ν) A` equals the infimum
of `μ (T ∩ A) + ν (A \ T)` over arbitrary (not necessarily measurable) subsets `T : Set X`. -/
theorem inf_apply_outer (μ ν : Measure X) {A : Set X} (hA : MeasurableSet A) :
    (μ ⊓ ν) A = ⨅ T : Set X, μ (T ∩ A) + ν (A \ T) := by
  rw [Measure.inf_apply hA]
  refine le_antisymm (le_iInf fun T ↦ sInf_le ⟨T, by rw [sdiff_eq_compl_inter]⟩) ?_
  refine le_sInf fun m ⟨T, hm⟩ ↦ ?_
  subst hm
  exact (iInf_le (fun T : Set X ↦ μ (T ∩ A) + ν (A \ T)) T).trans_eq (by rw [sdiff_eq_compl_inter])

/-- On any measurable set `A`, the lattice meet `μ ⊓ ν` is the infimum of `μ E + ν (A \ E)` over
measurable subsets `E ⊆ A`. -/
theorem inf_apply_subset (μ ν : Measure X) {A : Set X} (hA : MeasurableSet A) :
    (μ ⊓ ν) A = ⨅ (E : Set X) (_ : MeasurableSet E) (_ : E ⊆ A), μ E + ν (A \ E) := by
  rw [inf_apply_measurable μ ν hA]
  refine le_antisymm
    (le_iInf₂ fun E hE ↦ le_iInf fun hEA ↦
      (iInf₂_le E hE).trans_eq (by rw [inter_eq_self_of_subset_left hEA]))
    (le_iInf₂ fun E hE ↦ ?_)
  refine (iInf₂_le (E ∩ A) (hE.inter hA)).trans (iInf_le_of_le inter_subset_right ?_)
  rw [sdiff_inter_self_eq_sdiff]

private def joinAuxFun (μ ν : Measure X) (A : Set X) : ℝ≥0∞ :=
  ⨆ (E : Set X) (_ : MeasurableSet E), μ (E ∩ A) + ν (A \ E)

private lemma joinAuxFun_empty (μ ν : Measure X) : joinAuxFun μ ν ∅ = 0 := by
  simp [joinAuxFun]

private lemma joinAuxFun_union_disjoint (μ ν : Measure X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    joinAuxFun μ ν (A ∪ B) = joinAuxFun μ ν A + joinAuxFun μ ν B := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun E hE ↦ ?_
    have hdisj₁ : Disjoint (E ∩ A) (E ∩ B) :=
      hAB.mono inter_subset_right inter_subset_right
    have hdisj₂ : Disjoint (A \ E) (B \ E) :=
      hAB.mono sdiff_subset sdiff_subset
    have h₁ : μ (E ∩ (A ∪ B)) = μ (E ∩ A) + μ (E ∩ B) := by
      rw [inter_union_distrib_left, measure_union hdisj₁ (hE.inter hB)]
    have h₂ : ν ((A ∪ B) \ E) = ν (A \ E) + ν (B \ E) := by
      rw [union_sdiff_distrib, measure_union hdisj₂ (hB.diff hE)]
    calc
      μ (E ∩ (A ∪ B)) + ν ((A ∪ B) \ E)
        = (μ (E ∩ A) + ν (A \ E)) + (μ (E ∩ B) + ν (B \ E)) := by rw [h₁, h₂]; ac_rfl
      _ ≤ joinAuxFun μ ν A + joinAuxFun μ ν B :=
        add_le_add (le_iSup₂ (f := fun E _ ↦ μ (E ∩ A) + ν (A \ E)) E hE)
          (le_iSup₂ (f := fun E _ ↦ μ (E ∩ B) + ν (B \ E)) E hE)
  · refine ENNReal.biSup_add_biSup_le' ⟨∅, MeasurableSet.empty⟩ ⟨∅, MeasurableSet.empty⟩
      fun E₁ hE₁ E₂ hE₂ ↦ ?_
    let E : Set X := (E₁ ∩ A) ∪ (E₂ ∩ B)
    have hE : MeasurableSet E := (hE₁.inter hA).union (hE₂.inter hB)
    have hEA : E ∩ A = E₁ ∩ A := by
      simp [E, union_inter_distrib_right, inter_assoc, hAB.symm.inter_eq]
    have hEB : E ∩ B = E₂ ∩ B := by
      simp [E, union_inter_distrib_right, inter_assoc, hAB.inter_eq]
    have hdiffA : A \ E = A \ E₁ := by
      rw [← sdiff_inter_self_eq_sdiff, hEA, sdiff_inter_self_eq_sdiff]
    have hdiffB : B \ E = B \ E₂ := by
      rw [← sdiff_inter_self_eq_sdiff, hEB, sdiff_inter_self_eq_sdiff]
    have hdisj₁ : Disjoint (E ∩ A) (E ∩ B) := hAB.mono inter_subset_right inter_subset_right
    have hdisj₂ : Disjoint (A \ E) (B \ E) := hAB.mono sdiff_subset sdiff_subset
    calc
      (μ (E₁ ∩ A) + ν (A \ E₁)) + (μ (E₂ ∩ B) + ν (B \ E₂))
        = (μ (E ∩ A) + μ (E ∩ B)) + (ν (A \ E) + ν (B \ E)) := by
            rw [hEA, hEB, hdiffA, hdiffB]; ac_rfl
      _ = μ (E ∩ (A ∪ B)) + ν ((A ∪ B) \ E) := by
            rw [← measure_union hdisj₁ (hE.inter hB), ← inter_union_distrib_left,
              ← measure_union hdisj₂ (hB.diff hE), ← union_sdiff_distrib]
      _ ≤ joinAuxFun μ ν (A ∪ B) :=
            le_iSup₂ (f := fun E _ ↦ μ (E ∩ (A ∪ B)) + ν ((A ∪ B) \ E)) E hE

private lemma joinAuxFun_finset_biUnion (μ ν : Measure X) {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) (hdisj : Pairwise (Disjoint on A)) (s : Finset ℕ) :
    joinAuxFun μ ν (⋃ n ∈ s, A n) = ∑ n ∈ s, joinAuxFun μ ν (A n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [joinAuxFun_empty]
  | @insert k s hks ih =>
    have hdisj_ks : Disjoint (A k) (⋃ n ∈ s, A n) :=
      disjoint_iUnion₂_right.2 fun n hn ↦ hdisj (by rintro rfl; exact hks hn)
    have hmeas_s : MeasurableSet (⋃ n ∈ s, A n) :=
      Finset.measurableSet_biUnion s fun n _ ↦ hA n
    rw [Finset.set_biUnion_insert, joinAuxFun_union_disjoint μ ν (hA k) hmeas_s hdisj_ks,
      Finset.sum_insert hks, ih]

private lemma joinAuxFun_iUnion (μ ν : Measure X) (A : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n)) (hdisj : Pairwise (Disjoint on A)) :
    joinAuxFun μ ν (⋃ n, A n) = ∑' n, joinAuxFun μ ν (A n) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun E hE ↦ ?_
    have hd₁ : Pairwise (Disjoint on fun n ↦ E ∩ A n) :=
      fun i j hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right
    have hd₂ : Pairwise (Disjoint on fun n ↦ A n \ E) :=
      fun i j hij ↦ (hdisj hij).mono sdiff_subset sdiff_subset
    have h₁ : μ (E ∩ ⋃ n, A n) = ∑' n, μ (E ∩ A n) := by
      rw [inter_iUnion, measure_iUnion hd₁ fun n ↦ hE.inter (hA n)]
    have h₂ : ν ((⋃ n, A n) \ E) = ∑' n, ν (A n \ E) := by
      rw [iUnion_sdiff, measure_iUnion hd₂ fun n ↦ (hA n).diff hE]
    rw [h₁, h₂, ← tsum_add]
    exact tsum_le_tsum fun n ↦
      le_iSup₂ (f := fun E _ ↦ μ (E ∩ A n) + ν (A n \ E)) E hE
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hsub : (⋃ n ∈ s, A n) ⊆ ⋃ n, A n := iUnion₂_subset fun n _ ↦ subset_iUnion A n
    rw [← joinAuxFun_finset_biUnion μ ν hA hdisj s]
    refine iSup₂_le fun E hE ↦ (add_le_add
      (measure_mono (inter_subset_inter_right E hsub))
      (measure_mono (sdiff_subset_sdiff_left hsub))).trans
        (le_iSup₂ (f := fun E _ ↦ μ (E ∩ ⋃ n, A n) + ν ((⋃ n, A n) \ E)) E hE)

private def joinAux (μ ν : Measure X) : Measure X :=
  Measure.ofMeasurable (fun A _ ↦ joinAuxFun μ ν A) (joinAuxFun_empty μ ν)
    (joinAuxFun_iUnion μ ν)

private lemma joinAux_eq_sup (μ ν : Measure X) : joinAux μ ν = μ ⊔ ν := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · refine le_iff.2 fun A hA ↦ ?_
    rw [joinAux, ofMeasurable_apply A hA]
    refine iSup₂_le fun E hE ↦ ?_
    calc
      μ (E ∩ A) + ν (A \ E)
        ≤ (μ ⊔ ν) (E ∩ A) + (μ ⊔ ν) (A \ E) :=
          add_le_add ((le_sup_left : μ ≤ μ ⊔ ν) _) ((le_sup_right : ν ≤ μ ⊔ ν) _)
      _ = (μ ⊔ ν) A := by rw [inter_comm, measure_inter_add_sdiff A hE]
  · refine le_iff.2 fun A hA ↦ ?_
    rw [joinAux, ofMeasurable_apply A hA, joinAuxFun]
    exact (by simp : μ A = μ (univ ∩ A) + ν (A \ univ)).trans_le
      (le_iSup₂ (f := fun E _ ↦ μ (E ∩ A) + ν (A \ E)) univ MeasurableSet.univ)
  · refine le_iff.2 fun A hA ↦ ?_
    rw [joinAux, ofMeasurable_apply A hA, joinAuxFun]
    exact (by simp : ν A = μ (∅ ∩ A) + ν (A \ ∅)).trans_le
      (le_iSup₂ (f := fun E _ ↦ μ (E ∩ A) + ν (A \ E)) ∅ MeasurableSet.empty)

/-- On any measurable set `A`, the lattice join `μ ⊔ ν` evaluates to the supremum of
`μ (E ∩ A) + ν (A \ E)` over all measurable sets `E`. -/
@[grind =]
theorem sup_apply (μ ν : Measure X) {A : Set X} (hA : MeasurableSet A) :
    (μ ⊔ ν) A = ⨆ (E : Set X) (_ : MeasurableSet E), μ (E ∩ A) + ν (A \ E) := by
  rw [← joinAux_eq_sup, joinAux, ofMeasurable_apply A hA, joinAuxFun]

/-- On any measurable set `A`, the lattice join `μ ⊔ ν` is the supremum of `μ E + ν (A \ E)` over
measurable subsets `E ⊆ A`. -/
theorem sup_apply_subset (μ ν : Measure X) {A : Set X} (hA : MeasurableSet A) :
    (μ ⊔ ν) A = ⨆ (E : Set X) (_ : MeasurableSet E) (_ : E ⊆ A), μ E + ν (A \ E) := by
  rw [sup_apply μ ν hA]
  refine le_antisymm (iSup₂_le fun E hE ↦ ?_)
    (iSup₂_le fun E hE ↦ iSup_le fun hEA ↦
      (by rw [inter_eq_self_of_subset_left hEA] : μ E + ν (A \ E) = μ (E ∩ A) + ν (A \ E)).trans_le
        (le_iSup₂ (f := fun E _ ↦ μ (E ∩ A) + ν (A \ E)) E hE))
  have hsub : E ∩ A ⊆ A := inter_subset_right
  calc
    μ (E ∩ A) + ν (A \ E)
      = μ (E ∩ A) + ν (A \ (E ∩ A)) := by rw [sdiff_inter_self_eq_sdiff]
    _ ≤ ⨆ (F : Set X) (_ : MeasurableSet F) (_ : F ⊆ A), μ F + ν (A \ F) :=
      le_iSup₂_of_le (E ∩ A) (hE.inter hA) (le_iSup_of_le hsub le_rfl)

end PartitionFormulas

/-! ### 2. Unconditional algebraic and functorial lattice identities -/

section LatticeIdentities

variable {X : Type*} [MeasurableSpace X]

/-- **Valuation modularity of measures**: `(μ ⊓ ν) + (μ ⊔ ν) = μ + ν` unconditionally for all
measures `μ` and `ν`. -/
theorem inf_add_sup (μ ν : Measure X) : (μ ⊓ ν) + (μ ⊔ ν) = μ + ν := by
  ext1 A hA
  rw [add_apply, add_apply]
  rcases eq_or_ne (μ A) ∞ with hμ | hμ
  · have hsup : (μ ⊔ ν) A = ∞ := top_unique (hμ ▸ (le_sup_left : μ ≤ μ ⊔ ν) A)
    simp [hμ, hsup]
  rcases eq_or_ne (ν A) ∞ with hν | hν
  · have hsup : (μ ⊔ ν) A = ∞ := top_unique (hν ▸ (le_sup_right : ν ≤ μ ⊔ ν) A)
    simp [hν, hsup]
  have hpart (E : Set X) (hE : MeasurableSet E) :
      (μ (E ∩ A) + ν (A \ E)) + (μ (Eᶜ ∩ A) + ν (A \ Eᶜ)) = μ A + ν A := by
    have h₁ : μ (E ∩ A) + μ (Eᶜ ∩ A) = μ A := by
      rw [← sdiff_eq_compl_inter, inter_comm E A, measure_inter_add_sdiff A hE]
    have h₂ : ν (A \ E) + ν (A \ Eᶜ) = ν A := by
      have hAc : A \ Eᶜ = A ∩ E := by rw [sdiff_eq_compl_inter, compl_compl, inter_comm]
      rw [hAc, add_comm, measure_inter_add_sdiff A hE]
    calc
      (μ (E ∩ A) + ν (A \ E)) + (μ (Eᶜ ∩ A) + ν (A \ Eᶜ))
        = (μ (E ∩ A) + μ (Eᶜ ∩ A)) + (ν (A \ E) + ν (A \ Eᶜ)) := by ac_rfl
      _ = μ A + ν A := by rw [h₁, h₂]
  refine le_antisymm ?_ ?_
  · rw [sup_apply μ ν hA, ENNReal.add_biSup' ⟨∅, MeasurableSet.empty⟩]
    refine iSup₂_le fun E hE ↦ ?_
    have hinf : (μ ⊓ ν) A ≤ μ (Eᶜ ∩ A) + ν (A \ Eᶜ) := by
      rw [inf_apply_measurable μ ν hA]
      exact iInf₂_le Eᶜ hE.compl
    calc
      (μ ⊓ ν) A + (μ (E ∩ A) + ν (A \ E))
        ≤ (μ (Eᶜ ∩ A) + ν (A \ Eᶜ)) + (μ (E ∩ A) + ν (A \ E)) := by gcongr
      _ = (μ (E ∩ A) + ν (A \ E)) + (μ (Eᶜ ∩ A) + ν (A \ Eᶜ)) := add_comm _ _
      _ = μ A + ν A := hpart E hE
  · rw [inf_apply_measurable μ ν hA, ENNReal.iInf₂_add]
    refine le_iInf₂ fun E hE ↦ ?_
    have hsup : μ (Eᶜ ∩ A) + ν (A \ Eᶜ) ≤ (μ ⊔ ν) A := by
      rw [sup_apply μ ν hA]
      exact le_iSup₂ (f := fun F _ ↦ μ (F ∩ A) + ν (A \ F)) Eᶜ hE.compl
    calc
      μ A + ν A
        = (μ (E ∩ A) + ν (A \ E)) + (μ (Eᶜ ∩ A) + ν (A \ Eᶜ)) := (hpart E hE).symm
      _ ≤ (μ (E ∩ A) + ν (A \ E)) + (μ ⊔ ν) A := by gcongr

/-- Commuted valuation modularity: `(μ ⊔ ν) + (μ ⊓ ν) = μ + ν` for all measures `μ` and `ν`. -/
theorem sup_add_inf (μ ν : Measure X) : (μ ⊔ ν) + (μ ⊓ ν) = μ + ν := by
  rw [add_comm, inf_add_sup]

/-- Right translation distributes over binary meet: `(μ + λ) ⊓ (ν + λ) = (μ ⊓ ν) + λ`. -/
@[simp]
theorem add_inf_add_right (μ ν lam : Measure X) : (μ + lam) ⊓ (ν + lam) = (μ ⊓ ν) + lam := by
  ext1 A hA
  rw [add_apply, inf_apply_measurable (μ + lam) (ν + lam) hA, inf_apply_measurable μ ν hA,
    ENNReal.iInf₂_add]
  refine iInf_congr fun E ↦ iInf_congr fun hE ↦ ?_
  rw [add_apply, add_apply]
  have hlam : lam (E ∩ A) + lam (A \ E) = lam A := by
    rw [inter_comm, measure_inter_add_sdiff A hE]
  calc
    (μ (E ∩ A) + lam (E ∩ A)) + (ν (A \ E) + lam (A \ E))
      = (μ (E ∩ A) + ν (A \ E)) + (lam (E ∩ A) + lam (A \ E)) := by ac_rfl
    _ = (μ (E ∩ A) + ν (A \ E)) + lam A := by rw [hlam]

/-- Left translation distributes over binary meet: `(λ + μ) ⊓ (λ + ν) = λ + (μ ⊓ ν)`. -/
@[simp]
theorem add_inf_add_left (lam μ ν : Measure X) : (lam + μ) ⊓ (lam + ν) = lam + (μ ⊓ ν) := by
  simp_rw [add_comm lam, add_inf_add_right]

/-- Right translation distributes over binary join: `(μ + λ) ⊔ (ν + λ) = (μ ⊔ ν) + λ`. -/
@[simp]
theorem add_sup_add_right (μ ν lam : Measure X) : (μ + lam) ⊔ (ν + lam) = (μ ⊔ ν) + lam := by
  ext1 A hA
  rw [add_apply, sup_apply (μ + lam) (ν + lam) hA, sup_apply μ ν hA,
    ENNReal.biSup_add' ⟨∅, MeasurableSet.empty⟩]
  refine iSup_congr fun E ↦ iSup_congr fun hE ↦ ?_
  rw [add_apply, add_apply]
  have hlam : lam (E ∩ A) + lam (A \ E) = lam A := by
    rw [inter_comm, measure_inter_add_sdiff A hE]
  calc
    (μ (E ∩ A) + lam (E ∩ A)) + (ν (A \ E) + lam (A \ E))
      = (μ (E ∩ A) + ν (A \ E)) + (lam (E ∩ A) + lam (A \ E)) := by ac_rfl
    _ = (μ (E ∩ A) + ν (A \ E)) + lam A := by rw [hlam]

/-- Left translation distributes over binary join: `(λ + μ) ⊔ (λ + ν) = λ + (μ ⊔ ν)`. -/
@[simp]
theorem add_sup_add_left (lam μ ν : Measure X) : (lam + μ) ⊔ (lam + ν) = lam + (μ ⊔ ν) := by
  simp_rw [add_comm lam, add_sup_add_right]

/-- Restriction commutes with binary meet on any measurable set `S`. -/
theorem restrict_inf (μ ν : Measure X) {S : Set X} (hS : MeasurableSet S) :
    (μ ⊓ ν).restrict S = μ.restrict S ⊓ ν.restrict S := by
  rw [← sInf_pair, restrict_sInf_eq_sInf_restrict (insert_nonempty μ {ν}) hS, image_pair,
    sInf_pair]

/-- Restriction commutes with binary join on any measurable set `S`. -/
theorem restrict_sup (μ ν : Measure X) {S : Set X} (hS : MeasurableSet S) :
    (μ ⊔ ν).restrict S = μ.restrict S ⊔ ν.restrict S := by
  ext1 A hA
  rw [restrict_apply hA, sup_apply μ ν (hA.inter hS), sup_apply _ _ hA]
  refine iSup_congr fun E ↦ iSup_congr fun hE ↦ ?_
  rw [restrict_apply (hE.inter hA), restrict_apply (hA.diff hE), inter_assoc,
    inter_sdiff_right_comm]

/-- On a measurable set `A`, `(μ ⊓ ν) A = 0` if and only if there exists a measurable set `E`
such that `μ (E ∩ A) = 0` and `ν (A \ E) = 0`. -/
theorem inf_apply_eq_zero_iff (μ ν : Measure X) {A : Set X} (hA : MeasurableSet A) :
    (μ ⊓ ν) A = 0 ↔ ∃ E, MeasurableSet E ∧ μ (E ∩ A) = 0 ∧ ν (A \ E) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨E, hE, hμE, hνE⟩ ↦ ?_⟩
  · have hrestrict : μ.restrict A ⊓ ν.restrict A = 0 := by
      rw [← restrict_inf μ ν hA, ← measure_univ_eq_zero, restrict_apply_univ, h0]
    have hsing : μ.restrict A ⟂ₘ ν.restrict A :=
      mutuallySingular_iff_disjoint.2 (disjoint_iff.2 hrestrict)
    refine ⟨hsing.nullSet, hsing.measurableSet_nullSet, ?_, ?_⟩
    · simpa [restrict_apply hsing.measurableSet_nullSet] using hsing.measure_nullSet
    · have hcompl : A \ hsing.nullSet = hsing.nullSetᶜ ∩ A := by rw [sdiff_eq_compl_inter]
      rw [hcompl, ← restrict_apply hsing.measurableSet_nullSet.compl]
      exact hsing.measure_compl_nullSet
  · rw [inf_apply_measurable μ ν hA]
    exact nonpos_iff_eq_zero.1 ((iInf₂_le E hE).trans_eq (by simp [hμE, hνE]))

/-- Extended nonnegative scalar multiplication distributes over binary meet for all
`c : ℝ≥0∞` (including `0` and `∞`). -/
@[simp]
theorem smul_inf (c : ℝ≥0∞) (μ ν : Measure X) : (c • μ) ⊓ (c • ν) = c • (μ ⊓ ν) := by
  ext1 A hA
  let P := {E : Set X // MeasurableSet E}
  have hne : Nonempty P := ⟨⟨∅, MeasurableSet.empty⟩⟩
  rw [smul_apply, smul_eq_mul, inf_apply_measurable (c • μ) (c • ν) hA,
    inf_apply_measurable μ ν hA]
  simp_rw [smul_apply, smul_eq_mul, ← mul_add, iInf_subtype']
  symm
  refine ENNReal.mul_iInf fun _ hinf ↦ ?_
  have hinfA : (μ ⊓ ν) A = 0 := by
    rw [inf_apply_measurable μ ν hA, iInf_subtype']
    exact hinf
  obtain ⟨E, hE, hμE, hνE⟩ := (inf_apply_eq_zero_iff μ ν hA).1 hinfA
  exact ⟨⟨E, hE⟩, by simp [hμE, hνE]⟩

/-- Extended nonnegative scalar multiplication distributes over binary join for all
`c : ℝ≥0∞` (including `0` and `∞`). -/
@[simp]
theorem smul_sup (c : ℝ≥0∞) (μ ν : Measure X) : (c • μ) ⊔ (c • ν) = c • (μ ⊔ ν) := by
  ext1 A hA
  rw [smul_apply, smul_eq_mul, sup_apply (c • μ) (c • ν) hA, sup_apply μ ν hA]
  simp_rw [smul_apply, smul_eq_mul, ← mul_add, iSup_subtype', ENNReal.mul_iSup]

/-- Nonnegative real scalar multiplication distributes over binary meet. -/
@[simp]
theorem nnreal_smul_inf (c : ℝ≥0) (μ ν : Measure X) : (c • μ) ⊓ (c • ν) = c • (μ ⊓ ν) := by
  simp_rw [← coe_nnreal_smul, smul_inf]

/-- Nonnegative real scalar multiplication distributes over binary join. -/
@[simp]
theorem nnreal_smul_sup (c : ℝ≥0) (μ ν : Measure X) : (c • μ) ⊔ (c • ν) = c • (μ ⊔ ν) := by
  simp_rw [← coe_nnreal_smul, smul_sup]

/-- Unconditionally, if `μ` and `ν` are mutually singular, their lattice join equals their sum. -/
theorem MutuallySingular.sup_eq_add {μ ν : Measure X} (h : μ ⟂ₘ ν) : μ ⊔ ν = μ + ν := by
  have hinf : μ ⊓ ν = 0 := disjoint_iff.1 h.disjoint
  calc
    μ ⊔ ν = 0 + (μ ⊔ ν) := (zero_add _).symm
    _ = (μ ⊓ ν) + (μ ⊔ ν) := by rw [hinf]
    _ = μ + ν := inf_add_sup μ ν

/-- Whenever `(μ ⊔ ν) Set.univ ≠ ∞`, the lattice join equals the sum `μ + ν` if and only if `μ`
and `ν` are mutually singular. -/
theorem sup_eq_add_iff_of_sup_univ_ne_top {μ ν : Measure X} (hfin : (μ ⊔ ν) univ ≠ ∞) :
    μ ⊔ ν = μ + ν ↔ μ ⟂ₘ ν := by
  refine ⟨fun hsup ↦ ?_, MutuallySingular.sup_eq_add⟩
  have hmod : (μ ⊓ ν) univ + (μ ⊔ ν) univ = 0 + (μ ⊔ ν) univ := by
    rw [zero_add, ← add_apply, inf_add_sup, ← hsup]
  have hinf0 : μ ⊓ ν = 0 :=
    measure_univ_eq_zero.1 ((ENNReal.add_left_inj hfin).1 hmod)
  exact mutuallySingular_iff_disjoint.2 (disjoint_iff.2 hinf0)

/-- For finite measures `μ` and `ν`, `μ ⊔ ν = μ + ν` holds if and only if `μ ⟂ₘ ν`. -/
theorem sup_eq_add_iff (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ ⊔ ν = μ + ν ↔ μ ⟂ₘ ν := by
  refine sup_eq_add_iff_of_sup_univ_ne_top ?_
  have hle : (μ ⊔ ν) univ ≤ μ univ + ν univ := by
    rw [← add_apply, ← inf_add_sup]
    exact le_add_self
  exact (hle.trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top μ univ, measure_lt_top ν univ⟩)).ne

end LatticeIdentities

/-! ### 3. Radon–Nikodym density realization, Hahn-set attainment, and distributivity -/

section DensityAndDistributivity

variable {X : Type*} [MeasurableSpace X]

private lemma setLIntegral_inf_eq_split (ρ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) {A : Set X} (hA : MeasurableSet A) (hg : Measurable g) :
    ∫⁻ x in A, (f ⊓ g) x ∂ρ =
      ρ.withDensity f ({x | f x ≤ g x} ∩ A) + ρ.withDensity g (A \ {x | f x ≤ g x}) := by
  let E : Set X := {x | f x ≤ g x}
  have hE : MeasurableSet E := measurableSet_le hf hg
  rw [withDensity_apply _ (hE.inter hA), withDensity_apply _ (hA.diff hE),
    inter_comm E A, ← lintegral_inter_add_sdiff _ A hE]
  congr 1
  · refine setLIntegral_congr_fun (hA.inter hE) fun x hx ↦ ?_
    exact inf_of_le_left hx.2
  · refine setLIntegral_congr_fun (hA.diff hE) fun x hx ↦ ?_
    exact inf_of_le_right (le_of_not_ge hx.2)

private lemma setLIntegral_sup_eq_split (ρ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) {A : Set X} (hA : MeasurableSet A) (hg : Measurable g) :
    ∫⁻ x in A, (f ⊔ g) x ∂ρ =
      ρ.withDensity f (A \ {x | f x ≤ g x}) + ρ.withDensity g ({x | f x ≤ g x} ∩ A) := by
  let E : Set X := {x | f x ≤ g x}
  have hE : MeasurableSet E := measurableSet_le hf hg
  rw [withDensity_apply _ (hA.diff hE), withDensity_apply _ (hE.inter hA),
    inter_comm E A, add_comm, ← lintegral_inter_add_sdiff _ A hE]
  congr 1
  · refine setLIntegral_congr_fun (hA.inter hE) fun x hx ↦ ?_
    exact sup_of_le_right hx.2
  · refine setLIntegral_congr_fun (hA.diff hE) fun x hx ↦ ?_
    exact sup_of_le_left (le_of_not_ge hx.2)

/-- Weighting any reference measure `ρ` by measurable densities `f, g : X → ℝ≥0∞` commutes with
binary meet: `ρ.withDensity f ⊓ ρ.withDensity g = ρ.withDensity (f ⊓ g)`. -/
theorem withDensity_inf (ρ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ρ.withDensity f ⊓ ρ.withDensity g = ρ.withDensity (f ⊓ g) := by
  refine le_antisymm ?_
    (le_inf (withDensity_mono (Filter.Eventually.of_forall fun _ ↦ inf_le_left))
      (withDensity_mono (Filter.Eventually.of_forall fun _ ↦ inf_le_right)))
  refine le_iff.2 fun A hA ↦ ?_
  rw [withDensity_apply _ hA, setLIntegral_inf_eq_split ρ hf hA hg, inf_apply_measurable _ _ hA]
  exact iInf₂_le {x | f x ≤ g x} (measurableSet_le hf hg)

/-- Weighting any reference measure `ρ` by measurable densities `f, g : X → ℝ≥0∞` commutes with
binary join: `ρ.withDensity f ⊔ ρ.withDensity g = ρ.withDensity (f ⊔ g)`. -/
theorem withDensity_sup (ρ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ρ.withDensity f ⊔ ρ.withDensity g = ρ.withDensity (f ⊔ g) := by
  refine le_antisymm
    (sup_le (withDensity_mono (Filter.Eventually.of_forall fun _ ↦ le_sup_left))
      (withDensity_mono (Filter.Eventually.of_forall fun _ ↦ le_sup_right))) ?_
  refine le_iff.2 fun A hA ↦ ?_
  rw [withDensity_apply _ hA, setLIntegral_sup_eq_split ρ hf hA hg, sup_apply _ _ hA]
  let E : Set X := {x | f x ≤ g x}
  have hE : MeasurableSet E := measurableSet_le hf hg
  have hcompl : A \ E = Eᶜ ∩ A := by rw [sdiff_eq_compl_inter]
  have hcompl' : E ∩ A = A \ Eᶜ := by rw [sdiff_eq_compl_inter, compl_compl]
  rw [hcompl, hcompl']
  exact le_iSup₂ (f := fun F _ ↦ ρ.withDensity f (F ∩ A) + ρ.withDensity g (A \ F)) Eᶜ hE.compl

/-- Almost-everywhere measurable version of `MeasureTheory.Measure.withDensity_inf`. -/
theorem withDensity_inf_of_aemeasurable (ρ : Measure X) {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f ρ) (hg : AEMeasurable g ρ) :
    ρ.withDensity f ⊓ ρ.withDensity g = ρ.withDensity (f ⊓ g) := by
  rw [withDensity_congr_ae hf.ae_eq_mk, withDensity_congr_ae hg.ae_eq_mk,
    withDensity_inf ρ hf.measurable_mk hg.measurable_mk]
  exact withDensity_congr_ae (hf.ae_eq_mk.inf hg.ae_eq_mk).symm

/-- Almost-everywhere measurable version of `MeasureTheory.Measure.withDensity_sup`. -/
theorem withDensity_sup_of_aemeasurable (ρ : Measure X) {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f ρ) (hg : AEMeasurable g ρ) :
    ρ.withDensity f ⊔ ρ.withDensity g = ρ.withDensity (f ⊔ g) := by
  rw [withDensity_congr_ae hf.ae_eq_mk, withDensity_congr_ae hg.ae_eq_mk,
    withDensity_sup ρ hf.measurable_mk hg.measurable_mk]
  exact withDensity_congr_ae (hf.ae_eq_mk.sup hg.ae_eq_mk).symm

/-- Simultaneous attainment of `(ρ.withDensity f ⊓ ρ.withDensity g) A` and
`(ρ.withDensity f ⊔ ρ.withDensity g) A` on the measurable comparison set `{x | f x ≤ g x}`. -/
theorem withDensity_inf_and_sup_apply_le (ρ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) {A : Set X} (hA : MeasurableSet A) :
    (ρ.withDensity f ⊓ ρ.withDensity g) A =
        ρ.withDensity f ({x | f x ≤ g x} ∩ A) + ρ.withDensity g (A \ {x | f x ≤ g x}) ∧
      (ρ.withDensity f ⊔ ρ.withDensity g) A =
        ρ.withDensity f (A \ {x | f x ≤ g x}) + ρ.withDensity g ({x | f x ≤ g x} ∩ A) := by
  refine ⟨?_, ?_⟩
  · rw [withDensity_inf ρ hf hg, withDensity_apply _ hA, setLIntegral_inf_eq_split ρ hf hA hg]
  · rw [withDensity_sup ρ hf hg, withDensity_apply _ hA, setLIntegral_sup_eq_split ρ hf hA hg]

/-- **Simultaneous Hahn-set attainment for σ-finite measures**: for σ-finite measures `μ` and `ν`,
there exists a measurable set `E` achieving both the infimum for `μ ⊓ ν` and the supremum for
`μ ⊔ ν` on every measurable set `A`. -/
theorem exists_measurableSet_inf_and_sup_apply (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    ∃ E, MeasurableSet E ∧
      (∀ A, MeasurableSet A → (μ ⊓ ν) A = μ (E ∩ A) + ν (A \ E)) ∧
      (∀ A, MeasurableSet A → (μ ⊔ ν) A = μ (A \ E) + ν (E ∩ A)) := by
  let ρ : Measure X := μ + ν
  let f : X → ℝ≥0∞ := μ.rnDeriv ρ
  let g : X → ℝ≥0∞ := ν.rnDeriv ρ
  have hf : Measurable f := measurable_rnDeriv μ ρ
  have hg : Measurable g := measurable_rnDeriv ν ρ
  have hμ : ρ.withDensity f = μ :=
    withDensity_rnDeriv_eq μ ρ (absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hν : ρ.withDensity g = ν :=
    withDensity_rnDeriv_eq ν ρ (absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  refine ⟨{x | f x ≤ g x}, measurableSet_le hf hg, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · have h := (withDensity_inf_and_sup_apply_le ρ hf hg hA).1
    rwa [hμ, hν] at h
  · have h := (withDensity_inf_and_sup_apply_le ρ hf hg hA).2
    rwa [hμ, hν] at h

private lemma withDensity_rnDeriv_add_three (μ ν lam : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite lam] :
    (μ + ν + lam).withDensity (μ.rnDeriv (μ + ν + lam)) = μ ∧
      (μ + ν + lam).withDensity (ν.rnDeriv (μ + ν + lam)) = ν ∧
      (μ + ν + lam).withDensity (lam.rnDeriv (μ + ν + lam)) = lam := by
  have h1 : μ ≤ μ + ν + lam := (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have h2 : ν ≤ μ + ν + lam := (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have h3 : lam ≤ μ + ν + lam := Measure.le_add_left le_rfl
  exact ⟨withDensity_rnDeriv_eq μ _ (absolutelyContinuous_of_le h1),
    withDensity_rnDeriv_eq ν _ (absolutelyContinuous_of_le h2),
    withDensity_rnDeriv_eq lam _ (absolutelyContinuous_of_le h3)⟩

/-- Left distributivity of meet over join for σ-finite measures:
`μ ⊓ (ν ⊔ λ) = (μ ⊓ ν) ⊔ (μ ⊓ λ)`. -/
theorem inf_sup_left (μ ν lam : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite lam] :
    μ ⊓ (ν ⊔ lam) = (μ ⊓ ν) ⊔ (μ ⊓ lam) := by
  obtain ⟨hμ, hν, hlam⟩ := withDensity_rnDeriv_add_three μ ν lam
  let ρ : Measure X := μ + ν + lam
  let f : X → ℝ≥0∞ := μ.rnDeriv ρ
  let g : X → ℝ≥0∞ := ν.rnDeriv ρ
  let h : X → ℝ≥0∞ := lam.rnDeriv ρ
  have hf : Measurable f := measurable_rnDeriv μ ρ
  have hg : Measurable g := measurable_rnDeriv ν ρ
  have hh : Measurable h := measurable_rnDeriv lam ρ
  calc
    μ ⊓ (ν ⊔ lam) = ρ.withDensity f ⊓ (ρ.withDensity g ⊔ ρ.withDensity h) := by rw [hμ, hν, hlam]
    _ = ρ.withDensity (f ⊓ (g ⊔ h)) := by
          rw [withDensity_sup ρ hg hh, withDensity_inf ρ hf (hg.sup hh)]
    _ = ρ.withDensity ((f ⊓ g) ⊔ (f ⊓ h)) := by rw [_root_.inf_sup_left]
    _ = (ρ.withDensity f ⊓ ρ.withDensity g) ⊔ (ρ.withDensity f ⊓ ρ.withDensity h) := by
          rw [withDensity_inf ρ hf hg, withDensity_inf ρ hf hh,
            withDensity_sup ρ (hf.inf hg) (hf.inf hh)]
    _ = (μ ⊓ ν) ⊔ (μ ⊓ lam) := by rw [hμ, hν, hlam]

/-- Right distributivity of meet over join for σ-finite measures:
`(μ ⊔ ν) ⊓ λ = (μ ⊓ λ) ⊔ (ν ⊓ λ)`. -/
theorem inf_sup_right (μ ν lam : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite lam] :
    (μ ⊔ ν) ⊓ lam = (μ ⊓ lam) ⊔ (ν ⊓ lam) := by
  rw [inf_comm, inf_sup_left, inf_comm lam μ, inf_comm lam ν]

/-- Left distributivity of join over meet for σ-finite measures:
`μ ⊔ (ν ⊓ λ) = (μ ⊔ ν) ⊓ (μ ⊔ λ)`. -/
theorem sup_inf_left (μ ν lam : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite lam] :
    μ ⊔ (ν ⊓ lam) = (μ ⊔ ν) ⊓ (μ ⊔ lam) := by
  obtain ⟨hμ, hν, hlam⟩ := withDensity_rnDeriv_add_three μ ν lam
  let ρ : Measure X := μ + ν + lam
  let f : X → ℝ≥0∞ := μ.rnDeriv ρ
  let g : X → ℝ≥0∞ := ν.rnDeriv ρ
  let h : X → ℝ≥0∞ := lam.rnDeriv ρ
  have hf : Measurable f := measurable_rnDeriv μ ρ
  have hg : Measurable g := measurable_rnDeriv ν ρ
  have hh : Measurable h := measurable_rnDeriv lam ρ
  calc
    μ ⊔ (ν ⊓ lam) = ρ.withDensity f ⊔ (ρ.withDensity g ⊓ ρ.withDensity h) := by rw [hμ, hν, hlam]
    _ = ρ.withDensity (f ⊔ (g ⊓ h)) := by
          rw [withDensity_inf ρ hg hh, withDensity_sup ρ hf (hg.inf hh)]
    _ = ρ.withDensity ((f ⊔ g) ⊓ (f ⊔ h)) := by rw [_root_.sup_inf_left]
    _ = (ρ.withDensity f ⊔ ρ.withDensity g) ⊓ (ρ.withDensity f ⊔ ρ.withDensity h) := by
          rw [withDensity_sup ρ hf hg, withDensity_sup ρ hf hh,
            withDensity_inf ρ (hf.sup hg) (hf.sup hh)]
    _ = (μ ⊔ ν) ⊓ (μ ⊔ lam) := by rw [hμ, hν, hlam]

/-- Right distributivity of join over meet for σ-finite measures:
`(μ ⊓ ν) ⊔ λ = (μ ⊔ λ) ⊓ (ν ⊔ λ)`. -/
theorem sup_inf_right (μ ν lam : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite lam] :
    (μ ⊓ ν) ⊔ lam = (μ ⊔ lam) ⊓ (ν ⊔ lam) := by
  rw [sup_comm, sup_inf_left, sup_comm lam μ, sup_comm lam ν]

end DensityAndDistributivity

/-! ### 4. Riesz decomposition, $2 \times 2$ refinement, and total-variation join–meet identity -/

section RieszAndTotalVariation

variable {X : Type*} [MeasurableSpace X]

/-- **Riesz decomposition in the cone of σ-finite measures**: if `μ` and `ν` are σ-finite and
`σ ≤ μ + ν`, then `σ` splits as `σ = σ₁ + σ₂` for σ-finite measures `σ₁ ≤ μ` and `σ₂ ≤ ν`. -/
theorem exists_add_eq_of_le_add {σ μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    (h : σ ≤ μ + ν) :
    ∃ σ₁ σ₂ : Measure X, SigmaFinite σ₁ ∧ SigmaFinite σ₂ ∧ σ₁ ≤ μ ∧ σ₂ ≤ ν ∧ σ = σ₁ + σ₂ := by
  let ρ : Measure X := μ + ν
  let f : X → ℝ≥0∞ := μ.rnDeriv ρ
  let g : X → ℝ≥0∞ := ν.rnDeriv ρ
  have hf : Measurable f := measurable_rnDeriv μ ρ
  have hg : Measurable g := measurable_rnDeriv ν ρ
  have hμ : ρ.withDensity f = μ :=
    withDensity_rnDeriv_eq μ ρ (absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hν : ρ.withDensity g = ν :=
    withDensity_rnDeriv_eq ν ρ (absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have hfg_eq : ρ.withDensity (f + g) = ρ.withDensity 1 := by
    rw [withDensity_add_left hf, hμ, hν, withDensity_one]
  have hfg_ae_ρ : f + g =ᵐ[ρ] 1 :=
    (withDensity_eq_iff_of_sigmaFinite (hf.add hg).aemeasurable measurable_one.aemeasurable).1
      hfg_eq
  have hfg_ae_σ : f + g =ᵐ[σ] 1 := (absolutelyContinuous_of_le h).ae_eq hfg_ae_ρ
  let σ₁ : Measure X := σ.withDensity f
  let σ₂ : Measure X := σ.withDensity g
  have hle_wd (k : X → ℝ≥0∞) : σ.withDensity k ≤ ρ.withDensity k :=
    le_iff.2 fun A hA ↦ by
      rw [withDensity_apply _ hA, withDensity_apply _ hA]
      exact lintegral_mono' (restrict_mono Subset.rfl h) le_rfl
  have hσ₁_le : σ₁ ≤ μ := hμ ▸ hle_wd f
  have hσ₂_le : σ₂ ≤ ν := hν ▸ hle_wd g
  have hσ_eq : σ = σ₁ + σ₂ :=
    withDensity_one.symm.trans ((withDensity_congr_ae hfg_ae_σ.symm).trans
      (withDensity_add_left hf g))
  exact ⟨σ₁, σ₂, sigmaFinite_of_le μ hσ₁_le, sigmaFinite_of_le ν hσ₂_le, hσ₁_le, hσ₂_le, hσ_eq⟩

/-- **Finite-sum Riesz decomposition**: if each `μ i` (`i ∈ s`) is σ-finite and
`σ ≤ ∑ i ∈ s, μ i`, then `σ = ∑ i ∈ s, τ i` for σ-finite measures `τ i ≤ μ i`. -/
theorem exists_finset_sum_eq_of_le_sum {ι : Type*} (s : Finset ι) {σ : Measure X}
    {μ : ι → Measure X} [∀ i, SigmaFinite (μ i)] (h : σ ≤ ∑ i ∈ s, μ i) :
    ∃ τ : ι → Measure X, (∀ i ∈ s, SigmaFinite (τ i)) ∧ (∀ i ∈ s, τ i ≤ μ i) ∧
      σ = ∑ i ∈ s, τ i := by
  classical
  induction s using Finset.induction_on generalizing σ with
  | empty =>
    have h0 : σ = 0 := nonpos_iff_eq_zero'.1 (by simpa using h)
    exact ⟨fun _ ↦ 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim,
      fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simp [h0]⟩
  | @insert a s has ih =>
    have hsum_sf : SigmaFinite (∑ i ∈ s, μ i) := by
      clear h ih σ a has
      induction s using Finset.induction_on with
      | empty => simpa using (inferInstance : SigmaFinite (0 : Measure X))
      | @insert b t hbt iht =>
        rw [Finset.sum_insert hbt]
        exact Add.sigmaFinite _ _
    rw [Finset.sum_insert has] at h
    obtain ⟨σ₁, σ₂, hsf₁, _, hle₁, hle₂, rfl⟩ := exists_add_eq_of_le_add h
    obtain ⟨τ, hτ_sf, hτ_le, hσ₂_eq⟩ := ih hle₂
    refine ⟨Function.update τ a σ₁, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | his
      · simpa using hsf₁
      · simpa [show i ≠ a from fun hEq ↦ has (hEq ▸ his)] using hτ_sf i his
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | his
      · simpa using hle₁
      · simpa [show i ≠ a from fun hEq ↦ has (hEq ▸ his)] using hτ_le i his
    · rw [Finset.sum_insert has, Function.update_self, hσ₂_eq]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact (Function.update_of_ne (fun hEq : i = a ↦ has (hEq ▸ hi)) σ₁ τ).symm

/-- **$2 \times 2$ Riesz refinement property**: whenever `ν₁` and `ν₂` are finite measures and
`μ₁ + μ₂ = ν₁ + ν₂`, there exist four finite measures `τ₁₁, τ₁₂, τ₂₁, τ₂₂` refining both
splittings row-wise and column-wise. -/
theorem exists_refinement_of_add_eq_add {μ₁ μ₂ ν₁ ν₂ : Measure X}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (h : μ₁ + μ₂ = ν₁ + ν₂) :
    ∃ τ₁₁ τ₁₂ τ₂₁ τ₂₂ : Measure X,
      IsFiniteMeasure τ₁₁ ∧ IsFiniteMeasure τ₁₂ ∧ IsFiniteMeasure τ₂₁ ∧ IsFiniteMeasure τ₂₂ ∧
      μ₁ = τ₁₁ + τ₁₂ ∧ μ₂ = τ₂₁ + τ₂₂ ∧ ν₁ = τ₁₁ + τ₂₁ ∧ ν₂ = τ₁₂ + τ₂₂ := by
  have hle : μ₁ ≤ ν₁ + ν₂ := h ▸ Measure.le_add_right le_rfl
  obtain ⟨τ₁₁, τ₁₂, _, _, h11, h12, hμ₁⟩ := exists_add_eq_of_le_add hle
  have hfin₁₁ : IsFiniteMeasure τ₁₁ := isFiniteMeasure_of_le ν₁ h11
  have hfin₁₂ : IsFiniteMeasure τ₁₂ := isFiniteMeasure_of_le ν₂ h12
  let τ₂₁ : Measure X := ν₁ - τ₁₁
  let τ₂₂ : Measure X := ν₂ - τ₁₂
  have hν₁ : ν₁ = τ₁₁ + τ₂₁ := by rw [add_comm, sub_add_cancel_of_le h11]
  have hν₂ : ν₂ = τ₁₂ + τ₂₂ := by rw [add_comm, sub_add_cancel_of_le h12]
  have hμ₂ : μ₂ = τ₂₁ + τ₂₂ := by
    ext1 A hA
    have hEq := congrArg (fun m : Measure X ↦ m A) h
    rw [hμ₁, hν₁, hν₂] at hEq
    simp only [add_apply] at hEq ⊢
    have htop : (τ₁₁ A + τ₁₂ A) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top τ₁₁ A, measure_ne_top τ₁₂ A⟩
    have hrearr : (τ₁₁ A + τ₁₂ A) + μ₂ A = (τ₁₁ A + τ₁₂ A) + (τ₂₁ A + τ₂₂ A) := by
      calc
        (τ₁₁ A + τ₁₂ A) + μ₂ A = (τ₁₁ A + τ₂₁ A) + (τ₁₂ A + τ₂₂ A) := hEq
        _ = (τ₁₁ A + τ₁₂ A) + (τ₂₁ A + τ₂₂ A) := by ac_rfl
    exact (ENNReal.add_right_inj htop).1 hrearr
  exact ⟨τ₁₁, τ₁₂, τ₂₁, τ₂₂, hfin₁₁, hfin₁₂, inferInstance, inferInstance, hμ₁, hμ₂, hν₁, hν₂⟩

/-- Whenever `μ` is a finite measure and `ν` is an arbitrary measure, the orthogonal excesses
`μ - (μ ⊓ ν)` and `ν - (μ ⊓ ν)` are mutually singular. -/
theorem mutuallySingular_sub_inf (μ ν : Measure X) [IsFiniteMeasure μ] :
    (μ - (μ ⊓ ν)) ⟂ₘ (ν - (μ ⊓ ν)) := by
  have hfin_inf : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hadd : ((μ - (μ ⊓ ν)) ⊓ (ν - (μ ⊓ ν))) + (μ ⊓ ν) = 0 + (μ ⊓ ν) := by
    rw [zero_add, ← add_inf_add_right, sub_add_cancel_of_le inf_le_left,
      sub_add_cancel_of_le inf_le_right]
  have h0 : (μ - (μ ⊓ ν)) ⊓ (ν - (μ ⊓ ν)) = 0 := by
    ext1 A _
    have hEq := congrArg (fun m : Measure X ↦ m A) hadd
    simp only [add_apply, zero_apply] at hEq
    exact (ENNReal.add_left_inj (measure_ne_top (μ ⊓ ν) A)).1 (by simpa using hEq)
  exact mutuallySingular_iff_disjoint.2 (disjoint_iff.2 h0)

/-- Orthogonal decomposition of the lattice join into the overlap plus both mutually singular
excesses whenever `μ` is finite: `μ ⊔ ν = (μ ⊓ ν) + (μ - (μ ⊓ ν)) + (ν - (μ ⊓ ν))`. -/
theorem sup_eq_inf_add_sub_inf_add_sub_inf (μ ν : Measure X) [IsFiniteMeasure μ] :
    μ ⊔ ν = (μ ⊓ ν) + (μ - (μ ⊓ ν)) + (ν - (μ ⊓ ν)) := by
  have hfin_inf : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hsum : (μ ⊓ ν) + (μ ⊔ ν) =
      (μ ⊓ ν) + ((μ ⊓ ν) + (μ - (μ ⊓ ν)) + (ν - (μ ⊓ ν))) := by
    calc
      (μ ⊓ ν) + (μ ⊔ ν) = μ + ν := inf_add_sup μ ν
      _ = ((μ - (μ ⊓ ν)) + (μ ⊓ ν)) + ((ν - (μ ⊓ ν)) + (μ ⊓ ν)) := by
            rw [sub_add_cancel_of_le inf_le_left, sub_add_cancel_of_le inf_le_right]
      _ = (μ ⊓ ν) + ((μ ⊓ ν) + (μ - (μ ⊓ ν)) + (ν - (μ ⊓ ν))) := by ac_rfl
  ext1 A _
  have hEq := congrArg (fun m : Measure X ↦ m A) hsum
  simp only [add_apply] at hEq ⊢
  exact (ENNReal.add_right_inj (measure_ne_top (μ ⊓ ν) A)).1 hEq

/-- **Total-variation join–meet identity (`ℝ≥0∞`)**: for finite measures `μ` and `ν`,
`(μ ⊔ ν) Set.univ = (μ ⊓ ν) Set.univ + etvDist μ ν`. -/
theorem sup_univ_eq_inf_univ_add_etvDist (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ ⊔ ν) univ = (μ ⊓ ν) univ + etvDist μ ν := by
  have hfin_inf : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  obtain ⟨S, hS, hμS, hνSc⟩ := mutuallySingular_sub_inf μ ν
  have hle_on {α₁ α₂ : Measure X} [IsFiniteMeasure α₁] (h1 : μ ⊓ ν ≤ α₁) (h2 : μ ⊓ ν ≤ α₂)
      {T : Set X} (hsub0 : (α₁ - (μ ⊓ ν)) T = 0) : α₁.restrict T ≤ α₂.restrict T :=
    le_iff.2 fun A hA ↦ by
      have hAT : α₁ (A ∩ T) = (μ ⊓ ν) (A ∩ T) := by
        have hEq := congrArg (fun m : Measure X ↦ m (A ∩ T)) (sub_add_cancel_of_le h1)
        simpa [add_apply, measure_mono_null inter_subset_right hsub0] using hEq.symm
      rw [restrict_apply hA, restrict_apply hA, hAT]
      exact h2 (A ∩ T)
  have hμ_le_on : μ.restrict S ≤ ν.restrict S := hle_on inf_le_left inf_le_right hμS
  have hν_le_on : ν.restrict Sᶜ ≤ μ.restrict Sᶜ := hle_on inf_le_right inf_le_left hνSc
  have hetv : etvDist μ ν = (μ - (μ ⊓ ν)) univ + (ν - (μ ⊓ ν)) univ := by
    rw [← etvDist_restrict_add_compl hS, etvDist_of_le hμ_le_on, etvDist_comm (μ.restrict Sᶜ),
      etvDist_of_le hν_le_on]
    have h₁ : ν.restrict S univ - μ.restrict S univ = (ν - (μ ⊓ ν)) univ := by
      have hνS : (ν - (μ ⊓ ν)) univ = (ν - (μ ⊓ ν)) S := by
        rw [← measure_add_measure_compl hS, hνSc, add_zero]
      have hinfS : (μ ⊓ ν) S = μ S :=
        le_antisymm ((inf_le_left : μ ⊓ ν ≤ μ) S) (by
          have hle : μ.restrict S ≤ μ.restrict S ⊓ ν.restrict S :=
            le_inf (le_refl (μ.restrict S)) hμ_le_on
          simpa [← restrict_inf μ ν hS, restrict_apply_univ] using hle univ)
      rw [hνS, sub_apply hS inf_le_right, hinfS, restrict_apply_univ, restrict_apply_univ]
    have h₂ : μ.restrict Sᶜ univ - ν.restrict Sᶜ univ = (μ - (μ ⊓ ν)) univ := by
      have hμSc : (μ - (μ ⊓ ν)) univ = (μ - (μ ⊓ ν)) Sᶜ := by
        rw [← measure_add_measure_compl hS, hμS, zero_add]
      have hinfSc : (μ ⊓ ν) Sᶜ = ν Sᶜ :=
        le_antisymm ((inf_le_right : μ ⊓ ν ≤ ν) Sᶜ) (by
          have hle : ν.restrict Sᶜ ≤ μ.restrict Sᶜ ⊓ ν.restrict Sᶜ :=
            le_inf hν_le_on (le_refl (ν.restrict Sᶜ))
          simpa [← restrict_inf μ ν hS.compl, restrict_apply_univ] using hle univ)
      rw [hμSc, sub_apply hS.compl inf_le_left, hinfSc, restrict_apply_univ, restrict_apply_univ]
    rw [h₁, h₂, add_comm]
  rw [sup_eq_inf_add_sub_inf_add_sub_inf, add_apply, add_apply, add_assoc, hetv]

/-- Extended total-variation distance between finite measures equals the excess of total join mass
over total meet mass: `etvDist μ ν = (μ ⊔ ν) Set.univ - (μ ⊓ ν) Set.univ`. -/
theorem etvDist_eq_sup_univ_sub_inf_univ (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist μ ν = (μ ⊔ ν) univ - (μ ⊓ ν) univ := by
  have hfin_inf : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  rw [sup_univ_eq_inf_univ_add_etvDist, add_comm,
    ENNReal.add_sub_cancel_right (measure_ne_top (μ ⊓ ν) univ)]

/-- Real-valued total-variation distance between finite measures equals the difference between the
real total masses of `μ ⊔ ν` and `μ ⊓ ν`. -/
theorem tvDist_eq_sup_real_univ_sub_inf_real_univ (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = (μ ⊔ ν).real univ - (μ ⊓ ν).real univ := by
  have hfin_inf : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have h := congrArg ENNReal.toReal (sup_univ_eq_inf_univ_add_etvDist μ ν)
  rw [ENNReal.toReal_add (measure_ne_top (μ ⊓ ν) univ) (etvDist_ne_top μ ν),
    ← measureReal_def, ← measureReal_def, ← tvDist] at h
  linarith

end RieszAndTotalVariation

/-! ### 5. Domain-authentic witnesses and sharpness counterexamples on `ℝ` -/

section RealWitnesses

/-- Disjoint point masses `dirac 0` and `dirac 1` on `ℝ` have zero lattice meet. -/
@[simp]
theorem inf_dirac_zero_dirac_one_real :
    (dirac (0 : ℝ) ⊓ dirac 1) = 0 := by
  have hsing : dirac (0 : ℝ) ⟂ₘ dirac (1 : ℝ) := by
    refine ⟨{1}, measurableSet_singleton 1, ?_, ?_⟩
    · rw [dirac_apply' 0 (measurableSet_singleton 1), indicator_of_notMem (by norm_num)]
    · rw [dirac_apply' 1 (measurableSet_singleton 1).compl, indicator_of_notMem (by simp)]
  exact disjoint_iff.1 hsing.disjoint

/-- Disjoint point masses `dirac 0` and `dirac 1` on `ℝ` have lattice join equal to their sum. -/
@[simp]
theorem sup_dirac_zero_dirac_one_real :
    dirac (0 : ℝ) ⊔ dirac 1 = dirac (0 : ℝ) + dirac 1 := by
  refine MutuallySingular.sup_eq_add ?_
  rw [mutuallySingular_iff_disjoint, disjoint_iff, inf_dirac_zero_dirac_one_real]
  rfl

/-- Total mass of the lattice join `dirac 0 ⊔ dirac 1` on `ℝ` equals `2`. -/
theorem sup_dirac_zero_dirac_one_real_univ :
    (dirac (0 : ℝ) ⊔ dirac 1) univ = 2 := by
  rw [sup_dirac_zero_dirac_one_real, add_apply, dirac_apply' 0 MeasurableSet.univ,
    dirac_apply' 1 MeasurableSet.univ]
  norm_num

/-- Sharpness witness on `ℝ` for `MeasureTheory.Measure.sup_eq_add_iff`: without finiteness,
`(⊤ : Measure ℝ) ⊔ ⊤ = ⊤ + ⊤`, yet `(⊤ : Measure ℝ)` is not mutually singular with itself. -/
theorem top_sup_top_eq_add_and_not_mutuallySingular_real :
    (⊤ : Measure ℝ) ⊔ ⊤ = ⊤ + ⊤ ∧ ¬ ((⊤ : Measure ℝ) ⟂ₘ ⊤) := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have htop0 : (⊤ : Measure ℝ) = 0 := by
    have hdisj : (⊤ : Measure ℝ) ⊓ ⊤ = ⊥ := disjoint_iff.1 h.disjoint
    rw [inf_idem] at hdisj
    exact hdisj
  have h1 : (⊤ : Measure ℝ) univ = 0 := by simp [htop0]
  have hne : (univ : Set ℝ).Nonempty := ⟨0, mem_univ 0⟩
  have h2 : (⊤ : Measure ℝ) univ = ∞ := OuterMeasure.top_apply hne
  exact ENNReal.top_ne_zero (h2.symm.trans h1)

/-- Nontrivial overlapping finite-measure witness on `ℝ`: Lebesgue restrictions to `[0, 2]` and
`[1, 3]` have positive finite overlap `(μ ⊓ ν) univ = 1`, join mass `(μ ⊔ ν) univ = 3`, and
total-variation distance `etvDist μ ν = 2`. -/
theorem exists_finite_measures_nontrivial_inf_and_sup_real :
    ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      (μ ⊓ ν) univ = 1 ∧ (μ ⊔ ν) univ = 3 ∧ etvDist μ ν = 2 := by
  let A : Set ℝ := Icc 0 2
  let B : Set ℝ := Icc 1 3
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  let μ : Measure ℝ := volume.restrict A
  let ν : Measure ℝ := volume.restrict B
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by simp [μ, A, Real.volume_Icc]⟩
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by simp [ν, B, Real.volume_Icc]⟩
  have hμ_dens : volume.withDensity (A.indicator 1) = μ := withDensity_indicator_one hA
  have hν_dens : volume.withDensity (B.indicator 1) = ν := withDensity_indicator_one hB
  have hinf_eq : μ ⊓ ν = volume.restrict (Icc 1 2) := by
    have h1 : A ∩ B = Icc 1 2 := by
      ext x
      simp only [A, B, mem_inter_iff, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ ↦ ⟨h3, h2⟩,
        fun ⟨h2, h3⟩ ↦ ⟨⟨by linarith, h3⟩, ⟨h2, by linarith⟩⟩⟩
    rw [← hμ_dens, ← hν_dens, withDensity_inf volume (measurable_one.indicator hA)
      (measurable_one.indicator hB)]
    have hind : A.indicator (1 : ℝ → ℝ≥0∞) ⊓ B.indicator 1 = (A ∩ B).indicator 1 := by
      ext x
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    rw [hind, h1, withDensity_indicator_one measurableSet_Icc]
  have hinf_u : (μ ⊓ ν) univ = 1 := by rw [hinf_eq, restrict_apply_univ, Real.volume_Icc]; norm_num
  have hμ_u : μ univ = 2 := by rw [restrict_apply_univ, Real.volume_Icc]; norm_num
  have hν_u : ν univ = 2 := by rw [restrict_apply_univ, Real.volume_Icc]; norm_num
  have hsup_u : (μ ⊔ ν) univ = 3 := by
    have hmod := congrArg (fun m : Measure ℝ ↦ m univ) (inf_add_sup μ ν)
    simp only [add_apply, hinf_u, hμ_u, hν_u] at hmod
    have h4 : (1 : ℝ≥0∞) + (μ ⊔ ν) univ = 1 + 3 := by
      calc
        (1 : ℝ≥0∞) + (μ ⊔ ν) univ = 2 + 2 := hmod
        _ = 1 + 3 := by norm_num
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h4
  have hetv : etvDist μ ν = 2 := by
    have h3 : (3 : ℝ≥0∞) = 2 + 1 := by norm_num
    rw [etvDist_eq_sup_univ_sub_inf_univ, hsup_u, hinf_u, h3,
      ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  exact ⟨μ, ν, hμ_fin, hν_fin, hinf_u, hsup_u, hetv⟩

end RealWitnesses

end MeasureTheory.Measure
