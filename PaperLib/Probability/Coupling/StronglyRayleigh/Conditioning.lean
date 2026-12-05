module

public import PaperLib.Probability.Coupling.StronglyRayleigh.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditioning Closure, the Rayleigh Inequality, and Shrinking Marginals

This module develops coordinate projection (`restrictComplPMF`, `restrictNePMF`) and conditioning
(`condIn`, `condOut`, `condSet`, `condInFull`, `condOutFull`, `condSetFull`) for probability
distributions on finite Boolean cubes (`PMF (Finset ι)`), proves that Strongly Rayleigh and
$k$-homogeneous distributions are closed under conditioning on arbitrary positive-probability
cylinder events, establishes the two-variable real multiaffine Rayleigh inequality, pairwise
negative correlation, and the Shrinking Marginals Lemma under positive conditioning, and constructs
concrete positive and negative non-vacuity witnesses on `Fin 2`.

## Main declarations

* **Subset embeddings & coordinate restriction**: `PaperLib.ProbabilityTheory.liftComplFinset`,
  `PaperLib.ProbabilityTheory.liftNeFinset`, `PaperLib.ProbabilityTheory.condSetEquiv`,
  `PaperLib.ProbabilityTheory.finsetMemEquiv`, `PaperLib.ProbabilityTheory.finsetNotMemEquiv`,
  `PaperLib.ProbabilityTheory.restrictComplPMF`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.restrictCompl`,
  `PaperLib.ProbabilityTheory.restrictNePMF`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.restrictNe`.
* **Conditioning closure**: `PaperLib.ProbabilityTheory.condIn`,
  `PaperLib.ProbabilityTheory.condOut`, `PaperLib.ProbabilityTheory.condSet`,
  `PaperLib.ProbabilityTheory.condInFull`, `PaperLib.ProbabilityTheory.condOutFull`,
  `PaperLib.ProbabilityTheory.condSetFull`,
  `PaperLib.ProbabilityTheory.rename_generatingPoly_condIn`,
  `PaperLib.ProbabilityTheory.rename_generatingPoly_condOut`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.condIn`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.condOut`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.condSet`,
  `PaperLib.ProbabilityTheory.IsHomogeneousDist.condIn`,
  `PaperLib.ProbabilityTheory.IsHomogeneousDist.condOut`,
  `PaperLib.ProbabilityTheory.IsHomogeneousDist.condSet`,
  `PaperLib.ProbabilityTheory.marginal_eq_condIn_add_condOut`.
* **Rayleigh inequality, negative correlation & shrinking marginals**:
  `PaperLib.ProbabilityTheory.rayleigh_nonneg_of_isHalfPlaneStable_finTwo`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.eventProb_pair_le_mul_marginal`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.covariance_mem_nonpos`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.marginal_condIn_le`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.marginal_le_marginal_condOut`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.marginal_condIn_le_marginal_condOut`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.marginal_condSet_le`.
* **Witnesses on `Fin 2`**: `PaperLib.ProbabilityTheory.unifSingletonFinTwoPMF`,
  `PaperLib.ProbabilityTheory.isHomogeneousDist_unifSingletonFinTwoPMF`,
  `PaperLib.ProbabilityTheory.isStronglyRayleigh_unifSingletonFinTwoPMF`,
  `PaperLib.ProbabilityTheory.strict_negative_correlation_unifSingletonFinTwoPMF`,
  `PaperLib.ProbabilityTheory.correlatedPairFinTwoPMF`,
  `PaperLib.ProbabilityTheory.not_isStronglyRayleigh_correlatedPairFinTwoPMF`.

## References

* J. Borcea, P. Brändén, and T. M. Liggett, *Negative dependence and the geometry of polynomials*,
  J. Amer. Math. Soc. **22** (2009), 521–567. DOI: `10.1090/s0894-0347-08-00618-8`.
* R. Pemantle, *Towards a theory of negative dependence*, J. Math. Phys. **41** (2000), 1371–1390.
  DOI: `10.1063/1.533200`.
* P. Brändén, *Polynomials with the half-plane property and matroid theory*, Adv. Math. **216**
  (2007), 302–320. DOI: `10.1016/j.aim.2007.05.011`.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016.
  DOI: `10.1017/9781316672815`.
* O. Häggström, *Finite Markov Chains and Algorithmic Applications*, Cambridge University Press,
  2002. DOI: `10.1017/cbo9780511613586`.
-/

public section

open scoped BigOperators ENNReal
open MvPolynomial

namespace PaperLib.ProbabilityTheory

/-! ### Subset Embeddings and Coordinate Equivalences -/

section ConditioningLiftBase

variable {ι : Type*}

/-- Embedding of `Finset {j : ι // j ∉ C}` into `Finset ι` via `Subtype.val`. -/
def liftComplFinset (C : Finset ι) (T : Finset {j : ι // j ∉ C}) : Finset ι :=
  T.map (Function.Embedding.subtype fun j ↦ j ∉ C)

theorem liftComplFinset_def (C : Finset ι) (T : Finset {j : ι // j ∉ C}) :
    liftComplFinset C T = T.map (Function.Embedding.subtype fun j ↦ j ∉ C) := by rfl

@[simp, grind =] theorem mem_liftComplFinset {C : Finset ι} {T : Finset {j : ι // j ∉ C}} {x : ι} :
    x ∈ liftComplFinset C T ↔ ∃ hx : x ∉ C, ⟨x, hx⟩ ∈ T := by simp [liftComplFinset]

@[simp, grind =] theorem card_liftComplFinset (C : Finset ι) (T : Finset {j : ι // j ∉ C}) :
    (liftComplFinset C T).card = T.card := Finset.card_map _

theorem disjoint_liftComplFinset (C : Finset ι) (T : Finset {j : ι // j ∉ C}) :
    Disjoint C (liftComplFinset C T) :=
  Finset.disjoint_left.mpr fun _ hxC hxT ↦ (mem_liftComplFinset.mp hxT).1 hxC

theorem liftComplFinset_injective (C : Finset ι) : Function.Injective (liftComplFinset C) :=
  Finset.map_injective _

/-- Embedding of `Finset {j : ι // j ≠ i}` into `Finset ι`. -/
def liftNeFinset (i : ι) (T : Finset {j : ι // j ≠ i}) : Finset ι :=
  T.map (Function.Embedding.subtype fun j ↦ j ≠ i)

theorem liftNeFinset_def (i : ι) (T : Finset {j : ι // j ≠ i}) :
    liftNeFinset i T = T.map (Function.Embedding.subtype fun j ↦ j ≠ i) := by rfl

@[simp, grind =] theorem mem_liftNeFinset {i : ι} {T : Finset {j : ι // j ≠ i}} {x : ι} :
    x ∈ liftNeFinset i T ↔ ∃ hx : x ≠ i, ⟨x, hx⟩ ∈ T := by simp [liftNeFinset]

theorem notMem_liftNeFinset_self (i : ι) (T : Finset {j : ι // j ≠ i}) :
    i ∉ liftNeFinset i T := by simp

@[simp, grind =] theorem card_liftNeFinset (i : ι) (T : Finset {j : ι // j ≠ i}) :
    (liftNeFinset i T).card = T.card := Finset.card_map _

theorem liftNeFinset_injective (i : ι) : Function.Injective (liftNeFinset i) :=
  Finset.map_injective _

@[simp, grind =] theorem liftNeFinset_empty (i : ι) :
    liftNeFinset i (∅ : Finset {j : ι // j ≠ i}) = ∅ := by simp [liftNeFinset]

@[simp, grind =] theorem liftNeFinset_subset_iff {i : ι} {T₁ T₂ : Finset {j : ι // j ≠ i}} :
    liftNeFinset i T₁ ⊆ liftNeFinset i T₂ ↔ T₁ ⊆ T₂ := by simp [liftNeFinset]

end ConditioningLiftBase

section ConditioningLiftDecidable

variable {ι : Type*} [DecidableEq ι]

@[simp, grind =] theorem subtype_liftComplFinset (C : Finset ι) (T : Finset {j : ι // j ∉ C}) :
    (liftComplFinset C T).subtype (fun j ↦ j ∉ C) = T := by
  ext ⟨x, hx⟩; simp [Finset.mem_subtype, hx]

theorem liftComplFinset_subtype_of_disjoint {C S : Finset ι} (h : Disjoint C S) :
    liftComplFinset C (S.subtype fun j ↦ j ∉ C) = S := by
  ext x
  simp only [mem_liftComplFinset, Finset.mem_subtype]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Finset.disjoint_right.mp h hx, hx⟩⟩

theorem liftComplFinset_subtype_sdiff (C S : Finset ι) :
    liftComplFinset C (S.subtype fun j ↦ j ∉ C) = S \ C := by
  ext x
  simp only [mem_liftComplFinset, Finset.mem_subtype, Finset.mem_sdiff]
  exact ⟨fun ⟨hxC, hxS⟩ ↦ ⟨hxS, hxC⟩, fun ⟨hxS, hxC⟩ ↦ ⟨hxC, hxS⟩⟩

/-- Bijection between `Finset {j : ι // j ∉ A ∪ B}` and `{S : Finset ι // A ⊆ S ∧ Disjoint B S}`
when `Disjoint A B`. -/
def condSetEquiv {A B : Finset ι} (hAB : Disjoint A B) :
    Finset {j : ι // j ∉ A ∪ B} ≃ {S : Finset ι // A ⊆ S ∧ Disjoint B S} where
  toFun T := ⟨A ∪ liftComplFinset (A ∪ B) T, Finset.subset_union_left, by
    rw [Finset.disjoint_union_right]
    exact ⟨hAB.symm, (disjoint_liftComplFinset (A ∪ B) T).mono_left Finset.subset_union_right⟩⟩
  invFun S := (S.1 \ A).subtype fun j ↦ j ∉ A ∪ B
  left_inv T := by
    ext ⟨j, hj⟩
    have hjA : j ∉ A := fun hA ↦ hj (Finset.mem_union_left B hA)
    simp [Finset.mem_subtype, hjA, hj]
  right_inv := by
    rintro ⟨S, hAS, hBS⟩; apply Subtype.ext; ext x
    simp only [Finset.mem_union, mem_liftComplFinset, Finset.mem_subtype, Finset.mem_sdiff]
    by_cases hxA : x ∈ A
    · exact ⟨fun _ ↦ hAS hxA, fun _ ↦ Or.inl hxA⟩
    · refine ⟨fun h ↦ (h.resolve_left hxA).2.1, fun hxS ↦ Or.inr ⟨?_, hxS, hxA⟩⟩
      rintro (hxA' | hxB); exacts [hxA hxA', Finset.disjoint_left.mp hBS hxB hxS]

@[simp, grind =] theorem coe_condSetEquiv_apply {A B : Finset ι} (hAB : Disjoint A B)
    (T : Finset {j : ι // j ∉ A ∪ B}) :
    (condSetEquiv hAB T : Finset ι) = A ∪ liftComplFinset (A ∪ B) T := by rfl

@[simp, grind =] theorem condSetEquiv_symm_apply {A B : Finset ι} (hAB : Disjoint A B)
    (S : {S : Finset ι // A ⊆ S ∧ Disjoint B S}) :
    (condSetEquiv hAB).symm S = (S.1 \ A).subtype fun j ↦ j ∉ A ∪ B := by rfl

@[grind =] theorem erase_insert_liftNeFinset (i : ι) (T : Finset {j : ι // j ≠ i}) :
    (insert i (liftNeFinset i T)).erase i = liftNeFinset i T :=
  Finset.erase_insert (notMem_liftNeFinset_self i T)

@[simp, grind =] theorem subtype_liftNeFinset (i : ι) (T : Finset {j : ι // j ≠ i}) :
    (liftNeFinset i T).subtype (fun j ↦ j ≠ i) = T := by
  ext ⟨x, hx⟩; simp [Finset.mem_subtype, hx]

@[simp, grind =] theorem subtype_insert_liftNeFinset (i : ι) (T : Finset {j : ι // j ≠ i}) :
    (insert i (liftNeFinset i T)).subtype (fun j ↦ j ≠ i) = T := by
  ext ⟨x, hx⟩; simp [Finset.mem_subtype, hx]

@[simp, grind =] theorem liftNeFinset_insert (i : ι) (j : {j : ι // j ≠ i})
    (T : Finset {j : ι // j ≠ i}) :
    liftNeFinset i (insert j T) = insert j.1 (liftNeFinset i T) := by
  ext x; by_cases hxj : x = j.1
  · subst hxj; simp [j.2]
  · simp [hxj, Subtype.ext_iff]

theorem liftNeFinset_subtype_erase (i : ι) (S : Finset ι) :
    liftNeFinset i ((S.erase i).subtype fun j ↦ j ≠ i) = S.erase i := by
  ext x; simp only [mem_liftNeFinset, Finset.mem_subtype, Finset.mem_erase]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hne, hxS⟩ ↦ ⟨hne, hne, hxS⟩⟩

theorem liftNeFinset_subtype_eq_erase (i : ι) (S : Finset ι) :
    liftNeFinset i (S.subtype fun j ↦ j ≠ i) = S.erase i := by
  ext x; simp only [mem_liftNeFinset, Finset.mem_subtype, Finset.mem_erase]
  exact ⟨fun ⟨hne, hxS⟩ ↦ ⟨hne, hxS⟩, fun ⟨hne, hxS⟩ ↦ ⟨hne, hxS⟩⟩

theorem liftNeFinset_subtype_of_notMem {i : ι} {S : Finset ι} (hi : i ∉ S) :
    liftNeFinset i (S.subtype fun j ↦ j ≠ i) = S := by
  rw [liftNeFinset_subtype_eq_erase, Finset.erase_eq_of_notMem hi]

/-- Bijection between `Finset {j : ι // j ≠ i}` and `{S : Finset ι // i ∈ S}`. -/
def finsetMemEquiv (i : ι) : Finset {j : ι // j ≠ i} ≃ {S : Finset ι // i ∈ S} where
  toFun T := ⟨insert i (liftNeFinset i T), Finset.mem_insert_self i _⟩
  invFun S := (S.1.erase i).subtype fun j ↦ j ≠ i
  left_inv T := by simp
  right_inv := by
    rintro ⟨S, hiS⟩; apply Subtype.ext; dsimp
    rw [liftNeFinset_subtype_erase, Finset.insert_erase hiS]

@[simp, grind =] theorem coe_finsetMemEquiv_apply (i : ι) (T : Finset {j : ι // j ≠ i}) :
    (finsetMemEquiv i T : Finset ι) = insert i (liftNeFinset i T) := by rfl

@[simp, grind =] theorem finsetMemEquiv_symm_apply (i : ι) (S : {S : Finset ι // i ∈ S}) :
    (finsetMemEquiv i).symm S = (S.1.erase i).subtype fun j ↦ j ≠ i := by rfl

/-- Bijection between `Finset {j : ι // j ≠ i}` and `{S : Finset ι // i ∉ S}`. -/
def finsetNotMemEquiv (i : ι) : Finset {j : ι // j ≠ i} ≃ {S : Finset ι // i ∉ S} where
  toFun T := ⟨liftNeFinset i T, notMem_liftNeFinset_self i T⟩
  invFun S := S.1.subtype fun j ↦ j ≠ i
  left_inv T := subtype_liftNeFinset i T
  right_inv := by rintro ⟨S, hiS⟩; apply Subtype.ext; exact liftNeFinset_subtype_of_notMem hiS

@[simp, grind =] theorem coe_finsetNotMemEquiv_apply (i : ι) (T : Finset {j : ι // j ≠ i}) :
    (finsetNotMemEquiv i T : Finset ι) = liftNeFinset i T := by rfl

@[simp, grind =] theorem finsetNotMemEquiv_symm_apply (i : ι) (S : {S : Finset ι // i ∉ S}) :
    (finsetNotMemEquiv i).symm S = S.1.subtype fun j ↦ j ≠ i := by rfl

end ConditioningLiftDecidable

/-! ### Coordinate Projection and Conditioning on Cylinder Events -/

section RestrictBase

variable {ι : Type*} [DecidableEq ι]

/-- Marginal projection of `μ : PMF (Finset ι)` onto `{j : ι // j ∉ C}`. -/
noncomputable def restrictComplPMF (μ : PMF (Finset ι)) (C : Finset ι) :
    PMF (Finset {j : ι // j ∉ C}) :=
  μ.map fun S ↦ S.subtype fun j ↦ j ∉ C

theorem restrictComplPMF_def (μ : PMF (Finset ι)) (C : Finset ι) :
    restrictComplPMF μ C = μ.map fun S ↦ S.subtype fun j ↦ j ∉ C := by rfl

/-- Marginal projection of `μ : PMF (Finset ι)` onto `{j : ι // j ≠ i}` (omitting coordinate `i`).
-/
noncomputable def restrictNePMF (μ : PMF (Finset ι)) (i : ι) :
    PMF (Finset {j : ι // j ≠ i}) :=
  μ.map fun S ↦ S.subtype fun j ↦ j ≠ i

theorem restrictNePMF_def (μ : PMF (Finset ι)) (i : ι) :
    restrictNePMF μ i = μ.map fun S ↦ S.subtype fun j ↦ j ≠ i := by rfl

@[simp, grind =] theorem map_liftNeFinset_restrictNePMF (μ : PMF (Finset ι)) (i : ι) :
    (restrictNePMF μ i).map (liftNeFinset i) = μ.map (fun S ↦ S.erase i) := by
  rw [restrictNePMF_def, PMF.map_comp]
  congr 1; funext S; exact liftNeFinset_subtype_eq_erase i S

@[simp, grind =] theorem restrictNePMF_apply [Finite ι] (μ : PMF (Finset ι)) (i : ι)
    (T : Finset {j : ι // j ≠ i}) :
    restrictNePMF μ i T = μ (insert i (liftNeFinset i T)) + μ (liftNeFinset i T) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [restrictNePMF_def, PMF.map_apply, tsum_fintype,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ i ∈ S)]
  congr 1
  · let s := Finset.univ.filter fun S : Finset ι ↦ i ∈ S
    let e : Finset {j : ι // j ≠ i} ≃ s :=
      (finsetMemEquiv i).trans (Equiv.subtypeEquivRight fun S ↦ by simp [s])
    rw [← Finset.sum_coe_sort s, ← e.sum_comp, Finset.sum_eq_single T]
    · simp [e]
    · intro U _ hne; simp [e, hne.symm]
    · simp
  · let s := Finset.univ.filter fun S : Finset ι ↦ i ∉ S
    let e : Finset {j : ι // j ≠ i} ≃ s :=
      (finsetNotMemEquiv i).trans (Equiv.subtypeEquivRight fun S ↦ by simp [s])
    rw [← Finset.sum_coe_sort s, ← e.sum_comp, Finset.sum_eq_single T]
    · simp [e]
    · intro U _ hne; simp [e, hne.symm]
    · simp

@[grind =] theorem toReal_restrictNePMF_apply [Finite ι] (μ : PMF (Finset ι)) (i : ι)
    (T : Finset {j : ι // j ≠ i}) :
    (restrictNePMF μ i T).toReal =
      (μ (insert i (liftNeFinset i T))).toReal + (μ (liftNeFinset i T)).toReal := by
  rw [restrictNePMF_apply, ENNReal.toReal_add (μ.apply_ne_top _) (μ.apply_ne_top _)]

end RestrictBase

section Conditioning

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reindex a sum over `{S : Finset ι | i ∈ S}` along `T ↦ insert i (liftNeFinset i T)`. -/
theorem sum_filter_mem_eq_sum_insert_liftNeFinset (i : ι) (f : Finset ι → ℝ) :
    (∑ S : Finset ι with i ∈ S, f S) =
      ∑ T : Finset {j : ι // j ≠ i}, f (insert i (liftNeFinset i T)) := by
  let s := Finset.univ.filter fun S : Finset ι ↦ i ∈ S
  let e : Finset {j : ι // j ≠ i} ≃ s :=
    (finsetMemEquiv i).trans (Equiv.subtypeEquivRight fun S ↦ by simp [s])
  rw [← Finset.sum_coe_sort s, ← e.sum_comp]; rfl

/-- Reindex a sum over `{S : Finset ι | i ∉ S}` along `T ↦ liftNeFinset i T`. -/
theorem sum_filter_notMem_eq_sum_liftNeFinset (i : ι) (f : Finset ι → ℝ) :
    (∑ S : Finset ι with i ∉ S, f S) = ∑ T : Finset {j : ι // j ≠ i}, f (liftNeFinset i T) := by
  let s := Finset.univ.filter fun S : Finset ι ↦ i ∉ S
  let e : Finset {j : ι // j ≠ i} ≃ s :=
    (finsetNotMemEquiv i).trans (Equiv.subtypeEquivRight fun S ↦ by simp [s])
  rw [← Finset.sum_coe_sort s, ← e.sum_comp]; rfl

/-- Decompose a sum over `Finset ι` into `i ∈ S` and `i ∉ S` fibers on `Finset {j : ι // j ≠ i}`. -/
theorem sum_finset_eq_add_liftNeFinset (i : ι) (f : Finset ι → ℝ) :
    (∑ S : Finset ι, f S) =
      (∑ T : Finset {j : ι // j ≠ i}, f (insert i (liftNeFinset i T))) +
        ∑ T : Finset {j : ι // j ≠ i}, f (liftNeFinset i T) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ i ∈ S) f,
    sum_filter_mem_eq_sum_insert_liftNeFinset, sum_filter_notMem_eq_sum_liftNeFinset]

private lemma sum_over_mem_eq_sum_condIn (i : ι) (f : Finset ι → ℝ)
    (hf0 : ∀ S, i ∉ S → f S = 0) :
    (∑ S : Finset ι, f S) = ∑ T : Finset {j : ι // j ≠ i}, f (insert i (liftNeFinset i T)) := by
  rw [sum_finset_eq_add_liftNeFinset i f,
    Finset.sum_eq_zero fun T _ ↦ hf0 _ (notMem_liftNeFinset_self i T), add_zero]

private lemma sum_over_notMem_eq_sum_condOut (i : ι) (f : Finset ι → ℝ)
    (hf0 : ∀ S, i ∈ S → f S = 0) :
    (∑ S : Finset ι, f S) = ∑ T : Finset {j : ι // j ≠ i}, f (liftNeFinset i T) := by
  rw [sum_finset_eq_add_liftNeFinset i f,
    Finset.sum_eq_zero fun T _ ↦ hf0 _ (Finset.mem_insert_self i _), zero_add]

@[simp, grind =] theorem toReal_restrictComplPMF_apply (μ : PMF (Finset ι)) (C : Finset ι)
    (T : Finset {j : ι // j ∉ C}) :
    (restrictComplPMF μ C T).toReal =
      ∑ S : Finset ι with S.subtype (fun j ↦ j ∉ C) = T, (μ S).toReal := by
  rw [restrictComplPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun S _ ↦ by split_ifs; exacts [μ.apply_ne_top S, ENNReal.zero_ne_top],
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by
    by_cases hST : T = S.subtype (fun j ↦ j ∉ C)
    · rw [ite_eq_left hST, ite_eq_left hST.symm]
    · rw [ite_eq_right hST, ite_eq_right (Ne.symm hST), ENNReal.toReal_zero]

/-- Generating polynomial of `restrictComplPMF μ C` embedded into `MvPolynomial ι ℂ`. -/
theorem rename_generatingPoly_restrictComplPMF (μ : PMF (Finset ι)) (C : Finset ι) :
    rename Subtype.val (generatingPoly (restrictComplPMF μ C)) =
      subsetSpecialize C (fun _ ↦ (1 : ℂ)) (generatingPoly μ) := by
  rw [generatingPoly_def, map_sum, subsetSpecialize_one_generatingPoly]
  simp_rw [toReal_restrictComplPMF_apply, map_mul, rename_C, map_prod, rename_X,
    Complex.ofReal_sum, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ι ↦ S.subtype fun j ↦ j ∉ C)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
  have hST : S.subtype (fun j ↦ j ∉ C) = T := (Finset.mem_filter.mp hS).2
  rw [show (∏ x ∈ T, X x.1 : MvPolynomial ι ℂ) = ∏ j ∈ S \ C, X j by
    rw [← liftComplFinset_subtype_sdiff C S, hST, liftComplFinset_def, Finset.prod_map]; rfl]

/-- Marginal projection onto `{j : ι // j ∉ C}` preserves `IsStronglyRayleigh`. -/
theorem IsStronglyRayleigh.restrictCompl {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ)
    (C : Finset ι) : IsStronglyRayleigh (restrictComplPMF μ C) := by
  rw [isStronglyRayleigh_iff, ← isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective,
    rename_generatingPoly_restrictComplPMF]
  refine (hμ.isHalfPlaneStable.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable C
    (fun _ ↦ 1)).resolve_left fun h0 ↦ ?_
  have hev := congrArg (eval (1 : ι → ℂ)) h0
  rw [eval_subsetSpecialize, map_zero] at hev
  have h1 : (fun k : ι ↦ if k ∈ C then ((1 : ℝ) : ℂ) else (1 : ι → ℂ) k) = (1 : ι → ℂ) := by
    ext; simp
  rw [h1, eval_one_generatingPoly] at hev; exact one_ne_zero hev

/-- Marginal projection onto `{j : ι // j ≠ i}` preserves `IsStronglyRayleigh`. -/
theorem IsStronglyRayleigh.restrictNe {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ) (i : ι) :
    IsStronglyRayleigh (restrictNePMF μ i) := by
  let e : {j : ι // j ∉ ({i} : Finset ι)} ≃ {j : ι // j ≠ i} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.notMem_singleton
  have heq : (restrictComplPMF μ {i}).map (Finset.map e.toEmbedding) = restrictNePMF μ i := by
    rw [restrictComplPMF_def, restrictNePMF_def, PMF.map_comp]
    congr 1; ext S ⟨x, _⟩; simp [e, Finset.mem_subtype]
  rw [← heq]; exact (hμ.restrictCompl {i}).map_equiv e

/-- Total mass identity for `condIn`. -/
theorem condIn_sum_eq_one (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i) :
    (∑ T : Finset {j : ι // j ≠ i},
      ENNReal.ofReal ((μ (insert i (liftNeFinset i T))).toReal / coordMarginal μ i)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg hi.le]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : coordMarginal μ i =
      ∑ T : Finset {j : ι // j ≠ i}, (μ (insert i (liftNeFinset i T))).toReal := by
    rw [coordMarginal_def, sum_filter_mem_eq_sum_insert_liftNeFinset]
  rw [← hsum, mul_inv_cancel₀ hi.ne', ENNReal.ofReal_one]

/-- Conditional distribution of `S \ {i}` on `{j : ι // j ≠ i}` given `i ∈ S`. -/
noncomputable def condIn (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i) :
    PMF (Finset {j : ι // j ≠ i}) :=
  PMF.ofFintype
    (fun T ↦ ENNReal.ofReal ((μ (insert i (liftNeFinset i T))).toReal / coordMarginal μ i))
    (condIn_sum_eq_one μ i hi)

theorem condIn_def (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i) :
    condIn μ i hi = PMF.ofFintype
      (fun T ↦ ENNReal.ofReal ((μ (insert i (liftNeFinset i T))).toReal / coordMarginal μ i))
      (condIn_sum_eq_one μ i hi) := by rfl

@[simp, grind =] theorem condIn_apply (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i)
    (T : Finset {j : ι // j ≠ i}) :
    condIn μ i hi T =
      ENNReal.ofReal ((μ (insert i (liftNeFinset i T))).toReal / coordMarginal μ i) := by
  rw [condIn_def, PMF.ofFintype_apply]

@[grind =] theorem toReal_condIn_apply (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i)
    (T : Finset {j : ι // j ≠ i}) :
    (condIn μ i hi T).toReal = (μ (insert i (liftNeFinset i T))).toReal / coordMarginal μ i := by
  rw [condIn_apply, ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hi.le)]

theorem condIn_apply_ne_zero_iff (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i)
    (T : Finset {j : ι // j ≠ i}) :
    condIn μ i hi T ≠ 0 ↔ μ (insert i (liftNeFinset i T)) ≠ 0 := by
  have htr : (condIn μ i hi T).toReal = 0 ↔ μ (insert i (liftNeFinset i T)) = 0 := by
    rw [toReal_condIn_apply, div_eq_zero_iff]
    simp [hi.ne', ENNReal.toReal_eq_zero_iff, μ.apply_ne_top]
  rw [ne_eq, ne_eq, ← htr, ENNReal.toReal_eq_zero_iff]; simp

/-- Generating polynomial of `condIn μ i hi` embedded via `Subtype.val`. -/
theorem rename_generatingPoly_condIn (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i) :
    rename Subtype.val (generatingPoly (condIn μ i hi)) =
      C ((coordMarginal μ i : ℂ))⁻¹ * pderiv i (generatingPoly μ) := by
  let s := Finset.univ.filter fun S : Finset ι ↦ i ∈ S
  let e : Finset {j : ι // j ≠ i} ≃ s :=
    (finsetMemEquiv i).trans (Equiv.subtypeEquivRight fun S ↦ by simp [s])
  rw [generatingPoly_def, map_sum, pderiv_generatingPoly, Finset.mul_sum,
    ← Finset.sum_coe_sort s, ← e.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, coe_finsetMemEquiv_apply,
    erase_insert_liftNeFinset, toReal_condIn_apply, map_mul, rename_C, map_prod, rename_X]
  rw [show (∏ x ∈ T, X x.1 : MvPolynomial ι ℂ) = ∏ j ∈ liftNeFinset i T, X j by
    simp [liftNeFinset, Finset.prod_map], ← mul_assoc, ← C_mul]
  congr 2; push_cast; ring

/-- Conditioning on `i ∈ S` preserves `IsStronglyRayleigh`. -/
theorem IsStronglyRayleigh.condIn {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ) (i : ι)
    (hi : 0 < coordMarginal μ i) :
    IsStronglyRayleigh (PaperLib.ProbabilityTheory.condIn μ i hi) := by
  rw [isStronglyRayleigh_iff, ← isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective,
    rename_generatingPoly_condIn, isHalfPlaneStable_mul_iff, isHalfPlaneStable_C_iff]
  refine ⟨inv_ne_zero (Complex.ofReal_ne_zero.mpr hi.ne'), ?_⟩
  refine (hμ.isHalfPlaneStable.pderiv_eq_zero_or_isHalfPlaneStable i).resolve_left fun h0 ↦ ?_
  have hev := congrArg (eval (1 : ι → ℂ)) h0
  rw [marginal_eq_eval_pderiv_one, map_zero, Complex.ofReal_eq_zero] at hev; exact hi.ne' hev

/-- Conditioning a $k$-homogeneous distribution on `i ∈ S` yields a $(k - 1)$-homogeneous
distribution. -/
theorem IsHomogeneousDist.condIn {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsHomogeneousDist μ k)
    (i : ι) (hi : 0 < coordMarginal μ i) :
    IsHomogeneousDist (PaperLib.ProbabilityTheory.condIn μ i hi) (k - 1) := by
  rw [isHomogeneousDist_iff] at hμ ⊢; intro T hT
  have hS := hμ (insert i (liftNeFinset i T)) ((condIn_apply_ne_zero_iff μ i hi T).mp hT)
  rw [Finset.card_insert_of_notMem (notMem_liftNeFinset_self i T), card_liftNeFinset] at hS; omega

/-- Total mass identity for `condOut`. -/
theorem condOut_sum_eq_one (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1) :
    (∑ T : Finset {j : ι // j ≠ i},
      ENNReal.ofReal ((μ (liftNeFinset i T)).toReal / (1 - coordMarginal μ i))) = 1 := by
  have h1 : 0 < 1 - coordMarginal μ i := sub_pos.mpr hi
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg h1.le]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : 1 - coordMarginal μ i =
      ∑ T : Finset {j : ι // j ≠ i}, (μ (liftNeFinset i T)).toReal := by
    rw [← sum_notMem_eq_one_sub_marginal, sum_filter_notMem_eq_sum_liftNeFinset]
  rw [← hsum, mul_inv_cancel₀ h1.ne', ENNReal.ofReal_one]

/-- Conditional distribution of `S` on `{j : ι // j ≠ i}` given `i ∉ S`. -/
noncomputable def condOut (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1) :
    PMF (Finset {j : ι // j ≠ i}) :=
  PMF.ofFintype (fun T ↦ ENNReal.ofReal ((μ (liftNeFinset i T)).toReal / (1 - coordMarginal μ i)))
    (condOut_sum_eq_one μ i hi)

theorem condOut_def (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1) :
    condOut μ i hi = PMF.ofFintype
      (fun T ↦ ENNReal.ofReal ((μ (liftNeFinset i T)).toReal / (1 - coordMarginal μ i)))
      (condOut_sum_eq_one μ i hi) := by rfl

@[simp, grind =] theorem condOut_apply (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1)
    (T : Finset {j : ι // j ≠ i}) :
    condOut μ i hi T =
      ENNReal.ofReal ((μ (liftNeFinset i T)).toReal / (1 - coordMarginal μ i)) := by
  rw [condOut_def, PMF.ofFintype_apply]

@[grind =] theorem toReal_condOut_apply (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1)
    (T : Finset {j : ι // j ≠ i}) :
    (condOut μ i hi T).toReal = (μ (liftNeFinset i T)).toReal / (1 - coordMarginal μ i) := by
  rw [condOut_apply, ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (sub_pos.mpr hi).le)]

theorem condOut_apply_ne_zero_iff (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1)
    (T : Finset {j : ι // j ≠ i}) :
    condOut μ i hi T ≠ 0 ↔ μ (liftNeFinset i T) ≠ 0 := by
  have h1 : 0 < 1 - coordMarginal μ i := sub_pos.mpr hi
  have htr : (condOut μ i hi T).toReal = 0 ↔ μ (liftNeFinset i T) = 0 := by
    rw [toReal_condOut_apply, div_eq_zero_iff]
    simp [h1.ne', ENNReal.toReal_eq_zero_iff, μ.apply_ne_top]
  rw [ne_eq, ne_eq, ← htr, ENNReal.toReal_eq_zero_iff]; simp

/-- Generating polynomial of `condOut μ i hi` embedded via `Subtype.val`. -/
theorem rename_generatingPoly_condOut (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1) :
    rename Subtype.val (generatingPoly (condOut μ i hi)) =
      C (((1 - coordMarginal μ i : ℝ) : ℂ))⁻¹ * coordSpecialize i 0 (generatingPoly μ) := by
  let s := Finset.univ.filter fun S : Finset ι ↦ i ∉ S
  let e : Finset {j : ι // j ≠ i} ≃ s :=
    (finsetNotMemEquiv i).trans (Equiv.subtypeEquivRight fun S ↦ by simp [s])
  rw [generatingPoly_def, map_sum, coordSpecialize_zero_generatingPoly, Finset.mul_sum,
    ← Finset.sum_coe_sort s, ← e.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, coe_finsetNotMemEquiv_apply,
    toReal_condOut_apply, map_mul, rename_C, map_prod, rename_X]
  rw [show (∏ x ∈ T, X x.1 : MvPolynomial ι ℂ) = ∏ j ∈ liftNeFinset i T, X j by
    simp [liftNeFinset, Finset.prod_map], ← mul_assoc, ← C_mul]
  congr 2; push_cast; ring

/-- Conditioning on `i ∉ S` preserves `IsStronglyRayleigh`. -/
theorem IsStronglyRayleigh.condOut {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ) (i : ι)
    (hi : coordMarginal μ i < 1) :
    IsStronglyRayleigh (PaperLib.ProbabilityTheory.condOut μ i hi) := by
  have h1 : 0 < 1 - coordMarginal μ i := sub_pos.mpr hi
  rw [isStronglyRayleigh_iff, ← isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective,
    rename_generatingPoly_condOut, isHalfPlaneStable_mul_iff, isHalfPlaneStable_C_iff]
  refine ⟨inv_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'), ?_⟩
  refine (hμ.isHalfPlaneStable.coordSpecialize_real_eq_zero_or_isHalfPlaneStable i 0).resolve_left
    fun h0 ↦ ?_
  rw [Complex.ofReal_zero] at h0
  have hev := congrArg (eval (1 : ι → ℂ)) h0
  rw [coordSpecialize_zero_generatingPoly, map_zero, map_sum] at hev
  have hsum_ev : (∑ x ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∉ S),
      eval (1 : ι → ℂ) (C ((μ x).toReal : ℂ) * ∏ j ∈ x, X j)) =
      ((1 - coordMarginal μ i : ℝ) : ℂ) := by
    rw [← sum_notMem_eq_one_sub_marginal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum_ev, Complex.ofReal_eq_zero] at hev; exact h1.ne' hev

/-- Conditioning a $k$-homogeneous distribution on `i ∉ S` preserves $k$-homogeneity. -/
theorem IsHomogeneousDist.condOut {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsHomogeneousDist μ k)
    (i : ι) (hi : coordMarginal μ i < 1) :
    IsHomogeneousDist (PaperLib.ProbabilityTheory.condOut μ i hi) k := by
  rw [isHomogeneousDist_iff] at hμ ⊢; intro T hT
  have hS := hμ (liftNeFinset i T) ((condOut_apply_ne_zero_iff μ i hi T).mp hT)
  rwa [card_liftNeFinset] at hS

/-- Convex decomposition of `restrictNePMF μ i` into `condIn` and `condOut` when
`0 < coordMarginal μ i < 1`. -/
theorem toReal_restrictNePMF_eq_condIn_add_condOut (μ : PMF (Finset ι)) {i : ι}
    (hpos : 0 < coordMarginal μ i) (hlt : coordMarginal μ i < 1) (T : Finset {j : ι // j ≠ i}) :
    (restrictNePMF μ i T).toReal =
      coordMarginal μ i * (condIn μ i hpos T).toReal +
        (1 - coordMarginal μ i) * (condOut μ i hlt T).toReal := by
  rw [toReal_restrictNePMF_apply, toReal_condIn_apply, toReal_condOut_apply,
    mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ (sub_pos.mpr hlt).ne']

/-- When `coordMarginal μ i = 1`, `restrictNePMF μ i` coincides with `condIn μ i hpos`. -/
theorem restrictNePMF_eq_condIn_of_marginal_eq_one {μ : PMF (Finset ι)} {i : ι}
    (hpos : 0 < coordMarginal μ i) (hm : coordMarginal μ i = 1) :
    restrictNePMF μ i = condIn μ i hpos := by
  ext T
  have hnot := (marginal_eq_one_iff μ i).mp hm (liftNeFinset i T) (notMem_liftNeFinset_self i T)
  have htr : (restrictNePMF μ i T).toReal = (condIn μ i hpos T).toReal := by
    rw [toReal_restrictNePMF_apply, toReal_condIn_apply, hnot, ENNReal.toReal_zero, add_zero, hm,
      div_one]
  rw [← ENNReal.ofReal_toReal ((restrictNePMF μ i).apply_ne_top T),
    ← ENNReal.ofReal_toReal ((condIn μ i hpos).apply_ne_top T), htr]

/-- When `coordMarginal μ i = 0`, `restrictNePMF μ i` coincides with `condOut μ i hlt`. -/
theorem restrictNePMF_eq_condOut_of_marginal_eq_zero {μ : PMF (Finset ι)} {i : ι}
    (hlt : coordMarginal μ i < 1) (hm : coordMarginal μ i = 0) :
    restrictNePMF μ i = condOut μ i hlt := by
  ext T
  have hmem := (marginal_eq_zero_iff μ i).mp hm
    (insert i (liftNeFinset i T)) (Finset.mem_insert_self i _)
  have htr : (restrictNePMF μ i T).toReal = (condOut μ i hlt T).toReal := by
    rw [toReal_restrictNePMF_apply, toReal_condOut_apply, hmem, ENNReal.toReal_zero, zero_add, hm,
      sub_zero, div_one]
  rw [← ENNReal.ofReal_toReal ((restrictNePMF μ i).apply_ne_top T),
    ← ENNReal.ofReal_toReal ((condOut μ i hlt).apply_ne_top T), htr]

/-- Law of totality for marginals across `condIn` and `condOut`. -/
theorem marginal_eq_condIn_add_condOut (μ : PMF (Finset ι)) {i : ι} (hpos : 0 < coordMarginal μ i)
    (hlt : coordMarginal μ i < 1) (j : {j : ι // j ≠ i}) :
    coordMarginal μ j.1 =
      coordMarginal μ i * coordMarginal (condIn μ i hpos) j +
        (1 - coordMarginal μ i) * coordMarginal (condOut μ i hlt) j := by
  have h1 : 0 < 1 - coordMarginal μ i := sub_pos.mpr hlt
  rw [coordMarginal_def (condIn μ i hpos), coordMarginal_def (condOut μ i hlt), Finset.mul_sum,
    Finset.mul_sum]
  have hin : (∑ T : Finset {k : ι // k ≠ i} with j ∈ T,
      coordMarginal μ i * (condIn μ i hpos T).toReal) =
      ∑ S : Finset ι, if j.1 ∈ S ∧ i ∈ S then (μ S).toReal else 0 := by
    rw [sum_over_mem_eq_sum_condIn i _ (fun _ hnot ↦ by simp [hnot]), Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmem : j.1 ∈ insert i (liftNeFinset i T) ↔ j ∈ T := by simp [j.2]
    rw [toReal_condIn_apply, mul_div_cancel₀ _ hpos.ne']; simp [hmem]
  have hout : (∑ T : Finset {k : ι // k ≠ i} with j ∈ T,
      (1 - coordMarginal μ i) * (condOut μ i hlt T).toReal) =
      ∑ S : Finset ι, if j.1 ∈ S ∧ i ∉ S then (μ S).toReal else 0 := by
    rw [sum_over_notMem_eq_sum_condOut i _ (fun _ hmem ↦ by simp [hmem]), Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmem : j.1 ∈ liftNeFinset i T ↔ j ∈ T := by simp [j.2]
    rw [toReal_condOut_apply, mul_div_cancel₀ _ h1.ne']; simp [hmem]
  rw [hin, hout, coordMarginal_def, Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by
    by_cases hj : j.1 ∈ S <;> by_cases hi : i ∈ S <;> simp [hj, hi]

/-- Total mass identity for `condSet`. -/
theorem condSet_sum_eq_one (μ : PMF (Finset ι)) (A B : Finset ι)
    (hpos : 0 < eventProb μ A B) :
    (∑ T : Finset {j : ι // j ∉ A ∪ B},
      ENNReal.ofReal ((μ (A ∪ liftComplFinset (A ∪ B) T)).toReal / eventProb μ A B)) = 1 := by
  have hAB : Disjoint A B := by
    by_contra hnot; linarith [eventProb_eq_zero_of_not_disjoint μ hnot]
  let s := Finset.univ.filter fun S : Finset ι ↦ A ⊆ S ∧ Disjoint B S
  let e : Finset {j : ι // j ∉ A ∪ B} ≃ s :=
    (condSetEquiv hAB).trans (Equiv.subtypeEquivRight fun S ↦ by simp [s])
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg hpos.le]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : (∑ T : Finset {j : ι // j ∉ A ∪ B},
      (μ (A ∪ liftComplFinset (A ∪ B) T)).toReal) = eventProb μ A B := by
    rw [eventProb_def, ← Finset.sum_coe_sort s, ← e.sum_comp]; rfl
  rw [hsum, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Conditional distribution of `S \ A` on `{j : ι // j ∉ A ∪ B}` given `A ⊆ S ∧ Disjoint B S`. -/
noncomputable def condSet (μ : PMF (Finset ι)) (A B : Finset ι) (hpos : 0 < eventProb μ A B) :
    PMF (Finset {j : ι // j ∉ A ∪ B}) :=
  PMF.ofFintype
    (fun T ↦ ENNReal.ofReal ((μ (A ∪ liftComplFinset (A ∪ B) T)).toReal / eventProb μ A B))
    (condSet_sum_eq_one μ A B hpos)

theorem condSet_def (μ : PMF (Finset ι)) (A B : Finset ι) (hpos : 0 < eventProb μ A B) :
    condSet μ A B hpos = PMF.ofFintype
      (fun T ↦ ENNReal.ofReal ((μ (A ∪ liftComplFinset (A ∪ B) T)).toReal / eventProb μ A B))
      (condSet_sum_eq_one μ A B hpos) := by rfl

@[simp, grind =] theorem condSet_apply (μ : PMF (Finset ι)) (A B : Finset ι)
    (hpos : 0 < eventProb μ A B) (T : Finset {j : ι // j ∉ A ∪ B}) :
    condSet μ A B hpos T =
      ENNReal.ofReal ((μ (A ∪ liftComplFinset (A ∪ B) T)).toReal / eventProb μ A B) := by
  rw [condSet_def, PMF.ofFintype_apply]

@[grind =] theorem toReal_condSet_apply (μ : PMF (Finset ι)) (A B : Finset ι)
    (hpos : 0 < eventProb μ A B) (T : Finset {j : ι // j ∉ A ∪ B}) :
    (condSet μ A B hpos T).toReal =
      (μ (A ∪ liftComplFinset (A ∪ B) T)).toReal / eventProb μ A B := by
  rw [condSet_apply, ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le)]

theorem condSet_apply_ne_zero_iff (μ : PMF (Finset ι)) (A B : Finset ι)
    (hpos : 0 < eventProb μ A B) (T : Finset {j : ι // j ∉ A ∪ B}) :
    condSet μ A B hpos T ≠ 0 ↔ μ (A ∪ liftComplFinset (A ∪ B) T) ≠ 0 := by
  have htr : (condSet μ A B hpos T).toReal = 0 ↔ μ (A ∪ liftComplFinset (A ∪ B) T) = 0 := by
    rw [toReal_condSet_apply, div_eq_zero_iff]
    simp [hpos.ne', ENNReal.toReal_eq_zero_iff, μ.apply_ne_top]
  rw [ne_eq, ne_eq, ← htr, ENNReal.toReal_eq_zero_iff]; simp

private lemma toReal_map_liftNeFinset {α : Type*} [Finite α] [DecidableEq α] (i : α)
    (ν : PMF (Finset {j : α // j ≠ i})) (S : Finset α) :
    ((ν.map (liftNeFinset i)) S).toReal =
      if i ∉ S then (ν (S.subtype fun j ↦ j ≠ i)).toReal else 0 := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun T _ ↦ by split_ifs; exacts [ν.apply_ne_top T, ENNReal.zero_ne_top]]
  by_cases hiS : i ∉ S
  · rw [ite_eq_left hiS, Finset.sum_eq_single (S.subtype fun j ↦ j ≠ i)]
    · rw [ite_eq_left (liftNeFinset_subtype_of_notMem hiS).symm]
    · intro T _ hne
      have hne' : S ≠ liftNeFinset i T := fun hST ↦ hne (by
        have := congrArg (Finset.subtype fun j ↦ j ≠ i) hST
        rwa [subtype_liftNeFinset, eq_comm] at this)
      simp [hne']
    · simp
  · rw [ite_eq_right hiS]; push Not at hiS
    exact Finset.sum_eq_zero fun T _ ↦ by
      simp [show S ≠ liftNeFinset i T from fun hST ↦ notMem_liftNeFinset_self i T (hST ▸ hiS)]

/-- Full-ground-set pushforward of `condIn μ i hi` on `Finset ι`. -/
noncomputable def condInFull (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i) :
    PMF (Finset ι) := (condIn μ i hi).map (liftNeFinset i)

theorem condInFull_def (μ : PMF (Finset ι)) (i : ι) (hi : 0 < coordMarginal μ i) :
    condInFull μ i hi = (condIn μ i hi).map (liftNeFinset i) := by rfl

@[simp, grind =] theorem toReal_condInFull_apply (μ : PMF (Finset ι)) (i : ι)
    (hi : 0 < coordMarginal μ i) (S : Finset ι) :
    (condInFull μ i hi S).toReal =
      if i ∉ S then (μ (insert i S)).toReal / coordMarginal μ i else 0 := by
  rw [condInFull_def, toReal_map_liftNeFinset]
  by_cases hiS : i ∉ S
  · rw [ite_eq_left hiS, ite_eq_left hiS, toReal_condIn_apply, liftNeFinset_subtype_of_notMem hiS]
  · rw [ite_eq_right hiS, ite_eq_right hiS]

@[simp, grind =] theorem map_subtype_condInFull (μ : PMF (Finset ι)) (i : ι)
    (hi : 0 < coordMarginal μ i) :
    (condInFull μ i hi).map (fun S ↦ S.subtype fun j ↦ j ≠ i) = condIn μ i hi := by
  rw [condInFull_def, PMF.map_comp]
  convert PMF.map_id (condIn μ i hi); funext T; exact subtype_liftNeFinset i T

theorem notMem_of_condInFull_ne_zero {μ : PMF (Finset ι)} {i : ι} {hi : 0 < coordMarginal μ i}
    {S : Finset ι} (hS : condInFull μ i hi S ≠ 0) : i ∉ S := by
  intro hiS
  have htr : (condInFull μ i hi S).toReal = 0 := by simp [hiS]
  exact ((ENNReal.toReal_eq_zero_iff _).mp htr).elim hS ((condInFull μ i hi).apply_ne_top S)

/-- Full-ground-set pushforward of `condOut μ i hi` on `Finset ι`. -/
noncomputable def condOutFull (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1) :
    PMF (Finset ι) := (condOut μ i hi).map (liftNeFinset i)

theorem condOutFull_def (μ : PMF (Finset ι)) (i : ι) (hi : coordMarginal μ i < 1) :
    condOutFull μ i hi = (condOut μ i hi).map (liftNeFinset i) := by rfl

@[simp, grind =] theorem toReal_condOutFull_apply (μ : PMF (Finset ι)) (i : ι)
    (hi : coordMarginal μ i < 1) (S : Finset ι) :
    (condOutFull μ i hi S).toReal =
      if i ∉ S then (μ S).toReal / (1 - coordMarginal μ i) else 0 := by
  rw [condOutFull_def, toReal_map_liftNeFinset]
  by_cases hiS : i ∉ S
  · rw [ite_eq_left hiS, ite_eq_left hiS, toReal_condOut_apply, liftNeFinset_subtype_of_notMem hiS]
  · rw [ite_eq_right hiS, ite_eq_right hiS]

@[simp, grind =] theorem map_subtype_condOutFull (μ : PMF (Finset ι)) (i : ι)
    (hi : coordMarginal μ i < 1) :
    (condOutFull μ i hi).map (fun S ↦ S.subtype fun j ↦ j ≠ i) = condOut μ i hi := by
  rw [condOutFull_def, PMF.map_comp]
  convert PMF.map_id (condOut μ i hi); funext T; exact subtype_liftNeFinset i T

/-- Full-ground-set pushforward of `condSet μ A B hpos` on `Finset ι`. -/
noncomputable def condSetFull (μ : PMF (Finset ι)) (A B : Finset ι) (hpos : 0 < eventProb μ A B) :
    PMF (Finset ι) := (condSet μ A B hpos).map (liftComplFinset (A ∪ B))

theorem condSetFull_def (μ : PMF (Finset ι)) (A B : Finset ι) (hpos : 0 < eventProb μ A B) :
    condSetFull μ A B hpos = (condSet μ A B hpos).map (liftComplFinset (A ∪ B)) := by rfl

@[simp, grind =] theorem map_subtype_condSetFull (μ : PMF (Finset ι)) (A B : Finset ι)
    (hpos : 0 < eventProb μ A B) :
    (condSetFull μ A B hpos).map (fun S ↦ S.subtype fun j ↦ j ∉ A ∪ B) = condSet μ A B hpos := by
  rw [condSetFull_def, PMF.map_comp]
  convert PMF.map_id (condSet μ A B hpos); funext T; exact subtype_liftComplFinset (A ∪ B) T

private lemma condSet_congr (μ : PMF (Finset ι)) {A₁ A₂ B₁ B₂ : Finset ι} (hA : A₁ = A₂)
    (hB : B₁ = B₂) (hpos₁ : 0 < eventProb μ A₁ B₁) (hpos₂ : 0 < eventProb μ A₂ B₂) :
    condSet μ A₂ B₂ hpos₂ =
      (condSet μ A₁ B₁ hpos₁).map
        (Finset.map (Equiv.subtypeEquivRight (fun x ↦ by rw [hA, hB])).toEmbedding) := by
  subst hA; subst hB
  have hfun : Finset.map (Equiv.subtypeEquivRight (fun x : ι ↦ Iff.rfl)).toEmbedding =
      (id : Finset {j : ι // j ∉ A₁ ∪ B₁} → Finset {j : ι // j ∉ A₁ ∪ B₁}) := by
    funext T; ext ⟨x, hx⟩
    simp only [Finset.mem_map, id_eq]
    exact ⟨fun ⟨⟨y, hy⟩, hyT, heq⟩ ↦ by cases Subtype.mk.inj heq; exact hyT,
      fun hxT ↦ ⟨⟨x, hx⟩, hxT, rfl⟩⟩
  rw [hfun, PMF.map_id]

private lemma condSet_empty_equiv (μ : PMF (Finset ι)) (hpos : 0 < eventProb μ ∅ ∅) :
    let e : {j : ι // j ∉ (∅ ∪ ∅ : Finset ι)} ≃ ι :=
      ⟨Subtype.val, fun x ↦ ⟨x, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    (condSet μ ∅ ∅ hpos).map (Finset.map e.toEmbedding) = μ := by
  intro e; ext S
  rw [PMF.map_apply, tsum_eq_single (Finset.map e.symm.toEmbedding S)]
  · have hmap : Finset.map e.toEmbedding (Finset.map e.symm.toEmbedding S) = S := by ext x; simp [e]
    have hlift : liftComplFinset (∅ ∪ ∅) (Finset.map e.symm.toEmbedding S) = S := by
      ext x; simp [e, liftComplFinset]
    rw [ite_eq_left hmap.symm, condSet_apply, Finset.empty_union, hlift, eventProb_empty_empty,
      div_one, ENNReal.ofReal_toReal (μ.apply_ne_top S)]
  · intro T hne
    have hne' : S ≠ Finset.map e.toEmbedding T := fun hST ↦ hne (by ext ⟨x, _⟩; rw [hST]; simp [e])
    simp [hne']

private lemma condSet_step_in (μ : PMF (Finset ι)) (i : ι) {A B : Finset ι} (hiA : i ∉ A)
    (hiB : i ∉ B) (hpos : 0 < eventProb μ (insert i A) B) :
    let hi_marg : 0 < coordMarginal μ i := lt_of_lt_of_le hpos <| by
      rw [eventProb_def, coordMarginal_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ S,
          (Finset.mem_filter.mp hS).2.1 (Finset.mem_insert_self i A)⟩)
        fun _ _ _ ↦ ENNReal.toReal_nonneg
    let A' : Finset {j : ι // j ≠ i} := A.subtype fun j ↦ j ≠ i
    let B' : Finset {j : ι // j ≠ i} := B.subtype fun j ↦ j ≠ i
    ∃ hpos' : 0 < eventProb (condIn μ i hi_marg) A' B',
      ∃ e : {k : {j : ι // j ≠ i} // k ∉ A' ∪ B'} ≃ {j : ι // j ∉ insert i A ∪ B},
        (∀ j, ((e.symm j).1 : ι) = j.1) ∧
        (condSet (condIn μ i hi_marg) A' B' hpos').map (Finset.map e.toEmbedding) =
          condSet μ (insert i A) B hpos := by
  intro hi_marg A' B'
  have hev_eq : eventProb (condIn μ i hi_marg) A' B' =
      eventProb μ (insert i A) B / coordMarginal μ i := by
    rw [eventProb_def, eventProb_def, div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter,
      Finset.sum_filter,
      sum_over_mem_eq_sum_condIn i _ (fun S hnot ↦ by
        simp [show ¬ (insert i A ⊆ S ∧ Disjoint B S) from fun h ↦
          hnot (h.1 (Finset.mem_insert_self i A))])]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [toReal_condIn_apply, div_eq_mul_inv]
    have hcond : (A' ⊆ T ∧ Disjoint B' T) ↔
        insert i A ⊆ insert i (liftNeFinset i T) ∧ Disjoint B (insert i (liftNeFinset i T)) := by
      refine ⟨fun ⟨hAT, hBT⟩ ↦ ⟨?_, ?_⟩, fun ⟨hAS, hBS⟩ ↦ ⟨?_, ?_⟩⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (mem_liftNeFinset.mpr
            ⟨fun h ↦ hiA (h ▸ hxA), hAT (Finset.mem_subtype.mpr hxA)⟩)
      · rw [Finset.disjoint_left]
        intro x hxB hxS
        rcases Finset.mem_insert.mp hxS with rfl | hxT
        · exact hiB hxB
        · exact Finset.disjoint_left.mp hBT (Finset.mem_subtype.mpr hxB)
            (mem_liftNeFinset.mp hxT).2
      · rintro ⟨x, hxi⟩ hxA'
        exact (mem_liftNeFinset.mp ((Finset.mem_insert.mp
          (hAS (Finset.mem_insert_of_mem (Finset.mem_subtype.mp hxA')))).resolve_left hxi)).2
      · rw [Finset.disjoint_left]
        rintro ⟨x, hxi⟩ hxB' hxT
        exact Finset.disjoint_left.mp hBS (Finset.mem_subtype.mp hxB')
          (Finset.mem_insert_of_mem (mem_liftNeFinset.mpr ⟨hxi, hxT⟩))
    simp [hcond]
  have hpos' : 0 < eventProb (condIn μ i hi_marg) A' B' := by
    rw [hev_eq]; exact div_pos hpos hi_marg
  let e : {k : {j : ι // j ≠ i} // k ∉ A' ∪ B'} ≃ {j : ι // j ∉ insert i A ∪ B} :=
    { toFun := fun k ↦ ⟨k.1.1, by
        have hk := k.2
        rw [Finset.mem_union, Finset.mem_subtype, Finset.mem_subtype, not_or] at hk
        simp [k.1.2, hk.1, hk.2]⟩
      invFun := fun j ↦ ⟨⟨j.1, fun hji ↦ j.2 (by simp [hji])⟩, by
        have hj := j.2; simp only [Finset.mem_union, Finset.mem_insert, not_or] at hj
        simp [A', B', Finset.mem_subtype, hj.1.2, hj.2]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨hpos', e, fun _ ↦ rfl, ?_⟩
  ext T; rw [PMF.map_apply, tsum_eq_single (Finset.map e.symm.toEmbedding T)]
  · have hmap : Finset.map e.toEmbedding (Finset.map e.symm.toEmbedding T) = T := by ext x; simp [e]
    rw [ite_eq_left hmap.symm, condSet_apply, condSet_apply, toReal_condIn_apply, hev_eq]
    have hset : insert i (liftNeFinset i (A' ∪ liftComplFinset (A' ∪ B')
        (Finset.map e.symm.toEmbedding T))) =
        insert i A ∪ liftComplFinset (insert i A ∪ B) T := by
      ext x; by_cases hxi : x = i
      · subst hxi; simp
      · constructor
        · intro hx
          obtain ⟨_, hx⟩ := mem_liftNeFinset.mp ((Finset.mem_insert.mp hx).resolve_left hxi)
          rcases Finset.mem_union.mp hx with hxA' | hxL
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_subtype.mp hxA'))
          · obtain ⟨_, hxM⟩ := mem_liftComplFinset.mp hxL
            obtain ⟨y, hyT, hy_eq⟩ := Finset.mem_map.mp hxM
            have hyx : y.1 = x := by
              have := congrArg (fun z : {k : {j : ι // j ≠ i} // k ∉ A' ∪ B'} ↦ z.1.1) hy_eq
              simpa [e] using this
            have hxIAB : x ∉ insert i A ∪ B := hyx ▸ y.2
            refine Finset.mem_union_right _ (mem_liftComplFinset.mpr ⟨hxIAB, ?_⟩)
            rwa [show (⟨x, hxIAB⟩ : {j : ι // j ∉ insert i A ∪ B}) = y from Subtype.ext hyx.symm]
        · intro hx
          refine Finset.mem_insert_of_mem (mem_liftNeFinset.mpr ⟨hxi, ?_⟩)
          rcases Finset.mem_union.mp hx with hxIA | hxL
          · exact Finset.mem_union_left _
              (Finset.mem_subtype.mpr ((Finset.mem_insert.mp hxIA).resolve_left hxi))
          · obtain ⟨hxIAB, hxT⟩ := mem_liftComplFinset.mp hxL
            have hxAB' : (⟨x, hxi⟩ : {j : ι // j ≠ i}) ∉ A' ∪ B' := fun hmem ↦ hxIAB <| by
              rcases Finset.mem_union.mp hmem with hA | hB
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_subtype.mp hA))
              · exact Finset.mem_union_right _ (Finset.mem_subtype.mp hB)
            exact Finset.mem_union_right _ (mem_liftComplFinset.mpr
              ⟨hxAB', Finset.mem_map.mpr ⟨⟨x, hxIAB⟩, hxT, rfl⟩⟩)
    rw [hset, div_div_div_cancel_right₀ hi_marg.ne']
  · intro U hne
    have hne' : T ≠ Finset.map e.toEmbedding U := fun hTU ↦ hne (by ext x; rw [hTU]; simp [e])
    simp [hne']

private lemma condSet_step_out (μ : PMF (Finset ι)) (i : ι) {B : Finset ι}
    (hpos : 0 < eventProb μ ∅ (insert i B)) :
    let hi_lt : coordMarginal μ i < 1 := by
      have hle : eventProb μ ∅ (insert i B) ≤ 1 - coordMarginal μ i := by
        rw [← sum_notMem_eq_one_sub_marginal, eventProb_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ S, fun hiS ↦
            Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2.2
              (Finset.mem_insert_self i B) hiS⟩)
          fun _ _ _ ↦ ENNReal.toReal_nonneg
      linarith
    let B' : Finset {j : ι // j ≠ i} := B.subtype fun j ↦ j ≠ i
    ∃ hpos' : 0 < eventProb (condOut μ i hi_lt) ∅ B',
      ∃ e : {k : {j : ι // j ≠ i} // k ∉ (∅ : Finset _) ∪ B'} ≃
          {j : ι // j ∉ (∅ : Finset ι) ∪ insert i B},
        (condSet (condOut μ i hi_lt) ∅ B' hpos').map (Finset.map e.toEmbedding) =
          condSet μ ∅ (insert i B) hpos := by
  intro hi_lt B'
  have h1 : 0 < 1 - coordMarginal μ i := sub_pos.mpr hi_lt
  have hev_eq : eventProb (condOut μ i hi_lt) ∅ B' =
      eventProb μ ∅ (insert i B) / (1 - coordMarginal μ i) := by
    rw [eventProb_def, eventProb_def, div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter,
      Finset.sum_filter,
      sum_over_notMem_eq_sum_condOut i _ (fun S hmem ↦ by
        simp [show ¬ Disjoint (insert i B) S from fun h ↦
          Finset.disjoint_left.mp h (Finset.mem_insert_self i B) hmem])]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [toReal_condOut_apply, div_eq_mul_inv]
    have hcond : Disjoint B' T ↔ Disjoint (insert i B) (liftNeFinset i T) := by
      simp only [Finset.disjoint_left, Finset.mem_insert, mem_liftNeFinset, Finset.mem_subtype, B']
      refine ⟨fun h x hxB ⟨hxi, hxT⟩ ↦ ?_, fun h ⟨x, hxi⟩ hxB hxT ↦ h (Or.inr hxB) ⟨hxi, hxT⟩⟩
      rcases hxB with rfl | hxB; exacts [hxi rfl, h hxB hxT]
    simp [hcond]
  have hpos' : 0 < eventProb (condOut μ i hi_lt) ∅ B' := by rw [hev_eq]; exact div_pos hpos h1
  let e : {k : {j : ι // j ≠ i} // k ∉ (∅ : Finset _) ∪ B'} ≃
      {j : ι // j ∉ (∅ : Finset ι) ∪ insert i B} :=
    { toFun := fun k ↦ ⟨k.1.1, by
        have hk := k.2; simp only [Finset.empty_union, Finset.mem_subtype, B'] at hk
        simp [k.1.2, hk]⟩
      invFun := fun j ↦ ⟨⟨j.1, fun hji ↦ j.2 (by simp [hji])⟩, by
        have hj := j.2; simp only [Finset.empty_union, Finset.mem_insert, not_or] at hj
        simp [B', Finset.mem_subtype, hj.2]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨hpos', e, ?_⟩
  ext T
  rw [PMF.map_apply, tsum_eq_single (Finset.map e.symm.toEmbedding T)]
  · have hmap : Finset.map e.toEmbedding (Finset.map e.symm.toEmbedding T) = T := by ext x; simp [e]
    rw [ite_eq_left hmap.symm, condSet_apply, condSet_apply, toReal_condOut_apply, hev_eq]
    have hset : liftNeFinset i (∅ ∪ liftComplFinset (∅ ∪ B')
        (Finset.map e.symm.toEmbedding T)) =
        ∅ ∪ liftComplFinset (∅ ∪ insert i B) T := by
      ext x
      simp only [Finset.empty_union]
      constructor
      · intro hx
        obtain ⟨_, hxL⟩ := mem_liftNeFinset.mp hx
        obtain ⟨_, hxM⟩ := mem_liftComplFinset.mp hxL
        obtain ⟨y, hyT, hy_eq⟩ := Finset.mem_map.mp hxM
        have hyx : y.1 = x := by
          have := congrArg (fun z : {k : {j : ι // j ≠ i} // k ∉ (∅ : Finset _) ∪ B'} ↦ z.1.1) hy_eq
          simpa [e] using this
        have hxIB : x ∉ (∅ : Finset ι) ∪ insert i B := hyx ▸ y.2
        refine mem_liftComplFinset.mpr ⟨hxIB, ?_⟩
        rwa [show (⟨x, hxIB⟩ : {j : ι // j ∉ (∅ : Finset ι) ∪ insert i B}) = y from
          Subtype.ext hyx.symm]
      · intro hx
        obtain ⟨hxIB, hxT⟩ := mem_liftComplFinset.mp hx
        have hxi : x ≠ i := fun h ↦ hxIB (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self i B))
        have hxB' : (⟨x, hxi⟩ : {j : ι // j ≠ i}) ∉ (∅ : Finset _) ∪ B' := fun hmem ↦ by
          rw [Finset.empty_union, Finset.mem_subtype] at hmem
          exact hxIB (Finset.mem_union_right _ (Finset.mem_insert_of_mem hmem))
        exact mem_liftNeFinset.mpr ⟨hxi, mem_liftComplFinset.mpr
          ⟨hxB', Finset.mem_map.mpr ⟨⟨x, hxIB⟩, hxT, rfl⟩⟩⟩
    rw [hset, div_div_div_cancel_right₀ h1.ne']
  · intro U hne
    have hne' : T ≠ Finset.map e.toEmbedding U := fun hTU ↦ hne (by ext x; rw [hTU]; simp [e])
    simp [hne']

/-- Conditioning a $k$-homogeneous distribution on `A ⊆ S ∧ Disjoint B S` yields a
$(k - |A|)$-homogeneous distribution. -/
theorem IsHomogeneousDist.condSet {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsHomogeneousDist μ k)
    (A B : Finset ι) (hpos : 0 < eventProb μ A B) :
    IsHomogeneousDist (PaperLib.ProbabilityTheory.condSet μ A B hpos) (k - A.card) := by
  rw [isHomogeneousDist_iff] at hμ ⊢
  intro T hT
  have hdisj : Disjoint A (liftComplFinset (A ∪ B) T) :=
    (disjoint_liftComplFinset (A ∪ B) T).mono_left Finset.subset_union_left
  have hcard := hμ (A ∪ liftComplFinset (A ∪ B) T) ((condSet_apply_ne_zero_iff μ A B hpos T).mp hT)
  rw [Finset.card_union_of_disjoint hdisj, card_liftComplFinset] at hcard; omega

end Conditioning

section CondSetSR

private theorem condSet_isStronglyRayleigh_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : PMF (Finset ι)) (A B : Finset ι),
      A.card + B.card = n → IsStronglyRayleigh ν →
      ∀ hpos : 0 < eventProb ν A B, IsStronglyRayleigh (condSet ν A B hpos)
  | 0, ι, _, _, ν, A, B, hcard, hν, hpos => by
      obtain rfl : A = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain rfl : B = ∅ := Finset.card_eq_zero.mp (by omega)
      let e : {j : ι // j ∉ (∅ ∪ ∅ : Finset ι)} ≃ ι :=
        ⟨Subtype.val, fun x ↦ ⟨x, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      have hsr : IsStronglyRayleigh ((condSet ν ∅ ∅ hpos).map (Finset.map e.toEmbedding)) := by
        rwa [condSet_empty_equiv ν hpos]
      have hback := hsr.map_equiv e.symm
      have hcomp : ((condSet ν ∅ ∅ hpos).map (Finset.map e.toEmbedding)).map
          (Finset.map e.symm.toEmbedding) = condSet ν ∅ ∅ hpos := by
        rw [PMF.map_comp]; convert PMF.map_id (condSet ν ∅ ∅ hpos); ext _ _; simp [e]
      rwa [hcomp] at hback
  | n + 1, ι, _, _, ν, A, B, hcard, hν, hpos => by
      have hAB : Disjoint A B := by
        by_contra hnot; linarith [eventProb_eq_zero_of_not_disjoint ν hnot]
      by_cases hAne : A.Nonempty
      · obtain ⟨i, hiA⟩ := hAne
        have hins : insert i (A.erase i) = A := Finset.insert_erase hiA
        have hpos_ins : 0 < eventProb ν (insert i (A.erase i)) B := hins.symm ▸ hpos
        obtain ⟨hpos_sub, e, _, heq⟩ := condSet_step_in ν i (Finset.notMem_erase i A)
          (Finset.disjoint_left.mp hAB hiA) hpos_ins
        have hcard_sub : ((A.erase i).subtype fun j ↦ j ≠ i).card +
            (B.subtype fun j ↦ j ≠ i).card = n := by
          have hc1 : ((A.erase i).subtype fun j ↦ j ≠ i).card = (A.erase i).card := by
            rw [← Finset.card_map (Function.Embedding.subtype fun j ↦ j ≠ i)]
            exact congrArg Finset.card (liftNeFinset_subtype_erase i A)
          have hc2 : (B.subtype fun j ↦ j ≠ i).card = B.card := by
            rw [← Finset.card_map (Function.Embedding.subtype fun j ↦ j ≠ i)]
            exact congrArg Finset.card
              (liftNeFinset_subtype_of_notMem (Finset.disjoint_left.mp hAB hiA))
          have := Finset.card_erase_add_one hiA; omega
        have hsr_map :=
          (condSet_isStronglyRayleigh_aux n _ _ _ hcard_sub (hν.condIn i _) hpos_sub).map_equiv e
        rw [heq] at hsr_map; rw [condSet_congr ν hins rfl hpos_ins hpos]; exact hsr_map.map_equiv _
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
        simp only [Finset.card_empty, zero_add] at hcard
        obtain ⟨i, hiB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hins : insert i (B.erase i) = B := Finset.insert_erase hiB
        have hpos_ins : 0 < eventProb ν ∅ (insert i (B.erase i)) := hins.symm ▸ hpos
        obtain ⟨hpos_sub, e, heq⟩ := condSet_step_out ν i hpos_ins
        have hcard_sub : (∅ : Finset {j : ι // j ≠ i}).card +
            ((B.erase i).subtype fun j ↦ j ≠ i).card = n := by
          simp only [Finset.card_empty, zero_add]
          have hc1 : ((B.erase i).subtype fun j ↦ j ≠ i).card = (B.erase i).card := by
            rw [← Finset.card_map (Function.Embedding.subtype fun j ↦ j ≠ i)]
            exact congrArg Finset.card (liftNeFinset_subtype_erase i B)
          have := Finset.card_erase_add_one hiB; omega
        have hsr_map :=
          (condSet_isStronglyRayleigh_aux n _ _ _ hcard_sub (hν.condOut i _) hpos_sub).map_equiv e
        rw [heq] at hsr_map; rw [condSet_congr ν rfl hins hpos_ins hpos]; exact hsr_map.map_equiv _

/-- **Subset conditioning closure.** Conditioning a Strongly Rayleigh distribution on any
positive-probability cylinder event `A ⊆ S ∧ Disjoint B S` yields a Strongly Rayleigh distribution
on `{j : ι // j ∉ A ∪ B}`. -/
theorem IsStronglyRayleigh.condSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ)
    (A B : Finset ι) (hpos : 0 < eventProb μ A B) :
    IsStronglyRayleigh (PaperLib.ProbabilityTheory.condSet μ A B hpos) :=
  condSet_isStronglyRayleigh_aux (A.card + B.card) μ A B rfl hμ hpos

end CondSetSR

/-! ### Rayleigh Inequality, Pairwise Negative Correlation, and Shrinking Marginals -/

section RayleighAndMarginals

/-- **Two-variable real multiaffine Rayleigh inequality.** If
$g(z_0, z_1) = A + B z_0 + C' z_1 + D z_0 z_1$ with real coefficients $A, B, C', D \in \mathbb{R}$
is upper-half-plane stable on `Fin 2`, then $B C' - A D \ge 0$. -/
theorem rayleigh_nonneg_of_isHalfPlaneStable_finTwo {A B C' D : ℝ}
    (hg : (C (A : ℂ) + C (B : ℂ) * X 0 + C (C' : ℂ) * X 1 +
      C (D : ℂ) * X 0 * X 1 : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable) :
    0 ≤ B * C' - A * D := by
  by_contra hlt; push Not at hlt
  by_cases hD : D = 0
  · subst hD; rw [mul_zero, sub_zero] at hlt
    have hB : B ≠ 0 := fun h0 ↦ by subst h0; linarith
    have hBC_div : 0 < -C' / B := by
      rw [div_pos_iff]
      rcases lt_or_gt_of_ne hB with hBn | hBp
      · exact Or.inr ⟨by nlinarith, hBn⟩
      · exact Or.inl ⟨by nlinarith, hBp⟩
    let y₀ : ℝ := -C' / B
    let w₀ : ℂ := ((-A / B : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
    have hw₀_im : 0 < w₀.im := by rw [show w₀.im = y₀ by simp [w₀]]; exact hBC_div
    have hne := hg.eval_ne_zero (z := ![w₀, Complex.I]) fun k ↦ by
      fin_cases k; exacts [hw₀_im, by simp]
    refine hne ?_
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, zero_mul, add_zero, w₀, y₀]
    have hBℂ : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
    push_cast; field_simp [hBℂ]; ring
  · set Δ : ℝ := A * D - B * C'
    have hΔ : 0 < Δ := by dsimp [Δ]; linarith
    set s : ℝ := Real.sqrt Δ
    have hs : 0 < s := Real.sqrt_pos.mpr hΔ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
    set σ : ℝ := if 0 < D then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσD : 0 < σ * D := by
      dsimp [σ]; split_ifs with hDp
      · linarith
      · have := lt_of_le_of_ne (not_lt.mp hDp) hD; linarith
    let y : ℝ := s / (σ * D)
    let w₀ : ℂ := ((-C' / D : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let w₁ : ℂ := ((-B / D : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hw₀_im : 0 < w₀.im := by rw [show w₀.im = y by simp [w₀]]; exact div_pos hs hσD
    have hw₁_im : 0 < w₁.im := by rw [show w₁.im = y by simp [w₁]]; exact div_pos hs hσD
    have hne := hg.eval_ne_zero (z := ![w₀, w₁]) fun k ↦ by
      fin_cases k; exacts [hw₀_im, hw₁_im]
    refine hne ?_
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      w₀, w₁, y]
    have hDℂ : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    have hσℂ : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h0 ↦ by
      rw [h0, zero_mul] at hσD; exact lt_irrefl 0 hσD
    have hsℂ : (s : ℂ) ^ 2 = (A : ℂ) * (D : ℂ) - (B : ℂ) * (C' : ℂ) := by exact_mod_cast hs_sq
    have hσ2ℂ : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ_sq
    have hnum : (A : ℂ) * (D : ℂ) * (σ : ℂ) ^ 2 +
        (B : ℂ) * (-(C' : ℂ) * (σ : ℂ) + (s : ℂ) * Complex.I) * (σ : ℂ) +
        (C' : ℂ) * (-(B : ℂ) * (σ : ℂ) + (s : ℂ) * Complex.I) * (σ : ℂ) +
        (-(C' : ℂ) * (σ : ℂ) + (s : ℂ) * Complex.I) *
          (-(B : ℂ) * (σ : ℂ) + (s : ℂ) * Complex.I) = 0 := by
      calc
        _ = ((A : ℂ) * (D : ℂ) - (B : ℂ) * (C' : ℂ)) * (σ : ℂ) ^ 2 +
            (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = 0 := by rw [hσ2ℂ, Complex.I_sq, hsℂ]; ring
    push_cast; field_simp [hDℂ, hσℂ]; linear_combination hnum

section NegativeCorrelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pairwise negative correlation for Strongly Rayleigh distributions.** For distinct $i \ne j$,
`eventProb μ {i, j} ∅ ≤ coordMarginal μ i * coordMarginal μ j`. -/
theorem IsStronglyRayleigh.eventProb_pair_le_mul_marginal {μ : PMF (Finset ι)}
    (hμ : IsStronglyRayleigh μ) {i j : ι} (hij : i ≠ j) :
    eventProb μ {i, j} ∅ ≤ coordMarginal μ i * coordMarginal μ j := by
  let R : Finset ι := (Finset.univ.erase i).erase j
  let g₁ : MvPolynomial ι ℂ := subsetSpecialize R (fun _ ↦ (1 : ℂ)) (generatingPoly μ)
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval (1 : ι → ℂ)) h0
    simp only [g₁, eval_subsetSpecialize, map_zero] at hev
    have h1 : (fun k : ι ↦ if k ∈ R then (1 : ℂ) else (1 : ι → ℂ) k) = (1 : ι → ℂ) := by
      ext; simp
    rw [h1, eval_one_generatingPoly] at hev; exact one_ne_zero hev
  have hg₁_stab : g₁.IsHalfPlaneStable :=
    (hμ.isHalfPlaneStable.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable R
      (fun _ ↦ 1)).resolve_left hg₁_ne
  set p₀₀ : ℝ := ∑ S : Finset ι with i ∉ S ∧ j ∉ S, (μ S).toReal
  set p₁₀ : ℝ := ∑ S : Finset ι with i ∈ S ∧ j ∉ S, (μ S).toReal
  set p₀₁ : ℝ := ∑ S : Finset ι with i ∉ S ∧ j ∈ S, (μ S).toReal
  set p₁₁ : ℝ := ∑ S : Finset ι with i ∈ S ∧ j ∈ S, (μ S).toReal
  let q : MvPolynomial (Fin 2) ℂ :=
    C (p₀₀ : ℂ) + C (p₁₀ : ℂ) * X 0 + C (p₀₁ : ℂ) * X 1 + C (p₁₁ : ℂ) * X 0 * X 1
  have hq_eval : ∀ w : Fin 2 → ℂ, eval w q =
      eval (fun k ↦ if k = i then w 0 else if k = j then w 1 else Complex.I) g₁ := fun w ↦ by
    rw [eval_subsetSpecialize, eval_generatingPoly]
    have hvec : (fun k ↦ if k ∈ R then (1 : ℂ)
        else if k = i then w 0 else if k = j then w 1 else Complex.I) =
        fun k ↦ if k = i then w 0 else if k = j then w 1 else 1 := by
      ext k; by_cases hki : k = i
      · subst hki; simp [R, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [R, hij.symm]
        · have hkR : k ∈ R :=
            Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
          rw [ite_eq_left hkR, ite_eq_right hki, ite_eq_right hkj]
    rw [hvec]
    have hprod_S : ∀ S : Finset ι,
        (∏ k ∈ S, (if k = i then w 0 else if k = j then w 1 else (1 : ℂ))) =
          (if i ∈ S then w 0 else 1) * (if j ∈ S then w 1 else 1) := fun S ↦ by
      have hrest_one : ∀ U : Finset ι, i ∉ U → j ∉ U →
          (∏ k ∈ U, (if k = i then w 0 else if k = j then w 1 else (1 : ℂ))) = 1 :=
        fun U hiU hjU ↦ Finset.prod_eq_one fun k hk ↦ by
          simp [show k ≠ i from fun h ↦ hiU (h ▸ hk), show k ≠ j from fun h ↦ hjU (h ▸ hk)]
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
      · rw [← Finset.mul_prod_erase S _ hiS,
          ← Finset.mul_prod_erase (S.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, hjS⟩),
          hrest_one _ (fun h ↦ Finset.notMem_erase i S (Finset.mem_of_mem_erase h))
            (Finset.notMem_erase j _)]; simp [hiS, hjS, hij.symm]
      · rw [← Finset.mul_prod_erase S _ hiS,
          hrest_one _ (Finset.notMem_erase i S) (fun h ↦ hjS (Finset.mem_of_mem_erase h))]
        simp [hiS, hjS]
      · rw [← Finset.mul_prod_erase S _ hjS,
          hrest_one _ (fun h ↦ hiS (Finset.mem_of_mem_erase h)) (Finset.notMem_erase j S)]
        simp [hiS, hjS, hij.symm]
      · rw [hrest_one S hiS hjS]; simp [hiS, hjS]
    simp_rw [hprod_S]
    simp only [q, map_add, map_mul, eval_C, eval_X, p₀₀, p₁₀, p₀₁, p₁₁, Complex.ofReal_sum,
      Finset.sum_filter, Finset.sum_mul]
    simp_rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).symm
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp [hiS, hjS, mul_assoc]
  have hq_stab : q.IsHalfPlaneStable :=
    isHalfPlaneStable_iff_forall.mpr fun w hw ↦ by
      rw [hq_eval w]; refine hg₁_stab.eval_ne_zero fun k ↦ ?_
      by_cases hki : k = i
      · subst hki; simpa using hw 0
      · by_cases hkj : k = j
        · subst hkj; simpa [hki] using hw 1
        · simp [hki, hkj]
  have hray := rayleigh_nonneg_of_isHalfPlaneStable_finTwo hq_stab
  have htot : p₀₀ + p₁₀ + p₀₁ + p₁₁ = 1 := by
    rw [← μ.sum_toReal_eq_one]
    simp only [p₀₀, p₁₀, p₀₁, p₁₁, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp [hiS, hjS]
  have hmi : coordMarginal μ i = p₁₀ + p₁₁ := by
    rw [coordMarginal_def]; simp only [p₁₀, p₁₁, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp [hiS, hjS]
  have hmj : coordMarginal μ j = p₀₁ + p₁₁ := by
    rw [coordMarginal_def]; simp only [p₀₁, p₁₁, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp [hiS, hjS]
  have hev_pair : eventProb μ {i, j} ∅ = p₁₁ := by
    rw [eventProb_def, Finset.sum_filter]; simp only [p₁₁, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.insert_subset_iff]
  rw [hev_pair, hmi, hmj]
  have hident : (p₁₀ + p₁₁) * (p₀₁ + p₁₁) - p₁₁ * (p₀₀ + p₁₀ + p₀₁ + p₁₁) =
      p₁₀ * p₀₁ - p₀₀ * p₁₁ := by ring
  rw [htot, mul_one] at hident; linarith

/-- Covariance form of pairwise negative correlation:
$\mathrm{Cov}_\mu(\mathbf{1}_{i \in S}, \mathbf{1}_{j \in S}) \le 0$ for $i \ne j$. -/
theorem IsStronglyRayleigh.covariance_mem_nonpos {μ : PMF (Finset ι)}
    (hμ : IsStronglyRayleigh μ) {i j : ι} (hij : i ≠ j) :
    (∑ S : Finset ι, (μ S).toReal *
      ((if i ∈ S then (1 : ℝ) else 0) - coordMarginal μ i) *
      ((if j ∈ S then (1 : ℝ) else 0) - coordMarginal μ j)) ≤ 0 := by
  have hpair := hμ.eventProb_pair_le_mul_marginal hij
  have hid : (∑ S : Finset ι, (μ S).toReal *
      ((if i ∈ S then (1 : ℝ) else 0) - coordMarginal μ i) *
      ((if j ∈ S then (1 : ℝ) else 0) - coordMarginal μ j)) =
      eventProb μ {i, j} ∅ - coordMarginal μ i * coordMarginal μ j := by
    have h1 : (∑ S : Finset ι, (μ S).toReal *
        (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0)) =
        eventProb μ {i, j} ∅ := by
      rw [eventProb_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by
        by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
          simp [hiS, hjS, Finset.insert_subset_iff]
    have h2 : (∑ S : Finset ι, (μ S).toReal * (if i ∈ S then (1 : ℝ) else 0)) =
        coordMarginal μ i := by
      rw [coordMarginal_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hiS : i ∈ S <;> simp [hiS]
    have h3 : (∑ S : Finset ι, (μ S).toReal * (if j ∈ S then (1 : ℝ) else 0)) =
        coordMarginal μ j := by
      rw [coordMarginal_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hjS : j ∈ S <;> simp [hjS]
    have hexp : ∀ S : Finset ι,
        (μ S).toReal * ((if i ∈ S then (1 : ℝ) else 0) - coordMarginal μ i) *
          ((if j ∈ S then (1 : ℝ) else 0) - coordMarginal μ j) =
        (μ S).toReal * (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0) -
          (μ S).toReal * (if i ∈ S then (1 : ℝ) else 0) * coordMarginal μ j -
          (μ S).toReal * (if j ∈ S then (1 : ℝ) else 0) * coordMarginal μ i +
          (μ S).toReal * (coordMarginal μ i * coordMarginal μ j) := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h2, h3,
      μ.sum_toReal_eq_one]
    ring
  linarith

/-- Conditioning on `i ∈ S` never increases any other coordinate's marginal. -/
theorem IsStronglyRayleigh.marginal_condIn_le {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ)
    (i : ι) (hi : 0 < coordMarginal μ i) (j : {j : ι // j ≠ i}) :
    coordMarginal (PaperLib.ProbabilityTheory.condIn μ i hi) j ≤ coordMarginal μ j.1 := by
  have hm_eq : coordMarginal (PaperLib.ProbabilityTheory.condIn μ i hi) j * coordMarginal μ i =
      eventProb μ {i, j.1} ∅ := by
    rw [coordMarginal_def, Finset.sum_mul]
    simp_rw [toReal_condIn_apply, div_mul_cancel₀ _ hi.ne', Finset.sum_filter]
    rw [eventProb_def, Finset.sum_filter,
      sum_over_mem_eq_sum_condIn i _ (fun _ hnot ↦ by simp [Finset.insert_subset_iff, hnot])]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmem : j.1 ∈ insert i (liftNeFinset i T) ↔ j ∈ T := by simp [j.2]
    simp [Finset.insert_subset_iff, hmem]
  have hle := hμ.eventProb_pair_le_mul_marginal j.2.symm
  rw [← hm_eq] at hle
  exact le_of_mul_le_mul_right (by linarith) hi

/-- Conditioning on `i ∉ S` never decreases any other coordinate's marginal. -/
theorem IsStronglyRayleigh.marginal_le_marginal_condOut {μ : PMF (Finset ι)}
    (hμ : IsStronglyRayleigh μ) (i : ι) (hlt : coordMarginal μ i < 1) (j : {j : ι // j ≠ i}) :
    coordMarginal μ j.1 ≤ coordMarginal (PaperLib.ProbabilityTheory.condOut μ i hlt) j := by
  rcases eq_or_lt_of_le (marginal_nonneg μ i) with hm0 | hpos
  · rw [← restrictNePMF_eq_condOut_of_marginal_eq_zero hlt hm0.symm, coordMarginal_def,
      coordMarginal_def, Finset.sum_filter, Finset.sum_filter, sum_finset_eq_add_liftNeFinset i]
    have hvan : (∑ T : Finset {k : ι // k ≠ i},
        if j.1 ∈ insert i (liftNeFinset i T) then (μ (insert i (liftNeFinset i T))).toReal
        else 0) = 0 :=
      Finset.sum_eq_zero fun T _ ↦ by
        rw [(marginal_eq_zero_iff μ i).mp hm0.symm _ (Finset.mem_insert_self i _)]; simp
    rw [hvan, zero_add]
    refine le_of_eq (Finset.sum_congr rfl fun T _ ↦ ?_)
    have hmem : j.1 ∈ liftNeFinset i T ↔ j ∈ T := by simp [j.2]
    have hm_zero := (marginal_eq_zero_iff μ i).mp hm0.symm
      (insert i (liftNeFinset i T)) (Finset.mem_insert_self i _)
    simp [hmem, hm_zero]
  · have htot := marginal_eq_condIn_add_condOut μ hpos hlt j
    have hle := hμ.marginal_condIn_le i hpos j
    exact le_of_mul_le_mul_left (by nlinarith :
      (1 - coordMarginal μ i) * coordMarginal μ j.1 ≤
        (1 - coordMarginal μ i) * coordMarginal (PaperLib.ProbabilityTheory.condOut μ i hlt) j)
      (sub_pos.mpr hlt)

/-- Marginals under `condIn` are bounded above by marginals under `condOut`. -/
theorem IsStronglyRayleigh.marginal_condIn_le_marginal_condOut {μ : PMF (Finset ι)}
    (hμ : IsStronglyRayleigh μ) (i : ι) (hpos : 0 < coordMarginal μ i) (hlt : coordMarginal μ i < 1)
    (j : {j : ι // j ≠ i}) :
    coordMarginal (PaperLib.ProbabilityTheory.condIn μ i hpos) j ≤
      coordMarginal (PaperLib.ProbabilityTheory.condOut μ i hlt) j :=
  (hμ.marginal_condIn_le i hpos j).trans (hμ.marginal_le_marginal_condOut i hlt j)

end NegativeCorrelation

section ShrinkingMarginals

private lemma marginal_condSet_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : PMF (Finset ι))
    {A₁ A₂ B₁ B₂ : Finset ι} (hA : A₁ = A₂) (hB : B₁ = B₂) (hpos₁ : 0 < eventProb ν A₁ B₁)
    (hpos₂ : 0 < eventProb ν A₂ B₂) (j₁ : {k : ι // k ∉ A₁ ∪ B₁}) :
    coordMarginal (condSet ν A₂ B₂ hpos₂) ⟨j₁.1, by rw [← hA, ← hB]; exact j₁.2⟩ =
      coordMarginal (condSet ν A₁ B₁ hpos₁) j₁ := by
  subst hA; subst hB; rfl

private theorem marginal_condSet_le_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : PMF (Finset ι)) (A : Finset ι),
      A.card = n → IsStronglyRayleigh ν →
      ∀ (hpos : 0 < eventProb ν A ∅) (j : {k : ι // k ∉ A ∪ ∅}),
        coordMarginal (condSet ν A ∅ hpos) j ≤ coordMarginal ν j.1
  | 0, ι, _, _, ν, A, hcard, _, hpos, j => by
      obtain rfl : A = ∅ := Finset.card_eq_zero.mp hcard
      let e : {k : ι // k ∉ (∅ ∪ ∅ : Finset ι)} ≃ ι :=
        ⟨Subtype.val, fun x ↦ ⟨x, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      rw [← marginal_map_equiv (condSet ν ∅ ∅ hpos) e j, condSet_empty_equiv ν hpos]
      exact le_rfl
  | n + 1, ι, _, _, ν, A, hcard, hν, hpos, j => by
      obtain ⟨i, hiA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hins : insert i (A.erase i) = A := Finset.insert_erase hiA
      have hpos_ins : 0 < eventProb ν (insert i (A.erase i)) ∅ := hins.symm ▸ hpos
      have hi_marg : 0 < coordMarginal ν i := lt_of_lt_of_le hpos_ins <| by
        rw [eventProb_def, coordMarginal_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ S,
            (Finset.mem_filter.mp hS).2.1 (Finset.mem_insert_self i _)⟩)
          fun _ _ _ ↦ ENNReal.toReal_nonneg
      obtain ⟨hpos_sub, e, he_val, heq⟩ :=
        condSet_step_in ν i (Finset.notMem_erase i A) (Finset.notMem_empty i) hpos_ins
      have hcard_sub : ((A.erase i).subtype fun k ↦ k ≠ i).card = n := by
        have hc1 : ((A.erase i).subtype fun k ↦ k ≠ i).card = (A.erase i).card := by
          rw [← Finset.card_map (Function.Embedding.subtype fun k ↦ k ≠ i)]
          exact congrArg Finset.card (liftNeFinset_subtype_erase i A)
        have := Finset.card_erase_add_one hiA
        omega
      let j_ins : {k : ι // k ∉ insert i (A.erase i) ∪ ∅} := ⟨j.1, by rw [hins]; exact j.2⟩
      let j_sub := e.symm j_ins
      have he_empty : ((∅ : Finset ι).subtype fun k ↦ k ≠ i) = ∅ := by ext x; simp
      have hpos_sub0 : 0 < eventProb (condIn ν i hi_marg)
          ((A.erase i).subtype fun k ↦ k ≠ i) ∅ := he_empty ▸ hpos_sub
      let j_sub0 : {k : {k : ι // k ≠ i} // k ∉ ((A.erase i).subtype fun k ↦ k ≠ i) ∪ ∅} :=
        ⟨j_sub.1, by rw [← he_empty]; exact j_sub.2⟩
      have hih := marginal_condSet_le_aux n (condIn ν i hi_marg)
        ((A.erase i).subtype fun k ↦ k ≠ i) hcard_sub (hν.condIn i hi_marg) hpos_sub0 j_sub0
      have hstep1 : coordMarginal (condIn ν i hi_marg) j_sub0.1 ≤ coordMarginal ν j.1 := by
        have hval : (j_sub0.1 : ι) = j.1 := he_val j_ins
        simpa [hval] using hν.marginal_condIn_le i hi_marg j_sub0.1
      have hmarg1 : coordMarginal (condSet ν A ∅ hpos) j =
          coordMarginal (condSet ν (insert i (A.erase i)) ∅ hpos_ins) j_ins :=
        marginal_condSet_congr ν hins rfl hpos_ins hpos j_ins
      have hmarg2 : coordMarginal (condSet ν (insert i (A.erase i)) ∅ hpos_ins) j_ins =
          coordMarginal (condSet (condIn ν i hi_marg)
            ((A.erase i).subtype fun k ↦ k ≠ i)
            ((∅ : Finset ι).subtype fun k ↦ k ≠ i) hpos_sub) j_sub := by
        rw [← heq, show j_ins = e j_sub from (e.apply_symm_apply j_ins).symm,
          marginal_map_equiv _ e j_sub]
      have hmarg3 : coordMarginal (condSet (condIn ν i hi_marg)
          ((A.erase i).subtype fun k ↦ k ≠ i)
          ((∅ : Finset ι).subtype fun k ↦ k ≠ i) hpos_sub) j_sub =
          coordMarginal (condSet (condIn ν i hi_marg)
            ((A.erase i).subtype fun k ↦ k ≠ i) ∅ hpos_sub0) j_sub0 :=
        (marginal_condSet_congr (condIn ν i hi_marg) rfl he_empty hpos_sub hpos_sub0 j_sub).symm
      exact (hmarg1.trans (hmarg2.trans hmarg3)).trans_le (hih.trans hstep1)

/-- **Shrinking Marginals Lemma.** For any Strongly Rayleigh distribution $\mu$ on `Finset ι`, any
subset $A \subseteq \iota$ with $\Pr[A \subseteq S] > 0$, and any $j \notin A$, conditioning on
$A \subseteq S$ does not increase the marginal of $j$. -/
theorem IsStronglyRayleigh.marginal_condSet_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ)
    (A : Finset ι) (hpos : 0 < eventProb μ A ∅) (j : {j : ι // j ∉ A ∪ ∅}) :
    coordMarginal (PaperLib.ProbabilityTheory.condSet μ A ∅ hpos) j ≤ coordMarginal μ j.1 :=
  marginal_condSet_le_aux A.card μ A rfl hμ hpos j

end ShrinkingMarginals

end RayleighAndMarginals

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Total mass identity for `unifSingletonFinTwoPMF`. -/
theorem unifSingletonFinTwo_sum :
    (∑ S : Finset (Fin 2), if S = {0} ∨ S = {1} then (2⁻¹ : ℝ≥0∞) else 0) = 1 := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [Finset.sum_eq_add ({0} : Finset (Fin 2)) {1}]
  · simp [ENNReal.inv_two_add_inv_two]
  · exact h01
  · intro S _ hne; simp [hne.1, hne.2]
  · simp
  · simp

/-- Uniform distribution on the two singletons `{{0}, {1}}` of `Fin 2`. -/
noncomputable def unifSingletonFinTwoPMF : PMF (Finset (Fin 2)) :=
  PMF.ofFintype (fun S ↦ if S = {0} ∨ S = {1} then (2⁻¹ : ℝ≥0∞) else 0) unifSingletonFinTwo_sum

theorem unifSingletonFinTwoPMF_def :
    unifSingletonFinTwoPMF = PMF.ofFintype
      (fun S : Finset (Fin 2) ↦ if S = {0} ∨ S = {1} then (2⁻¹ : ℝ≥0∞) else 0)
      unifSingletonFinTwo_sum := by rfl

@[simp, grind =] theorem unifSingletonFinTwoPMF_apply (S : Finset (Fin 2)) :
    unifSingletonFinTwoPMF S = if S = {0} ∨ S = {1} then (2⁻¹ : ℝ≥0∞) else 0 := by
  rw [unifSingletonFinTwoPMF_def, PMF.ofFintype_apply]

theorem generatingPoly_unifSingletonFinTwoPMF :
    generatingPoly unifSingletonFinTwoPMF = C ((2⁻¹ : ℝ) : ℂ) * (X 0 + X 1) := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [generatingPoly_def, Finset.sum_eq_add ({0} : Finset (Fin 2)) {1}]
  · simp [h01, mul_add]
  · exact h01
  · intro S _ hne; simp [hne.1, hne.2]
  · simp
  · simp

/-- Positive witness: `unifSingletonFinTwoPMF` is $1$-homogeneous. -/
theorem isHomogeneousDist_unifSingletonFinTwoPMF :
    IsHomogeneousDist unifSingletonFinTwoPMF 1 := by
  rw [isHomogeneousDist_iff]; intro S hS
  rw [unifSingletonFinTwoPMF_apply] at hS
  split_ifs at hS with h
  · rcases h with rfl | rfl <;> rfl
  · exact absurd rfl hS

/-- Positive witness: `unifSingletonFinTwoPMF` is Strongly Rayleigh on `Fin 2`. -/
theorem isStronglyRayleigh_unifSingletonFinTwoPMF :
    IsStronglyRayleigh unifSingletonFinTwoPMF := by
  rw [isStronglyRayleigh_iff, generatingPoly_unifSingletonFinTwoPMF, isHalfPlaneStable_mul_iff,
    isHalfPlaneStable_C_iff]
  exact ⟨by norm_num, isHalfPlaneStable_X_add_X_finTwo⟩

/-- Strict pairwise negative correlation witness on `Fin 2`. -/
theorem strict_negative_correlation_unifSingletonFinTwoPMF :
    eventProb unifSingletonFinTwoPMF {0, 1} ∅ = 0 ∧
      coordMarginal unifSingletonFinTwoPMF 0 * coordMarginal unifSingletonFinTwoPMF 1 = 1 / 4 ∧
      eventProb unifSingletonFinTwoPMF {0, 1} ∅ <
        coordMarginal unifSingletonFinTwoPMF 0 * coordMarginal unifSingletonFinTwoPMF 1 := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hev : eventProb unifSingletonFinTwoPMF {0, 1} ∅ = 0 := by
    rw [eventProb_def]; refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨hsub, _⟩ := (Finset.mem_filter.mp hS).2
    have h0 : (0 : Fin 2) ∈ S := hsub (by simp)
    have h1 : (1 : Fin 2) ∈ S := hsub (by simp)
    simp [show S ≠ {0} from fun h ↦ by subst h; simp at h1,
      show S ≠ {1} from fun h ↦ by subst h; simp at h0]
  have hm0 : coordMarginal unifSingletonFinTwoPMF 0 = 2⁻¹ := by
    rw [coordMarginal_def, Finset.sum_filter, Finset.sum_eq_single ({0} : Finset (Fin 2))]
    · simp
    · intro S _ hne; by_cases hS1 : S = {1}; · subst hS1; simp
      · simp [hne, hS1]
    · simp
  have hm1 : coordMarginal unifSingletonFinTwoPMF 1 = 2⁻¹ := by
    rw [coordMarginal_def, Finset.sum_filter, Finset.sum_eq_single ({1} : Finset (Fin 2))]
    · simp [h01.symm]
    · intro S _ hne; by_cases hS0 : S = {0}; · subst hS0; simp
      · simp [hS0, hne]
    · simp
  refine ⟨hev, by rw [hm0, hm1]; norm_num, by rw [hev, hm0, hm1]; norm_num⟩

/-- Total mass identity for `correlatedPairFinTwoPMF`. -/
theorem correlatedPairFinTwo_sum :
    (∑ S : Finset (Fin 2), if S = ∅ ∨ S = {0, 1} then (2⁻¹ : ℝ≥0∞) else 0) = 1 := by
  have hne01 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  rw [Finset.sum_eq_add (∅ : Finset (Fin 2)) {0, 1}]
  · simp [ENNReal.inv_two_add_inv_two]
  · exact hne01
  · intro S _ hne; simp [hne.1, hne.2]
  · simp
  · simp

/-- Positively correlated distribution on `Fin 2` placing mass `1/2` on `∅` and `1/2` on
`{0, 1}`. -/
noncomputable def correlatedPairFinTwoPMF : PMF (Finset (Fin 2)) :=
  PMF.ofFintype (fun S ↦ if S = ∅ ∨ S = {0, 1} then (2⁻¹ : ℝ≥0∞) else 0) correlatedPairFinTwo_sum

theorem correlatedPairFinTwoPMF_def :
    correlatedPairFinTwoPMF = PMF.ofFintype
      (fun S : Finset (Fin 2) ↦ if S = ∅ ∨ S = {0, 1} then (2⁻¹ : ℝ≥0∞) else 0)
      correlatedPairFinTwo_sum := by rfl

@[simp, grind =] theorem correlatedPairFinTwoPMF_apply (S : Finset (Fin 2)) :
    correlatedPairFinTwoPMF S = if S = ∅ ∨ S = {0, 1} then (2⁻¹ : ℝ≥0∞) else 0 := by
  rw [correlatedPairFinTwoPMF_def, PMF.ofFintype_apply]

/-- Negative witness: `correlatedPairFinTwoPMF` is NOT Strongly Rayleigh (`1/2 + 1/2 * I * I = 0`).
-/
theorem not_isStronglyRayleigh_correlatedPairFinTwoPMF :
    ¬ IsStronglyRayleigh correlatedPairFinTwoPMF := by
  intro hsr
  refine hsr.isHalfPlaneStable.eval_ne_zero (z := fun _ ↦ Complex.I) (fun _ ↦ by simp) ?_
  have hne01 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hprod : (∏ _ ∈ ({0, 1} : Finset (Fin 2)), Complex.I) = -1 := by
    rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), Complex.I_mul_I]
  rw [eval_generatingPoly, Finset.sum_eq_add (∅ : Finset (Fin 2)) {0, 1}]
  · simp [hne01, hprod]
  · exact hne01
  · intro S _ hneS; simp [hneS.1, hneS.2]
  · simp
  · simp

end Witnesses

end PaperLib.ProbabilityTheory
