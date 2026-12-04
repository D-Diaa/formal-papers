module

public import Mathlib.Probability.Independence.Basic
public import PaperLib.GroupTheory.Perm.LehmerCode
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

import PaperLib.GroupTheory.Perm.LehmerSpectrum
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Independence and Uniform Marginal Laws of the Lehmer Code

Probabilistic properties of the Lehmer code under the uniform probability measure
`Equiv.Perm.uniformMeasure (Fin n)` on finite symmetric groups `Equiv.Perm (Fin n)`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-range Lehmer code and product equivalence**: packaging `σ.lehmerCode i` into
   `PaperLib.Equiv.Perm.lehmerCodeFin σ i : Fin (n - i.val)` upgrades
   `Equiv.Perm.lehmerCodeEquiv n` to the product bijection
   `PaperLib.Equiv.Perm.lehmerCodePiEquiv n : Perm (Fin n) ≃ ∀ i : Fin n, Fin (n - i.val)`.
2. **Product pushforward, mutual independence, and uniform marginals**: pushing forward
   `Equiv.Perm.uniformMeasure (Fin n)` by `PaperLib.Equiv.Perm.lehmerCodePiEquiv n` yields the
   product measure `Measure.pi (fun i ↦ ProbabilityTheory.uniformOn Set.univ)` on
   `∀ i : Fin n, Fin (n - i.val)`. Consequently, both the forward coordinates
   `i ↦ (σ ↦ σ.lehmerCode i)` and the inverse-permutation coordinates
   `i ↦ (σ ↦ (σ⁻¹).lehmerCode i)` are mutually independent (`ProbabilityTheory.iIndepFun`) and
   uniformly distributed on `{0, ..., n - i.val - 1}` with real mass `(n - i.val : ℝ)⁻¹` (and `0`
   above range), yielding product formulas on finite cylinders.
3. **Insertion-rank bridge**: for `π : Perm (Fin n)`, `(π⁻¹).lehmerCode i` counts larger values
   `j > i` appearing to the left of `i` in one-line notation (`π⁻¹ j < π⁻¹ i`). Reindexing via
   `PaperLib.Equiv.Perm.insertionRankIdx n r := ⟨n - 2 - r.val, _⟩` for `r : Fin (n - 1)` gives
   `r.val + 2` choices bounded by `r.val + 2`, mutually independent and uniformly distributed on
   `{0, ..., r.val + 1}` under `uniformMeasure (Fin n)`.

## Main definitions

- `PaperLib.Equiv.Perm.lehmerCodeFin`: finite-range Lehmer code coordinate in `Fin (n - i.val)`.
- `PaperLib.Equiv.Perm.lehmerCodePiEquiv`: canonical bijection from `Equiv.Perm (Fin n)` to
  `∀ i : Fin n, Fin (n - i.val)`.
- `PaperLib.Equiv.Perm.insertionRankIdx`: reverse insertion index `r ↦ n - 2 - r` from
  `Fin (n - 1)` into `Fin n`.

## Main results

- `PaperLib.Equiv.Perm.lehmerCodeFin_injective`, `PaperLib.Equiv.Perm.lehmerCodeFin_eq_iff`:
  injectivity and extensionality of `lehmerCodeFin`.
- `PaperLib.Equiv.Perm.map_lehmerCodePiEquiv_uniformMeasure`,
  `PaperLib.Equiv.Perm.map_lehmerCodeFin_uniformMeasure`,
  `PaperLib.Equiv.Perm.iIndepFun_lehmerCodeFin_uniformMeasure`,
  `PaperLib.Equiv.Perm.iIndepFun_lehmerCode_uniformMeasure`: product pushforward and mutual
  independence of forward Lehmer code coordinates under `uniformMeasure (Fin n)`.
- `PaperLib.Equiv.Perm.map_lehmerCodeFin_inv_uniformMeasure`,
  `PaperLib.Equiv.Perm.iIndepFun_lehmerCodeFin_inv_uniformMeasure`,
  `PaperLib.Equiv.Perm.iIndepFun_lehmerCode_inv_uniformMeasure`: uniform marginals and mutual
  independence of inverse-permutation Lehmer code coordinates.
- `PaperLib.Equiv.Perm.uniformMeasure_real_lehmerCode_eq`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lehmerCode_eq_zero_of_le`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lehmerCode_inv_eq`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lehmerCode_inv_eq_zero_of_le`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_forall_lehmerCode_eq`: marginal and finite-cylinder
  real probability mass formulas.
- `PaperLib.Equiv.Perm.lehmerCode_inv_eq_card_filter`,
  `PaperLib.Equiv.Perm.sub_val_insertionRankIdx`,
  `PaperLib.Equiv.Perm.insertionRankIdx_injective`,
  `PaperLib.Equiv.Perm.lehmerCode_inv_insertionRankIdx_lt`,
  `PaperLib.Equiv.Perm.iIndepFun_lehmerCode_inv_insertionRankIdx_uniformMeasure`,
  `PaperLib.Equiv.Perm.map_lehmerCode_inv_insertionRankIdx_uniformMeasure`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lehmerCode_inv_insertionRankIdx_eq`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lehmerCode_inv_insertionRankIdx_eq_zero_of_le`:
  sequential insertion-rank bridge under `uniformMeasure (Fin n)`.

## References

- D. H. Lehmer, *Teaching combinatorial tricks to a computer*, Proc. Sympos. Appl. Math. **10**
  (1960), 179–193, doi:10.1090/psapm/010/0113289.
- M. Bóna, *Combinatorics of Permutations*, 3rd ed., Chapman and Hall/CRC, 2022,
  doi:10.1201/9780429274107.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  doi:10.1017/cbo9780511801655.
- V. Vajnovszki, *Lehmer code transforms and Mahonian statistics on permutations*, Discrete Math.
  **313** (2012), no. 5, 581–589, doi:10.1016/j.disc.2012.11.030.
-/

public section

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace PaperLib.Equiv.Perm

section FiniteRangeAndProductEquiv

variable {n : ℕ}

/-- The finite-range Lehmer code entry `lehmerCodeFin σ i : Fin (n - i.val)` of
`σ : Perm (Fin n)` at position `i : Fin n`. -/
@[expose] def lehmerCodeFin (σ : Perm (Fin n)) (i : Fin n) : Fin (n - i.val) :=
  ⟨σ.lehmerCode i, σ.lehmerCode_lt i⟩

/-- Definitional unfolding of `PaperLib.Equiv.Perm.lehmerCodeFin`. -/
theorem lehmerCodeFin_def (σ : Perm (Fin n)) (i : Fin n) :
    lehmerCodeFin σ i = ⟨σ.lehmerCode i, σ.lehmerCode_lt i⟩ :=
  rfl

/-- Natural-number value of `lehmerCodeFin σ i` equals `σ.lehmerCode i`. -/
@[simp, grind =]
theorem val_lehmerCodeFin (σ : Perm (Fin n)) (i : Fin n) :
    (lehmerCodeFin σ i).val = σ.lehmerCode i :=
  rfl

/-- A permutation of `Fin n` is uniquely determined by its finite-range Lehmer code. -/
theorem lehmerCodeFin_injective : Function.Injective (lehmerCodeFin (n := n)) := by
  intro σ τ h
  apply lehmerCode_injective
  ext i
  exact congrArg Fin.val (congrFun h i)

/-- Two permutations of `Fin n` are equal iff their finite-range Lehmer codes agree. -/
theorem lehmerCodeFin_eq_iff {σ τ : Perm (Fin n)} :
    lehmerCodeFin σ = lehmerCodeFin τ ↔ σ = τ :=
  lehmerCodeFin_injective.eq_iff

/-- Canonical product bijection identifying `Perm (Fin n)` with `∀ i : Fin n, Fin (n - i.val)`
via the finite-range Lehmer code, constructed from `Equiv.Perm.lehmerCodeEquiv n`. -/
noncomputable def lehmerCodePiEquiv (n : ℕ) :
    Perm (Fin n) ≃ ∀ i : Fin n, Fin (n - i.val) :=
  (lehmerCodeEquiv n).trans
    { toFun := fun c i ↦ ⟨c.1 i, c.2 i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).isLt⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Fin.ext rfl }

/-- Evaluation of `lehmerCodePiEquiv n` at `σ` and `i` equals `lehmerCodeFin σ i`. -/
@[simp, grind =]
theorem lehmerCodePiEquiv_apply (σ : Perm (Fin n)) (i : Fin n) :
    lehmerCodePiEquiv n σ i = lehmerCodeFin σ i := by
  unfold lehmerCodePiEquiv
  rfl

/-- Right-inverse property of `(lehmerCodePiEquiv n).symm` on `lehmerCodeFin`. -/
@[simp, grind =]
theorem lehmerCodeFin_lehmerCodePiEquiv_symm
    (f : ∀ i : Fin n, Fin (n - i.val)) (i : Fin n) :
    lehmerCodeFin ((lehmerCodePiEquiv n).symm f) i = f i :=
  congrFun ((lehmerCodePiEquiv n).apply_symm_apply f) i

/-- Coordinate value of the Lehmer code of `(lehmerCodePiEquiv n).symm f`. -/
@[simp, grind =]
theorem val_lehmerCodePiEquiv_symm
    (f : ∀ i : Fin n, Fin (n - i.val)) (i : Fin n) :
    ((lehmerCodePiEquiv n).symm f).lehmerCode i = (f i).val :=
  congrArg Fin.val (lehmerCodeFin_lehmerCodePiEquiv_symm f i)

end FiniteRangeAndProductEquiv

section IndependenceAndMarginals

private lemma prod_sub_fin_inv_ennreal (n : ℕ) :
    (∏ i : Fin n, ((n - i.val : ℕ) : ℝ≥0∞)⁻¹) = (n.factorial : ℝ≥0∞)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ, Nat.cast_mul]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma nonempty_fin_sub {n : ℕ} (i : Fin n) : Nonempty (Fin (n - i.val)) :=
  ⟨⟨0, Nat.sub_pos_of_lt i.isLt⟩⟩

variable (n : ℕ) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- Pushing forward `Equiv.Perm.uniformMeasure (Fin n)` along
`PaperLib.Equiv.Perm.lehmerCodePiEquiv n` produces the product of discrete uniform measures on
`Fin (n - i.val)`. -/
theorem map_lehmerCodePiEquiv_uniformMeasure :
    (uniformMeasure (Fin n)).map (lehmerCodePiEquiv n) =
      Measure.pi (fun i : Fin n ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin (n - i.val)))) := by
  classical
  have _instNonempty (i : Fin n) : Nonempty (Fin (n - i.val)) := nonempty_fin_sub i
  refine Measure.ext_of_singleton fun f ↦ ?_
  have hpre : (lehmerCodePiEquiv n) ⁻¹' {f} = {(lehmerCodePiEquiv n).symm f} := by
    ext σ
    simp [(lehmerCodePiEquiv n).eq_symm_apply]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton f), hpre,
    uniformMeasure_singleton, Fintype.card_fin, Measure.pi_singleton]
  have hterm (i : Fin n) :
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (n - i.val))) {f i} =
        ((n - i.val : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  simp_rw [hterm, prod_sub_fin_inv_ennreal]

/-- Each finite-range Lehmer code coordinate `σ ↦ lehmerCodeFin σ i` pushes forward
`Equiv.Perm.uniformMeasure (Fin n)` to the uniform probability measure on `Fin (n - i.val)`. -/
theorem map_lehmerCodeFin_uniformMeasure (i : Fin n) :
    (uniformMeasure (Fin n)).map (fun σ : Perm (Fin n) ↦ lehmerCodeFin σ i) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (n - i.val))) := by
  have _instNonempty (j : Fin n) : Nonempty (Fin (n - j.val)) := nonempty_fin_sub j
  have hcomp :
      (fun σ : Perm (Fin n) ↦ lehmerCodeFin σ i) =
        (fun f : ∀ j : Fin n, Fin (n - j.val) ↦ f i) ∘ (lehmerCodePiEquiv n) := by
    ext σ
    simp
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_of_countable _),
    map_lehmerCodePiEquiv_uniformMeasure n]
  exact (measurePreserving_eval
    (fun j : Fin n ↦
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (n - j.val)))) i).map_eq

/-- The finite-range Lehmer code coordinates `i ↦ (σ ↦ lehmerCodeFin σ i)` are mutually
independent under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem iIndepFun_lehmerCodeFin_uniformMeasure :
    ProbabilityTheory.iIndepFun (fun i (σ : Perm (Fin n)) ↦ lehmerCodeFin σ i)
      (uniformMeasure (Fin n)) := by
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (measurable_of_countable _).aemeasurable)]
  have hfun : (fun (σ : Perm (Fin n)) (i : Fin n) ↦ lehmerCodeFin σ i) = lehmerCodePiEquiv n :=
    funext fun σ ↦ funext fun i ↦ (lehmerCodePiEquiv_apply σ i).symm
  rw [hfun, map_lehmerCodePiEquiv_uniformMeasure n]
  simp_rw [map_lehmerCodeFin_uniformMeasure n]

/-- The natural-number-valued Lehmer code coordinates `i ↦ (σ ↦ σ.lehmerCode i)` are mutually
independent under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem iIndepFun_lehmerCode_uniformMeasure :
    ProbabilityTheory.iIndepFun (fun i (σ : Perm (Fin n)) ↦ σ.lehmerCode i)
      (uniformMeasure (Fin n)) := by
  have hcomp : (fun i (σ : Perm (Fin n)) ↦ σ.lehmerCode i) =
      fun i ↦ (Fin.val : Fin (n - i.val) → ℕ) ∘ (fun σ ↦ lehmerCodeFin σ i) :=
    funext fun _ ↦ funext fun _ ↦ rfl
  rw [hcomp]
  exact (iIndepFun_lehmerCodeFin_uniformMeasure n).comp
    (fun i ↦ (Fin.val : Fin (n - i.val) → ℕ)) (fun _ ↦ measurable_of_countable _)

/-- Each finite-range inverse-permutation Lehmer code coordinate `σ ↦ lehmerCodeFin σ⁻¹ i`
pushes forward `Equiv.Perm.uniformMeasure (Fin n)` to the uniform probability measure on
`Fin (n - i.val)`. -/
theorem map_lehmerCodeFin_inv_uniformMeasure (i : Fin n) :
    (uniformMeasure (Fin n)).map (fun σ : Perm (Fin n) ↦ lehmerCodeFin σ⁻¹ i) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (n - i.val))) := by
  have hcomp : (fun σ : Perm (Fin n) ↦ lehmerCodeFin σ⁻¹ i) =
      (fun σ : Perm (Fin n) ↦ lehmerCodeFin σ i) ∘ (·⁻¹) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_inv_uniformMeasure, map_lehmerCodeFin_uniformMeasure n]

/-- The finite-range inverse-permutation Lehmer code coordinates
`i ↦ (σ ↦ lehmerCodeFin σ⁻¹ i)` are mutually independent under
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem iIndepFun_lehmerCodeFin_inv_uniformMeasure :
    ProbabilityTheory.iIndepFun (fun i (σ : Perm (Fin n)) ↦ lehmerCodeFin σ⁻¹ i)
      (uniformMeasure (Fin n)) := by
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (measurable_of_countable _).aemeasurable)]
  have hcomp : (fun (σ : Perm (Fin n)) (i : Fin n) ↦ lehmerCodeFin σ⁻¹ i) =
      (lehmerCodePiEquiv n) ∘ (·⁻¹) :=
    funext fun σ ↦ funext fun i ↦ (lehmerCodePiEquiv_apply σ⁻¹ i).symm
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_inv_uniformMeasure, map_lehmerCodePiEquiv_uniformMeasure n]
  simp_rw [map_lehmerCodeFin_inv_uniformMeasure n]

/-- The inverse-permutation Lehmer code coordinates `i ↦ (σ ↦ (σ⁻¹).lehmerCode i)` are mutually
independent under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem iIndepFun_lehmerCode_inv_uniformMeasure :
    ProbabilityTheory.iIndepFun (fun i (σ : Perm (Fin n)) ↦ (σ⁻¹).lehmerCode i)
      (uniformMeasure (Fin n)) := by
  have hcomp : (fun i (σ : Perm (Fin n)) ↦ (σ⁻¹).lehmerCode i) =
      fun i ↦ (Fin.val : Fin (n - i.val) → ℕ) ∘ (fun σ ↦ lehmerCodeFin σ⁻¹ i) :=
    funext fun _ ↦ funext fun _ ↦ rfl
  rw [hcomp]
  exact (iIndepFun_lehmerCodeFin_inv_uniformMeasure n).comp
    (fun i ↦ (Fin.val : Fin (n - i.val) → ℕ)) (fun _ ↦ measurable_of_countable _)

/-- Marginal real probability mass of `σ.lehmerCode i` on `0 ≤ k < n - i.val`:
`(uniformMeasure (Fin n)).real {σ | σ.lehmerCode i = k} = (n - i.val : ℝ)⁻¹`. -/
theorem uniformMeasure_real_lehmerCode_eq (i : Fin n) {k : ℕ} (hk : k < n - i.val) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.lehmerCode i = k} =
      ((n - i.val : ℝ))⁻¹ := by
  have hpre : {σ : Perm (Fin n) | σ.lehmerCode i = k} =
      (fun σ : Perm (Fin n) ↦ lehmerCodeFin σ i) ⁻¹' {(⟨k, hk⟩ : Fin (n - i.val))} := by
    ext σ
    simp [Fin.ext_iff]
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← measureReal_def, map_lehmerCodeFin_uniformMeasure n, ← Finset.coe_singleton,
    Finset.uniformOn_univ_real_finset, Finset.card_singleton, Nat.cast_one, Fintype.card_fin,
    one_div, Nat.cast_sub i.isLt.le]

omit [MeasurableSingletonClass (Perm (Fin n))] in
/-- Out-of-range real probability mass of `σ.lehmerCode i` for `n - i.val ≤ k`. -/
theorem uniformMeasure_real_lehmerCode_eq_zero_of_le (i : Fin n) {k : ℕ} (hk : n - i.val ≤ k) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.lehmerCode i = k} = 0 := by
  have hempty : {σ : Perm (Fin n) | σ.lehmerCode i = k} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact ne_of_lt (lt_of_lt_of_le (σ.lehmerCode_lt i) hk)
  rw [hempty, measureReal_empty]

/-- Marginal real probability mass of `(σ⁻¹).lehmerCode i` on `0 ≤ k < n - i.val`:
`(uniformMeasure (Fin n)).real {σ | (σ⁻¹).lehmerCode i = k} = (n - i.val : ℝ)⁻¹`. -/
theorem uniformMeasure_real_lehmerCode_inv_eq (i : Fin n) {k : ℕ} (hk : k < n - i.val) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | (σ⁻¹).lehmerCode i = k} =
      ((n - i.val : ℝ))⁻¹ := by
  have hpre : {σ : Perm (Fin n) | (σ⁻¹).lehmerCode i = k} =
      (·⁻¹) ⁻¹' {σ : Perm (Fin n) | σ.lehmerCode i = k} := by
    ext σ
    simp
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_of_countable _) (Set.Finite.measurableSet (Set.toFinite _)),
    ← measureReal_def, map_inv_uniformMeasure, uniformMeasure_real_lehmerCode_eq n i hk]

omit [MeasurableSingletonClass (Perm (Fin n))] in
/-- Out-of-range real probability mass of `(σ⁻¹).lehmerCode i` for `n - i.val ≤ k`. -/
theorem uniformMeasure_real_lehmerCode_inv_eq_zero_of_le (i : Fin n) {k : ℕ}
    (hk : n - i.val ≤ k) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | (σ⁻¹).lehmerCode i = k} = 0 := by
  have hempty : {σ : Perm (Fin n) | (σ⁻¹).lehmerCode i = k} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact ne_of_lt (lt_of_lt_of_le ((σ⁻¹).lehmerCode_lt i) hk)
  rw [hempty, measureReal_empty]

/-- Joint product formula for finite Lehmer code cylinder events under
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem uniformMeasure_real_forall_lehmerCode_eq (S : Finset (Fin n)) (k : Fin n → ℕ)
    (hk : ∀ i ∈ S, k i < n - i.val) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | ∀ i ∈ S, σ.lehmerCode i = k i} =
      ∏ i ∈ S, ((n - i.val : ℝ))⁻¹ := by
  have hinter : {σ : Perm (Fin n) | ∀ i ∈ S, σ.lehmerCode i = k i} =
      ⋂ i ∈ S, (fun σ : Perm (Fin n) ↦ σ.lehmerCode i) ⁻¹' {k i} := by
    ext σ
    simp
  have hind := (iIndepFun_lehmerCode_uniformMeasure n).meas_biInter (S := S)
    (s := fun i ↦ (fun σ : Perm (Fin n) ↦ σ.lehmerCode i) ⁻¹' {k i})
    (fun i _ ↦ ⟨{k i}, measurableSet_singleton (k i), rfl⟩)
  rw [hinter, measureReal_def, hind, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← measureReal_def]
  have hpre : (fun σ : Perm (Fin n) ↦ σ.lehmerCode i) ⁻¹' {k i} =
      {σ : Perm (Fin n) | σ.lehmerCode i = k i} := by
    ext σ
    simp
  rw [hpre, uniformMeasure_real_lehmerCode_eq n i (hk i hi)]

end IndependenceAndMarginals

section InsertionRankAndWitnesses

/-- The inverse-permutation Lehmer code entry `(π⁻¹).lehmerCode i` counts values `j > i` that
appear strictly to the left of `i` in the one-line notation of `π` (`π⁻¹ j < π⁻¹ i`). -/
theorem lehmerCode_inv_eq_card_filter {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    (π⁻¹).lehmerCode i = (Finset.univ.filter fun j : Fin n ↦ i < j ∧ π⁻¹ j < π⁻¹ i).card := by
  rw [lehmerCode_def]

/-- Reverse index mapping `r : Fin (n - 1)` to `n - 2 - r.val : Fin n`, indexing the sequential
insertion steps for values `n - 2, n - 3, ..., 0`. -/
@[expose] def insertionRankIdx (n : ℕ) (r : Fin (n - 1)) : Fin n :=
  ⟨n - 2 - r.val, by omega⟩

/-- Definitional unfolding of `PaperLib.Equiv.Perm.insertionRankIdx`. -/
theorem insertionRankIdx_def (n : ℕ) (r : Fin (n - 1)) :
    insertionRankIdx n r = ⟨n - 2 - r.val, by omega⟩ :=
  rfl

/-- Natural-number value of `insertionRankIdx n r` equals `n - 2 - r.val`. -/
@[simp, grind =]
theorem val_insertionRankIdx (n : ℕ) (r : Fin (n - 1)) :
    (insertionRankIdx n r).val = n - 2 - r.val :=
  rfl

/-- Range-size identity `n - (insertionRankIdx n r).val = r.val + 2` for `r : Fin (n - 1)`. -/
theorem sub_val_insertionRankIdx (n : ℕ) (r : Fin (n - 1)) :
    n - (insertionRankIdx n r).val = r.val + 2 := by
  rw [val_insertionRankIdx]
  have hr := r.isLt
  omega

/-- The reverse index map `PaperLib.Equiv.Perm.insertionRankIdx n : Fin (n - 1) → Fin n` is
injective. -/
theorem insertionRankIdx_injective (n : ℕ) : Function.Injective (insertionRankIdx n) := by
  intro r₁ r₂ h
  have hv := congrArg Fin.val h
  rw [val_insertionRankIdx, val_insertionRankIdx] at hv
  have h1 := r₁.isLt
  have h2 := r₂.isLt
  exact Fin.ext (by omega)

/-- The `r`-th insertion rank `(π⁻¹).lehmerCode (insertionRankIdx n r)` takes values strictly
below `r.val + 2` (i.e., in `{0, ..., r.val + 1}`). -/
theorem lehmerCode_inv_insertionRankIdx_lt {n : ℕ} (π : Perm (Fin n)) (r : Fin (n - 1)) :
    (π⁻¹).lehmerCode (insertionRankIdx n r) < r.val + 2 := by
  rw [← sub_val_insertionRankIdx n r]
  exact (π⁻¹).lehmerCode_lt (insertionRankIdx n r)

section InsertionRankMeasure

variable (n : ℕ) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- The insertion-rank sequence `r ↦ (σ ↦ (σ⁻¹).lehmerCode (insertionRankIdx n r))` on
`Fin (n - 1)` is mutually independent under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem iIndepFun_lehmerCode_inv_insertionRankIdx_uniformMeasure :
    ProbabilityTheory.iIndepFun
      (fun r (σ : Perm (Fin n)) ↦ (σ⁻¹).lehmerCode (insertionRankIdx n r))
      (uniformMeasure (Fin n)) :=
  (iIndepFun_lehmerCode_inv_uniformMeasure n).precomp (insertionRankIdx_injective n)

/-- For each `r : Fin (n - 1)`, the `r`-th insertion rank `(σ⁻¹).lehmerCode (insertionRankIdx n r)`
is uniformly distributed on `{0, ..., r.val + 1}` (`Set.Iic (r.val + 1) : Set ℕ`) under
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem map_lehmerCode_inv_insertionRankIdx_uniformMeasure (r : Fin (n - 1)) :
    (uniformMeasure (Fin n)).map
        (fun σ : Perm (Fin n) ↦ (σ⁻¹).lehmerCode (insertionRankIdx n r)) =
      ProbabilityTheory.uniformOn (Set.Iic (r.val + 1) : Set ℕ) := by
  have hcomp : (fun σ : Perm (Fin n) ↦ (σ⁻¹).lehmerCode (insertionRankIdx n r)) =
      (Fin.val : Fin (n - (insertionRankIdx n r).val) → ℕ) ∘
        (fun σ : Perm (Fin n) ↦ lehmerCodeFin σ⁻¹ (insertionRankIdx n r)) :=
    funext fun _ ↦ rfl
  have hbij : Set.BijOn (Fin.val : Fin (n - (insertionRankIdx n r).val) → ℕ)
      (Set.univ : Set (Fin (n - (insertionRankIdx n r).val)))
      (Set.Iic (r.val + 1)) := by
    refine ⟨fun j _ ↦ ?_, Fin.val_injective.injOn, fun k hk ↦ ?_⟩
    · have hj := j.isLt
      have hsub := sub_val_insertionRankIdx n r
      exact Nat.lt_succ_iff.mp (by omega)
    · refine ⟨⟨k, ?_⟩, trivial, rfl⟩
      rw [sub_val_insertionRankIdx]
      exact Nat.lt_succ_iff.mpr hk
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_lehmerCodeFin_inv_uniformMeasure n (insertionRankIdx n r), hbij.map_uniformOn]

/-- Real marginal probability mass of the `r`-th insertion rank on `0 ≤ k < r.val + 2`:
`(uniformMeasure (Fin n)).real {σ | (σ⁻¹).lehmerCode (insertionRankIdx n r) = k} =
(r.val + 2 : ℝ)⁻¹`. -/
theorem uniformMeasure_real_lehmerCode_inv_insertionRankIdx_eq (r : Fin (n - 1))
    {k : ℕ} (hk : k < r.val + 2) :
    (uniformMeasure (Fin n)).real
        {σ : Perm (Fin n) | (σ⁻¹).lehmerCode (insertionRankIdx n r) = k} =
      ((r.val + 2 : ℝ))⁻¹ := by
  have hk' : k < n - (insertionRankIdx n r).val := by
    rw [sub_val_insertionRankIdx]
    exact hk
  rw [uniformMeasure_real_lehmerCode_inv_eq n (insertionRankIdx n r) hk',
    ← Nat.cast_sub (insertionRankIdx n r).isLt.le, sub_val_insertionRankIdx]
  push_cast
  rfl

omit [MeasurableSingletonClass (Perm (Fin n))] in
/-- Out-of-range real probability mass of the `r`-th insertion rank for `r.val + 2 ≤ k`. -/
theorem uniformMeasure_real_lehmerCode_inv_insertionRankIdx_eq_zero_of_le (r : Fin (n - 1))
    {k : ℕ} (hk : r.val + 2 ≤ k) :
    (uniformMeasure (Fin n)).real
        {σ : Perm (Fin n) | (σ⁻¹).lehmerCode (insertionRankIdx n r) = k} = 0 := by
  have hk' : n - (insertionRankIdx n r).val ≤ k := by
    rw [sub_val_insertionRankIdx]
    exact hk
  exact uniformMeasure_real_lehmerCode_inv_eq_zero_of_le n (insertionRankIdx n r) hk'

end InsertionRankMeasure

/-- Concrete `[Nontrivial]` witness on `Perm (Fin 3)` verifying nontriviality, the marginal
probability `1 / 3` of `σ.lehmerCode 0 = 1`, and the joint cylinder probability
`(1 / 3) * (1 / 2) = 1 / 6` of `σ.lehmerCode 0 = 1 ∧ σ.lehmerCode 1 = 1` for every
singleton-measurable `σ`-algebra on `Perm (Fin 3)`. -/
private theorem lehmerCode_uniformMeasure_fin_three_witness
    (m : MeasurableSpace (Perm (Fin 3)))
    (hm : @MeasurableSingletonClass (Perm (Fin 3)) m) :
    Nontrivial (Perm (Fin 3)) ∧
      (@uniformMeasure (Fin 3) m).real {σ : Perm (Fin 3) | σ.lehmerCode 0 = 1} = 1 / 3 ∧
      (@uniformMeasure (Fin 3) m).real
        {σ : Perm (Fin 3) | σ.lehmerCode 0 = 1 ∧ σ.lehmerCode 1 = 1} = 1 / 6 := by
  let _instM : MeasurableSpace (Perm (Fin 3)) := m
  have _instMS : MeasurableSingletonClass (Perm (Fin 3)) := hm
  refine ⟨⟨⟨1, finRotate 3, by decide⟩⟩, ?_, ?_⟩
  · rw [uniformMeasure_real_lehmerCode_eq 3 0 (by decide)]
    norm_num
  · have hset : {σ : Perm (Fin 3) | σ.lehmerCode 0 = 1 ∧ σ.lehmerCode 1 = 1} =
        {σ : Perm (Fin 3) | ∀ i ∈ ({0, 1} : Finset (Fin 3)), σ.lehmerCode i = 1} := by
      ext σ
      simp
    rw [hset, uniformMeasure_real_forall_lehmerCode_eq 3 ({0, 1} : Finset (Fin 3)) (fun _ ↦ 1)
      (fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · decide
        · rw [Finset.mem_singleton.mp hi']
          decide),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num

/-- Existence witness showing the measurable-space and singleton hypotheses of
`lehmerCode_uniformMeasure_fin_three_witness` are jointly satisfied on `Perm (Fin 3)`. -/
private theorem exists_measurableSpace_lehmerCode_fin_three_witness :
    ∃ (m : MeasurableSpace (Perm (Fin 3))) (_ : @MeasurableSingletonClass (Perm (Fin 3)) m),
      Nontrivial (Perm (Fin 3)) ∧
      (@uniformMeasure (Fin 3) m).real {σ : Perm (Fin 3) | σ.lehmerCode 0 = 1} = 1 / 3 ∧
      (@uniformMeasure (Fin 3) m).real
        {σ : Perm (Fin 3) | σ.lehmerCode 0 = 1 ∧ σ.lehmerCode 1 = 1} = 1 / 6 := by
  let _instM : MeasurableSpace (Perm (Fin 3)) := ⊤
  have instMS : MeasurableSingletonClass (Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  exact ⟨⊤, instMS, lehmerCode_uniformMeasure_fin_three_witness ⊤ instMS⟩

end InsertionRankAndWitnesses

end PaperLib.Equiv.Perm
