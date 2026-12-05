module

public import PaperLib.Probability.Decision.PossibilityMeasure.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Uncertain Measures, Credibility Realizations, Regular Distributions, and Canonical Laws

Axiomatic uncertainty theory (Liu 2007) over possibility and necessity capacities from
`PaperLib.Probability.Decision.PossibilityMeasure.Basic`:

1. **Uncertain measures (`IsUncertainMeasure`)**: normality, complement self-duality, monotonicity,
   and `Summable`-guarded countable subadditivity, with empty-set, `[0, 1]`, nonemptiness, and
   finite-union calculus.
2. **Credibility realizations and Product Axiom (`credibilityMeasure`, `IsUncertainProd`,
   `prodContour`, `credibilityMeasure_iPi`)**: normalized contours induce uncertain measures and
   nonempty families of normalized contours induce normalized product contours satisfying
   $\mathrm{Cr}(\prod_i A_i) = \inf_i \mathrm{Cr}_i(A_i)$.
3. **Regular distributions and inversion (`uncertainDist`, `IsRegularUncertainDist`,
   `invUncertainDist`, `regular_comp_isLinearUncertainDist`)**: $\Phi(\Phi^{-1}(\alpha)) = \alpha$,
   threshold equivalences on $(0, 1)$, invariance to $\mathcal{L}(0, 1)$, and credibility
   realization.
4. **Canonical laws and moments (`linearUncertainDist`, `normalUncertainDist`,
   `stdNormalUncertainDist`, `stdNormalInvDist`)**: regularity, closed-form inverses, antisymmetry
   $\Phi^{-1}(1 - \alpha) = -\Phi^{-1}(\alpha)$, and $\mathcal{L}(0, 1)$ moment integrals.
5. **Witnesses**: `Fin 2 → Bool` product separation from additive probability and a concrete
   `stdNormalUncertainDist` realization on `ℝ`.

## Main declarations and source correspondence

- `\label{def:poss-uncertain-measure}` — `PaperLib.ProbabilityTheory.IsUncertainMeasure`
- `\label{prop:poss-uncertain-calculus}` — `IsUncertainMeasure.{map_empty,nonneg,le_one,mem_Icc}`,
  `IsUncertainMeasure.{nonempty,map_compl,map_union_le,map_biUnion_finset_le}`
- `\label{def:poss-credibility-prod}` — `PaperLib.ProbabilityTheory.credibilityMeasure`,
  `PaperLib.ProbabilityTheory.IsUncertainProd`, `PaperLib.ProbabilityTheory.prodContour`
- `\label{thm:poss-credibility-uncertain-prod}` — `isUncertainMeasure_credibilityMeasure`,
  `credibilityMeasure_iPi`, `isUncertainProd_credibilityMeasure`
- `\label{def:poss-regular-inv-dist}` — `PaperLib.ProbabilityTheory.uncertainDist`,
  `PaperLib.ProbabilityTheory.IsRegularUncertainDist`, `PaperLib.ProbabilityTheory.invUncertainDist`
- `\label{thm:poss-regular-comp-linear}` — `apply_invUncertainDist`, `le_invUncertainDist_iff`,
  `regular_comp_isLinearUncertainDist`, `uncertainDist_credibilityMeasure_regular`
- `\label{def:poss-canonical-dists}` — `PaperLib.ProbabilityTheory.linearUncertainDist`,
  `PaperLib.ProbabilityTheory.normalUncertainDist`, `stdNormalUncertainDist`, `stdNormalInvDist`
- `\label{thm:poss-std-normal-moments}` — `isRegularUncertainDist_linearUncertainDist`,
  `isRegularUncertainDist_normalUncertainDist`, `invUncertainDist_stdNormalUncertainDist_eq`,
  `stdNormalInvDist_one_sub`, `integral_invUncertainDist_linearUncertainDist_unit_pow`
- `\label{prop:poss-uncertain-witnesses}` — `exists_credibilityMeasure_prod_separation_bool`
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Interval Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Axiomatic Uncertain Measures -/

section UncertainMeasure

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Uncertain measure** (Liu 2007): a real-valued set function $\mathcal{M}$ on a measurable
space $(\Gamma, \mathcal{L})$ satisfying normality ($\mathcal{M}(\Gamma) = 1$), self-duality on
complements ($\mathcal{M}(A) + \mathcal{M}(A^c) = 1$), monotonicity on measurable sets, and
countable subadditivity over summable measurable sequences. -/
class IsUncertainMeasure (M : Set Γ → ℝ) : Prop where
  /-- Normality on the full space: `M Set.univ = 1`. -/
  map_univ : M Set.univ = 1
  /-- Self-duality on measurable complements: `M A + M Aᶜ = 1`. -/
  map_add_compl : ∀ {A : Set Γ}, MeasurableSet A → M A + M Aᶜ = 1
  /-- Monotonicity on measurable sets: `A ⊆ B → M A ≤ M B`. -/
  mono : ∀ {A B : Set Γ}, MeasurableSet A → MeasurableSet B → A ⊆ B → M A ≤ M B
  /-- Countable subadditivity on measurable sequences with summable values. -/
  map_iUnion_le : ∀ f : ℕ → Set Γ, (∀ n, MeasurableSet (f n)) →
    Summable (fun n ↦ M (f n)) → M (⋃ n, f n) ≤ ∑' n, M (f n)

/-- Characterization of `PaperLib.ProbabilityTheory.IsUncertainMeasure` by its four axioms. -/
@[grind =]
theorem isUncertainMeasure_iff (M : Set Γ → ℝ) :
    IsUncertainMeasure M ↔
      M Set.univ = 1 ∧
      (∀ {A : Set Γ}, MeasurableSet A → M A + M Aᶜ = 1) ∧
      (∀ {A B : Set Γ}, MeasurableSet A → MeasurableSet B → A ⊆ B → M A ≤ M B) ∧
      (∀ f : ℕ → Set Γ, (∀ n, MeasurableSet (f n)) →
        Summable (fun n ↦ M (f n)) → M (⋃ n, f n) ≤ ∑' n, M (f n)) :=
  ⟨fun h ↦ ⟨h.map_univ, h.map_add_compl, h.mono, h.map_iUnion_le⟩,
    fun ⟨hu, hc, hm, hi⟩ ↦ ⟨hu, hc, hm, hi⟩⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUncertainMeasure`. -/
theorem isUncertainMeasure_def (M : Set Γ → ℝ) :
    IsUncertainMeasure M =
      (M Set.univ = 1 ∧
        (∀ {A : Set Γ}, MeasurableSet A → M A + M Aᶜ = 1) ∧
        (∀ {A B : Set Γ}, MeasurableSet A → MeasurableSet B → A ⊆ B → M A ≤ M B) ∧
        (∀ f : ℕ → Set Γ, (∀ n, MeasurableSet (f n)) →
          Summable (fun n ↦ M (f n)) → M (⋃ n, f n) ≤ ∑' n, M (f n))) :=
  propext (isUncertainMeasure_iff M)

namespace IsUncertainMeasure

/-- Every uncertain measure assigns mass `0` to the empty set. -/
theorem map_empty {M : Set Γ → ℝ} (hM : IsUncertainMeasure M) : M ∅ = 0 := by
  have h := hM.map_add_compl MeasurableSet.empty
  rw [compl_empty, hM.map_univ] at h; linarith

/-- Complement identity `M Aᶜ = 1 - M A` for measurable `A`. -/
theorem map_compl {M : Set Γ → ℝ} (hM : IsUncertainMeasure M) {A : Set Γ}
    (hA : MeasurableSet A) : M Aᶜ = 1 - M A := by linarith [hM.map_add_compl hA]

/-- Every uncertain measure is nonnegative on measurable sets. -/
theorem nonneg {M : Set Γ → ℝ} (hM : IsUncertainMeasure M) {A : Set Γ}
    (hA : MeasurableSet A) : 0 ≤ M A := by
  rw [← hM.map_empty]; exact hM.mono MeasurableSet.empty hA (empty_subset A)

/-- Every uncertain measure is bounded above by `1` on measurable sets. -/
theorem le_one {M : Set Γ → ℝ} (hM : IsUncertainMeasure M) {A : Set Γ}
    (hA : MeasurableSet A) : M A ≤ 1 := by
  rw [← hM.map_univ]; exact hM.mono hA MeasurableSet.univ (subset_univ A)

/-- Values of an uncertain measure on measurable sets lie in `[0, 1]`. -/
theorem mem_Icc {M : Set Γ → ℝ} (hM : IsUncertainMeasure M) {A : Set Γ}
    (hA : MeasurableSet A) : M A ∈ Icc (0 : ℝ) 1 := ⟨hM.nonneg hA, hM.le_one hA⟩

/-- Any space carrying an uncertain measure is nonempty. -/
theorem nonempty {M : Set Γ → ℝ} (hM : IsUncertainMeasure M) : Nonempty Γ := by
  by_contra hne
  have huniv : (Set.univ : Set Γ) = ∅ := by ext γ; exact (hne ⟨γ⟩).elim
  have h01 : (1 : ℝ) = 0 := by rw [← hM.map_univ, huniv, hM.map_empty]
  norm_num at h01

/-- Binary subadditivity of an uncertain measure on measurable sets. -/
theorem map_union_le {M : Set Γ → ℝ} (hM : IsUncertainMeasure M) {A B : Set Γ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : M (A ∪ B) ≤ M A + M B := by
  let f : ℕ → Set Γ := fun n ↦ match n with | 0 => A | 1 => B | _ + 2 => ∅
  have hf_meas : ∀ n, MeasurableSet (f n) :=
    fun | 0 => hA | 1 => hB | _ + 2 => MeasurableSet.empty
  have hf_union : (⋃ n, f n) = A ∪ B := by
    ext γ; simp only [mem_iUnion, mem_union]
    refine ⟨?_, fun h ↦ h.elim (fun ha ↦ ⟨0, ha⟩) (fun hb ↦ ⟨1, hb⟩)⟩
    rintro ⟨_ | _ | n, hn⟩ <;> [exact Or.inl hn; exact Or.inr hn; exact False.elim hn]
  have hf_zero : ∀ n ∉ ({0, 1} : Finset ℕ), M (f n) = 0 := fun n hn ↦ by
    rcases n with _ | _ | n <;> [simp at hn; simp at hn; exact hM.map_empty]
  have htsum : (∑' n, M (f n)) = M A + M B := by rw [tsum_eq_sum hf_zero]; simp [f]
  rw [← hf_union, ← htsum]
  exact hM.map_iUnion_le f hf_meas (summable_of_ne_finset_zero hf_zero)

/-- Finite-union subadditivity of an uncertain measure over any `Finset` of measurable sets. -/
theorem map_biUnion_finset_le {ι : Type*} {M : Set Γ → ℝ} (hM : IsUncertainMeasure M)
    (s : Finset ι) {f : ι → Set Γ} (hf : ∀ i ∈ s, MeasurableSet (f i)) :
    M (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
             exact hM.map_empty.le
  | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, MeasurableSet (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (hM.map_union_le hfa (s.measurableSet_biUnion hfs)).trans (add_le_add le_rfl (ih hfs))

end IsUncertainMeasure

end UncertainMeasure

/-! ### 2. Credibility Measures and Liu's Product Axiom -/

section CredibilityMeasure

variable {Γ : Type*}

/-- **Credibility measure** induced by a real contour $\pi : \Gamma \to \mathbb{R}$, defined as
$\mathrm{Cr}(A) = \frac{1}{2}\bigl(\overline{\Pi}(A) + \underline{\Pi}(A)\bigr)$. -/
noncomputable def credibilityMeasure (π : Γ → ℝ) (A : Set Γ) : ℝ :=
  (possibilityMeasure π A + necessityMeasure π A) / 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.credibilityMeasure`. -/
lemma credibilityMeasure_def (π : Γ → ℝ) :
    credibilityMeasure π = fun A ↦ (possibilityMeasure π A + necessityMeasure π A) / 2 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.credibilityMeasure`. -/
@[simp, grind =] lemma credibilityMeasure_apply (π : Γ → ℝ) (A : Set Γ) :
    credibilityMeasure π A = (possibilityMeasure π A + necessityMeasure π A) / 2 := by rfl

/-- Self-duality of `credibilityMeasure` on any set and its complement. -/
lemma credibilityMeasure_add_compl (π : Γ → ℝ) (A : Set Γ) :
    credibilityMeasure π A + credibilityMeasure π Aᶜ = 1 := by
  simp only [credibilityMeasure_apply, necessityMeasure_apply, compl_compl]; ring

/-- When $\pi$ is normalized ($\sup \pi = 1$), `credibilityMeasure π Set.univ = 1`. -/
lemma credibilityMeasure_univ {π : Γ → ℝ} (hsup : sSup (range π) = 1) :
    credibilityMeasure π Set.univ = 1 := by simp [credibilityMeasure_apply, hsup]

/-- When $\pi$ is normalized ($\sup \pi = 1$), `credibilityMeasure π ∅ = 0`. -/
lemma credibilityMeasure_empty {π : Γ → ℝ} (hsup : sSup (range π) = 1) :
    credibilityMeasure π ∅ = 0 := by simp [credibilityMeasure_apply, hsup]

/-- Nonnegativity of `credibilityMeasure` for `[0, 1]`-valued contours. -/
lemma credibilityMeasure_nonneg {π : Γ → ℝ} (hπ : ∀ γ, π γ ∈ Icc (0 : ℝ) 1) (A : Set Γ) :
    0 ≤ credibilityMeasure π A := by
  rw [credibilityMeasure_apply]
  linarith [possibilityMeasure_nonneg (fun γ ↦ (hπ γ).1) A,
    necessityMeasure_nonneg (fun γ ↦ (hπ γ).2) A]

/-- Upper bound `credibilityMeasure π A ≤ 1` for `[0, 1]`-valued contours. -/
lemma credibilityMeasure_le_one {π : Γ → ℝ} (hπ : ∀ γ, π γ ∈ Icc (0 : ℝ) 1) (A : Set Γ) :
    credibilityMeasure π A ≤ 1 := by
  rw [credibilityMeasure_apply]
  linarith [possibilityMeasure_le_one (fun γ ↦ (hπ γ).2) A,
    necessityMeasure_le_one (fun γ ↦ (hπ γ).1) A]

/-- Values of `credibilityMeasure` lie in `[0, 1]` for `[0, 1]`-valued contours. -/
lemma credibilityMeasure_mem_Icc {π : Γ → ℝ} (hπ : ∀ γ, π γ ∈ Icc (0 : ℝ) 1) (A : Set Γ) :
    credibilityMeasure π A ∈ Icc (0 : ℝ) 1 :=
  ⟨credibilityMeasure_nonneg hπ A, credibilityMeasure_le_one hπ A⟩

/-- Monotonicity of `credibilityMeasure` for `[0, 1]`-valued contours. -/
lemma credibilityMeasure_mono {π : Γ → ℝ} (hπ : ∀ γ, π γ ∈ Icc (0 : ℝ) 1)
    {A B : Set Γ} (hAB : A ⊆ B) : credibilityMeasure π A ≤ credibilityMeasure π B := by
  rw [credibilityMeasure_apply, credibilityMeasure_apply]
  linarith [possibilityMeasure_mono hπ hAB, necessityMeasure_mono hπ hAB]

private lemma possibilityMeasure_compl_eq_one_of_lt {α : Type*} {π : α → ℝ}
    (hπ : ∀ x, π x ∈ Icc (0 : ℝ) 1) (hsup : sSup (range π) = 1) {S : Set α}
    (hlt : possibilityMeasure π S < 1) :
    possibilityMeasure π Sᶜ = 1 ∧ necessityMeasure π S = 0 := by
  have hmax : max (possibilityMeasure π S) (possibilityMeasure π Sᶜ) = 1 := by
    rw [← possibilityMeasure_union hπ S Sᶜ, union_compl_self, possibilityMeasure_univ, hsup]
  have hPc : possibilityMeasure π Sᶜ = 1 := by
    rcases max_choice (possibilityMeasure π S) (possibilityMeasure π Sᶜ) with h | h
    · exact absurd (h.symm.trans hmax) hlt.ne
    · exact h.symm.trans hmax
  exact ⟨hPc, by rw [necessityMeasure_apply, hPc, sub_self]⟩

private lemma possibilityMeasure_iUnion_le {π : Γ → ℝ} (hπ : ∀ γ, π γ ∈ Icc (0 : ℝ) 1)
    (f : ℕ → Set Γ) (hsum : Summable (fun n ↦ possibilityMeasure π (f n))) :
    possibilityMeasure π (⋃ n, f n) ≤ ∑' n, possibilityMeasure π (f n) := by
  rcases (⋃ n, f n).eq_empty_or_nonempty with hEmp | hne
  · rw [hEmp, possibilityMeasure_empty]
    exact tsum_nonneg fun n ↦ possibilityMeasure_nonneg (fun γ ↦ (hπ γ).1) (f n)
  · rw [possibilityMeasure_apply]; refine csSup_le (hne.image π) ?_
    rintro _ ⟨γ, hγ, rfl⟩; obtain ⟨n, hn⟩ := mem_iUnion.mp hγ
    exact (le_possibilityMeasure_of_mem
      (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) (f n)) hn).trans
      (hsum.le_tsum n (fun m _ ↦ possibilityMeasure_nonneg (fun x ↦ (hπ x).1) (f m)))

private lemma summable_split_at {g : ℕ → ℝ} (hg : Summable g) (n₀ : ℕ) :
    ∑' n, g n = g n₀ + ∑' n, (if n = n₀ then (0 : ℝ) else g n) := by
  have hg' : Summable (fun n ↦ if n = n₀ then (0 : ℝ) else g n) :=
    hg.norm.of_norm_bounded fun n ↦ by split_ifs <;> simp
  have h0 : Summable (fun n ↦ if n = n₀ then g n₀ else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ by simp_all
  have hs0 : (∑' n, if n = n₀ then g n₀ else (0 : ℝ)) = g n₀ := by
    rw [tsum_eq_sum (s := {n₀}) (fun n hn ↦ by simp_all)]; simp
  calc ∑' n, g n
      = ∑' n, ((if n = n₀ then g n₀ else (0 : ℝ)) + (if n = n₀ then (0 : ℝ) else g n)) :=
          tsum_congr fun n ↦ by split_ifs with h <;> simp [h]
    _ = _ := by rw [h0.tsum_add hg', hs0]

/-- **Credibility measure realization theorem**: for any measurable space structure on `Γ` and any
normalized `[0, 1]`-valued contour `π : Γ → ℝ` (`sSup (range π) = 1`), `credibilityMeasure π`
satisfies Liu's uncertain measure axioms. -/
theorem isUncertainMeasure_credibilityMeasure [MeasurableSpace Γ] {π : Γ → ℝ}
    (hπ : ∀ γ, π γ ∈ Icc (0 : ℝ) 1) (hsup : sSup (range π) = 1) :
    IsUncertainMeasure (credibilityMeasure π) where
  map_univ := credibilityMeasure_univ hsup
  map_add_compl _ := credibilityMeasure_add_compl π _
  mono _ _ hAB := credibilityMeasure_mono hπ hAB
  map_iUnion_le f _ hsum := by
    let U : Set Γ := ⋃ n, f n
    have hP_nn : ∀ n, 0 ≤ possibilityMeasure π (f n) :=
      fun n ↦ possibilityMeasure_nonneg (fun γ ↦ (hπ γ).1) (f n)
    have hcr_ge : ∀ n, possibilityMeasure π (f n) / 2 ≤ credibilityMeasure π (f n) := fun n ↦ by
      rw [credibilityMeasure_apply]; linarith [necessityMeasure_nonneg (fun γ ↦ (hπ γ).2) (f n)]
    have hsumP : Summable (fun n ↦ possibilityMeasure π (f n)) :=
      Summable.of_nonneg_of_le hP_nn (fun n ↦ by linarith [hcr_ge n]) (hsum.mul_left 2)
    by_cases hUc : possibilityMeasure π Uᶜ = 1
    · have hNU : necessityMeasure π U = 0 := by rw [necessityMeasure_apply, hUc, sub_self]
      have hPU := possibilityMeasure_iUnion_le hπ f hsumP
      have hle2 := (hsumP.div_const 2).tsum_le_tsum hcr_ge hsum
      calc credibilityMeasure π U
          = possibilityMeasure π U / 2 := by rw [credibilityMeasure_apply, hNU, add_zero]
        _ ≤ (∑' n, possibilityMeasure π (f n)) / 2 := by linarith
        _ = ∑' n, possibilityMeasure π (f n) / 2 := tsum_div_const.symm
        _ ≤ ∑' n, credibilityMeasure π (f n) := hle2
    · have hUc_lt : possibilityMeasure π Uᶜ < 1 :=
        lt_of_le_of_ne (possibilityMeasure_le_one (fun γ ↦ (hπ γ).2) Uᶜ) hUc
      have hPU : possibilityMeasure π U = 1 := by
        simpa [compl_compl] using (possibilityMeasure_compl_eq_one_of_lt hπ hsup (S := Uᶜ) hUc_lt).1
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hsumP.tendsto_atTop_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      have hex1 : ∃ n₀, possibilityMeasure π (f n₀) = 1 := by
        by_contra hall; push Not at hall
        have hlt : ∀ n, possibilityMeasure π (f n) < 1 := fun n ↦
          lt_of_le_of_ne (possibilityMeasure_le_one (fun x ↦ (hπ x).2) (f n)) (hall n)
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun n ↦ possibilityMeasure π (f n))
        let M := max (1 / 2) (possibilityMeasure π (f k))
        have hM1 : M < 1 := max_lt (by norm_num) (hlt k)
        have hMle : ∀ n, possibilityMeasure π (f n) ≤ M := fun n ↦ by
          by_cases hn : n < N + 1
          · exact (Finset.le_sup' (fun m ↦ possibilityMeasure π (f m))
              (Finset.mem_range.mpr hn)).trans (hk.le.trans (le_max_right _ _))
          · exact (hN n (le_trans (Nat.le_succ N) (not_lt.mp hn))).trans (le_max_left _ _)
        have hPU_le : possibilityMeasure π U ≤ M := by
          rcases U.eq_empty_or_nonempty with hEmp | hne
          · rw [hEmp, possibilityMeasure_empty]; exact (hP_nn 0).trans (hMle 0)
          · rw [possibilityMeasure_apply]; refine csSup_le (hne.image π) ?_
            rintro _ ⟨γ, hγ, rfl⟩; obtain ⟨n, hn⟩ := mem_iUnion.mp hγ
            exact (le_possibilityMeasure_of_mem
              (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) (f n)) hn).trans (hMle n)
        linarith
      obtain ⟨n₀, hPn₀⟩ := hex1
      let g : ℕ → ℝ := fun n ↦ if n = n₀ then 0 else possibilityMeasure π (f n)
      let h : ℕ → ℝ := fun n ↦ if n = n₀ then 0 else credibilityMeasure π (f n)
      have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by dsimp [g]; split_ifs <;> [norm_num; exact hP_nn n]
      have hh_nn : ∀ n, 0 ≤ h n := fun n ↦ by
        dsimp [h]; split_ifs <;> [norm_num; exact credibilityMeasure_nonneg hπ (f n)]
      have hsum_g : Summable g := hsumP.of_nonneg_of_le hg_nn
        (fun n ↦ by dsimp [g]; split_ifs <;> [exact hP_nn n; exact le_rfl])
      have hsum_h : Summable h := hsum.of_nonneg_of_le hh_nn
        (fun n ↦ by
          dsimp [h]; split_ifs <;> [exact credibilityMeasure_nonneg hπ (f n); exact le_rfl])
      have hP_compl_n₀ :
          possibilityMeasure π (f n₀)ᶜ ≤ max (possibilityMeasure π Uᶜ) (∑' n, g n) := by
        rcases (f n₀)ᶜ.eq_empty_or_nonempty with hEmp | hne
        · rw [hEmp, possibilityMeasure_empty]
          exact le_max_of_le_left (possibilityMeasure_nonneg (fun x ↦ (hπ x).1) Uᶜ)
        · rw [possibilityMeasure_apply]; refine csSup_le (hne.image π) ?_
          rintro _ ⟨γ, hγ, rfl⟩
          by_cases hγU : γ ∈ U
          · obtain ⟨m, hm⟩ := mem_iUnion.mp hγU
            have hle_m : π γ ≤ g m := by
              have hne : m ≠ n₀ := fun heq ↦ hγ (heq ▸ hm)
              simp only [g, ite_eq_right hne]
              exact le_possibilityMeasure_of_mem
                (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) (f m)) hm
            exact le_max_of_le_right (hle_m.trans (hsum_g.le_tsum m fun n _ ↦ hg_nn n))
          · exact le_max_of_le_left (le_possibilityMeasure_of_mem
              (bddAbove_image_of_le_one (fun x ↦ (hπ x).2) Uᶜ) hγU)
      rw [summable_split_at hsum n₀]
      rcases le_total (∑' n, g n) (possibilityMeasure π Uᶜ) with hle | hle
      · have hPc := hP_compl_n₀.trans (max_le le_rfl hle)
        have hh_sum : 0 ≤ ∑' n, h n := tsum_nonneg fun n ↦ hh_nn n
        rw [credibilityMeasure_apply, credibilityMeasure_apply, necessityMeasure_apply,
          necessityMeasure_apply, hPU, hPn₀]; linarith
      · have hPc := hP_compl_n₀.trans (max_le hle le_rfl)
        have hcr0 : 1 - (∑' n, g n) / 2 ≤ credibilityMeasure π (f n₀) := by
          rw [credibilityMeasure_apply, necessityMeasure_apply, hPn₀]; linarith
        have htsum_g2 : (∑' n, g n) / 2 ≤ ∑' n, h n := by
          rw [← tsum_div_const]
          exact (hsum_g.div_const 2).tsum_le_tsum (fun n ↦ by
            by_cases hn : n = n₀
            · simp [g, h, hn]
            · simp only [g, h, ite_eq_right_iff.mpr fun heq ↦ absurd heq hn]; exact hcr_ge n)
            hsum_h
        linarith [credibilityMeasure_le_one hπ U]

/-- Liu's **Product Axiom** predicate: an uncertain measure `M` on the product space `∀ i, Γ i`
satisfies `IsUncertainProd M Mᵢ` if it assigns to every measurable rectangle `Set.univ.pi A`
the infimum `⨅ i, Mᵢ i (A i)` of its coordinate measures. -/
def IsUncertainProd {ι : Type*} {Γᵢ : ι → Type*} [∀ i, MeasurableSpace (Γᵢ i)]
    (M : Set (∀ i, Γᵢ i) → ℝ) (Mᵢ : ∀ i, Set (Γᵢ i) → ℝ) : Prop :=
  ∀ A : ∀ i, Set (Γᵢ i), (∀ i, MeasurableSet (A i)) → M (Set.univ.pi A) = ⨅ i, Mᵢ i (A i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUncertainProd`. -/
lemma isUncertainProd_def {ι : Type*} {Γᵢ : ι → Type*} [∀ i, MeasurableSpace (Γᵢ i)]
    (M : Set (∀ i, Γᵢ i) → ℝ) (Mᵢ : ∀ i, Set (Γᵢ i) → ℝ) :
    IsUncertainProd M Mᵢ = (∀ A : ∀ i, Set (Γᵢ i),
      (∀ i, MeasurableSet (A i)) → M (Set.univ.pi A) = ⨅ i, Mᵢ i (A i)) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsUncertainProd`. -/
@[grind =] lemma isUncertainProd_iff {ι : Type*} {Γᵢ : ι → Type*}
    [∀ i, MeasurableSpace (Γᵢ i)] (M : Set (∀ i, Γᵢ i) → ℝ) (Mᵢ : ∀ i, Set (Γᵢ i) → ℝ) :
    IsUncertainProd M Mᵢ ↔ ∀ A : ∀ i, Set (Γᵢ i),
      (∀ i, MeasurableSet (A i)) → M (Set.univ.pi A) = ⨅ i, Mᵢ i (A i) := Iff.rfl

/-- The **product possibility contour** $\pi(\gamma) = \inf_i \pi_i(\gamma_i)$ associated with a
family of coordinate contours $\pi_i : \Gamma_i \to \mathbb{R}$. -/
noncomputable def prodContour {ι : Type*} {Γᵢ : ι → Type*} (πᵢ : ∀ i, Γᵢ i → ℝ)
    (γ : ∀ i, Γᵢ i) : ℝ :=
  ⨅ i, πᵢ i (γ i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.prodContour`. -/
lemma prodContour_def {ι : Type*} {Γᵢ : ι → Type*} (πᵢ : ∀ i, Γᵢ i → ℝ) :
    prodContour πᵢ = fun γ ↦ ⨅ i, πᵢ i (γ i) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.prodContour`. -/
@[simp, grind =] lemma prodContour_apply {ι : Type*} {Γᵢ : ι → Type*} (πᵢ : ∀ i, Γᵢ i → ℝ)
    (γ : ∀ i, Γᵢ i) : prodContour πᵢ γ = ⨅ i, πᵢ i (γ i) := by rfl

/-- Values of `prodContour πᵢ` lie in `[0, 1]` whenever `ι` is nonempty and every coordinate
contour takes values in `[0, 1]`. -/
lemma prodContour_mem_Icc {ι : Type*} [Nonempty ι] {Γᵢ : ι → Type*} {πᵢ : ∀ i, Γᵢ i → ℝ}
    (hπ : ∀ i x, πᵢ i x ∈ Icc (0 : ℝ) 1) (γ : ∀ i, Γᵢ i) :
    prodContour πᵢ γ ∈ Icc (0 : ℝ) 1 := by
  have hbdd : BddBelow (range fun i ↦ πᵢ i (γ i)) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (hπ i _).1⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨le_ciInf fun i ↦ (hπ i _).1, (ciInf_le hbdd i₀).trans (hπ i₀ _).2⟩

private lemma nonempty_of_sSup_range_eq_one {α : Type*} {f : α → ℝ}
    (hsup : sSup (range f) = 1) : Nonempty α := by
  by_contra hne
  have hr : range f = ∅ := by
    ext y; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
    exact fun x _ ↦ hne ⟨x⟩
  rw [hr, Real.sSup_empty] at hsup; norm_num at hsup

/-- Normalization of `prodContour πᵢ`: when `ι` is nonempty and each coordinate contour is
`[0, 1]`-valued with `sSup (range (πᵢ i)) = 1`, `sSup (range (prodContour πᵢ)) = 1`. -/
theorem sSup_range_prodContour_eq_one {ι : Type*} [Nonempty ι] {Γᵢ : ι → Type*}
    {πᵢ : ∀ i, Γᵢ i → ℝ} (hπ : ∀ i x, πᵢ i x ∈ Icc (0 : ℝ) 1)
    (hsup : ∀ i, sSup (range (πᵢ i)) = 1) : sSup (range (prodContour πᵢ)) = 1 := by
  have : ∀ i, Nonempty (Γᵢ i) := fun i ↦ nonempty_of_sSup_range_eq_one (hsup i)
  apply le_antisymm
  · exact csSup_le (range_nonempty _) fun _ ⟨γ, hγ⟩ ↦ hγ ▸ (prodContour_mem_Icc hπ γ).2
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ := min (ε / 2) (1 / 2)
    have hlt : 1 - δ < 1 := by have : 0 < δ := lt_min (half_pos hε) (by norm_num); linarith
    have hpick : ∀ i, ∃ x : Γᵢ i, 1 - δ < πᵢ i x := fun i ↦ by
      have hbdd_i : BddAbove (range (πᵢ i)) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hπ i x).2⟩
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
        (lt_csSup_iff hbdd_i (range_nonempty _)).mp (by rw [hsup i]; exact hlt)
      exact ⟨x, hx⟩
    choose γ hγ using hpick
    have hle_prod : 1 - δ ≤ prodContour πᵢ γ := le_ciInf fun i ↦ (hγ i).le
    have hbdd_prod : BddAbove (range (prodContour πᵢ)) :=
      ⟨1, by rintro _ ⟨d, rfl⟩; exact (prodContour_mem_Icc hπ d).2⟩
    have hle_sup := le_csSup hbdd_prod (mem_range_self γ)
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith

/-- Product identity for possibility measures under `prodContour`. -/
theorem possibilityMeasure_prodContour_iPi {ι : Type*} [Nonempty ι] {Γᵢ : ι → Type*}
    {πᵢ : ∀ i, Γᵢ i → ℝ} (hπ : ∀ i x, πᵢ i x ∈ Icc (0 : ℝ) 1) (A : ∀ i, Set (Γᵢ i)) :
    possibilityMeasure (prodContour πᵢ) (Set.univ.pi A) =
      ⨅ i, possibilityMeasure (πᵢ i) (A i) := by
  have hP_nn : ∀ i, 0 ≤ possibilityMeasure (πᵢ i) (A i) :=
    fun i ↦ possibilityMeasure_nonneg (fun x ↦ (hπ i x).1) (A i)
  have hbdd_inf : BddBelow (range fun i ↦ possibilityMeasure (πᵢ i) (A i)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact hP_nn i⟩
  by_cases hne : ∀ i, (A i).Nonempty
  · apply le_antisymm
    · choose γ₀ hγ₀ using hne
      rw [possibilityMeasure_apply]
      refine csSup_le (Set.Nonempty.image _ ⟨γ₀, fun i _ ↦ hγ₀ i⟩) ?_
      rintro _ ⟨γ, hγ, rfl⟩; refine le_ciInf fun i ↦ ?_
      exact (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (hπ j _).1⟩ i).trans
        (le_possibilityMeasure_of_mem
          (bddAbove_image_of_le_one (fun x ↦ (hπ i x).2) (A i)) (hγ i (mem_univ i)))
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let r := ⨅ i, possibilityMeasure (πᵢ i) (A i)
      by_cases hr_pos : r ≤ ε / 2
      · linarith [possibilityMeasure_nonneg (fun γ ↦ (prodContour_mem_Icc hπ γ).1) (Set.univ.pi A)]
      · have hr_gt : ε / 2 < r := not_le.mp hr_pos
        have hpick : ∀ i, ∃ x ∈ A i, r - ε / 2 < πᵢ i x := fun i ↦
          (lt_possibilityMeasure_iff (hπ i) (by linarith)).mp
            (lt_of_lt_of_le (by linarith) (ciInf_le hbdd_inf i))
        choose γ hγA hγ_gt using hpick
        have hle_prod : r - ε / 2 ≤ prodContour πᵢ γ := le_ciInf fun i ↦ (hγ_gt i).le
        have hle_sup := le_possibilityMeasure_of_mem
          (bddAbove_image_of_le_one (fun δ ↦ (prodContour_mem_Icc hπ δ).2) (Set.univ.pi A))
          (fun i _ ↦ hγA i)
        linarith
  · push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    have hPi_empty : Set.univ.pi A = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun γ h ↦ Set.notMem_empty _ (hi₀ ▸ h i₀ (mem_univ _))
    rw [hPi_empty, possibilityMeasure_empty]
    exact le_antisymm (le_ciInf hP_nn)
      ((ciInf_le hbdd_inf i₀).trans_eq (by rw [hi₀, possibilityMeasure_empty]))

/-- Product identity for conjugate necessity measures under `prodContour`. -/
theorem necessityMeasure_prodContour_iPi {ι : Type*} [Nonempty ι] {Γᵢ : ι → Type*}
    {πᵢ : ∀ i, Γᵢ i → ℝ} (hπ : ∀ i x, πᵢ i x ∈ Icc (0 : ℝ) 1)
    (hsup : ∀ i, sSup (range (πᵢ i)) = 1) (A : ∀ i, Set (Γᵢ i)) :
    necessityMeasure (prodContour πᵢ) (Set.univ.pi A) = ⨅ i, necessityMeasure (πᵢ i) (A i) := by
  classical
  have : ∀ i, Nonempty (Γᵢ i) := fun i ↦ nonempty_of_sSup_range_eq_one (hsup i)
  have hbdd_sup : BddAbove (range fun i ↦ possibilityMeasure (πᵢ i) (A i)ᶜ) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact possibilityMeasure_le_one (fun x ↦ (hπ i x).2) _⟩
  have hP_compl_eq :
      possibilityMeasure (prodContour πᵢ) (Set.univ.pi A)ᶜ =
        ⨆ i, possibilityMeasure (πᵢ i) (A i)ᶜ := by
    apply le_antisymm
    · rcases (Set.univ.pi A)ᶜ.eq_empty_or_nonempty with hEmp | hne
      · rw [hEmp, possibilityMeasure_empty]; obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact (possibilityMeasure_nonneg (fun x ↦ (hπ i₀ x).1) _).trans (le_ciSup hbdd_sup i₀)
      · rw [possibilityMeasure_apply]; refine csSup_le (hne.image _) ?_
        rintro _ ⟨γ, hγ, rfl⟩
        have hex : ∃ i, γ i ∈ (A i)ᶜ := by
          by_contra hall; push Not at hall; exact hγ (fun i _ ↦ not_not.mp (hall i))
        obtain ⟨i, hi⟩ := hex
        exact (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (hπ j _).1⟩ i).trans
          ((le_possibilityMeasure_of_mem
            (bddAbove_image_of_le_one (fun x ↦ (hπ i x).2) (A i)ᶜ) hi).trans (le_ciSup hbdd_sup i))
    · refine ciSup_le fun i ↦ ?_
      rcases (A i)ᶜ.eq_empty_or_nonempty with hEmp | _
      · rw [hEmp, possibilityMeasure_empty]
        exact possibilityMeasure_nonneg (fun γ ↦ (prodContour_mem_Icc hπ γ).1) _
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let p := possibilityMeasure (πᵢ i) (A i)ᶜ
        have hp_le : p ≤ 1 := possibilityMeasure_le_one (fun x ↦ (hπ i x).2) (A i)ᶜ
        by_cases hp_eps : p ≤ ε / 2
        · linarith [possibilityMeasure_nonneg (fun γ ↦ (prodContour_mem_Icc hπ γ).1)
            (Set.univ.pi A)ᶜ]
        · have hp_gt : ε / 2 < p := not_le.mp hp_eps
          obtain ⟨x₀, hx₀, hx₀_gt⟩ :=
            (lt_possibilityMeasure_iff (hπ i) (by linarith)).mp (by linarith : p - ε / 2 < p)
          have hpick : ∀ j, ∃ y : Γᵢ j, p - ε / 2 < πᵢ j y := fun j ↦ by
            obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (lt_csSup_iff
              ⟨1, by rintro _ ⟨y, rfl⟩; exact (hπ j y).2⟩ (range_nonempty _)).mp
              (show p - ε / 2 < sSup (range (πᵢ j)) by rw [hsup j]; linarith)
            exact ⟨y, hy⟩
          choose y hy_gt using hpick
          let γ := Function.update y i x₀
          have hγ_mem : γ ∈ (Set.univ.pi A)ᶜ := fun hmem ↦
            hx₀ (by simpa [γ] using hmem i (mem_univ i))
          have hle_prod : p - ε / 2 ≤ prodContour πᵢ γ := le_ciInf fun j ↦ by
            dsimp [γ]; by_cases hj : j = i
            · subst hj; rw [Function.update_self]; exact hx₀_gt.le
            · rw [Function.update_of_ne hj]; exact (hy_gt j).le
          linarith [le_possibilityMeasure_of_mem (bddAbove_image_of_le_one
            (fun δ ↦ (prodContour_mem_Icc hπ δ).2) (Set.univ.pi A)ᶜ) hγ_mem]
  rw [necessityMeasure_apply, hP_compl_eq]
  have hbdd_inf : BddBelow (range fun i ↦ necessityMeasure (πᵢ i) (A i)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact necessityMeasure_nonneg (fun x ↦ (hπ i x).2) _⟩
  refine le_antisymm (le_ciInf fun i ↦ ?_) ?_
  · rw [necessityMeasure_apply]; linarith [le_ciSup hbdd_sup i]
  · have hsup_le : (⨆ i, possibilityMeasure (πᵢ i) (A i)ᶜ) ≤
        1 - ⨅ i, necessityMeasure (πᵢ i) (A i) := ciSup_le fun i ↦ by
      have hle := ciInf_le hbdd_inf i; rw [necessityMeasure_apply] at hle; linarith
    linarith

/-- **Credibility Product Axiom**: for any nonempty index type `ι`, coordinate contours
`πᵢ : ∀ i, Γᵢ i → [0, 1]` with `∀ i, sSup (range (πᵢ i)) = 1`, and arbitrary events `A i`,
the credibility measure of `prodContour πᵢ` on `Set.univ.pi A` equals
`⨅ i, credibilityMeasure (πᵢ i) (A i)`. -/
theorem credibilityMeasure_iPi {ι : Type*} [Nonempty ι] {Γᵢ : ι → Type*} {πᵢ : ∀ i, Γᵢ i → ℝ}
    (hπ : ∀ i x, πᵢ i x ∈ Icc (0 : ℝ) 1) (hsup : ∀ i, sSup (range (πᵢ i)) = 1)
    (A : ∀ i, Set (Γᵢ i)) :
    credibilityMeasure (prodContour πᵢ) (Set.univ.pi A) =
      ⨅ i, credibilityMeasure (πᵢ i) (A i) := by
  have hP_eq := possibilityMeasure_prodContour_iPi hπ A
  have hN_eq := necessityMeasure_prodContour_iPi hπ hsup A
  have hbdd_cr : BddBelow (range fun i ↦ credibilityMeasure (πᵢ i) (A i)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact credibilityMeasure_nonneg (hπ i) (A i)⟩
  have hbdd_P : BddBelow (range fun i ↦ possibilityMeasure (πᵢ i) (A i)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact possibilityMeasure_nonneg (fun x ↦ (hπ i x).1) (A i)⟩
  have hbdd_N : BddBelow (range fun i ↦ necessityMeasure (πᵢ i) (A i)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact necessityMeasure_nonneg (fun x ↦ (hπ i x).2) (A i)⟩
  by_cases hall : ∀ i, possibilityMeasure (πᵢ i) (A i) = 1
  · have hP_one : possibilityMeasure (prodContour πᵢ) (Set.univ.pi A) = 1 := by
      rw [hP_eq, show (fun i ↦ possibilityMeasure (πᵢ i) (A i)) = fun _ ↦ 1 from funext hall,
        ciInf_const]
    rw [credibilityMeasure_apply, hP_one, hN_eq]
    refine le_antisymm (le_ciInf fun i ↦ ?_) ?_
    · rw [credibilityMeasure_apply, hall i]; linarith [ciInf_le hbdd_N i]
    · have hle_N : (⨅ i, credibilityMeasure (πᵢ i) (A i)) * 2 - 1 ≤
          ⨅ i, necessityMeasure (πᵢ i) (A i) := le_ciInf fun i ↦ by
        have hle := ciInf_le hbdd_cr i; rw [credibilityMeasure_apply, hall i] at hle; linarith
      linarith
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hi₀_lt := lt_of_le_of_ne (possibilityMeasure_le_one (fun x ↦ (hπ i₀ x).2) (A i₀)) hi₀
    have hP_lt : possibilityMeasure (prodContour πᵢ) (Set.univ.pi A) < 1 :=
      hP_eq ▸ (ciInf_le hbdd_P i₀).trans_lt hi₀_lt
    have hN_zero := (possibilityMeasure_compl_eq_one_of_lt (prodContour_mem_Icc hπ)
      (sSup_range_prodContour_eq_one hπ hsup) hP_lt).2
    have hN_i₀ := (possibilityMeasure_compl_eq_one_of_lt (hπ i₀) (hsup i₀) hi₀_lt).2
    rw [credibilityMeasure_apply, hN_zero, add_zero, hP_eq]
    refine le_antisymm (le_ciInf fun i ↦ ?_) ?_
    · rw [credibilityMeasure_apply]
      linarith [ciInf_le hbdd_P i, necessityMeasure_nonneg (fun x ↦ (hπ i x).2) (A i)]
    · have hle_P : (⨅ i, credibilityMeasure (πᵢ i) (A i)) * 2 ≤
          ⨅ i, possibilityMeasure (πᵢ i) (A i) := le_ciInf fun i ↦ by
        by_cases hi1 : possibilityMeasure (πᵢ i) (A i) = 1
        · have hcr_i₀ := ciInf_le hbdd_cr i₀
          rw [credibilityMeasure_apply, hN_i₀, add_zero] at hcr_i₀; linarith
        · have hNi := (possibilityMeasure_compl_eq_one_of_lt (hπ i) (hsup i)
            (lt_of_le_of_ne (possibilityMeasure_le_one (fun x ↦ (hπ i x).2) _) hi1)).2
          have hcr_i := ciInf_le hbdd_cr i
          rw [credibilityMeasure_apply, hNi, add_zero] at hcr_i; linarith
      linarith

/-- The credibility measure generated by `prodContour πᵢ` is an `IsUncertainMeasure` for any
measurable space structure on `∀ i, Γᵢ i`. -/
theorem isUncertainMeasure_credibilityMeasure_prodContour {ι : Type*} [Nonempty ι]
    {Γᵢ : ι → Type*} [MeasurableSpace (∀ i, Γᵢ i)] {πᵢ : ∀ i, Γᵢ i → ℝ}
    (hπ : ∀ i x, πᵢ i x ∈ Icc (0 : ℝ) 1) (hsup : ∀ i, sSup (range (πᵢ i)) = 1) :
    IsUncertainMeasure (credibilityMeasure (prodContour πᵢ)) :=
  isUncertainMeasure_credibilityMeasure (prodContour_mem_Icc hπ)
    (sSup_range_prodContour_eq_one hπ hsup)

/-- The credibility measure generated by `prodContour πᵢ` satisfies Liu's `IsUncertainProd`
axiom with respect to the coordinate credibility measures `fun i ↦ credibilityMeasure (πᵢ i)`. -/
theorem isUncertainProd_credibilityMeasure {ι : Type*} [Nonempty ι] {Γᵢ : ι → Type*}
    [∀ i, MeasurableSpace (Γᵢ i)] {πᵢ : ∀ i, Γᵢ i → ℝ}
    (hπ : ∀ i x, πᵢ i x ∈ Icc (0 : ℝ) 1) (hsup : ∀ i, sSup (range (πᵢ i)) = 1) :
    IsUncertainProd (credibilityMeasure (prodContour πᵢ)) (fun i ↦ credibilityMeasure (πᵢ i)) :=
  fun A _ ↦ credibilityMeasure_iPi hπ hsup A

end CredibilityMeasure

/-! ### 3. Uncertain Variables, Regular Distributions, and Quantile Inversion -/

section RegularDistributions

variable {Γ : Type*}

/-- The **uncertainty distribution** $\Phi_\xi(x) = \mathcal{M}\{\gamma \in \Gamma \mid
\xi(\gamma) \le x\}$ of a real-valued uncertain variable $\xi : \Gamma \to \mathbb{R}$ with
respect to `M : Set Γ → ℝ`. -/
def uncertainDist (M : Set Γ → ℝ) (ξ : Γ → ℝ) (x : ℝ) : ℝ := M {γ | ξ γ ≤ x}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.uncertainDist`. -/
lemma uncertainDist_def (M : Set Γ → ℝ) (ξ : Γ → ℝ) :
    uncertainDist M ξ = fun x ↦ M {γ | ξ γ ≤ x} := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.uncertainDist`. -/
@[simp, grind =] lemma uncertainDist_apply (M : Set Γ → ℝ) (ξ : Γ → ℝ) (x : ℝ) :
    uncertainDist M ξ x = M {γ | ξ γ ≤ x} := by rfl

/-- For an uncertain measure `M` and measurable `ξ`, `uncertainDist M ξ` maps into `[0, 1]`. -/
lemma uncertainDist_mem_Icc [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertainMeasure M)
    {ξ : Γ → ℝ} (hξ : Measurable ξ) (x : ℝ) : uncertainDist M ξ x ∈ Icc (0 : ℝ) 1 :=
  hM.mem_Icc (hξ measurableSet_Iic)

/-- For an uncertain measure `M` and measurable `ξ`, `uncertainDist M ξ` is monotone. -/
lemma uncertainDist_mono [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertainMeasure M)
    {ξ : Γ → ℝ} (hξ : Measurable ξ) : Monotone (uncertainDist M ξ) :=
  fun _ _ hxy ↦ hM.mono (hξ measurableSet_Iic) (hξ measurableSet_Iic) fun _ h ↦ h.trans hxy

/-- Predicate asserting that $\Phi : \mathbb{R} \to \mathbb{R}$ is a **regular uncertainty
distribution** (Liu 2010): continuous, $[0, 1]$-valued, monotone, strictly increasing on
$\{x \mid 0 < \Phi(x) < 1\}$, with limits $0$ at $-\infty$ and $1$ at $+\infty$. -/
def IsRegularUncertainDist (Φ : ℝ → ℝ) : Prop :=
  Continuous Φ ∧ (∀ x, Φ x ∈ Icc (0 : ℝ) 1) ∧ Monotone Φ ∧
    StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} ∧
    Tendsto Φ atBot (𝓝 0) ∧ Tendsto Φ atTop (𝓝 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsRegularUncertainDist`. -/
lemma isRegularUncertainDist_def (Φ : ℝ → ℝ) :
    IsRegularUncertainDist Φ =
      (Continuous Φ ∧ (∀ x, Φ x ∈ Icc (0 : ℝ) 1) ∧ Monotone Φ ∧
        StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} ∧
        Tendsto Φ atBot (𝓝 0) ∧ Tendsto Φ atTop (𝓝 1)) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsRegularUncertainDist`. -/
@[grind =] lemma isRegularUncertainDist_iff (Φ : ℝ → ℝ) :
    IsRegularUncertainDist Φ ↔
      Continuous Φ ∧ (∀ x, Φ x ∈ Icc (0 : ℝ) 1) ∧ Monotone Φ ∧
        StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} ∧
        Tendsto Φ atBot (𝓝 0) ∧ Tendsto Φ atTop (𝓝 1) := Iff.rfl

namespace IsRegularUncertainDist

/-- Continuity of a regular uncertainty distribution. -/
lemma continuous {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) : Continuous Φ := hΦ.1

/-- Unit-interval range of a regular uncertainty distribution. -/
lemma mem_Icc {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) (x : ℝ) :
    Φ x ∈ Icc (0 : ℝ) 1 := hΦ.2.1 x

/-- Monotonicity of a regular uncertainty distribution. -/
lemma monotone {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) : Monotone Φ := hΦ.2.2.1

/-- Strict monotonicity on `{x | 0 < Φ x ∧ Φ x < 1}` of a regular uncertainty distribution. -/
lemma strictMonoOn {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) :
    StrictMonoOn Φ {x | 0 < Φ x ∧ Φ x < 1} := hΦ.2.2.2.1

/-- Limit `0` at `-∞` of a regular uncertainty distribution. -/
lemma tendsto_atBot {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) :
    Tendsto Φ atBot (𝓝 0) := hΦ.2.2.2.2.1

/-- Limit `1` at `+∞` of a regular uncertainty distribution. -/
lemma tendsto_atTop {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) :
    Tendsto Φ atTop (𝓝 1) := hΦ.2.2.2.2.2

end IsRegularUncertainDist

/-- The **inverse uncertainty distribution** $\Phi^{-1}(\alpha) = \inf \{x \in \mathbb{R} \mid
\alpha \le \Phi(x)\}$ at confidence level $\alpha \in (0, 1)$. -/
noncomputable def invUncertainDist (Φ : ℝ → ℝ) (α : ℝ) : ℝ := sInf {x : ℝ | α ≤ Φ x}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.invUncertainDist`. -/
lemma invUncertainDist_def (Φ : ℝ → ℝ) :
    invUncertainDist Φ = fun α ↦ sInf {x : ℝ | α ≤ Φ x} := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.invUncertainDist`. -/
@[simp, grind =] lemma invUncertainDist_apply (Φ : ℝ → ℝ) (α : ℝ) :
    invUncertainDist Φ α = sInf {x : ℝ | α ≤ Φ x} := by rfl

private lemma nonempty_ge_of_isRegularUncertainDist {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ)
    {α : ℝ} (hα : α < 1) : {x : ℝ | α ≤ Φ x}.Nonempty := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hΦ.tendsto_atTop (Ioi_mem_nhds hα))
  exact ⟨M, (hM M le_rfl).le⟩

private lemma bddBelow_ge_of_isRegularUncertainDist {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ)
    {α : ℝ} (hα : 0 < α) : BddBelow {x : ℝ | α ≤ Φ x} := by
  obtain ⟨m, hm⟩ := eventually_atBot.mp (hΦ.tendsto_atBot (Iio_mem_nhds hα))
  exact ⟨m, fun x hx ↦ not_lt.mp fun hlt ↦ absurd hx (not_le_of_gt (hm x hlt.le))⟩

/-- For a regular uncertainty distribution $\Phi$ and $\alpha \in (0, 1)$,
$\Phi(\Phi^{-1}(\alpha)) = \alpha$. -/
theorem apply_invUncertainDist {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : Φ (invUncertainDist Φ α) = α := by
  have hbdd := bddBelow_ge_of_isRegularUncertainDist hΦ hα.1
  have hmem : invUncertainDist Φ α ∈ {x : ℝ | α ≤ Φ x} :=
    (isClosed_Ici.preimage hΦ.continuous).csInf_mem
      (nonempty_ge_of_isRegularUncertainDist hΦ hα.2) hbdd
  apply le_antisymm _ hmem
  by_contra hgt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hΦ.continuous.continuousAt (Ioi_mem_nhds (not_le.mp hgt)))
  have hy_dist : dist (invUncertainDist Φ α - δ / 2) (invUncertainDist Φ α) < δ := by
    rw [Real.dist_eq, show invUncertainDist Φ α - δ / 2 - invUncertainDist Φ α = -(δ / 2) by ring,
      abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith
  have hy_ge : invUncertainDist Φ α ≤ invUncertainDist Φ α - δ / 2 :=
    csInf_le hbdd (hδ hy_dist : α < Φ (invUncertainDist Φ α - δ / 2)).le
  linarith

/-- Lower-threshold equivalence: $\Phi^{-1}(\alpha) \le x \iff \alpha \le \Phi(x)$ for regular
$\Phi$ and $\alpha \in (0, 1)$. -/
theorem invUncertainDist_le_iff {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) : invUncertainDist Φ α ≤ x ↔ α ≤ Φ x :=
  ⟨fun hx ↦ (apply_invUncertainDist hΦ hα) ▸ hΦ.monotone hx,
    fun hx ↦ csInf_le (bddBelow_ge_of_isRegularUncertainDist hΦ hα.1) hx⟩

/-- Strict upper-threshold equivalence: $x < \Phi^{-1}(\alpha) \iff \Phi(x) < \alpha$ for regular
$\Phi$ and $\alpha \in (0, 1)$. -/
theorem lt_invUncertainDist_iff {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) : x < invUncertainDist Φ α ↔ Φ x < α := by
  simpa only [not_le] using not_congr (invUncertainDist_le_iff hΦ hα x)

/-- Closed upper-threshold equivalence: $x \le \Phi^{-1}(\alpha) \iff \Phi(x) \le \alpha$ for
regular $\Phi$ and $\alpha \in (0, 1)$. -/
theorem le_invUncertainDist_iff {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) : x ≤ invUncertainDist Φ α ↔ Φ x ≤ α := by
  refine ⟨fun hx ↦ (apply_invUncertainDist hΦ hα) ▸ hΦ.monotone hx, fun hx ↦ ?_⟩
  by_contra hlt
  have hgt : invUncertainDist Φ α < x := not_le.mp hlt
  have hΦ_eq : Φ x = α := le_antisymm hx ((invUncertainDist_le_iff hΦ hα x).mp hgt.le)
  have hstrict := hΦ.strictMonoOn
    (show invUncertainDist Φ α ∈ {y : ℝ | 0 < Φ y ∧ Φ y < 1} by
      rw [mem_ofPred_eq, apply_invUncertainDist hΦ hα]; exact hα)
    (show x ∈ {y : ℝ | 0 < Φ y ∧ Φ y < 1} by rw [mem_ofPred_eq, hΦ_eq]; exact hα) hgt
  rw [apply_invUncertainDist hΦ hα, hΦ_eq] at hstrict; exact lt_irrefl α hstrict

/-- Strict lower-threshold equivalence: $\Phi^{-1}(\alpha) < x \iff \alpha < \Phi(x)$ for regular
$\Phi$ and $\alpha \in (0, 1)$. -/
theorem invUncertainDist_lt_iff {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) : invUncertainDist Φ α < x ↔ α < Φ x := by
  simpa only [not_le] using not_congr (le_invUncertainDist_iff hΦ hα x)

/-- For any regular uncertainty distribution $\Phi$, its inverse $\Phi^{-1}$ is strictly increasing
on $(0, 1)$. -/
theorem strictMonoOn_invUncertainDist {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) :
    StrictMonoOn (invUncertainDist Φ) (Ioo (0 : ℝ) 1) := fun _ hα _ hβ hαβ ↦
  (lt_invUncertainDist_iff hΦ hβ _).mpr ((apply_invUncertainDist hΦ hα).symm ▸ hαβ)

/-- **Linear uncertainty distribution** $\mathcal{L}(a, b)(x)$, equal to $0$ for $x \le a$,
$(x - a) / (b - a)$ for $a < x \le b$, and $1$ for $x > b$ (when $a < b$; totalized to a step at
$a$ when $b \le a$). -/
noncomputable def linearUncertainDist (a b x : ℝ) : ℝ :=
  if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.linearUncertainDist`. -/
lemma linearUncertainDist_def (a b : ℝ) :
    linearUncertainDist a b =
      fun x ↦ if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.linearUncertainDist`. -/
@[simp, grind =] lemma linearUncertainDist_apply (a b x : ℝ) :
    linearUncertainDist a b x =
      if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1 := by rfl

/-- On $(-\infty, a]$, `linearUncertainDist a b x = 0`. -/
lemma linearUncertainDist_of_le_left {a b x : ℝ} (hx : x ≤ a) :
    linearUncertainDist a b x = 0 := by simp [linearUncertainDist_apply, hx]

/-- On $(a, b]$, `linearUncertainDist a b x = (x - a) / (b - a)`. -/
lemma linearUncertainDist_of_mem_Ioc {a b x : ℝ} (hxa : a < x) (hxb : x ≤ b) :
    linearUncertainDist a b x = (x - a) / (b - a) := by
  simp [linearUncertainDist_apply, not_le.mpr hxa, hxb]

/-- On $(b, \infty)$ when $a \le b$, `linearUncertainDist a b x = 1`. -/
lemma linearUncertainDist_of_gt_right {a b x : ℝ} (hab : a ≤ b) (hxb : b < x) :
    linearUncertainDist a b x = 1 := by
  simp [linearUncertainDist_apply, not_le.mpr (hab.trans_lt hxb), not_le.mpr hxb]

/-- For $a < b$, `linearUncertainDist a b` is a regular uncertainty distribution. -/
theorem isRegularUncertainDist_linearUncertainDist {a b : ℝ} (hab : a < b) :
    IsRegularUncertainDist (linearUncertainDist a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : linearUncertainDist a b = fun x ↦ max 0 (min 1 ((x - a) / (b - a))) := by
    ext x; by_cases hxa : x ≤ a
    · have h0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa) hba.le
      rw [linearUncertainDist_of_le_left hxa, min_eq_right (h0.trans zero_le_one), max_eq_left h0]
    · by_cases hxb : x ≤ b
      · rw [linearUncertainDist_of_mem_Ioc (not_le.mp hxa) hxb,
          min_eq_right ((div_le_one hba).mpr (sub_le_sub_right hxb a)),
          max_eq_right (div_nonneg (sub_nonneg.mpr (not_le.mp hxa).le) hba.le)]
      · rw [linearUncertainDist_of_gt_right hab.le (not_le.mp hxb),
          min_eq_left ((one_le_div hba).mpr (sub_le_sub_right (not_le.mp hxb).le a)),
          max_eq_right zero_le_one]
  refine ⟨heq ▸ by fun_prop, fun x ↦ ?_, fun x y hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · rw [heq]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · rw [heq]; exact max_le_max_left 0 (min_le_min_left 1
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hba.le))
  · simp only [mem_ofPred_eq] at hx hy
    have hxa : a < x := not_le.mp fun h ↦ by
      rw [linearUncertainDist_of_le_left h] at hx; exact lt_irrefl 0 hx.1
    have hxb : x ≤ b := not_lt.mp fun h ↦ by
      rw [linearUncertainDist_of_gt_right hab.le h] at hx; exact lt_irrefl 1 hx.2
    have hyb : y ≤ b := not_lt.mp fun h ↦ by
      rw [linearUncertainDist_of_gt_right hab.le h] at hy; exact lt_irrefl 1 hy.2
    rw [linearUncertainDist_of_mem_Ioc hxa hxb, linearUncertainDist_of_mem_Ioc (hxa.trans hxy) hyb]
    exact div_lt_div_of_pos_right (sub_lt_sub_right hxy a) hba
  · exact tendsto_nhds_of_eventually_eq <|
      eventually_le_atBot a |>.mono fun x hx ↦ linearUncertainDist_of_le_left hx
  · exact tendsto_nhds_of_eventually_eq <|
      eventually_gt_atTop b |>.mono fun x hx ↦ linearUncertainDist_of_gt_right hab.le hx

/-- Closed-form inverse of `linearUncertainDist a b` on `(0, 1)` for `a < b`. -/
theorem invUncertainDist_linearUncertainDist_eq {a b α : ℝ} (hab : a < b)
    (hα : α ∈ Ioo (0 : ℝ) 1) : invUncertainDist (linearUncertainDist a b) α = a + α * (b - a) := by
  have hreg := isRegularUncertainDist_linearUncertainDist hab
  have hba : 0 < b - a := sub_pos.mpr hab
  let x := a + α * (b - a)
  have hval : linearUncertainDist a b x = α := by
    rw [linearUncertainDist_of_mem_Ioc (by dsimp [x]; nlinarith [hα.1])
      (by dsimp [x]; nlinarith [hα.2])]; dsimp [x]; field_simp [hba.ne']; ring
  exact hreg.strictMonoOn.injOn
    (show invUncertainDist (linearUncertainDist a b) α ∈ _ by
      rw [mem_ofPred_eq, apply_invUncertainDist hreg hα]; exact hα)
    (show x ∈ _ by rw [mem_ofPred_eq, hval]; exact hα)
    ((apply_invUncertainDist hreg hα).trans hval.symm)

/-- **Regular probability-integral transformation**: if `M` is an uncertain measure, `ξ : Γ → ℝ`
is measurable with regular uncertainty distribution `Φ`, then `Φ ∘ ξ` has the unit linear
uncertainty distribution `linearUncertainDist 0 1`. -/
theorem regular_comp_isLinearUncertainDist [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertainMeasure M) {ξ : Γ → ℝ} (hξ : Measurable ξ) {Φ : ℝ → ℝ}
    (hΦ : IsRegularUncertainDist Φ) (hdist : ∀ x, uncertainDist M ξ x = Φ x) :
    uncertainDist M (Φ ∘ ξ) = linearUncertainDist 0 1 := by
  have h_ioo : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → M {γ : Γ | (Φ ∘ ξ) γ ≤ t} = t := fun {t} ht ↦ by
    have hset : {γ : Γ | (Φ ∘ ξ) γ ≤ t} = {γ : Γ | ξ γ ≤ invUncertainDist Φ t} := by
      ext γ; exact (le_invUncertainDist_iff hΦ ht (ξ γ)).symm
    rw [hset, show M {γ | ξ γ ≤ invUncertainDist Φ t} =
      uncertainDist M ξ (invUncertainDist Φ t) from rfl, hdist, apply_invUncertainDist hΦ ht]
  ext α; rw [uncertainDist_apply]
  by_cases hα0 : α < 0
  · have hemp : {γ : Γ | (Φ ∘ ξ) γ ≤ α} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun γ h ↦ not_le_of_gt (hα0.trans_le (hΦ.mem_Icc (ξ γ)).1) h
    rw [hemp, hM.map_empty, linearUncertainDist_of_le_left hα0.le]
  · by_cases hα1 : 1 ≤ α
    · have huniv : {γ : Γ | (Φ ∘ ξ) γ ≤ α} = Set.univ := Set.eq_univ_iff_forall.mpr
        fun γ ↦ (hΦ.mem_Icc (ξ γ)).2.trans hα1
      rw [huniv, hM.map_univ]
      rcases eq_or_lt_of_le hα1 with rfl | hgt
      · simp
      · exact (linearUncertainDist_of_gt_right zero_le_one hgt).symm
    · have hα_lt : α < 1 := not_le.mp hα1
      by_cases hα_pos : 0 < α
      · rw [h_ioo ⟨hα_pos, hα_lt⟩, linearUncertainDist_of_mem_Ioc hα_pos hα_lt.le,
          sub_zero, sub_zero, div_one]
      · have hα_eq : α = 0 := le_antisymm (not_lt.mp hα_pos) (not_lt.mp hα0)
        subst hα_eq; rw [linearUncertainDist_of_le_left le_rfl]
        have hm0 : MeasurableSet {γ : Γ | (Φ ∘ ξ) γ ≤ 0} :=
          (hΦ.continuous.measurable.comp hξ) measurableSet_Iic
        refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (hM.nonneg hm0)
        let δ := min (ε / 2) (1 / 2)
        have hδ : δ ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
        have hmδ : MeasurableSet {γ : Γ | (Φ ∘ ξ) γ ≤ δ} :=
          (hΦ.continuous.measurable.comp hξ) measurableSet_Iic
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        linarith [hM.mono hm0 hmδ (fun _ h ↦ h.trans hδ.1.le), h_ioo hδ]

private lemma regular_contour_mem_Icc {Φ : ℝ → ℝ} (hΦ : IsRegularUncertainDist Φ) (x : ℝ) :
    2 * min (Φ x) (1 - Φ x) ∈ Icc (0 : ℝ) 1 := by
  have hx := hΦ.mem_Icc x
  exact ⟨mul_nonneg (by norm_num) (le_min hx.1 (sub_nonneg.mpr hx.2)),
    by linarith [min_le_left (Φ x) (1 - Φ x), min_le_right (Φ x) (1 - Φ x)]⟩

private lemma exists_gt_lt_of_continuous {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (x : ℝ) {b : ℝ}
    (hb : Φ x < b) : ∃ y > x, Φ y < b := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hΦ.continuousAt (Iio_mem_nhds hb))
  refine ⟨x + δ / 2, by linarith, hδ (Metric.mem_ball.mpr ?_)⟩
  rw [Real.dist_eq, show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]; linarith

/-- **Liu credibility representation theorem**: any regular uncertainty distribution $\Phi$ is
realized as the identity uncertain variable distribution under the credibility measure induced by
the unimodal contour $\pi(x) = 2 \min(\Phi(x), 1 - \Phi(x))$ on $\mathbb{R}$. -/
theorem isUncertainMeasure_credibilityMeasure_regular {Φ : ℝ → ℝ}
    (hΦ : IsRegularUncertainDist Φ) :
    IsUncertainMeasure (credibilityMeasure (fun x ↦ 2 * min (Φ x) (1 - Φ x))) := by
  let π : ℝ → ℝ := fun x ↦ 2 * min (Φ x) (1 - Φ x)
  have hπ := regular_contour_mem_Icc hΦ
  have hsup : sSup (range π) = 1 := le_antisymm
    (csSup_le (range_nonempty π) fun _ ⟨x, hx⟩ ↦ hx ▸ (hπ x).2)
    ((by dsimp [π]; rw [apply_invUncertainDist hΦ ⟨by norm_num, by norm_num⟩]; norm_num :
      π (invUncertainDist Φ (1 / 2)) = 1) ▸
      le_csSup ⟨1, by rintro _ ⟨x, rfl⟩; exact (hπ x).2⟩
        (mem_range_self (invUncertainDist Φ (1 / 2))))
  exact isUncertainMeasure_credibilityMeasure hπ hsup

/-- Any regular uncertainty distribution $\Phi$ equals `uncertainDist M id` for Liu's credibility
measure $M = \mathrm{Cr}(2 \min(\Phi, 1 - \Phi))$ on $\mathbb{R}$. -/
theorem uncertainDist_credibilityMeasure_regular {Φ : ℝ → ℝ}
    (hΦ : IsRegularUncertainDist Φ) (x : ℝ) :
    uncertainDist (credibilityMeasure (fun y ↦ 2 * min (Φ y) (1 - Φ y))) id x = Φ x := by
  let π : ℝ → ℝ := fun y ↦ 2 * min (Φ y) (1 - Φ y)
  have hπ := regular_contour_mem_Icc hΦ
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let x₀ := invUncertainDist Φ (1 / 2)
  have hπ₀ : π x₀ = 1 := by dsimp [π]; rw [apply_invUncertainDist hΦ hhalf]; norm_num
  have hcr : uncertainDist (credibilityMeasure π) id x =
      (possibilityMeasure π (Iic x) + (1 - possibilityMeasure π (Ioi x))) / 2 := by
    rw [uncertainDist_apply, credibilityMeasure_apply, necessityMeasure_apply,
      show {y : ℝ | id y ≤ x} = Iic x from rfl, compl_Iic]
  change uncertainDist (credibilityMeasure π) id x = Φ x; rw [hcr]
  by_cases hx : Φ x ≤ 1 / 2
  · have hP_Iic : possibilityMeasure π (Iic x) = 2 * Φ x := by
      rw [possibilityMeasure_apply]; refine le_antisymm (csSup_le (nonempty_Iic.image π) ?_)
        (le_csSup (bddAbove_image_of_le_one (fun y ↦ (hπ y).2) (Iic x))
          ⟨x, mem_Iic.mpr le_rfl, by dsimp [π]; rw [min_eq_left (by linarith)]⟩)
      rintro _ ⟨y, hy, rfl⟩; have hΦy := hΦ.monotone hy
      dsimp [π]; rw [min_eq_left (by linarith)]; linarith
    have hP_Ioi : possibilityMeasure π (Ioi x) = 1 := by
      apply le_antisymm (possibilityMeasure_le_one (fun y ↦ (hπ y).2) (Ioi x))
      by_cases hx_lt : Φ x < 1 / 2
      · calc (1 : ℝ) = π x₀ := hπ₀.symm
          _ ≤ possibilityMeasure π (Ioi x) := le_possibilityMeasure_of_mem
            (bddAbove_image_of_le_one (fun y ↦ (hπ y).2) (Ioi x))
            ((lt_invUncertainDist_iff hΦ hhalf x).mpr hx_lt)
      · have hx_eq : Φ x = 1 / 2 := le_antisymm hx (not_lt.mp hx_lt)
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨y, hy_gt, hy_lt⟩ := exists_gt_lt_of_continuous hΦ.continuous x
          (by rw [hx_eq]; linarith : Φ x < 1 / 2 + ε / 4)
        have hy_ge : 1 / 2 ≤ Φ y := hx_eq ▸ hΦ.monotone hy_gt.le
        have hπy : 1 - ε / 2 ≤ π y := by
          dsimp [π]
          rw [mul_min_of_nonneg _ _ (by norm_num)]
          exact le_min (by linarith) (by linarith)
        linarith [le_possibilityMeasure_of_mem
          (bddAbove_image_of_le_one (fun z ↦ (hπ z).2) (Ioi x)) hy_gt]
    rw [hP_Iic, hP_Ioi]; ring
  · have hx_gt : 1 / 2 < Φ x := not_le.mp hx
    have hP_Iic : possibilityMeasure π (Iic x) = 1 := by
      refine le_antisymm (possibilityMeasure_le_one (fun y ↦ (hπ y).2) (Iic x)) ?_
      rw [← hπ₀]; exact le_possibilityMeasure_of_mem
        (bddAbove_image_of_le_one (fun y ↦ (hπ y).2) (Iic x))
        ((invUncertainDist_lt_iff hΦ hhalf x).mpr hx_gt).le
    have hP_Ioi : possibilityMeasure π (Ioi x) = 2 * (1 - Φ x) := by
      apply le_antisymm
      · rw [possibilityMeasure_apply]; refine csSup_le (nonempty_Ioi.image π) ?_
        rintro _ ⟨y, hy, rfl⟩; have hΦy := hΦ.monotone (mem_Ioi.mp hy).le
        dsimp [π]; rw [min_eq_right (by linarith)]; linarith
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨y, hy_gt, hy_lt⟩ :=
          exists_gt_lt_of_continuous hΦ.continuous x (by linarith : Φ x < Φ x + ε / 4)
        have hy_ge : 1 / 2 < Φ y := hx_gt.trans_le (hΦ.monotone hy_gt.le)
        have hπy : 2 * (1 - Φ x) - ε / 2 ≤ π y := by
          dsimp [π]; rw [min_eq_right (by linarith)]; linarith
        linarith [le_possibilityMeasure_of_mem
          (bddAbove_image_of_le_one (fun z ↦ (hπ z).2) (Ioi x)) hy_gt]
    rw [hP_Iic, hP_Ioi]; ring

end RegularDistributions

/-! ### 4. Canonical Distributions and Population Moments -/

section CanonicalDistributions

/-- **Normal uncertainty distribution** $\mathcal{N}(e, \sigma)(x) =
\bigl(1 + \exp(\pi (e - x) / (\sqrt{3}\,\sigma))\bigr)^{-1}$ (Liu 2007). For $\sigma > 0$, this
is a regular uncertainty distribution with inverse $\Phi^{-1}(\alpha) = e +
\frac{\sigma\sqrt{3}}{\pi}\ln\frac{\alpha}{1 - \alpha}$. -/
noncomputable def normalUncertainDist (μ σ x : ℝ) : ℝ :=
  (1 + Real.exp (Real.pi * (μ - x) / (Real.sqrt 3 * σ)))⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.normalUncertainDist`. -/
lemma normalUncertainDist_def (μ σ : ℝ) :
    normalUncertainDist μ σ =
      fun x ↦ (1 + Real.exp (Real.pi * (μ - x) / (Real.sqrt 3 * σ)))⁻¹ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.normalUncertainDist`. -/
@[simp, grind =] lemma normalUncertainDist_apply (μ σ x : ℝ) :
    normalUncertainDist μ σ x =
      (1 + Real.exp (Real.pi * (μ - x) / (Real.sqrt 3 * σ)))⁻¹ := by rfl

/-- **Standard normal uncertainty distribution** $\mathcal{N}(0, 1)$. -/
noncomputable def stdNormalUncertainDist (x : ℝ) : ℝ := normalUncertainDist 0 1 x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.stdNormalUncertainDist`. -/
lemma stdNormalUncertainDist_def :
    stdNormalUncertainDist = fun x ↦ normalUncertainDist 0 1 x := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stdNormalUncertainDist`. -/
@[simp, grind =] lemma stdNormalUncertainDist_apply (x : ℝ) :
    stdNormalUncertainDist x = normalUncertainDist 0 1 x := by rfl

/-- **Standard normal inverse uncertainty distribution**
$\Phi^{-1}(\alpha) = \frac{\sqrt{3}}{\pi} \ln\frac{\alpha}{1 - \alpha}$ for $\alpha \in (0, 1)$.
-/
noncomputable def stdNormalInvDist (α : ℝ) : ℝ :=
  Real.sqrt 3 / Real.pi * Real.log (α / (1 - α))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.stdNormalInvDist`. -/
lemma stdNormalInvDist_def :
    stdNormalInvDist = fun α ↦ Real.sqrt 3 / Real.pi * Real.log (α / (1 - α)) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stdNormalInvDist`. -/
@[simp, grind =] lemma stdNormalInvDist_apply (α : ℝ) :
    stdNormalInvDist α = Real.sqrt 3 / Real.pi * Real.log (α / (1 - α)) := by rfl

/-- For any mean $\mu \in \mathbb{R}$ and standard deviation $\sigma > 0$, `normalUncertainDist μ σ`
is a regular uncertainty distribution taking values in $(0, 1)$ everywhere. -/
theorem isRegularUncertainDist_normalUncertainDist (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsRegularUncertainDist (normalUncertainDist μ σ) := by
  have hden : 0 < Real.sqrt 3 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hc : 0 < Real.pi / (Real.sqrt 3 * σ) := div_pos Real.pi_pos hden
  have hstrict : StrictMono (normalUncertainDist μ σ) := fun x y hxy ↦ by
    simp only [normalUncertainDist_apply]
    have hlt := Real.exp_lt_exp.mpr
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hxy μ) Real.pi_pos) hden)
    exact inv_strictAnti₀ (by linarith [Real.exp_pos (Real.pi * (μ - y) / (Real.sqrt 3 * σ))])
      (by linarith)
  have hlin_bot : Tendsto (fun x ↦ Real.pi * (μ - x) / (Real.sqrt 3 * σ)) atBot atTop := by
    rw [tendsto_atTop]; intro b
    filter_upwards [eventually_le_atBot (μ - b / (Real.pi / (Real.sqrt 3 * σ)))] with x hx
    have h2 := (div_le_iff₀ hc).mp (show b / (Real.pi / (Real.sqrt 3 * σ)) ≤ μ - x by linarith)
    linarith [show Real.pi * (μ - x) / (Real.sqrt 3 * σ) =
      (μ - x) * (Real.pi / (Real.sqrt 3 * σ)) by ring]
  have hlin_top : Tendsto (fun x ↦ Real.pi * (μ - x) / (Real.sqrt 3 * σ)) atTop atBot := by
    rw [tendsto_atBot]; intro b
    filter_upwards [eventually_ge_atTop (μ - b / (Real.pi / (Real.sqrt 3 * σ)))] with x hx
    have h2 := (le_div_iff₀ hc).mp (show μ - x ≤ b / (Real.pi / (Real.sqrt 3 * σ)) by linarith)
    linarith [show Real.pi * (μ - x) / (Real.sqrt 3 * σ) =
      (μ - x) * (Real.pi / (Real.sqrt 3 * σ)) by ring]
  refine ⟨Continuous.inv₀ (by fun_prop) fun x ↦ ne_of_gt
      (by linarith [Real.exp_pos (Real.pi * (μ - x) / (Real.sqrt 3 * σ))]),
    fun x ↦ ⟨inv_nonneg.mpr (by linarith [Real.exp_pos (Real.pi * (μ - x) / (Real.sqrt 3 * σ))]),
      inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (Real.pi * (μ - x) / (Real.sqrt 3 * σ))])⟩,
    hstrict.monotone, fun _ _ _ _ hxy ↦ hstrict hxy, ?_, ?_⟩
  · have hexp : Tendsto (fun x ↦ 1 + Real.exp (Real.pi * (μ - x) / (Real.sqrt 3 * σ)))
        atBot atTop := by
      rw [tendsto_atTop]; intro b
      filter_upwards [tendsto_atTop.mp (Real.tendsto_exp_atTop.comp hlin_bot) b] with x hx
      dsimp only [Function.comp_apply] at hx; linarith
    exact (hexp.inv_tendsto_atTop).congr fun x ↦ (normalUncertainDist_apply μ σ x).symm
  · have hexp := (Real.tendsto_exp_atBot.comp hlin_top).const_add 1
    rw [add_zero] at hexp; have hexp' := hexp.inv₀ one_ne_zero; rw [inv_one] at hexp'
    exact hexp'.congr fun x ↦ (normalUncertainDist_apply μ σ x).symm

/-- The standard normal uncertainty distribution `stdNormalUncertainDist` is regular. -/
theorem isRegularUncertainDist_stdNormalUncertainDist :
    IsRegularUncertainDist stdNormalUncertainDist :=
  isRegularUncertainDist_normalUncertainDist 0 zero_lt_one

/-- Closed-form inverse of `normalUncertainDist μ σ` on `(0, 1)` for `σ > 0`. -/
theorem invUncertainDist_normalUncertainDist_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    invUncertainDist (normalUncertainDist μ σ) α = μ + σ * stdNormalInvDist α := by
  have hreg := isRegularUncertainDist_normalUncertainDist μ hσ
  let x := μ + σ * stdNormalInvDist α
  have hsqrt3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have harg : Real.pi * (μ - x) / (Real.sqrt 3 * σ) = -Real.log (α / (1 - α)) := by
    dsimp [x, stdNormalInvDist]; field_simp [hσ.ne', hsqrt3, Real.pi_ne_zero]; ring
  have hval : normalUncertainDist μ σ x = α := by
    rw [normalUncertainDist_apply, harg, Real.exp_neg,
      Real.exp_log (div_pos hα.1 (sub_pos.mpr hα.2))]
    field_simp [hα.1.ne', (sub_pos.mpr hα.2).ne']; ring
  exact hreg.strictMonoOn.injOn
    (by rw [mem_ofPred_eq, apply_invUncertainDist hreg hα]; exact hα)
    (by rw [mem_ofPred_eq, hval]; exact hα) ((apply_invUncertainDist hreg hα).trans hval.symm)

/-- Closed-form inverse of `stdNormalUncertainDist` on `(0, 1)`. -/
theorem invUncertainDist_stdNormalUncertainDist_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    invUncertainDist stdNormalUncertainDist α = stdNormalInvDist α := by
  simpa [stdNormalUncertainDist_def] using invUncertainDist_normalUncertainDist_eq 0 zero_lt_one hα

/-- Antisymmetry of the standard normal inverse uncertainty distribution:
`stdNormalInvDist (1 - α) = -stdNormalInvDist α`. -/
theorem stdNormalInvDist_one_sub (α : ℝ) : stdNormalInvDist (1 - α) = -stdNormalInvDist α := by
  rw [stdNormalInvDist_apply, stdNormalInvDist_apply, sub_sub_cancel,
    show (1 - α) / α = (α / (1 - α))⁻¹ from (inv_div α (1 - α)).symm, Real.log_inv]; ring

/-- Median centering of `stdNormalInvDist`: `stdNormalInvDist (1 / 2) = 0`. -/
theorem stdNormalInvDist_half : stdNormalInvDist (1 / 2) = 0 := by
  rw [stdNormalInvDist_apply]; norm_num

/-- Population moment integral of the unit linear uncertainty distribution $\mathcal{L}(0, 1)$:
$\int_0^1 \Phi^{-1}(\alpha)^k\,d\alpha = \frac{1}{k + 1}$ for all $k \in \mathbb{N}$. -/
theorem integral_invUncertainDist_linearUncertainDist_unit_pow (k : ℕ) :
    ∫ α in (0 : ℝ)..1, (invUncertainDist (linearUncertainDist 0 1) α) ^ k =
      1 / ((k : ℝ) + 1) := by
  have hint_eq :
      ∫ α in (0 : ℝ)..1, (invUncertainDist (linearUncertainDist 0 1) α) ^ k =
        ∫ α in (0 : ℝ)..1, α ^ k := by
    refine intervalIntegral.integral_congr_ae ?_
    refine (ae_iff.mpr (by simp) : ∀ᵐ α ∂volume, α ≠ (1 : ℝ)).mono fun α hα1 hα ↦ ?_
    rw [uIoc_of_le zero_le_one] at hα
    rw [invUncertainDist_linearUncertainDist_eq zero_lt_one ⟨hα.1, lt_of_le_of_ne hα.2 hα1⟩]
    ring_nf
  rw [hint_eq, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

end CanonicalDistributions

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Finite product separation witness**: on `Fin 2 → Bool`, the product credibility measure
generated by two asymmetric normalized contours satisfies `IsUncertainMeasure` and
`IsUncertainProd`, yet is strictly subadditive on disjoint measurable sets and disagrees with
multiplicative independence on rectangles. -/
theorem exists_credibilityMeasure_prod_separation_bool :
    ∃ (πᵢ : Fin 2 → Bool → ℝ) (A B : Set (Fin 2 → Bool)),
      (∀ i b, πᵢ i b ∈ Icc (0 : ℝ) 1) ∧ (∀ i, sSup (range (πᵢ i)) = 1) ∧
      IsUncertainMeasure (credibilityMeasure (prodContour πᵢ)) ∧
      IsUncertainProd (credibilityMeasure (prodContour πᵢ))
        (fun i ↦ credibilityMeasure (πᵢ i)) ∧
      MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
      credibilityMeasure (prodContour πᵢ) (A ∪ B) <
        credibilityMeasure (prodContour πᵢ) A + credibilityMeasure (prodContour πᵢ) B ∧
      credibilityMeasure (prodContour πᵢ) (Set.univ.pi (fun _ ↦ ({false} : Set Bool))) ≠
        credibilityMeasure (πᵢ 0) {false} * credibilityMeasure (πᵢ 1) {false} := by
  let πᵢ : Fin 2 → Bool → ℝ :=
    fun i b ↦ if i = 0 then (if b then 1 else 1 / 2) else (if b then 1 else 2 / 3)
  let xA : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  let xB : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  let tt : Fin 2 → Bool := fun _ ↦ true
  let A : Set (Fin 2 → Bool) := {xA}
  let B : Set (Fin 2 → Bool) := {xB}
  have hπ : ∀ i b, πᵢ i b ∈ Icc (0 : ℝ) 1 := fun i b ↦ by fin_cases i <;> cases b <;> norm_num [πᵢ]
  have hsup : ∀ i, sSup (range (πᵢ i)) = 1 := fun i ↦ le_antisymm
    (csSup_le (range_nonempty _) fun _ ⟨b, hb⟩ ↦ hb ▸ (hπ i b).2)
    ((by fin_cases i <;> norm_num [πᵢ] : πᵢ i true = 1) ▸
      le_csSup ⟨1, by rintro _ ⟨b, rfl⟩; exact (hπ i b).2⟩ (mem_range_self true))
  have hsing : ∀ x : Fin 2 → Bool, MeasurableSet ({x} : Set (Fin 2 → Bool)) := fun x ↦ by
    rw [show ({x} : Set (Fin 2 → Bool)) = Set.univ.pi fun i ↦ {x i} by
      ext γ; simp only [mem_singleton_iff, Set.mem_pi, mem_univ, true_implies, funext_iff] ]
    exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.singleton _
  have hprod_val : ∀ a b : Bool,
      prodContour πᵢ (fun i ↦ if i = 0 then a else b) = min (πᵢ 0 a) (πᵢ 1 b) := fun a b ↦ by
    rw [prodContour_apply]
    exact le_antisymm (le_min (ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact (hπ i _).1⟩ 0)
        (ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact (hπ i _).1⟩ 1))
      (le_ciInf fun i ↦ by fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _])
  have hP_tt_one : ∀ S : Set (Fin 2 → Bool), tt ∈ S → possibilityMeasure (prodContour πᵢ) S = 1 :=
    fun S hS ↦ le_antisymm (possibilityMeasure_le_one (fun γ ↦ (prodContour_mem_Icc hπ γ).2) S)
      ((by rw [show tt = fun i ↦ if i = 0 then true else true from funext fun i ↦ by
          split_ifs <;> rfl, hprod_val]; norm_num [πᵢ] : prodContour πᵢ tt = 1) ▸
        le_possibilityMeasure_of_mem
          (bddAbove_image_of_le_one (fun γ ↦ (prodContour_mem_Icc hπ γ).2) S) hS)
  have htt_A : tt ∉ A := fun h ↦ absurd (congrFun h 1) (by decide)
  have htt_B : tt ∉ B := fun h ↦ absurd (congrFun h 0) (by decide)
  have hPA : possibilityMeasure (prodContour πᵢ) A = 2 / 3 := by
    rw [show A = {xA} from rfl, possibilityMeasure_singleton, hprod_val]; norm_num [πᵢ]
  have hPB : possibilityMeasure (prodContour πᵢ) B = 1 / 2 := by
    rw [show B = {xB} from rfl, possibilityMeasure_singleton, hprod_val]; norm_num [πᵢ]
  have hcr : ∀ i : Fin 2, credibilityMeasure (πᵢ i) {false} = πᵢ i false / 2 := fun i ↦ by
    have hc : ({false} : Set Bool)ᶜ = {true} := by ext b; cases b <;> simp
    rw [credibilityMeasure_apply, necessityMeasure_apply, hc, possibilityMeasure_singleton,
      possibilityMeasure_singleton, show πᵢ i true = 1 by fin_cases i <;> norm_num [πᵢ] ]; ring
  have hprod_ne :
      credibilityMeasure (prodContour πᵢ) (Set.univ.pi (fun _ ↦ ({false} : Set Bool))) ≠
        credibilityMeasure (πᵢ 0) {false} * credibilityMeasure (πᵢ 1) {false} := by
    rw [credibilityMeasure_iPi hπ hsup]
    have hinf : (⨅ i : Fin 2, credibilityMeasure (πᵢ i) {false}) = 1 / 4 := by
      refine le_antisymm
        ((ciInf_le ⟨0, (by rintro _ ⟨i, rfl⟩; exact credibilityMeasure_nonneg (hπ i) _)⟩ 0).trans_eq
          (by rw [hcr 0]; norm_num [πᵢ]))
        (le_ciInf fun i ↦ by fin_cases i <;> rw [hcr] <;> norm_num [πᵢ])
    rw [hinf, hcr 0, hcr 1]; norm_num [πᵢ]
  refine ⟨πᵢ, A, B, hπ, hsup, isUncertainMeasure_credibilityMeasure_prodContour hπ hsup,
    isUncertainProd_credibilityMeasure hπ hsup, hsing xA, hsing xB,
    disjoint_singleton.mpr (fun h ↦ absurd (congrFun h 0) (by decide)), ?_, hprod_ne⟩
  rw [credibilityMeasure_apply, credibilityMeasure_apply, credibilityMeasure_apply,
    necessityMeasure_apply, necessityMeasure_apply, necessityMeasure_apply,
    possibilityMeasure_union (prodContour_mem_Icc hπ) A B, hPA, hPB, hP_tt_one Aᶜ htt_A,
    hP_tt_one Bᶜ htt_B, hP_tt_one (A ∪ B)ᶜ (fun h ↦ h.elim htt_A htt_B)]
  norm_num

/-- **Standard normal uncertain variable witness**: on `ℝ` there exists an `IsUncertainMeasure`
`M` whose identity variable `id` has uncertainty distribution `stdNormalUncertainDist`, whose
composition `stdNormalUncertainDist ∘ id` has distribution `linearUncertainDist 0 1`, and whose
inverse recovers `stdNormalInvDist` on `(0, 1)`. -/
private theorem exists_stdNormalUncertainDist_witness :
    ∃ M : Set ℝ → ℝ,
      IsUncertainMeasure M ∧
      uncertainDist M id = stdNormalUncertainDist ∧
      uncertainDist M stdNormalUncertainDist = linearUncertainDist 0 1 ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, invUncertainDist (uncertainDist M id) α = stdNormalInvDist α) := by
  let M : Set ℝ → ℝ :=
    credibilityMeasure (fun x ↦ 2 * min (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x))
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have hM : IsUncertainMeasure M := isUncertainMeasure_credibilityMeasure_regular hreg
  have hdist : ∀ x, uncertainDist M id x = stdNormalUncertainDist x :=
    uncertainDist_credibilityMeasure_regular hreg
  have hdist_eq : uncertainDist M id = stdNormalUncertainDist := funext hdist
  have hcomp : uncertainDist M stdNormalUncertainDist = linearUncertainDist 0 1 := by
    simpa [Function.comp_id] using regular_comp_isLinearUncertainDist hM measurable_id hreg hdist
  refine ⟨M, hM, hdist_eq, hcomp, fun α hα ↦ ?_⟩
  rw [hdist_eq]; exact invUncertainDist_stdNormalUncertainDist_eq hα

end Witnesses

end PaperLib.ProbabilityTheory
