module

public import PaperLib.RingTheory.Groebner.PommaretBasis.Involutive
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.CohenMacaulay.Basic

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Depth and Cohen–Macaulay Criterion for Pommaret Bases

This module proves that the depth of `K[Fin n] ⧸ I` localized at its homogeneous maximal ideal
equals the minimum Pommaret class occurring in a homogeneous Pommaret basis `H` of `I` (or `n`
when `H = ∅`), derives the Cohen–Macaulay criterion for quasi-stable monomial ideals, and
provides concrete positive and negative examples over `MvPolynomial (Fin 2) ℚ`.

## Main declarations

- Homogeneous maximal ideal: `MvPolynomial.homogeneousMaximalIdealQuotient`,
  `MvPolynomial.isMaximal_homogeneousMaximalIdeal_of_le`,
  `MvPolynomial.isMaximal_homogeneousMaximalIdeal_of_monomial`,
  `MonomialOrder.isMaximal_homogeneousMaximalIdeal_of_isPommaretBasis`.
- Monomial Pommaret basis depth & Cohen–Macaulay criterion:
  `MvPolynomial.isRegular_X_prefix_of_isMonomialPommaretBasis`,
  `MvPolynomial.isAssociatedPrime_maximalIdeal_quotient_of_isMonomialPommaretBasis`,
  `MvPolynomial.depth_localization_of_isMonomialPommaretBasis`,
  `MvPolynomial.isCohenMacaulay_localization_iff_of_isMonomialPommaretBasis`.
- General homogeneous Pommaret basis depth:
  `MonomialOrder.IsPommaretBasis.depth_localization`.
- Concrete examples over `MvPolynomial (Fin 2) ℚ`:
  `MvPolynomial.not_isQuasiStable_span_X_zero_mul_X_one`,
  `MvPolynomial.not_exists_isMonomialPommaretBasis_span_X_zero_mul_X_one`,
  `MvPolynomial.isStronglyStable_witness`, `MvPolynomial.isQuasiStable_witness`,
  `MvPolynomial.isMonomialPommaretBasis_witness`, `MonomialOrder.isPommaretBasis_witness`.
-/

open MvPolynomial
open scoped MonomialOrder Pointwise

public section

/-! ### 1. Homogeneous maximal ideal and depth for quasi-stable monomial ideals -/

namespace MvPolynomial

section DepthAndCM

variable {n : ℕ} {K : Type*} [Field K]

/-- The homogeneous maximal ideal `⟨X 0, ..., X (n - 1)⟩` of `MvPolynomial (Fin n) K`, pushed
forward to the quotient `MvPolynomial (Fin n) K ⧸ I`. -/
noncomputable def homogeneousMaximalIdealQuotient (I : Ideal (MvPolynomial (Fin n) K)) :
    Ideal (MvPolynomial (Fin n) K ⧸ I) :=
  (Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K))).map (Ideal.Quotient.mk I)

lemma homogeneousMaximalIdealQuotient_def (I : Ideal (MvPolynomial (Fin n) K)) :
    homogeneousMaximalIdealQuotient I =
      (Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K))).map (Ideal.Quotient.mk I) := by
  rw [homogeneousMaximalIdealQuotient]

private lemma ker_constantCoeff_eq_span_X :
    RingHom.ker (constantCoeff (σ := Fin n) (R := K)) =
      Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)) := by
  ext f; rw [RingHom.mem_ker, ← Set.image_univ (f := X), mem_ideal_span_X_image]
  refine ⟨fun h0 α hα ↦ ?_, fun h ↦ by_contra fun hne0 ↦ ?_⟩
  · have hα0 : α ≠ 0 :=
      fun h ↦ (mem_support_iff.mp hα) (by simpa [h, ← constantCoeff_eq] using h0)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
    exact ⟨i, Set.mem_univ i, Finsupp.mem_support_iff.mp hi⟩
  · obtain ⟨i, _, hi⟩ := h 0 (mem_support_iff.mpr (by rwa [← constantCoeff_eq]))
    simp at hi

/-- Whenever `I ≤ ⟨X 0, ..., X (n - 1)⟩`, `homogeneousMaximalIdealQuotient I` is a maximal ideal
of `MvPolynomial (Fin n) K ⧸ I`. -/
lemma isMaximal_homogeneousMaximalIdeal_of_le {I : Ideal (MvPolynomial (Fin n) K)}
    (hI_le : I ≤ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K))) :
    (homogeneousMaximalIdealQuotient I).IsMaximal := by
  have hker := ker_constantCoeff_eq_span_X (n := n) (K := K)
  have hconst_zero : ∀ a ∈ I, constantCoeff a = 0 := fun a ha ↦
    RingHom.mem_ker.mp (hker.symm ▸ hI_le ha)
  let φ : MvPolynomial (Fin n) K ⧸ I →+* K :=
    Ideal.Quotient.lift I (constantCoeff (σ := Fin n) (R := K)) hconst_zero
  have hφ_ker : RingHom.ker φ = homogeneousMaximalIdealQuotient I := by
    ext q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, homogeneousMaximalIdealQuotient,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, ← hker]
    refine ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨g, hg, hgf⟩ ↦ ?_⟩
    have h0 : constantCoeff (g - f) = 0 := hconst_zero _ (Ideal.Quotient.eq.mp hgf)
    rw [map_sub, sub_eq_zero] at h0; rw [← h0]; exact hg
  rw [← hφ_ker]
  exact RingHom.ker_isMaximal_of_surjective φ fun c ↦
    ⟨Ideal.Quotient.mk I (C c), constantCoeff_C (Fin n) c⟩

/-- Membership characterization for `homogeneousMaximalIdealQuotient I` when `I ≤ ⟨X 0, ...⟩`:
`Ideal.Quotient.mk I f ∈ homogeneousMaximalIdealQuotient I ↔ constantCoeff f = 0`. -/
lemma mem_homogeneousMaximalIdealQuotient_iff_constantCoeff {I : Ideal (MvPolynomial (Fin n) K)}
    (hI_le : I ≤ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)))
    (f : MvPolynomial (Fin n) K) :
    Ideal.Quotient.mk I f ∈ homogeneousMaximalIdealQuotient I ↔ constantCoeff f = 0 := by
  have hker := ker_constantCoeff_eq_span_X (n := n) (K := K)
  rw [homogeneousMaximalIdealQuotient,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, ← hker]
  refine ⟨fun ⟨g, hg, hgf⟩ ↦ ?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
  have h0 : constantCoeff (g - f) = 0 :=
    RingHom.mem_ker.mp (hker.symm ▸ hI_le (Ideal.Quotient.eq.mp hgf))
  rw [map_sub, sub_eq_zero] at h0; rw [← h0]; exact hg

/-- For a proper monomial ideal `I ≠ ⊤`, `homogeneousMaximalIdealQuotient I` is maximal. -/
lemma isMaximal_homogeneousMaximalIdeal_of_monomial {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    (homogeneousMaximalIdealQuotient I).IsMaximal := by
  refine isMaximal_homogeneousMaximalIdeal_of_le fun f hf ↦ ?_
  rw [← Set.image_univ (f := X), mem_ideal_span_X_image]
  intro α hα
  have hα0 : α ≠ 0 :=
    fun h0 ↦ zero_notMem_monomialUpperSet_of_ne_top hne (h0 ▸ hI.mem_iff.mp hf α hα)
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
  exact ⟨i, Set.mem_univ i, Finsupp.mem_support_iff.mp hi⟩

private lemma isMonomialIdeal_span_X_image (S : Set (Fin n)) :
    IsMonomialIdeal (Ideal.span ((fun j : Fin n ↦ (X j : MvPolynomial (Fin n) K)) '' S)) := by
  have heq : Ideal.span ((fun j : Fin n ↦ (X j : MvPolynomial (Fin n) K)) '' S) =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
        ((fun j : Fin n ↦ Finsupp.single j 1) '' S)) := by
    rw [Set.image_image]; rfl
  rw [heq]; exact isMonomialIdeal_span_monomial_image _

/-- **Regular sequence of initial variables.** If `I ≠ ⊤` is a monomial ideal of `K[Fin n]` with
monomial Pommaret basis `H` such that `d ≤ minClass α` for every `α ∈ H`, then
`[X 0, ..., X (d - 1)]` (pushed to `K[Fin n] ⧸ I`) is a regular sequence on `K[Fin n] ⧸ I`. -/
theorem isRegular_X_prefix_of_isMonomialPommaretBasis
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {d : ℕ} (hdn : d ≤ n)
    (hd : ∀ α ∈ H, ∀ (hα : α ≠ 0), d ≤ (Finsupp.minClass α hα).val) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K ⧸ I)
      (List.ofFn fun i : Fin d ↦
        Ideal.Quotient.mk I (X ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩)) := by
  classical
  have h0not := zero_notMem_monomialUpperSet_of_ne_top hne
  have hgen_zero : ∀ α ∈ H, ∀ i : Fin n, i.val < d → α i = 0 := fun α hαH i hi ↦
    Finsupp.apply_eq_zero_of_lt_minClass (fun h0 ↦ h0not (h0 ▸ hH.1 α hαH))
      (Fin.lt_def.mpr (lt_of_lt_of_le hi (hd α hαH _)))
  let xs : Fin d → MvPolynomial (Fin n) K ⧸ I :=
    fun i ↦ Ideal.Quotient.mk I (X ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩)
  have hstep : ∀ k (hk : k ≤ d),
      let Jk : Ideal (MvPolynomial (Fin n) K) :=
        I ⊔ Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | j.val < k})
      (∀ (j : Fin n) (hj : j.val = k), k < d →
        ∀ f : MvPolynomial (Fin n) K, X j * f ∈ Jk → f ∈ Jk) ∧ Jk ≠ ⊤ := fun k hk ↦ by
    let Jk : Ideal (MvPolynomial (Fin n) K) :=
      I ⊔ Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | j.val < k})
    have hspan_mon := isMonomialIdeal_span_X_image (K := K) {j : Fin n | j.val < k}
    have hJk_mon : IsMonomialIdeal Jk := hI.sup hspan_mon
    have hJk_mem : ∀ γ : Fin n →₀ ℕ,
        monomial γ (1 : K) ∈ Jk ↔
          (∃ α ∈ H, α ≤ γ) ∨ ∃ i : Fin n, i.val < k ∧ 0 < γ i := fun γ ↦ by
      rw [hI.monomial_mem_sup_iff hspan_mon, mem_ideal_span_X_image]
      have hsupp : (monomial γ (1 : K)).support = {γ} := by
        ext β; simp [mem_support_iff, coeff_monomial, eq_comm]
      rw [hsupp]
      simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq, Nat.pos_iff_ne_zero]
      exact or_congr_left ⟨fun hγ ↦ let ⟨α, ⟨hαH, hαd⟩, _⟩ := hH.2 γ hγ; ⟨α, hαH, hαd.le⟩,
        fun ⟨α, hαH, hαγ⟩ ↦ (monomialUpperSet I).upper hαγ (hH.1 α hαH)⟩
    refine ⟨fun j hj hkd f hXf ↦ hJk_mon.mem_iff.mpr fun γ hγ ↦ ?_, fun htop ↦ ?_⟩
    · have hsupp : γ + Finsupp.single j 1 ∈ (X j * f).support := by
        rw [mem_support_iff, X, add_comm, coeff_monomial_mul, one_mul]
        exact mem_support_iff.mp hγ
      rcases (hJk_mem _).mp (hJk_mon.mem_iff.mp hXf _ hsupp) with
          ⟨α, hαH, hαγ⟩ | ⟨i, hik, hi_pos⟩
      · refine (hJk_mem γ).mpr (Or.inl ⟨α, hαH, fun l ↦ ?_⟩)
        have hl := hαγ l; rw [Finsupp.add_apply] at hl
        by_cases hlj : l = j
        · subst hlj; rw [hgen_zero α hαH l (by omega)]; exact Nat.zero_le _
        · rw [Finsupp.single_eq_of_ne hlj, add_zero] at hl; exact hl
      · refine (hJk_mem γ).mpr (Or.inr ⟨i, hik, ?_⟩)
        have hne_ij : i ≠ j := fun h ↦ by subst h; omega
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne_ij, add_zero] at hi_pos
    · have h0in : monomial (0 : Fin n →₀ ℕ) (1 : K) ∈ Jk := by
        dsimp only [Jk]; rw [htop]; exact Submodule.mem_top
      rcases (hJk_mem 0).mp h0in with ⟨α, hαH, hα0⟩ | ⟨_, _, hpos⟩
      · exact h0not ((le_antisymm hα0 bot_le) ▸ hH.1 α hαH)
      · simp at hpos
  have htake_eq : ∀ k ≤ d,
      Ideal.ofList ((List.ofFn xs).take k) =
        (Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | j.val < k})).map
          (Ideal.Quotient.mk I) := fun k hk ↦ by
    rw [Ideal.ofList, Ideal.map_span]; congr 1; ext z
    simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn,
      Set.mem_image]
    exact ⟨by rintro ⟨i, hi, rfl⟩
              have hi1 : i < k := lt_of_lt_of_le hi (Nat.min_le_left k d)
              exact ⟨_, ⟨⟨i, by omega⟩, hi1, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨j, hjk, rfl⟩, rfl⟩
         exact ⟨j.val, Nat.lt_min.mpr ⟨hjk, lt_of_lt_of_le hjk hk⟩, rfl⟩⟩
  have hmem_map : ∀ (k : ℕ) (hk : k ≤ d) (y : MvPolynomial (Fin n) K),
      Ideal.Quotient.mk I y ∈ Ideal.ofList ((List.ofFn xs).take k) •
        (⊤ : Submodule (MvPolynomial (Fin n) K ⧸ I) (MvPolynomial (Fin n) K ⧸ I)) ↔
      y ∈ I ⊔ Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | j.val < k}) := fun k hk y ↦ by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, htake_eq k hk]
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨w, hw, hwy⟩
      rw [← sub_add_cancel y w]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.Quotient.eq.mp hwy.symm))
        (Submodule.mem_sup_right hw)
    · intro hy
      obtain ⟨a, haI, b, hb, hab⟩ := Submodule.mem_sup.mp hy
      exact ⟨b, hb, by rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr haI, zero_add]⟩
  refine ⟨?_, fun htop ↦ ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_iff]
    intro k hk; rw [List.length_ofFn] at hk
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro q hq; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [List.getElem_ofFn] at hq
    change Ideal.Quotient.mk I (X ⟨k, lt_of_lt_of_le hk hdn⟩) * Ideal.Quotient.mk I f ∈ _ at hq
    rw [← map_mul, hmem_map k hk.le] at hq
    rw [hmem_map k hk.le]; exact (hstep k hk.le).1 ⟨k, lt_of_lt_of_le hk hdn⟩ rfl hk f hq
  · have h1 : Ideal.Quotient.mk I (1 : MvPolynomial (Fin n) K) ∈
        Ideal.ofList (List.ofFn xs) •
          (⊤ : Submodule (MvPolynomial (Fin n) K ⧸ I) (MvPolynomial (Fin n) K ⧸ I)) :=
      htop ▸ Submodule.mem_top
    rw [show List.ofFn xs = (List.ofFn xs).take d by simp, hmem_map d le_rfl] at h1
    exact (hstep d le_rfl).2 ((Ideal.eq_top_iff_one _).mpr h1)

/-- **Associated maximal ideal after modding out initial variables.** Let `I ≠ ⊤` be a monomial
ideal of `K[Fin n]` with monomial Pommaret basis `H`, and let `d : Fin n` be any class occurring
in `H`. Then the homogeneous maximal ideal `𝔪 = ⟨X 0, ..., X (n - 1)⟩` is an associated prime of
`K[Fin n] ⧸ (I + ⟨X 0, ..., X (d - 1)⟩)`, and `X d` is a zero-divisor there. -/
theorem isAssociatedPrime_maximalIdeal_quotient_of_isMonomialPommaretBasis
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {d : Fin n} (hd_ex : ∃ α ∈ H, ∃ (hα : α ≠ 0), Finsupp.minClass α hα = d) :
    let J := I ⊔ Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | j < d})
    IsAssociatedPrime (homogeneousMaximalIdealQuotient J) (MvPolynomial (Fin n) K ⧸ J) ∧
      ¬ IsSMulRegular (MvPolynomial (Fin n) K ⧸ J) (Ideal.Quotient.mk J (X d)) := by
  classical
  intro J
  have h0not := zero_notMem_monomialUpperSet_of_ne_top hne
  have hqs := (isQuasiStable_iff_exists_isMonomialPommaretBasis hI).mpr ⟨H, hH⟩
  have hspan_mon := isMonomialIdeal_span_X_image (K := K) {j : Fin n | j < d}
  have hJ_mon : IsMonomialIdeal J := hI.sup hspan_mon
  have hJ_mem : ∀ γ : Fin n →₀ ℕ,
      monomial γ (1 : K) ∈ J ↔ γ ∈ monomialUpperSet I ∨ ∃ i : Fin n, i < d ∧ 0 < γ i := fun γ ↦ by
    rw [hI.monomial_mem_sup_iff hspan_mon, mem_ideal_span_X_image]
    have hsupp : (monomial γ (1 : K)).support = {γ} := by
      ext β; simp [mem_support_iff, coeff_monomial, eq_comm]
    rw [hsupp]; simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq, Nat.pos_iff_ne_zero,
      mem_monomialUpperSet_iff]
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
    have h0in : monomial (0 : Fin n →₀ ℕ) (1 : K) ∈ J := by rw [htop]; exact Submodule.mem_top
    rcases (hJ_mem 0).mp h0in with h | ⟨_, _, hpos⟩
    · exact h0not h
    · simp at hpos
  obtain ⟨α₀, hα₀H, hα₀0, hα₀d⟩ := hd_ex
  set β₀ := α₀ - Finsupp.single d 1
  have hβ₀_notI : β₀ ∉ monomialUpperSet I := by
    simpa [β₀, hα₀d] using ((hH.mem_iff_sub_notMem hne).mp hα₀H).2.2
  have hβ₀_notJ : β₀ ∉ monomialUpperSet J := fun h ↦ by
    rcases (hJ_mem β₀).mp h with h1 | ⟨i, hid, hipos⟩
    · exact hβ₀_notI h1
    · have : β₀ i = 0 := by
        rw [Finsupp.tsub_apply, Finsupp.apply_eq_zero_of_lt_minClass hα₀0 (hα₀d.symm ▸ hid)]; simp
      omega
  have hpow_j : ∀ j : Fin n, d ≤ j → ∃ s : ℕ, β₀ + Finsupp.single j s ∈ monomialUpperSet I := by
    intro j hj; rcases eq_or_lt_of_le hj with rfl | hlt
    · refine ⟨1, ?_⟩
      have hle : Finsupp.single d 1 ≤ α₀ :=
        Finsupp.single_le_iff.mpr (hα₀d ▸ Finsupp.apply_minClass_pos α₀ hα₀0)
      rw [tsub_add_cancel_of_le hle]; exact hH.1 α₀ hα₀H
    · obtain ⟨s, hs⟩ := hqs.2 α₀ hα₀0 (hH.1 α₀ hα₀H) j (hα₀d.symm ▸ hlt)
      exact ⟨s, by simpa [β₀, hα₀d] using hs⟩
  choose sj hsj using fun j : {j : Fin n // d ≤ j} ↦ hpow_j j.1 j.2
  let B : ℕ := Finset.univ.sup fun j : {j : Fin n // d ≤ j} ↦ β₀ j.1 + sj j
  have hS_bdd : ∀ γ : Fin n →₀ ℕ, β₀ ≤ γ → γ ∉ monomialUpperSet J → ∀ i : Fin n, γ i ≤ B := by
    intro γ hβγ hγnot i
    by_cases hid : i < d
    · have hi0 : γ i = 0 := by_contra fun hne0 ↦
        hγnot ((hJ_mem γ).mpr (Or.inr ⟨i, hid, Nat.pos_of_ne_zero hne0⟩))
      rw [hi0]; exact Nat.zero_le _
    · have hdi : d ≤ i := le_of_not_gt hid
      by_contra hgt
      have hle_b : β₀ i + sj ⟨i, hdi⟩ ≤ B :=
        Finset.le_sup (f := fun j : {j : Fin n // d ≤ j} ↦ β₀ j.1 + sj j)
          (Finset.mem_univ ⟨i, hdi⟩)
      have hle_γ : β₀ + Finsupp.single i (sj ⟨i, hdi⟩) ≤ γ := fun k ↦ by
        rw [Finsupp.add_apply]; by_cases hki : k = i
        · subst hki; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hki, add_zero]; exact hβγ k
      exact hγnot ((hJ_mem γ).mpr (Or.inl ((monomialUpperSet I).upper hle_γ (hsj ⟨i, hdi⟩))))
  let Sset : Set (Fin n →₀ ℕ) := {γ | β₀ ≤ γ ∧ γ ∉ monomialUpperSet J}
  have hS_fin : Sset.Finite := (Set.finite_univ.image fun f : Fin n → Fin (B + 1) ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (f i).val).subset fun γ ⟨h1, h2⟩ ↦
      ⟨fun i ↦ ⟨γ i, Nat.lt_succ_of_le (hS_bdd γ h1 h2 i)⟩, Set.mem_univ _, by ext i; simp⟩
  obtain ⟨w, hwS, hwmax⟩ := Finset.exists_max_image hS_fin.toFinset Finsupp.degree
    ⟨β₀, hS_fin.mem_toFinset.mpr ⟨le_rfl, hβ₀_notJ⟩⟩
  obtain ⟨hβw, hw_notJ⟩ := hS_fin.mem_toFinset.mp hwS
  have hw_kill : ∀ j : Fin n, w + Finsupp.single j 1 ∈ monomialUpperSet J := fun j ↦
    by_contra fun hnot ↦ by
      have hle := hwmax _ (hS_fin.mem_toFinset.mpr ⟨hβw.trans le_self_add, hnot⟩)
      rw [map_add, Finsupp.degree_single] at hle; omega
  set x : MvPolynomial (Fin n) K ⧸ J := Ideal.Quotient.mk J (monomial w (1 : K))
  have hx0 : x ≠ 0 := fun h0 ↦ hw_notJ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hmax := isMaximal_homogeneousMaximalIdeal_of_monomial hJ_mon hJ_ne_top
  have hann_eq : homogeneousMaximalIdealQuotient J =
      (⊥ : Submodule (MvPolynomial (Fin n) K ⧸ J) (MvPolynomial (Fin n) K ⧸ J)).colon {x} := by
    have hle : homogeneousMaximalIdealQuotient J ≤
        (⊥ : Submodule (MvPolynomial (Fin n) K ⧸ J) (MvPolynomial (Fin n) K ⧸ J)).colon {x} := by
      rw [homogeneousMaximalIdealQuotient, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul,
        ← map_mul, Ideal.Quotient.eq_zero_iff_mem, X, monomial_mul_monomial, one_mul, add_comm]
      exact hw_kill j
    refine hmax.eq_of_le (fun htop ↦ hx0 ?_) hle
    have h1 : (1 : MvPolynomial (Fin n) K ⧸ J) ∈
        (⊥ : Submodule (MvPolynomial (Fin n) K ⧸ J) (MvPolynomial (Fin n) K ⧸ J)).colon {x} :=
      htop ▸ Submodule.mem_top
    rwa [Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul] at h1
  refine ⟨isAssociatedPrime_iff.mpr ⟨hmax.isPrime, x, hann_eq⟩, fun hreg ↦ hx0 <| hreg <| by
    have hkill : Ideal.Quotient.mk J (X d) * x = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, X, monomial_mul_monomial, one_mul, add_comm]
      exact hw_kill d
    simpa [smul_eq_mul] using hkill⟩

private lemma depth_quot_ofList_eq_zero_of_mem_associatedPrimes
    {R : Type*} [CommRing R] [IsNoetherianRing R] {𝔪 : Ideal R} [𝔪.IsPrime]
    {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [IsLocalization.AtPrime S 𝔪]
    (xs : List R)
    (hassoc : 𝔪 ∈ associatedPrimes R (R ⧸ Ideal.ofList xs • (⊤ : Submodule R R))) :
    IsLocalRing.depth (R := S) (ModuleCat.of S
      (S ⧸ Ideal.ofList (xs.map (algebraMap R S)) • (⊤ : Submodule S S))) = 0 := by
  let xs_loc : List S := xs.map (algebraMap R S)
  have hmap_xs : Ideal.ofList xs_loc = (Ideal.ofList xs).map (algebraMap R S) := by
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext z; simp [xs_loc]
  let Qloc := S ⧸ (Ideal.ofList xs_loc • (⊤ : Submodule S S))
  obtain ⟨_, x, hx⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hassoc)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let y : Qloc := Submodule.Quotient.mk (algebraMap R S a)
  have hy_ne : y ≠ 0 := by
    intro h0
    have ha_mem : algebraMap R S a ∈ (Ideal.ofList xs).map (algebraMap R S) := by
      rwa [Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top, hmap_xs] at h0
    obtain ⟨⟨⟨c, hc⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff 𝔪.primeCompl S).mp ha_mem
    dsimp only at hs
    rw [← map_mul] at hs
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists 𝔪.primeCompl S).mp hs
    have hts_mem : (t * s : R) ∈ 𝔪 := by
      refine (SetLike.ext_iff.mp hx (t * s : R)).mpr ?_
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top]
      rw [show (t * s : R) • a = (t : R) * c by
        simp only [smul_eq_mul]; linear_combination ht]
      exact Ideal.mul_mem_left _ _ hc
    exact (t * s).2 hts_mem
  have hle : IsLocalRing.maximalIdeal S ≤ (⊥ : Submodule S Qloc).colon {y} := by
    intro r hr
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl r
    have hb_mem : b ∈ 𝔪 := by
      refine (IsLocalization.AtPrime.to_map_mem_maximal_iff S 𝔪 b).mp ?_
      have hmul : algebraMap R S b = algebraMap R S s * IsLocalization.mk' S b s := by
        rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      rw [hmul]; exact Ideal.mul_mem_left _ _ hr
    have hba : b * a ∈ Ideal.ofList xs := by
      have h1 := (SetLike.ext_iff.mp hx b).mp hb_mem
      rwa [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top, smul_eq_mul] at h1
    have hba_loc : algebraMap R S b * algebraMap R S a ∈ Ideal.ofList xs_loc := by
      rw [hmap_xs, ← map_mul]; exact Ideal.mem_map_of_mem _ hba
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul,
      Ideal.mul_top, smul_eq_mul]
    have hu : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
    have hmul : IsLocalization.mk' S b s * algebraMap R S a =
        (hu.unit⁻¹ : Sˣ) * (algebraMap R S b * algebraMap R S a) := by
      apply hu.mul_left_cancel
      rw [← mul_assoc, ← mul_assoc, hu.mul_val_inv, one_mul,
        IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
    rw [hmul]; exact Ideal.mul_mem_left _ _ hba_loc
  have hann : IsLocalRing.maximalIdeal S = (⊥ : Submodule S Qloc).colon {y} := by
    refine (IsLocalRing.maximalIdeal.isMaximal S).eq_of_le (fun htop ↦ hy_ne ?_) hle
    have h1 : (1 : S) ∈ (⊥ : Submodule S Qloc).colon {y} := by rw [htop]; trivial
    rwa [Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul] at h1
  refine IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mpr ?_
  exact AssociatedPrimes.mem_iff.mpr
    (isAssociatedPrime_iff.mpr ⟨(IsLocalRing.maximalIdeal.isMaximal S).isPrime, y, hann⟩)

/-- **Depth of a quasi-stable monomial ideal at the homogeneous maximal ideal.** Let `I ≠ ⊤` be a
monomial ideal of `K[Fin n]` with monomial Pommaret basis `H`, and let `d : Fin n` be the minimum
`minClass` occurring in `H`. Then the localization of `K[Fin n] ⧸ I` at its homogeneous maximal
ideal `𝔪` has depth `d.val`. -/
theorem depth_localization_of_isMonomialPommaretBasis
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {d : Fin n} (hd_min : ∀ α ∈ H, ∀ (hα : α ≠ 0), d ≤ Finsupp.minClass α hα)
    (hd_ex : ∃ α ∈ H, ∃ (hα : α ≠ 0), Finsupp.minClass α hα = d) :
    let 𝔪 := homogeneousMaximalIdealQuotient I
    have : 𝔪.IsPrime := (isMaximal_homogeneousMaximalIdeal_of_monomial hI hne).isPrime
    IsLocalRing.depth (R := Localization.AtPrime 𝔪)
      (ModuleCat.of (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪)) = (d.val : ℕ∞) := by
  classical
  dsimp only
  set R := MvPolynomial (Fin n) K ⧸ I
  set 𝔪 := homogeneousMaximalIdealQuotient I
  have hmax : 𝔪.IsMaximal := isMaximal_homogeneousMaximalIdeal_of_monomial hI hne
  have hprime : 𝔪.IsPrime := hmax.isPrime
  let R𝔪 := Localization.AtPrime 𝔪
  let xs : List R := List.ofFn fun i : Fin d.val ↦
    Ideal.Quotient.mk I (X ⟨i.val, lt_trans i.isLt d.isLt⟩)
  have hreg_R : RingTheory.Sequence.IsRegular R xs :=
    isRegular_X_prefix_of_isMonomialPommaretBasis hI hne hH d.isLt.le
      (fun α hαH hα ↦ Fin.le_def.mp (hd_min α hαH hα))
  let xs_loc : List R𝔪 := xs.map (algebraMap R R𝔪)
  have hreg_loc : RingTheory.Sequence.IsRegular R𝔪 xs_loc :=
    hreg_R.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem R𝔪 𝔪 fun r hr ↦ by
      rw [List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
  have hdepth_add := IsLocalRing.depth_add_length_eq_depth_of_isRegular
    (R := R𝔪) (M := R𝔪) xs_loc hreg_loc
  rw [List.length_map, List.length_ofFn] at hdepth_add
  set J := I ⊔ Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | j < d})
  have hassoc_J := (isAssociatedPrime_maximalIdeal_quotient_of_isMonomialPommaretBasis
    hI hne hH hd_ex).1
  have hofList_xs : Ideal.ofList xs =
      (Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | j < d})).map (Ideal.Quotient.mk I) := by
    rw [Ideal.ofList, Ideal.map_span]; congr 1; ext z
    simp only [xs, Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_image]
    exact ⟨by rintro ⟨i, rfl⟩; exact ⟨_, ⟨⟨i.val, lt_trans i.isLt d.isLt⟩, i.isLt, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨j, hjd, rfl⟩, rfl⟩; exact ⟨⟨j.val, hjd⟩, rfl⟩⟩
  let φ : R →+* MvPolynomial (Fin n) K ⧸ J := Ideal.Quotient.factor (le_sup_left : I ≤ J)
  have hφ_ker : RingHom.ker φ = Ideal.ofList xs := by
    rw [hofList_xs]; ext q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro hfJ
      obtain ⟨a, haI, b, hb, hab⟩ := Submodule.mem_sup.mp hfJ
      exact ⟨b, hb, by rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr haI, zero_add]⟩
    · rintro ⟨b, hb, hbf⟩
      rw [← sub_add_cancel f b]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.Quotient.eq.mp hbf.symm))
        (Submodule.mem_sup_right hb)
  let e_ring : R ⧸ Ideal.ofList xs ≃+* MvPolynomial (Fin n) K ⧸ J :=
    (Ideal.quotEquivOfEq hφ_ker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective le_sup_left))
  have hassoc_R : 𝔪 ∈ associatedPrimes R (R ⧸ Ideal.ofList xs • (⊤ : Submodule R R)) := by
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    obtain ⟨_, xJ, hxJ⟩ := isAssociatedPrime_iff.mp hassoc_J
    obtain ⟨y, hy⟩ := e_ring.surjective xJ
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨hprime, Submodule.Quotient.mk z, ?_⟩
    ext r; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top]
    have h1 : Ideal.Quotient.mk I f ∈ 𝔪 ↔
        Ideal.Quotient.mk J f ∈ homogeneousMaximalIdealQuotient J := by
      simp only [𝔪, homogeneousMaximalIdealQuotient,
        Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      refine ⟨fun ⟨g, hg, hgf⟩ ↦
          ⟨g, hg, Ideal.Quotient.eq.mpr (Submodule.mem_sup_left (Ideal.Quotient.eq.mp hgf))⟩,
        fun ⟨g, hg, hgf⟩ ↦ ?_⟩
      obtain ⟨a, haI, b, hb, hab⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq.mp hgf)
      have hb_max : b ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)) :=
        Ideal.span_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩) hb
      refine ⟨g - b, Ideal.sub_mem _ hg hb_max, Ideal.Quotient.eq.mpr ?_⟩
      rw [show g - b - f = a by linear_combination -hab]; exact haI
    rw [h1, hxJ, Submodule.mem_colon_singleton, Submodule.mem_bot, ← hy]
    have hefz : e_ring (Ideal.Quotient.mk (Ideal.ofList xs) (Ideal.Quotient.mk I f * z)) =
        Ideal.Quotient.mk J f * e_ring (Ideal.Quotient.mk (Ideal.ofList xs) z) := by
      rw [map_mul, map_mul]; rfl
    rw [smul_eq_mul, ← hefz, map_eq_zero_iff e_ring e_ring.injective,
      Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]
  rw [← hdepth_add,
    depth_quot_ofList_eq_zero_of_mem_associatedPrimes (S := R𝔪) xs hassoc_R, zero_add]

/-- **Cohen–Macaulay criterion for quasi-stable monomial ideals at the homogeneous maximal ideal.**
Let `I ≠ ⊤` be a monomial ideal of `K[Fin n]` with monomial Pommaret basis `H`, minimum class
`d : Fin n` in `H`, and Krull dimension `D ≤ n`. Then the localization of `K[Fin n] ⧸ I` at the
homogeneous maximal ideal `𝔪` is Cohen–Macaulay if and only if `d.val = D`. -/
theorem isCohenMacaulay_localization_iff_of_isMonomialPommaretBasis
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {d : Fin n} (hd_min : ∀ α ∈ H, ∀ (hα : α ≠ 0), d ≤ Finsupp.minClass α hα)
    (hd_ex : ∃ α ∈ H, ∃ (hα : α ≠ 0), Finsupp.minClass α hα = d)
    {D : ℕ} (hDn : D ≤ n)
    (hge : ∀ j : Fin n, D ≤ j.val → ∃ a : ℕ, 0 < a ∧ Finsupp.single j a ∈ H)
    (hlt : ∀ i : Fin n, i.val < D → ∀ a : ℕ, 0 < a → Finsupp.single i a ∉ H) :
    let 𝔪 := homogeneousMaximalIdealQuotient I
    have : 𝔪.IsPrime := (isMaximal_homogeneousMaximalIdeal_of_monomial hI hne).isPrime
    Module.IsCohenMacaulay (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪) ↔ d.val = D := by
  classical
  dsimp only
  set R := MvPolynomial (Fin n) K ⧸ I
  set 𝔪 := homogeneousMaximalIdealQuotient I
  have hmax : 𝔪.IsMaximal := isMaximal_homogeneousMaximalIdeal_of_monomial hI hne
  have hprime : 𝔪.IsPrime := hmax.isPrime
  let R𝔪 := Localization.AtPrime 𝔪
  have hdepth := depth_localization_of_isMonomialPommaretBasis hI hne hH hd_min hd_ex
  have hdim_R : ringKrullDim R = (D : WithBot ℕ∞) :=
    ringKrullDim_quotient_of_isMonomialPommaretBasis hI hne hH hDn hge hlt
  have hdim_loc : ringKrullDim R𝔪 = (D : WithBot ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [← hdim_R, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 R𝔪]
      exact Ideal.height_le_ringKrullDim_of_ne_top hmax.isPrime.ne_top
    · have hI_le_P : ∀ k ≤ D,
          I ≤ Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | k ≤ j.val}) := fun k hk f hf ↦ by
        rw [mem_ideal_span_X_image]; intro γ hγ
        obtain ⟨j, hj, hjD⟩ :=
          hH.exists_support_ge_of_no_pure_lt hI hne hlt (hI.mem_iff.mp hf γ hγ)
        exact ⟨j, hk.trans hjD, Finsupp.mem_support_iff.mp hj⟩
      let P (k : Fin (D + 1)) : Ideal (MvPolynomial (Fin n) K) :=
        Ideal.span ((fun j : Fin n ↦ X j) '' {j : Fin n | D - k.val ≤ j.val})
      have hP_ge_I : ∀ k : Fin (D + 1), I ≤ P k :=
        fun k ↦ hI_le_P (D - k.val) (Nat.sub_le D k.val)
      let Q (k : Fin (D + 1)) : Ideal R := (P k).map (Ideal.Quotient.mk I)
      have hQ_prime : ∀ k : Fin (D + 1), (Q k).IsPrime := fun k ↦ by
        have : (P k).IsPrime := span_X_image_isPrime {j : Fin n | D - k.val ≤ j.val}
        exact Ideal.isPrime_map_quotientMk_of_isPrime (hP_ge_I k)
      have hQ_le_m : ∀ k : Fin (D + 1), Q k ≤ 𝔪 := fun k ↦
        Ideal.map_mono (Ideal.span_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩))
      have hQ_strict : StrictMono Q := fun a b hab ↦ lt_of_le_of_ne
        (Ideal.map_mono (Ideal.span_mono (by
          rintro _ ⟨j, hj, rfl⟩
          have hab' : a.val < b.val := hab
          simp only [Set.mem_ofPred_eq] at hj
          exact ⟨j, by change D - b.val ≤ j.val; omega, rfl⟩)))
        fun heq ↦ by
          have hab' : a.val < b.val := hab
          let j₀ : Fin n := ⟨D - b.val, by omega⟩
          have hj₀_in : Ideal.Quotient.mk I (X j₀) ∈ Q a :=
            heq ▸ Ideal.mem_map_of_mem _
              (Ideal.subset_span ⟨j₀, by change D - b.val ≤ j₀.val; dsimp [j₀]; exact le_rfl, rfl⟩)
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hj₀_in
          obtain ⟨g, hg, hgx⟩ := hj₀_in
          have hXj₀ : X j₀ ∈ P a := by
            rw [← sub_add_cancel (X j₀) g]
            exact Ideal.add_mem _ (hP_ge_I a (Ideal.Quotient.eq.mp hgx.symm)) hg
          rw [mem_ideal_span_X_image] at hXj₀
          have hsupp : Finsupp.single j₀ 1 ∈ (X j₀ : MvPolynomial (Fin n) K).support := by
            rw [X, support_monomial, ite_eq_right (one_ne_zero (α := K))]
            exact Finset.mem_singleton_self _
          obtain ⟨j, hjge, hjne⟩ := hXj₀ (Finsupp.single j₀ 1) hsupp
          have hjj₀ : j = j₀ := by_contra fun hne' ↦ hjne (Finsupp.single_eq_of_ne hne')
          subst hjj₀
          simp only [Set.mem_ofPred_eq, j₀] at hjge
          omega
      let e := IsLocalization.AtPrime.orderIsoOfPrime R𝔪 𝔪
      let l : LTSeries (PrimeSpectrum R𝔪) := LTSeries.mk D
        (fun k ↦ ⟨(e.symm ⟨Q k, hQ_prime k, hQ_le_m k⟩).1,
          (e.symm ⟨Q k, hQ_prime k, hQ_le_m k⟩).2⟩)
        (fun a b hab ↦ e.symm.strictMono (Subtype.mk_lt_mk.mpr (hQ_strict hab)))
      exact Order.LTSeries.length_le_krullDim l
  rw [Module.isCohenMacaulay_iff_depth_eq, Module.supportDim_self_eq_ringKrullDim, hdepth, hdim_loc]
  norm_cast

end DepthAndCM

end MvPolynomial

/-! ### 2. Depth for general homogeneous ideals with a Pommaret basis -/

namespace MonomialOrder

section GeneralDepth

variable {K : Type*} [Field K]

private lemma le_span_X_of_isPommaretBasis {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hne : I ≠ ⊤)
    {H : Finset (MvPolynomial (Fin n) K)}
    (hH : (ascDegRevLex n).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex n).degree h).degree) :
    I ≤ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)) := by
  intro f hf
  obtain ⟨q, ⟨hqsum, _⟩, _⟩ := hH.existsUnique_involutive_representation hf
  rw [hqsum]
  refine Ideal.sum_mem _ fun h _ ↦ Ideal.mul_mem_left _ _ ?_
  have hdeg_eq_zero : ∀ {γ : Fin n →₀ ℕ}, γ.degree = 0 → γ = 0 := fun {γ} hγ ↦ by
    ext i; rw [Finsupp.degree_eq_sum] at hγ
    exact Finset.sum_eq_zero_iff.mp hγ i (Finset.mem_univ i)
  have hhdeg0 : (ascDegRevLex n).degree h.1 ≠ 0 := fun hdeg0 ↦ by
    have h0hom : h.1.IsHomogeneous 0 := by simpa [hdeg0] using hH_hom h.1 h.2
    set c : K := h.1.coeff 0
    have hc0 : c ≠ 0 := by
      have := (ascDegRevLex n).leadingCoeff_ne_zero_iff.mpr (hH.1 h.1 h.2).2
      simpa [leadingCoeff, hdeg0, c] using this
    have heq : h.1 = C c := by
      ext α; rw [coeff_C]; split_ifs with hα
      · rw [← hα]
      · by_contra hne_c
        have hd := h0hom hne_c
        have hdeg : α.degree = 0 := by
          rw [DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin n)) α]; exact hd
        exact hα (hdeg_eq_zero hdeg).symm
    have h1I : (1 : MvPolynomial (Fin n) K) ∈ I := by
      have hmem := I.mul_mem_left (C c⁻¹) (hH.1 h.1 h.2).1
      rw [heq, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hmem
      exact hmem
    exact hne ((Ideal.eq_top_iff_one I).mpr h1I)
  rw [← Set.image_univ (f := X), mem_ideal_span_X_image]
  intro α hα
  have hαd : α.degree = ((ascDegRevLex n).degree h.1).degree := by
    rw [DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin n)) α]
    exact hH_hom h.1 h.2 (mem_support_iff.mp hα)
  have hα0 : α ≠ 0 := fun h0 ↦
    hhdeg0 (hdeg_eq_zero (by simpa [h0] using hαd.symm))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
  exact ⟨i, Set.mem_univ i, Finsupp.mem_support_iff.mp hi⟩

/-- For any proper ideal `I ≠ ⊤` admitting a homogeneous Pommaret basis `H` with respect to
`ascDegRevLex n`, `homogeneousMaximalIdealQuotient I` is a maximal ideal. -/
lemma isMaximal_homogeneousMaximalIdeal_of_isPommaretBasis {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hne : I ≠ ⊤)
    {H : Finset (MvPolynomial (Fin n) K)}
    (hH : (ascDegRevLex n).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex n).degree h).degree) :
    (homogeneousMaximalIdealQuotient I).IsMaximal :=
  isMaximal_homogeneousMaximalIdeal_of_le (le_span_X_of_isPommaretBasis hne hH hH_hom)

private lemma depth_localization_zero_step {m : ℕ}
    {I : Ideal (MvPolynomial (Fin (m + 1)) K)} (hne : I ≠ ⊤)
    {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    (hH : (ascDegRevLex (m + 1)).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex (m + 1)).degree h).degree)
    (hd_ex : ∃ h ∈ H, ∃ (hne_deg : (ascDegRevLex (m + 1)).degree h ≠ 0),
      (Finsupp.minClass ((ascDegRevLex (m + 1)).degree h) hne_deg).val = 0) :
    let 𝔪 := homogeneousMaximalIdealQuotient I
    have : 𝔪.IsPrime := (isMaximal_homogeneousMaximalIdeal_of_isPommaretBasis hne hH hH_hom).isPrime
    IsLocalRing.depth (R := Localization.AtPrime 𝔪)
      (ModuleCat.of (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪)) = 0 := by
  classical
  dsimp only
  set mo := ascDegRevLex (m + 1)
  set R := MvPolynomial (Fin (m + 1)) K ⧸ I
  set 𝔪 := homogeneousMaximalIdealQuotient I
  have hm_max : 𝔪.IsMaximal := isMaximal_homogeneousMaximalIdeal_of_isPommaretBasis hne hH hH_hom
  have hprime : 𝔪.IsPrime := hm_max.isPrime
  obtain ⟨h₀, hh₀H, hh₀ne, hh₀min⟩ := hd_ex
  have hh₀_pos : 0 < mo.degree h₀ 0 := by
    have hmin0 : Finsupp.minClass (mo.degree h₀) hh₀ne = 0 := Fin.ext hh₀min
    rw [← hmin0]; exact Finsupp.apply_minClass_pos _ hh₀ne
  set H₀ := H.filter (fun h ↦ 0 < mo.degree h 0)
  have hH₀ne : H₀.Nonempty := ⟨h₀, Finset.mem_filter.mpr ⟨hh₀H, hh₀_pos⟩⟩
  obtain ⟨hmax, hhmax_mem, hhmax_le⟩ := Finset.exists_max_image H₀ totalDegree hH₀ne
  have hhmaxH : hmax ∈ H := (Finset.mem_filter.mp hhmax_mem).1
  have hhmax_pos0 : 0 < mo.degree hmax 0 := (Finset.mem_filter.mp hhmax_mem).2
  have hhmax_supp : ∀ α ∈ hmax.support, 0 < α 0 :=
    (X_zero_dvd_of_ascDegRevLex_degree_pos (hH_hom hmax hhmaxH) (hH.1 hmax hhmaxH).2
      hhmax_pos0).1
  have htot_eq : hmax.totalDegree = (mo.degree hmax).degree :=
    (isDegreeCompatible_ascDegRevLex (m + 1)).totalDegree_eq_degree hmax
  have htot_pos : 0 < hmax.totalDegree := by
    rw [htot_eq, Finsupp.degree_eq_sum]
    exact lt_of_lt_of_le hhmax_pos0 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (0 : Fin (m + 1))))
  set jmax := hmax.totalDegree - 1
  have hjmax_succ : jmax + 1 = hmax.totalDegree := Nat.sub_add_cancel htot_pos
  let b := hH.annihilatorXZeroBasis hH_hom
  set x : R := Ideal.Quotient.mk I (divXZero hmax)
  have hx_ann : x ∈ annihilatorXZero K I := by
    rw [mem_annihilatorXZero_iff, ← map_mul, X_zero_mul_divXZero hhmax_supp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hH.1 hmax hhmaxH).1
  have hx0 : x ≠ 0 := by
    intro h0
    have hb0 : b ⟨hmax, hhmax_mem⟩ = 0 := Subtype.ext <| by
      rw [hH.annihilatorXZeroBasis_apply hH_hom ⟨hmax, hhmax_mem⟩, ZeroMemClass.coe_zero]
      exact h0
    exact b.ne_zero ⟨hmax, hhmax_mem⟩ hb0
  have hfin_ann : Module.Finite K (annihilatorXZero K I) := Module.Finite.of_basis b
  let V : Submodule K R :=
    annihilatorXZero K I ⊓
      (homogeneousSubmodule (Fin (m + 1)) K (jmax + 1)).map (Ideal.Quotient.mkₐ K I).toLinearMap
  have hfin_V : Module.Finite K V :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : V ≤ annihilatorXZero K I))
      (Submodule.inclusion_injective _)
  have hfinrank_V : Module.finrank K V = 0 := by
    rw [hH.finrank_annihilator_X_zero_homogeneous hH_hom (jmax + 1)]
    have hemp : H.filter (fun h ↦ 0 < mo.degree h 0 ∧ h.totalDegree = jmax + 1 + 1) = ∅ := by
      ext h; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hhH hpos0 hdeg
      have hle := hhmax_le h (Finset.mem_filter.mpr ⟨hhH, hpos0⟩)
      omega
    rw [hemp, Finset.card_empty]
  have hsub_V : Subsingleton V := (Module.finrank_zero_iff (R := K) (M := V)).mp hfinrank_V
  have hX_kill : ∀ i : Fin (m + 1), Ideal.Quotient.mk I (X i) * x = 0 := fun i ↦ by
    have hmem_ann : Ideal.Quotient.mk I (X i) * x ∈ annihilatorXZero K I := by
      rw [mem_annihilatorXZero_iff, mul_left_comm, (mem_annihilatorXZero_iff (K := K)).mp hx_ann,
        mul_zero]
    have hmem_hom : Ideal.Quotient.mk I (X i) * x ∈
        (homogeneousSubmodule (Fin (m + 1)) K (jmax + 1)).map
          (Ideal.Quotient.mkₐ K I).toLinearMap := by
      refine ⟨X i * divXZero hmax, ?_, by change Ideal.Quotient.mk I _ = _; rw [map_mul]⟩
      have hdiv_hom : (divXZero hmax).IsHomogeneous jmax := by
        simpa [jmax, htot_eq] using isHomogeneous_divXZero (hH_hom hmax hhmaxH) hhmax_supp
      rw [add_comm jmax 1]; exact (isHomogeneous_X K i).mul hdiv_hom
    exact congr_arg Subtype.val (Subsingleton.elim (⟨Ideal.Quotient.mk I (X i) * x,
      ⟨hmem_ann, hmem_hom⟩⟩ : V) 0)
  have hann_eq : 𝔪 = (⊥ : Submodule R R).colon {x} := by
    have hle : 𝔪 ≤ (⊥ : Submodule R R).colon {x} := by
      dsimp only [𝔪]
      rw [homogeneousMaximalIdealQuotient_def, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
      exact hX_kill i
    refine hm_max.eq_of_le (fun htop ↦ hx0 ?_) hle
    have h1 : (1 : R) ∈ (⊥ : Submodule R R).colon {x} := htop ▸ Submodule.mem_top
    rwa [Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul] at h1
  have hassoc : 𝔪 ∈ associatedPrimes R R :=
    AssociatedPrimes.mem_iff.mpr (isAssociatedPrime_iff.mpr ⟨hprime, x, hann_eq⟩)
  rw [← Ideal.depth_localizedModule_self 𝔪]
  exact TauCeti.depth_localizedModule_eq_zero_iff.mpr hassoc

private lemma constantCoeff_evalZeroAlgHom {m : ℕ} (f : MvPolynomial (Fin (m + 1)) K) :
    constantCoeff (evalZeroAlgHom K m f) = constantCoeff f := by
  rw [constantCoeff_eq, constantCoeff_eq, coeff_evalZeroAlgHom, Finsupp.mapDomain_zero]

private lemma depth_quotSMulTop_eq_of_surj_ker_span.{u}
    {S T : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [CommRing T] [IsLocalRing T]
    (ψ : S →+* T) (hψ_surj : Function.Surjective ψ)
    {a₀ : S} (hψ_ker : RingHom.ker ψ = Ideal.span {a₀}) :
    IsLocalRing.depth (R := S) (ModuleCat.of S (QuotSMulTop a₀ S)) =
      IsLocalRing.depth (R := T) (ModuleCat.of T T) := by
  let _ : Algebra S T := ψ.toAlgebra
  have halg_surj : Function.Surjective (algebraMap S T) := hψ_surj
  have hker_lin : LinearMap.ker (Algebra.linearMap S T) = a₀ • (⊤ : Submodule S S) := by
    ext z
    change z ∈ RingHom.ker ψ ↔ z ∈ a₀ • (⊤ : Submodule S S)
    rw [hψ_ker, ← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  let e_mod : QuotSMulTop a₀ S ≃ₗ[S] T :=
    (Submodule.quotEquivOfEq _ _ hker_lin.symm).trans
      (LinearMap.quotKerEquivOfSurjective (Algebra.linearMap S T) halg_surj)
  rw [IsLocalRing.depth_eq_of_linearEquiv e_mod,
    IsLocalRing.depth_eq_depth_of_surjective halg_surj]

private lemma evalZero_map_ne_top {m : ℕ} {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hI_le : I ≤ Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K))) :
    I.map (evalZeroAlgHom K m).toRingHom ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin m) K) ∈ I.map (evalZeroAlgHom K m).toRingHom :=
    htop ▸ Submodule.mem_top
  obtain ⟨f, hfI, hf1⟩ :=
    (Ideal.mem_map_iff_of_surjective (evalZeroAlgHom K m).toRingHom
      (evalZeroAlgHom_surjective K m)).mp h1
  have hc0 : constantCoeff f = 0 := by
    have hker := ker_constantCoeff_eq_span_X (n := m + 1) (K := K)
    exact RingHom.mem_ker.mp (hker.symm ▸ hI_le hfI)
  have hc1 : constantCoeff (evalZeroAlgHom K m f) = 1 := by
    change evalZeroAlgHom K m f = 1 at hf1
    rw [hf1]; exact map_one _
  rw [constantCoeff_evalZeroAlgHom, hc0] at hc1
  exact zero_ne_one hc1

private lemma depth_localization_succ_step {m : ℕ}
    {I : Ideal (MvPolynomial (Fin (m + 1)) K)} (hne : I ≠ ⊤)
    {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    (hH : (ascDegRevLex (m + 1)).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex (m + 1)).degree h).degree)
    (hH₀_empty : H.filter (fun h ↦ 0 < (ascDegRevLex (m + 1)).degree h 0) = ∅)
    (hI'_le : I.map (evalZeroAlgHom K m).toRingHom ≤
      Ideal.span (Set.range (X : Fin m → MvPolynomial (Fin m) K))) :
    let 𝔪 := homogeneousMaximalIdealQuotient I
    let I' := I.map (evalZeroAlgHom K m).toRingHom
    let 𝔪' := homogeneousMaximalIdealQuotient I'
    have hI_le := le_span_X_of_isPommaretBasis hne hH hH_hom
    have : 𝔪.IsPrime := (isMaximal_homogeneousMaximalIdeal_of_le hI_le).isPrime
    have : 𝔪'.IsPrime := (isMaximal_homogeneousMaximalIdeal_of_le hI'_le).isPrime
    IsLocalRing.depth (R := Localization.AtPrime 𝔪)
      (ModuleCat.of (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪)) =
    IsLocalRing.depth (R := Localization.AtPrime 𝔪')
      (ModuleCat.of (Localization.AtPrime 𝔪') (Localization.AtPrime 𝔪')) + 1 := by
  classical
  dsimp only
  set R := MvPolynomial (Fin (m + 1)) K ⧸ I
  set 𝔪 := homogeneousMaximalIdealQuotient I
  have hI_le : I ≤ Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)) :=
    le_span_X_of_isPommaretBasis hne hH hH_hom
  have hmax : 𝔪.IsMaximal := isMaximal_homogeneousMaximalIdeal_of_le hI_le
  have hprime : 𝔪.IsPrime := hmax.isPrime
  let R𝔪 := Localization.AtPrime 𝔪
  set x₀ : R := Ideal.Quotient.mk I (X (0 : Fin (m + 1)))
  have hreg_x₀ : IsSMulRegular R x₀ := by
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro y hy
    let b := hH.annihilatorXZeroBasis hH_hom
    have hy_ann : y ∈ annihilatorXZero K I :=
      (mem_annihilatorXZero_iff (K := K)).mpr (by simpa [x₀, smul_eq_mul] using hy)
    have hsub : Subsingleton (annihilatorXZero K I) := by
      have hfin : Module.Finite K (annihilatorXZero K I) := Module.Finite.of_basis b
      refine (Module.finrank_zero_iff (R := K)).mp ?_
      rw [Module.finrank_eq_card_basis b, Fintype.card_coe, hH₀_empty, Finset.card_empty]
    exact congr_arg Subtype.val (Subsingleton.elim (⟨y, hy_ann⟩ : annihilatorXZero K I) 0)
  have hx₀_mem : x₀ ∈ 𝔪 := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
  set a₀ : R𝔪 := algebraMap R R𝔪 x₀
  have hreg_a₀ : IsSMulRegular R𝔪 a₀ :=
    hreg_x₀.of_isLocalizedModule (S := R𝔪) 𝔪.primeCompl (Algebra.linearMap R R𝔪)
  have hdepth_step : IsLocalRing.depth (R := R𝔪) (ModuleCat.of R𝔪 (QuotSMulTop a₀ R𝔪)) + 1 =
      IsLocalRing.depth (R := R𝔪) (ModuleCat.of R𝔪 R𝔪) :=
    IsLocalRing.depth_quotSMulTop_succ_eq_depth (R := R𝔪) (M := R𝔪) hreg_a₀
      (by convert (IsLocalization.AtPrime.to_map_mem_maximal_iff R𝔪 𝔪 x₀).mpr hx₀_mem)
  set I' : Ideal (MvPolynomial (Fin m) K) := I.map (evalZeroAlgHom K m).toRingHom
  set R' := MvPolynomial (Fin m) K ⧸ I'
  set 𝔪' := homogeneousMaximalIdealQuotient I'
  have hmax' : 𝔪'.IsMaximal := isMaximal_homogeneousMaximalIdeal_of_le hI'_le
  have hprime' : 𝔪'.IsPrime := hmax'.isPrime
  let R'𝔪' := Localization.AtPrime 𝔪'
  let φ : R →+* R' := Ideal.Quotient.lift I
    ((Ideal.Quotient.mk I').comp (evalZeroAlgHom K m).toRingHom)
    (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := evalZeroAlgHom_surjective K m p
    exact ⟨Ideal.Quotient.mk I f, rfl⟩
  have hφ_ker : RingHom.ker φ = Ideal.span {x₀} := by
    ext q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk I' (evalZeroAlgHom K m f) = 0 ↔ x₀ ∣ Ideal.Quotient.mk I f
    rw [Ideal.Quotient.eq_zero_iff_mem]
    dsimp only [I']
    rw [Ideal.mem_map_iff_of_surjective (evalZeroAlgHom K m).toRingHom
      (evalZeroAlgHom_surjective K m)]
    constructor
    · rintro ⟨g, hgI, hgf⟩
      change evalZeroAlgHom K m g = evalZeroAlgHom K m f at hgf
      have hsub_ker : f - g ∈ RingHom.ker (evalZeroAlgHom K m).toRingHom := by
        change evalZeroAlgHom K m (f - g) = 0; rw [map_sub, hgf, sub_self]
      rw [ker_evalZeroAlgHom, Ideal.mem_span_singleton] at hsub_ker
      obtain ⟨q, hq⟩ := hsub_ker
      refine ⟨Ideal.Quotient.mk I q, ?_⟩
      rw [← map_mul, Ideal.Quotient.eq, ← hq]
      rw [show f - (f - g) = g by ring]; exact hgI
    · rintro ⟨q', hq'⟩
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q'
      have hdiff : f - X (0 : Fin (m + 1)) * q ∈ I := by
        rw [← Ideal.Quotient.eq, map_mul]; exact hq'
      refine ⟨f - X 0 * q, hdiff, ?_⟩
      simp [map_sub, map_mul, evalZeroAlgHom_X_zero]
  have hφ_mem : ∀ r : R, φ r ∈ 𝔪' ↔ r ∈ 𝔪 := fun r ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk I' (evalZeroAlgHom K m f) ∈ 𝔪' ↔ Ideal.Quotient.mk I f ∈ 𝔪
    rw [mem_homogeneousMaximalIdealQuotient_iff_constantCoeff hI'_le,
      mem_homogeneousMaximalIdealQuotient_iff_constantCoeff hI_le,
      constantCoeff_evalZeroAlgHom]
  let ψ : R𝔪 →+* R'𝔪' := IsLocalization.lift (M := 𝔪.primeCompl)
    (g := (algebraMap R' R'𝔪').comp φ) fun s ↦ by
    have hs : φ s ∈ 𝔪'.primeCompl := fun h ↦ s.2 ((hφ_mem s).mp h)
    exact IsLocalization.map_units (M := 𝔪'.primeCompl) R'𝔪' ⟨φ s, hs⟩
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨⟨a', s'⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪'.primeCompl z
    obtain ⟨a, rfl⟩ := hφ_surj a'
    obtain ⟨s, hs_eq⟩ := hφ_surj s'.1
    have hs : s ∈ 𝔪.primeCompl := fun h ↦ s'.2 (hs_eq ▸ (hφ_mem s).mpr h)
    refine ⟨IsLocalization.mk' R𝔪 a ⟨s, hs⟩, ?_⟩
    apply (IsLocalization.map_units (M := 𝔪'.primeCompl) R'𝔪' s').mul_left_cancel
    have hmul : algebraMap R' R'𝔪' s'.1 * ψ (IsLocalization.mk' R𝔪 a ⟨s, hs⟩) =
        ψ (algebraMap R R𝔪 s * IsLocalization.mk' R𝔪 a ⟨s, hs⟩) := by
      rw [map_mul]; congr 1
      rw [IsLocalization.lift_eq, RingHom.comp_apply, hs_eq]
    rw [hmul, IsLocalization.mul_mk'_eq_mk'_of_mul]
    have hcancel : IsLocalization.mk' R𝔪 (s * a) ⟨s, hs⟩ = algebraMap R R𝔪 a :=
      IsLocalization.mk'_mul_cancel_left (M := 𝔪.primeCompl) (S := R𝔪) a ⟨s, hs⟩
    rw [hcancel, IsLocalization.lift_eq, RingHom.comp_apply]
    change algebraMap R' R'𝔪' (φ a) =
      algebraMap R' R'𝔪' s'.1 * IsLocalization.mk' R'𝔪' (φ a) s'
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
  have hψ_ker : RingHom.ker ψ = Ideal.span {a₀} := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hz
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl z
      dsimp only at hz ⊢
      have hφa0 : algebraMap R' R'𝔪' (φ a) = 0 := by
        have h1 : ψ (algebraMap R R𝔪 s * IsLocalization.mk' R𝔪 a s) = 0 := by
          rw [map_mul, hz, mul_zero]
        rwa [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left,
          IsLocalization.lift_eq, RingHom.comp_apply] at h1
      obtain ⟨t', ht'⟩ := (IsLocalization.map_eq_zero_iff 𝔪'.primeCompl R'𝔪' _).mp hφa0
      obtain ⟨t, ht_eq⟩ := hφ_surj t'.1
      have ht : t ∈ 𝔪.primeCompl := fun h ↦ t'.2 (ht_eq ▸ (hφ_mem t).mpr h)
      have hta_ker : t * a ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_mul, ht_eq]; exact ht'
      rw [hφ_ker, Ideal.mem_span_singleton] at hta_ker
      obtain ⟨c, hc⟩ := hta_ker
      refine ⟨IsLocalization.mk' R𝔪 c (⟨t, ht⟩ * s), ?_⟩
      apply (IsLocalization.map_units R𝔪 (⟨t, ht⟩ * s)).mul_left_cancel
      rw [mul_comm a₀, ← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      have hlhs : IsLocalization.mk' R𝔪 (↑(⟨t, ht⟩ * s) * a) s = algebraMap R R𝔪 (t * a) := by
        rw [show (↑(⟨t, ht⟩ * s) : R) * a = ↑s * (t * a) by
          simp only [Submonoid.coe_mul]; ring]
        exact IsLocalization.mk'_mul_cancel_left (M := 𝔪.primeCompl) (S := R𝔪) (t * a) s
      rw [hlhs, hc, map_mul, mul_comm]
    · rintro ⟨w, rfl⟩
      dsimp only [a₀]
      rw [map_mul, IsLocalization.lift_eq, RingHom.comp_apply]
      have hx0 : φ x₀ = 0 := by
        rw [← RingHom.mem_ker, hφ_ker]; exact Ideal.subset_span rfl
      rw [hx0, map_zero, zero_mul]
  rw [← hdepth_step, depth_quotSMulTop_eq_of_surj_ker_span (S := R𝔪) (T := R'𝔪') ψ hψ_surj hψ_ker]

/-- **Depth via a homogeneous Pommaret basis.** Let `I ≠ ⊤` be a proper ideal of `K[Fin n]` with a
homogeneous Pommaret basis `H` with respect to `ascDegRevLex n`. Let `d ≤ n` be the minimum
`minClass` occurring in `H` (or `d = n` when `H = ∅`, i.e., `I = ⊥`). Then the localization of
`K[Fin n] ⧸ I` at its homogeneous maximal ideal `𝔪` has depth `d`. -/
theorem IsPommaretBasis.depth_localization {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hne : I ≠ ⊤)
    {H : Finset (MvPolynomial (Fin n) K)}
    (hH : (ascDegRevLex n).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex n).degree h).degree)
    {d : ℕ} (hdn : d ≤ n)
    (hd_min : ∀ h ∈ H, ∀ (hne_deg : (ascDegRevLex n).degree h ≠ 0),
      d ≤ (Finsupp.minClass ((ascDegRevLex n).degree h) hne_deg).val)
    (hd_ex : d < n → ∃ h ∈ H, ∃ (hne_deg : (ascDegRevLex n).degree h ≠ 0),
      (Finsupp.minClass ((ascDegRevLex n).degree h) hne_deg).val = d) :
    let 𝔪 := homogeneousMaximalIdealQuotient I
    have : 𝔪.IsPrime := (isMaximal_homogeneousMaximalIdeal_of_isPommaretBasis hne hH hH_hom).isPrime
    IsLocalRing.depth (R := Localization.AtPrime 𝔪)
      (ModuleCat.of (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪)) = (d : ℕ∞) := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero =>
      dsimp only
      set R := MvPolynomial (Fin 0) K ⧸ I
      set 𝔪 := homogeneousMaximalIdealQuotient I
      have hmax : 𝔪.IsMaximal := isMaximal_homogeneousMaximalIdeal_of_isPommaretBasis hne hH hH_hom
      have hprime : 𝔪.IsPrime := hmax.isPrime
      have hbot : 𝔪 = ⊥ := by
        dsimp only [𝔪]
        rw [homogeneousMaximalIdealQuotient_def]
        have hemp : Set.range (X : Fin 0 → MvPolynomial (Fin 0) K) = ∅ := Set.range_eq_empty _
        rw [hemp, Ideal.span_empty, Ideal.map_bot]
      have hassoc : 𝔪 ∈ associatedPrimes R R := by
        rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
        refine ⟨hprime, 1, ?_⟩
        ext r; rw [hbot, Submodule.mem_bot, Submodule.mem_colon_singleton, Submodule.mem_bot,
          smul_eq_mul, mul_one]
      rw [← Ideal.depth_localizedModule_self 𝔪]
      exact TauCeti.depth_localizedModule_eq_zero_iff.mpr hassoc
    | succ m =>
      exact depth_localization_zero_step hne hH hH_hom (hd_ex (Nat.zero_lt_succ m))
  | succ d' ih =>
    cases n with
    | zero => omega
    | succ m =>
      classical
      dsimp only
      set mo := ascDegRevLex (m + 1)
      have hH₀_empty : H.filter (fun h ↦ 0 < mo.degree h 0) = ∅ := by
        ext h; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hhH hpos0
        have hne_deg : mo.degree h ≠ 0 := fun h0 ↦ by simp [h0] at hpos0
        have hmin0 : Finsupp.minClass (mo.degree h) hne_deg = 0 :=
          (Finsupp.minClass_eq_iff hne_deg).mpr
            ⟨Nat.pos_iff_ne_zero.mp hpos0, fun _ hi ↦ absurd hi (Fin.not_lt_zero _)⟩
        have hle := hd_min h hhH hne_deg
        rw [hmin0] at hle; simp at hle
      have hI_le := le_span_X_of_isPommaretBasis hne hH hH_hom
      have hI'_ne := evalZero_map_ne_top hI_le
      obtain ⟨_, hH'_pb, hH'_hom⟩ := hH.evalZeroAlgHom_map hH_hom
      have hI'_le := le_span_X_of_isPommaretBasis hI'_ne hH'_pb hH'_hom
      set Hpos := H.filter (fun h ↦ ∀ hne : mo.degree h ≠ 0, 0 < Finsupp.minClass _ hne)
      set H' := Hpos.image (evalZeroAlgHom K m)
      have hH'_min : ∀ g ∈ H', ∀ (hne_deg : (ascDegRevLex m).degree g ≠ 0),
          d' ≤ (Finsupp.minClass ((ascDegRevLex m).degree g) hne_deg).val := by
        intro g hg hne_deg
        obtain ⟨h, hhpos, rfl⟩ := Finset.mem_image.mp hg
        have hhH : h ∈ H := (Finset.mem_filter.mp hhpos).1
        have hhne : mo.degree h ≠ 0 := fun h0 ↦ by
          have h1 := (evalZeroAlgHom_degree_mapDomain_succ (hH.1 h hhH).2 (by rw [h0]; rfl)).2
          exact hne_deg ((Finsupp.mapDomain_injective (Fin.succ_injective m))
            (by rw [h1, h0, Finsupp.mapDomain_zero]))
        have hpos_h : 0 < Finsupp.minClass (mo.degree h) hhne := (Finset.mem_filter.mp hhpos).2 hhne
        obtain ⟨_, hne', hmin_eq, _, _⟩ := evalZeroAlgHom_minClass_succ (hH.1 h hhH).2 hhne hpos_h
        have hle := hd_min h hhH hhne
        rw [← hmin_eq, Fin.val_succ] at hle
        exact Nat.le_of_succ_le_succ hle
      have hH'_ex : d' < m → ∃ g ∈ H', ∃ (hne_deg : (ascDegRevLex m).degree g ≠ 0),
          (Finsupp.minClass ((ascDegRevLex m).degree g) hne_deg).val = d' := by
        intro hd'm
        obtain ⟨h, hhH, hhne, hhmin⟩ := hd_ex (Nat.succ_lt_succ hd'm)
        have hpos_h : 0 < Finsupp.minClass (mo.degree h) hhne :=
          Fin.lt_def.mpr (by rw [hhmin]; exact Nat.succ_pos d')
        have hhpos : h ∈ Hpos := Finset.mem_filter.mpr ⟨hhH, fun _ ↦ hpos_h⟩
        obtain ⟨_, hne', hmin_eq, _, _⟩ := evalZeroAlgHom_minClass_succ (hH.1 h hhH).2 hhne hpos_h
        refine ⟨evalZeroAlgHom K m h, Finset.mem_image_of_mem _ hhpos, hne', ?_⟩
        have hv := congr_arg Fin.val hmin_eq
        rw [Fin.val_succ, hhmin] at hv
        exact Nat.succ.inj hv
      rw [depth_localization_succ_step hne hH hH_hom hH₀_empty hI'_le,
        ih hI'_ne hH'_pb hH'_hom (Nat.le_of_succ_le_succ hdn) hH'_min hH'_ex, Nat.cast_succ]

end GeneralDepth

end MonomialOrder

/-! ### 3. Non-vacuity witnesses over `MvPolynomial (Fin 2) ℚ` -/

namespace MvPolynomial

section Witnesses

/-- The principal monomial ideal `⟨X 0 * X 1⟩` in `ℚ[X 0, X 1]` is not quasi-stable. -/
theorem not_isQuasiStable_span_X_zero_mul_X_one :
    ¬ IsQuasiStable (Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ))) := by
  intro hqs
  set α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hα0 : α ≠ 0 :=
    fun h ↦ by have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [α] at this
  have hX : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 = monomial α 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  have hmin0 : Finsupp.minClass α hα0 = 0 :=
    (Finsupp.minClass_eq_iff hα0).mpr ⟨by simp [α], fun _ hi ↦ absurd hi (Fin.not_lt_zero _)⟩
  obtain ⟨s, hs⟩ := hqs.2 α hα0 (hX ▸ Ideal.subset_span (Set.mem_singleton _)) 1
    (hmin0.symm ▸ Fin.zero_lt_one)
  rw [hmin0, show α - Finsupp.single 0 1 + Finsupp.single 1 s = Finsupp.single 1 (1 + s) by
    ext i; fin_cases i <;> simp [α], Ideal.mem_span_singleton] at hs
  obtain ⟨q, hq⟩ := hs
  have hc := congr_arg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 (1 + s))) hq
  rw [coeff_monomial, ite_eq_left rfl, hX, coeff_monomial_mul',
    ite_eq_right (fun hle : α ≤ Finsupp.single 1 (1 + s) ↦ by
      have := hle 0; simp [α] at this)] at hc
  exact one_ne_zero hc

/-- The ideal `⟨X 0 * X 1⟩` in `ℚ[X 0, X 1]` has no finite monomial Pommaret basis. -/
theorem not_exists_isMonomialPommaretBasis_span_X_zero_mul_X_one :
    ¬ ∃ H : Finset (Fin 2 →₀ ℕ), IsMonomialPommaretBasis H
      (monomialUpperSet (Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ))) :
        Set (Fin 2 →₀ ℕ)) := by
  have hmon :
      IsMonomialIdeal (Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ))) := by
    rw [show ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ)) =
      (fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1} by simp [X, monomial_mul_monomial]]
    exact isMonomialIdeal_span_monomial_image _
  rw [← isQuasiStable_iff_exists_isMonomialPommaretBasis hmon]
  exact not_isQuasiStable_span_X_zero_mul_X_one

private lemma witness_ideal_eq_span_monomial :
    Ideal.span ({X (1 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ)) =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single (1 : Fin 2) 2, Finsupp.single 0 1 + Finsupp.single 1 1}) := by
  congr 1; ext p
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 = monomial (Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial]
  have h2 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, h1.symm⟩
    · exact ⟨_, Or.inr rfl, h2.symm⟩
  · rintro ⟨_, (rfl | rfl), rfl⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm

private lemma witness_mem_iff (γ : Fin 2 →₀ ℕ) :
    monomial γ (1 : ℚ) ∈
      Ideal.span ({X (1 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ)) ↔
    Finsupp.single (1 : Fin 2) 2 ≤ γ ∨ Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≤ γ := by
  rw [witness_ideal_eq_span_monomial, mem_ideal_span_monomial_image]
  have hsupp : (monomial γ (1 : ℚ)).support = {γ} := by
    ext β; simp [mem_support_iff, coeff_monomial, eq_comm]
  rw [hsupp]; simp

/-- The ideal `⟨X 1 ^ 2, X 0 * X 1⟩` in `ℚ[X 0, X 1]` is strongly stable. -/
theorem isStronglyStable_witness :
    IsStronglyStable
      (Ideal.span ({X (1 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))) := by
  refine ⟨witness_ideal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _,
    fun γ i j hij hγi hγI ↦ (witness_mem_iff _).mpr ?_⟩
  have hi0 : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
  have hj1 : j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
  subst hi0; subst hj1; left; intro k; fin_cases k
  · simp
  · rcases (witness_mem_iff γ).mp hγI with h1 | h2
    · have := h1 1; simp at this ⊢; omega
    · have := h2 1; simp at this ⊢; omega

/-- The ideal `⟨X 1 ^ 2, X 0 * X 1⟩` in `ℚ[X 0, X 1]` is quasi-stable. -/
theorem isQuasiStable_witness :
    IsQuasiStable
      (Ideal.span ({X (1 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))) :=
  isStronglyStable_witness.isQuasiStable

/-- `{single 1 2, single 0 1 + single 1 1}` is the unique monomial Pommaret basis of
`⟨X 1 ^ 2, X 0 * X 1⟩` in `ℚ[X 0, X 1]`. -/
theorem isMonomialPommaretBasis_witness :
    IsMonomialPommaretBasis
      ({Finsupp.single (1 : Fin 2) 2, Finsupp.single 0 1 + Finsupp.single 1 1} :
        Finset (Fin 2 →₀ ℕ))
      (monomialUpperSet (Ideal.span ({X (1 : Fin 2) ^ 2, X 0 * X 1} :
        Set (MvPolynomial (Fin 2) ℚ))) : Set (Fin 2 →₀ ℕ)) := by
  classical
  set α₁ : Fin 2 →₀ ℕ := Finsupp.single 1 2
  set α₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hα₁0 : α₁ ≠ 0 :=
    fun h ↦ by have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [α₁] at this
  have hα₂0 : α₂ ≠ 0 :=
    fun h ↦ by have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [α₂] at this
  have hmin₁ : Finsupp.minClass α₁ hα₁0 = 1 := Finsupp.minClass_single hα₁0
  have hmin₂ : Finsupp.minClass α₂ hα₂0 = 0 :=
    (Finsupp.minClass_eq_iff hα₂0).mpr ⟨by simp [α₂], fun _ hi ↦ absurd hi (Fin.not_lt_zero _)⟩
  refine ⟨fun α hα ↦ (witness_mem_iff α).mpr (by
      rcases Finset.mem_insert.mp hα with rfl | h
      · exact Or.inl le_rfl
      · exact Or.inr (Finset.mem_singleton.mp h ▸ le_rfl)),
    fun β hβ ↦ ?_⟩
  by_cases hβ1 : 2 ≤ β 1
  · refine ⟨α₁, ⟨Finset.mem_insert_self _ _, ⟨fun i ↦ by fin_cases i <;> simp [α₁, hβ1],
      fun _ i hi ↦ by rw [hmin₁] at hi; exact absurd hi (Fin.not_lt.mpr (Fin.le_last i))⟩⟩, ?_⟩
    rintro γ ⟨hγH, hγdvd⟩
    rcases Finset.mem_insert.mp hγH with rfl | hγ2
    · rfl
    · exfalso; rw [Finset.mem_singleton.mp hγ2] at hγdvd
      have := hγdvd.2 hα₂0 1 (hmin₂.symm ▸ Fin.zero_lt_one); simp [α₂] at this; omega
  · have h2 : α₂ ≤ β := by
      rcases (witness_mem_iff β).mp hβ with h1 | h2
      · have := h1 1; simp at this; omega
      · exact h2
    have hβ1_eq : β 1 = 1 := by have := h2 1; simp [α₂] at this; omega
    refine ⟨α₂, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ⟨h2, fun _ i hi ↦ by
      rw [hmin₂] at hi; fin_cases i
      · exact absurd hi (lt_irrefl _)
      · simp [α₂, hβ1_eq]⟩⟩, ?_⟩
    rintro γ ⟨hγH, hγdvd⟩
    rcases Finset.mem_insert.mp hγH with rfl | hγ2
    · exfalso; have := hγdvd.le 1; simp [α₁] at this; omega
    · exact Finset.mem_singleton.mp hγ2

end Witnesses

end MvPolynomial

namespace MonomialOrder

/-- `{X 1 ^ 2, X 0 * X 1}` is a polynomial Pommaret basis of `⟨X 1 ^ 2, X 0 * X 1⟩` in
`ℚ[X 0, X 1]` with respect to `ascDegRevLex 2`. -/
theorem isPommaretBasis_witness :
    (ascDegRevLex 2).IsPommaretBasis
      ({X (1 : Fin 2) ^ 2, X 0 * X 1} : Finset (MvPolynomial (Fin 2) ℚ))
      (Ideal.span ({X (1 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))) := by
  classical
  set mo := ascDegRevLex 2
  set p₁ : MvPolynomial (Fin 2) ℚ := X (1 : Fin 2) ^ 2
  set p₂ : MvPolynomial (Fin 2) ℚ := X (0 : Fin 2) * X 1
  set I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span ({p₁, p₂} : Set _)
  have hp₁_mon : p₁ = monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℚ) := by
    simp [p₁, X_pow_eq_monomial]
  have hp₂_mon : p₂ = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ℚ) := by
    simp [p₂, X, monomial_mul_monomial]
  have hp₁_deg : mo.degree p₁ = Finsupp.single 1 2 := by
    rw [hp₁_mon, mo.degree_monomial, ite_eq_right (one_ne_zero (α := ℚ))]
  have hp₂_deg : mo.degree p₂ = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [hp₂_mon, mo.degree_monomial, ite_eq_right (one_ne_zero (α := ℚ))]
  have hinI : mo.initialIdeal I = I := by
    refine le_antisymm ?_ ?_
    · rw [initialIdeal_le_iff]; intro f hf
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · rw [leadingTerm, show monomial (mo.degree f) (mo.leadingCoeff f) =
          C (mo.leadingCoeff f) * monomial (mo.degree f) (1 : ℚ) by rw [C_mul_monomial, mul_one]]
        exact I.mul_mem_left _
          (isStronglyStable_witness.1.mem_iff.mp hf _ (mo.degree_mem_support hf0))
    · rw [Ideal.span_le]; rintro _ (rfl | rfl)
      · rw [hp₁_mon]
        exact hp₁_deg ▸ monomial_degree_mem_initialIdeal (Ideal.subset_span (Set.mem_insert _ _))
          (by rw [hp₁_mon]; simp)
      · rw [hp₂_mon]
        exact hp₂_deg ▸ monomial_degree_mem_initialIdeal
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (by rw [hp₂_mon]; simp)
  have himg : ({p₁, p₂} : Finset (MvPolynomial (Fin 2) ℚ)).image mo.degree =
      {Finsupp.single (1 : Fin 2) 2, Finsupp.single 0 1 + Finsupp.single 1 1} := by
    ext α; simp [hp₁_deg, hp₂_deg]
  refine ⟨fun h hh ↦ ?_, fun h₁ hh₁ h₂ hh₂ hdeg ↦ ?_, by
    rw [himg, hinI]; exact isMonomialPommaretBasis_witness⟩
  · rcases Finset.mem_insert.mp hh with rfl | hh2
    · exact ⟨Ideal.subset_span (Set.mem_insert _ _), by rw [hp₁_mon]; simp⟩
    · rw [Finset.mem_singleton.mp hh2]
      exact ⟨Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        by rw [hp₂_mon]; simp⟩
  · rcases Finset.mem_insert.mp hh₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hh₂ with rfl | h2
    · rfl
    · rw [Finset.mem_singleton.mp h2, hp₁_deg, hp₂_deg] at hdeg
      exfalso; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hdeg; simp at this
    · rw [Finset.mem_singleton.mp h1, hp₁_deg, hp₂_deg] at hdeg
      exfalso; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hdeg; simp at this
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]

end MonomialOrder

end
