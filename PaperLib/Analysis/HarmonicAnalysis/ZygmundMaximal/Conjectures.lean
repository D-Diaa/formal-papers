/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ZygmundMaximal.Defs

/-!
# The Dyadic Zygmund Conjecture and $k$-Wise Intersection Reindexing

This module states the canonical open-conjecture `Prop` predicate for the dyadic Zygmund maximal
operator in `ℝ^d` (`Fin d → ℝ`), together with combinatorial `Finset` reindexing equivalences,
unconditional base cases (`d < 2` and `d = 2`), and empty/singleton family benchmarks. All results
are proved unconditionally under standard Lean axioms.

1. **Dyadic Zygmund conjecture** (`PaperLib.MeasureTheory.ZygmundConjecture`): for `d ≥ 2` and any
   coordinatewise monotone function `Φ : (Fin (d - 1) → ℤ) → ℤ`, the geometric maximal
   operator associated to `MeasureTheory.zygmundFamily d Φ` is weak-type `ψ_{d - 2}(L)`.
2. **$k$-wise intersection `Finset` reindexing** (`PaperLib.MeasureTheory.kWiseFinsetEquiv`,
   `PaperLib.MeasureTheory.tsum_kWise_finset_eq`): canonical equivalence between `k`-element
   `Finset`s of the subtype `ℰ` and `k`-element `Finset`s of `β` contained in `ℰ`.
3. **Unconditional base cases and empty/singleton benchmarks**: vacuous `d < 2` case
   (`PaperLib.MeasureTheory.zygmundConjecture_of_lt_two`), the unconditional `d = 2` dyadic
   Zygmund theorem (`PaperLib.MeasureTheory.zygmundConjecture_two`), and exact evaluations on empty
   and singleton families (`PaperLib.MeasureTheory.isEtaSparse_empty`,
   `PaperLib.MeasureTheory.isEtaSparse_singleton`,
   `PaperLib.MeasureTheory.lintegral_ennrealExpPow_heightFn_empty`,
   `PaperLib.MeasureTheory.lintegral_ennrealExpPow_heightFn_singleton`,
   `PaperLib.MeasureTheory.tsum_kWise_empty`, `PaperLib.MeasureTheory.tsum_kWise_singleton_one`,
   `PaperLib.MeasureTheory.tsum_kWise_singleton_of_one_lt`).

## Main definitions

* `PaperLib.MeasureTheory.ZygmundConjecture`: open-conjecture predicate for the weak-type
  `ψ_{d - 2}(L)` inequality of the dyadic Zygmund maximal operator.
* `PaperLib.MeasureTheory.kWiseFinsetEquiv`: canonical equivalence between `k`-element `Finset`s
  of `ℰ` and `k`-element `Finset`s of `β` contained in `ℰ`.

## Main results

* `PaperLib.MeasureTheory.zygmundConjecture_iff`,
  `PaperLib.MeasureTheory.ZygmundConjecture.for_monotone`: characterization and specialization
  interface for `ZygmundConjecture`.
* `PaperLib.MeasureTheory.mem_kWiseFinsetEquiv_apply`,
  `PaperLib.MeasureTheory.mem_kWiseFinsetEquiv_symm_apply`,
  `PaperLib.MeasureTheory.tsum_kWise_finset_eq`: membership lemmas and reindexing identity for
  `k`-wise intersection sums.
* `PaperLib.MeasureTheory.zygmundConjecture_of_lt_two`,
  `PaperLib.MeasureTheory.isWeakTypePsi_zygmundFamily_two`,
  `PaperLib.MeasureTheory.zygmundConjecture_two`: unconditional `d < 2` and sharp `C = 1`,
  `d = 2` dyadic Zygmund theorems.
* `PaperLib.MeasureTheory.isEtaSparse_empty`, `PaperLib.MeasureTheory.isEtaSparse_singleton`,
  `PaperLib.MeasureTheory.lintegral_ennrealExpPow_heightFn_empty`,
  `PaperLib.MeasureTheory.tsum_kWise_empty`,
  `PaperLib.MeasureTheory.lintegral_ennrealExpPow_heightFn_singleton`,
  `PaperLib.MeasureTheory.tsum_kWise_singleton_one`,
  `PaperLib.MeasureTheory.tsum_kWise_singleton_of_one_lt`: exact sparsity, height-integral, and
  `k`-wise intersection benchmarks on empty and singleton families.

## References

* A. Zygmund (1967), Colloq. Math. **16**, 199–204.
* A. Córdoba (1979), Proc. Sympos. Pure Math., Amer. Math. Soc., 29–50.
* A. Córdoba and R. A. Fefferman, *A Geometric Proof of the Strong Maximal Theorem*, Ann. of Math.
  **102** (1975), `doi:10.2307/1970976`.
* C. Fefferman and E. M. Stein, *Some Maximal Inequalities*, Amer. J. Math. **93** (1971),
  `doi:10.2307/2373450`.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, `doi:10.1515/9781400883929`.
* J. Duoandikoetxea (trans. D. Cruz-Uribe), *Fourier Analysis*, Grad. Stud. Math. **29**,
  Amer. Math. Soc., 2000, `doi:10.1090/gsm/029`.

## Tags

dyadic Zygmund conjecture, maximal operator, Orlicz weak type, sparse family, k-wise intersection
-/

open Set Filter MeasureTheory Function
open scoped ENNReal

public section

namespace PaperLib.MeasureTheory

/-! ### 1. The Dyadic Zygmund Conjecture -/

section ZygmundConjecture

/-- **Dyadic Zygmund conjecture** in dimension `d`: for `d ≥ 2` and every coordinatewise monotone
scale-coupling function `Φ : (Fin (d - 1) → ℤ) → ℤ`, the geometric maximal operator associated to
`zygmundFamily d Φ` satisfies a weak-type `ψ_{d - 2}(L)` inequality with respect to Lebesgue
measure with some finite positive constant `C`. -/
@[expose]
def ZygmundConjecture (d : ℕ) : Prop :=
  2 ≤ d → ∀ Φ : (Fin (d - 1) → ℤ) → ℤ, Monotone Φ →
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ IsWeakTypePsi volume (zygmundFamily d Φ) (d - 2) C

/-- Characterization of `PaperLib.MeasureTheory.ZygmundConjecture`. -/
lemma zygmundConjecture_iff {d : ℕ} :
    ZygmundConjecture d ↔
      (2 ≤ d → ∀ Φ : (Fin (d - 1) → ℤ) → ℤ, Monotone Φ →
        ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ IsWeakTypePsi volume (zygmundFamily d Φ) (d - 2) C) :=
  Iff.rfl

/-- Instantiates `ZygmundConjecture d` on a coordinatewise monotone function `Φ` for `d ≥ 2`. -/
theorem ZygmundConjecture.for_monotone {d : ℕ} (h : ZygmundConjecture d) (hd : 2 ≤ d)
    (Φ : (Fin (d - 1) → ℤ) → ℤ) (hΦ : Monotone Φ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ IsWeakTypePsi volume (zygmundFamily d Φ) (d - 2) C :=
  h hd Φ hΦ

end ZygmundConjecture

/-! ### 2. `k`-Wise Intersection Finset Reindexing -/

section KWiseFinset

/-- Canonical equivalence between `k`-element `Finset`s of the subtype `ℰ` and `k`-element
`Finset`s of `β` whose underlying set is contained in `ℰ`. -/
@[expose]
def kWiseFinsetEquiv {β : Type*} (ℰ : Set β) (k : ℕ) :
    {F : Finset ℰ // F.card = k} ≃ {F : Finset β // (F : Set β) ⊆ ℰ ∧ F.card = k} where
  toFun F :=
    ⟨F.1.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ hR ↦ by
        obtain ⟨S, _, rfl⟩ := Finset.mem_map.1 hR
        exact S.2,
      by rw [Finset.card_map, F.2]⟩
  invFun F :=
    ⟨F.1.attach.map
        ⟨fun R : {x : β // x ∈ F.1} ↦ (⟨R.1, F.2.1 R.2⟩ : ℰ),
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : ℰ ↦ x.1) h)⟩,
      by rw [Finset.card_map, Finset.card_attach, F.2.2]⟩
  left_inv F := by
    refine Subtype.ext (Finset.ext fun S ↦ ?_)
    dsimp only
    constructor
    · intro hS
      obtain ⟨T, _, hTS⟩ := Finset.mem_map.1 hS
      obtain ⟨U, hU, hUT⟩ := Finset.mem_map.1 T.2
      have hUS : U = S := Subtype.ext (hUT.trans (congrArg (fun x : ℰ ↦ x.1) hTS))
      exact hUS ▸ hU
    · intro hS
      exact Finset.mem_map.2
        ⟨⟨S.1, Finset.mem_map.2 ⟨S, hS, rfl⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  right_inv F := by
    refine Subtype.ext (Finset.ext fun R ↦ ?_)
    dsimp only
    constructor
    · intro hR
      obtain ⟨S, hS, hSR⟩ := Finset.mem_map.1 hR
      obtain ⟨T, _, hTS⟩ := Finset.mem_map.1 hS
      have hTR : T.1 = R := (congrArg (fun x : ℰ ↦ x.1) hTS).trans hSR
      exact hTR ▸ T.2
    · intro hR
      exact Finset.mem_map.2 ⟨⟨R, F.2.1 hR⟩,
        Finset.mem_map.2 ⟨⟨R, hR⟩, Finset.mem_attach F.1 ⟨R, hR⟩, rfl⟩, rfl⟩

/-- Membership characterization for the forward image under `kWiseFinsetEquiv`. -/
theorem mem_kWiseFinsetEquiv_apply {β : Type*} {ℰ : Set β} {k : ℕ}
    {F : {F : Finset ℰ // F.card = k}} {R : β} :
    R ∈ (kWiseFinsetEquiv ℰ k F).1 ↔ ∃ hR : R ∈ ℰ, ⟨R, hR⟩ ∈ F.1 := by
  change R ∈ F.1.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ _
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨a, ha, hmem, haR⟩ ↦ haR ▸ ⟨ha, hmem⟩,
    fun ⟨hR, hmem⟩ ↦ ⟨R, hR, hmem, rfl⟩⟩

/-- Membership characterization for the inverse image under `kWiseFinsetEquiv`. -/
@[simp]
theorem mem_kWiseFinsetEquiv_symm_apply {β : Type*} {ℰ : Set β} {k : ℕ}
    {F : {F : Finset β // (F : Set β) ⊆ ℰ ∧ F.card = k}} {S : ℰ} :
    S ∈ ((kWiseFinsetEquiv ℰ k).symm F).1 ↔ S.1 ∈ F.1 := by
  change S ∈ F.1.attach.map
      ⟨fun R : {x : β // x ∈ F.1} ↦ (⟨R.1, F.2.1 R.2⟩ : ℰ), _⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, haS⟩ ↦ by cases haS; exact ha, fun hS ↦ ⟨S.1, hS, rfl⟩⟩

/-- Rewrites the `k`-wise intersection sum over `{F : Finset ℰ // F.card = k}` as a sum over
`{F : Finset (Set α) // (F : Set (Set α)) ⊆ ℰ ∧ F.card = k}`. -/
theorem tsum_kWise_finset_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ℰ : Set (Set α)) (k : ℕ) :
    (∑' F : {F : Finset ℰ // F.card = k}, μ (⋂ R ∈ F.1, R.1)) =
      ∑' F : {F : Finset (Set α) // (F : Set (Set α)) ⊆ ℰ ∧ F.card = k},
        μ (⋂ R ∈ F.1, R) := by
  rw [← (kWiseFinsetEquiv ℰ k).tsum_eq]
  refine tsum_congr fun F ↦ congrArg μ ?_
  ext x
  simp only [mem_iInter]
  change (∀ S ∈ F.1, x ∈ S.1) ↔ ∀ R ∈ F.1.map ⟨Subtype.val, Subtype.val_injective⟩, x ∈ R
  constructor
  · intro h R hR
    obtain ⟨S, hSF, rfl⟩ := Finset.mem_map.1 hR
    exact h S hSF
  · intro h S hSF
    exact h S.1 (Finset.mem_map.2 ⟨S, hSF, rfl⟩)

end KWiseFinset

/-! ### 3. Unconditional Base Cases and Empty/Singleton Benchmarks -/

section BaseCases

/-- `ZygmundConjecture d` holds vacuously for `d < 2`. -/
theorem zygmundConjecture_of_lt_two {d : ℕ} (hd : d < 2) : ZygmundConjecture d := by
  intro h2
  omega

private noncomputable def zygmundRect2 (Φ : (Fin 1 → ℤ) → ℤ) (k : ℤ) (m : Fin 2 → ℤ) :
    Set (Fin 2 → ℝ) :=
  dyadicRectangle (fun i ↦ if i.val < 1 then k else Φ (fun _ ↦ k)) m

private lemma mem_zygmundFamily_two {Φ : (Fin 1 → ℤ) → ℤ} {R : Set (Fin 2 → ℝ)} :
    R ∈ zygmundFamily 2 Φ ↔ ∃ k m, R = zygmundRect2 Φ k m := by
  rw [mem_zygmundFamily]
  constructor
  · rintro ⟨k, m, rfl⟩
    refine ⟨k 0, m, ?_⟩
    have hk : k = fun _ ↦ k 0 := by ext j; rw [Fin.fin_one_eq_zero j]
    dsimp only [zygmundRect2]
    congr 1
    ext i
    fin_cases i
    · rfl
    · rw [hk]
      dsimp only
      split_ifs with h
      · omega
      · rfl
  · rintro ⟨k, m, rfl⟩
    exact ⟨fun _ ↦ k, m, rfl⟩

private lemma dyadicRectangle_subset_iff {d : ℕ} {k₁ k₂ m₁ m₂ : Fin d → ℤ} :
    dyadicRectangle k₁ m₁ ⊆ dyadicRectangle k₂ m₂ ↔
      ∀ i : Fin d, dyadicCube1D (k₁ i) (m₁ i) ⊆ dyadicCube1D (k₂ i) (m₂ i) := by
  refine ⟨fun hsub i x hx ↦ ?_, fun hsub x hx ↦ mem_dyadicRectangle.2 fun i ↦
      hsub i (mem_dyadicRectangle.1 hx i)⟩
  have hex : ∀ j : Fin d, ∃ y : ℝ, y ∈ dyadicCube1D (k₁ j) (m₁ j) :=
    fun j ↦ dyadicCube1D_nonempty (k₁ j) (m₁ j)
  choose y hy using hex
  have hupd : Function.update y i x ∈ dyadicRectangle k₁ m₁ := by
    rw [mem_dyadicRectangle]
    intro j
    by_cases hj : j = i
    · subst hj
      simpa using hx
    · simpa [hj] using hy j
  simpa using mem_dyadicRectangle.1 (hsub hupd) i

private lemma dyadicCube1D_scale_le_of_subset {k₁ k₂ m₁ m₂ : ℤ}
    (hsub : dyadicCube1D k₁ m₁ ⊆ dyadicCube1D k₂ m₂) : k₁ ≤ k₂ := by
  have hvol : volume (dyadicCube1D k₁ m₁) ≤ volume (dyadicCube1D k₂ m₂) := measure_mono hsub
  rw [volume_dyadicCube1D, volume_dyadicCube1D,
    ENNReal.ofReal_le_ofReal_iff (zpow_nonneg zero_le_two k₂)] at hvol
  by_contra hlt
  push Not at hlt
  have hpow : (2 : ℝ) ^ k₂ < (2 : ℝ) ^ k₁ := zpow_lt_zpow_right₀ one_lt_two hlt
  exact (hpow.trans_le hvol).false

private lemma zygmundRect2_scale_le {Φ : (Fin 1 → ℤ) → ℤ} {k₁ k₂ : ℤ} {m₁ m₂ : Fin 2 → ℤ}
    (hsub : zygmundRect2 Φ k₁ m₁ ⊆ zygmundRect2 Φ k₂ m₂) : k₁ ≤ k₂ := by
  have h0 := dyadicRectangle_subset_iff.1 hsub 0
  simpa [zygmundRect2] using dyadicCube1D_scale_le_of_subset h0

private lemma zygmundRect2_eq_of_subset_same {Φ : (Fin 1 → ℤ) → ℤ} {k : ℤ} {m₁ m₂ : Fin 2 → ℤ}
    (hsub : zygmundRect2 Φ k m₁ ⊆ zygmundRect2 Φ k m₂) :
    zygmundRect2 Φ k m₁ = zygmundRect2 Φ k m₂ := by
  let s : Fin 2 → ℤ := fun i ↦ if i.val < 1 then k else Φ (fun _ ↦ k)
  have hm : m₁ = m₂ := by
    ext i
    have hi : dyadicCube1D (s i) (m₁ i) ⊆ dyadicCube1D (s i) (m₂ i) :=
      dyadicRectangle_subset_iff.1 hsub i
    have hnd : ¬ Disjoint (dyadicCube1D (s i) (m₁ i)) (dyadicCube1D (s i) (m₂ i)) := by
      intro hd
      have hne := dyadicCube1D_nonempty (s i) (m₁ i)
      exact hne.ne_empty (disjoint_self.1 (hd.mono_right hi))
    exact not_ne_iff.1 ((not_congr disjoint_dyadicCube1D).1 hnd)
  rw [hm]

private lemma volume_zygmundRect2 (Φ : (Fin 1 → ℤ) → ℤ) (k : ℤ) (m : Fin 2 → ℤ) :
    volume (zygmundRect2 Φ k m) = ENNReal.ofReal ((2 : ℝ) ^ k * (2 : ℝ) ^ (Φ fun _ ↦ k)) := by
  dsimp only [zygmundRect2]
  rw [volume_dyadicRectangle, Fin.prod_univ_two, ← ENNReal.ofReal_mul (zpow_nonneg zero_le_two _)]
  simp

private lemma volume_zygmundRect2_pos (Φ : (Fin 1 → ℤ) → ℤ) (k : ℤ) (m : Fin 2 → ℤ) :
    0 < volume (zygmundRect2 Φ k m) :=
  volume_dyadicRectangle_pos _ m

private lemma volume_zygmundRect2_ne_top (Φ : (Fin 1 → ℤ) → ℤ) (k : ℤ) (m : Fin 2 → ℤ) :
    volume (zygmundRect2 Φ k m) ≠ ⊤ :=
  volume_dyadicRectangle_ne_top _ m

private lemma zygmundFamily_two_dichotomy {Φ : (Fin 1 → ℤ) → ℤ} (hΦ : Monotone Φ)
    {R₁ R₂ : Set (Fin 2 → ℝ)} (h₁ : R₁ ∈ zygmundFamily 2 Φ) (h₂ : R₂ ∈ zygmundFamily 2 Φ) :
    R₁ ⊆ R₂ ∨ R₂ ⊆ R₁ ∨ Disjoint R₁ R₂ := by
  rcases mem_zygmundFamily_two.1 h₁ with ⟨k₁, m₁, rfl⟩
  rcases mem_zygmundFamily_two.1 h₂ with ⟨k₂, m₂, rfl⟩
  have hsub_of_le : ∀ {a b : ℤ} {ma mb : Fin 2 → ℤ}, a ≤ b →
      zygmundRect2 Φ a ma ⊆ zygmundRect2 Φ b mb ∨
        Disjoint (zygmundRect2 Φ a ma) (zygmundRect2 Φ b mb) := by
    intro a b ma mb hab
    have hPhi : Φ (fun _ ↦ a) ≤ Φ (fun _ ↦ b) := hΦ (fun _ ↦ hab)
    have hcoord : ∀ i : Fin 2,
        dyadicCube1D (if i.val < 1 then a else Φ (fun _ ↦ a)) (ma i) ⊆
          dyadicCube1D (if i.val < 1 then b else Φ (fun _ ↦ b)) (mb i) ∨
        Disjoint (dyadicCube1D (if i.val < 1 then a else Φ (fun _ ↦ a)) (ma i))
          (dyadicCube1D (if i.val < 1 then b else Φ (fun _ ↦ b)) (mb i)) := by
      intro i
      fin_cases i
      · exact dyadicCube1D_subset_or_disjoint hab (ma 0) (mb 0)
      · exact dyadicCube1D_subset_or_disjoint hPhi (ma 1) (mb 1)
    rcases hcoord 0 with h0 | h0
    · rcases hcoord 1 with h1 | h1
      · refine Or.inl (dyadicRectangle_subset_iff.2 fun i ↦ ?_)
        fin_cases i <;> assumption
      · refine Or.inr (Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_)
        exact Set.disjoint_left.1 h1 (mem_dyadicRectangle.1 hx₁ 1) (mem_dyadicRectangle.1 hx₂ 1)
    · refine Or.inr (Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_)
      exact Set.disjoint_left.1 h0 (mem_dyadicRectangle.1 hx₁ 0) (mem_dyadicRectangle.1 hx₂ 0)
  rcases le_total k₁ k₂ with h12 | h21
  · rcases hsub_of_le (ma := m₁) (mb := m₂) h12 with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj)
  · rcases hsub_of_le (ma := m₂) (mb := m₁) h21 with hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj.symm)

private lemma volume_le_setLIntegral_div_of_lt_setLAverage {α E : Type*}
    [MeasurableSpace α] [ENorm E] {μ : Measure α} {R : Set α} {f : α → E}
    {cLam : ℝ≥0∞} (hcLam0 : 0 < cLam) (hcLam_top : cLam ≠ ⊤)
    (hR0 : 0 < μ R) (hR_top : μ R ≠ ⊤)
    (havg : cLam < ⨍⁻ y in R, ‖f y‖ₑ ∂μ) :
    μ R ≤ (∫⁻ y in R, ‖f y‖ₑ ∂μ) / cLam := by
  have hle := havg.le
  rw [setLAverage_eq] at hle
  have hmul := mul_le_mul_left hle (μ R)
  rw [ENNReal.div_mul_cancel hR0.ne' hR_top] at hmul
  exact (ENNReal.le_div_iff_mul_le (Or.inl hcLam0.ne') (Or.inl hcLam_top)).2
    (mul_comm (μ R) cLam ▸ hmul)

private lemma exists_maximal_zygmundRect2 {Φ : (Fin 1 → ℤ) → ℤ} (hΦ : Monotone Φ)
    {f : (Fin 2 → ℝ) → ℝ} {cLam : ℝ≥0∞} (hcLam0 : 0 < cLam) (hcLam_top : cLam ≠ ⊤)
    (hI_top : ∫⁻ x, ‖f x‖ₑ ∂volume ≠ ⊤) {R₀ : Set (Fin 2 → ℝ)}
    (hR₀ : R₀ ∈ {R | R ∈ zygmundFamily 2 Φ ∧ cLam < ⨍⁻ y in R, ‖f y‖ₑ ∂volume}) :
    ∃ R_max ∈ {R | R ∈ {R | R ∈ zygmundFamily 2 Φ ∧ cLam < ⨍⁻ y in R, ‖f y‖ₑ ∂volume} ∧
        ∀ R' ∈ {R | R ∈ zygmundFamily 2 Φ ∧ cLam < ⨍⁻ y in R, ‖f y‖ₑ ∂volume},
          R ⊆ R' → R = R'},
      R₀ ⊆ R_max := by
  classical
  set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ∂volume
  let ℱ : Set (Set (Fin 2 → ℝ)) :=
    {R | R ∈ zygmundFamily 2 Φ ∧ cLam < ⨍⁻ y in R, ‖f y‖ₑ ∂volume}
  obtain ⟨k₀, m₀, rfl⟩ := mem_zygmundFamily_two.1 hR₀.1
  let R₀_set := zygmundRect2 Φ k₀ m₀
  have hscale_bound : ∀ k₁ m₁, zygmundRect2 Φ k₁ m₁ ∈ ℱ →
      R₀_set ⊆ zygmundRect2 Φ k₁ m₁ →
      k₀ ≤ k₁ ∧ (2 : ℝ) ^ k₁ * (2 : ℝ) ^ (Φ fun _ ↦ k₀) ≤ (I / cLam).toReal := by
    intro k₁ m₁ hR hsub
    have hk01 : k₀ ≤ k₁ := zygmundRect2_scale_le hsub
    have hPhi_le : Φ (fun _ ↦ k₀) ≤ Φ (fun _ ↦ k₁) := hΦ fun _ ↦ hk01
    have hvol_le : volume (zygmundRect2 Φ k₁ m₁) ≤ I / cLam :=
      (volume_le_setLIntegral_div_of_lt_setLAverage hcLam0 hcLam_top
        (volume_zygmundRect2_pos Φ k₁ m₁) (volume_zygmundRect2_ne_top Φ k₁ m₁) hR.2).trans
        (ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) cLam)
    have hvol_real := ENNReal.toReal_mono (ENNReal.div_ne_top hI_top hcLam0.ne') hvol_le
    rw [volume_zygmundRect2, ENNReal.toReal_ofReal
      (mul_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))] at hvol_real
    have hpow_le : (2 : ℝ) ^ (Φ fun _ ↦ k₀) ≤ (2 : ℝ) ^ (Φ fun _ ↦ k₁) :=
      zpow_le_zpow_right₀ one_le_two hPhi_le
    exact ⟨hk01, (mul_le_mul_of_nonneg_left hpow_le (zpow_nonneg zero_le_two k₁)).trans hvol_real⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((I / cLam).toReal / (2 : ℝ) ^ (Φ fun _ ↦ k₀))
  have hN_pow : (I / cLam).toReal / (2 : ℝ) ^ (Φ fun _ ↦ k₀) < (2 : ℝ) ^ (N : ℤ) := by
    have hnat : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hz : ((2 : ℝ) ^ (N : ℤ)) = (2 : ℝ) ^ N := by norm_cast
    rw [hz]
    exact hN.trans hnat
  let P : ℤ → Prop := fun k₁ ↦ ∃ m₁, zygmundRect2 Φ k₁ m₁ ∈ ℱ ∧ R₀_set ⊆ zygmundRect2 Φ k₁ m₁
  let S : Finset ℤ := (Finset.Icc k₀ (N : ℤ)).filter P
  have hP_lt : ∀ k₁, P k₁ → k₀ ≤ k₁ ∧ k₁ ≤ (N : ℤ) := by
    rintro k₁ ⟨m₁, hR, hsub⟩
    obtain ⟨hk01, htoReal⟩ := hscale_bound k₁ m₁ hR hsub
    refine ⟨hk01, ?_⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Φ fun _ ↦ k₀) := zpow_pos two_pos _
    have hlt2 : (2 : ℝ) ^ k₁ < (2 : ℝ) ^ (N : ℤ) :=
      ((le_div_iff₀ hpos).2 htoReal).trans_lt hN_pow
    exact (zpow_lt_zpow_iff_right₀ one_lt_two).1 hlt2 |>.le
  have hP_k₀ : P k₀ := ⟨m₀, hR₀, Subset.rfl⟩
  have hk₀_mem : k₀ ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, (hP_lt k₀ hP_k₀).2⟩, hP_k₀⟩
  let k_max : ℤ := S.max' ⟨k₀, hk₀_mem⟩
  obtain ⟨m_max, hR_max_ℱ, hR₀_sub⟩ := (Finset.mem_filter.1 (S.max'_mem ⟨k₀, hk₀_mem⟩)).2
  refine ⟨zygmundRect2 Φ k_max m_max, ⟨hR_max_ℱ, fun R' hR' hsub' ↦ ?_⟩, hR₀_sub⟩
  obtain ⟨k', m', rfl⟩ := mem_zygmundFamily_two.1 hR'.1
  have hP_k' : P k' := ⟨m', hR', hR₀_sub.trans hsub'⟩
  have hk'_mem : k' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (hP_lt k' hP_k'), hP_k'⟩
  have hkeq : k' = k_max := le_antisymm (Finset.le_max' S k' hk'_mem) (zygmundRect2_scale_le hsub')
  subst hkeq
  exact zygmundRect2_eq_of_subset_same hsub'

/-- **Sharp `d = 2` dyadic Zygmund theorem**: for every monotone `Φ : (Fin 1 → ℤ) → ℤ`, the
maximal operator of `zygmundFamily 2 Φ` satisfies the weak-type `(1, 1)` (`ψ_0(L)`) inequality
with explicit constant `1`, proved under standard Lean axioms. -/
theorem isWeakTypePsi_zygmundFamily_two (Φ : (Fin 1 → ℤ) → ℤ) (hΦ : Monotone Φ) :
    IsWeakTypePsi volume (zygmundFamily 2 Φ) 0 1 := by
  classical
  rw [isWeakTypePsi_iff]
  intro f hf lam hlam
  simp only [psiLog_exponent_zero, one_mul]
  set cLam : ℝ≥0∞ := ENNReal.ofReal lam
  have hcLam_pos : 0 < cLam := ENNReal.ofReal_pos.2 hlam
  have hcLam_ne_top : cLam ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Step 1: Handle the `‖f‖_{L¹} = ⊤` case immediately.
  by_cases hInt : (∫⁻ x, ‖f x‖ₑ ∂volume) = ⊤
  · have hrhs : ∫⁻ x, ‖f x‖ₑ / cLam ∂volume = ⊤ := by
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const _ hf.eNorm, hInt,
        ENNReal.top_mul (ENNReal.inv_ne_zero.2 hcLam_ne_top)]
    rw [hrhs]
    exact le_top
  -- Step 2: Select inclusion-maximal rectangles `ℳ ⊆ ℱ` covering the superlevel set.
  · let ℱ : Set (Set (Fin 2 → ℝ)) :=
      {R | R ∈ zygmundFamily 2 Φ ∧ cLam < ⨍⁻ y in R, ‖f y‖ₑ ∂volume}
    let ℳ : Set (Set (Fin 2 → ℝ)) :=
      {R | R ∈ ℱ ∧ ∀ R' ∈ ℱ, R ⊆ R' → R = R'}
    have hcov : {x | cLam < geometricMaximal volume (zygmundFamily 2 Φ) f x} ⊆ ⋃ R ∈ ℳ, R := by
      intro x hx
      rw [mem_ofPred_eq, geometricMaximal_def] at hx
      obtain ⟨R, hR⟩ := lt_iSup_iff.1 hx
      obtain ⟨hRz, hxR⟩ := lt_iSup_iff.1 hR
      have hx_in : x ∈ R := by
        by_contra hxn
        rw [indicator_of_notMem hxn] at hxR
        exact hxR.not_ge zero_le
      rw [indicator_of_mem hx_in] at hxR
      obtain ⟨R_max, hR_max_ℳ, hR_sub⟩ :=
        exists_maximal_zygmundRect2 hΦ hcLam_pos hcLam_ne_top hInt ⟨hRz, hxR⟩
      exact mem_biUnion hR_max_ℳ (hR_sub hx_in)
    have hℳ_sub : ℳ ⊆ dyadicRectangles 2 :=
      fun _ hR ↦ zygmundFamily_subset_dyadicRectangles 2 Φ hR.1.1
    have hℳ_count : ℳ.Countable := countable_subset_dyadicRectangles hℳ_sub
    have hℳ_meas : ∀ R ∈ ℳ, MeasurableSet R := fun R hR ↦ by
      obtain ⟨k, m, rfl⟩ := mem_dyadicRectangles.1 (hℳ_sub hR)
      exact measurableSet_dyadicRectangle k m
    have hℳ_disj : ℳ.PairwiseDisjoint id := by
      intro R₁ hR₁ R₂ hR₂ hne
      rcases zygmundFamily_two_dichotomy hΦ hR₁.1.1 hR₂.1.1 with h12 | h21 | hdisj
      · exact absurd (hR₁.2 R₂ hR₂.1 h12) hne
      · exact absurd (hR₂.2 R₁ hR₁.1 h21).symm hne
      · exact hdisj
    -- Step 3: Sum measures over the pairwise disjoint countable family `ℳ`.
    have hcount : Countable ℳ := hℳ_count.to_subtype
    have hp : Pairwise (Disjoint on fun R : ℳ ↦ R.1) :=
      fun R₁ R₂ hne ↦ hℳ_disj R₁.2 R₂.2 (fun h ↦ hne (Subtype.ext h))
    calc volume {x | cLam < geometricMaximal volume (zygmundFamily 2 Φ) f x}
        ≤ volume (⋃ R ∈ ℳ, R) := measure_mono hcov
      _ = ∑' R : ℳ, volume R.1 := by
          rw [biUnion_eq_iUnion, measure_iUnion hp fun R ↦ hℳ_meas R.1 R.2]
      _ ≤ ∑' R : ℳ, ∫⁻ y in R.1, ‖f y‖ₑ / cLam ∂volume := by
          refine tsum_le_tsum fun R ↦ ?_
          obtain ⟨k, m, hR_eq⟩ := mem_dyadicRectangles.1 (hℳ_sub R.2)
          have hvol_pos : 0 < volume R.1 := by rw [hR_eq]; exact volume_dyadicRectangle_pos k m
          have hvol_ne_top : volume R.1 ≠ ⊤ := by
            rw [hR_eq]; exact volume_dyadicRectangle_ne_top k m
          refine (volume_le_setLIntegral_div_of_lt_setLAverage hcLam_pos hcLam_ne_top
            hvol_pos hvol_ne_top R.2.1.2).trans_eq ?_
          simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const _ hf.eNorm]
      _ = ∫⁻ y in ⋃ R ∈ ℳ, R, ‖f y‖ₑ / cLam ∂volume := by
          rw [biUnion_eq_iUnion]
          exact (lintegral_iUnion (s := fun R : ℳ ↦ R.1)
            (fun R ↦ hℳ_meas R.1 R.2) hp (fun y ↦ ‖f y‖ₑ / cLam)).symm
      _ ≤ ∫⁻ y, ‖f y‖ₑ / cLam ∂volume := setLIntegral_le_lintegral _ _

/-- **Unconditional `d = 2` dyadic Zygmund theorem**: for every monotone `Φ : (Fin 1 → ℤ) → ℤ`,
the maximal operator of `zygmundFamily 2 Φ` satisfies `ZygmundConjecture 2` with constant `1`,
proved under standard Lean axioms. -/
theorem zygmundConjecture_two : ZygmundConjecture 2 :=
  fun _ Φ hΦ ↦ ⟨1, zero_lt_one, ENNReal.one_lt_top, isWeakTypePsi_zygmundFamily_two Φ hΦ⟩

/-! #### Empty and singleton family evaluations -/

/-- Every empty family is `η`-sparse for any measure `μ` and `η : ℝ≥0∞`. -/
theorem isEtaSparse_empty {α : Type*} [MeasurableSpace α] (μ : Measure α) (η : ℝ≥0∞) :
    IsEtaSparse μ η (∅ : Set (Set α)) := by
  rw [isEtaSparse_iff]
  refine ⟨fun R ↦ absurd R.2 (notMem_empty R.1),
    fun R ↦ absurd R.2 (notMem_empty R.1),
    fun R ↦ absurd R.2 (notMem_empty R.1),
    fun R _ ↦ absurd R.2 (notMem_empty R.1),
    fun R ↦ absurd R.2 (notMem_empty R.1)⟩

/-- For the empty family, the exponential-power integral of `heightFn ∅` over `shadow ∅` is `0`. -/
theorem lintegral_ennrealExpPow_heightFn_empty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c α_exp : ℝ) :
    ∫⁻ x in shadow (∅ : Set (Set α)),
        ennrealExpPow c α_exp (heightFn (∅ : Set (Set α)) x) ∂μ = 0 := by
  have hsh : shadow (∅ : Set (Set α)) = ∅ := by
    rw [shadow_def]
    simp
  rw [hsh, setLIntegral_empty]

/-- For the empty family and `1 ≤ k`, the `k`-wise intersection sum vanishes. -/
theorem tsum_kWise_empty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑' F : {F : Finset (∅ : Set (Set α)) // F.card = k}, μ (⋂ R ∈ F.1, R.1)) = 0 := by
  have hempty : IsEmpty {F : Finset (∅ : Set (Set α)) // F.card = k} := by
    refine ⟨fun F ↦ ?_⟩
    have hF0 : F.1 = ∅ := Finset.eq_empty_of_isEmpty F.1
    have hcard : F.1.card = 0 := by rw [hF0]; exact Finset.card_empty
    omega
  exact tsum_empty

/-- Every singleton family of a measurable set is `η`-sparse for `η ≤ 1`. -/
theorem isEtaSparse_singleton {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {η : ℝ≥0∞} (hη : η ≤ 1) {R : Set α} (hR : MeasurableSet R) :
    IsEtaSparse μ η ({R} : Set (Set α)) := by
  rw [isEtaSparse_iff]
  refine ⟨fun _ ↦ R, fun _ ↦ hR, fun S ↦ ?_, Subsingleton.pairwise, fun S ↦ ?_⟩
  · have hS : S.1 = R := S.2
    rw [hS]
  · have hS : S.1 = R := S.2
    rw [hS]
    exact mul_le_of_le_one_left' hη

private lemma shadow_singleton {α : Type*} (R : Set α) :
    shadow ({R} : Set (Set α)) = R := by
  rw [shadow_def]
  simp

private lemma heightFn_singleton {α : Type*} (R : Set α) (x : α) :
    heightFn ({R} : Set (Set α)) x = R.indicator (1 : α → ℝ≥0∞) x := by
  rw [heightFn_def]
  let r₀ : ({R} : Set (Set α)) := ⟨R, rfl⟩
  rw [tsum_eq_single r₀ fun S hS ↦ absurd (Subsingleton.elim S r₀) hS]

/-- Exact evaluation of the exponential-power integral of `heightFn {R}` over `shadow {R}` for
any measurable set `R`. -/
theorem lintegral_ennrealExpPow_heightFn_singleton {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c α_exp : ℝ) {R : Set α} (hR : MeasurableSet R) :
    ∫⁻ x in shadow ({R} : Set (Set α)),
        ennrealExpPow c α_exp (heightFn ({R} : Set (Set α)) x) ∂μ =
      ENNReal.ofReal (Real.exp c) * μ (shadow ({R} : Set (Set α))) := by
  rw [shadow_singleton]
  have hcongr : Set.EqOn
      (fun x ↦ ennrealExpPow c α_exp (heightFn ({R} : Set (Set α)) x))
      (fun _ ↦ ENNReal.ofReal (Real.exp c)) R := by
    intro x hx
    dsimp only
    rw [heightFn_singleton, indicator_of_mem hx, Pi.one_apply, ennrealExpPow_def]
    split_ifs with h
    · exact absurd h ENNReal.one_ne_top
    · rw [ENNReal.toReal_one, Real.one_rpow, mul_one]
  rw [setLIntegral_congr_fun hR hcongr, setLIntegral_const]

/-- For a singleton family `{R}`, the `1`-wise intersection sum equals `μ (shadow {R})`. -/
theorem tsum_kWise_singleton_one {α : Type*} [MeasurableSpace α] (μ : Measure α) (R : Set α) :
    (∑' F : {F : Finset ({R} : Set (Set α)) // F.card = 1}, μ (⋂ S ∈ F.1, S.1)) =
      μ (shadow ({R} : Set (Set α))) := by
  let F₀ : {F : Finset ({R} : Set (Set α)) // F.card = 1} :=
    ⟨{⟨R, rfl⟩}, Finset.card_singleton _⟩
  have huniq : ∀ F : {F : Finset ({R} : Set (Set α)) // F.card = 1}, F = F₀ := by
    intro F
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 F.2
    refine Subtype.ext (Finset.ext fun x ↦ ?_)
    have ha_eq : a = ⟨R, rfl⟩ := Subtype.ext a.2
    simp [F₀, ha, ha_eq]
  rw [tsum_eq_single F₀ fun F hF ↦ absurd (huniq F) hF, shadow_singleton]
  congr 1
  ext x
  simp [F₀]

/-- For a singleton family `{R}` and `1 < k`, the `k`-wise intersection sum vanishes. -/
theorem tsum_kWise_singleton_of_one_lt {α : Type*} [MeasurableSpace α] (μ : Measure α) (R : Set α)
    {k : ℕ} (hk : 1 < k) :
    (∑' F : {F : Finset ({R} : Set (Set α)) // F.card = k}, μ (⋂ S ∈ F.1, S.1)) = 0 := by
  have hempty : IsEmpty {F : Finset ({R} : Set (Set α)) // F.card = k} := by
    refine ⟨fun F ↦ ?_⟩
    have hcard : F.1.card ≤ 1 := by
      have hle : F.1.card ≤ Fintype.card ({R} : Set (Set α)) := F.1.card_le_univ
      have h1 : Fintype.card ({R} : Set (Set α)) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2
        inferInstance
      exact hle.trans h1
    omega
  exact tsum_empty

end BaseCases

end PaperLib.MeasureTheory

end
