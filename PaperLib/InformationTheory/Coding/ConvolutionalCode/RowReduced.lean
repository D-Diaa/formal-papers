module

public import PaperLib.InformationTheory.Coding.ConvolutionalCode.PolynomialVector
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FreeModule.PID

import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Row-Reduced Bases and Noncatastrophic Convolutional Codes

Row-reduced generator bases (`IsRowReduced`), Forney's predictable degree property, degree
invariants (`convInternalDegree`, `convMemory`), bounded-degree subspaces (`boundedDegSubmodule`),
and noncatastrophic convolutional codes (`IsNoncatastrophic`) over an arbitrary field `F`.

## Main declarations

* `PaperLib.InformationTheory.IsRowReduced`,
  `PaperLib.InformationTheory.isRowReduced_iff_predictableDegree`,
  `PaperLib.InformationTheory.isRowReduced_iff_predictableNatDegree`.
* `PaperLib.InformationTheory.exists_isRowReduced_basis`,
  `PaperLib.InformationTheory.exists_isConvGenMatrix_isRowReduced`,
  `PaperLib.InformationTheory.convInternalDegree`, `PaperLib.InformationTheory.convMemory`,
  `PaperLib.InformationTheory.boundedDegSubmodule`,
  `PaperLib.InformationTheory.finrank_boundedDegSubmodule_eq`.
* `PaperLib.InformationTheory.IsNoncatastrophic`,
  `PaperLib.InformationTheory.isNoncatastrophic_tfae`,
  `PaperLib.InformationTheory.IsNoncatastrophic.exists_rightInv_of_isConvGenMatrix`,
  `PaperLib.InformationTheory.IsNoncatastrophic.finrank_evalZeroSubmodule_eq`.
-/

public section

noncomputable section

open Polynomial Matrix

namespace PaperLib.InformationTheory

/-! ### Row-reduced bases and the predictable degree property -/

section RowReduced

variable {F : Type*} [Field F]

/-- A tuple `b : Fin k → (Fin n → F[X])` is **row-reduced** when its rows are
`F[X]`-linearly independent and their leading-coefficient vectors are `F`-linearly independent. -/
@[expose]
def IsRowReduced {k n : ℕ} (b : Fin k → (Fin n → F[X])) : Prop :=
  LinearIndependent F[X] b ∧ LinearIndependent F (fun i ↦ leadingCoeffVec (b i))

theorem isRowReduced_def {k n : ℕ} (b : Fin k → (Fin n → F[X])) : IsRowReduced b ↔
    LinearIndependent F[X] b ∧ LinearIndependent F (fun i ↦ leadingCoeffVec (b i)) := Iff.rfl

theorem IsRowReduced.linearIndependent {k n : ℕ} {b : Fin k → (Fin n → F[X])}
    (hb : IsRowReduced b) : LinearIndependent F[X] b := hb.1

theorem IsRowReduced.linearIndependent_leadingCoeffVec {k n : ℕ} {b : Fin k → (Fin n → F[X])}
    (hb : IsRowReduced b) : LinearIndependent F (fun i ↦ leadingCoeffVec (b i)) := hb.2

theorem IsRowReduced.ne_zero {k n : ℕ} {b : Fin k → (Fin n → F[X])}
    (hb : IsRowReduced b) (i : Fin k) : b i ≠ 0 := hb.1.ne_zero i

theorem IsRowReduced.leadingCoeffVec_ne_zero {k n : ℕ} {b : Fin k → (Fin n → F[X])}
    (hb : IsRowReduced b) (i : Fin k) : leadingCoeffVec (b i) ≠ 0 := hb.2.ne_zero i

@[simp] theorem isRowReduced_empty {n : ℕ} (b : Fin 0 → (Fin n → F[X])) : IsRowReduced b :=
  ⟨linearIndependent_empty_type, linearIndependent_empty_type⟩

theorem IsRowReduced.comp_equiv {k₁ k₂ n : ℕ} {b : Fin k₁ → (Fin n → F[X])}
    (hb : IsRowReduced b) (e : Fin k₂ ≃ Fin k₁) : IsRowReduced (b ∘ e) :=
  ⟨hb.1.comp e e.injective, hb.2.comp e e.injective⟩

private lemma polyVecNatDegree_sum_le_and_coeff {k n : ℕ} [DecidableEq F]
    (b : Fin k → (Fin n → F[X])) (u : Fin k → F[X]) {M : ℕ}
    (hM : ∀ i, u i ≠ 0 → (u i).natDegree + polyVecNatDegree (b i) ≤ M) :
    polyVecNatDegree (∑ i, u i • b i) ≤ M ∧
      polyVecCoeff (∑ i, u i • b i) M = ∑ i, (if b i = 0 then 0 else
        (u i).coeff (M - polyVecNatDegree (b i)) • leadingCoeffVec (b i)) := by
  refine ⟨?_, ?_⟩
  · rw [polyVecNatDegree_le_iff]; intro ℓ; rw [Finset.sum_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    by_cases hui : u i = 0
    · simp [hui]
    · exact (natDegree_mul_le).trans
        ((Nat.add_le_add_left (natDegree_le_polyVecNatDegree (b i) ℓ) _).trans (hM i hui))
  · change polyVecCoeffLinearMap F (Fin n) M (∑ i, u i • b i) = _
    rw [map_sum (polyVecCoeffLinearMap F (Fin n) M)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [polyVecCoeffLinearMap_apply]
    by_cases hbi : b i = 0
    · simp [hbi]
    · simp only [hbi, ↓reduceIte]; by_cases hui : u i = 0
      · simp [hui]
      · have hle := hM i hui
        have hsub : M - polyVecNatDegree (b i) + polyVecNatDegree (b i) = M :=
          Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) hle)
        ext ℓ; simp only [polyVecCoeff_apply, Pi.smul_apply, smul_eq_mul, leadingCoeffVec_def]
        rw [← hsub, coeff_mul_add_eq_of_natDegree_le (Nat.le_sub_of_add_le hle)
          (natDegree_le_polyVecNatDegree (b i) ℓ), hsub]

private lemma exists_max_natDegree_mem {k n : ℕ} [DecidableEq F]
    (b : Fin k → (Fin n → F[X])) {u : Fin k → F[X]} (hu : u ≠ 0) :
    ∃ i₁, u i₁ ≠ 0 ∧ (u i₁).natDegree + polyVecNatDegree (b i₁) =
      Finset.univ.sup fun i ↦ if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := not_forall.mp (fun h ↦ hu (_root_.funext h))
  let f : Fin k → ℕ := fun i ↦ if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ f
  by_cases hui₁ : u i₁ = 0
  · have hM0 : Finset.univ.sup f = 0 := by rw [hi₁]; simp [f, hui₁]
    have hle : f i₀ ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i₀)
    simp only [f, hi₀, ↓reduceIte, hM0, nonpos_iff_eq_zero] at hle
    exact ⟨i₀, hi₀, hle.trans hM0.symm⟩
  · exact ⟨i₁, hui₁, by simpa [f, hui₁] using hi₁.symm⟩

private lemma polyVecCoeff_sum_ne_zero_of_linearIndependent {k n : ℕ} [DecidableEq F]
    {b : Fin k → (Fin n → F[X])} (hli : LinearIndependent F (fun i ↦ leadingCoeffVec (b i)))
    {u : Fin k → F[X]} (hu : u ≠ 0) :
    polyVecCoeff (∑ i, u i • b i) (Finset.univ.sup fun i ↦
      if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i)) ≠ 0 := by
  let f : Fin k → ℕ := fun i ↦ if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i)
  obtain ⟨i₁, hui₁, hMeq⟩ := exists_max_natDegree_mem b hu
  have hM : ∀ i, u i ≠ 0 → (u i).natDegree + polyVecNatDegree (b i) ≤ Finset.univ.sup f :=
    fun i hui ↦ by
      simpa [f, hui] using (Finset.le_sup (Finset.mem_univ i) : f i ≤ Finset.univ.sup f)
  have hcoeff := (polyVecNatDegree_sum_le_and_coeff b u hM).2
  have hbi_ne : ∀ i, b i ≠ 0 := fun i h0 ↦ hli.ne_zero i (by rw [h0, leadingCoeffVec_zero])
  intro h0; change polyVecCoeff (∑ i, u i • b i) (Finset.univ.sup f) = 0 at h0; rw [h0] at hcoeff
  have hsum_zero : ∑ i,
      (u i).coeff (Finset.univ.sup f - polyVecNatDegree (b i)) • leadingCoeffVec (b i) = 0 := by
    symm; exact hcoeff.trans (Finset.sum_congr rfl fun i _ ↦ by simp [hbi_ne i])
  have hc₁ := (Fintype.linearIndependent_iff.mp hli) _ hsum_zero i₁
  change (u i₁).coeff (Finset.univ.sup f - polyVecNatDegree (b i₁)) = 0 at hc₁
  change (u i₁).natDegree + polyVecNatDegree (b i₁) = Finset.univ.sup f at hMeq
  rw [← hMeq, Nat.add_sub_cancel] at hc₁; exact hui₁ (leadingCoeff_eq_zero.mp hc₁)

/-- Linear independence of the leading-coefficient vectors over `F` alone implies `IsRowReduced`. -/
theorem isRowReduced_of_linearIndependent_leadingCoeffVec {k n : ℕ}
    {b : Fin k → (Fin n → F[X])} (hli : LinearIndependent F (fun i ↦ leadingCoeffVec (b i))) :
    IsRowReduced b := by
  classical
  refine ⟨?_, hli⟩; rw [Fintype.linearIndependent_iff]; intro u hu; by_contra hu0
  have hne := polyVecCoeff_sum_ne_zero_of_linearIndependent hli (fun h ↦ hu0 (congr_fun h))
  rw [hu, polyVecCoeff_zero] at hne; exact hne rfl

/-- For a row-reduced tuple `b`, the natural degree of `∑ i, u i • b i` equals the maximum of
`(u i).natDegree + polyVecNatDegree (b i)` over active indices `u i ≠ 0`. -/
theorem IsRowReduced.polyVecNatDegree_sum [DecidableEq F] {k n : ℕ}
    {b : Fin k → (Fin n → F[X])} (hb : IsRowReduced b) (u : Fin k → F[X]) :
    polyVecNatDegree (∑ i, u i • b i) =
      Finset.univ.sup fun i ↦ if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i) := by
  by_cases hu : u = 0
  · subst hu; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, polyVecNatDegree_zero,
      ↓reduceIte]; exact (Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)).symm
  let f : Fin k → ℕ := fun i ↦ if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i)
  have hM : ∀ i, u i ≠ 0 → (u i).natDegree + polyVecNatDegree (b i) ≤ Finset.univ.sup f :=
    fun i hui ↦ by
      simpa [f, hui] using (Finset.le_sup (Finset.mem_univ i) : f i ≤ Finset.univ.sup f)
  refine le_antisymm (polyVecNatDegree_sum_le_and_coeff b u hM).1 ?_
  by_contra hlt; exact polyVecCoeff_sum_ne_zero_of_linearIndependent hb.2 hu
    (polyVecCoeff_eq_zero_of_natDegree_lt (lt_of_not_ge hlt))

/-- For a row-reduced tuple `b`, the `WithBot ℕ`-degree of `∑ i, u i • b i` equals
`Finset.univ.sup fun i ↦ (u i).degree + polyVecDegree (b i)`. -/
theorem IsRowReduced.polyVecDegree_sum {k n : ℕ} {b : Fin k → (Fin n → F[X])}
    (hb : IsRowReduced b) (u : Fin k → F[X]) :
    polyVecDegree (∑ i, u i • b i) =
      Finset.univ.sup fun i ↦ (u i).degree + polyVecDegree (b i) := by
  classical
  by_cases hu : u = 0
  · subst hu; simp
  have hsum_ne : ∑ i, u i • b i ≠ 0 :=
    fun h0 ↦ hu (_root_.funext ((Fintype.linearIndependent_iff.mp hb.1) u h0))
  rw [polyVecDegree_eq_natCast_of_ne_zero hsum_ne, hb.polyVecNatDegree_sum u]
  obtain ⟨i₁, hui₁, hMeq⟩ := exists_max_natDegree_mem b hu
  let f : Fin k → ℕ := fun i ↦ if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i)
  apply le_antisymm
  · change ((Finset.univ.sup f : ℕ) : WithBot ℕ) ≤ _
    rw [← hMeq, Nat.cast_add, ← degree_eq_natDegree hui₁,
      ← polyVecDegree_eq_natCast_of_ne_zero (hb.ne_zero i₁)]
    exact Finset.le_sup (f := fun i ↦ (u i).degree + polyVecDegree (b i)) (Finset.mem_univ i₁)
  · refine Finset.sup_le fun i _ ↦ ?_; by_cases hui : u i = 0
    · simp [hui]
    · rw [degree_eq_natDegree hui, polyVecDegree_eq_natCast_of_ne_zero (hb.ne_zero i),
        ← Nat.cast_add, Nat.cast_le]
      simpa [f, hui] using (Finset.le_sup (Finset.mem_univ i) : f i ≤ Finset.univ.sup f)

private lemma exists_natDegree_lt_of_leadingCoeff_sum_eq_zero {k n : ℕ}
    {b : Fin k → (Fin n → F[X])} (hne : ∀ i, b i ≠ 0) {a : Fin k → F}
    (ha : ∑ i, a i • leadingCoeffVec (b i) = 0) (ha0 : a ≠ 0) :
    ∃ (d : ℕ) (u : Fin k → F[X]),
      (∃ i₀, u i₀ ≠ 0 ∧ (u i₀).natDegree + polyVecNatDegree (b i₀) = d + 1) ∧
      (∀ i, u i ≠ 0 → (u i).natDegree + polyVecNatDegree (b i) = d + 1) ∧
      polyVecNatDegree (∑ i, u i • b i) ≤ d := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := not_forall.mp (fun h ↦ ha0 (_root_.funext h))
  let f : Fin k → ℕ := fun i ↦ if a i = 0 then 0 else polyVecNatDegree (b i)
  let d : ℕ := Finset.univ.sup f
  have hle_d : ∀ i, a i ≠ 0 → polyVecNatDegree (b i) ≤ d := fun i hai ↦ by
    simpa [f, hai] using (Finset.le_sup (Finset.mem_univ i) : f i ≤ Finset.univ.sup f)
  let v : Fin k → F[X] := fun i ↦
    if a i = 0 then 0 else Polynomial.C (a i) * (X : F[X]) ^ (d - polyVecNatDegree (b i))
  let u : Fin k → F[X] := fun i ↦ (X : F[X]) * v i
  have hv_ne : ∀ i, v i ≠ 0 ↔ a i ≠ 0 := fun i ↦ by
    by_cases hai : a i = 0 <;> simp [v, hai, X_ne_zero]
  have hu_ne : ∀ i, u i ≠ 0 ↔ a i ≠ 0 := fun i ↦ by rw [← hv_ne i]; simp [u, X_ne_zero]
  have hv_le : ∀ i, v i ≠ 0 → (v i).natDegree + polyVecNatDegree (b i) ≤ d := fun i hvi ↦ by
    have hai := (hv_ne i).mp hvi; have hle := hle_d i hai
    have hvd : (v i).natDegree ≤ d - polyVecNatDegree (b i) := by
      simp only [v, hai, ↓reduceIte]
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
    omega
  have hu_deg : ∀ i, u i ≠ 0 → (u i).natDegree + polyVecNatDegree (b i) = d + 1 := fun i hui ↦ by
    have hai := (hu_ne i).mp hui; have hvi := (hv_ne i).mpr hai; have hle := hle_d i hai
    have hvdeg : (v i).natDegree = d - polyVecNatDegree (b i) := by
      simp only [v, hai, ↓reduceIte]; rw [natDegree_C_mul hai, natDegree_X_pow]
    rw [show u i = v i * (X : F[X]) from mul_comm _ (v i), natDegree_mul_X hvi, hvdeg]; omega
  let c' : Fin n → F[X] := ∑ i, v i • b i
  have hc : ∑ i, u i • b i = (X : F[X]) • c' := by simp only [u, mul_smul, ← Finset.smul_sum]; rfl
  obtain ⟨hc'_deg, hc'_coeff⟩ := polyVecNatDegree_sum_le_and_coeff b v hv_le
  have hc'_zero : polyVecCoeff c' d = 0 := by
    rw [hc'_coeff, ← ha]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [hne i, ↓reduceIte]
    by_cases hai : a i = 0
    · simp [v, hai]
    · simp only [v, hai, ↓reduceIte]; rw [mul_comm, coeff_X_pow_mul']; simp
  refine ⟨d, u, ⟨i₀, (hu_ne i₀).mpr hi₀, hu_deg i₀ ((hu_ne i₀).mpr hi₀)⟩, hu_deg, ?_⟩
  rw [hc, polyVecNatDegree_le_iff]; intro ℓ; rw [Pi.smul_apply, smul_eq_mul]
  by_cases hc'ℓ : c' ℓ = 0
  · simp [hc'ℓ]
  · have hltℓ : (c' ℓ).natDegree < d := lt_of_le_of_ne
      (hc'_deg.trans' (natDegree_le_polyVecNatDegree c' ℓ)) fun heq ↦ hc'ℓ
        (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, heq]; exact congr_fun hc'_zero ℓ))
    rw [mul_comm, natDegree_mul_X hc'ℓ]; omega

/-- **Predictable degree property** (`WithBot ℕ` formulation): `b : Fin k → (Fin n → F[X])` is
row-reduced iff its rows are `F[X]`-linearly independent and
`polyVecDegree (∑ i, u i • b i) = Finset.univ.sup fun i ↦ (u i).degree + polyVecDegree (b i)`. -/
theorem isRowReduced_iff_predictableDegree {k n : ℕ} (b : Fin k → (Fin n → F[X])) :
    IsRowReduced b ↔ LinearIndependent F[X] b ∧ ∀ u : Fin k → F[X],
      polyVecDegree (∑ i, u i • b i) =
        Finset.univ.sup fun i ↦ (u i).degree + polyVecDegree (b i) := by
  classical
  refine ⟨fun hb ↦ ⟨hb.1, hb.polyVecDegree_sum⟩, fun ⟨hli, hpred⟩ ↦ ⟨hli, ?_⟩⟩
  rw [Fintype.linearIndependent_iff]; intro a ha; by_contra ha0
  obtain ⟨d, u, ⟨i₀, hui₀, hu_eq₀⟩, hu_deg, hLHS⟩ :=
    exists_natDegree_lt_of_leadingCoeff_sum_eq_zero hli.ne_zero ha (fun h ↦ ha0 (congr_fun h))
  have hRHS : (Finset.univ.sup fun i ↦ (u i).degree + polyVecDegree (b i)) =
      ((d + 1 : ℕ) : WithBot ℕ) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_; by_cases hui : u i = 0
      · simp [hui]
      · rw [degree_eq_natDegree hui, polyVecDegree_eq_natCast_of_ne_zero (hli.ne_zero i),
          ← Nat.cast_add, hu_deg i hui]
    · calc ((d + 1 : ℕ) : WithBot ℕ)
          = (((u i₀).natDegree + polyVecNatDegree (b i₀) : ℕ) : WithBot ℕ) := by rw [hu_eq₀]
        _ = (u i₀).degree + polyVecDegree (b i₀) := by
            rw [Nat.cast_add, ← degree_eq_natDegree hui₀,
              ← polyVecDegree_eq_natCast_of_ne_zero (hli.ne_zero i₀)]
        _ ≤ Finset.univ.sup fun i ↦ (u i).degree + polyVecDegree (b i) :=
            Finset.le_sup (f := fun i ↦ (u i).degree + polyVecDegree (b i)) (Finset.mem_univ i₀)
  have hLHS_deg : polyVecDegree (∑ i, u i • b i) ≤ (d : WithBot ℕ) := by
    by_cases h0 : ∑ i, u i • b i = 0
    · simp [h0]
    · rw [polyVecDegree_eq_natCast_of_ne_zero h0, Nat.cast_le]; exact hLHS
  exact absurd (Nat.cast_le.mp (hRHS ▸ (hpred u) ▸ hLHS_deg)) (by omega)

/-- Predictable degree property (`ℕ` formulation via `polyVecNatDegree`). -/
theorem isRowReduced_iff_predictableNatDegree [DecidableEq F] {k n : ℕ}
    (b : Fin k → (Fin n → F[X])) :
    IsRowReduced b ↔ ∀ u : Fin k → F[X], polyVecNatDegree (∑ i, u i • b i) =
      Finset.univ.sup fun i ↦
        if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i) := by
  refine ⟨fun hb u ↦ hb.polyVecNatDegree_sum u, fun hnat ↦ ?_⟩
  have hne : ∀ i, b i ≠ 0 := fun i h0 ↦ by
    let e : Fin k → F[X] := Pi.single i X
    have hL : (∑ j, e j • b j) = 0 := (Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [e, Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp [e, h0])
    let g : Fin k → ℕ := fun j ↦ if e j = 0 then 0 else (e j).natDegree + polyVecNatDegree (b j)
    have hR : 1 ≤ Finset.univ.sup g := by
      simpa [g, e, h0] using (Finset.le_sup (Finset.mem_univ i) : g i ≤ Finset.univ.sup g)
    have h0' : 0 = Finset.univ.sup g := by simpa [hL, polyVecNatDegree_zero] using hnat e
    omega
  refine isRowReduced_of_linearIndependent_leadingCoeffVec ?_
  rw [Fintype.linearIndependent_iff]; intro a ha; by_contra ha0
  obtain ⟨d, u, ⟨i₀, hui₀, hu_eq₀⟩, _, hLHS⟩ :=
    exists_natDegree_lt_of_leadingCoeff_sum_eq_zero hne ha (fun h ↦ ha0 (congr_fun h))
  let g : Fin k → ℕ := fun i ↦ if u i = 0 then 0 else (u i).natDegree + polyVecNatDegree (b i)
  have hRHS : d + 1 ≤ Finset.univ.sup g := by
    simpa [g, hui₀, hu_eq₀] using (Finset.le_sup (Finset.mem_univ i₀) : g i₀ ≤ Finset.univ.sup g)
  have hnat_u : polyVecNatDegree (∑ i, u i • b i) = Finset.univ.sup g := by convert hnat u
  rw [hnat_u] at hLHS; omega

end RowReduced

/-! ### Existence of row-reduced bases and degree invariants -/

section DegreeInvariants

variable {F : Type*} [Field F]

private lemma exists_lt_sum_natDegree_of_not_isRowReduced {k n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} {b : Fin k → (Fin n → F[X])}
    (hli : LinearIndependent F[X] b) (hspan : Submodule.span F[X] (Set.range b) = C)
    (hnrr : ¬ IsRowReduced b) :
    ∃ b' : Fin k → (Fin n → F[X]), LinearIndependent F[X] b' ∧
      Submodule.span F[X] (Set.range b') = C ∧
      ∑ i, polyVecNatDegree (b' i) < ∑ i, polyVecNatDegree (b i) := by
  classical
  have hnot : ¬ LinearIndependent F (fun i ↦ leadingCoeffVec (b i)) := fun h ↦ hnrr ⟨hli, h⟩
  rw [Fintype.linearIndependent_iff] at hnot; push Not at hnot
  obtain ⟨a, ha_sum, i₁, hi₁⟩ := hnot
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ a i ≠ 0
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i ↦ polyVecNatDegree (b i))
    ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
  have hai₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2; let d₀ : ℕ := polyVecNatDegree (b i₀)
  let q : Fin k → F[X] := fun j ↦ Polynomial.C ((a i₀)⁻¹ * a j) * X ^ (d₀ - polyVecNatDegree (b j))
  let w : Fin n → F[X] := ∑ j ∈ S.erase i₀, q j • b j
  let b' : Fin k → (Fin n → F[X]) := fun i ↦ if i = i₀ then b i₀ + w else b i
  have hli' : LinearIndependent F[X] b' := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : ∑ i, (c i + if i ∈ S.erase i₀ then c i₀ * q i else 0) • b i = 0 := by
      simp_rw [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, ← Finset.sum_filter]
      rw [show Finset.univ.filter (fun i ↦ i ∈ S.erase i₀) = S.erase i₀ from by ext i; simp]
      have h1 : ∀ i, c i • b' i = c i • b i + if i = i₀ then c i₀ • w else 0 := fun i ↦ by
        by_cases hii₀ : i = i₀ <;> simp [b', hii₀, smul_add]
      simpa [h1, Finset.sum_add_distrib, w, Finset.smul_sum, mul_smul] using hc
    have hzero := (Fintype.linearIndependent_iff.mp hli) _ hsum
    have hci₀ : c i₀ = 0 := by simpa using hzero i₀
    intro i; have hi := hzero i; rw [hci₀] at hi; simpa using hi
  have hspan' : Submodule.span F[X] (Set.range b') = C := by
    rw [← hspan]; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; by_cases hii₀ : i = i₀
      · subst hii₀; simp only [b', ↓reduceIte]
        exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self i))
          (Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))
      · simp only [b', hii₀, ↓reduceIte]; exact Submodule.subset_span (Set.mem_range_self i)
    · rintro _ ⟨j, rfl⟩; by_cases hji₀ : j = i₀
      · subst hji₀
        have hbi₀ : b j = b' j - ∑ m ∈ S.erase j, q m • b' m := by
          have hsum : ∑ m ∈ S.erase j, q m • b' m = w :=
            Finset.sum_congr rfl fun m hm ↦ by simp [b', Finset.ne_of_mem_erase hm]
          rw [hsum]; simp [b']
        rw [hbi₀]; exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self j))
          (Submodule.sum_mem _ fun m _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self m)))
      · rw [show b j = b' j by simp [b', hji₀]]; exact Submodule.subset_span (Set.mem_range_self j)
  have hcoeff_d₀ : polyVecCoeff (b i₀ + w) d₀ = 0 := by
    ext ℓ; simp only [polyVecCoeff_apply, Pi.add_apply, w, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, finsetSum_coeff, coeff_add, Pi.zero_apply]
    have hq_term : ∀ j ∈ S.erase i₀,
        (q j * b j ℓ).coeff d₀ = (a i₀)⁻¹ * a j * leadingCoeffVec (b j) ℓ := fun j hj ↦ by
      have hsub : (d₀ - polyVecNatDegree (b j)) + polyVecNatDegree (b j) = d₀ :=
        Nat.sub_add_cancel (hi₀_max j (Finset.erase_subset i₀ S hj))
      rw [← hsub, coeff_mul_add_eq_of_natDegree_le
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
        (natDegree_le_polyVecNatDegree (b j) ℓ)]
      simp only [coeff_C_mul_X_pow, ↓reduceIte, leadingCoeffVec_def, polyVecCoeff_apply]
    calc (b i₀ ℓ).coeff d₀ + ∑ j ∈ S.erase i₀, (q j * b j ℓ).coeff d₀
        = leadingCoeffVec (b i₀) ℓ +
            ∑ j ∈ S.erase i₀, (a i₀)⁻¹ * a j * leadingCoeffVec (b j) ℓ := by
              rw [leadingCoeffVec_def, polyVecCoeff_apply, Finset.sum_congr rfl hq_term]
      _ = (a i₀)⁻¹ * (a i₀ * leadingCoeffVec (b i₀) ℓ +
            ∑ j ∈ S.erase i₀, a j * leadingCoeffVec (b j) ℓ) := by
              rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hai₀, one_mul, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (a i₀)⁻¹ * ∑ j ∈ S, a j * leadingCoeffVec (b j) ℓ := by
            rw [Finset.add_sum_erase S (fun j ↦ a j * leadingCoeffVec (b j) ℓ) hi₀S]
      _ = (a i₀)⁻¹ * ∑ j : Fin k, a j * leadingCoeffVec (b j) ℓ := by
            congr 1; exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
              simp [not_not.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)]
      _ = 0 := by
            have hsumℓ : (∑ j : Fin k, a j * leadingCoeffVec (b j) ℓ) = 0 := by
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun ha_sum ℓ
            simp [hsumℓ]
  have hle_d₀ : polyVecNatDegree (b' i₀) ≤ d₀ := by
    simp only [b', ↓reduceIte, polyVecNatDegree_le_iff]; intro ℓ; rw [Pi.add_apply]
    refine (natDegree_add_le _ _).trans (max_le (natDegree_le_polyVecNatDegree (b i₀) ℓ) ?_)
    dsimp only [w]; rw [Finset.sum_apply]; refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hjd := hi₀_max j (Finset.erase_subset i₀ S hj)
    have hqle : (q j).natDegree ≤ d₀ - polyVecNatDegree (b j) :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
    exact (natDegree_mul_le).trans
      (by have := Nat.add_le_add hqle (natDegree_le_polyVecNatDegree (b j) ℓ); omega)
  have hd₀_pos : 0 < d₀ := by
    by_contra hd0; have hd0' : d₀ = 0 := Nat.eq_zero_of_not_pos hd0
    exact hli'.ne_zero i₀ (funext fun ℓ ↦ by
      have hdegℓ := Nat.eq_zero_of_le_zero
        (hd0' ▸ hle_d₀.trans' (natDegree_le_polyVecNatDegree (b' i₀) ℓ))
      have hc0 : (b' i₀ ℓ).coeff 0 = 0 := by
        simpa [b', hd0', polyVecCoeff_apply] using congr_fun hcoeff_d₀ ℓ
      rw [eq_C_of_natDegree_eq_zero hdegℓ, hc0, map_zero]; rfl)
  have hdeg_lt : polyVecNatDegree (b' i₀) < polyVecNatDegree (b i₀) := by
    change polyVecNatDegree (b' i₀) < d₀; rw [polyVecNatDegree_le_iff] at hle_d₀
    rw [polyVecNatDegree_def]
    refine (Finset.sup_lt_iff hd₀_pos).mpr fun ℓ _ ↦ lt_of_le_of_ne (hle_d₀ ℓ) fun heq ↦ ?_
    have h0 : b' i₀ ℓ = 0 := leadingCoeff_eq_zero.mp (by
      rw [leadingCoeff, heq]; simpa [b', polyVecCoeff_apply] using congr_fun hcoeff_d₀ ℓ)
    rw [h0, natDegree_zero] at heq; exact hd₀_pos.ne heq
  refine ⟨b', hli', hspan', Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hdeg_lt⟩⟩
  by_cases hii₀ : i = i₀
  · subst hii₀; exact hdeg_lt.le
  · simp [b', hii₀]

/-- Every convolutional code `C : Submodule F[X] (Fin n → F[X])` admits a row-reduced
`F[X]`-basis indexed by `Fin (convRank C)`. -/
theorem exists_isRowReduced_basis {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    ∃ b : Fin (convRank C) → (Fin n → F[X]),
      Submodule.span F[X] (Set.range b) = C ∧ IsRowReduced b := by
  classical
  let P : ℕ → Prop := fun d ↦ ∃ b : Fin (convRank C) → (Fin n → F[X]),
    LinearIndependent F[X] b ∧ Submodule.span F[X] (Set.range b) = C ∧
      ∑ i, polyVecNatDegree (b i) = d
  have hP : ∃ d, P d := by
    obtain ⟨G, hG⟩ := exists_isConvGenMatrix C; exact ⟨_, G.row, hG.1, hG.2, rfl⟩
  obtain ⟨b, hli, hspan, hsum⟩ := Nat.find_spec hP; refine ⟨b, hspan, ?_⟩; by_contra hnrr
  obtain ⟨b', hli', hspan', hlt⟩ := exists_lt_sum_natDegree_of_not_isRowReduced hli hspan hnrr
  exact Nat.find_min hP (hsum ▸ hlt) ⟨b', hli', hspan', rfl⟩

/-- Every convolutional code `C` admits a row-reduced generator matrix with `convRank C` rows. -/
theorem exists_isConvGenMatrix_isRowReduced {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    ∃ G : Matrix (Fin (convRank C)) (Fin n) F[X], IsConvGenMatrix C G ∧ IsRowReduced G.row := by
  obtain ⟨b, hspan, hb⟩ := exists_isRowReduced_basis C
  exact ⟨Matrix.of b, ⟨hb.1, by simpa using hspan⟩, by simpa using hb⟩

/-- The **internal degree** `δ(C)` (Forney index) of a convolutional code `C`. -/
@[expose]
def convInternalDegree {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) : ℕ :=
  ∑ i, polyVecNatDegree ((exists_isRowReduced_basis C).choose i)

theorem convInternalDegree_def {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    convInternalDegree C = ∑ i, polyVecNatDegree ((exists_isRowReduced_basis C).choose i) := rfl

/-- The **memory** `δ₁(C)` of a convolutional code `C`. -/
@[expose]
def convMemory {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) : ℕ :=
  Finset.univ.sup fun i ↦ polyVecNatDegree ((exists_isRowReduced_basis C).choose i)

theorem convMemory_def {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    convMemory C =
      Finset.univ.sup fun i ↦ polyVecNatDegree ((exists_isRowReduced_basis C).choose i) := rfl

/-- The bounded-degree `F`-subspace `C^{≤ m} = {c ∈ C | polyVecNatDegree c ≤ m}`. -/
def boundedDegSubmodule {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) (m : ℕ) :
    Submodule F (Fin n → F[X]) where
  carrier := { c | c ∈ C ∧ polyVecNatDegree c ≤ m }
  zero_mem' := ⟨C.zero_mem, by simp⟩
  add_mem' {c₁ c₂} hc₁ hc₂ := ⟨C.add_mem hc₁.1 hc₂.1, by
    rw [polyVecNatDegree_le_iff]; intro ℓ
    exact (natDegree_add_le _ _).trans (max_le
      (hc₁.2.trans' (natDegree_le_polyVecNatDegree c₁ ℓ))
      (hc₂.2.trans' (natDegree_le_polyVecNatDegree c₂ ℓ)))⟩
  smul_mem' a {c} hc := ⟨(C.restrictScalars F).smul_mem a hc.1, by
    rw [polyVecNatDegree_le_iff]; intro ℓ; rw [Pi.smul_apply, Polynomial.smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans (hc.2.trans' (natDegree_le_polyVecNatDegree c ℓ))⟩

@[simp] theorem mem_boundedDegSubmodule {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} {m : ℕ}
    {c : Fin n → F[X]} :
    c ∈ boundedDegSubmodule C m ↔ c ∈ C ∧ polyVecNatDegree c ≤ m := Iff.rfl

instance instFiniteDimensionalBoundedDegSubmodule {n : ℕ}
    (C : Submodule F[X] (Fin n → F[X])) (m : ℕ) :
    Module.Finite F (boundedDegSubmodule C m) := by
  let f : boundedDegSubmodule C m →ₗ[F] (Fin n × Fin (m + 1) → F) :=
    { toFun := fun c p ↦ (c.1 p.1).coeff p.2.1
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp [Polynomial.smul_eq_C_mul] }
  refine Module.Finite.of_injective f fun c₁ c₂ h ↦
    Subtype.ext (polyVec_ext_coeff fun i ↦ funext fun ℓ ↦ ?_)
  by_cases hi : i ≤ m
  · exact congr_fun h (ℓ, ⟨i, Nat.lt_succ_of_le hi⟩)
  · have h1 := coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_le_polyVecNatDegree c₁.1 ℓ).trans c₁.2.2) (not_le.mp hi))
    have h2 := coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_le_polyVecNatDegree c₂.1 ℓ).trans c₂.2.2) (not_le.mp hi))
    rw [polyVecCoeff_apply, polyVecCoeff_apply, h1, h2]

private def coordPoly (N : ℕ) : (Fin N → F) →ₗ[F] F[X] where
  toFun v := ∑ t : Fin N, Polynomial.C (v t) * (X : F[X]) ^ t.1
  map_add' v₁ v₂ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
      Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_assoc]

private lemma natDegree_coordPoly_le {N : ℕ} (v : Fin N → F) :
    (coordPoly N v).natDegree ≤ N - 1 := by
  refine natDegree_sum_le_of_forall_le (n := N - 1) (Finset.univ : Finset (Fin N)) _ fun t _ ↦ ?_
  have h1 := natDegree_C_mul_le (v t) ((X : F[X]) ^ t.1)
  have h2 : ((X : F[X]) ^ t.1).natDegree ≤ t.1 := natDegree_X_pow_le t.1; have ht := t.isLt; omega

private lemma coeff_coordPoly {N : ℕ} (v : Fin N → F) (t : Fin N) :
    (coordPoly N v).coeff t.1 = v t := by simp [coordPoly, Fin.val_inj]

/-- Dimension formula for `boundedDegSubmodule C m` in terms of any row-reduced basis of `C`. -/
theorem finrank_boundedDegSubmodule_eq {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {b : Fin k → (Fin n → F[X])} (hb : IsRowReduced b)
    (hspan : Submodule.span F[X] (Set.range b) = C) (m : ℕ) :
    Module.finrank F (boundedDegSubmodule C m) =
      ∑ i : Fin k, if polyVecNatDegree (b i) ≤ m then m + 1 - polyVecNatDegree (b i) else 0 := by
  classical
  set d : Fin k → ℕ := fun i ↦ polyVecNatDegree (b i)
  let N : Fin k → ℕ := fun i ↦ if d i ≤ m then m + 1 - d i else 0
  let Dom := ∀ i : Fin k, Fin (N i) → F
  let φ : Dom →ₗ[F] boundedDegSubmodule C m :=
    { toFun := fun u ↦ ⟨∑ i : Fin k, coordPoly (N i) (u i) • b i, by
        rw [mem_boundedDegSubmodule]; refine ⟨?_, ?_⟩
        · rw [← hspan]; exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
        · rw [polyVecNatDegree_le_iff]; intro ℓ; rw [Finset.sum_apply]
          refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul]; by_cases hdim : d i ≤ m
          · have h1 := natDegree_coordPoly_le (u i)
            have h2 : (b i ℓ).natDegree ≤ d i := natDegree_le_polyVecNatDegree (b i) ℓ
            have hN : N i - 1 = m - d i := by simp [N, hdim]; omega
            exact (natDegree_mul_le).trans (by omega)
          · have h0 : N i = 0 := by simp [N, hdim]
            have hcp : coordPoly (N i) (u i) = 0 := by simp [coordPoly, h0]
            simp [hcp]⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun ℓ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_congr rfl fun x _ ↦ by rw [Pi.add_apply, map_add, add_mul],
          Finset.sum_add_distrib])
      map_smul' := fun r u ↦ Subtype.ext (funext fun ℓ ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply]
        rw [Finset.sum_congr rfl fun x _ ↦ by
          rw [Pi.smul_apply, map_smul, Polynomial.smul_eq_C_mul, mul_assoc],
          ← Finset.mul_sum, ← Polynomial.smul_eq_C_mul]) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro u v huv
      have heq : ∑ i : Fin k, (coordPoly (N i) (u i) - coordPoly (N i) (v i)) • b i = 0 := by
        have hval := congrArg Subtype.val huv
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hval
        simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hval
      have hzero := (Fintype.linearIndependent_iff.mp hb.1) _ heq; ext i t
      simpa [coeff_coordPoly] using congrArg (fun p : F[X] ↦ p.coeff t.1) (sub_eq_zero.mp (hzero i))
    · rintro ⟨c, hcC, hcm⟩
      rw [← hspan, Finsupp.mem_span_range_iff_exists_finsupp] at hcC; obtain ⟨u, hu⟩ := hcC
      have hc_eq : c = ∑ i : Fin k, u i • b i := by simpa [Finsupp.sum_fintype] using hu.symm
      subst hc_eq; rw [hb.polyVecNatDegree_sum (fun i ↦ u i)] at hcm
      have hu_eq : ∀ i : Fin k, coordPoly (N i) (fun t ↦ (u i).coeff t.1) = u i := by
        intro i; by_cases hdim : d i ≤ m
        · have hN : N i = m + 1 - d i := by simp [N, hdim]
          by_cases hui : u i = 0
          · simp [coordPoly, hui]
          · have hle := (Finset.le_sup (Finset.mem_univ i)).trans hcm
            simp only [hui, ↓reduceIte] at hle
            have hlt : (u i).natDegree < N i := by change (u i).natDegree + d i ≤ m at hle; omega
            have hsum_r : ∑ t : Fin (N i), Polynomial.C ((u i).coeff t.1) * (X : F[X]) ^ t.1 =
                ∑ t ∈ Finset.range (N i), monomial t ((u i).coeff t) := by
              rw [← Fin.sum_univ_eq_sum_range (fun t ↦ monomial t ((u i).coeff t)) (N i)]
              exact Finset.sum_congr rfl fun t _ ↦ C_mul_X_pow_eq_monomial
            change ∑ t : Fin (N i), Polynomial.C ((u i).coeff t.1) * (X : F[X]) ^ t.1 = u i
            rw [hsum_r]; exact (Polynomial.as_sum_range' (u i) (N i) hlt).symm
        · have hui0 : u i = 0 := by
            by_contra hui; have hle := (Finset.le_sup (Finset.mem_univ i)).trans hcm
            simp only [hui, ↓reduceIte] at hle; change (u i).natDegree + d i ≤ m at hle; omega
          rw [hui0]; simp [coordPoly]
      refine ⟨fun i t ↦ (u i).coeff t.1, Subtype.ext ?_⟩
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; simp_rw [hu_eq]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, N]; rfl

/-- Lower bound `k * (m + 1) ≤ finrank F (boundedDegSubmodule C m) + ∑ i, polyVecNatDegree (b i)`
for any row-reduced basis `b` of `C`. -/
theorem le_finrank_boundedDegSubmodule_add {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {b : Fin k → (Fin n → F[X])} (hb : IsRowReduced b)
    (hspan : Submodule.span F[X] (Set.range b) = C) (m : ℕ) :
    k * (m + 1) ≤
      Module.finrank F (boundedDegSubmodule C m) + ∑ i : Fin k, polyVecNatDegree (b i) := by
  rw [finrank_boundedDegSubmodule_eq hb hspan m, ← Finset.sum_add_distrib]
  calc k * (m + 1) = ∑ _ : Fin k, (m + 1) := by simp
    _ ≤ ∑ i : Fin k, ((if polyVecNatDegree (b i) ≤ m then m + 1 - polyVecNatDegree (b i) else 0) +
          polyVecNatDegree (b i)) :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega

private lemma card_filter_le_eq_of_isRowReduced {k₁ k₂ n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])}
    {b₁ : Fin k₁ → (Fin n → F[X])} {b₂ : Fin k₂ → (Fin n → F[X])}
    (hb₁ : IsRowReduced b₁) (hspan₁ : Submodule.span F[X] (Set.range b₁) = C)
    (hb₂ : IsRowReduced b₂) (hspan₂ : Submodule.span F[X] (Set.range b₂) = C) (m : ℕ) :
    (Finset.univ.filter fun i ↦ polyVecNatDegree (b₁ i) ≤ m).card =
      (Finset.univ.filter fun j ↦ polyVecNatDegree (b₂ j) ≤ m).card := by
  let d₁ : Fin k₁ → ℕ := fun i ↦ polyVecNatDegree (b₁ i)
  let d₂ : Fin k₂ → ℕ := fun j ↦ polyVecNatDegree (b₂ j)
  change (Finset.univ.filter fun i ↦ d₁ i ≤ m).card = (Finset.univ.filter fun j ↦ d₂ j ≤ m).card
  induction m with
  | zero =>
    have h0 : ∀ {k : ℕ} (d : Fin k → ℕ), (Finset.univ.filter fun i ↦ d i ≤ 0).card =
        ∑ i : Fin k, if d i ≤ 0 then 0 + 1 - d i else 0 := fun d ↦ by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> omega
    rw [h0 d₁, h0 d₂, ← finrank_boundedDegSubmodule_eq hb₁ hspan₁ 0,
      ← finrank_boundedDegSubmodule_eq hb₂ hspan₂ 0]
  | succ m _ =>
    have hstep : ∀ {k : ℕ} (d : Fin k → ℕ),
        (∑ i : Fin k, if d i ≤ m + 1 then m + 1 + 1 - d i else 0) =
          (∑ i : Fin k, if d i ≤ m then m + 1 - d i else 0) +
            (Finset.univ.filter fun i ↦ d i ≤ m + 1).card := fun d ↦ by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> omega
    have h1m := finrank_boundedDegSubmodule_eq hb₁ hspan₁ m
    have h1s := finrank_boundedDegSubmodule_eq hb₁ hspan₁ (m + 1)
    have h2m := finrank_boundedDegSubmodule_eq hb₂ hspan₂ m
    have h2s := finrank_boundedDegSubmodule_eq hb₂ hspan₂ (m + 1)
    rw [hstep d₁, ← h1m] at h1s; rw [hstep d₂, ← h2m] at h2s; omega

private lemma sum_eq_sum_range_card_filter {k : ℕ} (d : Fin k → ℕ) {M : ℕ} (hM : ∀ i, d i ≤ M) :
    ∑ i : Fin k, d i = ∑ m ∈ Finset.range M, (k - (Finset.univ.filter fun i ↦ d i ≤ m).card) := by
  have h1 : ∀ i : Fin k, d i = ∑ m ∈ Finset.range M, if m < d i then 1 else 0 := fun i ↦ by
    have hflt : (Finset.range M).filter (fun m ↦ m < d i) = Finset.range (d i) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (hM i), h⟩⟩
    rw [← Finset.card_filter, hflt, Finset.card_range]
  conv_lhs => arg 2; ext i; rw [h1 i]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin k ↦ d i ≤ m)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hnot : (Finset.univ.filter fun i ↦ ¬ d i ≤ m).card =
      ∑ i : Fin k, if m < d i then 1 else 0 := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> omega
  omega

/-- The sum of the row degrees of any row-reduced basis of `C` equals `convInternalDegree C`. -/
theorem IsRowReduced.sum_natDegree_eq_convInternalDegree {k n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} {b : Fin k → (Fin n → F[X])}
    (hb : IsRowReduced b) (hspan : Submodule.span F[X] (Set.range b) = C) :
    ∑ i, polyVecNatDegree (b i) = convInternalDegree C := by
  let b₀ := (exists_isRowReduced_basis C).choose
  have hspec := (exists_isRowReduced_basis C).choose_spec
  have hG : IsConvGenMatrix C (Matrix.of b) := ⟨hb.1, by simpa using hspan⟩
  have hk : k = convRank C := hG.convRank_eq.symm; subst hk
  let d₁ : Fin (convRank C) → ℕ := fun i ↦ polyVecNatDegree (b i)
  let d₂ : Fin (convRank C) → ℕ := fun i ↦ polyVecNatDegree (b₀ i)
  rw [convInternalDegree_def,
    sum_eq_sum_range_card_filter d₁ (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans
      (le_max_left _ (Finset.univ.sup d₂))),
    sum_eq_sum_range_card_filter d₂ (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans
      (le_max_right (Finset.univ.sup d₁) _))]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [card_filter_le_eq_of_isRowReduced hb hspan hspec.2 hspec.1 m]

/-- The supremum of the row degrees of any row-reduced basis of `C` equals `convMemory C`. -/
theorem IsRowReduced.sup_natDegree_eq_convMemory {k n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} {b : Fin k → (Fin n → F[X])}
    (hb : IsRowReduced b) (hspan : Submodule.span F[X] (Set.range b) = C) :
    (Finset.univ.sup fun i ↦ polyVecNatDegree (b i)) = convMemory C := by
  let b₀ := (exists_isRowReduced_basis C).choose
  have hspec := (exists_isRowReduced_basis C).choose_spec
  have hG : IsConvGenMatrix C (Matrix.of b) := ⟨hb.1, by simpa using hspan⟩
  have hk : k = convRank C := hG.convRank_eq.symm; subst hk
  have hsup_le : ∀ (f₁ f₂ : Fin (convRank C) → ℕ),
      (∀ m, (Finset.univ.filter fun i ↦ f₁ i ≤ m).card =
        (Finset.univ.filter fun j ↦ f₂ j ≤ m).card) →
      Finset.univ.sup f₁ ≤ Finset.univ.sup f₂ := by
    intro f₁ f₂ hcnt; let M := Finset.univ.sup f₂
    have h2 : (Finset.univ.filter fun j ↦ f₂ j ≤ M).card = convRank C := by
      rw [show Finset.univ.filter (fun j ↦ f₂ j ≤ M) = Finset.univ from by
        ext j; simp [M, Finset.le_sup (Finset.mem_univ j)], Finset.card_univ, Fintype.card_fin]
    have hflt1 : Finset.univ.filter (fun i ↦ f₁ i ≤ M) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using (hcnt M).trans h2)
    refine Finset.sup_le fun i _ ↦ ?_
    have hi : i ∈ Finset.univ.filter (fun i ↦ f₁ i ≤ M) := by rw [hflt1]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  rw [convMemory_def]
  exact le_antisymm
    (hsup_le _ _ (card_filter_le_eq_of_isRowReduced hb hspan hspec.2 hspec.1))
    (hsup_le _ _ (card_filter_le_eq_of_isRowReduced hspec.2 hspec.1 hb hspan))

@[simp] theorem convInternalDegree_bot (n : ℕ) :
    convInternalDegree (⊥ : Submodule F[X] (Fin n → F[X])) = 0 := by
  let b : Fin 0 → (Fin n → F[X]) := finZeroElim
  rw [← (isRowReduced_empty b).sum_natDegree_eq_convInternalDegree (by simp [b])]; simp

@[simp] theorem convMemory_bot (n : ℕ) :
    convMemory (⊥ : Submodule F[X] (Fin n → F[X])) = 0 := by
  let b : Fin 0 → (Fin n → F[X]) := finZeroElim
  rw [← (isRowReduced_empty b).sup_natDegree_eq_convMemory (by simp [b])]; simp

/-- Every nonzero convolutional code with a row-reduced basis `b` of `k > 0` rows contains a
nonzero codeword of natural degree at most `convInternalDegree C / k`. -/
theorem exists_mem_natDegree_le_of_isRowReduced {k n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} {b : Fin k → (Fin n → F[X])}
    (hk : 0 < k) (hb : IsRowReduced b) (hspan : Submodule.span F[X] (Set.range b) = C) :
    ∃ c ∈ C, c ≠ 0 ∧ polyVecNatDegree c ≤ convInternalDegree C / k := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ polyVecNatDegree (b i))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨b i₀, hspan ▸ Submodule.subset_span (Set.mem_range_self i₀), hb.ne_zero i₀, ?_⟩
  rw [Nat.le_div_iff_mul_le hk, ← hb.sum_natDegree_eq_convInternalDegree hspan]
  calc polyVecNatDegree (b i₀) * k = ∑ _ : Fin k, polyVecNatDegree (b i₀) := by simp [mul_comm]
    _ ≤ ∑ i : Fin k, polyVecNatDegree (b i) := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)

/-- Every nonzero convolutional code `C ≠ ⊥` contains a nonzero codeword of natural degree at most
`convInternalDegree C / convRank C`. -/
theorem exists_mem_natDegree_le {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ polyVecNatDegree c ≤ convInternalDegree C / convRank C := by
  obtain ⟨b, hspan, hb⟩ := exists_isRowReduced_basis C
  have hk : 0 < convRank C := by
    by_contra hk0; have hk0' : convRank C = 0 := Nat.eq_zero_of_not_pos hk0
    apply hC; rw [← hspan, Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩
    have hi : i.1 < convRank C := i.isLt; omega
  exact exists_mem_natDegree_le_of_isRowReduced hk hb hspan

end DegreeInvariants

/-! ### Noncatastrophic convolutional codes -/

section Noncatastrophic

variable {F : Type*} [Field F]

/-- A convolutional code `C : Submodule F[X] (Fin n → F[X])` is **noncatastrophic** if it is
saturated in `Fin n → F[X]`, i.e., `q • d ∈ C` with `q ≠ 0` implies `d ∈ C`. -/
@[expose]
def IsNoncatastrophic {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) : Prop :=
  ∀ (q : F[X]) (d : Fin n → F[X]), q ≠ 0 → q • d ∈ C → d ∈ C

theorem isNoncatastrophic_def {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    IsNoncatastrophic C ↔ ∀ (q : F[X]) (d : Fin n → F[X]), q ≠ 0 → q • d ∈ C → d ∈ C := Iff.rfl

@[simp] theorem isNoncatastrophic_bot (n : ℕ) :
    IsNoncatastrophic (⊥ : Submodule F[X] (Fin n → F[X])) := by
  intro q d hq hd; rw [Submodule.mem_bot] at hd ⊢
  funext ℓ; exact eq_zero_of_ne_zero_of_mul_left_eq_zero hq (congr_fun hd ℓ)

@[simp] theorem isNoncatastrophic_top (n : ℕ) :
    IsNoncatastrophic (⊤ : Submodule F[X] (Fin n → F[X])) := fun _ _ _ _ ↦ Submodule.mem_top

/-- A convolutional code `C` is noncatastrophic iff the quotient module `(Fin n → F[X]) ⧸ C` is
torsion-free over `F[X]`. -/
theorem isNoncatastrophic_iff_isTorsionFree_quotient {n : ℕ}
    (C : Submodule F[X] (Fin n → F[X])) :
    IsNoncatastrophic C ↔ Module.IsTorsionFree F[X] ((Fin n → F[X]) ⧸ C) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero, isNoncatastrophic_def]
  constructor
  · intro hC q x hqx; obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective C x
    by_cases hq : q = 0
    · exact Or.inl hq
    · right; rw [Submodule.Quotient.mk_eq_zero]
      exact hC q d hq ((Submodule.Quotient.mk_eq_zero C).mp (by simpa using hqx))
  · intro htf q d hq hqd
    have hqx : q • (Submodule.Quotient.mk d : (Fin n → F[X]) ⧸ C) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hqd
    rcases htf q _ hqx with rfl | hd
    · exact absurd rfl hq
    · exact (Submodule.Quotient.mk_eq_zero C).mp hd

private lemma isUnit_smithNormalFormCoeffs_of_isNoncatastrophic {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : IsNoncatastrophic C)
    {k : ℕ} (snf : Module.Basis.SmithNormalForm C (Fin n) k) (i : Fin k) :
    IsUnit (snf.a i) := by
  have hbi_ne : (snf.bN i : Fin n → F[X]) ≠ 0 := Subtype.coe_injective.ne (snf.bN.ne_zero i)
  have hai_ne : snf.a i ≠ 0 := fun ha0 ↦ hbi_ne (by rw [snf.snf i, ha0, zero_smul])
  let y : C := ⟨snf.bM (snf.f i),
    hC (snf.a i) (snf.bM (snf.f i)) hai_ne (by rw [← snf.snf i]; exact (snf.bN i).2)⟩
  have hy_eq : snf.bM (snf.f i) = ∑ j : Fin k, (snf.bN.repr y j * snf.a j) • snf.bM (snf.f j) := by
    have hsum := congrArg Subtype.val (snf.bN.sum_repr y).symm
    change snf.bM (snf.f i) =
      ((∑ j : Fin k, snf.bN.repr y j • snf.bN j : C) : Fin n → F[X]) at hsum
    rw [Submodule.coe_sum] at hsum; rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [SetLike.val_smul, snf.snf j, mul_smul]
  have hcoord := congrArg (fun v ↦ snf.bM.repr v (snf.f i)) hy_eq
  simp only [snf.bM.repr_self, Finsupp.single_eq_same, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, snf.f.injective.eq_iff] at hcoord
  rw [Finset.sum_eq_single i] at hcoord
  · simp only [↓reduceIte, mul_one] at hcoord
    exact ⟨⟨snf.a i, snf.bN.repr y i,
      (mul_comm (snf.a i) (snf.bN.repr y i)).trans hcoord.symm, hcoord.symm⟩, rfl⟩
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_isCompl_of_isNoncatastrophic {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : IsNoncatastrophic C) :
    ∃ D : Submodule F[X] (Fin n → F[X]), IsCompl C D := by
  obtain ⟨k, snf⟩ := C.smithNormalForm (Pi.basisFun F[X] (Fin n))
  have ha_unit := isUnit_smithNormalFormCoeffs_of_isNoncatastrophic hC snf
  let D : Submodule F[X] (Fin n → F[X]) := Submodule.span F[X] (snf.bM '' (Set.range snf.f)ᶜ)
  refine ⟨D, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]; rintro z ⟨hzC, hzD⟩
    have hD_zero : ∀ j ∈ Set.range snf.f, snf.bM.repr z j = 0 := by
      have hsub : D ≤ ⨅ j ∈ Set.range snf.f, LinearMap.ker (snf.bM.coord j) := by
        rw [Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, snf.bM.coord_apply,
          snf.bM.repr_self, Finsupp.single_apply]
        rintro j ⟨i, rfl⟩; simp [show m ≠ snf.f i from fun h ↦ hm ⟨i, h.symm⟩]
      have hz' := hsub hzD
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, snf.bM.coord_apply] at hz'; exact hz'
    have hrepr : snf.bM.repr z = 0 := Finsupp.ext fun j ↦
      if hj : j ∈ Set.range snf.f then hD_zero j hj
      else snf.repr_eq_zero_of_notMem_range ⟨z, hzC⟩ hj
    exact snf.bM.repr.injective (by simpa using hrepr)
  · rw [Submodule.eq_top_iff']; intro x; rw [← snf.bM.sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hj : j ∈ Set.range snf.f
    · obtain ⟨i, rfl⟩ := hj; obtain ⟨u, hu⟩ := ha_unit i
      have hmemC : snf.bM (snf.f i) ∈ C := by
        rw [show snf.bM (snf.f i) = ((u⁻¹ : F[X]ˣ) : F[X]) • (snf.bN i : Fin n → F[X]) by
          rw [snf.snf i, ← hu, ← mul_smul]; simp]
        exact C.smul_mem _ (snf.bN i).2
      exact Submodule.mem_sup_left hmemC
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, hj, rfl⟩)

private lemma exists_rightInv_of_isNoncatastrophic {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : IsNoncatastrophic C) :
    ∃ G : Matrix (Fin (convRank C)) (Fin n) F[X],
      IsConvGenMatrix C G ∧ ∃ H : Matrix (Fin n) (Fin (convRank C)) F[X], G * H = 1 := by
  obtain ⟨k, snf⟩ := C.smithNormalForm (Pi.basisFun F[X] (Fin n))
  have hk : convRank C = k := by
    rw [convRank_def, Module.finrank_eq_card_basis snf.bN, Fintype.card_fin]
  rcases hk with rfl; have ha_unit := isUnit_smithNormalFormCoeffs_of_isNoncatastrophic hC snf
  let G : Matrix (Fin (convRank C)) (Fin n) F[X] := Matrix.of fun i ↦ (snf.bN i : Fin n → F[X])
  have hG : IsConvGenMatrix C G :=
    ⟨by rw [Matrix.row_of]; exact snf.bN.linearIndependent.map' C.subtype C.ker_subtype,
     by rw [Matrix.row_of]
        exact (Submodule.span_range_subtype_eq_top_iff C fun i ↦ (snf.bN i).2).1 snf.bN.span_eq⟩
  choose u hu using ha_unit
  let H : Matrix (Fin n) (Fin (convRank C)) F[X] :=
    Matrix.of fun ℓ j ↦ ((u j)⁻¹ : F[X]ˣ) * snf.bM.coord (snf.f j) (Pi.single ℓ (1 : F[X]))
  refine ⟨G, hG, H, ?_⟩; funext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [G, H, Matrix.of_apply, snf.snf i, Pi.smul_apply, smul_eq_mul]
  calc ∑ ℓ : Fin n, (snf.a i * snf.bM (snf.f i) ℓ) *
        (((u j)⁻¹ : F[X]ˣ) * snf.bM.coord (snf.f j) (Pi.single ℓ (1 : F[X])))
      = (snf.a i * ((u j)⁻¹ : F[X]ˣ)) *
          ∑ ℓ : Fin n, snf.bM (snf.f i) ℓ * snf.bM.coord (snf.f j) (Pi.single ℓ (1 : F[X])) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ = (snf.a i * ((u j)⁻¹ : F[X]ˣ)) *
          snf.bM.coord (snf.f j) (∑ ℓ : Fin n, snf.bM (snf.f i) ℓ • Pi.single ℓ (1 : F[X])) := by
          congr 1; rw [map_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_smul, smul_eq_mul]
    _ = (snf.a i * ((u j)⁻¹ : F[X]ˣ)) * snf.bM.coord (snf.f j) (snf.bM (snf.f i)) := by
          congr 2; ext m; simp [Finset.sum_apply, Pi.single_apply]
    _ = if i = j then 1 else 0 := by
          rw [snf.bM.coord_apply, snf.bM.repr_self, Finsupp.single_apply]
          by_cases hij : i = j
          · subst hij; simp [← hu i]
          · simp [hij, show snf.f i ≠ snf.f j from fun h ↦ hij (snf.f.injective h)]

private lemma isNoncatastrophic_of_exists_isCompl {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])}
    (h : ∃ D : Submodule F[X] (Fin n → F[X]), IsCompl C D) : IsNoncatastrophic C := by
  obtain ⟨D, hdisj, hcodisj⟩ := h; intro q d hq hqd
  obtain ⟨c', hc', d', hd', hcd⟩ := Submodule.mem_sup.mp
    ((codisjoint_iff.mp hcodisj).symm ▸ (Submodule.mem_top : d ∈ ⊤))
  have hqd' : q • d' ∈ C ⊓ D := ⟨by
    rw [show q • d' = q • d - q • c' by rw [← hcd, smul_add, add_sub_cancel_left]]
    exact C.sub_mem hqd (C.smul_mem q hc'), D.smul_mem q hd'⟩
  rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hqd'
  have hd'_zero : d' = 0 := funext fun ℓ ↦ eq_zero_of_ne_zero_of_mul_left_eq_zero hq
    (congr_fun hqd' ℓ)
  exact (show d = c' by rw [← hcd, hd'_zero, add_zero]) ▸ hc'

/-- A convolutional code admitting a generator matrix `G` with a polynomial right inverse
`G * H = 1` is noncatastrophic. -/
theorem isNoncatastrophic_of_rightInv {k n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} {G : Matrix (Fin k) (Fin n) F[X]}
    (hG : IsConvGenMatrix C G) {H : Matrix (Fin n) (Fin k) F[X]} (hGH : G * H = 1) :
    IsNoncatastrophic C := by
  intro q d hq hqd; rw [hG.mem_iff_exists_vecMul] at hqd ⊢; obtain ⟨u, hu⟩ := hqd
  have hu_eq : u = q • (d ᵥ* H) := by
    calc u = u ᵥ* (1 : Matrix (Fin k) (Fin k) F[X]) := (Matrix.vecMul_one u).symm
      _ = (u ᵥ* G) ᵥ* H := by rw [← hGH, Matrix.vecMul_vecMul]
      _ = q • (d ᵥ* H) := by rw [hu, Matrix.smul_vecMul]
  have hmul : q • d = q • ((d ᵥ* H) ᵥ* G) := by rw [← hu, hu_eq, Matrix.smul_vecMul]
  refine ⟨d ᵥ* H, ?_⟩; funext ℓ; exact (mul_left_cancel₀ hq (congr_fun hmul ℓ)).symm

/-- **Equivalent characterizations of noncatastrophic convolutional codes (`List.TFAE`)**:
saturation, torsion-free quotient `(Fin n → F[X]) ⧸ C`, direct summand in `Fin n → F[X]`, and
existence of a right-invertible convolutional generator matrix `G * H = 1`. -/
theorem isNoncatastrophic_tfae {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    [ IsNoncatastrophic C,
      Module.IsTorsionFree F[X] ((Fin n → F[X]) ⧸ C),
      ∃ D : Submodule F[X] (Fin n → F[X]), IsCompl C D,
      ∃ G : Matrix (Fin (convRank C)) (Fin n) F[X],
        IsConvGenMatrix C G ∧ ∃ H : Matrix (Fin n) (Fin (convRank C)) F[X], G * H = 1 ].TFAE := by
  tfae_have 1 ↔ 2 := isNoncatastrophic_iff_isTorsionFree_quotient C
  tfae_have 1 → 3 := exists_isCompl_of_isNoncatastrophic
  tfae_have 3 → 1 := isNoncatastrophic_of_exists_isCompl
  tfae_have 1 → 4 := exists_rightInv_of_isNoncatastrophic
  tfae_have 4 → 1 := by rintro ⟨G, hG, H, hGH⟩; exact isNoncatastrophic_of_rightInv hG hGH
  tfae_finish

/-- Every generator matrix of a noncatastrophic convolutional code admits a polynomial right
inverse `H` with `G * H = 1`. -/
theorem IsNoncatastrophic.exists_rightInv_of_isConvGenMatrix {k n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : IsNoncatastrophic C)
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) :
    ∃ H : Matrix (Fin n) (Fin k) F[X], G * H = 1 := by
  obtain ⟨G₀, hG₀, H₀, hGH₀⟩ := exists_rightInv_of_isNoncatastrophic hC
  have hk : k = convRank C := hG.convRank_eq.symm
  subst hk; let b := hG.basis; let b₀ := hG₀.basis
  let W : Matrix (Fin (convRank C)) (Fin (convRank C)) F[X] := Matrix.of fun m j ↦ b₀.repr (b m) j
  let U : Matrix (Fin (convRank C)) (Fin (convRank C)) F[X] := Matrix.of fun j m' ↦ b.repr (b₀ j) m'
  have hGW : G = W * G₀ := funext fun m ↦ funext fun ℓ ↦ by
    have hm := congrArg Subtype.val (b₀.sum_repr (b m)).symm
    change (b m : Fin n → F[X]) =
      ((∑ j : Fin (convRank C), b₀.repr (b m) j • b₀ j : C) : Fin n → F[X]) at hm
    rw [Submodule.coe_sum] at hm; simp only [Matrix.mul_apply, W, Matrix.of_apply]
    simpa [b, b₀, dotProduct] using congr_fun hm ℓ
  have hWU : W * U = 1 := funext fun m ↦ funext fun m' ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcoord := congrArg (fun x ↦ b.repr x m') (b₀.sum_repr (b m)).symm
    simp only [b.repr_self, Finsupp.single_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hcoord
    simpa [W, U] using hcoord.symm
  refine ⟨H₀ * U, ?_⟩
  rw [hGW, Matrix.mul_assoc W G₀, ← Matrix.mul_assoc G₀ H₀ U, hGH₀, Matrix.one_mul, hWU]

/-- In a noncatastrophic convolutional code `C`, `X • d ∈ C` if and only if `d ∈ C`. -/
theorem IsNoncatastrophic.X_smul_mem_iff {n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    (hC : IsNoncatastrophic C) (d : Fin n → F[X]) :
    (Polynomial.X : F[X]) • d ∈ C ↔ d ∈ C :=
  ⟨fun hXd ↦ hC Polynomial.X d Polynomial.X_ne_zero hXd, fun hd ↦ C.smul_mem Polynomial.X hd⟩

/-- For a codeword `c` of a noncatastrophic convolutional code `C`, every coordinate of `c` is
divisible by `X` if and only if `c = X • d` for some `d ∈ C`. -/
theorem IsNoncatastrophic.X_dvd_iff {n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    (hC : IsNoncatastrophic C) {c : Fin n → F[X]} (hc : c ∈ C) :
    (∀ ℓ, Polynomial.X ∣ c ℓ) ↔ ∃ d ∈ C, c = (Polynomial.X : F[X]) • d := by
  constructor
  · intro hdvd; choose d hd using hdvd; have hcd : c = (Polynomial.X : F[X]) • d := funext hd
    exact ⟨d, hC Polynomial.X d Polynomial.X_ne_zero (by simpa [← hcd] using hc), hcd⟩
  · rintro ⟨d, _, rfl⟩ ℓ; exact ⟨d ℓ, rfl⟩

/-- The degree-`0` slices of the rows of any generator matrix of a noncatastrophic convolutional
code are `F`-linearly independent. -/
theorem IsNoncatastrophic.linearIndependent_evalZero_of_isConvGenMatrix {k n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : IsNoncatastrophic C)
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) :
    LinearIndependent F (fun i ↦ polyVecCoeff (G.row i) 0) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  let c : Fin n → F[X] := ∑ i, Polynomial.C (a i) • G.row i
  have hcC : c ∈ C := Submodule.sum_mem _ fun i _ ↦ C.smul_mem _ (hG.row_mem i)
  have hc0 : polyVecCoeff c 0 = 0 := by
    change polyVecCoeffLinearMap F (Fin n) 0 c = 0
    rw [map_sum (polyVecCoeffLinearMap F (Fin n) 0)]; simpa [polyVecCoeff_C_smul] using ha
  obtain ⟨d, hdC, hcd⟩ := (hC.X_dvd_iff hcC).mp fun ℓ ↦ Polynomial.X_dvd_iff.mpr (congr_fun hc0 ℓ)
  obtain ⟨u, rfl⟩ := (hG.mem_iff_exists_vecMul d).mp hdC
  have hvec : u ᵥ* G = ∑ i, u i • G.row i :=
    funext fun ℓ ↦ by simp [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, mul_comm]
  have hdiff : ∑ i, (Polynomial.C (a i) - Polynomial.X * u i) • G.row i = 0 := by
    have hsum_eq : ∑ i, Polynomial.C (a i) • G.row i = ∑ i, (Polynomial.X * u i) • G.row i := by
      calc ∑ i, Polynomial.C (a i) • G.row i = c := rfl
        _ = (Polynomial.X : F[X]) • (u ᵥ* G) := hcd
        _ = (Polynomial.X : F[X]) • ∑ i, u i • G.row i := by rw [hvec]
        _ = ∑ i, (Polynomial.X * u i) • G.row i := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
    simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hsum_eq
  have hcoeff := (Fintype.linearIndependent_iff.mp hG.1) _ hdiff
  intro i; simpa using congrArg (fun p : F[X] ↦ p.coeff 0) (sub_eq_zero.mp (hcoeff i))

/-- For a noncatastrophic convolutional code `C`, the `F`-dimension of its degree-`0` evaluation
subspace `evalZeroSubmodule C` equals `convRank C`. -/
theorem IsNoncatastrophic.finrank_evalZeroSubmodule_eq {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : IsNoncatastrophic C) :
    Module.finrank F (evalZeroSubmodule C) = convRank C := by
  obtain ⟨G, hG⟩ := exists_isConvGenMatrix C
  let v : Fin (convRank C) → (Fin n → F) := fun i ↦ polyVecCoeff (G.row i) 0
  have hli : LinearIndependent F v := hC.linearIndependent_evalZero_of_isConvGenMatrix hG
  have hspan : Submodule.span F (Set.range v) = evalZeroSubmodule C := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨G.row i, hG.row_mem i, rfl⟩
    · rintro _ ⟨c, hcC, rfl⟩; obtain ⟨u, rfl⟩ := (hG.mem_iff_exists_vecMul c).mp hcC
      have hvec : u ᵥ* G = ∑ i, u i • G.row i :=
        funext fun ℓ ↦ by simp [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, mul_comm]
      rw [hvec, map_sum (polyVecCoeffLinearMap F (Fin n) 0)]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hslice : polyVecCoeff (u i • G.row i) 0 = (u i).coeff 0 • v i := by
        ext ℓ; simp [v, polyVecCoeff_apply, mul_comm]
      rw [polyVecCoeffLinearMap_apply, hslice]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  rw [Module.finrank_eq_card_basis ((Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)),
    Fintype.card_fin]

end Noncatastrophic

end PaperLib.InformationTheory
