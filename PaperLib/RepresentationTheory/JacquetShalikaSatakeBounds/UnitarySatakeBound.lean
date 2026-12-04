module

public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.MirabolicKirillov
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Mirabolic Kirillov $L^2$-Integrability and the Jacquet--Shalika Satake Bound

Building on `PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.MirabolicKirillov`, this
module proves the local analytic Jacquet--Shalika bound for Satake parameters of generic unitary
unramified representations of $\mathrm{GL}_n(F_v)$ over a non-Archimedean local field $F_v$
($q_v > 1$):

1. **Mirabolic modular split and Casselman--Shalika Kirillov $L^2$-density**:
   `mirabolicDiagUnit_snoc_one_mem`, `glBorelModularChar_snoc_one`, and
   `casselmanShalika_kirillovDensity_eq`.
2. **Full-column Schur shift and Cauchy convolution**:
   `satakeSchurEval_eq_prod_pow_mul_of_rowLen_eq_add`,
   `localRSCauchyCoeff_eq_sum_kirillovLayerCoeff`, and `one_le_localRSCauchyCoeff_mul`.
3. **Analytic Cauchy identity and strict Jacquet--Shalika bound**:
   `coe_localRSCauchyCoeff_eq_aeval_hsymm`, `hasSum_localRSCauchyCoeff_mul_pow_complex`,
   `hasSum_localRSCauchyCoeff_mul_pow`, and `satake_bound_of_kirillovL2_summable` proving
   $\|\alpha_i \overline{\alpha_j}\| < q_v$, $q_v^{-1/2} < \|\alpha_i\| < q_v^{1/2}$, and
   convergence of the local Rankin--Selberg series for $\mathrm{Re}(s) \ge 1$.
4. **Sharp $\mathrm{GL}_2$ complementary-series and $\mathrm{GL}_2(\mathbb{Q}_2)$ witnesses**:
   `gl2_complementary_kirillov_summable_iff`, `not_gl2_complementary_kirillov_summable_half`, and
   `exists_gl2_complementary_satake_witness`.

## Main declarations

- `JacquetShalika.mirabolicDiagUnit_snoc_one_mem`, `JacquetShalika.glBorelModularChar_snoc_one`,
  `JacquetShalika.casselmanShalika_kirillovDensity_eq`
- `JacquetShalika.satakeSchurEval_eq_prod_pow_mul_of_rowLen_eq_add`,
  `JacquetShalika.localRSCauchyCoeff_eq_sum_kirillovLayerCoeff`,
  `JacquetShalika.one_le_localRSCauchyCoeff_mul`
- `JacquetShalika.coe_localRSCauchyCoeff_eq_aeval_hsymm`,
  `JacquetShalika.hasSum_localRSCauchyCoeff_mul_pow_complex`,
  `JacquetShalika.hasSum_localRSCauchyCoeff_mul_pow`,
  `JacquetShalika.satake_bound_of_kirillovL2_summable`
- `JacquetShalika.gl2_complementary_kirillov_summable_iff`,
  `JacquetShalika.not_gl2_complementary_kirillov_summable_half`,
  `JacquetShalika.exists_gl2_complementary_satake_witness`

## Scope notes

Self-contained under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace JacquetShalika

open Complex Finset ValuativeRel
open scoped NNReal BigOperators

universe u

/-! ### Section 1: Mirabolic Modular Split and Kirillov $L^2$-Density -/

section MirabolicModular

/-- For any diagonal torus element $a' \in (\mathrm{GL}_r(R))_{\mathrm{diag}}$ over a commutative
ring $R$, $\mathrm{diag}(a', 1)$ lies in the mirabolic subgroup `glMirabolicSubgroup R (r + 1)`. -/
theorem mirabolicDiagUnit_snoc_one_mem {R : Type u} [CommRing R] (r : ℕ)
    (a' : Fin r → Rˣ) :
    mirabolicDiagUnit (Fin.snoc a' (1 : Rˣ)) ∈ glMirabolicSubgroup R (r + 1) := by
  rw [mem_glMirabolicSubgroup_iff]
  intro _ j
  rw [mirabolicDiagUnit_def, Matrix.diagonal_apply]
  have hlast : (⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : Fin (r + 1)) =
      Fin.last r := Fin.ext rfl
  rw [hlast]
  split_ifs with hj1 hj2 hj2
  · subst hj1; simp
  · subst hj1; simp at hj2
  · exact absurd (Fin.ext (by simpa [Fin.val_last] using hj2.symm)) hj1
  · rfl

/-- Exact Borel modular character split along `glMirabolicSubgroup F (r + 1)`:
$\delta_{r+1}(\mathrm{diag}(a', 1)) = \delta_r(a') \cdot |\det a'|_{F_v}$. -/
theorem glBorelModularChar_snoc_one (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℕ) (a' : Fin r → Fˣ) :
    (glBorelModularChar F (Fin.snoc a' (1 : Fˣ)) : ℝ) =
      (glBorelModularChar F a' : ℝ) *
        (detModulusChar F r (mirabolicDiagUnit a') : ℝ) := by
  rw [glBorelModularChar_def, glBorelModularChar_def, detModulusChar_apply]
  let N : F → ℝ := fun x ↦ (((TauCeti.normalizedAbsoluteValue F x : ℚ≥0) : ℝ≥0) : ℝ)
  have hN_mul : ∀ x y : F, N (x * y) = N x * N y := fun x y ↦ by
    dsimp [N]
    rw [map_mul, NNRat.cast_mul, NNReal.coe_mul]
  have hN_one : N 1 = 1 := by
    dsimp [N]
    simp
  have hN_prod : ∀ u : Fin r → F, N (∏ i : Fin r, u i) = ∏ i : Fin r, N (u i) := by
    intro u
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simpa using hN_one
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hN_mul, ih]
  have hdet : ((mirabolicDiagUnit a').det : F) = ∏ i : Fin r, (a' i : F) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, mirabolicDiagUnit_def, Matrix.det_diagonal]
  have hdet_abs :
      (((TauCeti.normalizedAbsoluteValue F ((mirabolicDiagUnit a').det : F) : ℚ≥0) : ℝ≥0) : ℝ) =
        ∏ i : Fin r,
          (((TauCeti.normalizedAbsoluteValue F (a' i : F) : ℚ≥0) : ℝ≥0) : ℝ) := by
    change N ((mirabolicDiagUnit a').det : F) = ∏ i : Fin r, N (a' i : F)
    rw [hdet]
    exact hN_prod (fun i ↦ (a' i : F))
  simp only [NNReal.coe_prod]
  rw [hdet_abs, Fin.prod_univ_castSucc]
  have hlast_empty : Finset.univ.filter (fun j : Fin (r + 1) ↦ Fin.last r < j) = ∅ := by
    ext j; simp [not_lt.mpr (Fin.le_last j)]
  rw [hlast_empty, Finset.prod_empty, mul_one]
  have hsplit : ∀ i : Fin r,
      (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ i.castSucc < j),
        (((TauCeti.normalizedAbsoluteValue F
          (((Fin.snoc (α := fun _ ↦ Fˣ) a' (1 : Fˣ) i.castSucc : Fˣ) : F) /
            ((Fin.snoc (α := fun _ ↦ Fˣ) a' (1 : Fˣ) j : Fˣ) : F)) : ℚ≥0) : ℝ≥0) : ℝ)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        (((TauCeti.normalizedAbsoluteValue F
          ((a' i : F) / (a' j : F)) : ℚ≥0) : ℝ≥0) : ℝ)) *
        (((TauCeti.normalizedAbsoluteValue F (a' i : F) : ℚ≥0) : ℝ≥0) : ℝ) := by
    intro i
    have hfilt :
        Finset.univ.filter (fun j : Fin (r + 1) ↦ i.castSucc < j) =
          insert (Fin.last r)
            ((Finset.univ.filter (fun j : Fin r ↦ i < j)).map Fin.castSuccEmb) := by
      ext j
      induction j using Fin.lastCases with
      | last => simp [Fin.castSucc_lt_last]
      | cast j' =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_lt_castSucc_iff,
          Fin.castSucc_inj, exists_eq_right]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h0 ↦ absurd h0 (Fin.castSucc_ne_last j')) id⟩
    rw [hfilt, Finset.prod_insert (by simp), Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last, Units.val_one, div_one]
    rw [mul_comm]
  simp_rw [hsplit, Finset.prod_mul_distrib]

/-- **Casselman--Shalika Kirillov $L^2$-density cancellation**: weighting the squared modulus of
the unramified Casselman--Shalika Whittaker value
$W_{\mathrm{CS}}(a') = \delta_{r+1}(\mathrm{diag}(a', 1))^{1/2} s_\lambda(\alpha)$
by the mirabolic Haar modulus $\delta_r(a')^{-1}$ yields $|\det a'|_{F_v} \|s_\lambda(\alpha)\|^2$,
with $\delta_r(a')$ cancelling cleanly by `glBorelModularChar_snoc_one`. -/
theorem casselmanShalika_kirillovDensity_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℕ) (a' : Fin r → Fˣ) (s : ℂ) :
    ‖((Real.sqrt (glBorelModularChar F (Fin.snoc a' (1 : Fˣ)) : ℝ) : ℝ) : ℂ) * s‖ ^ 2 *
        (glBorelModularChar F a' : ℝ)⁻¹ =
      ‖s‖ ^ 2 * (detModulusChar F r (mirabolicDiagUnit a') : ℝ) := by
  have hpos_r : (0 : ℝ) < (glBorelModularChar F a' : ℝ) := glBorelModularChar_pos F a'
  have hnn_snoc : (0 : ℝ) ≤ (glBorelModularChar F (Fin.snoc a' (1 : Fˣ)) : ℝ) :=
    NNReal.coe_nonneg _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hnn_snoc, glBorelModularChar_snoc_one F r a']
  calc ((glBorelModularChar F a' : ℝ) * (detModulusChar F r (mirabolicDiagUnit a') : ℝ)) * ‖s‖ ^ 2 *
        (glBorelModularChar F a' : ℝ)⁻¹
      = ‖s‖ ^ 2 * (detModulusChar F r (mirabolicDiagUnit a') : ℝ) *
          ((glBorelModularChar F a' : ℝ) * (glBorelModularChar F a' : ℝ)⁻¹) := by ring
    _ = ‖s‖ ^ 2 * (detModulusChar F r (mirabolicDiagUnit a') : ℝ) := by
        rw [mul_inv_cancel₀ hpos_r.ne', mul_one]

end MirabolicModular

/-! ### Section 2: Full-Column Shifts and Cauchy Convolution -/

section FullColumnSchur

private lemma colLen_le_iff_notMem {μ : YoungDiagram} {n : ℕ} :
    μ.colLen 0 ≤ n ↔ (n, 0) ∉ μ := by
  rw [YoungDiagram.mem_iff_lt_colLen, not_lt]

private lemma notMem_iff_rowLen_le {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∉ μ ↔ μ.rowLen i ≤ j := by
  rw [YoungDiagram.mem_iff_lt_rowLen, not_lt]

private lemma rowLen_eq_of_mem_iff {μ : YoungDiagram} {j k : ℕ}
    (hiff : ∀ c : ℕ, (j, c) ∈ μ ↔ c < k) : μ.rowLen j = k := by
  apply le_antisymm
  · rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, hiff]
    exact lt_irrefl k
  · by_contra hlt
    have hmem : (j, μ.rowLen j) ∈ μ := (hiff (μ.rowLen j)).mpr (not_le.mp hlt)
    exact (lt_irrefl (μ.rowLen j)) (YoungDiagram.mem_iff_lt_rowLen.mp hmem)

private def shiftRightEmb (k : ℕ) : ℕ × ℕ ↪ ℕ × ℕ where
  toFun p := (p.1, p.2 + k)
  inj' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext h1 (by omega)

@[simp]
private lemma shiftRightEmb_apply (k : ℕ) (p : ℕ × ℕ) :
    shiftRightEmb k p = (p.1, p.2 + k) := rfl

private def prependFullCols (n k : ℕ) (ν : YoungDiagram) (hν : ν.colLen 0 ≤ n) :
    YoungDiagram where
  cells := ((Finset.range n) ×ˢ (Finset.range k)) ∪ (ν.cells.map (shiftRightEmb k))
  isLowerSet := by
    intro a b hab ha
    rcases a with ⟨i, j⟩; rcases b with ⟨i', j'⟩
    have hi : i' ≤ i := hab.1
    have hj : j' ≤ j := hab.2
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, Finset.mem_map, shiftRightEmb_apply, Prod.exists] at ha ⊢
    rcases ha with ⟨hin, hjk⟩ | ⟨i₀, j₀, hmem, heq⟩
    · exact Or.inl ⟨lt_of_le_of_lt hi hin, lt_of_le_of_lt hj hjk⟩
    · obtain ⟨hi₀, hj₀⟩ := Prod.ext_iff.mp heq
      dsimp only at hi₀ hj₀
      subst hi₀
      have hmem₀ : (i₀, 0) ∈ ν := ν.up_left_mem le_rfl (Nat.zero_le j₀)
        ((YoungDiagram.mem_cells _).mp hmem)
      have hi_lt : i₀ < n := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hmem₀) hν
      by_cases hj' : j' < k
      · exact Or.inl ⟨lt_of_le_of_lt hi hi_lt, hj'⟩
      · refine Or.inr ⟨i', j' - k, ?_, Prod.ext rfl (by omega)⟩
        exact (YoungDiagram.mem_cells _).mpr (ν.up_left_mem hi (by omega)
          ((YoungDiagram.mem_cells _).mp hmem))

private lemma mem_prependFullCols_iff {n k : ℕ} {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n)
    {i j : ℕ} :
    (i, j) ∈ prependFullCols n k ν hν ↔
      (i < n ∧ j < k) ∨ (k ≤ j ∧ (i, j - k) ∈ ν) := by
  change (i, j) ∈ ((Finset.range n) ×ˢ (Finset.range k)) ∪ (ν.cells.map (shiftRightEmb k)) ↔ _
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map,
    shiftRightEmb_apply, Prod.exists, YoungDiagram.mem_cells]
  constructor
  · rintro (h | ⟨i₀, j₀, hmem, heq⟩)
    · exact Or.inl h
    · obtain ⟨hi₀, hj₀⟩ := Prod.ext_iff.mp heq
      dsimp only at hi₀ hj₀
      subst hi₀
      refine Or.inr ⟨by omega, ?_⟩
      rwa [show j - k = j₀ by omega]
  · rintro (h | ⟨hk, hmem⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j - k, hmem, Prod.ext rfl (by omega)⟩

private lemma card_prependFullCols {n k : ℕ} {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n) :
    (prependFullCols n k ν hν).card = ν.card + n * k := by
  rw [YoungDiagram.card, YoungDiagram.card]
  change (((Finset.range n) ×ˢ (Finset.range k)) ∪ (ν.cells.map (shiftRightEmb k))).card = _
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_map, add_comm]
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_map,
    shiftRightEmb_apply, Prod.exists] at h1 h2
  obtain ⟨i₀, j₀, _, heq⟩ := h2
  obtain ⟨_, hj₀⟩ := Prod.ext_iff.mp heq
  dsimp only at hj₀
  omega

private lemma colLen_prependFullCols_le {n k : ℕ} {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n) :
    (prependFullCols n k ν hν).colLen 0 ≤ n := by
  rw [colLen_le_iff_notMem]
  intro hmem
  rcases (mem_prependFullCols_iff hν).mp hmem with ⟨hn, _⟩ | ⟨_, hνmem⟩
  · omega
  · simp only [Nat.zero_sub] at hνmem
    exact absurd hνmem (colLen_le_iff_notMem.mp hν)

private lemma rowLen_prependFullCols {n k : ℕ} {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n)
    {j : ℕ} (hj : j < n) :
    (prependFullCols n k ν hν).rowLen j = ν.rowLen j + k := by
  refine rowLen_eq_of_mem_iff fun c ↦ ?_
  rw [mem_prependFullCols_iff hν, YoungDiagram.mem_iff_lt_rowLen]
  omega

private def stripFullCols (k : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun p ↦ k ≤ p.2).image fun p ↦ (p.1, p.2 - k)
  isLowerSet := by
    intro a b hab ha
    rcases a with ⟨i, j⟩; rcases b with ⟨i', j'⟩
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Prod.exists] at ha ⊢
    obtain ⟨i₀, j₀, ⟨hmem, hk⟩, heq⟩ := ha
    obtain ⟨hi₀, hj₀⟩ := Prod.ext_iff.mp heq
    dsimp only at hi₀ hj₀
    subst hi₀
    have hj_le : j' + k ≤ j₀ := by
      have hj' : j' ≤ j := hab.2
      omega
    refine ⟨i', j' + k, ⟨(YoungDiagram.mem_cells _).mpr (μ.up_left_mem hab.1 hj_le
      ((YoungDiagram.mem_cells _).mp hmem)), Nat.le_add_left k j'⟩, by ext <;> simp⟩

private lemma mem_stripFullCols_iff {k : ℕ} {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ stripFullCols k μ ↔ (i, j + k) ∈ μ := by
  change (i, j) ∈ (μ.cells.filter fun p ↦ k ≤ p.2).image (fun p ↦ (p.1, p.2 - k)) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells, Prod.exists]
  constructor
  · rintro ⟨i₀, j₀, ⟨hmem, hk⟩, heq⟩
    obtain ⟨hi₀, hj₀⟩ := Prod.ext_iff.mp heq
    dsimp only at hi₀ hj₀
    subst hi₀
    rw [← hj₀, Nat.sub_add_cancel hk]
    exact hmem
  · intro hmem
    exact ⟨i, j + k, ⟨hmem, Nat.le_add_left k j⟩, by simp⟩

private lemma colLen_stripFullCols_le {n : ℕ} {μ : YoungDiagram} :
    (stripFullCols (μ.rowLen (n - 1)) μ).colLen 0 ≤ n - 1 := by
  rw [colLen_le_iff_notMem, mem_stripFullCols_iff, zero_add]
  exact notMem_iff_rowLen_le.mpr le_rfl

private lemma prepend_stripFullCols {n : ℕ} (hn : 1 ≤ n) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    prependFullCols n (μ.rowLen (n - 1)) (stripFullCols (μ.rowLen (n - 1)) μ)
      ((colLen_stripFullCols_le).trans (Nat.sub_le n 1)) = μ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells]
  rw [mem_prependFullCols_iff, mem_stripFullCols_iff]
  constructor
  · rintro (⟨_, hj⟩ | ⟨hk, hmem⟩)
    · have hle : μ.rowLen (n - 1) ≤ μ.rowLen i :=
        μ.rowLen_anti i (n - 1) (by omega)
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hj hle)
    · rwa [Nat.sub_add_cancel hk] at hmem
  · intro hmem
    have hi : i < n := lt_of_lt_of_le
      (YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hmem)) hμ
    by_cases hk : j < μ.rowLen (n - 1)
    · exact Or.inl ⟨hi, hk⟩
    · refine Or.inr ⟨not_lt.mp hk, ?_⟩
      rwa [Nat.sub_add_cancel (not_lt.mp hk)]

private lemma strip_prependFullCols {n k : ℕ} (hn : 1 ≤ n) {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ n - 1) :
    (prependFullCols n k ν (hν.trans (Nat.sub_le n 1))).rowLen (n - 1) = k ∧
      stripFullCols k (prependFullCols n k ν (hν.trans (Nat.sub_le n 1))) = ν := by
  have hrow0 : ν.rowLen (n - 1) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← notMem_iff_rowLen_le]
    exact colLen_le_iff_notMem.mp hν
  have hrow : (prependFullCols n k ν (hν.trans (Nat.sub_le n 1))).rowLen (n - 1) = k := by
    rw [rowLen_prependFullCols _ (by omega), hrow0, zero_add]
  refine ⟨hrow, ?_⟩
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells]
  rw [mem_stripFullCols_iff, mem_prependFullCols_iff]
  constructor
  · rintro (⟨_, hj⟩ | ⟨_, hmem⟩)
    · omega
    · simpa using hmem
  · intro hmem
    exact Or.inr ⟨Nat.le_add_left k j, by simpa using hmem⟩

private lemma card_stripFullCols {n : ℕ} (hn : 1 ≤ n) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    (stripFullCols (μ.rowLen (n - 1)) μ).card + n * μ.rowLen (n - 1) = μ.card := by
  calc (stripFullCols (μ.rowLen (n - 1)) μ).card + n * μ.rowLen (n - 1)
      = (prependFullCols n (μ.rowLen (n - 1)) (stripFullCols (μ.rowLen (n - 1)) μ)
          ((colLen_stripFullCols_le).trans (Nat.sub_le n 1))).card :=
        (card_prependFullCols _).symm
    _ = μ.card := by rw [prepend_stripFullCols hn hμ]

/-- **Full-column Schur shift identity** for `satakeSchurEval`: adding `k` columns of height `n`
(i.e., `μ'.rowLen j = ν.rowLen j + k` for all `j < n`) multiplies $s_\nu(\alpha)$ by
$(\prod_{i=0}^{n-1} \alpha_i)^k$. -/
theorem satakeSchurEval_eq_prod_pow_mul_of_rowLen_eq_add {n k : ℕ} (α : Fin n → ℂ)
    {ν μ' : YoungDiagram} (hν : ν.colLen 0 ≤ n) (hμ' : μ'.colLen 0 ≤ n)
    (hrow : ∀ j < n, μ'.rowLen j = ν.rowLen j + k) :
    satakeSchurEval n α μ' =
      (∏ i : Fin n, α i) ^ k * satakeSchurEval n α ν := by
  rw [satakeSchurEval_def, satakeSchurEval_def]
  rw [TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℂ hν hμ' hrow, map_mul,
    map_pow, map_prod]
  simp only [MvPolynomial.aeval_X]

private lemma satakeSchurEval_prependFullCols {n k : ℕ} (α : Fin n → ℂ) {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ n) :
    satakeSchurEval n α (prependFullCols n k ν hν) =
      (∏ i : Fin n, α i) ^ k * satakeSchurEval n α ν :=
  satakeSchurEval_eq_prod_pow_mul_of_rowLen_eq_add α hν (colLen_prependFullCols_le hν)
    fun _ hj ↦ rowLen_prependFullCols hν hj

/-- When $\left\|\prod_i \alpha_i\right\| = 1$, prepending full columns preserves
$\|s_\nu(\alpha)\|^2$, decomposing `localRSCauchyCoeff n α m` as the convolution of
`kirillovLayerCoeff n α` with the multiples-of-`n` indicator. -/
theorem localRSCauchyCoeff_eq_sum_kirillovLayerCoeff {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → ℂ} (hdet : ‖∏ i : Fin n, α i‖ = 1) (m : ℕ) :
    localRSCauchyCoeff n α m =
      ∑ k ∈ Finset.range (m / n + 1), kirillovLayerCoeff n α (m - n * k) := by
  classical
  rw [localRSCauchyCoeff_def]
  have hsum :
      (∑ k ∈ Finset.range (m / n + 1), kirillovLayerCoeff n α (m - n * k)) =
        ∑ p ∈ (Finset.range (m / n + 1)).sigma fun k ↦ domYoungDiagrams (n - 1) (m - n * k),
          ‖satakeSchurEval n α p.2‖ ^ 2 := by
    simp only [kirillovLayerCoeff_def, Finset.sum_sigma']
  rw [hsum]
  symm
  refine Finset.sum_nbij'
    (fun p : Σ _k : ℕ, YoungDiagram ↦
      if h : p.2.colLen 0 ≤ n - 1 then prependFullCols n p.1 p.2 (h.trans (Nat.sub_le n 1))
      else ⊥)
    (fun μ ↦ ⟨μ.rowLen (n - 1), stripFullCols (μ.rowLen (n - 1)) μ⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, mem_domYoungDiagrams_iff] at hp
    rcases hp with ⟨hk, ⟨hcard, hcol⟩⟩
    simp only [hcol, ↓reduceDIte, mem_domYoungDiagrams_iff]
    have hnk : n * p.1 ≤ m := by
      have hk_le : p.1 ≤ m / n := Nat.lt_succ_iff.mp hk
      exact (Nat.mul_le_mul_left n hk_le).trans (Nat.mul_div_le m n)
    refine ⟨?_, colLen_prependFullCols_le _⟩
    rw [card_prependFullCols, hcard, Nat.sub_add_cancel hnk]
  · intro μ hμ
    rw [mem_domYoungDiagrams_iff] at hμ
    rw [Finset.mem_sigma, Finset.mem_range, mem_domYoungDiagrams_iff]
    have hcs := card_stripFullCols hn hμ.2
    rw [hμ.1] at hcs
    have hnk : n * μ.rowLen (n - 1) ≤ m := by omega
    refine ⟨Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hn).mpr (by dsimp only; linarith)),
      by dsimp only; omega, colLen_stripFullCols_le⟩
  · intro p hp
    rw [Finset.mem_sigma, mem_domYoungDiagrams_iff] at hp
    have hcol : p.2.colLen 0 ≤ n - 1 := hp.2.2
    simp only [hcol, ↓reduceDIte]
    rcases strip_prependFullCols hn (k := p.1) hcol with ⟨hrow, hstr⟩
    ext <;> [exact hrow; rw [hrow, hstr]]
  · intro μ hμ
    rw [mem_domYoungDiagrams_iff] at hμ
    simp only [colLen_stripFullCols_le, ↓reduceDIte]
    exact prepend_stripFullCols hn hμ.2
  · intro p hp
    rw [Finset.mem_sigma, mem_domYoungDiagrams_iff] at hp
    have hcol : p.2.colLen 0 ≤ n - 1 := hp.2.2
    simp only [hcol, ↓reduceDIte]
    rw [satakeSchurEval_prependFullCols α (hcol.trans (Nat.sub_le n 1)), norm_mul,
      norm_pow, hdet, one_pow, one_mul]

/-- Lower bound `1 ≤ localRSCauchyCoeff n α (n * k)` for every `n ≥ 1`, `k : ℕ`, and every
Satake tuple `α` with `‖∏ i, α i‖ = 1` (from the `r = k`, degree-`0` term in the full-column
decomposition). -/
theorem one_le_localRSCauchyCoeff_mul {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℂ}
    (hdet : ‖∏ i : Fin n, α i‖ = 1) (k : ℕ) :
    1 ≤ localRSCauchyCoeff n α (n * k) := by
  rw [localRSCauchyCoeff_eq_sum_kirillovLayerCoeff hn hdet (n * k)]
  have hmem : k ∈ Finset.range (n * k / n + 1) := by
    rw [Finset.mem_range, Nat.mul_div_right k hn]
    exact Nat.lt_succ_self k
  have hsingle := Finset.single_le_sum
    (f := fun r ↦ kirillovLayerCoeff n α (n * k - n * r))
    (fun r _ ↦ kirillovLayerCoeff_nonneg n α _) hmem
  simpa [Nat.sub_self] using hsingle

end FullColumnSchur

/-! ### Section 3: Cauchy Identity Convergence and Local Jacquet--Shalika Satake Bound -/

section LocalSatakeBound

/-- Identification of `localRSCauchyCoeff n α m` with the evaluation of `MvPolynomial.hsymm` on
the pairwise products $\alpha_i \overline{\alpha_j}$. -/
theorem coe_localRSCauchyCoeff_eq_aeval_hsymm (n : ℕ) (α : Fin n → ℂ) (m : ℕ) :
    (localRSCauchyCoeff n α m : ℂ) =
      MvPolynomial.aeval (fun p : Fin n × Fin n ↦ α p.1 * star (α p.2))
        (MvPolynomial.hsymm (Fin n × Fin n) ℂ m) := by
  classical
  rw [← sum_satakeSchurEval_mul_eq_hsymm n n m α (fun j ↦ star (α j)),
    ← Finset.sum_filter_add_sum_filter_not (partitionYoungDiagrams m)
      (fun μ ↦ μ.colLen 0 ≤ n)]
  have hzero :
      (∑ μ ∈ (partitionYoungDiagrams m).filter (fun μ ↦ ¬ μ.colLen 0 ≤ n),
        satakeSchurEval n α μ * satakeSchurEval n (fun j ↦ star (α j)) μ) = 0 := by
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hlt : n < μ.colLen 0 := lt_of_not_ge (Finset.mem_filter.mp hμ).2
    rw [satakeSchurEval_eq_zero_of_lt_colLen α hlt, zero_mul]
  rw [hzero, add_zero, ← domYoungDiagrams_def, localRSCauchyCoeff_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [satakeSchurEval_star, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

private def finSuccPiEquiv (k : ℕ) : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun γ := (γ 0, Fin.tail γ)
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv γ := by
    ext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp [Fin.tail]

private lemma summable_norm_prod_pow_fin :
    ∀ (k : ℕ) (h : Fin k → ℝ), (∀ i, 0 ≤ h i) → (∀ i, h i < 1) →
      Summable (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, h i ^ γ i)
  | 0, _, _, _ => (hasSum_unique _).summable
  | k + 1, h, h0, h1 => by
    have hhead : Summable (fun m : ℕ ↦ h 0 ^ m) :=
      summable_geometric_of_lt_one (h0 0) (h1 0)
    have htail : Summable (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, h i.succ ^ γ i) :=
      summable_norm_prod_pow_fin k (fun i ↦ h i.succ) (fun i ↦ h0 i.succ) (fun i ↦ h1 i.succ)
    have hprod : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        h 0 ^ p.1 * ∏ i : Fin k, h i.succ ^ p.2 i) :=
      hhead.mul_of_nonneg htail (fun m ↦ pow_nonneg (h0 0) m)
        (fun γ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (h0 i.succ) (γ i))
    refine ((Equiv.summable_iff (finSuccPiEquiv k).symm).mpr hprod).congr fun γ ↦ ?_
    change h 0 ^ γ 0 * ∏ i : Fin k, h i.succ ^ (Fin.tail γ i) = ∏ i : Fin (k + 1), h i ^ γ i
    rw [Fin.prod_univ_succ]
    rfl

private lemma hasSum_prod_pow_fin :
    ∀ (k : ℕ) (f : Fin k → ℂ), (∀ i, ‖f i‖ < 1) →
      HasSum (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, f i ^ γ i) (∏ i : Fin k, (1 - f i)⁻¹)
  | 0, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique _
  | k + 1, f, hf => by
    have hhead : HasSum (fun m : ℕ ↦ f 0 ^ m) (1 - f 0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hf 0)
    have htail : HasSum (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, f i.succ ^ γ i)
        (∏ i : Fin k, (1 - f i.succ)⁻¹) :=
      hasSum_prod_pow_fin k (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hhead_norm : Summable (fun m : ℕ ↦ ‖f 0 ^ m‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hf 0)
    have htail_norm : Summable (fun γ : Fin k → ℕ ↦ ‖∏ i : Fin k, f i.succ ^ γ i‖) := by
      simpa [norm_prod, norm_pow] using
        summable_norm_prod_pow_fin k (fun i ↦ ‖f i.succ‖) (fun _ ↦ norm_nonneg _)
          (fun i ↦ hf i.succ)
    have hprod_norm :
        Summable (fun p : ℕ × (Fin k → ℕ) ↦ ‖f 0 ^ p.1 * ∏ i : Fin k, f i.succ ^ p.2 i‖) := by
      simpa only [norm_mul] using
        hhead_norm.mul_of_nonneg htail_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hmul := HasSum.mul hhead htail hprod_norm.of_norm
    rw [Fin.prod_univ_succ]
    refine ((Equiv.hasSum_iff (finSuccPiEquiv k).symm).mpr hmul).congr_fun fun γ ↦ ?_
    change ∏ i : Fin (k + 1), f i ^ γ i = f 0 ^ γ 0 * ∏ i : Fin k, f i.succ ^ (Fin.tail γ i)
    rw [Fin.prod_univ_succ]
    rfl

private lemma hasSum_prod_pow_pi {σ : Type*} [Fintype σ]
    {f : σ → ℂ} (hf : ∀ p : σ, ‖f p‖ < 1) :
    HasSum (fun γ : σ → ℕ ↦ ∏ p : σ, f p ^ γ p) (∏ p : σ, (1 - f p)⁻¹) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hfin := hasSum_prod_pow_fin (Fintype.card σ) (f ∘ e.symm) (fun i ↦ hf (e.symm i))
  have hprod : ∏ i : Fin (Fintype.card σ), (1 - f (e.symm i))⁻¹ = ∏ p : σ, (1 - f p)⁻¹ :=
    Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  dsimp [Function.comp_def] at hfin
  rw [hprod] at hfin
  let pe : (σ → ℕ) ≃ (Fin (Fintype.card σ) → ℕ) :=
    { toFun := fun γ i ↦ γ (e.symm i)
      invFun := fun δ p ↦ δ (e p)
      left_inv := fun γ ↦ by ext p; simp
      right_inv := fun δ ↦ by ext i; simp }
  refine ((Equiv.hasSum_iff pe).mpr hfin).congr_fun fun γ ↦ ?_
  exact (Fintype.prod_equiv e.symm (fun i ↦ f (e.symm i) ^ γ (e.symm i))
    (fun p ↦ f p ^ γ p) fun _ ↦ rfl).symm

/-- **Complex local Cauchy identity**: whenever $\|\alpha_i \overline{\alpha_j} z\| < 1$ for all
$i, j$, the series $\sum_{m \ge 0} \mathrm{localRSCauchyCoeff}(n, \alpha, m) z^m$ converges to
$\mathrm{localRSFactor}(\alpha, z)$. -/
theorem hasSum_localRSCauchyCoeff_mul_pow_complex {n : ℕ} (α : Fin n → ℂ) {z : ℂ}
    (hb : ∀ i j : Fin n, ‖α i * star (α j) * z‖ < 1) :
    HasSum (fun m : ℕ ↦ (localRSCauchyCoeff n α m : ℂ) * z ^ m)
      (localRSFactor α z) := by
  classical
  let f : Fin n × Fin n → ℂ := fun p ↦ α p.1 * star (α p.2) * z
  have hf : ∀ p : Fin n × Fin n, ‖f p‖ < 1 := fun p ↦ hb p.1 p.2
  have hpi := (hasSum_prod_pow_pi hf).tsum_fiberwise (fun γ : Fin n × Fin n → ℕ ↦ ∑ p, γ p)
  have hprod_eq : (∏ p : Fin n × Fin n, (1 - f p)⁻¹) = localRSFactor α z := by
    rw [localRSFactor_def, ← Fintype.prod_prod_type']
  rw [hprod_eq] at hpi
  refine hpi.congr_fun fun m ↦ ?_
  have hfib : (fun γ : Fin n × Fin n → ℕ ↦ ∑ p, γ p) ⁻¹' {m} =
      (Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) m : Set _) := by
    ext γ
    simp [Finset.mem_piAntidiag]
  have htsum :
      (∑' b : ↥((fun γ : Fin n × Fin n → ℕ ↦ ∑ p, γ p) ⁻¹' {m}),
          ∏ p : Fin n × Fin n, f p ^ (b : Fin n × Fin n → ℕ) p) =
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) m,
          ∏ p : Fin n × Fin n, f p ^ γ p := by
    rw [tsum_congr_set_coe (fun γ : Fin n × Fin n → ℕ ↦ ∏ p, f p ^ γ p) hfib]
    exact Finset.tsum_subtype' (Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) m)
      (fun γ : Fin n × Fin n → ℕ ↦ ∏ p, f p ^ γ p)
  rw [htsum, coe_localRSCauchyCoeff_eq_aeval_hsymm, TauCeti.hsymm_eq_sum_piAntidiag ℂ m,
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hm : ∑ p : Fin n × Fin n, γ p = m := (Finset.mem_piAntidiag.mp hγ).1
  rw [map_prod]
  simp only [map_pow, MvPolynomial.aeval_X]
  calc (∏ p : Fin n × Fin n, (α p.1 * star (α p.2)) ^ γ p) * z ^ m
      = (∏ p : Fin n × Fin n, (α p.1 * star (α p.2)) ^ γ p) *
          ∏ p : Fin n × Fin n, z ^ γ p := by
        rw [← hm, ← Finset.prod_pow_eq_pow_sum]
    _ = ∏ p : Fin n × Fin n, f p ^ γ p := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← mul_pow]

/-- **Real local Cauchy identity**: whenever $0 \le r$ and $\|\alpha_i \overline{\alpha_j}\| r < 1$
for all $i, j$, the series $\sum_{m \ge 0} \mathrm{localRSCauchyCoeff}(n, \alpha, m) r^m$
converges to $\mathrm{localRSFactor}(\alpha, r)$. -/
theorem hasSum_localRSCauchyCoeff_mul_pow {n : ℕ} (α : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i j : Fin n, ‖α i * star (α j)‖ * r < 1) :
    HasSum (fun m : ℕ ↦ (localRSCauchyCoeff n α m : ℂ) * (r : ℂ) ^ m)
      (localRSFactor α (r : ℂ)) :=
  hasSum_localRSCauchyCoeff_mul_pow_complex α fun i j ↦ by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] using hb i j

/-- **Main Local Analytic Satake Bound Theorem**:
Given $q > 1$, $n \ge 1$, and a Hermitian Satake tuple $\alpha \colon \mathrm{Fin}\,n \to
\mathbb{C}^\times$ whose Casselman--Shalika mirabolic Kirillov $L^2$-norm series
$\sum_{m \ge 0} \mathrm{kirillovL2Term}(q, 1, n, \alpha, m)$ converges, we have:
1. $\|\alpha_i \overline{\alpha_j}\| < q$ for all $i, j$;
2. The strict Jacquet--Shalika inequality $q^{-1/2} < \|\alpha_i\| < q^{1/2}$ holds for all
   $i : \mathrm{Fin}\,n$;
3. The local Rankin--Selberg Cauchy series converges for all $\mathrm{Re}(s) \ge 1$ to
   $L_v(s, \alpha \times \bar{\alpha}) =
     \prod_{i, j} (1 - \alpha_i \overline{\alpha_j} q^{-s})^{-1}$. -/
theorem satake_bound_of_kirillovL2_summable {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → ℂ} (hHerm : IsHermitianSatakeTuple α)
    (hKir : Summable (kirillovL2Term q 1 n α)) :
    (∀ i j : Fin n, ‖α i * star (α j)‖ < q) ∧
      (∀ i : Fin n, q ^ (-(1 / 2 : ℝ)) < ‖α i‖ ∧ ‖α i‖ < q ^ (1 / 2 : ℝ)) ∧
      (∀ s : ℂ, 1 ≤ s.re →
        HasSum (fun m : ℕ ↦ (localRSCauchyCoeff n α m : ℂ) * (q : ℂ) ^ (-s * (m : ℂ)))
          (localRSFactor α ((q : ℂ) ^ (-s)))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdet : ‖∏ i : Fin n, α i‖ = 1 := hHerm.norm_prod_eq_one
  have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr hq0
  have hq_inv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hqn_lt : (q⁻¹) ^ n < 1 := pow_lt_one₀ hq_inv_pos.le hq_inv_lt (Nat.pos_iff_ne_zero.mp hn)
  let f : ℕ → ℝ := kirillovL2Term q 1 n α
  let g : ℕ → ℝ := Function.extend (fun k : ℕ ↦ n * k) (fun k : ℕ ↦ (q⁻¹) ^ (n * k)) 0
  have hg_summ : Summable g := by
    have hinj : Function.Injective (fun k : ℕ ↦ n * k) := fun a b hab ↦
      mul_left_cancel₀ (Nat.pos_iff_ne_zero.mp hn) hab
    have hgeom : Summable (fun k : ℕ ↦ (q⁻¹) ^ (n * k)) := by
      simpa [pow_mul] using summable_geometric_of_lt_one (pow_nonneg hq_inv_pos.le n) hqn_lt
    exact (hinj.summable_iff (f := g) fun r hr ↦ by
      simp only [g, Set.mem_range] at hr ⊢
      exact Function.extend_apply' _ _ _ hr).mp (hgeom.congr fun k ↦ by
      simp [g, hinj.extend_apply])
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ kirillovL2Term_nonneg hq0.le 1 n α m
  have hg_nn : ∀ r, 0 ≤ g r := by
    intro r
    by_cases hr : ∃ k, n * k = r
    · rcases hr with ⟨k, rfl⟩
      have hinj : Function.Injective (fun k : ℕ ↦ n * k) := fun a b hab ↦
        mul_left_cancel₀ (Nat.pos_iff_ne_zero.mp hn) hab
      simp only [g, hinj.extend_apply]
      exact pow_nonneg hq_inv_pos.le _
    · simp only [g, Function.extend_apply' _ _ _ hr, Pi.zero_apply, le_refl]
  have hprod_summ : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) :=
    hKir.mul_of_nonneg hg_summ hf_nn hg_nn
  have hcauchy_summ : Summable (fun m : ℕ ↦ ∑ r ∈ Finset.range (m + 1), g r * f (m - r)) := by
    have hswap : Summable (fun p : ℕ × ℕ ↦ g p.1 * f p.2) :=
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod_summ).congr fun p ↦ mul_comm (f p.2) (g p.1)
    exact summable_sum_mul_range_of_summable_mul hswap
  have hconv_eq : ∀ m : ℕ,
      (∑ r ∈ Finset.range (m + 1), g r * f (m - r)) =
        localRSCauchyCoeff n α m * (q⁻¹) ^ m := by
    intro m
    have hinj : Function.Injective (fun k : ℕ ↦ n * k) := fun a b hab ↦
      mul_left_cancel₀ (Nat.pos_iff_ne_zero.mp hn) hab
    have hfilter :
        (∑ r ∈ Finset.range (m + 1), g r * f (m - r)) =
          ∑ r ∈ (Finset.range (m + 1)).filter (fun r ↦ n ∣ r), g r * f (m - r) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun r ↦ n ∣ r)]
      have hzero :
          (∑ r ∈ (Finset.range (m + 1)).filter (fun r ↦ ¬ n ∣ r), g r * f (m - r)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnd : ¬ ∃ k, n * k = r := by
          rintro ⟨k, hk⟩
          exact (Finset.mem_filter.mp hr).2 ⟨k, hk.symm⟩
        simp [g, Function.extend_apply' _ _ _ hnd]
      rw [hzero, add_zero]
    rw [hfilter, localRSCauchyCoeff_eq_sum_kirillovLayerCoeff hn hdet m, Finset.sum_mul]
    refine (Finset.sum_nbij'
      (fun k ↦ n * k)
      (fun r ↦ r / n)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : n * k ≤ m := (Nat.mul_le_mul_left n (Nat.lt_succ_iff.mp hk)).trans
        (Nat.mul_div_le m n)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ⟨k, rfl⟩⟩
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_lt, ⟨k, rfl⟩⟩
      rw [Finset.mem_range] at hr_lt ⊢
      rw [Nat.mul_div_right _ hn]
      exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hn).mpr (by linarith))
    · intro k _; exact Nat.mul_div_right k hn
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨k, rfl⟩
      rw [Nat.mul_div_right k hn]
    · intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : n * k ≤ m := (Nat.mul_le_mul_left n (Nat.lt_succ_iff.mp hk)).trans
        (Nat.mul_div_le m n)
      simp only [g, hinj.extend_apply, f, kirillovL2Term_def, neg_one_mul]
      have hpow1 : q ^ (-((m - n * k : ℕ) : ℝ)) = (q⁻¹) ^ (m - n * k) := by
        rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]
      rw [hpow1]
      calc kirillovLayerCoeff n α (m - n * k) * (q⁻¹) ^ m
          = kirillovLayerCoeff n α (m - n * k) * ((q⁻¹) ^ (n * k) * (q⁻¹) ^ (m - n * k)) := by
            rw [← pow_add, Nat.add_sub_cancel' hk_le]
        _ = (q⁻¹) ^ (n * k) * (kirillovLayerCoeff n α (m - n * k) * (q⁻¹) ^ (m - n * k)) := by
            ring
  have hSum1 : Summable (fun m : ℕ ↦ localRSCauchyCoeff n α m * (q⁻¹) ^ m) :=
    hcauchy_summ.congr hconv_eq
  have hbound : ∀ i j : Fin n, ‖α i * star (α j)‖ < q := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ ‖α i‖)
      Finset.univ_nonempty
    let M : ℝ := ‖α i₀‖ ^ 2
    have hM_pos : 0 < M := sq_pos_of_pos (norm_pos_iff.mpr (hHerm.ne_zero i₀))
    have hM_eq : α i₀ * star (α i₀) = (M : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hle_M : ∀ i j : Fin n, ‖α i * star (α j)‖ ≤ M := by
      intro i j
      rw [norm_mul, norm_star]
      calc ‖α i‖ * ‖α j‖ ≤ ‖α i₀‖ * ‖α i₀‖ :=
            mul_le_mul (hi₀ i (Finset.mem_univ i)) (hi₀ j (Finset.mem_univ j))
              (norm_nonneg _) (norm_nonneg _)
        _ = M := (sq _).symm
    suffices hMq : M < q from fun i j ↦ lt_of_le_of_lt (hle_M i j) hMq
    by_contra hnot
    have hq_le_M : q ≤ M := not_lt.mp hnot
    have hinv_le : M⁻¹ ≤ q⁻¹ := inv_anti₀ hq0 hq_le_M
    let B : ℝ := ∑' m : ℕ, localRSCauchyCoeff n α m * (q⁻¹) ^ m
    have hB_nn : 0 ≤ B := tsum_nonneg fun m ↦
      mul_nonneg (localRSCauchyCoeff_nonneg n α m) (pow_nonneg hq_inv_pos.le m)
    let c : ℝ := (2⁻¹ : ℝ) ^ (n * n - 1)
    have hc_pos : 0 < c := by positivity
    let δ : ℝ := min (1 / 2) (c / (2 * (B + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by linarith))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ_le_half (by norm_num)
    have hδ_le_rhs : δ ≤ c / (2 * (B + 1)) := min_le_right _ _
    let r : ℝ := M⁻¹ * (1 - δ)
    have hr_nn : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hM_pos.le) (by linarith)
    have hr_lt_M : r < M⁻¹ := by
      simpa [r] using mul_lt_of_lt_one_right (inv_pos.mpr hM_pos) (by linarith)
    have hr_le_q : r ≤ q⁻¹ := hr_lt_M.le.trans hinv_le
    have hb_r : ∀ i j : Fin n, ‖α i * star (α j)‖ * r < 1 := fun i j ↦
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hle_M i j) hr_nn)
        (by simpa [mul_inv_cancel₀ hM_pos.ne'] using mul_lt_mul_of_pos_left hr_lt_M hM_pos)
    have hHasSum_r := hasSum_localRSCauchyCoeff_mul_pow α hr_nn hb_r
    have hle_B : ‖localRSFactor α (r : ℂ)‖ ≤ B := by
      rw [← hHasSum_r.tsum_eq]
      have hterm_le : ∀ m : ℕ,
          ‖(localRSCauchyCoeff n α m : ℂ) * (r : ℂ) ^ m‖ ≤
            localRSCauchyCoeff n α m * (q⁻¹) ^ m := by
        intro m
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
          (localRSCauchyCoeff_nonneg n α m), Complex.norm_real, Real.norm_of_nonneg hr_nn]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_le_q m)
          (localRSCauchyCoeff_nonneg n α m)
      have hnorm_summ :
          Summable fun m : ℕ ↦ ‖(localRSCauchyCoeff n α m : ℂ) * (r : ℂ) ^ m‖ :=
        hSum1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      exact (norm_tsum_le_tsum_norm hnorm_summ).trans (hnorm_summ.tsum_le_tsum hterm_le hSum1)
    have hge_B : 2 * (B + 1) ≤ ‖localRSFactor α (r : ℂ)‖ := by
      rw [localRSFactor_def, ← Fintype.prod_prod_type', norm_prod]
      let p₀ : Fin n × Fin n := (i₀, i₀)
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n × Fin n)) _ (Finset.mem_univ p₀)]
      have hdiag : ‖(1 - α p₀.1 * star (α p₀.2) * (r : ℂ))⁻¹‖ = (1 - M * r)⁻¹ := by
        rw [norm_inv]
        have hre : (1 : ℂ) - α i₀ * star (α i₀) * (r : ℂ) = ((1 - M * r : ℝ) : ℂ) := by
          rw [hM_eq]; push_cast; ring
        have hpos : 0 < 1 - M * r := by
          rw [sub_pos]
          simpa [mul_inv_cancel₀ hM_pos.ne'] using mul_lt_mul_of_pos_left hr_lt_M hM_pos
        rw [show p₀ = (i₀, i₀) from rfl, hre, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hother : c ≤
          ∏ p ∈ Finset.univ.erase p₀, ‖(1 - α p.1 * star (α p.2) * (r : ℂ))⁻¹‖ := by
        have hcard : (Finset.univ.erase p₀ : Finset (Fin n × Fin n)).card = n * n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin]
        have hprod_ge : ∀ (s : Finset (Fin n × Fin n)) (g : Fin n × Fin n → ℝ),
            (∀ p ∈ s, (2⁻¹ : ℝ) ≤ g p) → (∏ _p ∈ s, (2⁻¹ : ℝ)) ≤ ∏ p ∈ s, g p := by
          intro s g hg
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hg a (Finset.mem_insert_self a s))
              (ih fun p hp ↦ hg p (Finset.mem_insert_of_mem hp))
              (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (le_trans (by positivity) (hg a (Finset.mem_insert_self a s)))
        calc c = ∏ _p ∈ Finset.univ.erase p₀, (2⁻¹ : ℝ) := by
              rw [Finset.prod_const, hcard]
          _ ≤ ∏ p ∈ Finset.univ.erase p₀, ‖(1 - α p.1 * star (α p.2) * (r : ℂ))⁻¹‖ := by
              refine hprod_ge _ _ fun p _ ↦ ?_
              rw [norm_inv]
              have hlt1 : ‖α p.1 * star (α p.2) * (r : ℂ)‖ < 1 := by
                simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn] using hb_r p.1 p.2
              have hle2 : ‖1 - α p.1 * star (α p.2) * (r : ℂ)‖ ≤ 2 := by
                calc ‖1 - α p.1 * star (α p.2) * (r : ℂ)‖
                    ≤ ‖(1 : ℂ)‖ + ‖α p.1 * star (α p.2) * (r : ℂ)‖ := norm_sub_le _ _
                  _ ≤ 1 + 1 := add_le_add (by rw [norm_one]) hlt1.le
                  _ = 2 := by norm_num
              have hpos : 0 < ‖1 - α p.1 * star (α p.2) * (r : ℂ)‖ := by
                have hpos' : 0 < 1 - ‖α p.1 * star (α p.2) * (r : ℂ)‖ := sub_pos.mpr hlt1
                calc 0 < 1 - ‖α p.1 * star (α p.2) * (r : ℂ)‖ := hpos'
                  _ = ‖(1 : ℂ)‖ - ‖α p.1 * star (α p.2) * (r : ℂ)‖ := by rw [norm_one]
                  _ ≤ ‖1 - α p.1 * star (α p.2) * (r : ℂ)‖ := norm_sub_norm_le _ _
              exact inv_anti₀ hpos hle2
      have hMr : 1 - M * r = δ := by
        dsimp only [r]
        rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul, sub_sub_cancel]
      rw [hdiag, hMr]
      have hdiv_le : 2 * (B + 1) ≤ δ⁻¹ * c := by
        calc 2 * (B + 1) = c / (c / (2 * (B + 1))) := by field_simp [hc_pos.ne']
          _ ≤ c / δ := div_le_div_of_nonneg_left hc_pos.le hδ_pos hδ_le_rhs
          _ = δ⁻¹ * c := by rw [div_eq_inv_mul, mul_comm]
      calc 2 * (B + 1) ≤ δ⁻¹ * c := hdiv_le
        _ ≤ δ⁻¹ * ∏ p ∈ Finset.univ.erase p₀, ‖(1 - α p.1 * star (α p.2) * (r : ℂ))⁻¹‖ :=
            mul_le_mul_of_nonneg_left hother (inv_nonneg.mpr hδ_pos.le)
    linarith
  have hnorm_bound : ∀ i : Fin n, q ^ (-(1 / 2 : ℝ)) < ‖α i‖ ∧ ‖α i‖ < q ^ (1 / 2 : ℝ) := by
    have hupper : ∀ i : Fin n, ‖α i‖ < q ^ (1 / 2 : ℝ) := by
      intro i
      have hsq : ‖α i‖ ^ 2 < q := by
        have hb := hbound i i
        rwa [norm_mul, norm_star, ← sq] at hb
      have hsqrt : ‖α i‖ < Real.sqrt q :=
        (Real.lt_sqrt (norm_nonneg _)).mpr (by simpa [sq] using hsq)
      rwa [Real.sqrt_eq_rpow] at hsqrt
    intro i
    have hlow := hHerm.inv_lt_norm_of_forall_lt hupper i
    rw [← Real.rpow_neg hq0.le] at hlow
    exact ⟨hlow, hupper i⟩
  refine ⟨hbound, hnorm_bound, fun s hs ↦ ?_⟩
  have hz_norm : ‖(q : ℂ) ^ (-s)‖ ≤ q⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    simp only [neg_re]
    calc q ^ (-s.re) ≤ q ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
      _ = q⁻¹ := Real.rpow_neg_one q
  have hHasSum_z := hasSum_localRSCauchyCoeff_mul_pow_complex α fun i j ↦ by
    rw [norm_mul]
    calc ‖α i * star (α j)‖ * ‖(q : ℂ) ^ (-s)‖
        ≤ ‖α i * star (α j)‖ * q⁻¹ := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
      _ < q * q⁻¹ := mul_lt_mul_of_pos_right (hbound i j) hq_inv_pos
      _ = 1 := mul_inv_cancel₀ hq0.ne'
  refine hHasSum_z.congr_fun fun m ↦ ?_
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpow : (q : ℂ) ^ (-s * (m : ℂ)) = ((q : ℂ) ^ (-s)) ^ m := by
    rw [Complex.cpow_def_of_ne_zero hqc, Complex.cpow_def_of_ne_zero hqc, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpow]

end LocalSatakeBound

/-! ### Section 4: Sharp $\mathrm{GL}_2$ Complementary-Series and $\mathrm{GL}_2(\mathbb{Q}_2)$
Witnesses -/

section GL2ComplementaryWitness

private def singleRowDiagram (m : ℕ) : YoungDiagram where
  cells := ({0} : Finset ℕ) ×ˢ Finset.range m
  isLowerSet := by
    intro a b hab ha
    rcases a with ⟨i, j⟩; rcases b with ⟨i', j'⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at ha ⊢
    exact ⟨Nat.le_zero.mp (hab.1.trans ha.1.le), lt_of_le_of_lt hab.2 ha.2⟩

private lemma domYoungDiagrams_one_eq (m : ℕ) :
    domYoungDiagrams 1 m = {singleRowDiagram m} := by
  ext μ
  rw [mem_domYoungDiagrams_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, hcol⟩
    have hrow0 : ∀ i j : ℕ, (i, j) ∈ μ → i = 0 := fun i j hij ↦ by
      have hi := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem le_rfl (Nat.zero_le j) hij)) hcol
      omega
    have hcells : μ.cells = ({0} : Finset ℕ) ×ˢ Finset.range (μ.rowLen 0) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_range, YoungDiagram.mem_iff_lt_rowLen]
      constructor
      · intro hij
        have hi0 := hrow0 i j (YoungDiagram.mem_iff_lt_rowLen.mpr hij)
        subst hi0
        exact ⟨rfl, hij⟩
      · rintro ⟨rfl, hj⟩
        exact hj
    have hlen : μ.rowLen 0 = m := by
      have hc : μ.cells.card = μ.rowLen 0 := by
        rw [hcells, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
      exact hc.symm.trans hcard
    ext ⟨i, j⟩
    change (i, j) ∈ μ.cells ↔ (i, j) ∈ ({0} : Finset ℕ) ×ˢ Finset.range m
    rw [hcells, hlen]
  · rintro rfl
    constructor
    · change (({0} : Finset ℕ) ×ˢ Finset.range m).card = m
      simp
    · rw [colLen_le_iff_notMem]
      change (1, 0) ∉ ({0} : Finset ℕ) ×ˢ Finset.range m
      simp

private lemma kirillovLayerCoeff_two_gl2_complementary {q : ℝ} (hq : 0 < q) (σ : ℝ) (m : ℕ) :
    kirillovLayerCoeff 2 ![((q ^ σ : ℝ) : ℂ), ((q ^ (-σ) : ℝ) : ℂ)] m =
      (∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i)) ^ 2 := by
  let α : Fin 2 → ℂ := ![((q ^ σ : ℝ) : ℂ), ((q ^ (-σ) : ℝ) : ℂ)]
  rw [kirillovLayerCoeff_def, show (2 - 1 : ℕ) = 1 from rfl, domYoungDiagrams_one_eq m,
    Finset.sum_singleton, satakeSchurEval_def]
  have hcol : (singleRowDiagram m).colLen 0 ≤ 1 := by
    rw [colLen_le_iff_notMem]
    change (1, 0) ∉ ({0} : Finset ℕ) ×ˢ Finset.range m
    simp
  have hcard : (singleRowDiagram m).card = m := by
    change (({0} : Finset ℕ) ×ˢ Finset.range m).card = m
    simp
  have haeval : MvPolynomial.aeval α (MvPolynomial.hsymm (Fin 2) ℂ m) =
      MvPolynomial.eval α (MvPolynomial.hsymm (Fin 2) ℂ m) := rfl
  rw [TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hcol, hcard, haeval,
    TauCeti.eval_hsymm_fin_two]
  have heq : (∑ i ∈ Finset.range (m + 1), α 0 ^ i * α 1 ^ (m - i)) =
      ((∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i) : ℝ) : ℂ) := by
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
  have hnn : 0 ≤ ∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (pow_nonneg (Real.rpow_pos_of_pos hq _).le _)
        (pow_nonneg (Real.rpow_pos_of_pos hq _).le _)
  rw [heq, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Sharp Kirillov $L^2$-integrability threshold for the $\mathrm{GL}_2$ complementary series:
for $q > 1$ and $\sigma \in \mathbb{R}$, the mirabolic Kirillov $L^2$-norm series of
$\{q^\sigma, q^{-\sigma}\}$ converges if and only if $-1/2 < \sigma < 1/2$. -/
theorem gl2_complementary_kirillov_summable_iff {q : ℝ} (hq : 1 < q) (σ : ℝ) :
    Summable (kirillovL2Term q 1 2 ![((q ^ σ : ℝ) : ℂ), ((q ^ (-σ) : ℝ) : ℂ)]) ↔
      -(1 / 2 : ℝ) < σ ∧ σ < 1 / 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let α : Fin 2 → ℂ := ![((q ^ σ : ℝ) : ℂ), ((q ^ (-σ) : ℝ) : ℂ)]
  constructor
  · intro hKir
    have hHerm := isHermitianSatakeTuple_gl2_complementary hq0 σ
    have hbound := (satake_bound_of_kirillovL2_summable hq (by omega) hHerm hKir).2.1 0
    have hnorm0 : ‖α 0‖ = q ^ σ := by
      simp [α, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hq0 _).le]
    rw [hnorm0, Real.rpow_lt_rpow_left_iff hq, Real.rpow_lt_rpow_left_iff hq] at hbound
    exact hbound
  · rintro ⟨hlo, hhi⟩
    have habs : |σ| < 1 / 2 := abs_lt.mpr ⟨hlo, hhi⟩
    let r : ℝ := q ^ (2 * |σ| - 1)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hq0.le _
    have hr_lt : r < 1 := by
      refine Real.rpow_lt_one_of_one_lt_of_neg hq ?_
      linarith
    have hr_norm_lt : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg hr_nn]
      exact hr_lt
    have hmaj : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) * r ^ m) := by
      have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm_lt
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm_lt).mul_left 2
      have h0 := summable_geometric_of_lt_one hr_nn hr_lt
      exact ((h2.add h1).add h0).congr fun m ↦ by ring
    refine hmaj.of_nonneg_of_le (fun m ↦ kirillovL2Term_nonneg hq0.le 1 2 α m) fun m ↦ ?_
    rw [kirillovL2Term_def, kirillovLayerCoeff_two_gl2_complementary hq0 σ m, neg_one_mul]
    have hterm_le : ∀ i ∈ Finset.range (m + 1),
        (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i) ≤ (q ^ |σ|) ^ m := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : q ^ σ ≤ q ^ |σ| := (Real.rpow_le_rpow_left_iff hq).mpr (le_abs_self σ)
      have h2 : q ^ (-σ) ≤ q ^ |σ| := (Real.rpow_le_rpow_left_iff hq).mpr (neg_le_abs σ)
      calc (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i)
          ≤ (q ^ |σ|) ^ i * (q ^ |σ|) ^ (m - i) :=
            mul_le_mul (pow_le_pow_left₀ (Real.rpow_pos_of_pos hq0 _).le h1 i)
              (pow_le_pow_left₀ (Real.rpow_pos_of_pos hq0 _).le h2 (m - i))
              (pow_nonneg (Real.rpow_pos_of_pos hq0 _).le _)
              (pow_nonneg (Real.rpow_pos_of_pos hq0 _).le _)
        _ = (q ^ |σ|) ^ m := by rw [← pow_add, Nat.add_sub_cancel' him]
    have hsum_le :
        (∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i)) ≤
          ((m : ℝ) + 1) * (q ^ |σ|) ^ m := by
      calc (∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i))
          ≤ ∑ _i ∈ Finset.range (m + 1), (q ^ |σ|) ^ m := Finset.sum_le_sum hterm_le
        _ = ((m : ℝ) + 1) * (q ^ |σ|) ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (Real.rpow_pos_of_pos hq0 _).le _)
        (pow_nonneg (Real.rpow_pos_of_pos hq0 _).le _)
    have hsq_le :
        (∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i)) ^ 2 ≤
          ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) * ((q ^ |σ|) ^ 2) ^ m := by
      have h1 := pow_le_pow_left₀ hsum_nn hsum_le 2
      calc (∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i)) ^ 2
          ≤ (((m : ℝ) + 1) * (q ^ |σ|) ^ m) ^ 2 := h1
        _ = ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) * ((q ^ |σ|) ^ 2) ^ m := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]; ring
    have hr_pow : ((q ^ |σ|) ^ 2) ^ m * q ^ (-(m : ℝ)) = r ^ m := by
      have hbase : (q ^ |σ|) ^ 2 * q⁻¹ = r := by
        rw [← Real.rpow_two, ← Real.rpow_mul hq0.le, ← Real.rpow_neg_one q,
          ← Real.rpow_add hq0, mul_comm |σ| 2, ← sub_eq_add_neg]
      rw [← hbase, mul_pow, inv_pow, ← Real.rpow_natCast q m, ← Real.rpow_neg hq0.le]
    calc (∑ i ∈ Finset.range (m + 1), (q ^ σ) ^ i * (q ^ (-σ)) ^ (m - i)) ^ 2 * q ^ (-(m : ℝ))
        ≤ (((m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) * ((q ^ |σ|) ^ 2) ^ m) * q ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg hq0.le _)
      _ = ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) * r ^ m := by rw [mul_assoc, hr_pow]

/-- Sharp boundary divergence at the trivial-representation parameters $\sigma = \pm 1/2$:
for any $q > 1$, the Kirillov $L^2$-series for $\{q^{1/2}, q^{-1/2}\}$ diverges. -/
theorem not_gl2_complementary_kirillov_summable_half {q : ℝ} (hq : 1 < q) :
    ¬ Summable (kirillovL2Term q 1 2
        ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]) ∧
    ¬ Summable (kirillovL2Term q 1 2
        ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)]) := by
  constructor
  · rw [gl2_complementary_kirillov_summable_iff hq]
    rintro ⟨_, hlt⟩
    linarith
  · have heq : ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)] =
        ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), ((q ^ (-(-(1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ)] := by
      norm_num
    rw [heq, gl2_complementary_kirillov_summable_iff hq]
    rintro ⟨hlt, _⟩
    linarith

private lemma mem_maxUnipotent_upperTwo {F : Type*} [Field F] (x : F) :
    (⟨!![1, x; 0, 1], !![1, -x; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩ : GL (Fin 2) F) ∈
        AutomorphicForm.maxUnipotentSubgroup F 2 := by
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have hij' : i = j := hij
    subst hij'
    fin_cases i <;> simp
  · change j.1 < i.1 at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · have hij' : i = j := hij
    subst hij'
    fin_cases i <;> simp
  · change j.1 < i.1 at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Joint concrete witness for $\mathrm{GL}_2$ complementary-series bounds and non-generic
unitarity:
1. There is a strictly non-tempered $\mathrm{GL}_2$ complementary-series Satake pair
   ($\sigma = 1/4$, $q = 2$) with convergent Kirillov $L^2$-series and strict bound
   $2^{-1/2} < \|\alpha_i\| < 2^{1/2}$;
2. At the trivial-representation boundary $\sigma = 1/2$, the Kirillov $L^2$-series diverges;
3. On $\mathrm{GL}_2(\mathbb{Q}_2)$, the trivial character `oneDimCharRep 1` is unitary, and there
   exists a nontrivial additive character $\psi \colon \mathbb{Q}_2 \to \mathbb{C}^\times$ for
   which `oneDimCharRep 1` is not $\psi$-generic;
4. Over $\mathbb{Q}_2$, `mirabolicDiagUnit (Fin.snoc a' 1)` lies in
   `glMirabolicSubgroup ℚ_[2] 2` and satisfies `glBorelModularChar_snoc_one`. -/
theorem exists_gl2_complementary_satake_witness :
    (let α := ![((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ), ((2 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)];
      IsHermitianSatakeTuple α ∧ Summable (kirillovL2Term 2 1 2 α) ∧
        ∀ i : Fin 2, (2 : ℝ) ^ (-(1 / 2 : ℝ)) < ‖α i‖ ∧ ‖α i‖ < (2 : ℝ) ^ (1 / 2 : ℝ)) ∧
    ¬ Summable (kirillovL2Term 2 1 2 ![((2 ^ (1 / 2 : ℝ) : ℝ) : ℂ),
      ((2 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]) ∧
    IsUnitaryRep (oneDimCharRep (1 : GL (Fin 2) ℚ_[2] →* ℂ)) ∧
    (∃ ψ : AddChar ℚ_[2] ℂ, ¬ IsGenericWhittakerRep ψ (oneDimCharRep (1 : GL (Fin 2) ℚ_[2] →* ℂ))) ∧
    (∀ a' : Fin 1 → ℚ_[2]ˣ,
      mirabolicDiagUnit (Fin.snoc a' (1 : ℚ_[2]ˣ)) ∈ glMirabolicSubgroup ℚ_[2] 2 ∧
      (glBorelModularChar ℚ_[2] (Fin.snoc a' (1 : ℚ_[2]ˣ)) : ℝ) =
        (glBorelModularChar ℚ_[2] a' : ℝ) * (detModulusChar ℚ_[2] 1 (mirabolicDiagUnit a') : ℝ))
          := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  let α : Fin 2 → ℂ := ![((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ), ((2 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
  have hHerm : IsHermitianSatakeTuple α :=
    isHermitianSatakeTuple_gl2_complementary (by positivity) (1 / 4)
  have hKir : Summable (kirillovL2Term 2 1 2 α) :=
    (gl2_complementary_kirillov_summable_iff h2 (1 / 4)).mpr (by norm_num)
  have hSat := (satake_bound_of_kirillovL2_summable h2 (by omega) hHerm hKir).2.1
  have hHalf := (not_gl2_complementary_kirillov_summable_half h2).1
  have hUnit : IsUnitaryRep (oneDimCharRep (1 : GL (Fin 2) ℚ_[2] →* ℂ)) := by
    rw [isUnitaryRep_iff]
    refine ⟨{
      inner := fun x y ↦ starRingEnd ℂ x * y
      conj_inner_symm := fun x y ↦ by simp [mul_comm]
      re_inner_nonneg := fun x ↦ by rw [mul_comm, Complex.mul_conj]; exact Complex.normSq_nonneg x
      add_left := fun x y z ↦ by simp [add_mul]
      smul_left := fun x y c ↦ by simp [mul_assoc]
      definite := fun x hx ↦ by
        rw [mul_comm, Complex.mul_conj] at hx
        exact Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hx) },
      fun _ _ _ ↦ by simp⟩
  have hNonGen : ∃ ψ : AddChar ℚ_[2] ℂ,
      ¬ IsGenericWhittakerRep ψ (oneDimCharRep (1 : GL (Fin 2) ℚ_[2] →* ℂ)) := by
    obtain ⟨ψ₀, hψ₀1⟩ :=
      Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℚ_[2]) ≠ 0)
    let ψ : AddChar ℚ_[2] ℂ :=
      { toFun := fun x ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * ((ψ₀ x : ℚ) : ℂ))
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y ↦ by simp [map_add, mul_add, Complex.exp_add] }
    have hψ1 : ψ 1 ≠ 1 := by
      have hval : ψ 1 = -1 := by
        change Complex.exp ((Real.pi : ℂ) * Complex.I * ((ψ₀ 1 : ℚ) : ℂ)) = -1
        rw [hψ₀1, Rat.cast_one, mul_one, Complex.exp_pi_mul_I]
      rw [hval]
      norm_num
    refine ⟨ψ, ?_⟩
    rw [isGenericWhittakerRep_iff]
    intro _
    obtain ⟨f, hf⟩ :=
      exists_ne (0 : GenericWhittakerSpace ψ (oneDimCharRep (1 : GL (Fin 2) ℚ_[2] →* ℂ)))
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    let u₀ : AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 2 :=
      ⟨_, mem_maxUnipotent_upperTwo (1 : ℚ_[2])⟩
    have hsup : AutomorphicForm.superdiagSum u₀.1.val = 1 := by
      rw [AutomorphicForm.superdiagSum_def]
      simp [Fin.sum_univ_two, Finset.sum_filter, u₀]
    have hint := Representation.IntertwiningMap.isIntertwining _ _ f u₀ z
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, oneDimCharRep_apply,
      MonoidHom.one_apply, one_mul, genericUnipotentAddChar_apply, hsup] at hint
    have hfz : (1 - ψ 1) * f z = 0 := by
      have : f z = ψ 1 * f z := hint
      linear_combination this
    exact (mul_eq_zero.mp hfz).resolve_left (sub_ne_zero.mpr (Ne.symm hψ1))
  exact ⟨⟨hHerm, hKir, hSat⟩, hHalf, hUnit, hNonGen, fun a' ↦
    ⟨mirabolicDiagUnit_snoc_one_mem 1 a', glBorelModularChar_snoc_one ℚ_[2] 1 a'⟩⟩

end GL2ComplementaryWitness

end JacquetShalika
