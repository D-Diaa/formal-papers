/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.ChainRule
public import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.NumberTheory.DiophantineApproximation.Roth.IndexEstimate
import TauCeti.RingTheory.MvPolynomial.WeightedIndex

/-!
# Multihomogeneous Hyperplane Roth's Lemma

We prove Evertse's multihomogeneous hyperplane Roth's lemma (Evertse 1996, Lemma 25) over an
arbitrary number field `K`, reducing directly to `TauCeti.weightedIndex_le_of_logHeight_le`:

Let `P ≠ 0` in `MvPolynomial (Fin m × Fin n) K` (`m ≥ 1`, `n ≥ 2`) be multihomogeneous of
positive multidegree `d : Fin m → ℕ` with lacunary decay `d (h + 1) ≤ σ * d h`
(`0 < σ ≤ 1 / 2`). For nonzero hyperplane functionals `M h : Fin n → K` whose kernels are
spanned by `b h : τ → Fin n → K`, if
`σ⁻¹ * (P.logHeight + 4 * m * d 0 * [K : ℚ]) ≤ d h * (Height.logHeight (M h) / (n - 1))`
for every `h : Fin m`, then for every `θ > 2 * m * σ ^ (1 / 2 ^ (m - 1))` there exists a Hasse
derivative order `I : Fin m × Fin n →₀ ℕ` of weighted block order
`∑ h, (∑ l, I (h, l)) / d h < θ` whose block-linear restriction to `∏ h, ker (M h)` is
nonzero.

## Main declarations

- `NumberField.exists_pair_logHeight_le_mul_logHeight₁_neg_div`: extracts two distinct coordinates
  `i₀ ≠ j₁` of a nonzero vector `M : Fin n → K` with `M i₀ ≠ 0` and
  `Height.logHeight M ≤ (n - 1) * Height.logHeight₁ (-M j₁ / M i₀)`.
- `NumberField.exists_hasseDeriv_blockLinearForm_ne_zero`: multihomogeneous hyperplane Roth's
  lemma.
-/

public noncomputable section

open Finset MvPolynomial
open scoped BigOperators ENNReal

namespace NumberField

/-! ### Coordinate-ratio height lower bound -/

/-- For a nonzero vector `M : Fin n → K` (`n ≥ 2`), there exist distinct indices `i₀ ≠ j₁`
with `M i₀ ≠ 0` and
`Height.logHeight M ≤ (n - 1) * Height.logHeight₁ (-M j₁ / M i₀)`. -/
theorem exists_pair_logHeight_le_mul_logHeight₁_neg_div
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 2 ≤ n)
    {M : Fin n → K} (hM : M ≠ 0) :
    ∃ i₀ j₁ : Fin n, i₀ ≠ j₁ ∧ M i₀ ≠ 0 ∧
      Height.logHeight M ≤ ((n - 1 : ℕ) : ℝ) * Height.logHeight₁ (-M j₁ / M i₀) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, M i₀ ≠ 0 := Function.ne_iff.mp hM
  let x : Fin n → K := (M i₀)⁻¹ • M
  have hx_i₀ : x i₀ = 1 := by simp [x, inv_mul_cancel₀ hi₀]
  have hx_ht : Height.logHeight x = Height.logHeight M :=
    Height.logHeight_smul_eq_logHeight M (inv_ne_zero hi₀)
  -- Express `x` as a coordinate projection of the tensor product `∏_{l ≠ i₀} ![x l, 1]`.
  let α := {l : Fin n // l ≠ i₀}
  let y : α → Fin 2 → K := fun l ↦ ![x l.1, 1]
  have hy_ne (l : α) : y l ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp [y] at this
  let f : Fin n → α → Fin 2 := fun j l ↦ if l.1 = j then 0 else 1
  have hx_eq : x = (fun g : α → Fin 2 ↦ ∏ l : α, y l (g l)) ∘ f := by
    ext j
    simp only [Function.comp_apply, f]
    by_cases hj : j = i₀
    · subst hj
      rw [hx_i₀]
      symm
      refine Finset.prod_eq_one fun l _ ↦ ?_
      simp [y, l.2]
    · let l₀ : α := ⟨j, hj⟩
      rw [Finset.prod_eq_single l₀]
      · simp [y, l₀]
      · intro l _ hl
        have hne : l.1 ≠ j := fun h ↦ hl (Subtype.ext h)
        simp [y, hne]
      · intro h; exact absurd (Finset.mem_univ l₀) h
  have hsum_le : Height.logHeight M ≤ ∑ l : α, Height.logHeight₁ (x l.1) := by
    calc Height.logHeight M = Height.logHeight x := hx_ht.symm
      _ ≤ Height.logHeight (fun g : α → Fin 2 ↦ ∏ l : α, y l (g l)) := by
          rw [hx_eq]; exact Height.logHeight_comp_le f _
      _ = ∑ l : α, Height.logHeight (y l) := Height.logHeight_fun_prod_eq hy_ne
      _ = ∑ l : α, Height.logHeight₁ (x l.1) :=
          Finset.sum_congr rfl fun l _ ↦ (Height.logHeight₁_eq_logHeight (x l.1)).symm
  have hcard_α : Fintype.card α = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hα_nonempty : (Finset.univ : Finset α).Nonempty := by
    have hpos : 0 < Fintype.card α := by omega
    exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)
  obtain ⟨l₁, _, hl₁_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset α) (fun l ↦ Height.logHeight₁ (x l.1))
      hα_nonempty
  refine ⟨i₀, l₁.1, l₁.2.symm, hi₀, ?_⟩
  have hmax : ∑ l : α, Height.logHeight₁ (x l.1) ≤
      ((n - 1 : ℕ) : ℝ) * Height.logHeight₁ (x l₁.1) := by
    calc ∑ l : α, Height.logHeight₁ (x l.1)
        ≤ ∑ _l : α, Height.logHeight₁ (x l₁.1) :=
          Finset.sum_le_sum fun l _ ↦ hl₁_max l (Finset.mem_univ l)
      _ = (Fintype.card α : ℝ) * Height.logHeight₁ (x l₁.1) := by simp
      _ = ((n - 1 : ℕ) : ℝ) * Height.logHeight₁ (x l₁.1) := by rw [hcard_α]
  have hneg : Height.logHeight₁ (x l₁.1) = Height.logHeight₁ (-M l₁.1 / M i₀) := by
    have h1 : x l₁.1 = M l₁.1 / M i₀ := by simp [x, div_eq_inv_mul]
    rw [h1, neg_div, Height.logHeight₁_neg]
  rw [← hneg]
  exact hsum_le.trans hmax

/-! ### Auxiliary monomial-coefficient identity -/

private theorem coeff_mul_monomial_one {R σ : Type*} [CommSemiring R]
    (F : MvPolynomial σ R) (α α₀ : σ →₀ ℕ) :
    (F * monomial α 1).coeff α₀ = if α ≤ α₀ then F.coeff (α₀ - α) else 0 := by
  classical
  rw [F.as_sum, Finset.sum_mul, coeff_sum]
  simp only [monomial_mul_monomial, mul_one, coeff_monomial]
  split_ifs with hle
  · rw [Finset.sum_eq_single (α₀ - α)]
    · simp [tsub_add_cancel_of_le hle]
    · intro b _ hb
      have hne : b + α ≠ α₀ := fun h ↦ hb (by rw [← h, add_tsub_cancel_right])
      simp [hne]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      split_ifs <;> rfl
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : b + α ≠ α₀ := fun h ↦ hle (h ▸ le_add_left le_rfl)
    simp [hne]

/-! ### Multihomogeneous Hyperplane Roth's Lemma -/

/-- **Multihomogeneous Hyperplane Roth's Lemma** (Evertse 1996, Lemma 25).
Let `P ≠ 0` in `MvPolynomial (Fin m × Fin n) K` (`m ≥ 1`, `n ≥ 2`) be multihomogeneous of
positive multidegree `d : Fin m → ℕ` with lacunary decay `d (h + 1) ≤ σ * d h`
(`0 < σ ≤ 1 / 2`). Let `M h : Fin n → K` be nonzero hyperplane functionals whose kernels are
spanned by `b h : τ → Fin n → K`. If
`σ⁻¹ * (P.logHeight + 4 * m * d 0 * [K : ℚ]) ≤ d h * (Height.logHeight (M h) / (n - 1))`
for every `h : Fin m`, then for every `θ > 2 * m * σ ^ (1 / 2 ^ (m - 1))` there exists a Hasse
derivative order `I : Fin m × Fin n →₀ ℕ` of weighted block order
`∑ h, (∑ l, I (h, l)) / d h < θ` such that
`aeval (blockLinearForm (fun h l a ↦ b h a l)) (hasseDeriv I P) ≠ 0`. -/
theorem exists_hasseDeriv_blockLinearForm_ne_zero
    {K τ : Type*} [Field K] [NumberField K] [Fintype τ]
    {m n : ℕ} [NeZero m] (hn : 2 ≤ n)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    {P : MvPolynomial (Fin m × Fin n) K} (hP : P ≠ 0) (hP_hom : P.IsMultiHomogeneous d)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2)
    (hratio : ∀ h h' : Fin m, (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h)
    {M : Fin m → Fin n → K} (hM : ∀ h, M h ≠ 0)
    {b : Fin m → τ → Fin n → K}
    (hb : ∀ h (x : Fin n → K), (∑ l, M h l * x l = 0) →
      ∃ c : τ → K, ∀ l, x l = ∑ a, c a * b h a l)
    (hM_ht : ∀ h : Fin m,
      σ⁻¹ * (P.logHeight + 4 * m * d 0 * Module.finrank ℚ K) ≤
        d h * (Height.logHeight (M h) / ((n - 1 : ℕ) : ℝ)))
    {θ : ℝ} (hθ : 2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) < θ) :
    ∃ I : Fin m × Fin n →₀ ℕ,
      ∑ h : Fin m, (∑ l : Fin n, (I (h, l) : ℝ)) / d h < θ ∧
      aeval (blockLinearForm (fun h l a ↦ b h a l)) (hasseDeriv I P) ≠ 0 := by
  classical
  -- Step 1: Pick `i₀ h ≠ j₁ h` maximizing `logHeight₁ (-M h j₁ / M h i₀)`.
  have hpair (h : Fin m) : ∃ i₀ j₁ : Fin n, i₀ ≠ j₁ ∧ M h i₀ ≠ 0 ∧
      Height.logHeight (M h) ≤
        ((n - 1 : ℕ) : ℝ) * Height.logHeight₁ (-M h j₁ / M h i₀) :=
    exists_pair_logHeight_le_mul_logHeight₁_neg_div hn (hM h)
  choose i₀ j₁ hij hi₀_ne hht_pair using hpair
  let β : Fin m → K := fun h ↦ -M h (j₁ h) / M h (i₀ h)
  let γ : Fin m → Fin n → K := fun h l ↦ M h l / M h (i₀ h)
  -- Partition each block's coordinates into `{i₀ h}`, `{j₁ h}`, and `V_h`.
  let V : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p ↦ p.2 ≠ i₀ p.1 ∧ p.2 ≠ j₁ p.1
  let Vblock (h : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun l ↦ l ≠ i₀ h ∧ l ≠ j₁ h
  let projV : (Fin m × Fin n →₀ ℕ) → (Fin m × Fin n →₀ ℕ) :=
    Finsupp.filter (fun p ↦ p ∈ V)
  -- Step 2: Pick a minimal-degree `V`-exponent `α₀` appearing in `P.support`.
  have hP_supp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ :=
    Finset.exists_min_image (P.support.image projV) (fun α ↦ α.degree) (hP_supp_ne.image projV)
  have hα₀_le_eq : ∀ μ ∈ P.support, projV μ ≤ α₀ → projV μ = α₀ := by
    intro μ hμ hle
    have hdeg_le : (projV μ).degree ≤ α₀.degree := by
      simp only [Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun p _ ↦ hle p
    have hdeg_ge : α₀.degree ≤ (projV μ).degree :=
      hα₀_min (projV μ) (Finset.mem_image_of_mem projV hμ)
    have hdeg_eq : (projV μ).degree = α₀.degree := le_antisymm hdeg_le hdeg_ge
    ext p
    have hsum_eq : ∑ q : Fin m × Fin n, projV μ q = ∑ q : Fin m × Fin n, α₀ q := by
      simpa only [Finsupp.degree_eq_sum] using hdeg_eq
    exact (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hle q)).mp hsum_eq p (Finset.mem_univ p)
  -- Step 3: Slice `P` at `projV μ = α₀` and project onto the `(h, i₀ h)` coordinates.
  let S₀ : Finset (Fin m × Fin n →₀ ℕ) := P.support.filter fun μ ↦ projV μ = α₀
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨μ₀, hμ₀, hproj₀⟩ := Finset.mem_image.mp hα₀_mem
    exact ⟨μ₀, Finset.mem_filter.mpr ⟨hμ₀, hproj₀⟩⟩
  let π : (Fin m × Fin n →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun μ ↦ Finsupp.equivFunOnFinite.symm fun h ↦ μ (h, i₀ h)
  have hπ_apply (μ : Fin m × Fin n →₀ ℕ) (h : Fin m) : π μ h = μ (h, i₀ h) := rfl
  have hπ_inj : Set.InjOn π S₀ := by
    intro μ₁ hμ₁ μ₂ hμ₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hμ₁ hμ₂
    ext ⟨h, l⟩
    by_cases hl1 : l = i₀ h
    · subst hl1
      exact DFunLike.congr_fun heq h
    · by_cases hl2 : l = j₁ h
      · subst hl2
        have hsum1 : ∑ l' : Fin n, μ₁ (h, l') = d h :=
          isMultiHomogeneous_iff.mp hP_hom μ₁ (mem_support_iff.mp hμ₁.1) h
        have hsum2 : ∑ l' : Fin n, μ₂ (h, l') = d h :=
          isMultiHomogeneous_iff.mp hP_hom μ₂ (mem_support_iff.mp hμ₂.1) h
        have hrest : ∀ l' ∈ Finset.univ.erase (j₁ h), μ₁ (h, l') = μ₂ (h, l') := by
          intro l' hl'
          have hne_j : l' ≠ j₁ h := (Finset.mem_erase.mp hl').1
          by_cases hne_i : l' = i₀ h
          · subst hne_i; exact DFunLike.congr_fun heq h
          · have hpV : (h, l') ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i, hne_j⟩
            have h1 : projV μ₁ (h, l') = projV μ₂ (h, l') := by rw [hμ₁.2, hμ₂.2]
            simpa [projV, Finsupp.filter_apply, hpV] using h1
        have h1' :=
          Finset.add_sum_erase Finset.univ (fun l' ↦ μ₁ (h, l')) (Finset.mem_univ (j₁ h))
        have h2' :=
          Finset.add_sum_erase Finset.univ (fun l' ↦ μ₂ (h, l')) (Finset.mem_univ (j₁ h))
        have hsum_er :
            ∑ l' ∈ Finset.univ.erase (j₁ h), μ₁ (h, l') =
              ∑ l' ∈ Finset.univ.erase (j₁ h), μ₂ (h, l') :=
          Finset.sum_congr rfl hrest
        omega
      · have hpV : (h, l) ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl1, hl2⟩
        have h1 : projV μ₁ (h, l) = projV μ₂ (h, l) := by rw [hμ₁.2, hμ₂.2]
        simpa [projV, Finsupp.filter_apply, hpV] using h1
  let q : MvPolynomial (Fin m) K := ∑ μ ∈ S₀, monomial (π μ) (P.coeff μ)
  have hq_coeff (μ : Fin m × Fin n →₀ ℕ) (hμ : μ ∈ S₀) :
      q.coeff (π μ) = P.coeff μ := by
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro μ' hμ' hne
      have hne' : π μ' ≠ π μ := fun h ↦ hne (hπ_inj hμ' hμ h)
      simp [hne']
    · intro h; exact absurd hμ h
  have hq_ne : q ≠ 0 := by
    obtain ⟨μ₀, hμ₀⟩ := hS₀_ne
    intro h0
    have hc := hq_coeff μ₀ hμ₀
    rw [h0] at hc
    simp only [AddMonoidAlgebra.coeff_zero] at hc
    exact (mem_support_iff.mp (Finset.mem_filter.mp hμ₀).1) hc.symm
  have hq_supp : q.support ⊆ S₀.image π := by
    intro k hk
    rw [mem_support_iff] at hk
    simp only [q, coeff_sum, coeff_monomial] at hk
    obtain ⟨μ, hμ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hkeq : π μ = k := by
      by_contra hne
      exact hterm (by simp [hne])
    exact Finset.mem_image.mpr ⟨μ, hμ, hkeq⟩
  have hq_deg (h : Fin m) : q.degreeOf h ≤ d h := by
    rw [degreeOf_le_iff]
    intro k hk
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (hq_supp hk)
    have hsum :=
      isMultiHomogeneous_iff.mp hP_hom μ (mem_support_iff.mp (Finset.mem_filter.mp hμ).1) h
    have hle : μ (h, i₀ h) ≤ ∑ l : Fin n, μ (h, l) :=
      Finset.single_le_sum (f := fun l ↦ μ (h, l)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ _)
    exact hle.trans_eq hsum
  have hq_ht : q.logHeight ≤ P.logHeight := by
    have h1 : q.logHeight = Height.logHeight (fun k : S₀.image π ↦ q.coeff k.1) :=
      MvPolynomial.logHeight_eq_coeff q (S₀.image π) hq_supp
    have h2 : P.logHeight = Height.logHeight (fun μ : P.support ↦ P.coeff μ.1) :=
      MvPolynomial.logHeight_eq_coeff P P.support Subset.rfl
    let e : S₀ ≃ S₀.image π := Equiv.ofBijective
      (fun μ ↦ ⟨π μ.1, Finset.mem_image_of_mem π μ.2⟩)
      ⟨fun μ₁ μ₂ h ↦ Subtype.ext (hπ_inj μ₁.2 μ₂.2 (congrArg Subtype.val h)),
       fun ⟨k, hk⟩ ↦ by
         obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hk
         exact ⟨⟨μ, hμ⟩, rfl⟩⟩
    let incl : S₀ → P.support := fun μ ↦ ⟨μ.1, (Finset.mem_filter.mp μ.2).1⟩
    have hcomp : (fun k : S₀.image π ↦ q.coeff k.1) ∘ e =
        (fun μ : P.support ↦ P.coeff μ.1) ∘ incl := by
      ext μ
      exact hq_coeff μ.1 μ.2
    rw [h1, h2, ← Height.logHeight_comp_equiv e, hcomp]
    exact Height.logHeight_comp_le incl _
  -- Step 4: Apply Roth's lemma (`TauCeti.weightedIndex_le_of_logHeight_le`) to `q`.
  have hβ_cond (h : Fin m) :
      σ⁻¹ * (q.logHeight + 4 * m * d 0 * Module.finrank ℚ K) ≤
        d h * Height.logHeight₁ (β h) := by
    have h1 : σ⁻¹ * (q.logHeight + 4 * m * d 0 * Module.finrank ℚ K) ≤
        σ⁻¹ * (P.logHeight + 4 * m * d 0 * Module.finrank ℚ K) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hσ₀.le)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by omega) hn)
    have h2 : Height.logHeight (M h) / ((n - 1 : ℕ) : ℝ) ≤ Height.logHeight₁ (β h) :=
      (div_le_iff₀ hn1_pos).mpr (by simpa [β, mul_comm] using hht_pair h)
    calc σ⁻¹ * (q.logHeight + 4 * m * d 0 * Module.finrank ℚ K)
        ≤ σ⁻¹ * (P.logHeight + 4 * m * d 0 * Module.finrank ℚ K) := h1
      _ ≤ d h * (Height.logHeight (M h) / ((n - 1 : ℕ) : ℝ)) := hM_ht h
      _ ≤ d h * Height.logHeight₁ (β h) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hroth :=
    TauCeti.weightedIndex_le_of_logHeight_le hq_ne hd hq_deg hσ₀ hσ hratio β hβ_cond
  -- Step 5: Assume all weighted-order `< θ` hyperplane restrictions vanish and derive a
  -- contradiction by showing `ENNReal.ofReal θ ≤ weightedIndex d β q`.
  by_contra hvan
  push Not at hvan
  have hind_ge : ENNReal.ofReal θ ≤ weightedIndex d β q := by
    refine ofReal_le_weightedIndex_of_eval_hasseDeriv_eq_zero hq_deg fun j _ hj_lt ↦ ?_
    let I : Fin m × Fin n →₀ ℕ := ∑ h : Fin m, Finsupp.single (h, i₀ h) (j h)
    have hI_apply (h : Fin m) (l : Fin n) : I (h, l) = if l = i₀ h then j h else 0 := by
      change (Finsupp.applyAddHom (h, l))
          (∑ h' : Fin m, Finsupp.single (h', i₀ h') (j h')) = _
      rw [map_sum, Finset.sum_eq_single h]
      · simp [Finsupp.applyAddHom_apply, Finsupp.single_apply, eq_comm]
      · intro h' _ hne
        simp [Finsupp.applyAddHom_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ h) hm
    have hI_sum (h : Fin m) : ∑ l : Fin n, (I (h, l) : ℝ) = j h := by
      have h1 :
          ∑ l : Fin n, (I (h, l) : ℝ) = ∑ l : Fin n, if l = i₀ h then (j h : ℝ) else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by rw [hI_apply]; split_ifs <;> simp
      rw [h1]
      simp [Finset.sum_ite_eq']
    have hI_lt : ∑ h : Fin m, (∑ l : Fin n, (I (h, l) : ℝ)) / d h < θ := by
      simpa only [hI_sum] using hj_lt
    have hblock_zero :
        aeval (blockLinearForm (fun h l a ↦ b h a l)) (hasseDeriv I P) = 0 :=
      hvan I hI_lt
    -- Define affine parameterization `g` of `∏_h ker (M h)` in terms of `V`-variables.
    let g : Fin m × Fin n → MvPolynomial (Fin m × Fin n) K := fun p ↦
      if p.2 = i₀ p.1 then
        C (β p.1) - ∑ l' ∈ Vblock p.1, C (γ p.1 l') * X (p.1, l')
      else if p.2 = j₁ p.1 then 1
      else X p
    have hgaeval_zero : aeval g (hasseDeriv I P) = 0 := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [map_zero]
      have hcomp : ∀ Q : MvPolynomial (Fin m × Fin n) K,
          eval y (aeval g Q) = eval (fun p ↦ eval y (g p)) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i hp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp]
      rw [hcomp]
      let x : Fin m × Fin n → K := fun p ↦ eval y (g p)
      have hx_ker (h : Fin m) : ∑ l : Fin n, M h l * x (h, l) = 0 := by
        have hxi₀ : x (h, i₀ h) = β h - ∑ l' ∈ Vblock h, γ h l' * y (h, l') := by
          simp [x, g]
        have hxj₁ : x (h, j₁ h) = 1 := by
          simp [x, g, (hij h).symm]
        have hxV (l' : Fin n) (hl' : l' ∈ Vblock h) : x (h, l') = y (h, l') := by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hl').2
          simp [x, g, h1, h2]
        have hsplit : ∑ l : Fin n, M h l * x (h, l) =
            M h (i₀ h) * x (h, i₀ h) + M h (j₁ h) * x (h, j₁ h) +
              ∑ l' ∈ Vblock h, M h l' * x (h, l') := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ h))]
          have hj1_mem : j₁ h ∈ Finset.univ.erase (i₀ h) :=
            Finset.mem_erase.mpr ⟨(hij h).symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hj1_mem, ← add_assoc]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext l'
          simp [Vblock, and_comm]
        rw [hsplit, hxi₀, hxj₁, mul_one, mul_sub, Finset.mul_sum]
        have h1 : M h (i₀ h) * β h = -M h (j₁ h) := by
          dsimp only [β]
          field_simp [hi₀_ne h]
        have h2 : ∑ l' ∈ Vblock h, M h (i₀ h) * (γ h l' * y (h, l')) =
            ∑ l' ∈ Vblock h, M h l' * x (h, l') := by
          refine Finset.sum_congr rfl fun l' hl' ↦ ?_
          rw [hxV l' hl']
          dsimp only [γ]
          field_simp [hi₀_ne h]
        rw [h1, h2]
        ring
      choose c hc using fun h ↦ hb h (fun l ↦ x (h, l)) (hx_ker h)
      have hx_eq : x = fun p : Fin m × Fin n ↦ ∑ a : τ, b p.1 a p.2 * c p.1 a := by
        ext ⟨h, l⟩
        rw [hc h l]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      have hev := congrArg (eval fun q : Fin m × τ ↦ c q.1 q.2) hblock_zero
      rw [eval_aeval_blockLinearForm, map_zero] at hev
      change eval x (hasseDeriv I P) = 0
      rw [hx_eq]
      exact hev
    -- Extract the coefficient of `α₀` from `aeval g (hasseDeriv I P) = 0`.
    have hcoeff0 : (aeval g (hasseDeriv I P)).coeff α₀ = 0 := by
      rw [hgaeval_zero]
      simp
    have hcoeff_eq : (aeval g (hasseDeriv I P)).coeff α₀ = eval β (hasseDeriv j q) := by
      have hLHS : aeval g (hasseDeriv I P) =
          ∑ μ ∈ P.support, aeval g (hasseDeriv I (monomial μ (P.coeff μ))) := by
        conv_lhs => rw [P.as_sum]
        rw [map_sum, map_sum]
      rw [hLHS, coeff_sum]
      have hterm (μ : Fin m × Fin n →₀ ℕ) (hμ : μ ∈ P.support) :
          (aeval g (hasseDeriv I (monomial μ (P.coeff μ)))).coeff α₀ =
            if μ ∈ S₀ then eval β (hasseDeriv j (monomial (π μ) (P.coeff μ))) else 0 := by
        rw [hasseDeriv_monomial]
        set r : K := ((I.prod fun p k ↦ (μ p).choose k : ℕ) : K) * P.coeff μ
        have hr_eq : r = ((j.prod fun h k ↦ (π μ h).choose k : ℕ) : K) * P.coeff μ := by
          dsimp only [r]
          congr 2
          rw [Finsupp.prod_fintype _ _ (fun p ↦ Nat.choose_zero_right (μ p)),
            Finsupp.prod_fintype _ _ (fun h ↦ Nat.choose_zero_right (π μ h)),
            Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun h _ ↦ ?_
          rw [Finset.prod_eq_single (i₀ h)]
          · simp [hI_apply, hπ_apply]
          · intro l _ hl
            simp [hI_apply, hl]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        -- Factor `aeval g (monomial (μ - I) r)` as `F_μ * monomial (projV μ) 1`.
        let Fμ : MvPolynomial (Fin m × Fin n) K :=
          C r * ∏ h : Fin m, (g (h, i₀ h)) ^ (π μ h - j h)
        have haeval_mon : aeval g (monomial (μ - I) r) = Fμ * monomial (projV μ) 1 := by
          rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p ↦ p ∈ V)]
          have hV_prod :
              ∏ p ∈ Finset.univ.filter (fun p ↦ p ∈ V), g p ^ (μ - I) p =
                monomial (projV μ) 1 := by
            have h1 : ∏ p ∈ Finset.univ.filter (fun p ↦ p ∈ V), g p ^ (μ - I) p =
                ∏ p : Fin m × Fin n, X p ^ projV μ p := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p ↦ p ∈ V)
                (fun p ↦ X p ^ projV μ p)]
              have hnotV :
                  ∏ p ∈ Finset.univ.filter (fun p ↦ p ∉ V),
                    (X p : MvPolynomial (Fin m × Fin n) K) ^ projV μ p = 1 := by
                refine Finset.prod_eq_one fun p hp ↦ ?_
                have hp' : p ∉ V := (Finset.mem_filter.mp hp).2
                simp [projV, hp']
              rw [hnotV, mul_one]
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              have hpV : p ∈ V := (Finset.mem_filter.mp hp).2
              have ⟨h1, h2⟩ := (Finset.mem_filter.mp hpV).2
              have hIp : I p = 0 := by
                change I (p.1, p.2) = 0
                simp [hI_apply, h1]
              simp [g, h1, h2, projV, hpV, hIp]
            rw [h1, ← Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              monomial_eq (s := projV μ) (a := (1 : K)), map_one, one_mul]
          have hnotV_prod :
              ∏ p ∈ Finset.univ.filter (fun p ↦ p ∉ V), g p ^ (μ - I) p =
                ∏ h : Fin m, (g (h, i₀ h)) ^ (π μ h - j h) := by
            have hsub : Finset.univ.filter (fun p : Fin m × Fin n ↦ p ∉ V) =
                (Finset.univ.image fun h : Fin m ↦ (h, i₀ h)) ∪
                  (Finset.univ.image fun h : Fin m ↦ (h, j₁ h)) := by
              ext ⟨h, l⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image, V, not_and_or, not_not]
              constructor
              · rintro (rfl | rfl)
                · left; exact ⟨h, rfl⟩
                · right; exact ⟨h, rfl⟩
              · rintro (⟨h', hh'⟩ | ⟨h', hh'⟩)
                · left; rcases Prod.mk.inj hh' with ⟨rfl, rfl⟩; rfl
                · right; rcases Prod.mk.inj hh' with ⟨rfl, rfl⟩; rfl
            have hdisj : Disjoint
                (Finset.univ.image fun h : Fin m ↦ (h, i₀ h))
                (Finset.univ.image fun h : Fin m ↦ (h, j₁ h)) := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              obtain ⟨h₁, _, rfl⟩ := Finset.mem_image.mp hp1
              obtain ⟨h₂, _, heq⟩ := Finset.mem_image.mp hp2
              rcases Prod.mk.inj heq with ⟨hh, hl⟩
              subst hh
              exact hij h₂ hl.symm
            rw [hsub, Finset.prod_union hdisj]
            have hj1_one :
                ∏ p ∈ Finset.univ.image (fun h : Fin m ↦ (h, j₁ h)),
                    g p ^ (μ - I) p = 1 := by
              refine Finset.prod_eq_one fun p hp ↦ ?_
              obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hp
              simp [g, (hij h).symm]
            rw [hj1_one, mul_one, Finset.prod_image (fun h₁ _ h₂ _ h ↦ (Prod.mk.inj h).1)]
            refine Finset.prod_congr rfl fun h _ ↦ ?_
            simp [Finsupp.tsub_apply, hI_apply, hπ_apply]
          rw [hV_prod, hnotV_prod]
          dsimp only [Fμ]
          ring
        rw [haeval_mon, coeff_mul_monomial_one]
        split_ifs with hle hmem hmem
        · have heqV : projV μ = α₀ := hα₀_le_eq μ hμ hle
          rw [heqV, tsub_self, ← constantCoeff_eq, ← eval_zero]
          simp only [Fμ, map_mul, eval_C, map_prod, map_pow]
          have hg0 (h : Fin m) : eval 0 (g (h, i₀ h)) = β h := by
            simp [g]
          simp_rw [hg0]
          rw [hr_eq, hasseDeriv_monomial, eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          simp only [Finsupp.tsub_apply]
        · exfalso
          exact hmem (Finset.mem_filter.mpr ⟨hμ, hα₀_le_eq μ hμ hle⟩)
        · exfalso
          have heqV : projV μ = α₀ := (Finset.mem_filter.mp hmem).2
          exact hle heqV.le
        · rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : P.support.filter (fun μ ↦ μ ∈ S₀) = S₀ := by
        ext μ
        simp only [Finset.mem_filter, S₀, and_iff_right_iff_imp]
        exact fun h ↦ h.1
      rw [hfilt]
      simp only [q, map_sum]
    rw [← hcoeff_eq]
    exact hcoeff0
  have hle_enn : ENNReal.ofReal θ ≤ ENNReal.ofReal (2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1))) :=
    hind_ge.trans hroth
  have hpos_rhs : 0 < 2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    positivity
  have hle_real : θ ≤ 2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) :=
    (ENNReal.ofReal_le_ofReal_iff hpos_rhs.le).mp hle_enn
  linarith

end NumberField

end
