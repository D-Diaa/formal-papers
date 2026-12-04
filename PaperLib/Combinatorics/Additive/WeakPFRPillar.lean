module

public import PaperLib.Combinatorics.Additive.WeakIntPFR

import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
import PaperLib.Combinatorics.Additive.EntropicSubgroupPFR
import PaperLib.Combinatorics.Additive.LatticeEntropyReduction
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Weak Integer Polynomial Freiman–Ruzsa Theorem, Base Cases, and Exponent Sharpness

This module establishes unconditional base cases, simplex exponent-sharpness bounds, and the
Green–Manners–Tao theorem deducing weak polynomial Freiman–Ruzsa exponents
(`Finset.IsWeakIntPFRExponent`) on finite-dimensional integer lattices `Fin D → ℤ` from Marton's
polynomial Freiman–Ruzsa conjecture in characteristic `2` (`ZMod.IsMartonPFRExponent`):

1. **Unconditional low-rank and large-doubling base cases**: whenever a nonempty finite subset
   `A ⊆ Fin D → ℤ` satisfies `#(A + A) ≤ K * #A` and either already obeys
   `A.intAffineRank ≤ C₂ * Real.log K` (in particular whenever `D = 0` and `0 ≤ C₂`) or lies in
   the large-doubling regime `#A ≤ K` with `2 ≤ C₁` and `0 ≤ C₂`, a structured subset `A' ⊆ A`
   satisfying `#A * K ^ (-C₁ / 2) ≤ #A'` and `A'.intAffineRank ≤ C₂ * Real.log K` exists
   unconditionally.
2. **Exact simplex subset rank and `2 ≤ C₁` exponent sharpness**: every nonempty subset
   `A' ⊆ Finset.stdIntSimplex D` has maximal integer affine rank `A'.intAffineRank = #A' - 1`.
   Testing `Finset.stdIntSimplex D` at `K = D + 1` as `D → ∞` proves that every pair `(C₁, C₂)`
   satisfying `Finset.IsWeakIntPFRExponent C₁ C₂` must obey `2 ≤ C₁` (matching the large-doubling
   singleton threshold `C₁ = 2`), and refutes replacing the polynomial density factor
   `K ^ (-C₁ / 2)` by any constant density `δ > 0`.
3. **Green–Manners–Tao weak integer PFR theorem**: given any Marton polynomial Freiman–Ruzsa
   exponent `C` over `Fin n → ZMod 2` (`ZMod.IsMartonPFRExponent C`), primitive integer lattice
   reduction, modulo-`2` quotient entropy iteration, and fiberwise entropic Ruzsa descent produce
   positive constants `C₁ > 0` and `C₂ > 0` satisfying `Finset.IsWeakIntPFRExponent C₁ C₂` (Green,
   Manners, and Tao, *Random Structures & Algorithms* **66** (2025), no. 1, Paper No. e21252,
   Theorem 1.11).

## Main declarations

* `Finset.exists_weak_pfr_subset_of_intAffineRank_le`,
  `Finset.exists_weak_pfr_subset_dim_zero`,
  `Finset.exists_weak_pfr_subset_of_card_le`: unconditional low-rank, zero-dimensional, and
  large-doubling (`#A ≤ K`, `2 ≤ C₁`) base cases.
* `Finset.intAffineRank_subset_stdIntSimplex`, `Finset.card_add_self_stdIntSimplex_le`,
  `Finset.two_le_of_isWeakIntPFRExponent`, `Finset.not_exists_const_density_weak_int_pfr`:
  exact affine rank of subsets of `Finset.stdIntSimplex D`, necessary lower bound `2 ≤ C₁`, and
  refutation of constant-density extraction.
* `Finset.green_manners_tao_weak_int_pfr_of_marton_pfr`: deduction of positive weak integer PFR
  exponents `(C₁, C₂)` from `ZMod.IsMartonPFRExponent C`.
* `Finset.exists_pos_isWeakIntPFRExponent_of_marton_pfr`,
  `Finset.exists_weak_int_pfr_subset_of_marton_pfr`: corollaries packaging existential positive
  exponents and nonempty low-rank subset extraction.
-/

public section

open scoped Finset Pointwise

namespace Finset

section UnconditionalBaseCasesAndSharpness

/-- **Unconditional low-rank base case for weak integer PFR**: if `A ⊆ Fin D → ℤ` is nonempty,
`(#(A + A) : ℝ) ≤ K * #A`, `0 ≤ C₁`, and `(A.intAffineRank : ℝ) ≤ C₂ * Real.log K`, then taking
`A' = A` satisfies `#A * K ^ (-C₁ / 2) ≤ #A'` and `(A'.intAffineRank : ℝ) ≤ C₂ * Real.log K`. -/
theorem exists_weak_pfr_subset_of_intAffineRank_le {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) {K C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ))
    (hrank : (A.intAffineRank : ℝ) ≤ C₂ * Real.log K) :
    ∃ A' ⊆ A, (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
      (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  have hK1 : 1 ≤ K := one_le_of_nonempty_of_card_add_self_le hA hK
  have hpow : K ^ (-C₁ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
  refine ⟨A, Subset.rfl, ?_, hrank⟩
  calc
    (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg #A)
    _ = (#A : ℝ) := mul_one _

/-- **Unconditional zero-dimensional base case (`D = 0`)**: for every nonempty finite subset
`A ⊆ Fin 0 → ℤ`, every `K : ℝ` with `(#(A + A) : ℝ) ≤ K * #A`, and all `C₁, C₂ ≥ 0`, there exists
`A' ⊆ A` with `#A * K ^ (-C₁ / 2) ≤ #A'` and `(A'.intAffineRank : ℝ) ≤ C₂ * Real.log K`. -/
theorem exists_weak_pfr_subset_dim_zero {A : Finset (Fin 0 → ℤ)} (hA : A.Nonempty)
    {K C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ A' ⊆ A, (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
      (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  have hK1 : 1 ≤ K := one_le_of_nonempty_of_card_add_self_le hA hK
  have hrk0 : A.intAffineRank = 0 := Nat.eq_zero_of_le_zero (intAffineRank_le_dim A)
  refine exists_weak_pfr_subset_of_intAffineRank_le hA hC₁ hK ?_
  rw [hrk0, Nat.cast_zero]
  exact mul_nonneg hC₂ (Real.log_nonneg hK1)

/-- **Unconditional large-doubling base case (`#A ≤ K`, `2 ≤ C₁`)**: if `A ⊆ Fin D → ℤ` is
nonempty, `(#(A + A) : ℝ) ≤ K * #A`, `(#A : ℝ) ≤ K`, `2 ≤ C₁`, and `0 ≤ C₂`, then any singleton
subset `{a} ⊆ A` satisfies `#A * K ^ (-C₁ / 2) ≤ #{a}` and
`({a}.intAffineRank : ℝ) ≤ C₂ * Real.log K`. -/
theorem exists_weak_pfr_subset_of_card_le {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) {K C₁ C₂ : ℝ} (hC₁ : 2 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) (hcard : (#A : ℝ) ≤ K) :
    ∃ A' ⊆ A, (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
      (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  have hK1 : 1 ≤ K := one_le_of_nonempty_of_card_add_self_le hA hK
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  obtain ⟨a, ha⟩ := hA
  refine ⟨{a}, singleton_subset_iff.mpr ha, ?_, ?_⟩
  · rw [card_singleton, Nat.cast_one]
    have hpow : K ^ (-C₁ / 2) ≤ K ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    calc
      (#A : ℝ) * K ^ (-C₁ / 2) ≤ K * K ^ (-1 : ℝ) :=
        mul_le_mul hcard hpow (Real.rpow_nonneg hK_pos.le _) hK_pos.le
      _ = K * K⁻¹ := by rw [Real.rpow_neg_one]
      _ = 1 := mul_inv_cancel₀ hK_pos.ne'
  · rw [intAffineRank_singleton, Nat.cast_zero]
    exact mul_nonneg hC₂ (Real.log_nonneg hK1)

private lemma pi_single_one_injective (D : ℕ) :
    Function.Injective (fun i : Fin D ↦ Pi.single i (1 : ℤ)) := by
  intro i j hij
  by_contra hne
  have h1 : (Pi.single i (1 : ℤ) : Fin D → ℤ) i = (Pi.single j (1 : ℤ) : Fin D → ℤ) i :=
    congrFun hij i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  omega

private lemma zero_notMem_image_pi_single_one {D : ℕ} (I : Finset (Fin D)) :
    (0 : Fin D → ℤ) ∉ I.image (fun i : Fin D ↦ Pi.single i (1 : ℤ)) := by
  simp only [mem_image, not_exists, not_and]
  intro i _ hi
  have h1 : (1 : ℤ) = 0 := by simpa using congrFun hi i
  omega

/-- **Exact affine rank of simplex subsets**: every nonempty subset `A' ⊆ Finset.stdIntSimplex D`
is affinely independent and satisfies `A'.intAffineRank = #A' - 1`. -/
theorem intAffineRank_subset_stdIntSimplex {D : ℕ} {A' : Finset (Fin D → ℤ)}
    (hsub : A' ⊆ stdIntSimplex D) (hA' : A'.Nonempty) :
    A'.intAffineRank = #A' - 1 := by
  apply le_antisymm (intAffineRank_le_card_sub_one hA')
  classical
  let I : Finset (Fin D) := Finset.univ.filter fun i : Fin D ↦ Pi.single i (1 : ℤ) ∈ A'
  let V : Submodule ℚ (Fin D → ℚ) :=
    vectorSpan ℚ ((A'.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ))
  rw [intAffineRank_def, ratAffineRank_def]
  change #A' - 1 ≤ Module.finrank ℚ V
  by_cases h0 : (0 : Fin D → ℤ) ∈ A'
  · have hA'_eq : A' = insert 0 (I.image fun i : Fin D ↦ Pi.single i (1 : ℤ)) := by
      ext x
      simp only [I, mem_insert, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        rcases mem_stdIntSimplex_iff.mp (hsub hx) with rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, hx, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact h0
        · exact hi
    have hcard : #A' - 1 = #I := by
      rw [hA'_eq, card_insert_of_notMem (zero_notMem_image_pi_single_one I),
        card_image_of_injective I (pi_single_one_injective D)]
      omega
    let v : I → (Fin D → ℚ) := fun j ↦ intToRatEmbedding D (Pi.single j.1 (1 : ℤ))
    have hv_lin : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro q hq j₀
      have heval : (∑ j : I, q j • v j) j₀.1 = 0 := congrFun hq j₀.1
      have hsum : (∑ j : I, q j • v j) j₀.1 = q j₀ := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, intToRatEmbedding_apply]
        have hterm : ∀ j : I, q j * (((Pi.single j.1 (1 : ℤ) : Fin D → ℤ) j₀.1 : ℤ) : ℚ) =
            if j = j₀ then q j₀ else 0 := by
          intro j
          by_cases hj : j = j₀
          · subst hj
            simp
          · have hj_val : j.1 ≠ j₀.1 := fun h ↦ hj (Subtype.ext h)
            rw [Pi.single_eq_of_ne hj_val.symm]
            simp [hj]
        simp [hterm]
      linarith
    have hv_span : Submodule.span ℚ (Set.range v) ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj_mem : Pi.single j.1 (1 : ℤ) ∈ A' := (mem_filter.mp j.2).2
      have hj_rat :
          intToRatEmbedding D (Pi.single j.1 (1 : ℤ)) ∈
            ((A'.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ)) :=
        mem_coe.mpr (mem_map_of_mem _ hj_mem)
      have h0_rat :
          intToRatEmbedding D 0 ∈
            ((A'.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ)) :=
        mem_coe.mpr (mem_map_of_mem _ h0)
      have hv_eq :
          v j = intToRatEmbedding D (Pi.single j.1 (1 : ℤ)) -ᵥ intToRatEmbedding D 0 := by
        ext k
        simp [v, vsub_eq_sub]
      rw [hv_eq]
      exact vsub_mem_vectorSpan ℚ hj_rat h0_rat
    rw [hcard]
    calc
      #I = Fintype.card I := (Fintype.card_coe I).symm
      _ = Module.finrank ℚ (Submodule.span ℚ (Set.range v)) := (finrank_span_eq_card hv_lin).symm
      _ ≤ Module.finrank ℚ V := Submodule.finrank_mono hv_span
  · have hA'_eq : A' = I.image fun i : Fin D ↦ Pi.single i (1 : ℤ) := by
      ext x
      simp only [I, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        rcases mem_stdIntSimplex_iff.mp (hsub hx) with rfl | ⟨i, rfl⟩
        · exact False.elim (h0 hx)
        · exact ⟨i, hx, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    have hcard : #A' = #I := by
      rw [hA'_eq, card_image_of_injective I (pi_single_one_injective D)]
    have hI_ne : I.Nonempty := card_pos.mp (hcard ▸ hA'.card_pos)
    obtain ⟨i₀, hi₀⟩ := hI_ne
    let J : Finset (Fin D) := I.erase i₀
    have hJ_card : #A' - 1 = #J := by
      rw [hcard, ← card_erase_of_mem hi₀]
    let w : J → (Fin D → ℚ) := fun j ↦
      intToRatEmbedding D (Pi.single j.1 (1 : ℤ)) - intToRatEmbedding D (Pi.single i₀ (1 : ℤ))
    have hw_lin : LinearIndependent ℚ w := by
      rw [Fintype.linearIndependent_iff]
      intro q hq j₀
      have heval : (∑ j : J, q j • w j) j₀.1 = 0 := congrFun hq j₀.1
      have hj₀_ne : j₀.1 ≠ i₀ := ne_of_mem_erase j₀.2
      have hsum : (∑ j : J, q j • w j) j₀.1 = q j₀ := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, Pi.sub_apply,
          intToRatEmbedding_apply, Pi.single_eq_of_ne hj₀_ne, Int.cast_zero, sub_zero]
        have hterm : ∀ j : J, q j * (((Pi.single j.1 (1 : ℤ) : Fin D → ℤ) j₀.1 : ℤ) : ℚ) =
            if j = j₀ then q j₀ else 0 := by
          intro j
          by_cases hj : j = j₀
          · subst hj
            simp
          · have hj_val : j.1 ≠ j₀.1 := fun h ↦ hj (Subtype.ext h)
            rw [Pi.single_eq_of_ne hj_val.symm]
            simp [hj]
        simp [hterm]
      linarith
    have hw_span : Submodule.span ℚ (Set.range w) ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj_mem : Pi.single j.1 (1 : ℤ) ∈ A' := (mem_filter.mp (mem_of_mem_erase j.2)).2
      have hi₀_mem : Pi.single i₀ (1 : ℤ) ∈ A' := (mem_filter.mp hi₀).2
      have hj_rat :
          intToRatEmbedding D (Pi.single j.1 (1 : ℤ)) ∈
            ((A'.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ)) :=
        mem_coe.mpr (mem_map_of_mem _ hj_mem)
      have hi₀_rat :
          intToRatEmbedding D (Pi.single i₀ (1 : ℤ)) ∈
            ((A'.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ)) :=
        mem_coe.mpr (mem_map_of_mem _ hi₀_mem)
      have hw_eq :
          w j = intToRatEmbedding D (Pi.single j.1 (1 : ℤ)) -ᵥ
            intToRatEmbedding D (Pi.single i₀ (1 : ℤ)) := by
        ext k
        simp [w, vsub_eq_sub]
      rw [hw_eq]
      exact vsub_mem_vectorSpan ℚ hj_rat hi₀_rat
    rw [hJ_card]
    calc
      #J = Fintype.card J := (Fintype.card_coe J).symm
      _ = Module.finrank ℚ (Submodule.span ℚ (Set.range w)) := (finrank_span_eq_card hw_lin).symm
      _ ≤ Module.finrank ℚ V := Submodule.finrank_mono hw_span

/-- Trivial doubling bound for the standard integer simplex:
`#(stdIntSimplex D + stdIntSimplex D) ≤ (D + 1) * #(stdIntSimplex D)`. -/
theorem card_add_self_stdIntSimplex_le (D : ℕ) :
    #(stdIntSimplex D + stdIntSimplex D) ≤ (D + 1) * #(stdIntSimplex D) := by
  calc
    #(stdIntSimplex D + stdIntSimplex D) ≤ #(stdIntSimplex D) * #(stdIntSimplex D) := card_add_le
    _ = (D + 1) * #(stdIntSimplex D) := by rw [card_stdIntSimplex]

private lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrpow_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx_pos δ
  have hlog : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos hrpow_pos
  rw [Real.log_rpow hx_pos] at hlog
  rw [le_div_iff₀ hδ, mul_comm]
  linarith

/-- **Necessary lower bound `2 ≤ C₁` for weak integer PFR exponents**: every pair `(C₁, C₂)`
satisfying `Finset.IsWeakIntPFRExponent C₁ C₂` necessarily satisfies `2 ≤ C₁`, obtained by testing
`Finset.stdIntSimplex D` at doubling parameter `K = D + 1`. -/
theorem two_le_of_isWeakIntPFRExponent {C₁ C₂ : ℝ} (h : IsWeakIntPFRExponent C₁ C₂) :
    2 ≤ C₁ := by
  by_contra hlt
  push Not at hlt
  have hC₂ : 0 ≤ C₂ := h.nonneg_right
  let δ : ℝ := (2 - C₁) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := C₂ / δ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let D : ℕ := Nat.ceil ((M + 1) ^ (1 / δ))
  let A : Finset (Fin D → ℤ) := stdIntSimplex D
  let K : ℝ := (D : ℝ) + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hcardA : (#A : ℝ) = K := by
    dsimp [A, K]
    rw [card_stdIntSimplex, Nat.cast_add, Nat.cast_one]
  have hadd : (#(A + A) : ℝ) ≤ K * (#A : ℝ) := by
    have hnat : #(A + A) ≤ (D + 1) * #A := card_add_self_stdIntSimplex_le D
    have hreal : (#(A + A) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) * (#A : ℝ) := by exact_mod_cast hnat
    simpa [K, Nat.cast_add, Nat.cast_one] using hreal
  obtain ⟨A', hsub, hA'ne, hcard, hrank⟩ :=
    h.exists_nonempty_subset (stdIntSimplex_nonempty D) hadd
  have hrk_eq : A'.intAffineRank = #A' - 1 := intAffineRank_subset_stdIntSimplex hsub hA'ne
  have hA'_pos : 1 ≤ #A' := hA'ne.card_pos
  have hA'_upper : (#A' : ℝ) ≤ C₂ * Real.log K + 1 := by
    have hcast : (#A' : ℝ) = (A'.intAffineRank : ℝ) + 1 := by
      rw [hrk_eq, Nat.cast_sub hA'_pos, Nat.cast_one, sub_add_cancel]
    linarith
  have hKδ_pos : 0 < K ^ δ := Real.rpow_pos_of_pos hK_pos δ
  have hKδ_ge1 : 1 ≤ K ^ δ := Real.one_le_rpow hK1 hδ.le
  have hupper : (#A' : ℝ) ≤ M * K ^ δ := by
    have hlog := log_le_rpow_div hK1 hδ
    have hmul : C₂ * Real.log K ≤ (C₂ / δ) * K ^ δ := by
      calc
        C₂ * Real.log K ≤ C₂ * (K ^ δ / δ) := mul_le_mul_of_nonneg_left hlog hC₂
        _ = (C₂ / δ) * K ^ δ := by ring
    calc
      (#A' : ℝ) ≤ C₂ * Real.log K + 1 := hA'_upper
      _ ≤ (C₂ / δ) * K ^ δ + K ^ δ := add_le_add hmul hKδ_ge1
      _ = M * K ^ δ := by dsimp [M]; ring
  have hlower : K ^ δ * K ^ δ ≤ (#A' : ℝ) := by
    have hexp : 1 + -C₁ / 2 = δ + δ := by dsimp [δ]; ring
    calc
      K ^ δ * K ^ δ = K ^ (δ + δ) := (Real.rpow_add hK_pos δ δ).symm
      _ = K ^ (1 + -C₁ / 2) := by rw [hexp]
      _ = K ^ (1 : ℝ) * K ^ (-C₁ / 2) := Real.rpow_add hK_pos 1 (-C₁ / 2)
      _ = (#A : ℝ) * K ^ (-C₁ / 2) := by rw [Real.rpow_one, hcardA]
      _ ≤ (#A' : ℝ) := hcard
  have hle_M : K ^ δ ≤ M := le_of_mul_le_mul_right (hlower.trans hupper) hKδ_pos
  have hD_lt : (M + 1) ^ (1 / δ) < K := by
    have hceil : (M + 1) ^ (1 / δ) ≤ (D : ℝ) := Nat.le_ceil _
    dsimp [K]
    linarith
  have hgt_M : M + 1 < K ^ δ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hD_lt hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  linarith

/-- **Refutation of constant-density extraction in weak integer PFR**: for any constant density
`δ > 0` and rank factor `C₂ ≥ 0`, replacing `K ^ (-C₁ / 2)` by `δ` fails on
`Finset.stdIntSimplex D` for sufficiently large dimension `D`. -/
theorem not_exists_const_density_weak_int_pfr {δ C₂ : ℝ} (hδ : 0 < δ) (hC₂ : 0 ≤ C₂) :
    ¬ ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
      A.Nonempty → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
        ∃ A' ⊆ A, δ * (#A : ℝ) ≤ (#A' : ℝ) ∧
          (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  intro hall
  let M : ℝ := (2 * C₂ + 1) / δ
  have hM_pos : 0 < M := div_pos (by linarith) hδ
  let D : ℕ := Nat.ceil ((M + 1) ^ (2 : ℝ))
  let A : Finset (Fin D → ℤ) := stdIntSimplex D
  let K : ℝ := (D : ℝ) + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hcardA : (#A : ℝ) = K := by
    dsimp [A, K]
    rw [card_stdIntSimplex, Nat.cast_add, Nat.cast_one]
  have hadd : (#(A + A) : ℝ) ≤ K * (#A : ℝ) := by
    have hnat : #(A + A) ≤ (D + 1) * #A := card_add_self_stdIntSimplex_le D
    have hreal : (#(A + A) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) * (#A : ℝ) := by exact_mod_cast hnat
    simpa [K, Nat.cast_add, Nat.cast_one] using hreal
  obtain ⟨A', hsub, hcard, hrank⟩ := hall D A K (stdIntSimplex_nonempty D) hadd
  have hA'_pos_real : (0 : ℝ) < (#A' : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ (hcardA.symm ▸ hK_pos)) hcard
  have hA'ne : A'.Nonempty := card_pos.mp (Nat.cast_pos.mp hA'_pos_real)
  have hrk_eq : A'.intAffineRank = #A' - 1 := intAffineRank_subset_stdIntSimplex hsub hA'ne
  have hA'_upper : (#A' : ℝ) ≤ C₂ * Real.log K + 1 := by
    have hcast : (#A' : ℝ) = (A'.intAffineRank : ℝ) + 1 := by
      rw [hrk_eq, Nat.cast_sub hA'ne.card_pos, Nat.cast_one, sub_add_cancel]
    linarith
  let r : ℝ := K ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hK_pos (1 / 2)
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow hK1 (by norm_num)
  have hupper : (#A' : ℝ) ≤ (2 * C₂ + 1) * r := by
    have hlog := log_le_rpow_div hK1 (by norm_num : (0 : ℝ) < 1 / 2)
    have hmul : C₂ * Real.log K ≤ 2 * C₂ * r := by
      calc
        C₂ * Real.log K ≤ C₂ * (r / (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hlog hC₂
        _ = 2 * C₂ * r := by ring
    calc
      (#A' : ℝ) ≤ C₂ * Real.log K + 1 := hA'_upper
      _ ≤ 2 * C₂ * r + r := add_le_add hmul hr_ge1
      _ = (2 * C₂ + 1) * r := by ring
  have hK_sq : K = r * r := by
    dsimp [r]
    rw [← Real.rpow_add hK_pos]
    norm_num
  have hlower : (δ * r) * r ≤ (#A' : ℝ) := by
    calc
      (δ * r) * r = δ * K := by rw [hK_sq, mul_assoc]
      _ = δ * (#A : ℝ) := by rw [hcardA]
      _ ≤ (#A' : ℝ) := hcard
  have hδr_le : δ * r ≤ 2 * C₂ + 1 := le_of_mul_le_mul_right (hlower.trans hupper) hr_pos
  have hr_le_M : r ≤ M := (le_div_iff₀ hδ).mpr (by linarith)
  have hD_lt : (M + 1) ^ (2 : ℝ) < K := by
    have hceil : (M + 1) ^ (2 : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    dsimp [K]
    linarith
  have hgt_M : M + 1 < r := by
    have h1 := Real.rpow_lt_rpow (by positivity) hD_lt (by norm_num : (0 : ℝ) < 1 / 2)
    dsimp [r]
    rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
  linarith

end UnconditionalBaseCasesAndSharpness

section GreenMannersTaoWeakIntPFR

private lemma log_div_add_log_div_eq {α : Type*} {A₁ A₂ A₃ : Finset α}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (h₃ : A₃.Nonempty) :
    Real.log ((#A₃ : ℝ) / (#A₁ : ℝ)) =
      Real.log ((#A₂ : ℝ) / (#A₁ : ℝ)) + Real.log ((#A₃ : ℝ) / (#A₂ : ℝ)) := by
  have hp₁ : (0 : ℝ) < #A₁ := Nat.cast_pos.mpr h₁.card_pos
  have hp₂ : (0 : ℝ) < #A₂ := Nat.cast_pos.mpr h₂.card_pos
  have hp₃ : (0 : ℝ) < #A₃ := Nat.cast_pos.mpr h₃.card_pos
  rw [Real.log_div hp₃.ne' hp₁.ne', Real.log_div hp₂.ne' hp₁.ne', Real.log_div hp₃.ne' hp₂.ne']
  ring

private lemma exists_subsets_card_and_intAffineRank_le {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    let B₁ : ℝ := 8 * InformationTheory.martonSubgroupDistConst C
    let C₂ : ℝ := 40 / Real.log 2
    ∀ (N : ℕ) (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      #A + #B ≤ N →
      let k := InformationTheory.entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB)
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.log ((#A : ℝ) / (#A' : ℝ)) + Real.log ((#B : ℝ) / (#B' : ℝ)) ≤ B₁ * k ∧
        (A'.intAffineRank : ℝ) ≤ C₂ * k ∧
        (B'.intAffineRank : ℝ) ≤ C₂ * k := by
  intro B₁ C₂ N
  have hB₁_pos : 0 < B₁ := mul_pos (by norm_num) (InformationTheory.martonSubgroupDistConst_pos C)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₂_nn : 0 ≤ C₂ := div_nonneg (by norm_num) hlog2_pos.le
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro D A B hA hB hN k
    obtain ⟨D', A₁, B₁_set, hA₁, hB₁, ι, a₀, b₀, hι_inj, hA₁_card, hB₁_card,
        hA₁_img, hB₁_img, hspan, hdist_eq⟩ :=
      InformationTheory.exists_int_lattice_reduction hA hB
    suffices hred :
        let k₁ := InformationTheory.entropicRuzsaDist
          (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁_set hB₁)
        ∃ A₁' ⊆ A₁, ∃ B₁' ⊆ B₁_set, A₁'.Nonempty ∧ B₁'.Nonempty ∧
          Real.log ((#A₁ : ℝ) / (#A₁' : ℝ)) + Real.log ((#B₁_set : ℝ) / (#B₁' : ℝ)) ≤ B₁ * k₁ ∧
          (A₁'.intAffineRank : ℝ) ≤ C₂ * k₁ ∧
          (B₁'.intAffineRank : ℝ) ≤ C₂ * k₁ by
      obtain ⟨A₁', hA₁'sub, B₁', hB₁'sub, hA₁'ne, hB₁'ne, hlog_bd, hrkA₁', hrkB₁'⟩ := hred
      have hA_sub : (A₁'.image ι).image (a₀ + ·) ⊆ A := fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        have hy_img : y ∈ A₁.image ι := image_subset_image hA₁'sub hy
        rw [hA₁_img] at hy_img
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy_img
        simpa [add_assoc] using ha
      have hB_sub : (B₁'.image ι).image (b₀ + ·) ⊆ B := fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        have hy_img : y ∈ B₁_set.image ι := image_subset_image hB₁'sub hy
        rw [hB₁_img] at hy_img
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy_img
        simpa [add_assoc] using hb
      refine ⟨(A₁'.image ι).image (a₀ + ·), hA_sub, (B₁'.image ι).image (b₀ + ·), hB_sub,
        (hA₁'ne.image ι).image (a₀ + ·), (hB₁'ne.image ι).image (b₀ + ·), ?_, ?_, ?_⟩
      · rw [card_image_of_injective _ (add_right_injective a₀),
          card_image_of_injective _ (add_right_injective b₀),
          card_image_of_injective A₁' hι_inj,
          card_image_of_injective B₁' hι_inj, ← hA₁_card, ← hB₁_card]
        dsimp only [k]; rw [← hdist_eq]; exact hlog_bd
      · rw [intAffineRank_image_add_left, intAffineRank_image_of_injective_linearMap hι_inj]
        exact hrkA₁'.trans_eq (by rw [hdist_eq])
      · rw [intAffineRank_image_add_left, intAffineRank_image_of_injective_linearMap hι_inj]
        exact hrkB₁'.trans_eq (by rw [hdist_eq])
    dsimp only
    rw [hdist_eq]
    have huA₁_fin := PMF.finite_support_uniformFinset A₁ hA₁
    have huB₁_fin := PMF.finite_support_uniformFinset B₁_set hB₁
    have hk_nn : 0 ≤ k := InformationTheory.entropicRuzsaDist_nonneg
      (PMF.finite_support_uniformFinset A hA) (PMF.finite_support_uniformFinset B hB)
    by_cases hD' : D' = 0
    · subst hD'
      refine ⟨A₁, Subset.rfl, B₁_set, Subset.rfl, hA₁, hB₁, ?_, ?_, ?_⟩
      · rw [div_self (Nat.cast_pos.mpr hA₁.card_pos).ne',
          div_self (Nat.cast_pos.mpr hB₁.card_pos).ne', Real.log_one, zero_add]
        exact mul_nonneg hB₁_pos.le hk_nn
      · rw [Nat.eq_zero_of_le_zero (intAffineRank_le_dim A₁), Nat.cast_zero]
        exact mul_nonneg hC₂_nn hk_nn
      · rw [Nat.eq_zero_of_le_zero (intAffineRank_le_dim B₁_set), Nat.cast_zero]
        exact mul_nonneg hC₂_nn hk_nn
    · let φ : (Fin D' → ℤ) →+ (Fin D' → ZMod 2) := InformationTheory.intModTwoHom
      let uA₁ := PMF.uniformFinset A₁ hA₁
      let uB₁ := PMF.uniformFinset B₁_set hB₁
      let qA := uA₁.map φ
      let qB := uB₁.map φ
      have hlem72 := InformationTheory.pmfEntropy_map_intModTwoHom_le huA₁_fin huB₁_fin
      rw [hdist_eq] at hlem72
      obtain ⟨H, hlog_H, hdist_proj⟩ :=
        InformationTheory.exists_addSubgroup_quotient_pmfEntropy_le_of_isMartonPFRExponent
          hPFR qA qB
      let πH := QuotientAddGroup.mk' H
      let ψ : (Fin D' → ℤ) →+ ((Fin D' → ZMod 2) ⧸ H) := πH.comp φ
      have hψA : uA₁.map ψ = qA.map πH := by dsimp only [ψ, qA]; rw [PMF.map_comp]; rfl
      have hψB : uB₁.map ψ = qB.map πH := by dsimp only [ψ, qB]; rw [PMF.map_comp]; rfl
      let d := InformationTheory.entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ)
      have hM_bd : InformationTheory.pmfEntropy (uA₁.map ψ) +
          InformationTheory.pmfEntropy (uB₁.map ψ) ≤ B₁ * d := by
        change InformationTheory.pmfEntropy (qA.map πH) +
          InformationTheory.pmfEntropy (qB.map πH) ≤
          B₁ * InformationTheory.entropicRuzsaDist (qA.map πH) (qB.map πH) at hdist_proj
        rwa [← hψA, ← hψB] at hdist_proj
      by_cases hH_top : H = ⊤
      · have hH_card : Nat.card H = 2 ^ D' := by
          have heq_univ : Nat.card H = Nat.card (Fin D' → ZMod 2) :=
            Nat.card_congr
              { toFun := fun x ↦ x.1
                invFun := fun x ↦ ⟨x, by rw [hH_top]; trivial⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [heq_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
        have hD'_le : (D' : ℝ) ≤ C₂ * k := by
          have hlog_eq : Real.log (Nat.card H : ℝ) = (D' : ℝ) * Real.log 2 := by
            rw [hH_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have h40 : (D' : ℝ) * Real.log 2 ≤ 40 * k := by
            rw [← hlog_eq]; linarith [hlog_H, hlem72.1, hlem72.2]
          dsimp [C₂]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
        refine ⟨A₁, Subset.rfl, B₁_set, Subset.rfl, hA₁, hB₁, ?_,
          (Nat.cast_le.mpr (intAffineRank_le_dim A₁)).trans hD'_le,
          (Nat.cast_le.mpr (intAffineRank_le_dim B₁_set)).trans hD'_le⟩
        rw [div_self (Nat.cast_pos.mpr hA₁.card_pos).ne',
          div_self (Nat.cast_pos.mpr hB₁.card_pos).ne', Real.log_one, zero_add]
        exact mul_nonneg hB₁_pos.le hk_nn
      · have hψ_nontriv : ∃ v : Fin D' → ℤ, ψ v ≠ 0 := by
          have hne_top : ∃ w : Fin D' → ZMod 2, w ∉ H := by
            by_contra hall; push Not at hall
            exact hH_top (eq_top_iff.mpr fun w _ ↦ hall w)
          obtain ⟨w, hw⟩ := hne_top
          obtain ⟨v, rfl⟩ := InformationTheory.intModTwoHom_surjective D' w
          refine ⟨v, fun h0 ↦ hw ?_⟩
          dsimp only [ψ, πH] at h0
          rwa [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff] at h0
        have hM_pos : 0 < InformationTheory.pmfEntropy (uA₁.map ψ) +
            InformationTheory.pmfEntropy (uB₁.map ψ) :=
          InformationTheory.add_pmfEntropy_map_pos_of_span_top hA₁ hB₁ hspan ψ hψ_nontriv
        have hd_pos : 0 < d := by nlinarith
        obtain ⟨Ax, By, hx, hy, hAx_sub, hBy_sub, hcard_lt, hk'_le, hlog_step⟩ :=
          InformationTheory.exists_fiber_subsets_entropicRuzsaDist_le
            hA₁ hB₁ hspan ψ hψ_nontriv hd_pos hM_bd
        rw [hdist_eq] at hk'_le hlog_step
        have hN_lt : #Ax + #By < N := lt_of_lt_of_le hcard_lt (by omega)
        obtain ⟨A₁', hA₁'sub, B₁', hB₁'sub, hA₁'ne, hB₁'ne, hlog_ih, hrkA₁', hrkB₁'⟩ :=
          ih (#Ax + #By) hN_lt D' Ax By hx hy le_rfl
        refine ⟨A₁', hA₁'sub.trans hAx_sub, B₁', hB₁'sub.trans hBy_sub,
          hA₁'ne, hB₁'ne, ?_,
          hrkA₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₂_nn),
          hrkB₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₂_nn)⟩
        rw [log_div_add_log_div_eq hA₁'ne hx hA₁, log_div_add_log_div_eq hB₁'ne hy hB₁]
        change Real.log ((#Ax : ℝ) / (#A₁' : ℝ)) + Real.log ((#By : ℝ) / (#B₁' : ℝ)) ≤
          B₁ * InformationTheory.entropicRuzsaDist
            (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy) at hlog_ih
        linarith

/-- **Green–Manners–Tao weak integer polynomial Freiman–Ruzsa theorem** (B. Green, F. Manners, and
T. Tao, "Sumsets and entropy revisited", *Random Structures & Algorithms* **66** (2025), no. 1,
Paper No. e21252, Theorem 1.11): if `C` is a Marton polynomial Freiman–Ruzsa exponent over
`Fin n → ZMod 2`, then there exist positive constants `C₁ > 0` and `C₂ > 0` forming a weak
polynomial Freiman–Ruzsa exponent pair `(C₁, C₂)` on finite-dimensional integer lattices
`Fin D → ℤ`. -/
theorem green_manners_tao_weak_int_pfr_of_marton_pfr {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ Finset.IsWeakIntPFRExponent C₁ C₂ := by
  let M : ℝ := InformationTheory.martonSubgroupDistConst C
  have hM_pos : 0 < M := InformationTheory.martonSubgroupDistConst_pos C
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ : ℝ := 16 * M
  let C₂ : ℝ := 40 / Real.log 2
  have hC₁_pos : 0 < C₁ := mul_pos (by norm_num) hM_pos
  have hC₂_pos : 0 < C₂ := div_pos (by norm_num) hlog2_pos
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, isWeakIntPFRExponent_iff.mpr fun D A K hA hAK ↦ ?_⟩
  have hK1 : 1 ≤ K := one_le_of_nonempty_of_card_add_self_le hA hAK
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let B : Finset (Fin D → ℤ) := A.image Neg.neg
  have hB : B.Nonempty := hA.image Neg.neg
  let uA := PMF.uniformFinset A hA
  let uB := PMF.uniformFinset B hB
  let k := InformationTheory.entropicRuzsaDist uA uB
  have hk_le_logK : k ≤ Real.log K := by
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hAA_pos : (0 : ℝ) < #(A + A) := Nat.cast_pos.mpr (hA.add hA).card_pos
    have hB_card : #B = #A := card_image_of_injective A neg_injective
    have hsupp : (uA.subConv uB).support ⊆ ((A + A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) := by
      intro z hz
      rw [PMF.support_subConv, PMF.support_uniformFinset, PMF.support_uniformFinset] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hz
      obtain ⟨a', ha', rfl⟩ := mem_image.mp (mem_coe.mp hb)
      rw [sub_neg_eq_add]
      exact mem_coe.mpr (add_mem_add (mem_coe.mp ha) ha')
    have hsub_ent : InformationTheory.pmfEntropy (uA.subConv uB) ≤ Real.log #(A + A) :=
      InformationTheory.pmfEntropy_le_log_card hsupp
    have hk_le_div : k ≤ Real.log ((#(A + A) : ℝ) / (#A : ℝ)) := by
      dsimp only [k, uA, uB]
      rw [InformationTheory.entropicRuzsaDist_def, InformationTheory.pmfEntropy_uniformFinset A hA,
        InformationTheory.pmfEntropy_uniformFinset B hB, hB_card,
        Real.log_div hAA_pos.ne' hA_pos.ne']
      linarith
    exact hk_le_div.trans (Real.log_le_log (div_pos hAA_pos hA_pos) ((div_le_iff₀ hA_pos).mpr hAK))
  obtain ⟨A', hA'sub, B', hB'sub, hA'ne, hB'ne, hlog_bd, hrkA', _⟩ :=
    exists_subsets_card_and_intAffineRank_le hPFR (#A + #B) D A B hA hB le_rfl
  have hB_log_nn : 0 ≤ Real.log ((#B : ℝ) / (#B' : ℝ)) :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hB'ne.card_pos)).2
      (Nat.cast_le.mpr (card_le_card hB'sub)))
  have hlogA'_le : Real.log ((#A : ℝ) / (#A' : ℝ)) ≤ (C₁ / 2) * Real.log K := by
    have h1 : Real.log ((#A : ℝ) / (#A' : ℝ)) ≤ 8 * M * k := by linarith
    have h2 : 8 * M * k ≤ 8 * M * Real.log K := mul_le_mul_of_nonneg_left hk_le_logK (by positivity)
    calc Real.log ((#A : ℝ) / (#A' : ℝ)) ≤ 8 * M * Real.log K := h1.trans h2
      _ = (C₁ / 2) * Real.log K := by dsimp [C₁]; ring
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hA'_pos : (0 : ℝ) < #A' := Nat.cast_pos.mpr hA'ne.card_pos
  have hdiv_le : (#A : ℝ) / (#A' : ℝ) ≤ K ^ (C₁ / 2) := by
    calc (#A : ℝ) / (#A' : ℝ)
        = Real.exp (Real.log ((#A : ℝ) / (#A' : ℝ))) :=
          (Real.exp_log (div_pos hA_pos hA'_pos)).symm
      _ ≤ Real.exp ((C₁ / 2) * Real.log K) := Real.exp_le_exp.mpr hlogA'_le
      _ = K ^ (C₁ / 2) := by rw [Real.rpow_def_of_pos hK_pos, mul_comm]
  have hcard_ge : (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) := by
    have hmul : (#A : ℝ) ≤ K ^ (C₁ / 2) * (#A' : ℝ) := (div_le_iff₀ hA'_pos).mp hdiv_le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hK_pos.le (-C₁ / 2))
    have hcancel : K ^ (C₁ / 2) * K ^ (-C₁ / 2) = 1 := by
      rw [← Real.rpow_add hK_pos, show C₁ / 2 + -C₁ / 2 = 0 by ring, Real.rpow_zero]
    calc (#A : ℝ) * K ^ (-C₁ / 2)
        ≤ (K ^ (C₁ / 2) * (#A' : ℝ)) * K ^ (-C₁ / 2) := hmul2
      _ = (#A' : ℝ) * (K ^ (C₁ / 2) * K ^ (-C₁ / 2)) := by ring
      _ = (#A' : ℝ) := by rw [hcancel, mul_one]
  exact ⟨A', hA'sub, hcard_ge, hrkA'.trans (mul_le_mul_of_nonneg_left hk_le_logK hC₂_pos.le)⟩

/-- Existential weak integer PFR corollary in `(∃ C₁ > 0, ∃ C₂ > 0, ...)` form from a Marton PFR
exponent `C` in characteristic `2`. -/
theorem exists_pos_isWeakIntPFRExponent_of_marton_pfr {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    ∃ C₁ > 0, ∃ C₂ > 0, Finset.IsWeakIntPFRExponent C₁ C₂ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hW⟩ := green_manners_tao_weak_int_pfr_of_marton_pfr hPFR
  exact ⟨C₁, hC₁, C₂, hC₂, hW⟩

/-- **Nonempty low-rank subset extraction from Marton's conjecture**: given any Marton polynomial
Freiman–Ruzsa exponent `C` over `Fin n → ZMod 2`, there exist `C₁ > 0` and `C₂ > 0` such that
every `D : ℕ`, every nonempty finite `A ⊆ Fin D → ℤ`, and every `K : ℝ` with
`(#(A + A) : ℝ) ≤ K * #A` admit a nonempty subset `A' ⊆ A` satisfying `#A * K ^ (-C₁ / 2) ≤ #A'`
and `(A'.intAffineRank : ℝ) ≤ C₂ * Real.log K`. -/
theorem exists_weak_int_pfr_subset_of_marton_pfr {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
        A.Nonempty → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
          ∃ A' ⊆ A, A'.Nonempty ∧ (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
            (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hW⟩ := green_manners_tao_weak_int_pfr_of_marton_pfr hPFR
  refine ⟨C₁, C₂, hC₁, hC₂, fun D A K hA hK ↦ ?_⟩
  exact hW.exists_nonempty_subset hA hK

end GreenMannersTaoWeakIntPFR

end Finset
