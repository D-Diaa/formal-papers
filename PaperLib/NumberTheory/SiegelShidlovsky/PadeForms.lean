module

public import PaperLib.NumberTheory.SiegelShidlovsky.DiffChain
public import PaperLib.NumberTheory.SiegelShidlovsky.SeriesBounds
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.NumberField.House

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.NumberField.EquivReindex
import Mathlib.NumberTheory.SiegelsLemma

/-!
# Siegel's Lemma over Rings of Integers and Padé Approximating Linear Forms

This module provides the first half of the Diophantine approximation layer in Shidlovsky's proof
of the Siegel–Shidlovsky theorem:

1. `exists_siegel_ringOfIntegers_const`: a uniform Siegel's lemma over the ring of integers
   `𝓞 K` of a number field `K` (including the degenerate zero-matrix case).
2. `nat_factorial_div_mul_inv_eq`: the exact factorial-binomial ratio identity
   $(n!/l!) / (\mu - l)! = (n!/\mu!) \binom{\mu}{l}$.
3. `exists_pade_linear_form`: construction of nonzero polynomial row vectors
   $P_0 \in (\mathcal{O}_K[z])^m$ of degree at most $n$ whose linear form $\sum_j P_{0,j} M_j$
   vanishes at $0$ to order at least $L = m(n+1) - \lfloor n/2 \rfloor$, with controlled houses.
-/

@[expose] public section

open Finset Matrix Polynomial PowerSeries
open scoped Matrix.Norms.Elementwise NumberField

namespace SiegelShidlovsky

/-! ### Siegel's Lemma over the Ring of Integers -/

/-- Uniform Siegel's lemma over the ring of integers $\mathcal{O}_K$ of a number field $K$:
there exists a constant $C_K \ge 1$ depending only on $K$ such that every underdetermined
homogeneous linear system $a \xi = 0$ over $\mathcal{O}_K$ with $\mathrm{house}(a_{k,l})
\le A$ ($A \ge 1$) admits a nonzero solution $\xi \in \mathcal{O}_K^\beta$ with controlled
houses. -/
theorem exists_siegel_ringOfIntegers_const (K : Type*) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 1 ≤ C_K ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) {A : ℝ},
        0 < Fintype.card α → Fintype.card α < Fintype.card β → 1 ≤ A →
        (∀ k l, NumberField.house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
        ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a *ᵥ ξ = 0 ∧
          ∀ l, NumberField.house (algebraMap (𝓞 K) K (ξ l)) ≤
            C_K * (C_K * (Fintype.card β : ℝ) * A) ^
              ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) := by
  classical
  let h : ℕ := Module.finrank ℚ K
  have hh_pos : 0 < h := Module.finrank_pos
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
  let b := (NumberField.RingOfIntegers.basis K).reindex (NumberField.equivReindex K).symm
  let c₀ : ℝ := (h : ℝ) * ‖((NumberField.basisMatrix K).transpose)⁻¹‖
  have hc₀_nonneg : 0 ≤ c₀ := by positivity
  let supB : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun r : K →+* ℂ ↦ NumberField.house (algebraMap (𝓞 K) K (b r))
  have hsupB_nonneg : 0 ≤ supB := by
    simp only [supB, Finset.le_sup'_iff, Finset.mem_univ, true_and]
    exact ⟨Classical.arbitrary _, NumberField.house_nonneg _⟩
  let c₂ : ℝ := max 1 (max 1 c₀ * max 1 supB)
  have hc₂_one : 1 ≤ c₂ := le_max_left _ _
  have hc₀_supB_le : c₀ * supB ≤ c₂ :=
    (mul_le_mul (le_max_right 1 c₀) (le_max_right 1 supB) hsupB_nonneg
      (le_trans zero_le_one (le_max_left 1 c₀))).trans (le_max_right _ _)
  have hsupB_le_c₂ : supB ≤ c₂ :=
    (le_mul_of_one_le_left hsupB_nonneg (le_max_left 1 c₀)).trans
      ((mul_le_mul_of_nonneg_left (le_max_right 1 supB)
        (le_trans zero_le_one (le_max_left 1 c₀))).trans (le_max_right _ _))
  let C_K : ℝ := max 1 ((h : ℝ) * c₂)
  have hCK_one : 1 ≤ C_K := le_max_left _ _
  have hhc₂_le : (h : ℝ) * c₂ ≤ C_K := le_max_right _ _
  have hhsupB_le : (h : ℝ) * supB ≤ C_K :=
    (mul_le_mul_of_nonneg_left hsupB_le_c₂ (Nat.cast_nonneg h)).trans hhc₂_le
  -- Bound on `b.repr x i` in terms of `house x`.
  have hrepr_bound : ∀ (x : 𝓞 K) (i : K →+* ℂ),
      |(b.repr x i : ℝ)| ≤ c₀ * NumberField.house (algebraMap (𝓞 K) K x) := by
    intro x i
    let σ := NumberField.canonicalEmbedding K
    have hinv := NumberField.inverse_basisMatrix_mulVec_eq_repr x i
    have hcoeff_eq :
        ((((NumberField.integralBasis K).reindex
          (NumberField.equivReindex K).symm).repr (algebraMap (𝓞 K) K x) i : ℚ) : ℂ) =
        ((b.repr x i : ℤ) : ℂ) := by
      simp only [b, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
        NumberField.integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast]
    calc |(b.repr x i : ℝ)|
      _ = ‖((b.repr x i : ℤ) : ℂ)‖ := by rw [Complex.norm_intCast]
      _ = ‖((NumberField.basisMatrix K).transpose)⁻¹.mulVec
            (fun j ↦ σ (algebraMap (𝓞 K) K x) j) i‖ := by
          rw [← hcoeff_eq, ← hinv]
      _ ≤ ∑ j : K →+* ℂ,
            ‖((NumberField.basisMatrix K).transpose)⁻¹ i j‖ *
              ‖σ (algebraMap (𝓞 K) K x) j‖ := by
          exact norm_sum_le_of_le _ fun _ _ ↦ (norm_mul _ _).le
      _ ≤ ∑ j : K →+* ℂ,
            ‖((NumberField.basisMatrix K).transpose)⁻¹‖ *
              NumberField.house (algebraMap (𝓞 K) K x) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul
            (Matrix.norm_apply_le_norm _)
            (norm_le_pi_norm (σ (algebraMap (𝓞 K) K x)) j)
            (norm_nonneg _) (norm_nonneg _)
      _ = c₀ * NumberField.house (algebraMap (𝓞 K) K x) := by
          simp [c₀, h, NumberField.Embeddings.card, mul_assoc]
  refine ⟨C_K, hCK_one, ?_⟩
  intro α β _ _ a A hcardα_pos hcard_lt hA_one ha_bound
  let A_Z : Matrix (α × (K →+* ℂ)) (β × (K →+* ℂ)) ℤ :=
    fun kr lu ↦ b.repr (a kr.1 lu.1 * b lu.2) kr.2
  have hAZ_norm : ‖A_Z‖ ≤ c₂ * A := by
    rw [Matrix.norm_le_iff
      (mul_nonneg (le_trans zero_le_one hc₂_one) (le_trans zero_le_one hA_one))]
    intro kr lu
    have hbl : NumberField.house (algebraMap (𝓞 K) K (b lu.2)) ≤ supB :=
      Finset.le_sup' (f := fun r : K →+* ℂ ↦ NumberField.house (algebraMap (𝓞 K) K (b r)))
        (Finset.mem_univ lu.2)
    have hnorm_AZ : ‖A_Z kr lu‖ = |(b.repr (a kr.1 lu.1 * b lu.2) kr.2 : ℝ)| := by
      change ‖b.repr (a kr.1 lu.1 * b lu.2) kr.2‖ = _
      exact Int.norm_eq_abs _
    calc ‖A_Z kr lu‖
      _ = |(b.repr (a kr.1 lu.1 * b lu.2) kr.2 : ℝ)| := hnorm_AZ
      _ ≤ c₀ * NumberField.house (algebraMap (𝓞 K) K (a kr.1 lu.1 * b lu.2)) :=
          hrepr_bound (a kr.1 lu.1 * b lu.2) kr.2
      _ ≤ c₀ * (NumberField.house (algebraMap (𝓞 K) K (a kr.1 lu.1)) *
            NumberField.house (algebraMap (𝓞 K) K (b lu.2))) := by
          rw [map_mul]
          exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc₀_nonneg
      _ ≤ c₀ * (A * supB) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (ha_bound kr.1 lu.1) hbl (NumberField.house_nonneg _)
              (le_trans zero_le_one hA_one))
            hc₀_nonneg
      _ = (c₀ * supB) * A := by ring
      _ ≤ c₂ * A := mul_le_mul_of_nonneg_right hc₀_supB_le (le_trans zero_le_one hA_one)
  have hcard1 : Fintype.card (α × (K →+* ℂ)) = Fintype.card α * h := by
    rw [Fintype.card_prod, NumberField.Embeddings.card]
  have hcard2 : Fintype.card (β × (K →+* ℂ)) = Fintype.card β * h := by
    rw [Fintype.card_prod, NumberField.Embeddings.card]
  have hlt_prod : Fintype.card (α × (K →+* ℂ)) < Fintype.card (β × (K →+* ℂ)) := by
    rw [hcard1, hcard2]
    exact Nat.mul_lt_mul_of_pos_right hcard_lt hh_pos
  have hpos_prod : 0 < Fintype.card (α × (K →+* ℂ)) := by
    rw [hcard1]
    exact Nat.mul_pos hcardα_pos hh_pos
  obtain ⟨x, hx_ne, hAx, hx_norm⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A_Z hlt_prod hpos_prod
  let ξ : β → 𝓞 K := fun l ↦ ∑ r : K →+* ℂ, (x (l, r) : 𝓞 K) * b r
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    apply hx_ne
    funext ⟨l, r⟩
    have hl : ∑ u : K →+* ℂ, x (l, u) • b u = 0 := by
      have h1 := congr_fun h0 l
      simpa only [ξ, Pi.zero_apply, zsmul_eq_mul] using h1
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent (fun u ↦ x (l, u)) hl) r
  have haξ : a *ᵥ ξ = 0 := by
    funext k
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hlin : ∀ l r, a k l * b r = ∑ u : K →+* ℂ, (A_Z (k, u) (l, r) : 𝓞 K) * b u := by
      intro l r
      simpa only [A_Z, zsmul_eq_mul] using (b.sum_repr (a k l * b r)).symm
    have h0u : ∀ u : K →+* ℂ,
        ∑ l : β, ∑ r : K →+* ℂ, (A_Z (k, u) (l, r) : 𝓞 K) * (x (l, r) : 𝓞 K) = 0 := by
      intro u
      have hku := congr_fun hAx (k, u)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type] at hku
      exact_mod_cast hku
    calc ∑ l : β, a k l * ξ l
      _ = ∑ l : β, ∑ r : K →+* ℂ, (x (l, r) : 𝓞 K) * (a k l * b r) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ l : β, ∑ r : K →+* ℂ, ∑ u : K →+* ℂ,
            ((A_Z (k, u) (l, r) : 𝓞 K) * (x (l, r) : 𝓞 K)) * b u := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hlin l r, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ u : K →+* ℂ,
            (∑ l : β, ∑ r : K →+* ℂ,
              (A_Z (k, u) (l, r) : 𝓞 K) * (x (l, r) : 𝓞 K)) * b u := by
          conv_lhs =>
            arg 2; ext l; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
      _ = 0 := by simp [h0u]
  -- Exponent simplification and house bound on `ξ`.
  have hexp_eq :
      ((Fintype.card (α × (K →+* ℂ)) : ℝ) /
        ((Fintype.card (β × (K →+* ℂ)) : ℝ) - (Fintype.card (α × (K →+* ℂ)) : ℝ))) =
      ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) := by
    rw [hcard1, hcard2]
    push_cast
    rw [← sub_mul, mul_div_mul_right _ _ hh_ne]
  have hexp_nonneg :
      0 ≤ (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) := by
    refine div_nonneg (Nat.cast_nonneg _) ?_
    have : (Fintype.card α : ℝ) < (Fintype.card β : ℝ) := Nat.cast_lt.mpr hcard_lt
    linarith
  have hmax_le : max 1 ‖A_Z‖ ≤ c₂ * A :=
    max_le (one_le_mul_of_one_le_of_one_le hc₂_one hA_one) hAZ_norm
  have hbase_le :
      (Fintype.card (β × (K →+* ℂ)) : ℝ) * max 1 ‖A_Z‖ ≤
        C_K * (Fintype.card β : ℝ) * A := by
    rw [hcard2, Nat.cast_mul]
    calc ((Fintype.card β : ℝ) * (h : ℝ)) * max 1 ‖A_Z‖
      _ ≤ ((Fintype.card β : ℝ) * (h : ℝ)) * (c₂ * A) := by
          exact mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = ((h : ℝ) * c₂) * (Fintype.card β : ℝ) * A := by ring
      _ ≤ C_K * (Fintype.card β : ℝ) * A := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhc₂_le (Nat.cast_nonneg _))
            (le_trans zero_le_one hA_one)
  have hx_bound : ‖x‖ ≤ (C_K * (Fintype.card β : ℝ) * A) ^
      ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) := by
    rw [hexp_eq] at hx_norm
    exact hx_norm.trans (Real.rpow_le_rpow (by positivity) hbase_le hexp_nonneg)
  refine ⟨ξ, hξ_ne, haξ, fun l ↦ ?_⟩
  calc NumberField.house (algebraMap (𝓞 K) K (ξ l))
    _ = NumberField.house
          (∑ r : K →+* ℂ,
            algebraMap (𝓞 K) K (x (l, r) : 𝓞 K) * algebraMap (𝓞 K) K (b r)) := by
        simp only [ξ, map_sum, map_mul]
    _ ≤ ∑ r : K →+* ℂ,
          NumberField.house (algebraMap (𝓞 K) K (x (l, r) : 𝓞 K) *
            algebraMap (𝓞 K) K (b r)) :=
        NumberField.house_sum_le_sum_house _ _
    _ ≤ ∑ r : K →+* ℂ, ‖x (l, r)‖ * supB := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr_le : NumberField.house (algebraMap (𝓞 K) K (b r)) ≤ supB :=
          Finset.le_sup' (f := fun u : K →+* ℂ ↦ NumberField.house (algebraMap (𝓞 K) K (b u)))
            (Finset.mem_univ r)
        have hxr : NumberField.house (algebraMap (𝓞 K) K (x (l, r) : 𝓞 K)) = ‖x (l, r)‖ := by
          simp only [map_intCast, NumberField.house_intCast, Int.norm_eq_abs, Int.cast_abs]
        exact (NumberField.house_mul_le _ _).trans (by
          rw [hxr]
          exact mul_le_mul_of_nonneg_left hr_le (norm_nonneg _))
    _ ≤ ∑ _r : K →+* ℂ, ‖x‖ * supB := by
        refine Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm x (l, r)) hsupB_nonneg
    _ = ((h : ℝ) * supB) * ‖x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          NumberField.Embeddings.card, h]
        ring
    _ ≤ C_K * (C_K * (Fintype.card β : ℝ) * A) ^
          ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) :=
        mul_le_mul hhsupB_le hx_bound (norm_nonneg _) (le_trans zero_le_one hCK_one)

/-! ### Factorial Binomial Ratio Identity -/

/-- Exact factorial-binomial identity: for $l \le n$ and $l \le \mu$,
$(n! / l!) / (\mu - l)! = (n! / \mu!) \binom{\mu}{l}$ in any field of characteristic $0$. -/
lemma nat_factorial_div_mul_inv_eq {F : Type*} [Field F] [CharZero F]
    {n μ l : ℕ} (hln : l ≤ n) (hlμ : l ≤ μ) :
    ((n.factorial / l.factorial : ℕ) : F) / ((μ - l).factorial : F) =
      ((n.factorial : F) / (μ.factorial : F)) * (μ.choose l : F) := by
  have h1 : ((n.factorial / l.factorial : ℕ) : F) * (l.factorial : F) = (n.factorial : F) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hln)
  have h2 : (μ.choose l : F) * (l.factorial : F) * ((μ - l).factorial : F) = (μ.factorial : F) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlμ
  have hμ_ne : (μ.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero μ)
  have hml_ne : ((μ - l).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl_ne : (l.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [div_mul_eq_mul_div, div_eq_div_iff hml_ne hμ_ne]
  have hprod :
      ((n.factorial / l.factorial : ℕ) : F) * (μ.factorial : F) * (l.factorial : F) =
        (n.factorial : F) * (μ.choose l : F) * ((μ - l).factorial : F) * (l.factorial : F) := by
    calc ((n.factorial / l.factorial : ℕ) : F) * (μ.factorial : F) * (l.factorial : F)
      _ = (((n.factorial / l.factorial : ℕ) : F) * (l.factorial : F)) * (μ.factorial : F) := by ring
      _ = (n.factorial : F) * ((μ.choose l : F) * (l.factorial : F) * ((μ - l).factorial : F)) := by
          rw [h1, h2]
      _ = (n.factorial : F) * (μ.choose l : F) * ((μ - l).factorial : F) * (l.factorial : F) := by
          ring
  exact mul_right_cancel₀ hl_ne hprod

/-! ### Padé Approximating Linear Form Construction -/

/-- Existence of Padé approximating linear forms for a family of $m \ge 1$ Siegel $E$-functions
over a number field $K \subseteq \mathbb{C}$: for every $\delta > 0$, there exists $C_p \ge 1$
such that for every $n \ge 2$ there is a nonzero polynomial row vector
$P_0 \in (\mathcal{O}_K[z])^m$ of degree at most $n$ with coefficient houses bounded by
$C_p (n!/l!) (n+1)^{\delta n}$ whose linear form $\sum_j P_{0,j} M_j$ vanishes at $0$ to order
at least $L = m(n+1) - \lfloor n/2 \rfloor$. -/
theorem exists_pade_linear_form {m : ℕ} (hm : 1 ≤ m)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    {aM : Fin m → ℕ → K} {qM : ℕ → ℕ}
    (haM_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (j : Fin m) (n : ℕ) (σ : K →+* ℂ),
        ‖σ (aM j n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hqM_pos : ∀ n, 1 ≤ qM n)
    (hqM_int : ∀ j n k, k ≤ n → IsIntegral ℤ ((qM n : K) * aM j k))
    (hqM_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n, (qM n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ P₀ : Fin m → Polynomial (𝓞 K),
        P₀ ≠ 0 ∧
        (∀ j, (P₀ j).natDegree ≤ n) ∧
        (∀ j l, l ≤ n →
          NumberField.house (algebraMap (𝓞 K) K ((P₀ j).coeff l)) ≤
            C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) ∧
        let L : ℕ := m * (n + 1) - n / 2
        let M_ser : Fin m → PowerSeries ℂ :=
          fun j ↦ PowerSeries.mk fun k ↦ (aM j k : ℂ) / (k.factorial : ℂ)
        (L : ℕ∞) ≤ PowerSeries.order
          (∑ j : Fin m,
            (((P₀ j).map (algebraMap (𝓞 K) ℂ) : Polynomial ℂ) : PowerSeries ℂ) * M_ser j) := by
  classical
  obtain ⟨C_K, hCK_one, hSiegel⟩ := exists_siegel_ringOfIntegers_const K
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let η : ℝ := δ / (32 * (m : ℝ) ^ 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨C_a, hCa_pos, hCa⟩ := haM_grow η hη_pos
  obtain ⟨C_q, hCq_pos, hCq⟩ := hqM_grow η hη_pos
  have haM_house : ∀ (j : Fin m) (k : ℕ),
      NumberField.house (aM j k) ≤ C_a * ((k + 1 : ℝ) ^ (η * (k : ℝ))) := by
    intro j k
    rw [NumberField.house_eq_sup']
    let B : NNReal := ⟨C_a * ((k + 1 : ℝ) ^ (η * (k : ℝ))), by positivity⟩
    have hle : Finset.univ.sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ (aM j k)‖₊) ≤ B := by
      rw [Finset.sup'_le_iff]
      intro φ _
      exact hCa j k φ
    exact (NNReal.coe_le_coe.mpr hle).trans_eq rfl
  let B_m : ℝ := ((m + 1 : ℝ) ^ (η * (m : ℝ)))
  have hBm_one : 1 ≤ B_m := Real.one_le_rpow (by linarith) (by positivity)
  have hBm_nonneg : 0 ≤ B_m := le_trans zero_le_one hBm_one
  let B_base : ℝ := 2 * (2 : ℝ) ^ m * B_m ^ 2
  have hBbase_one : 1 ≤ B_base := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ B_m ^ 2 := one_le_pow₀ hBm_one
    nlinarith
  have hε_geo : 0 < δ / (8 * (m : ℝ)) := by positivity
  obtain ⟨C_geo, hCgeo_pos, hCgeo⟩ := exists_const_pow_le_succ_rpow_mul hBbase_one hε_geo
  let C_tot : ℝ := max 1 (C_K * (m : ℝ) * max 1 (C_q * C_a) * B_base * C_geo)
  have hCtot_one : 1 ≤ C_tot := le_max_left _ _
  let C_p : ℝ := C_K * C_tot ^ (4 * m)
  have hCp_one : 1 ≤ C_p :=
    one_le_mul_of_one_le_of_one_le hCK_one (one_le_pow₀ hCtot_one)
  refine ⟨C_p, hCp_one, ?_⟩
  intro n hn2
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  let L : ℕ := m * (n + 1) - n / 2
  let Q : ℕ := m * (n + 1)
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hL_pos : 0 < L := by
    have h1 : n / 2 < n + 1 := by omega
    have h2 : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hL_lt_Q : L < Q := by
    have h1 : 1 ≤ n / 2 := by omega
    have h2 : n / 2 < m * (n + 1) := by
      have : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  have hQL_eq : Q - L = n / 2 := by
    have h2 : n / 2 ≤ m * (n + 1) := by
      have : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  -- Construct the `L × (Fin m × Fin (n + 1))` Siegel matrix over `𝓞 K`.
  let q_aM : Fin m → ℕ → 𝓞 K := fun j k ↦
    if hk : k ≤ L then
      ⟨(qM L : K) * aM j k, (mem_integralClosure_iff ℤ K).mpr (hqM_int j L k hk)⟩
    else 0
  have hq_aM_coe : ∀ j k, k ≤ L → algebraMap (𝓞 K) K (q_aM j k) = (qM L : K) * aM j k :=
    fun j k hk ↦ by
      simp only [q_aM, hk, ↓reduceDIte]
      rfl
  let M_mat : Matrix (Fin L) (Fin m × Fin (n + 1)) (𝓞 K) := fun μ jl ↦
    if jl.2.1 ≤ μ.1 then ((μ.1.choose jl.2.1 : ℕ) : 𝓞 K) * q_aM jl.1 (μ.1 - jl.2.1) else 0
  -- Uniform entry house bound `A_n`.
  let A_n : ℝ := max 1 (C_q * C_a * ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1) *
    ((n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ))))
  have hAn_one : 1 ≤ A_n := le_max_left _ _
  have hL_pow_bound :
      ((L + 1 : ℝ) ^ (η * (L : ℝ))) ≤
        B_m ^ (n + 1) * ((n + 1 : ℝ) ^ (2 * η * (m : ℝ) * (n : ℝ))) := by
    have hL_le : (L : ℝ) ≤ (m : ℝ) * (n + 1 : ℝ) := by
      have : L ≤ m * (n + 1) := Nat.sub_le _ _
      exact_mod_cast this
    have hL1_le : (L + 1 : ℝ) ≤ ((m : ℝ) + 1) * (n + 1 : ℝ) := by
      have h1 : L + 1 ≤ m * (n + 1) + 1 := Nat.add_le_add_right (Nat.sub_le _ _) 1
      have h2 : m * (n + 1) + 1 ≤ (m + 1) * (n + 1) := by nlinarith
      exact_mod_cast h1.trans h2
    have hn1_le_2n : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : n + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    calc ((L + 1 : ℝ) ^ (η * (L : ℝ)))
      _ ≤ (((m : ℝ) + 1) * (n + 1 : ℝ)) ^ (η * ((m : ℝ) * (n + 1 : ℝ))) := by
          refine (Real.rpow_le_rpow (by positivity) hL1_le (by positivity)).trans ?_
          exact Real.rpow_le_rpow_of_exponent_le (by nlinarith)
            (mul_le_mul_of_nonneg_left hL_le hη_pos.le)
      _ = ((m : ℝ) + 1) ^ ((η * (m : ℝ)) * (n + 1 : ℝ)) *
            (n + 1 : ℝ) ^ (η * (m : ℝ) * (n + 1 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      _ = B_m ^ (n + 1) * (n + 1 : ℝ) ^ (η * (m : ℝ) * (n + 1 : ℝ)) := by
          congr 1
          rw [Real.rpow_mul (by positivity), ← Nat.cast_add_one n, Real.rpow_natCast]
      _ ≤ B_m ^ (n + 1) * (n + 1 : ℝ) ^ (2 * η * (m : ℝ) * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have : η * (m : ℝ) * (n + 1 : ℝ) ≤ η * (m : ℝ) * (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hn1_le_2n (by positivity)
          linarith
  have hM_bound : ∀ μ jl, NumberField.house (algebraMap (𝓞 K) K (M_mat μ jl)) ≤ A_n := by
    intro μ jl
    by_cases hle : jl.2.1 ≤ μ.1
    · have hsub_le : μ.1 - jl.2.1 ≤ L := by omega
      have hchoose_le : (μ.1.choose jl.2.1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (n + 1) := by
        have h1 : μ.1.choose jl.2.1 ≤ 2 ^ μ.1 := Nat.choose_le_two_pow μ.1 jl.2.1
        have h2 : 2 ^ μ.1 ≤ 2 ^ (m * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : (2 ^ (m * (n + 1)) : ℝ) = ((2 : ℝ) ^ m) ^ (n + 1) := by
          rw [pow_mul]
        rw [← h3]
        exact_mod_cast h1.trans h2
      have hq_le : (qM L : ℝ) ≤ C_q * ((L + 1 : ℝ) ^ (η * (L : ℝ))) := hCq L
      have ha_le : NumberField.house (aM jl.1 (μ.1 - jl.2.1)) ≤
          C_a * ((L + 1 : ℝ) ^ (η * (L : ℝ))) := by
        refine (haM_house jl.1 (μ.1 - jl.2.1)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hCa_pos.le
        have hk_le : ((μ.1 - jl.2.1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hsub_le
        calc ((μ.1 - jl.2.1 : ℕ) + 1 : ℝ) ^ (η * ((μ.1 - jl.2.1 : ℕ) : ℝ))
          _ ≤ (L + 1 : ℝ) ^ (η * ((μ.1 - jl.2.1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ ≤ (L + 1 : ℝ) ^ (η * (L : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith)
                (mul_le_mul_of_nonneg_left hk_le hη_pos.le)
      have hval_eq : algebraMap (𝓞 K) K (M_mat μ jl) =
          ((μ.1.choose jl.2.1 : ℕ) : K) * ((qM L : K) * aM jl.1 (μ.1 - jl.2.1)) := by
        simp only [M_mat, hle, ↓reduceIte, map_mul, map_natCast, hq_aM_coe _ _ hsub_le]
      rw [hval_eq]
      have hpow_sq :
          (B_m ^ (n + 1) * ((n + 1 : ℝ) ^ (2 * η * (m : ℝ) * (n : ℝ)))) ^ 2 =
            (B_m ^ 2) ^ (n + 1) * ((n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ))) := by
        rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
          ← Real.rpow_natCast ((n + 1 : ℝ) ^ _) 2, ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      calc NumberField.house
              (((μ.1.choose jl.2.1 : ℕ) : K) * ((qM L : K) * aM jl.1 (μ.1 - jl.2.1)))
        _ = (μ.1.choose jl.2.1 : ℝ) *
              ((qM L : ℝ) * NumberField.house (aM jl.1 (μ.1 - jl.2.1))) := by
            rw [NumberField.house_nat_mul, NumberField.house_nat_mul]
        _ ≤ ((2 : ℝ) ^ m) ^ (n + 1) *
              ((C_q * ((L + 1 : ℝ) ^ (η * (L : ℝ)))) *
                (C_a * ((L + 1 : ℝ) ^ (η * (L : ℝ))))) := by
            refine mul_le_mul hchoose_le
              (mul_le_mul hq_le ha_le (NumberField.house_nonneg _) (by positivity))
              (mul_nonneg (Nat.cast_nonneg _) (NumberField.house_nonneg _)) (by positivity)
        _ = C_q * C_a * ((2 : ℝ) ^ m) ^ (n + 1) * (((L + 1 : ℝ) ^ (η * (L : ℝ))) ^ 2) := by ring
        _ ≤ C_q * C_a * ((2 : ℝ) ^ m) ^ (n + 1) *
              ((B_m ^ (n + 1) * ((n + 1 : ℝ) ^ (2 * η * (m : ℝ) * (n : ℝ)))) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hL_pow_bound 2
        _ = C_q * C_a * ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1) *
              ((n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ))) := by
            rw [hpow_sq, mul_pow]
            ring
        _ ≤ A_n := le_max_right _ _
    · simp only [M_mat, hle, ↓reduceIte, map_zero]
      have h0 : NumberField.house (0 : K) = 0 := by simp [NumberField.house]
      rw [h0]
      exact le_trans zero_le_one hAn_one
  -- Apply Siegel's lemma over `𝓞 K`.
  have hcard_L : Fintype.card (Fin L) = L := Fintype.card_fin L
  have hcard_Q : Fintype.card (Fin m × Fin (n + 1)) = Q := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨p, hp_ne, hp_ker, hp_house⟩ :=
    hSiegel M_mat (by rw [hcard_L]; exact hL_pos)
      (by rw [hcard_L, hcard_Q]; exact hL_lt_Q) hAn_one hM_bound
  -- Simplify the Siegel house bound on `p jl` to `C_p * (n + 1) ^ (δ * n)`.
  have hp_bound : ∀ jl,
      NumberField.house (algebraMap (𝓞 K) K (p jl)) ≤
        C_p * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) := by
    intro jl
    have hraw := hp_house jl
    rw [hcard_L, hcard_Q] at hraw
    have hexp_le : (L : ℝ) / ((Q : ℝ) - (L : ℝ)) ≤ 4 * (m : ℝ) := by
      have hQL_real : (Q : ℝ) - (L : ℝ) = ((n / 2 : ℕ) : ℝ) := by
        rw [← hQL_eq, Nat.cast_sub hL_lt_Q.le]
      rw [hQL_real]
      have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hhalf_pos]
      have hn4 : n + 1 ≤ 4 * (n / 2) := by omega
      have hL_le_4 : L ≤ 4 * m * (n / 2) := by
        have h1 : L ≤ m * (n + 1) := Nat.sub_le _ _
        calc L ≤ m * (n + 1) := h1
          _ ≤ m * (4 * (n / 2)) := Nat.mul_le_mul_left m hn4
          _ = 4 * m * (n / 2) := by ring
      exact_mod_cast hL_le_4
    have hCQAn_one : 1 ≤ C_K * (Q : ℝ) * A_n := by
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCK_one hQ1) hAn_one
    have hCQAn_le : C_K * (Q : ℝ) * A_n ≤
        C_tot * ((n + 1 : ℝ) ^ ((δ / (4 * (m : ℝ))) * (n : ℝ))) := by
      have hn1_two : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
      have hAn_le : A_n ≤ max 1 (C_q * C_a) * ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1) *
          ((n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ))) := by
        refine max_le ?_ ?_
        · have h1 : (1 : ℝ) ≤ max 1 (C_q * C_a) := le_max_left _ _
          have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1) :=
            one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
              (one_le_pow₀ hBm_one))
          have h3 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ)) :=
            Real.one_le_rpow (by linarith) (by positivity)
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 1 (C_q * C_a)) (by positivity))
            (by positivity)
      have h4ηm : 4 * η * (m : ℝ) = δ / (8 * (m : ℝ)) := by
        dsimp only [η]
        field_simp
        ring
      have hrpow_double :
          ((n + 1 : ℝ) ^ ((δ / (8 * (m : ℝ))) * (n : ℝ))) *
              ((n + 1 : ℝ) ^ ((δ / (8 * (m : ℝ))) * (n : ℝ))) =
            (n + 1 : ℝ) ^ ((δ / (4 * (m : ℝ))) * (n : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      calc C_K * (Q : ℝ) * A_n
        _ = C_K * ((m : ℝ) * (n + 1 : ℝ)) * A_n := by simp [Q]
        _ ≤ C_K * ((m : ℝ) * (2 : ℝ) ^ (n + 1)) *
              (max 1 (C_q * C_a) * ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1) *
                ((n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ)))) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hn1_two hm_pos.le) (by positivity))
              hAn_le (by positivity) (by positivity)
        _ = (C_K * (m : ℝ) * max 1 (C_q * C_a)) * B_base ^ (n + 1) *
              ((n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ))) := by
            have hBpow : (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1) =
                B_base ^ (n + 1) := by
              rw [← mul_pow]
              simp only [B_base, mul_assoc]
            calc C_K * ((m : ℝ) * (2 : ℝ) ^ (n + 1)) *
                    (max 1 (C_q * C_a) * ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1) *
                      (n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ)))
              _ = (C_K * (m : ℝ) * max 1 (C_q * C_a)) *
                    ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m * B_m ^ 2) ^ (n + 1)) *
                    (n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ)) := by ring
              _ = (C_K * (m : ℝ) * max 1 (C_q * C_a)) * B_base ^ (n + 1) *
                    (n + 1 : ℝ) ^ (4 * η * (m : ℝ) * (n : ℝ)) := by rw [hBpow]
        _ = (C_K * (m : ℝ) * max 1 (C_q * C_a) * B_base) * B_base ^ n *
              ((n + 1 : ℝ) ^ ((δ / (8 * (m : ℝ))) * (n : ℝ))) := by
            rw [pow_succ', h4ηm]
            ring
        _ ≤ (C_K * (m : ℝ) * max 1 (C_q * C_a) * B_base) *
              (C_geo * ((n + 1 : ℝ) ^ ((δ / (8 * (m : ℝ))) * (n : ℝ)))) *
              ((n + 1 : ℝ) ^ ((δ / (8 * (m : ℝ))) * (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hCgeo n) (by positivity)) (by positivity)
        _ = (C_K * (m : ℝ) * max 1 (C_q * C_a) * B_base * C_geo) *
              (((n + 1 : ℝ) ^ ((δ / (8 * (m : ℝ))) * (n : ℝ))) *
                ((n + 1 : ℝ) ^ ((δ / (8 * (m : ℝ))) * (n : ℝ)))) := by ring
        _ = (C_K * (m : ℝ) * max 1 (C_q * C_a) * B_base * C_geo) *
              ((n + 1 : ℝ) ^ ((δ / (4 * (m : ℝ))) * (n : ℝ))) := by rw [hrpow_double]
        _ ≤ C_tot * ((n + 1 : ℝ) ^ ((δ / (4 * (m : ℝ))) * (n : ℝ))) := by
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc NumberField.house (algebraMap (𝓞 K) K (p jl))
      _ ≤ C_K * (C_K * (Q : ℝ) * A_n) ^ ((L : ℝ) / ((Q : ℝ) - (L : ℝ))) := hraw
      _ ≤ C_K * (C_K * (Q : ℝ) * A_n) ^ (4 * (m : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hCQAn_one hexp_le) (by positivity)
      _ ≤ C_K * (C_tot * ((n + 1 : ℝ) ^ ((δ / (4 * (m : ℝ))) * (n : ℝ)))) ^ (4 * (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow (by positivity) hCQAn_le (by positivity)
      _ = C_p * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity)]
          have hpow : C_tot ^ (4 * (m : ℝ)) = C_tot ^ (4 * m) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
          have hexp : (δ / (4 * (m : ℝ))) * (n : ℝ) * (4 * (m : ℝ)) = δ * (n : ℝ) := by
            field_simp
          rw [hpow, hexp]
          simp [C_p, mul_assoc]
  -- Define the Padé polynomial row vector `P₀`.
  let P₀ : Fin m → Polynomial (𝓞 K) := fun j ↦
    ∑ l : Fin (n + 1),
      Polynomial.monomial l.1 (((n.factorial / l.1.factorial : ℕ) : 𝓞 K) * p (j, l))
  have hP₀_coeff : ∀ (j : Fin m) (l : ℕ),
      (P₀ j).coeff l =
        if h : l < n + 1 then
          ((n.factorial / l.factorial : ℕ) : 𝓞 K) * p (j, ⟨l, h⟩)
        else 0 := by
    intro j l
    simp only [P₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases h : l < n + 1
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro x _ hx
        have hne : x.1 ≠ l := fun h1 ↦ hx (Fin.ext h1)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : x.1 ≠ l := fun h1 ↦ h (h1 ▸ x.2)
      simp [hne]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    apply hp_ne
    funext ⟨j, l⟩
    have hcoeff : (P₀ j).coeff l.1 = 0 := by rw [h0]; simp
    simp only [hP₀_coeff, l.2, ↓reduceDIte] at hcoeff
    have hfac_pos : 0 < n.factorial / l.1.factorial :=
      Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)
    have hfac_ne : (((n.factorial / l.1.factorial : ℕ) : 𝓞 K)) ≠ 0 :=
      Nat.cast_ne_zero.mpr hfac_pos.ne'
    exact (mul_eq_zero.mp hcoeff).resolve_left hfac_ne
  have hP₀_deg : ∀ j, (P₀ j).natDegree ≤ n := by
    intro j
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro l hl
    have hlt : ¬ l < n + 1 := by omega
    simp [hP₀_coeff, hlt]
  have hP₀_house : ∀ j l, l ≤ n →
      NumberField.house (algebraMap (𝓞 K) K ((P₀ j).coeff l)) ≤
        C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) := by
    intro j l hl
    have hlt : l < n + 1 := by omega
    simp only [hP₀_coeff, hlt, ↓reduceDIte, map_mul, map_natCast, NumberField.house_nat_mul]
    calc ((n.factorial / l.factorial : ℕ) : ℝ) *
            NumberField.house (algebraMap (𝓞 K) K (p (j, ⟨l, hlt⟩)))
      _ ≤ ((n.factorial / l.factorial : ℕ) : ℝ) * (C_p * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hp_bound (j, ⟨l, hlt⟩)) (Nat.cast_nonneg _)
      _ = C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) := by ring
  -- Order bound at `z = 0`.
  refine ⟨P₀, hP₀_ne, hP₀_deg, hP₀_house, ?_⟩
  dsimp only
  apply PowerSeries.le_order
  intro μ hμ_lt
  have hμ : μ < L := by exact_mod_cast hμ_lt
  let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
  let M_ser : Fin m → PowerSeries ℂ :=
    fun j ↦ PowerSeries.mk fun k ↦ (aM j k : ℂ) / (k.factorial : ℂ)
  change PowerSeries.coeff μ
      (∑ j : Fin m, (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j) = 0
  rw [map_sum]
  have hker_μ :
      ∑ j : Fin m, ∑ l : Fin (n + 1),
        toC (M_mat ⟨μ, hμ⟩ (j, l)) * toC (p (j, l)) = 0 := by
    have h0 := congr_fun hp_ker ⟨μ, hμ⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type] at h0
    have h1 := congr_arg toC h0
    simpa only [map_sum, map_mul, map_zero] using h1
  have hq_ne : (qM L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqM_pos L; omega)
  have hterm : ∀ j : Fin m,
      PowerSeries.coeff μ ((((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j) =
        ((n.factorial : ℂ) / ((μ.factorial : ℂ) * (qM L : ℂ))) *
          ∑ l : Fin (n + 1), toC (M_mat ⟨μ, hμ⟩ (j, l)) * toC (p (j, l)) := by
    intro j
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.coeff b (M_ser j)), Finset.mul_sum]
    have hsum_range :
        ∑ l ∈ Finset.range (μ + 1),
            PowerSeries.coeff l (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) *
              PowerSeries.coeff (μ - l) (M_ser j) =
          ∑ l : Fin (n + 1),
            if l.1 ≤ μ then
              toC ((P₀ j).coeff l.1) * ((aM j (μ - l.1) : ℂ) / ((μ - l.1).factorial : ℂ))
            else 0 := by
      trans ∑ l ∈ Finset.range (n + 1),
          if l ≤ μ then
            toC ((P₀ j).coeff l) * ((aM j (μ - l) : ℂ) / ((μ - l).factorial : ℂ))
          else 0
      · symm
        rw [Finset.sum_ite]
        simp only [Finset.sum_const_zero, add_zero]
        have hsub : (Finset.range (n + 1)).filter (· ≤ μ) ⊆ Finset.range (μ + 1) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp only [Polynomial.coeff_coe, Polynomial.coeff_map, M_ser, PowerSeries.coeff_mk]
        · intro x hx hnot
          have hgt : n < x := by
            simp only [Finset.mem_filter, Finset.mem_range, not_and] at hnot
            rw [Finset.mem_range] at hx
            by_contra hle
            exact hnot (by omega) (by omega)
          simp only [Polynomial.coeff_coe, Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP₀_deg j) hgt),
            map_zero, zero_mul]
      · exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm
    rw [hsum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hle : l.1 ≤ μ
    · simp only [hle, ↓reduceIte, hP₀_coeff j l.1, l.2, ↓reduceDIte, map_mul, map_natCast]
      have hsub_le : μ - l.1 ≤ L := by omega
      have hM_val : toC (M_mat ⟨μ, hμ⟩ (j, l)) =
          (μ.choose l.1 : ℂ) * ((qM L : ℂ) * (aM j (μ - l.1) : ℂ)) := by
        simp only [M_mat, hle, ↓reduceIte, map_mul, map_natCast]
        have hcoe : toC (q_aM j (μ - l.1)) =
            ((algebraMap (𝓞 K) K (q_aM j (μ - l.1)) : K) : ℂ) := rfl
        rw [hcoe, hq_aM_coe j (μ - l.1) hsub_le]
        push_cast
        rfl
      rw [hM_val]
      have hfac := nat_factorial_div_mul_inv_eq (F := ℂ) (by omega : l.1 ≤ n) hle
      calc ((n.factorial / l.1.factorial : ℕ) : ℂ) * toC (p (j, l)) *
              ((aM j (μ - l.1) : ℂ) / ((μ - l.1).factorial : ℂ))
        _ = (((n.factorial / l.1.factorial : ℕ) : ℂ) / ((μ - l.1).factorial : ℂ)) *
              (aM j (μ - l.1) : ℂ) * toC (p (j, l)) := by ring
        _ = ((n.factorial : ℂ) / (μ.factorial : ℂ)) * (μ.choose l.1 : ℂ) *
              (aM j (μ - l.1) : ℂ) * toC (p (j, l)) := by rw [hfac]
        _ = (n.factorial : ℂ) / ((μ.factorial : ℂ) * (qM L : ℂ)) *
              ((μ.choose l.1 : ℂ) * ((qM L : ℂ) * (aM j (μ - l.1) : ℂ)) * toC (p (j, l))) := by
            field_simp [hq_ne]
    · simp [M_mat, hle]
  simp_rw [hterm]
  rw [← Finset.mul_sum, hker_μ, mul_zero]

end SiegelShidlovsky
