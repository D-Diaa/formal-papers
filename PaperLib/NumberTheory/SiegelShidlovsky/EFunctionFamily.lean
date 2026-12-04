module

public import PaperLib.NumberTheory.SiegelShidlovsky.Defs
public import PaperLib.NumberTheory.SiegelShidlovsky.DiffEq
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import PaperLib.NumberTheory.SiegelShidlovsky.SeriesBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Common Number Field, Integral ODE Descent, and Monomial $E$-Function Systems

This module prepares an admissible Siegel–Shidlovsky family $f : \mathrm{Fin}\, r \to
\mathbb{C} \to \mathbb{C}$ for Padé approximation and Shidlovsky's lemma:

1. **Common number field and integral ODE descent**
   (`SiegelShidlovsky.exists_common_numberField_and_integral_ode`): merges the coefficient fields
   $K_i$ and $\mathbb{Q}(\alpha)$ into a single number field $K \subset \mathbb{C}$ with a common
   denominator sequence $q(n) = \prod_i q_i(n)$, descends the inhomogeneous ODE $(T, A, b)$ from
   $\mathbb{C}[z]$ to $K[z]$ via a $K$-linear functional $\varphi : \mathbb{C} \to_K K$ with
   $\varphi(T(\alpha)) = 1$, and clears denominators to $\mathcal{O}_K[z]$.
2. **Homogeneous monomial $E$-function systems**
   (`SiegelShidlovsky.exists_monomial_homogeneous_system`): constructs the $m = \binom{N + r}{r}$
   monomials $M_j(z) = \prod_i f_i(z)^{e_{j,i}}$ of degree $\le N$ (with $M_0 \equiv 1$),
   establishes closed binomial-convolution Taylor coefficients over $K$ with denominator $q(n)^N$,
   builds the homogeneous integral matrix $B_{\mathcal{O}} \in M_m(\mathcal{O}_K[z])$ satisfied
   both pointwise and in $\mathbb{C}\llbracket X \rrbracket$, and proves $\mathbb{C}[X]$-linear
   independence of the monomial power series from `IsAlgIndepOverRatFunc f`.
-/

public section

open scoped NumberField
open Finset Filter Polynomial

namespace SiegelShidlovsky

/-! ### Common Number Field and Integral ODE Descent -/

/-- Apply a $K$-linear functional $\varphi : \mathbb{C} \to_K K$ coefficientwise to a polynomial
$P \in \mathbb{C}[X]$. -/
private noncomputable def mapPolyLinear {K : IntermediateField ℚ ℂ} (φ : ℂ →ₗ[K] K)
    (P : Polynomial ℂ) : Polynomial K :=
  ∑ k ∈ P.support, Polynomial.monomial k (φ (P.coeff k))

private lemma coeff_mapPolyLinear {K : IntermediateField ℚ ℂ} (φ : ℂ →ₗ[K] K)
    (P : Polynomial ℂ) (n : ℕ) :
    (mapPolyLinear φ P).coeff n = φ (P.coeff n) := by
  simp only [mapPolyLinear, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro h; exact absurd hn h
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
    simp [hkn]

private lemma eval_mapPolyLinear {K : IntermediateField ℚ ℂ} (φ : ℂ →ₗ[K] K)
    (P : Polynomial ℂ) (x : K) :
    (mapPolyLinear φ P).eval x = φ (P.eval (x : ℂ)) := by
  have hdeg : (mapPolyLinear φ P).natDegree ≤ P.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_mapPolyLinear, Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Polynomial.eval_eq_sum_range,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mapPolyLinear, mul_comm (P.coeff k), ← IntermediateField.coe_pow]
  change φ (P.coeff k) * x ^ k = φ (algebraMap K ℂ (x ^ k) * P.coeff k)
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Merge the coefficient fields of a finite family of Siegel $E$-functions and a nonsingular
algebraic point $\alpha$ into a single number field $K \subset \mathbb{C}$ with a common
denominator sequence $q$, and descend the cleared linear differential system $(T, A, b)$ to an
integral system $(T_{\mathcal{O}}, A_{\mathcal{O}}, b_{\mathcal{O}})$ over $\mathcal{O}_K[z]$
remaining nonsingular at $\alpha$. -/
theorem exists_common_numberField_and_integral_ode {r : ℕ}
    {T : Polynomial ℂ} {A : Matrix (Fin r) (Fin r) (Polynomial ℂ)}
    {b : Fin r → Polynomial ℂ} {f : Fin r → ℂ → ℂ}
    (hE : ∀ i : Fin r, IsSiegelEFunction (f i))
    (hode : SatisfiesClearedLinearDiffEq T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (αK : K)
      (aK : Fin r → ℕ → K) (q : ℕ → ℕ)
      (T_O : Polynomial (𝓞 K))
      (A_O : Matrix (Fin r) (Fin r) (Polynomial (𝓞 K)))
      (b_O : Fin r → Polynomial (𝓞 K)),
      (αK : ℂ) = α ∧
      (∀ i z, HasSum (fun n : ℕ ↦ (aK i n : ℂ) / (n.factorial : ℂ) * z ^ n) (f i z)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin r) (n : ℕ) (σ : K →+* ℂ),
          ‖σ (aK i n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (∀ n, 1 ≤ q n) ∧
      (∀ i n k, k ≤ n → IsIntegral ℤ ((q n : K) * aK i k)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n, (q n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (T_O.map (algebraMap (𝓞 K) ℂ)).eval α ≠ 0 ∧
      SatisfiesClearedLinearDiffEq
        (T_O.map (algebraMap (𝓞 K) ℂ))
        (A_O.map (Polynomial.map (algebraMap (𝓞 K) ℂ)))
        (fun i ↦ (b_O i).map (algebraMap (𝓞 K) ℂ)) f := by
  classical
  -- Step 1: Extract data for each `i : Fin r` and build the compositum number field `K`.
  choose a_c Ki hKi_fin a_Ki hsum_i hcoe_i hgrow_i q_i hq_pos_i hq_int_i hq_grow_i using hE
  let K_sup : IntermediateField ℚ ℂ := ⨆ i : Fin r, Ki i
  let K : IntermediateField ℚ ℂ := K_sup ⊔ IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let _ : ∀ i : Fin r, FiniteDimensional ℚ (Ki i) := hKi_fin
  let _ : FiniteDimensional ℚ K_sup := IntermediateField.finiteDimensional_iSup_of_finite
  let _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hα.isAlgebraic.isIntegral
  let _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup _ _
  let hNF : NumberField K := ⟨⟩
  have hKi_le : ∀ i : Fin r, Ki i ≤ K := fun i ↦ le_trans (le_iSup Ki i) le_sup_left
  let incl : ∀ i : Fin r, Ki i →ₐ[ℚ] K := fun i ↦ IntermediateField.inclusion (hKi_le i)
  have hα_mem : α ∈ K :=
    (le_sup_right : IntermediateField.adjoin ℚ ({α} : Set ℂ) ≤ K)
      (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α))
  let αK : K := ⟨α, hα_mem⟩
  let aK : Fin r → ℕ → K := fun i n ↦ incl i (a_Ki i n)
  have haK_coe : ∀ i n, (aK i n : ℂ) = a_c i n := fun i n ↦ hcoe_i i n
  have haK_sum : ∀ i z,
      HasSum (fun n : ℕ ↦ (aK i n : ℂ) / (n.factorial : ℂ) * z ^ n) (f i z) := fun i z ↦ by
    simpa only [haK_coe] using hsum_i i z
  have haK_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (i : Fin r) (n : ℕ) (σ : K →+* ℂ),
        ‖σ (aK i n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
    intro ε hε
    choose Ci hCi hbi using fun i ↦ hgrow_i i ε hε
    have hsum_nonneg : 0 ≤ ∑ j : Fin r, Ci j := Finset.sum_nonneg fun j _ ↦ (hCi j).le
    refine ⟨1 + ∑ i : Fin r, Ci i, by linarith, fun i n σ ↦ ?_⟩
    let σi : Ki i →+* ℂ := σ.comp (incl i).toRingHom
    have h1 := hbi i n σi
    have hCi_le : Ci i ≤ 1 + ∑ j : Fin r, Ci j := by
      have hle : Ci i ≤ ∑ j : Fin r, Ci j :=
        Finset.single_le_sum (fun j _ ↦ (hCi j).le) (Finset.mem_univ i)
      linarith
    calc ‖σ (aK i n)‖
      _ = ‖σi (a_Ki i n)‖ := rfl
      _ ≤ Ci i * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := h1
      _ ≤ (1 + ∑ j : Fin r, Ci j) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by gcongr
  -- Shared denominator sequence `q n = ∏ i, q_i i n`.
  let q : ℕ → ℕ := fun n ↦ ∏ i : Fin r, q_i i n
  have hq_pos : ∀ n, 1 ≤ q n := fun n ↦ Finset.one_le_prod fun i _ ↦ hq_pos_i i n
  have hq_int : ∀ i n k, k ≤ n → IsIntegral ℤ ((q n : K) * aK i k) := by
    intro i n k hkn
    have hsplit : q n = (∏ j ∈ Finset.univ.erase i, q_i j n) * q_i i n := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (fun j ↦ q_i j n) (Finset.mem_univ i)).symm
    have h1 : IsIntegral ℤ ((q_i i n : K) * aK i k) := by
      have hraw := (hq_int_i i n k hkn).map ((incl i).toRingHom.toIntAlgHom)
      simpa [aK] using hraw
    rw [hsplit, Nat.cast_mul, mul_assoc]
    exact IsIntegral.mul (isIntegral_natCast _) h1
  have hq_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n, (q n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
    intro ε hε
    have hε' : 0 < ε / ((r : ℝ) + 1) := by positivity
    choose Ci hCi hbi using fun i ↦ hq_grow_i i (ε / ((r : ℝ) + 1)) hε'
    refine ⟨∏ i : Fin r, Ci i, Finset.prod_pos fun i _ ↦ hCi i, fun n ↦ ?_⟩
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hfrac : (r : ℝ) * (ε / ((r : ℝ) + 1) * (n : ℝ)) ≤ ε * (n : ℝ) := by
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have h1 : (r : ℝ) * (ε / ((r : ℝ) + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hr1]
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (q n : ℝ)
      _ = ∏ i : Fin r, (q_i i n : ℝ) := by simp [q]
      _ ≤ ∏ i : Fin r, (Ci i * ((n + 1 : ℝ) ^ (ε / ((r : ℝ) + 1) * (n : ℝ)))) := by
          gcongr with i _
          exact hbi i n
      _ = (∏ i : Fin r, Ci i) * (((n + 1 : ℝ) ^ (ε / ((r : ℝ) + 1) * (n : ℝ))) ^ r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ = (∏ i : Fin r, Ci i) * ((n + 1 : ℝ) ^ ((r : ℝ) * (ε / ((r : ℝ) + 1) * (n : ℝ)))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, mul_comm _ (r : ℝ)]
      _ ≤ (∏ i : Fin r, Ci i) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hfrac)
            (Finset.prod_nonneg fun i _ ↦ (hCi i).le)
  -- Step 2: Convert the pointwise ODE to a `PowerSeries ℂ` identity.
  have haK_grow_C : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖(aK i n : ℂ)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
    intro i ε hε
    obtain ⟨C, hC, h⟩ := haK_grow ε hε
    exact ⟨C, hC, fun n ↦ h i n (algebraMap K ℂ)⟩
  have hode_ps := eSeries_ode_to_powerSeries haK_sum haK_grow_C hode
  -- Step 3: Descend `(T, A, b)` from `ℂ[X]` to `K[X]` via `φ : ℂ →ₗ[K] K` with `φ (T.eval α) = 1`.
  let toSpan : K →ₗ[K] ℂ := LinearMap.toSpanSingleton K ℂ (T.eval α)
  have hker : LinearMap.ker toSpan = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hmul : (c : ℂ) * T.eval α = 0 := by simpa [toSpan, Algebra.smul_def] using hc
    have hc0 : (c : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right hα.eval_ne_zero
    exact Subtype.ext hc0
  obtain ⟨φ, hφ⟩ := toSpan.exists_leftInverse_of_injective hker
  have hφ_Tα : φ (T.eval α) = 1 := by
    have h1 := LinearMap.congr_fun hφ 1
    simpa [toSpan] using h1
  let T_K : Polynomial K := mapPolyLinear φ T
  let A_K : Matrix (Fin r) (Fin r) (Polynomial K) := fun i j ↦ mapPolyLinear φ (A i j)
  let b_K : Fin r → Polynomial K := fun i ↦ mapPolyLinear φ (b i)
  have hTK_eval : T_K.eval αK = 1 := by
    rw [eval_mapPolyLinear]
    exact hφ_Tα
  -- Verify `T_K * F_K'_i = b_K i + ∑ j, A_K i j * F_K j` in `PowerSeries K`.
  let F_K : Fin r → PowerSeries K := fun i ↦ PowerSeries.mk fun n ↦ aK i n / (n.factorial : K)
  have hode_ps_K : ∀ i : Fin r,
      (T_K : PowerSeries K) * PowerSeries.derivative (F_K i) =
        (b_K i : PowerSeries K) + ∑ j : Fin r, (A_K i j : PowerSeries K) * F_K j := by
    intro i
    refine PowerSeries.ext fun n ↦ ?_
    have hC := congr_arg (PowerSeries.coeff n) (hode_ps i)
    simp only [PowerSeries.coeff_mul, map_add, map_sum, Polynomial.coeff_coe] at hC ⊢
    have hφC := congr_arg φ hC
    simp only [map_add, map_sum] at hφC
    have hmul_K : ∀ (c : ℂ) (x : K), φ (c * (x : ℂ)) = φ c * x := fun c x ↦ by
      rw [mul_comm]
      change φ (algebraMap K ℂ x * c) = φ c * x
      rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hFd_coe : ∀ k : ℕ,
        PowerSeries.coeff k (PowerSeries.derivative
            (PowerSeries.mk fun m ↦ (aK i m : ℂ) / (m.factorial : ℂ))) =
          ((PowerSeries.coeff k (PowerSeries.derivative (F_K i)) : K) : ℂ) := by
      intro k
      simp [F_K, PowerSeries.coeff_derivative]
    have hF_coe : ∀ (j : Fin r) (k : ℕ),
        PowerSeries.coeff k (PowerSeries.mk fun m ↦ (aK j m : ℂ) / (m.factorial : ℂ)) =
          ((PowerSeries.coeff k (F_K j) : K) : ℂ) := by
      intro j k
      simp [F_K]
    simp only [hFd_coe, hF_coe, hmul_K] at hφC
    simpa only [T_K, A_K, b_K, coeff_mapPolyLinear] using hφC
  -- Convert back to a pointwise ODE over `ℂ` for `(T_K.map, A_K.map, b_K.map)`.
  let toKC : K →+* ℂ := algebraMap K ℂ
  have hode_K_pt : SatisfiesClearedLinearDiffEq (T_K.map toKC)
      (A_K.map (Polynomial.map toKC)) (fun i ↦ (b_K i).map toKC) f := by
    refine ⟨hode.differentiable, fun i z ↦ ?_⟩
    let F_C : Fin r → PowerSeries ℂ :=
      fun j ↦ PowerSeries.mk fun n ↦ (aK j n : ℂ) / (n.factorial : ℂ)
    have hps_C : ((T_K.map toKC : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.derivative (F_C i) =
        (((b_K i).map toKC : Polynomial ℂ) : PowerSeries ℂ) +
          ∑ j : Fin r, (((A_K i j).map toKC : Polynomial ℂ) : PowerSeries ℂ) * F_C j := by
      refine PowerSeries.ext fun n ↦ ?_
      have hn := congr_arg toKC (congr_arg (PowerSeries.coeff n) (hode_ps_K i))
      simp only [PowerSeries.coeff_mul, map_add, map_sum, map_mul, Polynomial.coeff_coe,
        Polynomial.coeff_map] at hn ⊢
      have hFd_eq : ∀ k, PowerSeries.coeff k (PowerSeries.derivative (F_C i)) =
          toKC (PowerSeries.coeff k (PowerSeries.derivative (F_K i))) := fun k ↦ by
        simp [F_C, F_K, PowerSeries.coeff_derivative, toKC]
      have hF_eq : ∀ j k, PowerSeries.coeff k (F_C j) = toKC (PowerSeries.coeff k (F_K j)) :=
        fun j k ↦ by simp [F_C, F_K, toKC]
      simp only [hFd_eq, hF_eq]
      exact hn
    have hLHS : HasSum (fun n : ℕ ↦ PowerSeries.coeff n
        (((T_K.map toKC : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.derivative (F_C i)) * z ^ n)
        ((T_K.map toKC).eval z * deriv (f i) z) := by
      refine hasSum_poly_mul_powerSeries (T_K.map toKC) (PowerSeries.derivative (F_C i)) ?_
      have hFd : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.derivative (F_C i)) =
          (aK i (n + 1) : ℂ) / (n.factorial : ℂ) := by
        intro n
        rw [PowerSeries.coeff_derivative]
        simp only [F_C, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]
        have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      simpa only [hFd] using hasSum_eSeries_deriv (haK_sum i) (haK_grow_C i) z
    have hRHS : HasSum (fun n : ℕ ↦ PowerSeries.coeff n
        ((((b_K i).map toKC : Polynomial ℂ) : PowerSeries ℂ) +
          ∑ j : Fin r, (((A_K i j).map toKC : Polynomial ℂ) : PowerSeries ℂ) * F_C j) * z ^ n)
        (((b_K i).map toKC).eval z + ∑ j : Fin r, ((A_K i j).map toKC).eval z * f j z) := by
      have hb_s : HasSum (fun n : ℕ ↦
          PowerSeries.coeff n (((b_K i).map toKC : Polynomial ℂ) : PowerSeries ℂ) * z ^ n)
          (((b_K i).map toKC).eval z) := by
        rw [Polynomial.eval_eq_sum_range]
        simp_rw [← Polynomial.coeff_coe]
        refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
        rw [Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge (by simpa using hn)), zero_mul]
      have hA_s : HasSum (fun n : ℕ ↦
          PowerSeries.coeff n
            (∑ j : Fin r, (((A_K i j).map toKC : Polynomial ℂ) : PowerSeries ℂ) * F_C j) * z ^ n)
          (∑ j : Fin r, ((A_K i j).map toKC).eval z * f j z) := by
        have hs := hasSum_sum (s := Finset.univ) fun (j : Fin r) (_ : j ∈ Finset.univ) ↦
          hasSum_poly_mul_powerSeries ((A_K i j).map toKC) (F_C j)
            (by simpa [F_C] using haK_sum j z)
        simpa only [map_sum, Finset.sum_mul] using hs
      simpa only [map_add, add_mul] using hb_s.add hA_s
    rw [hps_C] at hLHS
    simpa [Matrix.map_apply] using hLHS.unique hRHS
  -- Step 4: Clear denominators of `(T_K, A_K, b_K)` into `(𝓞 K)[X]`.
  let coeffSet : Finset K :=
    T_K.support.image T_K.coeff ∪
    (Finset.univ.biUnion fun i : Fin r ↦ (b_K i).support.image (b_K i).coeff) ∪
    (Finset.univ.biUnion fun p : Fin r × Fin r ↦ (A_K p.1 p.2).support.image (A_K p.1 p.2).coeff)
  have hAlgZ : Algebra.IsAlgebraic ℤ K := ⟨fun x ↦ by
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℚ) x
    let Dp : ℕ := ∏ k ∈ p.support, (p.coeff k).den
    have hDp_ne : (Dp : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (p.coeff k).den_ne_zero)
    let qZ : Polynomial ℤ := ∑ k ∈ p.support,
      Polynomial.monomial k ((p.coeff k).num * ((Dp / (p.coeff k).den : ℕ) : ℤ))
    have hqZ_map : qZ.map (algebraMap ℤ ℚ) = Polynomial.C (Dp : ℚ) * p := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      simp only [qZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, map_sum]
      by_cases hk : k ∈ p.support
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
          have hdvd : (p.coeff k).den ∣ Dp := Finset.dvd_prod_of_mem _ hk
          have hmul : ((Dp / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (Dp : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hrat : (p.coeff k) * ((p.coeff k).den : ℚ) = ((p.coeff k).num : ℚ) :=
            Rat.mul_den_eq_num (p.coeff k)
          calc ((p.coeff k).num : ℚ) * ((Dp / (p.coeff k).den : ℕ) : ℚ)
            _ = ((p.coeff k) * ((p.coeff k).den : ℚ)) * ((Dp / (p.coeff k).den : ℕ) : ℚ) := by
                rw [hrat]
            _ = (p.coeff k) * (((Dp / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) := by ring
            _ = (Dp : ℚ) * p.coeff k := by rw [hmul, mul_comm]
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd hk h
      · have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]
    refine ⟨qZ, ?_, ?_⟩
    · intro h0
      have : Polynomial.C (Dp : ℚ) * p = 0 := by rw [← hqZ_map, h0, Polynomial.map_zero]
      have hC0 : Polynomial.C (Dp : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hDp_ne)
      exact hp_monic.ne_zero ((mul_eq_zero.mp this).resolve_left hC0)
    · rw [← Polynomial.aeval_map_algebraMap ℚ, hqZ_map, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_def, hp_eval, mul_zero]⟩
  obtain ⟨dZ, hdZ_ne, hdZ_int⟩ :=
    @Algebra.IsAlgebraic.exists_integral_multiples ℤ K _ _ _ _ hAlgZ coeffSet
  let D : ℕ := dZ.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hdZ_ne
  have hD_int : ∀ x ∈ coeffSet, IsIntegral ℤ ((D : K) * x) := by
    intro x hx
    have h1 := hdZ_int x hx
    rw [zsmul_eq_mul] at h1
    rcases Int.natAbs_eq dZ with heq | heq
    · have : (D : K) = (dZ : K) := by
        dsimp only [D]
        have hcast : (dZ : K) = ((dZ.natAbs : ℕ) : K) := by
          conv_lhs => rw [heq]
          exact Int.cast_natCast _
        exact hcast.symm
      rwa [this]
    · have : (D : K) = -(dZ : K) := by
        dsimp only [D]
        have hcast : (dZ : K) = -((dZ.natAbs : ℕ) : K) := by
          conv_lhs => rw [heq]
          rw [Int.cast_neg, Int.cast_natCast]
        rw [hcast, neg_neg]
      rw [this, neg_mul]
      exact h1.neg
  have liftPoly : ∀ P : Polynomial K, (∀ k, P.coeff k ∈ coeffSet ∨ P.coeff k = 0) →
      ∃ P_O : Polynomial (𝓞 K),
        P_O.map (algebraMap (𝓞 K) K) = Polynomial.C (D : K) * P := by
    intro P hP
    have hcoeff_int : ∀ k : ℕ, (D : K) * P.coeff k ∈ integralClosure ℤ K := fun k ↦ by
      rw [mem_integralClosure_iff]
      rcases hP k with hm | hz
      · exact hD_int _ hm
      · rw [hz, mul_zero]; exact isIntegral_zero
    let cO : ℕ → 𝓞 K := fun k ↦ ⟨(D : K) * P.coeff k, hcoeff_int k⟩
    let P_O : Polynomial (𝓞 K) :=
      ∑ k ∈ P.support, Polynomial.monomial k (cO k)
    refine ⟨P_O, ?_⟩
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [P_O, Polynomial.finsetSum_coeff, map_sum, Polynomial.coeff_monomial_apply]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp [cO]
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd hk h
    · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0, mul_zero]
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]]
  obtain ⟨T_O, hTO⟩ := liftPoly T_K fun k ↦ by
    by_cases hk : k ∈ T_K.support
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hk)))
    · exact Or.inr (Polynomial.notMem_support_iff.mp hk)
  have hAO_ex : ∀ p : Fin r × Fin r, ∃ P_O : Polynomial (𝓞 K),
      P_O.map (algebraMap (𝓞 K) K) = Polynomial.C (D : K) * A_K p.1 p.2 := fun p ↦
    liftPoly (A_K p.1 p.2) fun k ↦ by
      by_cases hk : k ∈ (A_K p.1 p.2).support
      · exact Or.inl (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_image_of_mem _ hk⟩))
      · exact Or.inr (Polynomial.notMem_support_iff.mp hk)
  choose A_O_pair hAO_pair using hAO_ex
  let A_O : Matrix (Fin r) (Fin r) (Polynomial (𝓞 K)) := fun i j ↦ A_O_pair (i, j)
  have hbO_ex : ∀ i : Fin r, ∃ P_O : Polynomial (𝓞 K),
      P_O.map (algebraMap (𝓞 K) K) = Polynomial.C (D : K) * b_K i := fun i ↦
    liftPoly (b_K i) fun k ↦ by
      by_cases hk : k ∈ (b_K i).support
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hk⟩)))
      · exact Or.inr (Polynomial.notMem_support_iff.mp hk)
  choose b_O hbO using hbO_ex
  have hmap_comp : ∀ P_O : Polynomial (𝓞 K),
      P_O.map (algebraMap (𝓞 K) ℂ) = (P_O.map (algebraMap (𝓞 K) K)).map toKC := fun P_O ↦ by
    rw [Polynomial.map_map]
    rfl
  have hTO_C : T_O.map (algebraMap (𝓞 K) ℂ) = Polynomial.C (D : ℂ) * T_K.map toKC := by
    rw [hmap_comp, hTO, Polynomial.map_mul, Polynomial.map_C]
    simp [toKC]
  have hAO_C : A_O.map (Polynomial.map (algebraMap (𝓞 K) ℂ)) =
      Polynomial.C (D : ℂ) • A_K.map (Polynomial.map toKC) := by
    refine Matrix.ext fun i j ↦ ?_
    change (A_O_pair (i, j)).map (algebraMap (𝓞 K) ℂ) =
      Polynomial.C (D : ℂ) * (A_K i j).map toKC
    rw [hmap_comp, hAO_pair (i, j), Polynomial.map_mul, Polynomial.map_C]
    simp [toKC]
  have hbO_C : (fun i ↦ (b_O i).map (algebraMap (𝓞 K) ℂ)) =
      Polynomial.C (D : ℂ) • (fun i ↦ (b_K i).map toKC) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, hmap_comp, hbO i, Polynomial.map_mul, Polynomial.map_C]
    simp [toKC]
  have hTO_eval : (T_O.map (algebraMap (𝓞 K) ℂ)).eval α ≠ 0 := by
    rw [hTO_C, Polynomial.eval_mul, Polynomial.eval_C]
    have hTK_C : (T_K.map toKC).eval α = 1 := by
      have : α = toKC αK := rfl
      rw [this, Polynomial.eval_map, Polynomial.eval₂_hom, hTK_eval, map_one]
    rw [hTK_C, mul_one]
    exact Nat.cast_ne_zero.mpr hD_pos.ne'
  have hode_O : SatisfiesClearedLinearDiffEq
      (T_O.map (algebraMap (𝓞 K) ℂ))
      (A_O.map (Polynomial.map (algebraMap (𝓞 K) ℂ)))
      (fun i ↦ (b_O i).map (algebraMap (𝓞 K) ℂ)) f := by
    rw [hTO_C, hAO_C, hbO_C]
    exact hode_K_pt.mul_poly (Polynomial.C (D : ℂ))
  exact ⟨K, hNF, αK, aK, q, T_O, A_O, b_O, rfl, haK_sum, haK_grow, hq_pos, hq_int, hq_grow,
    hTO_eval, hode_O⟩

/-! ### Monomial Exponents and Homogeneous $E$-Function Systems -/

/-- Number of exponent tuples $e : \mathrm{Fin} r \to \mathbb{N}$ with $\sum_i e_i \le N$
equals $\binom{N + r}{r}$. -/
theorem card_monomialExponents (r N : ℕ) :
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.range (N + 1)).filter
      (fun e : Fin r → ℕ ↦ ∑ i : Fin r, e i ≤ N)).card = (N + r).choose r := by
  induction r generalizing N with
  | zero =>
    have hsing : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (N + 1)).filter
        (fun e : Fin 0 → ℕ ↦ ∑ i : Fin 0, e i ≤ N)) = {Fin.elim0} := by
      ext e
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩
    rw [hsing, Finset.card_singleton, Nat.choose_zero_right]
  | succ r ih =>
    let S (M : ℕ) := (Fintype.piFinset fun _ : Fin r ↦ Finset.range (M + 1)).filter
      (fun e : Fin r → ℕ ↦ ∑ i : Fin r, e i ≤ M)
    let T := (Fintype.piFinset fun _ : Fin (r + 1) ↦ Finset.range (N + 1)).filter
      (fun e : Fin (r + 1) → ℕ ↦ ∑ i : Fin (r + 1), e i ≤ N)
    change T.card = (N + (r + 1)).choose (r + 1)
    let consN (k : ℕ) : (Fin r → ℕ) → (Fin (r + 1) → ℕ) :=
      Fin.cons (α := fun _ : Fin (r + 1) ↦ ℕ) k
    have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint
        (fun k ↦ (S (N - k)).image (consN k)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨e₂, _, hcons⟩ := Finset.mem_image.mp he₂
      have h0 := congr_fun hcons 0
      simp only [consN, Fin.cons_zero] at h0
      exact hne h0.symm
    have hTeq : T = (Finset.range (N + 1)).biUnion (fun k ↦ (S (N - k)).image (consN k)) := by
      ext e
      simp only [T, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro ⟨hmem, hsum⟩
        refine ⟨e 0, hmem 0, Fin.tail e, ⟨⟨fun i ↦ ?_, ?_⟩, Fin.cons_self_tail e⟩⟩
        · have hi : e i.succ ≤ ∑ j : Fin r, e j.succ :=
            Finset.single_le_sum (f := fun j : Fin r ↦ e j.succ)
              (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [Fin.sum_univ_succ] at hsum
          simp only [Fin.tail]
          omega
        · rw [Fin.sum_univ_succ] at hsum
          simp only [Fin.tail]
          omega
      · rintro ⟨k, hk, e', ⟨⟨he'mem, he'sum⟩, rfl⟩⟩
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa [consN] using hk
          · have := he'mem j
            simp only [consN, Fin.cons_succ]
            omega
        · rw [Fin.sum_univ_succ]
          simp only [consN, Fin.cons_zero, Fin.cons_succ]
          omega
    rw [hTeq, Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne ↦ hdisj hk₁ hk₂ hne)]
    have hcard_k : ∀ k ∈ Finset.range (N + 1),
        ((S (N - k)).image (consN k)).card = (N - k + r).choose r := by
      intro k _
      rw [Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ ↦ ℕ) k)]
      exact ih (N - k)
    have href : ∑ k ∈ Finset.range (N + 1), (N - k + r).choose r =
        ∑ k ∈ Finset.range (N + 1), (k + r).choose r := by
      simpa using (Finset.sum_range_reflect (fun k ↦ (k + r).choose r) (N + 1))
    rw [Finset.sum_congr rfl hcard_k, href, Nat.sum_range_add_choose]
    rfl

/-- Binomial convolution of two $E$-function Taylor sequences over $K$. -/
private def eMulSeq {K : Type*} [CommRing K] (u v : ℕ → K) : ℕ → K :=
  fun n ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * u k * v (n - k)

private lemma hasSum_eMulSeq {K : IntermediateField ℚ ℂ} {u v : ℕ → K} {f g : ℂ → ℂ}
    (hu_sum : ∀ z, HasSum (fun n : ℕ ↦ (u n : ℂ) / (n.factorial : ℂ) * z ^ n) (f z))
    (hv_sum : ∀ z, HasSum (fun n : ℕ ↦ (v n : ℂ) / (n.factorial : ℂ) * z ^ n) (g z))
    (hu_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖(u n : ℂ)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hv_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖(v n : ℂ)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((eMulSeq u v n : K) : ℂ) / (n.factorial : ℂ) * z ^ n) (f z * g z) := by
  have hsu : Summable (fun n : ℕ ↦ ‖(u n : ℂ) / (n.factorial : ℂ) * z ^ n‖) := by
    simpa only [norm_mul, norm_pow] using summable_eSeries_norm hu_grow ‖z‖ (norm_nonneg z)
  have hsv : Summable (fun n : ℕ ↦ ‖(v n : ℂ) / (n.factorial : ℂ) * z ^ n‖) := by
    simpa only [norm_mul, norm_pow] using summable_eSeries_norm hv_grow ‖z‖ (norm_nonneg z)
  have hprod := hasSum_sum_range_mul_of_summable_norm hsu hsv
  rw [(hu_sum z).tsum_eq, (hv_sum z).tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hcoe : ((eMulSeq u v n : K) : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (u k : ℂ) * (v (n - k) : ℂ) := by
    simp [eMulSeq]
  rw [hcoe, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : ((n.choose k : ℕ) : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  symm
  calc (u k : ℂ) / (k.factorial : ℂ) * z ^ k *
        ((v (n - k) : ℂ) / ((n - k).factorial : ℂ) * z ^ (n - k))
    _ = ((u k : ℂ) * (v (n - k) : ℂ)) / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) *
          (z ^ k * z ^ (n - k)) := by ring
    _ = ((n.choose k : ℂ) * (u k : ℂ) * (v (n - k) : ℂ)) * (n.factorial : ℂ)⁻¹ * z ^ n := by
        rw [hpow, ← div_eq_mul_inv]
        congr 1
        rw [div_eq_div_iff (mul_ne_zero hkf hnkf) hnf, ← hchoose]
        ring

private lemma growth_eMulSeq {K : IntermediateField ℚ ℂ} {u v : ℕ → K}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (u n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (v n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (eMulSeq u v n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
  intro ε hε
  obtain ⟨C₁, hC₁, h1⟩ := hu (ε / 2) (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := hv (ε / 2) (by linarith)
  obtain ⟨C₃, hC₃, h3⟩ := exists_const_pow_le_succ_rpow_mul (B := 2) (by norm_num)
    (show 0 < ε / 2 by linarith)
  refine ⟨C₁ * C₂ * C₃, by positivity, fun n σ ↦ ?_⟩
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  simp only [eMulSeq, map_sum, map_mul, map_natCast]
  calc ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * σ (u k) * σ (v (n - k))‖
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖(n.choose k : ℂ) * σ (u k) * σ (v (n - k))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (C₁ * C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hk1 : ((k : ℝ) + 1) ^ ((ε / 2) * (k : ℝ)) ≤
            (n + 1 : ℝ) ^ ((ε / 2) * (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hkn 1)
            (by positivity)
        have hnk1 : (((n - k : ℕ) : ℝ) + 1) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)) ≤
            (n + 1 : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n k) 1) (by positivity)
        have hsum_exp : (n + 1 : ℝ) ^ ((ε / 2) * (k : ℝ)) *
            (n + 1 : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)) =
            (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
          rw [← Real.rpow_add hpos]
          congr 1
          have hknR : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast Nat.add_sub_of_le hkn
          rw [← mul_add, hknR]
        calc (n.choose k : ℝ) * ‖σ (u k)‖ * ‖σ (v (n - k))‖
          _ ≤ (n.choose k : ℝ) * (C₁ * ((k + 1 : ℝ) ^ ((ε / 2) * (k : ℝ)))) *
                (C₂ * (((n - k : ℕ) + 1 : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)))) := by
              gcongr
              · exact h1 k σ
              · exact h2 (n - k) σ
          _ ≤ (n.choose k : ℝ) * (C₁ * ((n + 1 : ℝ) ^ ((ε / 2) * (k : ℝ)))) *
                (C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)))) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk1 hC₁.le) (by positivity))
                (mul_le_mul_of_nonneg_left hnk1 hC₂.le) (by positivity) (by positivity)
          _ = (n.choose k : ℝ) * (C₁ * C₂ *
                ((n + 1 : ℝ) ^ ((ε / 2) * (k : ℝ)) *
                  (n + 1 : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)))) := by ring
          _ = (n.choose k : ℝ) * (C₁ * C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) := by
              rw [hsum_exp]
    _ = ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ))) *
          (C₁ * C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ n * (C₁ * C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) := by
        congr 1
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ (C₃ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) *
          (C₁ * C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) := by
        gcongr
        exact h3 n
    _ = C₁ * C₂ * C₃ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
        have hmul : (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) =
            (n + 1 : ℝ) ^ (ε * (n : ℝ)) := by
          rw [← Real.rpow_add hpos]
          congr 1
          ring
        calc C₃ * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) *
              (C₁ * C₂ * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))
          _ = C₁ * C₂ * C₃ *
              ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by ring
          _ = C₁ * C₂ * C₃ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by rw [hmul]

/-- Build a Taylor sequence for `∏ i ∈ s, f i ^ e i` over `K` with denominator
`(q n) ^ (∑ i ∈ s, e i)`. -/
private lemma exists_monomial_eSeries_aux {r : ℕ} (K : IntermediateField ℚ ℂ)
    {f : Fin r → ℂ → ℂ} {aK : Fin r → ℕ → K} {q : ℕ → ℕ}
    (hsum : ∀ i z, HasSum (fun n : ℕ ↦ (aK i n : ℂ) / (n.factorial : ℂ) * z ^ n) (f i z))
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (i : Fin r) (n : ℕ) (σ : K →+* ℂ),
        ‖σ (aK i n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hq_int : ∀ i n k, k ≤ n → IsIntegral ℤ ((q n : K) * aK i k))
    (e : Fin r → ℕ) :
    ∃ a : ℕ → K,
      (∀ z, HasSum (fun n : ℕ ↦ (a n : ℂ) / (n.factorial : ℂ) * z ^ n)
        (∏ i : Fin r, f i z ^ e i)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (a n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (∀ n k, k ≤ n → IsIntegral ℤ (((q n ^ (∑ i : Fin r, e i) : ℕ) : K) * a k)) := by
  classical
  -- First build the Taylor sequence for `1`.
  have hone : ∃ a : ℕ → K,
      (∀ z, HasSum (fun n : ℕ ↦ (a n : ℂ) / (n.factorial : ℂ) * z ^ n) (1 : ℂ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (a n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (∀ n k, k ≤ n → IsIntegral ℤ (((q n ^ 0 : ℕ) : K) * a k)) := by
    refine ⟨fun n ↦ if n = 0 then 1 else 0, fun z ↦ ?_, fun ε hε ↦ ⟨1, one_pos, fun n σ ↦ ?_⟩,
      fun n k _ ↦ ?_⟩
    · have := hasSum_single (0 : ℕ) (f := fun n : ℕ ↦
        ((if n = 0 then (1 : K) else 0 : K) : ℂ) / (n.factorial : ℂ) * z ^ n)
        (fun k hk ↦ by simp [hk])
      simpa using this
    · dsimp only
      split_ifs
      · simp only [map_one, norm_one, one_mul]
        exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      · simp only [map_zero, norm_zero]
        positivity
    · dsimp only
      split_ifs
      · simp [isIntegral_one]
      · simp [isIntegral_zero]
  -- Next build the Taylor sequence for `f i ^ d` by induction on `d`.
  have hpow : ∀ (i : Fin r) (d : ℕ), ∃ a : ℕ → K,
      (∀ z, HasSum (fun n : ℕ ↦ (a n : ℂ) / (n.factorial : ℂ) * z ^ n) (f i z ^ d)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (a n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (∀ n k, k ≤ n → IsIntegral ℤ (((q n ^ d : ℕ) : K) * a k)) := by
    intro i d
    induction d with
    | zero => simpa using hone
    | succ d ih =>
      obtain ⟨ad, had_sum, had_grow, had_int⟩ := ih
      refine ⟨eMulSeq ad (aK i), fun z ↦ ?_, ?_, fun n l hln ↦ ?_⟩
      · have hgrow_d : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
            ∀ n : ℕ, ‖(ad n : ℂ)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := fun ε hε ↦ by
          obtain ⟨C, hC, h⟩ := had_grow ε hε
          exact ⟨C, hC, fun n ↦ h n (algebraMap K ℂ)⟩
        have hgrow_i : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
            ∀ n : ℕ, ‖(aK i n : ℂ)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := fun ε hε ↦ by
          obtain ⟨C, hC, h⟩ := hgrow ε hε
          exact ⟨C, hC, fun n ↦ h i n (algebraMap K ℂ)⟩
        simpa [pow_succ] using hasSum_eMulSeq had_sum (hsum i) hgrow_d hgrow_i z
      · exact growth_eMulSeq had_grow fun ε hε ↦ by
          obtain ⟨C, hC, h⟩ := hgrow ε hε
          exact ⟨C, hC, fun n σ ↦ h i n σ⟩
      · rw [pow_succ]
        simp only [eMulSeq, Finset.mul_sum, Nat.cast_mul]
        refine IsIntegral.sum _ fun k hk ↦ ?_
        have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hrew : ((q n ^ d : ℕ) : K) * (q n : K) * ((l.choose k : K) * ad k * aK i (l - k)) =
            (l.choose k : K) * (((q n ^ d : ℕ) : K) * ad k) * ((q n : K) * aK i (l - k)) := by
          ring
        rw [hrew]
        exact (IsIntegral.mul (isIntegral_natCast _) (had_int n k (le_trans hkl hln))).mul
          (hq_int i n (l - k) (le_trans (Nat.sub_le l k) hln))
  -- Finally multiply over `s : Finset (Fin r)` by `Finset.induction`.
  suffices hfin : ∀ s : Finset (Fin r), ∃ a : ℕ → K,
      (∀ z, HasSum (fun n : ℕ ↦ (a n : ℂ) / (n.factorial : ℂ) * z ^ n)
        (∏ i ∈ s, f i z ^ e i)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (a n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (∀ n k, k ≤ n → IsIntegral ℤ (((q n ^ (∑ i ∈ s, e i) : ℕ) : K) * a k)) from hfin Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using hone
  | @insert i s hi ih =>
    obtain ⟨as, has_sum, has_grow, has_int⟩ := ih
    obtain ⟨ai, hai_sum, hai_grow, hai_int⟩ := hpow i (e i)
    refine ⟨eMulSeq ai as, fun z ↦ ?_, growth_eMulSeq hai_grow has_grow, fun n l hln ↦ ?_⟩
    · rw [Finset.prod_insert hi]
      refine hasSum_eMulSeq hai_sum has_sum
        (fun ε hε ↦ by
          obtain ⟨C, hC, h⟩ := hai_grow ε hε
          exact ⟨C, hC, fun n ↦ h n (algebraMap K ℂ)⟩)
        (fun ε hε ↦ by
          obtain ⟨C, hC, h⟩ := has_grow ε hε
          exact ⟨C, hC, fun n ↦ h n (algebraMap K ℂ)⟩) z
    · rw [Finset.sum_insert hi, pow_add]
      simp only [eMulSeq, Finset.mul_sum, Nat.cast_mul]
      refine IsIntegral.sum _ fun k hk ↦ ?_
      have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hrew : ((q n ^ e i : ℕ) : K) * ((q n ^ (∑ j ∈ s, e j) : ℕ) : K) *
            ((l.choose k : K) * ai k * as (l - k)) =
          (l.choose k : K) * (((q n ^ e i : ℕ) : K) * ai k) *
            (((q n ^ (∑ j ∈ s, e j) : ℕ) : K) * as (l - k)) := by ring
      rw [hrew]
      exact (IsIntegral.mul (isIntegral_natCast _) (hai_int n k (le_trans hkl hln))).mul
        (has_int n (l - k) (le_trans (Nat.sub_le l k) hln))

/-- Construct the homogeneous degree-$\le N$ monomial $E$-function system of size
$m = \binom{N + r}{r}$ over $\mathcal{O}_K[z]$, complete with $E$-function Taylor data,
pointwise and formal power-series homogeneous differential equations, and $\mathbb{C}[X]$-linear
independence of the monomial power series. -/
theorem exists_monomial_homogeneous_system {r : ℕ}
    (K : IntermediateField ℚ ℂ)
    {f : Fin r → ℂ → ℂ} {aK : Fin r → ℕ → K} {q : ℕ → ℕ}
    {T_O : Polynomial (𝓞 K)}
    {A_O : Matrix (Fin r) (Fin r) (Polynomial (𝓞 K))}
    {b_O : Fin r → Polynomial (𝓞 K)}
    (hsum : ∀ i z, HasSum (fun n : ℕ ↦ (aK i n : ℂ) / (n.factorial : ℂ) * z ^ n) (f i z))
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (i : Fin r) (n : ℕ) (σ : K →+* ℂ),
        ‖σ (aK i n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hq_pos : ∀ n, 1 ≤ q n)
    (hq_int : ∀ i n k, k ≤ n → IsIntegral ℤ ((q n : K) * aK i k))
    (hq_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n, (q n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hode : SatisfiesClearedLinearDiffEq
      (T_O.map (algebraMap (𝓞 K) ℂ))
      (A_O.map (Polynomial.map (algebraMap (𝓞 K) ℂ)))
      (fun i ↦ (b_O i).map (algebraMap (𝓞 K) ℂ)) f)
    (hindep : IsAlgIndepOverRatFunc f) (N : ℕ) :
    let m : ℕ := (N + r).choose r
    ∃ (hm : 1 ≤ m) (e : Fin m → Fin r → ℕ)
      (M : Fin m → ℂ → ℂ) (aM : Fin m → ℕ → K) (qM : ℕ → ℕ)
      (B_O : Matrix (Fin m) (Fin m) (Polynomial (𝓞 K))),
      Function.Injective e ∧
      (∀ j, ∑ i : Fin r, e j i ≤ N) ∧
      (∀ e' : Fin r → ℕ, (∑ i : Fin r, e' i ≤ N) → ∃ j : Fin m, e j = e') ∧
      e ⟨0, hm⟩ = 0 ∧
      (∀ j z, M j z = ∏ i : Fin r, f i z ^ e j i) ∧
      (∀ j z, HasSum (fun n : ℕ ↦ (aM j n : ℂ) / (n.factorial : ℂ) * z ^ n) (M j z)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (j : Fin m) (n : ℕ) (σ : K →+* ℂ),
          ‖σ (aM j n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (∀ n, 1 ≤ qM n) ∧
      (∀ j n k, k ≤ n → IsIntegral ℤ ((qM n : K) * aM j k)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n, (qM n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
      (∀ j, Differentiable ℂ (M j)) ∧
      (∀ j z, (T_O.map (algebraMap (𝓞 K) ℂ)).eval z * deriv (M j) z =
        ∑ k : Fin m,
          ((B_O j k).map (algebraMap (𝓞 K) ℂ)).eval z * M k z) ∧
      (let M_ser : Fin m → PowerSeries ℂ :=
          fun j ↦ PowerSeries.mk fun n ↦ (aM j n : ℂ) / (n.factorial : ℂ)
       (∀ j, ((T_O.map (algebraMap (𝓞 K) ℂ) : Polynomial ℂ) : PowerSeries ℂ) *
            PowerSeries.derivative (M_ser j) =
          ∑ k : Fin m,
            (((B_O j k).map (algebraMap (𝓞 K) ℂ) : Polynomial ℂ) : PowerSeries ℂ) * M_ser k) ∧
       (∀ P : Fin m → Polynomial ℂ,
          (∑ j : Fin m, (P j : PowerSeries ℂ) * M_ser j) = 0 → P = 0)) := by
  classical
  let E_N : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.range (N + 1)).filter
      (fun e : Fin r → ℕ ↦ ∑ i : Fin r, e i ≤ N)
  have hmem_EN : ∀ e' : Fin r → ℕ, e' ∈ E_N ↔ ∑ i : Fin r, e' i ≤ N := by
    intro e'
    simp only [E_N, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    intro hsum i
    have hi : e' i ≤ ∑ j : Fin r, e' j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcard : E_N.card = (N + r).choose r := card_monomialExponents r N
  let m : ℕ := (N + r).choose r
  have h0_mem : (0 : Fin r → ℕ) ∈ E_N := (hmem_EN 0).mpr (by simp)
  have hm : 1 ≤ m := by
    have : 0 < E_N.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    omega
  let eRaw : Fin m ≃ E_N := (Finset.equivFinOfCardEq hcard).symm
  let j₀ : Fin m := eRaw.symm ⟨0, h0_mem⟩
  let eEquiv : Fin m ≃ E_N := (Equiv.swap (⟨0, hm⟩ : Fin m) j₀).trans eRaw
  let e : Fin m → Fin r → ℕ := fun j ↦ (eEquiv j).1
  have he_inj : Function.Injective e := fun j₁ j₂ h ↦ eEquiv.injective (Subtype.ext h)
  have he_le : ∀ j, ∑ i : Fin r, e j i ≤ N := fun j ↦ (hmem_EN (e j)).mp (eEquiv j).2
  have he_surj : ∀ e' : Fin r → ℕ, (∑ i : Fin r, e' i ≤ N) → ∃ j : Fin m, e j = e' := by
    intro e' he'
    refine ⟨eEquiv.symm ⟨e', (hmem_EN e').mpr he'⟩, ?_⟩
    simp [e]
  have he_zero : e ⟨0, hm⟩ = 0 := by
    simp [e, eEquiv, j₀]
  let M : Fin m → ℂ → ℂ := fun j z ↦ ∏ i : Fin r, f i z ^ e j i
  -- Taylor coefficients `aM` and shared denominator `qM n = (q n)^N`.
  choose aM haM_sum haM_grow_j haM_int_j using
    fun j : Fin m ↦ exists_monomial_eSeries_aux K hsum hgrow hq_int (e j)
  have haM_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (j : Fin m) (n : ℕ) (σ : K →+* ℂ),
        ‖σ (aM j n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
    intro ε hε
    choose Cj hCj hbj using fun j ↦ haM_grow_j j ε hε
    have hsum_nonneg : 0 ≤ ∑ j : Fin m, Cj j := Finset.sum_nonneg fun j _ ↦ (hCj j).le
    refine ⟨1 + ∑ j : Fin m, Cj j, by linarith, fun j n σ ↦ ?_⟩
    have hle : Cj j ≤ 1 + ∑ k : Fin m, Cj k := by
      have := Finset.single_le_sum (fun k _ ↦ (hCj k).le) (Finset.mem_univ j)
      linarith
    exact (hbj j n σ).trans (by gcongr)
  let qM : ℕ → ℕ := fun n ↦ q n ^ N
  have hqM_pos : ∀ n, 1 ≤ qM n := fun n ↦ one_le_pow₀ (hq_pos n)
  have hqM_int : ∀ j n k, k ≤ n → IsIntegral ℤ ((qM n : K) * aM j k) := by
    intro j n k hkn
    have hsplit : q n ^ N = q n ^ (N - ∑ i : Fin r, e j i) * q n ^ (∑ i : Fin r, e j i) := by
      rw [← pow_add, Nat.sub_add_cancel (he_le j)]
    simp only [qM]
    rw [hsplit, Nat.cast_mul, mul_assoc]
    exact IsIntegral.mul (isIntegral_natCast _) (haM_int_j j n k hkn)
  have hqM_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n, (qM n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
    intro ε hε
    obtain ⟨C, hC, h⟩ := hq_grow (ε / ((N : ℝ) + 1)) (by positivity)
    refine ⟨C ^ N, pow_pos hC N, fun n ↦ ?_⟩
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hfrac : (N : ℝ) * (ε / ((N : ℝ) + 1) * (n : ℝ)) ≤ ε * (n : ℝ) := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 : (N : ℝ) * (ε / ((N : ℝ) + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hN1]
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (qM n : ℝ)
      _ = (q n : ℝ) ^ N := by simp [qM]
      _ ≤ (C * ((n + 1 : ℝ) ^ (ε / ((N : ℝ) + 1) * (n : ℝ)))) ^ N :=
          pow_le_pow_left₀ (by positivity) (h n) N
      _ = C ^ N * ((n + 1 : ℝ) ^ ((N : ℝ) * (ε / ((N : ℝ) + 1) * (n : ℝ)))) := by
          rw [mul_pow, ← Real.rpow_natCast ((n + 1 : ℝ) ^ _) N, ← Real.rpow_mul hpos.le,
            mul_comm _ (N : ℝ)]
      _ ≤ C ^ N * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hfrac)
            (pow_nonneg hC.le N)
  -- Construct the homogeneous differential matrix `B_O` over `(𝓞 K)[X]`.
  let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
  let B_O : Matrix (Fin m) (Fin m) (Polynomial (𝓞 K)) := fun j k ↦
    ∑ i : Fin r,
      if 1 ≤ e j i then
        ((e j i : ℕ) : Polynomial (𝓞 K)) *
          ((if e k = Function.update (e j) i (e j i - 1) then b_O i else 0) +
            ∑ l : Fin r,
              if e k = Function.update (Function.update (e j) i (e j i - 1)) l
                (Function.update (e j) i (e j i - 1) l + 1)
              then A_O i l else 0)
      else 0
  have hM_diff : ∀ j, Differentiable ℂ (M j) := fun j ↦
    Differentiable.fun_finsetProd fun i _ ↦ (hode.differentiable i).pow (e j i)
  have hM_ode : ∀ j z, (T_O.map toC).eval z * deriv (M j) z =
      ∑ k : Fin m, ((B_O j k).map toC).eval z * M k z := by
    intro j z
    -- Compute `deriv (M j) z` using `HasDerivAt.fun_finsetProd`.
    have hderiv_M : HasDerivAt (M j)
        (∑ i : Fin r, (∏ t ∈ Finset.univ.erase i, f t z ^ e j t) *
          ((e j i : ℂ) * f i z ^ (e j i - 1) * deriv (f i) z)) z := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)),
          HasDerivAt (fun w ↦ f i w ^ e j i)
            ((e j i : ℂ) * f i z ^ (e j i - 1) * deriv (f i) z) z := fun i _ ↦
        ((hode.differentiable i).differentiableAt.hasDerivAt).pow (e j i)
      simpa [M] using HasDerivAt.fun_finsetProd hterm
    rw [hderiv_M.deriv, Finset.mul_sum]
    -- Helper: relate `M k z` to products with decremented/swapped exponents.
    have hM_dec : ∀ (i : Fin r), 1 ≤ e j i →
        ∃ k₁ : Fin m, e k₁ = Function.update (e j) i (e j i - 1) ∧
          M k₁ z = (∏ t ∈ Finset.univ.erase i, f t z ^ e j t) * f i z ^ (e j i - 1) := by
      intro i hi
      let e_dec : Fin r → ℕ := Function.update (e j) i (e j i - 1)
      have hsum_dec : ∑ t : Fin r, e_dec t ≤ N := by
        have h1 : ∑ t : Fin r, e_dec t + 1 = ∑ t : Fin r, e j t := by
          rw [← Finset.add_sum_erase Finset.univ e_dec (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (e j) (Finset.mem_univ i)]
          have herase : ∑ t ∈ Finset.univ.erase i, e_dec t =
              ∑ t ∈ Finset.univ.erase i, e j t :=
            Finset.sum_congr rfl fun t ht ↦ by
              simp [e_dec, Function.update_of_ne (Finset.mem_erase.mp ht).1]
          rw [herase]
          simp only [e_dec, Function.update_self]
          omega
        have := he_le j
        omega
      obtain ⟨k₁, hk₁⟩ := he_surj e_dec hsum_dec
      refine ⟨k₁, hk₁, ?_⟩
      simp only [M, hk₁]
      rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ f t z ^ e_dec t) (Finset.mem_univ i),
        mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun t ht ↦ by
          simp [e_dec, Function.update_of_ne (Finset.mem_erase.mp ht).1]
      · simp [e_dec]
    have hM_swap : ∀ (i l : Fin r), 1 ≤ e j i →
        let e_dec := Function.update (e j) i (e j i - 1)
        ∃ k₂ : Fin m, e k₂ = Function.update e_dec l (e_dec l + 1) ∧
          M k₂ z = (∏ t ∈ Finset.univ.erase i, f t z ^ e j t) * f i z ^ (e j i - 1) * f l z := by
      intro i l hi e_dec
      let e_sw : Fin r → ℕ := Function.update e_dec l (e_dec l + 1)
      have hsum_dec : ∑ t : Fin r, e_dec t + 1 = ∑ t : Fin r, e j t := by
        rw [← Finset.add_sum_erase Finset.univ e_dec (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (e j) (Finset.mem_univ i)]
        have herase : ∑ t ∈ Finset.univ.erase i, e_dec t =
            ∑ t ∈ Finset.univ.erase i, e j t :=
          Finset.sum_congr rfl fun t ht ↦ by
            simp [e_dec, Function.update_of_ne (Finset.mem_erase.mp ht).1]
        rw [herase]
        simp only [e_dec, Function.update_self]
        omega
      have hsum_sw : ∑ t : Fin r, e_sw t ≤ N := by
        have h1 : ∑ t : Fin r, e_sw t = ∑ t : Fin r, e_dec t + 1 := by
          rw [← Finset.add_sum_erase Finset.univ e_sw (Finset.mem_univ l),
            ← Finset.add_sum_erase Finset.univ e_dec (Finset.mem_univ l)]
          have herase : ∑ t ∈ Finset.univ.erase l, e_sw t =
              ∑ t ∈ Finset.univ.erase l, e_dec t :=
            Finset.sum_congr rfl fun t ht ↦ by
              simp [e_sw, Function.update_of_ne (Finset.mem_erase.mp ht).1]
          rw [herase]
          simp only [e_sw, Function.update_self]
          omega
        have := he_le j
        omega
      obtain ⟨k₂, hk₂⟩ := he_surj e_sw hsum_sw
      obtain ⟨k₁, hk₁, hMk₁⟩ := hM_dec i hi
      refine ⟨k₂, hk₂, ?_⟩
      rw [← hMk₁]
      simp only [M, hk₂, hk₁]
      rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ f t z ^ e_sw t) (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ (fun t ↦ f t z ^ e_dec t) (Finset.mem_univ l)]
      have herase : ∏ t ∈ Finset.univ.erase l, f t z ^ e_sw t =
          ∏ t ∈ Finset.univ.erase l, f t z ^ e_dec t :=
        Finset.prod_congr rfl fun t ht ↦ by
          simp [e_sw, Function.update_of_ne (Finset.mem_erase.mp ht).1]
      rw [herase]
      simp only [e_sw, Function.update_self, pow_succ]
      ring
    -- Expand RHS and swap `∑ k` and `∑ i`.
    have hRHS_expand : ∑ k : Fin m, ((B_O j k).map toC).eval z * M k z =
        ∑ i : Fin r, ∑ k : Fin m,
          (if 1 ≤ e j i then
            (e j i : ℂ) *
              ((if e k = Function.update (e j) i (e j i - 1) then ((b_O i).map toC).eval z else 0) +
                ∑ l : Fin r,
                  if e k = Function.update (Function.update (e j) i (e j i - 1)) l
                    (Function.update (e j) i (e j i - 1) l + 1)
                  then ((A_O i l).map toC).eval z else 0)
          else 0) * M k z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let ev : Polynomial (𝓞 K) →+* ℂ :=
        (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom toC)
      have hev_apply : ∀ P : Polynomial (𝓞 K), ev P = (P.map toC).eval z := fun _ ↦ rfl
      rw [← hev_apply]
      have hB_def : B_O j k = ∑ i : Fin r,
          if 1 ≤ e j i then
            (e j i : Polynomial (𝓞 K)) *
              ((if e k = Function.update (e j) i (e j i - 1) then b_O i else 0) +
                ∑ l : Fin r,
                  if e k = Function.update (Function.update (e j) i (e j i - 1)) l
                    (Function.update (e j) i (e j i - 1) l + 1)
                  then A_O i l else 0)
          else 0 := rfl
      rw [hB_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      by_cases hi : 1 ≤ e j i
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_natCast, map_add, map_sum]
        congr 1
        congr 1
        · split_ifs <;> simp [hev_apply]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> simp [hev_apply]
      · simp only [hi, ↓reduceIte, map_zero]
    rw [hRHS_expand]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 1 ≤ e j i
    · simp only [hi, ↓reduceIte]
      obtain ⟨k₁, hk₁, hMk₁⟩ := hM_dec i hi
      have hterm1 : ∑ k : Fin m,
          (if e k = Function.update (e j) i (e j i - 1) then ((b_O i).map toC).eval z else 0) *
            M k z = ((b_O i).map toC).eval z * M k₁ z := by
        rw [Finset.sum_eq_single k₁]
        · simp [hk₁]
        · intro k _ hkk₁
          have hne : e k ≠ Function.update (e j) i (e j i - 1) := fun h ↦
            hkk₁ (he_inj (h.trans hk₁.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ k₁) h
      have hterm2 : ∀ l : Fin r, ∑ k : Fin m,
          (if e k = Function.update (Function.update (e j) i (e j i - 1)) l
              (Function.update (e j) i (e j i - 1) l + 1)
            then ((A_O i l).map toC).eval z else 0) * M k z =
          ((A_O i l).map toC).eval z *
            ((∏ t ∈ Finset.univ.erase i, f t z ^ e j t) * f i z ^ (e j i - 1) * f l z) := by
        intro l
        obtain ⟨k₂, hk₂, hMk₂⟩ := hM_swap i l hi
        rw [Finset.sum_eq_single k₂]
        · simp [hk₂, hMk₂]
        · intro k _ hkk₂
          have hne : e k ≠ Function.update (Function.update (e j) i (e j i - 1)) l
              (Function.update (e j) i (e j i - 1) l + 1) := fun h ↦
            hkk₂ (he_inj (h.trans hk₂.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ k₂) h
      have hstep : ∑ k : Fin m,
          (e j i : ℂ) *
            ((if e k = Function.update (e j) i (e j i - 1) then ((b_O i).map toC).eval z else 0) +
              ∑ l : Fin r,
                if e k = Function.update (Function.update (e j) i (e j i - 1)) l
                  (Function.update (e j) i (e j i - 1) l + 1)
                then ((A_O i l).map toC).eval z else 0) * M k z =
          (e j i : ℂ) * ((∏ t ∈ Finset.univ.erase i, f t z ^ e j t) * f i z ^ (e j i - 1)) *
            (((b_O i).map toC).eval z + ∑ l : Fin r, ((A_O i l).map toC).eval z * f l z) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [hterm1, hMk₁, Finset.sum_comm]
        simp_rw [hterm2]
        congr 1
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hstep]
      have hode_i := hode.mul_deriv_eq i z
      simp only [Matrix.map_apply] at hode_i
      rw [← hode_i]
      ring
    · have he0 : e j i = 0 := by omega
      simp [he0]
  -- Power-series ODE and `ℂ[X]`-linear independence of `M_ser`.
  let M_ser : Fin m → PowerSeries ℂ :=
    fun j ↦ PowerSeries.mk fun n ↦ (aM j n : ℂ) / (n.factorial : ℂ)
  have hM_ser_ode : ∀ j, ((T_O.map toC : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.derivative (M_ser j) =
      ∑ k : Fin m, (((B_O j k).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser k := by
    have hsat : SatisfiesClearedLinearDiffEq (T_O.map toC) (B_O.map (Polynomial.map toC)) 0 M :=
      ⟨hM_diff, fun j z ↦ by simpa [Matrix.map_apply] using hM_ode j z⟩
    have hgrow_C : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, ‖(aM j n : ℂ)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := fun j ε hε ↦ by
      obtain ⟨C, hC, h⟩ := haM_grow ε hε
      exact ⟨C, hC, fun n ↦ h j n (algebraMap K ℂ)⟩
    have hps := eSeries_ode_to_powerSeries haM_sum hgrow_C hsat
    intro j
    simpa [M_ser, Matrix.map_apply] using hps j
  have hM_ser_indep : ∀ P : Fin m → Polynomial ℂ,
      (∑ j : Fin m, (P j : PowerSeries ℂ) * M_ser j) = 0 → P = 0 := by
    intro P hP
    -- Evaluate the formal identity pointwise at every `z : ℂ`.
    have hpt : ∀ z : ℂ, ∑ j : Fin m, (P j).eval z * M j z = 0 := by
      intro z
      have h1 : HasSum (fun n : ℕ ↦ ∑ j : Fin m,
          PowerSeries.coeff n ((P j : PowerSeries ℂ) * M_ser j) * z ^ n)
          (∑ j : Fin m, (P j).eval z * M j z) :=
        hasSum_sum fun j _ ↦ hasSum_poly_mul_powerSeries (P j) (M_ser j)
          (by simpa [M_ser] using haM_sum j z)
      have h0 : (fun n : ℕ ↦ ∑ j : Fin m,
          PowerSeries.coeff n ((P j : PowerSeries ℂ) * M_ser j) * z ^ n) = 0 := by
        funext n
        rw [← Finset.sum_mul, ← map_sum, hP, map_zero, zero_mul, Pi.zero_apply]
      rw [h0] at h1
      exact h1.unique hasSum_zero
    -- Package `P` as an `MvPolynomial (Fin r) (Polynomial ℂ)` vanishing at `(z, f z)`.
    let Q : MvPolynomial (Fin r) (Polynomial ℂ) :=
      ∑ j : Fin m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (e j)) (P j)
    have hQ0 : Q = 0 := by
      refine hindep Q fun z ↦ ?_
      simp only [Q, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial,
        Polynomial.coe_evalRingHom]
      convert hpt z using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    funext j
    have hcoeff := congr_arg (fun R ↦ R.coeff (Finsupp.equivFunOnFinite.symm (e j))) hQ0
    rw [show (0 : MvPolynomial (Fin r) (Polynomial ℂ)).coeff
      (Finsupp.equivFunOnFinite.symm (e j)) = 0 from rfl] at hcoeff
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa using hcoeff
    · intro k _ hkj
      have hne : Finsupp.equivFunOnFinite.symm (e k) ≠ Finsupp.equivFunOnFinite.symm (e j) :=
        fun h ↦ hkj (he_inj (Finsupp.equivFunOnFinite.symm.injective h))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact ⟨hm, e, M, aM, qM, B_O, he_inj, he_le, he_surj, he_zero, fun _ _ ↦ rfl, haM_sum, haM_grow,
    hqM_pos, hqM_int, hqM_grow, hM_diff, hM_ode, hM_ser_ode, hM_ser_indep⟩

end SiegelShidlovsky

end
