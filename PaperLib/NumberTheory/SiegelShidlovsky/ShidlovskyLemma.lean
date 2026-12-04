module

public import PaperLib.NumberTheory.SiegelShidlovsky.DiffChain
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Shidlovsky's Lemma and Full-Rank Row Extraction

This module proves Shidlovsky's algebraic multiplicity lemma (Shidlovsky 1959, 1962) and the
associated numerical rank-extraction theorem at any nonsingular point $\alpha \in \mathbb{C}$ with
$T(\alpha) \neq 0$, using the formal power-series and Laurent-series infrastructure from
`PaperLib.NumberTheory.SiegelShidlovsky.DiffChain`.

## Main declarations

* `SiegelShidlovsky.shidlovsky_lemma`: Shidlovsky's nonvanishing, degree, and origin-order bounds
  for $\Delta(z) = \det(P_{k,j}(z))_{0 \le k, j < m}$.
* `SiegelShidlovsky.rootMultiplicity_le_of_le_order`: upper bound on
  $\mathrm{ord}_{z=\alpha}(\Delta)$ from degree and origin-order bounds when $\alpha \neq 0$.
* `SiegelShidlovsky.exists_eval_det_ne_zero_of_rootMultiplicity_le`: extraction of $m$ row indices
  below $m + t$ with nonzero numerical determinant at any nonsingular point $\alpha$.
-/

@[expose] public section

open Finset Matrix Polynomial PowerSeries
open scoped LaurentSeries PowerSeries RatFunc

namespace SiegelShidlovsky

/-! ### Shidlovsky's Lemma -/

private lemma det_updateRow_eq_sum_mul_adjugate {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (a : Fin m) (v : Fin m → R) :
    (M.updateRow a v).det = ∑ j : Fin m, v j * M.adjugate j a := by
  have hdet_sum : ∀ (s : Finset (Fin m)) (u : Fin m → Fin m → R),
      (M.updateRow a (∑ j ∈ s, u j)).det = ∑ j ∈ s, (M.updateRow a (u j)).det := by
    intro s u
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : (0 : Fin m → R) = (0 : R) • (0 : Fin m → R) := by simp
      rw [Finset.sum_empty, Finset.sum_empty, h0, Matrix.det_updateRow_smul, zero_mul]
    | cons b s hb ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Matrix.det_updateRow_add, ih]
  have hv : v = ∑ j : Fin m, v j • (Pi.single j 1 : Fin m → R) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [hdet_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_updateRow_smul, Matrix.adjugate_apply]

private lemma le_order_finset_sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℂ) (k : ℕ∞)
    (hk : ∀ i ∈ s, k ≤ PowerSeries.order (g i)) :
    k ≤ PowerSeries.order (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hk a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hk i (Finset.mem_insert_of_mem hi)))
      (PowerSeries.min_order_le_order_add _ _)

/-- **Shidlovsky's Lemma** (Shidlovsky 1959, 1962): for a cleared homogeneous linear differential
system $T f' = B f$ with a nonsingular point $\alpha$ ($T(\alpha) \neq 0$) and
$\mathbb{C}[X]$-linearly independent power-series solutions $f_0, \dots, f_{m-1} \in
\mathbb{C}\llbracket X \rrbracket$, there exist constants $c_0, c_1, c_2 \in \mathbb{N}$ depending
only on $(T, B, \alpha, f)$ such that for every $n \ge c_0$, every $L$ with $m n \le L + n / 2$,
and every nonzero $P_0 \in \mathbb{C}[X]^m$ of degree at most $n$ whose linear form $\sum_j P_{0,j}
f_j$ has order at least $L$ at $0$, the $m \times m$ determinant
$\Delta = \det(P_{k,j})_{0 \le k, j < m}$ along `diffChain` is nonzero, has degree at most
$m n + c_1$, and has order at least $L - c_2$ at $0$. -/
theorem shidlovsky_lemma {m : ℕ} (hm : 1 ≤ m)
    (T : Polynomial ℂ) (B : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    {α : ℂ} (hTα : T.eval α ≠ 0)
    (f : Fin m → PowerSeries ℂ)
    (hode : ∀ i, (T : PowerSeries ℂ) * PowerSeries.derivative (f i) =
      ∑ j, (B i j : PowerSeries ℂ) * f j)
    (hindep : ∀ P : Fin m → Polynomial ℂ,
      (∑ j, (P j : PowerSeries ℂ) * f j) = 0 → P = 0) :
    ∃ c₀ c₁ c₂ : ℕ, ∀ (n L : ℕ) (P₀ : Fin m → Polynomial ℂ),
      c₀ ≤ n →
      m * n ≤ L + n / 2 →
      P₀ ≠ 0 →
      (∀ j, (P₀ j).natDegree ≤ n) →
      (L : ℕ∞) ≤ PowerSeries.order (∑ j, (P₀ j : PowerSeries ℂ) * f j) →
      let Δ : Polynomial ℂ := Matrix.det (fun k j : Fin m ↦ diffChain T B P₀ k j)
      Δ ≠ 0 ∧ Δ.natDegree ≤ m * n + c₁ ∧
        ((L - c₂ : ℕ) : ℕ∞) ≤ PowerSeries.order (Δ : PowerSeries ℂ) := by
  classical
  -- Step 1: Shifted system at `α` and formal fundamental solution matrix `Y`.
  let Tα : Polynomial ℂ := shiftPolyEquiv α T
  let Bα : Matrix (Fin m) (Fin m) (Polynomial ℂ) := B.map (shiftPolyEquiv α)
  have hTα0 : Tα.coeff 0 ≠ 0 := by
    rw [shiftPolyEquiv_coeff_zero]
    exact hTα
  obtain ⟨Y, hY0, hYode⟩ := exists_formal_fundSolMatrix Tα Bα hTα0
  have hY_det_ne : (Y.map (HahnSeries.ofPowerSeries ℤ ℂ)).det ≠ 0 := by
    intro h0
    have hdet0 : (Y.det : PowerSeries ℂ) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_zero, RingHom.map_det (HahnSeries.ofPowerSeries ℤ ℂ) Y]
      exact h0
    have hconst : PowerSeries.constantCoeff Y.det = 1 := by
      rw [RingHom.map_det PowerSeries.constantCoeff Y]
      have hmat : Y.map PowerSeries.constantCoeff = 1 := by
        ext i s
        exact hY0 i s
      change (Y.map PowerSeries.constantCoeff).det = 1
      rw [hmat, Matrix.det_one]
    rw [hdet0, map_zero] at hconst
    exact zero_ne_one hconst
  -- Step 2: Uniform ratio-degree bound `D_rat` across all `1 ≤ ρ < m`.
  have hD_ex : ∀ ρ : Fin m, ∃ D : ℕ, ∀ (g₁ g₂ : PowerSeries ℂ) (q : RatFunc ℂ),
      g₁ ∈ Submodule.span ℂ (Set.range (fun ab : (Fin (m - ρ.1) → Fin m) × (Fin (m - ρ.1) → Fin m) ↦
        ∏ t : Fin (m - ρ.1), Y (ab.1 t) (ab.2 t))) →
      g₂ ∈ Submodule.span ℂ (Set.range (fun ab : (Fin (m - ρ.1) → Fin m) × (Fin (m - ρ.1) → Fin m) ↦
        ∏ t : Fin (m - ρ.1), Y (ab.1 t) (ab.2 t))) →
      g₂ ≠ 0 →
      algebraMap (RatFunc ℂ) ℂ⸨X⸩ q * (g₂ : ℂ⸨X⸩) = (g₁ : ℂ⸨X⸩) →
      ∃ a b : Polynomial ℂ, b ≠ 0 ∧ a.natDegree ≤ D ∧ b.natDegree ≤ D ∧
        q = algebraMap (Polynomial ℂ) (RatFunc ℂ) a / algebraMap (Polynomial ℂ) (RatFunc ℂ) b := by
    intro ρ
    let ℋ := Submodule.span ℂ (Set.range
      (fun ab : (Fin (m - ρ.1) → Fin m) × (Fin (m - ρ.1) → Fin m) ↦
        ∏ t : Fin (m - ρ.1), Y (ab.1 t) (ab.2 t)))
    have hfin : FiniteDimensional ℂ ℋ := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact exists_ratio_degree_bound ℋ
  choose D_rat hD_rat using hD_ex
  let D_max : ℕ := m * (Finset.univ.sup D_rat)
  -- Step 3: Uniform origin-order bound `C_ord` for polynomial combinations of degree `≤ D_max`.
  let 𝒲 : Submodule ℂ (PowerSeries ℂ) :=
    Submodule.span ℂ (Set.range (fun p : Fin (D_max + 1) × Fin m ↦
      ((Polynomial.X ^ p.1.1 : Polynomial ℂ) : PowerSeries ℂ) * f p.2))
  have h𝒲_fin : FiniteDimensional ℂ 𝒲 := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨C_ord, hC_ord⟩ := exists_order_lt_of_finiteDimensional 𝒲
  have hmem_𝒲 : ∀ P : Fin m → Polynomial ℂ, (∀ j, (P j).natDegree ≤ D_max) →
      (∑ j : Fin m, (P j : PowerSeries ℂ) * f j) ∈ 𝒲 := by
    intro P hP
    refine 𝒲.sum_mem fun j _ ↦ ?_
    have hPeq : P j = ∑ d ∈ Finset.range (D_max + 1),
        Polynomial.C ((P j).coeff d) * Polynomial.X ^ d :=
      Polynomial.as_sum_range_C_mul_X_pow' (P j) (Nat.lt_succ_of_le (hP j))
    rw [hPeq, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
    refine 𝒲.sum_mem fun d hd ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      PowerSeries.C_eq_algebraMap, mul_assoc, ← Algebra.smul_def]
    exact 𝒲.smul_mem _ (Submodule.subset_span ⟨(⟨d, Finset.mem_range.mp hd⟩, j), rfl⟩)
  -- Step 4: Fixed system degree bound `d_sys` and origin order `o₀` of `f 0`.
  let d_sys : ℕ := max T.natDegree (Finset.univ.sup fun p : Fin m × Fin m ↦ (B p.1 p.2).natDegree)
  have hT_deg : T.natDegree ≤ d_sys := le_max_left _ _
  have hB_deg : ∀ i j, (B i j).natDegree ≤ d_sys := fun i j ↦
    (Finset.le_sup (f := fun p : Fin m × Fin m ↦ (B p.1 p.2).natDegree)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  let i₀ : Fin m := ⟨0, hm⟩
  have hf0_ne : f i₀ ≠ 0 := by
    intro h0
    have hP0 : (Pi.single i₀ (1 : Polynomial ℂ) : Fin m → Polynomial ℂ) = 0 := by
      refine hindep _ ?_
      rw [Finset.sum_eq_single i₀]
      · simp [h0]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    exact (one_ne_zero (α := Polynomial ℂ)) (by simpa using congr_fun hP0 i₀)
  have hf0_ord_ne : PowerSeries.order (f i₀) ≠ ⊤ :=
    mt PowerSeries.order_eq_top.mp hf0_ne
  let o₀ : ℕ := (PowerSeries.order (f i₀)).toNat
  have hf0_ord : PowerSeries.order (f i₀) = (o₀ : ℕ∞) :=
    (ENat.natCast_toNat hf0_ord_ne).symm
  let c₁ : ℕ := m * m * d_sys
  let c₂ : ℕ := m + o₀
  let c₀ : ℕ := 2 * (m + c₁ + C_ord) + 2
  refine ⟨c₀, c₁, c₂, fun n L P₀ hn hL_ineq hP₀ hP₀_deg hL_ord ↦ ?_⟩
  -- Degree bound for every `k < m` and `j : Fin m`.
  have hdeg_P : ∀ (k : ℕ) (j : Fin m), (diffChain T B P₀ k j).natDegree ≤ n + k * d_sys :=
    diffChain_natDegree_le hT_deg hB_deg hP₀_deg
  -- Order bound for every `r_k = ∑ j, P_{k, j} f_j`.
  have hord_r : ∀ k : ℕ, ((L - k : ℕ) : ℕ∞) ≤
      PowerSeries.order (∑ j, (diffChain T B P₀ k j : PowerSeries ℂ) * f j) :=
    le_order_diffChain_form T B f hode P₀ hL_ord
  -- Degree bound for any `r × r` minor of `(diffChain T B P₀ k j)_{k < r}`.
  have hdeg_minor : ∀ {r : ℕ} (hr : r ≤ m) (cols : Fin r → Fin m),
      (Matrix.det (fun a b : Fin r ↦ diffChain T B P₀ a.1 (cols b))).natDegree ≤ r * n + c₁ := by
    intro r hr cols
    let M : Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
      Matrix.of fun a b ↦ diffChain T B P₀ a.1 (cols b)
    change M.det.natDegree ≤ r * n + c₁
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
    calc (Equiv.Perm.sign σ • ∏ a : Fin r, M (σ a) a).natDegree
      _ ≤ (∏ a : Fin r, M (σ a) a).natDegree := by
          rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
          exact Polynomial.natDegree_C_mul_le _ _
      _ ≤ ∑ a : Fin r, (M (σ a) a).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ _
      _ ≤ ∑ a : Fin r, (n + (σ a).1 * d_sys) := Finset.sum_le_sum fun a _ ↦ hdeg_P _ _
      _ ≤ ∑ _ : Fin r, (n + m * d_sys) := Finset.sum_le_sum fun a _ ↦
          Nat.add_le_add_left (Nat.mul_le_mul_right d_sys (le_trans (σ a).2.le hr)) n
      _ = r * n + r * (m * d_sys) := by simp [mul_add]
      _ ≤ r * n + c₁ := by
          apply Nat.add_le_add_left
          have : r * (m * d_sys) ≤ m * (m * d_sys) := Nat.mul_le_mul_right _ hr
          simpa [c₁, mul_assoc] using this
  -- Step 5: Compute the `RatFunc ℂ`-rank `ρ` of `{diffChain T B P₀ k}` and prove `ρ = m`.
  have hrank_data := diffChain_first_rank_basis T B P₀ hP₀
  set v : ℕ → Fin m → RatFunc ℂ := fun k j ↦
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (diffChain T B P₀ k j)
  set V := Submodule.span (RatFunc ℂ) (Set.range v)
  set ρ := Module.finrank (RatFunc ℂ) V
  obtain ⟨hρ_pos, hρ_le, hli_ρ, hv_span⟩ := hrank_data
  have hρ_eq_m : ρ = m := by
    by_contra hρ_ne
    have hρ_lt : ρ < m := lt_of_le_of_ne hρ_le hρ_ne
    let P_mat : Matrix (Fin ρ) (Fin m) (Polynomial ℂ) := fun a j ↦ diffChain T B P₀ a.1 j
    let P_rat : Matrix (Fin ρ) (Fin m) (RatFunc ℂ) :=
      P_mat.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))
    have hP_rat_li : LinearIndependent (RatFunc ℂ) P_rat.row := hli_ρ
    obtain ⟨π, hδ_rat⟩ := exists_perm_det_ne_zero_of_linearIndependent_rows hρ_le P_rat hP_rat_li
    let P_left : Matrix (Fin ρ) (Fin ρ) (Polynomial ℂ) :=
      fun a b ↦ P_mat a (π (Fin.castLE hρ_le b))
    let δ : Polynomial ℂ := P_left.det
    have hδ_ne : δ ≠ 0 := by
      intro h0
      apply hδ_rat
      have hmap : (Matrix.of fun a b : Fin ρ ↦ P_rat a (π (Fin.castLE hρ_le b))) =
          (algebraMap (Polynomial ℂ) (RatFunc ℂ)).mapMatrix P_left := rfl
      rw [hmap, ← RingHom.map_det (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P_left,
        show P_left.det = δ from rfl, h0, map_zero]
    -- Define `δ_right (i, j) := (adjugate P_left * P_right) i j`.
    let castRight : Fin (m - ρ) → Fin m := fun j ↦ ⟨ρ + j.1, by omega⟩
    let P_right : Matrix (Fin ρ) (Fin (m - ρ)) (Polynomial ℂ) :=
      fun a j ↦ P_mat a (π (castRight j))
    let δ_mat : Matrix (Fin ρ) (Fin (m - ρ)) (Polynomial ℂ) := P_left.adjugate * P_right
    -- Shifted matrices over `ℂ⟦w⟧` and `ℂ⸨w⸩` at `z = α + w`.
    let shiftL : Polynomial ℂ →+* ℂ⸨X⸩ :=
      (HahnSeries.ofPowerSeries ℤ ℂ).comp
        ((Polynomial.coeToPowerSeries.ringHom).comp (shiftPolyEquiv α).toRingHom)
    have hshiftL_rat : ∀ p : Polynomial ℂ,
        shiftL p = algebraMap (RatFunc ℂ) ℂ⸨X⸩
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α p)) := fun p ↦ by
      rw [← IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) ℂ⸨X⸩,
        Polynomial.algebraMap_hahnSeries_apply]
      rfl
    have hshiftL_deriv : ∀ p : Polynomial ℂ,
        LaurentSeries.derivative ℂ (shiftL p) = shiftL p.derivative := fun p ↦ by
      change LaurentSeries.derivative ℂ ((shiftPolyEquiv α p : PowerSeries ℂ) : ℂ⸨X⸩) = _
      rw [laurent_derivative_coe_powerSeries, PowerSeries.derivative_coe,
        shiftPolyEquiv_derivative]
      rfl
    let YL : Matrix (Fin m) (Fin m) ℂ⸨X⸩ := Y.map (HahnSeries.ofPowerSeries ℤ ℂ)
    let P_L : Matrix (Fin ρ) (Fin m) ℂ⸨X⸩ := P_mat.map shiftL
    let H : Matrix (Fin ρ) (Fin m) ℂ⸨X⸩ := P_L * YL
    -- `T_α * H' = E * H` for a `ρ × ρ` matrix `E` over `ℂ⸨X⸩`.
    have hH_deriv : ∃ E : Matrix (Fin ρ) (Fin ρ) ℂ⸨X⸩,
        ∀ (a : Fin ρ) (s : Fin m),
          shiftL T * LaurentSeries.derivative ℂ (H a s) = ∑ b : Fin ρ, E a b * H b s := by
      -- Express `v ρ` as a `RatFunc ℂ`-linear combination of `v 0, ..., v (ρ - 1)`.
      obtain ⟨c_ρ_f, hc_ρ_f⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hv_span ρ)
      let c_ρ : Fin ρ → RatFunc ℂ := fun b ↦ c_ρ_f b
      have hc_ρ : ∑ b : Fin ρ, c_ρ b • v b.1 = v ρ := by
        simpa [c_ρ, Finsupp.sum_fintype] using hc_ρ_f
      let E : Matrix (Fin ρ) (Fin ρ) ℂ⸨X⸩ := fun a b ↦
        if ha : a.1 + 1 < ρ then
          if b.1 = a.1 + 1 then 1 else 0
        else
          algebraMap (RatFunc ℂ) ℂ⸨X⸩ (shiftRatEquiv α (c_ρ b))
      refine ⟨E, fun a s ↦ ?_⟩
      have hT_deriv : shiftL T * LaurentSeries.derivative ℂ (H a s) =
          ∑ j : Fin m, shiftL (diffChain T B P₀ (a.1 + 1) j) * YL j s := by
        simp only [H, Matrix.mul_apply, map_sum, Finset.mul_sum]
        calc ∑ i : Fin m, shiftL T * LaurentSeries.derivative ℂ (P_L a i * YL i s)
          _ = ∑ i : Fin m, (shiftL T * shiftL (diffChain T B P₀ a.1 i).derivative) * YL i s +
              ∑ i : Fin m, P_L a i * (shiftL T * LaurentSeries.derivative ℂ (YL i s)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [laurent_derivative_mul, show P_L a i = shiftL (diffChain T B P₀ a.1 i) from rfl,
                hshiftL_deriv]
              ring
          _ = ∑ i : Fin m, (shiftL T * shiftL (diffChain T B P₀ a.1 i).derivative) * YL i s +
              ∑ i : Fin m, P_L a i * ∑ j : Fin m, shiftL (B i j) * YL j s := by
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1
              have hYode' := congr_arg (HahnSeries.ofPowerSeries ℤ ℂ) (hYode i s)
              rw [map_mul, map_sum] at hYode'
              rw [show YL i s = ((Y i s : PowerSeries ℂ) : ℂ⸨X⸩) from rfl,
                laurent_derivative_coe_powerSeries]
              simpa [shiftL, Tα, Bα, YL] using hYode'
          _ = ∑ j : Fin m, shiftL (diffChain T B P₀ (a.1 + 1) j) * YL j s := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                (f := fun i j ↦ P_L a i * (shiftL (B i j) * YL j s)), ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [diffChain_succ, map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change shiftL (diffChain T B P₀ a.1 i) * (shiftL (B i j) * YL j s) = _
              ring
      rw [hT_deriv]
      by_cases ha : a.1 + 1 < ρ
      · have hE : ∀ b : Fin ρ, E a b * H b s =
            if b = ⟨a.1 + 1, ha⟩ then H b s else 0 := by
          intro b
          simp only [E, ha, ↓reduceDIte, Fin.ext_iff]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun b _ ↦ hE b, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, H, Matrix.mul_apply]
        rfl
      · have ha_eq : a.1 + 1 = ρ := by omega
        rw [ha_eq]
        have hvρ : ∀ j : Fin m, shiftL (diffChain T B P₀ ρ j) =
            ∑ b : Fin ρ, algebraMap (RatFunc ℂ) ℂ⸨X⸩ (shiftRatEquiv α (c_ρ b)) *
              shiftL (diffChain T B P₀ b.1 j) := by
          intro j
          have hj := congr_fun hc_ρ j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at hj
          have hsh := congr_arg
            (fun x : RatFunc ℂ ↦ algebraMap (RatFunc ℂ) ℂ⸨X⸩ (shiftRatEquiv α x)) hj.symm
          simp only [map_sum, map_mul, shiftRatEquiv_algebraMap] at hsh
          simpa [hshiftL_rat] using hsh
        simp only [E, ha, ↓reduceDIte, H, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hvρ j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        change _ = algebraMap (RatFunc ℂ) ℂ⸨X⸩ (shiftRatEquiv α (c_ρ b)) *
          (shiftL (diffChain T B P₀ b.1 j) * YL j s)
        ring
    -- `ker(H)` is closed under componentwise differentiation.
    let W_ker : Submodule ℂ⸨X⸩ (Fin m → ℂ⸨X⸩) := LinearMap.ker H.mulVecLin
    have hW_closed : ∀ u ∈ W_ker, (fun j ↦ LaurentSeries.derivative ℂ (u j)) ∈ W_ker := by
      intro u hu
      obtain ⟨E, hE⟩ := hH_deriv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
      funext a
      have hT_ne : shiftL T ≠ 0 := by
        intro h0
        have hT0 : shiftPolyEquiv α T = 0 := by
          have h0' : HahnSeries.ofPowerSeries ℤ ℂ (shiftPolyEquiv α T : PowerSeries ℂ) =
              HahnSeries.ofPowerSeries ℤ ℂ 0 := by
            rw [map_zero]
            exact h0
          have hps : ((shiftPolyEquiv α T : Polynomial ℂ) : PowerSeries ℂ) = 0 :=
            HahnSeries.ofPowerSeries_injective (Γ := ℤ) h0'
          ext k
          simpa [Polynomial.coeff_coe] using congr_arg (PowerSeries.coeff k) hps
        exact hTα0 (by simp [Tα, hT0])
      apply mul_left_cancel₀ hT_ne
      rw [Pi.zero_apply, mul_zero]
      have hd0 : LaurentSeries.derivative ℂ ((H *ᵥ u) a) = 0 := by
        rw [congr_fun hu a, Pi.zero_apply, map_zero]
      have hd_expand : shiftL T * LaurentSeries.derivative ℂ ((H *ᵥ u) a) =
          (∑ b : Fin ρ, E a b * (H *ᵥ u) b) +
          shiftL T * (H *ᵥ fun j ↦ LaurentSeries.derivative ℂ (u j)) a := by
        simp only [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
        calc ∑ s : Fin m, shiftL T * LaurentSeries.derivative ℂ (H a s * u s)
          _ = ∑ s : Fin m, (shiftL T * LaurentSeries.derivative ℂ (H a s)) * u s +
              ∑ s : Fin m, shiftL T * (H a s * LaurentSeries.derivative ℂ (u s)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [laurent_derivative_mul]
              ring
          _ = (∑ b : Fin ρ, ∑ s : Fin m, E a b * (H b s * u s)) +
              ∑ s : Fin m, shiftL T * (H a s * LaurentSeries.derivative ℂ (u s)) := by
              congr 1
              simp_rw [hE, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hd0, mul_zero] at hd_expand
      have hE0 : ∑ b : Fin ρ, E a b * (H *ᵥ u) b = 0 := by
        simp [hu]
      rw [hE0, zero_add] at hd_expand
      exact hd_expand.symm
    -- Compute `dim(W_ker) = m - ρ` since `H = P_L * YL` has rank `ρ`.
    have hH_rank : H.rank = ρ := by
      have hPL_rank : P_L.rank = ρ := by
        have hle : P_L.rank ≤ ρ := by
          have := Matrix.rank_le_card_height P_L
          simpa using this
        have hge : ρ ≤ P_L.rank := by
          have hsub_det :
              (Matrix.of fun a b : Fin ρ ↦ P_L a (π (Fin.castLE hρ_le b))).det ≠ 0 := by
            have h1 : (Matrix.of fun a b : Fin ρ ↦ P_L a (π (Fin.castLE hρ_le b))) =
                shiftL.mapMatrix P_left := rfl
            rw [h1, ← RingHom.map_det shiftL P_left, hshiftL_rat]
            intro h0
            have h2 : shiftPolyEquiv α δ = 0 :=
              (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))
                ((RingHom.injective (algebraMap (RatFunc ℂ) ℂ⸨X⸩)) (by simpa using h0))
            exact hδ_ne ((shiftPolyEquiv α).injective (by simpa using h2))
          have hrows : LinearIndependent ℂ⸨X⸩ P_L.row := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hsub_li := Matrix.linearIndependent_rows_of_det_ne_zero hsub_det
            refine Fintype.linearIndependent_iff.mp hsub_li g ?_
            funext b
            simpa [Matrix.row] using congr_fun hg (π (Fin.castLE hρ_le b))
          rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
          have hcols : Set.range (fun a : Fin ρ ↦ P_Lᵀ.col a) = Set.range P_L.row := rfl
          rw [hcols, finrank_span_eq_card hrows, Fintype.card_fin]
        omega
      have hYL_unit : IsUnit YL :=
        (Matrix.isUnit_iff_isUnit_det YL).mpr (isUnit_iff_ne_zero.mpr hY_det_ne)
      obtain ⟨uY, huY⟩ := hYL_unit
      have hmul_eq : H.mulVecLin = P_L.mulVecLin.comp YL.mulVecLin := by
        ext v a; simp [H]
      have hsurj : Function.Surjective YL.mulVecLin := by
        intro v
        refine ⟨(uY⁻¹ : Matrix (Fin m) (Fin m) ℂ⸨X⸩) *ᵥ v, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← huY]
        simp
      have hrange : LinearMap.range H.mulVecLin = LinearMap.range P_L.mulVecLin := by
        rw [hmul_eq, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
      change Module.finrank ℂ⸨X⸩ (LinearMap.range H.mulVecLin) = ρ
      rw [hrange]
      exact hPL_rank
    have hW_dim : Module.finrank ℂ⸨X⸩ W_ker = m - ρ := by
      have hnull := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
      rw [Module.finrank_fin_fun] at hnull
      change H.rank + Module.finrank ℂ⸨X⸩ W_ker = m at hnull
      omega
    -- Obtain a constant basis `c : Fin (m - ρ) → Fin m → ℂ` of `W_ker`.
    obtain ⟨c_raw, hc_li_raw, hc_mem_raw⟩ := exists_const_basis_of_deriv_closed W_ker hW_closed
    let eDim : Fin (m - ρ) ≃ Fin (Module.finrank ℂ⸨X⸩ W_ker) := finCongr hW_dim.symm
    let Cmat : Matrix (Fin m) (Fin (m - ρ)) ℂ := fun j b ↦ c_raw (eDim b) j
    have hC_li : LinearIndependent ℂ Cmat.col := by
      have h1 : Cmat.col = fun b ↦ c_raw (eDim b) := rfl
      rw [h1]
      exact hc_li_raw.comp eDim eDim.injective
    -- Form `Y_sub = Y * Cmat` over `PowerSeries ℂ`.
    let Cps : Matrix (Fin m) (Fin (m - ρ)) (PowerSeries ℂ) := Cmat.map PowerSeries.C
    let Y_sub : Matrix (Fin m) (Fin (m - ρ)) (PowerSeries ℂ) := Y * Cps
    let Y_sub_L : Matrix (Fin m) (Fin (m - ρ)) ℂ⸨X⸩ := Y_sub.map (HahnSeries.ofPowerSeries ℤ ℂ)
    have hP_Ysub : P_L * Y_sub_L = 0 := by
      have hYsub_eq : Y_sub_L = YL * Cmat.map HahnSeries.C := by
        funext i b
        simp [Y_sub_L, Y_sub, YL, Cps, Matrix.mul_apply]
      rw [hYsub_eq, ← Matrix.mul_assoc]
      funext a b
      have hmem := hc_mem_raw (eDim b)
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
      have ha := congr_fun hmem a
      simp only [H, Matrix.mulVec, dotProduct, Pi.zero_apply] at ha
      rw [Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.zero_apply]
      exact ha
    -- Split rows of `Y_sub` along `π` into top `ρ` rows `Y₁` and bottom `m - ρ` rows `Y₂`.
    let Y₁ : Matrix (Fin ρ) (Fin (m - ρ)) (PowerSeries ℂ) :=
      fun a b ↦ Y_sub (π (Fin.castLE hρ_le a)) b
    let Y₂ : Matrix (Fin (m - ρ)) (Fin (m - ρ)) (PowerSeries ℂ) :=
      fun a b ↦ Y_sub (π (castRight a)) b
    let Y₁L : Matrix (Fin ρ) (Fin (m - ρ)) ℂ⸨X⸩ := Y₁.map (HahnSeries.ofPowerSeries ℤ ℂ)
    let Y₂L : Matrix (Fin (m - ρ)) (Fin (m - ρ)) ℂ⸨X⸩ := Y₂.map (HahnSeries.ofPowerSeries ℤ ℂ)
    let P_left_L : Matrix (Fin ρ) (Fin ρ) ℂ⸨X⸩ := P_left.map shiftL
    let P_right_L : Matrix (Fin ρ) (Fin (m - ρ)) ℂ⸨X⸩ := P_right.map shiftL
    have hsplit_eq : P_left_L * Y₁L + P_right_L * Y₂L = 0 := by
      funext a b
      have h0 := congr_fun (congr_fun hP_Ysub a) b
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h0
      rw [← Equiv.sum_comp π (fun j ↦ P_L a j * Y_sub_L j b)] at h0
      let eFin : Fin ρ ⊕ Fin (m - ρ) ≃ Fin m :=
        (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hρ_le))
      rw [← Equiv.sum_comp eFin] at h0
      rw [Fintype.sum_sum_type] at h0
      have hL1 : ∀ k : Fin ρ, eFin (Sum.inl k) = Fin.castLE hρ_le k := fun k ↦ by
        ext; simp [eFin]
      have hR1 : ∀ k : Fin (m - ρ), eFin (Sum.inr k) = castRight k := fun k ↦ by
        ext; simp [eFin, castRight]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, P_left_L, P_right_L,
        Y₁L, Y₂L, Matrix.map_apply]
      simp only [P_left, P_right, Y₁, Y₂]
      simp only [P_L, Y_sub_L, Matrix.map_apply, hL1, hR1] at h0
      exact h0
    -- Multiply on the left by `P_left_L.adjugate`: `δ • Y₁L + δ_mat_L * Y₂L = 0`.
    let δ_mat_L : Matrix (Fin ρ) (Fin (m - ρ)) ℂ⸨X⸩ := δ_mat.map shiftL
    have hδ_Y : shiftL δ • Y₁L + δ_mat_L * Y₂L = 0 := by
      have h1 := congr_arg (fun M ↦ P_left_L.adjugate * M) hsplit_eq
      rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h1
      have hdet_eq : P_left_L.det = shiftL δ := (RingHom.map_det shiftL P_left).symm
      have hmat_eq : P_left_L.adjugate * P_right_L = δ_mat_L := by
        have hadj : P_left_L.adjugate = P_left.adjugate.map shiftL :=
          (RingHom.map_adjugate shiftL P_left).symm
        rw [hadj, ← Matrix.map_mul]
      rw [hdet_eq, hmat_eq] at h1
      exact h1
    -- Show `Y₂.det ≠ 0` in `PowerSeries ℂ`.
    have hY₂_det_ne : Y₂.det ≠ 0 := by
      intro h0
      have hY₂L_det : Y₂L.det = 0 := by
        change ((HahnSeries.ofPowerSeries ℤ ℂ).mapMatrix Y₂).det = 0
        rw [← RingHom.map_det (HahnSeries.ofPowerSeries ℤ ℂ) Y₂, h0, map_zero]
      -- Find a nonzero vector `u ∈ ℂ⸨X⸩^(m - ρ)` with `Y₂L *ᵥ u = 0`.
      have hnot_li : ¬ LinearIndependent ℂ⸨X⸩ Y₂Lᵀ.row := fun hli ↦
        (det_ne_zero_of_linearIndependent_rows hli) (by rw [Matrix.det_transpose]; exact hY₂L_det)
      rw [Fintype.linearIndependent_iff] at hnot_li
      push Not at hnot_li
      obtain ⟨u, hu_sum, b₀, hub₀⟩ := hnot_li
      have hY₂u : Y₂L *ᵥ u = 0 := by
        funext a
        simpa [Matrix.mulVec, dotProduct, mul_comm, Matrix.row] using congr_fun hu_sum a
      have hY₁u : Y₁L *ᵥ u = 0 := by
        have h1 := congr_arg (fun M ↦ M *ᵥ u) hδ_Y
        rw [Matrix.add_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, hY₂u, Matrix.mulVec_zero, add_zero] at h1
        have hδL_ne : shiftL δ ≠ 0 := by
          rw [hshiftL_rat]
          intro hzero
          have h2 : shiftPolyEquiv α δ = 0 :=
            (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))
              ((RingHom.injective (algebraMap (RatFunc ℂ) ℂ⸨X⸩)) (by simpa using hzero))
          exact hδ_ne ((shiftPolyEquiv α).injective (by simpa using h2))
        exact (smul_eq_zero.mp h1).resolve_left hδL_ne
      have hYsub_u : Y_sub_L *ᵥ u = 0 := by
        funext j
        let j' := π.symm j
        have hj : π j' = j := π.apply_symm_apply j
        rw [← hj]
        by_cases hlt : j'.1 < ρ
        · have h1 := congr_fun hY₁u ⟨j'.1, hlt⟩
          have hcast : Fin.castLE hρ_le ⟨j'.1, hlt⟩ = j' := by ext; rfl
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Y₁L, Y_sub_L,
            Matrix.map_apply] at h1 ⊢
          simpa only [Y₁, hcast] using h1
        · have h2 := congr_fun hY₂u ⟨j'.1 - ρ, by omega⟩
          have hcast : castRight ⟨j'.1 - ρ, by omega⟩ = j' := by ext; simp [castRight]; omega
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Y₂L, Y_sub_L,
            Matrix.map_apply] at h2 ⊢
          simpa only [Y₂, hcast] using h2
      have hCu : (Cmat.map HahnSeries.C) *ᵥ u = 0 := by
        have hYsub_eq : Y_sub_L = YL * Cmat.map HahnSeries.C := by
          funext i b
          simp [Y_sub_L, Y_sub, YL, Cps, Matrix.mul_apply]
        rw [hYsub_eq, ← Matrix.mulVec_mulVec] at hYsub_u
        have hYL_unit : IsUnit YL :=
          (Matrix.isUnit_iff_isUnit_det YL).mpr (isUnit_iff_ne_zero.mpr hY_det_ne)
        obtain ⟨uY, huY⟩ := hYL_unit
        have hmul := congr_arg (fun x ↦ (uY⁻¹ : Matrix (Fin m) (Fin m) ℂ⸨X⸩) *ᵥ x) hYsub_u
        rw [Matrix.mulVec_mulVec, ← huY] at hmul
        simpa using hmul
      -- `Cmat` has linearly independent columns over `ℂ`, hence over `ℂ⸨X⸩` as well.
      obtain ⟨colC, hdetC⟩ := exists_pivot_cols_of_linearIndependent_rows Cmatᵀ hC_li
      let Csq : Matrix (Fin (m - ρ)) (Fin (m - ρ)) ℂ := fun a b ↦ Cmat (colC a) b
      have hCsq_det : Csq.det ≠ 0 := by
        rw [← Matrix.det_transpose]
        exact hdetC
      have hCsq_u : (Csq.map HahnSeries.C) *ᵥ u = 0 := by
        funext a
        have h1 := congr_fun hCu (colC a)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply, Csq] at h1 ⊢
        exact h1
      have hCsqL_det : (Csq.map (HahnSeries.C : ℂ →+* ℂ⸨X⸩)).det ≠ 0 := by
        change ((HahnSeries.C : ℂ →+* ℂ⸨X⸩).mapMatrix Csq).det ≠ 0
        rw [← RingHom.map_det (HahnSeries.C : ℂ →+* ℂ⸨X⸩) Csq]
        intro hzero
        have hcoeff := congr_arg (fun f : ℂ⸨X⸩ ↦ f.coeff 0) hzero
        exact hCsq_det (by simpa [HahnSeries.C_apply] using hcoeff)
      have hu0 : u = 0 := by
        have hunit := (Matrix.isUnit_iff_isUnit_det (Csq.map (HahnSeries.C : ℂ →+* ℂ⸨X⸩))).mpr
          (isUnit_iff_ne_zero.mpr hCsqL_det)
        obtain ⟨uC, huC⟩ := hunit
        have hmul := congr_arg
          (fun x ↦ (uC⁻¹ : Matrix (Fin (m - ρ)) (Fin (m - ρ)) ℂ⸨X⸩) *ᵥ x) hCsq_u
        rw [Matrix.mulVec_mulVec, ← huC] at hmul
        simpa using hmul
      exact hub₀ (congr_fun hu0 b₀)
    -- Multiply `hδ_Y` on the right by `Y₂L.adjugate`: every `δ_mat_{0, j} / δ` is a ratio in `ℋ_ρ`.
    let ℋρ : Submodule ℂ (PowerSeries ℂ) :=
      Submodule.span ℂ (Set.range (fun ab : (Fin (m - ρ) → Fin m) × (Fin (m - ρ) → Fin m) ↦
        ∏ t : Fin (m - ρ), Y (ab.1 t) (ab.2 t)))
    have hminor_mem_ℋ : ∀ (rows : Fin (m - ρ) → Fin m),
        (Matrix.det (fun a b : Fin (m - ρ) ↦ Y_sub (rows a) b)) ∈ ℋρ := by
      intro rows
      let M : Matrix (Fin (m - ρ)) (Fin (m - ρ)) (PowerSeries ℂ) :=
        Matrix.of fun a b ↦ Y_sub (rows a) b
      change M.det ∈ ℋρ
      rw [Matrix.det_apply]
      refine ℋρ.sum_mem fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      have hprod : ∏ b : Fin (m - ρ), M (σ b) b =
          ∑ s : Fin (m - ρ) → Fin m,
            (∏ b : Fin (m - ρ), Cmat (s b) b) • ∏ b : Fin (m - ρ), Y (rows (σ b)) (s b) := by
        simp only [M, Matrix.of_apply, Y_sub, Matrix.mul_apply, Cps, Matrix.map_apply]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.prod_mul_distrib, ← map_prod PowerSeries.C, PowerSeries.C_eq_algebraMap,
          Algebra.smul_def, mul_comm]
      rw [hprod]
      have hcast : ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℂ) =
          algebraMap ℂ (PowerSeries ℂ) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
        simp
      rw [hcast, ← Algebra.smul_def]
      refine ℋρ.smul_mem _ (ℋρ.sum_mem fun s _ ↦ ℋρ.smul_mem _ ?_)
      exact Submodule.subset_span ⟨(fun b ↦ rows (σ b), s), rfl⟩
    have hY₂_mem : Y₂.det ∈ ℋρ := hminor_mem_ℋ (fun a ↦ π (castRight a))
    let iρ0 : Fin ρ := ⟨0, hρ_pos⟩
    have hnum_mem : ∀ j : Fin (m - ρ), (-(Y₁ * Y₂.adjugate) iρ0 j) ∈ ℋρ := by
      intro j
      refine ℋρ.neg_mem ?_
      -- `(Y₁ * Y₂.adjugate) iρ0 j = det (Y₂.updateRow j (Y₁ iρ0))`!
      have hdet_upd : (Y₁ * Y₂.adjugate) iρ0 j = (Y₂.updateRow j (Y₁ iρ0)).det := by
        rw [Matrix.mul_apply, det_updateRow_eq_sum_mul_adjugate]
      rw [hdet_upd]
      let rows' : Fin (m - ρ) → Fin m :=
        Function.update (fun a ↦ π (castRight a)) j (π (Fin.castLE hρ_le iρ0))
      have hmat_eq : Y₂.updateRow j (Y₁ iρ0) = fun a b ↦ Y_sub (rows' a) b := by
        funext a b
        by_cases ha : a = j
        · subst ha
          rw [Matrix.updateRow_self]
          simp only [Y₁, rows', Function.update_self]
        · rw [Matrix.updateRow_ne ha]
          simp only [Y₂, rows', Function.update_of_ne ha]
      rw [hmat_eq]
      exact hminor_mem_ℋ rows'
    -- Apply `hD_rat` to each `j : Fin (m - ρ)`.
    have hrat_bound : ∀ j : Fin (m - ρ), ∃ a b : Polynomial ℂ, b ≠ 0 ∧
        a.natDegree ≤ D_rat ⟨ρ, hρ_lt⟩ ∧ b.natDegree ≤ D_rat ⟨ρ, hρ_lt⟩ ∧
        b * δ_mat iρ0 j = a * δ := by
      intro j
      let q_rat : RatFunc ℂ :=
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α (δ_mat iρ0 j)) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α δ)
      have hq_eq : algebraMap (RatFunc ℂ) ℂ⸨X⸩ q_rat * ((Y₂.det : PowerSeries ℂ) : ℂ⸨X⸩) =
          ((-(Y₁ * Y₂.adjugate) iρ0 j : PowerSeries ℂ) : ℂ⸨X⸩) := by
        have hmul_adj := congr_arg (fun M ↦ M * Y₂L.adjugate) hδ_Y
        rw [Matrix.add_mul, Matrix.zero_mul, Matrix.smul_mul, Matrix.mul_assoc,
          Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hmul_adj
        have hentry := congr_fun (congr_fun hmul_adj iρ0) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hentry
        have h1 : δ_mat_L iρ0 j * Y₂L.det = shiftL δ * (-(Y₁L * Y₂L.adjugate) iρ0 j) := by
          have := eq_neg_of_add_eq_zero_right hentry
          calc δ_mat_L iρ0 j * Y₂L.det = Y₂L.det * δ_mat_L iρ0 j := mul_comm _ _
            _ = -(shiftL δ * (Y₁L * Y₂L.adjugate) iρ0 j) := this
            _ = shiftL δ * (-(Y₁L * Y₂L.adjugate) iρ0 j) := by ring
        have hδL_ne : shiftL δ ≠ 0 := by
          rw [hshiftL_rat]
          intro hzero
          have h2 : shiftPolyEquiv α δ = 0 :=
            (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))
              ((RingHom.injective (algebraMap (RatFunc ℂ) ℂ⸨X⸩)) (by simpa using hzero))
          exact hδ_ne ((shiftPolyEquiv α).injective (by simpa using h2))
        have hY₂det_coe : ((Y₂.det : PowerSeries ℂ) : ℂ⸨X⸩) = Y₂L.det :=
          RingHom.map_det (HahnSeries.ofPowerSeries ℤ ℂ) Y₂
        have hnum_coe : ((-(Y₁ * Y₂.adjugate) iρ0 j : PowerSeries ℂ) : ℂ⸨X⸩) =
            -(Y₁L * Y₂L.adjugate) iρ0 j := by
          have hadj : Y₂L.adjugate = Y₂.adjugate.map (HahnSeries.ofPowerSeries ℤ ℂ) :=
            (RingHom.map_adjugate (HahnSeries.ofPowerSeries ℤ ℂ) Y₂).symm
          rw [hadj, ← Matrix.map_mul, map_neg]
          rfl
        rw [hY₂det_coe, hnum_coe]
        have hq_map : algebraMap (RatFunc ℂ) ℂ⸨X⸩ q_rat = δ_mat_L iρ0 j / shiftL δ := by
          simp only [q_rat, map_div₀, ← hshiftL_rat, δ_mat_L, Matrix.map_apply]
        rw [hq_map, div_mul_eq_mul_div, div_eq_iff hδL_ne]
        rw [h1, mul_comm]
      obtain ⟨a', b', hb'_ne, ha'_deg, hb'_deg, hq_ab⟩ :=
        hD_rat ⟨ρ, hρ_lt⟩ _ _ q_rat (hnum_mem j) hY₂_mem hY₂_det_ne hq_eq
      let a : Polynomial ℂ := (shiftPolyEquiv α).symm a'
      let b : Polynomial ℂ := (shiftPolyEquiv α).symm b'
      have hb_ne : b ≠ 0 :=
        fun h0 ↦ hb'_ne ((shiftPolyEquiv α).symm.injective (by simpa [b] using h0))
      have ha_deg : a.natDegree ≤ D_rat ⟨ρ, hρ_lt⟩ := by
        simpa [a, ← shiftPolyEquiv_natDegree α a] using ha'_deg
      have hb_deg : b.natDegree ≤ D_rat ⟨ρ, hρ_lt⟩ := by
        simpa [b, ← shiftPolyEquiv_natDegree α b] using hb'_deg
      refine ⟨a, b, hb_ne, ha_deg, hb_deg, ?_⟩
      have hinj_rat : Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
        IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      have hδ'_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α δ) ≠ 0 :=
        (map_ne_zero_iff _ hinj_rat).mpr
          (fun h0 ↦ hδ_ne ((shiftPolyEquiv α).injective (by simpa using h0)))
      have hb'_rat_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) b' ≠ 0 :=
        (map_ne_zero_iff _ hinj_rat).mpr hb'_ne
      have hcross : b' * shiftPolyEquiv α (δ_mat iρ0 j) = a' * shiftPolyEquiv α δ := by
        apply hinj_rat
        rw [map_mul, map_mul]
        have hmul := (div_eq_div_iff hδ'_ne hb'_rat_ne).mp hq_ab
        calc algebraMap (Polynomial ℂ) (RatFunc ℂ) b' *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α (δ_mat iρ0 j))
          _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α (δ_mat iρ0 j)) *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) b' := mul_comm _ _
          _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) a' *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftPolyEquiv α δ) := hmul
      apply (shiftPolyEquiv α).injective
      simp only [map_mul, a, b, RingEquiv.apply_symm_apply]
      exact hcross
    choose a_j b_j hb_ne ha_deg hb_deg hcross using hrat_bound
    -- Clear denominators `B_prod = ∏ j, b_j` and assemble `B_prod * w₀ = δ * F_comb`.
    let B_prod : Polynomial ℂ := ∏ j : Fin (m - ρ), b_j j
    have hB_prod_ne : B_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb_ne j
    let A_j : Fin (m - ρ) → Polynomial ℂ := fun j ↦
      a_j j * ∏ k ∈ Finset.univ.erase j, b_j k
    have hB_prod_deg : B_prod.natDegree ≤ D_max := by
      calc B_prod.natDegree
        _ ≤ ∑ j : Fin (m - ρ), (b_j j).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _ : Fin (m - ρ), Finset.univ.sup D_rat := Finset.sum_le_sum fun j _ ↦
            (hb_deg j).trans (Finset.le_sup (f := D_rat) (Finset.mem_univ (⟨ρ, hρ_lt⟩ : Fin m)))
        _ = (m - ρ) * Finset.univ.sup D_rat := by simp
        _ ≤ D_max := Nat.mul_le_mul_right _ (Nat.sub_le m ρ)
    have hA_j_deg : ∀ j : Fin (m - ρ), (A_j j).natDegree ≤ D_max := by
      intro j
      calc (A_j j).natDegree
        _ ≤ (a_j j).natDegree + (∏ k ∈ Finset.univ.erase j, b_j k).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ D_rat ⟨ρ, hρ_lt⟩ + ∑ k ∈ Finset.univ.erase j, (b_j k).natDegree :=
            Nat.add_le_add (ha_deg j) (Polynomial.natDegree_prod_le _ _)
        _ ≤ Finset.univ.sup D_rat + ∑ _ ∈ Finset.univ.erase j, Finset.univ.sup D_rat :=
            Nat.add_le_add (Finset.le_sup (f := D_rat) (Finset.mem_univ (⟨ρ, hρ_lt⟩ : Fin m)))
              (Finset.sum_le_sum fun k _ ↦
                (hb_deg k).trans
                  (Finset.le_sup (f := D_rat) (Finset.mem_univ (⟨ρ, hρ_lt⟩ : Fin m))))
        _ = (m - ρ) * Finset.univ.sup D_rat := by
            have hcard : (Finset.univ.erase j).card = m - ρ - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
            simp only [Finset.sum_const, hcard, smul_eq_mul]
            have hpos : 1 ≤ m - ρ := by omega
            calc Finset.univ.sup D_rat + (m - ρ - 1) * Finset.univ.sup D_rat
              _ = (1 + (m - ρ - 1)) * Finset.univ.sup D_rat := by ring
              _ = (m - ρ) * Finset.univ.sup D_rat := by rw [Nat.add_sub_of_le hpos]
        _ ≤ D_max := Nat.mul_le_mul_right _ (Nat.sub_le m ρ)
    have hBA_cross : ∀ j : Fin (m - ρ), B_prod * δ_mat iρ0 j = δ * A_j j := by
      intro j
      have hsplit : B_prod = (∏ k ∈ Finset.univ.erase j, b_j k) * b_j j := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase Finset.univ b_j (Finset.mem_univ j)).symm
      calc B_prod * δ_mat iρ0 j
        _ = (∏ k ∈ Finset.univ.erase j, b_j k) * (b_j j * δ_mat iρ0 j) := by rw [hsplit]; ring
        _ = (∏ k ∈ Finset.univ.erase j, b_j k) * (a_j j * δ) := by rw [hcross j]
        _ = δ * A_j j := by simp [A_j]; ring
    -- Build the polynomial vector `F_poly : Fin m → Polynomial ℂ` for `F_comb`.
    let F_poly : Fin m → Polynomial ℂ := fun l ↦
      if h0 : l = π (Fin.castLE hρ_le iρ0) then B_prod
      else if hge : ρ ≤ (π.symm l).1 then A_j ⟨(π.symm l).1 - ρ, by omega⟩
      else 0
    have hF_poly_deg : ∀ l, (F_poly l).natDegree ≤ D_max := by
      intro l
      dsimp only [F_poly]
      split_ifs with h0 hge
      · exact hB_prod_deg
      · exact hA_j_deg _
      · simp
    let F_comb : PowerSeries ℂ := ∑ l : Fin m, (F_poly l : PowerSeries ℂ) * f l
    have hF_comb_ne : F_comb ≠ 0 := by
      intro h0
      have hFp0 := hindep F_poly h0
      have hval := congr_fun hFp0 (π (Fin.castLE hρ_le iρ0))
      simp only [F_poly, ↓reduceDIte, Pi.zero_apply] at hval
      exact hB_prod_ne hval
    have hF_ord_lt : PowerSeries.order F_comb < C_ord :=
      hC_ord F_comb (hmem_𝒲 F_poly hF_poly_deg) hF_comb_ne
    -- Compute `w₀ = ∑ k : Fin ρ, (P_left.adjugate iρ0 k) * r_k` and verify
    -- `B_prod * w₀ = δ * F_comb`.
    let w₀ : PowerSeries ℂ :=
      ∑ k : Fin ρ, (P_left.adjugate iρ0 k : PowerSeries ℂ) *
        (∑ l : Fin m, (P_mat k l : PowerSeries ℂ) * f l)
    have hw₀_eq : w₀ = (δ : PowerSeries ℂ) * f (π (Fin.castLE hρ_le iρ0)) +
        ∑ j : Fin (m - ρ), (δ_mat iρ0 j : PowerSeries ℂ) * f (π (castRight j)) := by
      simp only [w₀, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hreidx : ∑ l : Fin m, ∑ k : Fin ρ,
          (P_left.adjugate iρ0 k : PowerSeries ℂ) * ((P_mat k l : PowerSeries ℂ) * f l) =
          ∑ l : Fin m, ((∑ k : Fin ρ, P_left.adjugate iρ0 k * P_mat k l : Polynomial ℂ) :
            PowerSeries ℂ) * f l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, mul_assoc]
      rw [hreidx, ← Equiv.sum_comp π]
      let eFin : Fin ρ ⊕ Fin (m - ρ) ≃ Fin m :=
        (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hρ_le))
      rw [← Equiv.sum_comp eFin, Fintype.sum_sum_type]
      congr 1
      have hleft : ∀ b : Fin ρ,
          (∑ k : Fin ρ, P_left.adjugate iρ0 k * P_mat k (π (eFin (Sum.inl b)))) =
          if iρ0 = b then δ else 0 := by
        intro b
        have he : eFin (Sum.inl b) = Fin.castLE hρ_le b := by ext; simp [eFin]
        rw [he]
        have h := congr_fun (congr_fun (Matrix.adjugate_mul P_left) iρ0) b
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
        simpa [P_left, δ] using h
      simp only [hleft]
      have he0 : eFin (Sum.inl iρ0) = Fin.castLE hρ_le iρ0 := by ext; simp [eFin]
      rw [Finset.sum_eq_single iρ0]
      · simp [he0]
      · intro b _ hbi
        simp [Ne.symm hbi]
      · intro h; exact absurd (Finset.mem_univ iρ0) h
    have hBw_eq : (B_prod : PowerSeries ℂ) * w₀ = (δ : PowerSeries ℂ) * F_comb := by
      have hF_expand : F_comb = (B_prod : PowerSeries ℂ) * f (π (Fin.castLE hρ_le iρ0)) +
          ∑ j : Fin (m - ρ), (A_j j : PowerSeries ℂ) * f (π (castRight j)) := by
        simp only [F_comb]
        rw [← Equiv.sum_comp π]
        let eFin : Fin ρ ⊕ Fin (m - ρ) ≃ Fin m :=
          (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hρ_le))
        rw [← Equiv.sum_comp eFin, Fintype.sum_sum_type]
        congr 1
        · rw [Finset.sum_eq_single iρ0]
          · have he0 : eFin (Sum.inl iρ0) = Fin.castLE hρ_le iρ0 := by ext; simp [eFin]
            simp [F_poly, he0]
          · intro b _ hbi
            have heb : eFin (Sum.inl b) = Fin.castLE hρ_le b := by ext; simp [eFin]
            have hne : π (Fin.castLE hρ_le b) ≠ π (Fin.castLE hρ_le iρ0) := fun h ↦
              hbi (Fin.ext (by simpa using congr_arg Fin.val (π.injective h)))
            simp [F_poly, heb, hne, b.2]
          · intro h; exact absurd (Finset.mem_univ iρ0) h
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hej : eFin (Sum.inr j) = castRight j := by ext; simp [eFin, castRight]
          have hne : π (castRight j) ≠ π (Fin.castLE hρ_le iρ0) := by
            intro h
            have hval := congr_arg Fin.val (π.injective h)
            change ρ + j.1 = 0 at hval
            have hpos : 1 ≤ ρ := hρ_pos
            omega
          have hge : ρ ≤ (castRight j).1 := by simp [castRight]
          have hidx : (⟨(castRight j).1 - ρ, by simp [castRight]⟩ : Fin (m - ρ)) = j := by
            ext; simp [castRight]
          simp [F_poly, hej, hne, hge, hidx]
      rw [hw₀_eq, hF_expand, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, ← Polynomial.coe_mul, hBA_cross j, Polynomial.coe_mul]
        ring
    -- Compare orders on both sides of `B_prod * w₀ = δ * F_comb`!
    have hw₀_ord : ((L - m : ℕ) : ℕ∞) ≤ PowerSeries.order w₀ := by
      refine le_order_finset_sum Finset.univ _ _ fun k _ ↦ ?_
      have hk_ord : ((L - m : ℕ) : ℕ∞) ≤
          PowerSeries.order (∑ l : Fin m, (P_mat k l : PowerSeries ℂ) * f l) := by
        refine le_trans ?_ (hord_r k.1)
        exact_mod_cast Nat.sub_le_sub_left (le_trans k.2.le hρ_le) L
      calc ((L - m : ℕ) : ℕ∞)
        _ = 0 + ((L - m : ℕ) : ℕ∞) := (zero_add _).symm
        _ ≤ PowerSeries.order (P_left.adjugate iρ0 k : PowerSeries ℂ) +
              PowerSeries.order (∑ l : Fin m, (P_mat k l : PowerSeries ℂ) * f l) :=
            add_le_add zero_le hk_ord
        _ ≤ PowerSeries.order _ := PowerSeries.le_order_mul _ _
    have hlhs_ord : ((L - m : ℕ) : ℕ∞) ≤ PowerSeries.order ((B_prod : PowerSeries ℂ) * w₀) := by
      calc ((L - m : ℕ) : ℕ∞)
        _ = 0 + ((L - m : ℕ) : ℕ∞) := (zero_add _).symm
        _ ≤ PowerSeries.order (B_prod : PowerSeries ℂ) + PowerSeries.order w₀ :=
            add_le_add zero_le hw₀_ord
        _ ≤ PowerSeries.order ((B_prod : PowerSeries ℂ) * w₀) := PowerSeries.le_order_mul _ _
    have hδ_ord : PowerSeries.order (δ : PowerSeries ℂ) ≤ (ρ * n + c₁ : ℕ) :=
      (order_coe_poly_le_natDegree hδ_ne).trans
        (by exact_mod_cast hdeg_minor hρ_le (fun b ↦ π (Fin.castLE hρ_le b)))
    have hδ_ord_ne : PowerSeries.order (δ : PowerSeries ℂ) ≠ ⊤ :=
      mt PowerSeries.order_eq_top.mp (by simpa using hδ_ne)
    have hrhs_ord : PowerSeries.order ((δ : PowerSeries ℂ) * F_comb) <
        ((ρ * n + c₁ + C_ord : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_mul, Nat.cast_add]
      exact ENat.add_lt_add_of_le_of_lt hδ_ord_ne hδ_ord hF_ord_lt
    rw [hBw_eq] at hlhs_ord
    have hlt_nat : L - m < ρ * n + c₁ + C_ord := by
      have := lt_of_le_of_lt hlhs_ord hrhs_ord
      exact_mod_cast this
    have hρ_le_sub : ρ ≤ m - 1 := by omega
    have hρn : ρ * n ≤ (m - 1) * n := Nat.mul_le_mul_right n hρ_le_sub
    have hmn : m * n = (m - 1) * n + n := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    omega
  -- Step 6: Since `ρ = m`, `Δ ≠ 0`, `deg Δ ≤ m * n + c₁`, and `ord₀(Δ) ≥ L - c₂`.
  let P_full : Matrix (Fin m) (Fin m) (Polynomial ℂ) := fun k j ↦ diffChain T B P₀ k.1 j
  let Δ : Polynomial ℂ := P_full.det
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have hli_m :
        LinearIndependent (RatFunc ℂ) (P_full.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).row := by
      have htrans : ∀ r : ℕ, r = m →
          LinearIndependent (RatFunc ℂ) (fun k : Fin r ↦ v k.1) →
          LinearIndependent (RatFunc ℂ) (fun k : Fin m ↦ v k.1) := by
        rintro _ rfl h; exact h
      exact htrans ρ hρ_eq_m hli_ρ
    have hdet_ne := det_ne_zero_of_linearIndependent_rows hli_m
    change ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).mapMatrix P_full).det ≠ 0 at hdet_ne
    rw [← RingHom.map_det (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P_full,
      show P_full.det = Δ from rfl, h0, map_zero] at hdet_ne
    exact hdet_ne rfl
  have hΔ_deg : Δ.natDegree ≤ m * n + c₁ := by
    simpa [Δ, P_full] using hdeg_minor (le_refl m) id
  have hΔ_ord : ((L - c₂ : ℕ) : ℕ∞) ≤ PowerSeries.order (Δ : PowerSeries ℂ) := by
    have hΔf0 : (Δ : PowerSeries ℂ) * f i₀ =
        ∑ k : Fin m, (P_full.adjugate i₀ k : PowerSeries ℂ) *
          (∑ l : Fin m, (P_full k l : PowerSeries ℂ) * f l) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hreidx : ∑ l : Fin m, ∑ k : Fin m,
          (P_full.adjugate i₀ k : PowerSeries ℂ) * ((P_full k l : PowerSeries ℂ) * f l) =
          ∑ l : Fin m, ((∑ k : Fin m, P_full.adjugate i₀ k * P_full k l : Polynomial ℂ) :
            PowerSeries ℂ) * f l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, mul_assoc]
      rw [hreidx]
      have hentry : ∀ l : Fin m, (∑ k : Fin m, P_full.adjugate i₀ k * P_full k l) =
          if i₀ = l then Δ else 0 := fun l ↦ by
        have h := congr_fun (congr_fun (Matrix.adjugate_mul P_full) i₀) l
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
        simpa [Δ] using h
      simp only [hentry]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro l _ hli
        simp [Ne.symm hli]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hprod_ord : ((L - m : ℕ) : ℕ∞) ≤ PowerSeries.order ((Δ : PowerSeries ℂ) * f i₀) := by
      rw [hΔf0]
      refine le_order_finset_sum Finset.univ _ _ fun k _ ↦ ?_
      have hk : ((L - m : ℕ) : ℕ∞) ≤
          PowerSeries.order (∑ l : Fin m, (P_full k l : PowerSeries ℂ) * f l) :=
        le_trans (by exact_mod_cast Nat.sub_le_sub_left k.2.le L) (hord_r k.1)
      calc ((L - m : ℕ) : ℕ∞)
        _ = 0 + ((L - m : ℕ) : ℕ∞) := (zero_add _).symm
        _ ≤ PowerSeries.order (P_full.adjugate i₀ k : PowerSeries ℂ) +
              PowerSeries.order (∑ l : Fin m, (P_full k l : PowerSeries ℂ) * f l) :=
            add_le_add zero_le hk
        _ ≤ PowerSeries.order _ := PowerSeries.le_order_mul _ _
    rw [PowerSeries.order_mul, hf0_ord] at hprod_ord
    have hΔ_ord_ne : PowerSeries.order (Δ : PowerSeries ℂ) ≠ ⊤ :=
      mt PowerSeries.order_eq_top.mp (by simpa using hΔ_ne)
    rw [← ENat.natCast_toNat hΔ_ord_ne] at hprod_ord ⊢
    norm_cast at hprod_ord ⊢
    omega
  exact ⟨hΔ_ne, hΔ_deg, hΔ_ord⟩

/-! ### Multiplicity Bound and Full-Rank Numerical Row Extraction at $\alpha$ -/

/-- If a nonzero polynomial $\Delta \in \mathbb{C}[X]$ has degree at most $D$ and vanishes at $0$
to order at least $M$, then its root multiplicity at any nonzero $\alpha \in \mathbb{C}$ is at most
$D - M$. -/
theorem rootMultiplicity_le_of_le_order {Δ : Polynomial ℂ} {α : ℂ} {D M : ℕ}
    (hΔ : Δ ≠ 0) (hα : α ≠ 0) (hdeg : Δ.natDegree ≤ D)
    (hord : (M : ℕ∞) ≤ PowerSeries.order (Δ : PowerSeries ℂ)) :
    Δ.rootMultiplicity α ≤ D - M := by
  have hdvd : Polynomial.X ^ M ∣ Δ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    have h0 := PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) hord)
    simpa [PowerSeries.coeff_coe] using h0
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hΔ (by rw [hQ, h0, mul_zero])
  have hXM_ne : (Polynomial.X ^ M : Polynomial ℂ) ≠ 0 := pow_ne_zero M Polynomial.X_ne_zero
  have hdegQ : M + Q.natDegree = Δ.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hXM_ne hQ_ne, Polynomial.natDegree_X_pow]
  have hmult_X : (Polynomial.X ^ M : Polynomial ℂ).rootMultiplicity α = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp [Polynomial.IsRoot.def, hα]
  have hmult_eq : Δ.rootMultiplicity α = Q.rootMultiplicity α := by
    rw [hQ, Polynomial.rootMultiplicity_mul (mul_ne_zero hXM_ne hQ_ne), hmult_X, zero_add]
  have hmult_le_deg : Q.rootMultiplicity α ≤ Q.natDegree := by
    have hdvd := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd Q α) hQ_ne
    simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using hdvd
  rw [hmult_eq]
  omega

/-- Adjugate-trace determinant identity: for any $m \times m$ matrices $M, B$ over a commutative
ring, replacing row $a$ of $M$ by $(M B)_a$ and summing the determinants over $a$ yields
$\mathrm{tr}(B) \cdot \det M$. -/
private lemma sum_det_updateRow_mul {R : Type*} [CommRing R] {m : ℕ}
    (M B : Matrix (Fin m) (Fin m) R) :
    ∑ a : Fin m, (M.updateRow a (fun j ↦ ∑ l : Fin m, M a l * B l j)).det =
      Matrix.trace B * M.det := by
  have hrow : ∀ a : Fin m, (M.updateRow a (fun j ↦ ∑ l : Fin m, M a l * B l j)).det =
      ∑ j : Fin m, (∑ l : Fin m, M a l * B l j) * M.adjugate j a := fun a ↦
    det_updateRow_eq_sum_mul_adjugate M a _
  simp_rw [hrow, Finset.sum_mul]
  calc ∑ a : Fin m, ∑ j : Fin m, ∑ l : Fin m, M a l * B l j * M.adjugate j a
    _ = ∑ j : Fin m, ∑ l : Fin m, B l j * ∑ a : Fin m, M.adjugate j a * M a l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ j : Fin m, ∑ l : Fin m, B l j * (if j = l then M.det else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have h := congr_fun (congr_fun (Matrix.adjugate_mul M) j) l
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (B l j * ·) h
    _ = Matrix.trace B * M.det := by
        simp [Matrix.trace, Matrix.diag, Finset.sum_mul]

/-- Leibniz rule for the derivative of the determinant of a polynomial matrix:
$(\det M)' = \sum_a \det(\mathrm{updateRow}(M, a, (M_a)'))$. -/
private lemma derivative_det_eq_sum_updateRow {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial R)) :
    M.det.derivative = ∑ a : Fin m, (M.updateRow a (fun j ↦ (M a j).derivative)).det := by
  simp only [Matrix.det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, ← Finset.smul_sum, Units.smul_def]
  congr 1
  -- Derivative of a finite product `∏ j, M (σ j) j`:
  rw [Polynomial.derivative_prod_finset]
  rw [← Equiv.sum_comp σ (fun a ↦
    ∏ j : Fin m, (M.updateRow a (fun k ↦ (M a k).derivative)) (σ j) j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs =>
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin m ↦ (M.updateRow (σ j) (fun l ↦ (M (σ j) l).derivative)) (σ k) k)
      (Finset.mem_univ j)]
  simp only [Matrix.updateRow_apply, ↓reduceIte]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hne : σ k ≠ σ j := σ.injective.ne (Finset.mem_erase.mp hk).1
  simp [hne]

/-- **Full-rank row extraction at a nonsingular point $\alpha$**: if $T(\alpha) \neq 0$ and the
initial $m \times m$ determinant $\Delta = \det(P_{k,j})_{0 \le k, j < m}$ is nonzero with root
multiplicity at $\alpha$ at most $t$, then there exist $m$ row indices $k_0, \dots, k_{m-1} < m + t$
such that $\det(P_{k_a, j}(\alpha))_{0 \le a, j < m} \neq 0$. -/
theorem exists_eval_det_ne_zero_of_rootMultiplicity_le {m : ℕ}
    (T : Polynomial ℂ) (B : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (P₀ : Fin m → Polynomial ℂ) {α : ℂ} (hTα : T.eval α ≠ 0) {t : ℕ}
    (hΔ0 : Matrix.det (fun k j : Fin m ↦ diffChain T B P₀ k.1 j) ≠ 0)
    (hmult : (Matrix.det (fun k j : Fin m ↦ diffChain T B P₀ k.1 j)).rootMultiplicity α ≤ t) :
    ∃ k : Fin m → ℕ, (∀ a, k a < m + t) ∧
      Matrix.det (fun a j : Fin m ↦ (diffChain T B P₀ (k a) j).eval α) ≠ 0 := by
  let Drow : (Fin m → ℕ) → Polynomial ℂ := fun k ↦
    Matrix.det (fun a j : Fin m ↦ diffChain T B P₀ (k a) j)
  -- Key differential identity: `∑ a, Drow (update k a (k a + 1)) = T * (Drow k)' + tr(B) * Drow k`.
  have hDrow_step : ∀ k : Fin m → ℕ,
      ∑ a : Fin m, Drow (Function.update k a (k a + 1)) =
        T * (Drow k).derivative + Matrix.trace B * Drow k := by
    intro k
    let M : Matrix (Fin m) (Fin m) (Polynomial ℂ) := fun a j ↦ diffChain T B P₀ (k a) j
    have hM_eq : Drow k = M.det := rfl
    rw [hM_eq, derivative_det_eq_sum_updateRow M, Finset.mul_sum, ← sum_det_updateRow_mul M B,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hupd : (fun b j ↦ diffChain T B P₀ (Function.update k a (k a + 1) b) j) =
        M.updateRow a (T • (fun j ↦ (M a j).derivative) +
          (fun j ↦ ∑ l : Fin m, M a l * B l j)) := by
      funext b j
      by_cases hb : b = a
      · subst hb
        rw [Matrix.updateRow_self, Function.update_self]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, diffChain_succ]
      · rw [Matrix.updateRow_ne hb, Function.update_of_ne hb]
    change (Matrix.det (fun b j ↦ diffChain T B P₀ (Function.update k a (k a + 1) b) j)) = _
    rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  -- Induction on the root multiplicity bound `r`.
  have hind : ∀ (r : ℕ) (k : Fin m → ℕ), Drow k ≠ 0 → (Drow k).rootMultiplicity α ≤ r →
      ∃ k' : Fin m → ℕ, (∀ a, k' a ≤ k a + r) ∧ (Drow k').eval α ≠ 0 := by
    intro r
    induction r with
    | zero =>
      intro k hk0 hle
      have h0 : (Drow k).rootMultiplicity α = 0 := Nat.eq_zero_of_le_zero hle
      refine ⟨k, fun a ↦ le_rfl, ?_⟩
      intro heval
      have hpos : 0 < (Drow k).rootMultiplicity α :=
        (Polynomial.rootMultiplicity_pos hk0).mpr heval
      omega
    | succ r ih =>
      intro k hk0 hle
      by_cases heval : (Drow k).eval α ≠ 0
      · exact ⟨k, fun a ↦ Nat.le_add_right _ _, heval⟩
      · push Not at heval
        set s := (Drow k).rootMultiplicity α
        have hs_pos : 1 ≤ s := (Polynomial.rootMultiplicity_pos hk0).mpr heval
        have hs_le : s ≤ r + 1 := hle
        -- Write `Drow k = (X - C α)^s * Q` with `Q.eval α ≠ 0`.
        obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd (Drow k) α
        change Drow k = (Polynomial.X - Polynomial.C α) ^ s * Q at hQ
        have hQ_ne : Q ≠ 0 := fun h0 ↦ hk0 (by rw [hQ, h0, mul_zero])
        have hQα : Q.eval α ≠ 0 := by
          intro h0
          have hdvdQ : Polynomial.X - Polynomial.C α ∣ Q := Polynomial.dvd_iff_isRoot.mpr h0
          obtain ⟨Q', hQ'⟩ := hdvdQ
          have hdvd_succ : (Polynomial.X - Polynomial.C α) ^ (s + 1) ∣ Drow k := by
            refine ⟨Q', ?_⟩
            rw [hQ, hQ', pow_succ]
            ring
          have := (Polynomial.le_rootMultiplicity_iff hk0).mpr hdvd_succ
          omega
        -- Compute `G = T * (Drow k)' + tr(B) * Drow k` and show `(X - C α)^s ∤ G`.
        let G : Polynomial ℂ := T * (Drow k).derivative + Matrix.trace B * Drow k
        have hnot_dvd_G : ¬ (Polynomial.X - Polynomial.C α) ^ s ∣ G := by
          have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs_pos).symm
          have hG_factor : G = (Polynomial.X - Polynomial.C α) ^ (s - 1) *
              ((s : Polynomial ℂ) * T * Q +
                (Polynomial.X - Polynomial.C α) * (T * Q.derivative + Matrix.trace B * Q)) := by
            simp only [G]
            conv_lhs => rw [hQ]
            rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
            conv_lhs => enter [1, 2, 2, 1]; rw [hs_eq, pow_succ]
            conv_lhs => enter [2, 2, 1]; rw [hs_eq, pow_succ]
            rw [Polynomial.C_eq_natCast]
            ring
          intro hdvdG
          rw [hG_factor] at hdvdG
          conv_lhs at hdvdG => rw [hs_eq, pow_succ]
          have hpow_ne : (Polynomial.X - Polynomial.C α) ^ (s - 1) ≠ 0 :=
            pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)
          have hdvd_inner : Polynomial.X - Polynomial.C α ∣
              (s : Polynomial ℂ) * T * Q +
                (Polynomial.X - Polynomial.C α) * (T * Q.derivative + Matrix.trace B * Q) :=
            (mul_dvd_mul_iff_left hpow_ne).mp hdvdG
          have hroot := Polynomial.dvd_iff_isRoot.mp hdvd_inner
          simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_mul, add_zero] at hroot
          have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_ne_zero (mul_ne_zero hsC hTα) hQα hroot
        -- Since `G = ∑ a, Drow (update k a (k a + 1))`, some term is not divisible
        -- by `(X - C α)^s`.
        have hex_a : ∃ a : Fin m, ¬ (Polynomial.X - Polynomial.C α) ^ s ∣
            Drow (Function.update k a (k a + 1)) := by
          by_contra! hall
          apply hnot_dvd_G
          change (Polynomial.X - Polynomial.C α) ^ s ∣
            T * (Drow k).derivative + Matrix.trace B * Drow k
          rw [← hDrow_step k]
          exact Finset.dvd_sum fun a _ ↦ hall a
        obtain ⟨a, ha⟩ := hex_a
        let k₁ := Function.update k a (k a + 1)
        have hk₁_ne : Drow k₁ ≠ 0 := fun h0 ↦ ha (h0 ▸ dvd_zero _)
        have hk₁_mult : (Drow k₁).rootMultiplicity α ≤ r := by
          have hlt : (Drow k₁).rootMultiplicity α < s := by
            by_contra hge
            push Not at hge
            exact ha ((Polynomial.le_rootMultiplicity_iff hk₁_ne).mp hge)
          omega
        obtain ⟨k', hk'_le, hk'_eval⟩ := ih k₁ hk₁_ne hk₁_mult
        refine ⟨k', fun b ↦ ?_, hk'_eval⟩
        have hb1 : k₁ b ≤ k b + 1 := by
          by_cases hba : b = a
          · subst hba; simp [k₁]
          · simp [k₁, hba]
        have hb2 := hk'_le b
        omega
  obtain ⟨k', hk'_le, hk'_eval⟩ := hind t (fun a : Fin m ↦ a.1) hΔ0 hmult
  refine ⟨k', fun a ↦ ?_, ?_⟩
  · have := hk'_le a
    have := a.2
    omega
  · let M' : Matrix (Fin m) (Fin m) (Polynomial ℂ) :=
      Matrix.of fun a j ↦ diffChain T B P₀ (k' a) j
    have heq : (Drow k').eval α =
        Matrix.det (fun a j : Fin m ↦ (diffChain T B P₀ (k' a) j).eval α) := by
      change (Polynomial.evalRingHom α) M'.det = _
      rw [RingHom.map_det (Polynomial.evalRingHom α) M']
      rfl
    rwa [← heq]

end SiegelShidlovsky
