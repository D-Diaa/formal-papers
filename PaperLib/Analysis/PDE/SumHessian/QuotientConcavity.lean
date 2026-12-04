/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SumHessian.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Marcus–Lopes Quotient Concavity and Second-Derivative Inequalities

Marcus–Lopes concavity theory (proved under standard Lean axioms) for elementary symmetric
quotients $(\sigma_k / \sigma_l)^{1/(k - l)}$ and log-quotients $\log(\sigma_k / \sigma_l)$ on
the vector Gårding cone $\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$, together with $(N+1)$-lift
specializations to two-term Sum Hessian quotients on $\tilde{\Gamma}_k^{\mathrm{vec}}(\alpha)$:

* Harmonic-product monotonicity and superadditivity (`PaperLib.PDE.harmonicProd`,
  `PaperLib.PDE.harmonicProd_mono_right`, `PaperLib.PDE.harmonicProd_add_ge`) and Marcus–Lopes /
  McLeod recurrence (`PaperLib.PDE.esymmVecErase`, `PaperLib.PDE.esymm_add_erase_div_pos`,
  `PaperLib.PDE.esymm_div_pred_eq_sum_harmonicProd`).
* Marcus–Lopes superadditivity, quotient-root concavity, and log-quotient concavity on
  $\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$ (`PaperLib.PDE.esymm_div_pred_add_ge`,
  `PaperLib.PDE.esymm_quotient_rpow_add_ge`, `PaperLib.PDE.concaveOn_esymm_quotient_rpow`,
  `PaperLib.PDE.concaveOn_log_esymm_quotient`).
* Second-derivative concavity inequalities for `PaperLib.PDE.esymmFirstDeriv`,
  `PaperLib.PDE.esymmSecondDeriv` (`PaperLib.PDE.hasDerivAt_esymmVec_line`,
  `PaperLib.PDE.secondDeriv_esymmVec_line`, `PaperLib.PDE.second_deriv_nonpos_of_concaveOn`,
  `PaperLib.PDE.esymm_quotient_second_deriv_ineq`,
  `PaperLib.PDE.esymm_log_quotient_second_deriv_ineq`,
  `PaperLib.PDE.esymm_quotient_second_deriv_ineq_delta`,
  `PaperLib.PDE.esymm_rpow_second_deriv_ineq`).
* Newton–Maclaurin log-concavity interpolation (`PaperLib.PDE.esymmVec_norm_interp_pow_ge`,
  `PaperLib.PDE.esymmVec_norm_rpow_anti`, `PaperLib.PDE.esymmVec_norm_quotient_rpow_le`,
  `PaperLib.PDE.esymm_pred_ge_rpow_one_mul_self`) and $(N+1)$-lift Sum Hessian specializations
  (`PaperLib.PDE.sumHessianFirstDeriv`, `PaperLib.PDE.sumHessianSecondDeriv`,
  `PaperLib.PDE.concaveOn_sumHessianVec_quotient_rpow`,
  `PaperLib.PDE.concaveOn_log_sumHessianVec_quotient`,
  `PaperLib.PDE.sumHessian_quotient_second_deriv_ineq`,
  `PaperLib.PDE.sumHessian_log_quotient_second_deriv_ineq`,
  `PaperLib.PDE.sumHessian_quotient_second_deriv_ineq_delta`,
  `PaperLib.PDE.sumHessian_rpow_second_deriv_ineq`,
  `PaperLib.PDE.sumHessianVec_norm_interp_pow_ge`, `PaperLib.PDE.sum_sumHessianVecErase_ge_rpow`).

## Main definitions

* `PaperLib.PDE.harmonicProd`, `PaperLib.PDE.esymmVecErase`, `PaperLib.PDE.esymmFirstDeriv`,
  `PaperLib.PDE.esymmSecondDeriv`, `PaperLib.PDE.sumHessianFirstDeriv`,
  `PaperLib.PDE.sumHessianSecondDeriv`.

## Main results

* `PaperLib.PDE.esymm_div_pred_add_ge`, `PaperLib.PDE.esymm_quotient_rpow_add_ge`,
  `PaperLib.PDE.concaveOn_esymm_quotient_rpow`, `PaperLib.PDE.concaveOn_log_esymm_quotient`.
* `PaperLib.PDE.esymm_quotient_second_deriv_ineq`,
  `PaperLib.PDE.esymm_log_quotient_second_deriv_ineq`,
  `PaperLib.PDE.esymm_quotient_second_deriv_ineq_delta`,
  `PaperLib.PDE.esymm_rpow_second_deriv_ineq`.
* `PaperLib.PDE.esymmVec_norm_interp_pow_ge`, `PaperLib.PDE.esymmVec_norm_rpow_anti`,
  `PaperLib.PDE.esymmVec_norm_quotient_rpow_le`, `PaperLib.PDE.esymm_pred_ge_rpow_one_mul_self`.
* `PaperLib.PDE.concaveOn_sumHessianVec_quotient_rpow`,
  `PaperLib.PDE.concaveOn_log_sumHessianVec_quotient`,
  `PaperLib.PDE.sumHessian_quotient_second_deriv_ineq`,
  `PaperLib.PDE.sumHessian_log_quotient_second_deriv_ineq`,
  `PaperLib.PDE.sumHessianVec_norm_interp_pow_ge`,
  `PaperLib.PDE.sum_sumHessianVecErase_ge_rpow`.

## References

* M. Marcus and L. Lopes, *Inequalities for symmetric functions and Hermitian matrices*, Canad.
  J. Math. **9** (1957), 305–312.
* J. B. McLeod, *On four inequalities in symmetric functions*, Proc. Edinburgh Math. Soc. **11**
  (1959), 211–219.
* L. Gårding, *An inequality for hyperbolic polynomials*, Indiana Univ. Math. J. **8** (1959),
  957–965.
* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations. III. Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301.
-/

public section
noncomputable section

open Filter Finset Polynomial Set Topology

namespace PaperLib.PDE

/-! ### 1. Elementary Harmonic-Product Superadditivity -/
section HarmonicProd

/-- Harmonic product $x y / (x + y)$ for $x, y \in \mathbb{R}$. -/
@[expose] def harmonicProd (x y : ℝ) : ℝ := x * y / (x + y)

theorem harmonicProd_def (x y : ℝ) : harmonicProd x y = x * y / (x + y) := rfl

@[simp] theorem harmonicProd_zero_left (y : ℝ) : harmonicProd 0 y = 0 := by simp [harmonicProd]

@[simp] theorem harmonicProd_zero_right (x : ℝ) : harmonicProd x 0 = 0 := by simp [harmonicProd]

/-- Monotonicity of `harmonicProd x` on $\{y \mid 0 < x + y\}$ for all real $x$. -/
theorem harmonicProd_mono_right {x y₁ y₂ : ℝ} (hpos₁ : 0 < x + y₁) (hle : y₁ ≤ y₂) :
    harmonicProd x y₁ ≤ harmonicProd x y₂ := by
  rw [harmonicProd_def, harmonicProd_def, div_le_div_iff₀ hpos₁ (by linarith)]
  nlinarith [sq_nonneg x]

/-- Superadditivity of `harmonicProd` on $\{(x, y) \mid 0 < x + y\}$. -/
theorem harmonicProd_add_ge {x₁ y₁ x₂ y₂ : ℝ} (h₁ : 0 < x₁ + y₁) (h₂ : 0 < x₂ + y₂) :
    harmonicProd x₁ y₁ + harmonicProd x₂ y₂ ≤ harmonicProd (x₁ + x₂) (y₁ + y₂) := by
  have hsum : 0 < (x₁ + x₂) + (y₁ + y₂) := by linarith
  have hden : 0 < (x₁ + y₁) * (x₂ + y₂) * ((x₁ + x₂) + (y₁ + y₂)) :=
    mul_pos (mul_pos h₁ h₂) hsum
  have hid : harmonicProd (x₁ + x₂) (y₁ + y₂) - (harmonicProd x₁ y₁ + harmonicProd x₂ y₂) =
      (x₁ * y₂ - x₂ * y₁) ^ 2 / ((x₁ + y₁) * (x₂ + y₂) * ((x₁ + x₂) + (y₁ + y₂))) := by
    simp only [harmonicProd_def]; field_simp [h₁.ne', h₂.ne', hsum.ne']; ring
  linarith [div_nonneg (sq_nonneg (x₁ * y₂ - x₂ * y₁)) hden.le]

end HarmonicProd

/-! ### 2. Deleted Vector Invariants and Exact Marcus–Lopes / McLeod Recurrence -/
section MarcusLopesRecurrence

/-- Singly-deleted elementary symmetric polynomial $\sigma_m(\lambda \mid i)$ on $\mathbb{R}^N$. -/
@[expose] def esymmVecErase {N : ℕ} (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ s ∈ (Finset.univ.erase i).powersetCard m, ∏ r ∈ s, lam r

theorem esymmVecErase_def {N : ℕ} (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    esymmVecErase m lam i = ∑ s ∈ (Finset.univ.erase i).powersetCard m, ∏ r ∈ s, lam r := rfl

@[simp] theorem esymmVecErase_zero {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) :
    esymmVecErase 0 lam i = 1 := by simp [esymmVecErase]

/-- Scaling homogeneity of `esymmVec`: $\sigma_k(c \lambda) = c^k \sigma_k(\lambda)$. -/
theorem esymmVec_smul {N : ℕ} (k : ℕ) (c : ℝ) (lam : Fin N → ℝ) :
    esymmVec k (c • lam) = c ^ k * esymmVec k lam := by
  rw [esymmVec_def, esymmVec_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    (Finset.mem_powersetCard.mp hs).2]

/-- Additivity of the vector Gårding cone $\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$. -/
theorem IsStrictKAdmVec.add {N k : ℕ} (hkN : k ≤ N) {lam mu : Fin N → ℝ}
    (hlam : IsStrictKAdmVec k lam) (hmu : IsStrictKAdmVec k mu) :
    IsStrictKAdmVec k (lam + mu) := by
  rw [isStrictKAdmVec_iff_diagonal] at hlam hmu ⊢
  exact (show Matrix.diagonal (lam + mu) = Matrix.diagonal lam + Matrix.diagonal mu by
    ext i j; by_cases h : i = j <;> simp [h]) ▸ TauCeti.PDE.IsStrictKAdmPV.add hkN hlam hmu

/-- Positive scaling invariance of the vector Gårding cone
$\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$. -/
theorem IsStrictKAdmVec.smul {N k : ℕ} {a : ℝ} (ha : 0 < a) {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmVec k lam) : IsStrictKAdmVec k (a • lam) := by
  intro m hm1 hmk
  rw [esymmVec_smul]
  exact mul_pos (pow_pos ha m) (hlam m hm1 hmk)

/-- Positivity of singly-deleted elementary symmetric invariants $\sigma_{j-1}(\lambda \mid i)$
for $\lambda \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$ and $1 \le j \le k \le N$. -/
theorem esymmVecErase_pos_of_strict {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmVec k lam) (i : Fin N) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < esymmVecErase (j - 1) lam i :=
  TauCeti.PDE.esymmErase_pos_of_strict hk1 hkN ((isStrictKAdmVec_iff_diagonal k lam).mp hlam) i

private lemma esymmVec_pos_of_strict {N k : ℕ} {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmVec k lam) : ∀ j ≤ k, 0 < esymmVec j lam := fun j hjk ↦ by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · exact hlam j hj1 hjk

private lemma swap_sum_powersetCard_erase {α : Type*} [DecidableEq α] (U : Finset α)
    (m : ℕ) (f g : α → ℝ) :
    ∑ s ∈ U.powersetCard (m + 1), ∑ p ∈ s, g p * ∏ r ∈ s.erase p, f r =
      ∑ p ∈ U, (∑ s ∈ (U.erase p).powersetCard m, ∏ r ∈ s, f r) * g p := by
  have h1 : ∑ s ∈ U.powersetCard (m + 1), ∑ p ∈ s, g p * ∏ r ∈ s.erase p, f r =
      ∑ s ∈ U.powersetCard (m + 1), ∑ p ∈ U, if p ∈ s then g p * ∏ r ∈ s.erase p, f r else 0 :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨(Finset.mem_powersetCard.mp hs).1 hp, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine (Finset.sum_bij (fun s _ ↦ insert p s)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr
          ⟨hp, (Finset.mem_powersetCard.mp hs).1.trans (Finset.erase_subset p U)⟩,
        by rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.notMem_erase p U)
            ((Finset.mem_powersetCard.mp hs).1 h)), (Finset.mem_powersetCard.mp hs).2]⟩,
      Finset.mem_insert_self p s⟩)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      simpa [Finset.erase_insert (fun h ↦ (Finset.notMem_erase p U)
          ((Finset.mem_powersetCard.mp hs₁).1 h)),
        Finset.erase_insert (fun h ↦ (Finset.notMem_erase p U)
          ((Finset.mem_powersetCard.mp hs₂).1 h))] using
        congrArg (fun t : Finset α ↦ t.erase p) heq)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsp, hps⟩
      rcases Finset.mem_powersetCard.mp hsp with ⟨hsub, hcard⟩
      exact ⟨s.erase p, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase p hsub, by rw [Finset.card_erase_of_mem hps, hcard]; simp⟩,
        Finset.insert_erase hps⟩)
    (fun s hs ↦ by
      rw [Finset.erase_insert (fun h ↦ (Finset.notMem_erase p U)
        ((Finset.mem_powersetCard.mp hs).1 h)), mul_comm])).symm

private lemma sum_mul_esymmVecErase_eq {N k : ℕ} (hk1 : 1 ≤ k) (lam : Fin N → ℝ) :
    ∑ i : Fin N, lam i * esymmVecErase (k - 1) lam i = (k : ℝ) * esymmVec k lam := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hswap := swap_sum_powersetCard_erase (Finset.univ : Finset (Fin N)) m lam lam
  have hL : ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (m + 1),
      ∑ p ∈ s, lam p * ∏ r ∈ s.erase p, lam r = ((m + 1 : ℕ) : ℝ) * esymmVec (m + 1) lam := by
    rw [esymmVec_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hterm : ∀ p ∈ s, lam p * ∏ r ∈ s.erase p, lam r = ∏ r ∈ s, lam r :=
      fun p hp ↦ Finset.mul_prod_erase s lam hp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, (Finset.mem_powersetCard.mp hs).2,
      nsmul_eq_mul]
  rw [hL] at hswap
  simp_rw [Nat.add_sub_cancel, esymmVecErase_def, mul_comm (lam _)]
  exact hswap.symm

private lemma esymmVec_eq_mul_vecErase_add {N : ℕ} (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    esymmVec (m + 1) lam = lam i * esymmVecErase m lam i + esymmVecErase (m + 1) lam i :=
  esymmVec_eq_mul_erase_add m lam i

private lemma esymmVecErase_pred_two_pos {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) (i : Fin N) :
    0 < esymmVecErase (k - 2) lam i := by
  simpa [show k - 1 - 1 = k - 2 by omega] using
    esymmVecErase_pos_of_strict (by omega) hkN hlam i (k - 1) (by omega) (by omega)

/-- Positivity of $\lambda_i + \sigma_{k-1}(\lambda \mid i) / \sigma_{k-2}(\lambda \mid i)$ for
$2 \le k \le N$ and $\lambda \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$. -/
theorem esymm_add_erase_div_pos {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmVec k lam) (i : Fin N) :
    0 < lam i + esymmVecErase (k - 1) lam i / esymmVecErase (k - 2) lam i := by
  have hSk1_pos := hlam (k - 1) (by omega) (by omega)
  have hE_pos := esymmVecErase_pred_two_pos hk2 hkN hlam i
  have hsplit : esymmVec (k - 1) lam =
      lam i * esymmVecErase (k - 2) lam i + esymmVecErase (k - 1) lam i := by
    simpa [show k - 2 + 1 = k - 1 by omega] using esymmVec_eq_mul_vecErase_add (k - 2) lam i
  have heq : lam i + esymmVecErase (k - 1) lam i / esymmVecErase (k - 2) lam i =
      esymmVec (k - 1) lam / esymmVecErase (k - 2) lam i := by
    rw [hsplit]; field_simp [hE_pos.ne']
  exact heq ▸ div_pos hSk1_pos hE_pos

/-- Exact Marcus–Lopes / McLeod recurrence:
$k \sigma_k(\lambda) / \sigma_{k-1}(\lambda) = \sum_{i} \mathrm{harmonicProd}(\lambda_i,
\sigma_{k-1}(\lambda \mid i) / \sigma_{k-2}(\lambda \mid i))$ for $2 \le k \le N$ and
$\lambda \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$. -/
theorem esymm_div_pred_eq_sum_harmonicProd {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) :
    (k : ℝ) * (esymmVec k lam / esymmVec (k - 1) lam) =
      ∑ i : Fin N,
        harmonicProd (lam i) (esymmVecErase (k - 1) lam i / esymmVecErase (k - 2) lam i) := by
  have hterm : ∀ i : Fin N,
      harmonicProd (lam i) (esymmVecErase (k - 1) lam i / esymmVecErase (k - 2) lam i) =
        lam i * esymmVecErase (k - 1) lam i / esymmVec (k - 1) lam := by
    intro i; have hE_pos := esymmVecErase_pred_two_pos hk2 hkN hlam i
    have hden_ne := (esymm_add_erase_div_pos hk2 hkN hlam i).ne'
    have hsplit : esymmVec (k - 1) lam =
        lam i * esymmVecErase (k - 2) lam i + esymmVecErase (k - 1) lam i := by
      simpa [show k - 2 + 1 = k - 1 by omega] using esymmVec_eq_mul_vecErase_add (k - 2) lam i
    rw [harmonicProd_def, hsplit]; field_simp [hE_pos.ne', hden_ne]
  simp_rw [hterm, ← Finset.sum_div]
  rw [sum_mul_esymmVecErase_eq (by omega)]; ring

end MarcusLopesRecurrence

/-! ### 3. Marcus–Lopes Superadditivity, Quotient Concavity, and Log-Quotient Concavity -/
section MarcusLopesConcavity

private lemma esymmVecErase_eq_esymmVec_succAbove {n : ℕ} (m : ℕ) (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    esymmVecErase m lam i = esymmVec m (lam ∘ i.succAbove) := by
  rw [esymmVec_def, esymmVecErase_def]
  refine (Finset.sum_bij (fun s _ ↦ s.map ⟨i.succAbove, i.succAbove_right_injective⟩)
    (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨i.succAbove_ne a, Finset.mem_univ _⟩,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩)
    (fun _ _ _ _ heq ↦ Finset.map_injective ⟨i.succAbove, i.succAbove_right_injective⟩ heq)
    (fun t ht ↦ ?_) (fun _ _ ↦ by rw [Finset.prod_map]; rfl)).symm
  rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
  have hmap : (Finset.univ.filter fun a ↦ i.succAbove a ∈ t).map
      ⟨i.succAbove, i.succAbove_right_injective⟩ = t := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ha, hax⟩ ↦ hax ▸ ha, fun hxt ↦ by
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp (hsub hxt)).1
      exact ⟨a, hxt, rfl⟩⟩
  exact ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    by simpa [Finset.card_map] using (congrArg Finset.card hmap).trans hcard⟩, hmap⟩

private lemma isStrictKAdmVec_succAbove {n k : ℕ} (hk : k + 1 ≤ n + 1)
    {lam : Fin (n + 1) → ℝ} (hlam : IsStrictKAdmVec (k + 1) lam)
    (i : Fin (n + 1)) : IsStrictKAdmVec k (lam ∘ i.succAbove) := by
  intro j hj1 hjk
  rw [← esymmVecErase_eq_esymmVec_succAbove j lam i]
  simpa [Nat.add_sub_cancel] using
    esymmVecErase_pos_of_strict (by omega) hk hlam i (j + 1) (by omega) (by omega)

/-- **Marcus–Lopes superadditivity** of $\sigma_k / \sigma_{k-1}$ on
$\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$: for $1 \le k \le N$ and
$\lambda, \mu \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$,
$\sigma_k(\lambda)/\sigma_{k-1}(\lambda) + \sigma_k(\mu)/\sigma_{k-1}(\mu) \le
\sigma_k(\lambda + \mu)/\sigma_{k-1}(\lambda + \mu)$. -/
theorem esymm_div_pred_add_ge :
    ∀ {k N : ℕ}, 1 ≤ k → k ≤ N → ∀ {lam mu : Fin N → ℝ},
      IsStrictKAdmVec k lam → IsStrictKAdmVec k mu →
      esymmVec k lam / esymmVec (k - 1) lam + esymmVec k mu / esymmVec (k - 1) mu ≤
        esymmVec k (lam + mu) / esymmVec (k - 1) (lam + mu)
  | 0, _, hk1, _, _, _, _, _ => by omega
  | 1, N, _, _, lam, mu, _, _ => by
    simp only [Nat.sub_self, esymmVec_zero, div_one, esymmVec_one,
      Pi.add_apply, Finset.sum_add_distrib, le_rfl]
  | k + 2, N, _, hkN, lam, mu, hlam, hmu => by
    cases N with
    | zero => omega
    | succ n =>
      have hsum_lam_mu := hlam.add hkN hmu
      have hstep : ∀ i : Fin (n + 1),
          harmonicProd (lam i) (esymmVecErase (k + 1) lam i / esymmVecErase k lam i) +
            harmonicProd (mu i) (esymmVecErase (k + 1) mu i / esymmVecErase k mu i) ≤
            harmonicProd ((lam + mu) i)
              (esymmVecErase (k + 1) (lam + mu) i / esymmVecErase k (lam + mu) i) := fun i ↦ by
        have h1 := esymm_add_erase_div_pos (k := k + 2) (by omega) hkN hlam i
        have h2 := esymm_add_erase_div_pos (k := k + 2) (by omega) hkN hmu i
        have hih := esymm_div_pred_add_ge (k := k + 1) (N := n) (by omega) (by omega)
          (isStrictKAdmVec_succAbove hkN hlam i) (isStrictKAdmVec_succAbove hkN hmu i)
        simp only [Nat.add_sub_cancel, ← esymmVecErase_eq_esymmVec_succAbove] at hih
        have hcomp : (lam ∘ i.succAbove) + (mu ∘ i.succAbove) = (lam + mu) ∘ i.succAbove := rfl
        rw [hcomp, ← esymmVecErase_eq_esymmVec_succAbove,
          ← esymmVecErase_eq_esymmVec_succAbove] at hih
        exact (harmonicProd_add_ge h1 h2).trans
          (harmonicProd_mono_right (x := (lam + mu) i) (by change 0 < (lam i + mu i) + _; linarith)
            hih)
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
      have hL1 := esymm_div_pred_eq_sum_harmonicProd (k := k + 2) (by omega) hkN hlam
      have hL2 := esymm_div_pred_eq_sum_harmonicProd (k := k + 2) (by omega) hkN hmu
      have hR := esymm_div_pred_eq_sum_harmonicProd (k := k + 2) (by omega) hkN hsum_lam_mu
      simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at hL1 hL2 hR ⊢
      rw [Finset.sum_add_distrib, ← hL1, ← hL2, ← hR, ← mul_add] at hsum_le
      exact le_of_mul_le_mul_left hsum_le (Nat.cast_pos.mpr (by omega))

private lemma finset_prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      Real.mul_rpow (hf x (Finset.mem_insert_self x s))
        (Finset.prod_nonneg fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)),
      ih (fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))]

private lemma rpow_prod_add_ge_of_add_le {m : ℕ} (hm : 1 ≤ m) {a b c : ℕ → ℝ}
    (ha : ∀ r ∈ Finset.range m, 0 < a r) (hb : ∀ r ∈ Finset.range m, 0 < b r)
    (hc : ∀ r ∈ Finset.range m, a r + b r ≤ c r) :
    (∏ r ∈ Finset.range m, a r) ^ ((1 : ℝ) / m) + (∏ r ∈ Finset.range m, b r) ^ ((1 : ℝ) / m) ≤
      (∏ r ∈ Finset.range m, c r) ^ ((1 : ℝ) / m) := by
  have hPab_pos : 0 < ∏ r ∈ Finset.range m, (a r + b r) :=
    Finset.prod_pos fun r hr ↦ add_pos (ha r hr) (hb r hr)
  have hmono : (∏ r ∈ Finset.range m, (a r + b r)) ^ ((1 : ℝ) / m) ≤
      (∏ r ∈ Finset.range m, c r) ^ ((1 : ℝ) / m) :=
    Real.rpow_le_rpow hPab_pos.le
      (Finset.prod_le_prod₀ (fun r hr ↦ (add_pos (ha r hr) (hb r hr)).le) hc) (by positivity)
  suffices h : (∏ r ∈ Finset.range m, a r) ^ ((1 : ℝ) / m) +
      (∏ r ∈ Finset.range m, b r) ^ ((1 : ℝ) / m) ≤
      (∏ r ∈ Finset.range m, (a r + b r)) ^ ((1 : ℝ) / m) from h.trans hmono
  have hw_sum : ∑ _r ∈ Finset.range m, ((1 : ℝ) / m) = 1 := by
    simp [Finset.sum_const, Finset.card_range, (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne']
  have hAM : ∀ (f : ℕ → ℝ), (∀ r ∈ Finset.range m, 0 < f r) →
      (∏ r ∈ Finset.range m, f r) ^ ((1 : ℝ) / m) /
        (∏ r ∈ Finset.range m, (a r + b r)) ^ ((1 : ℝ) / m) ≤
        ∑ r ∈ Finset.range m, ((1 : ℝ) / m) * (f r / (a r + b r)) := fun f hf ↦ by
    have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.range m) (fun _ ↦ (1 : ℝ) / m)
      (fun r ↦ f r / (a r + b r)) (fun _ _ ↦ by positivity) hw_sum
      (fun r hr ↦ div_nonneg (hf r hr).le (add_pos (ha r hr) (hb r hr)).le)
    rwa [← finset_prod_rpow_aux (Finset.range m) _ ((1 : ℝ) / m)
        (fun r hr ↦ div_nonneg (hf r hr).le (add_pos (ha r hr) (hb r hr)).le),
      Finset.prod_div_distrib, Real.div_rpow (Finset.prod_pos hf).le hPab_pos.le] at hgm
  have h1 := hAM a ha; have h2 := hAM b hb
  have hsum_eq : (∑ r ∈ Finset.range m, ((1 : ℝ) / m) * (a r / (a r + b r))) +
      (∑ r ∈ Finset.range m, ((1 : ℝ) / m) * (b r / (a r + b r))) = 1 := by
    rw [← Finset.sum_add_distrib]; refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans hw_sum
    have hne := (add_pos (ha r hr) (hb r hr)).ne'; field_simp [hne]
  exact (div_le_one (Real.rpow_pos_of_pos hPab_pos _)).mp (by rw [add_div]; linarith)

private lemma esymm_quotient_eq_prod_step {N k l : ℕ} (hlk : l < k)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) :
    esymmVec k lam / esymmVec l lam =
      ∏ r ∈ Finset.range (k - l), esymmVec (l + 1 + r) lam / esymmVec (l + r) lam := by
  have htel : ∀ m : ℕ, l + m ≤ k →
      esymmVec (l + m) lam / esymmVec l lam =
        ∏ r ∈ Finset.range m, esymmVec (l + 1 + r) lam / esymmVec (l + r) lam := fun m ↦ by
    induction m with
    | zero => intro _; simp [div_self (esymmVec_pos_of_strict hlam l hlk.le).ne']
    | succ m ih =>
      intro hm; rw [Finset.prod_range_succ, ← ih (by omega), show l + 1 + m = l + (m + 1) by omega]
      field_simp [(esymmVec_pos_of_strict hlam (l + m) (by omega)).ne']
  simpa [Nat.add_sub_of_le hlk.le] using htel (k - l) (by omega)

/-- **Marcus–Lopes superadditivity** of $(\sigma_k / \sigma_l)^{1/(k - l)}$ on
$\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$: for $0 \le l < k \le N$ and
$\lambda, \mu \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$,
$(\sigma_k(\lambda)/\sigma_l(\lambda))^{1/(k-l)} + (\sigma_k(\mu)/\sigma_l(\mu))^{1/(k-l)} \le
(\sigma_k(\lambda+\mu)/\sigma_l(\lambda+\mu))^{1/(k-l)}$. -/
theorem esymm_quotient_rpow_add_ge {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {lam mu : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) (hmu : IsStrictKAdmVec k mu) :
    (esymmVec k lam / esymmVec l lam) ^ ((1 : ℝ) / (k - l)) +
        (esymmVec k mu / esymmVec l mu) ^ ((1 : ℝ) / (k - l)) ≤
      (esymmVec k (lam + mu) / esymmVec l (lam + mu)) ^ ((1 : ℝ) / (k - l)) := by
  have hsum := hlam.add hkN hmu
  rw [esymm_quotient_eq_prod_step hlk hlam, esymm_quotient_eq_prod_step hlk hmu,
    esymm_quotient_eq_prod_step hlk hsum, show ((1 : ℝ) / (k - l)) = (1 : ℝ) / ((k - l : ℕ) : ℝ)
      by rw [Nat.cast_sub hlk.le]]
  refine rpow_prod_add_ge_of_add_le (m := k - l) (by omega) ?_ ?_ ?_
  · intro r hr; have hr' : r < k - l := Finset.mem_range.mp hr
    exact div_pos (esymmVec_pos_of_strict hlam (l + 1 + r) (by omega))
      (esymmVec_pos_of_strict hlam (l + r) (by omega))
  · intro r hr; have hr' : r < k - l := Finset.mem_range.mp hr
    exact div_pos (esymmVec_pos_of_strict hmu (l + 1 + r) (by omega))
      (esymmVec_pos_of_strict hmu (l + r) (by omega))
  · intro r hr; have hr' : r < k - l := Finset.mem_range.mp hr
    have hres : ∀ {v : Fin N → ℝ}, IsStrictKAdmVec k v → IsStrictKAdmVec (l + 1 + r) v :=
      fun hv j hj1 hjl ↦ hv j hj1 (by omega)
    simpa [Nat.add_sub_cancel] using esymm_div_pred_add_ge (k := l + 1 + r) (N := N)
      (by omega) (by omega) (hres hlam) (hres hmu)

/-- Concavity of $(\sigma_k / \sigma_l)^{1/(k - l)}$ on the open vector Gårding cone
$\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$. -/
theorem concaveOn_esymm_quotient_rpow {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N) :
    ConcaveOn ℝ {lam : Fin N → ℝ | IsStrictKAdmVec k lam}
      (fun lam ↦ (esymmVec k lam / esymmVec l lam) ^ ((1 : ℝ) / (k - l))) := by
  have hscale : ∀ {c : ℝ} {lam : Fin N → ℝ}, 0 < c → IsStrictKAdmVec k lam →
      (esymmVec k (c • lam) / esymmVec l (c • lam)) ^ ((1 : ℝ) / (k - l)) =
        c * (esymmVec k lam / esymmVec l lam) ^ ((1 : ℝ) / (k - l)) := fun {c lam} hc hlam ↦ by
    rw [esymmVec_smul, esymmVec_smul]
    have hpow : (c ^ k * esymmVec k lam) / (c ^ l * esymmVec l lam) =
        c ^ ((k : ℝ) - l) * (esymmVec k lam / esymmVec l lam) := by
      rw [← (show c ^ k / c ^ l = c ^ ((k : ℝ) - l) by
        rw [← Real.rpow_natCast c k, ← Real.rpow_natCast c l, ← Real.rpow_sub hc])]; ring
    rw [hpow, Real.mul_rpow (Real.rpow_nonneg hc.le _)
      (div_nonneg (esymmVec_pos_of_strict hlam k le_rfl).le
        (esymmVec_pos_of_strict hlam l hlk.le).le), ← Real.rpow_mul hc.le,
      mul_one_div_cancel (sub_ne_zero.mpr (Nat.cast_lt.mpr hlk).ne'), Real.rpow_one]
  refine ⟨fun lam hlam mu hmu a b ha hb hab ↦ ?_, fun lam hlam mu hmu a b ha hb hab ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos; · simpa [show b = 1 by linarith] using hmu
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · simpa [show a = 1 by linarith] using hlam
    exact (hlam.smul ha_pos).add hkN (hmu.smul hb_pos)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
    have hadd := esymm_quotient_rpow_add_ge hlk hkN (hlam.smul ha_pos) (hmu.smul hb_pos)
    rw [hscale ha_pos hlam, hscale hb_pos hmu] at hadd; simpa [smul_eq_mul] using hadd

/-- Concavity of the log-quotient $\log(\sigma_k / \sigma_l)$ on the open vector Gårding cone
$\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$. -/
theorem concaveOn_log_esymm_quotient {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N) :
    ConcaveOn ℝ {lam : Fin N → ℝ | IsStrictKAdmVec k lam}
      (fun lam ↦ Real.log (esymmVec k lam / esymmVec l lam)) := by
  have hconc := concaveOn_esymm_quotient_rpow (N := N) hlk hkN
  have hdiff_pos : (0 : ℝ) < (k : ℝ) - l := sub_pos.mpr (Nat.cast_lt.mpr hlk)
  refine ⟨hconc.1, fun lam hlam mu hmu a b ha hb hab ↦ ?_⟩
  set g : (Fin N → ℝ) → ℝ := fun x ↦ (esymmVec k x / esymmVec l x) ^ ((1 : ℝ) / (k - l))
  have hq_pos : ∀ {x : Fin N → ℝ}, IsStrictKAdmVec k x → 0 < esymmVec k x / esymmVec l x :=
    fun hx ↦ div_pos (esymmVec_pos_of_strict hx k le_rfl) (esymmVec_pos_of_strict hx l hlk.le)
  have hg_pos : ∀ {x : Fin N → ℝ}, IsStrictKAdmVec k x → 0 < g x :=
    fun hx ↦ Real.rpow_pos_of_pos (hq_pos hx) _
  have hlog_eq : ∀ {x : Fin N → ℝ}, IsStrictKAdmVec k x →
      Real.log (esymmVec k x / esymmVec l x) = ((k : ℝ) - l) * Real.log (g x) := fun hx ↦ by
    simp only [g, Real.log_rpow (hq_pos hx)]
    field_simp [hdiff_pos.ne']
  have hcomb_adm : IsStrictKAdmVec k (a • lam + b • mu) := hconc.1 hlam hmu ha hb hab
  have h1 : a * Real.log (g lam) + b * Real.log (g mu) ≤ Real.log (a * g lam + b * g mu) := by
    simpa [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.2 (hg_pos hlam) (hg_pos hmu) ha hb hab
  have hcomb_pos : 0 < a * g lam + b * g mu := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hg_pos hmu
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hg_pos hlam)) (mul_nonneg hb (hg_pos hmu).le)
  have h2 : Real.log (a * g lam + b * g mu) ≤ Real.log (g (a • lam + b • mu)) :=
    Real.log_le_log hcomb_pos (by simpa [smul_eq_mul] using hconc.2 hlam hmu ha hb hab)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, hlog_eq hlam, hlog_eq hmu, hlog_eq hcomb_adm]
  nlinarith [h1.trans h2]

end MarcusLopesConcavity

/-! ### 4. Second-Derivative Concavity Inequalities -/

section SecondDerivInequalities

/-- First directional derivative of $\sigma_k$ at $\lambda$ in direction $v$. -/
@[expose] def esymmFirstDeriv {N : ℕ} (k : ℕ) (lam v : Fin N → ℝ) : ℝ :=
  if k = 0 then 0 else ∑ p : Fin N, esymmVecErase (k - 1) lam p * v p

/-- Second directional derivative of $\sigma_k$ at $\lambda$ in direction $v$. -/
@[expose] def esymmSecondDeriv {N : ℕ} (k : ℕ) (lam v : Fin N → ℝ) : ℝ :=
  if k ≤ 1 then 0 else ∑ p : Fin N, ∑ q : Fin N, esymmErase₂ (k - 2) lam p q * v p * v q

theorem esymmFirstDeriv_def {N : ℕ} (k : ℕ) (lam v : Fin N → ℝ) :
    esymmFirstDeriv k lam v =
      if k = 0 then 0 else ∑ p : Fin N, esymmVecErase (k - 1) lam p * v p := rfl

theorem esymmSecondDeriv_def {N : ℕ} (k : ℕ) (lam v : Fin N → ℝ) :
    esymmSecondDeriv k lam v =
      if k ≤ 1 then 0 else
        ∑ p : Fin N, ∑ q : Fin N, esymmErase₂ (k - 2) lam p q * v p * v q := rfl

@[simp] theorem esymmFirstDeriv_zero {N : ℕ} (lam v : Fin N → ℝ) :
    esymmFirstDeriv 0 lam v = 0 := by simp [esymmFirstDeriv]

@[simp] theorem esymmSecondDeriv_zero {N : ℕ} (lam v : Fin N → ℝ) :
    esymmSecondDeriv 0 lam v = 0 := by simp [esymmSecondDeriv]

@[simp] theorem esymmSecondDeriv_one {N : ℕ} (lam v : Fin N → ℝ) :
    esymmSecondDeriv 1 lam v = 0 := by simp [esymmSecondDeriv]

private lemma hasDerivAt_finset_prod_line {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t from
      funext fun t ↦ Finset.prod_insert ha]
    refine ((hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (show a ∉ s.erase i from fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private lemma hasDerivAt_esymmVec_line_at {N : ℕ} (k : ℕ)
    (lam v : Fin N → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ esymmVec k (lam + t • v))
      (esymmFirstDeriv k (lam + t₀ • v) v) t₀ := by
  rw [show (fun t : ℝ ↦ esymmVec k (lam + t • v)) =
      fun t ↦ ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ r ∈ s, (lam r + t * v r) from
    funext fun t ↦ by rw [esymmVec_def]; exact Finset.sum_congr rfl fun s _ ↦
      Finset.prod_congr rfl fun r _ ↦ by simp]
  refine (HasDerivAt.fun_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin N)).powersetCard k) ↦
    hasDerivAt_finset_prod_line s (fun r t ↦ lam r + t * v r) v fun r _ ↦ by
      simpa using ((hasDerivAt_id t₀).mul_const (v r)).const_add (lam r)).congr_deriv ?_
  cases k with
  | zero => simp [esymmFirstDeriv]
  | succ m => simpa [esymmFirstDeriv, esymmVecErase_def] using
      swap_sum_powersetCard_erase (Finset.univ : Finset (Fin N)) m (fun r ↦ (lam + t₀ • v) r) v

/-- First directional derivative of $t \mapsto \sigma_k(\lambda + t v)$ at $t = 0$. -/
theorem hasDerivAt_esymmVec_line {N : ℕ} (k : ℕ) (lam v : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ ↦ esymmVec k (lam + t • v)) (esymmFirstDeriv k lam v) 0 := by
  simpa using hasDerivAt_esymmVec_line_at k lam v 0

private lemma hasDerivAt_esymmFirstDeriv_line_at {N : ℕ} (k : ℕ) (lam v : Fin N → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ esymmFirstDeriv k (lam + t • v) v)
      (esymmSecondDeriv k (lam + t₀ • v) v) t₀ := by
  rcases le_or_gt k 1 with hk1 | hk2
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos; · simpa using hasDerivAt_const t₀ (0 : ℝ)
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [show (fun t : ℝ ↦ esymmFirstDeriv 1 (lam + t • v) v) = fun _ ↦ ∑ p : Fin N, v p from
      funext fun t ↦ by simp [esymmFirstDeriv, esymmVecErase_def], esymmSecondDeriv_one]
    exact hasDerivAt_const t₀ _
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show (fun t : ℝ ↦ esymmFirstDeriv (m + 2) (lam + t • v) v) = fun t ↦ ∑ p : Fin N,
        (∑ s ∈ (Finset.univ.erase p).powersetCard (m + 1), ∏ r ∈ s, (lam r + t * v r)) * v p from
      funext fun t ↦ by simp [esymmFirstDeriv, esymmVecErase_def]]
    have hd_p : ∀ p ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun t ↦ (∑ s ∈ (Finset.univ.erase p).powersetCard (m + 1),
            ∏ r ∈ s, (lam r + t * v r)) * v p)
          ((∑ q ∈ Finset.univ.erase p, (∑ s ∈ ((Finset.univ.erase p).erase q).powersetCard m,
            ∏ r ∈ s, (lam + t₀ • v) r) * v q) * v p) t₀ := fun p _ ↦ by
      have hd_s := HasDerivAt.fun_sum fun s (_ : s ∈ (Finset.univ.erase p).powersetCard (m + 1)) ↦
        hasDerivAt_finset_prod_line s (fun r t ↦ lam r + t * v r) v fun r _ ↦ by
          simpa using ((hasDerivAt_id t₀).mul_const (v r)).const_add (lam r)
      refine (hd_s.mul_const (v p)).congr_deriv ?_
      simpa using congrArg (· * v p)
        (swap_sum_powersetCard_erase (Finset.univ.erase p) m (fun r ↦ (lam + t₀ • v) r) v)
    refine (HasDerivAt.fun_sum hd_p).congr_deriv ?_
    simp only [esymmSecondDeriv, show ¬ (m + 2 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), esymmErase₂_self,
      zero_mul, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp only [esymmErase₂_def, (Finset.mem_erase.mp hq).1.symm, ↓reduceIte]
    ring

/-- Second directional derivative of $t \mapsto \sigma_k(\lambda + t v)$ at $t = 0$. -/
theorem secondDeriv_esymmVec_line {N : ℕ} (k : ℕ) (lam v : Fin N → ℝ) :
    deriv (deriv (fun t : ℝ ↦ esymmVec k (lam + t • v))) 0 = esymmSecondDeriv k lam v := by
  rw [show deriv (fun t : ℝ ↦ esymmVec k (lam + t • v)) =
      fun t ↦ esymmFirstDeriv k (lam + t • v) v from
    funext fun t ↦ (hasDerivAt_esymmVec_line_at k lam v t).deriv]
  simpa using (hasDerivAt_esymmFirstDeriv_line_at k lam v 0).deriv

/-- Nonpositivity of the second derivative at $0$ of a $C^2$ concave function on a
neighborhood of $0$. -/
theorem second_deriv_nonpos_of_concaveOn {g : ℝ → ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ)) (hg : ConcaveOn ℝ s g)
    (hd1 : ∀ t ∈ s, DifferentiableAt ℝ g t) (hd2 : DifferentiableAt ℝ (deriv g) 0) :
    deriv (deriv g) 0 ≤ 0 := by
  have hanti : AntitoneOn (deriv g) s := hg.antitoneOn_deriv hd1
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd2.hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with t hts (ht0 : 0 < t)
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti (mem_of_mem_nhds hs) hts ht0.le))
    ht0.le

private lemma exists_ball_isStrictKAdmVec_line {N k : ℕ} (lam v : Fin N → ℝ)
    (hlam : IsStrictKAdmVec k lam) :
    ∃ r > 0, ∀ t ∈ Metric.ball (0 : ℝ) r, IsStrictKAdmVec k (lam + t • v) := by
  let S : Set ℝ := ⋂ j ∈ Finset.Icc 1 k, {t : ℝ | 0 < esymmVec j (lam + t • v)}
  have hS_open : IsOpen S := isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_esymmVec_line_at j lam v t).continuousAt)
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hS_open 0 (by
    simp only [S, Set.mem_iInter, Finset.mem_Icc, Set.mem_ofPred_eq, zero_smul, add_zero]
    exact fun j hj ↦ hlam j hj.1 hj.2)
  refine ⟨r, hr0, fun t ht j hj1 hjk ↦ ?_⟩
  have htS := hball ht; simp only [S, Set.mem_iInter, Finset.mem_Icc, Set.mem_ofPred_eq] at htS
  exact htS j ⟨hj1, hjk⟩

/-- Second-derivative concavity inequality for $\sigma_k / \sigma_l$ on
$\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$ with $\theta = 1 / (k - l)$. -/
theorem esymm_quotient_second_deriv_ineq {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) (v : Fin N → ℝ) :
    let sk := esymmVec k lam; let sl := esymmVec l lam
    let sk' := esymmFirstDeriv k lam v; let sl' := esymmFirstDeriv l lam v
    let sk'' := esymmSecondDeriv k lam v; let sl'' := esymmSecondDeriv l lam v
    let θ : ℝ := 1 / ((k : ℝ) - (l : ℝ))
    (sk' / sk - sl' / sl) * ((θ - 1) * (sk' / sk) - (θ + 1) * (sl' / sl)) ≤
      -(sk'' / sk) + (sl'' / sl) := by
  intro sk sl sk' sl' sk'' sl'' θ
  obtain ⟨r, hr0, hball⟩ := exists_ball_isStrictKAdmVec_line lam v hlam
  let fk : ℝ → ℝ := fun t ↦ esymmVec k (lam + t • v)
  let fl : ℝ → ℝ := fun t ↦ esymmVec l (lam + t • v)
  let fk' : ℝ → ℝ := fun t ↦ esymmFirstDeriv k (lam + t • v) v
  let fl' : ℝ → ℝ := fun t ↦ esymmFirstDeriv l (lam + t • v) v
  let g : ℝ → ℝ := fun t ↦ (fk t / fl t) ^ ((1 : ℝ) / (k - l))
  have hθ_eq : ((1 : ℝ) / (k - l)) = θ := rfl
  have hfk_pos : ∀ t ∈ Metric.ball (0 : ℝ) r, 0 < fk t :=
    fun t ht ↦ esymmVec_pos_of_strict (hball t ht) k le_rfl
  have hfl_pos : ∀ t ∈ Metric.ball (0 : ℝ) r, 0 < fl t :=
    fun t ht ↦ esymmVec_pos_of_strict (hball t ht) l hlk.le
  have hconc_g : ConcaveOn ℝ (Metric.ball (0 : ℝ) r) g := by
    refine ⟨convex_ball 0 r, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have heq : lam + (a * t₁ + b * t₂) • v = a • (lam + t₁ • v) + b • (lam + t₂ • v) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc lam i + (a * t₁ + b * t₂) * v i
          = (a + b) * lam i + (a * t₁ + b * t₂) * v i := by rw [hab, one_mul]
        _ = a * (lam i + t₁ * v i) + b * (lam i + t₂ * v i) := by ring
    change a * g t₁ + b * g t₂ ≤ g (a * t₁ + b * t₂)
    simpa only [g, fk, fl, heq, smul_eq_mul] using
      (concaveOn_esymm_quotient_rpow (N := N) hlk hkN).2 (hball t₁ ht₁) (hball t₂ ht₂) ha hb hab
  let u : ℝ → ℝ := fun t ↦ fk' t / fk t - fl' t / fl t
  have hg_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt g (θ * g t * u t) t := fun t ht ↦ by
    have hfk_t := hfk_pos t ht; have hfl_t := hfl_pos t ht
    have hev : (fun s ↦ fk s ^ θ * fl s ^ (-θ)) =ᶠ[𝓝 t] g := by
      filter_upwards [(Metric.isOpen_ball).mem_nhds ht] with s hs
      simp only [g, hθ_eq]
      rw [Real.div_rpow (hfk_pos s hs).le (hfl_pos s hs).le, Real.rpow_neg (hfl_pos s hs).le,
        div_eq_mul_inv]
    have hd1 : HasDerivAt (fun s ↦ fk s ^ θ) (fk' t * θ * fk t ^ (θ - 1)) t :=
      (hasDerivAt_esymmVec_line_at k lam v t).rpow_const (Or.inl hfk_t.ne')
    have hd2 : HasDerivAt (fun s ↦ fl s ^ (-θ)) (fl' t * (-θ) * fl t ^ (-θ - 1)) t :=
      (hasDerivAt_esymmVec_line_at l lam v t).rpow_const (Or.inl hfl_t.ne')
    refine ((hd1.mul hd2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hfk_pow : fk t ^ θ = fk t * fk t ^ (θ - 1) := by
      conv_lhs => rw [show θ = 1 + (θ - 1) by ring]; rw [Real.rpow_add hfk_t, Real.rpow_one]
    have hfl_pow : fl t ^ (-θ) = fl t * fl t ^ (-θ - 1) := by
      conv_lhs => rw [show -θ = 1 + (-θ - 1) by ring]; rw [Real.rpow_add hfl_t, Real.rpow_one]
    have hg_val : g t = fk t ^ θ * fl t ^ (-θ) := by
      simp only [g, hθ_eq]
      rw [Real.div_rpow hfk_t.le hfl_t.le, Real.rpow_neg hfl_t.le, div_eq_mul_inv]
    rw [hg_val, hfk_pow, hfl_pow]; simp only [u]; field_simp [hfk_t.ne', hfl_t.ne']; ring
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr0
  have hu_deriv : HasDerivAt u ((sk'' / sk - (sk' / sk) ^ 2) - (sl'' / sl - (sl' / sl) ^ 2)) 0 := by
    have hfk0 : fk 0 ≠ 0 := (hfk_pos 0 h0).ne'; have hfl0 : fl 0 ≠ 0 := (hfl_pos 0 h0).ne'
    have hdk : HasDerivAt (fun t ↦ fk' t / fk t) ((sk'' * sk - sk' * sk') / sk ^ 2) 0 := by
      have hd : HasDerivAt (fun t ↦ fk' t / fk t)
          ((esymmSecondDeriv k (lam + (0 : ℝ) • v) v * fk 0 -
            fk' 0 * esymmFirstDeriv k (lam + (0 : ℝ) • v) v) / (fk 0) ^ 2) 0 :=
        (hasDerivAt_esymmFirstDeriv_line_at k lam v 0).div
          (hasDerivAt_esymmVec_line_at k lam v 0) hfk0
      simpa only [fk, fk', sk, sk', sk'', zero_smul, add_zero] using hd
    have hdl : HasDerivAt (fun t ↦ fl' t / fl t) ((sl'' * sl - sl' * sl') / sl ^ 2) 0 := by
      have hd : HasDerivAt (fun t ↦ fl' t / fl t)
          ((esymmSecondDeriv l (lam + (0 : ℝ) • v) v * fl 0 -
            fl' 0 * esymmFirstDeriv l (lam + (0 : ℝ) • v) v) / (fl 0) ^ 2) 0 :=
        (hasDerivAt_esymmFirstDeriv_line_at l lam v 0).div
          (hasDerivAt_esymmVec_line_at l lam v 0) hfl0
      simpa only [fl, fl', sl, sl', sl'', zero_smul, add_zero] using hd
    refine (hdk.sub hdl).congr_deriv ?_; field_simp [hfk0, hfl0]
  have hderiv_g_ev : (fun t ↦ (θ * g t) * u t) =ᶠ[𝓝 (0 : ℝ)] deriv g := by
    filter_upwards [(Metric.isOpen_ball).mem_nhds h0] with t ht; exact (hg_deriv t ht).deriv.symm
  have hg2_deriv : HasDerivAt (deriv g) (θ * (θ * g 0 * u 0) * u 0 +
      θ * g 0 * ((sk'' / sk - (sk' / sk) ^ 2) - (sl'' / sl - (sl' / sl) ^ 2))) 0 :=
    ((((hg_deriv 0 h0).const_mul θ).mul hu_deriv).congr_of_eventuallyEq
      hderiv_g_ev.symm).congr_deriv (by ring)
  have hnonpos := second_deriv_nonpos_of_concaveOn ((Metric.isOpen_ball).mem_nhds h0) hconc_g
    (fun t ht ↦ (hg_deriv t ht).differentiableAt) hg2_deriv.differentiableAt
  rw [hg2_deriv.deriv] at hnonpos
  have hg0_pos : 0 < g 0 := by
    simp only [g, hθ_eq]; exact Real.rpow_pos_of_pos (div_pos (hfk_pos 0 h0) (hfl_pos 0 h0)) _
  have hθ_pos : 0 < θ := div_pos zero_lt_one (sub_pos.mpr (Nat.cast_lt.mpr hlk))
  have hquad : θ * (u 0) ^ 2 + ((sk'' / sk - (sk' / sk) ^ 2) - (sl'' / sl - (sl' / sl) ^ 2)) ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith [hnonpos]) (mul_pos hθ_pos hg0_pos)
  rw [show u 0 = sk' / sk - sl' / sl by simp [u, fk, fl, fk', fl', sk, sl, sk', sl']] at hquad
  linarith

/-- Second-derivative log-quotient concavity inequality on $\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$:
$\sigma_k'' / \sigma_k - (\sigma_k' / \sigma_k)^2 \le
\sigma_l'' / \sigma_l - (\sigma_l' / \sigma_l)^2$. -/
theorem esymm_log_quotient_second_deriv_ineq {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) (v : Fin N → ℝ) :
    let sk := esymmVec k lam; let sl := esymmVec l lam
    let sk' := esymmFirstDeriv k lam v; let sl' := esymmFirstDeriv l lam v
    let sk'' := esymmSecondDeriv k lam v; let sl'' := esymmSecondDeriv l lam v
    sk'' / sk - (sk' / sk) ^ 2 ≤ sl'' / sl - (sl' / sl) ^ 2 := by
  intro sk sl sk' sl' sk'' sl''
  have hineq := esymm_quotient_second_deriv_ineq hlk hkN hlam v; dsimp only at hineq
  have hθ_pos : (0 : ℝ) < 1 / ((k : ℝ) - (l : ℝ)) :=
    div_pos zero_lt_one (sub_pos.mpr (Nat.cast_lt.mpr hlk))
  nlinarith [mul_nonneg hθ_pos.le (sq_nonneg (sk' / sk - sl' / sl))]

/-- Decoupled $\delta$-parameter second-derivative concavity inequality for
$0 \le l < k \le N$, $\lambda \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$, and any $\delta > 0$. -/
theorem esymm_quotient_second_deriv_ineq_delta {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) (v : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let sk := esymmVec k lam; let sl := esymmVec l lam
    let sk' := esymmFirstDeriv k lam v; let sl' := esymmFirstDeriv l lam v
    let sk'' := esymmSecondDeriv k lam v; let sl'' := esymmSecondDeriv l lam v
    let θ : ℝ := 1 / ((k : ℝ) - (l : ℝ))
    sk * (θ + 1 - δ * θ) * (sl' / sl) ^ 2 - (sk / sl) * sl'' ≤
      -sk'' + (1 - θ + θ / δ) * (sk' ^ 2 / sk) := by
  intro sk sl sk' sl' sk'' sl'' θ
  have hineq := esymm_quotient_second_deriv_ineq hlk hkN hlam v; dsimp only at hineq
  set a : ℝ := sk' / sk; set b : ℝ := sl' / sl
  have hsk_pos := esymmVec_pos_of_strict hlam k le_rfl
  have hsl_pos := esymmVec_pos_of_strict hlam l hlk.le
  have hθ_pos : 0 < θ := div_pos zero_lt_one (sub_pos.mpr (Nat.cast_lt.mpr hlk))
  have hsq : 0 ≤ (θ / δ) * (a - δ * b) ^ 2 := mul_nonneg (div_nonneg hθ_pos.le hδ.le) (sq_nonneg _)
  have hdec : (θ / δ) * (a - δ * b) ^ 2 = (θ / δ) * a ^ 2 - 2 * θ * a * b + δ * θ * b ^ 2 := by
    field_simp [hδ.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left ((by linarith [hsq, hdec] :
    (θ + 1 - δ * θ) * b ^ 2 - (1 - θ + θ / δ) * a ^ 2 ≤
      (a - b) * ((θ - 1) * a - (θ + 1) * b)).trans hineq) hsk_pos.le
  have hL : sk * ((θ + 1 - δ * θ) * b ^ 2 - (1 - θ + θ / δ) * a ^ 2) =
      sk * (θ + 1 - δ * θ) * (sl' / sl) ^ 2 - (1 - θ + θ / δ) * (sk' ^ 2 / sk) := by
    simp only [a, b, sk, sl]; field_simp [hsk_pos.ne']
  have hR : sk * (-(sk'' / sk) + (sl'' / sl)) = -sk'' + (sk / sl) * sl'' := by
    simp only [sk, sl]; field_simp [hsk_pos.ne', hsl_pos.ne']
  rw [hL, hR] at hmul; linarith

/-- Specialization ($l = 0$) of the second-derivative concavity inequality:
$-\sigma_k'' + (1 - 1 / k) (\sigma_k' ^ 2 / \sigma_k) \ge 0$. -/
theorem esymm_rpow_second_deriv_ineq {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) (v : Fin N → ℝ) :
    0 ≤ -esymmSecondDeriv k lam v + (1 - 1 / (k : ℝ)) *
      (esymmFirstDeriv k lam v ^ 2 / esymmVec k lam) := by
  have hineq := esymm_quotient_second_deriv_ineq (l := 0) hk1 hkN hlam v
  simp only [esymmVec_zero, esymmFirstDeriv_zero, esymmSecondDeriv_zero,
    Nat.cast_zero, sub_zero, zero_div, mul_zero, add_zero] at hineq
  have hsk_pos := esymmVec_pos_of_strict hlam k le_rfl
  have hmul := mul_le_mul_of_nonneg_left hineq hsk_pos.le
  have hL : esymmVec k lam *
      ((esymmFirstDeriv k lam v / esymmVec k lam) * ((1 / (k : ℝ) - 1) *
        (esymmFirstDeriv k lam v / esymmVec k lam))) =
      -(1 - 1 / (k : ℝ)) * (esymmFirstDeriv k lam v ^ 2 / esymmVec k lam) := by
    field_simp [hsk_pos.ne']; ring
  have hR : esymmVec k lam * -(esymmSecondDeriv k lam v / esymmVec k lam) =
      -esymmSecondDeriv k lam v := by field_simp [hsk_pos.ne']
  rw [hL, hR] at hmul; linarith

end SecondDerivInequalities

/-! ### 5. Newton–Maclaurin Log-Concavity Interpolation -/
section NewtonInterpolation

private lemma esymmVec_norm_pos {N k : ℕ} (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmVec k lam) {j : ℕ} (hj : j ≤ k) :
    0 < esymmVec j lam / (Nat.choose N j : ℝ) :=
  div_pos (esymmVec_pos_of_strict hlam j hj) (Nat.cast_pos.mpr (Nat.choose_pos (hj.trans hkN)))

private lemma esymmVec_norm_ratio_anti {N k : ℕ} (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmVec k lam) :
    ∀ {a b : ℕ}, a ≤ b → b + 1 ≤ k →
      (esymmVec (b + 1) lam / (Nat.choose N (b + 1) : ℝ)) /
          (esymmVec b lam / (Nat.choose N b : ℝ)) ≤
        (esymmVec (a + 1) lam / (Nat.choose N (a + 1) : ℝ)) /
          (esymmVec a lam / (Nat.choose N a : ℝ)) := by
  let p : ℕ → ℝ := fun j ↦ esymmVec j lam / (Nat.choose N j : ℝ)
  have hstep : ∀ j : ℕ, j + 2 ≤ k → p (j + 2) / p (j + 1) ≤ p (j + 1) / p j := fun j hj ↦ by
    rw [div_le_div_iff₀ (esymmVec_norm_pos hkN hlam (by omega))
      (esymmVec_norm_pos hkN hlam (by omega))]
    have hnewt := TauCeti.PDE.newton_ineq_esymm (j := j + 1) (by omega) (by omega) lam
    change p j * p (j + 2) ≤ p (j + 1) ^ 2 at hnewt
    linarith [sq (p (j + 1))]
  have hdesc : ∀ a d : ℕ, a + d + 1 ≤ k → p (a + d + 1) / p (a + d) ≤ p (a + 1) / p a :=
    fun a d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (hstep (a + d) (by omega)).trans (ih (by omega))
  intro a b hab hbk
  simpa [Nat.add_sub_of_le hab] using hdesc a (b - a) (by omega)

/-- **Newton–Maclaurin log-concavity interpolation** on $\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$:
setting $p_j := \sigma_j(\lambda) / \binom{N}{j}$, for all $0 \le r \le s \le t \le k \le N$ one
has $p_r^{t - s} p_t^{s - r} \le p_s^{t - r}$. -/
theorem esymmVec_norm_interp_pow_ge {N k r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (htk : t ≤ k)
    (hkN : k ≤ N) {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) :
    (esymmVec r lam / (Nat.choose N r : ℝ)) ^ (t - s) *
        (esymmVec t lam / (Nat.choose N t : ℝ)) ^ (s - r) ≤
      (esymmVec s lam / (Nat.choose N s : ℝ)) ^ (t - r) := by
  let p : ℕ → ℝ := fun j ↦ esymmVec j lam / (Nat.choose N j : ℝ)
  have hp_pos : ∀ j ≤ k, 0 < p j := fun j hj ↦ esymmVec_norm_pos hkN hlam hj
  rcases eq_or_lt_of_le hrs with rfl | hrs_lt
  · simp
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  have hts_le : p t / p s ≤ (p s / p (s - 1)) ^ (t - s) := by
    have hprod : ∀ d : ℕ, s + d ≤ t → p (s + d) / p s ≤ (p s / p (s - 1)) ^ d := fun d ↦ by
      induction d with
      | zero => intro _; simp [div_self (hp_pos s (by omega)).ne']
      | succ d ih =>
        intro hd
        have hrat : p (s + d + 1) / p (s + d) ≤ p s / p (s - 1) := by
          simpa [show s - 1 + 1 = s by omega] using
            esymmVec_norm_ratio_anti hkN hlam (a := s - 1) (b := s + d) (by omega) (by omega)
        have hpos_sd := hp_pos (s + d) (by omega)
        have hpos_s := hp_pos s (by omega)
        calc p (s + (d + 1)) / p s
            = (p (s + d) / p s) * (p (s + d + 1) / p (s + d)) := by
              rw [show s + (d + 1) = s + d + 1 by omega]; field_simp [hpos_sd.ne', hpos_s.ne']
          _ ≤ (p s / p (s - 1)) ^ d * (p s / p (s - 1)) :=
              mul_le_mul (ih (by omega)) hrat
                (div_nonneg (hp_pos (s + d + 1) (by omega)).le hpos_sd.le)
                (pow_nonneg (div_nonneg hpos_s.le (hp_pos (s - 1) (by omega)).le) d)
          _ = (p s / p (s - 1)) ^ (d + 1) := (pow_succ _ d).symm
    simpa [Nat.add_sub_of_le hst] using hprod (t - s) (by omega)
  have hsr_ge : (p s / p (s - 1)) ^ (s - r) ≤ p s / p r := by
    have hprod : ∀ d : ℕ, r + d ≤ s → (p s / p (s - 1)) ^ d ≤ p (r + d) / p r := fun d ↦ by
      induction d with
      | zero => intro _; simp [div_self (hp_pos r (by omega)).ne']
      | succ d ih =>
        intro hd
        have hrat : p s / p (s - 1) ≤ p (r + d + 1) / p (r + d) := by
          simpa [show s - 1 + 1 = s by omega] using
            esymmVec_norm_ratio_anti hkN hlam (a := r + d) (b := s - 1) (by omega) (by omega)
        have hpos_rd := hp_pos (r + d) (by omega)
        have hpos_r := hp_pos r (by omega)
        calc (p s / p (s - 1)) ^ (d + 1)
            = (p s / p (s - 1)) ^ d * (p s / p (s - 1)) := pow_succ _ d
          _ ≤ (p (r + d) / p r) * (p (r + d + 1) / p (r + d)) :=
              mul_le_mul (ih (by omega)) hrat
                (div_nonneg (hp_pos s (by omega)).le (hp_pos (s - 1) (by omega)).le)
                (div_nonneg hpos_rd.le hpos_r.le)
          _ = p (r + (d + 1)) / p r := by
              rw [show r + (d + 1) = r + d + 1 by omega]; field_simp [hpos_rd.ne', hpos_r.ne']
    simpa [Nat.add_sub_of_le hrs] using hprod (s - r) (by omega)
  have hdiv : (p t / p s) ^ (s - r) ≤ (p s / p r) ^ (t - s) := calc
    (p t / p s) ^ (s - r)
        ≤ ((p s / p (s - 1)) ^ (t - s)) ^ (s - r) :=
          pow_le_pow_left₀ (div_nonneg (hp_pos t (by omega)).le (hp_pos s (by omega)).le) hts_le _
    _ = ((p s / p (s - 1)) ^ (s - r)) ^ (t - s) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (p s / p r) ^ (t - s) :=
          pow_le_pow_left₀ (pow_nonneg (div_nonneg (hp_pos s (by omega)).le
            (hp_pos (s - 1) (by omega)).le) _) hsr_ge _
  rw [div_pow (p t) (p s) (s - r), div_pow (p s) (p r) (t - s),
    div_le_div_iff₀ (pow_pos (hp_pos s (by omega)) _)
    (pow_pos (hp_pos r (by omega)) _)] at hdiv
  have hexp : p s ^ (t - s) * p s ^ (s - r) = p s ^ (t - r) := by
    rw [← pow_add, show (t - s) + (s - r) = t - r by omega]
  rw [mul_comm (p t ^ (s - r)) (p r ^ (t - s)), hexp] at hdiv
  exact hdiv

/-- **Maclaurin monotonicity** on $\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$: for
$1 \le l \le m \le k \le N$,
$(\sigma_m(\lambda) / \binom{N}{m})^{1/m} \le (\sigma_l(\lambda) / \binom{N}{l})^{1/l}$. -/
theorem esymmVec_norm_rpow_anti {N k l m : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) (hmk : m ≤ k)
    (hkN : k ≤ N) {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) :
    (esymmVec m lam / (Nat.choose N m : ℝ)) ^ ((1 : ℝ) / m) ≤
      (esymmVec l lam / (Nat.choose N l : ℝ)) ^ ((1 : ℝ) / l) := by
  let p : ℕ → ℝ := fun j ↦ esymmVec j lam / (Nat.choose N j : ℝ)
  have hpm : 0 < p m := esymmVec_norm_pos hkN hlam hmk
  have hpl : 0 < p l := esymmVec_norm_pos hkN hlam (hlm.trans hmk)
  have hinterp := esymmVec_norm_interp_pow_ge (r := 0) (s := l) (t := m)
    (Nat.zero_le l) hlm hmk hkN hlam
  simp only [esymmVec_zero, Nat.choose_zero_right, Nat.cast_one, div_one, one_pow, one_mul,
    Nat.sub_zero] at hinterp
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hl1.trans hlm)
  have hrpow := Real.rpow_le_rpow (pow_nonneg hpm.le l) hinterp
    (one_div_pos.mpr (mul_pos hl_pos hm_pos)).le
  rwa [← Real.rpow_natCast (p m) l, ← Real.rpow_mul hpm.le,
    ← Real.rpow_natCast (p l) m, ← Real.rpow_mul hpl.le,
    show (l : ℝ) * (1 / ((l : ℝ) * (m : ℝ))) = 1 / (m : ℝ) by field_simp [hl_pos.ne', hm_pos.ne'],
    show (m : ℝ) * (1 / ((l : ℝ) * (m : ℝ))) = 1 / (l : ℝ) by field_simp [hl_pos.ne', hm_pos.ne']]
    at hrpow

/-- **Normalized quotient monotonicity** on $\Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$: for
$0 \le r < s < t \le k \le N$,
$(p_t / p_s)^{1 / (t - s)} \le (p_s / p_r)^{1 / (s - r)}$. -/
theorem esymmVec_norm_quotient_rpow_le {N k r s t : ℕ} (hrs : r < s) (hst : s < t) (htk : t ≤ k)
    (hkN : k ≤ N) {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) :
    let p : ℕ → ℝ := fun j ↦ esymmVec j lam / (Nat.choose N j : ℝ)
    (p t / p s) ^ ((1 : ℝ) / ((t : ℝ) - s)) ≤ (p s / p r) ^ ((1 : ℝ) / ((s : ℝ) - r)) := by
  intro p
  have hpr : 0 < p r := esymmVec_norm_pos hkN hlam (by omega)
  have hps : 0 < p s := esymmVec_norm_pos hkN hlam (by omega)
  have hpt : 0 < p t := esymmVec_norm_pos hkN hlam (by omega)
  have hinterp := esymmVec_norm_interp_pow_ge hrs.le hst.le htk hkN hlam
  have hdiv : (p t / p s) ^ (s - r) ≤ (p s / p r) ^ (t - s) := by
    rw [div_pow (p t) (p s) (s - r), div_pow (p s) (p r) (t - s),
      div_le_div_iff₀ (pow_pos hps _) (pow_pos hpr _)]
    have hexp : p s ^ (t - s) * p s ^ (s - r) = p s ^ (t - r) := by
      rw [← pow_add, show (t - s) + (s - r) = t - r by omega]
    rwa [mul_comm (p t ^ (s - r)) (p r ^ (t - s)), hexp]
  have hsr_pos : (0 : ℝ) < (s : ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hrs)
  have hts_pos : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr (Nat.cast_lt.mpr hst)
  have hrpow := Real.rpow_le_rpow (pow_nonneg (div_nonneg hpt.le hps.le) _) hdiv
    (one_div_pos.mpr (mul_pos hsr_pos hts_pos)).le
  rwa [← Real.rpow_natCast (p t / p s) (s - r), ← Real.rpow_mul (div_nonneg hpt.le hps.le),
    ← Real.rpow_natCast (p s / p r) (t - s), ← Real.rpow_mul (div_nonneg hps.le hpr.le),
    Nat.cast_sub hrs.le, Nat.cast_sub hst.le,
    show ((s : ℝ) - r) * (1 / (((s : ℝ) - r) * ((t : ℝ) - s))) = 1 / ((t : ℝ) - s) by
      field_simp [hsr_pos.ne', hts_pos.ne'],
    show ((t : ℝ) - s) * (1 / (((s : ℝ) - r) * ((t : ℝ) - s))) = 1 / ((s : ℝ) - r) by
      field_simp [hsr_pos.ne', hts_pos.ne']] at hrpow

private lemma esymmVec_log_concave_step {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) (lam : Fin N → ℝ) :
    esymmVec (j - 1) lam * esymmVec (j + 1) lam ≤ esymmVec j lam ^ 2 := by
  have hnewt := TauCeti.PDE.newton_ineq_esymm hj1 hjN lam
  have hc1 : (Nat.choose N (j - 1) : ℝ) * (Nat.choose N (j + 1) : ℝ) ≤
      (Nat.choose N j : ℝ) ^ 2 := by
    have h1 : Nat.choose N (j - 1) * (N - (j - 1)) = Nat.choose N j * j := by
      have h := Nat.choose_succ_right_eq N (j - 1); rw [Nat.sub_add_cancel hj1] at h; exact h.symm
    exact_mod_cast Nat.le_of_mul_le_mul_right (calc
      Nat.choose N (j - 1) * Nat.choose N (j + 1) * ((N - (j - 1)) * (j + 1))
          = (Nat.choose N (j - 1) * (N - (j - 1))) * (Nat.choose N (j + 1) * (j + 1)) := by ring
        _ = (Nat.choose N j) ^ 2 * (j * (N - j)) := by
            rw [h1, Nat.choose_succ_right_eq N j]; ring
        _ ≤ (Nat.choose N j) ^ 2 * ((j + 1) * (N - (j - 1))) := Nat.mul_le_mul_left _
            (Nat.mul_le_mul (Nat.le_succ j) (Nat.sub_le_sub_left (Nat.pred_le j) N))
        _ = (Nat.choose N j) ^ 2 * ((N - (j - 1)) * (j + 1)) := by ring)
      (Nat.mul_pos (by omega) (Nat.succ_pos j))
  have hp1 : (0 : ℝ) < Nat.choose N (j - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp2 : (0 : ℝ) < Nat.choose N j := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp3 : (0 : ℝ) < Nat.choose N (j + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmul := mul_le_mul hnewt hc1 (mul_pos hp1 hp3).le (sq_nonneg _)
  change (esymmVec (j - 1) lam / (Nat.choose N (j - 1) : ℝ)) *
      (esymmVec (j + 1) lam / (Nat.choose N (j + 1) : ℝ)) *
      ((Nat.choose N (j - 1) : ℝ) * (Nat.choose N (j + 1) : ℝ)) ≤
    (esymmVec j lam / (Nat.choose N j : ℝ)) ^ 2 * (Nat.choose N j : ℝ) ^ 2 at hmul
  rwa [show (esymmVec (j - 1) lam / (Nat.choose N (j - 1) : ℝ)) *
        (esymmVec (j + 1) lam / (Nat.choose N (j + 1) : ℝ)) *
        ((Nat.choose N (j - 1) : ℝ) * (Nat.choose N (j + 1) : ℝ)) =
        esymmVec (j - 1) lam * esymmVec (j + 1) lam by field_simp [hp1.ne', hp3.ne'],
    show (esymmVec j lam / (Nat.choose N j : ℝ)) ^ 2 *
        (Nat.choose N j : ℝ) ^ 2 = esymmVec j lam ^ 2 by field_simp [hp2.ne']] at hmul

/-- **Unnormalized Newton–Maclaurin interpolation**: for $2 \le k \le N$ and
$\lambda \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$,
$\sigma_1(\lambda)^{1/(k-1)} \sigma_k(\lambda)^{(k-2)/(k-1)} \le \sigma_{k-1}(\lambda)$. -/
theorem esymm_pred_ge_rpow_one_mul_self {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) :
    (esymmVec 1 lam) ^ ((1 : ℝ) / ((k : ℝ) - 1)) *
        (esymmVec k lam) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) ≤
      esymmVec (k - 1) lam := by
  let S : ℕ → ℝ := fun j ↦ esymmVec j lam
  have hS_pos : ∀ j ≤ k, 0 < S j := fun j hj ↦ esymmVec_pos_of_strict hlam j hj
  have hratio_anti : ∀ j : ℕ, 1 ≤ j → j < k - 1 →
      S (j + 2) / S (j + 1) ≤ S (j + 1) / S j := fun j hj1 hjk ↦ by
    rw [div_le_div_iff₀ (hS_pos (j + 1) (by omega)) (hS_pos j (by omega))]
    have hlog := esymmVec_log_concave_step (j := j + 1) (by omega) (by omega) lam
    change S j * S (j + 2) ≤ S (j + 1) ^ 2 at hlog; linarith [sq (S (j + 1))]
  have hratio_le : ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 → S k / S (k - 1) ≤ S (m + 1) / S m :=
    fun m hm1 hmk ↦ by
      have hdesc : ∀ d : ℕ, m + d ≤ k - 1 → S (m + d + 1) / S (m + d) ≤ S (m + 1) / S m :=
        fun d ↦ by induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd; exact (hratio_anti (m + d) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le hmk, show k - 1 + 1 = k by omega] using hdesc (k - 1 - m) (by omega)
  have hpow_le : (S k / S (k - 1)) ^ (k - 2) ≤ S (k - 1) / S 1 := by
    have hstep : ∀ d : ℕ, 1 + d ≤ k - 1 → (S k / S (k - 1)) ^ d ≤ S (1 + d) / S 1 := fun d ↦ by
      induction d with
      | zero => intro _; simp [div_self (hS_pos 1 (by omega)).ne']
      | succ d ih =>
        intro hd; have hpos_d := hS_pos (1 + d) (by omega); have hpos_1 := hS_pos 1 (by omega)
        calc (S k / S (k - 1)) ^ (d + 1) = (S k / S (k - 1)) ^ d * (S k / S (k - 1)) := pow_succ _ d
          _ ≤ (S (1 + d) / S 1) * (S (1 + d + 1) / S (1 + d)) := mul_le_mul (ih (by omega))
              (hratio_le (1 + d) (by omega) (by omega)) (div_nonneg (hS_pos k le_rfl).le
                (hS_pos (k - 1) (by omega)).le) (div_nonneg hpos_d.le hpos_1.le)
          _ = S (1 + (d + 1)) / S 1 := by
              rw [show 1 + (d + 1) = 1 + d + 1 by omega]; field_simp [hpos_d.ne', hpos_1.ne']
    simpa [show 1 + (k - 2) = k - 1 by omega] using hstep (k - 2) (by omega)
  have hS1_pos := hS_pos 1 (by omega); have hSk_pos := hS_pos k le_rfl
  have hSk1_pos := hS_pos (k - 1) (by omega)
  have hpow_mul : S 1 * S k ^ (k - 2) ≤ S (k - 1) ^ (k - 1) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hSk1_pos (k - 2)) hS1_pos] at hpow_le
    nlinarith [hpow_le, show S (k - 1) * S (k - 1) ^ (k - 2) = S (k - 1) ^ (k - 1) by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']]
  have hk2_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hrpow := Real.rpow_le_rpow (mul_nonneg hS1_pos.le (pow_nonneg hSk_pos.le (k - 2)))
    hpow_mul (one_div_pos.mpr hk1_pos).le
  rwa [Real.mul_rpow hS1_pos.le (pow_nonneg hSk_pos.le (k - 2)), ← Real.rpow_natCast (S k) (k - 2),
    ← Real.rpow_mul hSk_pos.le, ← Real.rpow_natCast (S (k - 1)) (k - 1),
    ← Real.rpow_mul hSk1_pos.le,
    show ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 by rw [Nat.cast_sub hk2]; norm_num,
    show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num,
    mul_one_div_cancel hk1_pos.ne', Real.rpow_one, mul_one_div] at hrpow

end NewtonInterpolation

/-! ### 6. Sum Hessian Specialization via the $(N + 1)$-Dimensional Lift -/
section SumHessianSpecialization

/-- First directional derivative of $\tilde{S}_k(\alpha; \lambda)$ in direction $v$. -/
@[expose] def sumHessianFirstDeriv {N : ℕ} (k : ℕ) (α : ℝ) (lam v : Fin N → ℝ) : ℝ :=
  if k = 0 then 0 else ∑ p : Fin N, sumHessianVecErase (k - 1) α lam p * v p

/-- Second directional derivative of $\tilde{S}_k(\alpha; \lambda)$ in direction $v$. -/
@[expose] def sumHessianSecondDeriv {N : ℕ} (k : ℕ) (α : ℝ) (lam v : Fin N → ℝ) : ℝ :=
  if k ≤ 1 then 0 else ∑ p : Fin N, ∑ q : Fin N, sumHessianVecErase₂ (k - 2) α lam p q * v p * v q

theorem sumHessianFirstDeriv_def {N : ℕ} (k : ℕ) (α : ℝ) (lam v : Fin N → ℝ) :
    sumHessianFirstDeriv k α lam v =
      if k = 0 then 0 else ∑ p : Fin N, sumHessianVecErase (k - 1) α lam p * v p := rfl

theorem sumHessianSecondDeriv_def {N : ℕ} (k : ℕ) (α : ℝ) (lam v : Fin N → ℝ) :
    sumHessianSecondDeriv k α lam v = if k ≤ 1 then 0 else
      ∑ p : Fin N, ∑ q : Fin N, sumHessianVecErase₂ (k - 2) α lam p q * v p * v q := rfl

@[simp] theorem sumHessianFirstDeriv_zero {N : ℕ} (α : ℝ) (lam v : Fin N → ℝ) :
    sumHessianFirstDeriv 0 α lam v = 0 := by simp [sumHessianFirstDeriv]

@[simp] theorem sumHessianSecondDeriv_zero {N : ℕ} (α : ℝ) (lam v : Fin N → ℝ) :
    sumHessianSecondDeriv 0 α lam v = 0 := by simp [sumHessianSecondDeriv]

@[simp] theorem sumHessianSecondDeriv_one {N : ℕ} (α : ℝ) (lam v : Fin N → ℝ) :
    sumHessianSecondDeriv 1 α lam v = 0 := by simp [sumHessianSecondDeriv]

private lemma esymmErase₂_appendCoord_castSucc {N : ℕ} (m : ℕ) (α : ℝ) (lam : Fin N → ℝ)
    {p q : Fin N} (hpq : p ≠ q) :
    esymmErase₂ m (appendCoord α lam) p.castSucc q.castSucc = sumHessianVecErase₂ m α lam p q := by
  have hne : p.castSucc ≠ q.castSucc := fun h ↦ hpq (Fin.castSucc_injective _ h)
  induction m with
  | zero => simp [esymmErase₂_def, sumHessianVecErase₂_def, hpq, hne]
  | succ m ih =>
    have h1 := esymmErase_succ_eq_mul_add_erase₂ m (appendCoord α lam) hne
    rw [esymmErase_appendCoord_castSucc, sumHessianVecErase_succ, appendCoord_castSucc, ih,
      esymmErase_succ_eq_mul_add_erase₂ m lam hpq] at h1
    rw [sumHessianVecErase₂_succ]
    rcases m with _ | m
    · simp only [esymmErase₂_def, hpq, ↓reduceIte, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty, sumHessianVecErase₂_def, zero_add] at h1 ⊢
      rw [show TauCeti.PDE.esymmErase 0 lam p = 1 by
        simpa [sumHessianVecErase_def] using sumHessianVecErase_zero α lam p] at h1; linarith
    · rw [esymmErase_succ_eq_mul_add_erase₂ m lam hpq, sumHessianVecErase₂_succ] at h1; linarith

private lemma esymmFirstDeriv_appendCoord {N : ℕ} (k : ℕ) (α : ℝ) (lam v : Fin N → ℝ) :
    esymmFirstDeriv k (appendCoord α lam) (Fin.snoc v 0) = sumHessianFirstDeriv k α lam v := by
  by_cases hk : k = 0; · subst hk; simp
  · simp only [esymmFirstDeriv, sumHessianFirstDeriv, hk, ↓reduceIte, Fin.sum_univ_castSucc,
      Fin.snoc_last, mul_zero, add_zero, Fin.snoc_castSucc]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show esymmVecErase (k - 1) (appendCoord α lam) p.castSucc =
        sumHessianVecErase (k - 1) α lam p from esymmErase_appendCoord_castSucc (k - 1) α lam p]

private lemma esymmSecondDeriv_appendCoord {N : ℕ} (k : ℕ) (α : ℝ) (lam v : Fin N → ℝ) :
    esymmSecondDeriv k (appendCoord α lam) (Fin.snoc v 0) = sumHessianSecondDeriv k α lam v := by
  by_cases hk : k ≤ 1; · simp [esymmSecondDeriv, sumHessianSecondDeriv, hk]
  · simp only [esymmSecondDeriv, sumHessianSecondDeriv, hk, ↓reduceIte, Fin.sum_univ_castSucc,
      Fin.snoc_last, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.snoc_castSucc]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p = q; · subst hpq; simp
    · rw [esymmErase₂_appendCoord_castSucc (k - 2) α lam hpq]

private lemma appendCoord_comb {N : ℕ} (α : ℝ) (lam mu : Fin N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    appendCoord α (a • lam + b • mu) = a • appendCoord α lam + b • appendCoord α mu := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ by simp) i
  simp only [appendCoord_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc α = (a + b) * α := by rw [hab, one_mul]
    _ = a * α + b * α := by ring

/-- Concavity of $(\tilde{S}_k / \tilde{S}_l)^{1/(k - l)}$ on $\tilde{\Gamma}_k(\alpha)$. -/
theorem concaveOn_sumHessianVec_quotient_rpow {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) :
    ConcaveOn ℝ {lam : Fin N → ℝ | IsSumHessianAdmVec k α lam}
      (fun lam ↦ (sumHessianVec k α lam / sumHessianVec l α lam) ^ ((1 : ℝ) / (k - l))) := by
  have hconc := concaveOn_esymm_quotient_rpow (N := N + 1) hlk (by omega)
  refine ⟨fun lam hlam mu hmu a b ha hb hab ↦ ?_, fun lam hlam mu hmu a b ha hb hab ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα,
      appendCoord_comb α lam mu hab]
    exact hconc.1 ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα lam).mp hlam)
      ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα mu).mp hmu) ha hb hab
  · simpa only [← appendCoord_comb α lam mu hab, esymmVec_appendCoord] using
      hconc.2 ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα lam).mp hlam)
        ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα mu).mp hmu) ha hb hab

/-- Concavity of the Sum Hessian log-quotient $\log(\tilde{S}_k / \tilde{S}_l)$ on
$\tilde{\Gamma}_k(\alpha)$. -/
theorem concaveOn_log_sumHessianVec_quotient {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) :
    ConcaveOn ℝ {lam : Fin N → ℝ | IsSumHessianAdmVec k α lam}
      (fun lam ↦ Real.log (sumHessianVec k α lam / sumHessianVec l α lam)) := by
  have hconc := concaveOn_log_esymm_quotient (N := N + 1) hlk (by omega)
  refine ⟨fun lam hlam mu hmu a b ha hb hab ↦ ?_, fun lam hlam mu hmu a b ha hb hab ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα,
      appendCoord_comb α lam mu hab]
    exact hconc.1 ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα lam).mp hlam)
      ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα mu).mp hmu) ha hb hab
  · simpa only [← appendCoord_comb α lam mu hab, esymmVec_appendCoord] using
      hconc.2 ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα lam).mp hlam)
        ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα mu).mp hmu) ha hb hab

/-- Second-derivative quotient concavity inequality for Sum Hessian operators on
$\tilde{\Gamma}_k(\alpha)$. -/
theorem sumHessian_quotient_second_deriv_ineq {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ} (hlam : IsSumHessianAdmVec k α lam) (v : Fin N → ℝ) :
    let sk := sumHessianVec k α lam; let sl := sumHessianVec l α lam
    let sk' := sumHessianFirstDeriv k α lam v; let sl' := sumHessianFirstDeriv l α lam v
    let sk'' := sumHessianSecondDeriv k α lam v; let sl'' := sumHessianSecondDeriv l α lam v
    let θ : ℝ := 1 / ((k : ℝ) - (l : ℝ))
    (sk' / sk - sl' / sl) * ((θ - 1) * (sk' / sk) - (θ + 1) * (sl' / sl)) ≤
      -(sk'' / sk) + (sl'' / sl) := by
  simpa only [esymmVec_appendCoord, esymmFirstDeriv_appendCoord, esymmSecondDeriv_appendCoord]
    using esymm_quotient_second_deriv_ineq hlk (by omega)
      ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα lam).mp hlam) (Fin.snoc v 0)

/-- Second-derivative log-quotient concavity inequality for Sum Hessian operators on
$\tilde{\Gamma}_k(\alpha)$. -/
theorem sumHessian_log_quotient_second_deriv_ineq {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ} (hlam : IsSumHessianAdmVec k α lam) (v : Fin N → ℝ) :
    let sk := sumHessianVec k α lam; let sl := sumHessianVec l α lam
    let sk' := sumHessianFirstDeriv k α lam v; let sl' := sumHessianFirstDeriv l α lam v
    let sk'' := sumHessianSecondDeriv k α lam v; let sl'' := sumHessianSecondDeriv l α lam v
    sk'' / sk - (sk' / sk) ^ 2 ≤ sl'' / sl - (sl' / sl) ^ 2 := by
  simpa only [esymmVec_appendCoord, esymmFirstDeriv_appendCoord, esymmSecondDeriv_appendCoord]
    using esymm_log_quotient_second_deriv_ineq hlk (by omega)
      ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα lam).mp hlam) (Fin.snoc v 0)

/-- Decoupled $\delta$-parameter second-derivative concavity inequality for Sum Hessian operators
on $\tilde{\Gamma}_k(\alpha)$ for any $\delta > 0$. -/
theorem sumHessian_quotient_second_deriv_ineq_delta {N k l : ℕ} (hlk : l < k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ} (hlam : IsSumHessianAdmVec k α lam)
    (v : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let sk := sumHessianVec k α lam; let sl := sumHessianVec l α lam
    let sk' := sumHessianFirstDeriv k α lam v; let sl' := sumHessianFirstDeriv l α lam v
    let sk'' := sumHessianSecondDeriv k α lam v; let sl'' := sumHessianSecondDeriv l α lam v
    let θ : ℝ := 1 / ((k : ℝ) - (l : ℝ))
    sk * (θ + 1 - δ * θ) * (sl' / sl) ^ 2 - (sk / sl) * sl'' ≤
      -sk'' + (1 - θ + θ / δ) * (sk' ^ 2 / sk) := by
  simpa only [esymmVec_appendCoord, esymmFirstDeriv_appendCoord, esymmSecondDeriv_appendCoord]
    using esymm_quotient_second_deriv_ineq_delta hlk (by omega)
      ((isSumHessianAdmVec_iff_appendCoord (by omega) hkN hα lam).mp hlam) (Fin.snoc v 0) hδ

/-- Specialization ($l = 0$) of the second-derivative concavity inequality for Sum Hessian
operators on $\tilde{\Gamma}_k(\alpha)$. -/
theorem sumHessian_rpow_second_deriv_ineq {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ} (hlam : IsSumHessianAdmVec k α lam) (v : Fin N → ℝ) :
    0 ≤ -sumHessianSecondDeriv k α lam v + (1 - 1 / (k : ℝ)) *
      (sumHessianFirstDeriv k α lam v ^ 2 / sumHessianVec k α lam) := by
  simpa only [esymmVec_appendCoord, esymmFirstDeriv_appendCoord, esymmSecondDeriv_appendCoord]
    using esymm_rpow_second_deriv_ineq hk1 (by omega)
      ((isSumHessianAdmVec_iff_appendCoord hk1 hkN hα lam).mp hlam) (Fin.snoc v 0)

/-- **Newton–Maclaurin log-concavity interpolation for Sum Hessian invariants**: for
$1 \le k \le N$, $\alpha > 0$, $\lambda \in \tilde{\Gamma}_k(\alpha)$, and
$0 \le r \le s \le t \le k$, setting $\tilde{p}_j := \tilde{S}_j(\alpha; \lambda) / \binom{N+1}{j}$,
one has $\tilde{p}_r^{t - s} \tilde{p}_t^{s - r} \le \tilde{p}_s^{t - r}$. -/
theorem sumHessianVec_norm_interp_pow_ge {N k r s t : ℕ} (hk1 : 1 ≤ k) (hrs : r ≤ s) (hst : s ≤ t)
    (htk : t ≤ k) (hkN : k ≤ N) {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ}
    (hlam : IsSumHessianAdmVec k α lam) :
    (sumHessianVec r α lam / (Nat.choose (N + 1) r : ℝ)) ^ (t - s) *
        (sumHessianVec t α lam / (Nat.choose (N + 1) t : ℝ)) ^ (s - r) ≤
      (sumHessianVec s α lam / (Nat.choose (N + 1) s : ℝ)) ^ (t - r) := by
  simpa only [esymmVec_appendCoord] using
    esymmVec_norm_interp_pow_ge (N := N + 1) hrs hst htk (by omega)
      ((isSumHessianAdmVec_iff_appendCoord hk1 hkN hα lam).mp hlam)

/-- Lower bound on $\sum_i \tilde{S}_{k-1}(\alpha; \lambda \mid i)$ in terms of
$\sigma_1(\lambda)^{1 / (k - 1)}$ for $\lambda \in \Gamma_k^{\mathrm{vec}}(\mathbb{R}^N)$ with
$\tilde{S}_k(\alpha; \lambda) \ge n_0$. -/
theorem sum_sumHessianVecErase_ge_rpow {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {α n₀ : ℝ} (hα : 0 < α) (hn₀ : 0 < n₀) :
    ∃ c₀ > 0, ∀ {lam : Fin N → ℝ}, IsStrictKAdmVec k lam → n₀ ≤ sumHessianVec k α lam →
      c₀ * (esymmVec 1 lam) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        ∑ i : Fin N, sumHessianVecErase (k - 1) α lam i := by
  have hk2_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hN1_pos : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₁ : ℝ := ((N - k + 1 : ℕ) : ℝ) * (n₀ / 2) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1))
  let c₂ : ℝ := ((N - k + 1 : ℕ) : ℝ) * (n₀ / (2 * α))
  let c₃ : ℝ := if k = 2 then ((N - 1 : ℕ) : ℝ)
    else α * (n₀ / (2 * α)) ^ (((k : ℝ) - 3) / ((k : ℝ) - 2))
  have hc₁ : 0 < c₁ := mul_pos hN1_pos (Real.rpow_pos_of_pos (half_pos hn₀) _)
  have hc₂ : 0 < c₂ := mul_pos hN1_pos (div_pos hn₀ (by positivity))
  have hc₃ : 0 < c₃ := by
    dsimp only [c₃]; split_ifs
    · exact Nat.cast_pos.mpr (by omega)
    · exact mul_pos hα (Real.rpow_pos_of_pos (div_pos hn₀ (by positivity)) _)
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), fun {lam} hlam hlb ↦ ?_⟩
  have hS1_pos : 0 < esymmVec 1 lam := hlam 1 le_rfl (by omega)
  have hSk1_pos : 0 < esymmVec (k - 1) lam := hlam (k - 1) (by omega) (by omega)
  have hSk2_pos : 0 < esymmVec (k - 2) lam := by
    rcases eq_or_lt_of_le hk2 with rfl | hk3; · simp
    · exact hlam (k - 2) (by omega) (by omega)
  have hsum_eq : ∑ i : Fin N, sumHessianVecErase (k - 1) α lam i =
      ((N - k + 1 : ℕ) : ℝ) * esymmVec (k - 1) lam +
        (((N - k + 1 : ℕ) : ℝ) + 1) * (α * esymmVec (k - 2) lam) := by
    rw [sum_sumHessianVecErase (by omega) hkN α lam, ite_eq_right_iff.mpr (fun h ↦ by omega),
      sumHessianVec_def, ite_eq_right_iff.mpr (fun h ↦ by omega), show k - 1 - 1 = k - 2 by omega]
    ring
  have htr_ge_k1 : ((N - k + 1 : ℕ) : ℝ) * esymmVec (k - 1) lam ≤
      ∑ i : Fin N, sumHessianVecErase (k - 1) α lam i := by
    rw [hsum_eq]; nlinarith [mul_pos hα hSk2_pos]
  have htr_ge_k2 : α * esymmVec (k - 2) lam ≤ ∑ i : Fin N, sumHessianVecErase (k - 1) α lam i := by
    rw [hsum_eq]; nlinarith [mul_pos hN1_pos hSk1_pos, mul_pos hα hSk2_pos]
  rw [sumHessianVec_def, ite_eq_right_iff.mpr (fun h ↦ by omega)] at hlb
  rcases le_total (n₀ / 2) (esymmVec k lam) with hSk_ge | hSk_le
  · have hinterp := esymm_pred_ge_rpow_one_mul_self hk2 hkN hlam
    have hmul : c₁ * (esymmVec 1 lam) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        ((N - k + 1 : ℕ) : ℝ) * esymmVec (k - 1) lam := by
      dsimp only [c₁]; rw [mul_assoc, mul_comm ((n₀ / 2) ^ _)]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (half_pos hn₀).le hSk_ge (div_nonneg (by linarith) hk1_pos.le))
        (Real.rpow_nonneg hS1_pos.le _)).trans hinterp) hN1_pos.le
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hS1_pos.le _)).trans
      (hmul.trans htr_ge_k1)
  · have hSk1_ge : n₀ / (2 * α) ≤ esymmVec (k - 1) lam := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rcases le_or_gt (esymmVec 1 lam) 1 with hS1_le1 | hS1_gt1
    · have hmul : c₂ * (esymmVec 1 lam) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
          ((N - k + 1 : ℕ) : ℝ) * esymmVec (k - 1) lam :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_one hS1_pos.le hS1_le1
          (one_div_nonneg.mpr hk1_pos.le)) hc₂.le).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hSk1_ge hN1_pos.le)
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (Real.rpow_nonneg hS1_pos.le _)).trans (hmul.trans htr_ge_k1)
    · rcases eq_or_lt_of_le hk2 with rfl | hk3
      · have hmul : c₃ * (esymmVec 1 lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1)) ≤
            ((N - 2 + 1 : ℕ) : ℝ) * esymmVec 1 lam := by
          simp only [c₃, ↓reduceIte, show ((2 : ℝ) - 1) = 1 by norm_num, div_one, Real.rpow_one,
            show N - 2 + 1 = N - 1 by omega, le_rfl]
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          (Real.rpow_nonneg hS1_pos.le _)).trans (hmul.trans (by simpa using htr_ge_k1))
      · have hk3_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
        have hinterp := esymm_pred_ge_rpow_one_mul_self (k := k - 1) (by omega) (by omega)
          (fun m hm1 hmk ↦ hlam m hm1 (by omega))
        simp only [show k - 1 - 1 = k - 2 by omega,
          show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num,
          show (k : ℝ) - 1 - 1 = (k : ℝ) - 2 by ring,
          show (k : ℝ) - 1 - 2 = (k : ℝ) - 3 by ring] at hinterp
        have hmul : c₃ * (esymmVec 1 lam) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
            α * esymmVec (k - 2) lam := by
          simp only [c₃, show k ≠ 2 by omega, ↓reduceIte]; rw [mul_assoc, mul_comm (_ ^ _)]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le hS1_gt1.le
              (one_div_le_one_div_of_le hk2_pos (by linarith)))
            (Real.rpow_le_rpow (div_pos hn₀ (by positivity)).le hSk1_ge
              (div_nonneg (by linarith) hk2_pos.le))
            (Real.rpow_nonneg (div_pos hn₀ (by positivity)).le _)
            (Real.rpow_nonneg hS1_pos.le _)).trans hinterp) hα.le
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          (Real.rpow_nonneg hS1_pos.le _)).trans (hmul.trans htr_ge_k2)

end SumHessianSpecialization

/-! ### 7. Non-Vacuity Witnesses -/
section Witness

/-- Non-vacuity witness: `esymm_quotient_second_deriv_ineq` at $N = 2, k = 2, l = 1$,
$\lambda = (1, 1)$. -/
example (v : Fin 2 → ℝ) :
    let lam : Fin 2 → ℝ := ![1, 1]
    let sk := esymmVec 2 lam
    let sl := esymmVec 1 lam
    let sk' := esymmFirstDeriv 2 lam v; let sl' := esymmFirstDeriv 1 lam v
    let sk'' := esymmSecondDeriv 2 lam v; let sl'' := esymmSecondDeriv 1 lam v
    let θ : ℝ := 1 / ((2 : ℝ) - (1 : ℝ))
    (sk' / sk - sl' / sl) * ((θ - 1) * (sk' / sk) - (θ + 1) * (sl' / sl)) ≤
      -(sk'' / sk) + (sl'' / sl) := by
  have hlam : IsStrictKAdmVec 2 (![1, 1] : Fin 2 → ℝ) := by
    intro m hm1 hm2
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl
    · simp [esymmVec_one, Fin.sum_univ_two]
    · rw [esymmVec_def, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by
        decide]
      simp [Fin.prod_univ_two]
  simpa using esymm_quotient_second_deriv_ineq (N := 2) (k := 2) (l := 1) (by omega) le_rfl hlam v

/-- Non-vacuity witness: `sumHessianVec_norm_interp_pow_ge` at $N = 2, k = 2, \alpha = 1$,
$\lambda = (1, 1)$. -/
example :
    let lam : Fin 2 → ℝ := ![1, 1]
    (sumHessianVec 0 1 lam / (Nat.choose 3 0 : ℝ)) ^ 1 *
        (sumHessianVec 2 1 lam / (Nat.choose 3 2 : ℝ)) ^ 1 ≤
      (sumHessianVec 1 1 lam / (Nat.choose 3 1 : ℝ)) ^ 2 := by
  have hlam : IsStrictKAdmVec 2 (![1, 1] : Fin 2 → ℝ) := by
    intro m hm1 hm2
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl
    · simp [esymmVec_one, Fin.sum_univ_two]
    · rw [esymmVec_def, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by
        decide]
      simp [Fin.prod_univ_two]
  exact sumHessianVec_norm_interp_pow_ge (N := 2) (k := 2) (r := 0) (s := 1) (t := 2)
    (by omega) (by omega) (by omega) le_rfl le_rfl zero_lt_one
    (hlam.isSumHessianAdmVec (by omega) zero_le_one)

end Witness

end PaperLib.PDE
