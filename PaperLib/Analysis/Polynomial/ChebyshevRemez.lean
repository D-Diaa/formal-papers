module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Polynomial.Markov
import PaperLib.Analysis.Polynomial.PositiveRayBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Polynomial

/-!
# One-Dimensional Chebyshev–Remez Inequality

This module establishes under standard Lean axioms the classical one-dimensional
Chebyshev–Remez inequality on compact intervals $[0, R]$ together with its global and
quarter-loss exponential forms:

1. **Sharp Chebyshev–Remez inequality** (`Polynomial.abs_eval_zero_le_chebyshev_remez`):
   for $Q \in \mathbb{R}[X]$ of degree $\le k$, $R > 0$, measurable $E \subseteq [0, R]$ with
   $0 < L \le \mathrm{vol}(E)$, and $|Q| \le \delta$ on $E$ ($\delta \ge 0$),
   $$|Q(0)| \le T_k\!\left(\frac{2R}{L} - 1\right)\delta,$$
   proved via compactness of bounded-evaluation degree-$\le k$ polynomials, Chebyshev
   equioscillation on compact subsets, right-hand $1$-Lipschitz gap collapse, subinterval Chebyshev
   majorization, and inner regularity of Lebesgue measure.
2. **Global and quarter-loss exponential Remez bounds** (`Polynomial.abs_eval_zero_le_exp_remez`,
   `Polynomial.abs_eval_zero_le_exp_remez_quarter`):
   $$|Q(0)| \le \exp\!\left(2k\sqrt{\frac{R - L}{L}}\right)\delta,$$
   and $|Q(0)| \le \exp(4k\sqrt{(R - L)/R})\delta$ whenever $R - L \le R / 4$.

## Main declarations

* `Polynomial.abs_eval_zero_le_chebyshev_remez`
* `Polynomial.abs_eval_zero_le_exp_remez`
* `Polynomial.abs_eval_zero_le_exp_remez_quarter`
* `Polynomial.chebyshev_remez_subinterval_tight`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Polynomial

namespace Polynomial

section OneDimChebyshevRemez

private noncomputable def polyOfCoeffs {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (k + 1), C (c j) * X ^ (j : ℕ)

private lemma natDegree_polyOfCoeffs_le {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (polyOfCoeffs c).natDegree ≤ k := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine natDegree_mul_le.trans ?_
  calc
    (C (c j)).natDegree + (X ^ (j : ℕ) : ℝ[X]).natDegree
        ≤ 0 + (j : ℕ) := by simp
    _ ≤ k := by omega

private lemma coeff_polyOfCoeffs {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    (polyOfCoeffs c).coeff (j : ℕ) = c j := by
  classical
  simp only [polyOfCoeffs, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hval : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
    simp [hval]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma eq_polyOfCoeffs_of_natDegree_le {k : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ k) :
    Q = polyOfCoeffs (fun j : Fin (k + 1) ↦ Q.coeff (j : ℕ)) := by
  ext n
  by_cases hn : n < k + 1
  · let j : Fin (k + 1) := ⟨n, hn⟩
    exact (coeff_polyOfCoeffs (fun j : Fin (k + 1) ↦ Q.coeff (j : ℕ)) j).symm
  · have hnk : k < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hnk),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_polyOfCoeffs_le _) hnk)]

private lemma eval_zero_polyOfCoeffs {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (polyOfCoeffs c).eval 0 = c 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_polyOfCoeffs c 0]
  rfl

private lemma continuous_eval_polyOfCoeffs {k : ℕ} (x : ℝ) :
    Continuous (fun c : Fin (k + 1) → ℝ ↦ (polyOfCoeffs c).eval x) := by
  have hfun : (fun c : Fin (k + 1) → ℝ ↦ (polyOfCoeffs c).eval x) =
      fun c ↦ ∑ j : Fin (k + 1), c j * x ^ (j : ℕ) := by
    ext c
    simp [polyOfCoeffs, Polynomial.eval_finsetSum]
  rw [hfun]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const

private lemma polyOfCoeffs_add {k : ℕ} (c₁ c₂ : Fin (k + 1) → ℝ) :
    polyOfCoeffs (c₁ + c₂) = polyOfCoeffs c₁ + polyOfCoeffs c₂ := by
  simp only [polyOfCoeffs, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma polyOfCoeffs_smul {k : ℕ} (a : ℝ) (c : Fin (k + 1) → ℝ) :
    polyOfCoeffs (a • c) = C a * polyOfCoeffs c := by
  simp only [polyOfCoeffs, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

private lemma exists_extremal_poly_on_compact {k : ℕ} {K : Set ℝ}
    (hK_pos : 0 < volume.real K) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧ (∀ x ∈ K, |P.eval x| ≤ 1) ∧
      ∀ Q : ℝ[X], Q.natDegree ≤ k → (∀ x ∈ K, |Q.eval x| ≤ 1) → Q.eval 0 ≤ P.eval 0 := by
  have hK_inf : K.Infinite := by
    intro hfin
    have h0 : volume K = 0 := hfin.measure_zero volume
    have h0' : volume.real K = 0 := by simp [Measure.real, h0]
    linarith
  let emb := hK_inf.natEmbedding
  let xs : Fin (k + 1) → ℝ := fun i ↦ (emb i.1).1
  have hxs_mem : ∀ i, xs i ∈ K := fun i ↦ (emb i.1).2
  have hxs_inj : Function.Injective xs := fun i j hij ↦ by
    have heq : emb i.1 = emb j.1 := Subtype.ext hij
    exact Fin.ext (emb.injective heq)
  let Φ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    { toFun := fun c i ↦ (polyOfCoeffs c).eval (xs i)
      map_add' := fun c₁ c₂ ↦ by ext i; simp [polyOfCoeffs_add]
      map_smul' := fun a c ↦ by ext i; simp [polyOfCoeffs_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hdeg_lt : (polyOfCoeffs c).degree < (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (degree_le_iff_coeff_zero _ _ |>.mpr fun m hm ↦
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_polyOfCoeffs_le c) (WithBot.coe_lt_coe.mp hm))).trans_lt
        (WithBot.coe_lt_coe.mpr k.lt_succ_self)
    have hP0 : polyOfCoeffs c = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hxs_inj.injOn hdeg_lt
        fun i _ ↦ congr_fun hc i
    ext j
    have hj := coeff_polyOfCoeffs c j
    rw [hP0, coeff_zero] at hj
    exact hj.symm
  let e : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    LinearEquiv.ofBijective Φ ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  let ec := e.toContinuousLinearEquiv
  let F : Set (Fin (k + 1) → ℝ) := {c | ∀ x ∈ K, |(polyOfCoeffs c).eval x| ≤ 1}
  have hF_closed : IsClosed F := by
    have hF_eq : F = ⋂ x ∈ K, {c : Fin (k + 1) → ℝ | |(polyOfCoeffs c).eval x| ≤ 1} := by
      ext c; simp [F]
    rw [hF_eq]
    exact isClosed_biInter fun x _ ↦
      isClosed_Iic.preimage (continuous_abs.comp (continuous_eval_polyOfCoeffs x))
  have hF_sub : F ⊆ ec.symm '' Metric.closedBall 0 1 := by
    intro c hc
    refine ⟨Φ c, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      simpa [Φ, Real.norm_eq_abs] using hc (xs i) (hxs_mem i)
    · exact ec.symm_apply_apply c
  have hF_comp : IsCompact F :=
    ((isCompact_closedBall (0 : Fin (k + 1) → ℝ) 1).image ec.symm.continuous).of_isClosed_subset
      hF_closed hF_sub
  have h0F : (0 : Fin (k + 1) → ℝ) ∈ F := fun x _ ↦ by
    have hpoly0 : polyOfCoeffs (0 : Fin (k + 1) → ℝ) = 0 := by simp [polyOfCoeffs]
    simp [hpoly0]
  obtain ⟨cStar, hcStar_mem, hcStar_max⟩ :=
    hF_comp.exists_isMaxOn ⟨0, h0F⟩ (continuous_apply (0 : Fin (k + 1))).continuousOn
  refine ⟨polyOfCoeffs cStar, natDegree_polyOfCoeffs_le cStar, hcStar_mem, fun Q hQdeg hQbnd ↦ ?_⟩
  let cQ : Fin (k + 1) → ℝ := fun j ↦ Q.coeff (j : ℕ)
  have hcQ_eq : polyOfCoeffs cQ = Q := (eq_polyOfCoeffs_of_natDegree_le hQdeg).symm
  have hcQ_mem : cQ ∈ F := fun x hx ↦ by rw [hcQ_eq]; exact hQbnd x hx
  have hmax : cQ 0 ≤ cStar 0 := isMaxOn_iff.mp hcStar_max cQ hcQ_mem
  rw [← hcQ_eq, eval_zero_polyOfCoeffs, eval_zero_polyOfCoeffs]
  exact hmax

private lemma exists_alternating_or_separator_aux (P : ℝ[X]) :
    ∀ (n : ℕ) (A : Set ℝ),
      IsCompact A → A.Nonempty → (∀ x ∈ A, |P.eval x| = 1) →
      (∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ (∀ i, t i ∈ A) ∧
          ∀ i, P.eval (t i) = P.eval (sInf A) * (-1 : ℝ) ^ (i : ℕ)) ∨
        (∃ (m : ℕ) (c : Fin m → ℝ), m < n ∧ (∀ q, sInf A < c q) ∧ (∀ q, c q ∉ A) ∧
          ∀ x ∈ A, P.eval x =
            P.eval (sInf A) * (-1 : ℝ) ^ (Finset.univ.filter fun q ↦ c q < x).card) := by
  intro n
  induction n with
  | zero =>
    intro A hA_comp hA_ne _
    left
    refine ⟨fun _ ↦ sInf A, fun i j hij ↦ by omega,
      fun _ ↦ hA_comp.isClosed.csInf_mem hA_ne hA_comp.bddBelow, fun i ↦ by
        simp [Fin.eq_zero i]⟩
  | succ n ih =>
    intro A hA_comp hA_ne hA_abs
    set t₀ : ℝ := sInf A
    have ht₀_mem : t₀ ∈ A := hA_comp.isClosed.csInf_mem hA_ne hA_comp.bddBelow
    set σ : ℝ := P.eval t₀
    have hσ_pm : σ = 1 ∨ σ = -1 := abs_eq zero_le_one |>.mp (hA_abs t₀ ht₀_mem)
    let Aopp : Set ℝ := {x ∈ A | P.eval x = -σ}
    by_cases hAopp_ne : Aopp.Nonempty
    · have hAopp_comp : IsCompact Aopp :=
        hA_comp.of_isClosed_subset
          (hA_comp.isClosed.inter (isClosed_eq P.continuous continuous_const))
          (fun _ hx ↦ hx.1)
      set t₁ : ℝ := sInf Aopp
      have ht₁_mem_opp : t₁ ∈ Aopp := hAopp_comp.isClosed.csInf_mem hAopp_ne hAopp_comp.bddBelow
      have ht₁_mem : t₁ ∈ A := ht₁_mem_opp.1
      have ht₁_val : P.eval t₁ = -σ := ht₁_mem_opp.2
      have ht₀_le_t₁ : t₀ ≤ t₁ := csInf_le hA_comp.bddBelow ht₁_mem
      have ht₀_ne_t₁ : t₀ ≠ t₁ := by
        intro heq
        have h1 : P.eval t₀ = -σ := by rwa [← heq] at ht₁_val
        have h2 : σ = -σ := h1
        rcases hσ_pm with h | h <;> linarith
      have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₀_le_t₁ ht₀_ne_t₁
      let B₀ : Set ℝ := {x ∈ A | x ≤ t₁ ∧ P.eval x = σ}
      have hB₀_ne : B₀.Nonempty := ⟨t₀, ht₀_mem, ht₀_le_t₁, rfl⟩
      have hB₀_comp : IsCompact B₀ :=
        hA_comp.of_isClosed_subset
          (hA_comp.isClosed.inter (isClosed_Iic.inter (isClosed_eq P.continuous continuous_const)))
          (fun _ hx ↦ hx.1)
      set u₀ : ℝ := sSup B₀
      have hu₀_mem : u₀ ∈ B₀ := hB₀_comp.isClosed.csSup_mem hB₀_ne hB₀_comp.bddAbove
      have hu₀_le_t₁ : u₀ ≤ t₁ := hu₀_mem.2.1
      have hu₀_ne_t₁ : u₀ ≠ t₁ := by
        intro heq
        have h1 := hu₀_mem.2.2
        rw [heq, ht₁_val] at h1
        rcases hσ_pm with h | h <;> linarith
      have hu₀_lt_t₁ : u₀ < t₁ := lt_of_le_of_ne hu₀_le_t₁ hu₀_ne_t₁
      set c₀ : ℝ := (u₀ + t₁) / 2
      have hu₀_lt_c₀ : u₀ < c₀ := by dsimp [c₀]; linarith
      have hc₀_lt_t₁ : c₀ < t₁ := by dsimp [c₀]; linarith
      have ht₀_lt_c₀ : t₀ < c₀ := (csInf_le hA_comp.bddBelow hu₀_mem.1).trans_lt hu₀_lt_c₀
      have hc₀_not_mem : c₀ ∉ A := by
        intro hc₀A
        rcases abs_eq zero_le_one |>.mp (hA_abs c₀ hc₀A) with hpos | hneg
        · have hc₀_val : P.eval c₀ = σ ∨ P.eval c₀ = -σ := by
            rcases hσ_pm with h | h <;> simp [h, hpos]
          rcases hc₀_val with h1 | h2
          · have hc₀_B₀ : c₀ ∈ B₀ := ⟨hc₀A, hc₀_lt_t₁.le, h1⟩
            linarith [le_csSup hB₀_comp.bddAbove hc₀_B₀]
          · have hc₀_opp : c₀ ∈ Aopp := ⟨hc₀A, h2⟩
            linarith [csInf_le hAopp_comp.bddBelow hc₀_opp]
        · have hc₀_val : P.eval c₀ = σ ∨ P.eval c₀ = -σ := by
            rcases hσ_pm with h | h <;> simp [h, hneg]
          rcases hc₀_val with h1 | h2
          · have hc₀_B₀ : c₀ ∈ B₀ := ⟨hc₀A, hc₀_lt_t₁.le, h1⟩
            linarith [le_csSup hB₀_comp.bddAbove hc₀_B₀]
          · have hc₀_opp : c₀ ∈ Aopp := ⟨hc₀A, h2⟩
            linarith [csInf_le hAopp_comp.bddBelow hc₀_opp]
      let A' : Set ℝ := {x ∈ A | t₁ ≤ x}
      have hA'_comp : IsCompact A' :=
        hA_comp.of_isClosed_subset (hA_comp.isClosed.inter isClosed_Ici) (fun _ hx ↦ hx.1)
      have hA'_ne : A'.Nonempty := ⟨t₁, ht₁_mem, le_rfl⟩
      have hsInf_A' : sInf A' = t₁ := by
        apply le_antisymm
        · exact csInf_le hA'_comp.bddBelow hA'_ne.some_mem |> fun _ ↦
            csInf_le hA'_comp.bddBelow ⟨ht₁_mem, le_rfl⟩
        · exact le_csInf hA'_ne fun _ hx ↦ hx.2
      have hA'_abs : ∀ x ∈ A', |P.eval x| = 1 := fun x hx ↦ hA_abs x hx.1
      rcases ih A' hA'_comp hA'_ne hA'_abs with
        ⟨t', ht'_mono, ht'_mem, ht'_val⟩ | ⟨m, c', hm, hc'_gt, hc'_not, hc'_val⟩
      · left
        let tNew : Fin (n + 2) → ℝ := Fin.cons t₀ t'
        refine ⟨tNew, ?_, ?_, ?_⟩
        · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · change t₀ < t' 0
            have ht₁_le_t'0 : t₁ ≤ t' 0 := by
              rw [← hsInf_A']
              exact csInf_le hA'_comp.bddBelow (ht'_mem 0)
            exact ht₀_lt_t₁.trans_le ht₁_le_t'0
          · change t' j.castSucc < t' j.succ
            exact ht'_mono j.castSucc_lt_succ
        · intro i
          refine Fin.cases ht₀_mem (fun j ↦ (ht'_mem j).1) i
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [tNew, t₀, σ]
          · simp only [tNew, Fin.cons_succ, Fin.val_succ, pow_succ]
            have hj := ht'_val j
            rw [hsInf_A', ht₁_val] at hj
            rw [hj]
            ring
      · right
        let cNew : Fin (m + 1) → ℝ := Fin.cons c₀ c'
        refine ⟨m + 1, cNew, Nat.succ_lt_succ hm, ?_, ?_, ?_⟩
        · intro q
          refine Fin.cases ht₀_lt_c₀ (fun q' ↦ ?_) q
          simpa only [cNew, Fin.cons_succ] using ht₀_lt_t₁.trans (hsInf_A' ▸ hc'_gt q')
        · intro q
          refine Fin.cases hc₀_not_mem (fun q' ↦ ?_) q
          intro hmem
          simp only [cNew, Fin.cons_succ] at hmem
          have hgt : t₁ < c' q' := hsInf_A' ▸ hc'_gt q'
          exact hc'_not q' ⟨hmem, hgt.le⟩
        · intro x hx
          by_cases hxc₀ : x < c₀
          · have hxt₁ : x < t₁ := hxc₀.trans hc₀_lt_t₁
            have hx_val : P.eval x = σ := by
              by_contra hne
              have hx_opp : x ∈ Aopp := ⟨hx, by
                rcases abs_eq zero_le_one |>.mp (hA_abs x hx) with hp | hm1 <;>
                  rcases hσ_pm with h | h <;> simp_all⟩
              linarith [csInf_le hAopp_comp.bddBelow hx_opp]
            have hcard0 : (Finset.univ.filter fun q : Fin (m + 1) ↦ cNew q < x).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro q _
              refine Fin.cases (not_lt.mpr hxc₀.le) (fun q' ↦ ?_) q
              have hc'q : t₁ < c' q' := hsInf_A' ▸ hc'_gt q'
              exact not_lt.mpr (hxt₁.trans hc'q).le
            rw [hcard0, pow_zero, mul_one]
            exact hx_val
          · have hc₀x : c₀ < x :=
              lt_of_le_of_ne (not_lt.mp hxc₀) (fun heq ↦ hc₀_not_mem (heq ▸ hx))
            have ht₁x : t₁ ≤ x := by
              by_contra hlt
              push Not at hlt
              have hx_not_opp : x ∉ Aopp := fun h ↦
                not_lt_of_ge (csInf_le hAopp_comp.bddBelow h) hlt
              have hx_eq_σ : P.eval x = σ := by
                rcases abs_eq zero_le_one |>.mp (hA_abs x hx) with hp | hm1 <;>
                  rcases hσ_pm with hσ1 | hσm1 <;> simp_all [Aopp]
              have hxB₀ : x ∈ B₀ := ⟨hx, hlt.le, hx_eq_σ⟩
              linarith [le_csSup hB₀_comp.bddAbove hxB₀]
            have hxA' : x ∈ A' := ⟨hx, ht₁x⟩
            have hcard_succ :
                (Finset.univ.filter fun q : Fin (m + 1) ↦ cNew q < x).card =
                  (Finset.univ.filter fun q' : Fin m ↦ c' q' < x).card + 1 := by
              let S := Finset.univ.filter fun q : Fin (m + 1) ↦ cNew q < x
              let S' := Finset.univ.filter fun q' : Fin m ↦ c' q' < x
              have h0S : (0 : Fin (m + 1)) ∈ S := by simp [S, cNew, hc₀x]
              have hS_erase : S.erase 0 = S'.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
                ext q
                refine Fin.cases ?_ (fun q' ↦ ?_) q
                · simp [S, S']
                · simp [S, S', cNew]
              rw [← Finset.card_erase_add_one h0S, hS_erase, Finset.card_map]
            have hIH := hc'_val x hxA'
            rw [hsInf_A', ht₁_val] at hIH
            rw [hcard_succ, pow_succ, hIH]
            ring
    · right
      refine ⟨0, Fin.elim0, Nat.succ_pos n, fun q ↦ q.elim0, fun q ↦ q.elim0, fun x hx ↦ ?_⟩
      have hcard0 : (Finset.univ.filter fun q : Fin 0 ↦ Fin.elim0 q < x).card = 0 := by simp
      rw [hcard0, pow_zero, mul_one]
      by_contra hne
      have hx_opp : x ∈ Aopp := ⟨hx, by
        rcases abs_eq zero_le_one |>.mp (hA_abs x hx) with hp | hm1 <;>
          rcases hσ_pm with hσ1 | hσm1 <;> simp_all⟩
      exact hAopp_ne ⟨x, hx_opp⟩

private lemma prod_C_sub_X_eval_sign_and_pos {m : ℕ} {c : Fin m → ℝ}
    (hc_pos : ∀ q, 0 < c q) {x : ℝ} (hxc : ∀ q, x ≠ c q) :
    let R : ℝ[X] := ∏ q : Fin m, (C (c q) - X)
    0 < R.eval 0 ∧
      0 < (-1 : ℝ) ^ (Finset.univ.filter fun q ↦ c q < x).card * R.eval x := by
  intro R
  have hR0 : R.eval 0 = ∏ q : Fin m, c q := by simp [R, eval_prod]
  have hR0_pos : 0 < R.eval 0 := by rw [hR0]; exact Finset.prod_pos fun q _ ↦ hc_pos q
  refine ⟨hR0_pos, ?_⟩
  let S₁ : Finset (Fin m) := Finset.univ.filter fun q ↦ c q < x
  let S₂ : Finset (Fin m) := Finset.univ.filter fun q ↦ ¬ c q < x
  have hunion : S₁ ∪ S₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter_filter_not _ _ _
  have hprod1 : 0 < ∏ q ∈ S₁, -(c q - x) :=
    Finset.prod_pos fun q hq ↦ by linarith [(Finset.mem_filter.mp hq).2]
  have hprod2 : 0 < ∏ q ∈ S₂, (c q - x) := Finset.prod_pos fun q hq ↦ by
    have hnot : ¬ c q < x := (Finset.mem_filter.mp hq).2
    have hle : x ≤ c q := not_lt.mp hnot
    linarith [lt_of_le_of_ne hle (hxc q)]
  have hRx : R.eval x = (-1 : ℝ) ^ S₁.card * ((∏ q ∈ S₁, -(c q - x)) * ∏ q ∈ S₂, (c q - x)) := by
    have hev : R.eval x = ∏ q : Fin m, (c q - x) := by simp [R, eval_prod]
    rw [hev, ← hunion, Finset.prod_union hdisj]
    have hS1 : (∏ q ∈ S₁, (c q - x)) = (-1 : ℝ) ^ S₁.card * ∏ q ∈ S₁, -(c q - x) := by
      calc
        ∏ q ∈ S₁, (c q - x) = ∏ q ∈ S₁, (-1 : ℝ) * -(c q - x) :=
          Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = (-1 : ℝ) ^ S₁.card * ∏ q ∈ S₁, -(c q - x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hS1, mul_assoc]
  rw [hRx, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact mul_pos hprod1 hprod2

private lemma natDegree_prod_C_sub_X_le {m : ℕ} (c : Fin m → ℝ) :
    (∏ q : Fin m, (C (c q) - X)).natDegree ≤ m := by
  have haux : ∀ s : Finset (Fin m), (∏ q ∈ s, (C (c q) - X)).natDegree ≤ s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.card_cons]
      have ha : (C (c a) - X).natDegree ≤ 1 :=
        (natDegree_sub_le (C (c a)) X).trans (max_le (by simp) (by simp))
      exact natDegree_mul_le.trans (by omega)
  simpa using haux Finset.univ

private lemma natDegree_prod_X_sub_C_le {m : ℕ} (c : Fin m → ℝ) :
    (∏ q : Fin m, (X - C (c q))).natDegree ≤ m := by
  simp

private lemma prod_abs_le_prod_abs {m : ℕ} {f g : Fin m → ℝ} (h : ∀ j, |f j| ≤ |g j|) :
    (∏ j : Fin m, |f j|) ≤ ∏ j : Fin m, |g j| := by
  have haux : ∀ s : Finset (Fin m), (∏ j ∈ s, |f j|) ≤ ∏ j ∈ s, |g j| := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (h a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
  exact haux Finset.univ

private lemma exists_chebyshev_alternating_on_compact {k : ℕ} {R : ℝ}
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Icc 0 R) (hK_pos : 0 < volume.real K)
    {P : ℝ[X]} (hP_deg : P.natDegree ≤ k) (hP_bnd : ∀ x ∈ K, |P.eval x| ≤ 1)
    (hP_max : ∀ Q : ℝ[X], Q.natDegree ≤ k → (∀ x ∈ K, |Q.eval x| ≤ 1) → Q.eval 0 ≤ P.eval 0)
    (hP0 : 1 < P.eval 0) :
    ∃ (t : Fin (k + 1) → ℝ) (σ : ℝ),
      StrictMono t ∧ (∀ i, t i ∈ K) ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ i : Fin (k + 1), P.eval (t i) = σ * (-1 : ℝ) ^ (i : ℕ) := by
  have h0_not_mem : (0 : ℝ) ∉ K := fun h0K ↦ by
    have := hP_bnd 0 h0K
    linarith [le_abs_self (P.eval 0)]
  have hK_gt0 : ∀ x ∈ K, 0 < x := fun x hx ↦
    lt_of_le_of_ne (hK_sub hx).1 (fun h0 ↦ h0_not_mem (h0 ▸ hx))
  let S : Set ℝ := {x ∈ K | |P.eval x| = 1}
  have hS_comp : IsCompact S :=
    hK_comp.of_isClosed_subset
      (hK_comp.isClosed.inter (isClosed_eq P.continuous.abs continuous_const))
      (fun _ hx ↦ hx.1)
  have exists_perturbation_contradiction :
      ∀ (Q₀ : ℝ[X]), Q₀.natDegree ≤ k → 0 < Q₀.eval 0 → (∀ x ∈ S, P.eval x * Q₀.eval x < 0) →
        False := by
    intro Q₀ hQ₀_deg hQ₀_0 hQ₀_neg
    let K₀ : Set ℝ := {x ∈ K | 0 ≤ P.eval x * Q₀.eval x}
    have hK₀_comp : IsCompact K₀ :=
      hK_comp.of_isClosed_subset
        (hK_comp.isClosed.inter (isClosed_Ici.preimage (P.continuous.mul Q₀.continuous)))
        (fun _ hx ↦ hx.1)
    have hK₀_lt1 : ∀ x ∈ K₀, |P.eval x| < 1 := fun x hx ↦ by
      refine lt_of_le_of_ne (hP_bnd x hx.1) fun heq ↦ ?_
      have hxS : x ∈ S := ⟨hx.1, heq⟩
      linarith [hQ₀_neg x hxS, hx.2]
    obtain ⟨M₀, hM₀_nn, hM₀_lt1, hM₀_bnd⟩ :
        ∃ M₀ : ℝ, 0 ≤ M₀ ∧ M₀ < 1 ∧ ∀ x ∈ K₀, |P.eval x| ≤ M₀ := by
      by_cases hne : K₀.Nonempty
      · obtain ⟨xmax, hxmax, hmax⟩ := hK₀_comp.exists_isMaxOn hne P.continuous.abs.continuousOn
        exact ⟨|P.eval xmax|, abs_nonneg _, hK₀_lt1 xmax hxmax, fun x hx ↦ hmax hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, one_pos, fun x hx ↦ by simp [hne] at hx⟩
    let M₁ : ℝ := (1 + M₀) / 2
    have hM₀_lt_M₁ : M₀ < M₁ := by dsimp [M₁]; linarith
    have hM₁_lt1 : M₁ < 1 := by dsimp [M₁]; linarith
    have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith
    let Khi : Set ℝ := {x ∈ K | M₁ ≤ |P.eval x|}
    have hKhi_comp : IsCompact Khi :=
      hK_comp.of_isClosed_subset
        (hK_comp.isClosed.inter (isClosed_Ici.preimage P.continuous.abs))
        (fun _ hx ↦ hx.1)
    have hK_ne : K.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne] at hK_pos
    obtain ⟨xq, -, hxq_max⟩ := hK_comp.exists_isMaxOn hK_ne Q₀.continuous.abs.continuousOn
    let Mq : ℝ := |Q₀.eval xq| + 1
    have hMq_pos : 0 < Mq := by positivity
    have hMq_bnd : ∀ x ∈ K, |Q₀.eval x| ≤ Mq := fun x hx ↦ by
      have : |Q₀.eval x| ≤ |Q₀.eval xq| := hxq_max hx
      linarith
    obtain ⟨c₁, hc₁_pos, hc₁_bnd⟩ :
        ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x ∈ Khi, c₁ ≤ -(P.eval x * Q₀.eval x) := by
      by_cases hne : Khi.Nonempty
      · obtain ⟨xmin, hxmin, hmin⟩ :=
          hKhi_comp.exists_isMinOn hne (P.continuous.mul Q₀.continuous).neg.continuousOn
        have hnotK₀ : xmin ∉ K₀ := fun h ↦ by linarith [hM₀_bnd xmin h, hxmin.2]
        have hneg : P.eval xmin * Q₀.eval xmin < 0 := by
          by_contra hge
          push Not at hge
          exact hnotK₀ ⟨hxmin.1, hge⟩
        exact ⟨-(P.eval xmin * Q₀.eval xmin), neg_pos.mpr hneg, fun x hx ↦ hmin hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun x hx ↦ by simp [hne] at hx⟩
    let ε : ℝ := min ((1 - M₁) / Mq) (2 * c₁ / (Mq ^ 2))
    have hε_pos : 0 < ε := lt_min (div_pos (sub_pos.mpr hM₁_lt1) hMq_pos)
      (div_pos (by positivity) (by positivity))
    let P' : ℝ[X] := P + C ε * Q₀
    have hP'_deg : P'.natDegree ≤ k :=
      (natDegree_add_le _ _).trans (max_le hP_deg ((natDegree_C_mul_le _ _).trans hQ₀_deg))
    have hP'_bnd : ∀ x ∈ K, |P'.eval x| ≤ 1 := by
      intro x hx
      by_cases hxhi : x ∈ Khi
      · have hsq : (P'.eval x) ^ 2 ≤ 1 := by
          have hP_sq : (P.eval x) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hP_bnd x hx)
          have hQ_sq : (Q₀.eval x) ^ 2 ≤ Mq ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hMq_bnd x hx) 2
          have hc₁_x : c₁ ≤ -(P.eval x * Q₀.eval x) := hc₁_bnd x hxhi
          have hε_hi : ε ≤ 2 * c₁ / (Mq ^ 2) := min_le_right _ _
          have hε_mul : ε * Mq ^ 2 ≤ 2 * c₁ := (le_div_iff₀ (by positivity)).mp hε_hi
          have hid : (P'.eval x) ^ 2 = (P.eval x) ^ 2 + 2 * ε * (P.eval x * Q₀.eval x) +
              ε ^ 2 * (Q₀.eval x) ^ 2 := by
            simp only [P', eval_add, eval_mul, eval_C]
            ring
          nlinarith [mul_le_mul_of_nonneg_left hQ_sq (sq_nonneg ε)]
        exact (sq_le_one_iff_abs_le_one _).mp hsq
      · have hxlt : |P.eval x| < M₁ := by
          by_contra hge
          push Not at hge
          exact hxhi ⟨hx, hge⟩
        have hε_lo : ε ≤ (1 - M₁) / Mq := min_le_left _ _
        have hε_mul : ε * Mq ≤ 1 - M₁ := (le_div_iff₀ hMq_pos).mp hε_lo
        have htri : |P'.eval x| ≤ |P.eval x| + ε * |Q₀.eval x| := by
          simp only [P', eval_add, eval_mul, eval_C]
          calc
            |P.eval x + ε * Q₀.eval x| ≤ |P.eval x| + |ε * Q₀.eval x| := abs_add_le _ _
            _ = |P.eval x| + ε * |Q₀.eval x| := by rw [abs_mul, abs_of_pos hε_pos]
        nlinarith [mul_le_mul_of_nonneg_left (hMq_bnd x hx) hε_pos.le]
    have hmax' := hP_max P' hP'_deg hP'_bnd
    have hP'_0 : P'.eval 0 = P.eval 0 + ε * Q₀.eval 0 := by simp [P']
    nlinarith
  by_cases hS_ne : S.Nonempty
  · rcases exists_alternating_or_separator_aux P k S hS_comp hS_ne (fun _ hx ↦ hx.2) with
      ⟨t, ht_mono, ht_mem, ht_val⟩ | ⟨m, c, hm_lt, hc_gt, hc_not, hc_val⟩
    · refine ⟨t, P.eval (sInf S), ht_mono, fun i ↦ (ht_mem i).1,
        abs_eq zero_le_one |>.mp (hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow).2, ht_val⟩
    · exfalso
      have hsInf_mem : sInf S ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
      have hsInf_pos : 0 < sInf S := hK_gt0 _ hsInf_mem.1
      have hc_pos : ∀ q, 0 < c q := fun q ↦ hsInf_pos.trans (hc_gt q)
      have hσ_pm : P.eval (sInf S) = 1 ∨ P.eval (sInf S) = -1 :=
        abs_eq zero_le_one |>.mp hsInf_mem.2
      rcases hσ_pm with hσ1 | hσm1
      · let cStar : ℝ := sInf S / 2
        have hcStar_pos : 0 < cStar := half_pos hsInf_pos
        let Q₀ : ℝ[X] := (C cStar - X) * ∏ q : Fin m, (C (c q) - X)
        have hQ₀_deg : Q₀.natDegree ≤ k := by
          have hlin : (C cStar - X : ℝ[X]).natDegree ≤ 1 :=
            (natDegree_sub_le (C cStar) X).trans (max_le (by simp) (by simp))
          have hprod := natDegree_prod_C_sub_X_le c
          exact natDegree_mul_le.trans (by omega)
        have hQ₀_0 : 0 < Q₀.eval 0 := by
          have hprod0 :=
            (prod_C_sub_X_eval_sign_and_pos hc_pos (x := 0) (fun q ↦ (hc_pos q).ne)).1
          have hQ0eq : Q₀.eval 0 = cStar * (∏ q : Fin m, (C (c q) - X)).eval 0 := by
            simp [Q₀]
          rw [hQ0eq]
          exact mul_pos hcStar_pos hprod0
        have hQ₀_neg : ∀ x ∈ S, P.eval x * Q₀.eval x < 0 := by
          intro x hxS
          have hxc : ∀ q, x ≠ c q := fun q heq ↦ hc_not q (heq ▸ hxS)
          have hprod := (prod_C_sub_X_eval_sign_and_pos hc_pos hxc).2
          have hcs_lt : cStar < x := by
            have : sInf S ≤ x := csInf_le hS_comp.bddBelow hxS
            dsimp [cStar]; linarith
          have hPx : P.eval x = (-1 : ℝ) ^ (Finset.univ.filter fun q ↦ c q < x).card := by
            simpa [hσ1] using hc_val x hxS
          have hQ0eq : Q₀.eval x = (cStar - x) * (∏ q : Fin m, (C (c q) - X)).eval x := by
            simp [Q₀]
          rw [hQ0eq, hPx]
          have hrew : (-1 : ℝ) ^ (Finset.univ.filter fun q ↦ c q < x).card *
              ((cStar - x) * (∏ q : Fin m, (C (c q) - X)).eval x) =
              (cStar - x) * ((-1 : ℝ) ^ (Finset.univ.filter fun q ↦ c q < x).card *
                (∏ q : Fin m, (C (c q) - X)).eval x) := by ring
          rw [hrew]
          exact mul_neg_of_neg_of_pos (sub_neg.mpr hcs_lt) hprod
        exact exists_perturbation_contradiction Q₀ hQ₀_deg hQ₀_0 hQ₀_neg
      · let Q₀ : ℝ[X] := ∏ q : Fin m, (C (c q) - X)
        have hQ₀_deg : Q₀.natDegree ≤ k := (natDegree_prod_C_sub_X_le c).trans hm_lt.le
        have hQ₀_0 : 0 < Q₀.eval 0 :=
          (prod_C_sub_X_eval_sign_and_pos hc_pos (x := 0) (fun q ↦ (hc_pos q).ne)).1
        have hQ₀_neg : ∀ x ∈ S, P.eval x * Q₀.eval x < 0 := by
          intro x hxS
          have hxc : ∀ q, x ≠ c q := fun q heq ↦ hc_not q (heq ▸ hxS)
          have hprod := (prod_C_sub_X_eval_sign_and_pos hc_pos hxc).2
          have hPx : P.eval x = -((-1 : ℝ) ^ (Finset.univ.filter fun q ↦ c q < x).card) := by
            simpa [hσm1] using hc_val x hxS
          rw [hPx, neg_mul]
          exact neg_lt_zero.mpr hprod
        exact exists_perturbation_contradiction Q₀ hQ₀_deg hQ₀_0 hQ₀_neg
  · exfalso
    have h1_deg : (1 : ℝ[X]).natDegree ≤ k := by simp
    have h1_0 : 0 < (1 : ℝ[X]).eval 0 := by simp
    have h1_neg : ∀ x ∈ S, P.eval x * (1 : ℝ[X]).eval x < 0 := fun x hx ↦
      False.elim (hS_ne ⟨x, hx⟩)
    exact exists_perturbation_contradiction 1 h1_deg h1_0 h1_neg

private lemma eq_C_leadingCoeff_mul_prod_roots_of_alternating {k : ℕ} {R : ℝ} {K : Set ℝ}
    (hK_sub : K ⊆ Set.Icc 0 R) {P : ℝ[X]} (hP_deg : P.natDegree ≤ k) (hP0 : 1 < P.eval 0)
    {t : Fin (k + 1) → ℝ} (ht_mono : StrictMono t) (ht_mem : ∀ i, t i ∈ K)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht_val : ∀ i, P.eval (t i) = σ * (-1 : ℝ) ^ (i : ℕ)) :
    ∃ r : Fin k → ℝ, (∀ j, 0 < r j ∧ r j ≤ R) ∧
      P = C P.leadingCoeff * ∏ j : Fin k, (X - C (r j)) := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, eval_zero] at hP0; linarith
  have hroot_ex : ∀ j : Fin k, ∃ x ∈ Set.Ioo (t j.castSucc) (t j.succ), P.eval x = 0 := by
    intro j
    have hj_lt : t j.castSucc < t j.succ := ht_mono j.castSucc_lt_succ
    have ha := ht_val j.castSucc
    have hb := ht_val j.succ
    rw [Fin.val_castSucc] at ha
    rw [Fin.val_succ, pow_succ] at hb
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hneg1_sq : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hprod_neg : P.eval (t j.castSucc) * P.eval (t j.succ) = -1 := by
      rw [ha, hb]
      calc
        (σ * (-1 : ℝ) ^ (j : ℕ)) * (σ * ((-1 : ℝ) ^ (j : ℕ) * -1))
            = - (σ ^ 2 * ((-1 : ℝ) ^ (j : ℕ)) ^ 2) := by ring
        _ = -1 := by rw [hσ2, hneg1_sq, mul_one]
    rcases lt_or_gt_of_ne (show P.eval (t j.castSucc) ≠ 0 from fun h0 ↦ by
        rw [h0, zero_mul] at hprod_neg; norm_num at hprod_neg) with hneg | hpos
    · have hb_pos : 0 < P.eval (t j.succ) := by nlinarith
      exact intermediate_value_Ioo hj_lt.le P.continuous.continuousOn ⟨hneg, hb_pos⟩
    · have hb_neg : P.eval (t j.succ) < 0 := by nlinarith
      exact intermediate_value_Ioo' hj_lt.le P.continuous.continuousOn ⟨hb_neg, hpos⟩
  choose r hr_mem hr_eval using hroot_ex
  have hr_mono : StrictMono r := fun i j hij ↦
    ((hr_mem i).2.trans_le (ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hr_mem j).1
  have hr_inj : Function.Injective r := hr_mono.injective
  have hr_bounds : ∀ j, 0 < r j ∧ r j ≤ R := fun j ↦ by
    have h0_lt_tj : 0 < t j.castSucc := by
      by_cases h0 : t j.castSucc = 0
      · have ha := ht_val j.castSucc
        rw [h0] at ha
        rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ (j.castSucc : ℕ) with h | h <;>
          linarith
      · exact lt_of_le_of_ne (hK_sub (ht_mem j.castSucc)).1 (Ne.symm h0)
    exact ⟨h0_lt_tj.trans (hr_mem j).1, (hr_mem j).2.le.trans (hK_sub (ht_mem j.succ)).2⟩
  let D : ℝ[X] := ∏ j : Fin k, (X - C (r j))
  have hD_monic : D.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)
  have hD_deg : D.natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)]
    simp
  have hD_dvd : D ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ dvd_iff_isRoot.mpr (hr_eval j)
    intro i _ j _ hij
    exact pairwise_coprime_X_sub_C hr_inj hij
  rcases hD_dvd with ⟨U, hP_eq⟩
  have hU_ne : U ≠ 0 := fun hU ↦ by rw [hU, mul_zero] at hP_eq; exact hP_ne hP_eq
  have hU_deg : U.natDegree = 0 := by
    have hsum := natDegree_mul hD_monic.ne_zero hU_ne
    rw [← hP_eq, hD_deg] at hsum
    omega
  rw [eq_C_of_natDegree_eq_zero hU_deg] at hP_eq
  have hlc : P.leadingCoeff = U.coeff 0 := by
    have h := congrArg leadingCoeff hP_eq
    rw [leadingCoeff_mul, hD_monic.leadingCoeff, one_mul, leadingCoeff_C] at h
    exact h
  refine ⟨r, hr_bounds, ?_⟩
  rw [hlc]
  exact hP_eq.trans (mul_comm _ _)

private lemma gapCollapse_props {R : ℝ} (hR : 0 < R) {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Icc 0 R) (hK_pos : 0 < volume.real K) :
    let φ : ℝ → ℝ := fun x ↦ R - volume.real (K ∩ Set.Icc x R)
    let L' : ℝ := volume.real K
    0 < L' ∧ L' ≤ R ∧
      (∀ x y : ℝ, |φ x - φ y| ≤ |x - y|) ∧
      (∀ x : ℝ, x ≤ R → x ≤ φ x) ∧
      Set.Ico (R - L') R ⊆ φ '' K := by
  intro φ L'
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hL'_pos : 0 < L' := hK_pos
  have hL'_le_R : L' ≤ R := by
    have hmono := measureReal_mono hK_sub (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
    simpa [L', Real.volume_real_Icc_of_le hR.le] using hmono
  have hmono_φ : Monotone φ := fun x y hxy ↦ by
    dsimp [φ]
    have hsub : K ∩ Set.Icc y R ⊆ K ∩ Set.Icc x R :=
      Set.inter_subset_inter_right K (Set.Icc_subset_Icc_left hxy)
    have hle := measureReal_mono hsub (ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left))
    linarith
  have hsub_le : ∀ x y : ℝ, x ≤ y → φ y - φ x ≤ y - x := fun x y hxy ↦ by
    dsimp [φ]
    have hdiff_eq : (K ∩ Set.Icc x R) \ (K ∩ Set.Icc y R) = K ∩ Set.Ico x y := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨⟨hzK, hxz, hzR⟩, hnot⟩
        refine ⟨hzK, hxz, ?_⟩
        by_contra hle
        push Not at hle
        exact hnot ⟨hzK, hle, hzR⟩
      · rintro ⟨hzK, hxz, hzy⟩
        exact ⟨⟨hzK, hxz, (hK_sub hzK).2⟩, fun h ↦ by linarith [h.2.1]⟩
    have hmeas_y : MeasurableSet (K ∩ Set.Icc y R) :=
      hK_comp.measurableSet.inter measurableSet_Icc
    have hfin_x : volume (K ∩ Set.Icc x R) ≠ ⊤ :=
      ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left)
    have hsub_xy : K ∩ Set.Icc y R ⊆ K ∩ Set.Icc x R :=
      Set.inter_subset_inter_right K (Set.Icc_subset_Icc_left hxy)
    have hreal_diff :
        volume.real (K ∩ Set.Icc x R) - volume.real (K ∩ Set.Icc y R) =
          volume.real (K ∩ Set.Ico x y) := by
      rw [← hdiff_eq, measureReal_sdiff hsub_xy hmeas_y hfin_x]
    have hle_Ico : volume.real (K ∩ Set.Ico x y) ≤ y - x := by
      have h1 := measureReal_mono (Set.inter_subset_right : K ∩ Set.Ico x y ⊆ Set.Ico x y)
        (by simp : volume (Set.Ico x y) ≠ ⊤)
      simpa [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hxy)] using h1
    linarith
  have hLip : ∀ x y : ℝ, |φ x - φ y| ≤ |x - y| := fun x y ↦ by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_sub_comm (φ x) (φ y),
        abs_of_nonneg (sub_nonneg.mpr (hmono_φ hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hsub_le x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono_φ hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hsub_le y x hyx
  have hφ_R : φ R = R := by
    have hsubR : K ∩ Set.Icc R R ⊆ {R} := fun z hz ↦ by
      have : z = R := le_antisymm hz.2.2 hz.2.1
      simp [this]
    have hvol0 : volume (K ∩ Set.Icc R R) = 0 :=
      measure_mono_null hsubR (measure_singleton R)
    have hreal0 : volume.real (K ∩ Set.Icc R R) = 0 := by
      rw [Measure.real, hvol0, ENNReal.toReal_zero]
    dsimp [φ]
    rw [hreal0, sub_zero]
  have hge_id : ∀ x : ℝ, x ≤ R → x ≤ φ x := fun x hxR ↦ by
    have h1 := hsub_le x R hxR
    rw [hφ_R] at h1
    linarith
  have hφ_0 : φ 0 = R - L' := by
    have hinter : K ∩ Set.Icc 0 R = K := Set.inter_eq_left.mpr hK_sub
    simp [φ, L', hinter]
  have hcont_φ : Continuous φ :=
    continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {y} hy ↦ by
        rw [Real.dist_eq] at hy ⊢
        exact (hLip y x).trans_lt hy⟩
  have hsurj : Set.Ico (R - L') R ⊆ φ '' K := by
    intro y hy
    let A : Set ℝ := {x ∈ Set.Icc 0 R | φ x ≤ y}
    have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hR.le⟩, by rw [hφ_0]; exact hy.1⟩
    have hA_comp : IsCompact A :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (isClosed_Iic.preimage hcont_φ)) (fun _ hx ↦ hx.1)
    set x₀ : ℝ := sSup A
    have hx₀_mem : x₀ ∈ A := hA_comp.isClosed.csSup_mem ⟨0, h0A⟩ hA_comp.bddAbove
    have hx₀_lt_R : x₀ < R := by
      refine lt_of_le_of_ne hx₀_mem.1.2 fun heq ↦ ?_
      have hle := hx₀_mem.2
      rw [heq, hφ_R] at hle
      exact not_lt_of_ge hle hy.2
    have hx₀_in_K : x₀ ∈ K := by
      by_contra hnotK
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl x₀ hnotK
      let x₁ : ℝ := min R (x₀ + δ / 2)
      have hx₀_lt_x₁ : x₀ < x₁ := lt_min hx₀_lt_R (by linarith)
      have hx₁_Icc : x₁ ∈ Set.Icc 0 R := ⟨hx₀_mem.1.1.trans hx₀_lt_x₁.le, min_le_left _ _⟩
      have hinter_eq : K ∩ Set.Icc x₀ R = K ∩ Set.Icc x₁ R := by
        ext z
        refine ⟨fun ⟨hzK, hzx₀, hzR⟩ ↦ ⟨hzK, ?_, hzR⟩,
          fun ⟨hzK, hzx₁, hzR⟩ ↦ ⟨hzK, hx₀_lt_x₁.le.trans hzx₁, hzR⟩⟩
        by_contra hlt
        push Not at hlt
        have hz_ball : z ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzx₀)]
          have : x₁ ≤ x₀ + δ / 2 := min_le_right _ _
          linarith
        exact hδ_ball hz_ball hzK
      have hφ_eq : φ x₁ = φ x₀ := by simp [φ, hinter_eq]
      have hx₁_A : x₁ ∈ A := ⟨hx₁_Icc, hφ_eq ▸ hx₀_mem.2⟩
      linarith [le_csSup hA_comp.bddAbove hx₁_A]
    have hφ_eq_y : φ x₀ = y := by
      refine le_antisymm hx₀_mem.2 ?_
      by_contra hlt
      push Not at hlt
      let η : ℝ := min (R - x₀) ((y - φ x₀) / 2)
      have hη_pos : 0 < η := lt_min (sub_pos.mpr hx₀_lt_R) (by linarith)
      let x₁ : ℝ := x₀ + η
      have hx₁_Icc : x₁ ∈ Set.Icc 0 R := ⟨by linarith [hx₀_mem.1.1], by
        have : η ≤ R - x₀ := min_le_left _ _; linarith⟩
      have hφx₁_le : φ x₁ ≤ y := by
        have hstep : φ x₁ - φ x₀ ≤ η := by
          have := hsub_le x₀ x₁ (by linarith)
          simpa [x₁] using this
        have : η ≤ (y - φ x₀) / 2 := min_le_right _ _
        linarith
      have hx₁_A : x₁ ∈ A := ⟨hx₁_Icc, hφx₁_le⟩
      linarith [le_csSup hA_comp.bddAbove hx₁_A]
    exact ⟨x₀, hx₀_in_K, hφ_eq_y⟩
  exact ⟨hL'_pos, hL'_le_R, hLip, hge_id, hsurj⟩

private lemma eval_T_mono_Ici_one (n : ℕ) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    (Chebyshev.T ℝ n).eval u ≤ (Chebyshev.T ℝ n).eval v := by
  have hv : 1 ≤ v := hu.trans huv
  rw [← Real.cosh_arcosh hu, ← Real.cosh_arcosh hv, Chebyshev.T_real_cosh, Chebyshev.T_real_cosh,
    Real.cosh_le_cosh, abs_of_nonneg (by positivity [Real.arcosh_nonneg hu]),
    abs_of_nonneg (by positivity [Real.arcosh_nonneg hv])]
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (zero_lt_one.trans_le hu) (zero_lt_one.trans_le hv)).mpr huv)
    (Nat.cast_nonneg' n)

private lemma chebyshev_remez_compact_unit {k : ℕ} {R : ℝ} (hR : 0 < R) {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Set.Icc 0 R) (hK_pos : 0 < volume.real K)
    {Q : ℝ[X]} (hQ_deg : Q.natDegree ≤ k) (hQ_bnd : ∀ x ∈ K, |Q.eval x| ≤ 1) :
    |Q.eval 0| ≤ (Chebyshev.T ℝ k).eval (2 * R / volume.real K - 1) := by
  set L' : ℝ := volume.real K
  have hL'_pos : 0 < L' := hK_pos
  have hL'_le_R : L' ≤ R := by
    have hmono := measureReal_mono hK_sub (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
    simpa [L', Real.volume_real_Icc_of_le hR.le] using hmono
  have harg_ge1 : 1 ≤ 2 * R / L' - 1 := by
    have hdiv : 1 ≤ R / L' := (one_le_div hL'_pos).mpr hL'_le_R
    have hmul : 2 ≤ 2 * (R / L') := by linarith
    rw [← mul_div_assoc] at hmul
    linarith
  have hT_ge1 : 1 ≤ (Chebyshev.T ℝ k).eval (2 * R / L' - 1) :=
    Chebyshev.one_le_eval_T_real k harg_ge1
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | _hk_pos
  · subst hk0
    have hQ_const := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ_deg)
    have hK_ne : K.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [L', hne] at hL'_pos
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have h1 := hQ_bnd x₀ hx₀
    rw [hQ_const] at h1 ⊢
    simp only [eval_C] at h1 ⊢
    exact h1.trans hT_ge1
  · obtain ⟨P, hP_deg, hP_bnd, hP_max⟩ := exists_extremal_poly_on_compact hK_pos
    have hQ_le_P0 : |Q.eval 0| ≤ P.eval 0 := by
      refine abs_le.mpr ⟨?_, hP_max Q hQ_deg hQ_bnd⟩
      have hneg : (-Q).natDegree ≤ k := by simpa using hQ_deg
      have hneg_bnd : ∀ x ∈ K, |(-Q).eval x| ≤ 1 := fun x hx ↦ by
        simpa [eval_neg, abs_neg] using hQ_bnd x hx
      have h1 := hP_max (-Q) hneg hneg_bnd
      simp only [eval_neg] at h1
      linarith
    rcases le_or_gt (P.eval 0) 1 with hP_le1 | hP_gt1
    · exact hQ_le_P0.trans (hP_le1.trans hT_ge1)
    · obtain ⟨t, σ, ht_mono, ht_mem, hσ, ht_val⟩ :=
        exists_chebyshev_alternating_on_compact hK_comp hK_sub hK_pos hP_deg hP_bnd hP_max
          hP_gt1
      obtain ⟨r, hr_bounds, hP_eq⟩ :=
        eq_C_leadingCoeff_mul_prod_roots_of_alternating hK_sub hP_deg hP_gt1 ht_mono ht_mem hσ
          ht_val
      let φ : ℝ → ℝ := fun x ↦ R - volume.real (K ∩ Set.Icc x R)
      obtain ⟨_, _, hLip, hge_id, hsurj⟩ := gapCollapse_props hR hK_comp hK_sub hK_pos
      let Ptilde : ℝ[X] := C P.leadingCoeff * ∏ j : Fin k, (X - C (φ (r j)))
      have hPtilde_deg : Ptilde.natDegree ≤ k := by
        refine natDegree_mul_le.trans ?_
        have hCdeg : (C P.leadingCoeff).natDegree = 0 := natDegree_C _
        have hprod := natDegree_prod_X_sub_C_le (fun j ↦ φ (r j))
        omega
      have hPtilde_Ico : ∀ y ∈ Set.Ico (R - L') R, |Ptilde.eval y| ≤ 1 := by
        intro y hy
        obtain ⟨x, hxK, rfl⟩ := hsurj hy
        have hPtilde_eval : Ptilde.eval (φ x) =
            P.leadingCoeff * ∏ j : Fin k, (φ x - φ (r j)) := by
          simp [Ptilde, eval_prod]
        have hP_eval : P.eval x = P.leadingCoeff * ∏ j : Fin k, (x - r j) := by
          conv_lhs => rw [hP_eq]
          simp [eval_prod]
        have habs_le : |Ptilde.eval (φ x)| ≤ |P.eval x| := by
          rw [hPtilde_eval, hP_eval, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
          exact mul_le_mul_of_nonneg_left (prod_abs_le_prod_abs fun j ↦ hLip x (r j))
            (abs_nonneg _)
        exact habs_le.trans (hP_bnd x hxK)
      have hPtilde_Icc : ∀ y ∈ Set.Icc (R - L') R, |Ptilde.eval y| ≤ 1 := by
        have hsub : closure (Set.Ico (R - L') R) ⊆ {y : ℝ | |Ptilde.eval y| ≤ 1} :=
          (isClosed_le Ptilde.continuous.abs continuous_const).closure_subset_iff.mpr hPtilde_Ico
        rwa [closure_Ico (sub_lt_self R hL'_pos).ne] at hsub
      have hP_le_Ptilde0 : P.eval 0 ≤ |Ptilde.eval 0| := by
        have hP_eval0 : P.eval 0 = P.leadingCoeff * ∏ j : Fin k, (-r j) := by
          conv_lhs => rw [hP_eq]
          simp [eval_prod]
        have hPtilde_eval0 : Ptilde.eval 0 = P.leadingCoeff * ∏ j : Fin k, (-φ (r j)) := by
          simp [Ptilde, eval_prod]
        refine (le_abs_self _).trans ?_
        rw [hP_eval0, hPtilde_eval0, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left (prod_abs_le_prod_abs fun j ↦ ?_) (abs_nonneg _)
        have hrj_pos := (hr_bounds j).1
        have hrj_le := (hr_bounds j).2
        have hφrj_ge := hge_id (r j) hrj_le
        rw [abs_neg, abs_neg, abs_of_pos hrj_pos, abs_of_pos (hrj_pos.trans_le hφrj_ge)]
        exact hφrj_ge
      have hmarkov := abs_eval_le_T_subinterval_of_mem_Icc
        (natDegree_le_iff_coeff_eq_zero.mp hPtilde_deg) (a := 0) (b := R) (c := R - L') (d := R)
        (M := 1) (sub_nonneg.mpr hL'_le_R) (sub_lt_self R hL'_pos) le_rfl hPtilde_Icc
        (t := 0) ⟨le_rfl, hR.le⟩
      have harg_eq : (2 * (R - 0) / (R - (R - L')) - 1) = 2 * R / L' - 1 := by ring
      rw [harg_eq, mul_one] at hmarkov
      exact (hQ_le_P0.trans hP_le_Ptilde0).trans hmarkov

/-- **One-dimensional Chebyshev–Remez inequality**: for $Q \in \mathbb{R}[X]$ of degree $\le k$,
$R > 0$, measurable $E \subseteq [0, R]$ with $0 < L \le \mathrm{vol}(E)$, and $|Q(x)| \le \delta$
on $E$ ($\delta \ge 0$),
$$|Q(0)| \le T_k\!\left(\frac{2R}{L} - 1\right)\delta.$$ -/
theorem abs_eval_zero_le_chebyshev_remez {k : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ k)
    {R L δ : ℝ} (hR : 0 < R) {E : Set ℝ} (hE_sub : E ⊆ Set.Icc 0 R) (hE_meas : MeasurableSet E)
    (hL_pos : 0 < L) (hL_le : L ≤ volume.real E) (hδ : 0 ≤ δ) (hQ : ∀ x ∈ E, |Q.eval x| ≤ δ) :
    |Q.eval 0| ≤ (Chebyshev.T ℝ k).eval (2 * R / L - 1) * δ := by
  have hE_le_R : volume.real E ≤ R := by
    have hmono := measureReal_mono hE_sub (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
    simpa [Real.volume_real_Icc_of_le hR.le] using hmono
  have hL_le_R : L ≤ R := hL_le.trans hE_le_R
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have hE_inf : E.Infinite := fun hfin ↦ by
      have h0 : volume E = 0 := hfin.measure_zero volume
      have h0' : volume.real E = 0 := by simp [Measure.real, h0]
      linarith
    have hQ_zero : Q = 0 := eq_zero_of_infinite_isRoot Q (hE_inf.mono fun x hx ↦ by
      simpa [IsRoot] using abs_nonpos_iff.mp (hQ x hx))
    simp [hQ_zero]
  · let Q₁ : ℝ[X] := C δ⁻¹ * Q
    have hQ₁_deg : Q₁.natDegree ≤ k := (natDegree_C_mul_le _ _).trans hdeg
    have hQ₁_bnd : ∀ x ∈ E, |Q₁.eval x| ≤ 1 := fun x hx ↦ by
      simp only [Q₁, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
      exact inv_mul_le_one_of_le₀ (hQ x hx) hδ_pos.le
    suffices h1 : |Q₁.eval 0| ≤ (Chebyshev.T ℝ k).eval (2 * R / L - 1) by
      have hev : |Q₁.eval 0| = δ⁻¹ * |Q.eval 0| := by
        simp [Q₁, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
      rw [hev, inv_mul_le_iff₀ hδ_pos, mul_comm] at h1
      exact h1
    have happrox : ∀ L' : ℝ, 0 < L' → L' < L →
        |Q₁.eval 0| ≤ (Chebyshev.T ℝ k).eval (2 * R / L' - 1) := fun L' hL'_pos hL'_lt ↦ by
      have hlt_meas : ENNReal.ofReal L' < volume E := by
        have hE_fin : volume E ≠ ⊤ :=
          ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤) (measure_mono hE_sub)
        rw [← ENNReal.ofReal_toReal hE_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff (hL'_pos.trans (hL'_lt.trans_le hL_le))).mpr
          (hL'_lt.trans_le hL_le)
      obtain ⟨K, hKE, hK_comp, hK_lt⟩ := hE_meas.exists_lt_isCompact hlt_meas
      have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
      have hK_pos_enn : 0 < volume K := lt_of_le_of_lt zero_le hK_lt
      have hK_pos : 0 < volume.real K :=
        ENNReal.toReal_pos hK_pos_enn.ne' hK_fin
      have hL'_lt_K : L' < volume.real K := by
        rw [← ENNReal.ofReal_toReal hK_fin] at hK_lt
        exact (ENNReal.ofReal_lt_ofReal_iff hK_pos).mp hK_lt
      have hK_sub : K ⊆ Set.Icc 0 R := hKE.trans hE_sub
      have h1 := chebyshev_remez_compact_unit hR hK_comp hK_sub hK_pos hQ₁_deg
        (fun x hx ↦ hQ₁_bnd x (hKE hx))
      have hK_le_R : volume.real K ≤ R := by
        have hmono := measureReal_mono hK_sub (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
        simpa [Real.volume_real_Icc_of_le hR.le] using hmono
      have hu1 : 1 ≤ 2 * R / volume.real K - 1 := by
        have hdiv : 1 ≤ R / volume.real K := (one_le_div hK_pos).mpr hK_le_R
        have hmul : 2 ≤ 2 * (R / volume.real K) := by linarith
        rw [← mul_div_assoc] at hmul
        linarith
      have huv : 2 * R / volume.real K - 1 ≤ 2 * R / L' - 1 := by
        have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * R) hL'_pos hL'_lt_K.le
        linarith
      exact h1.trans (eval_T_mono_Ici_one k hu1 huv)
    have hcont : ContinuousAt (fun t : ℝ ↦ (Chebyshev.T ℝ k).eval (2 * R / t - 1)) L := by
      have hdiv : ContinuousAt (fun t : ℝ ↦ 2 * R / t - 1) L :=
        (continuousAt_const.div continuousAt_id hL_pos.ne').sub continuousAt_const
      exact (Chebyshev.T ℝ k).continuous.continuousAt.comp hdiv
    have _ : Filter.NeBot (nhdsWithin L (Set.Ioo 0 L)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hL_pos.ne]
      exact ⟨hL_pos.le, le_rfl⟩
    refine le_of_tendsto_of_tendsto (b := nhdsWithin L (Set.Ioo 0 L)) tendsto_const_nhds
      (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioo 0 L)] with t ht
    exact happrox t ht.1 ht.2

private lemma eval_T_two_mul_div_sub_one_le_exp (k : ℕ) {R L : ℝ} (hL_pos : 0 < L)
    (hL_le : L ≤ R) :
    (Chebyshev.T ℝ k).eval (2 * R / L - 1) ≤ Real.exp (2 * (k : ℝ) * Real.sqrt ((R - L) / L)) := by
  let t : ℝ := Real.sqrt ((R - L) / L)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = (R - L) / L := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hL_le) hL_pos.le)
  let s : ℝ := Real.sqrt (1 + t ^ 2) + t
  have hs_ge1 : 1 ≤ s := by
    have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
    dsimp [s]
    linarith
  let r : ℝ := s ^ 2
  have hr_ge1 : 1 ≤ r := one_le_pow₀ hs_ge1
  have hs_conj : s * (Real.sqrt (1 + t ^ 2) - t) = 1 := by
    have h1 : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [s]
    linear_combination h1
  have hr_inv : r⁻¹ = (Real.sqrt (1 + t ^ 2) - t) ^ 2 := by
    have hprod : r * (Real.sqrt (1 + t ^ 2) - t) ^ 2 = 1 := by
      calc
        s ^ 2 * (Real.sqrt (1 + t ^ 2) - t) ^ 2 = (s * (Real.sqrt (1 + t ^ 2) - t)) ^ 2 := by
          ring
        _ = 1 ^ 2 := by rw [hs_conj]
        _ = 1 := one_pow 2
    exact inv_eq_of_mul_eq_one_right hprod
  have harg : (r + r⁻¹) / 2 = 2 * R / L - 1 := by
    have h1 : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : (r + r⁻¹) / 2 = (Real.sqrt (1 + t ^ 2)) ^ 2 + t ^ 2 := by
      rw [hr_inv]
      dsimp [r, s]
      ring
    rw [h2, h1, ht_sq]
    field_simp [hL_pos.ne']
    ring
  have hs_le_exp : s ≤ Real.exp t := by
    have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (t ^ 2)]
    have hsum_le : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg ht_nn 3
      simpa [Finset.sum_range_succ, Nat.factorial, div_eq_mul_inv, add_assoc] using h
    dsimp [s]
    linarith
  have hr_le_exp : r ≤ Real.exp (2 * t) := by
    calc
      r = s ^ 2 := rfl
      _ ≤ (Real.exp t) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hs_ge1) hs_le_exp 2
      _ = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
  calc
    (Chebyshev.T ℝ k).eval (2 * R / L - 1) = (Chebyshev.T ℝ k).eval ((r + r⁻¹) / 2) := by
      rw [harg]
    _ ≤ r ^ k := eval_T_real_half_add_inv_le_pow k hr_ge1
    _ ≤ (Real.exp (2 * t)) ^ k := pow_le_pow_left₀ (zero_le_one.trans hr_ge1) hr_le_exp k
    _ = Real.exp (2 * (k : ℝ) * t) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Exponential one-dimensional Remez inequality**: for $Q \in \mathbb{R}[X]$ of degree $\le k$,
$R > 0$, measurable $E \subseteq [0, R]$ with $0 < L \le \mathrm{vol}(E)$, and $|Q(x)| \le \delta$
on $E$ ($\delta \ge 0$),
$$|Q(0)| \le \exp\!\left(2k\sqrt{\frac{R - L}{L}}\right)\delta.$$ -/
theorem abs_eval_zero_le_exp_remez {k : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ k)
    {R L δ : ℝ} (hR : 0 < R) {E : Set ℝ} (hE_sub : E ⊆ Set.Icc 0 R) (hE_meas : MeasurableSet E)
    (hL_pos : 0 < L) (hL_le : L ≤ volume.real E) (hδ : 0 ≤ δ) (hQ : ∀ x ∈ E, |Q.eval x| ≤ δ) :
    |Q.eval 0| ≤ Real.exp (2 * (k : ℝ) * Real.sqrt ((R - L) / L)) * δ := by
  have hE_le_R : volume.real E ≤ R := by
    have hmono := measureReal_mono hE_sub (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
    simpa [Real.volume_real_Icc_of_le hR.le] using hmono
  exact (abs_eval_zero_le_chebyshev_remez hdeg hR hE_sub hE_meas hL_pos hL_le hδ hQ).trans
    (mul_le_mul_of_nonneg_right (eval_T_two_mul_div_sub_one_le_exp k hL_pos (hL_le.trans hE_le_R))
      hδ)

/-- **Quarter-loss exponential one-dimensional Remez inequality**: under the hypotheses of
`Polynomial.abs_eval_zero_le_exp_remez` together with $R - L \le R / 4$ (equivalently
$3 R \le 4 L$),
$$|Q(0)| \le \exp\!\left(4k\sqrt{\frac{R - L}{R}}\right)\delta.$$ -/
theorem abs_eval_zero_le_exp_remez_quarter {k : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ k)
    {R L δ : ℝ} (hR : 0 < R) {E : Set ℝ} (hE_sub : E ⊆ Set.Icc 0 R) (hE_meas : MeasurableSet E)
    (hL_pos : 0 < L) (hL_le : L ≤ volume.real E) (hquarter : R - L ≤ R / 4)
    (hδ : 0 ≤ δ) (hQ : ∀ x ∈ E, |Q.eval x| ≤ δ) :
    |Q.eval 0| ≤ Real.exp (4 * (k : ℝ) * Real.sqrt ((R - L) / R)) * δ := by
  have hE_le_R : volume.real E ≤ R := by
    have hmono := measureReal_mono hE_sub (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
    simpa [Real.volume_real_Icc_of_le hR.le] using hmono
  have hL_le_R : L ≤ R := hL_le.trans hE_le_R
  have hL_ge : R / 4 ≤ L := by linarith
  have hdiv_le : (R - L) / L ≤ 4 * ((R - L) / R) := by
    have h1 : (R - L) / L ≤ (R - L) / (R / 4) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hL_le_R) (by positivity) hL_ge
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h1
  have hsqrt_le : Real.sqrt ((R - L) / L) ≤ 2 * Real.sqrt ((R - L) / R) := by
    have h1 := Real.sqrt_le_sqrt hdiv_le
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at h1
    exact h1
  have hexp_le : Real.exp (2 * (k : ℝ) * Real.sqrt ((R - L) / L)) ≤
      Real.exp (4 * (k : ℝ) * Real.sqrt ((R - L) / R)) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      2 * (k : ℝ) * Real.sqrt ((R - L) / L)
          ≤ 2 * (k : ℝ) * (2 * Real.sqrt ((R - L) / R)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 4 * (k : ℝ) * Real.sqrt ((R - L) / R) := by ring
  exact (abs_eval_zero_le_exp_remez hdeg hR hE_sub hE_meas hL_pos hL_le hδ hQ).trans
    (mul_le_mul_of_nonneg_right hexp_le hδ)

/-- **Extremal tightness of the one-dimensional Chebyshev–Remez inequality**: for every $k \in
\mathbb{N}$ and $0 < L \le R$, the rescaled Chebyshev polynomial
$Q(X) = T_k\bigl(\frac{2(R - X)}{L} - 1\bigr) \in \mathbb{R}[X]$ has degree at most $k$, satisfies
$|Q(x)| \le 1$ on $E = [R - L, R] \subseteq [0, R]$ (which has $\mathrm{vol}(E) = L$), and attains
exact equality $|Q(0)| = T_k\bigl(\frac{2R}{L} - 1\bigr)$ in
`Polynomial.abs_eval_zero_le_chebyshev_remez`. -/
theorem chebyshev_remez_subinterval_tight (k : ℕ) {R L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ R) :
    let Q : ℝ[X] := (Chebyshev.T ℝ k).comp (C (-2 / L) * X + C (2 * R / L - 1))
    Q.natDegree ≤ k ∧
      volume.real (Set.Icc (R - L) R) = L ∧
      (∀ x ∈ Set.Icc (R - L) R, |Q.eval x| ≤ 1) ∧
      |Q.eval 0| = (Chebyshev.T ℝ k).eval (2 * R / L - 1) := by
  intro Q
  have hlin_deg : (C (-2 / L) * X + C (2 * R / L - 1) : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C _).le.trans (Nat.zero_le 1)))
  have hQ_deg : Q.natDegree ≤ k := by
    refine natDegree_comp_le.trans ?_
    have hTdeg : (Chebyshev.T ℝ k).natDegree = k := by simp [Chebyshev.natDegree_T]
    rw [hTdeg]
    exact (Nat.mul_le_mul_left k hlin_deg).trans_eq (Nat.mul_one k)
  have hvol : volume.real (Set.Icc (R - L) R) = L := by
    rw [Real.volume_real_Icc_of_le (sub_le_self R hL_pos.le)]
    ring
  have hQbnd : ∀ x ∈ Set.Icc (R - L) R, |Q.eval x| ≤ 1 := fun x hx ↦ by
    have hmem : |-2 / L * x + (2 * R / L - 1)| ≤ 1 := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : (-2 / L) * R + (2 * R / L - 1) = -1 := by field_simp [hL_pos.ne']; ring
        have h2 : (-2 / L) * R ≤ (-2 / L) * x :=
          mul_le_mul_of_nonpos_left hx.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hL_pos.le)
        linarith
      · have h1 : (-2 / L) * (R - L) + (2 * R / L - 1) = 1 := by field_simp [hL_pos.ne']; ring
        have h2 : (-2 / L) * x ≤ (-2 / L) * (R - L) :=
          mul_le_mul_of_nonpos_left hx.1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hL_pos.le)
        linarith
    simpa [Q, eval_comp] using Chebyshev.abs_eval_T_real_le_one k hmem
  have hQ0 : |Q.eval 0| = (Chebyshev.T ℝ k).eval (2 * R / L - 1) := by
    have harg_ge1 : 1 ≤ 2 * R / L - 1 := by
      have hdiv : 1 ≤ R / L := (one_le_div hL_pos).mpr hL_le
      have hmul : 2 ≤ 2 * (R / L) := by linarith
      rw [← mul_div_assoc] at hmul
      linarith
    have hT_pos : 0 ≤ (Chebyshev.T ℝ k).eval (2 * R / L - 1) :=
      zero_le_one.trans (Chebyshev.one_le_eval_T_real k harg_ge1)
    have hev : Q.eval 0 = (Chebyshev.T ℝ k).eval (2 * R / L - 1) := by simp [Q, eval_comp]
    rw [hev, abs_of_nonneg hT_pos]
  exact ⟨hQ_deg, hvol, hQbnd, hQ0⟩

end OneDimChebyshevRemez

end Polynomial
