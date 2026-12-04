module

public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Dynamics.NilfactorGowers.HostKraCube
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Real Interpolation and Calderón Transference for Variational Averages

This module builds on `PaperLib.Dynamics.NilfactorGowers.VariationalTransfer` to supply:

1. **Real interpolation from uniform $\lambda$-jumps to $r$-variation ($r > 2$)**:
   `weak_type_rVariation_of_jump_bound` and `eLpNorm_rVariation_le_of_jump_bounds` convert
   uniform $L^q$ $\lambda$-jump bounds at two exponents $p_0 < p < p_1$ into a strong-type
   $L^p$ $r$-variation bound via dyadic shell summation and
   `TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le`.
2. **Canonical $\mathbb{Z}^d$ lattice averages and finite-support extension**:
   `polyVec`, `weightedLatticeAvg`, `polyLatticeAvg`, `primeLatticeAvg`, `vonMangoldtLatticeAvg`,
   and `eLpNorm_of_finSupport_lattice_bound` extending any finite-cutoff monotone variational
   bound from finitely supported functions on $\mathbb{Z}^d$ to all functions on $\mathbb{Z}^d$.
3. **Calderón transference**:
   `calderon_transfer_weighted`, specialized to `calderon_transfer_rVariation_poly`,
   `calderon_transfer_rVariation_prime`, `calderon_transfer_oscillation_poly`, and
   `calderon_transfer_jump_poly`, transferring $\ell^p(\mathbb{Z}^d)$ bounds to arbitrary
   invertible measure-preserving systems `(X, μ, T)` and degree-$d$ integer polynomials `P`.
-/

@[expose] public section

open Filter Set MeasureTheory MeasureTheory.VariationalTransfer
open scoped ENNReal NNReal Topology

namespace MeasureTheory.LatticeTransference

/-! ### 1. Real Interpolation: Uniform $\lambda$-Jumps Imply Strong-Type $r$-Variation ($r > 2$) -/

section JumpToVariation

private lemma natCast_le_toENNReal_of_le {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) ≤ x) :
    (n : ℝ≥0∞) ≤ x.toENNReal := by
  cases x with
  | top => simp
  | coe m =>
    rw [ENat.toENNReal_coe]
    exact Nat.cast_le.mpr (Nat.cast_le.mp h)

/-- Pointwise dyadic-shell upper bound of `r`-variation by dyadic $\lambda$-jumps
(`r > 0`, `t > 0`): `V^r(a)^r ≤ 2^r * ∑'_{k : ℤ} (2^k * t)^r * N_{2^k * t}(a)`. -/
theorem rVariationSeminorm_rpow_le_tsum_dyadic_jumps (Idx : Set ℕ) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (a : ℕ → ℂ) :
    rVariationSeminorm Idx r a ^ r ≤
      ENNReal.ofReal ((2 : ℝ) ^ r) *
        ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) *
          (jumpCountingFunction Idx ((2 : ℝ) ^ k * t) a).toENNReal := by
  classical
  have h1r : 0 < 1 / r := one_div_pos.mpr hr
  rw [rVariationSeminorm_def]
  have hrpow_sup : (⨆ (K : ℕ) (_ : 1 ≤ K) (s : Fin (K + 1) → ℕ) (_ : StrictMono s)
      (_ : ∀ j, s j ∈ Idx),
      (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r)) ^ r ≤
      ⨆ (K : ℕ) (_ : 1 ≤ K) (s : Fin (K + 1) → ℕ) (_ : StrictMono s)
        (_ : ∀ j, s j ∈ Idx),
        ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r := by
    set R := ⨆ (K : ℕ) (_ : 1 ≤ K) (s : Fin (K + 1) → ℕ) (_ : StrictMono s)
      (_ : ∀ j, s j ∈ Idx),
      ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r
    suffices h : (⨆ (K : ℕ) (_ : 1 ≤ K) (s : Fin (K + 1) → ℕ) (_ : StrictMono s)
        (_ : ∀ j, s j ∈ Idx),
        (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r)) ≤
        R ^ (1 / r) by
      calc _ ≤ (R ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow h hr.le
        _ = R := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
    refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
      iSup_le fun hmem ↦ ENNReal.rpow_le_rpow ?_ h1r.le
    exact le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
      le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl
  refine hrpow_sup.trans ?_
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  set Spos : Finset (Fin K) := Finset.univ.filter fun j ↦ 0 < ‖a (s j.succ) - a (s j.castSucc)‖
  let sh : Fin K → ℤ := fun j ↦
    ⌈Real.log (‖a (s j.succ) - a (s j.castSucc)‖ / t) / Real.log 2⌉ - 1
  have hshell : ∀ j ∈ Spos,
      (2 : ℝ) ^ sh j * t < ‖a (s j.succ) - a (s j.castSucc)‖ ∧
      ‖a (s j.succ) - a (s j.castSucc)‖ ≤ (2 : ℝ) ^ (sh j + 1) * t := fun j hj ↦ by
    have hpos : 0 < ‖a (s j.succ) - a (s j.castSucc)‖ := (Finset.mem_filter.mp hj).2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set x : ℝ := Real.log (‖a (s j.succ) - a (s j.castSucc)‖ / t) / Real.log 2
    have hlt : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have hle : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
    have hlo : (2 : ℝ) ^ sh j < ‖a (s j.succ) - a (s j.castSucc)‖ / t := by
      rw [← Real.rpow_intCast (2 : ℝ) (sh j), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Real.exp (Real.log 2 * (sh j : ℝ))
          < Real.exp (Real.log 2 * x) :=
            Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hlog2)
        _ = ‖a (s j.succ) - a (s j.castSucc)‖ / t := by
            rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log (div_pos hpos ht)]
    have hhi : ‖a (s j.succ) - a (s j.castSucc)‖ / t ≤ (2 : ℝ) ^ (sh j + 1) := by
      have hsh1 : sh j + 1 = ⌈x⌉ := by simp [sh, x]
      rw [hsh1, ← Real.rpow_intCast (2 : ℝ) ⌈x⌉,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc ‖a (s j.succ) - a (s j.castSucc)‖ / t
          = Real.exp (Real.log 2 * x) := by
            rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log (div_pos hpos ht)]
        _ ≤ Real.exp (Real.log 2 * (⌈x⌉ : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hlog2.le)
    exact ⟨(lt_div_iff₀ ht).mp hlo, (div_le_iff₀ ht).mp hhi⟩
  have hfib : ∀ k : ℤ,
      ∑ j ∈ Spos.filter fun j ↦ sh j = k,
        ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r ≤
      ENNReal.ofReal ((2 : ℝ) ^ r) *
        (ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) *
          (jumpCountingFunction Idx ((2 : ℝ) ^ k * t) a).toENNReal) := fun k ↦ by
    set Sk := Spos.filter fun j ↦ sh j = k
    rcases Nat.eq_zero_or_pos Sk.card with h0 | hpos
    · simp [Finset.card_eq_zero.mp h0]
    · let eK : Fin Sk.card ≃o Sk := Sk.orderIsoOfFin rfl
      have hc : IsJumpChain Idx ((2 : ℝ) ^ k * t) a Sk.card
          (fun i ↦ s (eK i).1.castSucc) (fun i ↦ s (eK i).1.succ) := by
        refine ⟨fun i ↦ ⟨hmem _, hmem _⟩, fun i ↦ hs (Fin.castSucc_lt_succ),
          fun i j hij ↦ hs.monotone (Fin.succ_le_castSucc_iff.mpr (eK.strictMono hij)),
          fun i ↦ ?_⟩
        have hmem_f := Finset.mem_filter.mp (eK i).2
        rw [← hmem_f.2]
        exact (hshell _ hmem_f.1).1
      have hcard_le : (Sk.card : ℝ≥0∞) ≤
          (jumpCountingFunction Idx ((2 : ℝ) ^ k * t) a).toENNReal := by
        refine natCast_le_toENNReal_of_le ?_
        rw [jumpCountingFunction_def]
        exact le_iSup_of_le Sk.card <| le_iSup_of_le hpos <|
          le_iSup_of_le (fun i ↦ s (eK i).1.castSucc) <|
          le_iSup_of_le (fun i ↦ s (eK i).1.succ) <| le_iSup_of_le hc le_rfl
      have hterm : ∀ j ∈ Sk,
          ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r ≤
            ENNReal.ofReal ((2 : ℝ) ^ r) * ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) := fun j hj ↦ by
        have hmem_f := Finset.mem_filter.mp hj
        have hhi := (hshell j hmem_f.1).2
        rw [hmem_f.2, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hhi
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖a (s j.succ) - a (s j.castSucc)‖ ^ r
            ≤ ((2 : ℝ) ^ k * 2 * t) ^ r := Real.rpow_le_rpow (norm_nonneg _) hhi hr.le
          _ = (2 * ((2 : ℝ) ^ k * t)) ^ r := by ring_nf
          _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ k * t) ^ r :=
              Real.mul_rpow (by positivity) (by positivity)
      calc ∑ j ∈ Sk, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r
          ≤ ∑ _j ∈ Sk, ENNReal.ofReal ((2 : ℝ) ^ r) * ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal ((2 : ℝ) ^ r) *
              (ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) * (Sk.card : ℝ≥0∞)) := by
            simp [mul_assoc, mul_comm]
        _ ≤ _ := by gcongr
  have hsum_pos : ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r =
      ∑ j ∈ Spos, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
    have hle0 : ‖a (s j.succ) - a (s j.castSucc)‖ ≤ 0 :=
      not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    have heq0 : ‖a (s j.succ) - a (s j.castSucc)‖ = 0 := le_antisymm hle0 (norm_nonneg _)
    simp [heq0, ENNReal.zero_rpow_of_pos hr]
  rw [hsum_pos, ← Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem sh hj)]
  calc _ ≤ ∑ k ∈ Spos.image sh, ENNReal.ofReal ((2 : ℝ) ^ r) *
            (ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) *
              (jumpCountingFunction Idx ((2 : ℝ) ^ k * t) a).toENNReal) :=
        Finset.sum_le_sum fun k _ ↦ hfib k
    _ = ENNReal.ofReal ((2 : ℝ) ^ r) * ∑ k ∈ Spos.image sh,
          ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) *
            (jumpCountingFunction Idx ((2 : ℝ) ^ k * t) a).toENNReal := by
        rw [← Finset.mul_sum]
    _ ≤ _ := by gcongr; exact sum_le_tsum _

/-- Explicit weak-type `(q, q)` constant converting uniform $L^q$ $\lambda$-jump bounds into a
weak-type `(q, q)` $r$-variation bound for `r > 2`. -/
noncomputable def weakTypeJumpConst (q r : ℝ) : ℝ≥0∞ :=
  let ε : ℝ := (r - 2) / 2
  let δ : ℝ := (r - 2) / 4
  let c₀ : ℝ := (1 - (2 : ℝ) ^ (-ε)) / (2 : ℝ) ^ r
  ENNReal.ofReal ((2 : ℝ) ^ q + c₀ ^ (-(q / 2)) * (1 - (2 : ℝ) ^ (-δ * q))⁻¹)

theorem weakTypeJumpConst_ne_top (q r : ℝ) : weakTypeJumpConst q r ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Weak-type `(q, q)` bound for `r`-variation (`r > 2`) from uniform `L^q` $\lambda$-jump bounds
at a single exponent `q > 0`, with explicit constant `weakTypeJumpConst q r`. -/
theorem weak_type_rVariation_of_jump_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Idx : Set ℕ) {q r : ℝ} (hq : 0 < q) (hr : 2 < r) {B : ℝ≥0∞}
    (A : ℕ → α → ℂ) (hA : ∀ N ∈ Idx, Measurable (A N)) {E : ℝ≥0∞}
    (hjump : ∀ lam : ℝ, 0 < lam →
      ∫⁻ x, (ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) ^ q ∂μ ≤ B * E)
    (s : ℝ≥0∞) :
    s ^ q * μ {x | s < rVariationFunctional Idx r A x} ≤ weakTypeJumpConst q r * B * E := by
  have hr0 : 0 < r := by linarith
  set ε : ℝ := (r - 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set δ : ℝ := (r - 2) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set ρ₁ : ℝ := (2 : ℝ) ^ (-ε)
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ₁_lt : ρ₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)
  set c₀ : ℝ := (1 - ρ₁) / ((2 : ℝ) ^ r)
  have hc₀ : 0 < c₀ := div_pos (sub_pos.mpr hρ₁_lt) (by positivity)
  set ρ₂ : ℝ := (2 : ℝ) ^ (-δ * q)
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ₂_lt : ρ₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  set K₀ : ℝ := (2 : ℝ) ^ q + (c₀ ^ (-(q / 2))) * (1 - ρ₂)⁻¹
  have hK_eq : weakTypeJumpConst q r = ENNReal.ofReal K₀ := rfl
  rw [hK_eq]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [ENNReal.zero_rpow_of_pos hq]
  rcases eq_or_ne s ⊤ with rfl | hst
  · simp
  set t : ℝ := s.toReal
  have ht : 0 < t := ENNReal.toReal_pos hs0 hst
  have hs_eq : s = ENNReal.ofReal t := (ENNReal.ofReal_toReal hst).symm
  rw [hs_eq]
  have hsub : {x | ENNReal.ofReal t < rVariationFunctional Idx r A x} ⊆
      {x | ENNReal.ofReal (t / 2) ≤ ENNReal.ofReal (t / 2) *
        (jumpCountingFunctional Idx (t / 2) A x).toENNReal ^ (1 / 2 : ℝ)} ∪
      ⋃ n : ℕ, {x | ENNReal.ofReal (c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) *
          (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal ^
            (1 / 2 : ℝ)} := by
    intro x hx
    change ENNReal.ofReal t < rVariationFunctional Idx r A x at hx
    by_cases hbig : jumpCountingFunctional Idx (t / 2) A x = 0
    · right
      rw [mem_iUnion]
      have hvanish : ∀ k : ℤ, -1 ≤ k →
          jumpCountingFunctional Idx ((2 : ℝ) ^ k * t) A x = 0 := fun k hk ↦ by
        have hle : t / 2 ≤ (2 : ℝ) ^ k * t := by
          have h2 : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ k :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
          rw [zpow_neg_one] at h2
          linarith [mul_le_mul_of_nonneg_right h2 ht.le]
        have hanti := jumpCountingFunction_anti_lam Idx hle (fun N ↦ A N x)
        exact nonpos_iff_eq_zero.mp (hanti.trans (le_of_eq hbig))
      by_contra hnone
      push Not at hnone
      have htsum_le :
          ENNReal.ofReal ((2 : ℝ) ^ r) *
            ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) *
              (jumpCountingFunctional Idx ((2 : ℝ) ^ k * t) A x).toENNReal ≤
          ENNReal.ofReal (t ^ r) := by
        have hneg : ∀ n : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ r) *
              (ENNReal.ofReal (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ r) *
                (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal) ≤
            ENNReal.ofReal (t ^ r) * ENNReal.ofReal ((1 - ρ₁) * ρ₁ ^ n) := fun n ↦ by
          have hlt_n : ENNReal.ofReal ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) *
              (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal ^
                (1 / 2 : ℝ) <
              ENNReal.ofReal (c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) :=
            lt_of_not_ge (hnone n)
          have hlam_pos : 0 < (2 : ℝ) ^ (-(n + 2 : ℤ)) * t := by positivity
          have hN_le : ((jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal) ≤
              ENNReal.ofReal (c₀ * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2))) := by
            have hsq := ENNReal.rpow_le_rpow hlt_n.le (by norm_num : (0 : ℝ) ≤ 2)
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hsq
            have hmul : ENNReal.ofReal ((((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ (2 : ℝ))⁻¹) *
                (ENNReal.ofReal (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ (2 : ℝ)) *
                  (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal) ≤
                ENNReal.ofReal ((((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ (2 : ℝ))⁻¹) *
                  ENNReal.ofReal
                    ((c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ^ (2 : ℝ)) := by
              gcongr
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul,
              ← ENNReal.ofReal_mul (by positivity)] at hmul
            refine hmul.trans (ENNReal.ofReal_le_ofReal ?_)
            have hinv : (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ (2 : ℝ))⁻¹ =
                (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * 2) * (t ^ (2 : ℝ))⁻¹ := by
              rw [Real.mul_rpow (by positivity) ht.le, mul_inv,
                ← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by positivity),
                ← Real.rpow_neg (by positivity)]
              congr 2; push_cast; ring
            have hlhs : (c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ^ (2 : ℝ) =
                c₀ * t ^ (2 : ℝ) * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) ht.le,
                ← Real.rpow_mul hc₀.le, ← Real.rpow_mul (by positivity)]
              have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
              have h2 : ((n + 2 : ℕ) : ℝ) * δ * 2 = ((n + 2 : ℕ) : ℝ) * (2 * δ) := by ring
              rw [h1, Real.rpow_one, h2]
            rw [hinv, hlhs]
            have h2add : (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * 2) *
                (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ)) =
                (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
            have ht2 : t ^ (2 : ℝ) * (t ^ (2 : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
            exact le_of_eq <| calc (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * 2) * (t ^ (2 : ℝ))⁻¹ *
                  (c₀ * t ^ (2 : ℝ) * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ)))
                = c₀ * (t ^ (2 : ℝ) * (t ^ (2 : ℝ))⁻¹) *
                    ((2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * 2) *
                      (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ))) := by ring
              _ = c₀ * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2)) := by rw [ht2, h2add, mul_one]
          calc ENNReal.ofReal ((2 : ℝ) ^ r) *
                (ENNReal.ofReal (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ r) *
                  (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal)
              ≤ ENNReal.ofReal ((2 : ℝ) ^ r) *
                  (ENNReal.ofReal (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ r) *
                    ENNReal.ofReal (c₀ * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2)))) := by
                gcongr
            _ = ENNReal.ofReal ((2 : ℝ) ^ r *
                  (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ r *
                    (c₀ * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2))))) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            _ ≤ ENNReal.ofReal (t ^ r * ((1 - ρ₁) * ρ₁ ^ n)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h2c : (2 : ℝ) ^ r * c₀ = 1 - ρ₁ := by
                  dsimp only [c₀]; exact mul_div_cancel₀ _ (by positivity)
                have hpow_eq : ((2 : ℝ) ^ (-(n + 2 : ℤ))) ^ r *
                    (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2)) =
                    (2 : ℝ) ^ (-ε * ((n + 2 : ℕ) : ℝ)) := by
                  rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by positivity),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  congr 1; dsimp only [ε, δ]; push_cast; ring
                have hρ_pow : (2 : ℝ) ^ (-ε * ((n + 2 : ℕ) : ℝ)) ≤ ρ₁ ^ n := by
                  have h1 : (2 : ℝ) ^ (-ε * ((n + 2 : ℕ) : ℝ)) =
                      ρ₁ ^ n * (2 : ℝ) ^ (-2 * ε) := by
                    rw [← Real.rpow_natCast ρ₁ n, ← Real.rpow_mul (by positivity),
                      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                    congr 1; push_cast; ring
                  rw [h1]
                  exact mul_le_of_le_one_right (by positivity)
                    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
                calc (2 : ℝ) ^ r * (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ r *
                      (c₀ * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2))))
                    = t ^ r * ((2 : ℝ) ^ r * c₀) *
                        (((2 : ℝ) ^ (-(n + 2 : ℤ))) ^ r *
                          (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (2 * δ + 2))) := by
                      rw [Real.mul_rpow (by positivity) ht.le]; ring
                  _ = t ^ r * (1 - ρ₁) * (2 : ℝ) ^ (-ε * ((n + 2 : ℕ) : ℝ)) := by
                      rw [h2c, hpow_eq]
                  _ ≤ t ^ r * (1 - ρ₁) * ρ₁ ^ n := by
                      have hsub1 : 0 ≤ 1 - ρ₁ := (sub_pos.mpr hρ₁_lt).le
                      gcongr
                  _ = t ^ r * ((1 - ρ₁) * ρ₁ ^ n) := by ring
            _ = ENNReal.ofReal (t ^ r) * ENNReal.ofReal ((1 - ρ₁) * ρ₁ ^ n) :=
                ENNReal.ofReal_mul (by positivity)
        have htsum_split :
            (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) *
              (jumpCountingFunctional Idx ((2 : ℝ) ^ k * t) A x).toENNReal) =
            ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ r) *
              (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal := by
          let f : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ k * t) ^ r) *
            (jumpCountingFunctional Idx ((2 : ℝ) ^ k * t) A x).toENNReal
          let φ : ℕ → ℤ := fun n ↦ -(n + 2 : ℤ)
          have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦ by
            dsimp only [φ] at h; omega
          have hsupp : Function.support f ⊆ Set.range φ := by
            intro k hk
            rw [Function.mem_support] at hk
            have hlt : k < -1 := by
              by_contra hge
              have h0 := hvanish k (not_lt.mp hge)
              apply hk
              dsimp only [f]
              rw [h0, ENat.toENNReal_zero, mul_zero]
            refine ⟨(-k - 2).toNat, ?_⟩
            dsimp only [φ]
            omega
          exact tsum_eq_tsum_of_ne_zero_bij (f := f) (g := fun n ↦ f (φ n)) (fun n ↦ φ n.1)
            (fun _ _ h ↦ Subtype.ext (hφ_inj h))
            (fun k hk ↦ by
              obtain ⟨n, hn⟩ := hsupp (Function.mem_support.mpr hk)
              exact ⟨⟨n, by simpa [hn] using hk⟩, hn⟩)
            (fun _ ↦ rfl)
        rw [htsum_split, ← ENNReal.tsum_mul_left]
        calc ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ r) *
              (ENNReal.ofReal (((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) ^ r) *
                (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal)
            ≤ ∑' n : ℕ, ENNReal.ofReal (t ^ r) * ENNReal.ofReal ((1 - ρ₁) * ρ₁ ^ n) :=
              tsum_le_tsum hneg
          _ = ENNReal.ofReal (t ^ r) * ∑' n : ℕ, ENNReal.ofReal ((1 - ρ₁) * ρ₁ ^ n) :=
              ENNReal.tsum_mul_left
          _ = ENNReal.ofReal (t ^ r) * ENNReal.ofReal (∑' n : ℕ, (1 - ρ₁) * ρ₁ ^ n) := by
              congr 1
              rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
                have := sub_pos.mpr hρ₁_lt; positivity)
                ((summable_geometric_of_lt_one hρ₁_pos.le hρ₁_lt).mul_left _)]
          _ = ENNReal.ofReal (t ^ r) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hρ₁_pos.le hρ₁_lt,
                mul_inv_cancel₀ (sub_pos.mpr hρ₁_lt).ne', ENNReal.ofReal_one, mul_one]
      have hvr := rVariationSeminorm_rpow_le_tsum_dyadic_jumps Idx hr0 ht (fun N ↦ A N x)
      have hle_t : rVariationFunctional Idx r A x ≤ ENNReal.ofReal t := by
        have h1 : rVariationFunctional Idx r A x ^ r ≤ ENNReal.ofReal t ^ r := by
          rw [ENNReal.ofReal_rpow_of_pos ht]; exact hvr.trans htsum_le
        calc rVariationFunctional Idx r A x
            = (rVariationFunctional Idx r A x ^ r) ^ (1 / r) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
          _ ≤ (ENNReal.ofReal t ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow h1 (by positivity)
          _ = ENNReal.ofReal t := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      exact not_lt_of_ge hle_t hx
    · left
      change ENNReal.ofReal (t / 2) ≤ ENNReal.ofReal (t / 2) *
        (jumpCountingFunctional Idx (t / 2) A x).toENNReal ^ (1 / 2 : ℝ)
      have hge1 : (1 : ℝ≥0∞) ≤ (jumpCountingFunctional Idx (t / 2) A x).toENNReal := by
        rcases eq_or_ne (jumpCountingFunctional Idx (t / 2) A x) ⊤ with htop | hne
        · rw [htop]; simp
        · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
          have hn0 : 1 ≤ n := by
            by_contra h0
            have hn_zero : n = 0 := by omega
            exact hbig (by rw [← hn, hn_zero]; rfl)
          rw [← hn, ENat.toENNReal_coe]; exact_mod_cast hn0
      have hsqrt1 : (1 : ℝ≥0∞) ≤
          (jumpCountingFunctional Idx (t / 2) A x).toENNReal ^ (1 / 2 : ℝ) := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by simp
          _ ≤ _ := ENNReal.rpow_le_rpow hge1 (by norm_num)
      calc ENNReal.ofReal (t / 2) = ENNReal.ofReal (t / 2) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
  have hmarkov : ∀ (c lam : ℝ), 0 < c → 0 < lam →
      μ {x | ENNReal.ofReal c ≤ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)} ≤
      ENNReal.ofReal (c ^ (-q)) * (B * E) := fun c lam hc hlam ↦ by
    have hmeas : Measurable fun x ↦ (ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) ^ q :=
      (measurable_const.mul
        (((measurable_of_countable ENat.toENNReal).comp
          (measurable_jumpCountingFunctional Idx lam hA)).pow_const _)).pow_const _
    have hcheb : ENNReal.ofReal (c ^ q) *
        μ {x | ENNReal.ofReal c ≤ ENNReal.ofReal lam *
          (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)} ≤ B * E := by
      have hsub_q : {x | ENNReal.ofReal c ≤ ENNReal.ofReal lam *
            (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)} ⊆
          {x | ENNReal.ofReal (c ^ q) ≤ (ENNReal.ofReal lam *
            (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) ^ q} := fun x hx ↦ by
        change ENNReal.ofReal c ≤ _ at hx
        change ENNReal.ofReal (c ^ q) ≤ _
        rw [← ENNReal.ofReal_rpow_of_pos hc]
        exact ENNReal.rpow_le_rpow hx hq.le
      calc ENNReal.ofReal (c ^ q) *
            μ {x | ENNReal.ofReal c ≤ ENNReal.ofReal lam *
              (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)}
          ≤ ENNReal.ofReal (c ^ q) *
              μ {x | ENNReal.ofReal (c ^ q) ≤ (ENNReal.ofReal lam *
                (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) ^ q} := by
            gcongr
        _ ≤ ∫⁻ x, (ENNReal.ofReal lam *
              (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) ^ q ∂μ :=
            mul_meas_ge_le_lintegral₀ hmeas.aemeasurable _
        _ ≤ B * E := hjump lam hlam
    calc μ {x | ENNReal.ofReal c ≤ ENNReal.ofReal lam *
            (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)}
        = ENNReal.ofReal (c ^ (-q)) * (ENNReal.ofReal (c ^ q) *
            μ {x | ENNReal.ofReal c ≤ ENNReal.ofReal lam *
              (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (c ^ (-q)) * (B * E) := by gcongr
  have hmeas_le :
      μ {x | ENNReal.ofReal t < rVariationFunctional Idx r A x} ≤
        ENNReal.ofReal ((t / 2) ^ (-q)) * (B * E) +
        ∑' n : ℕ, ENNReal.ofReal
          ((c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ^ (-q)) * (B * E) := by
    calc μ {x | ENNReal.ofReal t < rVariationFunctional Idx r A x}
        ≤ μ ({x | ENNReal.ofReal (t / 2) ≤ ENNReal.ofReal (t / 2) *
              (jumpCountingFunctional Idx (t / 2) A x).toENNReal ^ (1 / 2 : ℝ)} ∪
            ⋃ n : ℕ, {x | ENNReal.ofReal (c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) *
                (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal ^
                  (1 / 2 : ℝ)}) := measure_mono hsub
      _ ≤ μ {x | ENNReal.ofReal (t / 2) ≤ ENNReal.ofReal (t / 2) *
              (jumpCountingFunctional Idx (t / 2) A x).toENNReal ^ (1 / 2 : ℝ)} +
            ∑' n : ℕ, μ {x | ENNReal.ofReal (c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) *
                (jumpCountingFunctional Idx ((2 : ℝ) ^ (-(n + 2 : ℤ)) * t) A x).toENNReal ^
                  (1 / 2 : ℝ)} :=
          (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _)
      _ ≤ _ := add_le_add (hmarkov (t / 2) (t / 2) (by positivity) (by positivity))
          (tsum_le_tsum fun n ↦ hmarkov _ _ (by positivity) (by positivity))
  have hterm_n : ∀ n : ℕ,
      (t ^ q) * ((c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ^ (-q)) ≤
        c₀ ^ (-(q / 2)) * ρ₂ ^ n := fun n ↦ by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) ht.le,
      ← Real.rpow_mul hc₀.le, ← Real.rpow_mul (by positivity)]
    have hpow2 : (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * δ * -q) ≤ ρ₂ ^ n := by
      have h1 : (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * δ * -q) =
          ρ₂ ^ n * (2 : ℝ) ^ (-2 * δ * q) := by
        rw [← Real.rpow_natCast ρ₂ n, ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [h1]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith))
    have htq : t ^ q * t ^ (-q) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    calc t ^ q * (c₀ ^ ((1 / 2 : ℝ) * -q) * t ^ (-q) * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * δ * -q))
        = (t ^ q * t ^ (-q)) * c₀ ^ (-(q / 2)) * (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * δ * -q) := by
          have : (1 / 2 : ℝ) * -q = -(q / 2) := by ring
          rw [this]; ring
      _ ≤ 1 * c₀ ^ (-(q / 2)) * ρ₂ ^ n := by rw [htq]; gcongr
      _ = c₀ ^ (-(q / 2)) * ρ₂ ^ n := by ring
  have hbig_coeff : t ^ q * (t / 2) ^ (-q) = (2 : ℝ) ^ q := by
    rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity),
      Real.inv_rpow (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    calc t ^ q * (t ^ (-q) * (2 : ℝ) ^ q) = (t ^ q * t ^ (-q)) * (2 : ℝ) ^ q := by ring
      _ = (2 : ℝ) ^ q := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  calc ENNReal.ofReal t ^ q * μ {x | ENNReal.ofReal t < rVariationFunctional Idx r A x}
      ≤ ENNReal.ofReal (t ^ q) *
          (ENNReal.ofReal ((t / 2) ^ (-q)) * (B * E) +
          ∑' n : ℕ, ENNReal.ofReal
            ((c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ^ (-q)) * (B * E)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht]; gcongr
    _ = ENNReal.ofReal (t ^ q * (t / 2) ^ (-q)) * (B * E) +
          (∑' n : ℕ, ENNReal.ofReal
            (t ^ q * (c₀ ^ (1 / 2 : ℝ) * t * (2 : ℝ) ^ ((n + 2 : ℕ) * δ)) ^ (-q))) * (B * E) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ENNReal.tsum_mul_right]
        congr 1
        rw [← mul_assoc, ← ENNReal.tsum_mul_left]
        exact congrArg (· * (B * E)) (tsum_congr fun n ↦ (ENNReal.ofReal_mul (by positivity)).symm)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (B * E) +
          (∑' n : ℕ, ENNReal.ofReal (c₀ ^ (-(q / 2)) * ρ₂ ^ n)) * (B * E) := by
        rw [hbig_coeff]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ bot_le)
        exact tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hterm_n n)
    _ = ENNReal.ofReal K₀ * B * E := by
        have hsum_eq : ∑' n : ℕ, ENNReal.ofReal (c₀ ^ (-(q / 2)) * ρ₂ ^ n) =
            ENNReal.ofReal (c₀ ^ (-(q / 2)) * (1 - ρ₂)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
            ((summable_geometric_of_lt_one hρ₂_pos.le hρ₂_lt).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one hρ₂_pos.le hρ₂_lt]
        rw [hsum_eq, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc]

/-- **Real interpolation from uniform $\lambda$-jumps to strong-type $L^p$ $r$-variation
($r > 2$)**: if an additive family of measurable operators `A : ℕ → (α → ℂ) → (α → ℂ)` obeys
uniform $L^{p_0}$ and $L^{p_1}$ $\lambda$-jump bounds with $0 < p_0 < p < p_1$, then
`rVariationFunctional Idx r` is strong-type $(p, p)$ for every $r > 2$. -/
theorem eLpNorm_rVariation_le_of_jump_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Idx : Set ℕ) {p₀ p p₁ r : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁)
    (hr : 2 < r) {B₀ B₁ : ℝ≥0}
    (A : ℕ → (α → ℂ) → (α → ℂ))
    (hadd : ∀ N ∈ Idx, ∀ g h : α → ℂ, ∀ x, A N (g + h) x = A N g x + A N h x)
    (hmeas : ∀ N ∈ Idx, ∀ g : α → ℂ, Measurable g → Measurable (A N g))
    (hjump₀ : ∀ g : α → ℂ, Measurable g → ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ A N g) x).toENNReal ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p₀) μ ≤ (B₀ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hjump₁ : ∀ g : α → ℂ, Measurable g → ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ A N g) x).toENNReal ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p₁) μ ≤ (B₁ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p₁) μ) :
    ∃ C : ℝ≥0, ∀ g : α → ℂ, Measurable g →
      eLpNorm (rVariationFunctional Idx r (fun N ↦ A N g)) (ENNReal.ofReal p) μ ≤
        (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) μ := by
  have hp : 0 < p := hp₀.trans hlt₀
  have hp₁ : 0 < p₁ := hp.trans hlt₁
  have h1r : (1 : ℝ) ≤ r := by linarith
  have hweak_of : ∀ {q : ℝ} (hq : 0 < q) (B : ℝ≥0),
      (∀ g : α → ℂ, Measurable g → ∀ lam : ℝ, 0 < lam →
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional Idx lam (fun N ↦ A N g) x).toENNReal ^ (1 / 2 : ℝ))
          (ENNReal.ofReal q) μ ≤ (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) μ) →
      ∀ g : α → ℂ, Measurable g → ∀ s : ℝ≥0∞,
        s ^ q * μ {x | s < rVariationFunctional Idx r (fun N ↦ A N g) x} ≤
          weakTypeJumpConst q r * ((B : ℝ≥0∞) ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    intro q hq B hj g hg s
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have hq_net : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    refine weak_type_rVariation_of_jump_bound Idx hq hr (fun N ↦ A N g)
      (fun N hN ↦ hmeas N hN g hg) (fun lam hlam ↦ ?_) s
    have h1 := hj g hg lam hlam
    have hmeas_j : Measurable fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ A N g) x).toENNReal ^ (1 / 2 : ℝ) :=
      measurable_const.mul (((measurable_of_countable ENat.toENNReal).comp
        (measurable_jumpCountingFunctional Idx lam fun N hN ↦ hmeas N hN g hg)).pow_const _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_net hmeas_j.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_net hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h2
    simpa only [eNorm_eq_self] using h2
  set A₀ : ℝ≥0∞ := weakTypeJumpConst p₀ r * ((B₀ : ℝ≥0∞) ^ p₀) * ENNReal.ofReal ((2 : ℝ) ^ p₀)
  set A₁ : ℝ≥0∞ := weakTypeJumpConst p₁ r * ((B₁ : ℝ≥0∞) ^ p₁) * ENNReal.ofReal ((2 : ℝ) ^ p₁)
  have hA₀_ne : A₀ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (weakTypeJumpConst_ne_top p₀ r)
      (ENNReal.rpow_ne_top_of_nonneg hp₀.le ENNReal.coe_ne_top))
    ENNReal.ofReal_ne_top
  have hA₁_ne : A₁ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (weakTypeJumpConst_ne_top p₁ r)
      (ENNReal.rpow_ne_top_of_nonneg hp₁.le ENNReal.coe_ne_top))
    ENNReal.ofReal_ne_top
  set M_tot : ℝ≥0∞ :=
    ENNReal.ofReal (p * (1 : ℝ) ^ (p₀ - p) / (p - p₀)) * A₀ +
    ENNReal.ofReal (p * (1 : ℝ) ^ (p₁ - p) / (p₁ - p)) * A₁
  have hM_ne : M_tot ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA₀_ne,
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA₁_ne⟩
  refine ⟨(M_tot ^ (1 / p)).toNNReal, fun g hg ↦ ?_⟩
  have hMpow_ne : M_tot ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hM_ne
  rw [ENNReal.coe_toNNReal hMpow_ne]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_net : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_v : Measurable (rVariationFunctional Idx r (fun N ↦ A N g)) :=
    measurable_rVariationFunctional Idx r fun N hN ↦ hmeas N hN g hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_net hmeas_v.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_net hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  suffices hlint : ∫⁻ x, rVariationFunctional Idx r (fun N ↦ A N g) x ^ p ∂μ ≤
      M_tot * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ by
    calc (∫⁻ x, rVariationFunctional Idx r (fun N ↦ A N g) x ^ p ∂μ) ^ (1 / p)
        ≤ (M_tot * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) := ENNReal.rpow_le_rpow hlint (by positivity)
      _ = M_tot ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  refine TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
    (f := fun x ↦ ‖g x‖ₑ) (u := rVariationFunctional Idx r (fun N ↦ A N g))
    hg.eNorm.aemeasurable hmeas_v.aemeasurable
    hp₀ hlt₀ hlt₁ one_pos fun t ht ↦ ?_
  set S_hi : Set α := {x | ENNReal.ofReal (1 * t) < ‖g x‖ₑ}
  set S_lo : Set α := {x | ‖g x‖ₑ ≤ ENNReal.ofReal (1 * t)}
  have hS_hi : MeasurableSet S_hi := measurableSet_lt measurable_const hg.eNorm
  have hS_lo : MeasurableSet S_lo := measurableSet_le hg.eNorm measurable_const
  let g_hi : α → ℂ := S_hi.indicator g
  let g_lo : α → ℂ := S_lo.indicator g
  have hg_hi : Measurable g_hi := hg.indicator hS_hi
  have hg_lo : Measurable g_lo := hg.indicator hS_lo
  have hsplit_g : g = g_hi + g_lo := by
    ext x
    simp only [Pi.add_apply, g_hi, g_lo, Set.indicator_apply]
    by_cases h : x ∈ S_hi
    · have hnot : x ∉ S_lo := not_le.mpr (show ENNReal.ofReal (1 * t) < ‖g x‖ₑ from h)
      simp [h, hnot]
    · have hle : x ∈ S_lo := not_lt.mp (show ¬ ENNReal.ofReal (1 * t) < ‖g x‖ₑ from h)
      simp [h, hle]
  have hsub_t : {x | ENNReal.ofReal t < rVariationFunctional Idx r (fun N ↦ A N g) x} ⊆
      {x | ENNReal.ofReal (t / 2) < rVariationFunctional Idx r (fun N ↦ A N g_hi) x} ∪
      {x | ENNReal.ofReal (t / 2) < rVariationFunctional Idx r (fun N ↦ A N g_lo) x} := by
    intro x hx
    change ENNReal.ofReal t < rVariationFunctional Idx r (fun N ↦ A N g) x at hx
    have htri : rVariationFunctional Idx r (fun N ↦ A N g) x ≤
        rVariationFunctional Idx r (fun N ↦ A N g_hi) x +
        rVariationFunctional Idx r (fun N ↦ A N g_lo) x := by
      have hcongr : rVariationSeminorm Idx r (fun N ↦ A N g x) =
          rVariationSeminorm Idx r ((fun N ↦ A N g_hi x) + (fun N ↦ A N g_lo x)) := by
        rw [rVariationSeminorm_def, rVariationSeminorm_def]
        refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun _ ↦
          iSup_congr fun hmem ↦ ?_
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsplit_g, hadd _ (hmem j.succ) g_hi g_lo x, hadd _ (hmem j.castSucc) g_hi g_lo x]
        rfl
      simp only [rVariationFunctional_apply]
      rw [hcongr]
      exact rVariationSeminorm_add_le Idx h1r _ _
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have h1 : rVariationFunctional Idx r (fun N ↦ A N g_hi) x ≤ ENNReal.ofReal (t / 2) :=
      not_lt.mp hnot.1
    have h2 : rVariationFunctional Idx r (fun N ↦ A N g_lo) x ≤ ENNReal.ofReal (t / 2) :=
      not_lt.mp hnot.2
    have hle : rVariationFunctional Idx r (fun N ↦ A N g) x ≤ ENNReal.ofReal t := by
      calc _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) :=
            htri.trans (add_le_add h1 h2)
        _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact not_lt_of_ge hle hx
  have hpiece : ∀ {q : ℝ} (hq : 0 < q) (B : ℝ≥0) (S : Set α) (hS : MeasurableSet S)
      (hweak : ∀ s : ℝ≥0∞, s ^ q *
        μ {x | s < rVariationFunctional Idx r (fun N ↦ A N (S.indicator g)) x} ≤
        weakTypeJumpConst q r * ((B : ℝ≥0∞) ^ q) * ∫⁻ x, ‖S.indicator g x‖ₑ ^ q ∂μ),
      μ {x | ENNReal.ofReal (t / 2) < rVariationFunctional Idx r (fun N ↦ A N (S.indicator g)) x} ≤
        weakTypeJumpConst q r * ((B : ℝ≥0∞) ^ q) * ENNReal.ofReal ((2 : ℝ) ^ q) *
          ENNReal.ofReal (t ^ (-q)) * ∫⁻ x in S, ‖g x‖ₑ ^ q ∂μ := by
    intro q hq B S hS hweak
    have hw := hweak (ENNReal.ofReal (t / 2))
    have hint_eq : ∫⁻ x, ‖S.indicator g x‖ₑ ^ q ∂μ = ∫⁻ x in S, ‖g x‖ₑ ^ q ∂μ := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx, ENNReal.zero_rpow_of_pos hq]
    rw [hint_eq, ENNReal.ofReal_rpow_of_pos (by positivity)] at hw
    have hcoeff : ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ (-q)) *
        ENNReal.ofReal ((t / 2) ^ q) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hval : (2 : ℝ) ^ q * t ^ (-q) * (t / 2) ^ q = 1 := by
        rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity),
          Real.inv_rpow (by positivity)]
        have ht1 : t ^ (-q) * t ^ q = 1 := by
          rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
        have h21 : (2 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        calc (2 : ℝ) ^ q * t ^ (-q) * (t ^ q * ((2 : ℝ) ^ q)⁻¹)
            = ((2 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹) * (t ^ (-q) * t ^ q) := by ring
          _ = 1 := by rw [h21, ht1, mul_one]
      rw [hval, ENNReal.ofReal_one]
    calc μ {x | ENNReal.ofReal (t / 2) <
            rVariationFunctional Idx r (fun N ↦ A N (S.indicator g)) x}
        = (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ (-q))) *
            (ENNReal.ofReal ((t / 2) ^ q) *
              μ {x | ENNReal.ofReal (t / 2) <
                rVariationFunctional Idx r (fun N ↦ A N (S.indicator g)) x}) := by
          rw [← mul_assoc, hcoeff, one_mul]
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ (-q))) *
            (weakTypeJumpConst q r * ((B : ℝ≥0∞) ^ q) * ∫⁻ x in S, ‖g x‖ₑ ^ q ∂μ) := by
          gcongr
      _ = weakTypeJumpConst q r * ((B : ℝ≥0∞) ^ q) * ENNReal.ofReal ((2 : ℝ) ^ q) *
            ENNReal.ofReal (t ^ (-q)) * ∫⁻ x in S, ‖g x‖ₑ ^ q ∂μ := by ring
  calc μ {x | ENNReal.ofReal t < rVariationFunctional Idx r (fun N ↦ A N g) x}
      ≤ μ {x | ENNReal.ofReal (t / 2) < rVariationFunctional Idx r (fun N ↦ A N g_hi) x} +
        μ {x | ENNReal.ofReal (t / 2) < rVariationFunctional Idx r (fun N ↦ A N g_lo) x} :=
        (measure_mono hsub_t).trans (measure_union_le _ _)
    _ ≤ A₀ * ENNReal.ofReal (t ^ (-p₀)) * ∫⁻ x in S_hi, ‖g x‖ₑ ^ p₀ ∂μ +
        A₁ * ENNReal.ofReal (t ^ (-p₁)) * ∫⁻ x in S_lo, ‖g x‖ₑ ^ p₁ ∂μ :=
        add_le_add
          (hpiece hp₀ B₀ S_hi hS_hi (hweak_of hp₀ B₀ hjump₀ g_hi hg_hi))
          (hpiece hp₁ B₁ S_lo hS_lo (hweak_of hp₁ B₁ hjump₁ g_lo hg_lo))

end JumpToVariation

/-! ### 2. Canonical $\mathbb{Z}^d$ Lattice Averages and Calderón Transference -/

section CalderonTransference

/-- The canonical polynomial moment vector `(n, n^2, ..., n^d) ∈ ℤ^d`. -/
def polyVec (d : ℕ) (n : ℕ) : Fin d → ℤ :=
  fun j ↦ (n : ℤ) ^ (j.1 + 1)

@[simp]
theorem polyVec_apply (d n : ℕ) (j : Fin d) : polyVec d n j = (n : ℤ) ^ (j.1 + 1) := rfl

/-- Generic weighted average on `ℤ^d` along `polyVec d n` (`1 ≤ n ≤ N`). -/
noncomputable def weightedLatticeAvg (d : ℕ) (w : ℕ → ℕ → ℂ) (N : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, w N n * g (m + polyVec d n)

@[simp] theorem weightedLatticeAvg_apply (d : ℕ) (w : ℕ → ℕ → ℂ) (N : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    weightedLatticeAvg d w N g m = ∑ n ∈ Finset.Icc 1 N, w N n * g (m + polyVec d n) := rfl

/-- Canonical polynomial lattice average on `ℤ^d`. -/
noncomputable def polyLatticeAvg (d : ℕ) (N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g (m + polyVec d n)

@[simp] theorem polyLatticeAvg_apply (d N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    polyLatticeAvg d N g m = ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g (m + polyVec d n) := rfl

/-- Canonical prime-polynomial lattice average on `ℤ^d`. -/
noncomputable def primeLatticeAvg (d : ℕ) (N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ((Nat.primeCounting N : ℂ)⁻¹) *
    ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, g (m + polyVec d q)

@[simp] theorem primeLatticeAvg_apply (d N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    primeLatticeAvg d N g m = ((Nat.primeCounting N : ℂ)⁻¹) *
      ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, g (m + polyVec d q) := rfl

/-- Canonical von Mangoldt lattice average on `ℤ^d`. -/
noncomputable def vonMangoldtLatticeAvg (d : ℕ) (N : ℕ) (g : (Fin d → ℤ) → ℂ)
    (m : Fin d → ℤ) : ℂ :=
  ((N : ℂ)⁻¹) *
    ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * g (m + polyVec d n)

@[simp] theorem vonMangoldtLatticeAvg_apply (d N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    vonMangoldtLatticeAvg d N g m = ((N : ℂ)⁻¹) *
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * g (m + polyVec d n) := rfl

/-- Generic weighted ergodic average along an integer polynomial `P` for `T : X ≃ᵐ X`. -/
noncomputable def weightedErgodicAvg {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (P : Polynomial ℤ) (w : ℕ → ℕ → ℂ) (N : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, w N n * f ((T.toEquiv ^ P.eval (n : ℤ)) x)

@[simp] theorem weightedErgodicAvg_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (P : Polynomial ℤ) (w : ℕ → ℕ → ℂ) (N : ℕ) (f : X → ℂ) (x : X) :
    weightedErgodicAvg T P w N f x =
      ∑ n ∈ Finset.Icc 1 N, w N n * f ((T.toEquiv ^ P.eval (n : ℤ)) x) := rfl

lemma polyLatticeAvg_eq_weighted (d N : ℕ) (g : (Fin d → ℤ) → ℂ) :
    polyLatticeAvg d N g = weightedLatticeAvg d (fun N _ ↦ (N : ℂ)⁻¹) N g := by
  ext m; simp [polyLatticeAvg_apply, weightedLatticeAvg_apply, Finset.mul_sum]

lemma polyErgodicAverage_eq_weighted {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (P : Polynomial ℤ) (N : ℕ) (f : X → ℂ) :
    polyErgodicAverage T P N f = weightedErgodicAvg T P (fun N _ ↦ (N : ℂ)⁻¹) N f := by
  ext x; simp [polyErgodicAverage_apply, weightedErgodicAvg_apply, Finset.mul_sum]

private lemma filter_Icc_two_prime (N : ℕ) :
    (Finset.Icc 2 N).filter Nat.Prime =
      (Finset.Icc 1 N).filter fun n ↦ 2 ≤ n ∧ Nat.Prime n := by
  classical
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h2, hN⟩, hp⟩ ↦ ⟨⟨by omega, hN⟩, h2, hp⟩,
    fun ⟨⟨_, hN⟩, h2, hp⟩ ↦ ⟨⟨h2, hN⟩, hp⟩⟩

lemma primeLatticeAvg_eq_weighted (d N : ℕ) (g : (Fin d → ℤ) → ℂ) :
    primeLatticeAvg d N g =
      weightedLatticeAvg d
        (fun N n ↦ if 2 ≤ n ∧ Nat.Prime n then (Nat.primeCounting N : ℂ)⁻¹ else 0) N g := by
  classical
  ext m
  simp only [primeLatticeAvg_apply, weightedLatticeAvg_apply, Finset.mul_sum]
  rw [filter_Icc_two_prime, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp

lemma primePolyErgodicAverage_eq_weighted {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (P : Polynomial ℤ) (N : ℕ) (f : X → ℂ) :
    primePolyErgodicAverage T P N f =
      weightedErgodicAvg T P
        (fun N n ↦ if 2 ≤ n ∧ Nat.Prime n then (Nat.primeCounting N : ℂ)⁻¹ else 0) N f := by
  classical
  ext x
  simp only [primePolyErgodicAverage_apply, weightedErgodicAvg_apply, Finset.mul_sum]
  rw [filter_Icc_two_prime, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp

lemma measurable_weightedErgodicAvg {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (P : Polynomial ℤ) (w : ℕ → ℕ → ℂ) (N : ℕ) {f : X → ℂ} (hf : Measurable f) :
    Measurable (weightedErgodicAvg T P w N f) :=
  Finset.measurable_sum _ fun n _ ↦
    measurable_const.mul (hf.comp (measurable_zpow_measurableEquiv T (P.eval (n : ℤ))))

/-- Linear functional extracting non-constant coefficients of `P` of degree `≤ d`. -/
def polyCoeffMap (P : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) : ℤ :=
  ∑ j : Fin d, P.coeff (j.1 + 1) * m j

lemma polyCoeffMap_add (P : Polynomial ℤ) (d : ℕ) (m₁ m₂ : Fin d → ℤ) :
    polyCoeffMap P d (m₁ + m₂) = polyCoeffMap P d m₁ + polyCoeffMap P d m₂ := by
  simp only [polyCoeffMap, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma polynomial_eval_eq_coeff_zero_add_polyCoeffMap (P : Polynomial ℤ) {d : ℕ}
    (hdeg : P.natDegree ≤ d) (n : ℕ) :
    P.eval (n : ℤ) = P.coeff 0 + polyCoeffMap P d (polyVec d n) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ',
    pow_zero, mul_one, add_comm]
  congr 1
  rw [polyCoeffMap, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Extension of a finite-cutoff variational bound from finitely supported functions on `ℤ^d` to
all functions `g : (Fin d → ℤ) → ℂ` in `ℓ^p(ℤ^d)`. -/
theorem eLpNorm_of_finSupport_lattice_bound {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (w : ℕ → ℕ → ℂ) (F : (ℕ → ℂ) → ℝ≥0∞) (Fcut : ℕ → (ℕ → ℂ) → ℝ≥0∞)
    (hmono : ∀ a, Monotone fun M ↦ Fcut M a)
    (hsup : ∀ a, F a = ⨆ M : ℕ, Fcut M a)
    (hloc : ∀ M (a b : ℕ → ℂ), (∀ N ≤ M, a N = b N) → Fcut M a = Fcut M b)
    {C : ℝ≥0}
    (hfin : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (fun m ↦ F (fun N ↦ weightedLatticeAvg d w N g m)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count)
    (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦ F (fun N ↦ weightedLatticeAvg d w N g m)) p Measure.count ≤
      (C : ℝ≥0∞) * eLpNorm g p Measure.count := by
  classical
  set pr : ℝ := p.toReal
  have hpr : 0 < pr := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  suffices hlint : ∫⁻ m, F (fun N ↦ weightedLatticeAvg d w N g m) ^ pr ∂Measure.count ≤
      ((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖g m‖ₑ ^ pr ∂Measure.count by
    calc (∫⁻ m, F (fun N ↦ weightedLatticeAvg d w N g m) ^ pr ∂Measure.count) ^ (1 / pr)
        ≤ (((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖g m‖ₑ ^ pr ∂Measure.count) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (C : ℝ≥0∞) * (∫⁻ m, ‖g m‖ₑ ^ pr ∂Measure.count) ^ (1 / pr) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  have hcut_le : ∀ M : ℕ,
      ∫⁻ m, Fcut M (fun N ↦ weightedLatticeAvg d w N g m) ^ pr ∂Measure.count ≤
        ((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖g m‖ₑ ^ pr ∂Measure.count := fun M ↦ by
    rw [lintegral_count, tsum_eq_iSup_sum]
    refine iSup_le fun S ↦ ?_
    let B : Finset (Fin d → ℤ) := S.biUnion fun m ↦
      (Finset.Icc 1 M).image fun n ↦ m + polyVec d n
    let gB : (Fin d → ℤ) → ℂ := (B : Set (Fin d → ℤ)).indicator g
    have hgB_fin : gB.support.Finite :=
      (B.finite_toSet).subset Set.support_indicator_subset
    have heq_S : ∀ m ∈ S, Fcut M (fun N ↦ weightedLatticeAvg d w N g m) =
        Fcut M (fun N ↦ weightedLatticeAvg d w N gB m) := fun m hm ↦ by
      refine hloc M _ _ fun N hNM ↦ ?_
      simp only [weightedLatticeAvg]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnM : n ∈ Finset.Icc 1 M :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hNM⟩
      have hmemB : m + polyVec d n ∈ B :=
        Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨n, hnM, rfl⟩⟩
      simp [gB, hmemB]
    have hfin_pow : ∫⁻ m, F (fun N ↦ weightedLatticeAvg d w N gB m) ^ pr ∂Measure.count ≤
        ((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖gB m‖ₑ ^ pr ∂Measure.count := by
      have h1 := hfin gB hgB_fin
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (measurable_of_countable _).aestronglyMeasurable] at h1
      have h2 := ENNReal.rpow_le_rpow h1 hpr.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hpr.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h2
      simpa only [eNorm_eq_self] using h2
    calc ∑ m ∈ S, Fcut M (fun N ↦ weightedLatticeAvg d w N g m) ^ pr
        = ∑ m ∈ S, Fcut M (fun N ↦ weightedLatticeAvg d w N gB m) ^ pr :=
          Finset.sum_congr rfl fun m hm ↦ by rw [heq_S m hm]
      _ ≤ ∑ m ∈ S, F (fun N ↦ weightedLatticeAvg d w N gB m) ^ pr :=
          Finset.sum_le_sum fun m _ ↦ ENNReal.rpow_le_rpow
            (by rw [hsup]; exact le_iSup (fun M' ↦ Fcut M' _) M) hpr.le
      _ ≤ ∑' m, F (fun N ↦ weightedLatticeAvg d w N gB m) ^ pr := sum_le_tsum S
      _ = ∫⁻ m, F (fun N ↦ weightedLatticeAvg d w N gB m) ^ pr ∂Measure.count :=
          (lintegral_count _).symm
      _ ≤ ((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖gB m‖ₑ ^ pr ∂Measure.count := hfin_pow
      _ ≤ ((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖g m‖ₑ ^ pr ∂Measure.count := by
          gcongr with m
          by_cases hm : m ∈ (B : Set (Fin d → ℤ)) <;> simp [gB, hm]
  have hrpow_sup : ∀ m, F (fun N ↦ weightedLatticeAvg d w N g m) ^ pr =
      ⨆ M : ℕ, Fcut M (fun N ↦ weightedLatticeAvg d w N g m) ^ pr := fun m ↦ by
    rw [hsup]
    apply le_antisymm
    · set R := ⨆ M : ℕ, Fcut M (fun N ↦ weightedLatticeAvg d w N g m) ^ pr
      have h1 : (⨆ M : ℕ, Fcut M (fun N ↦ weightedLatticeAvg d w N g m)) ≤ R ^ (1 / pr) := by
        refine iSup_le fun M ↦ ?_
        calc Fcut M (fun N ↦ weightedLatticeAvg d w N g m)
            = (Fcut M (fun N ↦ weightedLatticeAvg d w N g m) ^ pr) ^ (1 / pr) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
          _ ≤ R ^ (1 / pr) := ENNReal.rpow_le_rpow
              (le_iSup (fun M' ↦ Fcut M' (fun N ↦ weightedLatticeAvg d w N g m) ^ pr) M)
              (by positivity)
      calc _ ≤ (R ^ (1 / pr)) ^ pr := ENNReal.rpow_le_rpow h1 hpr.le
        _ = R := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
    · exact iSup_le fun M ↦ ENNReal.rpow_le_rpow
        (le_iSup (fun M' ↦ Fcut M' (fun N ↦ weightedLatticeAvg d w N g m)) M) hpr.le
  simp_rw [hrpow_sup]
  rw [lintegral_iSup (f := fun M m ↦ Fcut M (fun N ↦ weightedLatticeAvg d w N g m) ^ pr)
    (fun M ↦ measurable_of_countable _)
    (fun M₁ M₂ h m ↦ ENNReal.rpow_le_rpow (hmono _ h) hpr.le)]
  exact iSup_le hcut_le

/-- **Unified Calderón transference principle** from finitely supported functions on `ℤ^d` to any
invertible measure-preserving system `(X, μ, T)` and polynomial `P : Polynomial ℤ` of degree
`≤ d`. -/
theorem calderon_transfer_weighted {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (P : Polynomial ℤ) (hdeg : P.natDegree ≤ d)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (w : ℕ → ℕ → ℂ) (F : (ℕ → ℂ) → ℝ≥0∞) (Fcut : ℕ → (ℕ → ℂ) → ℝ≥0∞)
    (hmono : ∀ a, Monotone fun M ↦ Fcut M a)
    (hsup : ∀ a, F a = ⨆ M : ℕ, Fcut M a)
    (hloc : ∀ M (a b : ℕ → ℂ), (∀ N ≤ M, a N = b N) → Fcut M a = Fcut M b)
    (hmeas_cut : ∀ M (A : ℕ → X → ℂ), (∀ N, Measurable (A N)) →
      Measurable fun x ↦ Fcut M (fun N ↦ A N x))
    {C : ℝ≥0}
    (hlattice : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (fun m ↦ F (fun N ↦ weightedLatticeAvg d w N g m)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ F (fun N ↦ weightedErgodicAvg T P w N f x)) p μ ≤
      (C : ℝ≥0∞) * eLpNorm f p μ := by
  classical
  set pr : ℝ := p.toReal
  have hpr : 0 < pr := ENNReal.toReal_pos hp0 hpt
  -- Reduce to measurable `f` via `hf.mk f`
  suffices hmeas_case : ∀ (f₀ : X → ℂ), Measurable f₀ →
      eLpNorm (fun x ↦ F (fun N ↦ weightedErgodicAvg T P w N f₀ x)) p μ ≤
        (C : ℝ≥0∞) * eLpNorm f₀ p μ by
    let f' : X → ℂ := hf.mk f
    have hf'_meas : Measurable f' := hf.stronglyMeasurable_mk.measurable
    have hf_ae : f =ᵐ[μ] f' := hf.ae_eq_mk
    have havg_ae : ∀ N : ℕ, weightedErgodicAvg T P w N f =ᵐ[μ] weightedErgodicAvg T P w N f' := by
      intro N
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          (fun x ↦ w N n * f ((T.toEquiv ^ P.eval (n : ℤ)) x)) =ᵐ[μ]
          (fun x ↦ w N n * f' ((T.toEquiv ^ P.eval (n : ℤ)) x)) := fun n _ ↦ by
        have hmp := measurePreserving_zpow_of_measurableEquiv hT (P.eval (n : ℤ))
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hf_ae] with x hx
        simp only [Function.comp_apply] at hx
        rw [hx]
      have hall : ∀ᵐ x ∂μ, ∀ n ∈ Finset.Icc 1 N,
          w N n * f ((T.toEquiv ^ P.eval (n : ℤ)) x) =
          w N n * f' ((T.toEquiv ^ P.eval (n : ℤ)) x) :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr hterm
      filter_upwards [hall] with x hx
      exact Finset.sum_congr rfl hx
    have hF_ae : (fun x ↦ F (fun N ↦ weightedErgodicAvg T P w N f x)) =ᵐ[μ]
        (fun x ↦ F (fun N ↦ weightedErgodicAvg T P w N f' x)) := by
      filter_upwards [ae_all_iff.mpr havg_ae] with x hx
      congr 1; ext N; exact hx N
    rw [eLpNorm_congr_ae hF_ae, eLpNorm_congr_ae hf_ae]
    exact hmeas_case f' hf'_meas
  intro f hf
  have hmeas_F : Measurable fun x ↦ F (fun N ↦ weightedErgodicAvg T P w N f x) := by
    have heq : (fun x ↦ F (fun N ↦ weightedErgodicAvg T P w N f x)) =
        fun x ↦ ⨆ M : ℕ, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) :=
      funext fun x ↦ hsup _
    rw [heq]
    exact Measurable.iSup fun M ↦
      hmeas_cut M _ fun N ↦ measurable_weightedErgodicAvg T P w N hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas_F.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  suffices hlint : ∫⁻ x, F (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr ∂μ ≤
      ((C : ℝ≥0∞) ^ pr) * ∫⁻ x, ‖f x‖ₑ ^ pr ∂μ by
    calc (∫⁻ x, F (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr ∂μ) ^ (1 / pr)
        ≤ (((C : ℝ≥0∞) ^ pr) * ∫⁻ x, ‖f x‖ₑ ^ pr ∂μ) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (C : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ pr ∂μ) ^ (1 / pr) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  -- Check each finite cutoff `M : ℕ`
  have hcut_le : ∀ M : ℕ,
      ∫⁻ x, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr ∂μ ≤
        ((C : ℝ≥0∞) ^ pr) * ∫⁻ x, ‖f x‖ₑ ^ pr ∂μ := fun M ↦ by
    have hmeas_FM : Measurable fun x ↦ Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr :=
      (hmeas_cut M (fun N ↦ weightedErgodicAvg T P w N f)
        (fun N ↦ measurable_weightedErgodicAvg T P w N hf)).pow_const pr
    -- Box averaging for every `L ≥ 1`
    have hbox_L : ∀ L : ℕ, 1 ≤ L →
        ((L ^ d : ℕ) : ℝ≥0∞) *
          ∫⁻ x, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr ∂μ ≤
        ((∏ j : Fin d, (L + M ^ (j.1 + 1)) : ℕ) : ℝ≥0∞) *
          (((C : ℝ≥0∞) ^ pr) * ∫⁻ x, ‖f x‖ₑ ^ pr ∂μ) := fun L hL ↦ by
      let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦
        Finset.Icc (0 : ℤ) ((L : ℤ) - 1)
      let bigBox : Finset (Fin d → ℤ) := Fintype.piFinset fun j : Fin d ↦
        Finset.Icc (0 : ℤ) ((L : ℤ) - 1 + (M : ℤ) ^ (j.1 + 1))
      have hcard_box : box.card = L ^ d := by
        simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1; omega
      have hcard_big : bigBox.card = ∏ j : Fin d, (L + M ^ (j.1 + 1)) := by
        simp only [bigBox, Fintype.card_piFinset, Int.card_Icc]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have heq : (L : ℤ) - 1 + (M : ℤ) ^ (j.1 + 1) + 1 - 0 = ((L + M ^ (j.1 + 1) : ℕ) : ℤ) := by
          push_cast; ring
        rw [heq, Int.toNat_natCast]
      let f₀ : X → ℂ := fun x ↦ f ((T.toEquiv ^ P.coeff 0) x)
      have hf₀_meas : Measurable f₀ := hf.comp (measurable_zpow_measurableEquiv T (P.coeff 0))
      have hmp_shift : ∀ m : Fin d → ℤ,
          MeasurePreserving (⇑(T.toEquiv ^ polyCoeffMap P d m)) μ μ := fun m ↦
        measurePreserving_zpow_of_measurableEquiv hT (polyCoeffMap P d m)
      have hmp_f0 : MeasurePreserving (⇑(T.toEquiv ^ P.coeff 0)) μ μ :=
        measurePreserving_zpow_of_measurableEquiv hT (P.coeff 0)
      let gx : X → (Fin d → ℤ) → ℂ := fun x m ↦
        if m ∈ bigBox then f₀ ((T.toEquiv ^ polyCoeffMap P d m) x) else 0
      have hshift_eq : ∀ (x : X) (m : Fin d → ℤ), m ∈ box →
          Fcut M (fun N ↦ weightedErgodicAvg T P w N f ((T.toEquiv ^ polyCoeffMap P d m) x)) =
          Fcut M (fun N ↦ weightedLatticeAvg d w N (gx x) m) := fun x m hm ↦ by
        refine hloc M _ _ fun N hNM ↦ ?_
        simp only [weightedErgodicAvg, weightedLatticeAvg]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2.trans hNM
        have hmem_big : m + polyVec d n ∈ bigBox := by
          rw [Fintype.mem_piFinset] at hm ⊢
          intro j
          have hmj := Finset.mem_Icc.mp (hm j)
          rw [Finset.mem_Icc, Pi.add_apply, polyVec]
          have hpow_le : (n : ℤ) ^ (j.1 + 1) ≤ (M : ℤ) ^ (j.1 + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hnM) _
          have hpow_nn : (0 : ℤ) ≤ (n : ℤ) ^ (j.1 + 1) := by positivity
          exact ⟨by omega, by omega⟩
        simp only [gx, hmem_big, ↓reduceIte, f₀, polyCoeffMap_add]
        have hperm : ((T.toEquiv ^ P.coeff 0)
              ((T.toEquiv ^ (polyCoeffMap P d m + polyCoeffMap P d (polyVec d n))) x)) =
            (T.toEquiv ^ P.eval (n : ℤ)) ((T.toEquiv ^ polyCoeffMap P d m) x) := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
            polynomial_eval_eq_coeff_zero_add_polyCoeffMap P hdeg n]
          congr 2; ring
        rw [hperm]
      have hpt_x : ∀ x : X,
          ∑ m ∈ box, Fcut M (fun N ↦ weightedErgodicAvg T P w N f
              ((T.toEquiv ^ polyCoeffMap P d m) x)) ^ pr ≤
          ((C : ℝ≥0∞) ^ pr) *
            ∑ m ∈ bigBox, ‖f₀ ((T.toEquiv ^ polyCoeffMap P d m) x)‖ₑ ^ pr := fun x ↦ by
        have hgx_fin : (gx x).support.Finite := by
          refine bigBox.finite_toSet.subset fun m hm ↦ ?_
          rw [Function.mem_support] at hm
          by_contra hnot
          have hnot' : m ∉ bigBox := hnot
          exact hm (by simp [gx, hnot'])
        have hlat_pow : ∫⁻ m, F (fun N ↦ weightedLatticeAvg d w N (gx x) m) ^ pr ∂Measure.count ≤
            ((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖gx x m‖ₑ ^ pr ∂Measure.count := by
          have h1 := hlattice (gx x) hgx_fin
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
              (measurable_of_countable _).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
              (measurable_of_countable _).aestronglyMeasurable] at h1
          have h2 := ENNReal.rpow_le_rpow h1 hpr.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hpr.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h2
          simpa only [eNorm_eq_self] using h2
        have hrhs_eq : ∫⁻ m, ‖gx x m‖ₑ ^ pr ∂Measure.count =
            ∑ m ∈ bigBox, ‖f₀ ((T.toEquiv ^ polyCoeffMap P d m) x)‖ₑ ^ pr := by
          rw [lintegral_count, tsum_eq_sum (s := bigBox)]
          · refine Finset.sum_congr rfl fun m hm ↦ by simp [gx, hm]
          · intro m hm; simp [gx, hm, ENNReal.zero_rpow_of_pos hpr]
        calc ∑ m ∈ box, Fcut M (fun N ↦ weightedErgodicAvg T P w N f
                ((T.toEquiv ^ polyCoeffMap P d m) x)) ^ pr
            = ∑ m ∈ box, Fcut M (fun N ↦ weightedLatticeAvg d w N (gx x) m) ^ pr :=
              Finset.sum_congr rfl fun m hm ↦ by rw [hshift_eq x m hm]
          _ ≤ ∑ m ∈ box, F (fun N ↦ weightedLatticeAvg d w N (gx x) m) ^ pr :=
              Finset.sum_le_sum fun m _ ↦ ENNReal.rpow_le_rpow
                (by rw [hsup]; exact le_iSup (fun M' ↦ Fcut M' _) M) hpr.le
          _ ≤ ∑' m, F (fun N ↦ weightedLatticeAvg d w N (gx x) m) ^ pr := sum_le_tsum box
          _ = ∫⁻ m, F (fun N ↦ weightedLatticeAvg d w N (gx x) m) ^ pr ∂Measure.count :=
              (lintegral_count _).symm
          _ ≤ ((C : ℝ≥0∞) ^ pr) * ∫⁻ m, ‖gx x m‖ₑ ^ pr ∂Measure.count := hlat_pow
          _ = ((C : ℝ≥0∞) ^ pr) *
                ∑ m ∈ bigBox, ‖f₀ ((T.toEquiv ^ polyCoeffMap P d m) x)‖ₑ ^ pr := by rw [hrhs_eq]
      calc ((L ^ d : ℕ) : ℝ≥0∞) *
              ∫⁻ x, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr ∂μ
          = ∑ _m ∈ box, ∫⁻ x, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr ∂μ := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_box]
        _ = ∑ m ∈ box, ∫⁻ x, Fcut M (fun N ↦ weightedErgodicAvg T P w N f
              ((T.toEquiv ^ polyCoeffMap P d m) x)) ^ pr ∂μ :=
            Finset.sum_congr rfl fun m _ ↦ ((hmp_shift m).lintegral_comp hmeas_FM).symm
        _ = ∫⁻ x, ∑ m ∈ box, Fcut M (fun N ↦ weightedErgodicAvg T P w N f
              ((T.toEquiv ^ polyCoeffMap P d m) x)) ^ pr ∂μ :=
            (lintegral_finsetSum box fun m _ ↦
              hmeas_FM.comp (measurable_zpow_measurableEquiv T (polyCoeffMap P d m))).symm
        _ ≤ ∫⁻ x, ((C : ℝ≥0∞) ^ pr) *
              ∑ m ∈ bigBox, ‖f₀ ((T.toEquiv ^ polyCoeffMap P d m) x)‖ₑ ^ pr ∂μ :=
            lintegral_mono hpt_x
        _ = ((C : ℝ≥0∞) ^ pr) * ∑ m ∈ bigBox,
              ∫⁻ x, ‖f₀ ((T.toEquiv ^ polyCoeffMap P d m) x)‖ₑ ^ pr ∂μ := by
            have hm_each : ∀ m ∈ bigBox, Measurable fun x ↦
                ‖f₀ ((T.toEquiv ^ polyCoeffMap P d m) x)‖ₑ ^ pr := fun m _ ↦
              (hf₀_meas.comp
                (measurable_zpow_measurableEquiv T (polyCoeffMap P d m))).eNorm.pow_const pr
            rw [lintegral_const_mul _ (Finset.measurable_sum _ hm_each),
              lintegral_finsetSum bigBox hm_each]
        _ = ((C : ℝ≥0∞) ^ pr) * ∑ _m ∈ bigBox, ∫⁻ x, ‖f x‖ₑ ^ pr ∂μ := by
            congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [(hmp_shift m).lintegral_comp (hf₀_meas.eNorm.pow_const pr)]
            exact hmp_f0.lintegral_comp (hf.eNorm.pow_const pr)
        _ = ((∏ j : Fin d, (L + M ^ (j.1 + 1)) : ℕ) : ℝ≥0∞) *
              (((C : ℝ≥0∞) ^ pr) * ∫⁻ x, ‖f x‖ₑ ^ pr ∂μ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_big]; ring
    -- Let `L → ∞` to remove the boundary ratio `∏ (1 + M^(j+1)/L) → 1`
    set I : ℝ≥0∞ := ∫⁻ x, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr ∂μ
    set J : ℝ≥0∞ := ((C : ℝ≥0∞) ^ pr) * ∫⁻ x, ‖f x‖ₑ ^ pr ∂μ
    rcases eq_or_ne J ⊤ with hJtop | hJfin
    · simp [hJtop]
    have hratio : ∀ ε : ℝ, 0 < ε → I ≤ ENNReal.ofReal (1 + ε) * J := fun ε hε ↦ by
      have htend : Tendsto (fun L : ℕ ↦ ∏ j : Fin d, (1 + (M ^ (j.1 + 1) : ℝ) / (L : ℝ)))
          atTop (𝓝 (1 : ℝ)) := by
        have hprod : ∀ s : Finset (Fin d),
            Tendsto (fun L : ℕ ↦ ∏ j ∈ s, (1 + (M ^ (j.1 + 1) : ℝ) / (L : ℝ)))
              atTop (𝓝 (1 : ℝ)) := fun s ↦ by
          refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
          simp_rw [Finset.prod_insert ha]
          simpa using (tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul ih
        exact hprod Finset.univ
      obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      let L : ℕ := max L₀ 1
      have hL1 : 1 ≤ L := le_max_right _ _
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbound := hbox_L L hL1
      have hrat_le :
          ((∏ j : Fin d, (L + M ^ (j.1 + 1)) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) ≤ 1 + ε := by
        have hdist := hL₀ L (le_max_left _ _)
        rw [Real.dist_eq] at hdist
        have heq_prod :
            ((∏ j : Fin d, (L + M ^ (j.1 + 1)) : ℕ) : ℝ) / ((L ^ d : ℕ) : ℝ) =
            ∏ j : Fin d, (1 + (M ^ (j.1 + 1) : ℝ) / (L : ℝ)) := by
          push_cast
          rw [show ((L : ℝ) ^ d) = ∏ _j : Fin d, (L : ℝ) by simp, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [add_div, div_self hLpos.ne']
        rw [heq_prod]
        linarith [(abs_lt.mp hdist).2]
      have hLd_ne0 : ((L ^ d : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hLd_net : ((L ^ d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hmul_inv : ((L ^ d : ℕ) : ℝ≥0∞)⁻¹ * (((L ^ d : ℕ) : ℝ≥0∞) * I) ≤
          ((L ^ d : ℕ) : ℝ≥0∞)⁻¹ * (((∏ j : Fin d, (L + M ^ (j.1 + 1)) : ℕ) : ℝ≥0∞) * J) := by
        gcongr
      rw [← mul_assoc, ENNReal.inv_mul_cancel hLd_ne0 hLd_net, one_mul, ← mul_assoc] at hmul_inv
      refine hmul_inv.trans ?_
      have hcoeff_le : ((L ^ d : ℕ) : ℝ≥0∞)⁻¹ *
            ((∏ j : Fin d, (L + M ^ (j.1 + 1)) : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ε) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
        exact ENNReal.ofReal_le_ofReal hrat_le
      gcongr
    have hI_fin : I ≠ ⊤ := by
      have h1 := hratio 1 one_pos
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin) h1
    refine ENNReal.toReal_le_toReal hI_fin hJfin |>.mp ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_ne J 0 with hJ0 | hJ0
    · have h0 := hratio 1 one_pos
      simp [hJ0] at h0
      simp [h0, hJ0]; linarith
    · have hJpos : 0 < J.toReal := ENNReal.toReal_pos hJ0 hJfin
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin)
        (hratio (ε / J.toReal) (div_pos hε hJpos))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      calc I.toReal ≤ (1 + ε / J.toReal) * J.toReal := h1
        _ = J.toReal + ε := by field_simp [hJpos.ne']
  have hrpow_sup : ∀ x, F (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr =
      ⨆ M : ℕ, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr := fun x ↦ by
    rw [hsup]
    apply le_antisymm
    · set R := ⨆ M : ℕ, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr
      have h1 : (⨆ M : ℕ, Fcut M (fun N ↦ weightedErgodicAvg T P w N f x)) ≤ R ^ (1 / pr) := by
        refine iSup_le fun M ↦ ?_
        calc Fcut M (fun N ↦ weightedErgodicAvg T P w N f x)
            = (Fcut M (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr) ^ (1 / pr) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
          _ ≤ R ^ (1 / pr) := ENNReal.rpow_le_rpow
              (le_iSup (fun M' ↦ Fcut M' (fun N ↦ weightedErgodicAvg T P w N f x) ^ pr) M)
              (by positivity)
      calc _ ≤ (R ^ (1 / pr)) ^ pr := ENNReal.rpow_le_rpow h1 hpr.le
        _ = R := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
    · exact iSup_le fun M ↦ ENNReal.rpow_le_rpow
        (le_iSup (fun M' ↦ Fcut M' (fun N ↦ weightedErgodicAvg T P w N f x)) M) hpr.le
  simp_rw [hrpow_sup]
  rw [lintegral_iSup
    (fun M ↦ (hmeas_cut M _ fun N ↦ measurable_weightedErgodicAvg T P w N hf).pow_const pr)
    (fun M₁ M₂ h x ↦ ENNReal.rpow_le_rpow (hmono _ h) hpr.le)]
  exact iSup_le hcut_le

private lemma rVariationSeminorm_eq_iSup_Iic (Idx : Set ℕ) (r : ℝ) (a : ℕ → ℂ) :
    rVariationSeminorm Idx r a = ⨆ M : ℕ, rVariationSeminorm (Idx ∩ Set.Iic M) r a := by
  apply le_antisymm
  · refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
      iSup_le fun hmem ↦ ?_
    refine le_iSup_of_le (s (Fin.last K)) ?_
    exact le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <| le_iSup_of_le hs <|
      le_iSup_of_le (fun j ↦ ⟨hmem j, hs.monotone (Fin.le_last j)⟩) le_rfl
  · exact iSup_le fun M ↦ rVariationSeminorm_mono_idx Set.inter_subset_left r a

private lemma rVariationSeminorm_Iic_congr (Idx : Set ℕ) (r : ℝ) (M : ℕ) {a b : ℕ → ℂ}
    (h : ∀ N ≤ M, a N = b N) :
    rVariationSeminorm (Idx ∩ Set.Iic M) r a = rVariationSeminorm (Idx ∩ Set.Iic M) r b := by
  rw [rVariationSeminorm_def, rVariationSeminorm_def]
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun _ ↦
    iSup_congr fun hmem ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h _ (hmem j.succ).2, h _ (hmem j.castSucc).2]

private lemma toENNReal_le_of_le {a b : ℕ∞} (h : a ≤ b) : a.toENNReal ≤ b.toENNReal := by
  cases b with
  | top => simp
  | coe m =>
    cases a with
    | top => exact absurd h (by simp)
    | coe k =>
      rw [ENat.toENNReal_coe, ENat.toENNReal_coe]
      exact Nat.cast_le.mpr (Nat.cast_le.mp h)

private lemma jump_sqrt_eq_iSup_Iic (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) :
    ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ) =
      ⨆ M : ℕ, ENNReal.ofReal lam *
        (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ) := by
  apply le_antisymm
  · suffices h : (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ) ≤
        ⨆ M : ℕ, (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ) by
      rw [← ENNReal.mul_iSup]
      gcongr
    have hstep : ∀ n : ℕ, (n : ℕ∞) ≤ jumpCountingFunction Idx lam a →
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
          ⨆ M : ℕ, (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ) := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have hlt : ((n - 1 : ℕ) : ℕ∞) < jumpCountingFunction Idx lam a :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.sub_lt hn0 zero_lt_one)) hn
        rw [jumpCountingFunction_def] at hlt
        simp only [lt_iSup_iff] at hlt
        obtain ⟨J, hJ1, s, t, hc, hltJ⟩ := hlt
        have hnJ : n ≤ J := by have := Nat.cast_lt.mp hltJ; omega
        set M : ℕ := t ⟨J - 1, Nat.sub_lt hJ1 zero_lt_one⟩
        have hcM : IsJumpChain (Idx ∩ Set.Iic M) lam a J s t := by
          refine ⟨fun j ↦ ?_, hc.2.1, hc.2.2.1, hc.2.2.2⟩
          have ht_le : t j ≤ M := by
            rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt j.2) with heq | hlt'
            · have : j = ⟨J - 1, Nat.sub_lt hJ1 zero_lt_one⟩ := Fin.ext heq
              rw [this]
            · exact (hc.2.2.1 j ⟨J - 1, Nat.sub_lt hJ1 zero_lt_one⟩
                (Fin.mk_lt_mk.mpr hlt')).trans (hc.2.1 _).le
          exact ⟨⟨(hc.1 j).1, (hc.2.1 j).le.trans ht_le⟩, ⟨(hc.1 j).2, ht_le⟩⟩
        have hJ_le : (J : ℝ≥0∞) ≤ (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal := by
          refine natCast_le_toENNReal_of_le ?_
          rw [jumpCountingFunction_def]
          exact le_iSup_of_le J <| le_iSup_of_le hJ1 <| le_iSup_of_le s <|
            le_iSup_of_le t <| le_iSup_of_le hcM le_rfl
        refine le_iSup_of_le M ?_
        exact ENNReal.rpow_le_rpow ((Nat.cast_le.mpr hnJ).trans hJ_le) (by norm_num)
    rcases eq_or_ne (jumpCountingFunction Idx lam a) ⊤ with htop | hne
    · rw [htop, ENat.toENNReal_top, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      set R := ⨆ M : ℕ, (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ)
      by_contra hlt
      have hfin : R ≠ ⊤ := fun h ↦ hlt (by simp [h])
      obtain ⟨N, hN⟩ := exists_nat_gt (R.toReal ^ 2)
      have h1 := ENNReal.toReal_mono hfin (hstep N (htop ▸ le_top))
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, ← Real.sqrt_eq_rpow] at h1
      have h2 : (N : ℝ) ≤ R.toReal ^ 2 := by
        calc (N : ℝ) = (Real.sqrt N) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
          _ ≤ R.toReal ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg N]) h1
      linarith
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hn, ENat.toENNReal_coe]
      exact hstep n (hn ▸ le_rfl)
  · refine iSup_le fun M ↦ ?_
    have hle := toENNReal_le_of_le
      (jumpCountingFunction_mono_idx (Set.inter_subset_left : Idx ∩ Set.Iic M ⊆ Idx) lam a)
    gcongr

private lemma jump_Iic_congr (Idx : Set ℕ) (lam : ℝ) (M : ℕ) {a b : ℕ → ℂ}
    (h : ∀ N ≤ M, a N = b N) :
    jumpCountingFunction (Idx ∩ Set.Iic M) lam a =
      jumpCountingFunction (Idx ∩ Set.Iic M) lam b := by
  rw [jumpCountingFunction_def, jumpCountingFunction_def]
  refine iSup_congr fun J ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun t ↦ ?_
  have hiff : IsJumpChain (Idx ∩ Set.Iic M) lam a J s t ↔
      IsJumpChain (Idx ∩ Set.Iic M) lam b J s t := by
    constructor <;> intro hc <;> refine ⟨hc.1, hc.2.1, hc.2.2.1, fun j ↦ ?_⟩
    · rw [← h _ (hc.1 j).1.2, ← h _ (hc.1 j).2.2]; exact hc.2.2.2 j
    · rw [h _ (hc.1 j).1.2, h _ (hc.1 j).2.2]; exact hc.2.2.2 j
  simp only [hiff]

/-- Calderón transference of `rVariationFunctional` for `polyErgodicAverage`. -/
theorem calderon_transfer_rVariation_poly {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (P : Polynomial ℤ) (hdeg : P.natDegree ≤ d)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (Idx : Set ℕ) (r : ℝ) {C : ℝ≥0}
    (hlattice : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (rVariationFunctional Idx r (fun N ↦ polyLatticeAvg d N g)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (rVariationFunctional Idx r (fun N ↦ polyErgodicAverage T P N f)) p μ ≤
      (C : ℝ≥0∞) * eLpNorm f p μ := by
  have heq : rVariationFunctional Idx r (fun N ↦ polyErgodicAverage T P N f) =
      fun x ↦ rVariationSeminorm Idx r
        (fun N ↦ weightedErgodicAvg T P (fun N _ ↦ (N : ℂ)⁻¹) N f x) :=
    funext fun x ↦ by simp only [rVariationFunctional_apply, polyErgodicAverage_eq_weighted]
  rw [heq]
  refine calderon_transfer_weighted T hT P hdeg hp0 hpt (fun N _ ↦ (N : ℂ)⁻¹)
    (rVariationSeminorm Idx r) (fun M ↦ rVariationSeminorm (Idx ∩ Set.Iic M) r)
    (fun a M₁ M₂ h ↦ rVariationSeminorm_mono_idx
      (Set.inter_subset_inter_right Idx (Set.Iic_subset_Iic.mpr h)) r a)
    (rVariationSeminorm_eq_iSup_Iic Idx r)
    (fun M _ _ h ↦ rVariationSeminorm_Iic_congr Idx r M h)
    (fun M A hA ↦ measurable_rVariationFunctional (Idx ∩ Set.Iic M) r fun N _ ↦ hA N)
    (fun g hg ↦ by
      have h1 := hlattice g hg
      have heqg : rVariationFunctional Idx r (fun N ↦ polyLatticeAvg d N g) =
          fun m ↦ rVariationSeminorm Idx r
            (fun N ↦ weightedLatticeAvg d (fun N _ ↦ (N : ℂ)⁻¹) N g m) :=
        funext fun m ↦ by simp only [rVariationFunctional_apply, polyLatticeAvg_eq_weighted]
      rwa [heqg] at h1)
    hf

/-- Calderón transference of `rVariationFunctional` for `primePolyErgodicAverage`. -/
theorem calderon_transfer_rVariation_prime {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (P : Polynomial ℤ) (hdeg : P.natDegree ≤ d)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (Idx : Set ℕ) (r : ℝ) {C : ℝ≥0}
    (hlattice : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (rVariationFunctional Idx r (fun N ↦ primeLatticeAvg d N g)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (rVariationFunctional Idx r (fun N ↦ primePolyErgodicAverage T P N f)) p μ ≤
      (C : ℝ≥0∞) * eLpNorm f p μ := by
  let w : ℕ → ℕ → ℂ := fun N n ↦ if 2 ≤ n ∧ Nat.Prime n then (Nat.primeCounting N : ℂ)⁻¹ else 0
  have heq : rVariationFunctional Idx r (fun N ↦ primePolyErgodicAverage T P N f) =
      fun x ↦ rVariationSeminorm Idx r (fun N ↦ weightedErgodicAvg T P w N f x) :=
    funext fun x ↦ by simp only [rVariationFunctional_apply, primePolyErgodicAverage_eq_weighted, w]
  rw [heq]
  refine calderon_transfer_weighted T hT P hdeg hp0 hpt w
    (rVariationSeminorm Idx r) (fun M ↦ rVariationSeminorm (Idx ∩ Set.Iic M) r)
    (fun a M₁ M₂ h ↦ rVariationSeminorm_mono_idx
      (Set.inter_subset_inter_right Idx (Set.Iic_subset_Iic.mpr h)) r a)
    (rVariationSeminorm_eq_iSup_Iic Idx r)
    (fun M _ _ h ↦ rVariationSeminorm_Iic_congr Idx r M h)
    (fun M A hA ↦ measurable_rVariationFunctional (Idx ∩ Set.Iic M) r fun N _ ↦ hA N)
    (fun g hg ↦ by
      have h1 := hlattice g hg
      have heqg : rVariationFunctional Idx r (fun N ↦ primeLatticeAvg d N g) =
          fun m ↦ rVariationSeminorm Idx r (fun N ↦ weightedLatticeAvg d w N g m) :=
        funext fun m ↦ by simp only [rVariationFunctional_apply, primeLatticeAvg_eq_weighted, w]
      rwa [heqg] at h1)
    hf

/-- Calderón transference of `oscillationFunctional` for `polyErgodicAverage`. -/
theorem calderon_transfer_oscillation_poly {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (P : Polynomial ℤ) (hdeg : P.natDegree ≤ d)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (Idx : Set ℕ) (J : ℕ)
    {seq : Fin (J + 1) → ℕ} (hseq : StrictMono seq) {C : ℝ≥0}
    (hlattice : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (oscillationFunctional Idx J seq (fun N ↦ polyLatticeAvg d N g)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (oscillationFunctional Idx J seq (fun N ↦ polyErgodicAverage T P N f)) p μ ≤
      (C : ℝ≥0∞) * eLpNorm f p μ := by
  have heq : oscillationFunctional Idx J seq (fun N ↦ polyErgodicAverage T P N f) =
      fun x ↦ oscillationOperator Idx J seq
        (fun N ↦ weightedErgodicAvg T P (fun N _ ↦ (N : ℂ)⁻¹) N f x) :=
    funext fun x ↦ by simp only [oscillationFunctional_apply, polyErgodicAverage_eq_weighted]
  rw [heq]
  let M₀ : ℕ := seq (Fin.last J)
  let Fcut : ℕ → (ℕ → ℂ) → ℝ≥0∞ := fun M a ↦
    if M₀ ≤ M then oscillationOperator Idx J seq a else 0
  refine calderon_transfer_weighted T hT P hdeg hp0 hpt (fun N _ ↦ (N : ℂ)⁻¹)
    (oscillationOperator Idx J seq) Fcut
    (fun a M₁ M₂ h ↦ by
      dsimp only [Fcut]; split_ifs <;> first | exact le_rfl | exact bot_le | omega)
    (fun a ↦ by
      apply le_antisymm
      · exact le_iSup_of_le M₀ (by simp [Fcut])
      · refine iSup_le fun M ↦ ?_; dsimp only [Fcut]; split_ifs <;> simp)
    (fun M a b hab ↦ by
      dsimp only [Fcut]
      split_ifs with hM
      · rw [oscillationOperator_def, oscillationOperator_def]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine iSup_congr fun N ↦ iSup_congr fun hN ↦ ?_
        have hNle : N ≤ M := hN.2.1.le.trans ((hseq.monotone (Fin.le_last j.succ)).trans hM)
        have hseq_le : seq j.castSucc ≤ M := (hseq.monotone (Fin.le_last j.castSucc)).trans hM
        rw [hab N hNle, hab (seq j.castSucc) hseq_le]
      · rfl)
    (fun M A hA ↦ by
      dsimp only [Fcut]
      split_ifs
      · exact measurable_oscillationFunctional Idx J seq hA
      · exact measurable_const)
    (fun g hg ↦ by
      have h1 := hlattice g hg
      have heqg : oscillationFunctional Idx J seq (fun N ↦ polyLatticeAvg d N g) =
          fun m ↦ oscillationOperator Idx J seq
            (fun N ↦ weightedLatticeAvg d (fun N _ ↦ (N : ℂ)⁻¹) N g m) :=
        funext fun m ↦ by simp only [oscillationFunctional_apply, polyLatticeAvg_eq_weighted]
      rwa [heqg] at h1)
    hf

/-- Calderón transference of `λ * N_λ^{1/2}` for `polyErgodicAverage`. -/
theorem calderon_transfer_jump_poly {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (P : Polynomial ℤ) (hdeg : P.natDegree ≤ d)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (Idx : Set ℕ) (lam : ℝ) {C : ℝ≥0}
    (hlattice : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (fun m ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional Idx lam (fun N ↦ polyLatticeAvg d N g) m).toENNReal ^
            (1 / 2 : ℝ)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ polyErgodicAverage T P N f) x).toENNReal ^
          (1 / 2 : ℝ)) p μ ≤
      (C : ℝ≥0∞) * eLpNorm f p μ := by
  have heq : (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ polyErgodicAverage T P N f) x).toENNReal ^
          (1 / 2 : ℝ)) =
      fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunction Idx lam
          (fun N ↦ weightedErgodicAvg T P (fun N _ ↦ (N : ℂ)⁻¹) N f x)).toENNReal ^
            (1 / 2 : ℝ) :=
    funext fun x ↦ by simp only [jumpCountingFunctional_apply, polyErgodicAverage_eq_weighted]
  rw [heq]
  refine calderon_transfer_weighted T hT P hdeg hp0 hpt (fun N _ ↦ (N : ℂ)⁻¹)
    (fun a ↦ ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ))
    (fun M a ↦ ENNReal.ofReal lam *
      (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ))
    (fun a M₁ M₂ h ↦ by
      have hle := toENNReal_le_of_le (jumpCountingFunction_mono_idx
        (Set.inter_subset_inter_right Idx (Set.Iic_subset_Iic.mpr h)) lam a)
      dsimp only
      gcongr)
    (jump_sqrt_eq_iSup_Iic Idx lam)
    (fun M a b h ↦ by rw [jump_Iic_congr Idx lam M h])
    (fun M A hA ↦ measurable_const.mul
      (((measurable_of_countable ENat.toENNReal).comp
        (measurable_jumpCountingFunctional (Idx ∩ Set.Iic M) lam fun N _ ↦ hA N)).pow_const _))
    (fun g hg ↦ by
      have h1 := hlattice g hg
      have heqg : (fun m ↦ ENNReal.ofReal lam *
            (jumpCountingFunctional Idx lam (fun N ↦ polyLatticeAvg d N g) m).toENNReal ^
              (1 / 2 : ℝ)) =
          fun m ↦ ENNReal.ofReal lam *
            (jumpCountingFunction Idx lam
              (fun N ↦ weightedLatticeAvg d (fun N _ ↦ (N : ℂ)⁻¹) N g m)).toENNReal ^
                (1 / 2 : ℝ) :=
        funext fun m ↦ by simp only [jumpCountingFunctional_apply, polyLatticeAvg_eq_weighted]
      rwa [heqg] at h1)
    hf

end CalderonTransference

end MeasureTheory.LatticeTransference
