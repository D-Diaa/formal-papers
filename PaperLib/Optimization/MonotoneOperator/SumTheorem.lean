module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Rockafellar's Sum Theorem for Full-Domain Maximally Monotone Operators

Unconditional Hilbert-space proof under standard Lean axioms of Rockafellar's sum theorem when
one of the two maximally monotone operators has full effective domain: if $A, B : H \to
\mathcal{P}(H)$ are maximally monotone on a real Hilbert space $H$ and $\mathrm{dom}(A) = H$ (or
$\mathrm{dom}(B) = H$), then $A + B$ is maximally monotone. The proof combines full-domain Lipschitz
monotone perturbations with Yosida regularization, Minty's surjectivity theorem, the uniform
boundedness principle (`banach_steinhaus`), weak compactness of closed balls, and strong-weak
demiclosedness.

## Main declarations

- `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ`
- `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right`
- `MonotoneOperator.exists_nontrivial_opAdd_effectiveDomain_eq_univ`
- `MonotoneOperator.exists_isMaximalMonotone_opAdd_not_isMaximalMonotone_of_inter_nonempty`
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

section HilbertSumTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma add_ofFun_of_lipschitzWith_aux {A : H → Set H} (hA : IsMaximalMonotone A)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G) :
    IsMaximalMonotone (opAdd A (ofFun G)) := by
  have hmono : IsSetMonotone (opAdd A (ofFun G)) :=
    isSetMonotone_opAdd hA.isSetMonotone (isSetMonotone_ofFun_iff.mpr hG_mono)
  let γ : ℝ := ((K : ℝ) + 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by positivity)
  have hγK_lt : γ * (K : ℝ) < 1 := by
    dsimp only [γ]
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  let q : ℝ≥0 := ⟨γ * (K : ℝ), mul_nonneg hγ_pos.le K.coe_nonneg⟩
  have hq_lt : q < 1 := by exact_mod_cast hγK_lt
  have hsurj_scaled : ∀ y : H, ∃ x : H,
      y - x ∈ MonotoneOperator.opSmul γ (opAdd A (ofFun G)) x := by
    intro y
    let Φ : H → H := fun x ↦ resolvent A γ (y - γ • G x)
    have hΦ_lip : LipschitzWith q Φ := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      have hres := (hA.isFirmlyNonexpansive_resolvent hγ_pos).lipschitzWith_one.dist_le_mul
        (y - γ • G x₁) (y - γ • G x₂)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
      have hsub : (y - γ • G x₁) - (y - γ • G x₂) = -(γ • (G x₁ - G x₂)) := by
        rw [smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hres
      have hG := hG_lip.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm] at hG
      change dist (Φ x₁) (Φ x₂) ≤ (γ * (K : ℝ)) * dist x₁ x₂
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖Φ x₁ - Φ x₂‖ ≤ γ * ‖G x₁ - G x₂‖ := hres
        _ ≤ γ * ((K : ℝ) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hG hγ_pos.le
        _ = (γ * (K : ℝ)) * ‖x₁ - x₂‖ := by ring
    have hcontr : ContractingWith q Φ := ⟨hq_lt, hΦ_lip⟩
    let x : H := hcontr.fixedPoint Φ
    have hx_fix : Φ x = x := hcontr.fixedPoint_isFixedPt
    have hmemA : γ⁻¹ • ((y - γ • G x) - x) ∈ A x := by
      have h := hA.sub_resolvent_mem hγ_pos (y - γ • G x)
      change γ⁻¹ • ((y - γ • G x) - Φ x) ∈ A (Φ x) at h
      rwa [hx_fix] at h
    refine ⟨x, γ⁻¹ • ((y - γ • G x) - x) + G x,
      ⟨γ⁻¹ • ((y - γ • G x) - x), hmemA, G x, rfl, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, smul_inv_smul₀ hγ_pos.ne']
    abel
  have hmax_scaled : IsMaximalMonotone (MonotoneOperator.opSmul γ (opAdd A (ofFun G))) :=
    (isSetMonotone_opSmul hγ_pos.le hmono).isMaximalMonotone_of_surjective_id_add hsurj_scaled
  have hback := hmax_scaled.opSmul (inv_pos.mpr hγ_pos)
  rwa [opSmul_smul, inv_mul_cancel₀ hγ_pos.ne', opSmul_one] at hback

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x = (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

private lemma yosida_seq_uniform_bound_aux {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hdom : effectiveDomain A = Set.univ) (y : H)
    {z₀ b₀ a₀ : H} (hb₀ : (z₀, b₀) ∈ graph B) (ha₀ : a₀ ∈ A z₀)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_le : ∀ n : ℕ, lam n ≤ 1)
    {x : ℕ → H}
    (hx : ∀ n : ℕ, y - x n - yosidaApprox A (lam n) (x n) ∈ B (x n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖yosidaApprox A (lam n) (x n)‖ ≤ K := by
  let u : ℕ → H := fun n ↦ yosidaApprox A (lam n) (x n)
  let r : ℕ → H := fun n ↦ resolvent A (lam n) (x n)
  let v : ℕ → H := fun n ↦ y - x n - u n
  have hu (n : ℕ) : u n ∈ A (r n) := yosidaApprox_mem_resolvent hA (hlam_pos n) (x n)
  have hr_eq (n : ℕ) : r n = x n - lam n • u n := by
    have hsm : lam n • u n = x n - r n := by
      dsimp only [u, r]; rw [yosidaApprox_apply, smul_inv_smul₀ (hlam_pos n).ne']
    rw [hsm]; abel
  have hB_ineq (n : ℕ) : ⟪x n - z₀, u n⟫_ℝ ≤ ⟪x n - z₀, y - b₀ - z₀⟫_ℝ - ‖x n - z₀‖ ^ 2 := by
    have hm := hB.isSetMonotone (hx n) hb₀
    have hrew : v n - b₀ = (y - b₀ - z₀) - (x n - z₀) - u n := by dsimp only [v]; abel
    change ⟪x n - z₀, v n - b₀⟫_ℝ ≥ 0 at hm
    rw [hrew, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at hm
    linarith
  have hA_ineq (n : ℕ) :
      lam n * ‖u n‖ ^ 2 ≤ ⟪x n - z₀, u n - a₀⟫_ℝ + lam n * ⟪u n, a₀⟫_ℝ := by
    have hm := hA.isSetMonotone (hu n) ha₀
    rw [hr_eq n, show x n - lam n • u n - z₀ = (x n - z₀) - lam n • u n by abel,
      inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, mul_sub] at hm
    rw [inner_sub_right]
    linarith
  let C₀ : ℝ := ‖y - a₀ - b₀ - z₀‖ ^ 2 + ‖a₀‖ ^ 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hcomb (n : ℕ) : ‖x n - z₀‖ ^ 2 + lam n * ‖u n‖ ^ 2 ≤ C₀ := by
    have h1 := hB_ineq n
    have h2 := hA_ineq n
    have hlin : ⟪x n - z₀, u n - a₀⟫_ℝ = ⟪x n - z₀, u n⟫_ℝ - ⟪x n - z₀, a₀⟫_ℝ :=
      inner_sub_right _ _ _
    have hc_eq : ⟪x n - z₀, y - b₀ - z₀⟫_ℝ - ⟪x n - z₀, a₀⟫_ℝ =
        ⟪x n - z₀, y - a₀ - b₀ - z₀⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    have hcs1 : ⟪x n - z₀, y - a₀ - b₀ - z₀⟫_ℝ ≤ ‖x n - z₀‖ * ‖y - a₀ - b₀ - z₀‖ :=
      real_inner_le_norm _ _
    have hcs2 : ⟪u n, a₀⟫_ℝ ≤ ‖u n‖ * ‖a₀‖ := real_inner_le_norm _ _
    have hsq1 : ‖x n - z₀‖ * ‖y - a₀ - b₀ - z₀‖ ≤
        (1 / 2 : ℝ) * ‖x n - z₀‖ ^ 2 + (1 / 2 : ℝ) * ‖y - a₀ - b₀ - z₀‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x n - z₀‖ - ‖y - a₀ - b₀ - z₀‖)]
    have hsq2 : lam n * (‖u n‖ * ‖a₀‖) ≤
        (1 / 2 : ℝ) * (lam n * ‖u n‖ ^ 2) + (1 / 2 : ℝ) * (lam n * ‖a₀‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u n‖ - ‖a₀‖), hlam_pos n]
    have hlam_a₀ : lam n * ‖a₀‖ ^ 2 ≤ ‖a₀‖ ^ 2 := by
      nlinarith [hlam_le n, sq_nonneg ‖a₀‖]
    have hmul_cs2 := mul_le_mul_of_nonneg_left hcs2 (hlam_pos n).le
    dsimp only [C₀]; linarith
  have hbd_xz (n : ℕ) : ‖x n - z₀‖ ≤ 1 + C₀ := by
    have hsq : ‖x n - z₀‖ ^ 2 ≤ C₀ := by
      have : 0 ≤ lam n * ‖u n‖ ^ 2 := mul_nonneg (hlam_pos n).le (sq_nonneg _)
      linarith [hcomb n]
    nlinarith [sq_nonneg (‖x n - z₀‖ - 1)]
  have hbd_lamu (n : ℕ) : ‖lam n • u n‖ ≤ 1 + C₀ := by
    rw [norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
    have hsq1 : lam n * ‖u n‖ ^ 2 ≤ C₀ := by linarith [hcomb n, sq_nonneg ‖x n - z₀‖]
    have hsq2 : (lam n * ‖u n‖) ^ 2 ≤ C₀ := by
      calc (lam n * ‖u n‖) ^ 2 = lam n * (lam n * ‖u n‖ ^ 2) := by ring
        _ ≤ 1 * C₀ := by
            nlinarith [hlam_pos n, hlam_le n, hsq1, mul_nonneg (hlam_pos n).le (sq_nonneg ‖u n‖)]
        _ = C₀ := one_mul _
    nlinarith [sq_nonneg (lam n * ‖u n‖ - 1)]
  have hweak_ub : ∀ w : H, ∃ M : ℝ, ∀ n : ℕ, ⟪w, u n⟫_ℝ ≤ M := fun w ↦ by
    obtain ⟨aw, haw⟩ := mem_effectiveDomain_iff.mp (hdom ▸ Set.mem_univ (z₀ + w))
    refine ⟨(1 + C₀) * ‖y - b₀ - z₀‖ + (2 * (1 + C₀) + ‖w‖) * ‖aw‖, fun n ↦ ?_⟩
    have hm := hA.isSetMonotone (hu n) haw
    have hexp : r n - (z₀ + w) = ((x n - z₀) - lam n • u n) - w := by rw [hr_eq n]; abel
    rw [hexp, inner_sub_right, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hm
    have hb1 : ⟪x n - z₀, u n⟫_ℝ ≤ (1 + C₀) * ‖y - b₀ - z₀‖ := by
      have h1 := (hB_ineq n).trans (sub_le_self _ (sq_nonneg _))
      have h2 := h1.trans (real_inner_le_norm (x n - z₀) (y - b₀ - z₀))
      exact h2.trans (mul_le_mul_of_nonneg_right (hbd_xz n) (norm_nonneg _))
    have hb2 : 0 ≤ lam n * ‖u n‖ ^ 2 := mul_nonneg (hlam_pos n).le (sq_nonneg _)
    have hb3 : -⟪x n - z₀ - lam n • u n - w, aw⟫_ℝ ≤ (2 * (1 + C₀) + ‖w‖) * ‖aw‖ := by
      have hcs : -⟪x n - z₀ - lam n • u n - w, aw⟫_ℝ ≤
          ‖x n - z₀ - lam n • u n - w‖ * ‖aw‖ := by
        rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
      have htri : ‖x n - z₀ - lam n • u n - w‖ ≤ 2 * (1 + C₀) + ‖w‖ := by
        have h1 : ‖x n - z₀ - lam n • u n - w‖ ≤ ‖x n - z₀ - lam n • u n‖ + ‖w‖ :=
          norm_sub_le _ _
        have h2 : ‖x n - z₀ - lam n • u n‖ ≤ ‖x n - z₀‖ + ‖lam n • u n‖ := norm_sub_le _ _
        linarith [hbd_xz n, hbd_lamu n]
      exact hcs.trans (mul_le_mul_of_nonneg_right htri (norm_nonneg _))
    linarith
  let g : ℕ → StrongDual ℝ H := fun n ↦ innerSL ℝ (u n)
  have hg_pt : ∀ w : H, ∃ C : ℝ, ∀ n : ℕ, ‖g n w‖ ≤ C := fun w ↦ by
    obtain ⟨M₁, hM₁⟩ := hweak_ub w
    obtain ⟨M₂, hM₂⟩ := hweak_ub (-w)
    refine ⟨max M₁ M₂, fun n ↦ ?_⟩
    change |⟪u n, w⟫_ℝ| ≤ max M₁ M₂
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := hM₂ n
      rw [inner_neg_left, real_inner_comm] at h
      linarith [le_max_right M₁ M₂]
    · have h := hM₁ n
      rw [real_inner_comm] at h
      exact h.trans (le_max_left M₁ M₂)
  obtain ⟨K₀, hK₀⟩ := banach_steinhaus hg_pt
  refine ⟨max 0 K₀, le_max_left 0 K₀, fun n ↦ ?_⟩
  rw [← innerSL_apply_norm ℝ (u n)]
  exact (hK₀ n).trans (le_max_right 0 K₀)

/-- **Rockafellar's sum theorem for full-domain operators**: if $A, B : H \to \mathcal{P}(H)$ are
maximally monotone operators on a real Hilbert space $H$ and $\mathrm{dom}(A) = H$, then
$A + B$ is maximally monotone. -/
theorem IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdom : effectiveDomain A = Set.univ) : IsMaximalMonotone (opAdd A B) := by
  have hmono : IsSetMonotone (opAdd A B) :=
    isSetMonotone_opAdd hA.isSetMonotone hB.isSetMonotone
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  obtain ⟨⟨z₀, b₀⟩, hb₀⟩ := hB.graph_nonempty
  obtain ⟨a₀, ha₀⟩ := mem_effectiveDomain_iff.mp (hdom ▸ Set.mem_univ z₀)
  let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n ↦ by positivity
  have hlam_le : ∀ n : ℕ, lam n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlam_lim : Tendsto lam atTop (𝓝 (0 : ℝ)) := by
    simpa [lam, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsum_max (n : ℕ) : IsMaximalMonotone (opAdd B (ofFun (yosidaApprox A (lam n)))) :=
    add_ofFun_of_lipschitzWith_aux hB
      ((hA.isCocoercive_yosidaApprox (hlam_pos n)).isMonotoneOperator (hlam_pos n).le)
      (hA.lipschitzWith_yosidaApprox (hlam_pos n))
  have hex (n : ℕ) : ∃ x : H, y - x - yosidaApprox A (lam n) x ∈ B x := by
    obtain ⟨x, v, hv, w, hw, heq⟩ := (hsum_max n).surjective_id_add y
    rw [mem_ofFun_iff] at hw
    exact ⟨x, by rwa [show y - x - yosidaApprox A (lam n) x = v by rw [← heq, hw]; abel]⟩
  choose x hx using hex
  let u : ℕ → H := fun n ↦ yosidaApprox A (lam n) (x n)
  let r : ℕ → H := fun n ↦ resolvent A (lam n) (x n)
  let v : ℕ → H := fun n ↦ y - x n - u n
  have hv (n : ℕ) : v n ∈ B (x n) := hx n
  have hu (n : ℕ) : u n ∈ A (r n) := yosidaApprox_mem_resolvent hA (hlam_pos n) (x n)
  have hr_eq (n : ℕ) : r n = x n - lam n • u n := by
    have hsm : lam n • u n = x n - r n := by
      dsimp only [u, r]; rw [yosidaApprox_apply, smul_inv_smul₀ (hlam_pos n).ne']
    rw [hsm]; abel
  obtain ⟨K, hK_nn, hu_bd⟩ :=
    yosida_seq_uniform_bound_aux hA hB hdom y hb₀ ha₀ hlam_pos hlam_le hx
  have hx_cauchy_ineq (m n : ℕ) : ‖x m - x n‖ ^ 2 ≤ 2 * K ^ 2 * (lam m + lam n) := by
    have hmB := hB.isSetMonotone (hv m) (hv n)
    have hmA := hA.isSetMonotone (hu m) (hu n)
    have hv_sub : v m - v n = -(x m - x n) - (u m - u n) := by dsimp only [v]; abel
    rw [hv_sub, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq] at hmB
    have hB_bd : ‖x m - x n‖ ^ 2 ≤ -⟪x m - x n, u m - u n⟫_ℝ := by linarith
    rw [hr_eq m, hr_eq n,
      show (x m - lam m • u m) - (x n - lam n • u n) =
        (x m - x n) - (lam m • u m - lam n • u n) by abel,
      inner_sub_left] at hmA
    have hA_bd : -⟪x m - x n, u m - u n⟫_ℝ ≤ -⟪lam m • u m - lam n • u n, u m - u n⟫_ℝ := by
      linarith
    have hcs : -⟪lam m • u m - lam n • u n, u m - u n⟫_ℝ ≤
        ‖lam m • u m - lam n • u n‖ * ‖u m - u n‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    have hnorm1 : ‖lam m • u m - lam n • u n‖ ≤ (lam m + lam n) * K := by
      calc ‖lam m • u m - lam n • u n‖
          ≤ ‖lam m • u m‖ + ‖lam n • u n‖ := norm_sub_le _ _
        _ = lam m * ‖u m‖ + lam n * ‖u n‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hlam_pos m).le,
              norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
        _ ≤ lam m * K + lam n * K := add_le_add
            (mul_le_mul_of_nonneg_left (hu_bd m) (hlam_pos m).le)
            (mul_le_mul_of_nonneg_left (hu_bd n) (hlam_pos n).le)
        _ = (lam m + lam n) * K := by ring
    have hnorm2 : ‖u m - u n‖ ≤ 2 * K := by
      calc ‖u m - u n‖ ≤ ‖u m‖ + ‖u n‖ := norm_sub_le _ _
        _ ≤ K + K := add_le_add (hu_bd m) (hu_bd n)
        _ = 2 * K := by ring
    have hmul : ‖lam m • u m - lam n • u n‖ * ‖u m - u n‖ ≤ 2 * K ^ 2 * (lam m + lam n) := by
      calc ‖lam m • u m - lam n • u n‖ * ‖u m - u n‖
          ≤ ((lam m + lam n) * K) * (2 * K) :=
            mul_le_mul hnorm1 hnorm2 (norm_nonneg _)
              (mul_nonneg (add_pos (hlam_pos m) (hlam_pos n)).le hK_nn)
        _ = 2 * K ^ 2 * (lam m + lam n) := by ring
    exact hB_bd.trans (hA_bd.trans (hcs.trans hmul))
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε ^ 2 / (4 * K ^ 2 + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlam_lim).2 _ hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_lt : lam m < ε ^ 2 / (4 * K ^ 2 + 1) := hN m hm
    have hn_lt : lam n < ε ^ 2 / (4 * K ^ 2 + 1) := hN n hn
    have hsum_lt : 2 * K ^ 2 * (lam m + lam n) < ε ^ 2 := by
      have hsum : lam m + lam n < 2 * (ε ^ 2 / (4 * K ^ 2 + 1)) := by linarith
      calc 2 * K ^ 2 * (lam m + lam n)
          ≤ 2 * K ^ 2 * (2 * (ε ^ 2 / (4 * K ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left hsum.le (by positivity)
        _ = (4 * K ^ 2 / (4 * K ^ 2 + 1)) * ε ^ 2 := by ring
        _ < 1 * ε ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hε)
            rw [div_lt_one (by positivity)]
            linarith
        _ = ε ^ 2 := one_mul _
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt (hx_cauchy_ineq m n) hsum_lt)
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  obtain ⟨-, ⟨uStar, -, rfl⟩, φ, hφ, hu_weak⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_hilbert (0 : H) K)
    (fun n ↦ mem_image_of_mem _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_bd n))
  have hr_lim : Tendsto (fun k ↦ r (φ k)) atTop (𝓝 xStar) := by
    have hlamu_lim : Tendsto (fun k ↦ lam (φ k) • u (φ k)) atTop (𝓝 (0 : H)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hlam_lim.comp hφ.tendsto_atTop).mul_const K)
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos (φ k)).le]
      exact mul_le_mul_of_nonneg_left (hu_bd (φ k)) (hlam_pos (φ k)).le
    have hsub := (hx_lim.comp hφ.tendsto_atTop).sub hlamu_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ (hr_eq (φ k)).symm
  have huStar_mem : uStar ∈ A xStar :=
    hA.mem_of_tendsto_of_tendsto_toWeakSpace hr_lim hu_weak fun k ↦ hu (φ k)
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (v (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H (y - xStar - uStar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have h1 : Tendsto (fun k ↦ f (x (φ k))) atTop (𝓝 (f xStar)) :=
      (f.continuous.tendsto _).comp (hx_lim.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ f (u (φ k))) atTop (𝓝 (f uStar)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) f
    have hsub := ((tendsto_const_nhds (x := f y)).sub h1).sub h2
    rw [← map_sub, ← map_sub] at hsub
    exact hsub.congr fun k ↦ by dsimp only [v]; rw [← map_sub, ← map_sub]
  have hvStar_mem : y - xStar - uStar ∈ B xStar :=
    hB.mem_of_tendsto_of_tendsto_toWeakSpace (hx_lim.comp hφ.tendsto_atTop) hv_weak
      fun k ↦ hv (φ k)
  exact ⟨xStar, uStar, huStar_mem, y - xStar - uStar, hvStar_mem, by abel⟩

/-- Symmetric form of Rockafellar's sum theorem: if $A, B : H \to \mathcal{P}(H)$ are maximally
monotone on a real Hilbert space $H$ and $\mathrm{dom}(B) = H$, then $A + B$ is maximally monotone.
-/
theorem IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdom : effectiveDomain B = Set.univ) : IsMaximalMonotone (opAdd A B) := by
  rw [opAdd_comm]
  exact hB.opAdd_of_effectiveDomain_eq_univ hA hdom

end HilbertSumTheorem

section Witnesses

/-- Nontrivial witness for `IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ`: on any nontrivial
real Hilbert space $H$, `opAdd (ofFun id) (convexNormalCone {0})` is maximally monotone while the
second summand does not have full domain. -/
theorem exists_nontrivial_opAdd_effectiveDomain_eq_univ (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ A B : H → Set H,
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        effectiveDomain A = Set.univ ∧ effectiveDomain B ≠ Set.univ ∧
        IsMaximalMonotone (opAdd A B) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun id
  let B : H → Set H := VariationalAnalysis.convexNormalCone ({0} : Set H)
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
  have hdomA : effectiveDomain A = Set.univ := effectiveDomain_ofFun id
  have hdomB : effectiveDomain B ≠ Set.univ := fun h ↦ by
    obtain ⟨u, hu⟩ := mem_effectiveDomain_iff.mp (h ▸ Set.mem_univ v)
    exact hv (by simpa [B, VariationalAnalysis.mem_convexNormalCone_iff] using hu.1)
  exact ⟨A, B, hA, hB, hdomA, hdomB, hA.opAdd_of_effectiveDomain_eq_univ hB hdomA⟩

/-- Sharpness witness for Rockafellar's sum theorem: on $\mathbb{R}^2$, two maximally monotone
normal cones $N_{C_1}$ and $N_{C_2}$ with intersecting domains $C_1 \cap C_2 = \{0\}$ (and neither
having full domain) can have a sum $N_{C_1} + N_{C_2}$ that is not maximally monotone. -/
theorem exists_isMaximalMonotone_opAdd_not_isMaximalMonotone_of_inter_nonempty :
    ∃ A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        (effectiveDomain A ∩ effectiveDomain B).Nonempty ∧
        ¬ IsMaximalMonotone (opAdd A B) := by
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ^ 2 ≤ p 0}
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ 0}
  let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    VariationalAnalysis.convexNormalCone C₁
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    VariationalAnalysis.convexNormalCone C₂
  have hC₁_ne : C₁.Nonempty := ⟨0, by simp [C₁]⟩
  have hC₂_ne : C₂.Nonempty := ⟨0, by simp [C₂]⟩
  have hC₁_cl : IsClosed C₁ :=
    isClosed_le ((EuclideanSpace.proj 1).continuous.pow 2) (EuclideanSpace.proj 0).continuous
  have hC₂_cl : IsClosed C₂ :=
    isClosed_le (EuclideanSpace.proj 0).continuous continuous_const
  have hC₁_conv : Convex ℝ C₁ := fun x hx y hy a b ha hb hab ↦ by
    simp only [C₁, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hdiff : a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 =
        a * b * (x 1 - y 1) ^ 2 := by
      linear_combination (a * x 1 ^ 2 + b * y 1 ^ 2) * hab.symm
    nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg ha hb]
  have hC₂_conv : Convex ℝ C₂ := fun x hx y hy a b ha hb _ ↦ by
    simp only [C₂, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hA : IsMaximalMonotone A := isMaximalMonotone_convexNormalCone hC₁_ne hC₁_cl hC₁_conv
  have hB : IsMaximalMonotone B := isMaximalMonotone_convexNormalCone hC₂_ne hC₂_cl hC₂_conv
  have h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ effectiveDomain A :=
    ⟨0, by simp [A, C₁, VariationalAnalysis.mem_convexNormalCone_iff]⟩
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ effectiveDomain B :=
    ⟨0, by simp [B, C₂, VariationalAnalysis.mem_convexNormalCone_iff]⟩
  refine ⟨A, B, hA, hB, ⟨0, h0A, h0B⟩, fun hmax ↦ ?_⟩
  have hinner_fin2 : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 :=
    fun u v ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_mem : e₁ ∈ opAdd A B 0 := by
    refine hmax.mem_of_monotone fun y v hv ↦ ?_
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_opAdd_iff.mp hv
    have hy₁ : y ∈ C₁ := (VariationalAnalysis.mem_convexNormalCone_iff.mp hu₁).1
    have hy₂ : y ∈ C₂ := (VariationalAnalysis.mem_convexNormalCone_iff.mp hu₂).1
    have hy_zero : y = 0 := by
      ext i
      fin_cases i
      · have h0 : y 1 ^ 2 ≤ y 0 := hy₁
        have h1 : y 0 ≤ 0 := hy₂
        have hsq : 0 ≤ y 1 ^ 2 := sq_nonneg _
        change y 0 = 0; linarith
      · have h0 : y 1 ^ 2 ≤ y 0 := hy₁
        have h1 : y 0 ≤ 0 := hy₂
        have hsq : y 1 ^ 2 = 0 := by linarith [sq_nonneg (y 1)]
        exact sq_eq_zero_iff.mp hsq
    rw [hy_zero, sub_self, inner_zero_left]
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ := mem_opAdd_iff.mp he₁_mem
  have hu₁_snd : u₁ 1 = 0 := by
    have htest (t : ℝ) : t ^ 2 * u₁ 0 + t * u₁ 1 ≤ 0 := by
      have hp : (WithLp.toLp 2 ![t ^ 2, t] : EuclideanSpace ℝ (Fin 2)) ∈ C₁ := by
        simp [C₁]
      have hineq := (VariationalAnalysis.mem_convexNormalCone_iff.mp hu₁).2 _ hp
      rw [sub_zero, hinner_fin2] at hineq
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hineq
      linarith
    have h_u0_le : u₁ 0 ≤ 0 := by
      linarith [htest 1, htest (-1)]
    by_contra hne
    let t : ℝ := |u₁ 1| / (2 * (-u₁ 0 + 1))
    have ht_pos : 0 < t := div_pos (abs_pos.mpr hne) (by linarith)
    have hpos_t := htest t
    have hneg_t := htest (-t)
    have habs_le : t * |u₁ 1| ≤ t ^ 2 * (-u₁ 0) := by
      rcases le_total 0 (u₁ 1) with h1 | h1
      · rw [abs_of_nonneg h1]; linarith
      · rw [abs_of_nonpos h1]; linarith
    have hdiv : |u₁ 1| ≤ t * (-u₁ 0) :=
      le_of_mul_le_mul_left (by nlinarith) ht_pos
    have hhalf : t * (-u₁ 0) < |u₁ 1| := by
      have hden : 0 < 2 * (-u₁ 0 + 1) := by linarith
      have hr : t * (-u₁ 0) = |u₁ 1| * ((-u₁ 0) / (2 * (-u₁ 0 + 1))) := by
        dsimp only [t]; ring
      have hfrac : (-u₁ 0) / (2 * (-u₁ 0 + 1)) < 1 := by
        rw [div_lt_one hden]; linarith
      rw [hr]
      exact mul_lt_of_lt_one_right (abs_pos.mpr hne) hfrac
    linarith
  have hu₂_snd : u₂ 1 = 0 := by
    have hp1 : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ C₂ := by simp [C₂]
    have hp2 : (WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2)) ∈ C₂ := by simp [C₂]
    have h1 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hu₂).2 _ hp1
    have h2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hu₂).2 _ hp2
    rw [sub_zero, hinner_fin2] at h1 h2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2
    linarith
  have hbad := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hu_sum
  change u₁ 1 + u₂ 1 = 1 at hbad
  linarith

end Witnesses

end MonotoneOperator
