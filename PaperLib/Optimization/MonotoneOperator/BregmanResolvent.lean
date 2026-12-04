/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman Resolvents for Hypomonotone Operators and Nonlinear KKM Surjectivity

Finite-dimensional Minty–KKM surjectivity for continuous coercive nonlinear perturbations of
maximally monotone operators, maximal hypomonotonicity equivalences, automatic full effective
domain of smooth Legendre kernels, and existence, uniqueness, and API lemmas for Bregman
$h$-resolvents $R_M^h = (\nabla h + M)^{-1} \nabla h$ of hypomonotone and relatively
hypomonotone operators.

## Main declarations

- **KKM surjectivity & maximal hypomonotonicity**:
  `MonotoneOperator.IsMaximalMonotone.exists_sub_mem_of_continuous_coercive`,
  `MonotoneOperator.IsMaximalMonotone.exists_sub_mem_of_continuous_stronglyMonotone`,
  `MonotoneOperator.IsMaximalMonotone.exists_sub_gradient_mem_of_isLegendre_isSupercoercive`,
  `MonotoneOperator.isSetMonotone_opAdd_smul_id_iff`,
  `MonotoneOperator.isMaximalMonotone_opAdd_smul_id_iff`.
- **Full-domain & Legendre bridges**:
  `MonotoneOperator.eq_univ_of_isLegendre_of_lipschitzOn_gradient`,
  `MonotoneOperator.inGamma0_coe_of_convexOn_continuous`,
  `MonotoneOperator.isSupercoercive_coe_of_strongConvexOn`,
  `MonotoneOperator.isLegendre_coe_of_strongConvexOn_differentiable`.
- **Real and extended-real Bregman resolvents**:
  `MonotoneOperator.setBregmanResolventReal`, `MonotoneOperator.setBregmanResolventReal_def`,
  `MonotoneOperator.mem_setBregmanResolventReal_iff`, `MonotoneOperator.bregmanResolventReal`,
  `MonotoneOperator.bregmanResolventReal_def`,
  `MonotoneOperator.bregmanResolventReal_eq_zero_of_not_exists`,
  `MonotoneOperator.bregmanResolventReal_spec_of_exists`,
  `MonotoneOperator.isAtMostSingleValued_setBregmanResolventReal`,
  `MonotoneOperator.existsUnique_mem_setBregmanResolventReal_of_strongConvexOn`,
  `MonotoneOperator.mem_setBregmanResolventReal_bregmanResolventReal`,
  `MonotoneOperator.eq_bregmanResolventReal_iff`,
  `MonotoneOperator.setBregmanResolvent`, `MonotoneOperator.setBregmanResolvent_def`,
  `MonotoneOperator.mem_setBregmanResolvent_iff`, `MonotoneOperator.bregmanResolvent`,
  `MonotoneOperator.bregmanResolvent_def`,
  `MonotoneOperator.bregmanResolvent_eq_zero_of_not_exists`,
  `MonotoneOperator.bregmanResolvent_spec_of_exists`,
  `MonotoneOperator.isAtMostSingleValued_setBregmanResolvent`,
  `MonotoneOperator.existsUnique_mem_setBregmanResolvent_of_effDom_eq_univ`,
  `MonotoneOperator.existsUnique_mem_setBregmanResolvent_of_relStrongConvex`,
  `MonotoneOperator.mem_setBregmanResolvent_bregmanResolvent`,
  `MonotoneOperator.eq_bregmanResolvent_iff`.
- **Witnesses**:
  `MonotoneOperator.exists_isMaximalMonotone_isLegendre_empty_bregmanResolvent`,
  `MonotoneOperator.exists_isLegendre_univ_not_surjective_gradient`.
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open PaperLib.Optimization (continuousOn_gradient_toReal_of_isLegendre
  differentiableAt_toReal_of_isLegendre mem_subdifferential_of_tendsto_inGamma0
  subdifferential_eq_empty_of_notMem_interior subdifferential_eq_singleton_gradient_of_isLegendre)
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsEssentiallySmooth IsEssentiallyStrictlyConvex IsLegendre
  IsSupercoercive charIndicator)
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Finite-Dimensional KKM Surjectivity and Maximal Hypomonotonicity -/

section KkmSurjectivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma finite_inter_nonlinear_mintySet {A : H → Set H} (hA : IsSetMonotone A)
    {F : H → H} (hF : Continuous F) (y : H) {ι : Type*} [Finite ι] [Nonempty ι]
    (p : ι → H × H) (hp : ∀ i, p i ∈ graph A) :
    ∃ x : H, ∀ i : ι, 0 ≤ ⟪x - (p i).1, y - F x - (p i).2⟫_ℝ := by
  cases nonempty_fintype ι
  let z : ι → H := fun i ↦ (p i).1
  let w : ι → H := fun i ↦ (p i).2
  let C : ι → Set (ι → ℝ) := fun i ↦ kkmSimplex ι ∩ {t : ι → ℝ |
    0 ≤ ⟪(∑ j, t j • z j) - z i, y - F (∑ j, t j • z j) - w i⟫_ℝ}
  have hsum_cont : Continuous (fun t : ι → ℝ ↦ ∑ j, t j • z j) :=
    continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
    (isCompact_kkmSimplex ι).isClosed.inter <| isClosed_le continuous_const <|
      (hsum_cont.sub continuous_const).inner
        ((continuous_const.sub (hF.comp hsum_cont)).sub continuous_const)
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    classical
    refine ⟨fun j ↦ if j = i then 1 else 0, ⟨fun j ↦ ?_, by simp⟩, by simp [ite_smul]⟩
    by_cases hj : j = i <;> simp [hj]
  have hcov : ∀ t ∈ kkmSimplex ι, ∃ i, 0 < t i ∧ t ∈ C i := fun t ht ↦ by
    let x : H := ∑ j, t j • z j
    have hdrop : ∑ i, t i * ⟪x - z i, y - F x⟫_ℝ = 0 := by
      have h0 : ∑ i, t i • (x - z i) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht.2, one_smul, x, sub_self]
      have heq : ∑ i, t i * ⟪x - z i, y - F x⟫_ℝ = ⟪∑ i, t i • (x - z i), y - F x⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      rw [heq, h0, inner_zero_left]
    have hsum_eq : ∑ i, t i * ⟪x - z i, y - F x - w i⟫_ℝ =
        ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ := by
      calc ∑ i, t i * ⟪x - z i, y - F x - w i⟫_ℝ
          = ∑ i, t i * ⟪x - z i, y - F x⟫_ℝ - ∑ i, t i * ⟪x - z i, w i⟫_ℝ := by
            simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
        _ = ∑ i, t i * ⟪z i - x, w i⟫_ℝ := by
            rw [hdrop, zero_sub, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show z i - x = -(x - z i) by abel, inner_neg_left, mul_neg]
        _ = ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hzx : z i - x = ∑ j, t j • (z i - z j) := by
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht.2, one_smul, x]
            rw [hzx, sum_inner, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, mul_assoc]
    have hsum_nonneg : 0 ≤ ∑ i, t i * ⟪x - z i, y - F x - w i⟫_ℝ := by
      have hswap : ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ =
          ∑ i, ∑ j, t i * t j * ⟪z j - z i, w j⟫_ℝ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hdbl : 2 * ∑ i, t i * ⟪x - z i, y - F x - w i⟫_ℝ =
          ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i - w j⟫_ℝ := by
        rw [hsum_eq, show 2 * ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ =
          (∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ) +
            (∑ i, ∑ j, t i * t j * ⟪z j - z i, w j⟫_ℝ) by rw [← hswap]; ring]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show z j - z i = -(z i - z j) by abel, inner_neg_left, inner_sub_right]; ring
      have hnn : 0 ≤ ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i - w j⟫_ℝ :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (ht.1 i) (ht.1 j)) (hA (hp i) (hp j))
      linarith
    by_contra hno; push Not at hno
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < t i₀ := by
      by_contra hall0; push Not at hall0
      linarith [ht.2, Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦
        le_antisymm (hall0 i) (ht.1 i)]
    have hlt_of_pos : ∀ i, 0 < t i → t i * ⟪x - z i, y - F x - w i⟫_ℝ < 0 := fun i hti ↦
      mul_neg_of_pos_of_neg hti (lt_of_not_ge fun hge ↦ hno i hti ⟨ht, hge⟩)
    have hterm_le : ∀ i : ι, t i * ⟪x - z i, y - F x - w i⟫_ℝ ≤ 0 := fun i ↦ by
      rcases eq_or_lt_of_le (ht.1 i) with hti | hti
      · rw [← hti, zero_mul]
      · exact (hlt_of_pos i hti).le
    have hsum_lt : ∑ i, t i * ⟪x - z i, y - F x - w i⟫_ℝ < 0 := by
      simpa using Finset.sum_lt_sum (fun i _ ↦ hterm_le i)
        ⟨i₀, Finset.mem_univ i₀, hlt_of_pos i₀ hi₀⟩
    exact not_lt_of_ge hsum_nonneg hsum_lt
  obtain ⟨t, _, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hcov
  exact ⟨∑ j, t j • z j, fun i ↦ (hall i).2⟩

/-- **Finite-dimensional Minty–KKM surjectivity for coercive continuous perturbations**:
if $A$ is maximally monotone on a finite-dimensional real inner product space $H$, $F : H \to H$
is continuous, $(z_0, w_0) \in \mathrm{gra}(A)$, and $\langle x - z_0, y - F(x) - w_0 \rangle < 0$
for all $\|x - z_0\| > R$, then there exists $x \in H$ with $y - F(x) \in A(x)$. -/
theorem IsMaximalMonotone.exists_sub_mem_of_continuous_coercive [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} (hF : Continuous F)
    {z₀ w₀ : H} (hz₀ : w₀ ∈ A z₀) (y : H) {R : ℝ}
    (hcoer : ∀ x : H, R < ‖x - z₀‖ → ⟪x - z₀, y - F x - w₀⟫_ℝ < 0) :
    ∃ x : H, y - F x ∈ A x := by
  classical
  let K : Set H := closedBall z₀ (max R 0)
  have hK_comp : IsCompact K := isCompact_closedBall z₀ (max R 0)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let T : graph A → Set K := fun p ↦
    ((↑) : K → H) ⁻¹' {x : H | 0 ≤ ⟪x - p.1.1, y - F x - p.1.2⟫_ℝ}
  have hT_closed : ∀ p : graph A, IsClosed (T p) := fun p ↦
    (isClosed_le continuous_const <| (continuous_id.sub continuous_const).inner
      ((continuous_const.sub hF).sub continuous_const)).preimage continuous_subtype_val
  let p₀ : graph A := ⟨(z₀, w₀), hz₀⟩
  have hT_fip : ∀ t : Finset (graph A), (⋂ p ∈ t, T p).Nonempty := fun t ↦ by
    let s : Finset (graph A) := insert p₀ t
    have : Nonempty s := ⟨⟨p₀, Finset.mem_insert_self p₀ t⟩⟩
    obtain ⟨x, hx⟩ := finite_inter_nonlinear_mintySet hA.isSetMonotone hF y
      (fun i : s ↦ i.1.1) (fun i : s ↦ i.1.2)
    have hx_p₀ : 0 ≤ ⟪x - z₀, y - F x - w₀⟫_ℝ := hx ⟨p₀, Finset.mem_insert_self p₀ t⟩
    have hx_K : x ∈ K := by
      rw [mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      exact absurd (hcoer x ((le_max_left R 0).trans_lt hgt)) (not_lt_of_ge hx_p₀)
    exact ⟨⟨x, hx_K⟩, Set.mem_iInter₂.mpr fun p hp ↦ hx ⟨p, Finset.mem_insert_of_mem hp⟩⟩
  have : Nonempty (graph A) := ⟨p₀⟩
  obtain ⟨⟨x, _⟩, hx_all⟩ := CompactSpace.iInter_nonempty hT_closed hT_fip
  refine ⟨x, hA.mem_of_monotone fun z w hw ↦ ?_⟩
  exact Set.mem_iInter.mp hx_all ⟨(z, w), hw⟩

/-- **Surjectivity of $F + A$ for continuous strongly monotone $F$** in finite dimensions:
if $A$ is maximally monotone and $F : H \to H$ is continuous and $\alpha$-strongly monotone
($\alpha > 0$), then $\mathrm{ran}(F + A) = H$. -/
theorem IsMaximalMonotone.exists_sub_mem_of_continuous_stronglyMonotone [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} (hF : Continuous F)
    {α : ℝ} (hα : 0 < α) (hstrong : ∀ x y : H, α * ‖x - y‖ ^ 2 ≤ ⟪x - y, F x - F y⟫_ℝ)
    (y : H) : ∃ x : H, y - F x ∈ A x := by
  obtain ⟨⟨z₀, w₀⟩, hz₀⟩ := hA.graph_nonempty
  refine hA.exists_sub_mem_of_continuous_coercive hF hz₀ y
    (R := ‖y - F z₀ - w₀‖ / α) fun x hgt ↦ ?_
  have hpos : 0 < ‖x - z₀‖ := lt_of_le_of_lt (by positivity) hgt
  have hF_in : α * ‖x - z₀‖ ^ 2 ≤ ⟪x - z₀, F x - F z₀⟫_ℝ := hstrong x z₀
  have hcs : ⟪x - z₀, y - F z₀ - w₀⟫_ℝ ≤ ‖x - z₀‖ * ‖y - F z₀ - w₀‖ :=
    real_inner_le_norm _ _
  have hid : ⟪x - z₀, y - F x - w₀⟫_ℝ =
      ⟪x - z₀, y - F z₀ - w₀⟫_ℝ - ⟪x - z₀, F x - F z₀⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hmul : ‖y - F z₀ - w₀‖ < α * ‖x - z₀‖ := (div_lt_iff₀' hα).mp hgt
  have hlt : ‖x - z₀‖ * ‖y - F z₀ - w₀‖ < α * ‖x - z₀‖ ^ 2 := by nlinarith
  linarith

/-- **Surjectivity of $\nabla\psi + A$ for full-domain supercoercive Legendre $\psi$** in finite
dimensions: if $A$ is maximally monotone and $\psi \in \Gamma_0(H)$ is Legendre, supercoercive,
and finite everywhere, then $\mathrm{ran}(\nabla\psi + A) = H$. -/
theorem IsMaximalMonotone.exists_sub_gradient_mem_of_isLegendre_isSupercoercive
    [FiniteDimensional ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {ψ : H → EReal} (hψ : InGamma0 ψ) (hleg : IsLegendre ψ) (hsup : IsSupercoercive ψ)
    (huniv : {z : H | ψ z ≠ ⊤} = univ) (y : H) :
    ∃ x : H, y - gradient (fun z ↦ (ψ z).toReal) x ∈ A x := by
  have hint : interior {z : H | ψ z ≠ ⊤} = univ := by rw [huniv, interior_univ]
  have hcont : Continuous (gradient (fun z ↦ (ψ z).toReal)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((continuousOn_gradient_toReal_of_isLegendre hψ hleg).continuousAt
      (isOpen_interior.mem_nhds (by rw [hint]; exact mem_univ x)))
  obtain ⟨⟨z₀, w₀⟩, hz₀⟩ := hA.graph_nonempty
  let M : ℝ := ‖y - w₀‖ + 1
  obtain ⟨R₀, hR₀⟩ := (VariationalAnalysis.isSupercoercive_iff.mp hsup) M
  let C : ℝ := ‖z₀‖ * ‖y - w₀‖ + |(ψ z₀).toReal| + 1
  let R₁ : ℝ := max R₀ C
  refine hA.exists_sub_mem_of_continuous_coercive hcont hz₀ y (R := R₁ + ‖z₀‖) fun x hgt ↦ ?_
  have hx_norm_gt : R₁ < ‖x‖ := by
    have htri : ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le x z₀
    linarith
  have hx_ge_R₀ : R₀ ≤ ‖x‖ := (le_max_left R₀ C).trans hx_norm_gt.le
  have hx_gt_C : C < ‖x‖ := (le_max_right R₀ C).trans_lt hx_norm_gt
  have hψ_x : M * ‖x‖ ≤ (ψ x).toReal := by
    have h1 := hR₀ x hx_ge_R₀
    have hx_top : ψ x ≠ ⊤ := eq_univ_iff_forall.mp huniv x
    rw [← EReal.coe_toReal hx_top (hψ.ne_bot x), EReal.coe_le_coe_iff] at h1
    exact h1
  have hsub_x : gradient (fun z ↦ (ψ z).toReal) x ∈ subdifferential (innerₗ H) ψ x := by
    rw [subdifferential_eq_singleton_gradient_of_isLegendre hψ hleg
      (by rw [hint]; exact mem_univ x)]
    exact mem_singleton _
  have hconv_le :
      (ψ x).toReal + ⟪z₀ - x, gradient (fun z ↦ (ψ z).toReal) x⟫_ℝ ≤ (ψ z₀).toReal := by
    have hz₀_top : ψ z₀ ≠ ⊤ := eq_univ_iff_forall.mp huniv z₀
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_x (x' := z₀)
      hz₀_top
    simpa only [innerₗ_apply_apply] using h1
  have hgrad_lb : (ψ x).toReal - (ψ z₀).toReal ≤
      ⟪x - z₀, gradient (fun z ↦ (ψ z).toReal) x⟫_ℝ := by
    rw [show x - z₀ = -(z₀ - x) by abel, inner_neg_left]; linarith
  have hyw_ub : ⟪x - z₀, y - w₀⟫_ℝ ≤ (‖x‖ + ‖z₀‖) * ‖y - w₀‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_sub_le x z₀) (norm_nonneg _))
  have hid : ⟪x - z₀, y - gradient (fun z ↦ (ψ z).toReal) x - w₀⟫_ℝ =
      ⟪x - z₀, y - w₀⟫_ℝ - ⟪x - z₀, gradient (fun z ↦ (ψ z).toReal) x⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hψ_z₀ : (ψ z₀).toReal ≤ |(ψ z₀).toReal| := le_abs_self _
  dsimp only [M, C] at hψ_x hx_gt_C
  linarith

/-- A set-valued operator $M$ is $\gamma$-hypomonotone iff $M + \gamma\,\mathrm{Id}$ is monotone. -/
theorem isSetMonotone_opAdd_smul_id_iff {γ : ℝ} {M : H → Set H} :
    IsSetMonotone (opAdd M (ofFun fun x : H ↦ γ • x)) ↔ IsSetHypomonotone γ M := by
  simp only [isSetMonotone_iff, isSetHypomonotone_iff, mem_opAdd_iff, mem_ofFun_iff]
  constructor
  · intro h x y u v hu hv
    have h1 := h ⟨u, hu, γ • x, rfl, rfl⟩ ⟨v, hv, γ • y, rfl, rfl⟩
    rw [show (u + γ • x) - (v + γ • y) = (u - v) + γ • (x - y) by rw [smul_sub]; abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    linarith
  · rintro h x y _ _ ⟨u, hu, _, rfl, rfl⟩ ⟨v, hv, _, rfl, rfl⟩
    rw [show (u + γ • x) - (v + γ • y) = (u - v) + γ • (x - y) by rw [smul_sub]; abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [h hu hv]

/-- $M + \gamma\,\mathrm{Id}$ is maximally monotone iff $M$ is maximally $\gamma$-hypomonotone
(i.e. $\gamma$-hypomonotone and no $\gamma$-hypomonotone operator extends $\mathrm{gra}(M)$
properly). -/
theorem isMaximalMonotone_opAdd_smul_id_iff {γ : ℝ} {M : H → Set H} :
    IsMaximalMonotone (opAdd M (ofFun fun x : H ↦ γ • x)) ↔
      IsSetHypomonotone γ M ∧
        ∀ M' : H → Set H, IsSetHypomonotone γ M' → graph M ⊆ graph M' → M' = M := by
  constructor
  · intro hmax
    refine ⟨isSetMonotone_opAdd_smul_id_iff.mp hmax.isSetMonotone, fun M' hM' hsub ↦ ?_⟩
    have hM'_mono : IsSetMonotone (opAdd M' (ofFun fun x : H ↦ γ • x)) :=
      isSetMonotone_opAdd_smul_id_iff.mpr hM'
    funext x; ext u
    refine ⟨fun hu ↦ ?_, fun hu ↦ (mem_graph_iff (p := (x, u))).mp (hsub (mem_graph_iff.mpr hu))⟩
    have hmem : u + γ • x ∈ opAdd M (ofFun fun z : H ↦ γ • z) x := by
      refine hmax.mem_of_monotone fun y w ⟨v, hv, z, hfx, heq⟩ ↦ ?_
      rw [mem_ofFun_iff] at hfx; subst hfx; subst heq
      exact hM'_mono (x := x) (y := y) ⟨u, hu, γ • x, rfl, rfl⟩
        ⟨v, (mem_graph_iff (p := (y, v))).mp (hsub (mem_graph_iff.mpr hv)), γ • y, rfl, rfl⟩
    rcases mem_opAdd_iff.mp hmem with ⟨u', hu', _, hfx, heq⟩
    rw [mem_ofFun_iff] at hfx; subst hfx
    exact (add_right_cancel heq) ▸ hu'
  · rintro ⟨hhypo, hmax⟩
    classical
    refine ⟨isSetMonotone_opAdd_smul_id_iff.mpr hhypo, fun x u hrel ↦ ?_⟩
    let M' : H → Set H := fun z ↦ if z = x then insert (u - γ • x) (M x) else M z
    have hsub : graph M ⊆ graph M' := by
      rintro ⟨z, w⟩ hw
      rw [mem_graph_iff] at hw ⊢
      change w ∈ if z = x then insert (u - γ • x) (M x) else M z
      split_ifs with hz
      · subst hz; exact mem_insert_of_mem _ hw
      · exact hw
    have hM'_hypo : IsSetHypomonotone γ M' := by
      have hrel' : ∀ ⦃y v : H⦄, v ∈ M y → -γ * ‖x - y‖ ^ 2 ≤ ⟪x - y, (u - γ • x) - v⟫_ℝ := by
        intro y v hv
        have h1 := hrel (y := y) (v := v + γ • y) ⟨v, hv, γ • y, rfl, rfl⟩
        rw [show u - (v + γ • y) = ((u - γ • x) - v) + γ • (x - y) by rw [smul_sub]; abel,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
        linarith
      intro a b ua vb hua hvb
      change ua ∈ if a = x then insert (u - γ • x) (M x) else M a at hua
      change vb ∈ if b = x then insert (u - γ • x) (M x) else M b at hvb
      by_cases ha : a = x <;> by_cases hb : b = x
      · subst ha; subst hb
        simp only [sub_self, norm_zero, sq, mul_zero, inner_zero_left]
        exact le_rfl
      · subst ha
        simp only [↓reduceIte, mem_insert_iff] at hua
        rw [ite_eq_right_iff.2 (fun hbx ↦ absurd hbx hb)] at hvb
        rcases hua with rfl | hua'
        · exact hrel' hvb
        · exact hhypo hua' hvb
      · subst hb
        rw [ite_eq_right_iff.2 (fun hax ↦ absurd hax ha)] at hua
        simp only [↓reduceIte, mem_insert_iff] at hvb
        rcases hvb with rfl | hvb'
        · rw [show a - b = -(b - a) by abel, show ua - (u - γ • b) = -((u - γ • b) - ua) by abel,
            inner_neg_left, inner_neg_right, neg_neg, norm_neg]
          exact hrel' hua
        · exact hhypo hua hvb'
      · rw [ite_eq_right_iff.2 (fun hax ↦ absurd hax ha)] at hua
        rw [ite_eq_right_iff.2 (fun hbx ↦ absurd hbx hb)] at hvb
        exact hhypo hua hvb
    have heq : M' = M := hmax M' hM'_hypo hsub
    have hmem : u - γ • x ∈ M x := by
      have : u - γ • x ∈ M' x := by
        dsimp only [M']; rw [ite_eq_left_iff.2 (fun hne ↦ absurd rfl hne)]; exact mem_insert _ _
      rwa [heq] at this
    exact ⟨u - γ • x, hmem, γ • x, rfl, sub_add_cancel u (γ • x)⟩

end KkmSurjectivity

/-! ### Full Effective Domain of Smooth Legendre Kernels and Real-to-EReal Bridges -/

section LegendreBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every Legendre function whose gradient is Lipschitz on $\mathrm{int}(\mathrm{dom}\,h)$ in
finite dimensions automatically has full effective domain $\mathrm{dom}\,h = H$. -/
theorem eq_univ_of_isLegendre_of_lipschitzOn_gradient [FiniteDimensional ℝ H]
    {h : H → EReal} (hh : InGamma0 h) (hleg : IsLegendre h) {L : ℝ≥0}
    (hlip : LipschitzOnWith L (gradient (fun z ↦ (h z).toReal)) (interior {z : H | h z ≠ ⊤})) :
    {z : H | h z ≠ ⊤} = univ := by
  let U : Set H := interior {z : H | h z ≠ ⊤}
  have hU_univ : U = univ := by
    by_contra hne
    have hne_c : (Uᶜ).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      exact hne (compl_empty_iff.mp hemp)
    obtain ⟨q, hq⟩ := hne_c
    obtain ⟨p, hp⟩ := hleg.isEssentiallySmooth.nonempty_interior_effDom
    let γ : ℝ → H := fun t ↦ (1 - t) • p + t • q
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ U}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage hγ_cont)
    have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by simpa [γ] using hq⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hγ_open : IsOpen {t : ℝ | γ t ∈ U} := isOpen_interior.preimage hγ_cont
    have ht₀_pos : 0 < t₀ := by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hγ_open 0 (by simpa [γ] using hp)
      have hle : δ ≤ t₀ := le_csInf hS_ne fun t ht ↦ by
        by_contra hlt
        push Not at hlt
        exact ht.2 (hball (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.1]; exact hlt))
      exact lt_of_lt_of_le hδ hle
    have ht₀_le : t₀ ≤ 1 :=
      csInf_le hS_bdd ⟨right_mem_Icc.mpr zero_le_one, by simpa [γ] using hq⟩
    let tSeq : ℕ → ℝ := fun n ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))
    have htSeq_lt : ∀ n : ℕ, tSeq n < t₀ := fun n ↦ by
      have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      dsimp only [tSeq]
      nlinarith
    have htSeq_nonneg : ∀ n : ℕ, 0 ≤ tSeq n := fun n ↦ by
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact mul_nonneg ht₀_pos.le (sub_nonneg.mpr h1)
    have hx_mem : ∀ n : ℕ, γ (tSeq n) ∈ U := fun n ↦ by
      by_contra hnot
      have hmemS : tSeq n ∈ S := ⟨⟨htSeq_nonneg n, (htSeq_lt n).le.trans ht₀_le⟩, hnot⟩
      exact absurd (csInf_le hS_bdd hmemS) (not_le_of_gt (htSeq_lt n))
    have htSeq_lim : Tendsto tSeq atTop (𝓝 t₀) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul : Tendsto (fun n : ℕ ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (t₀ * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
      simpa [tSeq] using hmul
    have hx_lim : Tendsto (fun n ↦ γ (tSeq n)) atTop (𝓝 (γ t₀)) :=
      (hγ_cont.tendsto t₀).comp htSeq_lim
    let gSeq : ℕ → H := fun n ↦ gradient (fun z ↦ (h z).toReal) (γ (tSeq n))
    have hg_ball : ∀ n : ℕ,
        gSeq n ∈ closedBall (gradient (fun z ↦ (h z).toReal) p) (L * ‖q - p‖) := fun n ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hlip.dist_le_mul (γ (tSeq n)) (hx_mem n) p hp
      rw [dist_eq_norm, dist_eq_norm] at h1
      have hdiff : γ (tSeq n) - p = tSeq n • (q - p) := by
        dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      have htn_le : tSeq n ≤ 1 := (htSeq_lt n).le.trans ht₀_le
      calc ‖gSeq n - gradient (fun z ↦ (h z).toReal) p‖
          ≤ (L : ℝ) * ‖γ (tSeq n) - p‖ := h1
        _ = (L : ℝ) * (tSeq n * ‖q - p‖) := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (htSeq_nonneg n)]
        _ ≤ (L : ℝ) * (1 * ‖q - p‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htn_le (norm_nonneg _))
              L.coe_nonneg
        _ = (L : ℝ) * ‖q - p‖ := by ring
    obtain ⟨g₀, -, φ, hφ_mono, hg_lim⟩ :=
      (isCompact_closedBall (gradient (fun z ↦ (h z).toReal) p) (L * ‖q - p‖)).tendsto_subseq
        hg_ball
    have hg_mem : ∀ n : ℕ, gSeq (φ n) ∈ subdifferential (innerₗ H) h (γ (tSeq (φ n))) :=
      fun n ↦ by
        rw [subdifferential_eq_singleton_gradient_of_isLegendre hh hleg (hx_mem (φ n))]
        exact mem_singleton _
    have hg₀_mem : g₀ ∈ subdifferential (innerₗ H) h (γ t₀) :=
      mem_subdifferential_of_tendsto_inGamma0 hh (hx_lim.comp hφ_mono.tendsto_atTop) hg_lim
        (Eventually.of_forall hg_mem)
    rw [subdifferential_eq_empty_of_notMem_interior hh hleg.isEssentiallySmooth ht₀_mem.2]
      at hg₀_mem
    exact hg₀_mem
  exact eq_univ_iff_forall.mpr fun z ↦
    interior_subset (show z ∈ U by rw [hU_univ]; exact mem_univ z)

/-- A continuous convex function $h : H \to \mathbb{R}$ induces an element of $\Gamma_0(H)$. -/
theorem inGamma0_coe_of_convexOn_continuous {h : H → ℝ} (hconv : ConvexOn ℝ univ h)
    (hcont : Continuous h) : InGamma0 (fun x ↦ (h x : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    EReal.continuous_coe_iff.mpr hcont |>.lowerSemicontinuous,
    fun ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff]
    at h₁ h₂ ⊢
  have hle := hconv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hle
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Any differentiable $\mu$-strongly convex real function ($\mu > 0$) induces a supercoercive
functional in $\Gamma_0(H)$. -/
theorem isSupercoercive_coe_of_strongConvexOn [CompleteSpace H] {h : H → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn univ μ h) (hdiff : Differentiable ℝ h) :
    IsSupercoercive (fun x ↦ (h x : EReal)) := by
  intro M
  let g0 : H := gradient h 0
  have hlb : ∀ x : H, h 0 + ⟪g0, x⟫_ℝ + μ / 2 * ‖x‖ ^ 2 ≤ h x := fun x ↦ by
    have h1 := hstrong.add_inner_add_half_le_of_hasFDerivAt
      ((hdiff 0).hasGradientAt.hasFDerivAt) x
    simpa only [sub_zero, InnerProductSpace.toDual_apply_apply, g0] using h1
  let R : ℝ := max (2 * (M + ‖g0‖ + |h 0|) / μ) 1
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [EReal.coe_le_coe_iff]
  have hx1 : 1 ≤ ‖x‖ := (le_max_right _ 1).trans hx
  have hx_ge : 2 * (M + ‖g0‖ + |h 0|) / μ ≤ ‖x‖ := (le_max_left _ 1).trans hx
  have hcs : -‖g0‖ * ‖x‖ ≤ ⟪g0, x⟫_ℝ := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm g0 x)
    linarith
  have hmul : 2 * (M + ‖g0‖ + |h 0|) ≤ μ * ‖x‖ := (div_le_iff₀' hμ).mp hx_ge
  have hquad : (M + ‖g0‖ + |h 0|) * ‖x‖ ≤ μ / 2 * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h0_le : -|h 0| ≤ h 0 := neg_abs_le _
  have h0_mul : |h 0| ≤ |h 0| * ‖x‖ := le_mul_of_one_le_right (abs_nonneg _) hx1
  linarith [hlb x]

/-- Any differentiable $\mu$-strongly convex real function ($\mu > 0$) on a finite-dimensional real
inner product space induces a Legendre function in $\Gamma_0(H)$. -/
theorem isLegendre_coe_of_strongConvexOn_differentiable [FiniteDimensional ℝ H] {h : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ h) (hdiff : Differentiable ℝ h) :
    IsLegendre (fun x ↦ (h x : EReal)) := by
  have hconv : ConvexOn ℝ univ h := hstrong.convexOn (fun _ ↦ by positivity)
  have hgamma := inGamma0_coe_of_convexOn_continuous hconv hdiff.continuous
  have hsub_eq :
      ∀ x : H, subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x = {gradient h x} := by
    intro x
    ext v
    rw [mem_singleton_iff]
    constructor
    · intro hv
      have hle : ∀ z : H, h x + ⟪z - x, v⟫_ℝ ≤ h z := fun z ↦ by
        simpa only [innerₗ_apply_apply, EReal.toReal_coe] using
          TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv
            (EReal.coe_ne_top (h z))
      have hderiv := (hdiff x).hasGradientAt.hasFDerivAt
      have heq_in : ∀ w : H, ⟪v, w⟫_ℝ = ⟪gradient h x, w⟫_ℝ := fun w ↦ by
        have hpos_dir : ⟪v, w⟫_ℝ ≤ ⟪gradient h x, w⟫_ℝ := by
          have hd : HasDerivAt (fun t : ℝ ↦ h (x + t • w)) ⟪gradient h x, w⟫_ℝ 0 := by
            have hd1 : HasLineDerivAt ℝ h ⟪gradient h x, w⟫_ℝ x w := by
              simpa [InnerProductSpace.toDual_apply_apply] using hderiv.hasLineDerivAt w
            simpa only [HasLineDerivAt, HasLineDerivWithinAt] using hd1
          have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
              ⟪v, w⟫_ℝ ≤ t⁻¹ • (h (x + (0 + t) • w) - h (x + (0 : ℝ) • w)) := by
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            have hx1 := hle (x + t • w)
            rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm v w] at hx1
            rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div]
            exact (le_div_iff₀ ht).mpr (by linarith)
          exact ge_of_tendsto hd.tendsto_slope_zero_right hbound
        have hneg_dir : ⟪v, -w⟫_ℝ ≤ ⟪gradient h x, -w⟫_ℝ := by
          have hd : HasDerivAt (fun t : ℝ ↦ h (x + t • (-w))) ⟪gradient h x, -w⟫_ℝ 0 := by
            have hd1 : HasLineDerivAt ℝ h ⟪gradient h x, -w⟫_ℝ x (-w) := by
              simpa [InnerProductSpace.toDual_apply_apply] using hderiv.hasLineDerivAt (-w)
            simpa only [HasLineDerivAt, HasLineDerivWithinAt] using hd1
          have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
              ⟪v, -w⟫_ℝ ≤ t⁻¹ • (h (x + (0 + t) • (-w)) - h (x + (0 : ℝ) • (-w))) := by
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            have hx1 := hle (x + t • (-w))
            rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm v (-w)] at hx1
            rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div]
            exact (le_div_iff₀ ht).mpr (by linarith)
          exact ge_of_tendsto hd.tendsto_slope_zero_right hbound
        rw [inner_neg_right, inner_neg_right, neg_le_neg_iff] at hneg_dir
        linarith
      have hsub : ⟪v - gradient h x, v - gradient h x⟫_ℝ = 0 := by
        rw [inner_sub_left, heq_in (v - gradient h x), sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)
    · rintro rfl
      refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
        (fun z ↦ hgamma.ne_bot z) (EReal.coe_ne_top _)).mpr fun z _ ↦ ?_
      rw [innerₗ_apply_apply, EReal.toReal_coe, EReal.toReal_coe, real_inner_comm]
      exact hconv.add_inner_le_of_hasFDerivAt (hdiff x).hasGradientAt.hasFDerivAt z
  have hes : IsEssentiallySmooth (fun x ↦ (h x : EReal)) :=
    ⟨by rw [eq_univ_of_forall (s := {x : H | (h x : EReal) ≠ ⊤}) fun _ ↦ EReal.coe_ne_top _,
      interior_univ]; exact ⟨0, mem_univ 0⟩,
     fun x ↦ by rw [hsub_eq x]; exact Set.subsingleton_singleton⟩
  have hstrict_mono :
      IsSetStrictlyMonotone (subdifferential (innerₗ H) (fun x ↦ (h x : EReal))) := by
    intro x y u v hu hv hne
    rw [hsub_eq x, mem_singleton_iff] at hu
    rw [hsub_eq y, mem_singleton_iff] at hv
    subst hu; subst hv
    have hm := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hstrong
      (fun z ↦ (hdiff z).hasGradientAt.hasFDerivAt) x y
    rw [real_inner_comm] at hm
    exact lt_of_lt_of_le (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) hm
  have hesc : IsEssentiallyStrictlyConvex (fun x ↦ (h x : EReal)) :=
    hgamma.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.mpr hstrict_mono
  exact ⟨hes, hesc⟩

end LegendreBridges

/-! ### Bregman $h$-Resolvents for Real and Extended-Real Kernels -/

section BregmanResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Set-valued Bregman $h$-resolvent $R_M^h(x) = (\nabla h + M)^{-1}(\nabla h(x))$ for a real
differentiable kernel $h : H \to \mathbb{R}$. -/
def setBregmanResolventReal [CompleteSpace H] (h : H → ℝ) (M : H → Set H) (x : H) : Set H :=
  {y : H | gradient h x - gradient h y ∈ M y}

/-- Definitional unfolding of `MonotoneOperator.setBregmanResolventReal`. -/
theorem setBregmanResolventReal_def [CompleteSpace H] (h : H → ℝ) (M : H → Set H) (x : H) :
    setBregmanResolventReal h M x = {y : H | gradient h x - gradient h y ∈ M y} := rfl

/-- Membership characterization for `MonotoneOperator.setBregmanResolventReal`. -/
@[simp, grind =]
theorem mem_setBregmanResolventReal_iff [CompleteSpace H] {h : H → ℝ} {M : H → Set H} {x y : H} :
    y ∈ setBregmanResolventReal h M x ↔ gradient h x - gradient h y ∈ M y := Iff.rfl

/-- Totalized single-valued Bregman $h$-resolvent $R_M^h(x)$ for a real kernel
$h : H \to \mathbb{R}$, returning `0` when $R_M^h(x) = \varnothing$. -/
noncomputable def bregmanResolventReal [CompleteSpace H] (h : H → ℝ) (M : H → Set H) (x : H) :
    H := by
  classical
  exact if hex : ∃ y : H, y ∈ setBregmanResolventReal h M x then hex.choose else 0

/-- Definitional unfolding of `MonotoneOperator.bregmanResolventReal`. -/
theorem bregmanResolventReal_def [CompleteSpace H]
    (h : H → ℝ) (M : H → Set H) (x : H) :
    bregmanResolventReal h M x = by
      classical
      exact if hex : ∃ y : H, y ∈ setBregmanResolventReal h M x then hex.choose else 0 := rfl

/-- Totalized-value guard for `bregmanResolventReal`. -/
theorem bregmanResolventReal_eq_zero_of_not_exists [CompleteSpace H]
    {h : H → ℝ} {M : H → Set H} {x : H}
    (hn : ¬ ∃ y : H, y ∈ setBregmanResolventReal h M x) :
    bregmanResolventReal h M x = 0 := by
  classical
  rw [bregmanResolventReal_def, dite_eq_right_of_eq_false (eq_false hn)]

/-- When `setBregmanResolventReal h M x` is nonempty, `bregmanResolventReal h M x` belongs to it. -/
theorem bregmanResolventReal_spec_of_exists [CompleteSpace H]
    {h : H → ℝ} {M : H → Set H} {x : H}
    (hex : ∃ y : H, y ∈ setBregmanResolventReal h M x) :
    bregmanResolventReal h M x ∈ setBregmanResolventReal h M x := by
  classical
  have heq : bregmanResolventReal h M x = hex.choose := by
    simp only [bregmanResolventReal_def, hex, ↓reduceDIte]
  rw [heq]; exact hex.choose_spec

/-- If $h : H \to \mathbb{R}$ is differentiable and $\mu_h$-strongly convex and $M$ is
$\gamma$-hypomonotone with $\mu_h > \gamma$, then $R_M^h$ is at most single-valued. -/
theorem isAtMostSingleValued_setBregmanResolventReal [CompleteSpace H]
    {h : H → ℝ} {M : H → Set H} {μh γ : ℝ}
    (hμ : γ < μh) (hstrong : StrongConvexOn univ μh h) (hdiff : Differentiable ℝ h)
    (hM : IsSetHypomonotone γ M) :
    IsAtMostSingleValued (setBregmanResolventReal h M) := by
  intro x y₁ hy₁ y₂ hy₂
  rw [mem_setBregmanResolventReal_iff] at hy₁ hy₂
  have hhypo := hM hy₁ hy₂
  have hm := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hstrong
    (fun z ↦ (hdiff z).hasGradientAt.hasFDerivAt) y₁ y₂
  rw [real_inner_comm] at hm
  have hdiff_in : ⟪y₁ - y₂, (gradient h x - gradient h y₁) - (gradient h x - gradient h y₂)⟫_ℝ =
      -⟪y₁ - y₂, gradient h y₁ - gradient h y₂⟫_ℝ := by
    rw [show (gradient h x - gradient h y₁) - (gradient h x - gradient h y₂) =
      -(gradient h y₁ - gradient h y₂) by abel, inner_neg_right]
  rw [hdiff_in] at hhypo
  have hle : (μh - γ) * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (sub_pos.mpr hμ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y₁ - y₂)]))

/-- Existence and uniqueness of the Bregman $h$-resolvent $R_M^h(x)$ for a differentiable
$\mu_h$-strongly convex kernel $h : H \to \mathbb{R}$ and a maximal $\gamma$-hypomonotone operator
$M$ ($\mu_h > \gamma$) on a finite-dimensional space $H$. -/
theorem existsUnique_mem_setBregmanResolventReal_of_strongConvexOn [FiniteDimensional ℝ H]
    {h : H → ℝ} {M : H → Set H} {μh γ : ℝ} (hμ : γ < μh)
    (hstrong : StrongConvexOn univ μh h) (hdiff : Differentiable ℝ h)
    (hMmax : IsMaximalMonotone (opAdd M (ofFun fun z : H ↦ γ • z))) (x : H) :
    ∃! y : H, y ∈ setBregmanResolventReal h M x := by
  let hshift : H → ℝ := fun z ↦ h z - μh / 2 * ‖z‖ ^ 2
  have hconv_shift : ConvexOn ℝ univ hshift :=
    TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hstrong
  have hdiff_shift : Differentiable ℝ hshift := fun z ↦
    (TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hdiff z).hasGradientAt.hasFDerivAt).differentiableAt
  have hgrad_shift : ∀ z : H, gradient hshift z = gradient h z - μh • z := fun z ↦ by
    have h1 := (TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := μh)
      (hdiff z).hasGradientAt.hasFDerivAt).hasGradientAt.gradient
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [h1, InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  have hcont_shift : Continuous (gradient hshift) :=
    continuousOn_univ.mp (PaperLib.Optimization.continuousOn_gradient_of_convexOn_isOpen
      isOpen_univ hconv_shift (fun z _ ↦ hdiff_shift z))
  have hcont_grad : Continuous (gradient h) := by
    have heq : gradient h = fun z ↦ gradient hshift z + μh • z := by
      ext z; rw [hgrad_shift z, sub_add_cancel]
    rw [heq]
    exact hcont_shift.add (continuous_const.smul continuous_id)
  let F : H → H := fun z ↦ gradient h z - γ • z
  have hcont_F : Continuous F := hcont_grad.sub (continuous_const.smul continuous_id)
  have hμγ : 0 < μh - γ := sub_pos.mpr hμ
  have hstrong_F : ∀ a b : H, (μh - γ) * ‖a - b‖ ^ 2 ≤ ⟪a - b, F a - F b⟫_ℝ := fun a b ↦ by
    have hm := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hstrong
      (fun z ↦ (hdiff z).hasGradientAt.hasFDerivAt) a b
    rw [real_inner_comm] at hm
    dsimp only [F]
    rw [show (gradient h a - γ • a) - (gradient h b - γ • b) =
      (gradient h a - gradient h b) - γ • (a - b) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨y, hy⟩ := hMmax.exists_sub_mem_of_continuous_stronglyMonotone hcont_F
    hμγ hstrong_F (gradient h x)
  rcases mem_opAdd_iff.mp hy with ⟨u, hu, _, hfx, heq⟩
  rw [mem_ofFun_iff] at hfx; subst hfx
  have hy_mem : y ∈ setBregmanResolventReal h M x := by
    rw [mem_setBregmanResolventReal_iff]
    have heq' : gradient h x - gradient h y = u := by
      have : u + γ • y = gradient h x - (gradient h y - γ • y) := heq
      rw [← sub_eq_iff_eq_add.mpr this.symm]
      abel
    rwa [heq']
  have hhypo : IsSetHypomonotone γ M := isSetMonotone_opAdd_smul_id_iff.mp hMmax.isSetMonotone
  exact ⟨y, hy_mem, fun y' hy' ↦
    isAtMostSingleValued_setBregmanResolventReal hμ hstrong hdiff hhypo x hy' hy_mem⟩

/-- Under strong convexity ($\mu_h > \gamma$) and maximal $\gamma$-hypomonotonicity,
`bregmanResolventReal h M x ∈ setBregmanResolventReal h M x`. -/
theorem mem_setBregmanResolventReal_bregmanResolventReal [FiniteDimensional ℝ H]
    {h : H → ℝ} {M : H → Set H} {μh γ : ℝ} (hμ : γ < μh)
    (hstrong : StrongConvexOn univ μh h) (hdiff : Differentiable ℝ h)
    (hMmax : IsMaximalMonotone (opAdd M (ofFun fun z : H ↦ γ • z))) (x : H) :
    bregmanResolventReal h M x ∈ setBregmanResolventReal h M x :=
  bregmanResolventReal_spec_of_exists
    (existsUnique_mem_setBregmanResolventReal_of_strongConvexOn hμ hstrong hdiff hMmax x).exists

/-- Characterization `y = bregmanResolventReal h M x ↔ ∇h(x) - ∇h(y) ∈ M(y)`. -/
theorem eq_bregmanResolventReal_iff [FiniteDimensional ℝ H]
    {h : H → ℝ} {M : H → Set H} {μh γ : ℝ} (hμ : γ < μh)
    (hstrong : StrongConvexOn univ μh h) (hdiff : Differentiable ℝ h)
    (hMmax : IsMaximalMonotone (opAdd M (ofFun fun z : H ↦ γ • z))) {x y : H} :
    y = bregmanResolventReal h M x ↔ gradient h x - gradient h y ∈ M y := by
  refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
  · rw [heq]
    exact mem_setBregmanResolventReal_bregmanResolventReal hμ hstrong hdiff hMmax x
  · obtain ⟨_, _, huniq⟩ :=
      existsUnique_mem_setBregmanResolventReal_of_strongConvexOn hμ hstrong hdiff hMmax x
    exact (huniq y hmem).trans
      (huniq _ (mem_setBregmanResolventReal_bregmanResolventReal hμ hstrong hdiff hMmax x)).symm

/-- Set-valued Bregman $h$-resolvent $R_M^h(x) = (\nabla h + M)^{-1}(\nabla h(x))$ for an
extended-real Legendre kernel $h : H \to \overline{\mathbb{R}}$, restricted to
$\mathrm{int}(\mathrm{dom}\,h)$. -/
def setBregmanResolvent [CompleteSpace H] (h : H → EReal) (M : H → Set H) (x : H) : Set H :=
  {y : H | x ∈ interior {z : H | h z ≠ ⊤} ∧ y ∈ interior {z : H | h z ≠ ⊤} ∧
    gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y ∈ M y}

/-- Definitional unfolding of `MonotoneOperator.setBregmanResolvent`. -/
theorem setBregmanResolvent_def [CompleteSpace H] (h : H → EReal) (M : H → Set H) (x : H) :
    setBregmanResolvent h M x = {y : H | x ∈ interior {z : H | h z ≠ ⊤} ∧
      y ∈ interior {z : H | h z ≠ ⊤} ∧
      gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y ∈ M y} := rfl

/-- Membership characterization for `MonotoneOperator.setBregmanResolvent`. -/
@[simp, grind =]
theorem mem_setBregmanResolvent_iff [CompleteSpace H] {h : H → EReal} {M : H → Set H} {x y : H} :
    y ∈ setBregmanResolvent h M x ↔ x ∈ interior {z : H | h z ≠ ⊤} ∧
      y ∈ interior {z : H | h z ≠ ⊤} ∧
      gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y ∈ M y := Iff.rfl

/-- Totalized single-valued Bregman $h$-resolvent $R_M^h(x)$ for an extended-real kernel
$h : H \to \overline{\mathbb{R}}$, returning `0` when $R_M^h(x) = \varnothing$. -/
noncomputable def bregmanResolvent [CompleteSpace H] (h : H → EReal) (M : H → Set H) (x : H) :
    H := by
  classical
  exact if hex : ∃ y : H, y ∈ setBregmanResolvent h M x then hex.choose else 0

/-- Definitional unfolding of `MonotoneOperator.bregmanResolvent`. -/
theorem bregmanResolvent_def [CompleteSpace H]
    (h : H → EReal) (M : H → Set H) (x : H) :
    bregmanResolvent h M x = by
      classical
      exact if hex : ∃ y : H, y ∈ setBregmanResolvent h M x then hex.choose else 0 := rfl

/-- Totalized-value guard for `bregmanResolvent`. -/
theorem bregmanResolvent_eq_zero_of_not_exists [CompleteSpace H]
    {h : H → EReal} {M : H → Set H} {x : H}
    (hn : ¬ ∃ y : H, y ∈ setBregmanResolvent h M x) :
    bregmanResolvent h M x = 0 := by
  classical
  rw [bregmanResolvent_def, dite_eq_right_of_eq_false (eq_false hn)]

/-- When `setBregmanResolvent h M x` is nonempty, `bregmanResolvent h M x` belongs to it. -/
theorem bregmanResolvent_spec_of_exists [CompleteSpace H]
    {h : H → EReal} {M : H → Set H} {x : H}
    (hex : ∃ y : H, y ∈ setBregmanResolvent h M x) :
    bregmanResolvent h M x ∈ setBregmanResolvent h M x := by
  classical
  have heq : bregmanResolvent h M x = hex.choose := by
    simp only [bregmanResolvent_def, hex, ↓reduceDIte]
  rw [heq]; exact hex.choose_spec

/-- **Unconditional uniqueness of the Bregman $h$-resolvent** for any $\mu_h$-strongly convex
Legendre kernel $h$ and $\gamma$-hypomonotone operator $M$ with $\mu_h > \gamma$ (no full-domain
assumption needed for at-most-single-valuedness). -/
theorem isAtMostSingleValued_setBregmanResolvent [FiniteDimensional ℝ H]
    {h : H → EReal} {M : H → Set H} {μh γ : ℝ}
    (hμ : γ < μh) (hh : InGamma0 h) (hleg : IsLegendre h)
    (hstrong : StrongConvexOn (interior {z : H | h z ≠ ⊤}) μh (fun z ↦ (h z).toReal))
    (hM : IsSetHypomonotone γ M) :
    IsAtMostSingleValued (setBregmanResolvent h M) := by
  intro x y₁ hy₁ y₂ hy₂
  rw [mem_setBregmanResolvent_iff] at hy₁ hy₂
  have hhypo := hM hy₁.2.2 hy₂.2.2
  have hd₁ := (differentiableAt_toReal_of_isLegendre hh hleg y₁ hy₁.2.1).hasGradientAt.hasFDerivAt
  have hd₂ := (differentiableAt_toReal_of_isLegendre hh hleg y₂ hy₂.2.1).hasGradientAt.hasFDerivAt
  have hsc₁ := hstrong.add_add_le_of_hasFDerivWithinAt hy₁.2.1 hy₂.2.1 hd₁.hasFDerivWithinAt
  have hsc₂ := hstrong.add_add_le_of_hasFDerivWithinAt hy₂.2.1 hy₁.2.1 hd₂.hasFDerivWithinAt
  rw [norm_sub_rev y₂ y₁] at hsc₁
  simp only [InnerProductSpace.toDual_apply_apply] at hsc₁ hsc₂
  have hgrad_mono : μh * ‖y₁ - y₂‖ ^ 2 ≤
      ⟪y₁ - y₂, gradient (fun z ↦ (h z).toReal) y₁ -
        gradient (fun z ↦ (h z).toReal) y₂⟫_ℝ := by
    have hin1 : ⟪gradient (fun z ↦ (h z).toReal) y₁, y₂ - y₁⟫_ℝ =
        -⟪y₁ - y₂, gradient (fun z ↦ (h z).toReal) y₁⟫_ℝ := by
      rw [show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_right, real_inner_comm]
    have hin2 : ⟪gradient (fun z ↦ (h z).toReal) y₂, y₁ - y₂⟫_ℝ =
        ⟪y₁ - y₂, gradient (fun z ↦ (h z).toReal) y₂⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right]
    linarith [hsc₁, hsc₂, hin1, hin2]
  have hdiff_in :
      ⟪y₁ - y₂, (gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y₁) -
        (gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y₂)⟫_ℝ =
      -⟪y₁ - y₂, gradient (fun z ↦ (h z).toReal) y₁ -
        gradient (fun z ↦ (h z).toReal) y₂⟫_ℝ := by
    rw [show (gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y₁) -
      (gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y₂) =
      -(gradient (fun z ↦ (h z).toReal) y₁ - gradient (fun z ↦ (h z).toReal) y₂) by abel,
      inner_neg_right]
  rw [hdiff_in] at hhypo
  have hle : (μh - γ) * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (sub_pos.mpr hμ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y₁ - y₂)]))

/-- **Full-domain existence and uniqueness of the Bregman $h$-resolvent** for a $\mu_h$-strongly
convex Legendre kernel $h$ with $\mathrm{dom}\,h = H$ and a maximal $\gamma$-hypomonotone
operator $M$ ($\mu_h > \gamma$) in finite dimensions. -/
theorem existsUnique_mem_setBregmanResolvent_of_effDom_eq_univ [FiniteDimensional ℝ H]
    {h : H → EReal} {M : H → Set H} {μh γ : ℝ} (hμ : γ < μh)
    (hh : InGamma0 h) (hleg : IsLegendre h) (huniv : {z : H | h z ≠ ⊤} = univ)
    (hstrong : StrongConvexOn univ μh (fun z ↦ (h z).toReal))
    (hMmax : IsMaximalMonotone (opAdd M (ofFun fun z : H ↦ γ • z))) (x : H) :
    ∃! y : H, y ∈ setBregmanResolvent h M x := by
  have hint : interior {z : H | h z ≠ ⊤} = univ := by rw [huniv, interior_univ]
  have hdiff : Differentiable ℝ (fun z ↦ (h z).toReal) := fun z ↦
    differentiableAt_toReal_of_isLegendre hh hleg z (by rw [hint]; exact mem_univ z)
  obtain ⟨y, hy, huniq⟩ :=
    existsUnique_mem_setBregmanResolventReal_of_strongConvexOn hμ hstrong hdiff hMmax x
  refine ⟨y, ?_, fun y' hy' ↦ huniq y' hy'.2.2⟩
  exact ⟨by rw [hint]; exact mem_univ x, by rw [hint]; exact mem_univ y, hy⟩

/-- **Relative-strong-convexity existence and uniqueness of the Bregman $h$-resolvent** in finite
dimensions: when $\psi$ is full-domain supercoercive Legendre, $h$ is full-domain Legendre and
$\mu_h$-strongly convex relative to $\psi$, $M$ is maximally $\gamma$-weakly monotone relative to
$\psi$, and $\mu_h > \gamma$, $R_M^h(x)$ exists uniquely for every $x \in H$. -/
theorem existsUnique_mem_setBregmanResolvent_of_relStrongConvex [FiniteDimensional ℝ H]
    {h ψ : H → EReal} {M : H → Set H} {μh γ : ℝ} (hμ : γ < μh)
    (hh : InGamma0 h) (hleg_h : IsLegendre h) (huniv_h : {z : H | h z ≠ ⊤} = univ)
    (hψ : InGamma0 ψ) (hleg_ψ : IsLegendre ψ) (hsup_ψ : IsSupercoercive ψ)
    (huniv_ψ : {z : H | ψ z ≠ ⊤} = univ)
    (hrel : ∀ x y : H, μh * ⟪gradient (fun z ↦ (ψ z).toReal) x -
        gradient (fun z ↦ (ψ z).toReal) y, x - y⟫_ℝ ≤
      ⟪gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y, x - y⟫_ℝ)
    (hMmax : IsMaximalMonotone (opAdd M (ofFun fun z : H ↦ γ • gradient (fun u ↦ (ψ u).toReal) z)))
    (x : H) :
    ∃! y : H, y ∈ setBregmanResolvent h M x := by
  have hint_h : interior {z : H | h z ≠ ⊤} = univ := by rw [huniv_h, interior_univ]
  have hint_ψ : interior {z : H | ψ z ≠ ⊤} = univ := by rw [huniv_ψ, interior_univ]
  let g_h : H → H := gradient (fun z ↦ (h z).toReal)
  let g_ψ : H → H := gradient (fun z ↦ (ψ z).toReal)
  let F : H → H := fun z ↦ g_h z - γ • g_ψ z
  have hcont_h : Continuous g_h := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (continuousOn_gradient_toReal_of_isLegendre hh hleg_h).continuousAt
      (isOpen_interior.mem_nhds (by rw [hint_h]; exact mem_univ z))
  have hcont_ψ : Continuous g_ψ := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (continuousOn_gradient_toReal_of_isLegendre hψ hleg_ψ).continuousAt
      (isOpen_interior.mem_nhds (by rw [hint_ψ]; exact mem_univ z))
  have hcont_F : Continuous F := hcont_h.sub (continuous_const.smul hcont_ψ)
  obtain ⟨⟨z₀, w₀⟩, hz₀⟩ := hMmax.graph_nonempty
  have hμγ : 0 < μh - γ := sub_pos.mpr hμ
  let K : ℝ := (‖g_h x - w₀ - F z₀‖ + (μh - γ) * ‖g_ψ z₀‖) / (μh - γ) + 1
  obtain ⟨R₀, hR₀⟩ := (VariationalAnalysis.isSupercoercive_iff.mp hsup_ψ) K
  let C : ℝ := ‖z₀‖ * (‖g_h x - w₀ - F z₀‖ + (μh - γ) * ‖g_ψ z₀‖) +
    (μh - γ) * |(ψ z₀).toReal| + 1
  let R₁ : ℝ := max R₀ (C / (μh - γ))
  have hex : ∃ z : H, g_h x - F z ∈ opAdd M (ofFun fun u : H ↦ γ • g_ψ u) z := by
    refine hMmax.exists_sub_mem_of_continuous_coercive hcont_F hz₀ (g_h x) (R := R₁ + ‖z₀‖)
      fun z hgt ↦ ?_
    have hz_norm_gt : R₁ < ‖z‖ := by
      have htri : ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le z z₀
      linarith
    have hz_ge_R₀ : R₀ ≤ ‖z‖ := (le_max_left R₀ _).trans hz_norm_gt.le
    have hz_gt_C : C < (μh - γ) * ‖z‖ := by
      have := (le_max_right R₀ (C / (μh - γ))).trans_lt hz_norm_gt
      exact (div_lt_iff₀' hμγ).mp this
    have hψ_z : K * ‖z‖ ≤ (ψ z).toReal := by
      have h1 := hR₀ z hz_ge_R₀
      have hz_top : ψ z ≠ ⊤ := eq_univ_iff_forall.mp huniv_ψ z
      rw [← EReal.coe_toReal hz_top (hψ.ne_bot z), EReal.coe_le_coe_iff] at h1
      exact h1
    have hsub_z : g_ψ z ∈ subdifferential (innerₗ H) ψ z := by
      rw [subdifferential_eq_singleton_gradient_of_isLegendre hψ hleg_ψ
        (by rw [hint_ψ]; exact mem_univ z)]
      exact mem_singleton _
    have hconv_le : (ψ z).toReal + ⟪z₀ - z, g_ψ z⟫_ℝ ≤ (ψ z₀).toReal := by
      have hz₀_top : ψ z₀ ≠ ⊤ := eq_univ_iff_forall.mp huniv_ψ z₀
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_z (x' := z₀)
        hz₀_top
      simpa only [innerₗ_apply_apply] using h1
    have hψ_diff_lb : (ψ z).toReal - (ψ z₀).toReal - ⟪g_ψ z₀, z - z₀⟫_ℝ ≤
        ⟪z - z₀, g_ψ z - g_ψ z₀⟫_ℝ := by
      have hid1 : ⟪z - z₀, g_ψ z⟫_ℝ = -⟪z₀ - z, g_ψ z⟫_ℝ := by
        rw [show z - z₀ = -(z₀ - z) by abel, inner_neg_left]
      have hid2 : ⟪z - z₀, g_ψ z₀⟫_ℝ = ⟪g_ψ z₀, z - z₀⟫_ℝ := real_inner_comm _ _
      rw [inner_sub_right (z - z₀) (g_ψ z) (g_ψ z₀)]
      linarith
    have hF_lb : (μh - γ) * ⟪z - z₀, g_ψ z - g_ψ z₀⟫_ℝ ≤ ⟪z - z₀, F z - F z₀⟫_ℝ := by
      have h1 : μh * ⟪g_ψ z - g_ψ z₀, z - z₀⟫_ℝ ≤ ⟪g_h z - g_h z₀, z - z₀⟫_ℝ := hrel z z₀
      have hfg : (g_h z - γ • g_ψ z) - (g_h z₀ - γ • g_ψ z₀) =
          (g_h z - g_h z₀) - γ • (g_ψ z - g_ψ z₀) := by rw [smul_sub]; abel
      have hin : ⟪z - z₀, F z - F z₀⟫_ℝ =
          ⟪z - z₀, g_h z - g_h z₀⟫_ℝ - γ * ⟪z - z₀, g_ψ z - g_ψ z₀⟫_ℝ := by
        dsimp only [F]
        rw [hfg, inner_sub_right, real_inner_smul_right]
      have h1' : μh * ⟪z - z₀, g_ψ z - g_ψ z₀⟫_ℝ ≤ ⟪z - z₀, g_h z - g_h z₀⟫_ℝ := by
        rw [show ⟪z - z₀, g_ψ z - g_ψ z₀⟫_ℝ = ⟪g_ψ z - g_ψ z₀, z - z₀⟫_ℝ from
            real_inner_comm _ _,
          show ⟪z - z₀, g_h z - g_h z₀⟫_ℝ = ⟪g_h z - g_h z₀, z - z₀⟫_ℝ from
            real_inner_comm _ _]
        exact h1
      linarith
    have hcs_ψ0 : ⟪g_ψ z₀, z - z₀⟫_ℝ ≤ ‖g_ψ z₀‖ * (‖z‖ + ‖z₀‖) :=
      (real_inner_le_norm (g_ψ z₀) (z - z₀)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le z z₀) (norm_nonneg _))
    have hF_lb2 : (μh - γ) * ((ψ z).toReal - (ψ z₀).toReal) -
        (μh - γ) * ‖g_ψ z₀‖ * (‖z‖ + ‖z₀‖) ≤ ⟪z - z₀, F z - F z₀⟫_ℝ := by
      have hψ_diff_lb2 : (ψ z).toReal - (ψ z₀).toReal - ‖g_ψ z₀‖ * (‖z‖ + ‖z₀‖) ≤
          ⟪z - z₀, g_ψ z - g_ψ z₀⟫_ℝ := by linarith
      have h1 := mul_le_mul_of_nonneg_left hψ_diff_lb2 hμγ.le
      calc (μh - γ) * ((ψ z).toReal - (ψ z₀).toReal) -
            (μh - γ) * ‖g_ψ z₀‖ * (‖z‖ + ‖z₀‖)
          = (μh - γ) * ((ψ z).toReal - (ψ z₀).toReal - ‖g_ψ z₀‖ * (‖z‖ + ‖z₀‖)) := by ring
        _ ≤ (μh - γ) * ⟪z - z₀, g_ψ z - g_ψ z₀⟫_ℝ := h1
        _ ≤ ⟪z - z₀, F z - F z₀⟫_ℝ := hF_lb
    have hyw_ub : ⟪z - z₀, g_h x - w₀ - F z₀⟫_ℝ ≤ (‖z‖ + ‖z₀‖) * ‖g_h x - w₀ - F z₀‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le z z₀) (norm_nonneg _))
    have hid : ⟪z - z₀, g_h x - F z - w₀⟫_ℝ =
        ⟪z - z₀, g_h x - w₀ - F z₀⟫_ℝ - ⟪z - z₀, F z - F z₀⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    have hψ_z₀_abs : (ψ z₀).toReal ≤ |(ψ z₀).toReal| := le_abs_self _
    have hK_mul : (μh - γ) * (K * ‖z‖) =
        (‖g_h x - w₀ - F z₀‖ + (μh - γ) * ‖g_ψ z₀‖) * ‖z‖ + (μh - γ) * ‖z‖ := by
      dsimp only [K]
      field_simp [hμγ.ne']
    have hK_ineq : (‖g_h x - w₀ - F z₀‖ + (μh - γ) * ‖g_ψ z₀‖) * ‖z‖ + (μh - γ) * ‖z‖ ≤
        (μh - γ) * (ψ z).toReal := by
      nlinarith [mul_le_mul_of_nonneg_left hψ_z hμγ.le]
    dsimp only [C] at hz_gt_C
    have hsub_mul : (μh - γ) * ((ψ z).toReal - (ψ z₀).toReal) =
        (μh - γ) * (ψ z).toReal - (μh - γ) * (ψ z₀).toReal := mul_sub _ _ _
    have hneg_abs : -((μh - γ) * |(ψ z₀).toReal|) ≤ -((μh - γ) * (ψ z₀).toReal) := by
      nlinarith [hψ_z₀_abs, hμγ.le]
    have h_expand1 : (‖z‖ + ‖z₀‖) * ‖g_h x - w₀ - F z₀‖ =
        ‖z‖ * ‖g_h x - w₀ - F z₀‖ + ‖z₀‖ * ‖g_h x - w₀ - F z₀‖ := add_mul _ _ _
    have h_expand2 : (μh - γ) * ‖g_ψ z₀‖ * (‖z‖ + ‖z₀‖) =
        (μh - γ) * ‖g_ψ z₀‖ * ‖z‖ + (μh - γ) * ‖g_ψ z₀‖ * ‖z₀‖ := mul_add _ _ _
    have h_expand3 : (‖g_h x - w₀ - F z₀‖ + (μh - γ) * ‖g_ψ z₀‖) * ‖z‖ =
        ‖g_h x - w₀ - F z₀‖ * ‖z‖ + (μh - γ) * ‖g_ψ z₀‖ * ‖z‖ := add_mul _ _ _
    have h_expand4 : ‖z₀‖ * (‖g_h x - w₀ - F z₀‖ + (μh - γ) * ‖g_ψ z₀‖) =
        ‖z₀‖ * ‖g_h x - w₀ - F z₀‖ + ‖z₀‖ * ((μh - γ) * ‖g_ψ z₀‖) := mul_add _ _ _
    linarith
  obtain ⟨y, hy⟩ := hex
  rcases mem_opAdd_iff.mp hy with ⟨u, hu, _, hfx, heq⟩
  rw [mem_ofFun_iff] at hfx; subst hfx
  have hy_mem : y ∈ setBregmanResolvent h M x := by
    refine ⟨by rw [hint_h]; exact mem_univ x, by rw [hint_h]; exact mem_univ y, ?_⟩
    have heq' : g_h x - g_h y = u := by
      have : u + γ • g_ψ y = g_h x - (g_h y - γ • g_ψ y) := heq
      rw [← sub_eq_iff_eq_add.mpr this.symm]
      abel
    rwa [heq']
  refine ⟨y, hy_mem, fun y' hy' ↦ ?_⟩
  by_contra hne
  have hMmono := hMmax.isSetMonotone
  have h1 := hMmono (x := y') (y := y)
    ⟨g_h x - g_h y', hy'.2.2, γ • g_ψ y', rfl, rfl⟩
    ⟨g_h x - g_h y, hy_mem.2.2, γ • g_ψ y, rfl, rfl⟩
  rw [show (g_h x - g_h y' + γ • g_ψ y') - (g_h x - g_h y + γ • g_ψ y) =
    -(g_h y' - g_h y) + γ • (g_ψ y' - g_ψ y) by rw [smul_sub]; abel,
    inner_add_right, inner_neg_right, real_inner_smul_right] at h1
  have h2 : μh * ⟪y' - y, g_ψ y' - g_ψ y⟫_ℝ ≤ ⟪y' - y, g_h y' - g_h y⟫_ℝ := by
    have hrel' : μh * ⟪g_ψ y' - g_ψ y, y' - y⟫_ℝ ≤ ⟪g_h y' - g_h y, y' - y⟫_ℝ := hrel y' y
    rw [show ⟪y' - y, g_ψ y' - g_ψ y⟫_ℝ = ⟪g_ψ y' - g_ψ y, y' - y⟫_ℝ from
        real_inner_comm _ _,
      show ⟪y' - y, g_h y' - g_h y⟫_ℝ = ⟪g_h y' - g_h y, y' - y⟫_ℝ from
        real_inner_comm _ _]
    exact hrel'
  have hstrict : 0 < ⟪y' - y, g_ψ y' - g_ψ y⟫_ℝ := by
    have hsm := hψ.isSetStrictlyMonotone_subdifferential_of_isEssentiallyStrictlyConvex
      hleg_ψ.isEssentiallyStrictlyConvex
    have hm1 : g_ψ y' ∈ subdifferential (innerₗ H) ψ y' := by
      rw [subdifferential_eq_singleton_gradient_of_isLegendre hψ hleg_ψ
        (by rw [hint_ψ]; exact mem_univ y')]
      exact mem_singleton _
    have hm2 : g_ψ y ∈ subdifferential (innerₗ H) ψ y := by
      rw [subdifferential_eq_singleton_gradient_of_isLegendre hψ hleg_ψ
        (by rw [hint_ψ]; exact mem_univ y)]
      exact mem_singleton _
    exact hsm hm1 hm2 hne
  have h3 := mul_pos hμγ hstrict
  linarith

/-- When $R_M^h(x)$ exists uniquely, `bregmanResolvent h M x ∈ setBregmanResolvent h M x`. -/
theorem mem_setBregmanResolvent_bregmanResolvent [CompleteSpace H]
    {h : H → EReal} {M : H → Set H} {x : H}
    (hex : ∃ y : H, y ∈ setBregmanResolvent h M x) :
    bregmanResolvent h M x ∈ setBregmanResolvent h M x :=
  bregmanResolvent_spec_of_exists hex

/-- Characterization `y = bregmanResolvent h M x ↔ y ∈ setBregmanResolvent h M x` when
$R_M^h(x)$ exists uniquely. -/
theorem eq_bregmanResolvent_iff [CompleteSpace H]
    {h : H → EReal} {M : H → Set H} {x y : H}
    (hex : ∃! z : H, z ∈ setBregmanResolvent h M x) :
    y = bregmanResolvent h M x ↔ y ∈ setBregmanResolvent h M x := by
  obtain ⟨z, hz, huniq⟩ := hex
  have hex' : ∃ w : H, w ∈ setBregmanResolvent h M x := ⟨z, hz⟩
  refine ⟨fun heq ↦ heq ▸ bregmanResolvent_spec_of_exists hex', fun hy ↦ ?_⟩
  exact (huniq y hy).trans (huniq _ (bregmanResolvent_spec_of_exists hex')).symm

end BregmanResolvent

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- **Domain-disjointness witness for the Bregman resolvent**: on $\mathbb{R}$, let
$h(x) = -\log x + \frac{1}{2} x^2$ on $(0, \infty)$ ($+\infty$ on $(-\infty, 0]$), and let
$M = N_{\{-1\}}$ be the convex normal cone at $\{-1\}$. Then $M$ is maximally monotone
($\gamma = 0$), $h$ is a $1$-strongly convex Legendre function ($\mu_h = 1 > \gamma$), yet
$\mathrm{int}(\mathrm{dom}\,h) \cap \mathrm{dom}\,M = \varnothing$ and $R_M^h(x) = \varnothing$
for every $x \in \mathrm{int}(\mathrm{dom}\,h)$. -/
theorem exists_isMaximalMonotone_isLegendre_empty_bregmanResolvent :
    ∃ (h : ℝ → EReal) (M : ℝ → Set ℝ),
      InGamma0 h ∧ IsLegendre h ∧
      StrongConvexOn (interior {z : ℝ | h z ≠ ⊤}) 1 (fun z ↦ (h z).toReal) ∧
      IsMaximalMonotone M ∧
      (∀ x ∈ interior {z : ℝ | h z ≠ ⊤}, setBregmanResolvent h M x = ∅) := by
  let h : ℝ → EReal := fun x ↦ if 0 < x then ((-Real.log x + x ^ 2 / 2 : ℝ) : EReal) else ⊤
  let M : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone ({(-1 : ℝ)} : Set ℝ)
  have hM_max : IsMaximalMonotone M :=
    isMaximalMonotone_convexNormalCone (singleton_nonempty _) isClosed_singleton
      (convex_singleton _)
  have heff : {z : ℝ | h z ≠ ⊤} = Set.Ioi 0 := by
    ext z; change h z ≠ ⊤ ↔ z ∈ Set.Ioi 0
    dsimp only [h]; split_ifs with hz
    · simp [hz]
    · simp [hz]
  have hint : interior {z : ℝ | h z ≠ ⊤} = Set.Ioi 0 := by rw [heff, interior_Ioi]
  have htoReal : ∀ z ∈ Set.Ioi (0 : ℝ), (h z).toReal = -Real.log z + z ^ 2 / 2 := fun z hz ↦ by
    have hz_pos : 0 < z := hz
    dsimp only [h]; rw [ite_eq_left_iff.2 (fun hnot ↦ absurd hz_pos hnot), EReal.toReal_coe]
  have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t ↦ (h t).toReal) (-z⁻¹ + z) z :=
    fun z hz ↦ by
      have hev : (fun t ↦ (h t).toReal) =ᶠ[𝓝 z] fun t ↦ -Real.log t + t ^ 2 / 2 :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hz) fun t ht ↦ htoReal t ht
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have h1 := (Real.hasDerivAt_log hz.ne').neg
      have h2 := ((hasDerivAt_pow 2 z).div_const 2)
      convert h1.add h2 using 1; ring
  have hstrong : StrongConvexOn (interior {z : ℝ | h z ≠ ⊤}) 1 (fun z ↦ (h z).toReal) := by
    rw [hint]
    refine (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt (convex_Ioi (0 : ℝ))
      (fun z hz ↦ (hderiv z hz).hasFDerivAt.hasFDerivWithinAt)).mpr fun u hu v hv ↦ ?_
    have hu_pos : 0 < u := hu
    have hv_pos : 0 < v := hv
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs, one_mul]
    have hid : ((-u⁻¹ + u) - (-v⁻¹ + v)) * (u - v) =
        (u - v) ^ 2 + (u - v) ^ 2 / (u * v) := by
      field_simp [hu_pos.ne', hv_pos.ne']; ring
    have hnn : 0 ≤ (u - v) ^ 2 / (u * v) := div_nonneg (sq_nonneg _) (mul_pos hu_pos hv_pos).le
    calc (u - v) ^ 2 ≤ (u - v) ^ 2 + (u - v) ^ 2 / (u * v) := le_add_of_nonneg_right hnn
      _ = ((-u⁻¹ + u) - (-v⁻¹ + v)) * (u - v) := hid.symm
      _ = (u - v) * (-u⁻¹ + u) - (u - v) * (-v⁻¹ + v) := by ring
  have hh_gamma : InGamma0 h := by
    refine ⟨⟨fun x ↦ by dsimp only [h]; split_ifs <;> simp, 1, by simp [h]⟩, ?_, ?_⟩
    · rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro a
      induction a with
      | top => simp
      | bot =>
        have hbot_eq : h ⁻¹' Iic ⊥ = ∅ := by
          ext x; change h x ≤ ⊥ ↔ x ∈ (∅ : Set ℝ)
          dsimp only [h]; split_ifs <;> simp
        rw [hbot_eq]; exact isClosed_empty
      | coe r =>
        have heq_set : h ⁻¹' Iic (r : EReal) =
            {x : ℝ | 0 < x ∧ -Real.log x + x ^ 2 / 2 ≤ r} := by
          ext x
          change h x ≤ (r : EReal) ↔ 0 < x ∧ -Real.log x + x ^ 2 / 2 ≤ r
          dsimp only [h]
          by_cases hx : 0 < x
          · rw [ite_eq_left_iff.2 (fun hnot ↦ absurd hx hnot), EReal.coe_le_coe_iff]
            exact ⟨fun hle ↦ ⟨hx, hle⟩, fun hle ↦ hle.2⟩
          · simp [hx]
        rw [heq_set]
        refine IsSeqClosed.isClosed fun u x hu hx_lim ↦ ?_
        have hu_pos : ∀ n, 0 < u n := fun n ↦ (hu n).1
        have hx_nn : 0 ≤ x := ge_of_tendsto hx_lim (Eventually.of_forall fun n ↦ (hu_pos n).le)
        rcases eq_or_lt_of_le hx_nn with rfl | hx_pos
        · exfalso
          have hlog_lim : Tendsto (fun n ↦ -Real.log (u n) + (u n) ^ 2 / 2) atTop atTop := by
            have h1 : Tendsto (fun n ↦ -Real.log (u n)) atTop atTop :=
              Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
                (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hu_pos⟩))
            exact h1.atTop_add_nonneg (fun n ↦ by positivity)
          obtain ⟨N, hN⟩ := (tendsto_atTop.mp hlog_lim (r + 1)).exists
          linarith [(hu N).2]
        · have hcont : ContinuousAt (fun t : ℝ ↦ -Real.log t + t ^ 2 / 2) x :=
            (Real.continuousAt_log hx_pos.ne').neg.add ((continuousAt_id.pow 2).div_const 2)
          exact ⟨hx_pos, le_of_tendsto (hcont.tendsto.comp hx_lim)
            (Eventually.of_forall fun n ↦ (hu n).2)⟩
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
      dsimp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h] at h₁ h₂ ⊢
      split_ifs at h₁ with hx₁; swap
      · exact absurd (top_le_iff.mp h₁) (EReal.coe_ne_top _)
      split_ifs at h₂ with hx₂; swap
      · exact absurd (top_le_iff.mp h₂) (EReal.coe_ne_top _)
      have hx : 0 < a * x₁ + b * x₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hx₂
        · nlinarith
      have h1' : -Real.log x₁ + x₁ ^ 2 / 2 ≤ y₁ := EReal.coe_le_coe_iff.mp h₁
      have h2' : -Real.log x₂ + x₂ ^ 2 / 2 ≤ y₂ := EReal.coe_le_coe_iff.mp h₂
      rw [ite_eq_left_iff.2 (fun hnot ↦ absurd hx hnot), EReal.coe_le_coe_iff]
      have hconv_g : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t + t ^ 2 / 2) := by
        have hstrong' := hstrong; rw [hint] at hstrong'
        exact (hstrong'.convexOn (fun _ ↦ by positivity)).congr (fun z hz ↦ htoReal z hz)
      have hconv_ineq := hconv_g.2 hx₁ hx₂ ha hb hab
      simp only [smul_eq_mul] at hconv_ineq
      linarith [mul_le_mul_of_nonneg_left h1' ha, mul_le_mul_of_nonneg_left h2' hb]
  have hsub_eq : ∀ z : ℝ, subdifferential (innerₗ ℝ) h z =
      if hz : 0 < z then {-z⁻¹ + z} else ∅ := fun z ↦ by
    by_cases hz : 0 < z
    · rw [dite_eq_left_iff.2 (fun hnot ↦ absurd hz hnot)]
      ext v
      rw [mem_singleton_iff]
      constructor
      · intro hv
        have hle : ∀ t : ℝ, 0 < t →
            (h z).toReal + (t - z) * v ≤ (h t).toReal := fun t ht ↦ by
          have htop : h t ≠ ⊤ := by
            dsimp only [h]
            rw [ite_eq_left_iff.2 (fun hnot ↦ absurd ht hnot)]
            exact EReal.coe_ne_top _
          have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hv htop
          rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm] at h2
          exact h2
        have hslope_lim : Tendsto (slope (fun t ↦ (h t).toReal) z) (𝓝[≠] z) (𝓝 (-z⁻¹ + z)) :=
          hasDerivAt_iff_tendsto_slope.mp (hderiv z hz)
        have hpos_nhds : ∀ᶠ t : ℝ in 𝓝[>] z, 0 < t :=
          mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (show z ∈ Set.Ioi (0 : ℝ) from hz))
        have hpos_nhds_lt : ∀ᶠ t : ℝ in 𝓝[<] z, 0 < t :=
          mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (show z ∈ Set.Ioi (0 : ℝ) from hz))
        have hpos_dir : v ≤ -z⁻¹ + z := by
          have hlim : Tendsto (slope (fun t ↦ (h t).toReal) z) (𝓝[>] z) (𝓝 (-z⁻¹ + z)) :=
            hslope_lim.mono_left (nhdsGT_le_nhdsNE z)
          have hbound : ∀ᶠ t in 𝓝[>] z, v ≤ slope (fun t ↦ (h t).toReal) z t := by
            filter_upwards [self_mem_nhdsWithin, hpos_nhds] with t hgt ht_pos
            have hlt : 0 < t - z := sub_pos.mpr hgt
            rw [slope_def_field]
            exact (le_div_iff₀ hlt).mpr (by linarith [hle t ht_pos])
          exact ge_of_tendsto hlim hbound
        have hneg_dir : -z⁻¹ + z ≤ v := by
          have hlim : Tendsto (slope (fun t ↦ (h t).toReal) z) (𝓝[<] z) (𝓝 (-z⁻¹ + z)) :=
            hslope_lim.mono_left (nhdsLT_le_nhdsNE z)
          have hbound : ∀ᶠ t in 𝓝[<] z, slope (fun t ↦ (h t).toReal) z t ≤ v := by
            filter_upwards [self_mem_nhdsWithin, hpos_nhds_lt] with t hlt ht_pos
            have hneg : t - z < 0 := sub_neg.mpr hlt
            rw [slope_def_field]
            exact (div_le_iff_of_neg hneg).mpr (by linarith [hle t ht_pos])
          exact le_of_tendsto hlim hbound
        linarith
      · rintro rfl
        have hz_top : h z ≠ ⊤ := by
          change z ∈ {w : ℝ | h w ≠ ⊤}
          rw [heff]; exact hz
        refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ)
          (fun w ↦ hh_gamma.ne_bot w) hz_top).mpr fun t ht ↦ ?_
        have ht' : t ∈ {w : ℝ | h w ≠ ⊤} := ht
        rw [heff] at ht'
        rw [htoReal z hz, htoReal t ht', innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
          mul_comm]
        have hstrong' := hstrong; rw [hint] at hstrong'
        have hsc := hstrong'.add_add_le_of_hasFDerivWithinAt hz ht'
          (hderiv z hz).hasFDerivAt.hasFDerivWithinAt
        change (h z).toReal + (ContinuousLinearMap.toSpanSingleton ℝ (-z⁻¹ + z)) (t - z) +
          1 / 2 * ‖t - z‖ ^ 2 ≤ (h t).toReal at hsc
        rw [htoReal z hz, htoReal t ht'] at hsc
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          Real.norm_eq_abs, sq_abs] at hsc
        nlinarith [sq_nonneg (t - z)]
    · rw [dite_eq_right_iff.2 (fun hpos ↦ absurd hpos hz)]
      ext v
      simp only [mem_empty_iff_false, iff_false]
      intro hv
      have htop : h z ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hv
      have htop' : z ∈ {w : ℝ | h w ≠ ⊤} := htop
      rw [heff] at htop'
      exact hz htop'
  have hes : IsEssentiallySmooth h := by
    refine ⟨by rw [hint]; exact ⟨1, zero_lt_one⟩, fun x ↦ ?_⟩
    rw [hsub_eq x]
    split_ifs
    · exact Set.subsingleton_singleton
    · exact Set.subsingleton_empty
  have hstrict_mono : IsSetStrictlyMonotone (subdifferential (innerₗ ℝ) h) := by
    intro x y u v hu hv hne
    rw [hsub_eq x] at hu
    rw [hsub_eq y] at hv
    split_ifs at hu with hx; swap; · exact absurd hu (notMem_empty u)
    split_ifs at hv with hy; swap; · exact absurd hv (notMem_empty v)
    rw [mem_singleton_iff] at hu hv; subst hu; subst hv
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hid : (x - y) * ((-x⁻¹ + x) - (-y⁻¹ + y)) =
        (x - y) ^ 2 + (x - y) ^ 2 / (x * y) := by
      field_simp [hx_pos.ne', hy_pos.ne']; ring
    rw [hid]
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hnn : 0 ≤ (x - y) ^ 2 / (x * y) := div_nonneg hsq.le (mul_pos hx_pos hy_pos).le
    linarith
  have hesc : IsEssentiallyStrictlyConvex h :=
    hh_gamma.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.mpr hstrict_mono
  refine ⟨h, M, hh_gamma, ⟨hes, hesc⟩, hstrong, hM_max, fun x _ ↦ ?_⟩
  ext y
  simp only [mem_setBregmanResolvent_iff, hint, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
  intro _ hy_pos hmem
  have hmem' : y ∈ ({(-1 : ℝ)} : Set ℝ) :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp hmem).1
  rw [mem_singleton_iff] at hmem'
  linarith

/-- **Non-supercoercive full-domain Legendre witness**: on $\mathbb{R}$,
$\psi(x) = \sqrt{1 + x^2}$ is full-domain Legendre, yet $\mathrm{ran}(\nabla \psi) = (-1, 1)$
fails to be surjective; for the maximally monotone constant operator $M(x) = \{2\}$,
$R_M^\psi(0) = \varnothing$. -/
theorem exists_isLegendre_univ_not_surjective_gradient :
    ∃ (ψ : ℝ → EReal) (M : ℝ → Set ℝ),
      InGamma0 ψ ∧ IsLegendre ψ ∧ {z : ℝ | ψ z ≠ ⊤} = univ ∧
      IsMaximalMonotone M ∧
      setBregmanResolvent ψ M 0 = ∅ := by
  let ψf : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2)
  let ψ : ℝ → EReal := fun x ↦ (ψf x : EReal)
  let M : ℝ → Set ℝ := ofFun (fun _ : ℝ ↦ (2 : ℝ))
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt ψf (x / Real.sqrt (1 + x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + 2 * x) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact (hasDerivAt_const x (1 : ℝ)).add hp
    have h2 := h1.sqrt (hpos x).ne'
    convert h2 using 1
    ring
  have hdiff : Differentiable ℝ ψf := fun x ↦ (hderiv x).differentiableAt
  have hgrad : ∀ x : ℝ, gradient ψf x = x / Real.sqrt (1 + x ^ 2) := fun x ↦ by
    simpa [gradient_eq_deriv] using (hderiv x).deriv
  have hstrict_mono_g : StrictMono (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2)) := by
    intro a b hab
    have hsqa : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (hpos a)
    have hsqb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (hpos b)
    rw [div_lt_div_iff₀ hsqa hsqb]
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · have h1 : b ^ 2 * (1 + a ^ 2) < a ^ 2 * (1 + b ^ 2) := by nlinarith
      have hsq1 : (b * Real.sqrt (1 + a ^ 2)) ^ 2 < (a * Real.sqrt (1 + b ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hpos a).le, Real.sq_sqrt (hpos b).le]; exact h1
      nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hsqb.le,
        mul_nonpos_of_nonpos_of_nonneg hb hsqa.le]
    · have h1 : a * Real.sqrt (1 + b ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hsqb.le
      have h2 : 0 < b * Real.sqrt (1 + a ^ 2) := mul_pos hb hsqa
      linarith
    · linarith
    · have h1 : a ^ 2 * (1 + b ^ 2) < b ^ 2 * (1 + a ^ 2) := by nlinarith
      have hsq1 : (a * Real.sqrt (1 + b ^ 2)) ^ 2 < (b * Real.sqrt (1 + a ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hpos b).le, Real.sq_sqrt (hpos a).le]; exact h1
      nlinarith [mul_nonneg ha.le hsqb.le, mul_nonneg hb.le hsqa.le]
  have hderiv_eq : deriv ψf = fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2) :=
    funext fun x ↦ (hderiv x).deriv
  have hconv : ConvexOn ℝ univ ψf :=
    Monotone.convexOn_univ_of_deriv hdiff fun a b hab ↦ by
      rw [hderiv_eq]; exact hstrict_mono_g.monotone hab
  have hψ_gamma : InGamma0 ψ := inGamma0_coe_of_convexOn_continuous hconv hdiff.continuous
  have hsub_eq : ∀ x : ℝ, subdifferential (innerₗ ℝ) ψ x = {gradient ψf x} := fun x ↦ by
    ext v
    rw [mem_singleton_iff]
    constructor
    · intro hv
      have hle : ∀ z : ℝ, ψf x + (z - x) * v ≤ ψf z := fun z ↦ by
        have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hv
          (EReal.coe_ne_top (ψf z))
        rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm] at h2
        simpa only [ψ, EReal.toReal_coe] using h2
      have hslope_lim : Tendsto (slope ψf x) (𝓝[≠] x) (𝓝 (gradient ψf x)) := by
        rw [hgrad x]
        exact hasDerivAt_iff_tendsto_slope.mp (hderiv x)
      have hpos_dir : v ≤ gradient ψf x := by
        have hlim : Tendsto (slope ψf x) (𝓝[>] x) (𝓝 (gradient ψf x)) :=
          hslope_lim.mono_left (nhdsGT_le_nhdsNE x)
        have hbound : ∀ᶠ z in 𝓝[>] x, v ≤ slope ψf x z := by
          filter_upwards [self_mem_nhdsWithin] with z hgt
          rw [slope_def_field]
          exact (le_div_iff₀ (sub_pos.mpr hgt)).mpr (by linarith [hle z])
        exact ge_of_tendsto hlim hbound
      have hneg_dir : gradient ψf x ≤ v := by
        have hlim : Tendsto (slope ψf x) (𝓝[<] x) (𝓝 (gradient ψf x)) :=
          hslope_lim.mono_left (nhdsLT_le_nhdsNE x)
        have hbound : ∀ᶠ z in 𝓝[<] x, slope ψf x z ≤ v := by
          filter_upwards [self_mem_nhdsWithin] with z hlt
          rw [slope_def_field]
          exact (div_le_iff_of_neg (sub_neg.mpr hlt)).mpr (by linarith [hle z])
        exact le_of_tendsto hlim hbound
      linarith
    · rintro rfl
      refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ)
        (fun z ↦ hψ_gamma.ne_bot z) (EReal.coe_ne_top _)).mpr fun z _ ↦ ?_
      rw [innerₗ_apply_apply]
      dsimp only [ψ]
      rw [EReal.toReal_coe, EReal.toReal_coe, real_inner_comm]
      exact hconv.add_inner_le_of_hasFDerivAt (hdiff x).hasGradientAt.hasFDerivAt z
  have hes : IsEssentiallySmooth ψ :=
    ⟨by rw [eq_univ_of_forall (s := {x : ℝ | ψ x ≠ ⊤}) fun _ ↦ EReal.coe_ne_top _,
      interior_univ]; exact ⟨0, mem_univ 0⟩,
     fun x ↦ by rw [hsub_eq x]; exact Set.subsingleton_singleton⟩
  have hstrict_mono_sub : IsSetStrictlyMonotone (subdifferential (innerₗ ℝ) ψ) := by
    intro x y u v hu hv hne
    rw [hsub_eq x, mem_singleton_iff] at hu
    rw [hsub_eq y, mem_singleton_iff] at hv
    subst hu; subst hv
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hgrad x, hgrad y]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hstrict_mono_g hlt))
    · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (hstrict_mono_g hgt))
  have hesc : IsEssentiallyStrictlyConvex ψ :=
    hψ_gamma.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.mpr
      hstrict_mono_sub
  have hM_max : IsMaximalMonotone M :=
    isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  refine ⟨ψ, M, hψ_gamma, ⟨hes, hesc⟩, eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _, hM_max, ?_⟩
  ext y
  simp only [mem_setBregmanResolvent_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ heq
  dsimp only [M] at heq
  rw [mem_ofFun_iff] at heq
  have hpsi_toReal : (fun z ↦ (ψ z).toReal) = ψf := funext fun z ↦ rfl
  rw [hpsi_toReal, hgrad 0, hgrad y, zero_div, zero_sub] at heq
  have hlt1 : y / Real.sqrt (1 + y ^ 2) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (hpos y))]
    have hlt_sq : y ^ 2 < 1 + y ^ 2 := by linarith
    have h1 : y ≤ |y| := le_abs_self y
    have h2 : |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
    have h3 : Real.sqrt (y ^ 2) < Real.sqrt (1 + y ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg y) hlt_sq
    linarith
  have hgt_neg1 : -1 < y / Real.sqrt (1 + y ^ 2) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (hpos y))]
    have hlt_sq : y ^ 2 < 1 + y ^ 2 := by linarith
    have h1 : -|y| ≤ y := neg_abs_le y
    have h2 : |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
    have h3 : Real.sqrt (y ^ 2) < Real.sqrt (1 + y ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg y) hlt_sq
    linarith
  linarith

end Witnesses

end MonotoneOperator
