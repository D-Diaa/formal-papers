/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.SchwartzBruhat
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Global Adelic Theta Series on the Idele Group and Idele Class Group

This module constructs the global adelic theta series attached to a global Schwartz–Bruhat function
$f \in \mathcal{S}(\mathbb{A}_K)$ of a number field $K$:
$$
\theta_f(g) = \sum_{\xi \in K^\times} f(\xi g), \qquad
\widetilde{\theta}_f(g) = \sum_{\xi \in K} f(\xi g) = f(0) + \theta_f(g)
$$
for $g \in \mathbb{I}_K$, and establishes its uniform absolute convergence on compact subsets of
$\mathbb{I}_K$, $K^\times$-invariance, descent to the idele class group
$C_K = \mathbb{I}_K / K^\times$, and continuity on both $\mathbb{I}_K$ and $C_K$.

1. **Uniform lattice confinement and archimedean inverse bounds**: For any compact subset
   $E \subseteq \mathbb{I}_K$ and any $f \in \mathcal{S}(\mathbb{A}_K)$, the finite-adele support
   of $f$ forces every $\xi \in K$ with $f(\xi g) \ne 0$ ($g \in E$) into a single invertible
   fractional ideal $J$ (`exists_idealLattice_of_isCompact_idele`). Simultaneously, compactness of
   $E$ gives a uniform constant $M \ge 0$ with $\|y\| \le M \|y \cdot g_\infty\|$ for all $g \in E$
   and $y \in \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$ (`exists_arch_inv_norm_le_of_isCompact`).
   Combining these with the rapid archimedean decay of $f$ and the lattice power-sum convergence
   $\sum_{0 \ne \xi \in J} \|\xi_\infty\|^{-N} < \infty$ for $N > [K : \mathbb{Q}]$
   (`summable_norm_pow_inv_idealLattice`) yields a single summable majorant $u : K^\times \to
   \mathbb{R}$ dominating $g \mapsto \|f(\xi g)\|$ uniformly on $E$.
2. **Global adelic theta series**: We define `adelicTheta` and `adelicThetaFull`, deduce absolute
   and unconditional summability at every idele, and establish the splitting
   `adelicThetaFull f g = f 0 + adelicTheta f g`.
3. **Algebraic properties, descent to $C_K$, continuity, and compact lifting**: The theta series
   is $\mathbb{C}$-linear in $f$, intertwines right idele pullback `SchwartzBruhat.idelePullbackCLM`
   with multiplication in $\mathbb{I}_K$, and is $K^\times$-invariant, so it descends to
   `adelicThetaClass f : IdeleClassGroup (𝓞 K) K → ℂ`. Local compactness of $\mathbb{I}_K$ and
   the uniform compact majorant imply continuity of `adelicTheta f` via the Weierstrass $M$-test,
   and hence continuity of `adelicThetaClass f` on the quotient topology of $C_K$. We also record
   that every compact subset of $C_K$ lifts to a compact subset of $\mathbb{I}_K$.

## Main declarations

* `NumberField.AdelicTheta.exists_idealLattice_of_isCompact_idele`,
  `NumberField.AdelicTheta.exists_arch_inv_norm_le_of_isCompact`,
  `NumberField.AdelicTheta.summable_norm_pow_inv_idealLattice`,
  `NumberField.AdelicTheta.finite_inter_compact_idealLattice`
* `NumberField.AdelicTheta.adelicTheta`, `NumberField.AdelicTheta.adelicTheta_def`,
  `NumberField.AdelicTheta.adelicThetaFull`, `NumberField.AdelicTheta.adelicThetaFull_def`,
  `NumberField.AdelicTheta.exists_summable_majorant_on_compact`,
  `NumberField.AdelicTheta.summable_norm_adelicTheta`,
  `NumberField.AdelicTheta.summable_adelicTheta`,
  `NumberField.AdelicTheta.summable_norm_adelicThetaFull`,
  `NumberField.AdelicTheta.summable_adelicThetaFull`,
  `NumberField.AdelicTheta.adelicThetaFull_eq_zero_add_adelicTheta`
* `NumberField.AdelicTheta.adelicTheta_zero`, `NumberField.AdelicTheta.adelicTheta_add`,
  `NumberField.AdelicTheta.adelicTheta_sub`, `NumberField.AdelicTheta.adelicTheta_smul`,
  `NumberField.AdelicTheta.adelicTheta_idelePullbackCLM`,
  `NumberField.AdelicTheta.adelicTheta_mul_unitEmbedding`,
  `NumberField.AdelicTheta.adelicTheta_unitEmbedding_mul`
* `NumberField.AdelicTheta.adelicThetaClass`, `NumberField.AdelicTheta.adelicThetaClass_mk`,
  `NumberField.AdelicTheta.adelicThetaClass_zero`, `NumberField.AdelicTheta.adelicThetaClass_add`,
  `NumberField.AdelicTheta.adelicThetaClass_sub`, `NumberField.AdelicTheta.adelicThetaClass_smul`,
  `NumberField.AdelicTheta.continuous_adelicTheta`,
  `NumberField.AdelicTheta.continuous_adelicThetaClass`,
  `NumberField.AdelicTheta.exists_isCompact_lift_of_isCompact_ideleClassGroup`
-/

public section

noncomputable section

open Filter IsDedekindDomain NumberField NumberField.mixedEmbedding Set
  TauCeti.GlobalNumberFields Topology
open scoped nonZeroDivisors SchwartzMap

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Uniform lattice confinement, archimedean inverse bounds, and lattice power sums -/

section CompactEstimates

/-- Submultiplicativity of the sup norm on `mixedSpace K = ℝ^{r₁} × ℂ^{r₂}`. -/
private lemma norm_mul_le_mixedSpace (x y : mixedSpace K) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  have hnonneg : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hnonneg]
    intro w
    change ‖x.1 w * y.1 w‖ ≤ ‖x‖ * ‖y‖
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm x.1 w).trans (norm_fst_le x))
      ((norm_le_pi_norm y.1 w).trans (norm_fst_le y)) (norm_nonneg _) (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg hnonneg]
    intro w
    change ‖x.2 w * y.2 w‖ ≤ ‖x‖ * ‖y‖
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm x.2 w).trans (norm_snd_le x))
      ((norm_le_pi_norm y.2 w).trans (norm_snd_le y)) (norm_nonneg _) (norm_nonneg _)

/-- Rapid archimedean decay of a global Schwartz–Bruhat function uniformly in the finite
variable. -/
private lemma exists_arch_norm_pow_mul_norm_le (f : SchwartzBruhat K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : AdeleRing (𝓞 K) K,
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace K x.1‖ ^ N * ‖f x‖ ≤ C := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    obtain ⟨B, hB0, hB⟩ := φ.exists_norm_le
    let A : ℝ := SchwartzMap.seminorm ℝ N 0 fInf
    have hA0 : 0 ≤ A := apply_nonneg _ _
    refine ⟨A * B, mul_nonneg hA0 hB0, fun x ↦ ?_⟩
    rw [SchwartzBruhat.pureTensor_apply, norm_mul, ← mul_assoc]
    exact mul_le_mul
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ fInf N
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1))
      (hB x.2) (norm_nonneg _) hA0
  | hzero =>
    exact ⟨0, le_rfl, fun x ↦ by simp⟩
  | hadd f₁ f₂ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih₁
    obtain ⟨C₂, hC₂0, hC₂⟩ := ih₂
    refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun x ↦ ?_⟩
    have htri : ‖(f₁ + f₂) x‖ ≤ ‖f₁ x‖ + ‖f₂ x‖ := by
      rw [SchwartzBruhat.add_apply]
      exact norm_add_le (f₁ x) (f₂ x)
    calc ‖InfiniteAdeleRing.ringEquiv_mixedSpace K x.1‖ ^ N * ‖(f₁ + f₂) x‖
        ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace K x.1‖ ^ N * (‖f₁ x‖ + ‖f₂ x‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ‖InfiniteAdeleRing.ringEquiv_mixedSpace K x.1‖ ^ N * ‖f₁ x‖ +
            ‖InfiniteAdeleRing.ringEquiv_mixedSpace K x.1‖ ^ N * ‖f₂ x‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ x) (hC₂ x)
  | hsmul c f₁ ih₁ =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih₁
    refine ⟨‖c‖ * C₁, mul_nonneg (norm_nonneg c) hC₁0, fun x ↦ ?_⟩
    rw [SchwartzBruhat.smul_apply, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC₁ x) (norm_nonneg c)

/-- For any global Schwartz–Bruhat function `f` and compact subset `E ⊆ IdeleGroup (𝓞 K) K`,
there is an invertible fractional ideal `J` containing every `ξ : K` for which `f (ξ * g) ≠ 0`
at some `g ∈ E`. -/
theorem exists_idealLattice_of_isCompact_idele (f : SchwartzBruhat K)
    {E : Set (IdeleGroup (𝓞 K) K)} (hE : IsCompact E) :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ g ∈ E, ∀ ξ : K,
        f (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)) ≠ 0 →
          ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := by
  obtain ⟨M, hM, hM0⟩ := f.exists_isCompact_finiteSupport
  let invSnd : IdeleGroup (𝓞 K) K → FiniteAdeleRing (𝓞 K) K :=
    fun g ↦ ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2
  have hinvSnd_cont : Continuous invSnd :=
    continuous_snd.comp (Units.continuous_val.comp continuous_inv)
  let N : Set (FiniteAdeleRing (𝓞 K) K) := invSnd '' E
  have hN : IsCompact N := hE.image hinvSnd_cont
  let MN : Set (FiniteAdeleRing (𝓞 K) K) :=
    (fun p : FiniteAdeleRing (𝓞 K) K × FiniteAdeleRing (𝓞 K) K ↦ p.1 * p.2) '' (M ×ˢ N)
  have hMN : IsCompact MN := (hM.prod hN).image continuous_mul
  obtain ⟨J, hJ⟩ := exists_fractionalIdeal_of_isCompact_finiteAdele (K := K) hMN
  refine ⟨J, fun g hg ξ hne ↦ hJ ξ ?_⟩
  have hmemM : (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2 ∈ M := by
    by_contra hnot
    exact hne (hM0 _ hnot)
  have hmemN : invSnd g ∈ N := ⟨g, hg, rfl⟩
  refine ⟨((algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)).2, invSnd g),
    ⟨hmemM, hmemN⟩, ?_⟩
  have hcancel : (g : AdeleRing (𝓞 K) K).2 * invSnd g = 1 := by
    change (g : AdeleRing (𝓞 K) K).2 *
      ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 = 1
    rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, ← Units.val_mul,
      ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  change (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K).2) * invSnd g =
    algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ
  rw [mul_assoc, hcancel, mul_one]

/-- On any compact subset `E ⊆ IdeleGroup (𝓞 K) K`, there is a uniform constant `M ≥ 0` such that
`‖y‖ ≤ M * ‖y * gInf‖` for all `g ∈ E` and `y : mixedSpace K`, where `gInf` is the archimedean
image of `g` in `mixedSpace K`. -/
theorem exists_arch_inv_norm_le_of_isCompact {E : Set (IdeleGroup (𝓞 K) K)} (hE : IsCompact E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ E, ∀ y : mixedSpace K,
      ‖y‖ ≤ M * ‖y * InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1‖ := by
  let invNorm : IdeleGroup (𝓞 K) K → ℝ := fun g ↦
    ‖InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1‖
  have hcont : Continuous invNorm :=
    continuous_norm.comp
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
        (continuous_fst.comp (Units.continuous_val.comp continuous_inv)))
  by_cases hne : E.Nonempty
  · obtain ⟨g₀, _, hg₀⟩ := hE.exists_isMaxOn hne hcont.continuousOn
    refine ⟨invNorm g₀, norm_nonneg _, fun g hg y ↦ ?_⟩
    let a : mixedSpace K :=
      InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1
    let aInv : mixedSpace K :=
      InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1
    have ha_mul : a * aInv = 1 := by
      rw [← map_mul, ← AdeleRing.fst_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Prod.fst_one, map_one]
    calc ‖y‖ = ‖(y * a) * aInv‖ := by rw [mul_assoc, ha_mul, mul_one]
      _ ≤ ‖y * a‖ * ‖aInv‖ := norm_mul_le_mixedSpace (y * a) aInv
      _ = invNorm g * ‖y * a‖ := mul_comm _ _
      _ ≤ invNorm g₀ * ‖y * a‖ := mul_le_mul_of_nonneg_right (hg₀ hg) (norm_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun g hg ↦ by simp [hne] at hg⟩

/-- For any invertible fractional ideal `J` and exponent `N > [K : ℚ]`, the inverse `N`-th powers
of the archimedean sup norms are summable over the nonzero elements of `J`. -/
theorem summable_norm_pow_inv_idealLattice (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {N : ℕ}
    (hN : Module.finrank ℚ K < N) :
    Summable (fun ξ : {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0} ↦
      (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹) := by
  have hrank : Module.finrank ℤ (mixedEmbedding.idealLattice K J) < N := by
    rw [ZLattice.rank ℝ (mixedEmbedding.idealLattice K J), NumberField.mixedEmbedding.finrank]
    exact hN
  have hsum := ZLattice.summable_norm_pow_inv (mixedEmbedding.idealLattice K J) N hrank
  let emb : {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0} →
      mixedEmbedding.idealLattice K J :=
    fun ξ ↦ ⟨mixedEmbedding K ξ.1, (mixedEmbedding.mem_idealLattice K J).mpr ⟨ξ.1, ξ.2.1, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun ξ₁ ξ₂ h ↦
    Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h))
  refine (hsum.comp_injective hemb_inj).congr fun ξ ↦ ?_
  change ‖mixedEmbedding K ξ.1‖⁻¹ ^ N = (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹
  exact inv_pow _ N

/-- Only finitely many nonzero elements of an invertible fractional ideal `J` map into any compact
subset `B ⊆ mixedSpace K`. -/
theorem finite_inter_compact_idealLattice (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {B : Set (mixedSpace K)} (hB : IsCompact B) :
    {ξ : K | ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0 ∧ mixedEmbedding K ξ ∈ B}.Finite := by
  let L : Set (mixedSpace K) := mixedEmbedding.idealLattice K J
  have _ : DiscreteTopology (mixedEmbedding.idealLattice K J).toAddSubgroup :=
    (inferInstance : DiscreteTopology (mixedEmbedding.idealLattice K J))
  have hL_closed : IsClosed L :=
    (mixedEmbedding.idealLattice K J).toAddSubgroup.isClosed_of_discreteTopology
  have hL_disc : IsDiscrete L :=
    isDiscrete_iff_discreteTopology.mpr
      (inferInstance : DiscreteTopology (mixedEmbedding.idealLattice K J))
  have hcomp : IsCompact (L ∩ B) := hB.inter_left hL_closed
  have hdisc : IsDiscrete (L ∩ B) := hL_disc.mono Set.inter_subset_left
  have hfin : (L ∩ B).Finite := hcomp.finite hdisc
  refine (hfin.preimage (mixedEmbedding_injective K).injOn).subset ?_
  rintro ξ ⟨hξJ, _, hξB⟩
  exact ⟨(mixedEmbedding.mem_idealLattice K J).mpr ⟨ξ, hξJ, rfl⟩, hξB⟩

end CompactEstimates

/-! ### Global adelic theta series and uniform summability on compact sets -/

section AdelicThetaDef

/-- The global adelic theta series `∑'_{ξ ∈ Kˣ} f (ξ * g)` of a Schwartz–Bruhat function
`f : SchwartzBruhat K` evaluated at an idele `g : IdeleGroup (𝓞 K) K`. -/
def adelicTheta (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  ∑' ξ : Kˣ, f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))

/-- Unfolding identity for `adelicTheta`. -/
theorem adelicTheta_def (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta f g =
      ∑' ξ : Kˣ, f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)) := by
  rfl

/-- The full global adelic theta sum `∑'_{ξ ∈ K} f (ξ * g)` including the zero term `ξ = 0`. -/
def adelicThetaFull (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  ∑' ξ : K, f (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K))

/-- Unfolding identity for `adelicThetaFull`. -/
theorem adelicThetaFull_def (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaFull f g =
      ∑' ξ : K, f (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K)) := by
  rfl

/-- Uniform Weierstrass majorant for the global adelic theta series on any compact subset
`E ⊆ IdeleGroup (𝓞 K) K`. -/
theorem exists_summable_majorant_on_compact (f : SchwartzBruhat K)
    {E : Set (IdeleGroup (𝓞 K) K)} (hE : IsCompact E) :
    ∃ u : Kˣ → ℝ, Summable u ∧
      ∀ g ∈ E, ∀ ξ : Kˣ,
        ‖f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖ ≤ u ξ := by
  obtain ⟨J, hJ⟩ := exists_idealLattice_of_isCompact_idele f hE
  obtain ⟨M, hM0, hM⟩ := exists_arch_inv_norm_le_of_isCompact hE
  let N : ℕ := Module.finrank ℚ K + 1
  obtain ⟨C, hC0, hC⟩ := exists_arch_norm_pow_mul_norm_le f N
  let S : Set Kˣ := {ξ : Kˣ | (ξ : K) ∈ (J : FractionalIdeal (𝓞 K)⁰ K)}
  let majorant : Kˣ → ℝ := fun ξ ↦ C * M ^ N * (‖mixedEmbedding K (ξ : K)‖ ^ N)⁻¹
  refine ⟨S.indicator majorant, ?_, ?_⟩
  · rw [← summable_subtype_iff_indicator]
    have hlat : Summable (fun ξ : {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0} ↦
        C * M ^ N * (‖mixedEmbedding K ξ.1‖ ^ N)⁻¹) :=
      (summable_norm_pow_inv_idealLattice J (Nat.lt_succ_self (Module.finrank ℚ K))).mul_left
        (C * M ^ N)
    let toSub : S → {ξ : K // ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ∧ ξ ≠ 0} :=
      fun ξ ↦ ⟨(ξ.1 : K), ξ.2, ξ.1.ne_zero⟩
    have htoSub_inj : Function.Injective toSub := fun ξ₁ ξ₂ h ↦
      Subtype.ext (Units.ext (congrArg Subtype.val h))
    exact (hlat.comp_injective htoSub_inj).congr fun _ ↦ rfl
  · intro g hg ξ
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ]
      let y : mixedSpace K := mixedEmbedding K (ξ : K)
      let a : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1
      have hy_ne : y ≠ 0 := by
        intro hy0
        exact ξ.ne_zero (mixedEmbedding_injective K (hy0.trans (map_zero _).symm))
      have hy_pos : 0 < ‖y‖ ^ N := pow_pos (norm_pos_iff.mpr hy_ne) N
      have harch_eq :
          InfiniteAdeleRing.ringEquiv_mixedSpace K
              (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)).1 =
            y * a := by
        rw [AdeleRing.fst_mul, AdeleRing.algebraMap_fst_def, map_mul,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      have hpow_le : ‖y‖ ^ N ≤ M ^ N * ‖y * a‖ ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg y) (hM g hg y) N
      have hdecay := hC (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))
      rw [harch_eq] at hdecay
      have hbound : ‖f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖ *
          ‖y‖ ^ N ≤ C * M ^ N := by
        calc ‖f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖ * ‖y‖ ^ N
            ≤ ‖f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖ *
                (M ^ N * ‖y * a‖ ^ N) :=
              mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
          _ = M ^ N * (‖y * a‖ ^ N *
                ‖f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖) := by
              ring
          _ ≤ M ^ N * C := mul_le_mul_of_nonneg_left hdecay (pow_nonneg hM0 N)
          _ = C * M ^ N := mul_comm _ _
      change ‖f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖ ≤
        C * M ^ N * (‖y‖ ^ N)⁻¹
      rw [← div_eq_mul_inv, le_div_iff₀ hy_pos]
      exact hbound
    · rw [Set.indicator_of_notMem hξ]
      have hf0 : f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)) = 0 := by
        by_contra hne
        exact hξ (hJ g hg (ξ : K) hne)
      rw [hf0, norm_zero]

/-- Absolute summability of the global adelic theta series at every idele. -/
theorem summable_norm_adelicTheta (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun ξ : Kˣ ↦
      ‖f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))‖) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_on_compact f (E := {g}) isCompact_singleton
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ hle g rfl ξ)

/-- Unconditional summability of the global adelic theta series at every idele. -/
theorem summable_adelicTheta (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun ξ : Kˣ ↦
      f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))) :=
  (summable_norm_adelicTheta f g).of_norm

/-- Absolute summability of the full global adelic theta sum over all `ξ : K`. -/
theorem summable_norm_adelicThetaFull (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun ξ : K ↦
      ‖f (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K))‖) := by
  rw [← ({0} : Finset K).summable_compl_iff]
  let e : Kˣ ≃ ↑(({0} : Finset K) : Set K)ᶜ :=
    unitsEquivNeZero.trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  exact (Equiv.summable_iff e).mp (summable_norm_adelicTheta f g)

/-- Unconditional summability of the full global adelic theta sum over all `ξ : K`. -/
theorem summable_adelicThetaFull (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun ξ : K ↦
      f (algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K))) :=
  (summable_norm_adelicThetaFull f g).of_norm

/-- Splitting the full adelic theta sum into the zero term `f 0` and the sum over `Kˣ`. -/
theorem adelicThetaFull_eq_zero_add_adelicTheta (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaFull f g = f 0 + adelicTheta f g := by
  rw [adelicThetaFull_def, adelicTheta_def]
  have hsplit := (summable_adelicThetaFull f g).sum_add_tsum_compl (s := ({0} : Finset K))
  rw [Finset.sum_singleton, map_zero, zero_mul] at hsplit
  rw [← hsplit]
  congr 1
  let e : Kˣ ≃ ↑(({0} : Finset K) : Set K)ᶜ :=
    unitsEquivNeZero.trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  exact (Equiv.tsum_eq e fun x : ↑(({0} : Finset K) : Set K)ᶜ ↦
    f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K))).symm

end AdelicThetaDef

/-! ### Algebraic properties, `Kˣ`-invariance, descent to `IdeleClassGroup`, and continuity -/

section AdelicThetaProperties

/-- The adelic theta series of the zero Schwartz–Bruhat function vanishes identically. -/
@[simp]
theorem adelicTheta_zero (g : IdeleGroup (𝓞 K) K) :
    adelicTheta (0 : SchwartzBruhat K) g = 0 := by
  simp [adelicTheta_def]

/-- Additivity of `adelicTheta` in the Schwartz–Bruhat function. -/
theorem adelicTheta_add (f₁ f₂ : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta (f₁ + f₂) g = adelicTheta f₁ g + adelicTheta f₂ g := by
  simp only [adelicTheta_def, SchwartzBruhat.add_apply]
  exact (summable_adelicTheta f₁ g).tsum_add (summable_adelicTheta f₂ g)

/-- Subtractivity of `adelicTheta` in the Schwartz–Bruhat function. -/
theorem adelicTheta_sub (f₁ f₂ : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta (f₁ - f₂) g = adelicTheta f₁ g - adelicTheta f₂ g := by
  simp only [adelicTheta_def, SchwartzBruhat.sub_apply]
  exact (summable_adelicTheta f₁ g).tsum_sub (summable_adelicTheta f₂ g)

/-- Complex homogeneity of `adelicTheta` in the Schwartz–Bruhat function. -/
theorem adelicTheta_smul (c : ℂ) (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta (c • f) g = c * adelicTheta f g := by
  simp only [adelicTheta_def, SchwartzBruhat.smul_apply, tsum_mul_left]

/-- Right idele pullback of `f` translates the evaluation argument of `adelicTheta`. -/
theorem adelicTheta_idelePullbackCLM (h : IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    (g : IdeleGroup (𝓞 K) K) :
    adelicTheta (SchwartzBruhat.idelePullbackCLM h f) g = adelicTheta f (g * h) := by
  simp only [adelicTheta_def, SchwartzBruhat.idelePullbackCLM_apply, Units.val_mul, mul_assoc]

/-- Left `Kˣ`-invariance of `adelicTheta` on the idele group. -/
theorem adelicTheta_unitEmbedding_mul (f : SchwartzBruhat K) (α : Kˣ)
    (g : IdeleGroup (𝓞 K) K) :
    adelicTheta f (IdeleGroup.unitEmbedding (𝓞 K) K α * g) = adelicTheta f g := by
  simp only [adelicTheta_def, Units.val_mul, IdeleGroup.val_unitEmbedding_apply]
  have hrew : (fun ξ : Kˣ ↦
      f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) *
        (algebraMap K (AdeleRing (𝓞 K) K) (α : K) * (g : AdeleRing (𝓞 K) K)))) =
      fun ξ : Kˣ ↦
        f (algebraMap K (AdeleRing (𝓞 K) K) ((ξ * α : Kˣ) : K) * (g : AdeleRing (𝓞 K) K)) := by
    ext ξ
    rw [← mul_assoc, ← map_mul, Units.val_mul]
  rw [hrew]
  exact Equiv.tsum_eq (Equiv.mulRight α) fun ξ : Kˣ ↦
    f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K))

/-- Right `Kˣ`-invariance of `adelicTheta` on the idele group. -/
theorem adelicTheta_mul_unitEmbedding (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K)
    (α : Kˣ) :
    adelicTheta f (g * IdeleGroup.unitEmbedding (𝓞 K) K α) = adelicTheta f g := by
  rw [mul_comm, adelicTheta_unitEmbedding_mul]

/-- The global adelic theta function descended to the idele class group
`IdeleClassGroup (𝓞 K) K = IdeleGroup (𝓞 K) K ⧸ IdeleGroup.principalSubgroup (𝓞 K) K`. -/
def adelicThetaClass (f : SchwartzBruhat K) : IdeleClassGroup (𝓞 K) K → ℂ :=
  Quotient.lift (adelicTheta f) fun g₁ g₂ h ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
      QuotientGroup.eq.mp (Quotient.sound h)
    rcases hmem with ⟨α, hα⟩
    have hg₂ : g₂ = g₁ * IdeleGroup.unitEmbedding (𝓞 K) K α := by
      rw [hα, mul_inv_cancel_left]
    rw [hg₂, adelicTheta_mul_unitEmbedding]

/-- Evaluation of `adelicThetaClass` on a quotient class `QuotientGroup.mk g`. -/
@[simp]
theorem adelicThetaClass_mk (f : SchwartzBruhat K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaClass f (g : IdeleClassGroup (𝓞 K) K) = adelicTheta f g := by
  rfl

/-- `adelicThetaClass` vanishes on the zero Schwartz–Bruhat function. -/
@[simp]
theorem adelicThetaClass_zero (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass (0 : SchwartzBruhat K) c = 0 := by
  induction c using QuotientGroup.induction_on with
  | H g => simp

/-- Additivity of `adelicThetaClass` in the Schwartz–Bruhat function. -/
theorem adelicThetaClass_add (f₁ f₂ : SchwartzBruhat K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass (f₁ + f₂) c = adelicThetaClass f₁ c + adelicThetaClass f₂ c := by
  induction c using QuotientGroup.induction_on with
  | H g => simp [adelicTheta_add]

/-- Subtractivity of `adelicThetaClass` in the Schwartz–Bruhat function. -/
theorem adelicThetaClass_sub (f₁ f₂ : SchwartzBruhat K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass (f₁ - f₂) c = adelicThetaClass f₁ c - adelicThetaClass f₂ c := by
  induction c using QuotientGroup.induction_on with
  | H g => simp [adelicTheta_sub]

/-- Complex homogeneity of `adelicThetaClass` in the Schwartz–Bruhat function. -/
theorem adelicThetaClass_smul (a : ℂ) (f : SchwartzBruhat K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass (a • f) c = a * adelicThetaClass f c := by
  induction c using QuotientGroup.induction_on with
  | H g => simp [adelicTheta_smul]

/-- Continuity of the global adelic theta series on `IdeleGroup (𝓞 K) K`. -/
@[continuity, fun_prop]
theorem continuous_adelicTheta (f : SchwartzBruhat K) : Continuous (adelicTheta f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨E, hE_compact, hE_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_on_compact f hE_compact
  have hcontOn : ContinuousOn (adelicTheta f) E := by
    have hfun : adelicTheta f = fun g : IdeleGroup (𝓞 K) K ↦
        ∑' ξ : Kˣ, f (algebraMap K (AdeleRing (𝓞 K) K) (ξ : K) * (g : AdeleRing (𝓞 K) K)) :=
      funext fun g ↦ adelicTheta_def f g
    rw [hfun]
    exact continuousOn_tsum
      (fun ξ ↦ (f.continuous.comp (continuous_const.mul Units.continuous_val)).continuousOn)
      hu (fun ξ g hg ↦ hle g hg ξ)
  exact hcontOn.continuousAt hE_nhds

/-- Continuity of the descended adelic theta function on `IdeleClassGroup (𝓞 K) K`. -/
@[continuity, fun_prop]
theorem continuous_adelicThetaClass (f : SchwartzBruhat K) : Continuous (adelicThetaClass f) := by
  have hq : IsOpenQuotientMap
      (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) :=
    QuotientGroup.isOpenQuotientMap_mk
  exact hq.continuous_comp_iff.mp (continuous_adelicTheta f)

/-- Every compact subset of the idele class group is contained in the quotient image of a compact
subset of the idele group. -/
theorem exists_isCompact_lift_of_isCompact_ideleClassGroup
    {C : Set (IdeleClassGroup (𝓞 K) K)} (hC : IsCompact C) :
    ∃ E : Set (IdeleGroup (𝓞 K) K), IsCompact E ∧
      C ⊆ (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) '' E := by
  let π : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K := QuotientGroup.mk
  have hπ : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  choose Kloc hKloc_compact hKloc_nhds using fun g : IdeleGroup (𝓞 K) K ↦
    exists_compact_mem_nhds g
  have hopen (g : IdeleGroup (𝓞 K) K) : IsOpen (π '' interior (Kloc g)) :=
    hπ.isOpenMap _ isOpen_interior
  have hcover : C ⊆ ⋃ g : IdeleGroup (𝓞 K) K, π '' interior (Kloc g) := by
    intro c _
    obtain ⟨g, rfl⟩ := hπ.surjective c
    exact Set.mem_iUnion.mpr ⟨g, ⟨g, mem_interior_iff_mem_nhds.mpr (hKloc_nhds g), rfl⟩⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun g ↦ π '' interior (Kloc g)) hopen hcover
  refine ⟨⋃ g ∈ s, Kloc g, s.isCompact_biUnion fun g _ ↦ hKloc_compact g, fun c hc ↦ ?_⟩
  obtain ⟨g, hgs, x, hx_int, rfl⟩ := Set.mem_iUnion₂.mp (hs hc)
  exact ⟨x, Set.mem_biUnion hgs (interior_subset hx_int), rfl⟩

end AdelicThetaProperties

end NumberField.AdelicTheta
