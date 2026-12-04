module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Lattice Inverse-Power Series and Uniform Schwartz Domination

This module proves the archimedean convergence estimates used in adelic averaging over
$\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$:

* Local uniform convergence of Euclidean lattice inverse-power series
  $\sum_{\ell \in L \setminus B} \|\ell + x\|^{-N}$ for $N > \mathrm{rank}_{\mathbb{Z}}(L)$
  and the smoothed variant $\sum_{\ell \in L} (1 + \|\ell + x\|)^{-N}$.
* Submultiplicativity of the sup norm on the Minkowski mixed space
  `mixedEmbedding.mixedSpace F` and uniform two-sided linear bounds for multiplication by
  infinite ideles varying in a compact set.
* Uniform Weierstrass $M$-test domination of Schwartz functions $f_\infty(g_\infty(\xi + x_\infty))$
  over discrete lattices and invertible fractional-ideal lattices $I \subset F$, together with
  the inverse-power domination for $N > [F : \mathbb{Q}]$.
-/

public section
noncomputable section

open Filter Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Topology
open scoped SchwartzMap nonZeroDivisors

namespace NumberField.AdelicTheta

/-! ### Euclidean lattice inverse-power series -/

section EuclideanLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- For a discrete subgroup $L \subseteq E$, natural exponent $N > \mathrm{rank}_{\mathbb{Z}}
L$, and compact set $K \subseteq E$, the smoothed inverse-power terms
$(1 + \|\ell + x\|)^{-N}$ are uniformly dominated on $K$ by a single summable family over $L$. -/
theorem exists_summable_one_add_norm_add_pow_inv {N : ℕ} (hN : Module.finrank ℤ L < N)
    {K : Set E} (hK : IsCompact K) :
    ∃ u : L → ℝ, Summable u ∧ (∀ ℓ : L, 0 ≤ u ℓ) ∧
      ∀ ℓ : L, ∀ x ∈ K, ((1 + ‖(ℓ : E) + x‖) ^ N)⁻¹ ≤ u ℓ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  have hbound (x : E) (hx : x ∈ K) : ‖x‖ ≤ R₀ :=
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
  have hsum := ZLattice.summable_one_add_norm_pow_inv L hN
  refine ⟨fun ℓ ↦ (1 + R₀) ^ N * ((1 + ‖(ℓ : E)‖) ^ N)⁻¹, hsum.mul_left _,
    fun ℓ ↦ by positivity, fun ℓ x hx ↦ ?_⟩
  have hpeetre : 1 + ‖(ℓ : E)‖ ≤ (1 + R₀) * (1 + ‖(ℓ : E) + x‖) := by
    have htri : ‖(ℓ : E)‖ ≤ ‖(ℓ : E) + x‖ + ‖x‖ := by
      have := norm_sub_le ((ℓ : E) + x) x
      simpa only [add_sub_cancel_right] using this
    have hxR : ‖x‖ ≤ R₀ := hbound x hx
    nlinarith [norm_nonneg ((ℓ : E) + x)]
  have hpos₁ : 0 < (1 + ‖(ℓ : E) + x‖) ^ N := by positivity
  have hpos₂ : 0 < (1 + ‖(ℓ : E)‖) ^ N := by positivity
  dsimp only
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos₁ hpos₂, one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hpeetre N

/-- The smoothed lattice inverse-power series $\sum_{\ell \in L} (1 + \|\ell + x\|)^{-N}$
converges uniformly on compact subsets of $E$ whenever $N > \mathrm{rank}_{\mathbb{Z}} L$. -/
theorem tendstoUniformlyOn_tsum_one_add_norm_add_pow_inv {N : ℕ} (hN : Module.finrank ℤ L < N)
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun s : Finset L ↦ fun x : E ↦ ∑ ℓ ∈ s, ((1 + ‖(ℓ : E) + x‖) ^ N)⁻¹)
      (fun x : E ↦ ∑' ℓ : L, ((1 + ‖(ℓ : E) + x‖) ^ N)⁻¹)
      atTop K := by
  obtain ⟨u, hu, -, hle⟩ := exists_summable_one_add_norm_add_pow_inv L hN hK
  refine tendstoUniformlyOn_tsum hu fun ℓ x hx ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle ℓ x hx

/-- Local uniform domination for the lattice inverse-power series
$\sum_{\ell \in L \setminus B} \|\ell + x\|^{-N}$ when $N > \mathrm{rank}_{\mathbb{Z}} L$:
for any compact $K \subseteq E$, excluding a finite subset $B \subset L$ ensures
$\|\ell + x\| > 0$ and dominates $\|\ell + x\|^{-N}$ uniformly on $K$ by a summable series. -/
theorem exists_finset_summable_norm_add_rpow_le {N : ℝ} (hN : (Module.finrank ℤ L : ℝ) < N)
    {K : Set E} (hK : IsCompact K) :
    ∃ (B : Finset L) (u : {ℓ : L // ℓ ∉ B} → ℝ), Summable u ∧
      (∀ ℓ : {ℓ : L // ℓ ∉ B}, 0 ≤ u ℓ) ∧
      ∀ ℓ : {ℓ : L // ℓ ∉ B}, ∀ x ∈ K,
        0 < ‖(ℓ.1 : E) + x‖ ∧ ‖(ℓ.1 : E) + x‖ ^ (-N) ≤ u ℓ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  have hbound (x : E) (hx : x ∈ K) : ‖x‖ ≤ R₀ :=
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
  have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hcomp : IsCompact (((↑) : L → E) ⁻¹' Metric.closedBall (0 : E) (2 * R₀ + 1)) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall (0 : E) _)
  have hfin : {ℓ : L | ‖(ℓ : E)‖ ≤ 2 * R₀ + 1}.Finite := by
    simpa only [Set.preimage, mem_closedBall_zero_iff] using hcomp.finite_of_discrete
  set B : Finset L := hfin.toFinset
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.cast_nonneg _) hN
  have hsum_full : Summable fun ℓ : L ↦ (2 : ℝ) ^ N * ‖(ℓ : E)‖ ^ (-N) :=
    (ZLattice.summable_norm_rpow L (-N) (by linarith)).mul_left ((2 : ℝ) ^ N)
  refine ⟨B, fun ℓ ↦ (2 : ℝ) ^ N * ‖(ℓ.1 : E)‖ ^ (-N), hsum_full.subtype _,
    fun ℓ ↦ by positivity, fun ℓ x hx ↦ ?_⟩
  have hgt : 2 * R₀ + 1 < ‖(ℓ.1 : E)‖ := by
    by_contra hle
    push Not at hle
    exact ℓ.2 (hfin.mem_toFinset.mpr hle)
  have htri : ‖(ℓ.1 : E)‖ - ‖x‖ ≤ ‖(ℓ.1 : E) + x‖ := by
    have := norm_sub_le ((ℓ.1 : E) + x) x
    rw [add_sub_cancel_right] at this
    linarith
  have hhalf : ‖(ℓ.1 : E)‖ / 2 ≤ ‖(ℓ.1 : E) + x‖ := by
    have hxR : ‖x‖ ≤ R₀ := hbound x hx
    linarith
  have hhalf_pos : 0 < ‖(ℓ.1 : E)‖ / 2 := by linarith
  have hpos : 0 < ‖(ℓ.1 : E) + x‖ := hhalf_pos.trans_le hhalf
  refine ⟨hpos, ?_⟩
  have hrpow : ‖(ℓ.1 : E) + x‖ ^ (-N) ≤ (‖(ℓ.1 : E)‖ / 2) ^ (-N) :=
    Real.rpow_le_rpow_of_nonpos hhalf_pos hhalf (neg_nonpos.mpr hNpos.le)
  have hdiv : (‖(ℓ.1 : E)‖ / 2) ^ (-N) = (2 : ℝ) ^ N * ‖(ℓ.1 : E)‖ ^ (-N) := by
    rw [Real.div_rpow (by linarith) (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  exact hrpow.trans_eq hdiv

/-- After excluding the finite exception set $B \subset L$ from
`exists_finset_summable_norm_add_rpow_le`, the inverse-power series
$\sum_{\ell \in L \setminus B} \|\ell + x\|^{-N}$ converges uniformly on compact $K \subseteq E$
to a continuous function on $K$. -/
theorem tendstoUniformlyOn_and_continuousOn_tsum_norm_add_rpow
    {N : ℝ} (hN : (Module.finrank ℤ L : ℝ) < N) {K : Set E} (hK : IsCompact K) :
    ∃ B : Finset L,
      TendstoUniformlyOn
        (fun s : Finset {ℓ : L // ℓ ∉ B} ↦ fun x : E ↦ ∑ ℓ ∈ s, ‖(ℓ.1 : E) + x‖ ^ (-N))
        (fun x : E ↦ ∑' ℓ : {ℓ : L // ℓ ∉ B}, ‖(ℓ.1 : E) + x‖ ^ (-N))
        atTop K ∧
      ContinuousOn (fun x : E ↦ ∑' ℓ : {ℓ : L // ℓ ∉ B}, ‖(ℓ.1 : E) + x‖ ^ (-N)) K := by
  obtain ⟨B, u, hu, -, hle⟩ := exists_finset_summable_norm_add_rpow_le L hN hK
  refine ⟨B, ?_, ?_⟩
  · refine tendstoUniformlyOn_tsum hu fun ℓ x hx ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (hle ℓ x hx).2
  · refine continuousOn_tsum (fun ℓ ↦ ?_) hu fun ℓ x hx ↦ ?_
    · refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
      exact ((continuous_const.add continuous_id).norm.continuousAt).rpow continuousAt_const
        (Or.inl (hle ℓ x hx).1.ne')
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (hle ℓ x hx).2

end EuclideanLattice

/-! ### Norm submultiplicativity and compact multiplicative bounds on `mixedSpace F` -/

section MixedSpaceBounds

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [NumberField F]

private theorem norm_mul_le_prod_pi {α β R₁ R₂ : Type*} [Fintype α] [Fintype β]
    [NormedRing R₁] [NormedRing R₂] (a b : (α → R₁) × (β → R₂)) :
    ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  have hpi₁ : ‖a.1 * b.1‖ ≤ ‖a.1‖ * ‖b.1‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg a.1) (norm_nonneg b.1))]
    intro i
    exact (norm_mul_le (a.1 i) (b.1 i)).trans
      (mul_le_mul (norm_le_pi_norm a.1 i) (norm_le_pi_norm b.1 i) (norm_nonneg _) (norm_nonneg _))
  have hpi₂ : ‖a.2 * b.2‖ ≤ ‖a.2‖ * ‖b.2‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg a.2) (norm_nonneg b.2))]
    intro i
    exact (norm_mul_le (a.2 i) (b.2 i)).trans
      (mul_le_mul (norm_le_pi_norm a.2 i) (norm_le_pi_norm b.2 i) (norm_nonneg _) (norm_nonneg _))
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le
    (hpi₁.trans <|
      mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
        (le_trans (norm_nonneg _) (le_max_left _ _)))
    (hpi₂.trans <|
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
        (le_trans (norm_nonneg _) (le_max_right _ _)))

/-- The sup norm on the Minkowski mixed space `mixedEmbedding.mixedSpace F` is submultiplicative. -/
theorem norm_mul_le_mixedSpace (a b : mixedEmbedding.mixedSpace F) :
    ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  norm_mul_le_prod_pi a b

/-- Multiplication by infinite ideles varying over a compact subset $K_g \subseteq
\mathrm{GL}_1(\mathbb{A}_{F,\infty})$ satisfies uniform two-sided linear norm bounds on
`mixedEmbedding.mixedSpace F`. -/
theorem exists_pos_mul_norm_le_of_isCompact_units {Kg : Set (InfiniteAdeleRing F)ˣ}
    (hKg : IsCompact Kg) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ g ∈ Kg, ∀ y : mixedEmbedding.mixedSpace F,
        c * ‖y‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) * y‖ ∧
        ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) * y‖ ≤ C * ‖y‖ := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have hcont : Continuous fun g : (InfiniteAdeleRing F)ˣ ↦ e (g : InfiniteAdeleRing F) :=
    (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp Units.continuous_val
  have hcont_inv : Continuous fun g : (InfiniteAdeleRing F)ˣ ↦
      e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) :=
    (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp Units.continuous_coe_inv
  obtain ⟨C₀, hC₀⟩ := (hKg.image hcont).isBounded.subset_closedBall (0 : mixedSpace F)
  obtain ⟨M₀, hM₀⟩ := (hKg.image hcont_inv).isBounded.subset_closedBall (0 : mixedSpace F)
  set C : ℝ := max C₀ 0 + 1
  set M : ℝ := max M₀ 0 + 1
  have hC : 0 < C := by positivity
  have hM : 0 < M := by positivity
  refine ⟨M⁻¹, C, inv_pos.mpr hM, hC, fun g hg y ↦ ?_⟩
  have hg_le : ‖e (g : InfiniteAdeleRing F)‖ ≤ C := by
    have h1 : ‖e (g : InfiniteAdeleRing F)‖ ≤ C₀ :=
      mem_closedBall_zero_iff.mp (hC₀ ⟨g, hg, rfl⟩)
    linarith [le_max_left C₀ 0]
  have hginv_le : ‖e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F)‖ ≤ M := by
    have h1 : ‖e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F)‖ ≤ M₀ :=
      mem_closedBall_zero_iff.mp (hM₀ ⟨g, hg, rfl⟩)
    linarith [le_max_left M₀ 0]
  refine ⟨?_, ?_⟩
  · have hmul : e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) *
        (e (g : InfiniteAdeleRing F) * y) = y := by
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
    have hle : ‖y‖ ≤ M * ‖e (g : InfiniteAdeleRing F) * y‖ := by
      calc ‖y‖ = ‖e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) *
            (e (g : InfiniteAdeleRing F) * y)‖ := by rw [hmul]
        _ ≤ ‖e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F)‖ *
            ‖e (g : InfiniteAdeleRing F) * y‖ := norm_mul_le_mixedSpace F _ _
        _ ≤ M * ‖e (g : InfiniteAdeleRing F) * y‖ :=
          mul_le_mul_of_nonneg_right hginv_le (norm_nonneg _)
    calc M⁻¹ * ‖y‖ ≤ M⁻¹ * (M * ‖e (g : InfiniteAdeleRing F) * y‖) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hM).le
      _ = ‖e (g : InfiniteAdeleRing F) * y‖ := inv_mul_cancel_left₀ hM.ne' _
  · exact (norm_mul_le_mixedSpace F _ _).trans (mul_le_mul_of_nonneg_right hg_le (norm_nonneg _))

/-! ### Uniform Schwartz domination over discrete and fractional-ideal lattices -/

/-- For a Schwartz function $f_\infty$ on the mixed space, a discrete subgroup $L$, and compact
sets $K_g \subseteq \mathrm{GL}_1(\mathbb{A}_{F,\infty})$ and $K_x \subseteq \mathbb{A}_{F,\infty}$,
the summands $f_\infty(g_\infty(\ell + x_\infty))$ are uniformly dominated by a single summable
family over $L$. -/
theorem exists_summable_schwartz_mul_add_uniform
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (L : Submodule ℤ (mixedEmbedding.mixedSpace F)) [DiscreteTopology L]
    {Kg : Set (InfiniteAdeleRing F)ˣ} (hKg : IsCompact Kg)
    {Kx : Set (InfiniteAdeleRing F)} (hKx : IsCompact Kx) :
    ∃ u : L → ℝ, Summable u ∧ (∀ ℓ : L, 0 ≤ u ℓ) ∧
      ∀ ℓ : L, ∀ g ∈ Kg, ∀ x ∈ Kx,
        ‖f (InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
          ((ℓ : mixedEmbedding.mixedSpace F) +
            InfiniteAdeleRing.ringEquiv_mixedSpace F x))‖ ≤ u ℓ := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  set k : ℕ := Module.finrank ℤ L + 1
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ z : mixedSpace F, (1 + ‖z‖) ^ k * ‖f z‖ ≤ C₀ :=
    ⟨_, fun z ↦ by
      simpa using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl z⟩
  have hC₀_nonneg : 0 ≤ C₀ := by
    have := hC₀ 0
    have : 0 ≤ (1 + ‖(0 : mixedSpace F)‖) ^ k * ‖f 0‖ := by positivity
    linarith
  obtain ⟨c, _, hc, _, hlow⟩ := exists_pos_mul_norm_le_of_isCompact_units F hKg
  obtain ⟨R, hR⟩ :=
    (hKx.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F)).isBounded.subset_closedBall
      (0 : mixedSpace F)
  set R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  set A : ℝ := (1 + R₀) * max 1 c⁻¹
  have hA_nonneg : 0 ≤ A := by positivity
  have hsum := ZLattice.summable_one_add_norm_pow_inv L (r := k) (by omega)
  refine ⟨fun ℓ ↦ C₀ * A ^ k * ((1 + ‖(ℓ : mixedSpace F)‖) ^ k)⁻¹, hsum.mul_left _,
    fun ℓ ↦ by positivity, fun ℓ g hg x hx ↦ ?_⟩
  have hxR : ‖e x‖ ≤ R₀ :=
    (mem_closedBall_zero_iff.mp (hR ⟨x, hx, rfl⟩)).trans (le_max_left R 0)
  have hpeetre₁ : 1 + ‖(ℓ : mixedSpace F)‖ ≤ (1 + R₀) * (1 + ‖(ℓ : mixedSpace F) + e x‖) := by
    have htri : ‖(ℓ : mixedSpace F)‖ ≤ ‖(ℓ : mixedSpace F) + e x‖ + ‖e x‖ := by
      have := norm_sub_le ((ℓ : mixedSpace F) + e x) (e x)
      simpa only [add_sub_cancel_right] using this
    nlinarith [norm_nonneg ((ℓ : mixedSpace F) + e x)]
  have hpeetre₂ : 1 + ‖(ℓ : mixedSpace F) + e x‖ ≤
      max 1 c⁻¹ * (1 + ‖e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)‖) := by
    have h1 : c * ‖(ℓ : mixedSpace F) + e x‖ ≤
        ‖e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)‖ :=
      (hlow g hg ((ℓ : mixedSpace F) + e x)).1
    have h2 : ‖(ℓ : mixedSpace F) + e x‖ ≤
        c⁻¹ * ‖e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)‖ := by
      calc ‖(ℓ : mixedSpace F) + e x‖
          = c⁻¹ * (c * ‖(ℓ : mixedSpace F) + e x‖) := (inv_mul_cancel_left₀ hc.ne' _).symm
        _ ≤ c⁻¹ * ‖e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)‖ :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
    have h3 : (1 : ℝ) ≤ max 1 c⁻¹ := le_max_left 1 c⁻¹
    have h4 : c⁻¹ ≤ max 1 c⁻¹ := le_max_right 1 c⁻¹
    nlinarith [norm_nonneg (e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x))]
  have hpeetre : 1 + ‖(ℓ : mixedSpace F)‖ ≤
      A * (1 + ‖e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)‖) := by
    calc 1 + ‖(ℓ : mixedSpace F)‖
        ≤ (1 + R₀) * (1 + ‖(ℓ : mixedSpace F) + e x‖) := hpeetre₁
      _ ≤ (1 + R₀) * (max 1 c⁻¹ *
            (1 + ‖e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)‖)) :=
          mul_le_mul_of_nonneg_left hpeetre₂ (by positivity)
      _ = A * (1 + ‖e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)‖) := by ring
  set z := e (g : InfiniteAdeleRing F) * ((ℓ : mixedSpace F) + e x)
  have hpos : 0 < (1 + ‖(ℓ : mixedSpace F)‖) ^ k := by positivity
  dsimp only
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖f z‖ * (1 + ‖(ℓ : mixedSpace F)‖) ^ k
      ≤ ‖f z‖ * (A * (1 + ‖z‖)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpeetre k) (norm_nonneg _)
    _ = A ^ k * ((1 + ‖z‖) ^ k * ‖f z‖) := by rw [mul_pow]; ring
    _ ≤ A ^ k * C₀ := mul_le_mul_of_nonneg_left (hC₀ z) (pow_nonneg hA_nonneg k)
    _ = C₀ * A ^ k := mul_comm _ _

/-- Uniform Weierstrass $M$-test domination over an invertible fractional ideal $I \subset F$,
indexed by $F$ with support contained in $I$. -/
theorem exists_summable_schwartz_fractionalIdeal_uniform
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {Kg : Set (InfiniteAdeleRing F)ˣ} (hKg : IsCompact Kg)
    {Kx : Set (InfiniteAdeleRing F)} (hKx : IsCompact Kx) :
    ∃ u : F → ℝ, Summable u ∧ (∀ ξ : F, 0 ≤ u ξ) ∧
      (∀ ξ : F, ξ ∉ (I : FractionalIdeal (𝓞 F)⁰ F) → u ξ = 0) ∧
      ∀ ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ g ∈ Kg, ∀ x ∈ Kx,
        ‖f (InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((g : InfiniteAdeleRing F) * (algebraMap F (InfiniteAdeleRing F) ξ + x)))‖ ≤ u ξ := by
  obtain ⟨uL, huL, huL_nonneg, hle⟩ :=
    exists_summable_schwartz_mul_add_uniform F f (mixedEmbedding.idealLattice F I) hKg hKx
  let ι : {ξ : F // ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} → mixedEmbedding.idealLattice F I :=
    fun ξ ↦ ⟨mixedEmbedding F ξ.1, ⟨⟨ξ.1, ξ.2⟩, rfl⟩⟩
  have hι_inj : Function.Injective ι := fun ξ₁ ξ₂ h ↦
    Subtype.ext <| mixedEmbedding_injective F (congrArg Subtype.val h)
  let u : F → ℝ := fun ξ ↦ if h : ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F) then uL (ι ⟨ξ, h⟩) else 0
  have hu_sub : Summable (u ∘ ((↑) : {ξ : F // ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} → F)) := by
    refine (huL.comp_injective hι_inj).congr fun ξ ↦ ?_
    simp [u, ξ.2]
  have hu_ind : Summable (((I : FractionalIdeal (𝓞 F)⁰ F) : Set F).indicator u) :=
    (summable_subtype_iff_indicator (s := ((I : FractionalIdeal (𝓞 F)⁰ F) : Set F))).mp hu_sub
  have hu : Summable u := by
    refine hu_ind.congr fun ξ ↦ ?_
    by_cases h : ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F)
    · simp [Set.indicator, h]
    · simp [u, Set.indicator, h]
  refine ⟨u, hu, fun ξ ↦ ?_, fun ξ hξ ↦ by simp [u, hξ], fun ξ hξ g hg x hx ↦ ?_⟩
  · by_cases h : ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F)
    · simp only [u, h, ↓reduceDIte]; exact huL_nonneg _
    · simp [u, h]
  · simp only [u, hξ, ↓reduceDIte]
    have hmap : InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((g : InfiniteAdeleRing F) * (algebraMap F (InfiniteAdeleRing F) ξ + x)) =
        InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
          (mixedEmbedding F ξ + InfiniteAdeleRing.ringEquiv_mixedSpace F x) := by
      rw [map_mul, map_add, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    rw [hmap]
    exact hle ⟨mixedEmbedding F ξ, ⟨⟨ξ, hξ⟩, rfl⟩⟩ g hg x hx

/-- Uniform Weierstrass $M$-test domination over nonzero elements $F^\times$ lying in an
invertible fractional ideal $I \subset F$. -/
theorem exists_summable_schwartz_fractionalIdeal_units_uniform
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {Kg : Set (InfiniteAdeleRing F)ˣ} (hKg : IsCompact Kg)
    {Kx : Set (InfiniteAdeleRing F)} (hKx : IsCompact Kx) :
    ∃ u : Fˣ → ℝ, Summable u ∧ (∀ ξ : Fˣ, 0 ≤ u ξ) ∧
      (∀ ξ : Fˣ, (ξ : F) ∉ (I : FractionalIdeal (𝓞 F)⁰ F) → u ξ = 0) ∧
      ∀ ξ : Fˣ, (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) → ∀ g ∈ Kg, ∀ x ∈ Kx,
        ‖f (InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((g : InfiniteAdeleRing F) * (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x)))‖ ≤
            u ξ := by
  obtain ⟨u, hu, hu_nonneg, hu_zero, hle⟩ :=
    exists_summable_schwartz_fractionalIdeal_uniform F I f hKg hKx
  exact ⟨fun ξ : Fˣ ↦ u (ξ : F), hu.comp_injective Units.val_injective, fun ξ ↦ hu_nonneg _,
    fun ξ hξ ↦ hu_zero _ hξ, fun ξ hξ g hg x hx ↦ hle _ hξ g hg x hx⟩

/-- Pointwise absolute summability of a Schwartz function over an invertible fractional ideal. -/
theorem summable_norm_schwartz_fractionalIdeal
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (g : (InfiniteAdeleRing F)ˣ) (x : InfiniteAdeleRing F) :
    Summable fun ξ : {ξ : F // ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      ‖f (InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((g : InfiniteAdeleRing F) * (algebraMap F (InfiniteAdeleRing F) ξ.1 + x)))‖ := by
  obtain ⟨u, hu, -, -, hle⟩ :=
    exists_summable_schwartz_fractionalIdeal_uniform F I f isCompact_singleton isCompact_singleton
  exact (hu.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun ξ ↦ hle ξ.1 ξ.2 g rfl x rfl

/-- Pointwise absolute summability of a Schwartz function over the nonzero elements of an
invertible fractional ideal. -/
theorem summable_norm_schwartz_fractionalIdeal_units
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (g : (InfiniteAdeleRing F)ˣ) (x : InfiniteAdeleRing F) :
    Summable fun ξ : {ξ : Fˣ // (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      ‖f (InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((g : InfiniteAdeleRing F) * (algebraMap F (InfiniteAdeleRing F) (ξ.1 : F) + x)))‖ := by
  obtain ⟨u, hu, -, -, hle⟩ :=
    exists_summable_schwartz_fractionalIdeal_units_uniform F I f isCompact_singleton
      isCompact_singleton
  exact (hu.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun ξ ↦ hle ξ.1 ξ.2 g rfl x rfl

/-- Uniform convergence on $K_g \times K_x$ of the Schwartz sum restricted to nonzero elements of
an invertible fractional ideal $I$. -/
theorem tendstoUniformlyOn_tsum_schwartz_fractionalIdeal_units
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {Kg : Set (InfiniteAdeleRing F)ˣ} (hKg : IsCompact Kg)
    {Kx : Set (InfiniteAdeleRing F)} (hKx : IsCompact Kx) :
    TendstoUniformlyOn
      (fun s : Finset {ξ : Fˣ // (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          ∑ ξ ∈ s, f (InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((p.1 : InfiniteAdeleRing F) * (algebraMap F (InfiniteAdeleRing F) (ξ.1 : F) + p.2))))
      (fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
        ∑' ξ : {ξ : Fˣ // (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)},
          f (InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((p.1 : InfiniteAdeleRing F) * (algebraMap F (InfiniteAdeleRing F) (ξ.1 : F) + p.2))))
      atTop (Kg ×ˢ Kx) := by
  obtain ⟨u, hu, -, -, hle⟩ :=
    exists_summable_schwartz_fractionalIdeal_units_uniform F I f hKg hKx
  exact tendstoUniformlyOn_tsum (hu.subtype _) fun ξ p hp ↦ hle ξ.1 ξ.2 p.1 hp.1 p.2 hp.2

/-- Inverse-power domination over an invertible fractional-ideal lattice $I \subset F$ under
compact multiplicative scaling $g_\infty \in K_g$ and translation $x_\infty \in K_x$, for any real
exponent $N > [F : \mathbb{Q}]$. -/
theorem exists_finset_summable_norm_mul_add_rpow_idealLattice
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {N : ℝ} (hN : (Module.finrank ℚ F : ℝ) < N)
    {Kg : Set (InfiniteAdeleRing F)ˣ} (hKg : IsCompact Kg)
    {Kx : Set (InfiniteAdeleRing F)} (hKx : IsCompact Kx) :
    ∃ (B : Finset (mixedEmbedding.idealLattice F I))
      (u : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B} → ℝ),
      Summable u ∧ (∀ ℓ, 0 ≤ u ℓ) ∧
      ∀ ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B}, ∀ g ∈ Kg, ∀ x ∈ Kx,
        0 < ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x)‖ ∧
        ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x)‖ ^ (-N) ≤ u ℓ := by
  have hrank : Module.finrank ℤ (mixedEmbedding.idealLattice F I) = Module.finrank ℚ F := by
    rw [ZLattice.rank ℝ (mixedEmbedding.idealLattice F I), mixedEmbedding.finrank]
  have hN' : (Module.finrank ℤ (mixedEmbedding.idealLattice F I) : ℝ) < N := by
    simpa only [hrank] using hN
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.cast_nonneg _) hN
  obtain ⟨c, _, hc, _, hlow⟩ := exists_pos_mul_norm_le_of_isCompact_units F hKg
  have hKx' : IsCompact (InfiniteAdeleRing.ringEquiv_mixedSpace F '' Kx) :=
    hKx.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F)
  obtain ⟨B, u₀, hu₀, hu₀_nonneg, hle₀⟩ :=
    exists_finset_summable_norm_add_rpow_le (mixedEmbedding.idealLattice F I) hN' hKx'
  refine ⟨B, fun ℓ ↦ c ^ (-N) * u₀ ℓ, hu₀.mul_left _,
    fun ℓ ↦ mul_nonneg (Real.rpow_nonneg hc.le _) (hu₀_nonneg ℓ), fun ℓ g hg x hx ↦ ?_⟩
  obtain ⟨hpos₀, hle⟩ := hle₀ ℓ (InfiniteAdeleRing.ringEquiv_mixedSpace F x) ⟨x, hx, rfl⟩
  have hmul : c * ‖(ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x‖ ≤
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
        ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x)‖ :=
    (hlow g hg _).1
  have hcpos : 0 < c * ‖(ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x‖ :=
    mul_pos hc hpos₀
  refine ⟨hcpos.trans_le hmul, ?_⟩
  calc ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
          ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x)‖ ^ (-N)
      ≤ (c * ‖(ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x‖) ^ (-N) :=
        Real.rpow_le_rpow_of_nonpos hcpos hmul (neg_nonpos.mpr hNpos.le)
    _ = c ^ (-N) * ‖(ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x‖ ^ (-N) :=
        Real.mul_rpow hc.le (norm_nonneg _)
    _ ≤ c ^ (-N) * u₀ ℓ := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hc.le _)

/-- Uniform convergence and continuity on $K_g \times K_x$ of the inverse-power series
$\sum_{\ell \in I \setminus B} \|g_\infty(\ell + x_\infty)\|^{-N}$ for $N > [F : \mathbb{Q}]$. -/
theorem tendstoUniformlyOn_and_continuousOn_tsum_norm_mul_add_rpow_idealLattice
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {N : ℝ} (hN : (Module.finrank ℚ F : ℝ) < N)
    {Kg : Set (InfiniteAdeleRing F)ˣ} (hKg : IsCompact Kg)
    {Kx : Set (InfiniteAdeleRing F)} (hKx : IsCompact Kx) :
    ∃ B : Finset (mixedEmbedding.idealLattice F I),
      TendstoUniformlyOn
        (fun s : Finset {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B} ↦
          fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
            ∑ ℓ ∈ s, ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
              ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-N))
        (fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          ∑' ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B},
            ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
              ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-N))
        atTop (Kg ×ˢ Kx) ∧
      ContinuousOn
        (fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          ∑' ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B},
            ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
              ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-N))
        (Kg ×ˢ Kx) := by
  obtain ⟨B, u, hu, -, hle⟩ :=
    exists_finset_summable_norm_mul_add_rpow_idealLattice F I hN hKg hKx
  refine ⟨B, ?_, ?_⟩
  · refine tendstoUniformlyOn_tsum hu fun ℓ p hp ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (hle ℓ p.1 hp.1 p.2 hp.2).2
  · refine continuousOn_tsum (fun ℓ ↦ fun p hp ↦ ContinuousAt.continuousWithinAt ?_) hu
      fun ℓ p hp ↦ ?_
    · have hcont_prod : Continuous fun q : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          InfiniteAdeleRing.ringEquiv_mixedSpace F (q.1 : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F q.2) :=
        ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp
          (Units.continuous_val.comp continuous_fst)).mul
          (continuous_const.add
            ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp continuous_snd))
      exact (hcont_prod.norm.continuousAt).rpow continuousAt_const
        (Or.inl (hle ℓ p.1 hp.1 p.2 hp.2).1.ne')
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (hle ℓ p.1 hp.1 p.2 hp.2).2

end MixedSpaceBounds

end NumberField.AdelicTheta
