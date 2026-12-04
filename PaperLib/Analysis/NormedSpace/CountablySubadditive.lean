module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.Analysis.Normed.AsymptoticConvexity.Daugavet
public import PaperLib.Analysis.SchauderFrame.Besselian

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Countably Subadditive Functionals, Zabreĭko's Lemma, and Third-Dual Projections

This module develops four core tools in Banach space theory under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Countably subadditive functionals and Zabreĭko's lemma (`NormedSpace.IsCountablySubadditive`,
   `NormedSpace.exists_bound_of_hasSum_subadditive`,
   `NormedSpace.exists_bound_of_isCountablySubadditive`,
   `NormedSpace.continuous_of_isCountablySubadditive_seminorm`)**:
   a nonnegative real functional $\omega$ on a seminormed space is countably subadditive if
   $\omega(\sum_{n=0}^\infty z_n) \le \sum_{n=0}^\infty \omega(z_n)$ whenever $\sum_n z_n$
   converges in norm and $\sum_n \omega(z_n) < \infty$. On any real Banach space, any subadditive,
   subhomogeneous countably subadditive functional is bounded above by a scalar multiple of the
   norm, and consequently every countably subadditive seminorm on a real Banach space is
   continuous.
2. **Brown's 1976 third-dual projection (`NormedSpace.thirdDualProj`)**:
   precomposition with `inclusionInDoubleDual 𝕜 E` defines a norm-$1$ (for nontrivial spaces over
   `RCLike 𝕜`) continuous linear projection from `E^{∗∗∗}` onto `E^*` fixing the canonical image
   of `E^*`.
3. **Quantitative Besselian constant (`NormedSpace.besselianConst`)**:
   the supremum of $\sum_n \|b_n^*(x)\| \|y^*(a_n)\|$ over unit balls $x \in B_E$,
   $y^* \in B_{E^*}$ realizes the sharp Besselian constant for `IsBesselianPair` over `RCLike 𝕜`.
4. **Non-reflexivity of infinite-dimensional Schur spaces
   (`NormedSpace.not_surjective_inclusionInDoubleDual_of_hasSchurProperty`)**:
   an infinite-dimensional normed space over `ℝ` or `ℂ` with the Schur property cannot be
   reflexive, via Riesz's lemma, Eberlein--Šmulian weak sequential compactness, and norm
   convergence of weakly convergent sequences.
5. **Concrete nontrivial witnesses**:
   continuity of the $\ell^2$ norm seminorm via Zabreĭko's lemma, exact Besselian constant `1` on
   $\ell^2(\mathbb{N}; \mathbb{K})$, the norm-$1$ surjective non-injective third-dual projection on
   $\ell^1(\mathbb{N}; \mathbb{R})$, and non-reflexivity of $\ell^1(\mathbb{N}; \mathbb{K})$
   via `lp.not_surjective_inclusionInDoubleDual_one_of_schur`.

## Main declarations

* `NormedSpace.IsCountablySubadditive`, `NormedSpace.isCountablySubadditive_def`,
  `NormedSpace.isCountablySubadditive_iff`, `NormedSpace.IsCountablySubadditive.nonneg`,
  `NormedSpace.IsCountablySubadditive.le_tsum_of_tendsto`,
  `NormedSpace.IsCountablySubadditive.le_tsum_of_hasSum`,
  `NormedSpace.IsCountablySubadditive.of_continuous_seminorm`:
  countably subadditive functionals and their basic API.
* `NormedSpace.exists_bound_of_hasSum_subadditive`,
  `NormedSpace.exists_bound_of_isCountablySubadditive`,
  `NormedSpace.exists_bound_of_isCountablySubadditive_seminorm`,
  `NormedSpace.continuous_of_isCountablySubadditive_seminorm`,
  `NormedSpace.continuous_of_hasSum_subadditive_seminorm`:
  Zabreĭko's lemma and automatic continuity of countably subadditive seminorms on real Banach
  spaces.
* `NormedSpace.thirdDualProj`, `NormedSpace.thirdDualProj_def`,
  `NormedSpace.thirdDualProj_apply`, `NormedSpace.thirdDualProj_eq_comp`,
  `NormedSpace.norm_thirdDualProj_le`,
  `NormedSpace.thirdDualProj_comp_inclusionInDoubleDual`,
  `NormedSpace.thirdDualProj_inclusionInDoubleDual_strongDual`,
  `NormedSpace.thirdDualProj_surjective`,
  `NormedSpace.norm_thirdDualProj_eq_one_of_nontrivial_dual`,
  `NormedSpace.norm_thirdDualProj_eq_one`:
  Brown's third-dual projection and its norm, section, and surjectivity properties.
* `NormedSpace.besselianConst`, `NormedSpace.besselianConst_def`,
  `NormedSpace.besselianConst_nonneg`,
  `NormedSpace.IsBesselianPairWith.besselianConst_le`,
  `NormedSpace.IsBesselianPair.isBesselianPairWith_besselianConst`,
  `NormedSpace.IsBesselianPair.besselianConst_le_iff`:
  the sharp Besselian constant on unit balls.
* `NormedSpace.not_surjective_inclusionInDoubleDual_of_hasSchurProperty`:
  infinite-dimensional Schur spaces over `RCLike 𝕜` are not reflexive.
* `NormedSpace.continuous_normSeminorm_lp_two_of_zabreiko`,
  `NormedSpace.besselianConst_lp_two_eq_one`, `NormedSpace.thirdDualProj_lp_one_witness`,
  `lp.not_surjective_inclusionInDoubleDual_one_of_schur`:
  concrete nontrivial witnesses.
-/

public section

open Filter Metric PaperLib.NormedSpace.AsymptoticConvexity Set Topology
open scoped ENNReal Pointwise

namespace NormedSpace

/-! ### 1. Countably subadditive functionals and Zabreĭko's lemma -/

section CountablySubadditive

/-- A real-valued functional `ω : E → ℝ` on a seminormed space is *countably subadditive* if it is
nonnegative and satisfies `ω s ≤ ∑' n, ω (z n)` whenever `∑ n < N, z n → s` and `ω (z n)` is
summable. The `Summable` hypothesis explicitly guards against Mathlib's totalized `tsum = 0` on
divergent series. -/
def IsCountablySubadditive {E : Type*} [SeminormedAddCommGroup E] (ω : E → ℝ) : Prop :=
  (∀ x, 0 ≤ ω x) ∧
    ∀ {z : ℕ → E} {s : E},
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, z n) atTop (𝓝 s) →
        Summable (fun n ↦ ω (z n)) → ω s ≤ ∑' n, ω (z n)

/-- Definitional formula for `NormedSpace.IsCountablySubadditive`. -/
theorem isCountablySubadditive_def {E : Type*} [SeminormedAddCommGroup E] (ω : E → ℝ) :
    IsCountablySubadditive ω =
      ((∀ x, 0 ≤ ω x) ∧
        ∀ {z : ℕ → E} {s : E},
          Tendsto (fun N ↦ ∑ n ∈ Finset.range N, z n) atTop (𝓝 s) →
            Summable (fun n ↦ ω (z n)) → ω s ≤ ∑' n, ω (z n)) := by
  rfl

/-- Characterization of `NormedSpace.IsCountablySubadditive`. -/
@[simp, grind =]
theorem isCountablySubadditive_iff {E : Type*} [SeminormedAddCommGroup E] (ω : E → ℝ) :
    IsCountablySubadditive ω ↔
      (∀ x, 0 ≤ ω x) ∧
        ∀ {z : ℕ → E} {s : E},
          Tendsto (fun N ↦ ∑ n ∈ Finset.range N, z n) atTop (𝓝 s) →
            Summable (fun n ↦ ω (z n)) → ω s ≤ ∑' n, ω (z n) :=
  Iff.rfl

/-- A countably subadditive functional is nonnegative everywhere. -/
theorem IsCountablySubadditive.nonneg {E : Type*} [SeminormedAddCommGroup E] {ω : E → ℝ}
    (h : IsCountablySubadditive ω) (x : E) : 0 ≤ ω x :=
  h.1 x

/-- Countable subadditivity applied to partial sums converging to `s`. -/
theorem IsCountablySubadditive.le_tsum_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {ω : E → ℝ} (h : IsCountablySubadditive ω) {z : ℕ → E} {s : E}
    (htend : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, z n) atTop (𝓝 s))
    (hsum : Summable (fun n ↦ ω (z n))) : ω s ≤ ∑' n, ω (z n) :=
  h.2 htend hsum

/-- Countable subadditivity applied to a `HasSum` series. -/
theorem IsCountablySubadditive.le_tsum_of_hasSum {E : Type*} [SeminormedAddCommGroup E]
    {ω : E → ℝ} (h : IsCountablySubadditive ω) {z : ℕ → E} {s : E} (hs : HasSum z s)
    (hsum : Summable (fun n ↦ ω (z n))) : ω s ≤ ∑' n, ω (z n) :=
  h.2 hs.tendsto_sum_nat hsum

/-- Every continuous seminorm is countably subadditive. -/
theorem IsCountablySubadditive.of_continuous_seminorm {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {p : Seminorm 𝕜 E} (hp : Continuous p) :
    IsCountablySubadditive (p : E → ℝ) := by
  refine ⟨fun x ↦ apply_nonneg p x, fun {z s} htend hsum ↦ ?_⟩
  have hle : ∀ N : ℕ, p (∑ n ∈ Finset.range N, z n) ≤ ∑ n ∈ Finset.range N, p (z n) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (map_add_le_add p _ _).trans (add_le_add ih le_rfl)
  exact le_of_tendsto_of_tendsto (hp.continuousAt.tendsto.comp htend) hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall hle)

end CountablySubadditive

section Zabreiko

/-- **Zabreĭko's Lemma (`HasSum` form)**: on a real Banach space, any subadditive, subhomogeneous
real functional satisfying countable subadditivity on norm-convergent series is bounded by a
nonnegative multiple of the norm. -/
theorem exists_bound_of_hasSum_subadditive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ω : E → ℝ}
    (hcs : ∀ {z : ℕ → E} {s : E}, HasSum z s → Summable (fun n ↦ ω (z n)) → ω s ≤ ∑' n, ω (z n))
    (hadd : ∀ x y : E, ω (x + y) ≤ ω x + ω y)
    (hsmul : ∀ (c : ℝ) (x : E), ω (c • x) ≤ |c| * ω x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ω x ≤ C * ‖x‖ := by
  classical
  have hzero_le : ω 0 ≤ 0 := by simpa using hsmul 0 0
  have hzero_ge : 0 ≤ ω 0 := by
    have h00 := hadd 0 0
    rw [add_zero] at h00
    linarith
  have hzero : ω 0 = 0 := le_antisymm hzero_le hzero_ge
  have hnonneg : ∀ x : E, 0 ≤ ω x := fun x ↦ by
    have h2 := hadd x (-x)
    rw [add_neg_cancel, hzero] at h2
    have hneg : ω (-x) ≤ ω x := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hsmul (-1) x
    linarith
  let A : Set E := {x : E | ω x ≤ 1}
  let F : Set E := closure A
  have hA_conv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    calc ω (a • x + b • y) ≤ ω (a • x) + ω (b • y) := hadd _ _
      _ ≤ |a| * ω x + |b| * ω y := add_le_add (hsmul a x) (hsmul b y)
      _ = a * ω x + b * ω y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hA_neg : ∀ x ∈ A, -x ∈ A := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢
    calc ω (-x) = ω ((-1 : ℝ) • x) := by rw [neg_one_smul]
      _ ≤ |(-1 : ℝ)| * ω x := hsmul (-1) x
      _ = ω x := by rw [abs_neg, abs_one, one_mul]
      _ ≤ 1 := hx
  have hF_conv : Convex ℝ F := hA_conv.closure
  have hF_neg : ∀ x ∈ F, -x ∈ F := fun x hx ↦
    map_mem_closure continuous_neg hx fun y hy ↦ hA_neg y hy
  let G : ℕ → Set E := fun n ↦ ((n : ℝ) + 1) • F
  have hG_closed : ∀ n : ℕ, IsClosed (G n) := fun n ↦
    (Homeomorph.smulOfNeZero ((n : ℝ) + 1) (by positivity)).isClosed_image.mpr isClosed_closure
  have hG_univ : ⋃ n : ℕ, G n = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (ω x)
    have hc_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmemA : ((n : ℝ) + 1)⁻¹ • x ∈ A := by
      rw [Set.mem_ofPred_eq]
      calc ω (((n : ℝ) + 1)⁻¹ • x)
          ≤ |((n : ℝ) + 1)⁻¹| * ω x := hsmul _ x
        _ = ((n : ℝ) + 1)⁻¹ * ω x := by rw [abs_of_pos (inv_pos.2 hc_pos)]
        _ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hc_pos.le)
        _ = 1 := inv_mul_cancel₀ hc_pos.ne'
    refine Set.mem_iUnion.2 ⟨n, ((n : ℝ) + 1)⁻¹ • x, subset_closure hmemA, ?_⟩
    exact smul_inv_smul₀ hc_pos.ne' x
  obtain ⟨n₀, x₀', hx₀'⟩ := nonempty_interior_of_iUnion_of_closed hG_closed hG_univ
  have hx₀'_img : x₀' ∈ ((n₀ : ℝ) + 1) • interior F := by
    rwa [← interior_smul₀ (by positivity : ((n₀ : ℝ) + 1) ≠ 0) F]
  obtain ⟨x₀, hx₀, -⟩ := Set.mem_smul_set.1 hx₀'_img
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hball_F : Metric.ball (0 : E) δ ⊆ F := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    have hy2 : x₀ + (2 : ℝ) • y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [δ] at hy
      linarith
    have hx2_F : x₀ + (2 : ℝ) • y ∈ F := interior_subset (hr_ball hy2)
    have hneg_F : -x₀ ∈ F := hF_neg x₀ (interior_subset hx₀)
    have heq : y = (1 / 2 : ℝ) • (x₀ + (2 : ℝ) • y) + (1 / 2 : ℝ) • (-x₀) := by
      rw [smul_add, smul_smul, smul_neg]
      norm_num
    rw [heq]
    exact hF_conv hx2_F hneg_F (by norm_num) (by norm_num) (by norm_num)
  have hball_bound : ∀ x ∈ Metric.ball (0 : E) δ, ω x ≤ 2 := by
    intro x hx
    have happrox : ∀ w : E, ‖w‖ < δ → ∃ z ∈ A, ‖w - z‖ < δ / 2 := fun w hw ↦ by
      have hwF : w ∈ closure A := hball_F (mem_ball_zero_iff.2 hw)
      obtain ⟨z, hzA, hzw⟩ := Metric.mem_closure_iff.1 hwF (δ / 2) (half_pos hδ_pos)
      exact ⟨z, hzA, by rwa [← dist_eq_norm]⟩
    let approx : E → E := fun w ↦
      if hw : ‖w‖ < δ then Classical.choose (happrox w hw) else 0
    let y : ℕ → E := Nat.rec x fun k yk ↦ yk - (2⁻¹ : ℝ) ^ k • approx ((2 ^ k : ℝ) • yk)
    let z : ℕ → E := fun k ↦ approx ((2 ^ k : ℝ) • y k)
    have hy0 : y 0 = x := rfl
    have hy_succ : ∀ k : ℕ, y (k + 1) = y k - (2⁻¹ : ℝ) ^ k • z k := fun _ ↦ rfl
    have hy_step : ∀ k : ℕ, ‖y k‖ < δ * (2⁻¹ : ℝ) ^ k ∧ z k ∈ A := by
      intro k
      induction k with
      | zero =>
        have hx0 : ‖y 0‖ < δ * (2⁻¹ : ℝ) ^ 0 := by
          simpa [hy0] using mem_ball_zero_iff.1 hx
        have hw0 : ‖(2 ^ 0 : ℝ) • y 0‖ < δ := by simpa using hx0
        have hz0 : z 0 ∈ A := by
          dsimp only [z, approx]
          rw [dite_eq_left hw0]
          exact (Classical.choose_spec (happrox _ hw0)).1
        exact ⟨hx0, hz0⟩
      | succ k ih =>
        have hwk : ‖(2 ^ k : ℝ) • y k‖ < δ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (2 ^ k : ℝ) * ‖y k‖ < (2 ^ k : ℝ) * (δ * (2⁻¹ : ℝ) ^ k) :=
                mul_lt_mul_of_pos_left ih.1 (by positivity)
            _ = δ * ((2 : ℝ) * 2⁻¹) ^ k := by rw [mul_pow]; ring
            _ = δ := by norm_num
        have hdist_k : ‖(2 ^ k : ℝ) • y k - z k‖ < δ / 2 := by
          dsimp only [z, approx]
          rw [dite_eq_left hwk]
          exact (Classical.choose_spec (happrox _ hwk)).2
        have hyk1_eq : y (k + 1) = (2⁻¹ : ℝ) ^ k • ((2 ^ k : ℝ) • y k - z k) := by
          rw [hy_succ, smul_sub, smul_smul, ← mul_pow]
          norm_num
        have hyk1_norm : ‖y (k + 1)‖ < δ * (2⁻¹ : ℝ) ^ (k + 1) := by
          rw [hyk1_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (2⁻¹ : ℝ) ^ k * ‖(2 ^ k : ℝ) • y k - z k‖
              < (2⁻¹ : ℝ) ^ k * (δ / 2) := mul_lt_mul_of_pos_left hdist_k (by positivity)
            _ = δ * (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        have hwk1 : ‖(2 ^ (k + 1) : ℝ) • y (k + 1)‖ < δ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (2 ^ (k + 1) : ℝ) * ‖y (k + 1)‖
              < (2 ^ (k + 1) : ℝ) * (δ * (2⁻¹ : ℝ) ^ (k + 1)) :=
                mul_lt_mul_of_pos_left hyk1_norm (by positivity)
            _ = δ * ((2 : ℝ) * 2⁻¹) ^ (k + 1) := by rw [mul_pow]; ring
            _ = δ := by norm_num
        have hzk1 : z (k + 1) ∈ A := by
          dsimp only [z, approx]
          rw [dite_eq_left hwk1]
          exact (Classical.choose_spec (happrox _ hwk1)).1
        exact ⟨hyk1_norm, hzk1⟩
    let u : ℕ → E := fun k ↦ (2⁻¹ : ℝ) ^ k • z k
    have hu_eq : ∀ k : ℕ, u k = y k - y (k + 1) := fun k ↦ by
      rw [hy_succ]; abel
    have hsum_range : ∀ N : ℕ, ∑ k ∈ Finset.range N, u k = x - y N := fun N ↦ by
      simp_rw [hu_eq]
      rw [Finset.sum_range_sub' y N, hy0]
    have hy_tend_zero : Tendsto y atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hy_step k).1.le) ?_
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := δ)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num))
    have htend_u : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u k) atTop (𝓝 x) := by
      simp_rw [hsum_range]
      simpa only [sub_zero] using tendsto_const_nhds.sub hy_tend_zero
    have hgeom : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hnorm_u_le : ∀ k : ℕ, ‖u k‖ ≤ (3 * δ / 2) * (2⁻¹ : ℝ) ^ k := fun k ↦ by
      rw [hu_eq]
      calc ‖y k - y (k + 1)‖ ≤ ‖y k‖ + ‖y (k + 1)‖ := norm_sub_le _ _
        _ ≤ δ * (2⁻¹ : ℝ) ^ k + δ * (2⁻¹ : ℝ) ^ (k + 1) :=
            add_le_add (hy_step k).1.le (hy_step (k + 1)).1.le
        _ = (3 * δ / 2) * (2⁻¹ : ℝ) ^ k := by rw [pow_succ]; ring
    have hsum_u : Summable u :=
      Summable.of_norm ((hgeom.mul_left (3 * δ / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        hnorm_u_le)
    have htsum_u_eq : ∑' k, u k = x :=
      tendsto_nhds_unique hsum_u.hasSum.tendsto_sum_nat htend_u
    have hhas_u : HasSum u x := htsum_u_eq ▸ hsum_u.hasSum
    have hω_u_le : ∀ k : ℕ, ω (u k) ≤ (2⁻¹ : ℝ) ^ k := fun k ↦ by
      calc ω ((2⁻¹ : ℝ) ^ k • z k)
          ≤ |(2⁻¹ : ℝ) ^ k| * ω (z k) := hsmul _ (z k)
        _ = (2⁻¹ : ℝ) ^ k * ω (z k) := by rw [abs_of_nonneg (by positivity)]
        _ ≤ (2⁻¹ : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left (hy_step k).2 (by positivity)
        _ = (2⁻¹ : ℝ) ^ k := mul_one _
    have hsum_ωu : Summable (fun k ↦ ω (u k)) :=
      hgeom.of_nonneg_of_le (fun _ ↦ hnonneg _) hω_u_le
    calc ω x ≤ ∑' k, ω (u k) := hcs hhas_u hsum_ωu
      _ ≤ ∑' k, (2⁻¹ : ℝ) ^ k := hsum_ωu.tsum_le_tsum hω_u_le hgeom
      _ = (1 - (2⁻¹ : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  refine ⟨4 / δ, by positivity, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simpa only [norm_zero, mul_zero] using hzero_le
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    let t : ℝ := δ / (2 * ‖x‖)
    have ht_pos : 0 < t := by positivity
    have htx_ball : t • x ∈ Metric.ball (0 : E) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖x‖ = δ / 2 := by dsimp only [t]; field_simp [hx_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have htx_le : ω (t • x) ≤ 2 := hball_bound (t • x) htx_ball
    calc ω x = ω (t⁻¹ • (t • x)) := by rw [inv_smul_smul₀ ht_pos.ne']
      _ ≤ |t⁻¹| * ω (t • x) := hsmul t⁻¹ (t • x)
      _ = t⁻¹ * ω (t • x) := by rw [abs_of_pos (inv_pos.2 ht_pos)]
      _ ≤ t⁻¹ * 2 := mul_le_mul_of_nonneg_left htx_le (inv_pos.2 ht_pos).le
      _ = (4 / δ) * ‖x‖ := by dsimp only [t]; field_simp [hδ_pos.ne']; ring

/-- **Zabreĭko's Lemma (`IsCountablySubadditive` form)**: on a real Banach space, any subadditive,
subhomogeneous countably subadditive functional is bounded by a nonnegative multiple of the norm. -/
theorem exists_bound_of_isCountablySubadditive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ω : E → ℝ} (hcs : IsCountablySubadditive ω)
    (hadd : ∀ x y : E, ω (x + y) ≤ ω x + ω y)
    (hsmul : ∀ (c : ℝ) (x : E), ω (c • x) ≤ |c| * ω x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ω x ≤ C * ‖x‖ :=
  exists_bound_of_hasSum_subadditive (fun hs hsum ↦ hcs.le_tsum_of_hasSum hs hsum) hadd hsmul

/-- On a real Banach space, every countably subadditive seminorm `p` is bounded above by a
nonnegative multiple of the norm. -/
theorem exists_bound_of_isCountablySubadditive_seminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : Seminorm ℝ E}
    (hp : IsCountablySubadditive (p : E → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, p x ≤ C * ‖x‖ :=
  exists_bound_of_isCountablySubadditive hp (fun x y ↦ map_add_le_add p x y)
    (fun c x ↦ by simpa only [Real.norm_eq_abs] using (map_smul_eq_mul p c x).le)

/-- On a real Banach space, every seminorm `p` that is countably subadditive on `HasSum` series is
continuous. -/
theorem continuous_of_hasSum_subadditive_seminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : Seminorm ℝ E}
    (hp : ∀ {z : ℕ → E} {s : E},
      HasSum z s → Summable (fun n ↦ p (z n)) → p s ≤ ∑' n, p (z n)) :
    Continuous p := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_hasSum_subadditive hp (fun x y ↦ map_add_le_add p x y)
    (fun c x ↦ by simpa only [Real.norm_eq_abs] using (map_smul_eq_mul p c x).le)
  have hmem : p.ball 0 1 ∈ 𝓝 (0 : E) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.2 (by linarith : 0 < C + 1)))
      fun x hx ↦ by
        rw [Seminorm.mem_ball_zero]
        rw [mem_ball_zero_iff] at hx
        calc p x ≤ C * ‖x‖ := hC x
          _ ≤ C * (C + 1)⁻¹ := mul_le_mul_of_nonneg_left hx.le hC0
          _ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  exact p.continuous hmem

/-- **Automatic continuity of countably subadditive seminorms (Zabreĭko)**: every countably
subadditive seminorm on a real Banach space is continuous. -/
theorem continuous_of_isCountablySubadditive_seminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : Seminorm ℝ E}
    (hp : IsCountablySubadditive (p : E → ℝ)) :
    Continuous p :=
  continuous_of_hasSum_subadditive_seminorm fun hs hsum ↦ hp.le_tsum_of_hasSum hs hsum

end Zabreiko

/-! ### 2. Brown's 1976 third-dual projection -/

section ThirdDualProjection

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Brown's 1976 third-dual projection**: precomposition by the canonical bidual inclusion
`inclusionInDoubleDual 𝕜 E : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`, yielding a norm-at-most-`1`
continuous linear projection from the third dual `StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))`
onto `StrongDual 𝕜 E`. -/
noncomputable def thirdDualProj :
    StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) →L[𝕜] StrongDual 𝕜 E :=
  ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E)

/-- Definitional formula for `NormedSpace.thirdDualProj`. -/
theorem thirdDualProj_def :
    thirdDualProj 𝕜 E = ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E) := by
  rfl

/-- Evaluation formula for `NormedSpace.thirdDualProj`. -/
@[simp]
theorem thirdDualProj_apply (Φ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) (x : E) :
    thirdDualProj 𝕜 E Φ x = Φ (inclusionInDoubleDual 𝕜 E x) := by
  rfl

/-- Composition formula for `NormedSpace.thirdDualProj`. -/
theorem thirdDualProj_eq_comp (Φ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :
    thirdDualProj 𝕜 E Φ = Φ.comp (inclusionInDoubleDual 𝕜 E) := by
  rfl

/-- Brown's third-dual projection has operator norm at most `1`. -/
theorem norm_thirdDualProj_le : ‖thirdDualProj 𝕜 E‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ ?_
  rw [one_mul, thirdDualProj_eq_comp]
  calc ‖Φ.comp (inclusionInDoubleDual 𝕜 E)‖
      ≤ ‖Φ‖ * ‖inclusionInDoubleDual 𝕜 E‖ := Φ.opNorm_comp_le _
    _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left (inclusionInDoubleDual_norm_le 𝕜 E) (norm_nonneg Φ)
    _ = ‖Φ‖ := mul_one _

/-- Precomposing `thirdDualProj 𝕜 E` with the canonical bidual inclusion of `StrongDual 𝕜 E`
yields the identity on `StrongDual 𝕜 E`. -/
theorem thirdDualProj_comp_inclusionInDoubleDual :
    (thirdDualProj 𝕜 E).comp (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)) =
      ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E) := by
  ext xStar x
  rfl

/-- `thirdDualProj 𝕜 E` is a left inverse to `inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)`. -/
@[simp]
theorem thirdDualProj_inclusionInDoubleDual_strongDual (xStar : StrongDual 𝕜 E) :
    thirdDualProj 𝕜 E (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E) xStar) = xStar := by
  ext x
  rfl

/-- `thirdDualProj 𝕜 E` is surjective onto `StrongDual 𝕜 E`. -/
theorem thirdDualProj_surjective : Function.Surjective (thirdDualProj 𝕜 E) := fun xStar ↦
  ⟨inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E) xStar,
    thirdDualProj_inclusionInDoubleDual_strongDual 𝕜 E xStar⟩

/-- Whenever `StrongDual 𝕜 E` is nontrivial, `thirdDualProj 𝕜 E` has operator norm equal to `1`. -/
theorem norm_thirdDualProj_eq_one_of_nontrivial_dual [Nontrivial (StrongDual 𝕜 E)] :
    ‖thirdDualProj 𝕜 E‖ = 1 := by
  refine le_antisymm (norm_thirdDualProj_le 𝕜 E) ?_
  have hid : ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)‖ = 1 :=
    ContinuousLinearMap.norm_id
  calc (1 : ℝ) = ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)‖ := hid.symm
    _ = ‖(thirdDualProj 𝕜 E).comp (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E))‖ := by
        rw [thirdDualProj_comp_inclusionInDoubleDual]
    _ ≤ ‖thirdDualProj 𝕜 E‖ * ‖inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)‖ :=
        (thirdDualProj 𝕜 E).opNorm_comp_le _
    _ ≤ ‖thirdDualProj 𝕜 E‖ * 1 :=
        mul_le_mul_of_nonneg_left (inclusionInDoubleDual_norm_le 𝕜 (StrongDual 𝕜 E))
          (norm_nonneg (thirdDualProj 𝕜 E))
    _ = ‖thirdDualProj 𝕜 E‖ := mul_one _

end ThirdDualProjection

section ThirdDualProjectionRCLike

/-- Over `ℝ` or `ℂ`, for any nontrivial normed space `E`, Brown's third-dual projection has
operator norm `1`. -/
theorem norm_thirdDualProj_eq_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] :
    ‖thirdDualProj 𝕜 E‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨g, _, hgx⟩ := exists_dual_vector'' 𝕜 x
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hnx : (‖x‖ : 𝕜) = 0 := by simpa only [hg0, zero_apply] using hgx.symm
    exact hx (norm_eq_zero.mp (by exact_mod_cast hnx))
  have : Nontrivial (StrongDual 𝕜 E) := ⟨⟨g, 0, hg_ne⟩⟩
  exact norm_thirdDualProj_eq_one_of_nontrivial_dual 𝕜 E

end ThirdDualProjectionRCLike

/-! ### 3. Sharp Besselian constant on unit balls -/

section BesselianConstant

/-- The sharp *Besselian constant* of a pair `(a, bDual)` in `E × StrongDual 𝕜 E`, defined as the
supremum of `∑' n, ‖bDual n x‖ * ‖yDual (a n)‖` over `x` in the closed unit ball of `E` and
`yDual` in the closed unit ball of `StrongDual 𝕜 E`. -/
noncomputable def besselianConst (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1,
    ∃ yDual ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1,
      r = ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖}

/-- Definitional formula for `NormedSpace.besselianConst`. -/
theorem besselianConst_def (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) :
    besselianConst 𝕜 a bDual =
      sSup {r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1,
        ∃ yDual ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1,
          r = ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖} := by
  rfl

/-- `besselianConst` is always nonnegative (even without knowing summability, since `0` lies in
the set and `Real.sSup` vanishes on unbounded sets). -/
theorem besselianConst_nonneg (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) :
    0 ≤ besselianConst 𝕜 a bDual := by
  let S : Set ℝ := {r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1,
    ∃ yDual ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1,
      r = ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖}
  change 0 ≤ sSup S
  by_cases hbdd : BddAbove S
  · refine le_csSup hbdd ?_
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, 0, Metric.mem_closedBall_self zero_le_one,
      ?_⟩
    simp only [map_zero, norm_zero, zero_mul, tsum_zero]
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Any nonnegative quantitative Besselian constant `A` for `(a, bDual)` bounds
`besselianConst 𝕜 a bDual` from above. -/
theorem IsBesselianPairWith.besselianConst_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    {A : ℝ} (h : IsBesselianPairWith 𝕜 a bDual A) (hA : 0 ≤ A) :
    besselianConst 𝕜 a bDual ≤ A := by
  rw [besselianConst_def]
  refine csSup_le ?_ ?_
  · refine ⟨0, 0, Metric.mem_closedBall_self zero_le_one, 0,
      Metric.mem_closedBall_self zero_le_one, ?_⟩
    simp only [map_zero, norm_zero, zero_mul, tsum_zero]
  · rintro r ⟨x, hx, yDual, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hx hy
    calc ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖
        ≤ A * ‖x‖ * ‖yDual‖ := h.tsum_le x yDual
      _ ≤ A * 1 * 1 := by gcongr
      _ = A := by ring

/-- Over `ℝ` or `ℂ`, every Besselian pair `(a, bDual)` is quantitatively Besselian with sharp
constant `besselianConst 𝕜 a bDual`. -/
theorem IsBesselianPair.isBesselianPairWith_besselianConst {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (h : IsBesselianPair 𝕜 a bDual) :
    IsBesselianPairWith 𝕜 a bDual (besselianConst 𝕜 a bDual) := by
  obtain ⟨A, hA_pos, hA⟩ := isBesselianPair_iff.1 h
  let S : Set ℝ := {r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1,
    ∃ yDual ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1,
      r = ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖}
  have hbdd : BddAbove S := by
    refine ⟨A, ?_⟩
    rintro r ⟨x, hx, yDual, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hx hy
    calc ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖
        ≤ A * ‖x‖ * ‖yDual‖ := hA.tsum_le x yDual
      _ ≤ A * 1 * 1 := by gcongr
      _ = A := by ring
  rw [isBesselianPairWith_iff]
  intro x yDual
  refine ⟨hA.summable x yDual, ?_⟩
  rcases (norm_nonneg x).eq_or_lt with hx0 | hx_pos
  · have hzero : ∀ n : ℕ, ‖bDual n x‖ * ‖yDual (a n)‖ = 0 := fun n ↦ by
      have hle : ‖bDual n x‖ ≤ ‖bDual n‖ * ‖x‖ := (bDual n).le_opNorm x
      rw [← hx0, mul_zero] at hle
      have hbn : ‖bDual n x‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [hbn, zero_mul]
    simp_rw [hzero]
    rw [tsum_zero, ← hx0, mul_zero, zero_mul]
  rcases (norm_nonneg yDual).eq_or_lt with hy0 | hy_pos
  · have hzero : ∀ n : ℕ, ‖bDual n x‖ * ‖yDual (a n)‖ = 0 := fun n ↦ by
      have hle : ‖yDual (a n)‖ ≤ ‖yDual‖ * ‖a n‖ := yDual.le_opNorm (a n)
      rw [← hy0, zero_mul] at hle
      have hyn : ‖yDual (a n)‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [hyn, mul_zero]
    simp_rw [hzero]
    rw [tsum_zero, ← hy0, mul_zero]
  let u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  let v : StrongDual 𝕜 E := ((‖yDual‖⁻¹ : ℝ) : 𝕜) • yDual
  have hu_ball : u ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.2 hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hv_ball : v ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.2 hy_pos), inv_mul_cancel₀ hy_pos.ne']
  have hmem : ∑' n, ‖bDual n u‖ * ‖v (a n)‖ ∈ S :=
    ⟨u, hu_ball, v, hv_ball, rfl⟩
  have hsup : ∑' n, ‖bDual n u‖ * ‖v (a n)‖ ≤ besselianConst 𝕜 a bDual := by
    rw [besselianConst_def]
    exact le_csSup hbdd hmem
  have hterm : ∀ n : ℕ,
      ‖bDual n u‖ * ‖v (a n)‖ = (‖x‖⁻¹ * ‖yDual‖⁻¹) * (‖bDual n x‖ * ‖yDual (a n)‖) := fun n ↦ by
    dsimp only [u, v]
    rw [map_smul, smul_apply, norm_smul, norm_smul, RCLike.norm_ofReal,
      RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hx_pos), abs_of_pos (inv_pos.2 hy_pos)]
    ring
  simp_rw [hterm, tsum_mul_left] at hsup
  have hxy_pos : 0 < ‖x‖ * ‖yDual‖ := mul_pos hx_pos hy_pos
  calc ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖
      = (‖x‖ * ‖yDual‖) * ((‖x‖⁻¹ * ‖yDual‖⁻¹) * ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖) := by
          field_simp [hx_pos.ne', hy_pos.ne']
    _ ≤ (‖x‖ * ‖yDual‖) * besselianConst 𝕜 a bDual :=
        mul_le_mul_of_nonneg_left hsup hxy_pos.le
    _ = besselianConst 𝕜 a bDual * ‖x‖ * ‖yDual‖ := by ring

/-- For a Besselian pair `(a, bDual)` over `ℝ` or `ℂ` and any nonnegative constant `A`,
`besselianConst 𝕜 a bDual ≤ A` if and only if `IsBesselianPairWith 𝕜 a bDual A`. -/
theorem IsBesselianPair.besselianConst_le_iff {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (h : IsBesselianPair 𝕜 a bDual) {A : ℝ} (hA : 0 ≤ A) :
    besselianConst 𝕜 a bDual ≤ A ↔ IsBesselianPairWith 𝕜 a bDual A :=
  ⟨fun hle ↦ h.isBesselianPairWith_besselianConst.mono hle, fun hw ↦ hw.besselianConst_le hA⟩

end BesselianConstant

/-! ### 4. Infinite-dimensional Schur spaces are not reflexive -/

section SchurNotReflexive

/-- **Non-reflexivity of infinite-dimensional Schur spaces**: over `ℝ` or `ℂ`, an
infinite-dimensional normed space with the Schur property cannot be reflexive. -/
theorem not_surjective_inclusionInDoubleDual_of_hasSchurProperty {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasSchurProperty 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  classical
  intro href
  have hstep : ∀ s : Finset E, ∃ g : E, ‖g‖ = 1 ∧ ∀ y ∈ s, (1 / 2 : ℝ) ≤ ‖g - y‖ := by
    intro s
    let M : Submodule 𝕜 E := Submodule.span 𝕜 (s : Set E)
    have hfinM : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 s.finite_toSet
    have hclosedM : IsClosed (M : Set E) := M.isClosed_of_finiteDimensional
    have hne_top : M ≠ ⊤ := fun htop ↦
      hinf (FiniteDimensional.of_surjective (Submodule.subtype M)
        (LinearMap.range_eq_top.1 (by simp [htop])))
    have hex : ∃ g : E, g ∉ M := by
      by_contra! h
      exact hne_top (eq_top_iff.2 fun g _ ↦ h g)
    obtain ⟨g, -, hg_norm, hg_sep⟩ :=
      riesz_lemma_of_lt_one hclosedM hex (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨g, hg_norm, fun y hy ↦ hg_sep y (Submodule.subset_span hy)⟩
  choose step hstep_norm hstep_sep using hstep
  let P : ℕ → Finset E := Nat.rec ∅ fun _ s ↦ insert (step s) s
  let x : ℕ → E := fun n ↦ step (P n)
  have hP_succ (n : ℕ) : P (n + 1) = insert (x n) (P n) := rfl
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
    rw [hP_succ]; exact Finset.subset_insert _ _
  have hx_norm (n : ℕ) : ‖x n‖ = 1 := hstep_norm (P n)
  have hx_sep {m n : ℕ} (hmn : m < n) : (1 / 2 : ℝ) ≤ ‖x n - x m‖ :=
    hstep_sep (P n) (x m) (hP_mono hmn (by rw [hP_succ]; exact Finset.mem_insert_self _ _))
  have hK : IsCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall href 0 1
  have hseq : IsSeqCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  obtain ⟨_, ⟨x₀, -, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (fun n ↦ Set.mem_image_of_mem (toWeakSpace 𝕜 E)
      (mem_closedBall_zero_iff.2 (hx_norm n).le))
  have hnorm_lim : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 x₀) :=
    HasSchurProperty.tendsto_of_tendsto_toWeakSpace hlim
  have hcauchy : CauchySeq (fun n ↦ x (φ n)) := hnorm_lim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy (1 / 2) (by norm_num)
  have hdist_lt : dist (x (φ (N + 1))) (x (φ N)) < 1 / 2 :=
    hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at hdist_lt
  linarith [hx_sep (hφ (Nat.lt_succ_self N))]

end SchurNotReflexive

/-! ### 5. Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete Zabreĭko witness on the nontrivial infinite-dimensional Banach space
`lp (fun _ : ℕ ↦ ℝ) 2`: the $\ell^2$ norm seminorm is countably subadditive directly from finite
triangle inequalities, hence continuous by `continuous_of_isCountablySubadditive_seminorm`. -/
theorem continuous_normSeminorm_lp_two_of_zabreiko :
    Continuous (normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  refine continuous_of_isCountablySubadditive_seminorm ?_
  refine ⟨fun x ↦ norm_nonneg x, fun {z s} htend hsum ↦ ?_⟩
  have hle : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, z n‖ ≤ ∑ n ∈ Finset.range N, ‖z n‖ := fun N ↦
    norm_sum_le (Finset.range N) z
  exact le_of_tendsto_of_tendsto htend.norm hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hle)

/-- Concrete Besselian-constant witness: for the canonical orthonormal frame on
`lp (fun _ : ℕ ↦ 𝕜) 2`, `besselianConst` equals `1`. -/
theorem besselianConst_lp_two_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    besselianConst 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) = 1 := by
  let a : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜)
  let bDual : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n
  have hpair := isBesselianPairWith_lp_two 𝕜
  have hle : besselianConst 𝕜 a bDual ≤ 1 := hpair.besselianConst_le zero_le_one
  have hge : 1 ≤ besselianConst 𝕜 a bDual := by
    let e0 : lp (fun _ : ℕ ↦ 𝕜) 2 := a 0
    let f0 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := bDual 0
    have he0_norm : ‖e0‖ = 1 := by
      simpa only [e0, a, norm_one] using lp.norm_single (E := fun _ : ℕ ↦ 𝕜) (p := 2)
        (by norm_num) 0 (1 : 𝕜)
    have hf0_norm : ‖f0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x 0
    have hbdd : BddAbove {r : ℝ | ∃ x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 1,
        ∃ yDual ∈ Metric.closedBall (0 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) 1,
          r = ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖} := by
      refine ⟨1, ?_⟩
      rintro r ⟨x, hx, yDual, hy, rfl⟩
      rw [mem_closedBall_zero_iff] at hx hy
      calc ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖
          ≤ 1 * ‖x‖ * ‖yDual‖ := hpair.tsum_le x yDual
        _ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    have hval : ∑' n, ‖bDual n e0‖ * ‖f0 (a n)‖ = 1 := by
      have hterm : ∀ n : ℕ, ‖bDual n e0‖ * ‖f0 (a n)‖ = if n = 0 then (1 : ℝ) else 0 := fun n ↦ by
        by_cases hn : n = 0
        · subst hn
          simp [bDual, a, e0, f0, lp.evalCLM_apply]
        · have hzero : bDual n e0 = 0 := by
            simp only [bDual, e0, a, lp.evalCLM_apply]
            exact lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) (2 : ℝ≥0∞) 0 (1 : 𝕜) hn
          simp [hn, hzero]
      simp_rw [hterm]
      exact tsum_ite_eq 0 1
    rw [besselianConst_def]
    refine le_trans hval.symm.le (le_csSup hbdd ?_)
    exact ⟨e0, mem_closedBall_zero_iff.2 he0_norm.le,
      f0, mem_closedBall_zero_iff.2 hf0_norm, rfl⟩
  exact le_antisymm hle hge

/-- Concrete third-dual projection witness on the nontrivial Banach space `lp (fun _ : ℕ ↦ ℝ) 1`:
`thirdDualProj` has norm `1`, fixes the canonical nonzero coordinate functional
`lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0`, and is surjective yet not injective. -/
theorem thirdDualProj_lp_one_witness :
    ‖thirdDualProj ℝ (lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 ∧
      Function.Surjective (thirdDualProj ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 ≠ 0 ∧
      thirdDualProj ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
        (inclusionInDoubleDual ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
          (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0)) =
        lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 ∧
      ¬ Function.Injective (thirdDualProj ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := by
    refine ⟨⟨lp.single 1 0 (1 : ℝ), 0, fun h0 ↦ ?_⟩⟩
    have h00 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ x 0) h0
    simp at h00
  have hxStar_ne : lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 ≠ 0 := by
    intro h0
    have h1 : lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 (lp.single 1 0 (1 : ℝ)) = 0 := by simp [h0]
    simp at h1
  refine ⟨norm_thirdDualProj_eq_one, thirdDualProj_surjective ℝ _, hxStar_ne,
    thirdDualProj_inclusionInDoubleDual_strongDual ℝ _ _, fun hinj ↦ ?_⟩
  have hnot_surj : ¬ Function.Surjective (inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
    have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun _ ↦
      Module.Finite.not_linearIndependent_of_infinite _
        (lp.linearIndependent_single_one (𝕜 := ℝ) (ι := ℕ) (p := 1))
    exact not_surjective_inclusionInDoubleDual_of_hasSchurProperty hinf
  let M : Submodule ℝ (StrongDual ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) :=
    LinearMap.range (inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).toLinearMap
  have hrange_ne : M ≠ ⊤ := fun htop ↦ hnot_surj (LinearMap.range_eq_top.1 htop)
  obtain ⟨ψ, hψ_not⟩ :
      ∃ ψ : StrongDual ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)), ψ ∉ M := by
    by_contra! h
    exact hrange_ne (eq_top_iff.2 fun ψ _ ↦ h ψ)
  have hclosed : IsClosed (M : Set (StrongDual ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))) := by
    have heq : (M : Set (StrongDual ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))) =
        Set.range (inclusionInDoubleDualLi ℝ (E := lp (fun _ : ℕ ↦ ℝ) 1)) := rfl
    rw [heq]
    exact (inclusionInDoubleDualLi ℝ (E := lp (fun _ : ℕ ↦ ℝ) 1)).isometry.isClosedEmbedding
      |>.isClosed_range
  obtain ⟨Φ, u, hΦψ, hΦM⟩ :=
    geometric_hahn_banach_point_closed M.convex hclosed hψ_not
  have hu_neg : u < 0 := by simpa only [map_zero] using hΦM 0 M.zero_mem
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ by
    simp only [h0, zero_apply] at hΦψ
    linarith
  have hΦ_ker : ∀ y ∈ M, Φ y = 0 := fun y hy ↦ by
    by_contra hy0
    have hlt := hΦM (((u - 1) / Φ y) • y) (M.smul_mem _ hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy0] at hlt
    linarith
  have hproj_zero : thirdDualProj ℝ (lp (fun _ : ℕ ↦ ℝ) 1) Φ = 0 := by
    ext x
    rw [thirdDualProj_apply, zero_apply]
    exact hΦ_ker _ ⟨x, rfl⟩
  exact hΦ_ne (hinj (hproj_zero.trans (map_zero _).symm))

end Witnesses

end NormedSpace

section LpWitnesses

open NormedSpace

/-- **Non-reflexivity of `ℓ¹(ℕ; 𝕜)` via the Schur property**: for `𝕜 = ℝ` or `ℂ`, the canonical
inclusion of `lp (fun _ : ℕ ↦ 𝕜) 1` into its double dual is not surjective. -/
theorem lp.not_surjective_inclusionInDoubleDual_one_of_schur (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Function.Surjective (inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) := by
  have hinf : ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := fun _ ↦
    Module.Finite.not_linearIndependent_of_infinite _
      (lp.linearIndependent_single_one (𝕜 := 𝕜) (ι := ℕ) (p := 1))
  exact not_surjective_inclusionInDoubleDual_of_hasSchurProperty hinf

end LpWitnesses
