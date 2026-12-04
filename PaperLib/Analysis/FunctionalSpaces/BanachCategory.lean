module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Baire Category Theorems in Banach Spaces

This module formalizes three classical pillars of Baire category theory in Banach spaces (Folland,
*Real Analysis*, Ch. 5; Rudin, *Real and Complex Analysis*, Ch. 5; Lax, *Functional Analysis*):

1. **Condensation of singularities** (`ContinuousLinearMap.eventually_residual_not_bddAbove`,
   `ContinuousLinearMap.exists_forall_not_bddAbove`): given a doubly-indexed family of continuous
   linear operators $T_{j,k} : X \to Y$ on a Banach space $X$ such that for each $k$ there exists
   some $x$ with $\sup_j \|T_{j,k} x\| = \infty$, the set of points $x \in X$ at which
   $\sup_j \|T_{j,k} x\| = \infty$ simultaneously for *all* $k$ is residual (hence dense and
   nonempty).
2. **Joint continuity of separately continuous bilinear maps**
   (`LinearMap.exists_bound_of_separately_continuous`,
   `LinearMap.continuous₂_of_separately_continuous`): every separately continuous bilinear map
   $B : X \times Y \to Z$ on normed spaces with $Y$ complete is bounded and jointly continuous.
3. **Banach–Mazurkiewicz theorem** (`ContinuousMap.isNowhereDense_pointwiseLipSet`,
   `ContinuousMap.nowhere_differentiable_mem_residual`,
   `ContinuousMap.exists_dense_isGδ_nowhere_differentiable`): in the Banach space
   $C([0,1], \mathbb{R})$ with the supremum norm, each set $E_n$ of functions satisfying a
   Lipschitz bound with constant $n$ at some point $t \in [0,1]$ is closed and nowhere dense;
   consequently, the set of nowhere differentiable continuous functions on $[0,1]$ is residual
   (contains a dense $G_\delta$ set) and nonempty.

## Main declarations

* `ContinuousLinearMap.eventually_residual_not_bddAbove`,
  `ContinuousLinearMap.dense_forall_not_bddAbove`,
  `ContinuousLinearMap.exists_forall_not_bddAbove`: condensation of singularities.
* `LinearMap.exists_bound_of_separately_continuous`,
  `LinearMap.continuous₂_of_separately_continuous`: Banach–Steinhaus joint continuity of separately
  continuous bilinear maps.
* `ContinuousMap.pointwiseLipSet`, `ContinuousMap.pointwiseLipSet_def`,
  `ContinuousMap.mem_pointwiseLipSet_iff`: sets of continuous functions on $[0,1]$ with a pointwise
  Lipschitz bound of slope $n$.
* `ContinuousMap.isClosed_pointwiseLipSet`, `ContinuousMap.isNowhereDense_pointwiseLipSet`,
  `ContinuousMap.exists_open_disjoint_pointwiseLipSet`: closedness and nowhere-denseness of
  `pointwiseLipSet n`.
* `ContinuousMap.nowhere_differentiable_mem_residual`,
  `ContinuousMap.exists_dense_isGδ_nowhere_differentiable`,
  `ContinuousMap.exists_nowhere_differentiable`: Banach–Mazurkiewicz theorem.
-/

public section

open Filter Topology

/-! ### Condensation of singularities -/

namespace ContinuousLinearMap

/-- **Condensation of singularities (residual form).** Let `X` be a normed space over a
nontrivially normed field `𝕜`, `Y` a seminormed `𝕜`-space, and `T : ℕ → ℕ → X →L[𝕜] Y` a
doubly-indexed family of bounded linear operators. If for every `k : ℕ` there exists `x : X` such
that `{‖T j k x‖ | j : ℕ}` is unbounded, then the set of `x : X` for which `{‖T j k x‖ | j : ℕ}`
is unbounded for *all* `k : ℕ` simultaneously is residual in `X`. -/
theorem eventually_residual_not_bddAbove
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : ℕ → ℕ → X →L[𝕜] Y)
    (h : ∀ k : ℕ, ∃ x : X, ¬ BddAbove (Set.range fun j ↦ ‖T j k x‖)) :
    ∀ᶠ x in residual X, ∀ k : ℕ, ¬ BddAbove (Set.range fun j ↦ ‖T j k x‖) := by
  rw [eventually_countable_forall]
  intro k
  obtain ⟨v, hv⟩ := h k
  have h_all_n : ∀ᶠ x in residual X, ∀ n : ℕ, ∃ j : ℕ, (n : ℝ) < ‖T j k x‖ := by
    rw [eventually_countable_forall]
    intro n
    refine residual_of_dense_open ?_ ?_
    · have h_eq : {x : X | ∃ j : ℕ, (n : ℝ) < ‖T j k x‖} =
          ⋃ j : ℕ, {x : X | (n : ℝ) < ‖T j k x‖} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [h_eq]
      exact isOpen_iUnion fun j ↦ isOpen_lt continuous_const (T j k).continuous.norm
    · rw [Metric.dense_iff]
      intro x₀ r hr
      by_contra hempty
      have hball : ∀ y ∈ Metric.ball x₀ r, ∀ j, ‖T j k y‖ ≤ n := by
        intro y hy j
        by_contra! hgt
        exact hempty ⟨y, hy, j, hgt⟩
      have hpos : 0 < r / (‖v‖ + 1) := div_pos hr (by positivity)
      obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt 𝕜 hpos
      have hcv : ‖c • v‖ < r := by
        rw [norm_smul]
        have h1 : ‖c‖ * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity)).mp hc_lt
        nlinarith [norm_nonneg v]
      have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
      have hx₀_cv : x₀ + c • v ∈ Metric.ball x₀ r := by
        simpa [Metric.mem_ball] using hcv
      have hbound : ∀ j, ‖T j k (c • v)‖ ≤ 2 * n := by
        intro j
        have h1 : ‖T j k (x₀ + c • v)‖ ≤ n := hball (x₀ + c • v) hx₀_cv j
        have h2 : ‖T j k x₀‖ ≤ n := hball x₀ hx₀ j
        have h3 : T j k (c • v) = T j k (x₀ + c • v) - T j k x₀ := by
          rw [map_add, add_sub_cancel_left]
        rw [h3]
        linarith [norm_sub_le (T j k (x₀ + c • v)) (T j k x₀)]
      refine hv ⟨(2 * n) / ‖c‖, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hj := hbound j
      rw [map_smul, norm_smul] at hj
      exact (le_div_iff₀' hc_pos).mpr hj
  filter_upwards [h_all_n] with x hx hbdd
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨j, hj⟩ := hx n
  linarith [hC ⟨j, rfl⟩]

/-- **Condensation of singularities (density form).** On a Banach space `X`, under the hypotheses
of `eventually_residual_not_bddAbove`, the set of points `x : X` at which every family
`{‖T j k x‖ | j : ℕ}` is simultaneously unbounded is dense in `X`. -/
theorem dense_forall_not_bddAbove
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : ℕ → ℕ → X →L[𝕜] Y)
    (h : ∀ k : ℕ, ∃ x : X, ¬ BddAbove (Set.range fun j ↦ ‖T j k x‖)) :
    Dense {x : X | ∀ k : ℕ, ¬ BddAbove (Set.range fun j ↦ ‖T j k x‖)} :=
  dense_of_mem_residual (eventually_residual_not_bddAbove T h)

/-- **Condensation of singularities (existence form).** Under the hypotheses of
`eventually_residual_not_bddAbove`, there exists a single point `x : X` at which every family
`{‖T j k x‖ | j : ℕ}` is simultaneously unbounded. -/
theorem exists_forall_not_bddAbove
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : ℕ → ℕ → X →L[𝕜] Y)
    (h : ∀ k : ℕ, ∃ x : X, ¬ BddAbove (Set.range fun j ↦ ‖T j k x‖)) :
    ∃ x : X, ∀ k : ℕ, ¬ BddAbove (Set.range fun j ↦ ‖T j k x‖) :=
  (dense_forall_not_bddAbove T h).nonempty

end ContinuousLinearMap

/-! ### Joint continuity of separately continuous bilinear maps -/

namespace LinearMap

/-- **Boundedness of separately continuous bilinear maps.** Let `B : X →ₗ[𝕜] Y →ₗ[𝕜] Z` be a
separately continuous bilinear map over a nontrivially normed field `𝕜`, where `Y` is a Banach
space. Then `B` is jointly bounded: there exists `C ≥ 0` such that
`‖B x y‖ ≤ C * ‖x‖ * ‖y‖` for all `x : X` and `y : Y`. -/
theorem exists_bound_of_separately_continuous
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (B : X →ₗ[𝕜] Y →ₗ[𝕜] Z)
    (hx : ∀ x : X, Continuous (B x))
    (hy : ∀ y : Y, Continuous (fun x ↦ B x y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ y : Y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let T : X → Y →L[𝕜] Z := fun x ↦ { toLinearMap := B x, cont := hx x }
  let S : Y → X →L[𝕜] Z := fun y ↦ { toLinearMap := B.flip y, cont := hy y }
  have h_ptwise : ∀ y : Y, ∃ M : ℝ, ∀ u : {x : X // ‖x‖ ≤ 1}, ‖T u.1 y‖ ≤ M := by
    intro y
    refine ⟨‖S y‖, fun u ↦ ?_⟩
    calc
      ‖T u.1 y‖ = ‖S y u.1‖ := rfl
      _ ≤ ‖S y‖ * ‖u.1‖ := (S y).le_opNorm u.1
      _ ≤ ‖S y‖ * 1 := by gcongr; exact u.2
      _ = ‖S y‖ := mul_one _
  obtain ⟨C, hC⟩ := banach_steinhaus h_ptwise
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀ : ∀ x : X, ‖x‖ ≤ 1 → ‖T x‖ ≤ C₀ :=
    fun x hx' ↦ (hC ⟨x, hx'⟩).trans (le_max_left C 0)
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  refine ⟨C₀ * ‖c‖, mul_nonneg hC₀_nonneg (norm_nonneg c), fun x y ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp only [hx0, map_zero, LinearMap.zero_apply, norm_zero, mul_zero, zero_mul, le_rfl]
  · obtain ⟨d, hd, hdx_lt, -, hd_inv⟩ := rescale_to_shell hc zero_lt_one hx0
    have h1 : ‖B (d • x) y‖ ≤ C₀ * ‖y‖ :=
      ((T (d • x)).le_opNorm y).trans (by gcongr; exact hC₀ (d • x) hdx_lt.le)
    have hd_norm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    calc
      ‖B x y‖ = ‖d‖⁻¹ * (‖d‖ * ‖B x y‖) := by field_simp
      _ = ‖d‖⁻¹ * ‖B (d • x) y‖ := by rw [← norm_smul, ← LinearMap.smul_apply, ← map_smul]
      _ ≤ (1⁻¹ * ‖c‖ * ‖x‖) * (C₀ * ‖y‖) := by gcongr
      _ = (C₀ * ‖c‖) * ‖x‖ * ‖y‖ := by ring

/-- **Joint continuity of separately continuous bilinear maps.** Every separately continuous
bilinear map `B : X →ₗ[𝕜] Y →ₗ[𝕜] Z` with `Y` complete is jointly continuous on `X × Y`. -/
theorem continuous₂_of_separately_continuous
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (B : X →ₗ[𝕜] Y →ₗ[𝕜] Z)
    (hx : ∀ x : X, Continuous (B x))
    (hy : ∀ y : Y, Continuous (fun x ↦ B x y)) :
    Continuous (fun p : X × Y ↦ B p.1 p.2) := by
  obtain ⟨C, _, hC⟩ := B.exists_bound_of_separately_continuous hx hy
  exact (B.mkContinuous₂ C hC).continuous₂

end LinearMap

/-! ### Banach–Mazurkiewicz theorem on nowhere-differentiable functions -/

namespace ContinuousMap

/-- The set of continuous real functions `f ∈ C([0,1], ℝ)` that satisfy a pointwise Lipschitz
condition with constant `n` at some point `t ∈ [0,1]`. -/
def pointwiseLipSet (n : ℕ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  {f | ∃ t : Set.Icc (0 : ℝ) 1, ∀ s : Set.Icc (0 : ℝ) 1,
    |f s - f t| ≤ (n : ℝ) * |(s : ℝ) - (t : ℝ)|}

/-- Definitional unfolding of `pointwiseLipSet`. -/
theorem pointwiseLipSet_def (n : ℕ) :
    pointwiseLipSet n =
      {f : C(Set.Icc (0 : ℝ) 1, ℝ) | ∃ t : Set.Icc (0 : ℝ) 1, ∀ s : Set.Icc (0 : ℝ) 1,
        |f s - f t| ≤ (n : ℝ) * |(s : ℝ) - (t : ℝ)|} := by rfl

/-- Membership characterization for `pointwiseLipSet`. -/
@[simp, grind =]
theorem mem_pointwiseLipSet_iff {n : ℕ} {f : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    f ∈ pointwiseLipSet n ↔
      ∃ t : Set.Icc (0 : ℝ) 1, ∀ s : Set.Icc (0 : ℝ) 1,
        |f s - f t| ≤ (n : ℝ) * |(s : ℝ) - (t : ℝ)| := by rfl

/-- Positive witness: every constant function belongs to `pointwiseLipSet 0`. -/
theorem const_mem_pointwiseLipSet (c : ℝ) (n : ℕ) :
    ContinuousMap.const (Set.Icc (0 : ℝ) 1) c ∈ pointwiseLipSet n := by
  refine ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, fun s ↦ ?_⟩
  simp only [const_apply, sub_self, abs_zero]
  positivity

/-- Each set `pointwiseLipSet n` is closed in `C([0,1], ℝ)`. -/
theorem isClosed_pointwiseLipSet (n : ℕ) : IsClosed (pointwiseLipSet n) := by
  let I := Set.Icc (0 : ℝ) 1
  let A : Set (C(I, ℝ) × I) :=
    ⋂ s : I, {p | |p.1 s - p.1 p.2| ≤ (n : ℝ) * |(s : ℝ) - (p.2 : ℝ)|}
  have hA : IsClosed A := by
    refine isClosed_iInter fun s ↦ isClosed_le ?_ ?_
    · exact ((continuous_eval.comp (continuous_fst.prodMk continuous_const)).sub
        continuous_eval).abs
    · exact continuous_const.mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).abs
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hXA : pointwiseLipSet n = Prod.fst '' A := by
    ext f
    simp only [pointwiseLipSet, A, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iInter, Prod.exists]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨f, t, ht, rfl⟩, fun ⟨_, t, ht, h⟩ ↦ ⟨t, h ▸ ht⟩⟩
  rw [hXA]
  exact isClosedMap_fst_of_compactSpace A hA

section SawtoothAux

private lemma polynomial_lipschitz_Icc (p : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : Set.Icc (0 : ℝ) 1,
      |p.eval (s : ℝ) - p.eval (t : ℝ)| ≤ M * |(s : ℝ) - (t : ℝ)| := by
  induction p using Polynomial.induction_on with
  | C a =>
    exact ⟨0, le_rfl, fun _ _ ↦ by
      simp only [Polynomial.eval_C, sub_self, abs_zero, zero_mul, le_rfl]⟩
  | add p q hp hq =>
    obtain ⟨Mp, hMp0, hMp⟩ := hp
    obtain ⟨Mq, hMq0, hMq⟩ := hq
    refine ⟨Mp + Mq, add_nonneg hMp0 hMq0, fun s t ↦ ?_⟩
    calc
      |(p + q).eval (s : ℝ) - (p + q).eval (t : ℝ)|
          = |(p.eval (s : ℝ) - p.eval (t : ℝ)) + (q.eval (s : ℝ) - q.eval (t : ℝ))| := by
            simp only [Polynomial.eval_add]; ring_nf
      _ ≤ |p.eval (s : ℝ) - p.eval (t : ℝ)| + |q.eval (s : ℝ) - q.eval (t : ℝ)| :=
            abs_add_le _ _
      _ ≤ Mp * |(s : ℝ) - (t : ℝ)| + Mq * |(s : ℝ) - (t : ℝ)| := add_le_add (hMp s t) (hMq s t)
      _ = (Mp + Mq) * |(s : ℝ) - (t : ℝ)| := by ring
  | monomial n a ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    refine ⟨M + |a|, add_nonneg hM0 (abs_nonneg a), fun s t ↦ ?_⟩
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hs_abs : |(s : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hs1⟩
    have ht_pow : |(t : ℝ) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg ht0 n)]
      exact pow_le_one₀ ht0 ht1
    calc
      |(Polynomial.C a * Polynomial.X ^ (n + 1)).eval (s : ℝ) -
          (Polynomial.C a * Polynomial.X ^ (n + 1)).eval (t : ℝ)|
          = |((Polynomial.C a * Polynomial.X ^ n).eval (s : ℝ) -
              (Polynomial.C a * Polynomial.X ^ n).eval (t : ℝ)) * (s : ℝ) +
              (a * (t : ℝ) ^ n) * ((s : ℝ) - (t : ℝ))| := by
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X]
            ring_nf
      _ ≤ |((Polynomial.C a * Polynomial.X ^ n).eval (s : ℝ) -
            (Polynomial.C a * Polynomial.X ^ n).eval (t : ℝ)) * (s : ℝ)| +
            |(a * (t : ℝ) ^ n) * ((s : ℝ) - (t : ℝ))| := abs_add_le _ _
      _ = |(Polynomial.C a * Polynomial.X ^ n).eval (s : ℝ) -
            (Polynomial.C a * Polynomial.X ^ n).eval (t : ℝ)| * |(s : ℝ)| +
            (|a| * |(t : ℝ) ^ n|) * |(s : ℝ) - (t : ℝ)| := by
            rw [abs_mul, abs_mul, abs_mul]
      _ ≤ (M * |(s : ℝ) - (t : ℝ)|) * 1 + (|a| * 1) * |(s : ℝ) - (t : ℝ)| := by
            gcongr
            exact hM s t
      _ = (M + |a|) * |(s : ℝ) - (t : ℝ)| := by ring

private def sawtooth (m : ℕ) (y : ℝ) : ℝ :=
  Nat.recOn m |y| (fun k prev ↦ min prev |y - (k + 1 : ℝ)|)

private lemma continuous_sawtooth (m : ℕ) : Continuous (sawtooth m) := by
  induction m with
  | zero => exact continuous_abs
  | succ k ih => exact ih.min (continuous_abs.comp (continuous_id.sub continuous_const))

private lemma sawtooth_le (m k : ℕ) (y : ℝ) (hk : k ≤ m) : sawtooth m y ≤ |y - (k : ℝ)| := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp only [sawtooth, Nat.rec_zero, CharP.cast_eq_zero, sub_zero, le_rfl]
  | succ m ih =>
    rcases Nat.of_le_succ hk with hkm | rfl
    · exact (min_le_left _ _).trans (ih hkm)
    · simp [sawtooth]

private lemma le_sawtooth (m : ℕ) (y a : ℝ) (h : ∀ k ≤ m, a ≤ |y - (k : ℝ)|) :
    a ≤ sawtooth m y := by
  induction m with
  | zero => simpa [sawtooth] using h 0 le_rfl
  | succ m ih =>
    refine le_min (ih fun k hk ↦ h k (Nat.le_succ_of_le hk)) ?_
    simpa using h (m + 1) le_rfl

private lemma sawtooth_left (m j : ℕ) (y : ℝ) (hjm : j + 1 ≤ m)
    (hj1 : (j : ℝ) ≤ y) (hj2 : y ≤ (j : ℝ) + 1 / 2) : sawtooth m y = y - (j : ℝ) := by
  have h1 : sawtooth m y ≤ y - (j : ℝ) := by
    have := sawtooth_le m j y (by omega)
    rwa [abs_of_nonneg (by linarith)] at this
  have h2 : y - (j : ℝ) ≤ sawtooth m y := by
    refine le_sawtooth m y (y - (j : ℝ)) fun k hk ↦ ?_
    rcases le_or_gt k j with hkj | hjk
    · have hkj' : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
      rw [abs_of_nonpos (by linarith)]; linarith
  linarith

private lemma sawtooth_right (m j : ℕ) (y : ℝ) (hjm : j + 1 ≤ m)
    (hj1 : (j : ℝ) + 1 / 2 ≤ y) (hj2 : y ≤ (j : ℝ) + 1) : sawtooth m y = (j : ℝ) + 1 - y := by
  have h1 : sawtooth m y ≤ (j : ℝ) + 1 - y := by
    have := sawtooth_le m (j + 1) y hjm
    push_cast at this
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  have h2 : (j : ℝ) + 1 - y ≤ sawtooth m y := by
    refine le_sawtooth m y ((j : ℝ) + 1 - y) fun k hk ↦ ?_
    rcases le_or_gt k j with hkj | hjk
    · have hkj' : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
      rw [abs_of_nonpos (by linarith)]; linarith
  linarith

private lemma sawtooth_props (m : ℕ) (y : ℝ) (hm1 : 1 ≤ m) (hy0 : 0 ≤ y) (hym : y ≤ (m : ℝ)) :
    |sawtooth m y| ≤ 1 / 2 ∧
      ∃ y' : ℝ, 0 ≤ y' ∧ y' ≤ (m : ℝ) ∧ 1 / 4 ≤ |y' - y| ∧
        |sawtooth m y' - sawtooth m y| = |y' - y| := by
  let j := min ⌊y⌋.toNat (m - 1)
  have hjm : j + 1 ≤ m := by omega
  have hj1 : (j : ℝ) ≤ y := by
    have h1 : (j : ℝ) ≤ (⌊y⌋.toNat : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    have h2 : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hy0)
    linarith [Int.floor_le y]
  have hj2 : y ≤ (j : ℝ) + 1 := by
    rcases le_total ⌊y⌋.toNat (m - 1) with hle | hge
    · have hj : j = ⌊y⌋.toNat := min_eq_left hle
      have h2 : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hy0)
      rw [hj, h2]
      linarith [Int.lt_floor_add_one y]
    · have hj : j = m - 1 := min_eq_right hge
      have hjm' : (j : ℝ) + 1 = (m : ℝ) := by
        have : j + 1 = m := by omega
        exact_mod_cast this
      linarith
  have hjm_cast : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
  rcases le_total y ((j : ℝ) + 1 / 2) with hmid | hmid
  · have hval : sawtooth m y = y - (j : ℝ) := sawtooth_left m j y hjm hj1 hmid
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rcases le_total y ((j : ℝ) + 1 / 4) with hq | hq
    · refine ⟨(j : ℝ) + 1 / 2, by linarith, by linarith, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · have hval' := sawtooth_left m j ((j : ℝ) + 1 / 2) hjm (by linarith) le_rfl
        rw [show sawtooth m ((j : ℝ) + 1 / 2) - sawtooth m y = ((j : ℝ) + 1 / 2) - y by linarith]
    · refine ⟨(j : ℝ), by linarith, by linarith, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have hval' := sawtooth_left m j (j : ℝ) hjm le_rfl (by linarith)
        rw [show sawtooth m (j : ℝ) - sawtooth m y = (j : ℝ) - y by linarith]
  · have hval : sawtooth m y = (j : ℝ) + 1 - y := sawtooth_right m j y hjm hmid hj2
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rcases le_total y ((j : ℝ) + 3 / 4) with hq | hq
    · refine ⟨(j : ℝ) + 1, by linarith, by linarith, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · have hval' := sawtooth_right m j ((j : ℝ) + 1) hjm (by linarith) le_rfl
        rw [show sawtooth m ((j : ℝ) + 1) - sawtooth m y = -(((j : ℝ) + 1) - y) by linarith,
          abs_neg]
    · refine ⟨(j : ℝ) + 1 / 2, by linarith, by linarith, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have hval' := sawtooth_right m j ((j : ℝ) + 1 / 2) hjm le_rfl (by linarith)
        rw [show sawtooth m ((j : ℝ) + 1 / 2) - sawtooth m y = -(((j : ℝ) + 1 / 2) - y) by
          linarith, abs_neg]

private lemma exists_mem_open_not_mem_pointwiseLipSet (n : ℕ)
    (U : Set C(Set.Icc (0 : ℝ) 1, ℝ)) (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ g ∈ U, g ∉ pointwiseLipSet n := by
  let I := Set.Icc (0 : ℝ) 1
  obtain ⟨f, hf⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU f hf
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / 2) (half_pos hε)
  obtain ⟨M, hM0, hM⟩ := polynomial_lipschitz_Icc p
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * ((n : ℝ) + M + 1) / ε)
  have hm1 : 1 ≤ m := by
    have hpos : 0 < 2 * ((n : ℝ) + M + 1) / ε := by positivity
    have : (0 : ℝ) < (m : ℝ) := hpos.trans hm_gt
    exact_mod_cast (show 0 < m by exact_mod_cast this)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hslope : (n : ℝ) + M < ε * (m : ℝ) / 2 := by
    have := (div_lt_iff₀ hε).mp hm_gt
    linarith
  let P : C(I, ℝ) := p.toContinuousMapOn I
  let S : C(I, ℝ) :=
    ⟨fun x ↦ (ε / 2) * sawtooth m ((m : ℝ) * (x : ℝ)),
      continuous_const.mul ((continuous_sawtooth m).comp
        (continuous_const.mul continuous_subtype_val))⟩
  let g : C(I, ℝ) := P + S
  have hS_norm : ‖S‖ ≤ ε / 4 := by
    refine (ContinuousMap.norm_le S (by linarith)).mpr fun x ↦ ?_
    have hy0 : 0 ≤ (m : ℝ) * (x : ℝ) := mul_nonneg hm_pos.le x.2.1
    have hym : (m : ℝ) * (x : ℝ) ≤ (m : ℝ) := by nlinarith [x.2.2]
    have hb := (sawtooth_props m ((m : ℝ) * (x : ℝ)) hm1 hy0 hym).1
    change |(ε / 2) * sawtooth m ((m : ℝ) * (x : ℝ))| ≤ ε / 4
    rw [abs_mul, abs_of_pos (half_pos hε)]
    nlinarith
  have hgU : g ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : g - f = (P - f) + S := by
      ext x
      simp only [add_sub_right_comm, ContinuousMap.add_apply, ContinuousMap.sub_apply, g]
    calc
      ‖g - f‖ = ‖(P - f) + S‖ := by rw [hsub]
      _ ≤ ‖P - f‖ + ‖S‖ := norm_add_le _ _
      _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le hp hS_norm
      _ < ε := by linarith
  have hgXn : g ∉ pointwiseLipSet n := by
    rintro ⟨t, ht⟩
    have hy0 : 0 ≤ (m : ℝ) * (t : ℝ) := mul_nonneg hm_pos.le t.2.1
    have hym : (m : ℝ) * (t : ℝ) ≤ (m : ℝ) := by nlinarith [t.2.2]
    obtain ⟨y', hy'0, hy'm, hy'dist, hy'eq⟩ :=
      (sawtooth_props m ((m : ℝ) * (t : ℝ)) hm1 hy0 hym).2
    let s : I := ⟨y' / (m : ℝ), ⟨div_nonneg hy'0 hm_pos.le, (div_le_one hm_pos).mpr hy'm⟩⟩
    have hms : (m : ℝ) * (s : ℝ) = y' := mul_div_cancel₀ y' hm_pos.ne'
    have hst_pos : 0 < |(s : ℝ) - (t : ℝ)| := by
      have : y' - (m : ℝ) * (t : ℝ) = (m : ℝ) * ((s : ℝ) - (t : ℝ)) := by linarith
      rw [this, abs_mul, abs_of_pos hm_pos] at hy'dist
      nlinarith
    have hS_diff : |S s - S t| = (ε * (m : ℝ) / 2) * |(s : ℝ) - (t : ℝ)| := by
      change |(ε / 2) * sawtooth m ((m : ℝ) * (s : ℝ)) -
        (ε / 2) * sawtooth m ((m : ℝ) * (t : ℝ))| = _
      rw [← mul_sub, abs_mul, abs_of_pos (half_pos hε), hms, hy'eq]
      have : y' - (m : ℝ) * (t : ℝ) = (m : ℝ) * ((s : ℝ) - (t : ℝ)) := by linarith
      rw [this, abs_mul, abs_of_pos hm_pos]
      ring
    have hP_diff : |P s - P t| ≤ M * |(s : ℝ) - (t : ℝ)| := hM s t
    have hg_diff : |g s - g t| ≤ (n : ℝ) * |(s : ℝ) - (t : ℝ)| := ht s
    have htri : |S s - S t| ≤ |g s - g t| + |P s - P t| := by
      have : S s - S t = (g s - g t) - (P s - P t) := by
        change S s - S t = (P s + S s - (P t + S t)) - (P s - P t)
        ring
      rw [this]
      exact abs_sub _ _
    have hcomb : (ε * (m : ℝ) / 2) * |(s : ℝ) - (t : ℝ)| ≤
        ((n : ℝ) + M) * |(s : ℝ) - (t : ℝ)| := by linarith
    have := le_of_mul_le_mul_right hcomb hst_pos
    linarith
  exact ⟨g, hgU, hgXn⟩

end SawtoothAux

/-- Every nonempty open set in `C([0,1], ℝ)` contains a nonempty open subset disjoint from
`pointwiseLipSet n`. -/
theorem exists_open_disjoint_pointwiseLipSet (n : ℕ) (U : Set C(Set.Icc (0 : ℝ) 1, ℝ))
    (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ V : Set C(Set.Icc (0 : ℝ) 1, ℝ),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ Disjoint V (pointwiseLipSet n) := by
  obtain ⟨g, hgU, hgXn⟩ := exists_mem_open_not_mem_pointwiseLipSet n U hU hUne
  exact ⟨U ∩ (pointwiseLipSet n)ᶜ, hU.inter (isClosed_pointwiseLipSet n).isOpen_compl,
    ⟨g, hgU, hgXn⟩, Set.inter_subset_left, Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2⟩

/-- Each set `pointwiseLipSet n` is nowhere dense in `C([0,1], ℝ)`. -/
theorem isNowhereDense_pointwiseLipSet (n : ℕ) : IsNowhereDense (pointwiseLipSet n) := by
  rw [IsNowhereDense, (isClosed_pointwiseLipSet n).closure_eq, Set.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨g, hgU, hgXn⟩ := exists_mem_open_not_mem_pointwiseLipSet n
    (interior (pointwiseLipSet n)) isOpen_interior ⟨f, hf⟩
  exact hgXn (interior_subset hgU)

private lemma exists_mem_pointwiseLipSet_of_differentiableWithinAt
    {f : C(Set.Icc (0 : ℝ) 1, ℝ)} {t : Set.Icc (0 : ℝ) 1}
    (hdiff : DifferentiableWithinAt ℝ (Set.IccExtend zero_le_one f) (Set.Icc (0 : ℝ) 1) t) :
    ∃ n : ℕ, f ∈ pointwiseLipSet n := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hdiff.hasFDerivWithinAt.isBigO_sub
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_inf_principal.mp hc)
  obtain ⟨n, hn⟩ := exists_nat_ge (max c (2 * ‖f‖ / δ))
  refine ⟨n, t, fun s ↦ ?_⟩
  by_cases hst : |(s : ℝ) - (t : ℝ)| < δ
  · have h1 := hnear (by rwa [Real.dist_eq]) s.2
    rw [Set.IccExtend_of_mem zero_le_one f s.2, Set.IccExtend_of_mem zero_le_one f t.2,
      Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hcn : c ≤ (n : ℝ) := (le_max_left _ _).trans hn
    exact h1.trans (mul_le_mul_of_nonneg_right hcn (abs_nonneg _))
  · push Not at hst
    have hfs : |f s| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f s
    have hft : |f t| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t
    have h2n : 2 * ‖f‖ / δ ≤ (n : ℝ) := (le_max_right _ _).trans hn
    calc
      |f s - f t| ≤ |f s| + |f t| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by linarith
      _ = (2 * ‖f‖ / δ) * δ := by field_simp [hδ.ne']
      _ ≤ (2 * ‖f‖ / δ) * |(s : ℝ) - (t : ℝ)| := by gcongr
      _ ≤ (n : ℝ) * |(s : ℝ) - (t : ℝ)| :=
        mul_le_mul_of_nonneg_right h2n (abs_nonneg _)

/-- **Banach–Mazurkiewicz theorem (dense `G_δ` form).** There exists a dense `G_δ` subset of
`C([0,1], ℝ)` consisting entirely of nowhere differentiable functions on `[0,1]`. -/
theorem exists_dense_isGδ_nowhere_differentiable :
    ∃ G : Set C(Set.Icc (0 : ℝ) 1, ℝ),
      IsGδ G ∧ Dense G ∧
        ∀ f ∈ G, ∀ t : Set.Icc (0 : ℝ) 1,
          ¬ DifferentiableWithinAt ℝ (Set.IccExtend zero_le_one f) (Set.Icc (0 : ℝ) 1) t := by
  let G : Set C(Set.Icc (0 : ℝ) 1, ℝ) := ⋂ n : ℕ, (pointwiseLipSet n)ᶜ
  have hG_gdelta : IsGδ G :=
    IsGδ.iInter fun n ↦ (isClosed_pointwiseLipSet n).isOpen_compl.isGδ
  have hG_dense : Dense G := by
    refine dense_iInter_of_isOpen (fun n ↦ (isClosed_pointwiseLipSet n).isOpen_compl) fun n ↦ ?_
    refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
    exact exists_mem_open_not_mem_pointwiseLipSet n U hU hUne
  refine ⟨G, hG_gdelta, hG_dense, fun f hf t hdiff ↦ ?_⟩
  obtain ⟨n, hfn⟩ := exists_mem_pointwiseLipSet_of_differentiableWithinAt hdiff
  exact (Set.mem_iInter.mp hf n) hfn

/-- **Banach–Mazurkiewicz theorem (residual form).** The set of continuous functions on `[0,1]`
that are nowhere differentiable on `[0,1]` (for the canonical extension `Set.IccExtend`) is
residual in `C([0,1], ℝ)`. -/
theorem nowhere_differentiable_mem_residual :
    {f : C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ t : Set.Icc (0 : ℝ) 1,
        ¬ DifferentiableWithinAt ℝ (Set.IccExtend zero_le_one f) (Set.Icc (0 : ℝ) 1) t} ∈
      residual C(Set.Icc (0 : ℝ) 1, ℝ) := by
  obtain ⟨G, hG_gdelta, hG_dense, hG_sub⟩ := exists_dense_isGδ_nowhere_differentiable
  exact mem_residual.mpr ⟨G, fun f hf ↦ hG_sub f hf, hG_gdelta, hG_dense⟩

/-- Existence of a continuous real-valued function on `[0,1]` that is nowhere differentiable on
`[0,1]`. -/
theorem exists_nowhere_differentiable :
    ∃ f : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ t : Set.Icc (0 : ℝ) 1,
      ¬ DifferentiableWithinAt ℝ (Set.IccExtend zero_le_one f) (Set.Icc (0 : ℝ) 1) t :=
  (dense_of_mem_residual nowhere_differentiable_mem_residual).nonempty

end ContinuousMap

end
