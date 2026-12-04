module

public import PaperLib.Analysis.Semigroups.BorichevTomilov

/-!
# Batty–Chill–Tomilov Singular Polynomial Decay of Strongly Continuous Semigroups

This module formalizes the singular imaginary-axis resolvent-to-decay theory of Batty, Chill,
and Tomilov (*J. Eur. Math. Soc.* **18** (2016), 853–929, Theorem 7.6) for uniformly bounded
complex-linear $C_0$-semigroups $(S(t))_{t \ge 0}$ on complex Hilbert spaces $H$ whose generator
$A$ has an isolated spectral singularity at $0$ ($\sigma(A) \cap i\mathbb{R} = \{0\}$):

* `StronglyContinuousSemigroup.singularRangeOp`: the bounded operator
  $A(I - A)^{-1} = R(1, A) - I \in \mathcal{L}(X)$ (well-defined because $\omega_0(S) \le 0 < 1$
  places $1 \in \rho(A)$).
* `StronglyContinuousSemigroup.HasSingularResolventGrowth S hS γ`:
  $\sigma(A) \cap i\mathbb{R} = \{0\}$, $\|R(i s, A)\| = O(|s|^{-\gamma})$ as $s \to 0$
  ($s \in \mathbb{R} \setminus \{0\}$), and $\|R(i s, A)\| = O(1)$ as $|s| \to \infty$.
* `StronglyContinuousSemigroup.IsSingularPolynomiallyStableOfOrder S hS γ`: uniform boundedness
  of $S$ together with $\|S(t) A(I - A)^{-1}\| \le C (1 + t)^{-1/\gamma}$ for all $t \ge 0$
  (equivalently $\|S(t) A(I - A)^{-1}\| = O(t^{-1/\gamma})$ as $t \to \infty$).
* `StronglyContinuousSemigroup.norm_realOperator_singularRangeOp_pow_le_inv_time`: for any
  $\gamma \ge 1$ and integer $m \ge \gamma$, `HasSingularResolventGrowth S hS γ` implies
  $\|S(t) (A(I - A)^{-1})^m\| = O(1/t)$ as $t \to \infty$ on any complex Hilbert space.
* `isSingularPolynomiallyStableOfOrder_one_of_hasSingularResolventGrowth`:
  for $\gamma = 1$, singular resolvent growth $\|R(i s, A)\| = O(|s|^{-1})$ near $0$ and $O(1)$ at
  $\infty$ implies $\|S(t) A(I - A)^{-1}\| = O(1/t)$ as $t \to \infty$ on any complex Hilbert
  space.
* `StronglyContinuousSemigroup.hasSingularResolventGrowth_of_isSingularPolynomiallyStableOfOrder`:
  for every $\gamma > 1$, $\|S(t) A(I - A)^{-1}\| = O(t^{-1/\gamma})$ implies
  `HasSingularResolventGrowth S hS γ` on any complex Banach space.
* Concrete nontrivial witness on $\mathbb{C}$ (`ofBounded_zero_hasSingularResolventGrowth_one`
  and `ofBounded_zero_isSingularPolynomiallyStableOfOrder_one`).

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.one_mem_complexGenerator_resolventSet`,
  `StronglyContinuousSemigroup.singularRangeOp`,
  `StronglyContinuousSemigroup.singularRangeOp_def`,
  `StronglyContinuousSemigroup.singularRangeOp_apply_domain`,
  `StronglyContinuousSemigroup.singularRangeOp_mem_domain_of_mem_domain`,
  `StronglyContinuousSemigroup.resolvent_comp_singularRangeOp`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasSingularResolventGrowth`,
  `StronglyContinuousSemigroup.IsSingularPolynomiallyStableOfOrder`,
  `StronglyContinuousSemigroup.isSingularPolynomiallyStableOfOrder_iff_eventually`
* `StronglyContinuousSemigroup.norm_realOperator_singularRangeOp_pow_le_inv_time`,
  `isSingularPolynomiallyStableOfOrder_one_of_hasSingularResolventGrowth`,
  `hasSingularResolventGrowth_of_isSingularPolynomiallyStableOfOrder`
* `StronglyContinuousSemigroup.ofBounded_zero_hasSingularResolventGrowth_one`,
  `StronglyContinuousSemigroup.ofBounded_zero_isSingularPolynomiallyStableOfOrder_one`
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### Section 1: Singular range operator `A(I - A)⁻¹ = R(1, A) - I` and predicates -/

section SingularDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Every uniformly bounded complex-linear `C₀`-semigroup (`S.HasGrowthBound 0 M`) satisfies
`(1 : ℂ) ∈ (S.complexGenerator hS).resolventSet`. -/
theorem one_mem_complexGenerator_resolventSet {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) :
    (1 : ℂ) ∈ (S.complexGenerator hS).resolventSet :=
  S.mem_resolventSet_complexGenerator hS hb (by simp : (0 : ℝ) < (1 : ℂ).re)

/-- The bounded operator `A(I - A)⁻¹ = R(1, A) - I ∈ ℒ(X)` associated with a uniformly bounded
complex-linear `C₀`-semigroup `S` (`1 ∈ ρ(A)`). -/
@[expose]
def singularRangeOp {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (_hb : S.HasGrowthBound 0 M) : X →L[ℂ] X :=
  (S.complexGenerator hS).resolvent 1 - 1

omit [CompleteSpace X] in
/-- Definitional formula for `singularRangeOp`. -/
theorem singularRangeOp_def {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) :
    S.singularRangeOp hS hb = (S.complexGenerator hS).resolvent 1 - 1 := rfl

omit [CompleteSpace X] in
/-- Pointwise evaluation of `singularRangeOp`. -/
@[simp]
theorem singularRangeOp_apply {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) (x : X) :
    S.singularRangeOp hS hb x = (S.complexGenerator hS).resolvent 1 x - x := rfl

/-- On `x ∈ D(A)`, `singularRangeOp` equals `R(1, A) (A x)`. -/
theorem singularRangeOp_apply_domain {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) (x : (S.complexGenerator hS).domain) :
    S.singularRangeOp hS hb (x : X) =
      (S.complexGenerator hS).resolvent 1 ((S.complexGenerator hS) x) := by
  have h1 := one_mem_complexGenerator_resolventSet hS hb
  have hsol := (S.complexGenerator hS).resolvent_smul_sub_apply h1 x
  rw [one_smul, map_sub] at hsol
  rw [singularRangeOp_def, sub_apply, one_apply_eq_self, sub_eq_iff_eq_add]
  exact (sub_eq_iff_eq_add.mp hsol).trans (add_comm _ _)

/-- `singularRangeOp` preserves `D(A)`. -/
theorem singularRangeOp_mem_domain_of_mem_domain {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {y : X} (hy : y ∈ (S.complexGenerator hS).domain) :
    S.singularRangeOp hS hb y ∈ (S.complexGenerator hS).domain := by
  have h1 := one_mem_complexGenerator_resolventSet hS hb
  rw [singularRangeOp_def, sub_apply, one_apply_eq_self]
  exact (S.complexGenerator hS).domain.sub_mem
    ((S.complexGenerator hS).resolvent_mem_domain h1 y) hy

/-- Resolvent product identity `R(z, A) ∘L (R(1, A) - I) = z • (R(z, A) ∘L R(1, A)) - R(1, A)`. -/
theorem resolvent_comp_singularRangeOp {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet) :
    (S.complexGenerator hS).resolvent z ∘L S.singularRangeOp hS hb =
      z • ((S.complexGenerator hS).resolvent z ∘L (S.complexGenerator hS).resolvent 1) -
        (S.complexGenerator hS).resolvent 1 := by
  set A := S.complexGenerator hS
  have h1 := one_mem_complexGenerator_resolventSet hS hb
  have hres := LinearPMap.resolvent_sub_resolvent hz h1
  ext v
  simp only [singularRangeOp_def, ContinuousLinearMap.comp_apply, sub_apply,
    one_apply_eq_self, smul_apply, map_sub]
  have hv := congrArg (· v) hres
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hv
  rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
  calc A.resolvent z (A.resolvent 1 v) + A.resolvent 1 v
      = (A.resolvent z v - A.resolvent 1 v) + z • A.resolvent z (A.resolvent 1 v) +
          A.resolvent 1 v := by
        rw [hv, sub_smul, one_smul]; abel
    _ = z • A.resolvent z (A.resolvent 1 v) + A.resolvent z v := by abel

/-- Divided resolvent identity for `z ≠ 1`:
`R(z, A) ∘L (R(1, A) - I) = (z / (1 - z)) • R(z, A) - (1 / (1 - z)) • R(1, A)`. -/
theorem resolvent_comp_singularRangeOp_of_ne_one {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet) (hz1 : z ≠ 1) :
    (S.complexGenerator hS).resolvent z ∘L S.singularRangeOp hS hb =
      (z / (1 - z)) • (S.complexGenerator hS).resolvent z -
        (1 / (1 - z)) • (S.complexGenerator hS).resolvent 1 := by
  set A := S.complexGenerator hS
  have h1 := one_mem_complexGenerator_resolventSet hS hb
  have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hres := LinearPMap.resolvent_sub_resolvent hz h1
  rw [resolvent_comp_singularRangeOp hS hb hz]
  ext v
  have hv := congrArg (· v) hres
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hv ⊢
  have hcomp : A.resolvent z (A.resolvent 1 v) =
      (1 - z)⁻¹ • (A.resolvent z v - A.resolvent 1 v) := by
    rw [hv, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hcoeff : -(z * (1 - z)⁻¹) - 1 = -(1 * (1 - z)⁻¹) := by
    field_simp [hne]; ring
  rw [hcomp, smul_smul, div_eq_mul_inv, div_eq_mul_inv, smul_sub]
  calc (z * (1 - z)⁻¹) • A.resolvent z v - (z * (1 - z)⁻¹) • A.resolvent 1 v -
        (S.complexGenerator hS).resolvent 1 v
      = (z * (1 - z)⁻¹) • A.resolvent z v +
          (-(z * (1 - z)⁻¹) - 1) • A.resolvent 1 v := by
        dsimp [A]; module
    _ = (z * (1 - z)⁻¹) • A.resolvent z v - (1 * (1 - z)⁻¹) • A.resolvent 1 v := by
        rw [hcoeff]; module

/-- **Singular imaginary-axis resolvent growth of order `γ`:**
`σ(A) ∩ iℝ = {0}`, `‖R(i s, A)‖ = O(|s|^{-γ})` as `s → 0` (`s ≠ 0`), and `‖R(i s, A)‖ = O(1)` as
`|s| → ∞`. -/
@[expose]
def HasSingularResolventGrowth (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (γ : ℝ) : Prop :=
  1 ≤ γ ∧
    (∀ s : ℝ, s ≠ 0 → ((s : ℂ) * I) ∈ (S.complexGenerator hS).resolventSet) ∧
    (∃ C₀ > 0, ∀ {s : ℝ}, 0 < |s| → |s| ≤ 1 →
      ‖(S.complexGenerator hS).resolvent ((s : ℂ) * I)‖ ≤ C₀ * |s| ^ (-γ)) ∧
    (∃ C₁ > 0, ∀ {s : ℝ}, 1 ≤ |s| →
      ‖(S.complexGenerator hS).resolvent ((s : ℂ) * I)‖ ≤ C₁)

omit [CompleteSpace X] in
/-- Unfolding equivalence for `HasSingularResolventGrowth`. -/
@[simp]
theorem hasSingularResolventGrowth_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (γ : ℝ) :
    S.HasSingularResolventGrowth hS γ ↔
      1 ≤ γ ∧
        (∀ s : ℝ, s ≠ 0 → ((s : ℂ) * I) ∈ (S.complexGenerator hS).resolventSet) ∧
        (∃ C₀ > 0, ∀ {s : ℝ}, 0 < |s| → |s| ≤ 1 →
          ‖(S.complexGenerator hS).resolvent ((s : ℂ) * I)‖ ≤ C₀ * |s| ^ (-γ)) ∧
        (∃ C₁ > 0, ∀ {s : ℝ}, 1 ≤ |s| →
          ‖(S.complexGenerator hS).resolvent ((s : ℂ) * I)‖ ≤ C₁) :=
  Iff.rfl

/-- **Singular polynomial stability of order `1 / γ`:**
`S` is uniformly bounded (`S.HasGrowthBound 0 M`) and satisfies
`‖S(t) ∘L (A(I - A)⁻¹ : X →L[ℝ] X)‖ ≤ C * (1 + t) ^ (-1 / γ)` for all `t ≥ 0`. -/
@[expose]
def IsSingularPolynomiallyStableOfOrder (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (γ : ℝ) : Prop :=
  1 ≤ γ ∧ ∃ (M : ℝ) (hb : S.HasGrowthBound 0 M), ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
    ‖S.realOperator t ∘L (S.singularRangeOp hS hb).restrictScalars ℝ‖ ≤ C * (1 + t) ^ (-(1 / γ))

omit [CompleteSpace X] in
/-- Unfolding equivalence for `IsSingularPolynomiallyStableOfOrder`. -/
@[simp]
theorem isSingularPolynomiallyStableOfOrder_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (γ : ℝ) :
    S.IsSingularPolynomiallyStableOfOrder hS γ ↔
      1 ≤ γ ∧ ∃ (M : ℝ) (hb : S.HasGrowthBound 0 M), ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
        ‖S.realOperator t ∘L (S.singularRangeOp hS hb).restrictScalars ℝ‖ ≤
          C * (1 + t) ^ (-(1 / γ)) :=
  Iff.rfl

omit [CompleteSpace X] in
/-- Equivalence with eventual `O(t^{-1/γ})` decay as `t → ∞`. -/
theorem isSingularPolynomiallyStableOfOrder_iff_eventually {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {γ : ℝ} (hγ : 1 ≤ γ) :
    S.IsSingularPolynomiallyStableOfOrder hS γ ↔
      ∃ (M : ℝ) (hb : S.HasGrowthBound 0 M), ∃ C > 0,
        ∀ᶠ t in atTop,
          ‖S.realOperator t ∘L (S.singularRangeOp hS hb).restrictScalars ℝ‖ ≤
            C * t ^ (-(1 / γ)) := by
  refine ⟨fun ⟨_, M, hb, C, hC, hdecay⟩ ↦ ⟨M, hb, C, hC, ?_⟩,
    fun ⟨M, hb, C, hC, hev⟩ ↦ ⟨hγ, M, hb, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    refine (hdecay (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
        (neg_nonpos.mpr (by positivity))) hC.le
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    set T₁ : ℝ := max T₀ 1
    set J := (S.singularRangeOp hS hb).restrictScalars ℝ
    have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
    set C₁ : ℝ := max (M * (‖J‖ + 1) * (1 + T₁) ^ (1 / γ)) (C * 2 ^ (1 / γ))
    refine ⟨C₁, by positivity, fun {t} ht ↦ ?_⟩
    by_cases htT : t ≤ T₁
    · have hgb := hb.bound t ht
      rw [zero_mul, Real.exp_zero, mul_one] at hgb
      have h1t : (1 + T₁) ^ (-(1 / γ)) ≤ (1 + t) ^ (-(1 / γ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
      calc ‖S.realOperator t ∘L J‖
          ≤ ‖S.realOperator t‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * (‖J‖ + 1) := mul_le_mul hgb (by linarith) (norm_nonneg _) hM_pos.le
        _ = (M * (‖J‖ + 1) * (1 + T₁) ^ (1 / γ)) * (1 + T₁) ^ (-(1 / γ)) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ C₁ * (1 + t) ^ (-(1 / γ)) :=
            mul_le_mul (le_max_left _ _) h1t (Real.rpow_nonneg (by linarith) _) (by positivity)
    · push Not at htT
      have ht1 : 1 ≤ t := le_trans (le_max_right T₀ 1) htT.le
      have htT₀ : T₀ ≤ t := le_trans (le_max_left T₀ 1) htT.le
      have h2t : t ^ (-(1 / γ)) ≤ 2 ^ (1 / γ) * (1 + t) ^ (-(1 / γ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), inv_eq_one_div,
          ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc (1 + t) ^ (1 / γ) ≤ (2 * t) ^ (1 / γ) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ = 2 ^ (1 / γ) * t ^ (1 / γ) := Real.mul_rpow zero_le_two (by linarith)
      calc ‖S.realOperator t ∘L J‖
          ≤ C * t ^ (-(1 / γ)) := hT₀ t htT₀
        _ ≤ C * (2 ^ (1 / γ) * (1 + t) ^ (-(1 / γ))) :=
            mul_le_mul_of_nonneg_left h2t hC.le
        _ = (C * 2 ^ (1 / γ)) * (1 + t) ^ (-(1 / γ)) := by ring
        _ ≤ C₁ * (1 + t) ^ (-(1 / γ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

end SingularDefs

/-! ### Section 2: Hilbert-space decay via windowed Bochner–Plancherel -/

section HilbertDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Windowed Fourier–Laplace integration by parts on `[0, T]` for `x ∈ D(A)`. -/
private lemma cutoff_bochner_resolvent_eq {S : StronglyContinuousSemigroup H}
    (hS : S.IsComplexLinear) {T : ℝ} (hT : 0 < T)
    {ω : ℝ} (hω : ((ω : ℂ) * I) ∈ (S.complexGenerator hS).resolventSet)
    (x : (S.complexGenerator hS).domain) :
    ∫ t in (0 : ℝ)..T,
        Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (x : H)) =
      LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)
        (∫ t in (0 : ℝ)..T,
          Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : H))) := by
  let A := S.complexGenerator hS
  let z : ℂ := (ω : ℂ) * I
  let Ax : H := A x
  have hx_dom : (x : H) ∈ S.domain := by
    have hx' : (x : H) ∈ S.complexDomain hS := by
      rw [← S.complexGenerator_domain hS]; exact x.property
    exact (S.mem_complexDomain_iff hS _).mp hx'
  let f : ℝ → H := fun t ↦
    (Complex.exp (-(z * (t : ℂ))) * ((t * (T - t) : ℝ) : ℂ)) • S.realOperator t (x : H)
  let f' : ℝ → H := fun t ↦
    Complex.exp (-(z * (t : ℂ))) •
      (((T - 2 * t) • S.realOperator t (x : H)) +
        ((t * (T - t)) • S.realOperator t (Ax - z • (x : H))))
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) * ((t * (T - t) : ℝ) : ℂ) by
      fun_prop).continuousOn.smul ((S.realOperator_continuousOn_Ici (x : H)).mono fun _ ht ↦ ht.1)
  have hf'_cont : ContinuousOn f' (Icc 0 T) := by
    refine (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
      fun_prop).continuousOn.smul (ContinuousOn.add ?_ ?_)
    · exact (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t).continuousOn.smul
        ((S.realOperator_continuousOn_Ici (x : H)).mono fun _ ht ↦ ht.1)
    · exact (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
  have hf'_int : IntervalIntegrable f' volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT.le]
  have hf_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t := by
    intro t ht
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(z * (u : ℂ))))
        (-z * Complex.exp (-(z * (t : ℂ)))) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -(z * (u : ℂ))) (-z) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).fun_neg
      simpa [Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp t hlin
    have hpoly_real : HasDerivAt (fun u : ℝ ↦ u * (T - u)) (T - 2 * t) t := by
      refine ((hasDerivAt_id t).mul ((hasDerivAt_const t T).sub (hasDerivAt_id t))).congr_deriv ?_
      dsimp; ring
    have hpoly : HasDerivAt (fun u : ℝ ↦ ((u * (T - u) : ℝ) : ℂ)) ((T - 2 * t : ℝ) : ℂ) t := by
      simpa using HasDerivAt.ofReal_comp hpoly_real
    have hsc := hexp.mul hpoly
    have horbit : HasDerivAt (fun u : ℝ ↦ S.realOperator u (x : H)) (S.realOperator t Ax) t := by
      have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨(x : H), hx_dom⟩ ht.1.le).hasDerivAt
        (Ici_mem_nhds ht.1)
      have hgen : S.generator ⟨S.realOperator t (x : H), by
            rw [S.generator_domain]; exact S.realOperator_mem_domain hx_dom⟩ =
          S.realOperator t Ax := by
        rw [S.realOperator_generator_map ⟨(x : H), hx_dom⟩]
        exact congrArg (S.realOperator t) (S.complexGenerator_apply hS x).symm
      rwa [hgen] at h1
    refine (hsc.smul horbit).congr_deriv ?_
    dsimp only [f', Pi.mul_apply]
    rw [← Complex.coe_smul (T - 2 * t), ← Complex.coe_smul (t * (T - t)),
      map_sub, hS.realOperator_map_smul, smul_add, smul_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hf_cont hf_deriv hf'_int
  have hf0 : f 0 = 0 := by simp [f]
  have hfT : f T = 0 := by simp [f]
  rw [hf0, hfT, sub_zero] at hftc
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : H)))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
    exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
      fun_prop).continuousOn.smul ((by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t
        ).continuousOn.smul ((S.realOperator_continuousOn_Ici (x : H)).mono fun _ ht ↦ ht.1))
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) •
        ((t * (T - t)) • S.realOperator t (Ax - z • (x : H))))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
    exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
      fun_prop).continuousOn.smul ((by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)
        ).continuousOn.smul ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1))
  have hsplit : ∫ t in (0 : ℝ)..T, f' t =
      (∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : H))) +
      ∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : H))) := by
    simp_rw [show ∀ t, f' t =
      Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : H)) +
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : H)))
      from fun t ↦ smul_add _ _ _]
    exact intervalIntegral.integral_add hi1 hi2
  rw [hsplit] at hftc
  have heq_neg : (∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : H))) =
      -(∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : H)))) :=
    eq_neg_of_add_eq_zero_left hftc
  rw [heq_neg, ← intervalIntegral.integral_neg]
  let RzR : H →L[ℝ] H := (A.resolvent z).restrictScalars ℝ
  have hcomm_int := RzR.intervalIntegral_comp_comm hi2.neg
  dsimp only [Pi.neg_apply] at hcomm_int
  change _ = RzR (∫ t in (0 : ℝ)..T,
    -(Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : H)))))
  rw [← hcomm_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [RzR, A, z, Ax]
  rw [ContinuousLinearMap.coe_restrictScalars', map_neg, map_smul,
    ← Complex.coe_smul (t * (T - t)), ← Complex.coe_smul (t * (T - t)),
    map_smul, ← S.realOperator_resolvent_comm hS hω t, ← smul_neg, ← smul_neg,
    ← map_neg (S.realOperator t), ← map_neg ((S.complexGenerator hS).resolvent _),
    neg_sub, LinearPMap.resolvent_smul_sub_apply hω x]

/-- General Hilbert-space decay engine: if `J : H →L[ℂ] H` commutes with `S(t)`, preserves
`D(A)`, and satisfies `‖R(iω, A) ∘L J‖ ≤ B` for all `ω ≠ 0`, then
`‖S(s) ∘L (J.restrictScalars ℝ)‖ ≤ C₁ * (1 + s) ^ (-1)` for all `s ≥ 0`. -/
private lemma norm_realOperator_comp_le_inv_time_of_comm {S : StronglyContinuousSemigroup H}
    (hS : S.IsComplexLinear) {M B : ℝ} (hb : S.HasGrowthBound 0 M) (hB : 0 < B)
    (J : H →L[ℂ] H)
    (hJ_dom : ∀ y : H, y ∈ (S.complexGenerator hS).domain → J y ∈ (S.complexGenerator hS).domain)
    (hJ_S : ∀ t : ℝ, ∀ y : H, S.realOperator t (J y) = J (S.realOperator t y))
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → ((ω : ℂ) * I) ∈ (S.complexGenerator hS).resolventSet)
    (hcomp_bound : ∀ ω : ℝ, ω ≠ 0 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L J‖ ≤ B) :
    ∃ C₁ > 0, ∀ {s : ℝ}, 0 ≤ s →
      ‖S.realOperator s ∘L (J.restrictScalars ℝ)‖ ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) := by
  set A := S.complexGenerator hS
  have hM1 : 1 ≤ M := hb.one_le
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hT_dom : ∀ {T : ℝ}, 0 < T → ∀ y : A.domain,
      ‖S.realOperator (3 * T / 4) (J (y : H))‖ ≤ (32 * M ^ 2 * B / T) * ‖(y : H)‖ := by
    intro T hT y
    let xJ : A.domain := ⟨J (y : H), hJ_dom (y : H) y.2⟩
    let F_raw : ℝ → H := fun t ↦ (t * (T - t)) • S.realOperator t (J (y : H))
    let G_raw : ℝ → H := fun t ↦ (T - 2 * t) • S.realOperator t (y : H)
    let F_ind : ℝ → H := Set.indicator (Ioo 0 T) F_raw
    let G_ind : ℝ → H := Set.indicator (Ioo 0 T) G_raw
    have hF_cont : ContinuousOn F_raw (Icc 0 T) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
    have hG_cont : ContinuousOn G_raw (Icc 0 T) :=
      (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
    have hF_int_on : IntegrableOn F_raw (Ioo 0 T) :=
      (hF_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hG_int_on : IntegrableOn G_raw (Ioo 0 T) :=
      (hG_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hF_int : Integrable F_ind volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hF_int_on
    have hG_int : Integrable G_ind volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hG_int_on
    have hF_l2 : MemLp F_ind 2 volume := by
      have hmeas : AEStronglyMeasurable F_ind volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hF_int_on.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      have hind_sq : (fun t : ℝ ↦ ‖F_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖F_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [F_ind, ht]
      rw [hind_sq, integrable_indicator_iff measurableSet_Ioo]
      exact ((continuous_norm.comp_continuousOn hF_cont).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hG_l2 : MemLp G_ind 2 volume := by
      have hmeas : AEStronglyMeasurable G_ind volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hG_int_on.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      have hind_sq : (fun t : ℝ ↦ ‖G_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖G_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [G_ind, ht]
      rw [hind_sq, integrable_indicator_iff measurableSet_Ioo]
      exact ((continuous_norm.comp_continuousOn hG_cont).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hbf_ae : ∀ᵐ ω : ℝ,
        ‖bochnerFourier F_ind ω‖ ^ 2 ≤ B ^ 2 * ‖bochnerFourier G_ind ω‖ ^ 2 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ω hω0
      have hω : ω ≠ 0 := hω0
      have hbf_rel : bochnerFourier F_ind ω =
          (A.resolvent ((ω : ℂ) * I) ∘L J) (bochnerFourier G_ind ω) := by
        rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self, Nat.cast_one,
          ContinuousLinearMap.comp_apply, ← Complex.coe_smul, ← Complex.coe_smul,
          map_smul, map_smul]; congr 1
        have hF_ind_int : (∫ t : ℝ, Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • F_ind t) =
            ∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • F_raw t := by
          have hind : (fun t : ℝ ↦ Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • F_ind t) =
              Set.indicator (Ioo 0 T)
                (fun t ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • F_raw t) := by
            ext t; by_cases ht : t ∈ Ioo 0 T
            · simp only [F_ind, Set.indicator_of_mem ht, RCLike.inner_apply, conj_trivial]
              congr 2; push_cast; ring
            · simp [F_ind, ht]
          rw [hind, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hT.le,
            integral_Ioc_eq_integral_Ioo]
        have hG_ind_int : (∫ t : ℝ, Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • G_ind t) =
            ∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t := by
          have hind : (fun t : ℝ ↦ Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • G_ind t) =
              Set.indicator (Ioo 0 T)
                (fun t ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t) := by
            ext t; by_cases ht : t ∈ Ioo 0 T
            · simp only [G_ind, Set.indicator_of_mem ht, RCLike.inner_apply, conj_trivial]
              congr 2; push_cast; ring
            · simp [G_ind, ht]
          rw [hind, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hT.le,
            integral_Ioc_eq_integral_Ioo]
        rw [hF_ind_int, hG_ind_int, cutoff_bochner_resolvent_eq hS hT (h_imag ω hω) xJ]
        congr 1
        let JR : H →L[ℝ] H := J.restrictScalars ℝ
        have hGi : IntervalIntegrable
            (fun t : ℝ ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t) volume 0 T := by
          apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
          exact (show Continuous fun t : ℝ ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) by
            fun_prop).continuousOn.smul hG_cont
        change _ = JR (∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t)
        rw [← JR.intervalIntegral_comp_comm hGi]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [JR, G_raw, xJ]
        rw [ContinuousLinearMap.coe_restrictScalars', hJ_S t (y : H),
          ← Complex.coe_smul (T - 2 * t), smul_smul, ← ContinuousLinearMap.map_smul J]
        congr 1; rw [← Complex.coe_smul (T - 2 * t), smul_smul]
      rw [hbf_rel]
      have hle := (ContinuousLinearMap.le_opNorm _ (bochnerFourier G_ind ω)).trans
        (mul_le_mul_of_nonneg_right (hcomp_bound ω hω) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)
    have hplF := hF_int.integral_norm_sq_bochnerFourier_eq hF_l2
    have hplG := hG_int.integral_norm_sq_bochnerFourier_eq hG_l2
    have hF_le_G : ∫ t : ℝ, ‖F_ind t‖ ^ 2 ≤ B ^ 2 * ∫ t : ℝ, ‖G_ind t‖ ^ 2 := by
      rw [← hplF, ← hplG, ← integral_const_mul]
      have hbfF_l2 := hF_int.memLp_bochnerFourier_two hF_l2
      have hbfG_l2 := hG_int.memLp_bochnerFourier_two hG_l2
      exact integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm hbfF_l2.aestronglyMeasurable).mp hbfF_l2)
        (((memLp_two_iff_integrable_sq_norm hbfG_l2.aestronglyMeasurable).mp hbfG_l2).const_mul _)
        hbf_ae
    have hG_upper : ∫ t : ℝ, ‖G_ind t‖ ^ 2 ≤ M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2 := by
      have hind_sq : (fun t : ℝ ↦ ‖G_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖G_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [G_ind, ht]
      rw [hind_sq, integral_indicator measurableSet_Ioo]
      refine (setIntegral_mono_on
        (((continuous_norm.comp_continuousOn hG_cont).pow 2).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
        (integrableOn_const (by simp) :
          IntegrableOn (fun _ : ℝ ↦ T ^ 2 * M ^ 2 * ‖(y : H)‖ ^ 2) (Ioo 0 T))
        measurableSet_Ioo fun t ht ↦ ?_).trans ?_
      · dsimp only [G_raw, Function.comp_def, Pi.pow_apply]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hT2 : (T - 2 * t) ^ 2 ≤ T ^ 2 := by nlinarith [ht.1, ht.2]
        have hgb := hb.bound t ht.1.le
        rw [zero_mul, Real.exp_zero, mul_one] at hgb
        have hSy : ‖S.realOperator t (y : H)‖ ^ 2 ≤ M ^ 2 * ‖(y : H)‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hgb (norm_nonneg _))) 2).trans_eq (mul_pow _ _ 2)
        exact (mul_le_mul hT2 hSy (sq_nonneg _) (sq_nonneg T)).trans_eq (by ring)
      · rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le, smul_eq_mul]
        exact le_of_eq (by ring)
    have hF_lower : (T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
        ∫ t : ℝ, ‖F_ind t‖ ^ 2 := by
      have hind_sq : (fun t : ℝ ↦ ‖F_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖F_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [F_ind, ht]
      rw [hind_sq, integral_indicator measurableSet_Ioo]
      have hsub_mid : Ioo (T / 4) (3 * T / 4) ⊆ Ioo 0 T := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hint_F_sq : IntegrableOn (fun t : ℝ ↦ ‖F_raw t‖ ^ 2) (Ioo 0 T) :=
        ((continuous_norm.comp_continuousOn hF_cont).pow 2).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      refine le_trans ?_ (setIntegral_mono_set hint_F_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_mid))
      set c₀ : ℝ := (T ^ 4 / (256 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2
      refine le_trans ?_ (setIntegral_mono_on
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ c₀) (Ioo (T / 4) (3 * T / 4)))
        (hint_F_sq.mono_set hsub_mid) measurableSet_Ioo fun t ht ↦ ?_)
      · rw [setIntegral_const, Real.volume_real_Ioo,
          show 3 * T / 4 - T / 4 = T / 2 by ring, max_eq_left (by positivity), smul_eq_mul]
        dsimp only [c₀]
        exact le_of_eq (by ring_nf)
      · dsimp only [F_raw]
        have hstep_S : S.realOperator (3 * T / 4) (J (y : H)) =
            S.realOperator (3 * T / 4 - t) (S.realOperator t (J (y : H))) := by
          rw [← ContinuousLinearMap.comp_apply,
            ← S.realOperator_add _ _ (by linarith [ht.2]) (by linarith [ht.1]), sub_add_cancel]
        have hgb_rem := hb.bound (3 * T / 4 - t) (by linarith [ht.2])
        rw [zero_mul, Real.exp_zero, mul_one] at hgb_rem
        have hsq_S : ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 / M ^ 2 ≤
            ‖S.realOperator t (J (y : H))‖ ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hnorm_le : ‖S.realOperator (3 * T / 4) (J (y : H))‖ ≤
              ‖S.realOperator t (J (y : H))‖ * M := by
            rw [hstep_S]
            calc ‖S.realOperator (3 * T / 4 - t) (S.realOperator t (J (y : H)))‖
                ≤ ‖S.realOperator (3 * T / 4 - t)‖ * ‖S.realOperator t (J (y : H))‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * ‖S.realOperator t (J (y : H))‖ :=
                  mul_le_mul_of_nonneg_right hgb_rem (norm_nonneg _)
              _ = ‖S.realOperator t (J (y : H))‖ * M := mul_comm _ _
          exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (mul_pow _ _ 2)
        have hφ_sq : T ^ 4 / 256 ≤ (t * (T - t)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity)
            (by nlinarith [ht.1, ht.2] : T ^ 2 / 16 ≤ t * (T - t)) 2
          linarith [show (T ^ 2 / 16) ^ 2 = T ^ 4 / 256 by ring]
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2]), mul_pow]
        calc c₀
            = (T ^ 4 / 256) * (‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 / M ^ 2) := by
              dsimp [c₀]; ring
          _ ≤ (t * (T - t)) ^ 2 * ‖S.realOperator t (J (y : H))‖ ^ 2 :=
              mul_le_mul hφ_sq hsq_S (by positivity) (sq_nonneg _)
    have hcomb_sq : (T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
        B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2) :=
      hF_lower.trans (hF_le_G.trans (mul_le_mul_of_nonneg_left hG_upper (sq_nonneg B)))
    have hsq_final : ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
        ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcomb_sq (by positivity : 0 ≤ (512 * M ^ 2) / T ^ 5)
      have hL_simp : ((512 * M ^ 2) / T ^ 5) *
          ((T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2) =
          ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 := by
        field_simp [hT.ne', hM_pos.ne']
      have hR_le : ((512 * M ^ 2) / T ^ 5) * (B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2)) ≤
          ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 := by
        have hEq1 : ((512 * M ^ 2) / T ^ 5) * (B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2)) =
            512 * (M ^ 4 * B ^ 2 / T ^ 2 * ‖(y : H)‖ ^ 2) := by field_simp [hT.ne']
        have hEq2 : ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 =
            1024 * (M ^ 4 * B ^ 2 / T ^ 2 * ‖(y : H)‖ ^ 2) := by field_simp [hT.ne']; ring
        rw [hEq1, hEq2]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact (hL_simp ▸ hmul).trans hR_le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_final
  set C₁ : ℝ := max (2 * M * (‖J‖ + 1)) (48 * M ^ 2 * B)
  refine ⟨C₁, by positivity, fun {s} hs ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  by_cases hs1 : s ≤ 1
  · have hgb := hb.bound s hs
    rw [zero_mul, Real.exp_zero, mul_one] at hgb
    have h1s : (2 : ℝ)⁻¹ ≤ (1 + s) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ (by positivity) (by linarith)
    calc ‖S.realOperator s (J y)‖
        ≤ M * (‖J‖ * ‖y‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul_of_nonneg_right hgb (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J y) hM_pos.le))
      _ ≤ (2 * M * (‖J‖ + 1)) * (2 : ℝ)⁻¹ * ‖y‖ := by
          nlinarith [norm_nonneg J, norm_nonneg y, hM_pos]
      _ ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) * ‖y‖ := by gcongr; exact le_max_left _ _
  · push Not at hs1
    set T : ℝ := 4 * s / 3
    have hT_pos : 0 < T := by positivity
    have hs_eq : 3 * T / 4 = s := by dsimp [T]; ring
    have hall_s : ‖S.realOperator s (J y)‖ ≤ (24 * M ^ 2 * B / s) * ‖y‖ := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      set K_op : ℝ := M * ‖J‖ + 24 * M ^ 2 * B / s + 1
      obtain ⟨z, hz_ball, hz_dom⟩ :=
        Metric.dense_iff.mp S.dense_domain y (ε / K_op) (div_pos hε (by positivity))
      have hz_A : z ∈ A.domain := by
        rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]; exact hz_dom
      have hdist : ‖y - z‖ < ε / K_op := by
        simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hz_ball
      have hgb := hb.bound s hs
      rw [zero_mul, Real.exp_zero, mul_one] at hgb
      have hdom_z : ‖S.realOperator s (J z)‖ ≤ (24 * M ^ 2 * B / s) * ‖z‖ := by
        have h := hT_dom hT_pos ⟨z, hz_A⟩
        have hcoef : 32 * M ^ 2 * B / T = 24 * M ^ 2 * B / s := by
          dsimp [T]; field_simp; ring
        rwa [hs_eq, hcoef] at h
      calc ‖S.realOperator s (J y)‖
          ≤ ‖S.realOperator s (J z)‖ + ‖S.realOperator s (J (y - z))‖ := by
            have hlin : S.realOperator s (J y) =
                S.realOperator s (J z) + S.realOperator s (J (y - z)) := by
              rw [← ContinuousLinearMap.map_add, ← ContinuousLinearMap.map_add, add_sub_cancel]
            rw [hlin]
            exact norm_add_le _ _
        _ ≤ (24 * M ^ 2 * B / s) * (‖y‖ + ‖y - z‖) + M * ‖J‖ * ‖y - z‖ := by
            refine add_le_add (hdom_z.trans (mul_le_mul_of_nonneg_left
              (by simpa [sub_sub_cancel] using norm_sub_le y (y - z)) (by positivity))) ?_
            calc ‖S.realOperator s (J (y - z))‖
                ≤ M * ‖J (y - z)‖ := (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hgb (norm_nonneg _))
              _ ≤ M * (‖J‖ * ‖y - z‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J _) hM_pos.le
              _ = M * ‖J‖ * ‖y - z‖ := by ring
        _ = (24 * M ^ 2 * B / s) * ‖y‖ + (M * ‖J‖ + 24 * M ^ 2 * B / s) * ‖y - z‖ := by ring
        _ < (24 * M ^ 2 * B / s) * ‖y‖ + ε := by
            have hk1 : (M * ‖J‖ + 24 * M ^ 2 * B / s) * ‖y - z‖ < K_op * (ε / K_op) :=
              (mul_le_mul_of_nonneg_right (by dsimp [K_op]; linarith) (norm_nonneg _)).trans_lt
                (mul_lt_mul_of_pos_left hdist (by positivity))
            rw [mul_div_cancel₀ _ (by positivity : (K_op : ℝ) ≠ 0)] at hk1
            linarith
    have hs_inv : s⁻¹ ≤ 2 * (1 + s) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith),
        inv_mul_le_iff₀ (by linarith)]; linarith
    calc ‖S.realOperator s (J y)‖
        ≤ (24 * M ^ 2 * B) * s⁻¹ * ‖y‖ := by rw [← div_eq_mul_inv]; exact hall_s
      _ ≤ (24 * M ^ 2 * B) * (2 * (1 + s) ^ (-(1 : ℝ))) * ‖y‖ := by gcongr
      _ = (48 * M ^ 2 * B) * (1 + s) ^ (-(1 : ℝ)) * ‖y‖ := by ring
      _ ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) * ‖y‖ := by gcongr; exact le_max_right _ _

/-- **Batty–Chill–Tomilov (2016), Theorem 7.6 (`γ = 1`):** on a complex Hilbert space `H`,
if `S` is a uniformly bounded complex-linear `C₀`-semigroup with `σ(A) ∩ iℝ = {0}`,
`‖R(i s, A)‖ = O(|s|⁻¹)` as `s → 0`, and `‖R(i s, A)‖ = O(1)` as `|s| → ∞`, then
`‖S(t) ∘L (A(I - A)⁻¹ : H →L[ℝ] H)‖ = O(1 / t)` as `t → ∞`. -/
theorem isSingularPolynomiallyStableOfOrder_one_of_hasSingularResolventGrowth
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (hres : S.HasSingularResolventGrowth hS 1) :
    S.IsSingularPolynomiallyStableOfOrder hS 1 := by
  obtain ⟨_, h_imag, ⟨C₀, hC₀, hsmall⟩, ⟨C₁, hC₁, hlarge⟩⟩ := hres
  set A := S.complexGenerator hS
  have h1 := one_mem_complexGenerator_resolventSet hS hb
  set J := S.singularRangeOp hS hb
  set B : ℝ := max ((C₀ + 1) * ‖A.resolvent 1‖) (C₁ + ‖A.resolvent 1‖) + 1
  have hB_pos : 0 < B := by positivity
  have hcomp : ∀ ω : ℝ, ω ≠ 0 → ‖A.resolvent ((ω : ℂ) * I) ∘L J‖ ≤ B := by
    intro ω hω
    have hω_pos : 0 < |ω| := abs_pos.mpr hω
    by_cases hω1 : |ω| ≤ 1
    · rw [resolvent_comp_singularRangeOp hS hb (h_imag ω hω)]
      have hnorm_z : ‖(ω : ℂ) * I‖ = |ω| := by simp
      calc ‖((ω : ℂ) * I) • (A.resolvent ((ω : ℂ) * I) ∘L A.resolvent 1) - A.resolvent 1‖
          ≤ ‖((ω : ℂ) * I) • (A.resolvent ((ω : ℂ) * I) ∘L A.resolvent 1)‖ + ‖A.resolvent 1‖ :=
            norm_sub_le _ _
        _ ≤ |ω| * (‖A.resolvent ((ω : ℂ) * I)‖ * ‖A.resolvent 1‖) + ‖A.resolvent 1‖ := by
            rw [norm_smul, hnorm_z]
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ |ω| * ((C₀ * |ω| ^ (-(1 : ℝ))) * ‖A.resolvent 1‖) + ‖A.resolvent 1‖ := by
            gcongr; exact hsmall hω_pos hω1
        _ = C₀ * (|ω| * |ω| ^ (-(1 : ℝ))) * ‖A.resolvent 1‖ + ‖A.resolvent 1‖ := by ring
        _ = (C₀ + 1) * ‖A.resolvent 1‖ := by
            rw [Real.rpow_neg_one, mul_inv_cancel₀ hω_pos.ne']; ring
        _ ≤ B := le_trans (le_max_left _ _) (by linarith)
    · push Not at hω1
      have hz1 : ((ω : ℂ) * I) ≠ 1 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp at hre
      rw [resolvent_comp_singularRangeOp_of_ne_one hS hb (h_imag ω hω) hz1]
      have hden : 1 ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := by
        have hre : ((1 : ℂ) - (ω : ℂ) * I).re = 1 := by simp
        calc (1 : ℝ) = |((1 : ℂ) - (ω : ℂ) * I).re| := by simp [hre]
          _ ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := Complex.abs_re_le_norm _
      have hnum : ‖((ω : ℂ) * I) / ((1 : ℂ) - (ω : ℂ) * I)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one, div_le_one (by positivity)]
        have him : |((1 : ℂ) - (ω : ℂ) * I).im| = |ω| := by simp
        calc |ω| = |((1 : ℂ) - (ω : ℂ) * I).im| := him.symm
          _ ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := Complex.abs_im_le_norm _
      have hinv1 : ‖(1 : ℂ) / ((1 : ℂ) - (ω : ℂ) * I)‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_one (by positivity)]; exact hden
      calc ‖(((ω : ℂ) * I) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent ((ω : ℂ) * I) -
            ((1 : ℂ) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent 1‖
          ≤ ‖(((ω : ℂ) * I) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent ((ω : ℂ) * I)‖ +
              ‖((1 : ℂ) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent 1‖ := norm_sub_le _ _
        _ ≤ 1 * C₁ + 1 * ‖A.resolvent 1‖ := by
            rw [norm_smul, norm_smul]
            exact add_le_add (mul_le_mul hnum (hlarge hω1.le) (norm_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _))
        _ ≤ B := by linarith [le_max_right ((C₀ + 1) * ‖A.resolvent 1‖) (C₁ + ‖A.resolvent 1‖)]
  obtain ⟨C_dec, hC_dec, hdecay⟩ := norm_realOperator_comp_le_inv_time_of_comm hS hb hB_pos J
    (fun y hy ↦ singularRangeOp_mem_domain_of_mem_domain hS hb hy)
    (fun t y ↦ by
      simp only [J, singularRangeOp_def, sub_apply, one_apply_eq_self,
        map_sub, S.realOperator_resolvent_comm hS h1 t])
    h_imag hcomp
  refine ⟨le_rfl, M, hb, C_dec, hC_dec, fun {t} ht ↦ ?_⟩
  simpa using hdecay ht

private lemma opNorm_clm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (k : ℕ) : ‖T ^ k‖ ≤ ‖T‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ m ihm =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ihm (norm_nonneg _))

/-- **Higher-order singular decay (`γ ≥ 1`, integer power `m ≥ γ`):**
if `S` satisfies `HasSingularResolventGrowth S hS γ`, then for every integer `m : ℕ` with `γ ≤ m`,
`‖S(t) ∘L ((A(I - A)⁻¹)^m : H →L[ℝ] H)‖ = O(1 / t)` as `t → ∞`. -/
theorem norm_realOperator_singularRangeOp_pow_le_inv_time
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear) {M γ : ℝ}
    (hb : S.HasGrowthBound 0 M) (hres : S.HasSingularResolventGrowth hS γ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmγ : γ ≤ (m : ℝ)) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
      ‖S.realOperator t ∘L ((S.singularRangeOp hS hb ^ m).restrictScalars ℝ)‖ ≤
        C * (1 + t) ^ (-(1 : ℝ)) := by
  obtain ⟨hγ1, h_imag, ⟨C₀, hC₀, hsmall⟩, ⟨C₁, hC₁, hlarge⟩⟩ := hres
  set A := S.complexGenerator hS
  have h1 := one_mem_complexGenerator_resolventSet hS hb
  set J := S.singularRangeOp hS hb
  have hsmall_pow : ∀ k : ℕ, ∃ Bk > 0, ∀ {ω : ℝ}, 0 < |ω| → |ω| ≤ 1 →
      ‖A.resolvent ((ω : ℂ) * I) ∘L (J ^ k)‖ ≤ Bk * |ω| ^ (-max (γ - (k : ℝ)) 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨C₀, hC₀, fun {ω} hω0 hω1 ↦ ?_⟩
      simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
        Nat.cast_zero, sub_zero, max_eq_left (by linarith : (0 : ℝ) ≤ γ)]
      exact hsmall hω0 hω1
    | succ k ih =>
      obtain ⟨Bk, hBk, hih⟩ := ih
      set B_next : ℝ := ‖A.resolvent 1‖ * Bk + ‖A.resolvent 1‖ * ‖J‖ ^ k + 1
      refine ⟨B_next, by positivity, fun {ω} hω0 hω1 ↦ ?_⟩
      have hcomm : A.resolvent ((ω : ℂ) * I) ∘L (J ^ (k + 1)) =
          ((ω : ℂ) * I) • (A.resolvent 1 ∘L (A.resolvent ((ω : ℂ) * I) ∘L (J ^ k))) -
            A.resolvent 1 ∘L (J ^ k) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
          resolvent_comp_singularRangeOp hS hb (h_imag ω (abs_pos.mp hω0))]
        ext v
        have hcomm1 : A.resolvent ((ω : ℂ) * I) (A.resolvent 1 ((J ^ k) v)) =
            A.resolvent 1 (A.resolvent ((ω : ℂ) * I) ((J ^ k) v)) := by
          have h12 := LinearPMap.resolvent_sub_resolvent (h_imag ω (abs_pos.mp hω0)) h1
          have h21 := LinearPMap.resolvent_sub_resolvent h1 (h_imag ω (abs_pos.mp hω0))
          have hsum : (1 - (ω : ℂ) * I) • (A.resolvent ((ω : ℂ) * I) ∘L A.resolvent 1) =
              (1 - (ω : ℂ) * I) • (A.resolvent 1 ∘L A.resolvent ((ω : ℂ) * I)) := by
            rw [← h12, show (1 : ℂ) - (ω : ℂ) * I = -(((ω : ℂ) * I) - 1) by ring,
              neg_smul, ← h21]; abel
          have hne : (1 : ℂ) - (ω : ℂ) * I ≠ 0 := fun h ↦ by
            have := congrArg Complex.re h; simp at this
          have h' := congrArg (· ((J ^ k) v)) hsum
          simp only [smul_apply, ContinuousLinearMap.comp_apply] at h'
          have h'' := congrArg (fun x : H ↦ ((1 : ℂ) - (ω : ℂ) * I)⁻¹ • x) h'
          rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at h''
          exact h''
        simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply]
        dsimp only [A] at hcomm1
        rw [hcomm1]
      rw [hcomm]
      have he1 : 1 - max (γ - (k : ℝ)) 0 ≥ -max (γ - ((k + 1 : ℕ) : ℝ)) 0 := by
        push_cast
        rcases le_total (γ - (k : ℝ)) 0 with hk0 | hk0
        · rw [max_eq_right hk0, max_eq_right (by linarith)]; linarith
        · rw [max_eq_left hk0]
          rcases le_total (γ - ((k : ℝ) + 1)) 0 with hk1 | hk1
          · rw [max_eq_right hk1]; linarith
          · rw [max_eq_left hk1]; linarith
      have hpow1 : |ω| ^ (1 - max (γ - (k : ℝ)) 0) ≤ |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) :=
        Real.rpow_le_rpow_of_exponent_ge hω0 hω1 he1
      have hpow2 : (1 : ℝ) ≤ |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hω0 hω1 (neg_nonpos.mpr (le_max_right _ _))
      have ht1 : ‖((ω : ℂ) * I) • (A.resolvent 1 ∘L (A.resolvent ((ω : ℂ) * I) ∘L (J ^ k)))‖ ≤
          ‖A.resolvent 1‖ * Bk * |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) := by
        rw [norm_smul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one]
        calc |ω| * ‖A.resolvent 1 ∘L (A.resolvent ((ω : ℂ) * I) ∘L (J ^ k))‖
            ≤ |ω| * (‖A.resolvent 1‖ * (Bk * |ω| ^ (-max (γ - (k : ℝ)) 0))) := by
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (hih hω0 hω1) (norm_nonneg _))
          _ = ‖A.resolvent 1‖ * Bk * (|ω| ^ (1 : ℝ) * |ω| ^ (-max (γ - (k : ℝ)) 0)) := by
              rw [Real.rpow_one]; ring
          _ = ‖A.resolvent 1‖ * Bk * |ω| ^ (1 - max (γ - (k : ℝ)) 0) := by
              rw [← Real.rpow_add hω0]; ring_nf
          _ ≤ ‖A.resolvent 1‖ * Bk * |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) :=
              mul_le_mul_of_nonneg_left hpow1 (by positivity)
      have ht2 : ‖A.resolvent 1 ∘L (J ^ k)‖ ≤
          ‖A.resolvent 1‖ * ‖J‖ ^ k * |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) := by
        calc ‖A.resolvent 1 ∘L (J ^ k)‖
            ≤ ‖A.resolvent 1‖ * ‖J‖ ^ k :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (opNorm_clm_pow_le _ _) (norm_nonneg _))
          _ ≤ ‖A.resolvent 1‖ * ‖J‖ ^ k * |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) :=
              le_mul_of_one_le_right (by positivity) hpow2
      calc ‖((ω : ℂ) * I) • (A.resolvent 1 ∘L (A.resolvent ((ω : ℂ) * I) ∘L (J ^ k))) -
            A.resolvent 1 ∘L (J ^ k)‖
          ≤ ‖((ω : ℂ) * I) • (A.resolvent 1 ∘L (A.resolvent ((ω : ℂ) * I) ∘L (J ^ k)))‖ +
              ‖A.resolvent 1 ∘L (J ^ k)‖ := norm_sub_le _ _
        _ ≤ B_next * |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) := by
            calc _ ≤ (‖A.resolvent 1‖ * Bk + ‖A.resolvent 1‖ * ‖J‖ ^ k) *
                    |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) := by linarith
              _ ≤ B_next * |ω| ^ (-max (γ - ((k + 1 : ℕ) : ℝ)) 0) :=
                  mul_le_mul_of_nonneg_right (by dsimp [B_next]; linarith)
                    (Real.rpow_nonneg hω0.le _)
  obtain ⟨Bm, hBm, hBm_bound⟩ := hsmall_pow m
  set B : ℝ := max Bm ((C₁ + ‖A.resolvent 1‖) * ‖J‖ ^ (m - 1)) + 1
  have hcomp : ∀ ω : ℝ, ω ≠ 0 → ‖A.resolvent ((ω : ℂ) * I) ∘L (J ^ m)‖ ≤ B := by
    intro ω hω
    have hω_pos : 0 < |ω| := abs_pos.mpr hω
    by_cases hω1 : |ω| ≤ 1
    · have hmax : -max (γ - (m : ℝ)) 0 = 0 := by
        rw [max_eq_right (by linarith), neg_zero]
      have h := hBm_bound hω_pos hω1
      rw [hmax, Real.rpow_zero, mul_one] at h
      exact h.trans (le_trans (le_max_left _ _) (by linarith))
    · push Not at hω1
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      have hz1 : ((ω : ℂ) * I) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have h1_bound : ‖A.resolvent ((ω : ℂ) * I) ∘L J‖ ≤ C₁ + ‖A.resolvent 1‖ := by
        rw [resolvent_comp_singularRangeOp_of_ne_one hS hb (h_imag ω hω) hz1]
        have hden : 1 ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := by
          calc (1 : ℝ) = |((1 : ℂ) - (ω : ℂ) * I).re| := by simp
            _ ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := Complex.abs_re_le_norm _
        have hnum : ‖((ω : ℂ) * I) / ((1 : ℂ) - (ω : ℂ) * I)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
            mul_one, div_le_one (by positivity)]
          calc |ω| = |((1 : ℂ) - (ω : ℂ) * I).im| := by simp
            _ ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := Complex.abs_im_le_norm _
        have hinv1 : ‖(1 : ℂ) / ((1 : ℂ) - (ω : ℂ) * I)‖ ≤ 1 := by
          rw [norm_div, norm_one, div_le_one (by positivity)]; exact hden
        calc ‖(((ω : ℂ) * I) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent ((ω : ℂ) * I) -
              ((1 : ℂ) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent 1‖
            ≤ ‖(((ω : ℂ) * I) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent ((ω : ℂ) * I)‖ +
                ‖((1 : ℂ) / ((1 : ℂ) - (ω : ℂ) * I)) • A.resolvent 1‖ := norm_sub_le _ _
          _ ≤ 1 * C₁ + 1 * ‖A.resolvent 1‖ := by
              rw [norm_smul, norm_smul]
              exact add_le_add (mul_le_mul hnum (hlarge hω1.le) (norm_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _))
          _ = C₁ + ‖A.resolvent 1‖ := by ring
      rw [hm_eq, pow_succ', ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc]
      calc ‖(A.resolvent ((ω : ℂ) * I) ∘L J) ∘L (J ^ (m - 1))‖
          ≤ ‖A.resolvent ((ω : ℂ) * I) ∘L J‖ * ‖J ^ (m - 1)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C₁ + ‖A.resolvent 1‖) * ‖J‖ ^ (m - 1) :=
            mul_le_mul h1_bound (opNorm_clm_pow_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ B := le_trans (le_max_right _ _) (by linarith)
  have hJm_dom : ∀ k : ℕ, ∀ y : H, y ∈ A.domain → (J ^ k) y ∈ A.domain := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp]
      exact singularRangeOp_mem_domain_of_mem_domain hS hb (ih y hy)
  have hJm_S : ∀ k : ℕ, ∀ t : ℝ, ∀ y : H,
      S.realOperator t ((J ^ k) y) = (J ^ k) (S.realOperator t y) := by
    intro k
    induction k with
    | zero => intro t y; simp
    | succ k ih =>
      intro t y
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      simp only [J, singularRangeOp_def, sub_apply, one_apply_eq_self,
        map_sub, S.realOperator_resolvent_comm hS h1 t]
  exact norm_realOperator_comp_le_inv_time_of_comm hS hb (by positivity) (J ^ m)
    (hJm_dom m) (hJm_S m) h_imag hcomp

end HilbertDecay

/-! ### Section 3: Necessity direction for `γ > 1` via finite-time Laplace identity -/

section Necessity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Finite-time Laplace identity for the complex generator `A`: for every `s ∈ ℝ`, `T > 0`, and
`y : X`, `(i s - A)⁻¹ (I - e^{-i s T} S(T)) y = ∫₀ᵀ e^{-i s t} S(t) y dt` whenever `i s ∈ ρ(A)`. -/
private lemma resolvent_imag_comp_sub_exp_realOperator {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {s T : ℝ} (hT : 0 < T)
    (hs : ((s : ℂ) * I) ∈ (S.complexGenerator hS).resolventSet) (y : X) :
    (S.complexGenerator hS).resolvent ((s : ℂ) * I)
        (y - Complex.exp (-((s : ℂ) * I * (T : ℂ))) • S.realOperator T y) =
      ∫ t in (0 : ℝ)..T, Complex.exp (-((s : ℂ) * I * (t : ℂ))) • S.realOperator t y := by
  set A := S.complexGenerator hS
  set z : ℂ := (s : ℂ) * I
  have hexp_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator t y) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
    exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by fun_prop).continuousOn.smul
      ((S.realOperator_continuousOn_Ici y).mono fun _ ht ↦ ht.1)
  have hdom : ∀ x : A.domain,
      A.resolvent z ((x : X) - Complex.exp (-(z * (T : ℂ))) • S.realOperator T (x : X)) =
        ∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t (x : X) := by
    intro x
    have hx_dom : (x : X) ∈ S.domain := by
      have hx' : (x : X) ∈ S.complexDomain hS := by rw [← S.complexGenerator_domain hS]; exact x.2
      exact (S.mem_complexDomain_iff hS _).mp hx'
    let g : ℝ → X := fun t ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator t (x : X)
    let g' : ℝ → X := fun t ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator t (A x - z • (x : X))
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by fun_prop).continuousOn.smul
        ((S.realOperator_continuousOn_Ici (x : X)).mono fun _ ht ↦ ht.1)
    have hg'_cont : ContinuousOn g' (Icc 0 T) :=
      (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by fun_prop).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
    have hg'_int : IntervalIntegrable g' volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT.le]
    have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t := by
      intro t ht
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(z * (u : ℂ))))
          (-z * Complex.exp (-(z * (t : ℂ)))) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -(z * (u : ℂ))) (-z) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).fun_neg
        simpa [Function.comp_def, mul_comm] using
          (Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp t hlin
      have horbit : HasDerivAt (fun u : ℝ ↦ S.realOperator u (x : X))
          (S.realOperator t (A x)) t := by
        have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨(x : X), hx_dom⟩ ht.1.le).hasDerivAt
          (Ici_mem_nhds ht.1)
        have hgen : S.generator ⟨S.realOperator t (x : X), by
              rw [S.generator_domain]; exact S.realOperator_mem_domain hx_dom⟩ =
            S.realOperator t (A x) := by
          rw [S.realOperator_generator_map ⟨(x : X), hx_dom⟩]
          exact congrArg (S.realOperator t) (S.complexGenerator_apply hS x).symm
        rwa [hgen] at h1
      refine (hexp.smul horbit).congr_deriv ?_
      dsimp only [g']; rw [map_sub, hS.realOperator_map_smul, smul_sub]; module
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hg_cont hg_deriv hg'_int
    have hg0 : g 0 = (x : X) := by simp [g]
    rw [hg0] at hftc
    let RzR : X →L[ℝ] X := (A.resolvent z).restrictScalars ℝ
    have hcomm := congrArg Neg.neg (RzR.intervalIntegral_comp_comm hg'_int)
    rw [hftc, ← intervalIntegral.integral_neg, ← map_neg, neg_sub] at hcomm
    have hsimp : ∫ t in (0 : ℝ)..T, -(RzR (g' t)) =
        ∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t (x : X) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [RzR, g', A, z]
      rw [ContinuousLinearMap.coe_restrictScalars', map_smul,
        ← S.realOperator_resolvent_comm hS hs t,
        ← smul_neg, ← map_neg (S.realOperator t),
        ← map_neg ((S.complexGenerator hS).resolvent _), neg_sub,
        LinearPMap.resolvent_smul_sub_apply hs x]
    rw [← hsimp, hcomm]
    dsimp only [RzR, g]
    rw [ContinuousLinearMap.coe_restrictScalars']
  let LHS : X →L[ℝ] X :=
    (A.resolvent z).restrictScalars ℝ ∘L
      (ContinuousLinearMap.id ℝ X -
        ((Complex.exp (-(z * (T : ℂ))) : ℂ) • S.realOperator T).restrictScalars ℝ)
  have hLHS_apply (v : X) :
      LHS v = A.resolvent z (v - Complex.exp (-(z * (T : ℂ))) • S.realOperator T v) := by
    simp [LHS]
  have hdenseA : Dense (A.domain : Set X) := by
    intro v
    have hu_dom := S.dense_domain v
    rw [mem_closure_iff_seq_limit] at hu_dom ⊢
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hu_dom
    refine ⟨seq, fun n ↦ ?_, hseq_lim⟩
    change seq n ∈ A.domain
    rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]; exact hseq_mem n
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (hdenseA y)
  have hlim1 : Tendsto (fun n ↦ LHS (seq n)) atTop (𝓝 (LHS y)) :=
    (LHS.continuous.tendsto y).comp hseq_lim
  have hlim2 : Tendsto (fun n ↦ LHS (seq n)) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t y)) := by
    have heq_n (n : ℕ) : LHS (seq n) =
        ∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t (seq n) := by
      rw [hLHS_apply]; exact hdom ⟨seq n, hseq_mem n⟩
    simp_rw [heq_n]
    have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hseq_lim).const_mul (M * T))
    have hsub_int : (∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t (seq n)) -
        (∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t y) =
        ∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t (seq n - y) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [map_sub, smul_sub]
      · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
        exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
          fun_prop).continuousOn.smul
          ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
      · exact hexp_int
    rw [hsub_int]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖seq n - y‖)
      fun t ht ↦ ?_).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hT.le), sub_zero]; exact le_of_eq (by ring))
    rw [uIoc_of_le hT.le] at ht
    have hexp_norm : ‖Complex.exp (-(z * (t : ℂ)))‖ = 1 := by
      have hre : (-(z * (t : ℂ))).re = 0 := by simp [z]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hgb := hb.bound t ht.1.le
    rw [zero_mul, Real.exp_zero, mul_one] at hgb
    rw [norm_smul, hexp_norm, one_mul]
    calc ‖S.realOperator t (seq n - y)‖
        ≤ ‖S.realOperator t‖ * ‖seq n - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖seq n - y‖ := mul_le_mul_of_nonneg_right hgb (norm_nonneg _)
  rw [← hLHS_apply]
  exact tendsto_nhds_unique hlim1 hlim2

/-- Algebraic resolvent decomposition `z • R(z, A) y = R(1, A) y + (1 - z) • R(z, A) (J y)`. -/
private lemma smul_resolvent_eq_resolvent_one_add {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet) (y : X) :
    z • (S.complexGenerator hS).resolvent z y =
      (S.complexGenerator hS).resolvent 1 y +
        (1 - z) • (S.complexGenerator hS).resolvent z (S.singularRangeOp hS hb y) := by
  set A := S.complexGenerator hS
  have h1 := one_mem_complexGenerator_resolventSet hS hb
  have hres := congrArg (· y) (LinearPMap.resolvent_sub_resolvent hz h1)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hres
  simp only [singularRangeOp_def, sub_apply, one_apply_eq_self, map_sub, smul_sub]
  have hsub : (1 - z) • A.resolvent z (A.resolvent 1 y) =
      A.resolvent z y - A.resolvent 1 y := hres.symm
  rw [hsub]
  module

/-- **Batty–Chill–Tomilov necessity (`γ > 1`):** on any complex Banach space `X`, if
`σ(A) ∩ iℝ = {0}` and `‖S(t) A(I - A)⁻¹‖ = O(t^{-1/γ})` as `t → ∞` with `γ > 1`, then
`‖R(i s, A)‖ = O(|s|^{-γ})` as `s → 0` and `‖R(i s, A)‖ = O(1)` as `|s| → ∞`. -/
theorem hasSingularResolventGrowth_of_isSingularPolynomiallyStableOfOrder
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {γ : ℝ} (hγ : 1 < γ)
    (h_imag : ∀ s : ℝ, s ≠ 0 → ((s : ℂ) * I) ∈ (S.complexGenerator hS).resolventSet)
    (hstab : S.IsSingularPolynomiallyStableOfOrder hS γ) :
    S.HasSingularResolventGrowth hS γ := by
  obtain ⟨_, M, hb, C, hC, hdecay⟩ := hstab
  set A := S.complexGenerator hS
  set J := S.singularRangeOp hS hb
  set JR := J.restrictScalars ℝ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hq_pos : 0 < 1 - 1 / γ := sub_pos.mpr ((div_lt_one hγ_pos).mpr hγ)
  have hint_T : ∀ {T : ℝ}, 0 < T →
      ∫ t in (0 : ℝ)..T, C * (1 + t) ^ (-(1 / γ)) ≤ (C / (1 - 1 / γ)) * T ^ (1 - 1 / γ) := by
    intro T hT
    have hci_L : IntervalIntegrable (fun t : ℝ ↦ C * (1 + t) ^ (-(1 / γ))) volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
      exact continuousOn_const.mul
        ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t).continuousOn.rpow_const
          fun t ht ↦ Or.inl (by linarith [ht.1]))
    have hci_R : IntervalIntegrable (fun t : ℝ ↦ C * t ^ (-(1 / γ))) volume 0 T :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith [(div_lt_one hγ_pos).mpr hγ])).const_mul C
    have hmono_oo : ∫ t in (0 : ℝ)..T, C * (1 + t) ^ (-(1 / γ)) ≤
        ∫ t in (0 : ℝ)..T, C * t ^ (-(1 / γ)) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine setIntegral_mono_on hci_L.1 hci_R.1 measurableSet_Ioc fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht.1 (by linarith) (neg_nonpos.mpr (by positivity))) hC.le
    refine hmono_oo.trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith [(div_lt_one hγ_pos).mpr hγ])),
      Real.zero_rpow (by linarith), sub_zero,
      show -(1 / γ) + 1 = 1 - 1 / γ by ring]
    exact le_of_eq (by ring)
  have hkey : ∀ {s T : ℝ}, s ≠ 0 → 0 < T →
      (1 + |s|) * (C * (1 + T) ^ (-(1 / γ))) ≤ |s| / 2 →
      ‖A.resolvent ((s : ℂ) * I)‖ ≤
        (2 / |s|) * (‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ))) := by
    intro s T hs hT habs
    set z : ℂ := (s : ℂ) * I
    have hz := h_imag s hs
    have hs_pos : 0 < |s| := abs_pos.mpr hs
    have h1_le : (|s| / 2) * ‖A.resolvent z‖ ≤
        ‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) := by
      have hfull : |s| * ‖A.resolvent z‖ ≤
          ‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) +
            (|s| / 2) * ‖A.resolvent z‖ := by
        have hbound_y : ∀ y : X, ‖y‖ ≤ 1 →
            |s| * ‖A.resolvent z y‖ ≤
              ‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) +
                (|s| / 2) * ‖A.resolvent z‖ := by
          intro y hy1
          have hdecomp := smul_resolvent_eq_resolvent_one_add hS hb hz y
          have hnorm_lhs : ‖z • A.resolvent z y‖ = |s| * ‖A.resolvent z y‖ := by
            rw [norm_smul]; simp [z]
          rw [← hnorm_lhs, hdecomp]
          have h1z : ‖(1 : ℂ) - z‖ ≤ 1 + |s| := by
            calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
              _ = 1 + |s| := by simp [z]
          have hlap := resolvent_imag_comp_sub_exp_realOperator hS hb hT hz (J y)
          have hRzJ : A.resolvent z (J y) =
              (∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t (J y)) +
                Complex.exp (-(z * (T : ℂ))) • A.resolvent z ((S.realOperator T ∘L JR) y) := by
            dsimp only [A, z] at hlap ⊢
            rw [← hlap, map_sub, map_smul]
            exact (sub_add_cancel _ _).symm
          have hexp_T : ‖Complex.exp (-(z * (T : ℂ)))‖ = 1 := by
            rw [Complex.norm_exp]; simp [z]
          have hint_norm :
              ‖∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) • S.realOperator t (J y)‖ ≤
                (C / (1 - 1 / γ)) * T ^ (1 - 1 / γ) := by
            have hci : IntervalIntegrable
                (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator t (J y)) volume 0 T := by
              apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
              exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
                fun_prop).continuousOn.smul
                ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
            have hci2 : IntervalIntegrable (fun t : ℝ ↦ C * (1 + t) ^ (-(1 / γ))) volume 0 T := by
              apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
              exact continuousOn_const.mul
                ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t).continuousOn.rpow_const
                  fun t ht ↦ Or.inl (by linarith [ht.1]))
            refine ((intervalIntegral.norm_integral_le_integral_norm hT.le).trans ?_).trans
              (hint_T hT)
            refine intervalIntegral.integral_mono_on hT.le hci.norm hci2 fun t ht ↦ ?_
            have hexp_t : ‖Complex.exp (-(z * (t : ℂ)))‖ = 1 := by
              rw [Complex.norm_exp]; simp [z]
            rw [norm_smul, hexp_t, one_mul,
              show S.realOperator t (J y) = (S.realOperator t ∘L JR) y by rfl]
            exact ((ContinuousLinearMap.le_opNorm _ y).trans
              (mul_le_of_le_one_right (norm_nonneg _) hy1)).trans (hdecay ht.1)
          have hRzJ_norm : ‖A.resolvent z (J y)‖ ≤
              (C / (1 - 1 / γ)) * T ^ (1 - 1 / γ) +
                ‖A.resolvent z‖ * (C * (1 + T) ^ (-(1 / γ))) := by
            rw [hRzJ]
            refine (norm_add_le _ _).trans (add_le_add hint_norm ?_)
            rw [norm_smul, hexp_T, one_mul]
            refine (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            exact ((ContinuousLinearMap.le_opNorm _ y).trans
              (mul_le_of_le_one_right (norm_nonneg _) hy1)).trans (hdecay hT.le)
          calc ‖A.resolvent 1 y + (1 - z) • A.resolvent z (J y)‖
              ≤ ‖A.resolvent 1 y‖ + ‖(1 - z) • A.resolvent z (J y)‖ := norm_add_le _ _
            _ ≤ ‖A.resolvent 1‖ + (1 + |s|) *
                  ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ) +
                    ‖A.resolvent z‖ * (C * (1 + T) ^ (-(1 / γ)))) := by
                refine add_le_add
                  ((ContinuousLinearMap.le_opNorm _ y).trans
                    (mul_le_of_le_one_right (norm_nonneg _) hy1)) ?_
                rw [norm_smul]
                exact mul_le_mul h1z hRzJ_norm (norm_nonneg _) (by positivity)
            _ = ‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) +
                  ((1 + |s|) * (C * (1 + T) ^ (-(1 / γ)))) * ‖A.resolvent z‖ := by ring
            _ ≤ ‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) +
                  (|s| / 2) * ‖A.resolvent z‖ := by
                gcongr
        have hop := ContinuousLinearMap.opNorm_le_bound (A.resolvent z)
          (by positivity : 0 ≤ (‖A.resolvent 1‖ +
            (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) +
            (|s| / 2) * ‖A.resolvent z‖) / |s|)
          fun y ↦ by
            by_cases hy0 : y = 0
            · subst hy0; simp
            · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
              have hunit := hbound_y (‖y‖⁻¹ • y) (by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
                  inv_mul_cancel₀ hy_pos.ne'])
              have hA_smul : A.resolvent z (‖y‖⁻¹ • y) = ‖y‖⁻¹ • A.resolvent z y :=
                ((A.resolvent z).restrictScalars ℝ).map_smul ‖y‖⁻¹ y
              rw [hA_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos)] at hunit
              rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos, mul_comm _ |s|]
              have hmul := mul_le_mul_of_nonneg_left hunit hy_pos.le
              have hcancel :
                  ‖y‖ * (|s| * (‖y‖⁻¹ * ‖A.resolvent z y‖)) = |s| * ‖A.resolvent z y‖ := by
                calc ‖y‖ * (|s| * (‖y‖⁻¹ * ‖A.resolvent z y‖))
                    = (‖y‖ * ‖y‖⁻¹) * (|s| * ‖A.resolvent z y‖) := by ring
                  _ = 1 * (|s| * ‖A.resolvent z y‖) := by rw [mul_inv_cancel₀ hy_pos.ne']
                  _ = |s| * ‖A.resolvent z y‖ := one_mul _
              linarith
        rw [le_div_iff₀ hs_pos, mul_comm] at hop; exact hop
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos, mul_comm]; linarith
  refine ⟨hγ.le, h_imag, ?_, ?_⟩
  · set K₀ : ℝ := 2 * ‖A.resolvent 1‖ + 4 * (C / (1 - 1 / γ)) * (4 * C) ^ (γ - 1) + 1
    refine ⟨K₀, by positivity, fun {s} hs0 hs1 ↦ ?_⟩
    have hs_ne : s ≠ 0 := abs_pos.mp hs0
    set T : ℝ := (4 * C / |s|) ^ γ
    have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
    have hT_pow : T ^ (-(1 / γ)) = |s| / (4 * C) := by
      dsimp [T]; rw [← Real.rpow_mul (by positivity), mul_neg, mul_one_div_cancel hγ_pos.ne',
        Real.rpow_neg_one, inv_div]
    have habs : (1 + |s|) * (C * (1 + T) ^ (-(1 / γ))) ≤ |s| / 2 := by
      have h1T : (1 + T) ^ (-(1 / γ)) ≤ T ^ (-(1 / γ)) :=
        Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (neg_nonpos.mpr (by positivity))
      calc (1 + |s|) * (C * (1 + T) ^ (-(1 / γ)))
          ≤ 2 * (C * (|s| / (4 * C))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (h1T.trans_eq hT_pow) hC.le)
              (by positivity) zero_le_two
        _ = |s| / 2 := by field_simp [hC.ne']; ring
    have hT_q : T ^ (1 - 1 / γ) = (4 * C) ^ (γ - 1) * |s| ^ (1 - γ) := by
      dsimp [T]; rw [← Real.rpow_mul (by positivity),
        show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ_pos.ne'],
        Real.div_rpow (by positivity) hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le, neg_sub]
    calc ‖A.resolvent ((s : ℂ) * I)‖
        ≤ (2 / |s|) * (‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ))) :=
          hkey hs_ne hT_pos habs
      _ ≤ (2 / |s|) * (‖A.resolvent 1‖ + 2 * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ))) := by
          gcongr; linarith
      _ = 2 * ‖A.resolvent 1‖ * |s|⁻¹ +
            4 * (C / (1 - 1 / γ)) * (4 * C) ^ (γ - 1) * (|s|⁻¹ * |s| ^ (1 - γ)) := by
          rw [hT_q]; ring
      _ ≤ (2 * ‖A.resolvent 1‖ + 4 * (C / (1 - 1 / γ)) * (4 * C) ^ (γ - 1)) * |s| ^ (-γ) := by
          have h_inv_le : |s|⁻¹ ≤ |s| ^ (-γ) := by
            rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
          have h_prod : |s|⁻¹ * |s| ^ (1 - γ) = |s| ^ (-γ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]; ring_nf
          rw [h_prod]
          nlinarith [norm_nonneg (A.resolvent 1),
            show 0 ≤ 4 * (C / (1 - 1 / γ)) * (4 * C) ^ (γ - 1) by positivity]
      _ ≤ K₀ * |s| ^ (-γ) :=
          mul_le_mul_of_nonneg_right (by dsimp [K₀]; linarith) (Real.rpow_nonneg hs0.le _)
  · set T : ℝ := (4 * C + 1) ^ γ
    have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
    have hT_pow : T ^ (-(1 / γ)) = (4 * C + 1)⁻¹ := by
      dsimp [T]; rw [← Real.rpow_mul (by positivity), mul_neg, mul_one_div_cancel hγ_pos.ne',
        Real.rpow_neg_one]
    set K₁ : ℝ := 2 * ‖A.resolvent 1‖ + 4 * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) + 1
    refine ⟨K₁, by positivity, fun {s} hs1 ↦ ?_⟩
    have hs0 : 0 < |s| := lt_of_lt_of_le zero_lt_one hs1
    have hs_ne : s ≠ 0 := abs_pos.mp hs0
    have habs : (1 + |s|) * (C * (1 + T) ^ (-(1 / γ))) ≤ |s| / 2 := by
      have h1T : (1 + T) ^ (-(1 / γ)) ≤ T ^ (-(1 / γ)) :=
        Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (neg_nonpos.mpr (by positivity))
      have hC_le : C * (4 * C + 1)⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc (1 + |s|) * (C * (1 + T) ^ (-(1 / γ)))
          ≤ (2 * |s|) * (1 / 4) :=
            mul_le_mul (by linarith)
              ((mul_le_mul_of_nonneg_left (h1T.trans_eq hT_pow) hC.le).trans hC_le)
              (by positivity) (by positivity)
        _ = |s| / 2 := by ring
    have h2s : 2 / |s| ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
    have h1s_div : (1 + |s|) / |s| ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
    calc ‖A.resolvent ((s : ℂ) * I)‖
        ≤ (2 / |s|) * (‖A.resolvent 1‖ + (1 + |s|) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ))) :=
          hkey hs_ne hT_pos habs
      _ = (2 / |s|) * ‖A.resolvent 1‖ +
            (2 * ((1 + |s|) / |s|)) * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) := by ring
      _ ≤ 2 * ‖A.resolvent 1‖ + 4 * ((C / (1 - 1 / γ)) * T ^ (1 - 1 / γ)) :=
          add_le_add (mul_le_mul_of_nonneg_right h2s (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ ≤ K₁ := by dsimp [K₁]; linarith

end Necessity

/-! ### Section 4: Concrete Nontrivial Witness on `ℂ` -/

section Witness

/-- The zero-generator semigroup `ofBounded (0 : ℂ →L[ℝ] ℂ)` is complex-linear. -/
theorem isComplexLinear_ofBounded_zero :
    (StronglyContinuousSemigroup.ofBounded (0 : ℂ →L[ℝ] ℂ)).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c z
  simp [StronglyContinuousSemigroup.ofBounded_apply, NormedSpace.exp_zero]

/-- On `ℂ`, the identity semigroup `S(t) = id` (`ofBounded (0 : ℂ →L[ℝ] ℂ)`) has generator `A = 0`
with `σ(A) ∩ iℝ = {0}`, `‖R(i s, 0)‖ = |s|⁻¹`, and `S(t) A(I - A)⁻¹ = 0 = O(1 / t)`. -/
theorem ofBounded_zero_hasSingularResolventGrowth_one :
    (StronglyContinuousSemigroup.ofBounded (0 : ℂ →L[ℝ] ℂ)).HasSingularResolventGrowth
      isComplexLinear_ofBounded_zero 1 := by
  set S := StronglyContinuousSemigroup.ofBounded (0 : ℂ →L[ℝ] ℂ)
  set A₀ := S.complexGenerator isComplexLinear_ofBounded_zero
  have hgen : A₀ = (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := by
    refine LinearPMap.ext ?_ fun z hf hg ↦ ?_
    · ext z
      simp [A₀, S, StronglyContinuousSemigroup.complexGenerator_domain,
        StronglyContinuousSemigroup.mem_complexDomain_iff,
        StronglyContinuousSemigroup.ofBounded_domain_eq_top]
    · rw [StronglyContinuousSemigroup.complexGenerator_apply]
      have h0 : S.generator ⟨z, by
          rwa [S.generator_domain, ← S.mem_complexDomain_iff isComplexLinear_ofBounded_zero,
            ← S.complexGenerator_domain isComplexLinear_ofBounded_zero]⟩ = 0 := by
        generalize_proofs h1'
        revert h1'
        rw [StronglyContinuousSemigroup.ofBounded_generator]
        intro _
        rfl
      simp [h0]
  have hA₀_zero : ∀ x : A₀.domain, A₀ x = 0 := by
    rw [hgen]
    exact fun _ ↦ rfl
  have hres_mem : ∀ s : ℝ, s ≠ 0 → ((s : ℂ) * I) ∈ A₀.resolventSet := by
    intro s hs
    have hne : (s : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero
    rw [LinearPMap.mem_resolventSet_iff]
    refine ⟨(((s : ℂ) * I)⁻¹ • ContinuousLinearMap.id ℂ ℂ),
      fun _ ↦ by rw [hgen]; exact trivial, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [hA₀_zero, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
        mul_inv_cancel₀ hne, one_smul]
    · rw [hA₀_zero, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
  have hres_norm : ∀ s : ℝ, s ≠ 0 → ‖A₀.resolvent ((s : ℂ) * I)‖ ≤ |s|⁻¹ := by
    intro s hs
    have hne : (s : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero
    have hinv : A₀.resolvent ((s : ℂ) * I) =
        (((s : ℂ) * I)⁻¹ • ContinuousLinearMap.id ℂ ℂ) := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      have hsol := A₀.apply_resolvent (hres_mem s hs) y
      rw [hA₀_zero] at hsol
      have hmul := eq_of_sub_eq_zero hsol.symm
      conv_rhs => rw [← hmul]
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hinv, norm_smul, norm_inv, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, ContinuousLinearMap.norm_id, mul_one]
  refine ⟨le_rfl, hres_mem, ⟨1, zero_lt_one, fun {s} hs0 _ ↦ ?_⟩,
    ⟨1, zero_lt_one, fun {s} hs1 ↦ ?_⟩⟩
  · rw [one_mul, Real.rpow_neg_one]; exact hres_norm s (abs_pos.mp hs0)
  · exact (hres_norm s (abs_pos.mp (lt_of_lt_of_le zero_lt_one hs1))).trans
      (inv_le_one_of_one_le₀ hs1)

/-- Corollary on `ℂ`: `S(t) = id` satisfies
`IsSingularPolynomiallyStableOfOrder isComplexLinear_ofBounded_zero 1`. -/
theorem ofBounded_zero_isSingularPolynomiallyStableOfOrder_one :
    (StronglyContinuousSemigroup.ofBounded (0 : ℂ →L[ℝ] ℂ)).IsSingularPolynomiallyStableOfOrder
      isComplexLinear_ofBounded_zero 1 := by
  have hb : (StronglyContinuousSemigroup.ofBounded (0 : ℂ →L[ℝ] ℂ)).HasGrowthBound 0 1 := by
    simpa using StronglyContinuousSemigroup.ofBounded_hasGrowthBound (0 : ℂ →L[ℝ] ℂ)
  exact isSingularPolynomiallyStableOfOrder_one_of_hasSingularResolventGrowth
    isComplexLinear_ofBounded_zero hb ofBounded_zero_hasSingularResolventGrowth_one

end Witness

end StronglyContinuousSemigroup

end TauCeti.Semigroups

end
