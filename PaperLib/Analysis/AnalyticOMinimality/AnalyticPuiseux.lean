module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.Analysis.AnalyticOMinimality.SubanalyticStructure
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Convergent Puiseux Expansions and Definable Choice in $\mathbb{R}_{\mathrm{an}}^*$

This file proves the 1-dimensional analytic asymptotics, piecewise analyticity, and global
definable choice for
$\mathbb{R}_{\mathrm{an}}^* = (\mathbb{R}, <, +, \cdot, (\mathcal{F}_{\mathrm{an}}),
(\cdot)^{-1}, (\cdot)^{1/(d+1)})$:

1. **Convergent Puiseux series at $+\infty$** (`Real.IsPuiseuxAtTop`): every unary
   `Real.anStarFamily`-term function, and hence every unary function definable in
   `Real.anStarOMinimalStructure`, admits a convergent Puiseux expansion
   `f ((t ^ N)⁻¹) = t ^ k * h t` near `0⁺` with `N > 0`, `k : ℤ`, and `AnalyticAt ℝ h 0`.
2. **Global definable choice** (`Real.exists_definableMap_choice_anStar`): derived directly from
   `Real.exists_isTermFun_witness_anStar` and `Real.hasQuantifierElimination_anStarFamily`.
3. **Piecewise real analyticity** (`Real.exists_finite_not_analyticAt_of_definable_anStar`):
   every unary function definable in `Real.anStarOMinimalStructure` is real analytic outside a
   finite subset of `ℝ`.
4. **Growth obstructions**: polynomial boundedness (`Real.not_exp_lt_of_isPuiseuxAtTop`),
   rationality of definable exponents (`Real.rat_of_rpow_isPuiseuxAtTop`), and non-definability
   of logarithmic growth (`Real.not_log_bounds_of_isPuiseuxAtTop`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Topology

namespace Real

/-! ### 1. The O-Minimal Structure $\mathbb{R}_{\mathrm{an}}^*$ -/

/-- The geometric o-minimal structure on `ℝ` induced by `realExpansion anStarFamily`. -/
noncomputable def anStarOMinimalStructure : OMinimalStructure :=
  toOMinimalStructureOfRealExpansion isStronglyOMinimal_anStarFamily.isOMinimal

lemma anStarOMinimalStructure_def :
    anStarOMinimalStructure =
      toOMinimalStructureOfRealExpansion isStronglyOMinimal_anStarFamily.isOMinimal := rfl

lemma anStarOMinimalStructure_isDefinable_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    anStarOMinimalStructure.IsDefinable S ↔
      (Set.univ : Set ℝ).Definable (realExpansion anStarFamily) S :=
  toOMinimalStructureOfRealExpansion_isDefinable_iff _

lemma anStarOMinimalStructure_isDefinable_iff_isQF {n : ℕ} {S : Set (Fin n → ℝ)} :
    anStarOMinimalStructure.IsDefinable S ↔ IsQFDefinableIn anStarFamily S :=
  anStarOMinimalStructure_isDefinable_iff.trans
    (isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
      hasQuantifierElimination_anStarFamily)

lemma isDefinableFun_of_isTermFun_anStar {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun anStarFamily f) :
    anStarOMinimalStructure.IsDefinableFun Set.univ f := by
  rw [OMinimalStructure.isDefinableFun_iff, anStarOMinimalStructure_isDefinable_iff_isQF]
  have hle : IsQFDefinableIn anStarFamily
      {z : Fin (n + 1) → ℝ | f (Fin.init z) ≤ z (Fin.last n)} :=
    IsQFDefinableIn.sublevel (hf.comp_vec fun i ↦ IsTermFun.proj i.castSucc)
      (IsTermFun.proj (Fin.last n))
  have hge : IsQFDefinableIn anStarFamily
      {z : Fin (n + 1) → ℝ | z (Fin.last n) ≤ f (Fin.init z)} :=
    IsQFDefinableIn.sublevel (IsTermFun.proj (Fin.last n))
      (hf.comp_vec fun i ↦ IsTermFun.proj i.castSucc)
  refine (hle.inter hge).of_eq ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-! ### 2. Convergent Puiseux Expansions at $+\infty$ -/

/-- A function `f : ℝ → ℝ` has a convergent Puiseux expansion at $+\infty$ if there exist
`N > 0`, `k : ℤ`, and a function `h : ℝ → ℝ` analytic at `0` such that
`f ((t ^ N)⁻¹) = t ^ k * h t` for all sufficiently small `t > 0`. -/
def IsPuiseuxAtTop (f : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (k : ℤ) (h : ℝ → ℝ),
    0 < N ∧ AnalyticAt ℝ h 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = t ^ k * h t

lemma isPuiseuxAtTop_def (f : ℝ → ℝ) :
    IsPuiseuxAtTop f =
      ∃ (N : ℕ) (k : ℤ) (h : ℝ → ℝ),
        0 < N ∧ AnalyticAt ℝ h 0 ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = t ^ k * h t := rfl

private lemma tendsto_inv_pow_atTop {N : ℕ} (hN : 0 < N) :
    Tendsto (fun t : ℝ ↦ (t ^ N)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ N) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ pow_pos ht N⟩
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ N) (0 : ℝ) := (continuous_pow N).continuousAt
    have h0 : (0 : ℝ) ^ N = 0 := zero_pow hN.ne'
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_inv_nhdsGT_zero.comp hpow

private lemma tendsto_pow_nhdsGT_zero {d : ℕ} (hd : 0 < d) :
    Tendsto (fun t : ℝ ↦ t ^ d) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ pow_pos ht d⟩
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ d) (0 : ℝ) := (continuous_pow d).continuousAt
  have h0 : (0 : ℝ) ^ d = 0 := zero_pow hd.ne'
  exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds

private lemma eventually_atTop_of_inv_pow {N : ℕ} (hN : 0 < N) {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝[>] (0 : ℝ), P ((t ^ N)⁻¹)) : ∀ᶠ x in atTop, P x := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP
  rcases hP with ⟨δ, hδ, hball⟩
  rw [Filter.eventually_atTop]
  refine ⟨((δ / 2) ^ N)⁻¹ + 1, fun x hx ↦ ?_⟩
  have hpos1 : 0 < (δ / 2) ^ N := pow_pos (half_pos hδ) N
  have hxpos : 0 < x := by
    have hinv : 0 < ((δ / 2) ^ N)⁻¹ := inv_pos.mpr hpos1
    linarith
  let t : ℝ := (x⁻¹) ^ ((N : ℝ)⁻¹)
  have htpos : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hxpos) _
  have htpow : t ^ N = x⁻¹ := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hxpos).le,
      inv_mul_cancel₀ hNne, Real.rpow_one]
  have htlt : t < δ := by
    have hlt1 : x⁻¹ < (δ / 2) ^ N := by
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hpos1) (by linarith)
    have hlt2 : t ^ N < (δ / 2) ^ N := by rwa [htpow]
    have hlt3 : t < δ / 2 := by
      by_contra hge
      exact not_lt_of_ge (pow_le_pow_left₀ (half_pos hδ).le (not_lt.mp hge) N) hlt2
    linarith
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact htlt
  have hres := hball hdist htpos
  rwa [htpow, inv_inv] at hres

private lemma analyticAt_rpow_const_of_pos {x r : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun y : ℝ ↦ y ^ r) x := by
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ Real.exp (Real.log y * r)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp'
  refine h1.congr ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact (Real.rpow_def_of_pos hy r).symm

theorem IsPuiseuxAtTop.of_eventuallyEq_atTop {f g : ℝ → ℝ}
    (hfg : f =ᶠ[atTop] g) (hg : IsPuiseuxAtTop g) : IsPuiseuxAtTop f := by
  rcases hg with ⟨N, k, h, hN, hh, hev⟩
  refine ⟨N, k, h, hN, hh, ?_⟩
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = g ((t ^ N)⁻¹) :=
    (tendsto_inv_pow_atTop hN).eventually hfg
  filter_upwards [h1, hev] with t ht1 ht2
  exact ht1.trans ht2

@[simp]
theorem isPuiseuxAtTop_const (c : ℝ) : IsPuiseuxAtTop (fun _ : ℝ ↦ c) :=
  ⟨1, 0, fun _ ↦ c, Nat.one_pos, analyticAt_const,
    Filter.Eventually.of_forall fun _ ↦ by simp⟩

theorem isPuiseuxAtTop_id : IsPuiseuxAtTop (fun x : ℝ ↦ x) :=
  ⟨1, -1, fun _ ↦ 1, Nat.one_pos, analyticAt_const,
    Filter.Eventually.of_forall fun t ↦ by simp⟩

private lemma IsPuiseuxAtTop.refine_pow {f : ℝ → ℝ} {N d : ℕ} {k : ℤ} {h : ℝ → ℝ}
    (hd : 0 < d) (hh : AnalyticAt ℝ h 0)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = t ^ k * h t) :
    AnalyticAt ℝ (fun t ↦ h (t ^ d)) 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ (N * d))⁻¹) = t ^ (k * d) * h (t ^ d) := by
  have hpow_an : AnalyticAt ℝ (fun t : ℝ ↦ t ^ d) 0 := analyticAt_id.pow d
  have h0 : (0 : ℝ) ^ d = 0 := zero_pow hd.ne'
  refine ⟨hh.comp_of_eq hpow_an h0, ?_⟩
  have hev' := (tendsto_pow_nhdsGT_zero hd).eventually hev
  filter_upwards [hev', self_mem_nhdsWithin] with t ht _
  have h1 : (t ^ d) ^ N = t ^ (N * d) := by rw [← pow_mul, mul_comm]
  have h2 : (t ^ d) ^ k = t ^ (k * d) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  rw [h1, h2] at ht
  exact ht

theorem IsPuiseuxAtTop.add {f g : ℝ → ℝ} (hf : IsPuiseuxAtTop f) (hg : IsPuiseuxAtTop g) :
    IsPuiseuxAtTop (fun x ↦ f x + g x) := by
  rcases hf with ⟨N₁, k₁, h₁, hN₁, hh₁, hev₁⟩
  rcases hg with ⟨N₂, k₂, h₂, hN₂, hh₂, hev₂⟩
  obtain ⟨hh₁', hev₁'⟩ := IsPuiseuxAtTop.refine_pow hN₂ hh₁ hev₁
  obtain ⟨hh₂', hev₂'⟩ := IsPuiseuxAtTop.refine_pow hN₁ hh₂ hev₂
  let N := N₁ * N₂
  let k := min (k₁ * N₂) (k₂ * N₁)
  let d₁ : ℕ := (k₁ * N₂ - k).toNat
  let d₂ : ℕ := (k₂ * N₁ - k).toNat
  have hk₁ : k + (d₁ : ℤ) = k₁ * N₂ := by
    have hle : k ≤ k₁ * N₂ := min_le_left _ _
    dsimp only [d₁]; omega
  have hk₂ : k + (d₂ : ℤ) = k₂ * N₁ := by
    have hle : k ≤ k₂ * N₁ := min_le_right _ _
    dsimp only [d₂]; omega
  refine ⟨N, k, fun t ↦ t ^ d₁ * h₁ (t ^ N₂) + t ^ d₂ * h₂ (t ^ N₁),
    Nat.mul_pos hN₁ hN₂,
    ((analyticAt_id.pow d₁).mul hh₁').add ((analyticAt_id.pow d₂).mul hh₂'), ?_⟩
  filter_upwards [hev₁', hev₂', self_mem_nhdsWithin] with t ht₁ ht₂ htpos
  have hne : t ≠ 0 := ne_of_gt htpos
  have hcomm : N₂ * N₁ = N := Nat.mul_comm N₂ N₁
  rw [hcomm] at ht₂
  change f ((t ^ N)⁻¹) + g ((t ^ N)⁻¹) = _
  rw [ht₁, ht₂, mul_add]
  congr 1
  · rw [← mul_assoc, ← zpow_natCast t d₁, ← zpow_add₀ hne, hk₁]
  · rw [← mul_assoc, ← zpow_natCast t d₂, ← zpow_add₀ hne, hk₂]

theorem IsPuiseuxAtTop.mul {f g : ℝ → ℝ} (hf : IsPuiseuxAtTop f) (hg : IsPuiseuxAtTop g) :
    IsPuiseuxAtTop (fun x ↦ f x * g x) := by
  rcases hf with ⟨N₁, k₁, h₁, hN₁, hh₁, hev₁⟩
  rcases hg with ⟨N₂, k₂, h₂, hN₂, hh₂, hev₂⟩
  obtain ⟨hh₁', hev₁'⟩ := IsPuiseuxAtTop.refine_pow hN₂ hh₁ hev₁
  obtain ⟨hh₂', hev₂'⟩ := IsPuiseuxAtTop.refine_pow hN₁ hh₂ hev₂
  refine ⟨N₁ * N₂, k₁ * N₂ + k₂ * N₁, fun t ↦ h₁ (t ^ N₂) * h₂ (t ^ N₁),
    Nat.mul_pos hN₁ hN₂, hh₁'.mul hh₂', ?_⟩
  filter_upwards [hev₁', hev₂', self_mem_nhdsWithin] with t ht₁ ht₂ htpos
  have hcomm : N₂ * N₁ = N₁ * N₂ := Nat.mul_comm N₂ N₁
  rw [hcomm] at ht₂
  change f ((t ^ (N₁ * N₂))⁻¹) * g ((t ^ (N₁ * N₂))⁻¹) = _
  rw [ht₁, ht₂, zpow_add₀ (ne_of_gt htpos)]
  ring

private lemma IsPuiseuxAtTop.eventually_zero_or_normal {f : ℝ → ℝ} (hf : IsPuiseuxAtTop f) :
    (f =ᶠ[atTop] 0) ∨
      ∃ (N : ℕ) (e : ℤ) (u : ℝ → ℝ),
        0 < N ∧ AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = t ^ e * u t := by
  rcases hf with ⟨N, k, h, hN, hh, hev⟩
  cases hord : analyticOrderAt h (0 : ℝ) with
  | top =>
    left
    have hzero : h =ᶠ[𝓝 (0 : ℝ)] 0 := analyticOrderAt_eq_top.mp hord
    have hzero' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = 0 := by
      filter_upwards [hev, nhdsWithin_le_nhds hzero] with t ht hzt
      have hzt' : h t = 0 := hzt
      rw [ht, hzt', mul_zero]
    exact eventually_atTop_of_inv_pow hN hzero'
  | coe m =>
    right
    obtain ⟨u, hu, hu0, hfact⟩ := (hh.analyticOrderAt_eq_natCast).mp hord
    refine ⟨N, k + (m : ℤ), u, hN, hu, hu0, ?_⟩
    filter_upwards [hev, nhdsWithin_le_nhds hfact, self_mem_nhdsWithin] with t ht hft htpos
    rw [ht, hft, sub_zero, smul_eq_mul, ← mul_assoc, zpow_add₀ (ne_of_gt htpos), zpow_natCast]

private lemma IsPuiseuxAtTop.invUnary {f : ℝ → ℝ} (hf : IsPuiseuxAtTop f) :
    IsPuiseuxAtTop (fun x ↦ dmmInvFun ![f x]) := by
  rcases hf.eventually_zero_or_normal with hzero | ⟨N, e, u, hN, hu, hu0, hev⟩
  · refine (isPuiseuxAtTop_const 0).of_eventuallyEq_atTop ?_
    filter_upwards [hzero] with x hx
    simp only [dmmInvFun_def, Matrix.cons_val_zero, Pi.zero_apply] at hx ⊢
    rw [hx, inv_zero]
  · refine ⟨N, -e, fun t ↦ (u t)⁻¹, hN, hu.inv hu0, ?_⟩
    filter_upwards [hev] with t ht
    simp only [dmmInvFun_def, Matrix.cons_val_zero]
    rw [ht, mul_inv, zpow_neg]

private lemma IsPuiseuxAtTop.rootUnary (d : ℕ) {f : ℝ → ℝ} (hf : IsPuiseuxAtTop f) :
    IsPuiseuxAtTop (fun x ↦ rootUnaryFun d ![f x]) := by
  rcases hf.eventually_zero_or_normal with hzero | ⟨N, e, u, hN, hu, hu0, hev⟩
  · refine (isPuiseuxAtTop_const 0).of_eventuallyEq_atTop ?_
    filter_upwards [hzero] with x hx
    exact rootUnaryFun_of_nonpos d (by simp [hx])
  · rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · refine ⟨N, 0, fun _ ↦ 0, hN, analyticAt_const, ?_⟩
      have huneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t < 0 :=
        nhdsWithin_le_nhds (hu.continuousAt.eventually (Iio_mem_nhds hneg))
      filter_upwards [hev, huneg, self_mem_nhdsWithin] with t ht hut htpos
      rw [mul_zero]
      refine rootUnaryFun_of_nonpos d ?_
      simp only [Matrix.cons_val_zero]
      rw [ht]
      exact (mul_neg_of_pos_of_neg (zpow_pos htpos e) hut).le
    · have hd1 : 0 < d + 1 := Nat.succ_pos d
      obtain ⟨hu', hev'⟩ := IsPuiseuxAtTop.refine_pow hd1 hu hev
      have hu'0 : 0 < u ((0 : ℝ) ^ (d + 1)) := by rwa [zero_pow hd1.ne']
      let v : ℝ → ℝ := fun t ↦ (u (t ^ (d + 1))) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
      have hv_an : AnalyticAt ℝ v 0 :=
        AnalyticAt.comp (g := fun y : ℝ ↦ y ^ (((d + 1 : ℕ) : ℝ)⁻¹))
          (f := fun t ↦ u (t ^ (d + 1))) (analyticAt_rpow_const_of_pos hu'0) hu'
      have hv_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u (t ^ (d + 1)) :=
        nhdsWithin_le_nhds (hu'.continuousAt.eventually (Ioi_mem_nhds hu'0))
      refine ⟨N * (d + 1), e, v, Nat.mul_pos hN hd1, hv_an, ?_⟩
      filter_upwards [hev', hv_pos, self_mem_nhdsWithin] with t ht hup htpos
      have harg_pos : 0 < f ((t ^ (N * (d + 1)))⁻¹) := by
        rw [ht]
        exact mul_pos (zpow_pos htpos _) hup
      rw [rootUnaryFun_of_pos d (by simpa using harg_pos)]
      simp only [Matrix.cons_val_zero, v]
      rw [ht, Real.mul_rpow (zpow_pos htpos _).le hup.le]
      congr 1
      have hdne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
      rw [← Real.rpow_intCast, ← Real.rpow_mul htpos.le, Int.cast_mul, Int.cast_natCast,
        mul_inv_cancel_right₀ hdne, Real.rpow_intCast]

private lemma IsPuiseuxAtTop.eventually_le_or_gt {f : ℝ → ℝ}
    (hf : IsPuiseuxAtTop f) (c : ℝ) :
    (∀ᶠ x in atTop, f x ≤ c) ∨ (∀ᶠ x in atTop, c < f x) := by
  have hdiff : IsPuiseuxAtTop (fun x ↦ f x - c) := by
    simpa only [sub_eq_add_neg] using hf.add (isPuiseuxAtTop_const (-c))
  rcases hdiff.eventually_zero_or_normal with hzero | ⟨N, e, u, hN, hu, hu0, hev⟩
  · left
    filter_upwards [hzero] with x hx
    have h0 : f x - c = 0 := hx
    linarith
  · rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · left
      refine eventually_atTop_of_inv_pow hN ?_
      have huneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t < 0 :=
        nhdsWithin_le_nhds (hu.continuousAt.eventually (Iio_mem_nhds hneg))
      filter_upwards [hev, huneg, self_mem_nhdsWithin] with t ht hut htpos
      have hlt : f ((t ^ N)⁻¹) - c < 0 := by
        rw [ht]; exact mul_neg_of_pos_of_neg (zpow_pos htpos e) hut
      linarith
    · right
      refine eventually_atTop_of_inv_pow hN ?_
      have hupos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t :=
        nhdsWithin_le_nhds (hu.continuousAt.eventually (Ioi_mem_nhds hpos))
      filter_upwards [hev, hupos, self_mem_nhdsWithin] with t ht hut htpos
      have hgt : 0 < f ((t ^ N)⁻¹) - c := by
        rw [ht]; exact mul_pos (zpow_pos htpos e) hut
      linarith

private lemma IsPuiseuxAtTop.eventually_Icc_or_not {f : ℝ → ℝ} (hf : IsPuiseuxAtTop f) :
    (∀ᶠ x in atTop, f x ∈ Set.Icc (-1 : ℝ) 1) ∨
      (∀ᶠ x in atTop, f x ∉ Set.Icc (-1 : ℝ) 1) := by
  have hneg : IsPuiseuxAtTop (fun x ↦ -f x) := by
    simpa only [neg_one_mul] using (isPuiseuxAtTop_const (-1)).mul hf
  rcases hf.eventually_le_or_gt 1 with hle1 | hgt1
  · rcases hneg.eventually_le_or_gt 1 with hge1 | hlt1
    · left
      filter_upwards [hge1, hle1] with x hx1 hx2
      exact ⟨by linarith, hx2⟩
    · right
      filter_upwards [hlt1] with x hx hmem
      linarith [hmem.1]
  · right
    filter_upwards [hgt1] with x hx hmem
    linarith [hmem.2]

private lemma IsPuiseuxAtTop.exists_analytic_of_eventually_Icc {f : ℝ → ℝ}
    (hf : IsPuiseuxAtTop f) (hbdd : ∀ᶠ x in atTop, f x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (N : ℕ) (h : ℝ → ℝ),
      0 < N ∧ AnalyticAt ℝ h 0 ∧ h 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = h t := by
  rcases hf.eventually_zero_or_normal with hzero | ⟨N, e, u, hN, hu, hu0, hev⟩
  · refine ⟨1, fun _ ↦ 0, Nat.one_pos, analyticAt_const, by norm_num, ?_⟩
    filter_upwards [(tendsto_inv_pow_atTop Nat.one_pos).eventually hzero] with t ht
    exact ht
  · have hbdd' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) ∈ Set.Icc (-1 : ℝ) 1 :=
      (tendsto_inv_pow_atTop hN).eventually hbdd
    have he_nonneg : 0 ≤ e := by
      by_contra hlt
      have hneg : e < 0 := not_le.mp hlt
      have htend : Tendsto (fun t : ℝ ↦ |t ^ e * u t|) (𝓝[>] (0 : ℝ)) atTop := by
        have hm : 0 < (-e).toNat := by omega
        have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            |t ^ e * u t| = ((t ^ (-e).toNat)⁻¹) * |u t| := by
          filter_upwards [self_mem_nhdsWithin] with t htpos
          have hz : t ^ e = (t ^ (-e).toNat)⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg]
            congr 1; omega
          rw [hz, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos htpos _))]
        refine (Tendsto.atTop_mul_pos (abs_pos.mpr hu0) (tendsto_inv_pow_atTop hm)
          (hu.continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [heq] with t ht; exact ht.symm
      have hle2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |t ^ e * u t| ≤ 1 := by
        filter_upwards [hev, hbdd'] with t ht hmem
        rw [← ht]
        exact abs_le.mpr hmem
      have hgt2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 < |t ^ e * u t| :=
        htend.eventually (eventually_gt_atTop (2 : ℝ))
      obtain ⟨t, ht1, ht2⟩ := (hle2.and hgt2).exists
      linarith
    let m : ℕ := e.toNat
    have hm : (m : ℤ) = e := Int.toNat_of_nonneg he_nonneg
    let h : ℝ → ℝ := fun t ↦ t ^ m * u t
    have hh_an : AnalyticAt ℝ h 0 := (analyticAt_id.pow m).mul hu
    have hev_h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((t ^ N)⁻¹) = h t := by
      filter_upwards [hev] with t ht
      dsimp only [h]
      rwa [← zpow_natCast t m, hm]
    have hh0 : h 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      have htend : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
        hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t ∈ Set.Icc (-1 : ℝ) 1 := by
        filter_upwards [hev_h, hbdd'] with t ht hb; rwa [← ht]
      exact isClosed_Icc.mem_of_tendsto htend hmem
    exact ⟨N, h, hN, hh_an, hh0, hev_h⟩

private lemma IsPuiseuxAtTop.comp_restrictedAnalytic {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : φ ∈ restrictedAnalyticFamily m) {g : Fin m → ℝ → ℝ}
    (hg : ∀ i, IsPuiseuxAtTop (g i)) :
    IsPuiseuxAtTop (fun x ↦ φ (fun i ↦ g i x)) := by
  rcases mem_restrictedAnalyticFamily_iff.mp hφ with ⟨G, hG, rfl⟩
  by_cases hall : ∀ i : Fin m, ∀ᶠ x in atTop, g i x ∈ Set.Icc (-1 : ℝ) 1
  · choose N h hN hh hh0 hev using fun i ↦ (hg i).exists_analytic_of_eventually_Icc (hall i)
    let Ntot : ℕ := ∏ i : Fin m, N i
    have hNtot_pos : 0 < Ntot := Finset.prod_pos fun i _ ↦ hN i
    let d : Fin m → ℕ := fun i ↦ Ntot / N i
    have hd_mul : ∀ i : Fin m, N i * d i = Ntot := fun i ↦
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem N (Finset.mem_univ i))
    have hd_pos : ∀ i : Fin m, 0 < d i := fun i ↦ by
      have h1 := hd_mul i
      by_contra h0
      have hd0 : d i = 0 := Nat.eq_zero_of_not_pos h0
      rw [hd0, mul_zero] at h1
      exact hNtot_pos.ne h1
    let H : ℝ → Fin m → ℝ := fun t i ↦ h i (t ^ d i)
    have hH_an : AnalyticAt ℝ H 0 := by
      rw [analyticAt_pi_iff]
      intro i
      have hpow : AnalyticAt ℝ (fun t : ℝ ↦ t ^ d i) 0 := analyticAt_id.pow (d i)
      exact (hh i).comp_of_eq hpow (zero_pow (hd_pos i).ne')
    have hH0 : H 0 ∈ unitCube m := by
      rw [mem_unitCube_iff]
      intro i
      dsimp only [H]
      rw [zero_pow (hd_pos i).ne']
      exact hh0 i
    have hcomp_an : AnalyticAt ℝ (fun t ↦ G (H t)) 0 := (hG (H 0) hH0).comp hH_an
    refine ⟨Ntot, 0, fun t ↦ G (H t), hNtot_pos, hcomp_an, ?_⟩
    have hcube : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (fun i ↦ g i ((t ^ Ntot)⁻¹)) ∈ unitCube m := by
      have hall' : ∀ᶠ x in atTop, (fun i ↦ g i x) ∈ unitCube m := by
        filter_upwards [Filter.eventually_all.mpr hall] with x hx
        exact mem_unitCube_iff.mpr hx
      exact (tendsto_inv_pow_atTop hNtot_pos).eventually hall'
    have heq_coord : ∀ i : Fin m, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        g i ((t ^ Ntot)⁻¹) = H t i := by
      intro i
      have h1 := (tendsto_pow_nhdsGT_zero (hd_pos i)).eventually (hev i)
      filter_upwards [h1] with t ht
      have hpow : (t ^ d i) ^ N i = t ^ Ntot := by
        rw [← pow_mul, mul_comm, hd_mul i]
      rwa [hpow] at ht
    have heq_all : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun i ↦ g i ((t ^ Ntot)⁻¹)) = H t := by
      filter_upwards [Filter.eventually_all.mpr heq_coord] with t ht
      exact funext ht
    filter_upwards [hcube, heq_all] with t hct hteq
    rw [zpow_zero, one_mul, Set.indicator_of_mem hct, hteq]
  · have hex : ∃ i : Fin m, ¬ ∀ᶠ x in atTop, g i x ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot
      exact hall fun i ↦ by by_contra hi; exact hnot ⟨i, hi⟩
    rcases hex with ⟨i₀, hi₀⟩
    have hout : ∀ᶠ x in atTop, g i₀ x ∉ Set.Icc (-1 : ℝ) 1 :=
      ((hg i₀).eventually_Icc_or_not).resolve_left hi₀
    refine (isPuiseuxAtTop_const 0).of_eventuallyEq_atTop ?_
    filter_upwards [hout] with x hx
    refine Set.indicator_of_notMem ?_ _
    intro hmem
    exact hx (mem_unitCube_iff.mp hmem i₀)

/-- Every `Real.anStarFamily`-term function composed with `IsPuiseuxAtTop` inputs is
`IsPuiseuxAtTop`. -/
theorem isPuiseuxAtTop_comp_isTermFun_anStar {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun anStarFamily f) {g : Fin n → ℝ → ℝ} (hg : ∀ i, IsPuiseuxAtTop (g i)) :
    IsPuiseuxAtTop (fun x ↦ f (fun i ↦ g i x)) := by
  induction hf with
  | const c => exact isPuiseuxAtTop_const c
  | proj i => exact hg i
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | @apply m φ hφ ts _ ihts =>
    rw [anStarFamily_def] at hφ
    rcases hφ with (h_an | h_inv) | h_root
    · exact IsPuiseuxAtTop.comp_restrictedAnalytic h_an ihts
    · cases m with
      | zero => exact False.elim h_inv
      | succ m =>
        cases m with
        | zero =>
          have hφ_eq : φ = dmmInvFun := by
            rw [invFunctionFamily_def] at h_inv
            exact Set.mem_singleton_iff.mp h_inv
          subst hφ_eq
          have heq : (fun x ↦ dmmInvFun (fun i : Fin 1 ↦ ts i (fun j ↦ g j x))) =
              (fun x ↦ dmmInvFun ![ts 0 (fun j ↦ g j x)]) := by
            ext x; congr 1; ext i; fin_cases i; rfl
          rw [heq]
          exact (ihts 0).invUnary
        | succ m => exact False.elim h_inv
    · cases m with
      | zero => exact False.elim h_root
      | succ m =>
        cases m with
        | zero =>
          rw [rootFunctionFamily_def] at h_root
          rcases h_root with ⟨d, rfl⟩
          have heq : (fun x ↦ rootUnaryFun d (fun i : Fin 1 ↦ ts i (fun j ↦ g j x))) =
              (fun x ↦ rootUnaryFun d ![ts 0 (fun j ↦ g j x)]) := by
            ext x; congr 1; ext i; fin_cases i; rfl
          rw [heq]
          exact (ihts 0).rootUnary d
        | succ m => exact False.elim h_root

/-! ### 3. Global Definable Choice, Unary Puiseux Expansions, and Piecewise Analyticity -/

private lemma exists_definableFun_select_anStar {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    (hS : anStarOMinimalStructure.IsDefinable S) :
    ∃ w : (Fin m → ℝ) → ℝ,
      anStarOMinimalStructure.IsDefinableFun Set.univ w ∧
      ∀ x : Fin m → ℝ, (∃ y : ℝ, Fin.snoc x y ∈ S) → Fin.snoc x (w x) ∈ S := by
  obtain ⟨N, t, ht_term, ht_wit⟩ :=
    exists_isTermFun_witness_anStar (anStarOMinimalStructure_isDefinable_iff_isQF.mp hS)
  have haux : ∀ (k : ℕ) (τ : Fin k → (Fin m → ℝ) → ℝ),
      (∀ i, IsTermFun anStarFamily (τ i)) →
      ∃ w : (Fin m → ℝ) → ℝ,
        anStarOMinimalStructure.IsDefinableFun Set.univ w ∧
        ∀ x : Fin m → ℝ, (∃ i : Fin k, Fin.snoc x (τ i x) ∈ S) →
          Fin.snoc x (w x) ∈ S := by
    intro k τ hτ
    induction k with
    | zero =>
      refine ⟨fun _ ↦ 0,
        OMinimalStructure.IsDefinableFun.const
          (OMinimalStructure.IsDefinable.univ anStarOMinimalStructure m) 0,
        fun _ ⟨i, _⟩ ↦ Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨w₀, hw₀_def, hw₀_wit⟩ := ih (fun i ↦ τ i.succ) (fun i ↦ hτ i.succ)
      let U : Set (Fin m → ℝ) := {x | Fin.snoc x (τ 0 x) ∈ S}
      have hU_def : anStarOMinimalStructure.IsDefinable U := by
        rw [anStarOMinimalStructure_isDefinable_iff_isQF]
        have hS_qf := anStarOMinimalStructure_isDefinable_iff_isQF.mp hS
        have hvec : ∀ j : Fin (m + 1), IsTermFun anStarFamily
            (fun x : Fin m → ℝ ↦ (Fin.snoc x (τ 0 x) : Fin (m + 1) → ℝ) j) := fun j ↦ by
          refine Fin.lastCases ?_ (fun r ↦ ?_) j
          · simpa only [Fin.snoc_last] using hτ 0
          · simpa only [Fin.snoc_castSucc] using IsTermFun.proj r
        exact hS_qf.preimage_termVec hvec
      classical
      let w : (Fin m → ℝ) → ℝ := fun x ↦ if x ∈ U then τ 0 x else w₀ x
      have hw_def : anStarOMinimalStructure.IsDefinableFun Set.univ w := by
        have h1 : anStarOMinimalStructure.IsDefinableFun U (τ 0) :=
          (isDefinableFun_of_isTermFun_anStar (hτ 0)).mono hU_def (Set.subset_univ U)
        have h2 : anStarOMinimalStructure.IsDefinableFun Uᶜ w₀ :=
          hw₀_def.mono hU_def.compl (Set.subset_univ Uᶜ)
        have hgl := h1.glue h2 (h := w)
          (fun x hx ↦ by simp only [w, hx, ↓reduceIte])
          (fun x hx ↦ by
            have hnot : x ∉ U := hx.2
            simp only [w, hnot, ↓reduceIte])
        rwa [Set.union_compl_self] at hgl
      refine ⟨w, hw_def, fun x ⟨i, hi⟩ ↦ ?_⟩
      by_cases hxU : x ∈ U
      · simp only [w, hxU, ↓reduceIte]; exact hxU
      · simp only [w, hxU, ↓reduceIte]
        refine Fin.cases ?_ (fun j ↦ ?_) i hi
        · intro h0; exact False.elim (hxU h0)
        · intro hj; exact hw₀_wit x ⟨j, hj⟩
  obtain ⟨w, hw_def, hw_wit⟩ := haux N t ht_term
  exact ⟨w, hw_def, fun x hx ↦ hw_wit x (ht_wit x hx)⟩

/-- **Global Definable Choice for $\mathbb{R}_{\mathrm{an}}^*$**: every definable relation
`S ⊆ ℝ^{k + r}` admits a definable choice map `w : ℝ^k → ℝ^r` selecting a witness
whenever one exists. -/
theorem exists_definableMap_choice_anStar {k r : ℕ} {S : Set (Fin (k + r) → ℝ)}
    (hS : anStarOMinimalStructure.IsDefinable S) :
    ∃ w : (Fin k → ℝ) → (Fin r → ℝ),
      anStarOMinimalStructure.IsDefinableMap Set.univ w ∧
      ∀ p : Fin k → ℝ, (∃ u : Fin r → ℝ, Fin.append p u ∈ S) →
        Fin.append p (w p) ∈ S := by
  induction r with
  | zero =>
    refine ⟨fun _ ↦ Fin.elim0,
      ⟨OMinimalStructure.IsDefinable.univ anStarOMinimalStructure k, fun i ↦ Fin.elim0 i⟩,
      fun p ⟨u, hu⟩ ↦ ?_⟩
    have hu0 : u = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rwa [← hu0]
  | succ r ih =>
    let e : Fin ((k + r) + 1) ≃ Fin (k + (r + 1)) := finCongr (Nat.add_assoc k r 1)
    let S' : Set (Fin ((k + r) + 1) → ℝ) := {z | z ∘ e.symm ∈ S}
    have hS'_def : anStarOMinimalStructure.IsDefinable S' := hS.preimage_coord e.symm
    obtain ⟨w₁, hw₁_def, hw₁_wit⟩ := exists_definableFun_select_anStar hS'_def
    let P : Set (Fin (k + r) → ℝ) := {z | ∃ y : ℝ, Fin.snoc z y ∈ S'}
    have hP_def : anStarOMinimalStructure.IsDefinable P := hS'_def.exists_snoc
    obtain ⟨w₀, hw₀_def, hw₀_wit⟩ := ih hP_def
    let w : (Fin k → ℝ) → (Fin (r + 1) → ℝ) :=
      fun p ↦ Fin.snoc (w₀ p) (w₁ (Fin.append p (w₀ p)))
    have hpair_def : anStarOMinimalStructure.IsDefinableMap Set.univ
        (fun p : Fin k → ℝ ↦ Fin.append p (w₀ p)) := by
      refine ⟨OMinimalStructure.IsDefinable.univ anStarOMinimalStructure k, fun j ↦ ?_⟩
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · simpa only [Fin.append_left] using
          OMinimalStructure.IsDefinableFun.proj
            (OMinimalStructure.IsDefinable.univ anStarOMinimalStructure k) a
      · simpa only [Fin.append_right] using hw₀_def.2 b
    have hw_def : anStarOMinimalStructure.IsDefinableMap Set.univ w := by
      refine ⟨OMinimalStructure.IsDefinable.univ anStarOMinimalStructure k, fun j ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact (hw₁_def.comp_map hpair_def (Set.mapsTo_univ _ _)).congr fun _ _ ↦ by
          simp only [Function.comp_apply, w, Fin.snoc_last]
      · simpa only [w, Fin.snoc_castSucc] using hw₀_def.2 i
    have happ_eq : ∀ (p : Fin k → ℝ) (u : Fin r → ℝ) (y : ℝ),
        Fin.snoc (Fin.append p u) y ∘ e.symm = Fin.append p (Fin.snoc u y) := by
      intro p u y
      ext idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · have he : e.symm (Fin.castAdd (r + 1) a) = (Fin.castAdd r a).castSucc := by
          apply Fin.ext
          simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
            Fin.val_castSucc]
        simp only [Function.comp_apply, he, Fin.snoc_castSucc, Fin.append_left]
      · refine Fin.lastCases ?_ (fun c ↦ ?_) b
        · have he : e.symm (Fin.natAdd k (Fin.last r)) = Fin.last (k + r) := by
            apply Fin.ext
            simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
              Fin.val_last]
          simp only [Function.comp_apply, he, Fin.snoc_last, Fin.append_right]
        · have he : e.symm (Fin.natAdd k c.castSucc) = (Fin.natAdd k c).castSucc := by
            apply Fin.ext
            simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
              Fin.val_castSucc]
          simp only [Function.comp_apply, he, Fin.snoc_castSucc, Fin.append_right]
    refine ⟨w, hw_def, fun p ⟨u, hu⟩ ↦ ?_⟩
    have hexP : ∃ u₀ : Fin r → ℝ, Fin.append p u₀ ∈ P := by
      refine ⟨Fin.init u, u (Fin.last r), ?_⟩
      change Fin.snoc (Fin.append p (Fin.init u)) (u (Fin.last r)) ∘ e.symm ∈ S
      rw [happ_eq, Fin.snoc_init_self]
      exact hu
    have hmemP : Fin.append p (w₀ p) ∈ P := hw₀_wit p hexP
    have hmemS' : Fin.snoc (Fin.append p (w₀ p)) (w₁ (Fin.append p (w₀ p))) ∈ S' :=
      hw₁_wit (Fin.append p (w₀ p)) hmemP
    change Fin.snoc (Fin.append p (w₀ p))
      (w₁ (Fin.append p (w₀ p))) ∘ e.symm ∈ S at hmemS'
    rwa [happ_eq] at hmemS'

private lemma isDefinable_eq_zero_of_definableFun {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : anStarOMinimalStructure.IsDefinableFun Set.univ f) :
    anStarOMinimalStructure.IsDefinable {x : Fin n → ℝ | f x = 0} := by
  have hgr := OMinimalStructure.isDefinableFun_iff.mp hf
  have h0 : anStarOMinimalStructure.IsDefinable {z : Fin (n + 1) → ℝ | z (Fin.last n) = 0} :=
    ((OMinimalStructure.IsDefinable.coord_le_const anStarOMinimalStructure (Fin.last n) 0).inter
      (OMinimalStructure.IsDefinable.const_le_coord anStarOMinimalStructure 0
        (Fin.last n))).of_eq (by
          ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩)
  refine (hgr.inter h0).exists_snoc.of_eq ?_
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
    Set.mem_univ, true_and]
  exact ⟨fun ⟨_, hy, hz⟩ ↦ (hz.symm.trans hy).symm, fun h ↦ ⟨0, h.symm, rfl⟩⟩

/-- Every unary function definable in `Real.anStarOMinimalStructure` has a convergent Puiseux
expansion at $+\infty$. -/
theorem isPuiseuxAtTop_of_definable_anStar {f : ℝ → ℝ}
    (hf : anStarOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ f (x 0))) :
    IsPuiseuxAtTop f := by
  have hG_qf : IsQFDefinableIn anStarFamily {z : Fin 2 → ℝ | f (z 0) = z 1} := by
    rw [← anStarOMinimalStructure_isDefinable_iff_isQF]
    refine (OMinimalStructure.isDefinableFun_iff.mp hf).of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    exact eq_comm
  obtain ⟨N, t, ht_term, ht_wit⟩ := exists_isTermFun_witness_anStar hG_qf
  have hcov : ∀ x : ℝ, ∃ i : Fin N, f x = t i ![x] := fun x ↦ by
    obtain ⟨i, hi⟩ := ht_wit ![x] ⟨f x, by simp⟩
    exact ⟨i, by simpa using hi⟩
  have hfin_ray : ∃ i : Fin N, ∀ᶠ x in atTop, f x = t i ![x] := by
    by_contra hno
    have hnot : ∀ i : Fin N, ¬ ∀ᶠ x in atTop, f x = t i ![x] := fun i hi ↦ hno ⟨i, hi⟩
    have hbdd : ∀ i : Fin N, ∃ M : ℝ, ∀ x > M, f x ≠ t i ![x] := by
      intro i
      let E : Set (Fin 1 → ℝ) := {x | f (x 0) = t i x}
      have hE_def : anStarOMinimalStructure.IsDefinable E := by
        have hdiff := hf.sub (isDefinableFun_of_isTermFun_anStar (ht_term i))
        exact (isDefinable_eq_zero_of_definableFun hdiff).of_eq (by
          ext x; simp only [Set.mem_ofPred_eq, sub_eq_zero, E])
      have hF : ({x : ℝ | f x = t i ![x]}).IsFiniteUnionOfPointsAndIntervals :=
        hE_def.isFiniteUnionOfPointsAndIntervals_fin_one
      have hfr : (frontier {x : ℝ | f x = t i ![x]}).Finite := hF.finite_frontier
      obtain ⟨M, hM⟩ := hfr.bddAbove
      have hconst : ∀ x > M, ∀ y > M, (f x = t i ![x] ↔ f y = t i ![y]) := by
        intro x hx y hy
        let A : Set ℝ := {u : ℝ | f u = t i ![u]}
        have hdisj : Disjoint (Set.Ioi M) (frontier A) :=
          Set.disjoint_left.mpr fun u hu huf ↦ not_lt_of_ge (hM huf) hu
        have hcover : Set.Ioi M ⊆ interior A ∪ (closure A)ᶜ := fun u hu ↦ by
          by_cases hc : u ∈ closure A
          · by_cases hi : u ∈ interior A
            · exact Or.inl hi
            · exact False.elim (Set.disjoint_left.mp hdisj hu ⟨hc, hi⟩)
          · exact Or.inr hc
        have hdisj_op : Disjoint (interior A) (closure A)ᶜ :=
          Set.disjoint_left.mpr fun u hu1 hu2 ↦ hu2 (subset_closure (interior_subset hu1))
        have hsub : Set.Ioi M ⊆ interior A ∨ Set.Ioi M ⊆ (closure A)ᶜ := by
          by_cases hne1 : (Set.Ioi M ∩ interior A).Nonempty
          · left
            exact isPreconnected_Ioi.subset_left_of_subset_union isOpen_interior
              isClosed_closure.isOpen_compl hdisj_op hcover hne1
          · right
            intro u hu
            rcases hcover hu with hi | hc
            · exact False.elim (hne1 ⟨u, hu, hi⟩)
            · exact hc
        rcases hsub with hl | hr
        · exact ⟨fun _ ↦ interior_subset (hl hy), fun _ ↦ interior_subset (hl hx)⟩
        · exact ⟨fun h ↦ False.elim (hr hx (subset_closure h)),
            fun h ↦ False.elim (hr hy (subset_closure h))⟩
      refine ⟨M, fun x hx heq ↦ hnot i ?_⟩
      rw [Filter.eventually_atTop]
      exact ⟨M + 1, fun y hy ↦ (hconst x hx y (by linarith)).mp heq⟩
    choose M hM using hbdd
    have hne : Nonempty (Fin N) := by obtain ⟨i, _⟩ := hcov 0; exact ⟨i⟩
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty M
    obtain ⟨i, hi⟩ := hcov (Mmax + 1)
    have hgt : M i < Mmax + 1 :=
      lt_of_le_of_lt (Finset.le_sup' M (Finset.mem_univ i)) (by linarith)
    exact hM i (Mmax + 1) hgt hi
  rcases hfin_ray with ⟨i, hi⟩
  have ht_puis : IsPuiseuxAtTop (fun x ↦ t i ![x]) := by
    have h1 := isPuiseuxAtTop_comp_isTermFun_anStar (ht_term i) (g := fun _ x ↦ x)
      (fun _ ↦ isPuiseuxAtTop_id)
    have heq : (fun x : ℝ ↦ t i (fun _ : Fin 1 ↦ x)) = (fun x : ℝ ↦ t i ![x]) := by
      ext x; congr 1; ext j; fin_cases j; rfl
    rwa [heq] at h1
  exact ht_puis.of_eventuallyEq_atTop hi

private lemma exists_finite_not_analyticAt_of_isTermFun_anStar {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun anStarFamily f) {g : Fin n → ℝ → ℝ}
    (hg_def : ∀ i, IsTermFun anStarFamily (fun x : Fin 1 → ℝ ↦ g i (x 0)))
    (hg_an : ∀ i, ∃ S : Set ℝ, S.Finite ∧ ∀ x ∉ S, AnalyticAt ℝ (g i) x) :
    ∃ S : Set ℝ, S.Finite ∧
      ∀ x ∉ S, AnalyticAt ℝ (fun t ↦ f (fun i ↦ g i t)) x := by
  induction hf with
  | const c => exact ⟨∅, Set.finite_empty, fun _ _ ↦ analyticAt_const⟩
  | proj i => exact hg_an i
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, hS₁, ha₁⟩
    rcases ih₂ with ⟨S₂, hS₂, ha₂⟩
    exact ⟨S₁ ∪ S₂, hS₁.union hS₂, fun x hx ↦
      (ha₁ x fun h ↦ hx (Or.inl h)).add (ha₂ x fun h ↦ hx (Or.inr h))⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, hS₁, ha₁⟩
    rcases ih₂ with ⟨S₂, hS₂, ha₂⟩
    exact ⟨S₁ ∪ S₂, hS₁.union hS₂, fun x hx ↦
      (ha₁ x fun h ↦ hx (Or.inl h)).mul (ha₂ x fun h ↦ hx (Or.inr h))⟩
  | @apply m φ hφ ts hts ihts =>
    have hts_unary : ∀ i : Fin m, IsTermFun anStarFamily
        (fun x : Fin 1 → ℝ ↦ ts i (fun j ↦ g j (x 0))) := fun i ↦ (hts i).comp_vec hg_def
    choose S hS ha using ihts
    let S₀ : Set ℝ := ⋃ i : Fin m, S i
    have hS₀ : S₀.Finite := Set.finite_iUnion hS
    rw [anStarFamily_def] at hφ
    rcases hφ with (h_an | h_inv) | h_root
    · rcases mem_restrictedAnalyticFamily_iff.mp h_an with ⟨G, hG, rfl⟩
      let E : Set ℝ := {t : ℝ | (fun i ↦ ts i (fun j ↦ g j t)) ∈ unitCube m}
      have hE_def : anStarOMinimalStructure.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ E} := by
        rw [anStarOMinimalStructure_isDefinable_iff_isQF]
        exact (IsQFDefinableIn.unitCube _).preimage_termVec hts_unary
      have hfr : (frontier E).Finite :=
        hE_def.isFiniteUnionOfPointsAndIntervals_fin_one.finite_frontier
      refine ⟨S₀ ∪ frontier E, hS₀.union hfr, fun x hx ↦ ?_⟩
      have hxS : ∀ i, x ∉ S i := fun i hi ↦ hx (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
      have hxfr : x ∉ frontier E := fun h ↦ hx (Or.inr h)
      by_cases hxE : x ∈ E
      · have hxint : x ∈ interior E := by
          by_contra hni; exact hxfr ⟨subset_closure hxE, hni⟩
        have hvec_an : AnalyticAt ℝ (fun t i ↦ ts i (fun j ↦ g j t)) x :=
          analyticAt_pi_iff.mpr fun i ↦ ha i x (hxS i)
        have hcomp : AnalyticAt ℝ (fun t ↦ G (fun i ↦ ts i (fun j ↦ g j t))) x :=
          (hG _ hxE).comp hvec_an
        refine hcomp.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hxint] with t ht
        have hmem : (fun i ↦ ts i (fun j ↦ g j t)) ∈ unitCube m := ht
        exact (Set.indicator_of_mem hmem G).symm
      · have hxout : x ∉ closure E := fun hc ↦
          hxfr ⟨hc, fun hi ↦ hxE (interior_subset hi)⟩
        refine (analyticAt_const (v := (0 : ℝ))).congr ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxout] with t ht
        have hnmem : (fun i ↦ ts i (fun j ↦ g j t)) ∉ unitCube m :=
          fun h ↦ ht (subset_closure h)
        exact (Set.indicator_of_notMem hnmem G).symm
    · cases m with
      | zero => exact False.elim h_inv
      | succ m =>
        cases m with
        | zero =>
          have hφ_eq : φ = dmmInvFun := by
            rw [invFunctionFamily_def] at h_inv
            exact Set.mem_singleton_iff.mp h_inv
          subst hφ_eq
          let u : ℝ → ℝ := fun t ↦ ts 0 (fun j ↦ g j t)
          let E : Set ℝ := {t : ℝ | u t = 0}
          have hE_def : anStarOMinimalStructure.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ E} := by
            rw [anStarOMinimalStructure_isDefinable_iff_isQF]
            have hle := IsQFDefinableIn.sublevel (hts_unary 0) (IsTermFun.const (0 : ℝ))
            have hge := IsQFDefinableIn.sublevel (IsTermFun.const (0 : ℝ)) (hts_unary 0)
            exact (hle.inter hge).of_eq (by
              ext x
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_basicSublevelSet_iff, E, u]
              exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩)
          have hfr : (frontier E).Finite :=
            hE_def.isFiniteUnionOfPointsAndIntervals_fin_one.finite_frontier
          refine ⟨S₀ ∪ frontier E, hS₀.union hfr, fun x hx ↦ ?_⟩
          have hxS0 : x ∉ S 0 := fun h ↦ hx (Or.inl (Set.mem_iUnion.mpr ⟨0, h⟩))
          have hxfr : x ∉ frontier E := fun h ↦ hx (Or.inr h)
          by_cases hxE : x ∈ E
          · have hxint : x ∈ interior E := by
              by_contra hni; exact hxfr ⟨subset_closure hxE, hni⟩
            refine (analyticAt_const (v := (0 : ℝ))).congr ?_
            filter_upwards [mem_interior_iff_mem_nhds.mp hxint] with t ht
            simp only [dmmInvFun_def]
            have hzt : u t = 0 := ht
            rw [show ts 0 (fun j ↦ g j t) = 0 from hzt, inv_zero]
          · exact (ha 0 x hxS0).inv hxE
        | succ m => exact False.elim h_inv
    · cases m with
      | zero => exact False.elim h_root
      | succ m =>
        cases m with
        | zero =>
          rw [rootFunctionFamily_def] at h_root
          rcases h_root with ⟨d, rfl⟩
          let u : ℝ → ℝ := fun t ↦ ts 0 (fun j ↦ g j t)
          let E : Set ℝ := {t : ℝ | 0 < u t}
          have hE_def : anStarOMinimalStructure.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ E} := by
            rw [anStarOMinimalStructure_isDefinable_iff_isQF]
            have hle := IsQFDefinableIn.sublevel (hts_unary 0) (IsTermFun.const (0 : ℝ))
            exact hle.compl.of_eq (by
              ext x
              simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_basicSublevelSet_iff, not_le,
                E, u])
          have hfr : (frontier E).Finite :=
            hE_def.isFiniteUnionOfPointsAndIntervals_fin_one.finite_frontier
          refine ⟨S₀ ∪ frontier E, hS₀.union hfr, fun x hx ↦ ?_⟩
          have hxS0 : x ∉ S 0 := fun h ↦ hx (Or.inl (Set.mem_iUnion.mpr ⟨0, h⟩))
          have hxfr : x ∉ frontier E := fun h ↦ hx (Or.inr h)
          by_cases hxE : x ∈ E
          · have hpos : 0 < u x := hxE
            have hrp : AnalyticAt ℝ (fun t ↦ (u t) ^ (((d + 1 : ℕ) : ℝ)⁻¹)) x :=
              (analyticAt_rpow_const_of_pos hpos).comp (ha 0 x hxS0)
            refine hrp.congr ?_
            filter_upwards [(ha 0 x hxS0).continuousAt.eventually (Ioi_mem_nhds hpos)] with t ht
            exact (rootUnaryFun_of_pos d
              (x := fun i : Fin 1 ↦ ts i (fun j ↦ g j t)) ht).symm
          · have hxout : x ∉ closure E := fun hc ↦
              hxfr ⟨hc, fun hi ↦ hxE (interior_subset hi)⟩
            refine (analyticAt_const (v := (0 : ℝ))).congr ?_
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxout] with t ht
            have hnp : u t ≤ 0 := not_lt.mp fun h ↦ ht (subset_closure h)
            exact (rootUnaryFun_of_nonpos d
              (x := fun i : Fin 1 ↦ ts i (fun j ↦ g j t)) hnp).symm
        | succ m => exact False.elim h_root

/-- Every unary function definable in `Real.anStarOMinimalStructure` is real analytic outside a
finite subset of `ℝ`. -/
theorem exists_finite_not_analyticAt_of_definable_anStar {f : ℝ → ℝ}
    (hf : anStarOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ f (x 0))) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ x ∉ S, AnalyticAt ℝ f x := by
  have hG_qf : IsQFDefinableIn anStarFamily {z : Fin 2 → ℝ | f (z 0) = z 1} := by
    rw [← anStarOMinimalStructure_isDefinable_iff_isQF]
    exact (OMinimalStructure.isDefinableFun_iff.mp hf).of_eq (by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]; exact eq_comm)
  obtain ⟨N, t, ht_term, ht_wit⟩ := exists_isTermFun_witness_anStar hG_qf
  have ht_an : ∀ i : Fin N, ∃ S : Set ℝ, S.Finite ∧
      ∀ x ∉ S, AnalyticAt ℝ (fun u ↦ t i ![u]) x := by
    intro i
    obtain ⟨S, hS, ha⟩ := exists_finite_not_analyticAt_of_isTermFun_anStar (ht_term i)
      (g := fun _ u ↦ u) (fun _ ↦ IsTermFun.proj 0)
      (fun _ ↦ ⟨∅, Set.finite_empty, fun _ _ ↦ analyticAt_id⟩)
    refine ⟨S, hS, fun x hx ↦ ?_⟩
    have heq : (fun u : ℝ ↦ t i (fun _ : Fin 1 ↦ u)) = (fun u : ℝ ↦ t i ![u]) := by
      ext u; congr 1; ext j; fin_cases j; rfl
    rw [← heq]
    exact ha x hx
  choose St hSt hat using ht_an
  have hfr_fin : ∀ i : Fin N, (frontier {x : ℝ | f x = t i ![x]}).Finite := by
    intro i
    let E : Set (Fin 1 → ℝ) := {x | f (x 0) = t i x}
    have hE_def : anStarOMinimalStructure.IsDefinable E := by
      have hdiff := hf.sub (isDefinableFun_of_isTermFun_anStar (ht_term i))
      exact (isDefinable_eq_zero_of_definableFun hdiff).of_eq (by
        ext x; simp only [Set.mem_ofPred_eq, sub_eq_zero, E])
    exact hE_def.isFiniteUnionOfPointsAndIntervals_fin_one.finite_frontier
  refine ⟨(⋃ i : Fin N, St i) ∪ (⋃ i : Fin N, frontier {x : ℝ | f x = t i ![x]}),
    (Set.finite_iUnion hSt).union (Set.finite_iUnion hfr_fin), fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := ht_wit ![x] ⟨f x, by simp⟩
  have hfx : f x = t i ![x] := by simpa using hi
  have hxSt : x ∉ St i := fun h ↦ hx (Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩))
  have hxfr : x ∉ frontier {u : ℝ | f u = t i ![u]} :=
    fun h ↦ hx (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩))
  have hxint : x ∈ interior {u : ℝ | f u = t i ![u]} := by
    by_contra hni; exact hxfr ⟨subset_closure hfx, hni⟩
  refine (hat i x hxSt).congr ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hxint] with u hu
  exact hu.symm

/-! ### 4. Three Growth Obstructions from `IsPuiseuxAtTop` -/

theorem not_exp_lt_of_isPuiseuxAtTop {f : ℝ → ℝ} (hf : IsPuiseuxAtTop f) :
    ¬ ∀ x : ℝ, 1 < x → Real.exp (x / 4) < f x := by
  intro hexp
  rcases hf with ⟨N, k, h, hN, hh, hev⟩
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |h t| ≤ |h 0| + 1 := by
    have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), |h t| < |h 0| + 1 :=
      nhdsWithin_le_nhds (hh.continuousAt.abs.eventually (Iio_mem_nhds (lt_add_one |h 0|)))
    filter_upwards [hc] with t ht; exact ht.le
  have hgt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < (t ^ N)⁻¹ :=
    (tendsto_inv_pow_atTop hN).eventually (eventually_gt_atTop 1)
  let M : ℕ := (-k).toNat + 1
  have hpow_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.exp ((t ^ N)⁻¹ / 4) ≤ ((t ^ N)⁻¹) ^ M * (|h 0| + 1) := by
    filter_upwards [hev, h1, hgt1, self_mem_nhdsWithin] with t ht hht hinv htpos
    have hlt := hexp ((t ^ N)⁻¹) hinv
    rw [ht] at hlt
    have hle1 : t ^ k * h t ≤ t ^ k * (|h 0| + 1) := by
      have h2 : h t ≤ |h 0| + 1 := (le_abs_self (h t)).trans hht
      exact mul_le_mul_of_nonneg_left h2 (zpow_pos htpos k).le
    have hle2 : t ^ k ≤ ((t ^ N)⁻¹) ^ M := by
      have htlt1 : t < 1 := by
        have hlt_pow : t ^ N < 1 := (one_lt_inv₀ (pow_pos htpos N)).mp hinv
        by_contra hge
        exact not_lt_of_ge (one_le_pow₀ (not_lt.mp hge)) hlt_pow
      have h1' : t ^ k ≤ t ^ (-(M : ℤ)) := by
        have hexp_le : -(M : ℤ) ≤ k := by dsimp only [M]; omega
        rw [zpow_le_zpow_iff_right_of_lt_one₀ htpos htlt1]
        exact hexp_le
      have h2' : t ^ (-(M : ℤ)) = (t⁻¹) ^ M := by rw [zpow_neg, zpow_natCast, inv_pow]
      have h3' : t⁻¹ ≤ (t ^ N)⁻¹ := by
        have hle_pow : t ^ N ≤ t := by
          have hN1 : 1 ≤ N := hN
          simpa only [pow_one] using pow_le_pow_of_le_one htpos.le htlt1.le hN1
        exact inv_anti₀ (pow_pos htpos N) hle_pow
      exact h1'.trans (h2' ▸ pow_le_pow_left₀ (inv_pos.mpr htpos).le h3' M)
    exact hlt.le.trans (hle1.trans (mul_le_mul_of_nonneg_right hle2 (by positivity)))
  have hexp_dom : Tendsto (fun x : ℝ ↦ Real.exp (x / 4) / x ^ M) atTop atTop := by
    have hsub := Real.tendsto_exp_div_pow_atTop M
    have hlin : Tendsto (fun x : ℝ ↦ x / 4) atTop atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) tendsto_id
    have hcomp := hsub.comp hlin
    have hmul : Tendsto
        (fun x : ℝ ↦ (Real.exp (x / 4) / (x / 4) ^ M) * (1 / 4 ^ M)) atTop atTop :=
      hcomp.atTop_mul_const (by positivity)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [div_pow]; field_simp
  have hlarge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |h 0| + 2 < Real.exp ((t ^ N)⁻¹ / 4) / ((t ^ N)⁻¹) ^ M :=
    ((tendsto_inv_pow_atTop hN).comp tendsto_id).eventually
      (hexp_dom.eventually (eventually_gt_atTop (|h 0| + 2)))
  obtain ⟨t, hle, hgt, hinv⟩ := (hpow_le.and (hlarge.and hgt1)).exists
  have hxpos : 0 < ((t ^ N)⁻¹) ^ M := pow_pos (by linarith) M
  have hgt' : (|h 0| + 2) * ((t ^ N)⁻¹) ^ M < Real.exp ((t ^ N)⁻¹ / 4) :=
    (lt_div_iff₀ hxpos).mp hgt
  nlinarith

theorem rat_of_rpow_isPuiseuxAtTop {f : ℝ → ℝ} {r : ℝ} (hf : IsPuiseuxAtTop f)
    (hpow : ∀ x : ℝ, 1 < x → f x = x ^ r) : ∃ q : ℚ, (q : ℝ) = r := by
  rcases hf.eventually_zero_or_normal with hzero | ⟨N, e, u, hN, hu, hu0, hev⟩
  · obtain ⟨x, hx0, hx1⟩ := (hzero.and (eventually_gt_atTop (1 : ℝ))).exists
    have hpos : 0 < x ^ r := Real.rpow_pos_of_pos (by linarith) r
    have hEq : x ^ r = 0 := (hpow x hx1).symm.trans hx0
    linarith
  · have hgt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < (t ^ N)⁻¹ :=
      (tendsto_inv_pow_atTop hN).eventually (eventually_gt_atTop 1)
    let α : ℝ := -(N : ℝ) * r - (e : ℝ)
    have heq_u : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ α = u t := by
      filter_upwards [hev, hgt1, self_mem_nhdsWithin] with t ht hinv htpos
      have h1 : ((t ^ N)⁻¹) ^ r = t ^ e * u t := (hpow _ hinv).symm.trans ht
      have h2 : ((t ^ N)⁻¹) ^ r = t ^ (-(N : ℝ) * r) := by
        rw [Real.inv_rpow (pow_pos htpos N).le, ← Real.rpow_natCast,
          ← Real.rpow_mul htpos.le, ← Real.rpow_neg htpos.le, neg_mul]
      rw [h2] at h1
      have h3 : t ^ α = t ^ (-(N : ℝ) * r) * (t ^ e)⁻¹ := by
        dsimp only [α]
        rw [sub_eq_add_neg, Real.rpow_add htpos, Real.rpow_neg htpos.le, Real.rpow_intCast]
      rw [h3, h1, mul_comm (t ^ e) (u t), mul_assoc, mul_inv_cancel₀ (zpow_ne_zero e htpos.ne'),
        mul_one]
    have hα0 : α = 0 := by
      have htend_u : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) :=
        (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (heq_u.mono fun _ h ↦ h.symm)
      rcases lt_trichotomy α 0 with hlt | heq | hgt
      · have hinf : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) atTop := by
          have hpos : 0 < -α := neg_pos.mpr hlt
          have h0 : Tendsto (fun t : ℝ ↦ t ^ (-α))
              (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ Real.rpow_pos_of_pos ht _⟩
            have hc := ((Real.continuous_rpow_const hpos.le).continuousAt (x := (0 : ℝ))).tendsto
            rw [Real.zero_rpow hpos.ne'] at hc
            exact hc.mono_left nhdsWithin_le_nhds
          refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Function.comp_apply, ← Real.rpow_neg ht.le, neg_neg]
        exact False.elim (not_tendsto_nhds_of_tendsto_atTop hinf (u 0) htend_u)
      · exact heq
      · have h0 : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc := ((Real.continuous_rpow_const hgt.le).continuousAt (x := (0 : ℝ))).tendsto
          rw [Real.zero_rpow hgt.ne'] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        exact False.elim (hu0 (tendsto_nhds_unique htend_u h0))
    refine ⟨(-e : ℚ) / (N : ℚ), ?_⟩
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast
    dsimp only [α] at hα0
    field_simp
    linarith

theorem not_log_bounds_of_isPuiseuxAtTop {f : ℝ → ℝ} (hf : IsPuiseuxAtTop f) :
    ¬ ∀ x : ℝ, 8 < x →
      (1 / 2 : ℝ) * Real.log (x / 4) ≤ f x ∧ f x ≤ (3 / 2 : ℝ) * Real.log (x / 4) := by
  intro hlog
  rcases hf.eventually_zero_or_normal with hzero | ⟨N, e, u, hN, hu, hu0, hev⟩
  · obtain ⟨x, hx0, hx8⟩ := (hzero.and (eventually_gt_atTop (8 : ℝ))).exists
    have h1 := (hlog x hx8).1
    have hpos : 0 < Real.log (x / 4) := Real.log_pos (by linarith)
    have hfx0 : f x = 0 := hx0
    linarith
  · have hgt8 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 8 < (t ^ N)⁻¹ :=
      (tendsto_inv_pow_atTop hN).eventually (eventually_gt_atTop 8)
    by_cases he : 0 ≤ e
    · have hbdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ e * u t ≤ |u 0| + 1 := by
        have hu1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |u t| < |u 0| + 1 :=
          nhdsWithin_le_nhds (hu.continuousAt.abs.eventually (Iio_mem_nhds (lt_add_one |u 0|)))
        have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
          nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
        filter_upwards [hu1, hlt1, self_mem_nhdsWithin] with t hut ht1 htpos
        have hpow1 : t ^ e ≤ 1 := by
          have hm : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
          rw [← hm, zpow_natCast]
          exact pow_le_one₀ htpos.le ht1.le
        have h2 : t ^ e * u t ≤ t ^ e * (|u 0| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hut.le) (zpow_pos htpos e).le
        exact h2.trans (mul_le_of_le_one_left (by positivity) hpow1)
      have hlog_inf : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((t ^ N)⁻¹ / 4))
          (𝓝[>] (0 : ℝ)) atTop := by
        have hdiv : Tendsto (fun t : ℝ ↦ (t ^ N)⁻¹ / 4) (𝓝[>] (0 : ℝ)) atTop :=
          (tendsto_inv_pow_atTop hN).atTop_div_const (by norm_num : (0 : ℝ) < 4)
        exact Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp hdiv)
      have hbig : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          |u 0| + 2 < (1 / 2 : ℝ) * Real.log ((t ^ N)⁻¹ / 4) :=
        hlog_inf.eventually (eventually_gt_atTop (|u 0| + 2))
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := (hev.and (hgt8.and (hbdd.and hbig))).exists
      have hlb := (hlog _ ht2).1
      rw [ht1] at hlb
      linarith
    · have hneg : e ≤ -1 := by omega
      have hupos : 0 < u 0 := by
        by_contra hnp
        have huneg : u 0 < 0 := lt_of_le_of_ne (not_lt.mp hnp) hu0
        have hu_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t < 0 :=
          nhdsWithin_le_nhds (hu.continuousAt.eventually (Iio_mem_nhds huneg))
        obtain ⟨t, ht1, ht2, ht3, htpos⟩ :=
          (hev.and (hgt8.and (hu_ev.and self_mem_nhdsWithin))).exists
        have hlb := (hlog _ ht2).1
        have hposlog : 0 < Real.log ((t ^ N)⁻¹ / 4) := Real.log_pos (by linarith)
        have hnegval : t ^ e * u t < 0 := mul_neg_of_pos_of_neg (zpow_pos htpos e) ht3
        rw [ht1] at hlb
        linarith
      have hu_lb : ∀ᶠ t in 𝓝[>] (0 : ℝ), u 0 / 2 < u t :=
        nhdsWithin_le_nhds (hu.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hupos)))
      have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t * ((3 / 2 : ℝ) * Real.log ((t ^ N)⁻¹ / 4)) < u 0 / 2 := by
        have ht0 : Tendsto (fun t : ℝ ↦ t * ((3 / 2 : ℝ) * Real.log ((t ^ N)⁻¹ / 4)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have htlog : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            refine (tendsto_log_mul_rpow_nhdsGT_zero one_pos).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t _
            rw [Real.rpow_one, mul_comm]
          have h1 : Tendsto (fun t : ℝ ↦ -(N : ℝ) * (t * Real.log t) - t * Real.log 4)
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have ha := htlog.const_mul (-(N : ℝ))
            have hb : Tendsto (fun t : ℝ ↦ t * Real.log 4) (𝓝[>] (0 : ℝ))
                (𝓝 (0 * Real.log 4)) :=
              ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
                nhdsWithin_le_nhds).mul_const (Real.log 4)
            simpa only [mul_zero, zero_mul, sub_zero] using ha.sub hb
          have h2 : Tendsto
              (fun t : ℝ ↦ (3 / 2 : ℝ) * (-(N : ℝ) * (t * Real.log t) - t * Real.log 4))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa only [mul_zero] using h1.const_mul (3 / 2 : ℝ)
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t htpos
          rw [Real.log_div (inv_ne_zero (pow_ne_zero N htpos.ne')) (by norm_num),
            Real.log_inv, Real.log_pow]
          ring
        exact ht0.eventually (Iio_mem_nhds (half_pos hupos))
      obtain ⟨t, ht1, ht2, ht3, ht4, ht5, htpos⟩ :=
        (hev.and (hgt8.and (hu_lb.and (hlt1.and (hsmall.and self_mem_nhdsWithin))))).exists
      have hub := (hlog _ ht2).2
      rw [ht1] at hub
      have hte : t⁻¹ ≤ t ^ e := by
        have h1 : t ^ (-1 : ℤ) ≤ t ^ e :=
          (zpow_le_zpow_iff_right_of_lt_one₀ htpos ht4).mpr hneg
        rwa [zpow_neg_one] at h1
      have hprod : u 0 / 2 < t * (t ^ e * u t) := by
        have h1 : 1 ≤ t * t ^ e := by
          calc (1 : ℝ) = t * t⁻¹ := (mul_inv_cancel₀ htpos.ne').symm
            _ ≤ t * t ^ e := mul_le_mul_of_nonneg_left hte htpos.le
        calc u 0 / 2 < u t := ht3
          _ = 1 * u t := (one_mul _).symm
          _ ≤ (t * t ^ e) * u t := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = t * (t ^ e * u t) := mul_assoc _ _ _
      have hub' : t * (t ^ e * u t) ≤ t * ((3 / 2 : ℝ) * Real.log ((t ^ N)⁻¹ / 4)) :=
        mul_le_mul_of_nonneg_left hub htpos.le
      linarith

end Real
