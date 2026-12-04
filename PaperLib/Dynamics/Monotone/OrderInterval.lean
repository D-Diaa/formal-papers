module

public import PaperLib.Dynamics.Monotone.LimitSet
public import PaperLib.Dynamics.FixedPoints.ANRIndex

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Topological Fixed-Point Index and the Dancer–Hess Order-Interval Trichotomy

Discrete Dancer–Hess index-alternative on compact convex cone order intervals via the
Granas–Leray–Schauder ANR fixed-point index `Dynamics.anrFixedPointIndex`, dyadic step-size
approximation of stationary points and cone-monotone semiflow trajectories, and the unconditional
continuous-time Dancer–Hess / Smith Order-Interval Tipping-Point Trichotomy and Bistability Theorem
in arbitrary real normed spaces (with zero finite-dimensionality assumption).

## Main declarations

- `Dynamics.exists_cone_step_or_fixed_of_anrFixedPointIndex`
- `Dynamics.exists_stationaryPoint_of_frequently_dyadic_fixed`,
  `Dynamics.exists_cone_monotone_orbit_of_frequently_dyadic`,
  `Dynamics.exists_cone_antitone_orbit_of_frequently_dyadic`
- `Dynamics.OrderTippingCase1`, `Dynamics.OrderTippingCase2`,
  `Dynamics.HasIntermediateStationaryPoint`, `Dynamics.OrderTippingCase3Bistable`,
  `Dynamics.orderInterval_trichotomy`, `Dynamics.orderInterval_bistable`
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology Metric TopologicalSpace
open scoped Pointwise
open Dynamics.Semigroup

/-! ### 1. Discrete Dancer–Hess Index-Alternative on Compact Convex Order Intervals -/

section DiscreteDancerHess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma anrFixedPointIndex_ball_eq_one_of_no_radial_eigen {I : Set E}
    (hI_comp : IsCompact I) (hI_conv : Convex ℝ I) {T : ↥I → ↥I} (hT_cont : Continuous T)
    (c : ↥I) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hno_rad : ∀ u : ↥I, ‖u.1 - c.1‖ = ρ → ¬ ∃ θ : ℝ, 0 ≤ θ ∧ (T u).1 - u.1 = θ • (u.1 - c.1)) :
    anrFixedPointIndex T {u : ↥I | ‖u.1 - c.1‖ < ρ} = 1 := by
  have : CompactSpace ↥I := isCompact_iff_compactSpace.mp hI_comp
  have hA : IsAbsoluteNeighborhoodRetractForMetrizable ↥I :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex hI_conv
  let Uc : Set ↥I := {u : ↥I | ‖u.1 - c.1‖ < ρ}
  let Bc : Set ↥I := {u : ↥I | ‖u.1 - c.1‖ ≤ ρ}
  have hUc_open : IsOpen Uc :=
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hBc_cl : IsClosed Bc :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const
  let σ : ℝ → ℝ := fun s ↦ max 0 (min s 1)
  have hσ_cont : Continuous σ := continuous_const.max (continuous_id.min continuous_const)
  have hσ0 : ∀ s, 0 ≤ σ s := fun s ↦ le_max_left 0 _
  have hσ1 : ∀ s, σ s ≤ 1 := fun s ↦ max_le zero_le_one (min_le_right s 1)
  let H : ℝ → ↥I → ↥I := fun s u ↦
    ⟨(1 - σ s) • (T u).1 + σ s • c.1,
      hI_conv (T u).2 c.2 (sub_nonneg.mpr (hσ1 s)) (hσ0 s) (sub_add_cancel 1 (σ s))⟩
  have hH_cont : Continuous fun p : ℝ × ↥I ↦ H p.1 p.2 :=
    (((continuous_const.sub (hσ_cont.comp continuous_fst)).smul
        (continuous_subtype_val.comp (hT_cont.comp continuous_snd))).add
      ((hσ_cont.comp continuous_fst).smul continuous_const)).subtype_mk _
  have hno_sphere : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ↥I, ‖u.1 - c.1‖ = ρ → H s u ≠ u := by
    intro s ⟨hs0, hs1⟩ u hnorm hfix
    have hval : (1 - σ s) • (T u).1 + σ s • c.1 = u.1 := congrArg Subtype.val hfix
    have hσ_eq : σ s = s := by simp [σ, min_eq_left hs1, max_eq_right hs0]
    rw [hσ_eq] at hval
    rcases eq_or_lt_of_le hs1 with rfl | hs_lt
    · simp only [sub_self, zero_smul, zero_add, one_smul] at hval
      rw [← hval, sub_self, norm_zero] at hnorm
      linarith
    · have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
      have hlin : (1 - s) • ((T u).1 - u.1) = s • (u.1 - c.1) := by
        calc
          (1 - s) • ((T u).1 - u.1) = ((1 - s) • (T u).1 + s • c.1) - u.1 + s • (u.1 - c.1) := by
            module
          _ = u.1 - u.1 + s • (u.1 - c.1) := by rw [hval]
          _ = s • (u.1 - c.1) := by simp
      have heig : (T u).1 - u.1 = ((1 - s)⁻¹ * s) • (u.1 - c.1) := by
        calc
          (T u).1 - u.1 = (1 - s)⁻¹ • ((1 - s) • ((T u).1 - u.1)) :=
            (inv_smul_smul₀ h1s_pos.ne' _).symm
          _ = (1 - s)⁻¹ • (s • (u.1 - c.1)) := by rw [hlin]
          _ = ((1 - s)⁻¹ * s) • (u.1 - c.1) := smul_smul _ _ _
      exact hno_rad u hnorm ⟨(1 - s)⁻¹ * s, mul_nonneg (inv_nonneg.mpr h1s_pos.le) hs0, heig⟩
  have hH_adm : IsCompactAdmissibleMapHomotopyOn H Uc := by
    refine ⟨hUc_open, hH_cont.continuousOn, isClosed_closure.isCompact, ?_⟩
    have hF_eq : {u ∈ Uc | ∃ s ∈ Icc (0 : ℝ) 1, H s u = u} =
        Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ Bc) ∩ {p : ℝ × ↥I | H p.1 p.2 = p.2}) := by
      ext u
      constructor
      · rintro ⟨huU, s, hs, hfix⟩
        change ‖u.1 - c.1‖ < ρ at huU
        exact ⟨(s, u), ⟨⟨hs, huU.le⟩, hfix⟩, rfl⟩
      · rintro ⟨⟨s, v⟩, ⟨⟨hs, hvB⟩, hfix⟩, rfl⟩
        refine ⟨lt_of_le_of_ne hvB fun hnorm ↦ hno_sphere s hs v hnorm hfix, s, hs, hfix⟩
    exact hF_eq ▸ ((isCompact_Icc.prod hBc_cl.isCompact).inter_right
      (isClosed_eq hH_cont continuous_snd)).image continuous_snd
  have h0 : EqOn (H 0) T Uc := fun u _ ↦ Subtype.ext (by simp [H, σ])
  have h1 : EqOn (H 1) (fun _ ↦ c) Uc := fun u _ ↦ Subtype.ext (by simp [H, σ])
  have hc_mem : c ∈ Uc := by simpa [Uc] using hρ_pos
  rw [← anrFixedPointIndex_congr_eqOn h0, anrFixedPointIndex_homotopy hA hH_adm,
    anrFixedPointIndex_congr_eqOn h1, anrFixedPointIndex_const_of_mem hA hUc_open hc_mem]

/-- **Discrete Dancer–Hess Index-Alternative**: on a compact convex cone order interval
`I = [x, y]_{K, D}` (`x ≠ y`, `0 < ρ < ‖y - x‖ / 2`), any continuous self-map `T : I → I` either
has a fixed point at distance `≥ ρ` from both `x` and `y`, steps $K$-upward at some point on the
sphere `‖z - x‖ = ρ` in `I`, or steps $K$-downward at some point on the sphere `‖w - y‖ = ρ` in
`I`. -/
theorem exists_cone_step_or_fixed_of_anrFixedPointIndex {K : PointedCone ℝ E} {D : Set E}
    (hD_conv : Convex ℝ D) {x y : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K)
    (hI_comp : IsCompact (coneIcc K D x y)) {T : E → E}
    (hT_cont : ContinuousOn T (coneIcc K D x y))
    (hT_maps : MapsTo T (coneIcc K D x y) (coneIcc K D x y))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : 2 * ρ < ‖y - x‖) :
    (∃ p ∈ coneIcc K D x y, ρ ≤ ‖p - x‖ ∧ ρ ≤ ‖p - y‖ ∧ T p = p) ∨
      (∃ z ∈ coneIcc K D x y, ‖z - x‖ = ρ ∧ T z - z ∈ K) ∨
      (∃ w ∈ coneIcc K D x y, ‖w - y‖ = ρ ∧ w - T w ∈ K) := by
  set I : Set E := coneIcc K D x y
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hno_mid, hno_up, hno_down⟩
  have hxI : x ∈ I := left_mem_coneIcc hxD hxy
  have hyI : y ∈ I := right_mem_coneIcc hyD hxy
  have hI_ne : I.Nonempty := ⟨x, hxI⟩
  have hI_conv : Convex ℝ I := convex_coneIcc hD_conv x y
  have hA : IsAbsoluteNeighborhoodRetractForMetrizable ↥I :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex hI_conv
  let T_I : ↥I → ↥I := fun z ↦ ⟨T z.1, hT_maps z.2⟩
  have hT_I_cont : Continuous T_I :=
    (hT_cont.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  obtain ⟨hT_adm, hind_univ⟩ :=
    anrFixedPointIndex_univ_eq_one_of_convex hI_ne hI_comp hI_conv hT_I_cont
  let Ux : Set ↥I := {z : ↥I | ‖z.1 - x‖ < ρ}
  let Uy : Set ↥I := {z : ↥I | ‖z.1 - y‖ < ρ}
  have hUx_open : IsOpen Ux :=
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hUy_open : IsOpen Uy :=
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hdisj : Disjoint Ux Uy := Set.disjoint_left.mpr fun z hzx hzy ↦ by
    have htri : ‖y - x‖ ≤ ‖z.1 - x‖ + ‖z.1 - y‖ := by
      calc
        ‖y - x‖ = ‖(z.1 - x) - (z.1 - y)‖ := by abel_nf
        _ ≤ ‖z.1 - x‖ + ‖z.1 - y‖ := norm_sub_le _ _
    change ‖z.1 - x‖ < ρ at hzx
    change ‖z.1 - y‖ < ρ at hzy
    linarith
  have hcov : {z ∈ (Set.univ : Set ↥I) | T_I z = z} ⊆ Ux ∪ Uy := by
    rintro z ⟨-, hfix⟩
    have hTp : T z.1 = z.1 := congrArg Subtype.val hfix
    by_contra hnot
    rcases not_or.mp hnot with ⟨hnx, hny⟩
    exact hno_mid z.1 z.2 (not_lt.mp hnx) (not_lt.mp hny) hTp
  have hadd := anrFixedPointIndex_additivity hA hT_adm hUx_open hUy_open
    (subset_univ _) (subset_univ _) hdisj hcov
  have hind_x : anrFixedPointIndex T_I Ux = 1 :=
    anrFixedPointIndex_ball_eq_one_of_no_radial_eigen hI_comp hI_conv hT_I_cont ⟨x, hxI⟩ hρ_pos
      fun z hnorm ⟨θ, hθ, heig⟩ ↦ hno_up z.1 z.2 hnorm
        (heig ▸ K.smul_mem hθ (mem_coneIcc_iff.mp z.2).2.1)
  have hind_y : anrFixedPointIndex T_I Uy = 1 :=
    anrFixedPointIndex_ball_eq_one_of_no_radial_eigen hI_comp hI_conv hT_I_cont ⟨y, hyI⟩ hρ_pos
      fun w hnorm ⟨θ, hθ, heig⟩ ↦ hno_down w.1 w.2 hnorm (by
        have hneg : w.1 - T w.1 = θ • (y - w.1) := by
          calc
            w.1 - T w.1 = -((T_I w).1 - w.1) := (neg_sub _ _).symm
            _ = -(θ • (w.1 - y)) := by rw [heig]
            _ = θ • (y - w.1) := by rw [← smul_neg, neg_sub]
        exact hneg ▸ K.smul_mem hθ (mem_coneIcc_iff.mp w.2).2.2)
  rw [hind_univ, hind_x, hind_y] at hadd
  omega

end DiscreteDancerHess

/-! ### 2. Dyadic Approximation of Stationary Points and Cone-Monotone Orbits -/

section DyadicApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def subseqOfFrequently {P : ℕ → Prop} (hf : ∃ᶠ n in atTop, P n) : ℕ → ℕ
  | 0 => Classical.choose (Filter.frequently_atTop.mp hf 0)
  | k + 1 => Classical.choose (Filter.frequently_atTop.mp hf (subseqOfFrequently hf k + 1))

private lemma strictMono_subseqOfFrequently {P : ℕ → Prop} (hf : ∃ᶠ n in atTop, P n) :
    StrictMono (subseqOfFrequently hf) :=
  strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (Filter.frequently_atTop.mp hf (subseqOfFrequently hf k + 1))).1

private lemma prop_subseqOfFrequently {P : ℕ → Prop} (hf : ∃ᶠ n in atTop, P n) (k : ℕ) :
    P (subseqOfFrequently hf k) := by
  cases k with
  | zero => exact (Classical.choose_spec (Filter.frequently_atTop.mp hf 0)).2
  | succ k =>
    exact (Classical.choose_spec (Filter.frequently_atTop.mp hf (subseqOfFrequently hf k + 1))).2

private noncomputable def dyadicFloorTime (n : ℕ) (t : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / (2 : ℝ) ^ n

private lemma dyadicFloorTime_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ dyadicFloorTime n t :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two n)

private lemma tendsto_dyadicFloorTime {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun k ↦ dyadicFloorTime (ν k) t) atTop (nhds t) := by
  have hdiff_lo : ∀ k, 0 ≤ t - dyadicFloorTime (ν k) t := fun k ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (ν k) := pow_pos zero_lt_two _
    have hfl : (⌊(2 : ℝ) ^ (ν k) * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ (ν k) * t :=
      Nat.floor_le (mul_nonneg h2.le ht)
    rw [sub_nonneg, dyadicFloorTime, div_le_iff₀ h2]
    linarith
  have hdiff_hi : ∀ k, t - dyadicFloorTime (ν k) t ≤ (1 / 2 : ℝ) ^ (ν k) := fun k ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (ν k) := pow_pos zero_lt_two _
    have hlt : (2 : ℝ) ^ (ν k) * t < (⌊(2 : ℝ) ^ (ν k) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : t - dyadicFloorTime (ν k) t ≤ 1 / (2 : ℝ) ^ (ν k) := by
      rw [dyadicFloorTime, sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
      linarith
    simpa [one_div_pow] using hdiv
  have hzero : Tendsto (fun k ↦ t - dyadicFloorTime (ν k) t) atTop (nhds 0) :=
    squeeze_zero hdiff_lo hdiff_hi
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hν)
  simpa using (tendsto_const_nhds (x := t)).sub hzero

omit [NormedSpace ℝ E] in
/-- If `S((2 ^ n)⁻¹, p_n) = p_n` holds for `p_n ∈ C` along infinitely many `n ∈ ℕ` in a closed
subset `C` of compact `I`, then `S` admits a stationary point in `C`. -/
theorem exists_stationaryPoint_of_frequently_dyadic_fixed {I C : Set E}
    (hI_comp : IsCompact I) (hC_cl : IsClosed C) (hCI : C ⊆ I)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S I)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ I))
    (hfreq : ∃ᶠ n in atTop, ∃ p ∈ C, S ((2 : ℝ) ^ n)⁻¹ p = p) :
    ∃ p ∈ C, IsStationaryPoint S p := by
  let φ := subseqOfFrequently hfreq
  have hφ_mono : StrictMono φ := strictMono_subseqOfFrequently hfreq
  choose p hpC hp_fix using prop_subseqOfFrequently hfreq
  have hC_comp : IsCompact C := hI_comp.of_isClosed_subset hC_cl hCI
  obtain ⟨p₀, hp₀C, ψ, hψ_mono, hp_tend⟩ := hC_comp.tendsto_subseq hpC
  let ν : ℕ → ℕ := φ ∘ ψ
  have hν_top : Tendsto ν atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  refine ⟨p₀, hp₀C, fun t ht ↦ ?_⟩
  have hiter : ∀ (n m : ℕ) (u : E), u ∈ I → S ((2 : ℝ) ^ n)⁻¹ u = u →
      S ((m : ℝ) * ((2 : ℝ) ^ n)⁻¹) u = u := by
    intro n m u huI hfix
    induction m with
    | zero => simpa using hsem.1 u huI
    | succ m ih =>
      have hh : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg zero_le_two n)
      have hm : (0 : ℝ) ≤ (m : ℝ) * ((2 : ℝ) ^ n)⁻¹ := mul_nonneg (Nat.cast_nonneg m) hh
      have hsplit : ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ =
          ((2 : ℝ) ^ n)⁻¹ + (m : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by push_cast; ring
      rw [hsplit, hsem.2.1 hh hm u huI, ih, hfix]
  have hseq_eq : ∀ k, S (dyadicFloorTime (ν k) t) (p (ψ k)) = p (ψ k) := fun k ↦ by
    simpa [dyadicFloorTime, div_eq_mul_inv] using
      hiter (ν k) ⌊(2 : ℝ) ^ (ν k) * t⌋₊ (p (ψ k)) (hCI (hpC (ψ k))) (hp_fix (ψ k))
  have ht_tend : Tendsto (fun k ↦ dyadicFloorTime (ν k) t) atTop (nhds t) :=
    tendsto_dyadicFloorTime hν_top ht
  have hprod_tend : Tendsto (fun k ↦ (dyadicFloorTime (ν k) t, p (ψ k))) atTop
      (nhdsWithin (t, p₀) (Ici 0 ×ˢ I)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_tend.prodMk_nhds hp_tend,
      Eventually.of_forall fun k ↦ ⟨mem_Ici.mpr (dyadicFloorTime_nonneg (ν k) t), hCI (hpC (ψ k))⟩⟩
  have hS_tend : Tendsto (fun k ↦ S (dyadicFloorTime (ν k) t) (p (ψ k))) atTop (nhds (S t p₀)) :=
    (hjoint.continuousWithinAt ⟨mem_Ici.mpr ht, hCI hp₀C⟩).tendsto.comp hprod_tend
  exact tendsto_nhds_unique hS_tend (hp_tend.congr fun k ↦ (hseq_eq k).symm)

/-- If `S((2 ^ n)⁻¹, z_n) - z_n ∈ K` holds for `z_n ∈ C` along infinitely many `n ∈ ℕ` in a closed
subset `C` of compact forward-invariant `I`, then `C` contains a point whose forward `S`-orbit is
$K$-nondecreasing on `[0, +∞)`. -/
theorem exists_cone_monotone_orbit_of_frequently_dyadic {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) {I C : Set E}
    (hI_comp : IsCompact I) (hC_cl : IsClosed C) (hCI : C ⊆ I)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S I) (hinv : IsForwardInvariant S I)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ I))
    (hmono : IsConeMonotoneOn K S I)
    (hfreq : ∃ᶠ n in atTop, ∃ z ∈ C, S ((2 : ℝ) ^ n)⁻¹ z - z ∈ K) :
    ∃ z ∈ C, ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → S t z - S s z ∈ K := by
  let φ := subseqOfFrequently hfreq
  have hφ_mono : StrictMono φ := strictMono_subseqOfFrequently hfreq
  choose z hzC hz_step using prop_subseqOfFrequently hfreq
  have hC_comp : IsCompact C := hI_comp.of_isClosed_subset hC_cl hCI
  obtain ⟨z₀, hz₀C, ψ, hψ_mono, hz_tend⟩ := hC_comp.tendsto_subseq hzC
  let ν : ℕ → ℕ := φ ∘ ψ
  have hν_top : Tendsto ν atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  refine ⟨z₀, hz₀C, fun s t hs hst ↦ ?_⟩
  have ht : 0 ≤ t := hs.trans hst
  have hstep_chain : ∀ (n a d : ℕ) (u : E), u ∈ I → S ((2 : ℝ) ^ n)⁻¹ u - u ∈ K →
      S (((a + d : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) u - S ((a : ℝ) * ((2 : ℝ) ^ n)⁻¹) u ∈ K := by
    intro n a d u huI hstep
    induction d with
    | zero => simp
    | succ d ih =>
      have hh : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg zero_le_two n)
      have had : (0 : ℝ) ≤ ((a + d : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ :=
        mul_nonneg (Nat.cast_nonneg _) hh
      have h1 : S (((a + (d + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) u =
          S (((a + d : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) (S ((2 : ℝ) ^ n)⁻¹ u) := by
        rw [← hsem.2.1 had hh u huI]
        congr 1
        push_cast
        ring
      have htop : S (((a + (d + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) u -
          S (((a + d : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) u ∈ K := by
        rw [h1]
        exact hmono had huI (hinv hh huI) hstep
      simpa [sub_add_sub_cancel] using K.add_mem htop ih
  have hseq_mem : ∀ k,
      S (dyadicFloorTime (ν k) t) (z (ψ k)) - S (dyadicFloorTime (ν k) s) (z (ψ k)) ∈ K := by
    intro k
    let a := ⌊(2 : ℝ) ^ (ν k) * s⌋₊
    let b := ⌊(2 : ℝ) ^ (ν k) * t⌋₊
    have hab : a ≤ b := Nat.floor_mono (mul_le_mul_of_nonneg_left hst (pow_nonneg zero_le_two _))
    have hba : a + (b - a) = b := Nat.add_sub_of_le hab
    have hmem := hstep_chain (ν k) a (b - a) (z (ψ k)) (hCI (hzC (ψ k))) (hz_step (ψ k))
    rw [hba] at hmem
    simpa [dyadicFloorTime, a, b, div_eq_mul_inv] using hmem
  have ht_tend : Tendsto (fun k ↦ dyadicFloorTime (ν k) t) atTop (nhds t) :=
    tendsto_dyadicFloorTime hν_top ht
  have hs_tend : Tendsto (fun k ↦ dyadicFloorTime (ν k) s) atTop (nhds s) :=
    tendsto_dyadicFloorTime hν_top hs
  have hSt_tend : Tendsto (fun k ↦ S (dyadicFloorTime (ν k) t) (z (ψ k))) atTop (nhds (S t z₀)) :=
    (hjoint.continuousWithinAt ⟨mem_Ici.mpr ht, hCI hz₀C⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht_tend.prodMk_nhds hz_tend,
        Eventually.of_forall fun k ↦ ⟨mem_Ici.mpr (dyadicFloorTime_nonneg (ν k) t),
          hCI (hzC (ψ k))⟩⟩)
  have hSs_tend : Tendsto (fun k ↦ S (dyadicFloorTime (ν k) s) (z (ψ k))) atTop (nhds (S s z₀)) :=
    (hjoint.continuousWithinAt ⟨mem_Ici.mpr hs, hCI hz₀C⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs_tend.prodMk_nhds hz_tend,
        Eventually.of_forall fun k ↦ ⟨mem_Ici.mpr (dyadicFloorTime_nonneg (ν k) s),
          hCI (hzC (ψ k))⟩⟩)
  exact hK_closed.mem_of_tendsto (hSt_tend.sub hSs_tend) (Eventually.of_forall hseq_mem)

/-- Dual dyadic approximation: if `w_n - S((2 ^ n)⁻¹, w_n) ∈ K` holds for `w_n ∈ C` along
infinitely many `n ∈ ℕ`, then `C` contains a point whose forward `S`-orbit is $K$-nonincreasing on
`[0, +∞)`. -/
theorem exists_cone_antitone_orbit_of_frequently_dyadic {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) {I C : Set E}
    (hI_comp : IsCompact I) (hC_cl : IsClosed C) (hCI : C ⊆ I)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S I) (hinv : IsForwardInvariant S I)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ I))
    (hmono : IsConeMonotoneOn K S I)
    (hfreq : ∃ᶠ n in atTop, ∃ w ∈ C, w - S ((2 : ℝ) ^ n)⁻¹ w ∈ K) :
    ∃ w ∈ C, ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → S s w - S t w ∈ K := by
  have hK_neg_cl : IsClosed ((-K : PointedCone ℝ E) : Set E) := by
    have : ((-K : PointedCone ℝ E) : Set E) = (fun v : E ↦ -v) ⁻¹' (K : Set E) := by
      ext v; simp
    exact this ▸ hK_closed.preimage continuous_neg
  have hmono_neg : IsConeMonotoneOn (-K) S I := fun t ht a b ha hb hab ↦ by
    rw [Submodule.mem_neg, neg_sub] at hab ⊢
    exact hmono ht hb ha hab
  have hfreq_neg : ∃ᶠ n in atTop, ∃ w ∈ C, S ((2 : ℝ) ^ n)⁻¹ w - w ∈ (-K : PointedCone ℝ E) := by
    refine hfreq.mono fun n ⟨w, hwC, hw⟩ ↦ ⟨w, hwC, ?_⟩
    rwa [Submodule.mem_neg, neg_sub]
  obtain ⟨w₀, hw₀C, horb⟩ := exists_cone_monotone_orbit_of_frequently_dyadic hK_neg_cl hI_comp hC_cl
    hCI hsem hinv hjoint hmono_neg hfreq_neg
  refine ⟨w₀, hw₀C, fun s t hs hst ↦ ?_⟩
  have h := horb hs hst
  rwa [Submodule.mem_neg, neg_sub] at h

end DyadicApproximation

/-! ### 3. Dancer–Hess and Smith Order-Interval Tipping-Point Trichotomy and Bistability -/

section OrderIntervalTrichotomy

variable {E : Type*}

/-- **Case 1** of the Order-Interval Tipping-Point Trichotomy on `[x, y]_{K, D}`: every initial
state in `[x, y]_{K, D} \ {x}` converges to `y` as `t → +∞`, and there is no intermediate
stationary point in `[x, y]_{K, D} \ {x, y}`. -/
def OrderTippingCase1 [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : PointedCone ℝ E) (S : ℝ → E → E) (D : Set E) (x y : E) : Prop :=
  (∀ u ∈ coneIcc K D x y, u ≠ x → Tendsto (fun t ↦ S t u) atTop (nhds y)) ∧
    ¬ ∃ z ∈ coneIcc K D x y, z ≠ x ∧ z ≠ y ∧ IsStationaryPoint S z

@[simp, grind =]
theorem orderTippingCase1_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : PointedCone ℝ E} {S : ℝ → E → E} {D : Set E} {x y : E} :
    OrderTippingCase1 K S D x y ↔
      (∀ u ∈ coneIcc K D x y, u ≠ x → Tendsto (fun t ↦ S t u) atTop (nhds y)) ∧
        ¬ ∃ z ∈ coneIcc K D x y, z ≠ x ∧ z ≠ y ∧ IsStationaryPoint S z :=
  Iff.rfl

/-- **Case 2** of the Order-Interval Tipping-Point Trichotomy on `[x, y]_{K, D}`: every initial
state in `[x, y]_{K, D} \ {y}` converges to `x` as `t → +∞`, and there is no intermediate
stationary point in `[x, y]_{K, D} \ {x, y}`. -/
def OrderTippingCase2 [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : PointedCone ℝ E) (S : ℝ → E → E) (D : Set E) (x y : E) : Prop :=
  (∀ u ∈ coneIcc K D x y, u ≠ y → Tendsto (fun t ↦ S t u) atTop (nhds x)) ∧
    ¬ ∃ z ∈ coneIcc K D x y, z ≠ x ∧ z ≠ y ∧ IsStationaryPoint S z

@[simp, grind =]
theorem orderTippingCase2_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : PointedCone ℝ E} {S : ℝ → E → E} {D : Set E} {x y : E} :
    OrderTippingCase2 K S D x y ↔
      (∀ u ∈ coneIcc K D x y, u ≠ y → Tendsto (fun t ↦ S t u) atTop (nhds x)) ∧
        ¬ ∃ z ∈ coneIcc K D x y, z ≠ x ∧ z ≠ y ∧ IsStationaryPoint S z :=
  Iff.rfl

/-- **Case 3** of the Order-Interval Tipping-Point Trichotomy on `[x, y]_{K, D}`: existence of an
intermediate stationary point `z ∈ [x, y]_{K, D} \ {x, y}`. -/
def HasIntermediateStationaryPoint [AddCommGroup E] [Module ℝ E]
    (K : PointedCone ℝ E) (S : ℝ → E → E) (D : Set E) (x y : E) : Prop :=
  ∃ z ∈ coneIcc K D x y, z ≠ x ∧ z ≠ y ∧ IsStationaryPoint S z

@[simp, grind =]
theorem hasIntermediateStationaryPoint_iff [AddCommGroup E] [Module ℝ E]
    {K : PointedCone ℝ E} {S : ℝ → E → E} {D : Set E} {x y : E} :
    HasIntermediateStationaryPoint K S D x y ↔
      ∃ z ∈ coneIcc K D x y, z ≠ x ∧ z ≠ y ∧ IsStationaryPoint S z :=
  Iff.rfl

/-- **Bistable Case 3** on `[x, y]_{K, D}`: `S` admits an intermediate stationary point in
`[x, y]_{K, D} \ {x, y}`, both endpoints `x` and `y` are locally attracting on `[x, y]_{K, D}`, and
their basins of attraction in `[x, y]_{K, D}` are disjoint. -/
def OrderTippingCase3Bistable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : PointedCone ℝ E) (S : ℝ → E → E) (D : Set E) (x y : E) : Prop :=
  HasIntermediateStationaryPoint K S D x y ∧
    IsLocallyAttractingOn S (coneIcc K D x y) x ∧
    IsLocallyAttractingOn S (coneIcc K D x y) y ∧
    Disjoint (attractionBasinOn S (coneIcc K D x y) x) (attractionBasinOn S (coneIcc K D x y) y)

@[simp, grind =]
theorem orderTippingCase3Bistable_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : PointedCone ℝ E} {S : ℝ → E → E} {D : Set E} {x y : E} :
    OrderTippingCase3Bistable K S D x y ↔
      HasIntermediateStationaryPoint K S D x y ∧
        IsLocallyAttractingOn S (coneIcc K D x y) x ∧
        IsLocallyAttractingOn S (coneIcc K D x y) y ∧
        Disjoint (attractionBasinOn S (coneIcc K D x y) x)
          (attractionBasinOn S (coneIcc K D x y) y) :=
  Iff.rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_sphere_tendsto_of_no_intermediate {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥) {D : Set E}
    (hD_conv : Convex ℝ D) {x y : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K)
    (hI_comp : IsCompact (coneIcc K D x y))
    {S : ℝ → E → E} (hsem_I : IsSemiflowOn S (coneIcc K D x y))
    (hinv_I : IsForwardInvariant S (coneIcc K D x y))
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ coneIcc K D x y))
    (hmono_I : IsConeMonotoneOn K S (coneIcc K D x y))
    (hmid : ¬ HasIntermediateStationaryPoint K S D x y)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : 2 * ρ < ‖y - x‖) :
    (∃ z ∈ coneIcc K D x y, ‖z - x‖ = ρ ∧ Tendsto (fun t ↦ S t z) atTop (nhds y)) ∨
      (∃ w ∈ coneIcc K D x y, ‖w - y‖ = ρ ∧ Tendsto (fun t ↦ S t w) atTop (nhds x)) := by
  set I : Set E := coneIcc K D x y
  let Cmid : Set E := {p ∈ I | ρ ≤ ‖p - x‖ ∧ ρ ≤ ‖p - y‖}
  let Cx : Set E := {z ∈ I | ‖z - x‖ = ρ}
  let Cy : Set E := {w ∈ I | ‖w - y‖ = ρ}
  have hI_cl : IsClosed I := hI_comp.isClosed
  have hCmid_cl : IsClosed Cmid := hI_cl.inter
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  have hCx_cl : IsClosed Cx :=
    hI_cl.inter (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)
  have hCy_cl : IsClosed Cy :=
    hI_cl.inter (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)
  have hstep_all : ∀ n : ℕ,
      (∃ p ∈ Cmid, S ((2 : ℝ) ^ n)⁻¹ p = p) ∨
        (∃ z ∈ Cx, S ((2 : ℝ) ^ n)⁻¹ z - z ∈ K) ∨
        (∃ w ∈ Cy, w - S ((2 : ℝ) ^ n)⁻¹ w ∈ K) := by
    intro n
    have hn_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg zero_le_two n)
    rcases exists_cone_step_or_fixed_of_anrFixedPointIndex hD_conv hxD hyD hxy hI_comp
      (hsem_I.2.2 hn_nonneg) (fun u hu ↦ hinv_I hn_nonneg hu) hρ_pos hρ_lt with
      ⟨p, hpI, hpx, hpy, hfix⟩ | ⟨z, hzI, hzx, hup⟩ | ⟨w, hwI, hwy, hdn⟩
    · exact Or.inl ⟨p, ⟨hpI, hpx, hpy⟩, hfix⟩
    · exact Or.inr (Or.inl ⟨z, ⟨hzI, hzx⟩, hup⟩)
    · exact Or.inr (Or.inr ⟨w, ⟨hwI, hwy⟩, hdn⟩)
  have hfreq3 : (∃ᶠ n in atTop, ∃ p ∈ Cmid, S ((2 : ℝ) ^ n)⁻¹ p = p) ∨
      (∃ᶠ n in atTop, ∃ z ∈ Cx, S ((2 : ℝ) ^ n)⁻¹ z - z ∈ K) ∨
      (∃ᶠ n in atTop, ∃ w ∈ Cy, w - S ((2 : ℝ) ^ n)⁻¹ w ∈ K) := by
    by_contra hnf
    rcases not_or.mp hnf with ⟨hf1, hnf23⟩
    rcases not_or.mp hnf23 with ⟨hf2, hf3⟩
    rw [Filter.not_frequently] at hf1 hf2 hf3
    obtain ⟨n, hn1, hn2, hn3⟩ := (hf1.and (hf2.and hf3)).exists
    rcases hstep_all n with h1 | h2 | h3
    · exact hn1 h1
    · exact hn2 h2
    · exact hn3 h3
  rcases hfreq3 with hfreq_mid | hfreq_up | hfreq_dn
  · obtain ⟨p, ⟨hpI, hpx, hpy⟩, hp_stat⟩ :=
      exists_stationaryPoint_of_frequently_dyadic_fixed hI_comp hCmid_cl (fun _ hp ↦ hp.1)
        hsem_I hjoint hfreq_mid
    have hpx_ne : p ≠ x := fun h ↦ by subst h; simp only [sub_self, norm_zero] at hpx; linarith
    have hpy_ne : p ≠ y := fun h ↦ by subst h; simp only [sub_self, norm_zero] at hpy; linarith
    exact False.elim (hmid ⟨p, hpI, hpx_ne, hpy_ne, hp_stat⟩)
  · obtain ⟨z, ⟨hzI, hzx_norm⟩, hz_mono⟩ :=
      exists_cone_monotone_orbit_of_frequently_dyadic hK_closed hI_comp hCx_cl (fun _ hz ↦ hz.1)
        hsem_I hinv_I hjoint hmono_I hfreq_up
    obtain ⟨e, heI, hz_tend, he_ge⟩ := exists_tendsto_of_cone_monotone hK_closed hK_proper
      hI_comp (fun t ht ↦ hinv_I ht hzI) hz_mono
    have he_stat : IsStationaryPoint S e :=
      isStationaryPoint_of_tendsto_orbit hsem_I hinv_I hzI heI hz_tend
    have he_ne_x : e ≠ x := fun hex ↦ by
      have hxSz : x - z ∈ K := by simpa [hex, hsem_I.1 z hzI] using he_ge 0 le_rfl
      have hzx_eq : z = x :=
        eq_of_sub_mem_of_inf_neg_eq_bot hK_proper hxSz (mem_coneIcc_iff.mp hzI).2.1
      rw [hzx_eq, sub_self, norm_zero] at hzx_norm
      linarith
    have he_eq_y : e = y := by
      by_contra hey
      exact hmid ⟨e, heI, he_ne_x, hey, he_stat⟩
    exact Or.inl ⟨z, hzI, hzx_norm, he_eq_y ▸ hz_tend⟩
  · obtain ⟨w, ⟨hwI, hwy_norm⟩, hw_anti⟩ :=
      exists_cone_antitone_orbit_of_frequently_dyadic hK_closed hI_comp hCy_cl (fun _ hw ↦ hw.1)
        hsem_I hinv_I hjoint hmono_I hfreq_dn
    obtain ⟨e, heI, hw_tend, he_le⟩ := exists_tendsto_of_cone_antitone hK_closed hK_proper
      hI_comp (fun t ht ↦ hinv_I ht hwI) hw_anti
    have he_stat : IsStationaryPoint S e :=
      isStationaryPoint_of_tendsto_orbit hsem_I hinv_I hwI heI hw_tend
    have he_ne_y : e ≠ y := fun hey ↦ by
      have hSw0 : w - y ∈ K := by simpa [hey, hsem_I.1 w hwI] using he_le 0 le_rfl
      have hwy_eq : w = y :=
        eq_of_sub_mem_of_inf_neg_eq_bot hK_proper (mem_coneIcc_iff.mp hwI).2.2 hSw0
      rw [hwy_eq, sub_self, norm_zero] at hwy_norm
      linarith
    have he_eq_x : e = x := by
      by_contra hex
      exact hmid ⟨e, heI, hex, he_ne_y, he_stat⟩
    exact Or.inr ⟨w, hwI, hwy_norm, he_eq_x ▸ hw_tend⟩

/-- **Dancer–Hess and Smith Order-Interval Tipping-Point Trichotomy**: in any real normed space `E`,
if `S` is a strongly `(K, V)`-monotone semiflow on a convex forward-invariant domain `D`
(`D - D ⊆ V`) that is jointly continuous on `[0, +∞) × [x, y]_{K, D}` for a compact cone order
interval `[x, y]_{K, D}` between distinct stationary points `x, y ∈ D` (`y - x ∈ K`), then either
`y` attracts `[x, y]_{K, D} \ {x}`, `x` attracts `[x, y]_{K, D} \ {y}`, or `S` admits an
intermediate stationary point `z ∈ [x, y]_{K, D} \ {x, y}`. -/
theorem orderInterval_trichotomy {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E))
    (hK_proper : K ⊓ -K = ⊥) {V : Submodule ℝ E} {D : Set E}
    (hD_conv : Convex ℝ D) (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V)
    {x y : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K) (hne : x ≠ y)
    (hI_comp : IsCompact (coneIcc K D x y))
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ coneIcc K D x y))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    (hx_stat : IsStationaryPoint S x) (hy_stat : IsStationaryPoint S y) :
    OrderTippingCase1 K S D x y ∨ OrderTippingCase2 K S D x y ∨
      HasIntermediateStationaryPoint K S D x y := by
  set I : Set E := coneIcc K D x y
  by_cases hmid : HasIntermediateStationaryPoint K S D x y
  · exact Or.inr (Or.inr hmid)
  have hI_sub : I ⊆ D := coneIcc_subset K D x y
  have hsem_I : IsSemiflowOn S I := hsem.mono hI_sub
  have hinv_I : IsForwardInvariant S I :=
    isForwardInvariant_coneIcc hinv hstrong.1 hxD hyD hx_stat hy_stat
  have hstrong_I : IsStronglyConeMonotoneOn K V S I := hstrong.mono_set hI_sub
  have hd_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hne.symm
  let rSeq : ℕ → ℝ := fun j ↦ ‖y - x‖ / (3 * ((j : ℝ) + 1))
  have hr_pos : ∀ j, 0 < rSeq j := fun j ↦ div_pos hd_pos (by positivity)
  have hr_lt : ∀ j, 2 * rSeq j < ‖y - x‖ := fun j ↦ by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp [rSeq]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hr_tend : Tendsto rSeq atTop (nhds 0) := by
    have hinv_tend : Tendsto (fun j : ℕ ↦ (‖y - x‖ / 3) * (((j : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := ‖y - x‖ / 3)).mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine hinv_tend.congr fun j ↦ ?_
    dsimp [rSeq]
    field_simp
  have hfreq_rad :
      (∃ᶠ j in atTop, ∃ z ∈ I, ‖z - x‖ = rSeq j ∧ Tendsto (fun t ↦ S t z) atTop (nhds y)) ∨
        (∃ᶠ j in atTop, ∃ w ∈ I, ‖w - y‖ = rSeq j ∧ Tendsto (fun t ↦ S t w) atTop (nhds x)) := by
    by_contra hnf
    rcases not_or.mp hnf with ⟨hf1, hf2⟩
    rw [Filter.not_frequently] at hf1 hf2
    obtain ⟨j, hj1, hj2⟩ := (hf1.and hf2).exists
    rcases exists_sphere_tendsto_of_no_intermediate hK_closed hK_proper hD_conv hxD hyD hxy hI_comp
      hsem_I hinv_I hjoint hstrong_I.1 hmid (hr_pos j) (hr_lt j) with h1 | h2
    · exact hj1 h1
    · exact hj2 h2
  have hxI : x ∈ I := left_mem_coneIcc hxD hxy
  have hyI : y ∈ I := right_mem_coneIcc hyD hxy
  rcases hfreq_rad with hfreq_y | hfreq_x
  · refine Or.inl ⟨fun u huI hu_ne_x ↦ ?_, hmid⟩
    have hrel : S 1 u - x ∈ relConeInterior K V := by
      have h := hstrong_I.2 zero_lt_one hxI huI (mem_coneIcc_iff.mp huI).2.1 (Ne.symm hu_ne_x)
      rwa [hx_stat zero_le_one] at h
    rcases mem_relConeInterior_iff.mp hrel with ⟨-, W, hW, hmemW, hWV⟩
    have hball_W : ∃ δ > 0, ∀ z : E, ‖z - x‖ < δ → S 1 u - z ∈ W := by
      rcases Metric.isOpen_iff.mp hW (S 1 u - x) hmemW with ⟨δ, hδ, hsubW⟩
      refine ⟨δ, hδ, fun z hz ↦ hsubW (Metric.mem_ball.mpr ?_)⟩
      rw [dist_eq_norm]
      have heq : (S 1 u - z) - (S 1 u - x) = -(z - x) := by abel
      rwa [heq, norm_neg]
    rcases hball_W with ⟨δ, hδ, hδW⟩
    have hev_r : ∀ᶠ j in atTop, rSeq j < δ := hr_tend.eventually (gt_mem_nhds hδ)
    obtain ⟨j, ⟨z, hzI, hzx_r, hz_tend_y⟩, hrj_lt⟩ := (hfreq_y.and_eventually hev_r).exists
    have hS1u_I : S 1 u ∈ I := hinv_I zero_le_one huI
    have hz_le_S1u : S 1 u - z ∈ K := hWV ⟨hδW z (hzx_r.trans_lt hrj_lt),
      hDV z (hI_sub hzI) (S 1 u) (hI_sub hS1u_I)⟩
    have hS1_tend : Tendsto (fun t ↦ S t (S 1 u)) atTop (nhds y) :=
      tendsto_of_cone_squeeze hK_closed hK_proper hI_comp hz_tend_y tendsto_const_nhds
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hinv_I ht hS1u_I)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hstrong_I.1 ht hzI hS1u_I hz_le_S1u)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (mem_coneIcc_iff.mp (hinv_I ht hS1u_I)).2.2)
    have hshift : Tendsto (fun t ↦ S (t - 1 + 1) u) atTop (nhds y) := by
      have hcomp : Tendsto (fun t ↦ S (t - 1) (S 1 u)) atTop (nhds y) :=
        hS1_tend.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
      exact hcomp.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        (hsem_I.2.1 (sub_nonneg.mpr ht) zero_le_one u huI).symm)
    simpa [sub_add_cancel] using hshift
  · refine Or.inr (Or.inl ⟨fun u huI hu_ne_y ↦ ?_, hmid⟩)
    have hrel : y - S 1 u ∈ relConeInterior K V := by
      have h := hstrong_I.2 zero_lt_one huI hyI (mem_coneIcc_iff.mp huI).2.2 hu_ne_y
      rwa [hy_stat zero_le_one] at h
    rcases mem_relConeInterior_iff.mp hrel with ⟨-, W, hW, hmemW, hWV⟩
    have hball_W : ∃ δ > 0, ∀ w : E, ‖w - y‖ < δ → w - S 1 u ∈ W := by
      rcases Metric.isOpen_iff.mp hW (y - S 1 u) hmemW with ⟨δ, hδ, hsubW⟩
      refine ⟨δ, hδ, fun w hw ↦ hsubW (Metric.mem_ball.mpr ?_)⟩
      rw [dist_eq_norm]
      have heq : (w - S 1 u) - (y - S 1 u) = w - y := by abel
      rwa [heq]
    rcases hball_W with ⟨δ, hδ, hδW⟩
    have hev_r : ∀ᶠ j in atTop, rSeq j < δ := hr_tend.eventually (gt_mem_nhds hδ)
    obtain ⟨j, ⟨w, hwI, hwy_r, hw_tend_x⟩, hrj_lt⟩ := (hfreq_x.and_eventually hev_r).exists
    have hS1u_I : S 1 u ∈ I := hinv_I zero_le_one huI
    have hS1u_le_w : w - S 1 u ∈ K := hWV ⟨hδW w (hwy_r.trans_lt hrj_lt),
      hDV (S 1 u) (hI_sub hS1u_I) w (hI_sub hwI)⟩
    have hS1_tend : Tendsto (fun t ↦ S t (S 1 u)) atTop (nhds x) :=
      tendsto_of_cone_squeeze hK_closed hK_proper hI_comp tendsto_const_nhds hw_tend_x
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hinv_I ht hS1u_I)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (mem_coneIcc_iff.mp (hinv_I ht hS1u_I)).2.1)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hstrong_I.1 ht hS1u_I hwI hS1u_le_w)
    have hshift : Tendsto (fun t ↦ S (t - 1 + 1) u) atTop (nhds x) := by
      have hcomp : Tendsto (fun t ↦ S (t - 1) (S 1 u)) atTop (nhds x) :=
        hS1_tend.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
      exact hcomp.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        (hsem_I.2.1 (sub_nonneg.mpr ht) zero_le_one u huI).symm)
    simpa [sub_add_cancel] using hshift

/-- **Bistability Criterion for Case 3**: if both endpoints `x` and `y` are locally attracting on
`[x, y]_{K, D}` under the hypotheses of `orderInterval_trichotomy`, then neither Case 1 nor Case 2
holds, `S` admits at least one intermediate stationary point `z ∈ [x, y]_{K, D} \ {x, y}`, and the
basins of attraction of `x` and `y` in `[x, y]_{K, D}` are nonempty disjoint open subsets of the
subtype `↥(coneIcc K D x y)`. -/
theorem orderInterval_bistable {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E))
    (hK_proper : K ⊓ -K = ⊥) {V : Submodule ℝ E} {D : Set E}
    (hD_conv : Convex ℝ D) (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V)
    {x y : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K) (hne : x ≠ y)
    (hI_comp : IsCompact (coneIcc K D x y))
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ coneIcc K D x y))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    (hx_stat : IsStationaryPoint S x) (hy_stat : IsStationaryPoint S y)
    (hx_att : IsLocallyAttractingOn S (coneIcc K D x y) x)
    (hy_att : IsLocallyAttractingOn S (coneIcc K D x y) y) :
    ¬ OrderTippingCase1 K S D x y ∧ ¬ OrderTippingCase2 K S D x y ∧
      OrderTippingCase3Bistable K S D x y ∧
      IsOpen ((Subtype.val : ↥(coneIcc K D x y) → E) ⁻¹' attractionBasinOn S (coneIcc K D x y) x) ∧
      IsOpen
        ((Subtype.val : ↥(coneIcc K D x y) → E) ⁻¹' attractionBasinOn S (coneIcc K D x y) y) := by
  set I : Set E := coneIcc K D x y
  have hxI : x ∈ I := left_mem_coneIcc hxD hxy
  have hyI : y ∈ I := right_mem_coneIcc hyD hxy
  have hI_conv : Convex ℝ I := convex_coneIcc hD_conv x y
  have hd_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hne.symm
  have hnot1 : ¬ OrderTippingCase1 K S D x y := by
    intro h1
    rcases hx_att with ⟨Ux, hUx, hxU, hUx_tend⟩
    rcases Metric.isOpen_iff.mp hUx x hxU with ⟨δ, hδ, hball⟩
    let θ : ℝ := min (1 / 2) (δ / (2 * ‖y - x‖))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hθ_le : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let u : E := (1 - θ) • x + θ • y
    have huI : u ∈ I := hI_conv hxI hyI (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
    have hu_sub : u - x = θ • (y - x) := by dsimp [u]; module
    have hu_ne_x : u ≠ x := fun h ↦ by
      have : θ • (y - x) = 0 := by rw [← hu_sub, h, sub_self]
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hne.symm (sub_eq_zero.mp h0)
    have huU : u ∈ Ux := hball (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, hu_sub, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hle : θ * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
      have heq : (δ / (2 * ‖y - x‖)) * ‖y - x‖ = δ / 2 := by field_simp
      linarith))
    exact hne (tendsto_nhds_unique (hUx_tend u ⟨huU, huI⟩) (h1.1 u huI hu_ne_x))
  have hnot2 : ¬ OrderTippingCase2 K S D x y := by
    intro h2
    rcases hy_att with ⟨Uy, hUy, hyU, hUy_tend⟩
    rcases Metric.isOpen_iff.mp hUy y hyU with ⟨δ, hδ, hball⟩
    let θ : ℝ := min (1 / 2) (δ / (2 * ‖y - x‖))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hθ_le : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let u : E := θ • x + (1 - θ) • y
    have huI : u ∈ I := hI_conv hxI hyI hθ_pos.le (sub_nonneg.mpr hθ_le) (add_sub_cancel θ 1)
    have hu_sub : u - y = -(θ • (y - x)) := by dsimp [u]; module
    have hu_ne_y : u ≠ y := fun h ↦ by
      have : -(θ • (y - x)) = 0 := by rw [← hu_sub, h, sub_self]
      rcases smul_eq_zero.mp (neg_eq_zero.mp this) with h0 | h0
      · linarith
      · exact hne.symm (sub_eq_zero.mp h0)
    have huU : u ∈ Uy := hball (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, hu_sub, norm_neg, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hle : θ * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
      have heq : (δ / (2 * ‖y - x‖)) * ‖y - x‖ = δ / 2 := by field_simp
      linarith))
    exact hne.symm (tendsto_nhds_unique (hUy_tend u ⟨huU, huI⟩) (h2.1 u huI hu_ne_y))
  have hmid : HasIntermediateStationaryPoint K S D x y := by
    rcases orderInterval_trichotomy hK_closed hK_proper hD_conv hDV hxD hyD hxy hne hI_comp
      hsem hinv hjoint hstrong hx_stat hy_stat with h1 | h2 | h3
    · exact False.elim (hnot1 h1)
    · exact False.elim (hnot2 h2)
    · exact h3
  have hdisj : Disjoint (attractionBasinOn S I x) (attractionBasinOn S I y) :=
    Set.disjoint_left.mpr fun u hux huy ↦ hne (tendsto_nhds_unique hux.2 huy.2)
  have hsem_I : IsSemiflowOn S I := hsem.mono (coneIcc_subset K D x y)
  have hinv_I : IsForwardInvariant S I :=
    isForwardInvariant_coneIcc hinv hstrong.1 hxD hyD hx_stat hy_stat
  exact ⟨hnot1, hnot2, ⟨hmid, hx_att, hy_att, hdisj⟩,
    isOpen_subtype_attractionBasinOn hsem_I hinv_I hx_att,
    isOpen_subtype_attractionBasinOn hsem_I hinv_I hy_att⟩

end OrderIntervalTrichotomy

end Dynamics
