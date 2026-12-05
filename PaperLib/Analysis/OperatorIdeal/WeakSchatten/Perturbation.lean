module

public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.BlockSum

import Mathlib.Analysis.PSeries

/-!
# Weak Schatten Triangle, Hölder, Block-Sum, and Ky Fan Perturbation Theory

Sharp $p/(p+1)$-triangle inequalities, weak Schatten Hölder inequalities, inclusions from
Schatten classes $\mathcal{S}_p$ and lower exponents, orthogonal block-sum and pairwise-orthogonal
sum inequalities, Ky Fan perturbation stability, and non-vacuity / strict-separation witnesses on
$\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations
- **Sharp $p/(p+1)$-triangle inequalities**: `weakSchattenENorm_add_rpow_le`,
  `weakSchattenENorm_sum_rpow_le`, `MemWeakSchatten.add`, `MemWeakSchatten.sub`,
  `MemWeakSchatten.sum`, `limsupWeakSchattenENorm_add_rpow_le`,
  `liminfWeakSchattenENorm_add_rpow_le`, `MemWeakSchattenZero.add`, `MemWeakSchattenZero.sum`.
- **Weak Schatten Hölder inequalities**: `weakSchattenENorm_comp_le_mul`,
  `limsupWeakSchattenENorm_comp_le_mul`, `MemWeakSchatten.comp`, `MemWeakSchattenZero.comp_left`,
  `MemWeakSchattenZero.comp_right`.
- **Inclusions**: `weakSchattenENorm_le_schattenQuasiGauge`, `MemSchatten.memWeakSchatten`,
  `MemSchatten.memWeakSchattenZero`, `memWeakSchattenZero_of_rank_le`,
  `MemWeakSchatten.memWeakSchattenZero_of_lt`.
- **Orthogonal block sums and pairwise-orthogonal sums**: `singularValueCount_withLpProdMap`,
  `weakSchattenENorm_withLpProdMap_rpow_le`, `limsupWeakSchattenENorm_withLpProdMap_rpow_le`,
  `singularValueCount_sum_le_of_pairwise_orthogonal`,
  `weakSchattenENorm_sum_rpow_le_of_pairwise_orthogonal`,
  `limsupWeakSchattenENorm_sum_rpow_le_of_pairwise_orthogonal`.
- **Ky Fan perturbation and asymptotic approximation**: `abs_limsupWeakSchatten_rpow_sub_le`,
  `abs_liminfWeakSchatten_rpow_sub_le`, `limsupWeakSchattenENorm_add_of_memWeakSchattenZero`,
  `liminfWeakSchattenENorm_add_of_memWeakSchattenZero`, `tendsto_limsupWeakSchatten_of_approx`,
  `tendsto_liminfWeakSchatten_of_approx`, `exists_limit_of_approx_memWeakSchatten`.
- **Witnesses**: `exists_memWeakSchatten_nonzero_of_nontrivial`, `not_memWeakSchatten_id_lp`,
  `exists_memWeakSchatten_not_memWeakSchattenZero_lp`,
  `exists_memWeakSchattenZero_not_memSchatten_lp`.
-/

public section
noncomputable section
open Filter Set Topology
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

private theorem enat_toENNReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem map_limsup_const_mul {α : Type*} {f : Filter α} [f.NeBot] {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (u : α → ℝ≥0∞) : f.limsup (fun x ↦ a * u x) = a * f.limsup u :=
  (Monotone.map_limsup_of_continuousAt (f := (a * ·)) (fun _ _ h ↦ mul_le_mul_right h a) u
    (ENNReal.continuous_const_mul ha).continuousAt).symm

private theorem map_liminf_const_mul {α : Type*} {f : Filter α} [f.NeBot] {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (u : α → ℝ≥0∞) : f.liminf (fun x ↦ a * u x) = a * f.liminf u :=
  (Monotone.map_liminf_of_continuousAt (f := (a * ·)) (fun _ _ h ↦ mul_le_mul_right h a) u
    (ENNReal.continuous_const_mul ha).continuousAt).symm

/-! ### Sharp $p/(p+1)$-triangle inequalities -/
section Triangle
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem ennreal_limsup_add_le {α : Type*} {f : Filter α} (u v : α → ℝ≥0∞) :
    f.limsup (fun x ↦ u x + v x) ≤ f.limsup u + f.limsup v := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne (f.limsup u) ⊤ with hu | hu; · rw [hu, top_add] at hc; exact absurd hc not_top_lt
  rcases eq_or_ne (f.limsup v) ⊤ with hv | hv; · rw [hv, add_top] at hc; exact absurd hc not_top_lt
  obtain ⟨δ, hδ0, hδc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (tsub_pos_of_lt hc)
  have hδ2 : (δ : ℝ≥0∞) / 2 ≠ 0 := (ENNReal.div_pos hδ0.ne' (by norm_num)).ne'
  refine (limsup_le_of_le (by isBoundedDefault) <|
    (eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hδ2)).and
      (eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hδ2)) |>.mono fun _ h ↦
        add_le_add h.1.le h.2.le).trans ?_
  rw [add_add_add_comm, ENNReal.add_halves]
  exact (add_le_add_right hδc.le _).trans_eq (add_tsub_cancel_of_le hc.le)

private theorem ennreal_liminf_add_le {α : Type*} {f : Filter α} (u v : α → ℝ≥0∞) :
    f.liminf (fun x ↦ u x + v x) ≤ f.liminf u + f.limsup v := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne (f.liminf u) ⊤ with hu | hu; · rw [hu, top_add] at hc; exact absurd hc not_top_lt
  rcases eq_or_ne (f.limsup v) ⊤ with hv | hv; · rw [hv, add_top] at hc; exact absurd hc not_top_lt
  obtain ⟨δ, hδ0, hδc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (tsub_pos_of_lt hc)
  have hδ2 : (δ : ℝ≥0∞) / 2 ≠ 0 := (ENNReal.div_pos hδ0.ne' (by norm_num)).ne'
  refine (liminf_le_of_frequently_le' <|
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hu hδ2)).and_eventually
      (eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hδ2))).mono fun _ h ↦
        add_le_add h.1.le h.2.le).trans ?_
  rw [add_add_add_comm, ENNReal.add_halves]
  exact (add_le_add_right hδc.le _).trans_eq (add_tsub_cancel_of_le hc.le)

private theorem tendsto_mul_nhdsWithin_zero {θ : ℝ≥0} (hθ : 0 < θ) :
    Tendsto (fun t : ℝ≥0 ↦ θ * t) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_const_mul θ).tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ mul_pos hθ ht)

private theorem map_mul_nhdsWithin_zero {θ : ℝ≥0} (hθ : 0 < θ) :
    Filter.map (fun t : ℝ≥0 ↦ θ * t) (𝓝[>] 0) = 𝓝[>] 0 := by
  refine le_antisymm (tendsto_mul_nhdsWithin_zero hθ) ?_
  have hcomp_id : ((fun t : ℝ≥0 ↦ θ * t) ∘ (fun t : ℝ≥0 ↦ θ⁻¹ * t)) = id := by
    ext t; simp [mul_inv_cancel_left₀ hθ.ne']
  calc (𝓝[>] (0 : ℝ≥0)) = Filter.map id (𝓝[>] 0) := Filter.map_id.symm
    _ = Filter.map (fun t : ℝ≥0 ↦ θ * t) (Filter.map (fun t : ℝ≥0 ↦ θ⁻¹ * t) (𝓝[>] 0)) := by
        rw [Filter.map_map, hcomp_id]
    _ ≤ Filter.map (fun t : ℝ≥0 ↦ θ * t) (𝓝[>] 0) :=
        Filter.map_mono (tendsto_mul_nhdsWithin_zero (inv_pos.mpr hθ))

private theorem rpow_neg_coe_ne_top {p : ℝ} (hp : 0 < p) {θ : ℝ≥0} (hθ : 0 < θ) :
    (θ : ℝ≥0∞) ^ (-p) ≠ ⊤ := by
  rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
  exact ENNReal.rpow_ne_top_of_nonneg hp.le
    (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hθ.ne'))

private theorem scale_singularValueCount_eq {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * (T.singularValueCount (θ * t : ℝ) : ℝ≥0∞)) =
      (fun u : ℝ≥0 ↦ (θ : ℝ≥0∞) ^ (-p) *
        ((u : ℝ≥0∞) ^ p * (T.singularValueCount (u : ℝ) : ℝ≥0∞))) ∘ (fun t : ℝ≥0 ↦ θ * t) := by
  ext t; simp only [Function.comp_apply, NNReal.coe_mul, ENNReal.coe_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add _ _
    (ENNReal.coe_ne_zero.mpr hθ.ne') ENNReal.coe_ne_top, neg_add_cancel, ENNReal.rpow_zero, one_mul]

private theorem limsup_mul_singularValueCount_scale {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    Filter.limsup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * (T.singularValueCount (θ * t : ℝ) : ℝ≥0∞))
      (𝓝[>] 0) = (θ : ℝ≥0∞) ^ (-p) * T.limsupWeakSchattenENorm p ^ p := by
  rw [scale_singularValueCount_eq hp T hθ,
    T.limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp,
    ← map_limsup_const_mul (rpow_neg_coe_ne_top hp hθ)]
  change Filter.limsup (fun u : ℝ≥0 ↦ (θ : ℝ≥0∞) ^ (-p) *
    ((u : ℝ≥0∞) ^ p * (T.singularValueCount (u : ℝ) : ℝ≥0∞)))
      (Filter.map (fun t : ℝ≥0 ↦ θ * t) (𝓝[>] 0)) = _
  rw [map_mul_nhdsWithin_zero hθ]

private theorem liminf_mul_singularValueCount_scale {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    Filter.liminf (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * (T.singularValueCount (θ * t : ℝ) : ℝ≥0∞))
      (𝓝[>] 0) = (θ : ℝ≥0∞) ^ (-p) * T.liminfWeakSchattenENorm p ^ p := by
  rw [scale_singularValueCount_eq hp T hθ,
    T.liminfWeakSchattenENorm_rpow_eq_liminf_singularValueCount hp,
    ← map_liminf_const_mul (rpow_neg_coe_ne_top hp hθ)]
  change Filter.liminf (fun u : ℝ≥0 ↦ (θ : ℝ≥0∞) ^ (-p) *
    ((u : ℝ≥0∞) ^ p * (T.singularValueCount (u : ℝ) : ℝ≥0∞)))
      (Filter.map (fun t : ℝ≥0 ↦ θ * t) (𝓝[>] 0)) = _
  rw [map_mul_nhdsWithin_zero hθ]

private theorem asymptotic_add_opt_zero {p : ℝ} (hp : 0 < p) {A C : ℝ≥0∞}
    (hθ : ∀ θ : ℝ≥0, 0 < θ → θ < 1 → C ^ p ≤ (θ : ℝ≥0∞) ^ (-p) * A ^ p) :
    C ^ (p / (p + 1)) ≤ A ^ (p / (p + 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  refine le_of_forall_gt_imp_ge_of_dense fun L hL ↦ ?_
  rcases eq_or_ne L ⊤ with rfl | hLtop; · exact le_top
  have hLpos : 0 < L := lt_of_le_of_lt zero_le hL
  have hLp1_ne0 : L ^ (p + 1) ≠ 0 := (ENNReal.rpow_pos hLpos hLtop).ne'
  have hLp1_top : L ^ (p + 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp1.le hLtop
  have hA_lt_L : A ^ p < L ^ (p + 1) := by
    have := ENNReal.rpow_lt_rpow hL hp1
    rwa [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp1.ne'] at this
  have hratio : A ^ p / L ^ (p + 1) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl hLp1_ne0) (Or.inl hLp1_top), one_mul]; exact hA_lt_L
  have hroot_lt : (A ^ p / L ^ (p + 1)) ^ (1 / p) < 1 := by
    simpa [ENNReal.one_rpow] using ENNReal.rpow_lt_rpow hratio (one_div_pos.mpr hp)
  obtain ⟨u, hu0, hu1⟩ := exists_between (max_lt zero_lt_one hroot_lt)
  obtain ⟨θ, hθ_gt, hθ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hu1
  have hθ0 : (0 : ℝ≥0) < θ := ENNReal.coe_pos.mp ((zero_le.trans_lt hu0).trans hθ_gt)
  have hθ1 : θ < 1 := ENNReal.coe_lt_coe.mp (by simpa using hθ_lt)
  have hθp : A ^ p / L ^ (p + 1) < (θ : ℝ≥0∞) ^ p := by
    have hlt : (A ^ p / L ^ (p + 1)) ^ (1 / p) < (θ : ℝ≥0∞) :=
      (lt_of_le_of_lt (le_max_right _ _) hu0).trans hθ_gt
    simpa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne'] using ENNReal.rpow_lt_rpow hlt hp
  have hCp : C ^ p ≤ L ^ (p + 1) := (hθ θ hθ0 hθ1).trans <| by
    rw [ENNReal.rpow_neg, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hθ0) ENNReal.coe_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top)]
    exact ((ENNReal.div_lt_iff (Or.inl hLp1_ne0) (Or.inl hLp1_top)).mp hθp).le.trans_eq
      (mul_comm _ _)
  have h := ENNReal.rpow_le_rpow hCp (one_div_nonneg.mpr hp1.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div, mul_one_div_cancel hp1.ne',
    ENNReal.rpow_one] at h

private theorem asymptotic_add_opt {p : ℝ} (hp : 0 < p) {A B C : ℝ≥0∞}
    (hθ : ∀ θ : ℝ≥0, 0 < θ → θ < 1 →
      C ^ p ≤ (θ : ℝ≥0∞) ^ (-p) * A ^ p + ((1 - θ : ℝ≥0) : ℝ≥0∞) ^ (-p) * B ^ p) :
    C ^ (p / (p + 1)) ≤ A ^ (p / (p + 1)) + B ^ (p / (p + 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  have hr : 0 < p / (p + 1) := div_pos hp hp1
  rcases eq_or_ne A ⊤ with rfl | hAtop; · rw [ENNReal.top_rpow_of_pos hr, top_add]; exact le_top
  rcases eq_or_ne B ⊤ with rfl | hBtop; · rw [ENNReal.top_rpow_of_pos hr, add_top]; exact le_top
  rcases eq_or_ne B 0 with rfl | hB0
  · rw [ENNReal.zero_rpow_of_pos hr, add_zero]
    exact asymptotic_add_opt_zero hp fun θ h0 h1 ↦ by
      simpa [ENNReal.zero_rpow_of_pos hp] using hθ θ h0 h1
  rcases eq_or_ne A 0 with rfl | hA0
  · rw [ENNReal.zero_rpow_of_pos hr, zero_add]
    exact asymptotic_add_opt_zero hp fun η h0 h1 ↦ by
      have h := hθ (1 - η) (tsub_pos_of_lt h1) (tsub_lt_self zero_lt_one h0)
      rwa [tsub_tsub_cancel_of_le h1.le, ENNReal.zero_rpow_of_pos hp, mul_zero, zero_add] at h
  set a : ℝ≥0 := (A ^ (p / (p + 1))).toNNReal
  set b : ℝ≥0 := (B ^ (p / (p + 1))).toNNReal
  have ha_coe : (a : ℝ≥0∞) = A ^ (p / (p + 1)) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hr.le hAtop)
  have hb_coe : (b : ℝ≥0∞) = B ^ (p / (p + 1)) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hr.le hBtop)
  have ha0 : (0 : ℝ≥0) < a := ENNReal.coe_pos.mp <| by
    rw [ha_coe]; exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop
  have hb0 : (0 : ℝ≥0) < b := ENNReal.coe_pos.mp <| by
    rw [hb_coe]; exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop
  have hab0 : (0 : ℝ≥0) < a + b := add_pos ha0 hb0
  have hθ1 : a / (a + b) < 1 := (div_lt_one hab0).mpr (lt_add_of_pos_right a hb0)
  have h1θ : 1 - a / (a + b) = b / (a + b) := NNReal.coe_injective <| by
    rw [NNReal.coe_sub hθ1.le, NNReal.coe_one, NNReal.coe_div, NNReal.coe_div, NNReal.coe_add]
    have hne : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have hC := hθ (a / (a + b)) (div_pos ha0 hab0) hθ1
  rw [h1θ] at hC
  have hterm (x : ℝ≥0) (hx : 0 < x) :
      (((x / (a + b) : ℝ≥0) : ℝ≥0∞)) ^ (-p) * (x : ℝ≥0∞) ^ (p + 1) =
        (x : ℝ≥0∞) * ((a + b : ℝ≥0) : ℝ≥0∞) ^ p := by
    have hxp0 : (x : ℝ≥0∞) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hx) ENNReal.coe_ne_top).ne'
    have hxp_top : (x : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top
    have habp0 : ((a + b : ℝ≥0) : ℝ≥0∞) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hab0) ENNReal.coe_ne_top).ne'
    rw [ENNReal.coe_div hab0.ne', ENNReal.rpow_neg, ENNReal.div_rpow_of_nonneg _ _ hp.le,
      ENNReal.inv_div (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top))
        (Or.inl habp0),
      ENNReal.rpow_add _ _ (ENNReal.coe_ne_zero.mpr hx.ne') ENNReal.coe_ne_top, ENNReal.rpow_one]
    calc ((a + b : ℝ≥0) : ℝ≥0∞) ^ p / (x : ℝ≥0∞) ^ p * ((x : ℝ≥0∞) ^ p * (x : ℝ≥0∞))
        = ((a + b : ℝ≥0) : ℝ≥0∞) ^ p / (x : ℝ≥0∞) ^ p * (x : ℝ≥0∞) ^ p * (x : ℝ≥0∞) := by ring
      _ = (x : ℝ≥0∞) * ((a + b : ℝ≥0) : ℝ≥0∞) ^ p := by
          rw [ENNReal.div_mul_cancel hxp0 hxp_top, mul_comm]
  have hA_pow : A ^ p = (a : ℝ≥0∞) ^ (p + 1) := by
    rw [ha_coe, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp1.ne']
  have hB_pow : B ^ p = (b : ℝ≥0∞) ^ (p + 1) := by
    rw [hb_coe, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp1.ne']
  have hab_pow : ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * ((a + b : ℝ≥0) : ℝ≥0∞) ^ p =
      ((a + b : ℝ≥0) : ℝ≥0∞) ^ (p + 1) := by
    rw [← ENNReal.coe_add, ENNReal.rpow_add _ _ (ENNReal.coe_ne_zero.mpr hab0.ne')
      ENNReal.coe_ne_top, ENNReal.rpow_one, mul_comm]
  rw [hA_pow, hB_pow, hterm a ha0, hterm b hb0, ← add_mul, hab_pow] at hC
  have h := ENNReal.rpow_le_rpow hC (one_div_nonneg.mpr hp1.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div, mul_one_div_cancel hp1.ne',
    ENNReal.rpow_one, ENNReal.coe_add, ha_coe, hb_coe] at h

private theorem rpow_mul_singularValueCount_add_le {p : ℝ} (S T : E →L[𝕜] F) {θ : ℝ≥0}
    (hθ1 : θ < 1) (t : ℝ≥0) :
    (t : ℝ≥0∞) ^ p * ((S + T).singularValueCount (t : ℝ) : ℝ≥0∞) ≤
      (t : ℝ≥0∞) ^ p * (S.singularValueCount (θ * t : ℝ) : ℝ≥0∞) +
        (t : ℝ≥0∞) ^ p * (T.singularValueCount (((1 - θ : ℝ≥0) : ℝ) * (t : ℝ)) : ℝ≥0∞) := by
  rw [← mul_add]
  have hsplit : (t : ℝ) = (θ : ℝ) * (t : ℝ) + ((1 - θ : ℝ≥0) : ℝ) * (t : ℝ) := by
    rw [NNReal.coe_sub hθ1.le, NNReal.coe_one]; ring
  have hcnt := singularValueCount_add_le S T ((θ : ℝ) * (t : ℝ)) (((1 - θ : ℝ≥0) : ℝ) * (t : ℝ))
  rw [← hsplit] at hcnt; gcongr; exact_mod_cast hcnt

/-- **Sharp binary $p/(p+1)$-triangle inequality (`ℝ≥0∞` form):**
`‖S + T‖_{p,∞}^{p/(p+1)} ≤ ‖S‖_{p,∞}^{p/(p+1)} + ‖T‖_{p,∞}^{p/(p+1)}`. -/
theorem weakSchattenENorm_add_rpow_le {p : ℝ} (hp : 0 < p) (S T : E →L[𝕜] F) :
    (S + T).weakSchattenENorm p ^ (p / (p + 1)) ≤
      S.weakSchattenENorm p ^ (p / (p + 1)) + T.weakSchattenENorm p ^ (p / (p + 1)) := by
  refine asymptotic_add_opt hp fun θ hθ0 hθ1 ↦ weakSchattenENorm_rpow_le_of_forall hp fun t _ ↦ ?_
  have hS := congrFun (scale_singularValueCount_eq hp S hθ0) t
  have hT := congrFun (scale_singularValueCount_eq hp T (tsub_pos_of_lt hθ1)) t
  refine (rpow_mul_singularValueCount_add_le S T hθ1 t).trans ?_
  rw [hS, hT]; exact add_le_add
    (mul_le_mul_right (S.rpow_mul_singularValueCount_le_weakSchattenENorm_rpow hp (θ * t)) _)
    (mul_le_mul_right (T.rpow_mul_singularValueCount_le_weakSchattenENorm_rpow hp ((1 - θ) * t)) _)

/-- **Sharp finite-sum $p/(p+1)$-triangle inequality (`ℝ≥0∞` form):**
`‖∑ j ∈ s, X j‖_{p,∞}^{p/(p+1)} ≤ ∑ j ∈ s, ‖X j‖_{p,∞}^{p/(p+1)}`. -/
theorem weakSchattenENorm_sum_rpow_le {ι : Type*} {p : ℝ} (hp : 0 < p) (s : Finset ι)
    (X : ι → E →L[𝕜] F) : (∑ j ∈ s, X j).weakSchattenENorm p ^ (p / (p + 1)) ≤
      ∑ j ∈ s, (X j).weakSchattenENorm p ^ (p / (p + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, weakSchattenENorm_zero hp,
      ENNReal.zero_rpow_of_pos (div_pos hp (by linarith))]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (weakSchattenENorm_add_rpow_le hp (X a) (∑ j ∈ s, X j)).trans (add_le_add_right ih _)

theorem MemWeakSchatten.add {p : ℝ} {S T : E →L[𝕜] F} (hS : S.MemWeakSchatten p)
    (hT : T.MemWeakSchatten p) : (S + T).MemWeakSchatten p := by
  have hr : 0 < p / (p + 1) := div_pos hS.pos (by linarith [hS.pos])
  rw [memWeakSchatten_iff_weakSchattenENorm_ne_top]; intro htop
  have hle := weakSchattenENorm_add_rpow_le hS.pos S T
  rw [htop, ENNReal.top_rpow_of_pos hr, top_le_iff] at hle
  exact (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hr.le hS.weakSchattenENorm_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hr.le hT.weakSchattenENorm_ne_top⟩) hle

theorem MemWeakSchatten.sub {p : ℝ} {S T : E →L[𝕜] F} (hS : S.MemWeakSchatten p)
    (hT : T.MemWeakSchatten p) : (S - T).MemWeakSchatten p := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem MemWeakSchatten.sum {ι : Type*} {p : ℝ} (hp : 0 < p) {s : Finset ι} {X : ι → E →L[𝕜] F}
    (hX : ∀ j ∈ s, (X j).MemWeakSchatten p) : (∑ j ∈ s, X j).MemWeakSchatten p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memWeakSchatten_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

/-- **Sharp upper-asymptotic $p/(p+1)$-triangle inequality (`ℝ≥0∞` form):**
`Λ_p(S + T)^{p/(p+1)} ≤ Λ_p(S)^{p/(p+1)} + Λ_p(T)^{p/(p+1)}`. -/
theorem limsupWeakSchattenENorm_add_rpow_le {p : ℝ} (hp : 0 < p) (S T : E →L[𝕜] F) :
    (S + T).limsupWeakSchattenENorm p ^ (p / (p + 1)) ≤
      S.limsupWeakSchattenENorm p ^ (p / (p + 1)) +
        T.limsupWeakSchattenENorm p ^ (p / (p + 1)) := by
  refine asymptotic_add_opt hp fun θ hθ0 hθ1 ↦ ?_
  rw [(S + T).limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp,
    ← limsup_mul_singularValueCount_scale hp S hθ0,
    ← limsup_mul_singularValueCount_scale hp T (tsub_pos_of_lt hθ1)]
  exact (limsup_le_limsup (Eventually.of_forall (rpow_mul_singularValueCount_add_le S T hθ1))).trans
    (ennreal_limsup_add_le _ _)

/-- **Sharp lower-asymptotic $p/(p+1)$-triangle inequality (`ℝ≥0∞` form):**
`λ_p(S + T)^{p/(p+1)} ≤ λ_p(S)^{p/(p+1)} + Λ_p(T)^{p/(p+1)}`. -/
theorem liminfWeakSchattenENorm_add_rpow_le {p : ℝ} (hp : 0 < p) (S T : E →L[𝕜] F) :
    (S + T).liminfWeakSchattenENorm p ^ (p / (p + 1)) ≤
      S.liminfWeakSchattenENorm p ^ (p / (p + 1)) +
        T.limsupWeakSchattenENorm p ^ (p / (p + 1)) := by
  refine asymptotic_add_opt hp fun θ hθ0 hθ1 ↦ ?_
  rw [(S + T).liminfWeakSchattenENorm_rpow_eq_liminf_singularValueCount hp,
    ← liminf_mul_singularValueCount_scale hp S hθ0,
    ← limsup_mul_singularValueCount_scale hp T (tsub_pos_of_lt hθ1)]
  exact (liminf_le_liminf (Eventually.of_forall (rpow_mul_singularValueCount_add_le S T hθ1))).trans
    (ennreal_liminf_add_le _ _)

theorem MemWeakSchattenZero.add {p : ℝ} {S T : E →L[𝕜] F} (hS : S.MemWeakSchattenZero p)
    (hT : T.MemWeakSchattenZero p) : (S + T).MemWeakSchattenZero p := by
  have hr : 0 < p / (p + 1) := div_pos hS.pos (by linarith [hS.pos])
  have hle := limsupWeakSchattenENorm_add_rpow_le hS.pos S T
  rw [hS.limsupWeakSchattenENorm_eq_zero, hT.limsupWeakSchattenENorm_eq_zero,
    ENNReal.zero_rpow_of_pos hr, add_zero] at hle
  exact memWeakSchattenZero_iff.mpr ⟨hS.pos,
    (ENNReal.rpow_eq_zero_iff.mp (le_antisymm hle zero_le)).resolve_right
      (fun h ↦ absurd h.2 (not_lt.mpr hr.le)) |>.1⟩

theorem MemWeakSchattenZero.sum {ι : Type*} {p : ℝ} (hp : 0 < p) {s : Finset ι}
    {X : ι → E →L[𝕜] F} (hX : ∀ j ∈ s, (X j).MemWeakSchattenZero p) :
    (∑ j ∈ s, X j).MemWeakSchattenZero p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memWeakSchattenZero_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))
end Triangle

/-! ### Weak Schatten Hölder inequality -/
section Holder
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

private theorem mul_singularValue_comp_le {p p₁ p₂ : ℝ} (hp : 0 < p)
    (hinv : 1 / p = 1 / p₁ + 1 / p₂)
    (S : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * ((S ∘L T).singularValue n : ℝ≥0∞) ≤
      (2 : ℝ≥0∞) ^ (1 / p) *
        ((((n / 2 + 1 : ℕ) : ℝ≥0∞) ^ (1 / p₁) * (S.singularValue (n / 2) : ℝ≥0∞)) *
          (((n / 2 + 1 : ℕ) : ℝ≥0∞) ^ (1 / p₂) * (T.singularValue (n / 2) : ℝ≥0∞))) := by
  have hsv : ((S ∘L T).singularValue n : ℝ≥0∞) ≤
      (S.singularValue (n / 2) : ℝ≥0∞) * (T.singularValue (n / 2) : ℝ≥0∞) := by
    exact_mod_cast ((S ∘L T).antitone_singularValue (by omega : n / 2 + n / 2 ≤ n)).trans
      (singularValue_comp_add_le_mul S T (n / 2) (n / 2))
  have hn1 : ((n + 1 : ℕ) : ℝ≥0∞) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * (n / 2 + 1))
  calc ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * ((S ∘L T).singularValue n : ℝ≥0∞)
      ≤ (2 * ((n / 2 + 1 : ℕ) : ℝ≥0∞)) ^ (1 / p) *
          ((S.singularValue (n / 2) : ℝ≥0∞) * (T.singularValue (n / 2) : ℝ≥0∞)) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), hinv,
        ENNReal.rpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
          (ENNReal.natCast_ne_top _)]; ring

/-- **Weak Schatten Hölder inequality (`ℝ≥0∞` form):** for `1/p = 1/p₁ + 1/p₂`,
`‖S ∘L T‖_{p,∞} ≤ 2^{1/p} ‖S‖_{p₁,∞} ‖T‖_{p₂,∞}`. -/
theorem weakSchattenENorm_comp_le_mul {p p₁ p₂ : ℝ} (hp : 0 < p) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hinv : 1 / p = 1 / p₁ + 1 / p₂) (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S ∘L T).weakSchattenENorm p ≤
      (2 : ℝ≥0∞) ^ (1 / p) * S.weakSchattenENorm p₁ * T.weakSchattenENorm p₂ :=
  (weakSchattenENorm_le_iff hp).mpr fun n ↦ (mul_singularValue_comp_le hp hinv S T n).trans <| by
    rw [← mul_assoc]
    exact mul_le_mul' (mul_le_mul_right (S.mul_singularValue_le_weakSchattenENorm hp₁ _) _)
      (T.mul_singularValue_le_weakSchattenENorm hp₂ _)

/-- **Asymptotic weak Schatten Hölder inequality (`ℝ≥0∞` form):** for `S ∈ 𝒮_{p₁,∞}`,
`T ∈ 𝒮_{p₂,∞}`, and `1/p = 1/p₁ + 1/p₂`, `Λ_p(S ∘L T) ≤ 2^{1/p} Λ_{p₁}(S) Λ_{p₂}(T)`. -/
theorem limsupWeakSchattenENorm_comp_le_mul {p p₁ p₂ : ℝ} (hp : 0 < p)
    (hinv : 1 / p = 1 / p₁ + 1 / p₂) {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S.MemWeakSchatten p₁) (hT : T.MemWeakSchatten p₂) :
    (S ∘L T).limsupWeakSchattenENorm p ≤
      (2 : ℝ≥0∞) ^ (1 / p) * S.limsupWeakSchattenENorm p₁ * T.limsupWeakSchattenENorm p₂ := by
  have hp₁ : 0 < p₁ := hS.pos; have hp₂ : 0 < p₂ := hT.pos
  have h2ne : (2 : ℝ≥0∞) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) (by norm_num)
  have hS_ne : S.limsupWeakSchattenENorm p₁ ≠ ⊤ := hS.limsupWeakSchattenENorm_ne_top
  have hT_ne : T.limsupWeakSchattenENorm p₂ ≠ ⊤ := hT.limsupWeakSchattenENorm_ne_top
  rw [limsupWeakSchattenENorm_of_pos hp₁] at hS_ne; rw [limsupWeakSchattenENorm_of_pos hp₂] at hT_ne
  rw [limsupWeakSchattenENorm_of_pos hp, limsupWeakSchattenENorm_of_pos hp₁,
    limsupWeakSchattenENorm_of_pos hp₂]
  set u : ℕ → ℝ≥0∞ := fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞) ^ (1 / p₁) * (S.singularValue k : ℝ≥0∞)
  set v : ℕ → ℝ≥0∞ := fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞) ^ (1 / p₂) * (T.singularValue k : ℝ≥0∞)
  have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hmul_limsup : Filter.limsup (fun k ↦ u k * v k) atTop ≤
      Filter.limsup u atTop * Filter.limsup v atTop := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    set u₀ : ℝ≥0 := (Filter.limsup u atTop).toNNReal
    set v₀ : ℝ≥0 := (Filter.limsup v atTop).toNNReal
    have hu₀ : (u₀ : ℝ≥0∞) = Filter.limsup u atTop := ENNReal.coe_toNNReal hS_ne
    have hv₀ : (v₀ : ℝ≥0∞) = Filter.limsup v atTop := ENNReal.coe_toNNReal hT_ne
    have hcont : Tendsto (fun δ : ℝ≥0 ↦ ((u₀ + δ : ℝ≥0) : ℝ≥0∞) * ((v₀ + δ : ℝ≥0) : ℝ≥0∞))
        (𝓝[>] 0) (𝓝 (Filter.limsup u atTop * Filter.limsup v atTop)) := by
      rw [← hu₀, ← hv₀, ← ENNReal.coe_mul]
      have hc0 : Continuous (fun δ : ℝ≥0 ↦ (((u₀ + δ) * (v₀ + δ) : ℝ≥0) : ℝ≥0∞)) :=
        ENNReal.continuous_coe.comp
          ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id))
      have hlim : Tendsto (fun δ : ℝ≥0 ↦ (((u₀ + δ) * (v₀ + δ) : ℝ≥0) : ℝ≥0∞))
          (𝓝[>] 0) (𝓝 ((u₀ * v₀ : ℝ≥0) : ℝ≥0∞)) := by
        simpa using (hc0.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
      exact hlim.congr fun δ ↦ ENNReal.coe_mul (u₀ + δ) (v₀ + δ)
    obtain ⟨δ, hδ0, hδc⟩ := ((eventually_nhdsWithin_of_forall fun _ h ↦ h).and
      (hcont.eventually (eventually_lt_nhds hc))).exists
    have ha_gt : Filter.limsup u atTop < ((u₀ + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [← hu₀, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right u₀ hδ0
    have hb_gt : Filter.limsup v atTop < ((v₀ + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [← hv₀, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right v₀ hδ0
    exact (limsup_le_of_le (by isBoundedDefault) <|
      (eventually_lt_of_limsup_lt ha_gt).and (eventually_lt_of_limsup_lt hb_gt) |>.mono fun _ h ↦
        mul_le_mul' h.1.le h.2.le).trans hδc.le
  calc _ ≤ Filter.limsup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ (1 / p) * (u (n / 2) * v (n / 2))) atTop :=
          limsup_le_limsup (Eventually.of_forall (mul_singularValue_comp_le hp hinv S T))
    _ = (2 : ℝ≥0∞) ^ (1 / p) * Filter.limsup (fun n : ℕ ↦ u (n / 2) * v (n / 2)) atTop :=
          map_limsup_const_mul h2ne _
    _ ≤ (2 : ℝ≥0∞) ^ (1 / p) * Filter.limsup (fun k : ℕ ↦ u k * v k) atTop := by
          gcongr; exact sInf_le_sInf fun _ ha ↦ hdiv.eventually ha
    _ ≤ (2 : ℝ≥0∞) ^ (1 / p) * (Filter.limsup u atTop * Filter.limsup v atTop) := by gcongr
    _ = _ := by ring

theorem MemWeakSchatten.comp {p p₁ p₂ : ℝ} (hp : 0 < p) (hinv : 1 / p = 1 / p₁ + 1 / p₂)
    {S : F →L[𝕜] G} {T : E →L[𝕜] F} (hS : S.MemWeakSchatten p₁) (hT : T.MemWeakSchatten p₂) :
    (S ∘L T).MemWeakSchatten p :=
  (memWeakSchatten_iff_weakSchattenENorm_ne_top p _).mpr <|
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) (by norm_num))
      hS.weakSchattenENorm_ne_top) hT.weakSchattenENorm_ne_top)
      (weakSchattenENorm_comp_le_mul hp hS.pos hT.pos hinv S T)

theorem MemWeakSchattenZero.comp_left {p p₁ p₂ : ℝ} (hp : 0 < p) (hinv : 1 / p = 1 / p₁ + 1 / p₂)
    {S : F →L[𝕜] G} {T : E →L[𝕜] F} (hS : S.MemWeakSchattenZero p₁) (hT : T.MemWeakSchatten p₂) :
    (S ∘L T).MemWeakSchattenZero p :=
  memWeakSchattenZero_iff.mpr ⟨hp, le_antisymm
    ((limsupWeakSchattenENorm_comp_le_mul hp hinv hS.memWeakSchatten hT).trans_eq
      (by rw [hS.limsupWeakSchattenENorm_eq_zero, mul_zero, zero_mul])) zero_le⟩

theorem MemWeakSchattenZero.comp_right {p p₁ p₂ : ℝ} (hp : 0 < p) (hinv : 1 / p = 1 / p₁ + 1 / p₂)
    {S : F →L[𝕜] G} {T : E →L[𝕜] F} (hS : S.MemWeakSchatten p₁) (hT : T.MemWeakSchattenZero p₂) :
    (S ∘L T).MemWeakSchattenZero p :=
  memWeakSchattenZero_iff.mpr ⟨hp, le_antisymm
    ((limsupWeakSchattenENorm_comp_le_mul hp hinv hS hT.memWeakSchatten).trans_eq
      (by rw [hT.limsupWeakSchattenENorm_eq_zero, mul_zero])) zero_le⟩
end Holder

/-! ### Inclusions between Schatten, weak Schatten, and separable weak Schatten classes -/
section Inclusions
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem weakSchattenENorm_le_schattenQuasiGauge {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.weakSchattenENorm p ≤ T.schattenQuasiGauge p :=
  (weakSchattenENorm_le_iff hp).mpr fun n ↦ by
    rw [schattenQuasiGauge_of_pos hp]
    have h : ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) ^ p ≤
        ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p := calc
      ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) ^ p
          = ∑ _k ∈ Finset.range (n + 1), (T.singularValue n : ℝ≥0∞) ^ p := by simp
      _ ≤ ∑ k ∈ Finset.range (n + 1), (T.singularValue k : ℝ≥0∞) ^ p :=
          Finset.sum_le_sum fun k hk ↦ ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr
            (T.antitone_singularValue (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))) hp.le
      _ ≤ ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p := sum_le_tsum _
    have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h'

theorem MemSchatten.memWeakSchatten {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) :
    T.MemWeakSchatten p :=
  (memWeakSchatten_iff_weakSchattenENorm_lt_top p T).mpr <|
    (T.weakSchattenENorm_le_schattenQuasiGauge hT.pos).trans_lt
      ((memSchatten_iff_schattenQuasiGauge_lt_top p T).mp hT)

theorem MemSchatten.memWeakSchattenZero {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) :
    T.MemWeakSchattenZero p := by
  have hp : 0 < p := hT.pos
  rw [memWeakSchattenZero_iff_tendsto_zero hp]
  have hcomp : Tendsto (fun n : ℕ ↦ 2 * ∑' k : ℕ, (T.singularValue (k + n / 2) : ℝ) ^ p)
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    simpa using ((tendsto_sum_nat_add fun n : ℕ ↦ (T.singularValue n : ℝ) ^ p).comp
      hdiv).const_mul 2
  have hpow_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (T.singularValue n : ℝ) ^ p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (T.singularValue n).coe_nonneg _)) (fun n ↦ ?_) hcomp
    set m : ℕ := n / 2
    have hcount : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n - m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * (n - m + 1))
    have hsum_le : ((n - m + 1 : ℕ) : ℝ) * (T.singularValue n : ℝ) ^ p ≤
        ∑' k : ℕ, (T.singularValue (k + m) : ℝ) ^ p := calc
      ((n - m + 1 : ℕ) : ℝ) * (T.singularValue n : ℝ) ^ p
          = ∑ _k ∈ Finset.range (n - m + 1), (T.singularValue n : ℝ) ^ p := by simp
      _ ≤ ∑ k ∈ Finset.range (n - m + 1), (T.singularValue (k + m) : ℝ) ^ p :=
          Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (T.singularValue n).coe_nonneg
            (NNReal.coe_le_coe.mpr (T.antitone_singularValue (by
              have := Finset.mem_range.mp hk; omega))) hp.le
      _ ≤ ∑' k : ℕ, (T.singularValue (k + m) : ℝ) ^ p :=
          (hT.summable.comp_injective (add_left_injective m)).sum_le_tsum _
            (fun _ _ ↦ Real.rpow_nonneg (T.singularValue _).coe_nonneg _)
    calc ((n + 1 : ℕ) : ℝ) * (T.singularValue n : ℝ) ^ p
        ≤ 2 * (((n - m + 1 : ℕ) : ℝ) * (T.singularValue n : ℝ) ^ p) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcount
            (Real.rpow_nonneg (T.singularValue n).coe_nonneg _)
      _ ≤ 2 * ∑' k : ℕ, (T.singularValue (k + m) : ℝ) ^ p := by gcongr
  have hroot := hpow_zero.rpow_const (p := 1 / p) (Or.inr (one_div_nonneg.mpr hp.le))
  rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at hroot
  exact hroot.congr fun n ↦ by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (T.singularValue n).coe_nonneg _),
      ← Real.rpow_mul (T.singularValue n).coe_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]

theorem memWeakSchattenZero_of_rank_le {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F} {r : ℕ}
    (hT : T.rank ≤ r) : T.MemWeakSchattenZero p :=
  (memSchatten_of_rank_le hp hT).memWeakSchattenZero

theorem MemWeakSchatten.memWeakSchattenZero_of_lt {p q : ℝ} (hpq : p < q) {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : T.MemWeakSchattenZero q := by
  have hp : 0 < p := hT.pos; have hq : 0 < q := hp.trans hpq
  rw [memWeakSchattenZero_iff_tendsto_zero hq]
  have hexp : 1 / q - 1 / p < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt hp hpq)
  have hpow_real : Tendsto (fun x : ℝ ↦ x ^ (1 / q - 1 / p)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hexp)
  have hpow0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / q - 1 / p)) atTop (𝓝 0) :=
    hpow_real.comp <| (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (T.singularValue n).coe_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hpow0.const_mul (T.weakSchattenNorm p))
  have hbd : ((n + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue n : ℝ) ≤ T.weakSchattenNorm p := by
    have h := ENNReal.toReal_mono hT.weakSchattenENorm_ne_top
      (T.mul_singularValue_le_weakSchattenENorm hp n)
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
      ENNReal.coe_toReal, ← weakSchattenNorm_def] at h
  calc ((n + 1 : ℕ) : ℝ) ^ (1 / q) * (T.singularValue n : ℝ)
      = ((n + 1 : ℕ) : ℝ) ^ (1 / q - 1 / p) *
          (((n + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue n : ℝ)) := by
            rw [← mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (Nat.succ_pos n)), sub_add_cancel]
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / q - 1 / p) * T.weakSchattenNorm p := by gcongr
    _ = T.weakSchattenNorm p * ((n + 1 : ℕ) : ℝ) ^ (1 / q - 1 / p) := mul_comm _ _
end Inclusions

/-! ### Orthogonal block sums and direct sums -/
section BlockSum
section ProdMap
variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [SeminormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

/-- The singular-value counting function of an orthogonal block sum is additive. -/
theorem singularValueCount_withLpProdMap [CompleteSpace E₁] [CompleteSpace E₂]
    (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) {t : ℝ} (ht : 0 ≤ t) :
    (T₁.withLpProdMap q T₂).singularValueCount t =
      T₁.singularValueCount t + T₂.singularValueCount t := by
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  have ht₀ : (t₀ : ℝ) = t := rfl
  have hle_iff (n : ℕ) : (n : ℕ∞) < (T₁.withLpProdMap q T₂).singularValueCount t ↔
      (n : ℕ∞) < T₁.singularValueCount t + T₂.singularValueCount t := by
    rw [lt_singularValueCount_iff, singularValue_withLpProdMap]
    constructor
    · intro hlt
      obtain ⟨r, htr, hrm⟩ := exists_between (NNReal.coe_lt_coe.mp (ht₀.symm ▸ hlt))
      obtain ⟨i, j, hij, hi, hj⟩ :=
        (TauCeti.le_decreasingMerge_iff T₁.antitone_singularValue T₂.antitone_singularValue).mp
          hrm.le
      have hi' : (i : ℕ∞) ≤ T₁.singularValueCount t := by
        rw [← not_lt]; intro h
        rcases eq_or_ne (T₁.singularValueCount t) ⊤ with htop | hfin
        · exact absurd h (by simp [htop])
        lift T₁.singularValueCount t to ℕ using hfin with l hl
        exact (lt_of_lt_of_le (NNReal.coe_lt_coe.mpr htr)
          (NNReal.coe_le_coe.mpr (hi l (Nat.cast_lt.mp h)))).not_ge
            (singularValueCount_le_iff.mp hl.symm.le)
      have hj' : (j : ℕ∞) ≤ T₂.singularValueCount t := by
        rw [← not_lt]; intro h
        rcases eq_or_ne (T₂.singularValueCount t) ⊤ with htop | hfin
        · exact absurd h (by simp [htop])
        lift T₂.singularValueCount t to ℕ using hfin with l hl
        exact (lt_of_lt_of_le (NNReal.coe_lt_coe.mpr htr)
          (NNReal.coe_le_coe.mpr (hj l (Nat.cast_lt.mp h)))).not_ge
            (singularValueCount_le_iff.mp hl.symm.le)
      calc (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self n
        _ = (i : ℕ∞) + (j : ℕ∞) := by rw [← hij, Nat.cast_add]
        _ ≤ T₁.singularValueCount t + T₂.singularValueCount t := add_le_add hi' hj'
    · intro hlt
      have hsplit : ∃ i j : ℕ, i + j = n + 1 ∧
          (i : ℕ∞) ≤ T₁.singularValueCount t ∧ (j : ℕ∞) ≤ T₂.singularValueCount t := by
        rcases eq_or_ne (T₁.singularValueCount t) ⊤ with h1 | h1
        · exact ⟨n + 1, 0, rfl, by simp [h1], zero_le⟩
        rcases eq_or_ne (T₂.singularValueCount t) ⊤ with h2 | h2
        · exact ⟨0, n + 1, Nat.zero_add _, zero_le, by simp [h2]⟩
        lift T₁.singularValueCount t to ℕ using h1 with a ha
        lift T₂.singularValueCount t to ℕ using h2 with b hb
        have hab : n < a + b := by exact_mod_cast hlt
        exact ⟨min a (n + 1), n + 1 - min a (n + 1), by omega,
          by exact_mod_cast min_le_left a (n + 1),
          by exact_mod_cast (by omega : n + 1 - min a (n + 1) ≤ b)⟩
      obtain ⟨i, j, hij, hi, hj⟩ := hsplit
      have hpos (k : ℕ) (hk : k < i) : t₀ < T₁.singularValue k := NNReal.coe_lt_coe.mp <|
        lt_singularValueCount_iff.mp ((Nat.cast_lt.mpr hk).trans_le hi)
      have hpos2 (k : ℕ) (hk : k < j) : t₀ < T₂.singularValue k := NNReal.coe_lt_coe.mp <|
        lt_singularValueCount_iff.mp ((Nat.cast_lt.mpr hk).trans_le hj)
      have hmin : ∃ r : ℝ≥0, t₀ < r ∧ (∀ k < i, r ≤ T₁.singularValue k) ∧
          (∀ k < j, r ≤ T₂.singularValue k) := by
        rcases eq_or_ne i 0 with rfl | _
        · rcases eq_or_ne j 0 with rfl | _; · omega
          exact ⟨T₂.singularValue (j - 1), hpos2 _ (by omega),
            fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ T₂.antitone_singularValue (by omega)⟩
        · rcases eq_or_ne j 0 with rfl | _
          · exact ⟨T₁.singularValue (i - 1), hpos _ (by omega),
              fun _ _ ↦ T₁.antitone_singularValue (by omega),
              fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
          · exact ⟨min (T₁.singularValue (i - 1)) (T₂.singularValue (j - 1)),
              lt_min (hpos _ (by omega)) (hpos2 _ (by omega)),
              fun _ _ ↦ (min_le_left _ _).trans (T₁.antitone_singularValue (by omega)),
              fun _ _ ↦ (min_le_right _ _).trans (T₂.antitone_singularValue (by omega))⟩
      obtain ⟨r, htr, hr1, hr2⟩ := hmin
      exact (NNReal.coe_lt_coe.mpr htr).trans_le (NNReal.coe_le_coe.mpr <|
        (TauCeti.le_decreasingMerge_iff T₁.antitone_singularValue T₂.antitone_singularValue).mpr
          ⟨i, j, hij, hr1, hr2⟩)
  have hle_enat (a b : ℕ∞) (h : ∀ n : ℕ, (n : ℕ∞) < a → (n : ℕ∞) < b) : a ≤ b := by
    rw [← not_lt]; intro hba
    rcases eq_or_ne b ⊤ with rfl | hfin; · exact absurd hba (by simp)
    lift b to ℕ using hfin with m hm; exact (lt_irrefl (m : ℕ∞)) (h m hba)
  exact le_antisymm (hle_enat _ _ fun n hn ↦ (hle_iff n).mp hn)
    (hle_enat _ _ fun n hn ↦ (hle_iff n).mpr hn)

/-- **Orthogonal block-sum $p$-additivity:** `‖T₁ ⊕ T₂‖_{p,∞}^p ≤ ‖T₁‖_{p,∞}^p + ‖T₂‖_{p,∞}^p`. -/
theorem weakSchattenENorm_withLpProdMap_rpow_le [CompleteSpace E₁] [CompleteSpace E₂]
    {p : ℝ} (hp : 0 < p) (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) :
    (T₁.withLpProdMap q T₂).weakSchattenENorm p ^ p ≤
      T₁.weakSchattenENorm p ^ p + T₂.weakSchattenENorm p ^ p :=
  weakSchattenENorm_rpow_le_of_forall hp fun t _ ↦ by
    rw [singularValueCount_withLpProdMap T₁ T₂ t.coe_nonneg, ENat.toENNReal_add, mul_add]
    exact add_le_add (T₁.rpow_mul_singularValueCount_le_weakSchattenENorm_rpow hp t)
      (T₂.rpow_mul_singularValueCount_le_weakSchattenENorm_rpow hp t)

/-- **Asymptotic orthogonal block-sum $p$-additivity:** `Λ_p(T₁ ⊕ T₂)^p ≤ Λ_p(T₁)^p + Λ_p(T₂)^p`. -/
theorem limsupWeakSchattenENorm_withLpProdMap_rpow_le [CompleteSpace E₁] [CompleteSpace E₂]
    {p : ℝ} (hp : 0 < p) (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) :
    (T₁.withLpProdMap q T₂).limsupWeakSchattenENorm p ^ p ≤
      T₁.limsupWeakSchattenENorm p ^ p + T₂.limsupWeakSchattenENorm p ^ p := by
  rw [limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp,
    limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp,
    limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp]
  have heq : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p *
      ((T₁.withLpProdMap q T₂).singularValueCount (t : ℝ) : ℝ≥0∞)) =
      fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * (T₁.singularValueCount (t : ℝ) : ℝ≥0∞) +
        (t : ℝ≥0∞) ^ p * (T₂.singularValueCount (t : ℝ) : ℝ≥0∞) := funext fun t ↦ by
    rw [singularValueCount_withLpProdMap T₁ T₂ t.coe_nonneg, ENat.toENNReal_add, mul_add]
  rw [heq]; exact ennreal_limsup_add_le _ _
end ProdMap

section PairwiseOrthogonal
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem norm_sum_sq_of_pairwise_inner_eq_zero {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_𝕜 = 0) :
    ‖∑ k ∈ s, f k‖ ^ 2 = ∑ k ∈ s, ‖f k‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : ⟪f a, ∑ k ∈ s, f k⟫_𝕜 = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun k hk ↦
        horth a (Finset.mem_insert_self a s) k (Finset.mem_insert_of_mem hk) fun h ↦ ha (h ▸ hk)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ k ∈ s, f k) hinner
    simp only [← sq] at hpyth
    rw [hpyth, ih fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

/-- **Counting-function additivity for pairwise orthogonal finite sums:** if `X k` have pairwise
orthogonal ranges (`(X i)† ∘L X j = 0`) and co-ranges (`X i ∘L (X j)† = 0`) for `i ≠ j` in `s`,
then `N(t; ∑ k ∈ s, X k) ≤ ∑ k ∈ s, N(t; X k)` for every `0 ≤ t`. -/
theorem singularValueCount_sum_le_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    (X : ι → E →L[𝕜] F) (hrange : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (X i)† ∘L X j = 0)
    (hdom : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i ∘L (X j)† = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∑ k ∈ s, X k).singularValueCount t ≤ ∑ k ∈ s, (X k).singularValueCount t := by
  classical
  by_cases htop : ∃ k ∈ s, (X k).singularValueCount t = ⊤
  · obtain ⟨k, hk, hkt⟩ := htop
    have htop_sum : ∑ i ∈ s, (X i).singularValueCount t = ⊤ :=
      top_unique (hkt ▸ Finset.single_le_sum (f := fun i ↦ (X i).singularValueCount t)
        (fun _ _ ↦ zero_le) hk)
    rw [htop_sum]; exact le_top
  push Not at htop
  let n : ι → ℕ := fun k ↦ ((X k).singularValueCount t).toNat
  have hn_coe (k : ι) (hk : k ∈ s) : (n k : ℕ∞) = (X k).singularValueCount t :=
    ENat.natCast_toNat (htop k hk)
  rw [show ∑ k ∈ s, (X k).singularValueCount t = ((∑ k ∈ s, n k : ℕ) : ℕ∞) by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun k hk ↦ (hn_coe k hk).symm,
    singularValueCount_le_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have happrox (k : ι) (hk : k ∈ s) : ∃ R : E →L[𝕜] F, R.rank ≤ n k ∧ ‖X k - R‖ < t + ε := by
    let c : ℝ≥0 := ⟨t + ε, by linarith⟩
    have hlt : (X k).singularValue (n k) < c := NNReal.coe_lt_coe.mp
      (lt_of_le_of_lt (singularValueCount_le_iff.mp (hn_coe k hk).symm.le)
        (lt_add_of_pos_right t hε))
    obtain ⟨R, hRr, hRerr⟩ := exists_rank_le_nnnorm_sub_lt hlt
    exact ⟨R, hRr, NNReal.coe_lt_coe.mpr hRerr⟩
  choose R hRr hRerr using happrox
  let K : ι → Submodule 𝕜 E := fun k ↦ (LinearMap.ker (X k : E →ₗ[𝕜] F))ᗮ
  have hK_proj (k : ι) : (K k).HasOrthogonalProjection :=
    let _ : CompleteSpace (K k) := (Submodule.isClosed_orthogonal _).completeSpace_coe
    Submodule.HasOrthogonalProjection.ofCompleteSpace (K k)
  let P : ι → E →L[𝕜] E := fun k ↦ let _ := hK_proj k; (K k).starProjection
  have hXP_self (k : ι) : X k ∘L P k = X k := by
    let _ := hK_proj k; ext x
    have _ : (LinearMap.ker (X k : E →ₗ[𝕜] F)).HasOrthogonalProjection :=
      let _ : CompleteSpace (LinearMap.ker (X k : E →ₗ[𝕜] F)) :=
        (isClosed_eq (X k).continuous continuous_const).completeSpace_coe
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have h1 : x - P k x ∈ (LinearMap.ker (X k : E →ₗ[𝕜] F))ᗮᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal] at h1
    have h0 : X k (x - P k x) = 0 := h1
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have hP_orth (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (x : E) :
      ⟪P i x, P j x⟫_𝕜 = 0 := by
    let _ := hK_proj i; let _ := hK_proj j
    have hsub : K j ≤ (K i)ᗮ := fun y hy ↦ (Submodule.mem_orthogonal (K i) y).mpr fun z hz ↦ by
      have hrange_le : LinearMap.range ((X j)† : F →ₗ[𝕜] E) ≤ LinearMap.ker (X i : E →ₗ[𝕜] F) := by
        rintro _ ⟨w, rfl⟩; change (X i ∘L (X j)†) w = 0; rw [hdom i hi j hj hij]; simp
      have hker_orth : K j = (LinearMap.range ((X j)† : F →ₗ[𝕜] E)).topologicalClosure := by
        have h1 : LinearMap.ker (X j : E →ₗ[𝕜] F) = (LinearMap.range ((X j)† : F →ₗ[𝕜] E))ᗮ := by
          ext u; simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range,
            forall_exists_index, forall_apply_eq_imp_iff]
          refine ⟨fun hu w ↦ ?_, fun hu ↦ ext_inner_left 𝕜 fun w ↦ ?_⟩
          · change ⟪((X j)†) w, u⟫_𝕜 = 0
            rw [(X j).adjoint_inner_left u w, show X j u = 0 from hu, inner_zero_right]
          · change ⟪w, X j u⟫_𝕜 = ⟪w, 0⟫_𝕜
            rw [inner_zero_right, ← (X j).adjoint_inner_left u w]; exact hu w
        dsimp only [K]; rw [h1, Submodule.orthogonal_orthogonal_eq_closure]
      exact inner_eq_zero_symm.mp (hz y (Submodule.topologicalClosure_minimal _ hrange_le
        (isClosed_eq (X i).continuous continuous_const) (hker_orth ▸ hy)))
    exact (hsub (Submodule.starProjection_apply_mem (K j) x)) (P i x)
      (Submodule.starProjection_apply_mem (K i) x)
  have hQ_orth (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (u v : E) :
      ⟪X i u, X j v⟫_𝕜 = 0 := by
    rw [← adjoint_inner_right]; change ⟪u, ((X i)† ∘L X j) v⟫_𝕜 = 0; rw [hrange i hi j hj hij]; simp
  let L : ι → Submodule 𝕜 F := fun k ↦ (LinearMap.range (X k : E →ₗ[𝕜] F)).topologicalClosure
  have hL_proj (k : ι) : (L k).HasOrthogonalProjection :=
    let _ : CompleteSpace (L k) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    Submodule.HasOrthogonalProjection.ofCompleteSpace (L k)
  let Q : ι → F →L[𝕜] F := fun k ↦ let _ := hL_proj k; (L k).starProjection
  have hQX_self (k : ι) : Q k ∘L X k = X k := by
    let _ := hL_proj k; ext x
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  have hQ_range_orth (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (y z : F) :
      ⟪Q i y, Q j z⟫_𝕜 = 0 := by
    let _ := hL_proj i; let _ := hL_proj j
    have hsub : L j ≤ (L i)ᗮ := Submodule.topologicalClosure_minimal
      (LinearMap.range (X j : E →ₗ[𝕜] F)) (by
        rintro _ ⟨v, rfl⟩; rw [Submodule.mem_orthogonal]; intro w hw
        have hcl : L i ≤ (Submodule.span 𝕜 {X j v})ᗮ := Submodule.topologicalClosure_minimal
          (LinearMap.range (X i : E →ₗ[𝕜] F)) (by
            rintro _ ⟨u, rfl⟩; rw [Submodule.mem_orthogonal]; intro a ha
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
            rw [inner_smul_left]; change (starRingEnd 𝕜) c * ⟪X j v, X i u⟫_𝕜 = 0
            rw [inner_eq_zero_symm.mp (hQ_orth i j hi hj hij u v), mul_zero])
          (Submodule.isClosed_orthogonal _)
        exact inner_eq_zero_symm.mp (hcl hw (X j v) (Submodule.subset_span rfl)))
      (Submodule.isClosed_orthogonal _)
    exact (hsub (Submodule.starProjection_apply_mem (L j) z)) (Q i y)
      (Submodule.starProjection_apply_mem (L i) y)
  let Rtot : E →L[𝕜] F := ∑ k ∈ s.attach, Q k.1 ∘L R k.1 k.2 ∘L P k.1
  have hrank_sum (u : Finset {k // k ∈ s}) (f : {k // k ∈ s} → E →L[𝕜] F) :
      (∑ k ∈ u, f k).rank ≤ ∑ k ∈ u, (f k).rank := by
    induction u using Finset.induction_on with
    | empty => simp [LinearMap.rank_zero]
    | @insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (LinearMap.rank_add_le (f a : E →ₗ[𝕜] F)
        ((∑ k ∈ u, f k : E →L[𝕜] F) : E →ₗ[𝕜] F)).trans (add_le_add_right ih _)
  have hRtot_rank : Rtot.rank ≤ ((∑ k ∈ s, n k : ℕ) : Cardinal) :=
    (hrank_sum s.attach _).trans <| (Finset.sum_le_sum fun k _ ↦
      ((LinearMap.rank_comp_le_right _ _).trans (LinearMap.rank_comp_le_left _ _)).trans
        (hRr k.1 k.2)).trans_eq
      (by rw [Finset.sum_attach s (fun k ↦ (n k : Cardinal)), Nat.cast_sum])
  refine (NNReal.coe_le_coe.mpr ((∑ k ∈ s, X k).singularValue_le_nnnorm_sub hRtot_rank)).trans <|
    opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hdiff : ((∑ k ∈ s, X k) - Rtot) x =
      ∑ k ∈ s.attach, Q k.1 ((X k.1 - R k.1 k.2) (P k.1 x)) := by
    simp only [Rtot, sub_apply, sum_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [(Finset.sum_attach s (fun k ↦ X k x)).symm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show Q k.1 (X k.1 (P k.1 x)) = X k.1 x from
        congrArg (· x) ((congrArg (Q k.1 ∘L ·) (hXP_self k.1)).trans (hQX_self k.1))]
  rw [hdiff]
  have hpyth_in : ∑ k ∈ s.attach, ‖P k.1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hsum_orth : ‖∑ k ∈ s.attach, P k.1 x‖ ^ 2 = ∑ k ∈ s.attach, ‖P k.1 x‖ ^ 2 :=
      norm_sum_sq_of_pairwise_inner_eq_zero s.attach _ fun i _ j _ hij ↦
        hP_orth i.1 j.1 i.2 j.2 (fun h ↦ hij (Subtype.ext h)) x
    have hinner_rem : ⟪∑ k ∈ s.attach, P k.1 x, x - ∑ k ∈ s.attach, P k.1 x⟫_𝕜 = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      let _ := hK_proj k.1; rw [inner_sub_right, inner_sum]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ hP_orth k.1 j.1 k.2 j.2
        (fun h ↦ hjk (Subtype.ext h.symm)) x) (fun h ↦ absurd (Finset.mem_attach _ _) h),
        ← inner_sub_right]
      exact (Submodule.sub_starProjection_mem_orthogonal x) (P k.1 x)
        (Submodule.starProjection_apply_mem (K k.1) x)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (∑ k ∈ s.attach, P k.1 x) (x - ∑ k ∈ s.attach, P k.1 x) hinner_rem
    simp only [← sq, add_sub_cancel] at hpyth
    linarith [sq_nonneg ‖x - ∑ k ∈ s.attach, P k.1 x‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sum_sq_of_pairwise_inner_eq_zero s.attach _ fun i _ j _ hij ↦
    hQ_range_orth i.1 j.1 i.2 j.2 (fun h ↦ hij (Subtype.ext h)) _ _]
  calc ∑ k ∈ s.attach, ‖Q k.1 ((X k.1 - R k.1 k.2) (P k.1 x))‖ ^ 2
      ≤ ∑ k ∈ s.attach, ((t + ε) ^ 2 * ‖P k.1 x‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ by
        let _ := hL_proj k.1
        have hle : ‖Q k.1 ((X k.1 - R k.1 k.2) (P k.1 x))‖ ≤ (t + ε) * ‖P k.1 x‖ :=
          (Submodule.norm_starProjection_apply_le _ _).trans
            (((X k.1 - R k.1 k.2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hRerr k.1 k.2).le (norm_nonneg _)))
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)
    _ = (t + ε) ^ 2 * ∑ k ∈ s.attach, ‖P k.1 x‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ (t + ε) ^ 2 * ‖x‖ ^ 2 := by gcongr
    _ = ((t + ε) * ‖x‖) ^ 2 := by ring

/-- **Pairwise-orthogonal finite-sum $p$-additivity:**
`‖∑ k ∈ s, X k‖_{p,∞}^p ≤ ∑ k ∈ s, ‖X k‖_{p,∞}^p`. -/
theorem weakSchattenENorm_sum_rpow_le_of_pairwise_orthogonal {ι : Type*} {p : ℝ} (hp : 0 < p)
    (s : Finset ι) (X : ι → E →L[𝕜] F)
    (hrange : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (X i)† ∘L X j = 0)
    (hdom : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i ∘L (X j)† = 0) :
    (∑ k ∈ s, X k).weakSchattenENorm p ^ p ≤ ∑ k ∈ s, (X k).weakSchattenENorm p ^ p :=
  weakSchattenENorm_rpow_le_of_forall hp fun t _ ↦ by
    have hcnt : ((∑ k ∈ s, X k).singularValueCount (t : ℝ) : ℝ≥0∞) ≤
        ∑ k ∈ s, ((X k).singularValueCount (t : ℝ) : ℝ≥0∞) := by
      rw [← enat_toENNReal_sum]
      exact_mod_cast singularValueCount_sum_le_of_pairwise_orthogonal s X hrange hdom t.coe_nonneg
    calc (t : ℝ≥0∞) ^ p * ((∑ k ∈ s, X k).singularValueCount (t : ℝ) : ℝ≥0∞)
        ≤ (t : ℝ≥0∞) ^ p * ∑ k ∈ s, ((X k).singularValueCount (t : ℝ) : ℝ≥0∞) := by gcongr
      _ = ∑ k ∈ s, (t : ℝ≥0∞) ^ p * ((X k).singularValueCount (t : ℝ) : ℝ≥0∞) := Finset.mul_sum ..
      _ ≤ ∑ k ∈ s, (X k).weakSchattenENorm p ^ p := Finset.sum_le_sum fun k _ ↦
          (X k).rpow_mul_singularValueCount_le_weakSchattenENorm_rpow hp t

/-- **Asymptotic pairwise-orthogonal finite-sum $p$-additivity:**
`Λ_p(∑ k ∈ s, X k)^p ≤ ∑ k ∈ s, Λ_p(X k)^p`. -/
theorem limsupWeakSchattenENorm_sum_rpow_le_of_pairwise_orthogonal {ι : Type*} {p : ℝ} (hp : 0 < p)
    (s : Finset ι) (X : ι → E →L[𝕜] F)
    (hrange : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (X i)† ∘L X j = 0)
    (hdom : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i ∘L (X j)† = 0) :
    (∑ k ∈ s, X k).limsupWeakSchattenENorm p ^ p ≤
      ∑ k ∈ s, (X k).limsupWeakSchattenENorm p ^ p := by
  classical
  rw [limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp]
  have hpt (t : ℝ≥0) : (t : ℝ≥0∞) ^ p * ((∑ k ∈ s, X k).singularValueCount (t : ℝ) : ℝ≥0∞) ≤
      ∑ k ∈ s, (t : ℝ≥0∞) ^ p * ((X k).singularValueCount (t : ℝ) : ℝ≥0∞) := by
    rw [← Finset.mul_sum]
    have h : ((∑ k ∈ s, X k).singularValueCount (t : ℝ) : ℝ≥0∞) ≤
        ∑ k ∈ s, ((X k).singularValueCount (t : ℝ) : ℝ≥0∞) := by
      rw [← enat_toENNReal_sum]
      exact_mod_cast singularValueCount_sum_le_of_pairwise_orthogonal s X hrange hdom t.coe_nonneg
    gcongr
  have hsum_limsup (u : Finset ι) :
      Filter.limsup (fun t : ℝ≥0 ↦ ∑ k ∈ u, (t : ℝ≥0∞) ^ p *
        ((X k).singularValueCount (t : ℝ) : ℝ≥0∞)) (𝓝[>] 0) ≤
      ∑ k ∈ u, (X k).limsupWeakSchattenENorm p ^ p := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      refine (ennreal_limsup_add_le _ _).trans (add_le_add ?_ ih)
      rw [← limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp]
  exact (limsup_le_limsup (Eventually.of_forall hpt)).trans (hsum_limsup s)
end PairwiseOrthogonal
end BlockSum

/-! ### Ky Fan perturbation and Birman–Solomyak asymptotic approximation -/
section Perturbation
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem abs_toReal_rpow_sub_le {p : ℝ} (hp : 0 < p) {x y z : ℝ≥0∞}
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤)
    (h1 : x ^ (p / (p + 1)) ≤ y ^ (p / (p + 1)) + z ^ (p / (p + 1)))
    (h2 : y ^ (p / (p + 1)) ≤ x ^ (p / (p + 1)) + z ^ (p / (p + 1))) :
    |x.toReal ^ (p / (p + 1)) - y.toReal ^ (p / (p + 1))| ≤ z.toReal ^ (p / (p + 1)) := by
  have hr : 0 < p / (p + 1) := div_pos hp (by linarith)
  have hxr : x ^ (p / (p + 1)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le hx
  have hyr : y ^ (p / (p + 1)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le hy
  have hzr : z ^ (p / (p + 1)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le hz
  have h1' : x.toReal ^ (p / (p + 1)) ≤ y.toReal ^ (p / (p + 1)) + z.toReal ^ (p / (p + 1)) := by
    simpa [ENNReal.toReal_add hyr hzr, ENNReal.toReal_rpow] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyr, hzr⟩) h1
  have h2' : y.toReal ^ (p / (p + 1)) ≤ x.toReal ^ (p / (p + 1)) + z.toReal ^ (p / (p + 1)) := by
    simpa [ENNReal.toReal_add hxr hzr, ENNReal.toReal_rpow] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxr, hzr⟩) h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Ky Fan perturbation for the upper asymptotic functional:**
`|Λ_p(S + T)^{p/(p+1)} - Λ_p(S)^{p/(p+1)}| ≤ Λ_p(T)^{p/(p+1)}`. -/
theorem abs_limsupWeakSchatten_rpow_sub_le {p : ℝ} {S T : E →L[𝕜] F}
    (hS : S.MemWeakSchatten p) (hT : T.MemWeakSchatten p) :
    |(S + T).limsupWeakSchatten p ^ (p / (p + 1)) - S.limsupWeakSchatten p ^ (p / (p + 1))| ≤
      T.limsupWeakSchatten p ^ (p / (p + 1)) := by
  simp only [limsupWeakSchatten_def]
  exact abs_toReal_rpow_sub_le hS.pos (hS.add hT).limsupWeakSchattenENorm_ne_top
    hS.limsupWeakSchattenENorm_ne_top hT.limsupWeakSchattenENorm_ne_top
    (limsupWeakSchattenENorm_add_rpow_le hS.pos S T)
    (by simpa [add_sub_cancel_right, limsupWeakSchattenENorm_neg] using
      limsupWeakSchattenENorm_add_rpow_le hS.pos (S + T) (-T))

/-- **Ky Fan perturbation for the lower asymptotic functional:**
`|λ_p(S + T)^{p/(p+1)} - λ_p(S)^{p/(p+1)}| ≤ Λ_p(T)^{p/(p+1)}`. -/
theorem abs_liminfWeakSchatten_rpow_sub_le {p : ℝ} {S T : E →L[𝕜] F}
    (hS : S.MemWeakSchatten p) (hT : T.MemWeakSchatten p) :
    |(S + T).liminfWeakSchatten p ^ (p / (p + 1)) - S.liminfWeakSchatten p ^ (p / (p + 1))| ≤
      T.limsupWeakSchatten p ^ (p / (p + 1)) := by
  simp only [liminfWeakSchatten_def, limsupWeakSchatten_def]
  exact abs_toReal_rpow_sub_le hS.pos (hS.add hT).liminfWeakSchattenENorm_ne_top
    hS.liminfWeakSchattenENorm_ne_top hT.limsupWeakSchattenENorm_ne_top
    (liminfWeakSchattenENorm_add_rpow_le hS.pos S T)
    (by simpa [add_sub_cancel_right, limsupWeakSchattenENorm_neg] using
      liminfWeakSchattenENorm_add_rpow_le hS.pos (S + T) (-T))

/-- Perturbations in $\mathcal{S}_{p,\infty}^0$ leave `limsupWeakSchattenENorm` invariant. -/
theorem limsupWeakSchattenENorm_add_of_memWeakSchattenZero {p : ℝ} (S : E →L[𝕜] F) {T : E →L[𝕜] F}
    (hT : T.MemWeakSchattenZero p) :
    (S + T).limsupWeakSchattenENorm p = S.limsupWeakSchattenENorm p := by
  have hr : 0 < p / (p + 1) := div_pos hT.pos (by linarith [hT.pos])
  have h1 := limsupWeakSchattenENorm_add_rpow_le hT.pos S T
  have h2 := limsupWeakSchattenENorm_add_rpow_le hT.pos (S + T) (-T)
  rw [hT.limsupWeakSchattenENorm_eq_zero, ENNReal.zero_rpow_of_pos hr, add_zero] at h1
  rw [add_neg_cancel_right, limsupWeakSchattenENorm_neg, hT.limsupWeakSchattenENorm_eq_zero,
    ENNReal.zero_rpow_of_pos hr, add_zero] at h2
  exact ENNReal.rpow_left_injective hr.ne' (le_antisymm h1 h2)

/-- Perturbations in $\mathcal{S}_{p,\infty}^0$ leave `liminfWeakSchattenENorm` invariant. -/
theorem liminfWeakSchattenENorm_add_of_memWeakSchattenZero {p : ℝ} (S : E →L[𝕜] F) {T : E →L[𝕜] F}
    (hT : T.MemWeakSchattenZero p) :
    (S + T).liminfWeakSchattenENorm p = S.liminfWeakSchattenENorm p := by
  have hr : 0 < p / (p + 1) := div_pos hT.pos (by linarith [hT.pos])
  have h1 := liminfWeakSchattenENorm_add_rpow_le hT.pos S T
  have h2 := liminfWeakSchattenENorm_add_rpow_le hT.pos (S + T) (-T)
  rw [hT.limsupWeakSchattenENorm_eq_zero, ENNReal.zero_rpow_of_pos hr, add_zero] at h1
  rw [add_neg_cancel_right, limsupWeakSchattenENorm_neg, hT.limsupWeakSchattenENorm_eq_zero,
    ENNReal.zero_rpow_of_pos hr, add_zero] at h2
  exact ENNReal.rpow_left_injective hr.ne' (le_antisymm h1 h2)

theorem limsupWeakSchatten_add_of_memWeakSchattenZero {p : ℝ} (S : E →L[𝕜] F) {T : E →L[𝕜] F}
    (hT : T.MemWeakSchattenZero p) : (S + T).limsupWeakSchatten p = S.limsupWeakSchatten p := by
  simp only [limsupWeakSchatten_def, limsupWeakSchattenENorm_add_of_memWeakSchattenZero S hT]

theorem liminfWeakSchatten_add_of_memWeakSchattenZero {p : ℝ} (S : E →L[𝕜] F) {T : E →L[𝕜] F}
    (hT : T.MemWeakSchattenZero p) : (S + T).liminfWeakSchatten p = S.liminfWeakSchatten p := by
  simp only [liminfWeakSchatten_def, liminfWeakSchattenENorm_add_of_memWeakSchattenZero S hT]

private theorem tendsto_of_rpow_sub_tendsto_zero {ι : Type*} {l : Filter ι} {p : ℝ} (hp : 0 < p)
    {u : ι → ℝ} {L : ℝ} (hu : ∀ i, 0 ≤ u i) (hL : 0 ≤ L)
    (h : Tendsto (fun i ↦ u i ^ (p / (p + 1))) l (𝓝 (L ^ (p / (p + 1))))) :
    Tendsto u l (𝓝 L) := by
  have hp1 : 0 < p + 1 := by linarith
  have hinv := h.rpow_const (p := (p + 1) / p) (Or.inr (by positivity))
  have hmul : p / (p + 1) * ((p + 1) / p) = 1 := by field_simp [hp.ne', hp1.ne']
  have hcancel (x : ℝ) (hx : 0 ≤ x) : (x ^ (p / (p + 1))) ^ ((p + 1) / p) = x := by
    rw [← Real.rpow_mul hx, hmul, Real.rpow_one]
  simpa only [hcancel _ (hu _), hcancel L hL] using hinv

/-- If `Λ_p(T - A_i) → 0` along a filter `l`, then `Λ_p(A_i) → Λ_p(T)`. -/
theorem tendsto_limsupWeakSchatten_of_approx {ι : Type*} {l : Filter ι} {p : ℝ}
    {T : E →L[𝕜] F} {A : ι → E →L[𝕜] F} (hT : T.MemWeakSchatten p)
    (hA : ∀ᶠ i in l, (A i).MemWeakSchatten p)
    (happrox : Tendsto (fun i ↦ (T - A i).limsupWeakSchatten p) l (𝓝 0)) :
    Tendsto (fun i ↦ (A i).limsupWeakSchatten p) l (𝓝 (T.limsupWeakSchatten p)) := by
  have hr : 0 < p / (p + 1) := div_pos hT.pos (by linarith [hT.pos])
  have hpow0 : Tendsto (fun i ↦ (T - A i).limsupWeakSchatten p ^ (p / (p + 1))) l (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using happrox.rpow_const (p := p / (p + 1)) (Or.inr hr.le)
  refine tendsto_of_rpow_sub_tendsto_zero hT.pos (fun _ ↦ limsupWeakSchatten_nonneg _ _)
    (limsupWeakSchatten_nonneg _ _) (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hA.mono fun i hi ↦ ?_) hpow0)
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa [add_sub_cancel] using abs_limsupWeakSchatten_rpow_sub_le hi (hT.sub hi)

/-- If `Λ_p(T - A_i) → 0` along a filter `l`, then `λ_p(A_i) → λ_p(T)`. -/
theorem tendsto_liminfWeakSchatten_of_approx {ι : Type*} {l : Filter ι} {p : ℝ}
    {T : E →L[𝕜] F} {A : ι → E →L[𝕜] F} (hT : T.MemWeakSchatten p)
    (hA : ∀ᶠ i in l, (A i).MemWeakSchatten p)
    (happrox : Tendsto (fun i ↦ (T - A i).limsupWeakSchatten p) l (𝓝 0)) :
    Tendsto (fun i ↦ (A i).liminfWeakSchatten p) l (𝓝 (T.liminfWeakSchatten p)) := by
  have hr : 0 < p / (p + 1) := div_pos hT.pos (by linarith [hT.pos])
  have hpow0 : Tendsto (fun i ↦ (T - A i).limsupWeakSchatten p ^ (p / (p + 1))) l (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using happrox.rpow_const (p := p / (p + 1)) (Or.inr hr.le)
  refine tendsto_of_rpow_sub_tendsto_zero hT.pos (fun _ ↦ liminfWeakSchatten_nonneg _ _)
    (liminfWeakSchatten_nonneg _ _) (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hA.mono fun i hi ↦ ?_) hpow0)
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa [add_sub_cancel] using abs_liminfWeakSchatten_rpow_sub_le hi (hT.sub hi)

/-- **Birman–Solomyak asymptotic approximation lemma:** if for every `ε > 0` there is an
approximant `A ε ∈ 𝒮_{p,∞}` with `Λ_p(T - A ε) ≤ ε` and `Λ_p(A ε) = λ_p(A ε) = L ε`, then
`L ε → L` as `ε → 0⁺` and `Λ_p(T) = λ_p(T) = L`. -/
theorem exists_limit_of_approx_memWeakSchatten {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p)
    (A : ℝ → E →L[𝕜] F) (L : ℝ → ℝ) (hA : ∀ ε > 0, (A ε).MemWeakSchatten p)
    (happrox : ∀ ε > 0, (T - A ε).limsupWeakSchatten p ≤ ε)
    (hmatch : ∀ ε > 0, (A ε).limsupWeakSchatten p = L ε ∧ (A ε).liminfWeakSchatten p = L ε) :
    ∃ L₀ : ℝ, Tendsto L (𝓝[>] 0) (𝓝 L₀) ∧
      T.limsupWeakSchatten p = L₀ ∧ T.liminfWeakSchatten p = L₀ := by
  have hzero : Tendsto (fun ε : ℝ ↦ (T - A ε).limsupWeakSchatten p) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ limsupWeakSchatten_nonneg _ _)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ happrox ε hε)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hAev : ∀ᶠ ε in 𝓝[>] 0, (A ε).MemWeakSchatten p := eventually_nhdsWithin_of_forall hA
  have hsup : Tendsto L (𝓝[>] 0) (𝓝 (T.limsupWeakSchatten p)) :=
    (tendsto_limsupWeakSchatten_of_approx hT hAev hzero).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hmatch ε hε).1)
  have hinf : Tendsto L (𝓝[>] 0) (𝓝 (T.liminfWeakSchatten p)) :=
    (tendsto_liminfWeakSchatten_of_approx hT hAev hzero).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hmatch ε hε).2)
  exact ⟨T.limsupWeakSchatten p, hsup, rfl, (tendsto_nhds_unique hsup hinf).symm⟩
end Perturbation

/-! ### Non-vacuity and strict separation witnesses -/
section Witnesses

/-- On any nontrivial Hilbert space, for every `p > 0` there exists a nonzero operator in
$\mathcal{S}_{p,\infty}^0 \subseteq \mathcal{S}_{p,\infty}$ with `‖T‖_{p,∞} = 1`. -/
theorem exists_memWeakSchatten_nonzero_of_nontrivial {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nontrivial H]
    {p : ℝ} (hp : 0 < p) :
    ∃ T : H →L[𝕜] H, T ≠ 0 ∧ T.MemWeakSchatten p ∧ T.MemWeakSchattenZero p ∧
      T.weakSchattenENorm p = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let e : H := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let T : H →L[𝕜] H := (innerSL 𝕜 e).smulRight e
  have hTe : T e = e := by simp [T, inner_self_eq_norm_sq_to_K, he]
  have hTne : T ≠ 0 := fun h ↦ by
    have := congrArg (fun S : H →L[𝕜] H ↦ S e) h; simp only [hTe, zero_apply] at this
    exact one_ne_zero (he ▸ norm_zero (E := H) ▸ congrArg norm this)
  have hrank : T.rank ≤ 1 := (Submodule.rank_mono (by
    rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))).trans
    ((rank_span_le {e}).trans (by simp))
  have hws1 : T.weakSchattenENorm p = 1 := by
    dsimp only [T]; rw [weakSchattenENorm_smulRight hp]
    have hf : ‖innerSL 𝕜 e‖₊ = 1 :=
      NNReal.coe_injective (by rw [coe_nnNorm, innerSL_apply_norm, he, NNReal.coe_one])
    have he_nn : ‖e‖₊ = 1 := NNReal.coe_injective (by rw [coe_nnNorm, he, NNReal.coe_one])
    simp [eNorm_eq_nnNorm, hf, he_nn]
  exact ⟨T, hTne, (memWeakSchatten_iff_weakSchattenENorm_ne_top p T).mpr (by simp [hws1]),
    memWeakSchattenZero_of_rank_le hp hrank, hws1⟩

/-- The identity operator on `ℓ²(ℕ, ℂ)` does not belong to $\mathcal{S}_{p,\infty}$ for any `p`. -/
theorem not_memWeakSchatten_id_lp (p : ℝ) :
    ¬ (ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)).MemWeakSchatten p := fun h ↦ by
  have hp : 0 < p := h.pos
  have hc1 : Antitone (fun _ : ℕ ↦ (1 : ℝ≥0)) := antitone_const
  have hsv (n : ℕ) : (ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)).singularValue n = 1 := by
    rw [show ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) = lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc1) by
      ext x n; simp [lp.diagonalCLM_apply], lp.singularValue_diagonalCLM_ofAntitone]
  refine h.weakSchattenENorm_ne_top ?_
  rw [weakSchattenENorm_of_pos hp, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((c.toReal) ^ p)
  refine le_iSup_of_le N ?_
  rw [hsv N, ENNReal.coe_one, mul_one, ← ENNReal.ofReal_toReal hc.ne]
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hreal : c.toReal < ((N + 1 : ℕ) : ℝ) ^ (1 / p) := by
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p)
      (hN.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N))) (one_div_pos.mpr hp)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at h2
  rw [show ((N + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) = ENNReal.ofReal (((N + 1 : ℕ) : ℝ) ^ (1 / p)) by
    rw [← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_natCast]]
  exact ((ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hpos _)).mpr hreal).le

/-- Strict separation $\mathcal{S}_{p,\infty}^0 \subsetneq \mathcal{S}_{p,\infty}$ on `ℓ²(ℕ, ℂ)`. -/
theorem exists_memWeakSchatten_not_memWeakSchattenZero_lp {p : ℝ} (hp : 0 < p) :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
      T.MemWeakSchatten p ∧ ¬ T.MemWeakSchattenZero p ∧ ¬ T.MemSchatten p ∧
      T.weakSchattenENorm p = 1 ∧ T.limsupWeakSchattenENorm p = 1 ∧
      T.liminfWeakSchattenENorm p = 1 := by
  let c : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0) ^ (-(1 / p))
  have hc : Antitone c := fun m n hmn ↦ by
    dsimp only [c]; rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_natCast,
      NNReal.coe_natCast]
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [Real.rpow_neg hm.le, Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm _) (Real.rpow_le_rpow hm.le
      (by exact_mod_cast Nat.add_le_add_right hmn 1) (one_div_nonneg.mpr hp.le))
  let T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc)
  have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) =
      fun _ ↦ 1 := funext fun n ↦ by
    rw [lp.singularValue_diagonalCLM_ofAntitone]; dsimp only [c]
    rw [ENNReal.coe_rpow_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
      ENNReal.coe_natCast,
      ← ENNReal.rpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top _),
      add_neg_cancel, ENNReal.rpow_zero]
  have hws : T.weakSchattenENorm p = 1 := by rw [weakSchattenENorm_of_pos hp, hfun, ciSup_const]
  have hsup : T.limsupWeakSchattenENorm p = 1 := by
    rw [limsupWeakSchattenENorm_of_pos hp, hfun, limsup_const]
  have hinf : T.liminfWeakSchattenENorm p = 1 := by
    rw [liminfWeakSchattenENorm_of_pos hp, hfun, liminf_const]
  have hnot0 : ¬ T.MemWeakSchattenZero p :=
    fun h ↦ one_ne_zero (hsup ▸ h.limsupWeakSchattenENorm_eq_zero)
  exact ⟨T, (memWeakSchatten_iff_weakSchattenENorm_ne_top p T).mpr (by simp [hws]),
    hnot0, fun h ↦ hnot0 h.memWeakSchattenZero, hws, hsup, hinf⟩

/-- Strict separation $\mathcal{S}_p \subsetneq \mathcal{S}_{p,\infty}^0$ on `ℓ²(ℕ, ℂ)`. -/
theorem exists_memWeakSchattenZero_not_memSchatten_lp {p : ℝ} (hp : 0 < p) :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), T.MemWeakSchattenZero p ∧ ¬ T.MemSchatten p := by
  have hlog_pos (n : ℕ) : 0 < Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hbase_pos (n : ℕ) : 0 < ((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (hlog_pos n)
  let c : ℕ → ℝ≥0 := fun n ↦
    Real.toNNReal ((((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^ (-(1 / p)))
  have hc_coe (n : ℕ) : (c n : ℝ) =
      (((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^ (-(1 / p)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (hbase_pos n).le _)
  have hc : Antitone c := fun m n hmn ↦ by
    rw [← NNReal.coe_le_coe, hc_coe, hc_coe, Real.rpow_neg (hbase_pos m).le,
      Real.rpow_neg (hbase_pos n).le]
    have hmn' : ((m + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 2
    exact inv_anti₀ (Real.rpow_pos_of_pos (hbase_pos m) _)
      (Real.rpow_le_rpow (hbase_pos m).le (mul_le_mul hmn'
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hmn') (hlog_pos m).le (Nat.cast_nonneg _))
        (one_div_nonneg.mpr hp.le))
  let T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc)
  have hzero : T.MemWeakSchattenZero p := by
    rw [memWeakSchattenZero_iff_tendsto_zero hp]
    have hrpow0 : Tendsto (fun n : ℕ ↦ (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-(1 / p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hp)).comp <| Real.tendsto_log_atTop.comp <|
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    refine squeeze_zero (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (T.singularValue n).coe_nonneg) (fun n ↦ ?_) hrpow0
    rw [lp.singularValue_diagonalCLM_ofAntitone, hc_coe,
      Real.mul_rpow (Nat.cast_nonneg _) (hlog_pos n).le, ← mul_assoc]
    have hratio : ((n + 1 : ℕ) : ℝ) ^ (1 / p) * ((n + 2 : ℕ) : ℝ) ^ (-(1 / p)) ≤ 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (n + 1))
        (one_div_nonneg.mpr hp.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio
      (Real.rpow_nonneg (hlog_pos n).le _)
  have hnotS : ¬ T.MemSchatten p := by
    rw [lp.memSchatten_diagonalCLM_ofAntitone_iff hc p]; rintro ⟨-, hsum⟩
    have hpow_eq : (fun n : ℕ ↦ (c n : ℝ) ^ p) =
        fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))⁻¹ := funext fun n ↦ by
      rw [hc_coe, ← Real.rpow_mul (hbase_pos n).le, neg_mul, one_div_mul_cancel hp.ne',
        Real.rpow_neg_one]
    rw [hpow_eq] at hsum
    let f : ℕ → ℝ := fun k ↦ ((k : ℝ) * Real.log (k : ℝ))⁻¹
    have hcond : Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * f (2 ^ k)) := by
      refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mpr
        ((summable_nat_add_iff 2).mp hsum)
      · filter_upwards [eventually_ge_atTop 2] with k hk
        exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))))
      · filter_upwards [eventually_ge_atTop 2] with k hk
        have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        exact inv_anti₀ (mul_pos hk0 hlk) (mul_le_mul (by exact_mod_cast Nat.le_succ k)
          (Real.log_le_log hk0 (by exact_mod_cast Nat.le_succ k)) hlk.le (Nat.cast_nonneg _))
    have h1 : Summable (fun k : ℕ ↦ Real.log 2 * ((2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1)))) :=
      ((summable_nat_add_iff 1).mpr hcond).mul_left (Real.log 2)
    have heq : (fun k : ℕ ↦ Real.log 2 * ((2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1)))) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := funext fun k ↦ by
      simp only [f, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    rw [heq, summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1] at h1
    exact Real.not_summable_natCast_inv h1
  exact ⟨T, hzero, hnotS⟩

end Witnesses
end ContinuousLinearMap
