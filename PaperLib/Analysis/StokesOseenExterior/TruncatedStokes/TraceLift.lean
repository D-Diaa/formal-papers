module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartPull
import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.SobolevBridge
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Zero Dirichlet Trace Lifting from Localized Interior, Boundary-Chart, and Partition Pieces

This module lifts zero Dirichlet trace (`HasZeroDirichletTraceOn`) back onto a bounded open domain
$D \subseteq B(0, R) \subseteq \mathbb{R}^3$ from:
1. Smooth compactly supported interior pieces (`hasZeroDirichletTraceOn_of_tsupport_subset`),
2. Pulled-back $C^1$ boundary-chart pieces with zero trace on $\mathbb{R}^3_+$
   (`hasZeroDirichletTraceOn_of_chartPull_zeroTrace`), and
3. Finite smooth partitions of unity on $D$ (`hasZeroDirichletTraceOn_of_partition`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open PaperLib.Analysis.PDE
open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Shared $W^{1,r}_0$ Lifting Helpers -/

section Helpers

private abbrev e3TL (k : Fin 3) : Euclid3 := EuclideanSpace.single k (1 : ℝ)

private abbrev pQTL (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal r

private abbrev μHsTL : Measure Euclid3 := volume.restrict halfSpace3

private lemma fact_one_le_ofReal_tl {r : ℝ} (hr : 1 < r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le⟩

private lemma lpNorm_congr_ae_tl {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private lemma memLp_part_grad_tl {μ : Measure Euclid3} {p : ℝ≥0∞} {Du : Euclid3 → Mat3C}
    (hDu : MemLp Du p μ) (part : ℂ →L[ℝ] ℝ) (j : Fin 3) :
    MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du x (j, k))) p μ := by
  have heq : (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du x (j, k))) =
      fun x ↦ ∑ k : Fin 3, part (Du x (j, k)) • e3TL k := by
    ext x k; simp [e3TL, Pi.single_apply]
  rw [heq]
  exact memLp_finsetSum Finset.univ fun k _ ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (e3TL k)).comp_memLp'
      (part.comp_memLp' (memLp_coord_bs hDu (j, k)))

private lemma lpNorm_part_scalar_le_tl {μ : Measure Euclid3} {p : ℝ≥0∞}
    (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
    {w : Euclid3 → Vec3C} (hw : MemLp w p μ) (j : Fin 3) :
    lpNorm (fun x ↦ part (w x j)) p μ ≤ lpNorm w p μ := by
  refine ENNReal.toReal_mono hw.eLpNorm_ne_top <|
    eLpNorm_mono_ae (part.comp_memLp' (memLp_coord_bs hw j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hpb (w x j)).trans (PiLp.norm_apply_le (w x) j)

private lemma lpNorm_part_row_le_tl {μ : Measure Euclid3} {p : ℝ≥0∞}
    (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
    {Dw : Euclid3 → Mat3C} (hDw : MemLp Dw p μ) (j : Fin 3) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dw x (j, k))) p μ ≤ lpNorm Dw p μ := by
  refine ENNReal.toReal_mono hDw.eLpNorm_ne_top <|
    eLpNorm_mono_ae (memLp_part_grad_tl hDw part j).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hrow : ∑ k : Fin 3, ‖part (Dw x (j, k))‖ ^ 2 ≤ ∑ k : Fin 3, ‖Dw x (j, k)‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Real.norm_eq_abs]
      exact hpb _
  exact hrow.trans (Finset.single_le_sum
    (f := fun j' : Fin 3 ↦ ∑ k : Fin 3, ‖Dw x (j', k)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

private lemma coeFn_finset_sum_ae_tl {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (⇑(∑ i ∈ s, f i) : Euclid3 → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma hasZeroDirichletTraceOn_of_compact_vanish {D : Set Euclid3} {R r : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hr : 1 < r)
    {K : Set Euclid3} (hK : IsCompact K) (hKD : K ⊆ D)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D w Dw)
    (hw : MemLp w (ENNReal.ofReal r) (volume.restrict D))
    (hDw : MemLp Dw (ENNReal.ofReal r) (volume.restrict D))
    (hw0 : ∀ x, x ∉ K → w x = 0) :
    HasZeroDirichletTraceOn D r w Dw := by
  have : Fact (1 ≤ ENNReal.ofReal r) := fact_one_le_ofReal_tl hr
  refine (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hr.le hgrad).mpr
    ⟨hw, hDw, fun j ↦ ?_⟩
  have hpart (part : ℂ →L[ℝ] ℝ)
      (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv D (unitMultiIndex k)
        (fun x ↦ part (w x j)) (fun x ↦ part (Dw x (j, k)))) :
      ∃ v : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r),
        v ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal r) ∧
        TauCeti.W1p.value v =ᵐ[volume.restrict D] (fun x ↦ part (w x j)) ∧
        TauCeti.W1p.gradient v =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dw x (j, k))) := by
    obtain ⟨v, hv_val, hv_grad⟩ := ts_exists_w1p_of_hasMultiIdxWD ⟨D, hD⟩
      (u := fun x ↦ part (w x j))
      (g := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dw x (j, k)))
      (part.comp_memLp' (memLp_coord_bs hw j)) (memLp_part_grad_tl hDw part j) hwk
    refine ⟨v, TauCeti.W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofReal_ne_top hK hKD ?_,
      hv_val, hv_grad⟩
    filter_upwards [hv_val] with x hx hxK
    rw [hx, hw0 x hxK]
    simp
  exact ⟨hpart Complex.reCLM fun k ↦ (hgrad j k).1, hpart Complex.imCLM fun k ↦ (hgrad j k).2⟩

private lemma hasZeroDirichletTraceOn_of_tendsto {D : Set Euclid3} {R r : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hr : 1 < r)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D w Dw)
    (hw : MemLp w (ENNReal.ofReal r) (volume.restrict D))
    (hDw : MemLp Dw (ENNReal.ofReal r) (volume.restrict D))
    {wn : ℕ → Euclid3 → Vec3C} {Dwn : ℕ → Euclid3 → Mat3C}
    (hgrad_n : ∀ n, HasWeakSpatialGradVec D (wn n) (Dwn n))
    (hwn : ∀ n, MemLp (wn n) (ENNReal.ofReal r) (volume.restrict D))
    (hDwn : ∀ n, MemLp (Dwn n) (ENNReal.ofReal r) (volume.restrict D))
    (htr_n : ∀ n, HasZeroDirichletTraceOn D r (wn n) (Dwn n))
    (hw_lim : Tendsto (fun n ↦ lpNorm (fun x ↦ wn n x - w x) (ENNReal.ofReal r)
      (volume.restrict D)) atTop (𝓝 0))
    (hDw_lim : Tendsto (fun n ↦ lpNorm (fun x ↦ Dwn n x - Dw x) (ENNReal.ofReal r)
      (volume.restrict D)) atTop (𝓝 0)) :
    HasZeroDirichletTraceOn D r w Dw := by
  have : Fact (1 ≤ ENNReal.ofReal r) := fact_one_le_ofReal_tl hr
  refine (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hr.le hgrad).mpr
    ⟨hw, hDw, fun j ↦ ?_⟩
  have hpart (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
      (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv D (unitMultiIndex k)
        (fun x ↦ part (w x j)) (fun x ↦ part (Dw x (j, k))))
      (hmem_n : ∀ n, ∃ v : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r),
        v ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal r) ∧
        TauCeti.W1p.value v =ᵐ[volume.restrict D] (fun x ↦ part (wn n x j)) ∧
        TauCeti.W1p.gradient v =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dwn n x (j, k)))) :
      ∃ v : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r),
        v ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal r) ∧
        TauCeti.W1p.value v =ᵐ[volume.restrict D] (fun x ↦ part (w x j)) ∧
        TauCeti.W1p.gradient v =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dw x (j, k))) := by
    obtain ⟨v₀, hv₀_v, hv₀_g⟩ := ts_exists_w1p_of_hasMultiIdxWD ⟨D, hD⟩
      (u := fun x ↦ part (w x j))
      (g := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dw x (j, k)))
      (part.comp_memLp' (memLp_coord_bs hw j)) (memLp_part_grad_tl hDw part j) hwk
    choose vn hvn_m hvn_v hvn_g using hmem_n
    refine ⟨v₀, ?_, hv₀_v, hv₀_g⟩
    have hclosed : IsClosed (TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal r) :
        Set (TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r))) := by
      rw [TauCeti.coe_w1p0Submodule]; exact isClosed_closure
    refine hclosed.mem_of_tendsto (b := atTop) (f := vn) ?_ (Eventually.of_forall hvn_m)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hw_lim.add hDw_lim)
    refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans (add_le_add ?_ ?_)
    · rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, Lp.norm_def]
      change lpNorm ⇑(TauCeti.W1p.value (vn n) - TauCeti.W1p.value v₀) (pQTL r)
        (volume.restrict D) ≤ _
      have hae : ⇑(TauCeti.W1p.value (vn n) - TauCeti.W1p.value v₀)
          =ᵐ[volume.restrict D] fun x ↦ part ((wn n x - w x) j) := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (vn n)) (TauCeti.W1p.value v₀),
          hvn_v n, hv₀_v] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, ← map_sub]; rfl
      rw [lpNorm_congr_ae_tl hae]
      exact lpNorm_part_scalar_le_tl part hpb ((hwn n).sub hw) j
    · rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply, Lp.norm_def]
      change lpNorm ⇑(TauCeti.W1p.gradient (vn n) - TauCeti.W1p.gradient v₀) (pQTL r)
        (volume.restrict D) ≤ _
      have hae : ⇑(TauCeti.W1p.gradient (vn n) - TauCeti.W1p.gradient v₀)
          =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part ((Dwn n x - Dw x) (j, k)) := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (vn n)) (TauCeti.W1p.gradient v₀),
          hvn_g n, hv₀_g] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; ext k; simp [← map_sub, PiLp.sub_apply]
      rw [lpNorm_congr_ae_tl hae]
      exact lpNorm_part_row_le_tl part hpb ((hDwn n).sub hDw) j
  have htr' (n : ℕ) :=
    (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hr.le (hgrad_n n)).mp (htr_n n)
  exact ⟨hpart Complex.reCLM Complex.abs_re_le_norm (fun k ↦ (hgrad j k).1)
      (fun n ↦ ((htr' n).2.2 j).1),
    hpart Complex.imCLM Complex.abs_im_le_norm (fun k ↦ (hgrad j k).2)
      (fun n ↦ ((htr' n).2.2 j).2)⟩

end Helpers

/-! ### Section 2: Interior Compactly Supported Trace Lift -/

section InteriorLift

/-- Any localized velocity-gradient pair `(locVec η u, locGrad η u Du)` with `tsupport η ⊆ D`
and $L^r(D)$ regularity on a bounded open set $D \subseteq B(0, R)$ has zero Dirichlet trace on
$D$. -/
theorem hasZeroDirichletTraceOn_of_tsupport_subset {D : Set Euclid3} {R r : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hr : 1 < r)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn D η)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D (locVec η u) (locGrad η u Du))
    (hu : MemLp (locVec η u) (ENNReal.ofReal r) (volume.restrict D))
    (hDu : MemLp (locGrad η u Du) (ENNReal.ofReal r) (volume.restrict D)) :
    HasZeroDirichletTraceOn D r (locVec η u) (locGrad η u Du) :=
  hasZeroDirichletTraceOn_of_compact_vanish hD hR hD_sub hr hη.1.isCompact hη.2.2 hgrad hu hDu
    fun x hx ↦ by ext j; simp [locVec_apply, image_eq_zero_of_notMem_tsupport hx]

end InteriorLift

/-! ### Section 3: Boundary-Chart Zero-Trace Pushforward Lift -/

section ChartTraceLift

private def jacFTL (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (r k : Fin 3) (u : Euclid3) : ℝ :=
  Q (e3TL k) r + (match k with
    | 0 => bentSlope ψ 0 u
    | 1 => bentSlope ψ 1 u
    | 2 => 0) * Q (e3TL 2) r

private def jacInvTL (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (k s : Fin 3) (u : Euclid3) : ℝ :=
  match k with
  | 0 => Q (e3TL 0) s
  | 1 => Q (e3TL 1) s
  | 2 => Q (e3TL 2) s - Q (e3TL 0) s * bentSlope ψ 0 u - Q (e3TL 1) s * bentSlope ψ 1 u

private lemma q_symm_entry_tl (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (m k : Fin 3) :
    (Q.symm (e3TL k)) m = Q (e3TL m) k := by
  have h1 := Q.inner_map_eq_flip (e3TL m) (e3TL k)
  have hL : inner ℝ (Q (e3TL m)) (e3TL k) = Q (e3TL m) k := by
    simpa [e3TL] using EuclideanSpace.inner_single_right k (1 : ℝ) (Q (e3TL m))
  have hR : inner ℝ (e3TL m) (Q.symm (e3TL k)) = (Q.symm (e3TL k)) m := by
    simpa [e3TL] using EuclideanSpace.inner_single_left m (1 : ℝ) (Q.symm (e3TL k))
  linarith

private lemma q_row_orth_tl (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (r s : Fin 3) :
    ∑ m : Fin 3, Q (e3TL m) r * Q (e3TL m) s = if r = s then 1 else 0 := by
  have hq (m k : Fin 3) : Q (e3TL m) k = (Q.symm (e3TL k)) m := (q_symm_entry_tl Q m k).symm
  simp_rw [hq]
  have hinner := Q.symm.inner_map_map (e3TL r) (e3TL s)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct] at hinner
  have hR : ∑ m : Fin 3, star (e3TL s m) * e3TL r m = if r = s then 1 else 0 := by
    rw [Finset.sum_eq_single r]
    · by_cases hrs : r = s <;> simp [e3TL, hrs]
    · intro i _ hi; simp [e3TL, hi]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  simpa [mul_comm] using hinner.trans hR

private lemma jacF_mul_jacInv_sum_tl (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (r s : Fin 3) (u : Euclid3) :
    ∑ k : Fin 3, jacFTL Q ψ r k u * jacInvTL Q ψ k s u = if r = s then 1 else 0 := by
  have h1 : ∑ k : Fin 3, jacFTL Q ψ r k u * jacInvTL Q ψ k s u =
      ∑ m : Fin 3, Q (e3TL m) r * Q (e3TL m) s := by
    simp only [Fin.sum_univ_three, jacFTL, jacInvTL]; ring
  rw [h1, q_row_orth_tl]

private lemma fderiv_chartFinv_entry_tl (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (x : Euclid3) (k s : Fin 3) :
    ((fderiv ℝ (chartFinv z Q ψ) x) (e3TL s)) k = jacInvTL Q ψ k s (chartFinv z Q ψ x) := by
  rw [fderiv_chartFinv_e3 z Q hψ_cd x s]
  fin_cases k
  · simp [jacInvTL, q_symm_entry_tl, e3TL]
  · simp [jacInvTL, q_symm_entry_tl, e3TL]
  · simp [jacInvTL, q_symm_entry_tl, e3TL]; ring

private lemma jacInvTL_cont_and_bd (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1) (k s : Fin 3) :
    Continuous (jacInvTL Q ψ k s) ∧ ∀ u, |jacInvTL Q ψ k s u| ≤ 3 := by
  have hcont_slope (α : Fin 2) : Continuous (bentSlope ψ α) :=
    ((hψ_cd.continuous_fderiv one_ne_zero).comp
      ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap).continuous).clm_apply
      continuous_const
  refine ⟨?_, fun u ↦ ?_⟩
  · fin_cases k
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_const.sub (continuous_const.mul (hcont_slope 0))).sub
        (continuous_const.mul (hcont_slope 1))
  · fin_cases k
    · exact (abs_q_entry_le_one Q 0 s).trans (by norm_num)
    · exact (abs_q_entry_le_one Q 1 s).trans (by norm_num)
    · have ht0 : |Q (e3TL 0) s * bentSlope ψ 0 u| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_q_entry_le_one Q 0 s) (bentSlope_abs_le_bs hDψ_bd 0 u)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have ht1 : |Q (e3TL 1) s * bentSlope ψ 1 u| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_q_entry_le_one Q 1 s) (bentSlope_abs_le_bs hDψ_bd 1 u)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h2 := abs_q_entry_le_one Q 2 s
      change |Q (e3TL 2) s - Q (e3TL 0) s * bentSlope ψ 0 u -
        Q (e3TL 1) s * bentSlope ψ 1 u| ≤ 3
      calc |Q (e3TL 2) s - Q (e3TL 0) s * bentSlope ψ 0 u - Q (e3TL 1) s * bentSlope ψ 1 u|
          ≤ |Q (e3TL 2) s - Q (e3TL 0) s * bentSlope ψ 0 u| +
              |Q (e3TL 1) s * bentSlope ψ 1 u| := abs_sub _ _
        _ ≤ |Q (e3TL 2) s| + |Q (e3TL 0) s * bentSlope ψ 0 u| +
              |Q (e3TL 1) s * bentSlope ψ 1 u| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ 1 + 1 + 1 := add_le_add (add_le_add h2 ht0) ht1
        _ = 3 := by norm_num

private lemma chartPush_vec_eq_tl (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (w : Euclid3 → Vec3C) (x : Euclid3) (j : Fin 3) :
    w x j = ∑ m : Fin 3, (Q (e3TL m) j : ℂ) *
      chartPullVec z Q ψ w (chartFinv z Q ψ x) m := by
  have hre : ∑ m : Fin 3, (Q (e3TL m) j : ℂ) *
      chartPullVec z Q ψ w (chartFinv z Q ψ x) m =
      ∑ i : Fin 3, (((∑ m : Fin 3, Q (e3TL m) j * Q (e3TL m) i : ℝ) : ℂ) * w x i) := by
    simp only [chartPullVec_apply, chartF_chartFinv, Fin.sum_univ_three]
    push_cast; ring
  rw [hre, Finset.sum_eq_single j]
  · simp [q_row_orth_tl]
  · intro i _ hij; simp [q_row_orth_tl, Ne.symm hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma chartPush_grad_eq_tl (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (Dw : Euclid3 → Mat3C) (x : Euclid3) (j s : Fin 3) :
    Dw x (j, s) = ∑ m : Fin 3, ∑ k : Fin 3, (Q (e3TL m) j : ℂ) *
      (jacInvTL Q ψ k s (chartFinv z Q ψ x) : ℂ) *
      chartPullGrad z Q ψ Dw (chartFinv z Q ψ x) (m, k) := by
  set y := chartFinv z Q ψ x
  have hre : ∑ m : Fin 3, ∑ k : Fin 3, (Q (e3TL m) j : ℂ) * (jacInvTL Q ψ k s y : ℂ) *
      chartPullGrad z Q ψ Dw y (m, k) =
      ∑ i : Fin 3, ∑ r : Fin 3,
        (((∑ m : Fin 3, Q (e3TL m) j * Q (e3TL m) i : ℝ) : ℂ) *
          ((∑ k : Fin 3, jacFTL Q ψ r k y * jacInvTL Q ψ k s y : ℝ) : ℂ) * Dw x (i, r)) := by
    have hpull (m k : Fin 3) :
        chartPullGrad z Q ψ Dw y (m, k) =
          ∑ i : Fin 3, ∑ r : Fin 3, (Q (e3TL m) i : ℂ) * (jacFTL Q ψ r k y : ℂ) * Dw x (i, r) := by
      fin_cases k <;> simp [chartPullGrad_apply, chartF_chartFinv, jacFTL, e3TL, y]
    simp_rw [hpull]
    have hstep (m : Fin 3) :
        ∑ k : Fin 3, (Q (e3TL m) j : ℂ) * (jacInvTL Q ψ k s y : ℂ) *
          (∑ i : Fin 3, ∑ r : Fin 3,
            (Q (e3TL m) i : ℂ) * (jacFTL Q ψ r k y : ℂ) * Dw x (i, r)) =
        ∑ i : Fin 3, ∑ r : Fin 3,
          (Q (e3TL m) j : ℂ) * (Q (e3TL m) i : ℂ) *
            ((∑ k : Fin 3, jacFTL Q ψ r k y * jacInvTL Q ψ k s y : ℝ) : ℂ) * Dw x (i, r) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Fin.sum_univ_three]; push_cast; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Fin.sum_univ_three]; push_cast; ring
  rw [hre, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single s]
    · simp [q_row_orth_tl, jacF_mul_jacInv_sum_tl]
    · intro r _ hrs; simp [jacF_mul_jacInv_sum_tl, hrs]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  · intro i _ hij; simp [q_row_orth_tl, Ne.symm hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma contDiff_chartFinv_tl (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (chartFinv z Q ψ) := by
  have hlin : ContDiff ℝ 1 (fun x : Euclid3 ↦ Q.symm (x - z)) :=
    Q.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have htan : ContDiff ℝ 1 (fun x : Euclid3 ↦ tangentialCoord (Q.symm (x - z))) :=
    ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap).contDiff.comp hlin
  exact hlin.sub ((hψ_cd.comp htan).smul contDiff_const)

private lemma memLp_and_lpNorm_push_mul_tl {D : Set Euclid3} (hD : IsOpen D) {r C : ℝ}
    (hC : 0 ≤ C) {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ)
    {a : Euclid3 → ℝ} (ha_m : AEStronglyMeasurable a (volume.restrict D))
    (ha_bd : ∀ x, |a x| ≤ C) (ha0 : ∀ x, x ∉ K → a x = 0)
    {g : Euclid3 → ℂ} (hg : MemLp g (ENNReal.ofReal r) (volume.restrict halfSpace3)) :
    MemLp (fun x ↦ (a x : ℂ) * g (chartFinv z Q ψ x)) (ENNReal.ofReal r) (volume.restrict D) ∧
      lpNorm (fun x ↦ (a x : ℂ) * g (chartFinv z Q ψ x)) (ENNReal.ofReal r) (volume.restrict D) ≤
        C * lpNorm g (ENNReal.ofReal r) (volume.restrict halfSpace3) := by
  have hFinv_mp := measurePreserving_chartFinv z Q hψ_cd
  have hg_ind : MemLp (halfSpace3.indicator g) (pQTL r) volume :=
    (memLp_indicator_iff_restrict isOpen_halfSpace3.measurableSet.nullMeasurableSet).mpr hg
  let G : Euclid3 → ℂ := (halfSpace3.indicator g) ∘ chartFinv z Q ψ
  have hG : MemLp G (pQTL r) volume := hg_ind.comp_measurePreserving hFinv_mp
  have hG_norm : eLpNorm G (pQTL r) volume = eLpNorm g (pQTL r) μHsTL := by
    rw [eLpNorm_comp_measurePreserving hg_ind.aestronglyMeasurable hFinv_mp,
      eLpNorm_indicator_eq_eLpNorm_restrict isOpen_halfSpace3.measurableSet.nullMeasurableSet]
  have hae_eq : (fun x ↦ (a x : ℂ) * g (chartFinv z Q ψ x)) =ᵐ[volume.restrict D]
      fun x ↦ (a x : ℂ) * G x :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hxD ↦ by
      by_cases hxK : x ∈ K
      · have hball : chartF z Q ψ (chartFinv z Q ψ x) ∈ ball z ρ := by
          rw [chartF_chartFinv]; exact hK_sub hxK
        have hhs : chartFinv z Q ψ x ∈ halfSpace3 := by
          have hm := (chartF_mem_iff_halfSpace3 hmatch hball).mp
          rw [chartF_chartFinv] at hm; exact hm hxD
        simp [G, hhs]
      · simp [ha0 x hxK])
  have hsm_aG : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * G x) (volume.restrict D) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable ha_m).mul
      (hG.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * g (chartFinv z Q ψ x))
      (volume.restrict D) := hsm_aG.congr hae_eq.symm
  have hpt : ∀ᵐ x ∂volume.restrict D,
      ‖(a x : ℂ) * g (chartFinv z Q ψ x)‖ ≤ ‖C • G x‖ := by
    filter_upwards [hae_eq] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (ha_bd x) (norm_nonneg _)
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * g (chartFinv z Q ψ x)) (pQTL r) (volume.restrict D) ≤
      ENNReal.ofReal C * eLpNorm g (pQTL r) μHsTL := by
    calc eLpNorm (fun x ↦ (a x : ℂ) * g (chartFinv z Q ψ x)) (pQTL r) (volume.restrict D)
        ≤ eLpNorm (fun x ↦ C • G x) (pQTL r) (volume.restrict D) :=
          eLpNorm_mono_ae hsm hpt
      _ ≤ eLpNorm (fun x ↦ C • G x) (pQTL r) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ENNReal.ofReal C * eLpNorm G (pQTL r) volume := by
          rw [show (fun x ↦ C • G x) = C • G from rfl, eLpNorm_const_smul,
            Real.eNorm_eq_ofReal hC]
      _ = ENNReal.ofReal C * eLpNorm g (pQTL r) μHsTL := by rw [hG_norm]
  refine ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top), ?_⟩
  rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hle

private lemma test_memLp_and_grad_hs_tl {U : Set Euclid3} {r : ℝ} {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn U Φ) :
    MemLp Φ (pQTL r) μHsTL ∧ MemLp (classicalGradVec3C Φ) (pQTL r) μHsTL := by
  refine ⟨memLp_toLp fun m ↦ ?_, memLp_toLp fun mk ↦ ?_⟩
  · have hre := ((hΦ m).1.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      (hΦ m).1.1 (p := pQTL r)).restrict halfSpace3
    have him := ((hΦ m).2.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      (hΦ m).2.1 (p := pQTL r)).restrict halfSpace3
    exact ((Complex.ofRealCLM.comp_memLp' hre).add
      ((Complex.ofRealCLM.comp_memLp' him).const_mul Complex.I)).ae_eq
      (Eventually.of_forall fun y ↦ by
        change ((Φ y m).re : ℂ) + Complex.I * ((Φ y m).im : ℂ) = Φ y m
        rw [mul_comm, Complex.re_add_im])
  · have hd1 := (hΦ mk.1).1.partialDerivReal mk.2
    have hd2 := (hΦ mk.1).2.partialDerivReal mk.2
    have hre := (hd1.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      hd1.1 (p := pQTL r)).restrict halfSpace3
    have him := (hd2.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      hd2.1 (p := pQTL r)).restrict halfSpace3
    exact (Complex.ofRealCLM.comp_memLp' hre).add
      ((Complex.ofRealCLM.comp_memLp' him).const_mul Complex.I)

private lemma push_smooth_hasWeakGrad_tl {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    {θ : Euclid3 → ℝ} (hθ_cd : ContDiff ℝ ∞ θ)
    {U : Set Euclid3} {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn U Φ) :
    let P : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
      ∑ m : Fin 3, (Q (e3TL m) j : ℂ) * Φ (chartFinv z Q ψ x) m
    let Ψ : Euclid3 → Vec3C := fun x ↦ (θ x : ℂ) • P x
    let DΨ : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun js : Fin 3 × Fin 3 ↦
      (θ x : ℂ) * (∑ m : Fin 3, ∑ k : Fin 3, (Q (e3TL m) js.1 : ℂ) *
        (jacInvTL Q ψ k js.2 (chartFinv z Q ψ x) : ℂ) *
        classicalGradVec3C Φ (chartFinv z Q ψ x) (m, k)) +
      (partialDerivReal js.2 θ x : ℂ) * P x js.1
    HasWeakSpatialGradVec D Ψ DΨ := by
  intro P Ψ DΨ
  have hFinv_cd := contDiff_chartFinv_tl z Q hψ_cd
  have hΦ_cd (m : Fin 3) : ContDiff ℝ ∞ (fun y : Euclid3 ↦ Φ y m) := by
    have heq : (fun y : Euclid3 ↦ Φ y m) =
        fun y ↦ Complex.ofRealCLM ((Φ y m).re) + Complex.I • Complex.ofRealCLM ((Φ y m).im) := by
      ext y
      simp only [Complex.ofRealCLM_apply, smul_eq_mul]
      rw [mul_comm]; exact (Complex.re_add_im _).symm
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (hΦ m).1.2.1).add
      ((Complex.ofRealCLM.contDiff.comp (hΦ m).2.2.1).const_smul Complex.I)
  have hΦ_fderiv (m : Fin 3) (y : Euclid3) (k : Fin 3) :
      fderiv ℝ (fun u : Euclid3 ↦ Φ u m) y (e3TL k) = classicalGradVec3C Φ y (m, k) := by
    have hre := ((hΦ m).1.2.1.differentiable (by simp) y).hasFDerivAt
    have him := ((hΦ m).2.2.1.differentiable (by simp) y).hasFDerivAt
    have hcomb : HasFDerivAt (fun u : Euclid3 ↦ Φ u m)
        (Complex.ofRealCLM.comp (fderiv ℝ (fun u ↦ (Φ u m).re) y) +
          Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun u ↦ (Φ u m).im) y))) y := by
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y hre).add
        ((Complex.ofRealCLM.hasFDerivAt.comp y him).const_smul Complex.I)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul]
      rw [mul_comm]; exact (Complex.re_add_im _).symm
    rw [hcomb.fderiv]
    simp [classicalGradVec3C_apply, partialDerivReal_apply, e3TL]
  have hcomp_cd (m : Fin 3) : ContDiff ℝ 1 (fun x : Euclid3 ↦ Φ (chartFinv z Q ψ x) m) :=
    ((hΦ_cd m).of_le (by simp)).comp hFinv_cd
  have hcomp_fderiv (m : Fin 3) (x : Euclid3) (s : Fin 3) :
      fderiv ℝ (fun x' : Euclid3 ↦ Φ (chartFinv z Q ψ x') m) x (e3TL s) =
        ∑ k : Fin 3, (jacInvTL Q ψ k s (chartFinv z Q ψ x) : ℂ) *
          classicalGradVec3C Φ (chartFinv z Q ψ x) (m, k) := by
    have hfd : HasFDerivAt (fun x' : Euclid3 ↦ Φ (chartFinv z Q ψ x') m)
        ((fderiv ℝ (fun u ↦ Φ u m) (chartFinv z Q ψ x)).comp (fderiv ℝ (chartFinv z Q ψ) x)) x :=
      (((hΦ_cd m).differentiable (by simp) _).hasFDerivAt).comp x
        ((hFinv_cd.differentiable one_ne_zero x).hasFDerivAt)
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
    set v := (fderiv ℝ (chartFinv z Q ψ) x) (e3TL s)
    have hv : v = ∑ k : Fin 3, v k • e3TL k := by
      ext i; simp only [Fin.sum_univ_three]; fin_cases i <;> simp [e3TL]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Complex.real_smul, hΦ_fderiv m _ k, fderiv_chartFinv_entry_tl z Q hψ_cd x k s]
  intro j
  have hP_cd : ContDiff ℝ 1 (fun x : Euclid3 ↦ P x j) := by
    change ContDiff ℝ 1 fun x ↦ ∑ m : Fin 3, (Q (e3TL m) j : ℂ) * Φ (chartFinv z Q ψ x) m
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul (hcomp_cd m)
  have hθC_cd : ContDiff ℝ 1 (fun x : Euclid3 ↦ (θ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hθ_cd.of_le (by simp))
  have hΨ_cd : ContDiff ℝ 1 (fun x : Euclid3 ↦ Ψ x j) := hθC_cd.mul hP_cd
  have hwk_j := hasWeakGradScalarOn_of_hasWeakFDerivOn hD
    (hasWeakFDerivOn_of_differentiableOn
      ((hΨ_cd.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn hD.measurableSet)
      fun x _ ↦ hΨ_cd.differentiable one_ne_zero x)
  have hval (x : Euclid3) (s : Fin 3) :
      fderiv ℝ (fun x' : Euclid3 ↦ Ψ x' j) x (e3TL s) = DΨ x (j, s) := by
    have hP_fd : HasFDerivAt (fun x' : Euclid3 ↦ P x' j)
        (∑ m : Fin 3, (Q (e3TL m) j : ℂ) •
          fderiv ℝ (fun x' : Euclid3 ↦ Φ (chartFinv z Q ψ x') m) x) x := by
      change HasFDerivAt (fun x' : Euclid3 ↦ ∑ m : Fin 3, (Q (e3TL m) j : ℂ) *
        Φ (chartFinv z Q ψ x') m) _ x
      exact HasFDerivAt.fun_sum fun m _ ↦
        ((hcomp_cd m).differentiable one_ne_zero x).hasFDerivAt.const_mul (Q (e3TL m) j : ℂ)
    have hθC_fd : HasFDerivAt (fun x' : Euclid3 ↦ (θ x' : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ θ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x ((hθ_cd.differentiable (by simp) x).hasFDerivAt)
    have hΨ_fd := hθC_fd.mul hP_fd
    have hΨ_eq : (fun x' : Euclid3 ↦ Ψ x' j) =
        (fun x' : Euclid3 ↦ (θ x' : ℂ)) * (fun x' : Euclid3 ↦ P x' j) := by
      ext x'; simp [Ψ]
    rw [hΨ_eq, hΨ_fd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
      Finset.sum_apply, Complex.ofRealCLM_apply, smul_eq_mul, ← partialDerivReal_apply,
      hcomp_fderiv]
    dsimp only [DΨ]
    simp_rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  intro s
  exact (hwk_j s).congr_ae EventuallyEq.rfl (Eventually.of_forall fun x ↦ hval x s)

/-- Pushforward of zero Dirichlet trace from the flattened half-space $\mathbb{R}^3_+$ back to a
bounded open domain $D \subseteq B(0, R)$ across a $C^1$ boundary-flattening chart
`chartF z Q ψ`. -/
theorem hasZeroDirichletTraceOn_of_chartPull_zeroTrace {D : Set Euclid3} {R r : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hr : 1 < r)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D (locVec η u) (locGrad η u Du))
    (hu : MemLp (locVec η u) (ENNReal.ofReal r) (volume.restrict D))
    (hDu : MemLp (locGrad η u Du) (ENNReal.ofReal r) (volume.restrict D))
    (htrace : HasZeroDirichletTraceOn halfSpace3 r
      (chartPullVec z Q ψ (locVec η u)) (chartPullGrad z Q ψ (locGrad η u Du))) :
    HasZeroDirichletTraceOn D r (locVec η u) (locGrad η u Du) := by
  set w := locVec η u
  set Dw := locGrad η u Du
  set v := chartPullVec z Q ψ w
  set Dv := chartPullGrad z Q ψ Dw
  set K := tsupport η
  have hK_sub : K ⊆ ball z (ρ / 2) := hη.2.2
  have hK_rho : K ⊆ ball z ρ := hK_sub.trans (ball_subset_ball (by linarith))
  have hw0 (x : Euclid3) (hx : x ∉ K) : w x = 0 :=
    (loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (Du := Du) (D2u := 0)
      (pi := 0) (Dpi := 0) hx).1
  have hDw0 (x : Euclid3) (hx : x ∉ K) : Dw x = 0 :=
    (loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (Du := Du) (D2u := 0)
      (pi := 0) (Dpi := 0) hx).2.1
  have hv_mem : MemLp v (pQTL r) μHsTL :=
    (pullVec_memLp_and_norm hD hr hψ_cd hmatch hK_rho hu hw0).1
  have hDv_mem : MemLp Dv (pQTL r) μHsTL :=
    pullGrad_memLp hD hψ_cd hDψ_bd hmatch hK_rho hDu hDw0
  -- Step 1: Cutoff `χ` on `halfSpace3` capturing the compact support of `(v, Dv)`
  let R_hs : ℝ := 2 * (‖chartFinv z Q ψ z‖ + ρ + 1)
  have hR_hs_pos : 0 < R_hs := by positivity
  have hv_supp (y : Euclid3) (hy : y ∉ ball (0 : Euclid3) (R_hs / 2)) :
      v y = 0 ∧ Dv y = 0 := by
    have hnotK : chartF z Q ψ y ∉ K :=
      chartF_support_in_ball z Q hψ_cd hDψ_bd hK_sub (by
        simpa [R_hs] using hy)
    exact ⟨by ext m; simp [v, chartPullVec_apply, hw0 _ hnotK],
      by ext mk; simp [Dv, chartPullGrad_apply, hDw0 _ hnotK]⟩
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
    (isCompact_closedBall (0 : Euclid3) (R_hs / 2)).exists_contDiff_cutoff
      (U := ball (0 : Euclid3) R_hs) isOpen_ball (closedBall_subset_ball (by linarith))
  have hχ_supp : IsSmoothCompactSupportedOn (ball (0 : Euclid3) R_hs) χ :=
    ⟨hχ_cpt, hχ_cd, hχ_ts⟩
  have hχ_on_ball (y : Euclid3) (hy : y ∈ ball (0 : Euclid3) (R_hs / 2)) :
      χ y = 1 ∧ ∀ k : Fin 3, partialDerivReal k χ y = 0 := by
    refine ⟨interior_subset (hχ_one (ball_subset_closedBall hy)), fun k ↦ ?_⟩
    have hev : χ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun y' hy' ↦
        interior_subset (hχ_one (ball_subset_closedBall hy'))
    rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp
  obtain ⟨Φseq, hΦ, htend_tr⟩ := (htrace R_hs hR_hs_pos).2.2 χ hχ_supp
  -- Upgrade convergence from `truncatedDomain halfSpace3 R_hs` to all of `halfSpace3`
  have hχv_eq (n : ℕ) : (fun y ↦ (χ y : ℂ) • v y - Φseq n y) = fun y ↦ v y - Φseq n y := by
    ext y m
    by_cases hy : y ∈ ball (0 : Euclid3) (R_hs / 2)
    · simp [(hχ_on_ball y hy).1]
    · simp [(hv_supp y hy).1]
  have hχDv_eq (n : ℕ) :
      (fun y ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        v y p.1 * (partialDerivReal p.2 χ y : ℂ) + (χ y : ℂ) * Dv y p -
          classicalGradVec3C (Φseq n) y p) =
      fun y ↦ Dv y - classicalGradVec3C (Φseq n) y := by
    ext y p
    by_cases hy : y ∈ ball (0 : Euclid3) (R_hs / 2)
    · dsimp only
      rw [(hχ_on_ball y hy).1, (hχ_on_ball y hy).2 p.2]; simp
    · simp [(hv_supp y hy).1, (hv_supp y hy).2]
  have hΦ_zero_out (n : ℕ) (y : Euclid3) (hy : y ∉ truncatedDomain halfSpace3 R_hs) :
      Φseq n y = 0 ∧ classicalGradVec3C (Φseq n) y = 0 := by
    refine ⟨?_, ?_⟩
    · ext m
      have hre : (Φseq n y m).re = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun u ↦ (Φseq n u m).re) fun hm ↦
          hy ((hΦ n m).1.2.2 hm)
      have him : (Φseq n y m).im = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun u ↦ (Φseq n u m).im) fun hm ↦
          hy ((hΦ n m).2.2.2 hm)
      exact Complex.ext hre him
    · ext mk
      have hre : partialDerivReal mk.2 (fun u ↦ (Φseq n u mk.1).re) y = 0 :=
        image_eq_zero_of_notMem_tsupport (f := partialDerivReal mk.2 fun u ↦ (Φseq n u mk.1).re)
          fun hm ↦ hy (((hΦ n mk.1).1.partialDerivReal mk.2).2.2 hm)
      have him : partialDerivReal mk.2 (fun u ↦ (Φseq n u mk.1).im) y = 0 :=
        image_eq_zero_of_notMem_tsupport (f := partialDerivReal mk.2 fun u ↦ (Φseq n u mk.1).im)
          fun hm ↦ hy (((hΦ n mk.1).2.partialDerivReal mk.2).2.2 hm)
      rw [classicalGradVec3C_apply, hre, him]; simp
  have hnorm_v_eq (n : ℕ) :
      lpNorm (fun y ↦ Φseq n y - v y) (pQTL r) μHsTL =
        lpNorm (fun y ↦ v y - Φseq n y) (pQTL r)
          (volume.restrict (truncatedDomain halfSpace3 R_hs)) := by
    have hneg : lpNorm (fun y ↦ Φseq n y - v y) (pQTL r) μHsTL =
        lpNorm (fun y ↦ v y - Φseq n y) (pQTL r) μHsTL := by
      have heq : (fun y ↦ Φseq n y - v y) = -(fun y ↦ v y - Φseq n y) := by
        ext y; simp [neg_sub]
      rw [heq, lpNorm, lpNorm, eLpNorm_neg]
    rw [hneg, lpNorm, lpNorm,
      ← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_halfSpace3.measurableSet.nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict
        (isOpen_truncatedDomain isOpen_halfSpace3 R_hs).measurableSet.nullMeasurableSet]
    congr 2; ext y
    by_cases hy : y ∈ truncatedDomain halfSpace3 R_hs
    · simp [hy, (mem_truncatedDomain.mp hy).1]
    · by_cases hhs : y ∈ halfSpace3
      · have hnotb : y ∉ ball (0 : Euclid3) (R_hs / 2) := fun hb ↦
          hy (mem_truncatedDomain.mpr ⟨hhs,
            mem_ball_zero_iff.mp (ball_subset_ball (by linarith : R_hs / 2 ≤ R_hs) hb)⟩)
        simp [hy, hhs, (hv_supp y hnotb).1, (hΦ_zero_out n y hy).1]
      · simp [hy, hhs]
  have hnorm_Dv_eq (n : ℕ) :
      lpNorm (fun y ↦ classicalGradVec3C (Φseq n) y - Dv y) (pQTL r) μHsTL =
        lpNorm (fun y ↦ Dv y - classicalGradVec3C (Φseq n) y) (pQTL r)
          (volume.restrict (truncatedDomain halfSpace3 R_hs)) := by
    have hneg : lpNorm (fun y ↦ classicalGradVec3C (Φseq n) y - Dv y) (pQTL r) μHsTL =
        lpNorm (fun y ↦ Dv y - classicalGradVec3C (Φseq n) y) (pQTL r) μHsTL := by
      have heq : (fun y ↦ classicalGradVec3C (Φseq n) y - Dv y) =
          -(fun y ↦ Dv y - classicalGradVec3C (Φseq n) y) := by
        ext y; simp [neg_sub]
      rw [heq, lpNorm, lpNorm, eLpNorm_neg]
    rw [hneg, lpNorm, lpNorm,
      ← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_halfSpace3.measurableSet.nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict
        (isOpen_truncatedDomain isOpen_halfSpace3 R_hs).measurableSet.nullMeasurableSet]
    congr 2; ext y
    by_cases hy : y ∈ truncatedDomain halfSpace3 R_hs
    · simp [hy, (mem_truncatedDomain.mp hy).1]
    · by_cases hhs : y ∈ halfSpace3
      · have hnotb : y ∉ ball (0 : Euclid3) (R_hs / 2) := fun hb ↦
          hy (mem_truncatedDomain.mpr ⟨hhs,
            mem_ball_zero_iff.mp (ball_subset_ball (by linarith : R_hs / 2 ≤ R_hs) hb)⟩)
        simp [hy, hhs, (hv_supp y hnotb).2, (hΦ_zero_out n y hy).2]
      · simp [hy, hhs]
  have htend_sob : Tendsto (fun n ↦ sobolevW1qNormOn r (truncatedDomain halfSpace3 R_hs)
      (fun y ↦ v y - Φseq n y) (fun y ↦ Dv y - classicalGradVec3C (Φseq n) y)) atTop (𝓝 0) :=
    htend_tr.congr fun n ↦ by rw [hχv_eq n, hχDv_eq n]
  have htend_v : Tendsto (fun n ↦ lpNorm (fun y ↦ Φseq n y - v y) (pQTL r) μHsTL) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
      rw [hnorm_v_eq n, sobolevW1qNormOn_def]
      linarith [lpNorm_nonneg (f := fun y ↦ Dv y - classicalGradVec3C (Φseq n) y)
        (p := pQTL r) (μ := volume.restrict (truncatedDomain halfSpace3 R_hs))]) htend_sob
  have htend_Dv : Tendsto (fun n ↦ lpNorm (fun y ↦ classicalGradVec3C (Φseq n) y - Dv y)
      (pQTL r) μHsTL) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ by
      rw [hnorm_Dv_eq n, sobolevW1qNormOn_def]
      linarith [lpNorm_nonneg (f := fun y ↦ v y - Φseq n y)
        (p := pQTL r) (μ := volume.restrict (truncatedDomain halfSpace3 R_hs))]) htend_sob
  -- Step 2: Cutoff `θ` on `ball z (3 * ρ / 4)` and pushed-forward approximants `(Ψseq n, DΨseq n)`
  obtain ⟨θ, hθ_cd, _, hθ_one, hθ_cpt, hθ_ts⟩ :=
    (isCompact_closedBall z (ρ / 2)).exists_contDiff_cutoff (U := ball z (3 * ρ / 4))
      isOpen_ball (closedBall_subset_ball (by linarith))
  have hθ_u : IsSmoothCompactSupportedOn Set.univ θ := ⟨hθ_cpt, hθ_cd, subset_univ _⟩
  obtain ⟨Bθ, hBθ_pos, hBθ0, hBθ1, _, _⟩ := smooth_lipschitz_bound hθ_u
  have hts_rho : tsupport θ ⊆ ball z ρ := hθ_ts.trans (ball_subset_ball (by linarith))
  have hθ_on_K (x : Euclid3) (hx : x ∈ K) :
      θ x = 1 ∧ ∀ s : Fin 3, partialDerivReal s θ x = 0 := by
    have hball : x ∈ ball z (ρ / 2) := hK_sub hx
    refine ⟨interior_subset (hθ_one (ball_subset_closedBall hball)), fun s ↦ ?_⟩
    have hev : θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hball) fun y hy ↦
        interior_subset (hθ_one (ball_subset_closedBall hy))
    rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp
  let Pseq (n : ℕ) (x : Euclid3) : Vec3C := WithLp.toLp 2 fun j : Fin 3 ↦
    ∑ m : Fin 3, (Q (e3TL m) j : ℂ) * Φseq n (chartFinv z Q ψ x) m
  let Ψseq (n : ℕ) (x : Euclid3) : Vec3C := (θ x : ℂ) • Pseq n x
  let DΨseq (n : ℕ) (x : Euclid3) : Mat3C := WithLp.toLp 2 fun js : Fin 3 × Fin 3 ↦
    (θ x : ℂ) * (∑ m : Fin 3, ∑ k : Fin 3, (Q (e3TL m) js.1 : ℂ) *
      (jacInvTL Q ψ k js.2 (chartFinv z Q ψ x) : ℂ) *
      classicalGradVec3C (Φseq n) (chartFinv z Q ψ x) (m, k)) +
    (partialDerivReal js.2 θ x : ℂ) * Pseq n x js.1
  -- Reusable pushforward bounds for any `g : Euclid3 → Vec3C` and `Dg : Euclid3 → Mat3C`
  have hpush_vec (g : Euclid3 → Vec3C) (hg : MemLp g (pQTL r) μHsTL) :
      let F : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        (θ x : ℂ) * ∑ m : Fin 3, (Q (e3TL m) j : ℂ) * g (chartFinv z Q ψ x) m
      MemLp F (pQTL r) (volume.restrict D) ∧
        lpNorm F (pQTL r) (volume.restrict D) ≤ 9 * Bθ * lpNorm g (pQTL r) μHsTL := by
    intro F
    have hcomp (j : Fin 3) :
        MemLp (fun x ↦ F x j) (pQTL r) (volume.restrict D) ∧
          lpNorm (fun x ↦ F x j) (pQTL r) (volume.restrict D) ≤
            3 * Bθ * lpNorm g (pQTL r) μHsTL := by
      have hterm (m : Fin 3) := memLp_and_lpNorm_push_mul_tl hD hBθ_pos.le hψ_cd hmatch hts_rho
        (a := fun x ↦ θ x * Q (e3TL m) j)
        (hθ_cd.continuous.mul continuous_const).aestronglyMeasurable
        (fun x ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hBθ0 x) (abs_q_entry_le_one Q m j) (abs_nonneg _) hBθ_pos.le).trans_eq
            (mul_one Bθ))
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
        (memLp_coord_bs hg m)
      have heq : (fun x ↦ F x j) =
          fun x ↦ ∑ m : Fin 3, ((θ x * Q (e3TL m) j : ℝ) : ℂ) * g (chartFinv z Q ψ x) m := by
        ext x; simp only [F, Finset.mul_sum, Complex.ofReal_mul]; ring_nf
      rw [heq]
      refine ⟨memLp_finsetSum Finset.univ fun m _ ↦ (hterm m).1,
        (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr.le)
          fun m ↦ (hterm m).1).trans ?_⟩
      have hm (m : Fin 3) :
          lpNorm (fun x ↦ ((θ x * Q (e3TL m) j : ℝ) : ℂ) * g (chartFinv z Q ψ x) m) (pQTL r)
            (volume.restrict D) ≤ Bθ * lpNorm g (pQTL r) μHsTL :=
        (hterm m).2.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hg m) hBθ_pos.le)
      exact (Finset.sum_le_sum fun m _ ↦ hm m).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    refine ⟨memLp_toLp fun j ↦ (hcomp j).1,
      (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr.le)
        fun j ↦ (hcomp j).1).trans ?_⟩
    exact (Finset.sum_le_sum fun j _ ↦ (hcomp j).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hpush_grad (g : Euclid3 → Vec3C) (Dg : Euclid3 → Mat3C)
      (hg : MemLp g (pQTL r) μHsTL) (hDg : MemLp Dg (pQTL r) μHsTL) :
      let H : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun js : Fin 3 × Fin 3 ↦
        (θ x : ℂ) * (∑ m : Fin 3, ∑ k : Fin 3, (Q (e3TL m) js.1 : ℂ) *
          (jacInvTL Q ψ k js.2 (chartFinv z Q ψ x) : ℂ) * Dg (chartFinv z Q ψ x) (m, k)) +
        (partialDerivReal js.2 θ x : ℂ) *
          (∑ m : Fin 3, (Q (e3TL m) js.1 : ℂ) * g (chartFinv z Q ψ x) m)
      MemLp H (pQTL r) (volume.restrict D) ∧
        lpNorm H (pQTL r) (volume.restrict D) ≤
          243 * Bθ * lpNorm Dg (pQTL r) μHsTL + 27 * Bθ * lpNorm g (pQTL r) μHsTL := by
    intro H
    have hcomp (js : Fin 3 × Fin 3) :
        MemLp (fun x ↦ H x js) (pQTL r) (volume.restrict D) ∧
          lpNorm (fun x ↦ H x js) (pQTL r) (volume.restrict D) ≤
            27 * Bθ * lpNorm Dg (pQTL r) μHsTL + 3 * Bθ * lpNorm g (pQTL r) μHsTL := by
      have ht1 (mk : Fin 3 × Fin 3) :=
        memLp_and_lpNorm_push_mul_tl hD (by positivity : 0 ≤ 3 * Bθ) hψ_cd hmatch hts_rho
          (a := fun x ↦ θ x * Q (e3TL mk.1) js.1 * jacInvTL Q ψ mk.2 js.2 (chartFinv z Q ψ x))
          (((hθ_cd.continuous.mul continuous_const).mul
            ((jacInvTL_cont_and_bd Q hψ_cd hDψ_bd mk.2 js.2).1.comp
              (chartFinv_continuous z Q hψ_cd))).aestronglyMeasurable)
          (fun x ↦ by
            rw [abs_mul, abs_mul]
            have h12 : |θ x| * |Q (e3TL mk.1) js.1| ≤ Bθ :=
              (mul_le_mul (hBθ0 x) (abs_q_entry_le_one Q mk.1 js.1) (abs_nonneg _)
                hBθ_pos.le).trans_eq (mul_one Bθ)
            calc |θ x| * |Q (e3TL mk.1) js.1| * |jacInvTL Q ψ mk.2 js.2 (chartFinv z Q ψ x)|
                ≤ Bθ * 3 := mul_le_mul h12
                  ((jacInvTL_cont_and_bd Q hψ_cd hDψ_bd mk.2 js.2).2 _) (abs_nonneg _) hBθ_pos.le
              _ = 3 * Bθ := by ring)
          (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
          (memLp_coord_bs hDg mk)
      have ht2 (m : Fin 3) :=
        memLp_and_lpNorm_push_mul_tl hD hBθ_pos.le hψ_cd hmatch hts_rho
          (a := fun x ↦ partialDerivReal js.2 θ x * Q (e3TL m) js.1)
          ((hθ_u.partialDerivReal js.2).2.1.continuous.mul continuous_const).aestronglyMeasurable
          (fun x ↦ by
            rw [abs_mul]
            exact (mul_le_mul (hBθ1 js.2 x) (abs_q_entry_le_one Q m js.1) (abs_nonneg _)
              hBθ_pos.le).trans_eq (mul_one Bθ))
          (fun x hx ↦ by
            have hd0 : partialDerivReal js.2 θ x = 0 :=
              image_eq_zero_of_notMem_tsupport (f := partialDerivReal js.2 θ) fun hm ↦
                hx (tsupport_partialDerivReal_subset js.2 θ hm)
            rw [hd0, zero_mul])
          (memLp_coord_bs hg m)
      have hS1_mem : MemLp (fun x ↦ ∑ mk : Fin 3 × Fin 3,
          ((θ x * Q (e3TL mk.1) js.1 * jacInvTL Q ψ mk.2 js.2 (chartFinv z Q ψ x) : ℝ) : ℂ) *
            Dg (chartFinv z Q ψ x) mk) (pQTL r) (volume.restrict D) :=
        memLp_finsetSum Finset.univ fun mk _ ↦ (ht1 mk).1
      have hS2_mem : MemLp (fun x ↦ ∑ m : Fin 3,
          ((partialDerivReal js.2 θ x * Q (e3TL m) js.1 : ℝ) : ℂ) *
            g (chartFinv z Q ψ x) m) (pQTL r) (volume.restrict D) :=
        memLp_finsetSum Finset.univ fun m _ ↦ (ht2 m).1
      have heq : (fun x ↦ H x js) =
          (fun x ↦ ∑ mk : Fin 3 × Fin 3,
            ((θ x * Q (e3TL mk.1) js.1 * jacInvTL Q ψ mk.2 js.2 (chartFinv z Q ψ x) : ℝ) : ℂ) *
              Dg (chartFinv z Q ψ x) mk) +
          (fun x ↦ ∑ m : Fin 3,
            ((partialDerivReal js.2 θ x * Q (e3TL m) js.1 : ℝ) : ℂ) *
              g (chartFinv z Q ψ x) m) := by
        ext x
        simp only [H, Pi.add_apply, Fintype.sum_prod_type, Finset.mul_sum, Complex.ofReal_mul]
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        · refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [heq]
      refine ⟨hS1_mem.add hS2_mem, (lpNorm_add_le_bs hr hS1_mem hS2_mem).trans (add_le_add ?_ ?_)⟩
      · refine (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr.le)
          fun mk ↦ (ht1 mk).1).trans ?_
        have hmk (mk : Fin 3 × Fin 3) :
            lpNorm (fun x ↦ ((θ x * Q (e3TL mk.1) js.1 *
                jacInvTL Q ψ mk.2 js.2 (chartFinv z Q ψ x) : ℝ) : ℂ) *
                Dg (chartFinv z Q ψ x) mk) (pQTL r) (volume.restrict D) ≤
              3 * Bθ * lpNorm Dg (pQTL r) μHsTL :=
          (ht1 mk).2.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hDg mk) (by positivity))
        exact (Finset.sum_le_sum fun mk _ ↦ hmk mk).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]; norm_num; ring)
      · refine (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr.le)
          fun m ↦ (ht2 m).1).trans ?_
        have hm (m : Fin 3) :
            lpNorm (fun x ↦ ((partialDerivReal js.2 θ x * Q (e3TL m) js.1 : ℝ) : ℂ) *
                g (chartFinv z Q ψ x) m) (pQTL r) (volume.restrict D) ≤
              Bθ * lpNorm g (pQTL r) μHsTL :=
          (ht2 m).2.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hg m) hBθ_pos.le)
        exact (Finset.sum_le_sum fun m _ ↦ hm m).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    refine ⟨memLp_toLp fun js ↦ (hcomp js).1,
      (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr.le)
        fun js ↦ (hcomp js).1).trans ?_⟩
    exact (Finset.sum_le_sum fun js _ ↦ (hcomp js).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]; norm_num; ring)
  -- Step 3: Each `(Ψseq n, DΨseq n)` has weak gradient, $L^r(D)$ regularity, and zero trace on `D`
  have hΦ_mem (n : ℕ) := test_memLp_and_grad_hs_tl (r := r) (hΦ n)
  have hΨ_grad (n : ℕ) : HasWeakSpatialGradVec D (Ψseq n) (DΨseq n) :=
    push_smooth_hasWeakGrad_tl hD hψ_cd hθ_cd (hΦ n)
  have hΨ_mem (n : ℕ) : MemLp (Ψseq n) (pQTL r) (volume.restrict D) := by
    have h1 := (hpush_vec (Φseq n) (hΦ_mem n).1).1
    refine h1.ae_eq (Eventually.of_forall fun x ↦ ?_)
    ext j; simp [Ψseq, Pseq]
  have hDΨ_mem (n : ℕ) : MemLp (DΨseq n) (pQTL r) (volume.restrict D) :=
    (hpush_grad (Φseq n) (classicalGradVec3C (Φseq n)) (hΦ_mem n).1 (hΦ_mem n).2).1
  have hΨ_tr (n : ℕ) : HasZeroDirichletTraceOn D r (Ψseq n) (DΨseq n) := by
    let Sn : Set Euclid3 := ⋃ m : Fin 3,
      tsupport (fun y ↦ (Φseq n y m).re) ∪ tsupport (fun y ↦ (Φseq n y m).im)
    have hSn_cl : IsClosed Sn :=
      isClosed_iUnion_of_finite fun m ↦ (isClosed_tsupport _).union (isClosed_tsupport _)
    let Kn : Set Euclid3 := tsupport θ ∩ chartFinv z Q ψ ⁻¹' Sn
    have hKn_cpt : IsCompact Kn :=
      hθ_cpt.isCompact.inter_right (hSn_cl.preimage (chartFinv_continuous z Q hψ_cd))
    have hKn_sub : Kn ⊆ D := by
      rintro x ⟨hxθ, hxS⟩
      have hhs : chartFinv z Q ψ x ∈ halfSpace3 := by
        obtain ⟨m, hm⟩ := mem_iUnion.mp hxS
        exact hm.elim (fun h1 ↦ (mem_truncatedDomain.mp ((hΦ n m).1.2.2 h1)).1)
          (fun h2 ↦ (mem_truncatedDomain.mp ((hΦ n m).2.2.2 h2)).1)
      have hball : chartF z Q ψ (chartFinv z Q ψ x) ∈ ball z ρ := by
        rw [chartF_chartFinv]; exact hts_rho hxθ
      have hm := (chartF_mem_iff_halfSpace3 hmatch hball).mpr hhs
      rwa [chartF_chartFinv] at hm
    refine hasZeroDirichletTraceOn_of_compact_vanish hD hR hD_sub hr hKn_cpt hKn_sub
      (hΨ_grad n) (hΨ_mem n) (hDΨ_mem n) fun x hxKn ↦ ?_
    by_cases hxθ : x ∈ tsupport θ
    · have hxS : chartFinv z Q ψ x ∉ Sn := fun h ↦ hxKn ⟨hxθ, h⟩
      ext j
      have hΦ0 (m : Fin 3) : Φseq n (chartFinv z Q ψ x) m = 0 := by
        have hnot : chartFinv z Q ψ x ∉ tsupport (fun y ↦ (Φseq n y m).re) ∪
            tsupport (fun y ↦ (Φseq n y m).im) :=
          fun h ↦ hxS (mem_iUnion.mpr ⟨m, h⟩)
        exact Complex.ext
          (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φseq n y m).re) fun h ↦
            hnot (Or.inl h))
          (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φseq n y m).im) fun h ↦
            hnot (Or.inr h))
      simp [Ψseq, Pseq, hΦ0]
    · ext j; simp [Ψseq, image_eq_zero_of_notMem_tsupport hxθ]
  -- Step 4: Strong $W^{1,r}(D)$ convergence `(Ψseq n, DΨseq n) → (w, Dw)` and closedness lift
  have hΨ_lim : Tendsto (fun n ↦ lpNorm (fun x ↦ Ψseq n x - w x) (pQTL r) (volume.restrict D))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using htend_v.const_mul (9 * Bθ))
    have hdiff : (fun x ↦ Ψseq n x - w x) =
        fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (θ x : ℂ) * ∑ m : Fin 3,
          (Q (e3TL m) j : ℂ) * (Φseq n (chartFinv z Q ψ x) m - v (chartFinv z Q ψ x) m) := by
      ext x j
      by_cases hx : x ∈ K
      · simp only [PiLp.sub_apply, Ψseq, Pseq, PiLp.smul_apply, smul_eq_mul,
          (hθ_on_K x hx).1, Complex.ofReal_one, one_mul]
        rw [chartPush_vec_eq_tl z Q ψ w x j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      · simp only [Ψseq, Pseq, PiLp.smul_apply, smul_eq_mul, hw0 x hx, sub_zero]
        have hv0 : v (chartFinv z Q ψ x) = 0 := by
          ext m; simp [v, chartPullVec_apply, chartF_chartFinv, hw0 x hx]
        simp [hv0]
    rw [hdiff]
    exact (hpush_vec (fun y ↦ Φseq n y - v y) ((hΦ_mem n).1.sub hv_mem)).2
  have hDΨ_lim : Tendsto (fun n ↦ lpNorm (fun x ↦ DΨseq n x - Dw x) (pQTL r) (volume.restrict D))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using (htend_Dv.const_mul (243 * Bθ)).add (htend_v.const_mul (27 * Bθ)))
    have hdiff : (fun x ↦ DΨseq n x - Dw x) =
        fun x ↦ WithLp.toLp 2 fun js : Fin 3 × Fin 3 ↦
          (θ x : ℂ) * (∑ m : Fin 3, ∑ k : Fin 3, (Q (e3TL m) js.1 : ℂ) *
            (jacInvTL Q ψ k js.2 (chartFinv z Q ψ x) : ℂ) *
            (classicalGradVec3C (Φseq n) (chartFinv z Q ψ x) (m, k) -
              Dv (chartFinv z Q ψ x) (m, k))) +
          (partialDerivReal js.2 θ x : ℂ) * (∑ m : Fin 3, (Q (e3TL m) js.1 : ℂ) *
            (Φseq n (chartFinv z Q ψ x) m - v (chartFinv z Q ψ x) m)) := by
      ext x js
      by_cases hx : x ∈ K
      · simp only [PiLp.sub_apply, DΨseq, Pseq, (hθ_on_K x hx).1,
          (hθ_on_K x hx).2 js.2, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
          add_zero]
        rw [chartPush_grad_eq_tl z Q ψ Dw x js.1 js.2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · simp only [DΨseq, Pseq, PiLp.toLp_apply, hDw0 x hx, sub_zero]
        have hv0 : v (chartFinv z Q ψ x) = 0 := by
          ext m; simp [v, chartPullVec_apply, chartF_chartFinv, hw0 x hx]
        have hDv0 : Dv (chartFinv z Q ψ x) = 0 := by
          ext mk; simp [Dv, chartPullGrad_apply, chartF_chartFinv, hDw0 x hx]
        simp [hv0, hDv0]
    rw [hdiff]
    exact (hpush_grad (fun y ↦ Φseq n y - v y) (fun y ↦ classicalGradVec3C (Φseq n) y - Dv y)
      ((hΦ_mem n).1.sub hv_mem) ((hΦ_mem n).2.sub hDv_mem)).2
  exact hasZeroDirichletTraceOn_of_tendsto hD hR hD_sub hr hgrad hu hDu
    hΨ_grad hΨ_mem hDΨ_mem hΨ_tr hΨ_lim hDΨ_lim

end ChartTraceLift

/-! ### Section 4: Finite Partition-of-Unity Trace Lift -/

section PartitionLift

/-- Lifting zero Dirichlet trace across a finite smooth partition of unity
$\eta_0 + \sum_{i : \mathrm{Fin}\,N} \eta_i = 1$ on a bounded open domain
$D \subseteq B(0, R)$. -/
theorem hasZeroDirichletTraceOn_of_partition {D : Set Euclid3} {R r : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hr : 1 < r)
    {N : ℕ} {η₀ : Euclid3 → ℝ} {η : Fin N → Euclid3 → ℝ}
    (hη₀ : ContDiff ℝ ∞ η₀) (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (hsum : ∀ x ∈ D, η₀ x + ∑ i : Fin N, η i x = 1)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D u Du)
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal r) (volume.restrict D))
    (hgrad₀ : HasWeakSpatialGradVec D (locVec η₀ u) (locGrad η₀ u Du))
    (hgradi : ∀ i, HasWeakSpatialGradVec D (locVec (η i) u) (locGrad (η i) u Du))
    (htr₀ : HasZeroDirichletTraceOn D r (locVec η₀ u) (locGrad η₀ u Du))
    (htri : ∀ i, HasZeroDirichletTraceOn D r (locVec (η i) u) (locGrad (η i) u Du)) :
    HasZeroDirichletTraceOn D r u Du := by
  have : Fact (1 ≤ ENNReal.ofReal r) := fact_one_le_ofReal_tl hr
  have hderiv_sum (x : Euclid3) (hx : x ∈ D) (k : Fin 3) :
      partialDerivReal k η₀ x + ∑ i : Fin N, partialDerivReal k (η i) x = 0 := by
    let S : Euclid3 → ℝ := fun y ↦ η₀ y + ∑ i : Fin N, η i y
    have hev : S =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦ hsum y hy
    have hfd_S : HasFDerivAt S (fderiv ℝ η₀ x + ∑ i : Fin N, fderiv ℝ (η i) x) x :=
      ((hη₀.differentiable (by simp) x).hasFDerivAt).add
        (HasFDerivAt.fun_sum fun i _ ↦ ((hη i).differentiable (by simp) x).hasFDerivAt)
    have hzero : fderiv ℝ S x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have hval := congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L (e3TL k)) (hfd_S.fderiv.symm.trans hzero)
    simpa [partialDerivReal_apply, e3TL] using hval
  have hvec_sum (x : Euclid3) (hx : x ∈ D) (j : Fin 3) :
      locVec η₀ u x j + ∑ i : Fin N, locVec (η i) u x j = u x j := by
    simp only [locVec_apply, ← Finset.sum_mul, ← add_mul]
    have hs : (η₀ x : ℂ) + ∑ i : Fin N, (η i x : ℂ) = 1 := by exact_mod_cast hsum x hx
    rw [hs, one_mul]
  have hgrad_sum (x : Euclid3) (hx : x ∈ D) (p : Fin 3 × Fin 3) :
      locGrad η₀ u Du x p + ∑ i : Fin N, locGrad (η i) u Du x p = Du x p := by
    simp only [locGrad_apply, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hs : (η₀ x : ℂ) + ∑ i : Fin N, (η i x : ℂ) = 1 := by exact_mod_cast hsum x hx
    have hds : (partialDerivReal p.2 η₀ x : ℂ) +
        ∑ i : Fin N, (partialDerivReal p.2 (η i) x : ℂ) = 0 := by
      exact_mod_cast hderiv_sum x hx p.2
    calc (η₀ x : ℂ) * Du x p + (partialDerivReal p.2 η₀ x : ℂ) * u x p.1 +
          ((∑ i : Fin N, (η i x : ℂ)) * Du x p +
            (∑ i : Fin N, (partialDerivReal p.2 (η i) x : ℂ)) * u x p.1)
        = ((η₀ x : ℂ) + ∑ i : Fin N, (η i x : ℂ)) * Du x p +
          ((partialDerivReal p.2 η₀ x : ℂ) +
            ∑ i : Fin N, (partialDerivReal p.2 (η i) x : ℂ)) * u x p.1 := by ring
      _ = Du x p := by rw [hs, hds]; ring
  have htr₀' :=
    (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hr.le hgrad₀).mp htr₀
  have htri' (i : Fin N) :=
    (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hr.le (hgradi i)).mp (htri i)
  refine (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hr.le hgrad).mpr
    ⟨hu, hDu, fun j ↦ ?_⟩
  have hcomb (part : ℂ →L[ℝ] ℝ)
      (h0 : ∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r),
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal r) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ part (locVec η₀ u x j)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (locGrad η₀ u Du x (j, k))))
      (hi : ∀ i : Fin N, ∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r),
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal r) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ part (locVec (η i) u x j)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (locGrad (η i) u Du x (j, k)))) :
      ∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r),
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal r) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ part (u x j)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du x (j, k))) := by
    obtain ⟨w₀, hw₀_m, hw₀_v, hw₀_g⟩ := h0
    choose wi hwi_m hwi_v hwi_g using hi
    let w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal r) := w₀ + ∑ i : Fin N, wi i
    refine ⟨w, Submodule.add_mem _ hw₀_m (Submodule.sum_mem _ fun i _ ↦ hwi_m i), ?_, ?_⟩
    · have hv_eq : TauCeti.W1p.value w =
          TauCeti.W1p.value w₀ + ∑ i : Fin N, TauCeti.W1p.value (wi i) := by
        simp only [w, ← TauCeti.W1p.valueL_apply, map_add, map_sum]
      rw [hv_eq]
      filter_upwards [ae_restrict_mem hD.measurableSet,
        Lp.coeFn_add (TauCeti.W1p.value w₀) (∑ i : Fin N, TauCeti.W1p.value (wi i)),
        coeFn_finset_sum_ae_tl Finset.univ (fun i : Fin N ↦ TauCeti.W1p.value (wi i)),
        hw₀_v, ae_all_iff.mpr hwi_v] with x hxD hadd hsum_ae hv0 hvi
      rw [hadd, Pi.add_apply, hsum_ae, hv0]
      simp_rw [hvi]
      rw [← map_sum, ← map_add, hvec_sum x hxD j]
    · have hg_eq : TauCeti.W1p.gradient w =
          TauCeti.W1p.gradient w₀ + ∑ i : Fin N, TauCeti.W1p.gradient (wi i) := by
        simp only [w, ← TauCeti.W1p.gradientL_apply, map_add, map_sum]
      rw [hg_eq]
      filter_upwards [ae_restrict_mem hD.measurableSet,
        Lp.coeFn_add (TauCeti.W1p.gradient w₀) (∑ i : Fin N, TauCeti.W1p.gradient (wi i)),
        coeFn_finset_sum_ae_tl Finset.univ (fun i : Fin N ↦ TauCeti.W1p.gradient (wi i)),
        hw₀_g, ae_all_iff.mpr hwi_g] with x hxD hadd hsum_ae hg0 hgi
      ext k
      rw [hadd, Pi.add_apply, PiLp.add_apply, hsum_ae, hg0]
      have hproj : (∑ i : Fin N, TauCeti.W1p.gradient (wi i) x) k =
          ∑ i : Fin N, (TauCeti.W1p.gradient (wi i) x) k :=
        map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) _ _
      rw [hproj]
      simp_rw [hgi]
      rw [← map_sum, ← map_add, hgrad_sum x hxD (j, k)]
  exact ⟨hcomb Complex.reCLM (htr₀'.2.2 j).1 (fun i ↦ ((htri' i).2.2 j).1),
    hcomb Complex.imCLM (htr₀'.2.2 j).2 (fun i ↦ ((htri' i).2.2 j).2)⟩

end PartitionLift

end TauCeti.PDE
