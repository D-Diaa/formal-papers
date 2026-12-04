module

public import PaperLib.Analysis.PDE.SemilinearNeumannProof.SemilinearPicard

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy

/-!
# Uniform Interior-in-Time Parabolic Hölder Bootstrap for Unbounded Semilinear Neumann Solutions

This module establishes the Simon-type dyadic interior-in-time parabolic Hölder bootstrap
(`exists_uniform_interior_parabolic_holder_bound`) on arbitrary (possibly unbounded) $C^{3,\alpha}$
defining-function domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$). Given any smooth classical
solution $w \in C^{2+\delta', 1+\delta'/2}(\overline{Q_{T'}})$ of the semilinear parabolic
homogeneous Neumann problem with uniform amplitude bound $|w| \le R_0$ on $\overline{Q_{T'}}$,
multiplying $w$ by `timeCutoff r₁ r₂`, solving the zero-initial-data linear problem for
$\eta(t) w(x, t)$, applying `parabolicHolderNorm_le_eps_interp_global` to the global-slice linear
solution, and iterating along $t_k = \tau / 2^k$ yields a uniform bound
$\|w \circ \mathrm{timeShift}\,\tau\|_{C^{\delta',\delta'/2}(\overline{Q_{T' - \tau}})} \le
C_{\mathrm{boot}} (\min(1, \tau))^{-2}$ completely independent of the initial datum $u_0$.

## Main declarations

* `PaperLib.PDE.exists_uniform_interior_parabolic_holder_bound`

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations
  of Parabolic Type*, AMS Translations of Mathematical Monographs 23, 1968.
* L. Simon, *Schauder estimates by scaling*, Calc. Var. Partial Differential Equations 5 (1997),
  391–407.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

open TauCeti.PDE

namespace PaperLib.PDE

section UniformInteriorBootstrap

private lemma memSpatialC2Holder_zero' {d : ℕ} {δ' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) :
    MemSpatialC2Holder δ' Ω (fun _ ↦ 0) ∧ spatialC2HolderNorm δ' Ω (fun _ ↦ 0) = 0 := by
  have hsp0 : spatialHolderENorm δ' Ω (fun _ ↦ 0) = 0 := by
    rw [spatialHolderENorm_apply, spatialC0ENorm_apply]; simp
  have hg0 : ∀ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ gradient (fun _ ↦ (0 : ℝ)) x i) = fun _ ↦ 0 := by
    intro i; funext x
    rw [gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  have hs0 : ∀ i j : Fin d,
      spatialSecondPartial i j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    intro i j; funext x
    rw [spatialSecondPartial_apply, hg0 j, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
  have he0 : spatialC2HolderENorm δ' Ω (fun _ ↦ 0) = 0 := by
    rw [spatialC2HolderENorm_apply]
    simp_rw [hg0, hs0, hsp0]
    simp
  refine ⟨memSpatialC2Holder_iff.mpr
    ⟨hδ'0, hδ'1, contDiff_const, by rw [he0]; exact ENNReal.zero_lt_top⟩, ?_⟩
  rw [spatialC2HolderNorm_apply, he0, ENNReal.toReal_zero]

private lemma continuousOn_uncurry_of_memParabolicC21' {d : ℕ} {δ' T' : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hT' : 0 < T')
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw : MemParabolicC21Holder δ' Ω T' w) :
    ContinuousOn (Function.uncurry fun t x ↦ w (ofCoords x t)) (Icc 0 T' ×ˢ closure Ω) := by
  have hcont_w : ContinuousOn w (closure (parabolicCylinder Ω T')) :=
    (memParabolicC21Holder_iff.mp hw).2.2.2.2.2.1
  have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ofCoords p.2 p.1) :=
    continuous_ofCoords.comp (continuous_snd.prodMk continuous_fst)
  exact hcont_w.comp hmap.continuousOn fun p hp ↦ by
    rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
    exact ⟨hp.2, hp.1⟩

private lemma geom_absorb_recursion' {a : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ k : ℕ, a k ≤ (1 / 8 : ℝ) * a (k + 1) + B * (4 : ℝ) ^ k) :
    ∀ K : ℕ, a 0 ≤ (1 / 8 : ℝ) ^ K * a K + 2 * B * (1 - (1 / 2 : ℝ) ^ K) := by
  intro K
  induction K with
  | zero => simp
  | succ m ih =>
    have hm := hstep m
    have hmul : (1 / 8 : ℝ) ^ m * a m ≤
        (1 / 8 : ℝ) ^ m * ((1 / 8 : ℝ) * a (m + 1) + B * (4 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have hpow1 : (1 / 8 : ℝ) ^ m * ((1 / 8 : ℝ) * a (m + 1)) =
        (1 / 8 : ℝ) ^ (m + 1) * a (m + 1) := by
      rw [pow_succ']; ring
    have hpow2 : (1 / 8 : ℝ) ^ m * (B * (4 : ℝ) ^ m) = B * (1 / 2 : ℝ) ^ m := by
      calc (1 / 8 : ℝ) ^ m * (B * (4 : ℝ) ^ m)
          = B * ((1 / 8 : ℝ) ^ m * (4 : ℝ) ^ m) := by ring
        _ = B * ((1 / 8 : ℝ) * 4) ^ m := by rw [← mul_pow]
        _ = B * (1 / 2 : ℝ) ^ m := by norm_num
    have hgeom : 2 * B * (1 - (1 / 2 : ℝ) ^ m) + B * (1 / 2 : ℝ) ^ m =
        2 * B * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
      rw [pow_succ']; ring
    linarith only [ih, hmul, hpow1, hpow2, hgeom]

private lemma parabolicHolderNorm_timeShift_mono {d : ℕ} {δ' T r₁ r₂ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (_hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < T)
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemParabolicHolder δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p))) :
    parabolicHolderNorm δ' Ω (T - r₂) (fun p ↦ u (timeShift r₂ p)) ≤
      parabolicHolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) := by
  have hTr₁ : 0 < T - r₁ := by linarith
  have hTr₂ : 0 < T - r₂ := by linarith
  let sh : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) ≃ᵢ
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) := timeShift (r₂ - r₁)
  have hmaps : MapsTo sh (closure (parabolicCylinder Ω (T - r₂)))
      (closure (parabolicCylinder Ω (T - r₁))) := by
    intro p hp
    rw [mem_closure_parabolicCylinder_iff hTr₂] at hp
    rw [mem_closure_parabolicCylinder_iff hTr₁]
    exact ⟨by simpa [sh] using hp.1,
      by simp only [sh, time_timeShift, mem_Icc]
         exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hcomp : ∀ p, u (timeShift r₂ p) = u (timeShift r₁ (sh p)) := fun p ↦ by
    congr 1
    apply ParabolicSpaceTime.ext <;> simp [sh]
  have hen : parabolicHolderENorm δ' Ω (T - r₂) (fun p ↦ u (timeShift r₂ p)) ≤
      parabolicHolderENorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) := by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    refine add_le_add
      (iSup₂_le fun p hp ↦ by
        rw [hcomp p]
        exact le_biSup (fun p' ↦ ENNReal.ofReal |u (timeShift r₁ p')|) (hmaps hp))
      (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_)
    rw [hcomp p, hcomp q, ← sh.dist_eq p q]
    have hqm : sh q ∈ closure (parabolicCylinder Ω (T - r₁)) \ {sh p} :=
      ⟨hmaps hq.1, fun heq ↦ hq.2 (sh.injective heq)⟩
    exact (le_biSup (fun q' ↦ ENNReal.ofReal
      (|u (timeShift r₁ (sh p)) - u (timeShift r₁ q')| / dist (sh p) q' ^ δ')) hqm).trans
      (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω (T - r₁)) \ {p'},
        ENNReal.ofReal (|u (timeShift r₁ p') - u (timeShift r₁ q')| / dist p' q' ^ δ'))
        (hmaps hp))
  rw [parabolicHolderNorm_apply, parabolicHolderNorm_apply]
  exact ENNReal.toReal_mono (memParabolicHolder_iff.mp hu).2.2.2.ne hen

private lemma parabolicHolderNorm_congr_eqOn {d : ℕ} {δ' S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (heq : EqOn f₁ f₂ (closure (parabolicCylinder Ω S))) :
    parabolicHolderNorm δ' Ω S f₁ = parabolicHolderNorm δ' Ω S f₂ := by
  rw [parabolicHolderNorm_apply, parabolicHolderNorm_apply,
    parabolicHolderENorm_apply, parabolicHolderENorm_apply]
  congr 1
  congr 1
  · exact iSup_congr fun p ↦ iSup_congr fun hp ↦ by rw [heq hp]
  · exact iSup_congr fun p ↦ iSup_congr fun hp ↦
      iSup_congr fun q ↦ iSup_congr fun hq ↦ by rw [heq hp, heq hq.1]

/-- **Uniform interior-in-time parabolic Hölder bootstrap (completely independent of `u₀`)**:
on any (possibly unbounded) $C^{3,\alpha}$ defining-function domain $\Omega \subseteq \mathbb{R}^d$
($d \ge 1$) with $0 < \delta' < 1/2$, $\delta' \le \alpha$, horizon $T' > 0$, bounded
$C^{\delta',\delta'/2}$ drift $b$, globally bounded $C^\alpha$-in-$x$ Lipschitz-in-$r$
nonlinearity $G$, and amplitude cap $R_0 \ge 0$, there exists a constant $C_{\mathrm{boot}} \ge 0$
independent of the initial datum such that every smooth classical semilinear Neumann solution
$w \in C^{2+\delta', 1+\delta'/2}(\overline{Q_{T'}})$ with $|w| \le R_0$ on $\overline{Q_{T'}}$
satisfies
$\|w \circ \mathrm{timeShift}\,\tau\|_{C^{\delta',\delta'/2}(\overline{Q_{T' - \tau}})} \le
  C_{\mathrm{boot}} (\min(1, \tau))^{-2}$
for every $\tau \in (0, T')$. -/
theorem exists_uniform_interior_parabolic_holder_bound {d : ℕ} (hd : 1 ≤ d)
    {α r₀ M δ' T' Mb MG LG R₀ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hδ'0 : 0 < δ') (hδ'half : δ' < 1 / 2) (hδ'α : δ' ≤ α) (hT' : 0 < T')
    (hMb : 0 ≤ Mb) (hMG : 0 ≤ MG) (hLG : 0 ≤ LG) (hR₀ : 0 ≤ R₀)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_bd : ∀ x ∈ Ω, ‖b x‖ ≤ Mb)
    (hb_reg : IsHolderRegularParabolicCoeffs δ' Ω T' (fun p ↦ b p.space) (fun _ ↦ 0))
    {G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG_bd : ∀ x r, |G x r| ≤ MG)
    (hG_lip : ∀ x y r₁ r₂, |G x r₁ - G y r₂| ≤ LG * (‖x - y‖ ^ α + |r₁ - r₂|)) :
    ∃ C_boot : ℝ, 0 ≤ C_boot ∧
      ∀ {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ} {τ : ℝ},
        τ ∈ Ioo (0 : ℝ) T' →
        MemParabolicC21Holder δ' Ω T' w →
        (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T',
          parabolicNeumannOp (fun p ↦ b p.space) (fun _ ↦ 0) w (ofCoords x t) =
            G x (w (ofCoords x t))) →
        (∀ q ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T',
          ⟪gradient (fun y ↦ w (ofCoords y t)) q, -inwardUnitNormal Ω q⟫_ℝ = 0) →
        (∀ p ∈ closure (parabolicCylinder Ω T'), |w p| ≤ R₀) →
        parabolicHolderNorm δ' Ω (T' - τ) (fun p ↦ w (timeShift τ p)) ≤
          C_boot * (min 1 τ)⁻¹ ^ 2 := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hδ'1 : δ' < 1 := lt_trans hδ'half (by norm_num)
  let δnn : ℝ≥0 := ⟨δ', hδ'0.le⟩
  have hδnn0 : 0 < δnn := NNReal.coe_lt_coe.mp hδ'0
  have hδnn1 : δnn < 1 := NNReal.coe_lt_coe.mp hδ'1
  obtain ⟨C_par0, _, hlin⟩ :=
    exists_unbounded_parabolic_neumann_solver hd hΩ hδnn0 hδnn1 hT' hb_reg
  set C_p : ℝ := max 1 C_par0
  have hCp_ge1 : 1 ≤ C_p := le_max_left _ _
  have hCp_ge0 : C_par0 ≤ C_p := le_max_right _ _
  obtain ⟨L₁, L₂, hL₁, hL₂, hcut_bds⟩ := exists_timeCutoff_deriv_bounds
  obtain ⟨hzero_c2, hzero_norm⟩ := memSpatialC2Holder_zero' (Ω := Ω) hδ'0 hδ'1
  have hzero_bc : ∀ x ∈ frontier Ω,
      ⟪gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x,
        (definingDomainBundle Ω).outwardNormal x⟫_ℝ = 0 := fun x _ ↦ by
    have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
      ext i
      rw [PiLp.zero_apply, gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv,
        zero_apply]
    rw [hg0, inner_zero_left]
  have hzero_glob : ∀ x : EuclideanSpace ℝ (Fin d),
      |(0 : ℝ)| ≤ 0 ∧ ‖gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x‖ ≤ 0 ∧
        |Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x| ≤ 0 := fun x ↦ by
    have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
      ext i
      rw [PiLp.zero_apply, gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv,
        zero_apply]
    have hl0 : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
      have heq : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) =
          (0 : ℝ) • fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) := by ext; simp
      rw [heq, InnerProductSpace.laplacian_smul (0 : ℝ) contDiff_const.contDiffAt, zero_smul]
    simp [hl0]
  -- Explicit constants independent of `w` and `τ`
  set K₁ : ℝ := L₁ * max 1 (T' ^ (1 - δ' / 2))
  set K₂ : ℝ := L₂ * (T' ^ (1 - δ' / 2) + 2)
  set K_t : ℝ := L₁ * (T' ^ (1 - δ' / 2) + 2)
  have hK1_ge1 : 1 ≤ K₁ := by
    have hmax1 : 1 ≤ max 1 (T' ^ (1 - δ' / 2)) := le_max_left _ _
    have h1 : (1 : ℝ) * 1 ≤ L₁ * max 1 (T' ^ (1 - δ' / 2)) :=
      mul_le_mul hL₁ hmax1 zero_le_one (by linarith only [hL₁])
    simpa only [one_mul] using h1
  have hK2_nn : 0 ≤ K₂ := by
    have hpow : 0 ≤ T' ^ (1 - δ' / 2) := Real.rpow_nonneg hT'.le _
    dsimp [K₂]; positivity
  have hKt_nn : 0 ≤ K_t := by
    have hpow : 0 ≤ T' ^ (1 - δ' / 2) := Real.rpow_nonneg hT'.le _
    dsimp [K_t]; positivity
  set A_coef : ℝ := LG + K₁
  have hAcoef_ge1 : 1 ≤ A_coef := by dsimp [A_coef]; linarith only [hLG, hK1_ge1]
  set B_rhs : ℝ := (MG + (LG + 2 * MG)) + (1 + K_t) * MG + (L₁ + K₂) * R₀
  have hBrhs_nn : 0 ≤ B_rhs := by dsimp [B_rhs]; positivity
  set C_step : ℝ := C_p * B_rhs + 160 * C_p * A_coef * R₀
  have hCstep_nn : 0 ≤ C_step := by dsimp [C_step]; positivity
  set C_boot : ℝ := 8 * C_step
  refine ⟨C_boot, by positivity, fun {w τ} hτ hw hw_pde hw_bc hw_sup ↦ ?_⟩
  -- Single-step absorption for any `0 < r₁ < r₂ < T'`
  have hsingle : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < T' →
      parabolicHolderNorm δ' Ω (T' - r₂) (fun p ↦ w (timeShift r₂ p)) ≤
        (1 / 8 : ℝ) * parabolicHolderNorm δ' Ω (T' - r₁) (fun p ↦ w (timeShift r₁ p)) +
          C_step * (min 1 (r₂ - r₁))⁻¹ ^ 2 := by
    intro r₁ r₂ hr₁_pos hr₁₂ hr₂_lt
    set d_r : ℝ := min 1 (r₂ - r₁)
    have hd_pos : 0 < d_r := lt_min zero_lt_one (sub_pos.mpr hr₁₂)
    have hd_le1 : d_r ≤ 1 := min_le_left _ _
    have hd_le_diff : d_r ≤ r₂ - r₁ := min_le_right _ _
    have hdinv_ge1 : 1 ≤ d_r⁻¹ := (one_le_inv₀ hd_pos).mpr hd_le1
    have hdinv_le_sq : d_r⁻¹ ≤ d_r⁻¹ ^ 2 := by
      calc d_r⁻¹ = d_r⁻¹ * 1 := (mul_one _).symm
        _ ≤ d_r⁻¹ * d_r⁻¹ := mul_le_mul_of_nonneg_left hdinv_ge1 (by positivity)
        _ = d_r⁻¹ ^ 2 := (sq d_r⁻¹).symm
    set r₁' : ℝ := r₂ - d_r
    have hr₁'_ge : r₁ ≤ r₁' := by dsimp [r₁']; linarith only [hd_le_diff]
    have hr₁'_pos : 0 < r₁' := lt_of_lt_of_le hr₁_pos hr₁'_ge
    have hr₁'_lt : r₁' < r₂ := by dsimp [r₁']; linarith only [hd_pos]
    have hr₂_sub : r₂ - r₁' = d_r := by dsimp [r₁']; ring
    have hTr₂_pos : 0 < T' - r₂ := sub_pos.mpr hr₂_lt
    set η : ℝ → ℝ := timeCutoff r₁' r₂
    obtain ⟨hd1, _, hlip1, hlip2⟩ := hcut_bds hr₁'_lt
    have hw_int := hw.memParabolicInteriorC21Holder
    have hw_r1'_h : MemParabolicHolder δ' Ω (T' - r₁') (fun p ↦ w (timeShift r₁' p)) :=
      ((memParabolicInteriorC21Holder_iff.mp hw_int).2.2.2 r₁'
        ⟨hr₁'_pos, hr₁'_lt.trans hr₂_lt⟩).memParabolicHolder
    have hw_r1_h : MemParabolicHolder δ' Ω (T' - r₁) (fun p ↦ w (timeShift r₁ p)) :=
      ((memParabolicInteriorC21Holder_iff.mp hw_int).2.2.2 r₁
        ⟨hr₁_pos, hr₁₂.trans hr₂_lt⟩).memParabolicHolder
    -- Bound `η * G(·, w)` via `parabolicHolderNorm_timeCutoff_mul_shift_le`
    have hGw_all := (memParabolicHolder_comp_nonlin hδ'0 hδ'α hα.2 hMG hLG hG_bd hG_lip
      hw.memParabolicHolder).1
    have hGw_sh := memParabolicHolder_comp_nonlin hδ'0 hδ'α hα.2 hMG hLG hG_bd hG_lip hw_r1'_h
    have hGw_sh_eq : (fun p ↦ G (timeShift r₁' p).space (w (timeShift r₁' p))) =
        fun p ↦ G p.space (w (timeShift r₁' p)) := funext fun p ↦ by rw [space_timeShift]
    have hηG := parabolicHolderNorm_timeCutoff_mul_shift_le hδ'0 hδ'1 hr₁'_pos hr₁'_lt hr₂_lt
      hL₁ hlip1 hMG (memParabolicHolder_iff.mp hGw_all).2.2.1 (fun p _ ↦ hG_bd _ _)
      (by rw [hGw_sh_eq]; exact hGw_sh.1)
    rw [hr₂_sub, hGw_sh_eq] at hηG
    -- Bound `η' * w` via `parabolicHolderNorm_deriv_timeCutoff_mul_le`
    have hη'w := parabolicHolderNorm_deriv_timeCutoff_mul_le hδ'0 hδ'1 hr₁'_pos hr₁'_lt hr₂_lt
      (by rw [hr₂_sub]; exact hd_le1) hL₁ hL₂ hd1 hlip2 hR₀
      (memParabolicC21Holder_iff.mp hw).2.2.2.2.2.1 hw_sup hw_r1'_h
    rw [hr₂_sub] at hη'w
    -- Combine forcing `g := η G(·, w) + η' w`
    set g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p ↦ η p.time * G p.space (w p) + deriv η p.time * w p
    obtain ⟨hg_mem, hg_norm⟩ := memParabolicHolder_add hηG.1 hη'w.1
    set M_sh1' := parabolicHolderNorm δ' Ω (T' - r₁') (fun p ↦ w (timeShift r₁' p))
    have hMsh1'_nn : 0 ≤ M_sh1' := by
      rw [show M_sh1' = parabolicHolderNorm δ' Ω (T' - r₁') (fun p ↦ w (timeShift r₁' p)) from rfl,
        parabolicHolderNorm_apply]
      exact ENNReal.toReal_nonneg
    have hg_le : parabolicHolderNorm δ' Ω T' g ≤
        A_coef * d_r⁻¹ * M_sh1' + B_rhs * d_r⁻¹ ^ 2 := by
      have h1 : LG * M_sh1' ≤ LG * d_r⁻¹ * M_sh1' := by
        have hLG_le := mul_le_mul_of_nonneg_left hdinv_ge1 hLG
        rw [mul_one] at hLG_le
        exact mul_le_mul_of_nonneg_right hLG_le hMsh1'_nn
      have h2 : MG + (LG + 2 * MG) ≤ (MG + (LG + 2 * MG)) * d_r⁻¹ ^ 2 :=
        le_mul_of_one_le_right (by positivity) (hdinv_ge1.trans hdinv_le_sq)
      have h3 : (1 + K_t * d_r⁻¹) * MG ≤ (1 + K_t) * MG * d_r⁻¹ ^ 2 := by
        have h1' : 1 ≤ d_r⁻¹ ^ 2 := hdinv_ge1.trans hdinv_le_sq
        have h2' : K_t * d_r⁻¹ ≤ K_t * d_r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hdinv_le_sq hKt_nn
        have h3' : 1 + K_t * d_r⁻¹ ≤ (1 + K_t) * d_r⁻¹ ^ 2 := by
          have : (1 + K_t) * d_r⁻¹ ^ 2 = d_r⁻¹ ^ 2 + K_t * d_r⁻¹ ^ 2 := by ring
          linarith only [h1', h2', this]
        have h4' := mul_le_mul_of_nonneg_right h3' hMG
        have h5' : (1 + K_t) * d_r⁻¹ ^ 2 * MG = (1 + K_t) * MG * d_r⁻¹ ^ 2 := by ring
        linarith only [h4', h5']
      have hηG_2 : parabolicHolderNorm δ' Ω T' (fun p ↦ η p.time * G p.space (w p)) ≤
          parabolicHolderNorm δ' Ω (T' - r₁') (fun p ↦ G p.space (w (timeShift r₁' p))) +
            (1 + K_t * d_r⁻¹) * MG := by
        simpa only [K_t] using hηG.2
      have hGw_2 : parabolicHolderNorm δ' Ω (T' - r₁') (fun p ↦ G p.space (w (timeShift r₁' p))) ≤
          MG + (LG + 2 * MG) + LG * M_sh1' := hGw_sh.2
      have hη'w_2 : parabolicHolderNorm δ' Ω T' (fun p ↦ deriv η p.time * w p) ≤
          K₁ * d_r⁻¹ * M_sh1' + (L₁ + K₂) * R₀ * d_r⁻¹ ^ 2 := by
        have hraw := hη'w.2
        have hrew : L₁ * d_r⁻¹ * R₀ +
            (L₁ * max 1 (T' ^ (1 - δ' / 2)) * d_r⁻¹ * M_sh1' +
              L₂ * (T' ^ (1 - δ' / 2) + 2) * d_r⁻¹ ^ 2 * R₀) =
            K₁ * d_r⁻¹ * M_sh1' + L₁ * d_r⁻¹ * R₀ + K₂ * d_r⁻¹ ^ 2 * R₀ := by
          dsimp only [K₁, K₂]; ring
        have hL1_sq : L₁ * d_r⁻¹ * R₀ ≤ L₁ * d_r⁻¹ ^ 2 * R₀ := by
          have h := mul_le_mul_of_nonneg_left hdinv_le_sq (by linarith only [hL₁] : 0 ≤ L₁)
          exact mul_le_mul_of_nonneg_right h hR₀
        have hcomb : L₁ * d_r⁻¹ ^ 2 * R₀ + K₂ * d_r⁻¹ ^ 2 * R₀ =
            (L₁ + K₂) * R₀ * d_r⁻¹ ^ 2 := by ring
        linarith only [hraw, hrew, hL1_sq, hcomb]
      have hA_eq : A_coef * d_r⁻¹ * M_sh1' = LG * d_r⁻¹ * M_sh1' + K₁ * d_r⁻¹ * M_sh1' := by
        dsimp only [A_coef]; ring
      have hB_eq : B_rhs * d_r⁻¹ ^ 2 = (MG + (LG + 2 * MG)) * d_r⁻¹ ^ 2 +
          (1 + K_t) * MG * d_r⁻¹ ^ 2 + (L₁ + K₂) * R₀ * d_r⁻¹ ^ 2 := by
        dsimp only [B_rhs]; ring
      linarith only [hg_norm, hηG_2, hGw_2, hη'w_2, h1, h2, h3, hA_eq, hB_eq]
    -- Solve zero-init linear problem `L W = g`, `W(·, 0) = 0`
    obtain ⟨W, hW_c21, _, hW_pde, hW_bc, hW_init, hW_est, hW_sl⟩ :=
      hlin g (fun _ ↦ 0) hg_mem hzero_c2 hzero_bc
    change MemParabolicC21Holder δ' Ω T' W at hW_c21
    change parabolicC21HolderNorm δ' Ω T' W ≤
      C_par0 * (spatialC2HolderNorm δ' Ω (fun _ ↦ 0) + parabolicHolderNorm δ' Ω T' g) at hW_est
    rw [hzero_norm, zero_add] at hW_est
    have hW_c21_le : parabolicC21HolderNorm δ' Ω T' W ≤ C_p * parabolicHolderNorm δ' Ω T' g :=
      hW_est.trans (mul_le_mul_of_nonneg_right hCp_ge0 (by
        rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg))
    have hW_grad_le : ∀ t ∈ Icc (0 : ℝ) T', ∀ x : EuclideanSpace ℝ (Fin d),
        ‖gradient (fun y ↦ W (ofCoords y t)) x‖ ≤ C_p * parabolicHolderNorm δ' Ω T' g := by
      intro t ht x
      have h1 : ‖gradient (fun y ↦ W (ofCoords y t)) x‖ ≤
          0 + C_par0 * (spatialC2HolderNorm δ' Ω (fun _ ↦ 0) +
            parabolicHolderNorm δ' Ω T' g) := (hW_sl 0 hzero_glob t ht x).2.1
      rw [zero_add, hzero_norm, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hCp_ge0 (by
        rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg))
    -- Prove `W p = η p.time * w p` on `closure Q_{T'}` via maximum principle
    have hW_eq_ηw : ∀ p ∈ closure (parabolicCylinder Ω T'), W p = η p.time * w p := by
      obtain ⟨_, _, _, hW_sp2, hW_td, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hW_c21
      obtain ⟨_, _, _, hw_sp2, hw_td, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hw
      have hη_cont : Continuous η := (contDiff_timeCutoff r₁' r₂).continuous
      have hη_diff : Differentiable ℝ η :=
        ((contDiff_timeCutoff r₁' r₂).of_le (by norm_num)).differentiable one_ne_zero
      have hcont_diff : ContinuousOn (Function.uncurry fun t x ↦
          W (ofCoords x t) - η t * w (ofCoords x t)) (Icc 0 T' ×ˢ closure Ω) := by
        have h1 := continuousOn_uncurry_of_memParabolicC21' hT' hW_c21
        have h2 := continuousOn_uncurry_of_memParabolicC21' hT' hw
        have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ η p.1)
            (Icc 0 T' ×ˢ closure Ω) := (hη_cont.comp continuous_fst).continuousOn
        exact h1.sub (h3.mul h2)
      have hbdd_diff : ∃ Mu : ℝ, ∀ t ∈ Icc (0 : ℝ) T', ∀ x ∈ closure Ω,
          |W (ofCoords x t) - η t * w (ofCoords x t)| ≤ Mu := by
        refine ⟨parabolicHolderNorm δ' Ω T' W + R₀, fun t ht x hx ↦ ?_⟩
        have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T') := by
          rw [mem_closure_parabolicCylinder_iff hT', space_ofCoords, time_ofCoords]
          exact ⟨hx, ht⟩
        have h1 := abs_le_parabolicHolderNorm hW_c21.memParabolicHolder hp
        have h2 : |η t * w (ofCoords x t)| ≤ R₀ := by
          rw [abs_mul]
          calc |η t| * |w (ofCoords x t)| ≤ 1 * R₀ :=
                mul_le_mul (abs_timeCutoff_le_one r₁' r₂ t) (hw_sup _ hp) (abs_nonneg _) zero_le_one
            _ = R₀ := one_mul _
        linarith only [abs_sub (W (ofCoords x t)) (η t * w (ofCoords x t)), h1, h2]
      have hmp := abs_le_of_parabolic_neumann_subsolution (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
        hΩ hα hT' zero_lt_one hMb le_rfl
        zero_lt_one le_rfl le_rfl (b := fun _ x ↦ b x) (fun _ _ x hx ↦ hb_bd x hx)
        (u := fun t x ↦ W (ofCoords x t) - η t * w (ofCoords x t))
        (U := fun t x ↦ W (ofCoords x t) - η t * w (ofCoords x t))
        (dt_u := fun t x ↦ parabolicTimeDeriv W (ofCoords x t) -
          (deriv η t * w (ofCoords x t) + η t * parabolicTimeDeriv w (ofCoords x t)))
        hcont_diff hbdd_diff (fun _ _ _ _ ↦ rfl)
        (fun t ht ↦ (hW_sp2 t ⟨ht.1.le, ht.2⟩).sub (contDiff_const.mul (hw_sp2 t ⟨ht.1.le, ht.2⟩)))
        (fun t ht x hx ↦ by
          have hdW := (hW_td x (subset_closure hx) t ht).hasDerivAt.hasDerivWithinAt (s := Icc 0 T')
          have hdw := (hw_td x (subset_closure hx) t ht).hasDerivAt.hasDerivWithinAt (s := Icc 0 T')
          have hdη := (hη_diff t).hasDerivAt.hasDerivWithinAt (s := Icc 0 T')
          simpa only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords] using
            hdW.fun_sub (hdη.fun_mul hdw))
        (fun t ht x hx ↦ by
          have hlap_diff : Δ (fun y ↦ W (ofCoords y t) - η t * w (ofCoords y t)) x =
              Δ (fun y ↦ W (ofCoords y t)) x - η t * Δ (fun y ↦ w (ofCoords y t)) x := by
            have heq : (fun y ↦ W (ofCoords y t) - η t * w (ofCoords y t)) =
                (fun y ↦ W (ofCoords y t)) + fun y ↦ (-η t) • w (ofCoords y t) := by
              ext y; simp [sub_eq_add_neg]
            have hsmul : Δ (fun y ↦ (-η t) • w (ofCoords y t)) x =
                (-η t) • Δ (fun y ↦ w (ofCoords y t)) x :=
              InnerProductSpace.laplacian_smul (-η t) (hw_sp2 t ⟨ht.1.le, ht.2⟩).contDiffAt
            rw [heq, (hW_sp2 t ⟨ht.1.le, ht.2⟩).contDiffAt.laplacian_add
              ((hw_sp2 t ⟨ht.1.le, ht.2⟩).const_smul (-η t)).contDiffAt, hsmul]
            simp [sub_eq_add_neg]
          have hgrad_diff : gradient (fun y ↦ W (ofCoords y t) - η t * w (ofCoords y t)) x =
              gradient (fun y ↦ W (ofCoords y t)) x -
                η t • gradient (fun y ↦ w (ofCoords y t)) x := by
            ext i
            have hfd :=
              ((hW_sp2 t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) x).hasFDerivAt.fun_sub
              (((hw_sp2 t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) x).hasFDerivAt.const_mul
                (η t))
            rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv,
              gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, hfd.fderiv,
              _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
          have h1 := hW_pde x (subset_closure hx) t ⟨ht.1.le, ht.2⟩
          have h2 := hw_pde x (subset_closure hx) t ⟨ht.1.le, ht.2⟩
          simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
            time_ofCoords, zero_mul, add_zero, g] at h1 h2
          rw [hlap_diff, hgrad_diff, inner_sub_right, real_inner_smul_right]
          have hzero_eq : parabolicTimeDeriv W (ofCoords x t) -
              (deriv η t * w (ofCoords x t) + η t * parabolicTimeDeriv w (ofCoords x t)) -
              1 * (Δ (fun y ↦ W (ofCoords y t)) x - η t * Δ (fun y ↦ w (ofCoords y t)) x) +
              (⟪b x, gradient (fun y ↦ W (ofCoords y t)) x⟫_ℝ -
                η t * ⟪b x, gradient (fun y ↦ w (ofCoords y t)) x⟫_ℝ) = 0 := by
            linear_combination h1 - η t * h2
          rw [hzero_eq, abs_zero]
          simp)
        (fun t ht q hq ↦ by
          have hgrad_diff : gradient (fun y ↦ W (ofCoords y t) - η t * w (ofCoords y t)) q =
              gradient (fun y ↦ W (ofCoords y t)) q -
                η t • gradient (fun y ↦ w (ofCoords y t)) q := by
            ext i
            have hfd :=
              ((hW_sp2 t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) q).hasFDerivAt.fun_sub
              (((hw_sp2 t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) q).hasFDerivAt.const_mul
                (η t))
            rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv,
              gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, hfd.fderiv,
              _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
          have hWbc := hW_bc q hq t ⟨ht.1.le, ht.2⟩
          rw [definingDomainBundle_outwardNormal] at hWbc
          rw [hgrad_diff, inner_sub_left, real_inner_smul_left, hWbc,
            hw_bc q hq t ⟨ht.1.le, ht.2⟩, mul_zero, sub_self])
        (fun x _ ↦ by
          dsimp only [η]
          rw [hW_init x, timeCutoff_of_le hr₁'_lt hr₁'_pos.le, zero_mul, sub_self, abs_zero])
      intro p hp
      obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT').mp hp
      have h1 := hmp p.time hpt p.space hpx
      simp only [ofCoords_space_time, zero_div, max_self] at h1
      have h0 : |W p - η p.time * w p| = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    -- On `[r₂, T']`, `W ∘ timeShift r₂ = w ∘ timeShift r₂`
    have hW_eq_w_r2 : EqOn (fun p ↦ w (timeShift r₂ p)) (fun p ↦ W (timeShift r₂ p))
        (closure (parabolicCylinder Ω (T' - r₂))) := fun p hp ↦ by
      obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hTr₂_pos).mp hp
      have hsh : timeShift r₂ p ∈ closure (parabolicCylinder Ω T') := by
        rw [mem_closure_parabolicCylinder_iff hT', space_timeShift, time_timeShift]
        exact ⟨hpx, ⟨by linarith only [hpt.1, hr₁'_pos, hr₁'_lt], by linarith only [hpt.2]⟩⟩
      have hη1 : η (timeShift r₂ p).time = 1 := by
        rw [time_timeShift]; exact timeCutoff_of_ge hr₁'_lt (by linarith only [hpt.1])
      dsimp only
      rw [hW_eq_ηw (timeShift r₂ p) hsh, hη1, one_mul]
    have hW_r2_c21 : MemParabolicC21Holder δ' Ω (T' - r₂) (fun p ↦ W (timeShift r₂ p)) :=
      (memParabolicInteriorC21Holder_iff.mp hW_c21.memParabolicInteriorC21Holder).2.2.2 r₂
        ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩
    have hW_r2_sup : ∀ p ∈ closure (parabolicCylinder Ω (T' - r₂)),
        |W (timeShift r₂ p)| ≤ R₀ := fun p hp ↦ by
      have heq : w (timeShift r₂ p) = W (timeShift r₂ p) := hW_eq_w_r2 hp
      rw [← heq]
      obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hTr₂_pos).mp hp
      exact hw_sup (timeShift r₂ p) (by
        rw [mem_closure_parabolicCylinder_iff hT', space_timeShift, time_timeShift]
        exact ⟨hpx, ⟨by linarith only [hpt.1, hr₁'_pos, hr₁'_lt], by linarith only [hpt.2]⟩⟩)
    set G_W : ℝ := C_p * parabolicHolderNorm δ' Ω T' g
    have hGW_nn : 0 ≤ G_W := mul_nonneg (by linarith only [hCp_ge1]) (by
      rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg)
    have hW_r2_grad : ∀ t ∈ Icc (0 : ℝ) (T' - r₂), ∀ z : EuclideanSpace ℝ (Fin d),
        ‖gradient (fun y ↦ W (timeShift r₂ (ofCoords y t))) z‖ ≤ G_W := fun t ht z ↦ by
      have ht' : t + r₂ ∈ Icc (0 : ℝ) T' :=
        ⟨by linarith only [ht.1, hr₁'_pos, hr₁'_lt], by linarith only [ht.2]⟩
      simpa only [timeShift_ofCoords] using hW_grad_le (t + r₂) ht' z
    have hW_r2_c21_le : parabolicC21HolderNorm δ' Ω (T' - r₂) (fun p ↦ W (timeShift r₂ p)) ≤
        G_W :=
      (parabolicC21HolderNorm_timeShift_le hW_c21 ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩).trans hW_c21_le
    set ε : ℝ := (8 * C_p * A_coef * d_r⁻¹)⁻¹
    have hε0 : 0 < ε := inv_pos.mpr (by positivity)
    have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by
      calc (1 : ℝ) ≤ 8 * 1 * 1 * 1 := by norm_num
        _ ≤ 8 * C_p * A_coef * d_r⁻¹ :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCp_ge1 (by norm_num))
              hAcoef_ge1 zero_le_one (by positivity)) hdinv_ge1 zero_le_one (by positivity))
    have hinterp := parabolicHolderNorm_le_eps_interp_global hδ'0 hδ'half hTr₂_pos hR₀ hGW_nn
      hε0 hε1 hW_r2_c21 hW_r2_sup hW_r2_grad
    rw [parabolicHolderNorm_congr_eqOn hW_eq_w_r2]
    have hmax_W : max G_W (parabolicC21HolderNorm δ' Ω (T' - r₂) (fun p ↦ W (timeShift r₂ p))) =
        G_W := max_eq_left hW_r2_c21_le
    rw [hmax_W] at hinterp
    have hε_inv : ε⁻¹ = 8 * C_p * A_coef * d_r⁻¹ := inv_inv _
    have hmono : M_sh1' ≤ parabolicHolderNorm δ' Ω (T' - r₁) (fun p ↦ w (timeShift r₁ p)) :=
      parabolicHolderNorm_timeShift_mono hr₁_pos.le hr₁'_ge (hr₁'_lt.trans hr₂_lt) hw_r1_h
    have hε_GW : ε * G_W ≤ (1 / 8 : ℝ) * M_sh1' + C_p * B_rhs * d_r⁻¹ ^ 2 := by
      have h1 : ε * G_W ≤ ε * (C_p * (A_coef * d_r⁻¹ * M_sh1' + B_rhs * d_r⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_le (by linarith only [hCp_ge1]))
          hε0.le
      have hcancel1 : ε * (C_p * (A_coef * d_r⁻¹ * M_sh1')) = (1 / 8 : ℝ) * M_sh1' := by
        have hne : 8 * C_p * A_coef * d_r⁻¹ ≠ 0 := by positivity
        dsimp only [ε]; field_simp [hne]
      have h2 : ε * (C_p * (B_rhs * d_r⁻¹ ^ 2)) ≤ C_p * B_rhs * d_r⁻¹ ^ 2 := by
        have hnn : 0 ≤ C_p * (B_rhs * d_r⁻¹ ^ 2) := by positivity
        calc ε * (C_p * (B_rhs * d_r⁻¹ ^ 2)) ≤ 1 * (C_p * (B_rhs * d_r⁻¹ ^ 2)) :=
              mul_le_mul_of_nonneg_right hε1 hnn
          _ = C_p * B_rhs * d_r⁻¹ ^ 2 := by ring
      have hexp : ε * (C_p * (A_coef * d_r⁻¹ * M_sh1' + B_rhs * d_r⁻¹ ^ 2)) =
          ε * (C_p * (A_coef * d_r⁻¹ * M_sh1')) + ε * (C_p * (B_rhs * d_r⁻¹ ^ 2)) := by ring
      linarith only [h1, hcancel1, h2, hexp]
    have h20 : 20 * ε⁻¹ * R₀ ≤ 160 * C_p * A_coef * R₀ * d_r⁻¹ ^ 2 := by
      rw [hε_inv]
      have hle : 160 * C_p * A_coef * R₀ * d_r⁻¹ ≤ 160 * C_p * A_coef * R₀ * d_r⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left hdinv_le_sq (by positivity)
      have hrew : 20 * (8 * C_p * A_coef * d_r⁻¹) * R₀ = 160 * C_p * A_coef * R₀ * d_r⁻¹ := by
        ring
      linarith only [hle, hrew]
    have hCstep_eq : C_step * d_r⁻¹ ^ 2 =
        C_p * B_rhs * d_r⁻¹ ^ 2 + 160 * C_p * A_coef * R₀ * d_r⁻¹ ^ 2 := by
      dsimp only [C_step]; ring
    linarith only [hinterp, hε_GW, h20, hmono, hCstep_eq]
  -- Apply Simon's dyadic absorption along `t_k = τ / 2^k`
  let tseq : ℕ → ℝ := fun k ↦ τ / (2 : ℝ) ^ k
  let a : ℕ → ℝ := fun k ↦
    parabolicHolderNorm δ' Ω (T' - tseq k) (fun p ↦ w (timeShift (tseq k) p))
  have ht_pos : ∀ k, 0 < tseq k := fun k ↦ div_pos hτ.1 (by positivity)
  have ht_le_τ : ∀ k, tseq k ≤ τ := fun k ↦
    div_le_self hτ.1.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have ht_lt_T' : ∀ k, tseq k < T' := fun k ↦ (ht_le_τ k).trans_lt hτ.2
  have hstep_a : ∀ k : ℕ,
      a k ≤ (1 / 8 : ℝ) * a (k + 1) + (4 * C_step * (min 1 τ)⁻¹ ^ 2) * (4 : ℝ) ^ k := by
    intro k
    have hlt : tseq (k + 1) < tseq k := by
      dsimp only [tseq]
      rw [pow_succ, ← div_div]
      exact half_lt_self (div_pos hτ.1 (by positivity))
    have hdiff_eq : tseq k - tseq (k + 1) = τ / (2 : ℝ) ^ (k + 1) := by
      dsimp only [tseq]; rw [pow_succ]; ring
    have h1 := hsingle (tseq (k + 1)) (tseq k) (ht_pos (k + 1)) hlt (ht_lt_T' k)
    rw [hdiff_eq] at h1
    have hmin_ge : min 1 τ / (2 : ℝ) ^ (k + 1) ≤ min 1 (τ / (2 : ℝ) ^ (k + 1)) := by
      refine le_min ?_ ?_
      · exact (div_le_self (le_min zero_le_one hτ.1.le)
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (min_le_left _ _)
      · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have hmin_pos : 0 < min 1 τ / (2 : ℝ) ^ (k + 1) :=
      div_pos (lt_min zero_lt_one hτ.1) (by positivity)
    have hinv_le : (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ≤ (min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1) := by
      have h2 := inv_anti₀ hmin_pos hmin_ge
      refine h2.trans_eq ?_
      rw [inv_div, div_eq_inv_mul, mul_comm]
    have hsq_le : (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ^ 2 ≤
        (min 1 τ)⁻¹ ^ 2 * (4 : ℝ) ^ (k + 1) := by
      have hnn_inv : 0 ≤ (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ :=
        inv_nonneg.mpr (le_min zero_le_one (div_nonneg hτ.1.le (by positivity)))
      have h2 := pow_le_pow_left₀ hnn_inv hinv_le 2
      calc (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ^ 2
          ≤ ((min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1)) ^ 2 := h2
        _ = (min 1 τ)⁻¹ ^ 2 * ((2 : ℝ) ^ 2) ^ (k + 1) := by
            rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
        _ = (min 1 τ)⁻¹ ^ 2 * (4 : ℝ) ^ (k + 1) := by norm_num
    have h4pow : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
    refine h1.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hsq_le hCstep_nn
    rw [h4pow] at hmul
    have hrew : C_step * ((min 1 τ)⁻¹ ^ 2 * (4 * (4 : ℝ) ^ k)) =
        4 * C_step * (min 1 τ)⁻¹ ^ 2 * (4 : ℝ) ^ k := by ring
    dsimp only [a]
    linarith only [hmul, hrew]
  have ha_bdd : ∀ k, a k ≤ parabolicHolderNorm δ' Ω T' w := fun k ↦ by
    have hts0 : (fun p ↦ w (timeShift (0 : ℝ) p)) = w := funext fun p ↦ by
      rw [timeShift_zero]; rfl
    have h1 := parabolicHolderNorm_timeShift_mono (r₁ := 0) (r₂ := tseq k) le_rfl (ht_pos k).le
      (ht_lt_T' k) (by rw [sub_zero, hts0]; exact hw.memParabolicHolder)
    rwa [sub_zero, hts0] at h1
  have ha_rec := geom_absorb_recursion' hstep_a
  set B_rec : ℝ := 4 * C_step * (min 1 τ)⁻¹ ^ 2
  have hBrec_nn : 0 ≤ B_rec := by positivity
  have ha0_le : ∀ K : ℕ, a 0 ≤ (1 / 8 : ℝ) ^ K * parabolicHolderNorm δ' Ω T' w + 2 * B_rec := by
    intro K
    have h1 := ha_rec K
    have h2 : (1 / 8 : ℝ) ^ K * a K ≤ (1 / 8 : ℝ) ^ K * parabolicHolderNorm δ' Ω T' w :=
      mul_le_mul_of_nonneg_left (ha_bdd K) (by positivity)
    have h3 : 2 * B_rec * (1 - (1 / 2 : ℝ) ^ K) ≤ 2 * B_rec := by
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
      have h4 : 0 ≤ 2 * B_rec * (1 / 2 : ℝ) ^ K := by positivity
      linarith only [h4]
    linarith only [h1, h2, h3]
  have htend_rhs : Tendsto (fun K : ℕ ↦ (1 / 8 : ℝ) ^ K * parabolicHolderNorm δ' Ω T' w +
      2 * B_rec) atTop (𝓝 (0 + 2 * B_rec)) := by
    have h1 : Tendsto (fun K : ℕ ↦ (1 / 8 : ℝ) ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := (h1.mul_const (parabolicHolderNorm δ' Ω T' w)).add
      (tendsto_const_nhds (x := 2 * B_rec))
    simpa only [zero_mul] using h2
  have hfinal : a 0 ≤ 2 * B_rec := by
    have h := ge_of_tendsto htend_rhs (Eventually.of_forall ha0_le)
    linarith only [h]
  have ha0_eq : a 0 = parabolicHolderNorm δ' Ω (T' - τ) (fun p ↦ w (timeShift τ p)) := by
    simp [a, tseq]
  rw [← ha0_eq]
  refine hfinal.trans_eq ?_
  dsimp only [C_boot, B_rec]; ring

end UniformInteriorBootstrap

end PaperLib.PDE

end
