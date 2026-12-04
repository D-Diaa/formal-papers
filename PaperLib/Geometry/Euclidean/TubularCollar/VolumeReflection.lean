/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.TubularCollar.CmDomain

import Mathlib.Analysis.Calculus.ParametricIntegral
import PaperLib.Geometry.Euclidean.TubularCollar.FlowCollar
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Volume-Preserving Boundary Collar Reflections

Construction of orientation-reversing volume-preserving boundary collar reflections
($\det D\Phi = -1$) on bounded $C^m$ domains $\Omega \subset \mathbb{R}^n$ ($n \ge 1$,
$m \ge 2$) without derivative loss, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Separable Jacobian integral profile**: solving
   $\int_0^{\varphi(y, s)} \det D_x\psi_\tau(y)\,d\tau = -\int_0^s \det D_x\psi_\tau(y)\,d\tau$
   along the smooth outward-transversal flow $\psi_\tau$ produces a $C^\infty$ involutive
   reparametrization $\varphi(y, s)$ exchanging $s < 0$ and $s > 0$ with
   $\partial_s \varphi(y, s) = -\det D_x\psi_s(y) / \det D_x\psi_{\varphi(y, s)}(y)$.
2. **Volume-preserving collar reflection**
   (`PaperLib.EuclideanGeometry.exists_volumePreserving_collarReflection`): composing $\varphi$
   with the $C^m$ flow-box coordinates $(\sigma(x), y_X(x))$ yields a $C^m$ collar
   diffeomorphism $\Phi_{\mathrm{collar}}(x) = \psi_{\varphi(y_X(x), \sigma(x))}(y_X(x))$ with
   $\det D\Phi_{\mathrm{collar}} = -1$, extended to $\Omega \setminus B_\epsilon(\partial\Omega)$
   by an affine reflection-translation into $(\overline{\Omega})^c \setminus V$.

## Main results

- `PaperLib.EuclideanGeometry.exists_volumePreserving_collarReflection`: existence of
  $\epsilon, \epsilon' > 0$, an open exterior set $V \subseteq (\overline{\Omega})^c$, and a
  Borel-measurable map $\Phi$ with bounded image $\Phi(\Omega)$ mapping $\Omega$ into
  $(\overline{\Omega})^c$ and restricting on $B_\epsilon(\partial\Omega) \cap \Omega$ to a $C^m$
  (and $C^{m-1}$) diffeomorphism onto $V$ covering
  $B_{\epsilon'}(\partial\Omega) \cap (\overline{\Omega})^c$ with $\det D\Phi = -1$.

## References

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
- M. C. Delfour and J.-P. Zolésio, *Shapes and Geometries*, Advances in Design and Control,
  SIAM, 2011, `doi:10.1137/1.9780898719826`.
- S. G. Krantz and H. R. Parks, *Distance to $C^k$ hypersurfaces*, J. Differential Equations
  **40** (1981), no. 1, 116–120, `doi:10.1016/0022-0396(81)90013-9`.
- R. L. Foote, *Regularity of the distance function*, Proc. Amer. Math. Soc. **92** (1984),
  no. 1, 153–155, `doi:10.1090/s0002-9939-1984-0749908-9`.
- H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. **93** (1959), 418–491,
  `doi:10.1090/s0002-9947-1959-0110078-1`.

## Tags

tubular neighborhood, collar reflection, volume-preserving diffeomorphism, boundary collar
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

section SeparableJacobianReflection

private lemma contDiff_flow_det_fderiv {n : ℕ}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (fderiv ℝ (fun x ↦ ODE.globalSolution X hX_lip x q.1) q.2).det) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : E × ℝ → E := fun p ↦ ODE.globalSolution X hX_lip p.1 p.2
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  have hΦ_C : ContDiff ℝ ∞ Φ := ODE.contDiff_globalSolution X hX_lip hX_C1
  have hfd_C : ContDiff ℝ ∞ (fun q : ℝ × E ↦
      (fderiv ℝ Φ (q.2, q.1)).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    (((contDiff_infty_iff_fderiv.mp hΦ_C).2.comp (contDiff_snd.prodMk contDiff_fst)).clm_comp
      contDiff_const)
  have hJ_eq : (fun q : ℝ × E ↦
      (fderiv ℝ (fun x ↦ ODE.globalSolution X hX_lip x q.1) q.2).det) =
      fun q : ℝ × E ↦ ((fderiv ℝ Φ (q.2, q.1)).comp (ContinuousLinearMap.inl ℝ E ℝ)).det := by
    ext ⟨τ, y⟩
    have h1 : HasFDerivAt (fun z : E ↦ Φ (z, τ))
        ((fderiv ℝ Φ (y, τ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) y := by
      have h2 : HasFDerivAt Φ (fderiv ℝ Φ (y, τ)) (y, τ) :=
        ((hΦ_C.differentiable (by simp)) (y, τ)).hasFDerivAt
      exact h2.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y τ)
    dsimp [Φ]
    rw [h1.fderiv]
  rw [hJ_eq]
  let k := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin k) ℝ E := stdOrthonormalBasis ℝ E
  have hdet_eq : ∀ L : E →L[ℝ] E, L.det =
      ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∏ i : Fin k, b.repr (L (b i)) (σ i) := by
    intro L
    have h1 : L.det = (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap).det :=
      (LinearMap.det_toMatrix b.toBasis L.toLinearMap).symm
    rw [h1, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [LinearMap.toMatrix_apply]
  have hrew : (fun q : ℝ × E ↦
      ((fderiv ℝ Φ (q.2, q.1)).comp (ContinuousLinearMap.inl ℝ E ℝ)).det) =
      fun q : ℝ × E ↦ ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∏ i : Fin k, b.repr
          (((fderiv ℝ Φ (q.2, q.1)).comp (ContinuousLinearMap.inl ℝ E ℝ)) (b i)) (σ i) := by
    ext q; exact hdet_eq _
  rw [hrew]
  have hfinprod : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ × E → ℝ),
      (∀ i ∈ s, ContDiff ℝ ∞ (f i)) → ContDiff ℝ ∞ (fun q ↦ ∏ i ∈ s, f i q) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul (Equiv.Perm.sign σ) ?_
  refine hfinprod Finset.univ _ fun i _ ↦ ?_
  let coord : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin k ↦ ℝ) (σ i)).comp
      (b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.apply ℝ E (b i)))
  exact coord.contDiff.comp hfd_C

private lemma exists_separable_jacobian_profile {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_comp : IsCompact (frontier Ω)) (hΩ_ne : (frontier Ω).Nonempty)
    {τ₂ : ℝ} (hτ₂_pos : 0 < τ₂)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hX_C : ContDiff ℝ ⊤ X) (hX_lip : LipschitzWith K X) :
    let ψ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun τ x ↦ ODE.globalSolution X hX_lip x τ
    let J : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun τ y ↦ (fderiv ℝ (ψ τ) y).det
    ∃ (δ₀ δ₁ : ℝ) (W_φ : Set (EuclideanSpace ℝ (Fin n) × ℝ))
        (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 < δ₁ ∧ δ₁ < δ₀ ∧ δ₀ < τ₂ ∧ IsOpen W_φ ∧
      frontier Ω ×ˢ Ioo (-δ₀) δ₀ ⊆ W_φ ∧
      ContDiffOn ℝ ∞ (Function.uncurry φ) W_φ ∧
      (∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-δ₀) δ₀,
        φ y s ∈ Ioo (-τ₂) τ₂ ∧
        ∫ τ in (0 : ℝ)..φ y s, J τ y = - ∫ τ in (0 : ℝ)..s, J τ y ∧
        φ y 0 = 0 ∧
        (0 < φ y s ↔ s < 0) ∧ (φ y s = 0 ↔ s = 0) ∧ (φ y s < 0 ↔ 0 < s) ∧
        deriv (φ y) s = - J s y / J (φ y s) y ∧
        (φ y s ∈ Ioo (-δ₀) δ₀ → φ y (φ y s) = s)) ∧
      (∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-δ₁) δ₁, φ y s ∈ Ioo (-δ₀) δ₀) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let ψ : ℝ → E → E := fun τ x ↦ ODE.globalSolution X hX_lip x τ
  let J : ℝ → E → ℝ := fun τ y ↦ (fderiv ℝ (ψ τ) y).det
  have hJ_pos : ∀ τ y, 0 < J τ y := fun τ y ↦ flow_det_fderiv_pos hX_C hX_lip τ y
  have hJ_C : ContDiff ℝ ∞ (Function.uncurry J) := contDiff_flow_det_fderiv hX_C hX_lip
  let A : E → ℝ → ℝ := fun y u ↦ ∫ τ in (0 : ℝ)..u, J τ y
  have hA_eq : ∀ y u, A y u = u * ∫ s in Set.Ioc (0 : ℝ) 1, J (u * s) y := by
    intro y u
    dsimp [A]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases hu : u = 0
    · simp [hu]
    · have hcomp := intervalIntegral.integral_comp_mul_left (fun τ ↦ J τ y) hu (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [hcomp, mul_inv_cancel_left₀ hu]
  have hA_C : ContDiff ℝ ∞ (Function.uncurry A) := by
    have hparam : ContDiff ℝ ∞ (fun p : E × ℝ ↦ ∫ s in Set.Ioc (0 : ℝ) 1, J (p.2 * s) p.1) :=
      ContDiff.parametric_integral (n := ⊤) (μ := volume)
        (f := fun (p : E × ℝ) (s : ℝ) ↦ J (p.2 * s) p.1)
        isCompact_Icc Set.Ioc_subset_Icc_self (by simp)
        (hJ_C.comp ((contDiff_fst.snd.mul contDiff_snd).prodMk contDiff_fst.fst))
    have heq : Function.uncurry A =
        fun p : E × ℝ ↦ p.2 * ∫ s in Set.Ioc (0 : ℝ) 1, J (p.2 * s) p.1 := by
      ext ⟨y, u⟩; exact hA_eq y u
    rw [heq]
    exact contDiff_snd.mul hparam
  have hA_zero : ∀ y, A y 0 = 0 := fun y ↦ by simp [A]
  have hA_deriv : ∀ y u, HasDerivAt (A y) (J u y) u := by
    intro y u
    have hcont : Continuous (fun τ ↦ J τ y) :=
      hJ_C.continuous.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable _ _) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hA_strictMono : ∀ y, StrictMono (A y) := fun y ↦
    strictMono_of_deriv_pos fun u ↦ by rw [(hA_deriv y u).deriv]; exact hJ_pos u y
  have hA_neg_lt : ∀ y, A y (-τ₂) < 0 := fun y ↦ by
    simpa [hA_zero y] using hA_strictMono y (neg_lt_zero.mpr hτ₂_pos)
  have hA_pos_gt : ∀ y, 0 < A y τ₂ := fun y ↦ by
    simpa [hA_zero y] using hA_strictMono y hτ₂_pos
  have hA_neg_cont : Continuous (fun y : E ↦ A y (-τ₂)) :=
    hA_C.continuous.comp (continuous_id.prodMk continuous_const)
  have hA_pos_cont : Continuous (fun y : E ↦ A y τ₂) :=
    hA_C.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨y_min_p, _, hy_min_p_le⟩ :=
    hΩ_comp.exists_isMinOn hΩ_ne hA_pos_cont.continuousOn
  obtain ⟨y_max_n, _, hy_max_n_ge⟩ :=
    hΩ_comp.exists_isMaxOn hΩ_ne hA_neg_cont.continuousOn
  let M_cap : ℝ := min (A y_min_p τ₂) (-A y_max_n (-τ₂)) / 2
  have hM_cap_pos : 0 < M_cap :=
    half_pos (lt_min (hA_pos_gt y_min_p) (neg_pos.mpr (hA_neg_lt y_max_n)))
  have hloc_δ₀ : ∀ y : frontier Ω, ∃ δ > 0, ∀ z ∈ Metric.ball y.1 δ, ∀ s ∈ Ioo (-δ) δ,
      |A z s| < M_cap := by
    intro y
    obtain ⟨U, V, hU, hV, hyU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp (isOpen_Ioo.preimage hA_C.continuous) y.1 0
        (by change A y.1 0 ∈ Ioo (-M_cap) M_cap; rw [hA_zero]; exact ⟨by linarith, hM_cap_pos⟩)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU y.1 hyU
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hV 0 h0V
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz s hs ↦ ?_⟩
    have hzU : z ∈ U :=
      hδ₁_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)))
    have hsV : s ∈ V := hδ₂_sub (by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ⟨by linarith [hs.1, min_le_right δ₁ δ₂], by linarith [hs.2, min_le_right δ₁ δ₂]⟩)
    have hmem : Function.uncurry A (z, s) ∈ Ioo (-M_cap) M_cap := hUV ⟨hzU, hsV⟩
    exact abs_lt.mpr hmem
  choose δ_y hδ_y_pos hδ_y_bound using hloc_δ₀
  obtain ⟨s_δ, hs_δ⟩ := hΩ_comp.elim_finite_subcover
    (fun y : frontier Ω ↦ Metric.ball y.1 (δ_y y)) (fun _ ↦ Metric.isOpen_ball)
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (hδ_y_pos ⟨η, hη⟩)⟩
  let δ_raw : ℝ := s_δ.attach.inf'
    (by
      obtain ⟨η₀, hη₀⟩ := hΩ_ne
      obtain ⟨y₀, hy₀s, _⟩ := mem_iUnion₂.mp (hs_δ hη₀)
      exact ⟨⟨y₀, hy₀s⟩, Finset.mem_attach _ _⟩)
    (fun y ↦ δ_y y.1)
  have hδ_raw_pos : 0 < δ_raw := by
    rw [Finset.lt_inf'_iff]; intro y _; exact hδ_y_pos y.1
  let δ₀ : ℝ := min (τ₂ / 2) (δ_raw / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hτ₂_pos) (half_pos hδ_raw_pos)
  have hδ₀_lt_τ₂ : δ₀ < τ₂ := (min_le_left _ _).trans_lt (half_lt_self hτ₂_pos)
  have hA_bound : ∀ y ∈ frontier Ω, ∀ s ∈ Icc (-δ₀) δ₀,
      A y (-τ₂) < -A y s ∧ -A y s < A y τ₂ := by
    intro y hy s hs
    obtain ⟨yi, hyi_s, hy_ball⟩ := mem_iUnion₂.mp (hs_δ hy)
    have hδ₀_le : δ₀ ≤ δ_y yi / 2 :=
      (min_le_right _ _).trans
        (div_le_div_of_nonneg_right
          (Finset.inf'_le (fun z : s_δ ↦ δ_y z.1) (Finset.mem_attach s_δ ⟨yi, hyi_s⟩)) zero_le_two)
    have habs : |A y s| < M_cap :=
      hδ_y_bound yi y hy_ball s
        ⟨by linarith [hs.1, hδ_y_pos yi], by linarith [hs.2, hδ_y_pos yi]⟩
    have h1 : A y_min_p τ₂ ≤ A y τ₂ := hy_min_p_le hy
    have h2 : A y (-τ₂) ≤ A y_max_n (-τ₂) := hy_max_n_ge hy
    have hM1 : M_cap < A y_min_p τ₂ := by
      have := hA_pos_gt y_min_p; dsimp [M_cap]
      linarith [min_le_left (A y_min_p τ₂) (-A y_max_n (-τ₂))]
    have hM2 : M_cap < -A y_max_n (-τ₂) := by
      have := hA_neg_lt y_max_n; dsimp [M_cap]
      linarith [min_le_right (A y_min_p τ₂) (-A y_max_n (-τ₂))]
    have habs' := abs_lt.mp habs
    exact ⟨by linarith, by linarith⟩
  let F : (E × ℝ) × ℝ → ℝ := fun q ↦ A q.1.1 q.2 + A q.1.1 q.1.2
  have hF_C : ContDiff ℝ ∞ F :=
    (hA_C.comp (contDiff_fst.fst.prodMk contDiff_snd)).add
      (hA_C.comp (contDiff_fst.fst.prodMk contDiff_fst.snd))
  have hex_root : ∀ p : frontier Ω × Icc (-δ₀) δ₀,
      ∃ u ∈ Ioo (-τ₂) τ₂, A p.1.1 u + A p.1.1 p.2.1 = 0 := by
    rintro ⟨⟨y, hy⟩, ⟨s, hs⟩⟩
    obtain ⟨hlt1, hlt2⟩ := hA_bound y hy s hs
    have hmem_Icc : -A y s ∈ Icc (A y (-τ₂)) (A y τ₂) := ⟨hlt1.le, hlt2.le⟩
    have hAy_cont : Continuous (A y) :=
      hA_C.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨u, hu_Icc, hu_eq⟩ :=
      intermediate_value_Icc (by linarith : -τ₂ ≤ τ₂) hAy_cont.continuousOn hmem_Icc
    have hu_ne1 : u ≠ -τ₂ := fun h ↦ by rw [h] at hu_eq; linarith
    have hu_ne2 : u ≠ τ₂ := fun h ↦ by rw [h] at hu_eq; linarith
    refine ⟨u, ⟨lt_of_le_of_ne hu_Icc.1 hu_ne1.symm, lt_of_le_of_ne hu_Icc.2 hu_ne2⟩, ?_⟩
    linarith
  choose u_root hu_root_Ioo hu_root_eq using hex_root
  have hloc_φ : ∀ p : frontier Ω × Icc (-δ₀) δ₀, ∃ (U : Set (E × ℝ)) (φp : E × ℝ → ℝ),
      IsOpen U ∧ (p.1.1, p.2.1) ∈ U ∧ ContDiffOn ℝ ∞ φp U ∧
      ∀ q ∈ U, φp q ∈ Ioo (-τ₂) τ₂ ∧ A q.1 (φp q) + A q.1 q.2 = 0 := by
    intro p
    let pt : (E × ℝ) × ℝ := ((p.1.1, p.2.1), u_root p)
    have hF_at : ContDiffAt ℝ ∞ F pt := hF_C.contDiffAt
    have hF_val : F pt = 0 := hu_root_eq p
    have hd_u : HasDerivAt (fun u : ℝ ↦ F ((p.1.1, p.2.1), u)) (J (u_root p) p.1.1) (u_root p) := by
      dsimp [F]
      exact (hA_deriv p.1.1 (u_root p)).add_const (A p.1.1 p.2.1)
    let c₀ : ℝ := J (u_root p) p.1.1
    have hc₀_ne : c₀ ≠ 0 := (hJ_pos (u_root p) p.1.1).ne'
    have h_inv : (fderiv ℝ F pt ∘L ContinuousLinearMap.inr ℝ (E × ℝ) ℝ).IsInvertible := by
      have heq_clm : fderiv ℝ F pt ∘L ContinuousLinearMap.inr ℝ (E × ℝ) ℝ =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c₀ := by
        refine ContinuousLinearMap.ext fun α ↦ ?_
        have hcomp := ((hF_at.differentiableAt (by simp)).hasFDerivAt.comp (u_root p)
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) (p.1.1, p.2.1) (u_root p))).unique hd_u
        have h1 := DFunLike.congr_fun hcomp α
        simpa [smul_eq_mul, mul_comm] using h1
      rw [heq_clm]
      refine ⟨(LinearEquiv.ofBijective
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c₀).toLinearMap
        ⟨fun a b h ↦ mul_right_cancel₀ hc₀_ne (by simpa [smul_eq_mul] using h),
         fun b ↦ ⟨b / c₀, by simp [smul_eq_mul, div_mul_cancel₀ _ hc₀_ne]⟩⟩
        ).toContinuousLinearEquiv, ?_⟩
      refine ContinuousLinearMap.ext fun α ↦ ?_
      simp [smul_eq_mul]
    obtain ⟨U₁, hU₁_open, hpU₁, hφp_C⟩ :=
      ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hF_C.contDiffOn isOpen_univ
        (mem_univ pt) (by simp) h_inv
    let φp : E × ℝ → ℝ := hF_at.implicitFunction (by simp) h_inv
    have hφp0 : φp (p.1.1, p.2.1) = u_root p := hF_at.implicitFunction_apply_self (by simp) h_inv
    have hev_eq : ∀ᶠ q in 𝓝 (p.1.1, p.2.1), F (q, φp q) = 0 := by
      simpa [hF_val, φp] using hF_at.eventually_apply_implicitFunction (by simp) h_inv
    have hcont_φp : ContinuousAt φp (p.1.1, p.2.1) :=
      (hφp_C.continuousOn).continuousAt (hU₁_open.mem_nhds hpU₁)
    have hev_Ioo : ∀ᶠ q in 𝓝 (p.1.1, p.2.1), φp q ∈ Ioo (-τ₂) τ₂ :=
      hcont_φp.eventually (isOpen_Ioo.mem_nhds (by rw [hφp0]; exact hu_root_Ioo p))
    obtain ⟨U₂, hU₂_sub, hU₂_open, hpU₂⟩ := mem_nhds_iff.mp (hev_eq.and hev_Ioo)
    refine ⟨U₁ ∩ U₂, φp, hU₁_open.inter hU₂_open, ⟨hpU₁, hpU₂⟩,
      hφp_C.mono inter_subset_left, fun q hq ↦ ?_⟩
    exact ⟨(hU₂_sub hq.2).2, (hU₂_sub hq.2).1⟩
  choose U_φ φ_loc hU_φ_open hp_U_φ hφ_loc_C hφ_loc_prop using hloc_φ
  let K_prod : Set (E × ℝ) := frontier Ω ×ˢ Icc (-δ₀) δ₀
  have hK_comp : IsCompact K_prod := hΩ_comp.prod isCompact_Icc
  obtain ⟨s_φ, hs_φ⟩ := hK_comp.elim_finite_subcover
    (fun p : frontier Ω × Icc (-δ₀) δ₀ ↦ U_φ p) (fun p ↦ hU_φ_open p)
    fun q hq ↦ mem_iUnion.mpr ⟨⟨⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩⟩, hp_U_φ ⟨⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩⟩⟩
  let W_φ : Set (E × ℝ) := ⋃ p ∈ s_φ, U_φ p
  have hW_φ_open : IsOpen W_φ := isOpen_biUnion fun p _ ↦ hU_φ_open p
  have hW_φ_sub : frontier Ω ×ˢ Ioo (-δ₀) δ₀ ⊆ W_φ :=
    (Set.prod_mono_right Ioo_subset_Icc_self).trans hs_φ
  let φ_unc : E × ℝ → ℝ := fun q ↦
    if hq : ∃ p ∈ s_φ, q ∈ U_φ p then φ_loc hq.choose q else 0
  have hφ_agree : ∀ p ∈ s_φ, EqOn φ_unc (φ_loc p) (U_φ p) := by
    intro p hp q hq
    have hex : ∃ r ∈ s_φ, q ∈ U_φ r := ⟨p, hp, hq⟩
    dsimp [φ_unc]
    rw [dite_eq_left hex]
    have h1 := (hφ_loc_prop hex.choose q hex.choose_spec.2).2
    have h2 := (hφ_loc_prop p q hq).2
    exact (hA_strictMono q.1).injective (by linarith)
  have hφ_C : ContDiffOn ℝ ∞ φ_unc W_φ := by
    intro q hq
    obtain ⟨p, hps, hqU⟩ := mem_iUnion₂.mp hq
    have hcont_at : ContDiffAt ℝ ∞ (φ_loc p) q :=
      (hφ_loc_C p).contDiffAt ((hU_φ_open p).mem_nhds hqU)
    have hev : φ_unc =ᶠ[𝓝 q] φ_loc p := by
      filter_upwards [(hU_φ_open p).mem_nhds hqU] with z hz
      exact hφ_agree p hps hz
    exact (hcont_at.congr_of_eventuallyEq hev).contDiffWithinAt
  let φ : E → ℝ → ℝ := fun y s ↦ φ_unc (y, s)
  have hφ_prop : ∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-δ₀) δ₀,
      φ y s ∈ Ioo (-τ₂) τ₂ ∧
      ∫ τ in (0 : ℝ)..φ y s, J τ y = - ∫ τ in (0 : ℝ)..s, J τ y ∧
      φ y 0 = 0 ∧
      (0 < φ y s ↔ s < 0) ∧ (φ y s = 0 ↔ s = 0) ∧ (φ y s < 0 ↔ 0 < s) ∧
      deriv (φ y) s = - J s y / J (φ y s) y ∧
      (φ y s ∈ Ioo (-δ₀) δ₀ → φ y (φ y s) = s) := by
    intro y hy s hs
    have hys_W : (y, s) ∈ W_φ := hW_φ_sub ⟨hy, hs⟩
    obtain ⟨p, hps, hys_U⟩ := mem_iUnion₂.mp hys_W
    have hφ_eq : φ y s = φ_loc p (y, s) := hφ_agree p hps hys_U
    obtain ⟨hmem_τ, hA_sum⟩ := hφ_loc_prop p (y, s) hys_U
    rw [← hφ_eq] at hmem_τ hA_sum
    have hA_eq_neg : A y (φ y s) = -A y s := by linarith
    have hφ0 : φ y 0 = 0 := by
      have h0_W : (y, (0 : ℝ)) ∈ W_φ := hW_φ_sub ⟨hy, ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩⟩
      obtain ⟨p₀, hp₀s, hy0_U⟩ := mem_iUnion₂.mp h0_W
      have h0_sum := (hφ_loc_prop p₀ (y, 0) hy0_U).2
      rw [← hφ_agree p₀ hp₀s hy0_U] at h0_sum
      have h0_eq : A y (φ y 0) = A y 0 := by
        rw [hA_zero y]
        linarith [show A y (φ y 0) + A y 0 = 0 from h0_sum, hA_zero y]
      exact (hA_strictMono y).injective h0_eq
    have hA_neg : A y s < 0 ↔ s < 0 := by
      simpa [hA_zero y] using (hA_strictMono y).lt_iff_lt (a := s) (b := 0)
    have hA_eq0 : A y s = 0 ↔ s = 0 := by
      simpa [hA_zero y] using (hA_strictMono y).injective.eq_iff (a := s) (b := 0)
    have hA_pos : 0 < A y s ↔ 0 < s := by
      simpa [hA_zero y] using (hA_strictMono y).lt_iff_lt (a := 0) (b := s)
    have hsign_pos : 0 < φ y s ↔ s < 0 := by
      rw [← (hA_strictMono y).lt_iff_lt, hA_zero y, hA_eq_neg, neg_pos]
      exact hA_neg
    have hsign_zero : φ y s = 0 ↔ s = 0 := by
      rw [← (hA_strictMono y).injective.eq_iff, hA_zero y, hA_eq_neg, neg_eq_zero]
      exact hA_eq0
    have hsign_neg : φ y s < 0 ↔ 0 < s := by
      rw [← (hA_strictMono y).lt_iff_lt, hA_zero y, hA_eq_neg, neg_lt_zero]
      exact hA_pos
    have hderiv : deriv (φ y) s = - J s y / J (φ y s) y := by
      let W_y : Set ℝ := {τ : ℝ | (y, τ) ∈ W_φ}
      have hWy_open : IsOpen W_y := hW_φ_open.preimage (continuous_const.prodMk continuous_id)
      have hs_Wy : s ∈ W_y := hys_W
      have hφy_diff : DifferentiableAt ℝ (φ y) s := by
        have hcomp : ContDiffOn ℝ ∞ (fun τ : ℝ ↦ φ_unc (y, τ)) W_y :=
          hφ_C.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hτ ↦ hτ
        exact (hcomp.differentiableOn (by simp)).differentiableAt (hWy_open.mem_nhds hs_Wy)
      have hA_diff1 : HasDerivAt (A y) (J (φ y s) y) (φ y s) := hA_deriv y (φ y s)
      have hcomp_deriv : HasDerivAt (fun τ : ℝ ↦ A y (φ y τ) + A y τ)
          (J (φ y s) y * deriv (φ y) s + J s y) s :=
        (HasDerivAt.comp s hA_diff1 hφy_diff.hasDerivAt).add (hA_deriv y s)
      have hev_zero : (fun τ : ℝ ↦ A y (φ y τ) + A y τ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(hWy_open.inter isOpen_Ioo).mem_nhds ⟨hs_Wy, hs⟩] with τ hτ
        obtain ⟨pτ, hpτs, hyτ_U⟩ := mem_iUnion₂.mp hτ.1
        have hsumτ := (hφ_loc_prop pτ (y, τ) hyτ_U).2
        rwa [← hφ_agree pτ hpτs hyτ_U] at hsumτ
      have h0_eq : J (φ y s) y * deriv (φ y) s + J s y = 0 :=
        (hcomp_deriv.congr_of_eventuallyEq hev_zero.symm).unique (hasDerivAt_const s 0)
      have hJ_ne : J (φ y s) y ≠ 0 := (hJ_pos (φ y s) y).ne'
      rw [eq_div_iff hJ_ne]
      linarith
    have hinv_s : φ y s ∈ Ioo (-δ₀) δ₀ → φ y (φ y s) = s := by
      intro hmem_δ₀
      have hpair : (y, φ y s) ∈ frontier Ω ×ˢ Ioo (-δ₀) δ₀ := ⟨hy, hmem_δ₀⟩
      obtain ⟨p', hp's, hyφ_U⟩ := mem_iUnion₂.mp (hW_φ_sub hpair)
      have hsum' := (hφ_loc_prop p' (y, φ y s) hyφ_U).2
      rw [← hφ_agree p' hp's hyφ_U] at hsum'
      have heq_A : A y (φ y (φ y s)) = A y s := by
        linarith [show A y (φ y (φ y s)) + A y (φ y s) = 0 from hsum', hA_eq_neg]
      exact (hA_strictMono y).injective heq_A
    exact ⟨hmem_τ, hA_eq_neg, hφ0, hsign_pos, hsign_zero, hsign_neg, hderiv, hinv_s⟩
  have hloc_δ₁ : ∀ y : frontier Ω, ∃ a > 0, ∃ b > 0,
      ∀ z ∈ Metric.ball y.1 b, ∀ s ∈ Ioo (-a) a, (z, s) ∈ W_φ ∧ φ z s ∈ Ioo (-δ₀) δ₀ := by
    intro y
    have hy0_W : (y.1, (0 : ℝ)) ∈ W_φ := hW_φ_sub ⟨y.2, ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩⟩
    obtain ⟨U₁, V₁, hU₁, hV₁, hyU₁, h0V₁, hUV₁⟩ := isOpen_prod_iff.mp hW_φ_open y.1 0 hy0_W
    obtain ⟨b₁, hb₁_pos, hb₁_sub⟩ := Metric.isOpen_iff.mp hU₁ y.1 hyU₁
    obtain ⟨a₁, ha₁_pos, ha₁_sub⟩ := Metric.isOpen_iff.mp hV₁ 0 h0V₁
    have hcont : ContinuousAt φ_unc (y.1, (0 : ℝ)) :=
      hφ_C.continuousOn.continuousAt (hW_φ_open.mem_nhds hy0_W)
    have hφ0 : φ_unc (y.1, (0 : ℝ)) = 0 :=
      (hφ_prop y.1 y.2 0 ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩).2.2.1
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont δ₀ hδ₀_pos
    refine ⟨min a₁ (r₂ / 2), lt_min ha₁_pos (half_pos hr₂_pos),
      min b₁ (r₂ / 2), lt_min hb₁_pos (half_pos hr₂_pos), fun z hz s hs ↦ ?_⟩
    have hz_b₁ : z ∈ Metric.ball y.1 b₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
    have hs_a₁ : s ∈ Ioo (-a₁) a₁ :=
      ⟨by linarith [hs.1, min_le_left a₁ (r₂ / 2)], by linarith [hs.2, min_le_left a₁ (r₂ / 2)]⟩
    refine ⟨hUV₁ ⟨hb₁_sub hz_b₁, ha₁_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩, ?_⟩
    have hdist_prod : dist (z, s) (y.1, (0 : ℝ)) < r₂ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨(Metric.mem_ball.mp hz).trans_le
        ((min_le_right _ _).trans (half_le_self hr₂_pos.le)), ?_⟩
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right a₁ (r₂ / 2)],
        by linarith [hs.2, min_le_right a₁ (r₂ / 2)]⟩
    have hval := hr₂ hdist_prod
    rw [hφ0, Real.dist_eq, sub_zero, abs_lt] at hval
    exact hval
  choose a_φ ha_φ_pos b_φ hb_φ_pos h_in_δ₀ using hloc_δ₁
  obtain ⟨s_δ₁, hs_δ₁⟩ := hΩ_comp.elim_finite_subcover
    (fun y : frontier Ω ↦ Metric.ball y.1 (b_φ y)) (fun _ ↦ Metric.isOpen_ball)
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (hb_φ_pos ⟨η, hη⟩)⟩
  let a_φ_min : ℝ := s_δ₁.attach.inf'
    (by
      obtain ⟨η₀, hη₀⟩ := hΩ_ne
      obtain ⟨y₀, hy₀s, _⟩ := mem_iUnion₂.mp (hs_δ₁ hη₀)
      exact ⟨⟨y₀, hy₀s⟩, Finset.mem_attach _ _⟩)
    (fun y ↦ a_φ y.1 / 2)
  have ha_φ_min_pos : 0 < a_φ_min := by
    rw [Finset.lt_inf'_iff]; intro y _; exact half_pos (ha_φ_pos y.1)
  let δ₁ : ℝ := min (δ₀ / 2) a_φ_min
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀_pos) ha_φ_min_pos
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  refine ⟨δ₀, δ₁, W_φ, φ, hδ₁_pos, hδ₁_lt_δ₀, hδ₀_lt_τ₂, hW_φ_open, hW_φ_sub, hφ_C, hφ_prop, ?_⟩
  intro y hy s hs
  obtain ⟨yi, hyi_s, hy_ball⟩ := mem_iUnion₂.mp (hs_δ₁ hy)
  have hδ₁_le : δ₁ ≤ a_φ yi / 2 :=
    (min_le_right _ _).trans
      (Finset.inf'_le (fun z : s_δ₁ ↦ a_φ z.1 / 2) (Finset.mem_attach s_δ₁ ⟨yi, hyi_s⟩))
  exact (h_in_δ₀ yi y hy_ball s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2

private lemma det_prod_fst_shear_add_smul_snd {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] (c : ℝ) (ℓ : T →L[ℝ] ℝ) :
    ((ContinuousLinearMap.fst ℝ T ℝ).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ T ℝ) + c • ContinuousLinearMap.snd ℝ T ℝ)).det = c := by
  let D_scale : (T × ℝ) →L[ℝ] (T × ℝ) :=
    { toFun := fun p ↦ (p.1, c * p.2)
      map_add' := fun p q ↦ by ext <;> simp [mul_add]
      map_smul' := fun r p ↦ by ext <;> simp [mul_left_comm]
      cont := by fun_prop }
  let S_shear : (T × ℝ) →L[ℝ] (T × ℝ) :=
    { toFun := fun p ↦ (p.1, p.2 + ℓ p.1)
      map_add' := fun p q ↦ by ext <;> simp [map_add]; ring
      map_smul' := fun r p ↦ by ext <;> simp [map_smul, smul_eq_mul]; ring
      cont := by fun_prop }
  have hfactor : ((ContinuousLinearMap.fst ℝ T ℝ).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ T ℝ) + c • ContinuousLinearMap.snd ℝ T ℝ)) =
      S_shear.comp D_scale := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨w, α⟩
    ext <;> simp [D_scale, S_shear, add_comm]
  rw [hfactor]
  change LinearMap.det (S_shear.toLinearMap.comp D_scale.toLinearMap) = c
  rw [LinearMap.det_comp]
  let k := Module.finrank ℝ T
  let bT : OrthonormalBasis (Fin k) ℝ T := stdOrthonormalBasis ℝ T
  let e : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (T × ℝ) :=
    { toFun := fun v ↦ (bT.repr.symm (WithLp.toLp 2 (fun i : Fin k ↦ v (Fin.castSucc i))),
        v (Fin.last k))
      invFun := fun p ↦ Fin.snoc (fun i : Fin k ↦ bT.repr p.1 i) p.2
      left_inv := fun v ↦ by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i
          simp [Fin.snoc_castSucc]
      right_inv := fun p ↦ by
        ext
        · simp
        · simp
      map_add' := fun u v ↦ by
        refine Prod.ext ?_ rfl
        simp only [Prod.fst_add]
        rw [← map_add]; congr 1
      map_smul' := fun r v ↦ by
        refine Prod.ext ?_ rfl
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
        rw [← map_smul]; congr 1 }
  have hD_det : D_scale.det = c := by
    let M_D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.diagonal (Fin.snoc (fun _ : Fin k ↦ (1 : ℝ)) c)
    have hconj : LinearMap.toMatrix (Pi.basisFun ℝ (Fin (k + 1))) (Pi.basisFun ℝ (Fin (k + 1)))
        ((e.symm.toLinearMap.comp D_scale.toLinearMap).comp e.toLinearMap) = M_D := by
      ext i j
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.coe_comp, LinearMap.coe_comp,
        Function.comp_apply, Function.comp_apply, Pi.basisFun_repr]
      refine Fin.lastCases ?_ ?_ j
      · refine Fin.lastCases ?_ ?_ i
        · simp [e, D_scale, M_D, Matrix.diagonal_apply_eq]
        · intro i₀
          simp [e, D_scale, M_D, Fin.snoc_castSucc]
      · intro j₀
        refine Fin.lastCases ?_ ?_ i
        · have hne : Fin.last k ≠ Fin.castSucc j₀ := (Fin.castSucc_ne_last j₀).symm
          simp [e, D_scale, M_D, Matrix.diagonal_apply_ne _ hne]
        · intro i₀
          by_cases hij : i₀ = j₀
          · subst hij
            simp [e, D_scale, M_D, Matrix.diagonal_apply_eq, Fin.snoc_castSucc]
          · simp [e, D_scale, M_D, Fin.snoc_castSucc, hij]
    have hdet1 : D_scale.det = LinearMap.det
        ((e.symm.toLinearMap.comp D_scale.toLinearMap).comp e.toLinearMap) :=
      (LinearMap.det_conj D_scale.toLinearMap e.symm).symm
    rw [hdet1, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (k + 1))), hconj]
    simp [M_D, Matrix.det_diagonal, Fin.prod_univ_castSucc, Fin.snoc_castSucc]
  have hS_det : S_shear.det = 1 := by
    let M_S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin (k + 1))) (Pi.basisFun ℝ (Fin (k + 1)))
        ((e.symm.toLinearMap.comp S_shear.toLinearMap).comp e.toLinearMap)
    have hlower : M_S.IsLowerTriangular := by
      intro i j
      induction j using Fin.lastCases with
      | last =>
        intro hij
        change i < Fin.last k at hij
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i₀ =>
          dsimp [M_S]
          simp [e, S_shear, Fin.snoc_castSucc]
      | cast j₀ =>
        induction i using Fin.lastCases with
        | last =>
          intro hij
          exact absurd hij (not_lt_of_ge (Fin.le_last _))
        | cast i₀ =>
          intro hij
          have hne : i₀ ≠ j₀ := ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hij)
          dsimp [M_S]
          simp [e, S_shear, Fin.snoc_castSucc, hne]
    have hdiag : ∀ i : Fin (k + 1), M_S i i = 1 := by
      intro i
      dsimp [M_S]
      refine Fin.lastCases ?_ ?_ i
      · have h0 : ℓ (bT.repr.symm (WithLp.toLp 2 fun _ : Fin k ↦ (0 : ℝ))) = 0 := by
          have hz : (WithLp.toLp 2 fun _ : Fin k ↦ (0 : ℝ)) = 0 := rfl
          rw [hz, map_zero, map_zero]
        simp [e, S_shear, h0]
      · intro i₀
        simp [e, S_shear, Fin.snoc_castSucc]
    have hdet1 : S_shear.det = M_S.det := by
      have h1 : S_shear.det = LinearMap.det
          ((e.symm.toLinearMap.comp S_shear.toLinearMap).comp e.toLinearMap) :=
        (LinearMap.det_conj S_shear.toLinearMap e.symm).symm
      rw [h1, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (k + 1)))]
    rw [hdet1, Matrix.det_of_isLowerTriangular M_S hlower]
    simp [hdiag]
  change S_shear.det * D_scale.det = c
  rw [hS_det, hD_det, one_mul]

private lemma exists_tubularNeighborhood_subset_of_isOpen {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_comp : IsCompact (frontier Ω))
    (hΩ_ne : (frontier Ω).Nonempty) {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (hfr_O : frontier Ω ⊆ O) :
    ∃ ε > 0, tubularNeighborhood (frontier Ω) ε ⊆ O := by
  by_cases hOc : Oᶜ.Nonempty
  · obtain ⟨ξ_m, hξ_m_fr, hξ_m_le⟩ := hΩ_comp.exists_isMinOn
      hΩ_ne (Metric.continuous_infDist_pt Oᶜ).continuousOn
    have hδ_pos : 0 < Metric.infDist ξ_m Oᶜ := by
      by_contra hle; push Not at hle
      have h0 : Metric.infDist ξ_m Oᶜ = 0 := le_antisymm hle Metric.infDist_nonneg
      have hcl : ξ_m ∈ closure Oᶜ := (Metric.mem_closure_iff_infDist_zero hOc).mpr h0
      rw [hO.isClosed_compl.closure_eq] at hcl
      exact hcl (hfr_O hξ_m_fr)
    refine ⟨Metric.infDist ξ_m Oᶜ, hδ_pos, fun x hx ↦ ?_⟩
    by_contra hxO
    obtain ⟨ξ, hξ_fr, hξ_dist⟩ := hΩ_comp.exists_isMinOn
      hΩ_ne (continuous_const.dist continuous_id).continuousOn
    have hξ_proj : ξ ∈ Metric.metricProjSet (frontier Ω) x :=
      Metric.mem_metricProjSet_iff.mpr ⟨hξ_fr, fun q hq ↦ hξ_dist hq⟩
    have hdxξ : dist x ξ = Metric.infDist x (frontier Ω) :=
      (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hξ_proj).2
    have hle1 : Metric.infDist ξ Oᶜ ≤ dist ξ x := Metric.infDist_le_dist_of_mem hxO
    have hle2 : Metric.infDist ξ_m Oᶜ ≤ Metric.infDist ξ Oᶜ := hξ_m_le hξ_fr
    rw [dist_comm] at hle1
    linarith [mem_tubularNeighborhood_iff.mp hx]
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hOc
    exact ⟨1, zero_lt_one, fun x _ ↦ hOc ▸ Set.mem_univ x⟩

private lemma norm_householderReflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x e₀ : E) (he₀ : ‖e₀‖ = 1) :
    ‖x - (2 * ⟪x, e₀⟫) • e₀‖ = ‖x‖ := by
  have hsq : ‖x - (2 * ⟪x, e₀⟫) • e₀‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      he₀, mul_one, sq_abs]
    ring
  nlinarith [norm_nonneg (x - (2 * ⟪x, e₀⟫) • e₀), norm_nonneg x]

/-- **Existence of a collar-diffeomorphic volume-preserving reflection.** For $n \ge 1$,
$m \in \{2, 3, \dots\} \cup \{\infty\}$ with $m \ge 2$, and any bounded $C^m$ domain
$\Omega \subset \mathbb{R}^n$, there exist collar radii $\epsilon, \epsilon' > 0$, an open
exterior set $V \subseteq (\overline{\Omega})^c$, and a Borel-measurable map
$\Phi \colon \mathbb{R}^n \to \mathbb{R}^n$ with bounded image $\Phi(\Omega)$ such that:
1. $\Phi(\Omega) \subseteq (\overline{\Omega})^c$,
2. $\Phi$ restricts on $B_\epsilon(\partial\Omega) \cap \Omega$ to a $C^m$ (and $C^{m-1}$)
   diffeomorphism onto $V$ with inverse $\Psi$, and
   $B_{\epsilon'}(\partial\Omega) \cap (\overline{\Omega})^c \subseteq V$,
3. $\Phi(\Omega \setminus B_\epsilon(\partial\Omega)) \subseteq (\overline{\Omega})^c \setminus V$,
4. $\det D\Phi(x) = -1$ for every $x \in B_\epsilon(\partial\Omega) \cap \Omega$. -/
theorem exists_volumePreserving_collarReflection {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞)) :
    ∃ (ε ε' : ℝ) (V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < ε ∧ 0 < ε' ∧ IsOpen V ∧ V ⊆ (closure Ω)ᶜ ∧
      Bornology.IsBounded (Φ '' Ω) ∧ Measurable Φ ∧
      Φ '' Ω ⊆ (closure Ω)ᶜ ∧
      (∃ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ (m : WithTop ℕ∞) Φ (tubularNeighborhood (frontier Ω) ε ∩ Ω) ∧
        ContDiffOn ℝ ((m : WithTop ℕ∞) - 1) Φ (tubularNeighborhood (frontier Ω) ε ∩ Ω) ∧
        ContDiffOn ℝ (m : WithTop ℕ∞) Ψ V ∧
        ContDiffOn ℝ ((m : WithTop ℕ∞) - 1) Ψ V ∧
        BijOn Φ (tubularNeighborhood (frontier Ω) ε ∩ Ω) V ∧
        MapsTo Ψ V (tubularNeighborhood (frontier Ω) ε ∩ Ω) ∧
        LeftInvOn Ψ Φ (tubularNeighborhood (frontier Ω) ε ∩ Ω) ∧
        RightInvOn Ψ Φ V ∧
        tubularNeighborhood (frontier Ω) ε' ∩ (closure Ω)ᶜ ⊆ V) ∧
      Φ '' (Ω \ tubularNeighborhood (frontier Ω) ε) ⊆ (closure Ω)ᶜ \ V ∧
      ∀ x ∈ tubularNeighborhood (frontier Ω) ε ∩ Ω, (fderiv ℝ Φ x).det = -1 := by
  classical
  -- Step 1: Build the flow-box collar coordinates and separable reflection profile
  let E := EuclideanSpace ℝ (Fin n)
  let t := Metric.orientedDist Ω
  obtain ⟨hm2, hm1, hm0, _, _⟩ := withTopENat_coe_ge_two hm
  obtain ⟨r, hr_pos, hr⟩ := exists_normalNeighborhood_radius hn hm2 hΩ
  let B := tubularNeighborhood (frontier Ω) r
  have ht_Cm : ContDiffOn ℝ (m : WithTop ℕ∞) t B := hr.2.1.2.2.2.1
  obtain ⟨X, K, hX_C, hX_lip, hX_out⟩ := exists_smooth_outward_field hm1 hΩ
  let ψ : ℝ → E → E := fun τ x ↦ ODE.globalSolution X hX_lip x τ
  let J : ℝ → E → ℝ := fun τ y ↦ (fderiv ℝ (ψ τ) y).det
  have hX_C1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) X := hX_C.of_le le_top
  have hψ_C : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    (ODE.contDiff_globalSolution X hX_lip hX_C1).comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨τ₂, W₀, σ, hτ₂_pos, _hW₀_open, hW₀_sub, hσ_C, _hσ_W₀, hflow_W₀, htube_props⟩ :=
    exists_implicit_flow_collar_coords hn hm hΩ hr_pos hr hX_C hX_lip hX_out
  change ∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-τ₂) τ₂,
    ψ s y ∈ W₀ ∧ σ (ψ s y) = s ∧ ψ (-σ (ψ s y)) (ψ s y) = y ∧
    (s < 0 ↔ ψ s y ∈ Ω) ∧ (s = 0 ↔ ψ s y ∈ frontier Ω) ∧
    (0 < s ↔ ψ s y ∈ (closure Ω)ᶜ) at hflow_W₀
  obtain ⟨δ₀, δ₁, W_φ, φ, hδ₁_pos, hδ₁_lt_δ₀, hδ₀_lt_τ₂, _hW_φ_open, hW_φ_sub,
    hφ_C, hφ_prop, hφ_δ₁⟩ :=
    exists_separable_jacobian_profile hΩ.isCompact_frontier (hΩ.frontier_nonempty hn)
      hτ₂_pos hX_C hX_lip
  have hδ₀_pos : 0 < δ₀ := hδ₁_pos.trans hδ₁_lt_δ₀
  obtain ⟨hO₀_open, _hfr_sub_O₀, hO₀_sub_W₀⟩ :=
    htube_props δ₀ ⟨hδ₀_pos, hδ₀_lt_τ₂.le⟩
  obtain ⟨hO_open, hfr_sub_O, _hO_sub_W₀⟩ :=
    htube_props δ₁ ⟨hδ₁_pos, (hδ₁_lt_δ₀.trans hδ₀_lt_τ₂).le⟩
  let O_δ₀ : Set E := {x | ∃ y ∈ frontier Ω, ∃ s ∈ Ioo (-δ₀) δ₀, x = ψ s y}
  let O_collar : Set E := {x | ∃ y ∈ frontier Ω, ∃ s ∈ Ioo (-δ₁) δ₁, x = ψ s y}
  have hO_sub_O₀ : O_collar ⊆ O_δ₀ := by
    rintro x ⟨y, hy, s, hs, rfl⟩
    exact ⟨y, hy, s, ⟨by linarith [hs.1, hδ₁_lt_δ₀], by linarith [hs.2, hδ₁_lt_δ₀]⟩, rfl⟩
  let y_X : E → E := fun x ↦ ψ (-σ x) x
  have hyX_C : ContDiffOn ℝ (m : WithTop ℕ∞) y_X W₀ :=
    (hψ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn (hσ_C.neg.prodMk contDiffOn_id)
  let Φ_collar : E → E := fun x ↦ ψ (φ (y_X x) (σ x)) (y_X x)
  have hO₀_maps_Wφ : MapsTo (fun x ↦ (y_X x, σ x)) O_δ₀ W_φ := by
    rintro x ⟨y, hy, s, hs, rfl⟩
    have hs_τ₂ : s ∈ Ioo (-τ₂) τ₂ :=
      ⟨by linarith [hs.1, hδ₀_lt_τ₂], by linarith [hs.2, hδ₀_lt_τ₂]⟩
    obtain ⟨_, hσ_s, hy_y, _⟩ := hflow_W₀ y hy s hs_τ₂
    dsimp only
    exact hW_φ_sub ⟨by dsimp [y_X]; rw [hy_y]; exact hy, by rw [hσ_s]; exact hs⟩
  have hΦ_collar_C₀ : ContDiffOn ℝ (m : WithTop ℕ∞) Φ_collar O_δ₀ := by
    have h1 : ContDiffOn ℝ (m : WithTop ℕ∞) (fun x ↦ φ (y_X x) (σ x)) O_δ₀ :=
      (hφ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        ((hyX_C.mono hO₀_sub_W₀).prodMk (hσ_C.mono hO₀_sub_W₀)) hO₀_maps_Wφ
    exact (hψ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn
      (h1.prodMk (hyX_C.mono hO₀_sub_W₀))
  have hΦ_collar_props : ∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-δ₀) δ₀,
      Φ_collar (ψ s y) = ψ (φ y s) y ∧
      Φ_collar (ψ s y) ∈ W₀ ∧
      y_X (Φ_collar (ψ s y)) = y ∧
      σ (Φ_collar (ψ s y)) = φ y s ∧
      (s < 0 ↔ Φ_collar (ψ s y) ∈ (closure Ω)ᶜ) ∧
      (s = 0 ↔ Φ_collar (ψ s y) ∈ frontier Ω) ∧
      (0 < s ↔ Φ_collar (ψ s y) ∈ Ω) ∧
      (φ y s ∈ Ioo (-δ₀) δ₀ → Φ_collar (ψ s y) ∈ O_δ₀ ∧ Φ_collar (Φ_collar (ψ s y)) = ψ s y) := by
    intro y hy s hs
    have hs_τ₂ : s ∈ Ioo (-τ₂) τ₂ :=
      ⟨by linarith [hs.1, hδ₀_lt_τ₂], by linarith [hs.2, hδ₀_lt_τ₂]⟩
    obtain ⟨_, hσ_s, hy_y, _⟩ := hflow_W₀ y hy s hs_τ₂
    have hΦ_eq : Φ_collar (ψ s y) = ψ (φ y s) y := by
      dsimp [Φ_collar, y_X]; rw [hy_y, hσ_s]
    obtain ⟨hφ_τ₂, _, _hφ0, hpos, hzero, hneg, _, hinv_s⟩ := hφ_prop y hy s hs
    obtain ⟨hmemW, hσ_φ, hy_φ, h_inΩ, h_fr, h_compl⟩ := hflow_W₀ y hy (φ y s) hφ_τ₂
    rw [← hΦ_eq] at hmemW hσ_φ hy_φ h_inΩ h_fr h_compl
    refine ⟨hΦ_eq, hmemW, hy_φ, hσ_φ, ?_, ?_, ?_, ?_⟩
    · rw [← h_compl, hpos]
    · rw [← h_fr, hzero]
    · rw [← h_inΩ, hneg]
    · intro hφ_δ₀
      refine ⟨⟨y, hy, φ y s, hφ_δ₀, hΦ_eq⟩, ?_⟩
      change ψ (φ (ψ (-σ (Φ_collar (ψ s y))) (Φ_collar (ψ s y))) (σ (Φ_collar (ψ s y))))
        (ψ (-σ (Φ_collar (ψ s y))) (Φ_collar (ψ s y))) = ψ s y
      rw [hy_φ, hσ_φ, hinv_s hφ_δ₀]
  have hΦ_collar_inv : ∀ x ∈ O_collar, Φ_collar x ∈ O_δ₀ ∧ Φ_collar (Φ_collar x) = x := by
    rintro x ⟨y, hy, s, hs, rfl⟩
    have hs_δ₀ : s ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hs.1, hδ₁_lt_δ₀], by linarith [hs.2, hδ₁_lt_δ₀]⟩
    exact (hΦ_collar_props y hy s hs_δ₀).2.2.2.2.2.2.2 (hφ_δ₁ y hy s hs)
  -- Step 2: Compute det D Φ_collar = -1 via normalized boundary charts
  have hΦ_collar_det : ∀ x ∈ O_collar, (fderiv ℝ Φ_collar x).det = -1 := by
    rintro x ⟨y₀, hy₀, s₀, hs₀, rfl⟩
    have hs₀_δ₀ : s₀ ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hs₀.1, hδ₁_lt_δ₀], by linarith [hs₀.2, hδ₁_lt_δ₀]⟩
    let N₀ := boundaryOuterNormal Ω y₀
    let T := (ℝ ∙ N₀)ᗮ
    obtain ⟨V_T, G, hV_open, h0V, hG_C, hG0, hGV_mem, hG_fd0⟩ :=
      exists_normalized_boundary_chart hm hΩ hy₀
    let S₁ : Set (T × ℝ) := V_T ×ˢ Ioo (-δ₁) δ₁
    have hS₁_open : IsOpen S₁ := hV_open.prod isOpen_Ioo
    have h0s₀ : ((0 : T), s₀) ∈ S₁ := ⟨h0V, hs₀⟩
    let Θ : T × ℝ → E := fun p ↦ ψ p.2 (G p.1)
    let M_loc : T × ℝ → T × ℝ := fun p ↦ (p.1, φ (G p.1) p.2)
    have hΘ_C : ContDiffOn ℝ (m : WithTop ℕ∞) Θ S₁ :=
      (hψ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn
        (contDiff_snd.contDiffOn.prodMk
          (hG_C.comp contDiff_fst.contDiffOn (fun p (hp : p ∈ S₁) ↦ hp.1)))
    have hM_C : ContDiffOn ℝ (m : WithTop ℕ∞) M_loc S₁ := by
      refine contDiff_fst.contDiffOn.prodMk ?_
      refine (hφ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        ((hG_C.comp contDiff_fst.contDiffOn (fun p (hp : p ∈ S₁) ↦ hp.1)).prodMk
          contDiff_snd.contDiffOn) ?_
      intro p hp
      exact hW_φ_sub ⟨hGV_mem p.1 hp.1,
        ⟨by linarith [hp.2.1, hδ₁_lt_δ₀], by linarith [hp.2.2, hδ₁_lt_δ₀]⟩⟩
    have hev_conj : (Φ_collar ∘ Θ) =ᶠ[𝓝 ((0 : T), s₀)] (Θ ∘ M_loc) := by
      filter_upwards [hS₁_open.mem_nhds h0s₀] with p hp
      have hp_δ₀ : p.2 ∈ Ioo (-δ₀) δ₀ :=
        ⟨by linarith [hp.2.1, hδ₁_lt_δ₀], by linarith [hp.2.2, hδ₁_lt_δ₀]⟩
      exact (hΦ_collar_props (G p.1) (hGV_mem p.1 hp.1) p.2 hp_δ₀).1
    have hΘ0 : Θ ((0 : T), s₀) = ψ s₀ y₀ := by simp [Θ, hG0]
    have hM0 : M_loc ((0 : T), s₀) = ((0 : T), φ y₀ s₀) := by simp [M_loc, hG0]
    have hΦ_diff : DifferentiableAt ℝ Φ_collar (ψ s₀ y₀) :=
      (hΦ_collar_C₀.differentiableOn hm0).differentiableAt
        (hO₀_open.mem_nhds ⟨y₀, hy₀, s₀, hs₀_δ₀, rfl⟩)
    have hΘ_diff₁ : DifferentiableAt ℝ Θ ((0 : T), s₀) :=
      (hΘ_C.differentiableOn hm0).differentiableAt (hS₁_open.mem_nhds h0s₀)
    have hM_diff : DifferentiableAt ℝ M_loc ((0 : T), s₀) :=
      (hM_C.differentiableOn hm0).differentiableAt (hS₁_open.mem_nhds h0s₀)
    have hΘ_diff₂ : DifferentiableAt ℝ Θ ((0 : T), φ y₀ s₀) := by
      have hφ_δ₀ := hφ_δ₁ y₀ hy₀ s₀ hs₀
      let S₀ : Set (T × ℝ) := V_T ×ˢ Ioo (-δ₀) δ₀
      have hC2 : ContDiffOn ℝ (m : WithTop ℕ∞) Θ S₀ :=
        (hψ_C.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn
          (contDiff_snd.contDiffOn.prodMk
            (hG_C.comp contDiff_fst.contDiffOn (fun p (hp : p ∈ S₀) ↦ hp.1)))
      exact (hC2.differentiableOn hm0).differentiableAt
        ((hV_open.prod isOpen_Ioo).mem_nhds ⟨h0V, hφ_δ₀⟩)
    have hchain : (fderiv ℝ Φ_collar (ψ s₀ y₀)).comp (fderiv ℝ Θ ((0 : T), s₀)) =
        (fderiv ℝ Θ ((0 : T), φ y₀ s₀)).comp (fderiv ℝ M_loc ((0 : T), s₀)) := by
      have hc1 : HasFDerivAt (Φ_collar ∘ Θ)
          ((fderiv ℝ Φ_collar (ψ s₀ y₀)).comp (fderiv ℝ Θ ((0 : T), s₀))) ((0 : T), s₀) := by
        have h1 : HasFDerivAt Φ_collar (fderiv ℝ Φ_collar (ψ s₀ y₀)) (ψ s₀ y₀) :=
          hΦ_diff.hasFDerivAt
        have h1' : HasFDerivAt Φ_collar (fderiv ℝ Φ_collar (ψ s₀ y₀)) (Θ ((0 : T), s₀)) := by
          rwa [hΘ0]
        exact h1'.comp ((0 : T), s₀) hΘ_diff₁.hasFDerivAt
      have hc2 : HasFDerivAt (Θ ∘ M_loc)
          ((fderiv ℝ Θ ((0 : T), φ y₀ s₀)).comp (fderiv ℝ M_loc ((0 : T), s₀))) ((0 : T), s₀) := by
        have h1 : HasFDerivAt Θ (fderiv ℝ Θ ((0 : T), φ y₀ s₀)) ((0 : T), φ y₀ s₀) :=
          hΘ_diff₂.hasFDerivAt
        have h1' : HasFDerivAt Θ (fderiv ℝ Θ ((0 : T), φ y₀ s₀)) (M_loc ((0 : T), s₀)) := by
          rwa [hM0]
        exact h1'.comp ((0 : T), s₀) hM_diff.hasFDerivAt
      exact (hc1.congr_of_eventuallyEq hev_conj.symm).unique hc2
    let L₀ : (T × ℝ) →L[ℝ] E :=
      (T.subtypeL.comp (ContinuousLinearMap.fst ℝ T ℝ)) +
        (ContinuousLinearMap.snd ℝ T ℝ).smulRight (X y₀)
    have hfd_Θ_u : ∀ u : ℝ,
        fderiv ℝ Θ ((0 : T), u) = (fderiv ℝ (fun z : E ↦ ψ u z) y₀).comp L₀ := by
      intro u
      have hG_diff0 : DifferentiableAt ℝ G 0 :=
        (hG_C.differentiableOn hm0).differentiableAt (hV_open.mem_nhds h0V)
      have hψ_diff : DifferentiableAt ℝ (Function.uncurry ψ) (u, y₀) :=
        ((hψ_C.differentiable (by simp)) (u, y₀))
      have hcomp : HasFDerivAt Θ ((fderiv ℝ (Function.uncurry ψ) (u, y₀)).comp
          ((ContinuousLinearMap.snd ℝ T ℝ).prod
            ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ)))) ((0 : T), u) := by
        have h1 : HasFDerivAt (fun p : T × ℝ ↦ (p.2, G p.1))
            ((ContinuousLinearMap.snd ℝ T ℝ).prod
              ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ))) ((0 : T), u) :=
          (hasFDerivAt_snd (𝕜 := ℝ)).prodMk
            (hG_diff0.hasFDerivAt.comp ((0 : T), u) (hasFDerivAt_fst (𝕜 := ℝ)))
        have h2 : HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) (u, y₀))
            (u, y₀) := hψ_diff.hasFDerivAt
        have h2' : HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) (u, y₀))
            (u, G 0) := by rwa [hG0]
        exact h2'.comp ((0 : T), u) h1
      rw [hcomp.fderiv]
      refine ContinuousLinearMap.ext fun p ↦ ?_
      rcases p with ⟨w, α⟩
      have hsplit : (α, fderiv ℝ G 0 w) = α • ((1 : ℝ), (0 : E)) + ((0 : ℝ), (w : E)) := by
        ext <;> simp [hG_fd0 w]
      simp only [L₀, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Submodule.coe_subtypeL, Submodule.subtype_apply]
      rw [hsplit, map_add, map_smul]
      have hd_time : fderiv ℝ (Function.uncurry ψ) (u, y₀) ((1 : ℝ), (0 : E)) = X (ψ u y₀) := by
        have hf : HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) (u, y₀))
            (u, y₀) := hψ_diff.hasFDerivAt
        have h1 := (hf.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u y₀)).hasDerivAt
        exact h1.unique (ODE.hasDerivAt_globalSolution X hX_lip y₀ u)
      have hd_space : fderiv ℝ (Function.uncurry ψ) (u, y₀) ((0 : ℝ), (w : E)) =
          fderiv ℝ (fun z : E ↦ ψ u z) y₀ (w : E) := by
        have h1 : HasFDerivAt (fun z : E ↦ ψ u z)
            ((fderiv ℝ (Function.uncurry ψ) (u, y₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
          hψ_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) u y₀)
        rw [h1.fderiv]; rfl
      rw [hd_time, hd_space, ← flow_equivariance hX_C hX_lip u y₀, map_add, map_smul, add_comm]
    have hL₀_inj : Function.Injective L₀.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨w, α⟩ hmem
      rw [LinearMap.mem_ker] at hmem
      change (w : E) + α • X y₀ = 0 at hmem
      have hw_orth : ⟪N₀, (w : E)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
      have hXN_ne : ⟪N₀, X y₀⟫ ≠ 0 := by
        have h1 := hX_out y₀ hy₀; rw [real_inner_comm] at h1; linarith
      have hα : α = 0 := by
        have h0 := congrArg (fun v ↦ ⟪N₀, v⟫) hmem
        simp only [inner_add_right, real_inner_smul_right, hw_orth, zero_add,
          inner_zero_right] at h0
        exact (mul_eq_zero.mp h0).resolve_right hXN_ne
      have hw : w = 0 := by
        rw [hα, zero_smul, add_zero] at hmem; exact Subtype.ext hmem
      exact Prod.ext hw hα
    have hfin_eq : Module.finrank ℝ (T × ℝ) = Module.finrank ℝ E := by
      have hN₀_norm : ‖N₀‖ = 1 :=
        IsBoundedCmDomain.norm_boundaryOuterNormal_eq_one hm1 hΩ hy₀
      have hN₀_ne : N₀ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hN₀_norm; norm_num at hN₀_norm
      have horth : Module.finrank ℝ (ℝ ∙ N₀) + Module.finrank ℝ T = Module.finrank ℝ E :=
        Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N₀)
      have hspan : Module.finrank ℝ (ℝ ∙ N₀) = 1 := finrank_span_singleton hN₀_ne
      rw [Module.finrank_prod, Module.finrank_self]; omega
    let eqv₀ : (T × ℝ) ≃L[ℝ] E :=
      (LinearEquiv.ofBijective L₀.toLinearMap
        ⟨hL₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
          hL₀_inj⟩).toContinuousLinearEquiv
    have hL₀_inv : L₀.comp eqv₀.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ E := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      exact eqv₀.apply_symm_apply z
    let ℓ : T →L[ℝ] ℝ := fderiv ℝ (fun z : T ↦ φ (G z) s₀) 0
    let c : ℝ := deriv (φ y₀) s₀
    have hM_det : (fderiv ℝ M_loc ((0 : T), s₀)).det = c := by
      have hfd_M : fderiv ℝ M_loc ((0 : T), s₀) =
          (ContinuousLinearMap.fst ℝ T ℝ).prod
            (ℓ.comp (ContinuousLinearMap.fst ℝ T ℝ) + c • ContinuousLinearMap.snd ℝ T ℝ) := by
        have h_snd_diff : DifferentiableAt ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) :=
          hM_diff.snd
        have h_fst_eq : fderiv ℝ (fun z : T ↦ φ (G z) s₀) 0 =
            (fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀)).comp
              (ContinuousLinearMap.inl ℝ T ℝ) := by
          have hf : HasFDerivAt (fun p : T × ℝ ↦ φ (G p.1) p.2)
              (fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀)) ((0 : T), s₀) :=
            h_snd_diff.hasFDerivAt
          exact (hf.comp (0 : T) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : T) s₀)).fderiv
        have h_snd_eq : deriv (φ y₀) s₀ =
            fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) ((0 : T), 1) := by
          have hd : HasDerivAt (fun τ : ℝ ↦ φ (G 0) τ)
              (fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) ((0 : T), 1)) s₀ :=
            (h_snd_diff.hasFDerivAt.comp s₀
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : T) s₀)).hasDerivAt
          rw [hG0] at hd
          exact hd.deriv
        have hprod : HasFDerivAt M_loc
            ((ContinuousLinearMap.fst ℝ T ℝ).prod
              (fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀))) ((0 : T), s₀) :=
          (hasFDerivAt_fst (𝕜 := ℝ)).prodMk h_snd_diff.hasFDerivAt
        rw [hprod.fderiv]
        refine ContinuousLinearMap.ext fun p ↦ ?_
        rcases p with ⟨w, α⟩
        have hsplit : (w, α) = (w, (0 : ℝ)) + α • ((0 : T), (1 : ℝ)) := by ext <;> simp
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
        refine Prod.ext rfl ?_
        calc fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) (w, α)
            = fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀)
                ((w, (0 : ℝ)) + α • ((0 : T), (1 : ℝ))) := by rw [← hsplit]
          _ = ℓ w + c * α := by
              rw [map_add, map_smul, smul_eq_mul]
              dsimp [ℓ, c]
              rw [h_fst_eq, h_snd_eq, mul_comm]
              rfl
      rw [hfd_M]
      exact det_prod_fst_shear_add_smul_snd c ℓ
    have hchain_E : (fderiv ℝ Φ_collar (ψ s₀ y₀)).comp (fderiv ℝ (fun z : E ↦ ψ s₀ z) y₀) =
        (fderiv ℝ (fun z : E ↦ ψ (φ y₀ s₀) z) y₀).comp
          ((eqv₀.toContinuousLinearMap.comp (fderiv ℝ M_loc ((0 : T), s₀))).comp
            eqv₀.symm.toContinuousLinearMap) := by
      have h := congrArg (fun f : (T × ℝ) →L[ℝ] E ↦ f.comp eqv₀.symm.toContinuousLinearMap) hchain
      rw [hfd_Θ_u s₀, hfd_Θ_u (φ y₀ s₀), ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, hL₀_inv, ContinuousLinearMap.comp_id] at h
      have hL₀_eq : L₀ = eqv₀.toContinuousLinearMap := ContinuousLinearMap.ext fun _ ↦ rfl
      rw [← hL₀_eq]
      exact h
    have hdet_eq := congrArg ContinuousLinearMap.det hchain_E
    change LinearMap.det ((fderiv ℝ Φ_collar (ψ s₀ y₀)).toLinearMap.comp
        (fderiv ℝ (fun z : E ↦ ψ s₀ z) y₀).toLinearMap) =
      LinearMap.det ((fderiv ℝ (fun z : E ↦ ψ (φ y₀ s₀) z) y₀).toLinearMap.comp
        ((eqv₀.toLinearMap.comp (fderiv ℝ M_loc ((0 : T), s₀)).toLinearMap).comp
          eqv₀.symm.toLinearMap)) at hdet_eq
    have hconj_det : LinearMap.det
        ((eqv₀.toLinearMap.comp (fderiv ℝ M_loc ((0 : T), s₀)).toLinearMap).comp
          eqv₀.symm.toLinearMap) = c := by
      rw [← hM_det]
      exact LinearMap.det_conj (fderiv ℝ M_loc ((0 : T), s₀)).toLinearMap eqv₀.toLinearEquiv
    rw [LinearMap.det_comp, LinearMap.det_comp, hconj_det] at hdet_eq
    have hc_val : c = - J s₀ y₀ / J (φ y₀ s₀) y₀ :=
      (hφ_prop y₀ hy₀ s₀ hs₀_δ₀).2.2.2.2.2.2.1
    have hJ1 : 0 < J s₀ y₀ := flow_det_fderiv_pos hX_C hX_lip s₀ y₀
    have hJ2 : 0 < J (φ y₀ s₀) y₀ := flow_det_fderiv_pos hX_C hX_lip (φ y₀ s₀) y₀
    change (fderiv ℝ Φ_collar (ψ s₀ y₀)).det * J s₀ y₀ = J (φ y₀ s₀) y₀ * c at hdet_eq
    rw [hc_val] at hdet_eq
    apply mul_right_cancel₀ hJ1.ne'
    calc (fderiv ℝ Φ_collar (ψ s₀ y₀)).det * J s₀ y₀
        = J (φ y₀ s₀) y₀ * (-J s₀ y₀ / J (φ y₀ s₀) y₀) := hdet_eq
      _ = -1 * J s₀ y₀ := by
          field_simp [hJ2.ne']
  -- Step 3: Choose collar radii ε, ε' and exterior diffeomorphism target V
  obtain ⟨ε_raw, hε_raw_pos, htube_O⟩ := exists_tubularNeighborhood_subset_of_isOpen
    hΩ.isCompact_frontier (hΩ.frontier_nonempty hn) hO_open hfr_sub_O
  let ε : ℝ := min (r / 2) ε_raw
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) hε_raw_pos
  have htube_ε_O : tubularNeighborhood (frontier Ω) ε ⊆ O_collar := fun x hx ↦
    htube_O (lt_of_lt_of_le (mem_tubularNeighborhood_iff.mp hx) (min_le_right _ _))
  let U_ε : Set E := tubularNeighborhood (frontier Ω) ε ∩ Ω
  have hU_ε_open : IsOpen U_ε := (isOpen_tubularNeighborhood (frontier Ω) ε).inter hΩ.isOpen
  have hU_ε_sub_O : U_ε ⊆ O_collar := inter_subset_left.trans htube_ε_O
  let V : Set E := Φ_collar '' U_ε
  have hV_eq : V = O_δ₀ ∩ Φ_collar ⁻¹' U_ε := by
    ext y
    constructor
    · rintro ⟨x, hxU, rfl⟩
      obtain ⟨hΦ_O₀, hΦ_inv⟩ := hΦ_collar_inv x (hU_ε_sub_O hxU)
      exact ⟨hΦ_O₀, by change Φ_collar (Φ_collar x) ∈ U_ε; rwa [hΦ_inv]⟩
    · rintro ⟨⟨η, hη, u, hu, rfl⟩, hΦy_U⟩
      obtain ⟨_, _, _, hσ_φ, _, _, _, hinv_u⟩ := hΦ_collar_props η hη u hu
      have hΦy_O : Φ_collar (ψ u η) ∈ O_collar := hU_ε_sub_O hΦy_U
      obtain ⟨η', hη', s', hs', hΦy_eq⟩ := hΦy_O
      have hs'_τ₂ : s' ∈ Ioo (-τ₂) τ₂ :=
        ⟨by linarith [hs'.1, hδ₁_lt_δ₀, hδ₀_lt_τ₂], by linarith [hs'.2, hδ₁_lt_δ₀, hδ₀_lt_τ₂]⟩
      have hσ_s' : σ (ψ s' η') = s' := (hflow_W₀ η' hη' s' hs'_τ₂).2.1
      have hφ_eq_s' : φ η u = s' := by
        rw [← hσ_φ, hΦy_eq, hσ_s']
      have hφ_δ₀ : φ η u ∈ Ioo (-δ₀) δ₀ := by
        rw [hφ_eq_s']
        exact ⟨by linarith [hs'.1, hδ₁_lt_δ₀], by linarith [hs'.2, hδ₁_lt_δ₀]⟩
      obtain ⟨_, hΦΦ⟩ := hinv_u hφ_δ₀
      exact ⟨Φ_collar (ψ u η), hΦy_U, hΦΦ⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]
    exact (hΦ_collar_C₀.continuousOn).isOpen_inter_preimage hO₀_open hU_ε_open
  have hV_sub_compl : V ⊆ (closure Ω)ᶜ := by
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨η, hη, s, hs, rfl⟩ := hU_ε_sub_O hxU
    have hs_δ₀ : s ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hs.1, hδ₁_lt_δ₀], by linarith [hs.2, hδ₁_lt_δ₀]⟩
    have hs_τ₂ : s ∈ Ioo (-τ₂) τ₂ :=
      ⟨by linarith [hs.1, hδ₁_lt_δ₀, hδ₀_lt_τ₂], by linarith [hs.2, hδ₁_lt_δ₀, hδ₀_lt_τ₂]⟩
    have hs_neg : s < 0 := ((hflow_W₀ η hη s hs_τ₂).2.2.2.1).mpr hxU.2
    exact ((hΦ_collar_props η hη s hs_δ₀).2.2.2.2.1).mp hs_neg
  let O'_star : Set E := {z ∈ O_collar | |t (Φ_collar z)| < ε}
  have hO'_open : IsOpen O'_star := by
    have h_maps_B : MapsTo Φ_collar O_collar B := fun z hz ↦
      hW₀_sub (hO₀_sub_W₀ (hΦ_collar_inv z hz).1)
    have hΦ_cont_O : ContinuousOn Φ_collar O_collar :=
      (hΦ_collar_C₀.mono hO_sub_O₀).continuousOn
    have hcont : ContinuousOn (fun z : E ↦ |t (Φ_collar z)|) O_collar :=
      ((ht_Cm.of_le hm1).continuousOn.comp hΦ_cont_O h_maps_B).abs
    exact hcont.isOpen_inter_preimage hO_open (isOpen_lt continuous_id continuous_const)
  have hfr_sub_O' : frontier Ω ⊆ O'_star := by
    intro ξ hξ
    refine ⟨hfr_sub_O hξ, ?_⟩
    have h0_δ₀ : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩
    have hΦξ : Φ_collar ξ = ξ := by
      have hψ0 : ψ 0 ξ = ξ := ODE.globalSolution_zero X hX_lip ξ
      conv_lhs => rw [← hψ0]
      rw [(hΦ_collar_props ξ hξ 0 h0_δ₀).1, (hφ_prop ξ hξ 0 h0_δ₀).2.2.1, hψ0]
    dsimp only [t]
    rw [hΦξ, (hr.2.2.2.1.2.1 ξ hξ).1, abs_zero]
    exact hε_pos
  obtain ⟨ε'_raw, hε'_raw_pos, htube_O'⟩ := exists_tubularNeighborhood_subset_of_isOpen
    hΩ.isCompact_frontier (hΩ.frontier_nonempty hn) hO'_open hfr_sub_O'
  let ε' : ℝ := min (r / 2) ε'_raw
  have hε'_pos : 0 < ε' := lt_min (half_pos hr_pos) hε'_raw_pos
  have hε'_sub_V : tubularNeighborhood (frontier Ω) ε' ∩ (closure Ω)ᶜ ⊆ V := by
    intro z ⟨hz_tube, hz_compl⟩
    have hz_O' : z ∈ O'_star :=
      htube_O' (lt_of_lt_of_le (mem_tubularNeighborhood_iff.mp hz_tube) (min_le_right _ _))
    obtain ⟨η, hη, s, hs, rfl⟩ := hz_O'.1
    have hs_δ₀ : s ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hs.1, hδ₁_lt_δ₀], by linarith [hs.2, hδ₁_lt_δ₀]⟩
    have hs_τ₂ : s ∈ Ioo (-τ₂) τ₂ :=
      ⟨by linarith [hs.1, hδ₁_lt_δ₀, hδ₀_lt_τ₂], by linarith [hs.2, hδ₁_lt_δ₀, hδ₀_lt_τ₂]⟩
    have hs_pos : 0 < s := ((hflow_W₀ η hη s hs_τ₂).2.2.2.2.2).mpr hz_compl
    have hΦ_in_Ω : Φ_collar (ψ s η) ∈ Ω :=
      ((hΦ_collar_props η hη s hs_δ₀).2.2.2.2.2.2.1).mp hs_pos
    have hΦ_tube : Φ_collar (ψ s η) ∈ tubularNeighborhood (frontier Ω) ε := by
      rw [mem_tubularNeighborhood_iff, ← hΩ.abs_orientedDist_eq_infDist hn]
      exact hz_O'.2
    have hΦ_U : Φ_collar (ψ s η) ∈ U_ε := ⟨hΦ_tube, hΦ_in_Ω⟩
    exact ⟨Φ_collar (ψ s η), hΦ_U, (hΦ_collar_inv (ψ s η) hz_O'.1).2⟩
  have hV_bdd : Bornology.IsBounded V := by
    have hψ_unc_cont : Continuous (Function.uncurry ψ) := hψ_C.continuous
    have hK_img : IsCompact ((Function.uncurry ψ) '' (Icc (-δ₀) δ₀ ×ˢ frontier Ω)) :=
      (isCompact_Icc.prod hΩ.isCompact_frontier).image hψ_unc_cont
    refine hK_img.isBounded.subset ?_
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨η, hη, s, hs, rfl⟩ := hU_ε_sub_O hxU
    have hs_δ₀ : s ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hs.1, hδ₁_lt_δ₀], by linarith [hs.2, hδ₁_lt_δ₀]⟩
    rw [(hΦ_collar_props η hη s hs_δ₀).1]
    exact ⟨(φ η s, η), ⟨Ioo_subset_Icc_self (hφ_δ₁ η hη s hs), hη⟩, rfl⟩
  -- Step 4: Extend Φ to Ω \ B_ε(∂Ω) via an affine reflection-translation
  have hunion_bdd : Bornology.IsBounded (closure Ω ∪ V) := hΩ.isBounded.closure.union hV_bdd
  obtain ⟨R, hR_pos, hR_sub⟩ := hunion_bdd.subset_ball_lt 0 0
  let e₀ : E := stdBasisVec ⟨0, hn⟩
  have he₀_norm : ‖e₀‖ = 1 := norm_stdBasisVec ⟨0, hn⟩
  let Φ_core : E → E := fun x ↦ (x - (2 * ⟪x, e₀⟫) • e₀) + (3 * R) • e₀
  have hΦ_core_cont : Continuous Φ_core := by dsimp [Φ_core]; fun_prop
  have hΦ_core_out : ∀ x ∈ Ω, Φ_core x ∈ (closure Ω)ᶜ \ V := by
    intro x hx
    have hx_ball : ‖x‖ < R := by
      have h1 := hR_sub (Or.inl (subset_closure hx))
      rwa [Metric.mem_ball, dist_zero_right] at h1
    have hrefl_norm : ‖x - (2 * ⟪x, e₀⟫) • e₀‖ = ‖x‖ :=
      norm_householderReflection x e₀ he₀_norm
    have hnorm_gt : R < ‖Φ_core x‖ := by
      have htri : ‖(3 * R) • e₀‖ ≤ ‖Φ_core x‖ + ‖x - (2 * ⟪x, e₀⟫) • e₀‖ := by
        calc ‖(3 * R) • e₀‖ = ‖Φ_core x - (x - (2 * ⟪x, e₀⟫) • e₀)‖ := by
              dsimp [Φ_core]; congr 1; abel
          _ ≤ ‖Φ_core x‖ + ‖x - (2 * ⟪x, e₀⟫) • e₀‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he₀_norm, mul_one,
        hrefl_norm] at htri
      linarith
    have hnot_ball : Φ_core x ∉ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact hnorm_gt.le
    refine ⟨fun hcl ↦ hnot_ball (hR_sub (Or.inl hcl)), fun hV ↦ hnot_ball (hR_sub (Or.inr hV))⟩
  let Φ : E → E := fun x ↦
    if x ∈ U_ε then Φ_collar x else if x ∈ Ω then Φ_core x else 0
  have hΦ_eq_collar : EqOn Φ Φ_collar U_ε := fun x hxU ↦ by dsimp [Φ]; exact ite_eq_left hxU
  have hΦ_meas : Measurable Φ := by
    have h_ind : Measurable (O_collar.indicator Φ_collar) := by
      have hcont : ContinuousOn Φ_collar O_collar := (hΦ_collar_C₀.mono hO_sub_O₀).continuousOn
      refine measurable_of_isOpen fun U hU ↦ ?_
      have h_open_inter : IsOpen (O_collar ∩ Φ_collar ⁻¹' U) :=
        hcont.isOpen_inter_preimage hO_open hU
      by_cases h0 : (0 : E) ∈ U
      · have hpre : (O_collar.indicator Φ_collar) ⁻¹' U =
            (O_collar ∩ Φ_collar ⁻¹' U) ∪ O_collarᶜ := by
          ext x
          by_cases hx : x ∈ O_collar <;> simp [indicator, hx, h0]
        rw [hpre]
        exact h_open_inter.measurableSet.union hO_open.measurableSet.compl
      · have hpre : (O_collar.indicator Φ_collar) ⁻¹' U = O_collar ∩ Φ_collar ⁻¹' U := by
          ext x
          by_cases hx : x ∈ O_collar <;> simp [indicator, hx, h0]
        rw [hpre]
        exact h_open_inter.measurableSet
    have h_eq : Φ = fun x ↦
        if x ∈ U_ε then O_collar.indicator Φ_collar x else if x ∈ Ω then Φ_core x else 0 := by
      ext x
      dsimp [Φ]
      by_cases hxU : x ∈ U_ε
      · rw [ite_eq_left hxU, ite_eq_left hxU, indicator_of_mem (hU_ε_sub_O hxU)]
      · rw [ite_eq_right hxU, ite_eq_right hxU]
    rw [h_eq]
    exact h_ind.ite hU_ε_open.measurableSet
      (hΦ_core_cont.measurable.ite hΩ.isOpen.measurableSet measurable_const)
  have hΦ_img_compl : Φ '' Ω ⊆ (closure Ω)ᶜ := by
    rintro _ ⟨x, hxΩ, rfl⟩
    by_cases hxU : x ∈ U_ε
    · rw [hΦ_eq_collar hxU]
      exact hV_sub_compl ⟨x, hxU, rfl⟩
    · dsimp [Φ]
      rw [ite_eq_right hxU, ite_eq_left hxΩ]
      exact (hΦ_core_out x hxΩ).1
  have hΦ_bdd : Bornology.IsBounded (Φ '' Ω) := by
    have hcore_bdd : Bornology.IsBounded (Φ_core '' Ω) :=
      (hΩ.isBounded.subset_ball 0).elim fun R₁ hR₁ ↦
        (Metric.isBounded_ball (x := (0 : E)) (r := R₁ + 3 * R)).subset <| by
          rintro _ ⟨x, hxΩ, rfl⟩
          rw [Metric.mem_ball, dist_zero_right]
          have hx1 : ‖x‖ < R₁ := by
            have := hR₁ hxΩ; rwa [Metric.mem_ball, dist_zero_right] at this
          have hrefl_norm : ‖x - (2 * ⟪x, e₀⟫) • e₀‖ = ‖x‖ :=
            norm_householderReflection x e₀ he₀_norm
          calc ‖Φ_core x‖ ≤ ‖x - (2 * ⟪x, e₀⟫) • e₀‖ + ‖(3 * R) • e₀‖ := norm_add_le _ _
            _ = ‖x‖ + 3 * R := by
                rw [hrefl_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
                  he₀_norm, mul_one]
            _ < R₁ + 3 * R := by linarith
    refine (hV_bdd.union hcore_bdd).subset ?_
    rintro _ ⟨x, hxΩ, rfl⟩
    by_cases hxU : x ∈ U_ε
    · exact Or.inl ⟨x, hxU, (hΦ_eq_collar hxU).symm⟩
    · refine Or.inr ⟨x, hxΩ, ?_⟩
      dsimp [Φ]; rw [ite_eq_right hxU, ite_eq_left hxΩ]
  have hΦ_Cm : ContDiffOn ℝ (m : WithTop ℕ∞) Φ U_ε :=
    ((hΦ_collar_C₀.mono hO_sub_O₀).mono hU_ε_sub_O).congr hΦ_eq_collar
  have hΨ_Cm : ContDiffOn ℝ (m : WithTop ℕ∞) Φ_collar V :=
    hΦ_collar_C₀.mono (by rw [hV_eq]; exact inter_subset_left)
  refine ⟨ε, ε', V, Φ, hε_pos, hε'_pos, hV_open, hV_sub_compl, hΦ_bdd, hΦ_meas, hΦ_img_compl,
    ⟨Φ_collar, hΦ_Cm, hΦ_Cm.of_le (WithTop.coe_le_coe.mpr tsub_le_self),
      hΨ_Cm, hΨ_Cm.of_le (WithTop.coe_le_coe.mpr tsub_le_self),
      ⟨fun x hxU ↦ ⟨x, hxU, (hΦ_eq_collar hxU).symm⟩,
       fun x₁ hx₁ x₂ hx₂ heq ↦ by
         rw [hΦ_eq_collar hx₁] at heq
         rw [hΦ_eq_collar hx₂] at heq
         calc x₁ = Φ_collar (Φ_collar x₁) := (hΦ_collar_inv x₁ (hU_ε_sub_O hx₁)).2.symm
           _ = Φ_collar (Φ_collar x₂) := congrArg Φ_collar heq
           _ = x₂ := (hΦ_collar_inv x₂ (hU_ε_sub_O hx₂)).2,
       fun y hyV ↦ by
         obtain ⟨x, hxU, rfl⟩ := hyV
         exact ⟨x, hxU, hΦ_eq_collar hxU⟩⟩,
      fun y hyV ↦ by
        rw [hV_eq] at hyV
        exact hyV.2,
      fun x hxU ↦ by
        rw [hΦ_eq_collar hxU]
        exact (hΦ_collar_inv x (hU_ε_sub_O hxU)).2,
      fun y hyV ↦ by
        have hmem_U : Φ_collar y ∈ U_ε := by
          rw [hV_eq] at hyV
          exact hyV.2
        obtain ⟨x, hxU, rfl⟩ := hyV
        have hinv := (hΦ_collar_inv x (hU_ε_sub_O hxU)).2
        rw [hΦ_eq_collar hmem_U, hinv],
      hε'_sub_V⟩,
    ?_, ?_⟩
  · rintro _ ⟨x, ⟨hxΩ, hx_not_tube⟩, rfl⟩
    have hx_not_U : x ∉ U_ε := fun hxU ↦ hx_not_tube hxU.1
    dsimp [Φ]
    rw [ite_eq_right hx_not_U, ite_eq_left hxΩ]
    exact hΦ_core_out x hxΩ
  · intro x hxU
    have hev : Φ =ᶠ[𝓝 x] Φ_collar := by
      filter_upwards [hU_ε_open.mem_nhds hxU] with z hz
      exact hΦ_eq_collar hz
    rw [hev.fderiv_eq]
    exact hΦ_collar_det x (hU_ε_sub_O hxU)

end SeparableJacobianReflection

end PaperLib.EuclideanGeometry
