module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereGnomonicDuality

import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Geometry.GeometricFlow.SphereChartArea
import PaperLib.Geometry.GeometricFlow.SphereGaussMap
import PaperLib.Geometry.SpaceForm.Quermassintegral.VariationalAlgebra

/-!
# Spherical Dual Flow Variation and Smooth Dual Parametrization

Global differential-geometric and variational infrastructure (under standard Lean axioms) for
smooth 1-parameter families of strictly convex domains in $\mathbb{S}^{n+1} \subset
\mathbb{R}^{n+2}$ and their polar duals:

* Construction of the smooth dual boundary parametrization `XStar` and proof of the spherical dual
  flow variation pairing identity (`PaperLib.SpaceForm.sphereDualFlowVariation_of_dual`).

## Main results

* `PaperLib.SpaceForm.sphereDualFlowVariation_of_dual`: existence of a smooth dual boundary
  parametrization `XStar` satisfying interior/complement continuity and opposite normal-speed
  curvature-integral pairings.

## References

* C. Gerhardt, *Curvature Problems*, International Press, Somerville, MA, 2006, Ch. 9.
* C. Gerhardt, *Curvature flows in the sphere*, J. Differential Geom. **100** (2015), 301–347.
* P. Bryan, M. N. Ivaki, and J. Scheuer, *Harnack inequalities for curvatures in Riemannian and
  Lorentzian manifolds*, J. Reine Angew. Math. **764** (2020), 71–109, Sec. 4.
-/

public section
open PaperLib.Geometry.GeometricFlow
noncomputable section

open Filter Function MeasureTheory Metric Module Set SpaceForm TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 0. Private Symmetric-Function and Topology Helpers -/

private lemma normElemSymm_comp_perm {n : ℕ} (m : ℕ) (κ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    normElemSymm m (fun i ↦ κ (σ i)) = normElemSymm m κ := by
  rw [normElemSymm_def, normElemSymm_def, elemSymmCurv_def,
    elemSymmCurv_def]
  congr 1
  refine Finset.sum_nbij' (fun s ↦ s.map σ.toEmbedding) (fun t ↦ t.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at hs ⊢
    exact hs
  · intro t ht
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at ht ⊢
    exact ht
  · intro s _; ext i; simp
  · intro t _; ext i; simp
  · intro s _; simp [Finset.prod_map]

private lemma isInducing_sphereSpace_val {n : ℕ} :
    Topology.IsInducing (fun x : SphereAmbient n ↦ (x.val : EuclideanSpace ℝ (Fin (n + 2)))) := by
  have heq : (fun x : SphereAmbient n ↦ (x.val : EuclideanSpace ℝ (Fin (n + 2)))) =
      Subtype.val ∘ SphereSpace.toSphereHomeomorph (n + 1) 1 := by
    ext x; simp [SphereSpace.toSphereHomeomorph_apply]
  rw [heq]
  exact Topology.IsInducing.subtypeVal.comp (SphereSpace.toSphereHomeomorph (n + 1) 1).isInducing

/-! ### 1. Canonical Dual-Normal Uniqueness -/

private def IsDualNormalAt {n : ℕ}
    (X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
    (K₀ : Set (SphereAmbient n)) (s : ℝ) (p : SphereAmbient n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  ‖v‖ = 1 ∧ ⟪v, X s p.val⟫ = 0 ∧
    ∀ w : EuclideanSpace ℝ (Fin (n + 2)),
      ⟪w, (p.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0 →
      ⟪w, (sphereGaussMap K₀ p).val⟫ = 0 →
      ⟪v, fderiv ℝ (X s) p.val w⟫ = 0

private lemma linearIndependent_iff_det_ne_zero {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin m)) :
    LinearIndependent ℝ f ↔ (Matrix.of (fun i j : Fin m ↦ f i j)).det ≠ 0 := by
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j ↦ f i j)
  have hsum : ∀ c : Fin m → ℝ, (∑ i, c i • f i = 0) ↔ Matrix.vecMul c A = 0 := fun c ↦ by
    constructor
    · intro h; ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) h
      simpa [Matrix.vecMul, dotProduct, A, Finset.sum_apply, Pi.smul_apply] using hj
    · intro h; ext j
      have hj := congrFun h j
      simpa [Matrix.vecMul, dotProduct, A, Finset.sum_apply, Pi.smul_apply] using hj
  rw [Fintype.linearIndependent_iff, ← not_iff_not, not_not, not_forall]
  constructor
  · rintro ⟨c, hc⟩
    push Not at hc
    have hne : c ≠ 0 := fun h ↦ let ⟨i, hi⟩ := hc.2; hi (congrFun h i)
    exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hne, (hsum c).mp hc.1⟩
  · intro hdet
    obtain ⟨c, hne, hcA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    exact ⟨c, fun hall ↦ hne (funext (hall ((hsum c).mpr hcA)))⟩

private lemma unit_eq_or_eq_neg_of_orth_linearIndependent {n : ℕ}
    {b : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))} (hb : LinearIndependent ℝ b)
    {v₁ v₂ : EuclideanSpace ℝ (Fin (n + 2))} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h1 : ∀ i, ⟪v₁, b i⟫ = 0) (h2 : ∀ i, ⟪v₂, b i⟫ = 0) :
    v₁ = v₂ ∨ v₁ = -v₂ := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let f : Fin (n + 2) → E := Fin.cons v₁ b
  have hcons : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    rw [Fin.sum_univ_succ] at hsum; simp only [f, Fin.cons_zero, Fin.cons_succ] at hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun w : E ↦ ⟪v₁, w⟫) hsum
      rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hv₁, one_pow, mul_one, inner_sum, Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_right, h1 i, mul_zero], add_zero] at h
      exact h
    rw [hc0, zero_smul, zero_add] at hsum
    exact Fin.cases hc0 (Fintype.linearIndependent_iff.mp hb (fun j ↦ c j.succ) hsum)
  let bas := basisOfLinearIndependentOfCardEqFinrank hcons (by simp [E])
  let d : E := v₂ - ⟪v₂, v₁⟫ • v₁
  have hd_orth : ∀ i : Fin (n + 2), ⟪d, bas i⟫ = 0 := fun i ↦ by
    have hbi : (bas i : E) = f i := by
      simp [bas, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hbi]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [f, Fin.cons_zero, d, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv₁, one_pow, mul_one, sub_self]
    · simp only [f, Fin.cons_succ, d, inner_sub_left, real_inner_smul_left, h2 j, h1 j, mul_zero,
        sub_self]
  have hd0 : d = 0 := by
    have hself : ⟪d, d⟫ = 0 := by
      conv_lhs => arg 2; rw [← bas.sum_repr d]
      rw [sum_inner]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_left, real_inner_comm, hd_orth i, mul_zero]
    exact inner_self_eq_zero.mp hself
  have hv2_eq : v₂ = ⟪v₂, v₁⟫ • v₁ := sub_eq_zero.mp hd0
  have hsq : ⟪v₂, v₁⟫ ^ 2 = 1 := by
    have h := hv₂; rw [hv2_eq, norm_smul, Real.norm_eq_abs, hv₁, mul_one] at h
    nlinarith [sq_abs ⟪v₂, v₁⟫]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (one_pow 2).symm) with h | h
  · left; rw [hv2_eq, h, one_smul]
  · right; rw [hv2_eq, h, neg_one_smul, neg_neg]

/-! ### 2. Smooth Dual Parametrization and Spherical Dual Flow Variation -/

private lemma exists_local_dual_smooth_ext {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hfam : IsSmoothSphereFamily I t₀ K X)
    (hK_strict : ∀ t ∈ I, IsSphereStrictConvex (K t))
    (hK_hemi : ∀ t ∈ I, ∃ z_t : SphereAmbient n, K t ⊆ sphereOpenHemisphere z_t)
    (hK_conv : ∀ t ∈ I, IsSphereConvex (K t))
    (hdual_fwd : ∀ t ∈ I, ∀ p ∈ frontier (K t), ∃ pStar ∈ frontier (sphereDual (K t)),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (K t) p)
    (hdual_bwd : ∀ t ∈ I, ∀ pStar ∈ frontier (sphereDual (K t)), ∃ p ∈ frontier (K t),
      (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual (K t)) pStar)
    {pStar₀ : SphereAmbient n} (hpStar₀ : pStar₀ ∈ frontier (sphereDual (K t₀))) :
    let E := EuclideanSpace ℝ (Fin (n + 2))
    ∃ (δ : ℝ) (Y : ℝ → E → E),
      0 < δ ∧
      (∀ t ∈ I, ∀ m ∈ Metric.ball (pStar₀.val : E) δ, ContDiffAt ℝ ⊤ (Function.uncurry Y) (t, m)) ∧
      (∀ t ∈ I, ∀ p ∈ frontier (K t₀), ∀ q ∈ frontier (K t),
        (sphereGaussMap (K t₀) p).val.val ∈ Metric.ball (pStar₀.val : E) δ →
        X t p.val = q.val → Y t (sphereGaussMap (K t₀) p).val = sphereUnitNormal (K t) q) ∧
      ∀ t ∈ I, ∀ p ∈ frontier (K t₀),
        (sphereGaussMap (K t₀) p).val.val ∈ Metric.ball (pStar₀.val : E) δ →
        ∃ (pm : E → SphereAmbient n) (τ ρ : E → ℝ),
          ContinuousAt (fun m ↦ (pm m).val.val) (sphereGaussMap (K t₀) p).val.val ∧
          pm (sphereGaussMap (K t₀) p).val.val = p ∧
          ContinuousAt τ (sphereGaussMap (K t₀) p).val.val ∧
          τ (sphereGaussMap (K t₀) p).val.val = 0 ∧
          ContinuousAt ρ (sphereGaussMap (K t₀) p).val.val ∧
          ρ (sphereGaussMap (K t₀) p).val.val = 1 ∧
          ∀ᶠ z : ℝ × E in 𝓝 (t, (sphereGaussMap (K t₀) p).val.val),
            pm z.2 ∈ frontier (K t₀) ∧
            z.2 = ρ z.2 • (Real.cos (τ z.2) • (sphereGaussMap (K t₀) (pm z.2)).val +
              Real.sin (τ z.2) • (pm z.2).val) ∧
            IsDualNormalAt X (K t₀) z.1 (pm z.2) (Y z.1 z.2) := by
  classical
  intro E; let V := EuclideanSpace ℝ (Fin n)
  have ht₀ := hfam.1
  obtain ⟨z₀, hz₀⟩ := hK_hemi t₀ ht₀
  have hbij₀ := bijOn_sphereGaussMap_of_dual (hK_strict t₀ ht₀) (hK_conv t₀ ht₀) hz₀
    (hdual_fwd t₀ ht₀) (hdual_bwd t₀ ht₀)
  obtain ⟨p₀, hp₀_fr, hp₀_map⟩ := hbij₀.surjOn hpStar₀
  obtain ⟨φ₀, ν₀, hc₀⟩ := (hK_strict t₀ ht₀).1.2.2 p₀ hp₀_fr
  obtain ⟨Ψ, hΨ_cd, hΨ0, hΨ_right, _, hΨ_ν⟩ :=
    exists_localInverse_sphereNormal hc₀ ((hK_strict t₀ ht₀).2 p₀ hp₀_fr)
  obtain ⟨r₁, δ₁, Ψ₀, hr₁, hδ₁, hφ₀0, hφ₀d, hν₀d, hIso₀, hprop₀, hmem₀, _, hΨ₀_cd, hΨ₀_p,
    hΨ₀_fr⟩ := exists_sphereChart_tubular_frontier hc₀
  have hν₀0 : ν₀ 0 = (pStar₀.val : E) := by
    rw [← sphereUnitNormal_eq_of_isSphereBoundaryChart hc₀,
      ← coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 p₀ hp₀_fr), hp₀_map]
  have hnd_pos_ev : ∀ᶠ u in 𝓝 (0 : V), 0 < ((fderiv ℝ φ₀ u : V →ₗ[ℝ] E).normDet) :=
    (continuous_linearMap_normDet.continuousAt.comp
      (((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [normDet_of_isometry_eq_one hIso₀]
          exact Ioi_mem_nhds zero_lt_one)
  have hball_nhds : ∀ᶠ u in 𝓝 (0 : V), u ∈ Metric.ball (0 : V) r₁ := Metric.ball_mem_nhds 0 hr₁
  obtain ⟨r₂, hr₂, hr₂_prop⟩ := Metric.eventually_nhds_iff.mp
    (hball_nhds.and (hnd_pos_ev.and hΨ_ν))
  let F : ℝ × V → E := fun q ↦ X q.1 (φ₀ q.2)
  have hφ₀_fr : ∀ (u : V) (hu : u ∈ Metric.ball (0 : V) r₂),
      (⟨⟨φ₀ u, mem_sphere_zero_iff_norm.mpr (hprop₀ u (hr₂_prop (mem_ball.mp hu)).1).1⟩⟩
        : SphereAmbient n) ∈ frontier (K t₀) := fun u hu ↦
    sphereChart_frontier_of_mem hδ₁ hprop₀ hmem₀ (hr₂_prop (mem_ball.mp hu)).1 _ rfl
  have hF_cd : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ContDiffAt ℝ ⊤ F (s, u) := fun s hs u hu ↦ by
    have hu₁ := (hr₂_prop (mem_ball.mp hu)).1
    let pu : SphereAmbient n := ⟨⟨φ₀ u, mem_sphere_zero_iff_norm.mpr (hprop₀ u hu₁).1⟩⟩
    have hX_cd := hfam.2.2.2.2.1 s hs pu (hφ₀_fr u hu)
    exact hX_cd.comp (s, u) (contDiffAt_fst.prodMk
      ((hφ₀d.contDiffAt (isOpen_ball.mem_nhds hu₁)).comp (s, u) contDiffAt_snd))
  let e : Fin n → V := fun j ↦ EuclideanSpace.single j 1
  let W : ℝ × V → E := fun q ↦
    wedgeNormal (Fin.cons (F q) (fun j : Fin n ↦ fderiv ℝ F q (0, e j)))
  have hW_cd : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ContDiffAt ℝ ⊤ W (s, u) := fun s hs u hu ↦ by
    have hcd := hF_cd s hs u hu
    have hfd_cd : ContDiffAt ℝ ⊤ (fderiv ℝ F) (s, u) :=
      hcd.fderiv_right (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)
    refine (contDiff_wedgeNormal (n := n)).contDiffAt.comp (s, u)
      (contDiffAt_pi.mpr fun i ↦ Fin.cases hcd (fun j ↦ ?_) i)
    exact ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), e j)).contDiff.contDiffAt.comp (s, u) hfd_cd)
  have hF_deriv_u : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ∀ v : V,
      fderiv ℝ F (s, u) (0, v) = fderiv ℝ (fun y ↦ X s (φ₀ y)) u v := fun s hs u hu v ↦ by
    have hcd := hF_cd s hs u hu
    have hcomp : HasFDerivAt (fun y ↦ X s (φ₀ y))
        ((fderiv ℝ F (s, u)).comp ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V))) u :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp u
        ((hasFDerivAt_const s u).prodMk (hasFDerivAt_id u))
    rw [hcomp.fderiv]; rfl
  have hF_inj_u : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂,
      Injective (fderiv ℝ (fun y ↦ X s (φ₀ y)) u) := fun s hs u hu ↦ by
    have hu₁ := (hr₂_prop (mem_ball.mp hu)).1
    let pu : SphereAmbient n := ⟨⟨φ₀ u, mem_sphere_zero_iff_norm.mpr (hprop₀ u hu₁).1⟩⟩
    obtain ⟨M, hchart_u, _, _⟩ := isSphereBoundaryChart_shift (q := pu) hδ₁ hφ₀d hν₀d hprop₀ hmem₀
      hu₁ rfl (injective_of_normDet_pos (hr₂_prop (mem_ball.mp hu)).2.1)
    have hinjM := hfam.2.2.2.2.2 s hs pu (hφ₀_fr u hu) _ _ hchart_u
    have hshift : HasFDerivAt (fun z : V ↦ u + M z) M.toContinuousLinearMap 0 :=
      ((hasFDerivAt_const u 0).add M.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hfd_eq : fderiv ℝ (X s ∘ fun z ↦ φ₀ (u + M z)) 0 =
        (fderiv ℝ (fun y ↦ X s (φ₀ y)) u).comp M.toContinuousLinearMap := by
      have hd : DifferentiableAt ℝ (fun y ↦ X s (φ₀ y)) u :=
        (ContDiffAt.comp (g := F) (f := fun y : V ↦ (s, y)) u (hF_cd s hs u hu)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hd' : DifferentiableAt ℝ (fun y ↦ X s (φ₀ y)) (u + M 0) := by simpa [map_zero] using hd
      simpa [Function.comp_def, map_zero] using (hd'.hasFDerivAt.comp 0 hshift).fderiv
    rw [hfd_eq] at hinjM
    exact fun v₁ v₂ hv ↦ M.symm.injective (hinjM (by
      change fderiv ℝ (fun y ↦ X s (φ₀ y)) u (M (M.symm v₁)) =
        fderiv ℝ (fun y ↦ X s (φ₀ y)) u (M (M.symm v₂))
      rw [M.apply_symm_apply, M.apply_symm_apply, hv]))
  have hF_norm : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ‖F (s, u)‖ = 1 := fun s hs u hu ↦ by
    have hu₁ := (hr₂_prop (mem_ball.mp hu)).1
    let pu : SphereAmbient n := ⟨⟨φ₀ u, mem_sphere_zero_iff_norm.mpr (hprop₀ u hu₁).1⟩⟩
    obtain ⟨q, _, hqeq⟩ := (hfam.2.2.2.1 s hs).mapsTo ⟨pu, hφ₀_fr u hu, rfl⟩
    change ‖X s pu.val‖ = 1; rw [← hqeq]; exact q.norm_val
  have hW_ne : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, W (s, u) ≠ 0 := fun s hs u hu ↦ by
    refine wedgeNormal_ne_zero_of_linearIndependent ?_
    rw [Fintype.linearIndependent_iff]; intro c hsum
    have h0_orth : ∀ j : Fin n, ⟪fderiv ℝ F (s, u) (0, e j), F (s, u)⟫ = 0 := fun j ↦ by
      rw [hF_deriv_u s hs u hu]
      exact inner_self_fderiv_eq_zero_of_const_norm_nhds
        (((hF_cd s hs u hu).comp u (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun y hy ↦ hF_norm s hs y hy) (e j)
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, F (s, u)⟫) hsum
      rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hF_norm s hs u hu, one_pow, mul_one, sum_inner, Finset.sum_eq_zero fun j _ ↦ by
          rw [real_inner_smul_left, h0_orth j, mul_zero], add_zero] at h
      exact h
    rw [hc0, zero_smul, zero_add] at hsum
    have hlin : fderiv ℝ (fun y ↦ X s (φ₀ y)) u (∑ j : Fin n, c j.succ • e j) = 0 := by
      rw [map_sum]; simp_rw [map_smul, ← hF_deriv_u s hs u hu]; exact hsum
    have hvec0 : ∑ j : Fin n, c j.succ • e j = 0 :=
      hF_inj_u s hs u hu (hlin.trans (map_zero _).symm)
    intro i; refine Fin.cases hc0 (fun j ↦ ?_) i
    have horth := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
    rw [orthonormal_iff_ite] at horth
    simpa [e, sum_inner, real_inner_smul_left, ← EuclideanSpace.basisFun_apply, horth] using
      congrArg (fun v : V ↦ ⟪v, e j⟫) hvec0
  let N_unit : ℝ × V → E := fun q ↦ ‖W q‖⁻¹ • W q
  have hN_cd : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ContDiffAt ℝ ⊤ N_unit (s, u) :=
    fun s hs u hu ↦
      (((hW_cd s hs u hu).norm ℝ (hW_ne s hs u hu)).inv
        (norm_ne_zero_iff.mpr (hW_ne s hs u hu))).smul (hW_cd s hs u hu)
  have hN_norm : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ‖N_unit (s, u)‖ = 1 := fun s hs u hu ↦ by
    dsimp only [N_unit]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hW_ne s hs u hu))]
  have hN_pm : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ∀ q ∈ frontier (K s),
      F (s, u) = (q.val : E) →
      N_unit (s, u) = ⟪sphereUnitNormal (K s) q, N_unit (s, u)⟫ • sphereUnitNormal (K s) q ∧
      (⟪sphereUnitNormal (K s) q, N_unit (s, u)⟫ = 1 ∨
        ⟪sphereUnitNormal (K s) q, N_unit (s, u)⟫ = -1) := fun s hs u hu q hq_fr hFq ↦ by
    obtain ⟨φ_s, ν_s, hc_s⟩ := (hK_strict s hs).1.2.2 q hq_fr
    have hνs_eq := sphereUnitNormal_eq_of_isSphereBoundaryChart hc_s
    obtain ⟨rs, δs, Ψ_s, hrs, _, hφs0, hφsd, _, hIsos, hprops, _, _, hΨs_cd, hΨs_q, hΨs_fr⟩ :=
      exists_sphereChart_tubular_frontier hc_s
    have hprs0 := hprops 0 (Metric.mem_ball_self hrs)
    have hN_orth_q : ⟪(q.val : E), N_unit (s, u)⟫ = 0 := by
      rw [← hFq, real_inner_comm]; dsimp only [N_unit]; rw [real_inner_smul_left]
      have h0 := inner_wedgeNormal_eq_zero (Fin.cons (F (s, u))
        (fun j : Fin n ↦ fderiv ℝ F (s, u) (0, e j))) 0
      simp only [Fin.cons_zero] at h0; rw [h0, mul_zero]
    have hN_orth_dF : ∀ v : V, ⟪fderiv ℝ (fun y ↦ X s (φ₀ y)) u v, N_unit (s, u)⟫ = 0 := fun v ↦ by
      have hv_sum : v = ∑ j : Fin n, ⟪e j, v⟫ • e j := by
        have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
        simpa [e, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_apply_apply] using h.symm
      rw [hv_sum, map_sum, sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_left, ← hF_deriv_u s hs u hu,
        real_inner_comm (N_unit (s, u)) (fderiv ℝ F (s, u) (0, e j))]
      dsimp only [N_unit]; rw [real_inner_smul_left]
      have hj := inner_wedgeNormal_eq_zero (Fin.cons (F (s, u))
        (fun k : Fin n ↦ fderiv ℝ F (s, u) (0, e k))) j.succ
      simp only [Fin.cons_succ] at hj; rw [hj, mul_zero, mul_zero]
    -- The range of fderiv (X s ∘ φ₀) u equals the range of fderiv φ_s 0
    have hrange_sub : LinearMap.range (fderiv ℝ (fun y ↦ X s (φ₀ y)) u : V →ₗ[ℝ] E) ≤
        LinearMap.range (fderiv ℝ φ_s 0 : V →ₗ[ℝ] E) := by
      let g_u : V → V := fun y ↦ (Ψ_s (X s (φ₀ y))).1.1
      have hg_ev : (fun y ↦ X s (φ₀ y)) =ᶠ[𝓝 u] fun y ↦ φ_s (g_u y) := by
        have hX_cont : ContinuousAt (fun y ↦ X s (φ₀ y)) u :=
          (((hF_cd s hs u hu).comp u (contDiffAt_const.prodMk contDiffAt_id)).continuousAt)
        have hq_cont : ∀ᶠ y in 𝓝 u, ∃ qy ∈ frontier (K s), X s (φ₀ y) = (qy.val : E) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun y hy ↦ by
            have hy₁ := (hr₂_prop (mem_ball.mp hy)).1
            let py : SphereAmbient n := ⟨⟨φ₀ y, mem_sphere_zero_iff_norm.mpr (hprop₀ y hy₁).1⟩⟩
            obtain ⟨qy, hqy_fr, hqy_eq⟩ := (hfam.2.2.2.1 s hs).mapsTo ⟨py, hφ₀_fr y hy, rfl⟩
            exact ⟨qy, hqy_fr, hqy_eq.symm⟩
        have hΨs_ev : ∀ᶠ y in 𝓝 u, ∀ qy : SphereAmbient n, (qy.val : E) = X s (φ₀ y) →
            qy ∈ frontier (K s) →
            (Ψ_s qy.val).1.1 ∈ Metric.ball (0 : V) rs ∧ (Ψ_s qy.val).1.2 = 0 ∧
              (qy.val : E) = φ_s (Ψ_s qy.val).1.1 := by
          obtain ⟨O, hO_sub, hO_open, hqO⟩ := _root_.eventually_nhds_iff.mp hΨs_fr
          have hind : Topology.IsInducing (fun x : SphereAmbient n ↦ (x.val : E)) :=
            isInducing_sphereSpace_val
          obtain ⟨O_E, hO_E_open, hO_E_eq⟩ := hind.isOpen_iff.mp hO_open
          have hFq_O : X s (φ₀ u) ∈ O_E := by
            have : q ∈ (fun x : SphereAmbient n ↦ (x.val : E)) ⁻¹' O_E := hO_E_eq.symm ▸ hqO
            simpa [F, hFq] using this
          filter_upwards [hX_cont.eventually (hO_E_open.mem_nhds hFq_O)] with
            y hyOE qy hqy_eq hqy_fr
          have hqyO : qy ∈ O := hO_E_eq ▸ (show (qy.val : E) ∈ O_E by rw [hqy_eq]; exact hyOE)
          exact hO_sub qy hqyO hqy_fr
        filter_upwards [hq_cont, hΨs_ev] with y ⟨qy, hqy_fr, hqy_eq⟩ hΨy
        have := (hΨy qy hqy_eq.symm hqy_fr).2.2
        simpa [g_u, hqy_eq] using this
      have hgu0 : g_u u = 0 := by simp [g_u, show X s (φ₀ u) = (q.val : E) from hFq, hΨs_q]
      have hgu_diff : DifferentiableAt ℝ g_u u :=
        (((show DifferentiableAt ℝ Ψ_s (X s (φ₀ u)) by
          rw [show X s (φ₀ u) = (q.val : E) from hFq]
          exact hΨs_cd.differentiableAt (by simp)).comp u
          (((hF_cd s hs u hu).comp u
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))).fst).fst
      have hφs_diff : DifferentiableAt ℝ φ_s (g_u u) := by
        rw [hgu0]; exact (hφsd.contDiffAt (Metric.ball_mem_nhds 0 hrs)).differentiableAt (by simp)
      have hfd_comp : fderiv ℝ (fun y ↦ X s (φ₀ y)) u =
          (fderiv ℝ φ_s 0).comp (fderiv ℝ g_u u) := by
        rw [hg_ev.fderiv_eq]
        have h := (hφs_diff.hasFDerivAt.comp u hgu_diff.hasFDerivAt).fderiv
        rw [hgu0] at h; exact h
      rintro _ ⟨v, rfl⟩
      rw [hfd_comp]; exact ⟨fderiv ℝ g_u u v, rfl⟩
    have hrange_eq : LinearMap.range (fderiv ℝ (fun y ↦ X s (φ₀ y)) u : V →ₗ[ℝ] E) =
        LinearMap.range (fderiv ℝ φ_s 0 : V →ₗ[ℝ] E) :=
      Submodule.eq_of_le_of_finrank_eq hrange_sub (by
        rw [LinearMap.finrank_range_of_inj (hF_inj_u s hs u hu),
          LinearMap.finrank_range_of_inj (inj_of_isometry_fderiv hIsos)])
    have hN_orth_φs : ∀ v : V, ⟪fderiv ℝ φ_s 0 v, N_unit (s, u)⟫ = 0 := fun v ↦ by
      have hv_mem : fderiv ℝ φ_s 0 v ∈
          LinearMap.range (fderiv ℝ (fun y ↦ X s (φ₀ y)) u : V →ₗ[ℝ] E) :=
        hrange_eq ▸ ⟨v, rfl⟩
      rcases hv_mem with ⟨w, hw⟩; rw [← hw]; exact hN_orth_dF w
    have hφs0_orth := inner_self_fderiv_eq_zero_of_const_norm_nhds
      ((hφsd.contDiffAt (Metric.ball_mem_nhds 0 hrs)).differentiableAt (by simp))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hrs) fun z hz ↦ (hprops z hz).1)
    have hspan : N_unit (s, u) = ⟪ν_s 0, N_unit (s, u)⟫ • ν_s 0 := by
      have hdec := sphereFrame_decomp hprs0.1 hprs0.2.1 hprs0.2.2.1 hφs0_orth hprs0.2.2.2 hIsos
        (N_unit (s, u))
      rw [hφs0, hN_orth_q, zero_smul, zero_add, Finset.sum_eq_zero fun j _ ↦ by
        rw [hN_orth_φs (e j), zero_smul], add_zero] at hdec; exact hdec
    have hc_sq : ⟪ν_s 0, N_unit (s, u)⟫ ^ 2 = 1 := by
      have h := hN_norm s hs u hu
      rw [hspan, norm_smul, Real.norm_eq_abs, hprs0.2.1, mul_one] at h
      nlinarith [sq_abs ⟪ν_s 0, N_unit (s, u)⟫]
    rw [hνs_eq]
    exact ⟨hspan, sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm)⟩
  -- Define sign ε(s) at u = 0; show it is constant on ball 0 r₂ and locally constant on I
  let ε : ℝ → ℝ := fun s ↦
    if hs : s ∈ I then
      ⟪sphereUnitNormal (K s)
        ((hfam.2.2.2.1 s hs).mapsTo ⟨p₀, hp₀_fr, rfl⟩).choose, N_unit (s, 0)⟫
    else 1
  have hε_eq : ∀ s ∈ I, ∀ q ∈ frontier (K s), X s p₀.val = q.val →
      ε s = ⟪sphereUnitNormal (K s) q, N_unit (s, 0)⟫ := fun s hs q _ hq_eq ↦ by
    simp only [ε, hs, ↓reduceDIte]
    have hch := ((hfam.2.2.2.1 s hs).mapsTo ⟨p₀, hp₀_fr, rfl⟩).choose_spec
    have hq_eq' : ((hfam.2.2.2.1 s hs).mapsTo ⟨p₀, hp₀_fr, rfl⟩).choose = q :=
      SphereSpace.ext (Subtype.ext (hch.2.trans hq_eq))
    rw [hq_eq']
  have hε_val : ∀ s ∈ I, ε s = 1 ∨ ε s = -1 := fun s hs ↦ by
    obtain ⟨q, hq_fr, hq_eq⟩ := (hfam.2.2.2.1 s hs).mapsTo ⟨p₀, hp₀_fr, rfl⟩
    rw [hε_eq s hs q hq_fr hq_eq.symm]
    exact (hN_pm s hs 0 (Metric.mem_ball_self hr₂) q hq_fr (by simp [F, hφ₀0, ← hq_eq])).2
  have hε_loc : ∀ t ∈ I, ∀ᶠ s in 𝓝[I] t, ε s = ε t := fun t ht ↦ by
    obtain ⟨qt, hqt_fr, hqt_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨p₀, hp₀_fr, rfl⟩
    obtain ⟨zt, hzt⟩ := hK_hemi t ht
    obtain ⟨q', hq'_fr, hq'_neg⟩ := exists_frontier_inner_lt_zero hn (hK_strict t ht)
      (hK_conv t ht) hzt (hdual_fwd t ht) hqt_fr
    obtain ⟨_, ⟨p₁, hp₁_fr, rfl⟩, hp₁_eq⟩ := (hfam.2.2.2.1 t ht).2.2 ⟨q', hq'_fr, rfl⟩
    have hνt_eq : sphereUnitNormal (K t) qt = ε t • N_unit (t, 0) := by
      have hpm := hN_pm t ht 0 (Metric.mem_ball_self hr₂) qt hqt_fr (by simp [F, hφ₀0, ← hqt_eq])
      rw [hε_eq t ht qt hqt_fr hqt_eq.symm]
      rcases hpm.2 with h1 | h1
      · rw [h1, one_smul] at hpm; rw [h1, one_smul, hpm.1]
      · rw [h1, neg_one_smul] at hpm; rw [h1, neg_one_smul, hpm.1, neg_neg]
    have hneg_t : ⟪X t p₁.val, ε t • N_unit (t, 0)⟫ < 0 := by
      rw [← hνt_eq, hp₁_eq]; exact hq'_neg
    have hcont_t : ContinuousAt (fun s : ℝ ↦ ⟪X s p₁.val, ε t • N_unit (s, 0)⟫) t :=
      (ContinuousAt.comp (g := Function.uncurry X) (f := fun s : ℝ ↦ (s, (p₁.val : E)))
        (hfam.2.2.2.2.1 t ht p₁ hp₁_fr).continuousAt
        (continuousAt_id.prodMk continuousAt_const)).inner
        ((ContinuousAt.comp (g := N_unit) (f := fun s : ℝ ↦ (s, (0 : V)))
          (hN_cd t ht 0 (Metric.mem_ball_self hr₂)).continuousAt
          (continuousAt_id.prodMk continuousAt_const)).const_smul (ε t))
    filter_upwards [nhdsWithin_le_nhds (hcont_t.eventually (Iio_mem_nhds hneg_t)),
      self_mem_nhdsWithin] with s hs_neg hsI
    obtain ⟨qs, hqs_fr, hqs_eq⟩ := (hfam.2.2.2.1 s hsI).mapsTo ⟨p₀, hp₀_fr, rfl⟩
    obtain ⟨qs₁, hqs₁_fr, hqs₁_eq⟩ := (hfam.2.2.2.1 s hsI).mapsTo ⟨p₁, hp₁_fr, rfl⟩
    obtain ⟨qsStar, hqsStar_fr, hqsStar_eq⟩ := hdual_fwd s hsI qs hqs_fr
    have hdual_cl : IsClosed (sphereDual (K s)) := by
      rw [show sphereDual (K s) = ⋂ x ∈ K s, {w : SphereAmbient n | ⟪(x.val : E), (w.val : E)⟫ ≤ 0}
        by ext w; simp [mem_sphereDual_iff]]
      exact isClosed_biInter fun _ _ ↦
        isClosed_le (continuous_const.inner (continuous_sphereSpace_val (n + 1) 1)) continuous_const
    have hle_s : ⟪X s p₁.val, sphereUnitNormal (K s) qs⟫ ≤ 0 := by
      rw [← hqs₁_eq, ← hqsStar_eq]
      exact (hdual_cl.closure_eq ▸ hqsStar_fr.1) qs₁
        ((hK_strict s hsI).1.1.isClosed.closure_eq ▸ hqs₁_fr.1)
    have hνs_eq : sphereUnitNormal (K s) qs = ε s • N_unit (s, 0) := by
      have hpm := hN_pm s hsI 0 (Metric.mem_ball_self hr₂) qs hqs_fr (by simp [F, hφ₀0, ← hqs_eq])
      rw [hε_eq s hsI qs hqs_fr hqs_eq.symm]
      rcases hpm.2 with h1 | h1
      · rw [h1, one_smul] at hpm; rw [h1, one_smul, hpm.1]
      · rw [h1, neg_one_smul] at hpm; rw [h1, neg_one_smul, hpm.1, neg_neg]
    rw [hνs_eq] at hle_s
    rcases hε_val t ht with ht1 | ht1 <;> rcases hε_val s hsI with hs1 | hs1 <;>
      simp only [ht1, hs1, one_smul, neg_one_smul, inner_neg_right] at hs_neg hle_s ⊢ <;> linarith
  obtain ⟨εExt, hεExt⟩ := exists_contDiffAt_sign_extension hε_val hε_loc
  have hε_const_u : ∀ s ∈ I, ∀ u ∈ Metric.ball (0 : V) r₂, ∀ q ∈ frontier (K s),
      F (s, u) = (q.val : E) → sphereUnitNormal (K s) q = ε s • N_unit (s, u) :=
    fun s hs u hu q hq hFq ↦ by
    let g_sign : V → ℝ := fun y ↦
      if hy : y ∈ Metric.ball (0 : V) r₂ then
        ⟪sphereUnitNormal (K s)
          ((hfam.2.2.2.1 s hs).mapsTo
            ⟨⟨⟨φ₀ y, mem_sphere_zero_iff_norm.mpr (hprop₀ y (hr₂_prop (mem_ball.mp hy)).1).1⟩⟩,
              hφ₀_fr y hy, rfl⟩).choose, N_unit (s, y)⟫
      else 0
    have hg_cont : ContinuousOn g_sign (Metric.ball (0 : V) r₂) := fun y hy ↦ by
      have hcont_X : ContinuousAt (fun z : V ↦ F (s, z)) y :=
        ((hF_cd s hs y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      let X_sph : V → SphereAmbient n := fun z ↦
        if hz : z ∈ Metric.ball (0 : V) r₂ then
          ((hfam.2.2.2.1 s hs).mapsTo
            ⟨⟨⟨φ₀ z, mem_sphere_zero_iff_norm.mpr (hprop₀ z (hr₂_prop (mem_ball.mp hz)).1).1⟩⟩,
              hφ₀_fr z hz, rfl⟩).choose
        else SphereSpace.northPole
      have hX_sph_val : ∀ z ∈ Metric.ball (0 : V) r₂, (X_sph z).val.val = F (s, z) := fun z hz ↦ by
        dsimp only [X_sph]; rw [dite_eq_left hz]
        exact ((hfam.2.2.2.1 s hs).mapsTo
          ⟨⟨⟨φ₀ z, mem_sphere_zero_iff_norm.mpr (hprop₀ z (hr₂_prop (mem_ball.mp hz)).1).1⟩⟩,
            hφ₀_fr z hz, rfl⟩).choose_spec.2
      have hX_sph_fr : ∀ z ∈ Metric.ball (0 : V) r₂, X_sph z ∈ frontier (K s) := fun z hz ↦ by
        dsimp only [X_sph]; rw [dite_eq_left hz]
        exact ((hfam.2.2.2.1 s hs).mapsTo
          ⟨⟨⟨φ₀ z, mem_sphere_zero_iff_norm.mpr (hprop₀ z (hr₂_prop (mem_ball.mp hz)).1).1⟩⟩,
            hφ₀_fr z hz, rfl⟩).choose_spec.1
      have hX_sph_cont : ContinuousAt X_sph y := by
        have hind : Topology.IsInducing (fun x : SphereAmbient n ↦ (x.val : E)) :=
          isInducing_sphereSpace_val
        exact hind.continuousAt_iff.mpr (hcont_X.congr (Filter.eventually_of_mem
          (isOpen_ball.mem_nhds hy) fun z hz ↦ (hX_sph_val z hz).symm))
      have hν_cont : ContinuousAt (fun z : V ↦ sphereUnitNormal (K s) (X_sph z)) y := by
        have hgs_cont : ContinuousWithinAt (sphereGaussMap (K s)) (frontier (K s)) (X_sph y) :=
          continuousOn_sphereGaussMap_of_smooth (hK_strict s hs).1 (X_sph y) (hX_sph_fr y hy)
        have hmaps : MapsTo X_sph (Metric.ball (0 : V) r₂) (frontier (K s)) := hX_sph_fr
        have hcomp := hgs_cont.comp hX_sph_cont.continuousWithinAt hmaps
        have hval_c := ((continuous_sphereSpace_val (n + 1) 1).continuousAt.comp_continuousWithinAt
          hcomp).continuousAt (isOpen_ball.mem_nhds hy)
        exact hval_c.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦
          coe_sphereGaussMap_of_chart ((hK_strict s hs).1.2.2 (X_sph z) (hX_sph_fr z hz)))
      have hN_c : ContinuousAt (fun z : V ↦ N_unit (s, z)) y :=
        ((hN_cd s hs y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      exact ((hν_cont.inner hN_c).congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy)
        fun z hz ↦ by simp only [g_sign, X_sph, hz, ↓reduceDIte])).continuousWithinAt
    have hg_val : ∀ y ∈ Metric.ball (0 : V) r₂, g_sign y = 1 ∨ g_sign y = -1 := fun y hy ↦ by
      simp only [g_sign, hy, ↓reduceDIte]
      have hspec := ((hfam.2.2.2.1 s hs).mapsTo
        ⟨⟨⟨φ₀ y, mem_sphere_zero_iff_norm.mpr (hprop₀ y (hr₂_prop (mem_ball.mp hy)).1).1⟩⟩,
          hφ₀_fr y hy, rfl⟩).choose_spec
      exact (hN_pm s hs y hy _ hspec.1 hspec.2.symm).2
    have hpre : IsPreconnected (Metric.ball (0 : V) r₂) := (convex_ball (0 : V) r₂).isPreconnected
    have hsub : g_sign '' Metric.ball (0 : V) r₂ ⊆ ({1, -1} : Set ℝ) := by
      rintro _ ⟨y, hy, rfl⟩; exact hg_val y hy
    have hconn_img := hpre.image g_sign hg_cont
    have hgu_eq_g0 : g_sign u = g_sign 0 := by
      have h0mem : g_sign 0 ∈ g_sign '' Metric.ball (0 : V) r₂ :=
        ⟨0, Metric.mem_ball_self hr₂, rfl⟩
      have humem : g_sign u ∈ g_sign '' Metric.ball (0 : V) r₂ := ⟨u, hu, rfl⟩
      rcases hg_val 0 (Metric.mem_ball_self hr₂) with h0 | h0
      · rcases hg_val u hu with hu1 | hu1
        · exact hu1.trans h0.symm
        · exfalso
          have h1 := (isPreconnected_iff_subset_of_disjoint_closed.mp hconn_img)
            (Ici (0 : ℝ)) (Iic (-1 / 2 : ℝ)) isClosed_Ici isClosed_Iic
            (fun x hx ↦ by
              rcases hsub hx with rfl | rfl
              · exact Or.inl (by norm_num)
              · exact Or.inr (by norm_num))
            (by ext x; simp only [mem_inter_iff, mem_Ici, mem_Iic, mem_empty_iff_false, iff_false]
                rintro ⟨_, h1, h2⟩; linarith)
          rcases h1 with hL | hR
          · have : (0 : ℝ) ≤ g_sign u := hL humem; linarith
          · have : g_sign 0 ≤ -1 / 2 := hR h0mem; linarith
      · rcases hg_val u hu with hu1 | hu1
        · exfalso
          have h1 := (isPreconnected_iff_subset_of_disjoint_closed.mp hconn_img)
            (Ici (0 : ℝ)) (Iic (-1 / 2 : ℝ)) isClosed_Ici isClosed_Iic
            (fun x hx ↦ by
              rcases hsub hx with rfl | rfl
              · exact Or.inl (by norm_num)
              · exact Or.inr (by norm_num))
            (by ext x; simp only [mem_inter_iff, mem_Ici, mem_Iic, mem_empty_iff_false, iff_false]
                rintro ⟨_, h1, h2⟩; linarith)
          rcases h1 with hL | hR
          · have : (0 : ℝ) ≤ g_sign 0 := hL h0mem; linarith
          · have : g_sign u ≤ -1 / 2 := hR humem; linarith
        · exact hu1.trans h0.symm
    have hg0_eq : g_sign 0 = ε s := by
      simp only [g_sign, Metric.mem_ball_self hr₂, ↓reduceDIte]
      have hspec := ((hfam.2.2.2.1 s hs).mapsTo
        ⟨⟨⟨φ₀ 0, mem_sphere_zero_iff_norm.mpr (hprop₀ 0 (hr₂_prop (mem_ball.mp
          (Metric.mem_ball_self hr₂))).1).1⟩⟩,
          hφ₀_fr 0 (Metric.mem_ball_self hr₂), rfl⟩).choose_spec
      exact (hε_eq s hs _ hspec.1 (by simpa [hφ₀0] using hspec.2.symm)).symm
    have hgu_eq : g_sign u = ⟪sphereUnitNormal (K s) q, N_unit (s, u)⟫ := by
      simp only [g_sign, hu, ↓reduceDIte]
      have hspec := ((hfam.2.2.2.1 s hs).mapsTo
        ⟨⟨⟨φ₀ u, mem_sphere_zero_iff_norm.mpr (hprop₀ u (hr₂_prop (mem_ball.mp hu)).1).1⟩⟩,
          hφ₀_fr u hu, rfl⟩).choose_spec
      have hqeq : _ = q := SphereSpace.ext (Subtype.ext (hspec.2.trans hFq))
      rw [hqeq]
    have hpm := hN_pm s hs u hu q hq hFq
    have hsign_eq : ⟪sphereUnitNormal (K s) q, N_unit (s, u)⟫ = ε s :=
      hgu_eq.symm.trans (hgu_eq_g0.trans hg0_eq)
    rw [← hsign_eq]
    rcases hpm.2 with h1 | h1
    · rw [h1, one_smul] at hpm; rw [h1, one_smul, hpm.1]
    · rw [h1, neg_one_smul] at hpm; rw [h1, neg_one_smul, hpm.1, neg_neg]
  -- Choose δ > 0 around pStar₀.val such that Ψ is ContDiffAt on ball pStar₀.val δ,
  -- (Ψ m).1.1 ∈ ball 0 r₂, and for p ∈ frontier (K t₀) near pStar₀.val,
  -- p lies in the φ₀-chart and (Ψ (sphereGaussMap (K t₀) p).val).1.1 = u with φ₀ u = p.val.
  have hΨ_cd' : ContDiffAt ℝ ⊤ Ψ (pStar₀.val : E) := hν₀0 ▸ hΨ_cd
  have hΨ0' : Ψ (pStar₀.val : E) = ((0, 0), 1) := hν₀0 ▸ hΨ0
  have hΨ_cd_ev : ∀ᶠ m in 𝓝 (pStar₀.val : E),
      ContDiffAt ℝ ⊤ Ψ m ∧ (Ψ m).1.1 ∈ Metric.ball (0 : V) r₂ ∧
      (Ψ m).2 • (Real.cos (Ψ m).1.2 • ν₀ (Ψ m).1.1 +
        Real.sin (Ψ m).1.2 • φ₀ (Ψ m).1.1) = m := by
    have h1 := hΨ_cd'.eventually (by simp)
    have h2 : ∀ᶠ m in 𝓝 (pStar₀.val : E), (Ψ m).1.1 ∈ Metric.ball (0 : V) r₂ :=
      ((continuousAt_fst.comp continuousAt_fst).comp hΨ_cd'.continuousAt).eventually
        (by dsimp only [Function.comp_apply]; rw [hΨ0']; exact Metric.ball_mem_nhds 0 hr₂)
    exact h1.and (h2.and (hν₀0 ▸ hΨ_right))
  have : CompactSpace (frontier (K t₀)) := isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
  let hhe₀ : frontier (K t₀) ≃ₜ frontier (sphereDual (K t₀)) :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij₀.equiv)
      ((continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_sphereGaussMap_of_smooth (hK_strict t₀ ht₀).1)).codRestrict
          fun p ↦ hbij₀.mapsTo p.2)
  have hinv_near : ∀ᶠ pStar : frontier (sphereDual (K t₀)) in 𝓝 ⟨pStar₀, hpStar₀⟩,
      (Ψ₀ (hhe₀.symm pStar).1.val).1.1 ∈ Metric.ball (0 : V) r₂ ∧
      ((hhe₀.symm pStar).1.val : E) = φ₀ (Ψ₀ (hhe₀.symm pStar).1.1.val).1.1 := by
    have hsymm0 : hhe₀.symm ⟨pStar₀, hpStar₀⟩ = ⟨p₀, hp₀_fr⟩ :=
      hhe₀.symm_apply_eq.mpr (Subtype.ext hp₀_map.symm)
    have h1 : ∀ᶠ p : SphereAmbient n in 𝓝 p₀,
        p ∈ frontier (K t₀) →
          (Ψ₀ p.val).1.1 ∈ Metric.ball (0 : V) r₂ ∧ (p.val : E) = φ₀ (Ψ₀ p.val).1.1 := by
      have hball : ∀ᶠ p : SphereAmbient n in 𝓝 p₀, (Ψ₀ p.val).1.1 ∈ Metric.ball (0 : V) r₂ :=
        ((continuousAt_fst.comp continuousAt_fst).comp
          (ContinuousAt.comp (g := Ψ₀) (f := fun x : SphereAmbient n ↦ (x.val : E))
            hΨ₀_cd.continuousAt (continuous_sphereSpace_val (n + 1) 1).continuousAt)).eventually
          (by dsimp only [Function.comp_apply]; rw [hΨ₀_p]; exact Metric.ball_mem_nhds 0 hr₂)
      filter_upwards [hΨ₀_fr, hball] with p hp_fr hp_b hp_m
      exact ⟨hp_b, (hp_fr hp_m).2.2⟩
    have hcont_symm : ContinuousAt (fun q : frontier (sphereDual (K t₀)) ↦ (hhe₀.symm q).1)
        ⟨pStar₀, hpStar₀⟩ :=
      continuous_subtype_val.continuousAt.comp hhe₀.symm.continuous.continuousAt
    have hcont_ev : ∀ᶠ q : frontier (sphereDual (K t₀)) in 𝓝 ⟨pStar₀, hpStar₀⟩,
        (hhe₀.symm q).1 ∈ frontier (K t₀) →
          (Ψ₀ (hhe₀.symm q).1.val).1.1 ∈ Metric.ball (0 : V) r₂ ∧
            ((hhe₀.symm q).1.val : E) = φ₀ (Ψ₀ (hhe₀.symm q).1.val).1.1 :=
      hcont_symm.eventually (by
        change ∀ᶠ p in 𝓝 (hhe₀.symm ⟨pStar₀, hpStar₀⟩).1, _; rw [hsymm0]; exact h1)
    filter_upwards [hcont_ev] with q hq
    exact hq (hhe₀.symm q).2
  have hinv_ball : ∃ δ₂ > 0, ∀ p ∈ frontier (K t₀),
      dist ((sphereGaussMap (K t₀) p).val : E) (pStar₀.val : E) < δ₂ →
      ∃ u ∈ Metric.ball (0 : V) r₂, (p.val : E) = φ₀ u ∧
        ((sphereGaussMap (K t₀) p).val : E) = ν₀ u := by
    obtain ⟨U_fr, hU_sub, hU_open, hU_mem⟩ := _root_.eventually_nhds_iff.mp hinv_near
    have hind : Topology.IsInducing (fun q : frontier (sphereDual (K t₀)) ↦ (q.1.val : E)) :=
      isInducing_sphereSpace_val.comp Topology.IsInducing.subtypeVal
    obtain ⟨U_E, hU_E_open, hU_E_eq⟩ := hind.isOpen_iff.mp hU_open
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hU_E_open (pStar₀.val : E)
      (by have : (⟨pStar₀, hpStar₀⟩ : frontier (sphereDual (K t₀))) ∈ _ := hU_E_eq.symm ▸ hU_mem
          exact this)
    refine ⟨δ₂, hδ₂, fun p hp hdist ↦ ?_⟩
    let q : frontier (sphereDual (K t₀)) := ⟨sphereGaussMap (K t₀) p, hbij₀.mapsTo hp⟩
    have hqU : q ∈ U_fr := hU_E_eq ▸ hδ₂_sub (mem_ball.mpr hdist)
    have hsymm_q : (hhe₀.symm q).1 = p := by
      have : hhe₀ ⟨p, hp⟩ = q := Subtype.ext rfl
      rw [← this, hhe₀.symm_apply_apply]
    obtain ⟨hu_b, hp_eq⟩ := hU_sub q hqU
    rw [hsymm_q] at hu_b hp_eq
    refine ⟨(Ψ₀ p.val).1.1, hu_b, hp_eq, ?_⟩
    obtain ⟨_, _, hnorm, _⟩ := isSphereBoundaryChart_shift hδ₁ hφ₀d hν₀d hprop₀ hmem₀
      (hr₂_prop (mem_ball.mp hu_b)).1 hp_eq
      (injective_of_normDet_pos (hr₂_prop (mem_ball.mp hu_b)).2.1)
    rw [coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 p hp), hnorm]
  obtain ⟨δ₁', hδ₁', hδ₁'_prop⟩ := Metric.eventually_nhds_iff.mp hΨ_cd_ev
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := hinv_ball
  let δ : ℝ := min δ₁' δ₂
  let Y : ℝ → E → E := fun s m ↦ εExt s • N_unit (s, (Ψ m).1.1)
  refine ⟨δ, Y, lt_min hδ₁' hδ₂, fun t ht m hm ↦ ?_, fun t ht p hp q hq hm hXq ↦ ?_,
    fun t ht p hp hm ↦ ?_⟩
  · obtain ⟨hΨm_cd, hΨm_b, _⟩ := hδ₁'_prop ((mem_ball.mp hm).trans_le (min_le_left _ _))
    exact ((hεExt t ht).2.1.comp (t, m) contDiffAt_fst).smul
      ((hN_cd t ht (Ψ m).1.1 hΨm_b).comp (t, m)
        (contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ (contDiffAt_fst.comp _ hΨm_cd)).comp (t, m)
          contDiffAt_snd)))
  · obtain ⟨u, hu_b, hp_eq, hgs_eq⟩ := hδ₂_prop p hp ((mem_ball.mp hm).trans_le (min_le_right _ _))
    have hΨ_gs : (Ψ (sphereGaussMap (K t₀) p).val).1.1 = u := by
      rw [hgs_eq, (hr₂_prop (mem_ball.mp hu_b)).2.2]
    dsimp only [Y]; rw [(hεExt t ht).1, hΨ_gs]
    exact (hε_const_u t ht u hu_b q hq (by dsimp only [F]; rw [← hp_eq, hXq])).symm
  · set m₀ : E := (sphereGaussMap (K t₀) p).val.val
    obtain ⟨u₀, hu₀_b, hp_eq, hgs_eq⟩ :=
      hδ₂_prop p hp ((mem_ball.mp hm).trans_le (min_le_right _ _))
    obtain ⟨hΨm₀_cd, _, _⟩ := hδ₁'_prop ((mem_ball.mp hm).trans_le (min_le_left _ _))
    have hΨ_m₀ : Ψ m₀ = ((u₀, 0), 1) := by
      dsimp only [m₀]; rw [hgs_eq]; exact (hr₂_prop (mem_ball.mp hu₀_b)).2.2
    let pm : E → SphereAmbient n := fun m ↦
      if h : (Ψ m).1.1 ∈ Metric.ball (0 : V) r₂ then
        ⟨⟨φ₀ (Ψ m).1.1, mem_sphere_zero_iff_norm.mpr (hprop₀ _ (hr₂_prop (mem_ball.mp h)).1).1⟩⟩
      else p₀
    let τ : E → ℝ := fun m ↦ (Ψ m).1.2
    let ρ : E → ℝ := fun m ↦ (Ψ m).2
    have hΨu_cont : ContinuousAt (fun m ↦ (Ψ m).1.1) m₀ :=
      (continuousAt_fst.comp continuousAt_fst).comp hΨm₀_cd.continuousAt
    have hpm_val_ev : (fun m ↦ (pm m).val.val) =ᶠ[𝓝 m₀] fun m ↦ φ₀ (Ψ m).1.1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hm) fun m hm_b ↦ by
        have hmb := (hδ₁'_prop ((mem_ball.mp hm_b).trans_le (min_le_left _ _))).2.1
        dsimp only [pm]; rw [dite_eq_left hmb]
    have hpm_cont : ContinuousAt (fun m ↦ (pm m).val.val) m₀ := by
      have hφ_c : ContinuousAt φ₀ (Ψ m₀).1.1 := by
        rw [show (Ψ m₀).1.1 = u₀ by rw [hΨ_m₀]]
        exact hφ₀d.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (hr₂_prop (mem_ball.mp hu₀_b)).1)
      exact (ContinuousAt.comp (g := φ₀) (f := fun m ↦ (Ψ m).1.1) hφ_c hΨu_cont).congr
        hpm_val_ev.symm
    have hpm_m₀ : pm m₀ = p := SphereSpace.ext (Subtype.ext (by
      have hself : (pm m₀).val.val = φ₀ (Ψ m₀).1.1 := hpm_val_ev.self_of_nhds
      change (pm m₀).val.val = p.val.val
      rw [hself, show (Ψ m₀).1.1 = u₀ by rw [hΨ_m₀], hp_eq]))
    refine ⟨pm, τ, ρ, hpm_cont, hpm_m₀,
      (continuousAt_snd.comp continuousAt_fst).comp hΨm₀_cd.continuousAt, by simp [τ, hΨ_m₀],
      continuousAt_snd.comp hΨm₀_cd.continuousAt, by simp [ρ, hΨ_m₀], ?_⟩
    have hz_ball : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀), z.2 ∈ Metric.ball (pStar₀.val : E) δ :=
      continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hm)
    have hz_ε : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀), εExt z.1 = ε t := by
      have hε' : ∀ᶠ s in 𝓝 t, εExt s = ε t := (hεExt t ht).2.2
      exact (continuousAt_fst (p := (t, m₀))).eventually hε'
    have hz_Wne : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀), W (z.1, (Ψ z.2).1.1) ≠ 0 := by
      have hW_c : ContinuousAt W (t, (Ψ m₀).1.1) := by
        rw [show (Ψ m₀).1.1 = u₀ by rw [hΨ_m₀]]; exact (hW_cd t ht u₀ hu₀_b).continuousAt
      have hΨu_z : ContinuousAt (fun z : ℝ × E ↦ (z.1, (Ψ z.2).1.1)) (t, m₀) :=
        continuousAt_fst.prodMk (ContinuousAt.comp (g := fun m ↦ (Ψ m).1.1) (f := Prod.snd)
          hΨu_cont (continuousAt_snd (p := (t, m₀))))
      exact (ContinuousAt.comp (g := W) (f := fun z : ℝ × E ↦ (z.1, (Ψ z.2).1.1))
        hW_c hΨu_z).eventually (isOpen_ne.mem_nhds (by
          change W (t, (Ψ m₀).1.1) ≠ 0; rw [show (Ψ m₀).1.1 = u₀ by rw [hΨ_m₀]]
          exact hW_ne t ht u₀ hu₀_b))
    have hz_Xcd : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀),
        ContDiffAt ℝ ⊤ (Function.uncurry X) (z.1, (pm z.2).val.val) := by
      have hXev := (hfam.2.2.2.2.1 t ht p hp).eventually (by simp)
      have hpm_z : ContinuousAt (fun z : ℝ × E ↦ (z.1, (pm z.2).val.val)) (t, m₀) :=
        continuousAt_fst.prodMk (ContinuousAt.comp (g := fun m ↦ (pm m).val.val) (f := Prod.snd)
          hpm_cont (continuousAt_snd (p := (t, m₀))))
      exact hpm_z.eventually (by
        change ∀ᶠ q in 𝓝 (t, (pm m₀).val.val), _; rw [hpm_m₀]; exact hXev)
    filter_upwards [hz_ball, hz_ε, hz_Wne, hz_Xcd] with z hz_b hz_εz hz_W hz_X
    obtain ⟨_, hu_b, hright⟩ := hδ₁'_prop ((mem_ball.mp hz_b).trans_le (min_le_left _ _))
    set u : V := (Ψ z.2).1.1
    have hu₁ := (hr₂_prop (mem_ball.mp hu_b)).1
    have hpm_eq : pm z.2 =
        ⟨⟨φ₀ u, mem_sphere_zero_iff_norm.mpr (hprop₀ u hu₁).1⟩⟩ := by
      dsimp only [pm]; exact dite_eq_left hu_b
    have hpm_fr : pm z.2 ∈ frontier (K t₀) := hpm_eq ▸ hφ₀_fr u hu_b
    obtain ⟨M, hc_u, hν_u, _⟩ := isSphereBoundaryChart_shift (q := pm z.2) hδ₁ hφ₀d hν₀d hprop₀
      hmem₀ hu₁ (by rw [hpm_eq]) (injective_of_normDet_pos (hr₂_prop (mem_ball.mp hu_b)).2.1)
    have hgs_u : ((sphereGaussMap (K t₀) (pm z.2)).val : E) = ν₀ u := by
      rw [coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 (pm z.2) hpm_fr), hν_u]
    refine ⟨hpm_fr, by rw [hgs_u, hpm_eq]; exact hright.symm, ?_, ?_, ?_⟩
    · dsimp only [Y, N_unit]; rw [hz_εz, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_W), mul_one]
      rcases hε_val t ht with h1 | h1 <;> simp [h1]
    · dsimp only [Y, N_unit]; rw [real_inner_smul_left, real_inner_smul_left]
      have h0 := inner_wedgeNormal_eq_zero (Fin.cons (F (z.1, u))
        (fun j : Fin n ↦ fderiv ℝ F (z.1, u) (0, e j))) 0
      simp only [Fin.cons_zero] at h0
      rw [show X z.1 (pm z.2).val = F (z.1, u) by rw [hpm_eq], h0]; ring
    · intro w hw_p hw_ν
      have hX_cd' : ContDiffAt ℝ ⊤ (Function.uncurry X) (z.1, φ₀ u) := by
        simpa [hpm_eq] using hz_X
      have hφ_cd : ContDiffAt ℝ ⊤ φ₀ u := hφ₀d.contDiffAt (isOpen_ball.mem_nhds hu₁)
      have hF_cdz : ContDiffAt ℝ ⊤ F (z.1, u) :=
        hX_cd'.comp (z.1, u) (contDiffAt_fst.prodMk (hφ_cd.comp (z.1, u) contDiffAt_snd))
      have hX_diff : DifferentiableAt ℝ (X z.1) (φ₀ u) :=
        (hX_cd'.comp (φ₀ u) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hF_chain : ∀ v : V,
          fderiv ℝ (X z.1) (φ₀ u) (fderiv ℝ φ₀ u v) = fderiv ℝ F (z.1, u) (0, v) := fun v ↦ by
        have h1 : HasFDerivAt (fun y ↦ X z.1 (φ₀ y))
            ((fderiv ℝ (X z.1) (φ₀ u)).comp (fderiv ℝ φ₀ u)) u :=
          hX_diff.hasFDerivAt.comp u (hφ_cd.differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun y ↦ X z.1 (φ₀ y))
            ((fderiv ℝ F (z.1, u)).comp ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V))) u :=
          (hF_cdz.differentiableAt (by simp)).hasFDerivAt.comp u
            ((hasFDerivAt_const z.1 u).prodMk (hasFDerivAt_id u))
        have heq := h1.unique h2
        exact congrArg (fun L : V →L[ℝ] E ↦ L v) heq
      -- Express w in the range of fderiv φ₀ u using the shifted chart hc_u
      rcases hc_u with ⟨ru, hru, _, _, _, _, _, hφu0, hφud, _, hpropu, hIsou, _, _⟩
      have hpru0 := hpropu 0 (Metric.mem_ball_self hru)
      have hφu_orth : ∀ v : V, ⟪fderiv ℝ (fun y ↦ φ₀ (u + M y)) 0 v, φ₀ (u + M 0)⟫ = 0 :=
        inner_self_fderiv_eq_zero_of_const_norm_nhds
          ((hφud.contDiffAt (Metric.ball_mem_nhds 0 hru)).differentiableAt (by simp))
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hru) fun y hy ↦ (hpropu y hy).1)
      have hw_dec := sphereFrame_decomp hpru0.1 hpru0.2.1 hpru0.2.2.1 hφu_orth hpru0.2.2.2 hIsou w
      dsimp only at hw_dec
      have hφu0' : φ₀ (u + M 0) = (pm z.2).val := by simpa [map_zero] using hφu0
      have hνu0' : ν₀ (u + M 0) = (sphereGaussMap (K t₀) (pm z.2)).val := by
        simp [map_zero, hgs_u]
      rw [hφu0', hνu0', real_inner_comm w ((pm z.2).val : E), hw_p,
        real_inner_comm w ((sphereGaussMap (K t₀) (pm z.2)).val : E), hw_ν,
        zero_smul, zero_smul, add_zero, zero_add] at hw_dec
      have hshift : HasFDerivAt (fun y : V ↦ u + M y) M.toContinuousLinearMap 0 :=
        ((hasFDerivAt_const u 0).add M.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
      have hfd_shift : fderiv ℝ (fun y ↦ φ₀ (u + M y)) 0 =
          (fderiv ℝ φ₀ u).comp M.toContinuousLinearMap := by
        have hd' : DifferentiableAt ℝ φ₀ (u + M 0) := by
          simpa [map_zero] using hφ_cd.differentiableAt (by simp)
        simpa [Function.comp_def, map_zero] using (hd'.hasFDerivAt.comp 0 hshift).fderiv
      let v' : V := M (∑ j : Fin n, ⟪fderiv ℝ (fun y ↦ φ₀ (u + M y)) 0 (e j), w⟫ • e j)
      have hw_eq : w = fderiv ℝ φ₀ u v' := by
        rw [hw_dec]; dsimp only [v']; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, hfd_shift]; rfl
      rw [show (pm z.2).val.val = φ₀ u by rw [hpm_eq], hw_eq, hF_chain v']
      have hv_sum : v' = ∑ j : Fin n, ⟪e j, v'⟫ • e j := by
        have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v'
        simpa [e, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_apply_apply] using h.symm
      rw [hv_sum, show ((0 : ℝ), ∑ j : Fin n, ⟪e j, v'⟫ • e j) =
          ∑ j : Fin n, ⟪e j, v'⟫ • ((0 : ℝ), e j) from
        Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]), map_sum, inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_right]; dsimp only [Y, N_unit]
      rw [real_inner_smul_left, real_inner_smul_left]
      have hj := inner_wedgeNormal_eq_zero (Fin.cons (F (z.1, u))
        (fun k : Fin n ↦ fderiv ℝ F (z.1, u) (0, e k))) j.succ
      simp only [Fin.cons_succ] at hj; rw [hj]; ring

private lemma local_dual_ext_eventuallyEq {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hfam : IsSmoothSphereFamily I t₀ K X)
    (hK_strict : ∀ t ∈ I, IsSphereStrictConvex (K t))
    {t : ℝ} (ht : t ∈ I) {p : SphereAmbient n} (hp : p ∈ frontier (K t₀))
    {q : SphereAmbient n} (hq : q ∈ frontier (K t)) (hXq : X t p.val = q.val)
    {Y₁ Y₂ : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hY₁_c : ContinuousAt (Function.uncurry Y₁) (t, (sphereGaussMap (K t₀) p).val.val))
    (hY₂_c : ContinuousAt (Function.uncurry Y₂) (t, (sphereGaussMap (K t₀) p).val.val))
    (hY₁_0 : Y₁ t (sphereGaussMap (K t₀) p).val = sphereUnitNormal (K t) q)
    (hY₂_0 : Y₂ t (sphereGaussMap (K t₀) p).val = sphereUnitNormal (K t) q)
    (h₁ : ∃ (pm : EuclideanSpace ℝ (Fin (n + 2)) → SphereAmbient n)
      (τ ρ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ),
      ContinuousAt (fun m ↦ (pm m).val.val) (sphereGaussMap (K t₀) p).val.val ∧
      pm (sphereGaussMap (K t₀) p).val.val = p ∧
      ContinuousAt τ (sphereGaussMap (K t₀) p).val.val ∧
      τ (sphereGaussMap (K t₀) p).val.val = 0 ∧
      ContinuousAt ρ (sphereGaussMap (K t₀) p).val.val ∧
      ρ (sphereGaussMap (K t₀) p).val.val = 1 ∧
      ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin (n + 2)) in 𝓝 (t, (sphereGaussMap (K t₀) p).val.val),
        pm z.2 ∈ frontier (K t₀) ∧
        z.2 = ρ z.2 • (Real.cos (τ z.2) • (sphereGaussMap (K t₀) (pm z.2)).val +
          Real.sin (τ z.2) • (pm z.2).val) ∧
        IsDualNormalAt X (K t₀) z.1 (pm z.2) (Y₁ z.1 z.2))
    (h₂ : ∃ (pm : EuclideanSpace ℝ (Fin (n + 2)) → SphereAmbient n)
      (τ ρ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ),
      ContinuousAt (fun m ↦ (pm m).val.val) (sphereGaussMap (K t₀) p).val.val ∧
      pm (sphereGaussMap (K t₀) p).val.val = p ∧
      ContinuousAt τ (sphereGaussMap (K t₀) p).val.val ∧
      τ (sphereGaussMap (K t₀) p).val.val = 0 ∧
      ContinuousAt ρ (sphereGaussMap (K t₀) p).val.val ∧
      ρ (sphereGaussMap (K t₀) p).val.val = 1 ∧
      ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin (n + 2)) in 𝓝 (t, (sphereGaussMap (K t₀) p).val.val),
        pm z.2 ∈ frontier (K t₀) ∧
        z.2 = ρ z.2 • (Real.cos (τ z.2) • (sphereGaussMap (K t₀) (pm z.2)).val +
          Real.sin (τ z.2) • (pm z.2).val) ∧
        IsDualNormalAt X (K t₀) z.1 (pm z.2) (Y₂ z.1 z.2)) :
    Function.uncurry Y₁ =ᶠ[𝓝 (t, (sphereGaussMap (K t₀) p).val.val)] Function.uncurry Y₂ := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  let m₀ : E := (sphereGaussMap (K t₀) p).val.val
  obtain ⟨pm₁, τ₁, ρ₁, hpm₁_c, hpm₁_0, hτ₁_c, hτ₁_0, hρ₁_c, hρ₁_0, h₁_ev⟩ := h₁
  obtain ⟨pm₂, τ₂, ρ₂, hpm₂_c, hpm₂_0, hτ₂_c, hτ₂_0, hρ₂_c, hρ₂_0, h₂_ev⟩ := h₂
  have ht₀ := hfam.1
  obtain ⟨φ, ν, hc⟩ := (hK_strict t₀ ht₀).1.2.2 p hp
  obtain ⟨Ψ, hΨ_cd, hΨ0, _, hΨ_left, _⟩ :=
    exists_localInverse_sphereNormal hc ((hK_strict t₀ ht₀).2 p hp)
  obtain ⟨r₁, δ₁, Ψ₀, hr₁, hδ₁, hφ0, hφd, hνd, hIso, hprop, hmem, _, hΨ₀_cd, hΨ₀_p, hΨ₀_fr⟩ :=
    exists_sphereChart_tubular_frontier hc
  have hν0 : ν 0 = m₀ := by
    rw [← sphereUnitNormal_eq_of_isSphereBoundaryChart hc,
      ← coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 p hp)]
  have hnd_pos_ev : ∀ᶠ u in 𝓝 (0 : V), 0 < ((fderiv ℝ φ u : V →ₗ[ℝ] E).normDet) :=
    (continuous_linearMap_normDet.continuousAt.comp
      (((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [normDet_of_isometry_eq_one hIso]
          exact Ioi_mem_nhds zero_lt_one)
  have hfoot_eq : ∀ (pm : E → SphereAmbient n) (τ ρ : E → ℝ),
      ContinuousAt (fun m ↦ (pm m).val.val) m₀ → pm m₀ = p →
      ContinuousAt τ m₀ → τ m₀ = 0 → ContinuousAt ρ m₀ → ρ m₀ = 1 →
      (∀ᶠ z : ℝ × E in 𝓝 (t, m₀), pm z.2 ∈ frontier (K t₀) ∧
        z.2 = ρ z.2 • (Real.cos (τ z.2) • (sphereGaussMap (K t₀) (pm z.2)).val +
          Real.sin (τ z.2) • (pm z.2).val)) →
      ∀ᶠ z : ℝ × E in 𝓝 (t, m₀),
        (Ψ z.2).1.1 ∈ Metric.ball (0 : V) r₁ ∧ (pm z.2).val.val = φ (Ψ z.2).1.1 ∧
        ((sphereGaussMap (K t₀) (pm z.2)).val : E) = ν (Ψ z.2).1.1 := by
    intro pm τ ρ hpm_c hpm_0 hτ_c hτ_0 hρ_c hρ_0 hev
    have hpm_s_c : ContinuousAt pm m₀ := isInducing_sphereSpace_val.continuousAt_iff.mpr hpm_c
    have hΨ₀_pm : ContinuousAt Ψ₀ (pm m₀).val.val := by rw [hpm_0]; exact hΨ₀_cd.continuousAt
    have hw_c : ContinuousAt (fun m ↦ (Ψ₀ (pm m).val).1.1) m₀ :=
      (continuousAt_fst.comp continuousAt_fst).comp
        (ContinuousAt.comp (g := Ψ₀) (f := fun m ↦ (pm m).val.val) hΨ₀_pm hpm_c)
    have hw_0 : (Ψ₀ (pm m₀).val).1.1 = 0 := by rw [hpm_0, hΨ₀_p]
    have hq_c : ContinuousAt (fun m ↦ (((Ψ₀ (pm m).val).1.1, τ m), ρ m)) m₀ :=
      (hw_c.prodMk hτ_c).prodMk hρ_c
    have hq_0 : (((Ψ₀ (pm m₀).val).1.1, τ m₀), ρ m₀) = (((0 : V), (0 : ℝ)), (1 : ℝ)) := by
      rw [hw_0, hτ_0, hρ_0]
    have hleft_ev : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀),
        Ψ (ρ z.2 • (Real.cos (τ z.2) • ν (Ψ₀ (pm z.2).val).1.1 +
          Real.sin (τ z.2) • φ (Ψ₀ (pm z.2).val).1.1)) =
        (((Ψ₀ (pm z.2).val).1.1, τ z.2), ρ z.2) :=
      (hq_c.comp (continuousAt_snd (p := (t, m₀)))).eventually (by
        change ∀ᶠ q in 𝓝 (((Ψ₀ (pm m₀).val).1.1, τ m₀), ρ m₀), _; rw [hq_0]; exact hΨ_left)
    have hfr_ev := (hpm_s_c.comp (continuousAt_snd (p := (t, m₀)))).eventually
      (hpm_0.symm ▸ hΨ₀_fr)
    have hnd_ev := (hw_c.comp (continuousAt_snd (p := (t, m₀)))).eventually
      (hw_0.symm ▸ hnd_pos_ev)
    filter_upwards [hev, hleft_ev, hfr_ev, hnd_ev] with z ⟨hpm_fr, htub⟩ hleft hfr hnd
    obtain ⟨hw_b, _, hpm_φ⟩ := hfr hpm_fr
    dsimp only [Function.comp_apply] at hw_b hpm_φ hnd
    obtain ⟨_, _, hν_w, _⟩ := isSphereBoundaryChart_shift (q := pm z.2) hδ₁ hφd hνd hprop hmem
      hw_b hpm_φ (injective_of_normDet_pos hnd)
    have hgs_w : ((sphereGaussMap (K t₀) (pm z.2)).val : E) = ν (Ψ₀ (pm z.2).val).1.1 := by
      rw [coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 (pm z.2) hpm_fr), hν_w]
    have hG : ρ z.2 • (Real.cos (τ z.2) • ν (Ψ₀ (pm z.2).val).1.1 +
        Real.sin (τ z.2) • φ (Ψ₀ (pm z.2).val).1.1) = z.2 := by
      rw [← hgs_w, ← hpm_φ]; exact htub.symm
    have hΨ_eq : Ψ z.2 = (((Ψ₀ (pm z.2).val).1.1, τ z.2), ρ z.2) :=
      (congrArg Ψ hG.symm).trans hleft
    rw [hΨ_eq]; exact ⟨hw_b, hpm_φ, hgs_w⟩
  have hf₁ := hfoot_eq pm₁ τ₁ ρ₁ hpm₁_c hpm₁_0 hτ₁_c hτ₁_0 hρ₁_c hρ₁_0
    (h₁_ev.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hf₂ := hfoot_eq pm₂ τ₂ ρ₂ hpm₂_c hpm₂_0 hτ₂_c hτ₂_0 hρ₂_c hρ₂_0
    (h₂_ev.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  -- Linear independence of the tangent+position frame near (t, 0) via determinant continuity
  let e : Fin n → V := fun j ↦ EuclideanSpace.single j 1
  let F : ℝ × V → E := fun q ↦ X q.1 (φ q.2)
  have hF_cd0 : ContDiffAt ℝ ⊤ F (t, (0 : V)) :=
    (hφ0.symm ▸ hfam.2.2.2.2.1 t ht p hp).comp (t, (0 : V))
      (contDiffAt_fst.prodMk
        ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).comp (t, (0 : V)) contDiffAt_snd))
  let b : ℝ × V → Fin (n + 1) → E := fun q ↦
    Fin.cons (F q) (fun j : Fin n ↦ fderiv ℝ F q (0, e j))
  have hb_cont : ContinuousAt b (t, 0) := by
    have hfd_c := (hF_cd0.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt
    exact continuousAt_pi.mpr fun i ↦ Fin.cases hF_cd0.continuousAt (fun j ↦
      ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), e j)).continuous.continuousAt).comp hfd_c) i
  have hb0_li : LinearIndependent ℝ (b (t, 0)) := by
    have hF_deriv0 : ∀ v : V, fderiv ℝ F (t, 0) (0, v) = fderiv ℝ (X t ∘ φ) 0 v := fun v ↦ by
      have hc1 : HasFDerivAt (X t ∘ φ)
          ((fderiv ℝ F (t, 0)).comp ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V))) 0 :=
        (hF_cd0.differentiableAt (by simp)).hasFDerivAt.comp 0
          ((hasFDerivAt_const t 0).prodMk (hasFDerivAt_id 0))
      rw [hc1.fderiv]; rfl
    have hF_norm_ev : ∀ᶠ y in 𝓝 (0 : V), ‖(X t ∘ φ) y‖ = 1 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₁) fun y hy ↦ by
        let py : SphereAmbient n := ⟨⟨φ y, mem_sphere_zero_iff_norm.mpr (hprop y hy).1⟩⟩
        obtain ⟨qy, _, hqy⟩ := (hfam.2.2.2.1 t ht).mapsTo
          ⟨py, sphereChart_frontier_of_mem hδ₁ hprop hmem hy py rfl, rfl⟩
        change ‖X t py.val‖ = 1; rw [← hqy]; exact qy.norm_val
    have h0_orth : ∀ j : Fin n, ⟪fderiv ℝ F (t, 0) (0, e j), F (t, 0)⟫ = 0 := fun j ↦ by
      rw [hF_deriv0]
      exact inner_self_fderiv_eq_zero_of_const_norm_nhds
        ((hF_cd0.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
        hF_norm_ev (e j)
    rw [Fintype.linearIndependent_iff]; intro c hsum
    rw [Fin.sum_univ_succ] at hsum; simp only [b, Fin.cons_zero, Fin.cons_succ] at hsum
    have hF0_norm : ‖F (t, 0)‖ = 1 := by
      change ‖X t (φ 0)‖ = 1; rw [hφ0, hXq]; exact q.norm_val
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, F (t, 0)⟫) hsum
      rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hF0_norm, one_pow, mul_one, sum_inner, Finset.sum_eq_zero fun j _ ↦ by
          rw [real_inner_smul_left, h0_orth j, mul_zero], add_zero] at h
      exact h
    rw [hc0, zero_smul, zero_add] at hsum
    have hinj := hfam.2.2.2.2.2 t ht p hp φ ν hc
    have hvec0 : ∑ j : Fin n, c j.succ • e j = 0 := hinj (by
      rw [map_sum, map_zero]; simp_rw [map_smul, ← hF_deriv0]; exact hsum)
    intro i; refine Fin.cases hc0 (fun j ↦ ?_) i
    have horth := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
    rw [orthonormal_iff_ite] at horth
    simpa [e, sum_inner, real_inner_smul_left, ← EuclideanSpace.basisFun_apply, horth] using
      congrArg (fun v : V ↦ ⟪v, e j⟫) hvec0
  let w₀ : E := wedgeNormal (b (t, 0))
  have hw₀_ne : w₀ ≠ 0 := wedgeNormal_ne_zero_of_linearIndependent hb0_li
  let fcons : ℝ × V → Fin (n + 2) → E := fun q ↦ Fin.cons w₀ (b q)
  have hcons0_li : LinearIndependent ℝ (fcons (t, 0)) := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    rw [Fin.sum_univ_succ] at hsum; simp only [fcons, Fin.cons_zero, Fin.cons_succ] at hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun v : E ↦ ⟪w₀, v⟫) hsum
      rw [inner_zero_right, inner_add_right, real_inner_smul_right, inner_sum,
        Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_right, inner_wedgeNormal_eq_zero (b (t, 0)) i, mul_zero],
        add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hw₀_ne)
    rw [hc0, zero_smul, zero_add] at hsum
    exact Fin.cases hc0 (Fintype.linearIndependent_iff.mp hb0_li (fun j ↦ c j.succ) hsum)
  have hdet0 : (Matrix.of (fun i j : Fin (n + 2) ↦ (fcons (t, 0) i) j)).det ≠ 0 :=
    (linearIndependent_iff_det_ne_zero (fcons (t, 0))).mp hcons0_li
  have hdet_cont : ContinuousAt (fun q : ℝ × V ↦
      (Matrix.of (fun i j : Fin (n + 2) ↦ (fcons q i) j)).det) (t, 0) :=
    (Continuous.matrix_det (continuous_id : Continuous (fun M : Matrix (Fin (n + 2))
      (Fin (n + 2)) ℝ ↦ M))).continuousAt.comp (continuousAt_pi.mpr fun i ↦
      continuousAt_pi.mpr fun j ↦ (EuclideanSpace.proj j).continuous.continuousAt.comp
        (Fin.cases continuousAt_const (fun k ↦ (continuousAt_pi.mp hb_cont) k) i))
  have hΨu_snd : ContinuousAt (fun z : ℝ × E ↦ (Ψ z.2).1.1) (t, m₀) :=
    (continuousAt_fst.comp continuousAt_fst).comp
      ((hν0 ▸ hΨ_cd).continuousAt.comp (continuousAt_snd (p := (t, m₀))))
  have hΨu_c : ContinuousAt (fun z : ℝ × E ↦ (z.1, (Ψ z.2).1.1)) (t, m₀) :=
    continuousAt_fst.prodMk hΨu_snd
  have hΨu_0 : (t, (Ψ m₀).1.1) = (t, (0 : V)) := by rw [← hν0, hΨ0]
  have hb_li_ev : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀), LinearIndependent ℝ (b (z.1, (Ψ z.2).1.1)) :=
    (hΨu_c.eventually (hΨu_0.symm ▸ (hdet_cont.eventually (isOpen_ne.mem_nhds hdet0)))).mono
      fun z hz ↦ ((linearIndependent_iff_det_ne_zero (fcons (z.1, (Ψ z.2).1.1))).mpr hz).comp
        Fin.succ (Fin.succ_injective _)
  have hX_cd_ev : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀),
      ContDiffAt ℝ ⊤ (Function.uncurry X) (z.1, φ (Ψ z.2).1.1) := by
    have hXev := (hfam.2.2.2.2.1 t ht p hp).eventually (by simp)
    have hφ_c : ContinuousAt φ (Ψ m₀).1.1 := by
      rw [show (Ψ m₀).1.1 = 0 by rw [← hν0, hΨ0]]
      exact hφd.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr₁)
    have hcomp_c : ContinuousAt (fun z : ℝ × E ↦ (z.1, φ (Ψ z.2).1.1)) (t, m₀) :=
      continuousAt_fst.prodMk
        (ContinuousAt.comp (g := φ) (f := fun z : ℝ × E ↦ (Ψ z.2).1.1) hφ_c hΨu_snd)
    exact hcomp_c.eventually (by
      change ∀ᶠ q in 𝓝 (t, φ (Ψ m₀).1.1), _; rw [show (Ψ m₀).1.1 = 0 by rw [← hν0, hΨ0], hφ0]
      exact hXev)
  have hpos_ev : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀), 0 < ⟪Y₁ z.1 z.2, Y₂ z.1 z.2⟫ := by
    have hνq : ‖sphereUnitNormal (K t) q‖ = 1 := by
      obtain ⟨φq, νq, hcq⟩ := (hK_strict t ht).1.2.2 q hq
      rw [sphereUnitNormal_eq_of_isSphereBoundaryChart hcq]
      rcases hcq with ⟨rq, hrq, _, _, _, _, _, _, _, _, hpq, _, _, _⟩
      exact (hpq 0 (Metric.mem_ball_self hrq)).2.1
    have h1 : 0 < ⟪Y₁ t m₀, Y₂ t m₀⟫ := by
      dsimp only [m₀]; rw [hY₁_0, hY₂_0, real_inner_self_eq_norm_sq, hνq, one_pow]
      exact zero_lt_one
    exact (hY₁_c.inner hY₂_c).eventually (Ioi_mem_nhds h1)
  filter_upwards [h₁_ev, h₂_ev, hf₁, hf₂, hb_li_ev, hX_cd_ev, hpos_ev] with
    z h1 h2 ⟨hu_b, hpm1_φ, hgs1_ν⟩ ⟨_, hpm2_φ, hgs2_ν⟩ hbli hXcd hpos
  set u : V := (Ψ z.2).1.1
  change LinearIndependent ℝ (b (z.1, u)) at hbli
  change ContDiffAt ℝ ⊤ (Function.uncurry X) (z.1, φ u) at hXcd
  change 0 < ⟪Y₁ z.1 z.2, Y₂ z.1 z.2⟫ at hpos
  have hpm_eq : pm₁ z.2 = pm₂ z.2 := SphereSpace.ext (Subtype.ext (hpm1_φ.trans hpm2_φ.symm))
  have hφ_cd : ContDiffAt ℝ ⊤ φ u := hφd.contDiffAt (isOpen_ball.mem_nhds hu_b)
  have hF_cdz : ContDiffAt ℝ ⊤ F (z.1, u) :=
    hXcd.comp (z.1, u) (contDiffAt_fst.prodMk (hφ_cd.comp (z.1, u) contDiffAt_snd))
  have hX_diff : DifferentiableAt ℝ (X z.1) (φ u) :=
    (hXcd.comp (φ u) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hchain : ∀ j : Fin n,
      fderiv ℝ F (z.1, u) (0, e j) = fderiv ℝ (X z.1) (φ u) (fderiv ℝ φ u (e j)) := fun j ↦ by
    have ha : HasFDerivAt (fun y ↦ X z.1 (φ y))
        ((fderiv ℝ (X z.1) (φ u)).comp (fderiv ℝ φ u)) u :=
      hX_diff.hasFDerivAt.comp u (hφ_cd.differentiableAt (by simp)).hasFDerivAt
    have hb : HasFDerivAt (fun y ↦ X z.1 (φ y))
        ((fderiv ℝ F (z.1, u)).comp ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V))) u :=
      (hF_cdz.differentiableAt (by simp)).hasFDerivAt.comp u
        ((hasFDerivAt_const z.1 u).prodMk (hasFDerivAt_id u))
    exact (congrArg (fun L : V →L[ℝ] E ↦ L (e j)) (ha.unique hb)).symm
  have hφ_orth_p : ∀ j : Fin n, ⟪fderiv ℝ φ u (e j), φ u⟫ = 0 := fun j ↦
    inner_self_fderiv_eq_zero_of_const_norm_nhds (hφ_cd.differentiableAt (by simp))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu_b) fun y hy ↦ (hprop y hy).1) (e j)
  have hφ_orth_ν : ∀ j : Fin n, ⟪fderiv ℝ φ u (e j), ν u⟫ = 0 := fun j ↦ (hprop u hu_b).2.2.2 (e j)
  have horth_of : ∀ v : E, IsDualNormalAt X (K t₀) z.1 (pm₁ z.2) v →
      ∀ i : Fin (n + 1), ⟪v, b (z.1, u) i⟫ = 0 := fun v hv i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [b, Fin.cons_zero]; change ⟪v, X z.1 (φ u)⟫ = 0
      rw [← hpm1_φ]; exact hv.2.1
    · simp only [b, Fin.cons_succ]; rw [hchain j, ← hpm1_φ]
      exact hv.2.2 (fderiv ℝ φ u (e j)) (hpm1_φ.symm ▸ hφ_orth_p j) (hgs1_ν.symm ▸ hφ_orth_ν j)
  rcases unit_eq_or_eq_neg_of_orth_linearIndependent hbli h1.2.2.1 h2.2.2.1
      (horth_of (Y₁ z.1 z.2) h1.2.2) (horth_of (Y₂ z.1 z.2) (hpm_eq ▸ h2.2.2)) with h | h
  · exact h
  · exfalso; rw [h, inner_neg_left, real_inner_self_eq_norm_sq, h2.2.2.1, one_pow] at hpos; linarith

/-- **Spherical dual flow variation**: along any smooth 1-parameter family of strictly convex
geodesically convex spherical domains `K t` contained in open hemispheres with polar duals
satisfying the Gauss-map curvature-inversion duality, there exists a smooth dual boundary
parametrization `XStar` satisfying interior/complement continuity and opposite normal-speed
curvature-integral pairings for all $k \le n$. -/
theorem sphereDualFlowVariation_of_dual {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hfam : IsSmoothSphereFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t))
    (hK_strict : ∀ t ∈ I, IsSphereStrictConvex (K t))
    (hK_hemi : ∀ t ∈ I, ∃ z_t : SphereAmbient n, K t ⊆ sphereOpenHemisphere z_t)
    (hK_conv : ∀ t ∈ I, IsSphereConvex (K t))
    (hdual_strict : ∀ t ∈ I, IsSphereStrictConvex (sphereDual (K t)))
    (hdual_fwd : ∀ t ∈ I, ∀ p ∈ frontier (K t), ∃ pStar ∈ frontier (sphereDual (K t)),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (K t) p ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i,
        spherePrincipalCurvatures (sphereDual (K t)) pStar i =
          (spherePrincipalCurvatures (K t) p (σ i))⁻¹)
    (hdual_bwd : ∀ t ∈ I, ∀ pStar ∈ frontier (sphereDual (K t)), ∃ p ∈ frontier (K t),
      (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual (K t)) pStar) :
    ∃ XStar : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)),
      IsSmoothSphereFamily I t₀ (fun t ↦ sphereDual (K t)) XStar ∧
      ((∀ x ∈ interior (sphereDual (K t₀)),
          ∀ᶠ t in 𝓝[I] t₀, x ∈ sphereDual (K t)) ∧
        (∀ x ∈ (sphereDual (K t₀))ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ sphereDual (K t))) ∧
      ∀ k : ℕ, k ≤ n →
        ∫ p in frontier (sphereDual (K t₀)),
          normElemSymm (n - k) (spherePrincipalCurvatures (sphereDual (K t₀)) p) *
            ⟪derivWithin (fun t ↦ XStar t p.val) I t₀,
              sphereUnitNormal (sphereDual (K t₀)) p⟫
          ∂(μHE[n] : Measure (SphereAmbient n)) =
        -(∫ p in frontier (K t₀),
          normElemSymm k (spherePrincipalCurvatures (K t₀) p) *
            ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
          ∂(μHE[n] : Measure (SphereAmbient n))) := by
  classical
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  have ht₀ := hfam.1
  obtain ⟨z₀, hz₀⟩ := hK_hemi t₀ ht₀
  have hfwd_simple : ∀ t ∈ I, ∀ p ∈ frontier (K t), ∃ pStar ∈ frontier (sphereDual (K t)),
      (pStar.val : E) = sphereUnitNormal (K t) p := fun t ht p hp ↦ by
    obtain ⟨pStar, hpStar, hpeq, _⟩ := hdual_fwd t ht p hp; exact ⟨pStar, hpStar, hpeq⟩
  -- Cover compact frontier (sphereDual (K t₀)) by finitely many local smooth dual extensions
  have hloc := fun (q : frontier (sphereDual (K t₀))) ↦
    exists_local_dual_smooth_ext hn hfam hK_strict hK_hemi hK_conv hfwd_simple hdual_bwd q.2
  choose δ Y hδ_pos hY_cd hY_eq hY_can using hloc
  let U : frontier (sphereDual (K t₀)) → Set (SphereAmbient n) := fun q ↦
    {x : SphereAmbient n | dist (x.val : E) (q.1.val : E) < δ q / 2}
  have hU_open : ∀ q, IsOpen (U q) := fun q ↦
    isOpen_lt ((continuous_sphereSpace_val (n + 1) 1).dist continuous_const) continuous_const
  obtain ⟨F, hF_cov⟩ := isClosed_frontier.isCompact.elim_finite_subcover U hU_open
    (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, by simp [U, half_pos (hδ_pos ⟨q, hq⟩)]⟩)
  let pick : List (frontier (sphereDual (K t₀))) → ℝ → E → E :=
    List.foldr (fun q acc s m ↦ if dist m (q.1.val : E) < δ q / 2 then Y q s m else acc s m)
      (fun _ _ ↦ 0)
  let XStar : ℝ → E → E := pick F.toList
  have hpick_val : ∀ (l : List (frontier (sphereDual (K t₀)))) (s : ℝ) (m v : E),
      (∃ r ∈ l, dist m (r.1.val : E) < δ r / 2) →
      (∀ r ∈ l, dist m (r.1.val : E) < δ r / 2 → Y r s m = v) →
      pick l s m = v := by
    intro l s m v hex hall
    induction l with
    | nil => rcases hex with ⟨_, h, _⟩; exact nomatch h
    | cons r rs ih =>
      simp only [pick, List.foldr_cons]
      split_ifs with hr
      · exact hall r List.mem_cons_self hr
      · rcases hex with ⟨r', hr', hlt'⟩
        rcases List.mem_cons.mp hr' with rfl | hrs
        · exact (hr hlt').elim
        · exact ih ⟨r', hrs, hlt'⟩ fun r'' hr'' ↦ hall r'' (List.mem_cons_of_mem r hr'')
  have hpick_ev : ∀ (l : List (frontier (sphereDual (K t₀)))) (t : ℝ) (m₀ : E) (Y₀ : ℝ → E → E),
      (∃ r ∈ l, dist m₀ (r.1.val : E) < δ r / 2) →
      (∀ r ∈ l, dist m₀ (r.1.val : E) < δ r →
        Function.uncurry (Y r) =ᶠ[𝓝 (t, m₀)] Function.uncurry Y₀) →
      Function.uncurry (pick l) =ᶠ[𝓝 (t, m₀)] Function.uncurry Y₀ := by
    intro l t m₀ Y₀ hex hall
    induction l with
    | nil => rcases hex with ⟨_, h, _⟩; exact nomatch h
    | cons r rs ih =>
      by_cases hlt : dist m₀ (r.1.val : E) < δ r / 2
      · have hopen : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀), dist z.2 (r.1.val : E) < δ r / 2 :=
          (continuous_snd.dist continuous_const).continuousAt.eventually (Iio_mem_nhds hlt)
        have hlt' : dist m₀ (r.1.val : E) < δ r := by linarith [hδ_pos r]
        filter_upwards [hopen, hall r List.mem_cons_self hlt'] with z hz heq
        change (if dist z.2 (r.1.val : E) < δ r / 2 then Y r z.1 z.2 else pick rs z.1 z.2) =
          Y₀ z.1 z.2
        rw [ite_eq_left hz]; exact heq
      · rcases hex with ⟨r', hr', hlt'⟩
        rcases List.mem_cons.mp hr' with rfl | hrs
        · exact (hlt hlt').elim
        · have hih := ih ⟨r', hrs, hlt'⟩ fun r'' hr'' ↦ hall r'' (List.mem_cons_of_mem r hr'')
          by_cases hlt2 : dist m₀ (r.1.val : E) < δ r
          · filter_upwards [hall r List.mem_cons_self hlt2, hih] with z heq₁ heq₂
            change (if dist z.2 (r.1.val : E) < δ r / 2 then Y r z.1 z.2 else pick rs z.1 z.2) =
              Y₀ z.1 z.2
            split_ifs
            · exact heq₁
            · exact heq₂
          · have hgt : δ r / 2 < dist m₀ (r.1.val : E) := by
              push Not at hlt2; linarith [hδ_pos r]
            have hopen : ∀ᶠ z : ℝ × E in 𝓝 (t, m₀), ¬ dist z.2 (r.1.val : E) < δ r / 2 :=
              ((continuous_snd.dist continuous_const).continuousAt.eventually
                (Ioi_mem_nhds hgt)).mono fun z hz ↦ not_lt_of_gt hz
            filter_upwards [hopen, hih] with z hz heq
            change (if dist z.2 (r.1.val : E) < δ r / 2 then Y r z.1 z.2 else pick rs z.1 z.2) =
              Y₀ z.1 z.2
            rw [ite_eq_right hz]; exact heq
  have hbij₀ := bijOn_sphereGaussMap_of_dual (hK_strict t₀ ht₀) (hK_conv t₀ ht₀) hz₀
    (hfwd_simple t₀ ht₀) (hdual_bwd t₀ ht₀)
  have hXStar_val : ∀ t ∈ I, ∀ p ∈ frontier (K t₀), ∀ q ∈ frontier (K t),
      X t p.val = q.val → XStar t (sphereGaussMap (K t₀) p).val = sphereUnitNormal (K t) q := by
    intro t ht p hp q hq hXq
    obtain ⟨r₀, hr₀F, hr₀_mem⟩ := mem_iUnion₂.mp (hF_cov (hbij₀.mapsTo hp))
    refine hpick_val F.toList t _ _ ⟨r₀, Finset.mem_toList.mpr hr₀F, hr₀_mem⟩ fun r _ hr_lt ↦ ?_
    exact hY_eq r t ht p hp q hq (mem_ball.mpr (by linarith [hδ_pos r])) hXq
  have hXStar_cd : ∀ t ∈ I, ∀ pStar ∈ frontier (sphereDual (K t₀)),
      ContDiffAt ℝ ⊤ (Function.uncurry XStar) (t, pStar.val) := fun t ht pStar hpStar ↦ by
    obtain ⟨p, hp_fr, hp_eq⟩ := hbij₀.surjOn hpStar
    obtain ⟨q, hq_fr, hq_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨p, hp_fr, rfl⟩
    obtain ⟨r₀, hr₀F, hr₀_mem⟩ := mem_iUnion₂.mp (hF_cov hpStar)
    have hr₀_ball : (pStar.val : E) ∈ Metric.ball (r₀.1.val : E) (δ r₀) :=
      mem_ball.mpr (by change dist (pStar.val : E) (r₀.1.val : E) < δ r₀ / 2 at hr₀_mem
                       linarith [hδ_pos r₀])
    have hev : Function.uncurry XStar =ᶠ[𝓝 (t, (pStar.val : E))] Function.uncurry (Y r₀) := by
      refine hpick_ev F.toList t (pStar.val : E) (Y r₀)
        ⟨r₀, Finset.mem_toList.mpr hr₀F, hr₀_mem⟩ fun r _ hr_lt ↦ ?_
      have hr_ball : (sphereGaussMap (K t₀) p).val.val ∈ Metric.ball (r.1.val : E) (δ r) := by
        rw [hp_eq]; exact mem_ball.mpr hr_lt
      have hr₀_ball' : (sphereGaussMap (K t₀) p).val.val ∈ Metric.ball (r₀.1.val : E) (δ r₀) := by
        rw [hp_eq]; exact hr₀_ball
      rw [← hp_eq]
      exact local_dual_ext_eventuallyEq hfam hK_strict ht hp_fr hq_fr hq_eq.symm
        (hY_cd r t ht _ hr_ball).continuousAt (hY_cd r₀ t ht _ hr₀_ball').continuousAt
        (hY_eq r t ht p hp_fr q hq_fr hr_ball hq_eq.symm)
        (hY_eq r₀ t ht p hp_fr q hq_fr hr₀_ball' hq_eq.symm)
        (hY_can r t ht p hp_fr hr_ball) (hY_can r₀ t ht p hp_fr hr₀_ball')
    exact (hY_cd r₀ t ht (pStar.val : E) hr₀_ball).congr_of_eventuallyEq hev
  have hXStar_t₀ : ∀ pStar ∈ frontier (sphereDual (K t₀)), XStar t₀ pStar.val = pStar.val := by
    intro pStar hpStar; obtain ⟨p, hp_fr, hp_eq⟩ := hbij₀.surjOn hpStar
    rw [← hp_eq, hXStar_val t₀ ht₀ p hp_fr p hp_fr (hfam.2.2.1 p hp_fr),
      ← coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 p hp_fr)]
  have hXStar_bij : ∀ t ∈ I,
      BijOn (XStar t)
        ((fun x : SphereAmbient n ↦ (x.val : E)) '' frontier (sphereDual (K t₀)))
        ((fun x : SphereAmbient n ↦ (x.val : E)) '' frontier (sphereDual (K t))) := by
    intro t ht; obtain ⟨zt, hzt⟩ := hK_hemi t ht
    have hbij_t := bijOn_sphereGaussMap_of_dual (hK_strict t ht) (hK_conv t ht) hzt
      (hfwd_simple t ht) (hdual_bwd t ht)
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨pStar, hpStar, rfl⟩
      obtain ⟨p, hp_fr, rfl⟩ := hbij₀.surjOn hpStar
      obtain ⟨q, hq_fr, hq_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨p, hp_fr, rfl⟩
      rw [hXStar_val t ht p hp_fr q hq_fr hq_eq.symm,
        ← coe_sphereGaussMap_of_chart ((hK_strict t ht).1.2.2 q hq_fr)]
      exact ⟨sphereGaussMap (K t) q, hbij_t.mapsTo hq_fr, rfl⟩
    · rintro _ ⟨pStar₁, hpStar₁, rfl⟩ _ ⟨pStar₂, hpStar₂, rfl⟩ heq
      obtain ⟨p₁, hp₁, rfl⟩ := hbij₀.surjOn hpStar₁
      obtain ⟨p₂, hp₂, rfl⟩ := hbij₀.surjOn hpStar₂
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨p₁, hp₁, rfl⟩
      obtain ⟨q₂, hq₂, hq₂_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨p₂, hp₂, rfl⟩
      rw [hXStar_val t ht p₁ hp₁ q₁ hq₁ hq₁_eq.symm,
        hXStar_val t ht p₂ hp₂ q₂ hq₂ hq₂_eq.symm] at heq
      have hq12 := injOn_sphereUnitNormal_of_strictConvex (hK_strict t ht) (hK_conv t ht) hzt
        hq₁ hq₂ heq
      have hp12_val := (hfam.2.2.2.1 t ht).injOn ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
        (by rw [← hq₁_eq, ← hq₂_eq, hq12])
      have hp12 : p₁ = p₂ := SphereSpace.ext (Subtype.ext hp12_val)
      rw [hp12]
    · rintro _ ⟨qStar, hqStar, rfl⟩
      obtain ⟨q, hq_fr, hq_eq⟩ := hbij_t.surjOn hqStar
      obtain ⟨_, ⟨p, hp_fr, rfl⟩, hXp⟩ := (hfam.2.2.2.1 t ht).2.2 ⟨q, hq_fr, rfl⟩
      refine ⟨(sphereGaussMap (K t₀) p).val, ⟨sphereGaussMap (K t₀) p, hbij₀.mapsTo hp_fr, rfl⟩, ?_⟩
      rw [hXStar_val t ht p hp_fr q hq_fr hXp,
        ← coe_sphereGaussMap_of_chart ((hK_strict t ht).1.2.2 q hq_fr), hq_eq]
  have hXStar_inj : ∀ t ∈ I, ∀ pStar ∈ frontier (sphereDual (K t₀)), ∀ φStar νStar,
      IsSphereBoundaryChart (sphereDual (K t₀)) pStar φStar νStar →
        Injective (fderiv ℝ (XStar t ∘ φStar) 0) := by
    intro t ht pStar hpStar φStar νStar hcStar
    obtain ⟨p₀, hp₀_fr, hp₀_map⟩ := hbij₀.surjOn hpStar
    obtain ⟨q_t, hqt_fr, hqt_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨p₀, hp₀_fr, rfl⟩
    obtain ⟨φ₀, ν₀, hc₀⟩ := (hK_strict t₀ ht₀).1.2.2 p₀ hp₀_fr
    obtain ⟨φ_t, ν_t, hc_t⟩ := (hK_strict t ht).1.2.2 q_t hqt_fr
    obtain ⟨rS, δS, _, hrS, hδS, _, hφSd, hνSd, hIsoS, hpropS, hmemS, _, _, _, _⟩ :=
      exists_sphereChart_tubular_frontier hcStar
    obtain ⟨r₀, _, Ψ₀, hr₀, _, hφ₀0, hφ₀d, _, _, _, _, _, hΨ₀_cd, hΨ₀_p,
      hΨ₀_fr⟩ := exists_sphereChart_tubular_frontier hc₀
    obtain ⟨rt, δt, Ψ_t, hrt, hδt, _, hφtd, hνtd, hIsot, hpropt, hmemt, _, hΨt_cd, hΨt_q,
      hΨt_fr⟩ := exists_sphereChart_tubular_frontier hc_t
    have hndS_ev : ∀ᶠ y in 𝓝 (0 : V), 0 < ((fderiv ℝ φStar y : V →ₗ[ℝ] E).normDet) :=
      (continuous_linearMap_normDet.continuousAt.comp
        (((hφSd.contDiffAt (Metric.ball_mem_nhds 0 hrS)).fderiv_right
          (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
        (by dsimp only [Function.comp_apply]; rw [normDet_of_isometry_eq_one hIsoS]
            exact Ioi_mem_nhds zero_lt_one)
    have hndt_ev : ∀ᶠ y in 𝓝 (0 : V), 0 < ((fderiv ℝ φ_t y : V →ₗ[ℝ] E).normDet) :=
      (continuous_linearMap_normDet.continuousAt.comp
        (((hφtd.contDiffAt (Metric.ball_mem_nhds 0 hrt)).fderiv_right
          (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
        (by dsimp only [Function.comp_apply]; rw [normDet_of_isometry_eq_one hIsot]
            exact Ioi_mem_nhds zero_lt_one)
    have hνS0 : νStar 0 = (p₀.val : E) := by
      obtain ⟨p', hp'_fr, hp'_eq⟩ := hdual_bwd t₀ ht₀ pStar hpStar
      have h1 := sphereUnitNormal_dual_eq_of_mem (hK_strict t₀ ht₀) hp'_fr hpStar hp'_eq
      have hp'_eq_p₀ : p' = p₀ := injOn_sphereUnitNormal_of_strictConvex (hK_strict t₀ ht₀)
        (hK_conv t₀ ht₀) hz₀ hp'_fr hp₀_fr
        (by dsimp only; rw [← h1, ← hp₀_map,
          coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 p₀ hp₀_fr)])
      rw [← sphereUnitNormal_eq_of_isSphereBoundaryChart hcStar, ← hp'_eq, hp'_eq_p₀]
    let g₁ : V → V := fun y ↦ (Ψ₀ (νStar y)).1.1
    let g₂ : V → V := fun y ↦ (Ψ_t (X t (φ₀ (g₁ y)))).1.1
    have hg₁0 : g₁ 0 = 0 := by simp [g₁, hνS0, hΨ₀_p]
    have hg₂0 : g₂ 0 = 0 := by simp [g₂, hg₁0, hφ₀0, hqt_eq.symm, hΨt_q]
    have hg₁_diff : DifferentiableAt ℝ g₁ 0 :=
      (((show DifferentiableAt ℝ Ψ₀ (νStar 0) by
        rw [hνS0]; exact hΨ₀_cd.differentiableAt (by simp)).comp 0
        ((hνSd.contDiffAt (Metric.ball_mem_nhds 0 hrS)).differentiableAt (by simp))).fst).fst
    have hg₂_diff : DifferentiableAt ℝ g₂ 0 := by
      have hXφ₀_diff : DifferentiableAt ℝ (X t ∘ φ₀) 0 := by
        have hX_d : DifferentiableAt ℝ (X t) (φ₀ 0) := by
          rw [hφ₀0]
          exact (ContDiffAt.comp (g := Function.uncurry X) (f := fun m : E ↦ (t, m)) (p₀.val : E)
            (hfam.2.2.2.2.1 t ht p₀ hp₀_fr)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        exact hX_d.comp 0
          ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt (by simp))
      have hXφ₀g₁_diff : DifferentiableAt ℝ (fun y ↦ X t (φ₀ (g₁ y))) 0 := by
        change DifferentiableAt ℝ ((X t ∘ φ₀) ∘ g₁) 0
        exact (hg₁0 ▸ hXφ₀_diff).comp 0 hg₁_diff
      exact (((show DifferentiableAt ℝ Ψ_t (X t (φ₀ (g₁ 0))) by
        rw [hg₁0, hφ₀0, ← hqt_eq]; exact hΨt_cd.differentiableAt (by simp)).comp 0
        hXφ₀g₁_diff).fst).fst
    -- Show νStar = φ₀ ∘ g₁, X t ∘ φ₀ ∘ g₁ = φ_t ∘ g₂, and XStar t ∘ φStar = ν_t ∘ g₂ near 0
    have hνS_mem_fr : ∀ᶠ y in 𝓝 (0 : V), ∃ py ∈ frontier (K t₀),
        (py.val : E) = νStar y ∧ (sphereGaussMap (K t₀) py).val.val = φStar y := by
      filter_upwards [Metric.ball_mem_nhds (0 : V) hrS, hndS_ev] with y hy hnd
      let qy : SphereAmbient n := ⟨⟨φStar y, mem_sphere_zero_iff_norm.mpr (hpropS y hy).1⟩⟩
      have hqy_fr : qy ∈ frontier (sphereDual (K t₀)) :=
        sphereChart_frontier_of_mem hδS hpropS hmemS hy qy rfl
      obtain ⟨_, _, hnormS, _⟩ := isSphereBoundaryChart_shift (q := qy) hδS hφSd hνSd hpropS hmemS
        hy rfl (injective_of_normDet_pos hnd)
      obtain ⟨py, hpy_fr, hpy_eq⟩ := hdual_bwd t₀ ht₀ qy hqy_fr
      have hpy_dual := sphereUnitNormal_dual_eq_of_mem (hK_strict t₀ ht₀) hpy_fr hqy_fr hpy_eq
      refine ⟨py, hpy_fr, hpy_eq.trans hnormS, ?_⟩
      rw [coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 py hpy_fr), ← hpy_dual]
    have hνS_eq_φ₀g₁ : νStar =ᶠ[𝓝 (0 : V)] fun y ↦ φ₀ (g₁ y) := by
      obtain ⟨O₀, hO₀_sub, hO₀_open, hp₀O⟩ := _root_.eventually_nhds_iff.mp hΨ₀_fr
      have hind : Topology.IsInducing (fun x : SphereAmbient n ↦ (x.val : E)) :=
        isInducing_sphereSpace_val
      obtain ⟨O_E, hO_E_open, hO_E_eq⟩ := hind.isOpen_iff.mp hO₀_open
      have hν0_O : νStar 0 ∈ O_E := by
        rw [hνS0]
        exact (hO_E_eq.symm ▸ hp₀O : p₀ ∈ (fun x : SphereAmbient n ↦ (x.val : E)) ⁻¹' O_E)
      filter_upwards [hνS_mem_fr,
        (hνSd.contDiffAt (Metric.ball_mem_nhds 0 hrS)).continuousAt.eventually
          (hO_E_open.mem_nhds hν0_O)] with y ⟨py, hpy_fr, hpy_eq, _⟩ hyOE
      have hpyO : py ∈ O₀ := hO_E_eq ▸ (show (py.val : E) ∈ O_E by rw [hpy_eq]; exact hyOE)
      have h := (hO₀_sub py hpyO hpy_fr).2.2
      simpa [g₁, hpy_eq] using h
    have hXStar_eq_νtg₂ : (XStar t ∘ φStar) =ᶠ[𝓝 (0 : V)] fun y ↦ ν_t (g₂ y) := by
      obtain ⟨Ot, hOt_sub, hOt_open, hqtO⟩ := _root_.eventually_nhds_iff.mp hΨt_fr
      have hind : Topology.IsInducing (fun x : SphereAmbient n ↦ (x.val : E)) :=
        isInducing_sphereSpace_val
      obtain ⟨Ot_E, hOt_E_open, hOt_E_eq⟩ := hind.isOpen_iff.mp hOt_open
      have hX0_O : X t (φ₀ (g₁ 0)) ∈ Ot_E := by
        rw [hg₁0, hφ₀0, ← hqt_eq]
        exact (hOt_E_eq.symm ▸ hqtO : q_t ∈ (fun x : SphereAmbient n ↦ (x.val : E)) ⁻¹' Ot_E)
      have hX_cont : ContinuousAt (fun y ↦ X t (φ₀ (g₁ y))) 0 := by
        have hX_c : ContinuousAt (X t) (φ₀ 0) := by
          rw [hφ₀0]
          exact ((hfam.2.2.2.2.1 t ht p₀ hp₀_fr).continuousAt.comp
            (continuousAt_const.prodMk continuousAt_id))
        exact (hg₁0 ▸ (hX_c.comp (hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).continuousAt)).comp
          hg₁_diff.continuousAt
      filter_upwards [hνS_mem_fr, hνS_eq_φ₀g₁, hX_cont.eventually (hOt_E_open.mem_nhds hX0_O),
        hg₂_diff.continuousAt.eventually (by rw [hg₂0]; exact Metric.ball_mem_nhds (0 : V) hrt),
        hg₂_diff.continuousAt.eventually (by rw [hg₂0]; exact hndt_ev)] with
        y ⟨py, hpy_fr, hpy_eq, hgs_y⟩ hνg₁ hyOE hg₂_b hg₂_nd
      obtain ⟨qy, hqy_fr, hqy_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨py, hpy_fr, rfl⟩
      have hXy_eq : X t (φ₀ (g₁ y)) = (qy.val : E) := by
        rw [← hνg₁, ← hpy_eq, ← hqy_eq]
      have hqyO : qy ∈ Ot := hOt_E_eq ▸ (show (qy.val : E) ∈ Ot_E by rw [← hXy_eq]; exact hyOE)
      have hqy_φt : (qy.val : E) = φ_t (g₂ y) := by
        have h := (hOt_sub qy hqyO hqy_fr).2.2
        simpa [g₂, hXy_eq] using h
      obtain ⟨_, _, hnorm_t, _⟩ := isSphereBoundaryChart_shift hδt hφtd hνtd hpropt hmemt hg₂_b
        hqy_φt (injective_of_normDet_pos hg₂_nd)
      change XStar t (φStar y) = ν_t (g₂ y)
      rw [← hgs_y, hXStar_val t ht py hpy_fr qy hqy_fr hqy_eq.symm, hnorm_t]
    have hX_eq_φtg₂ : (fun y ↦ X t (φ₀ (g₁ y))) =ᶠ[𝓝 (0 : V)] fun y ↦ φ_t (g₂ y) := by
      obtain ⟨Ot, hOt_sub, hOt_open, hqtO⟩ := _root_.eventually_nhds_iff.mp hΨt_fr
      have hind : Topology.IsInducing (fun x : SphereAmbient n ↦ (x.val : E)) :=
        isInducing_sphereSpace_val
      obtain ⟨Ot_E, hOt_E_open, hOt_E_eq⟩ := hind.isOpen_iff.mp hOt_open
      have hX0_O : X t (φ₀ (g₁ 0)) ∈ Ot_E := by
        rw [hg₁0, hφ₀0, ← hqt_eq]
        exact (hOt_E_eq.symm ▸ hqtO : q_t ∈ (fun x : SphereAmbient n ↦ (x.val : E)) ⁻¹' Ot_E)
      have hX_cont : ContinuousAt (fun y ↦ X t (φ₀ (g₁ y))) 0 := by
        have hX_c : ContinuousAt (X t) (φ₀ 0) := by
          rw [hφ₀0]
          exact ((hfam.2.2.2.2.1 t ht p₀ hp₀_fr).continuousAt.comp
            (continuousAt_const.prodMk continuousAt_id))
        exact (hg₁0 ▸ (hX_c.comp (hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).continuousAt)).comp
          hg₁_diff.continuousAt
      filter_upwards [hνS_mem_fr, hνS_eq_φ₀g₁, hX_cont.eventually (hOt_E_open.mem_nhds hX0_O)] with
        y ⟨py, hpy_fr, hpy_eq, _⟩ hνg₁ hyOE
      obtain ⟨qy, hqy_fr, hqy_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨py, hpy_fr, rfl⟩
      have hXy_eq : X t (φ₀ (g₁ y)) = (qy.val : E) := by rw [← hνg₁, ← hpy_eq, ← hqy_eq]
      have hqyO : qy ∈ Ot := hOt_E_eq ▸ (show (qy.val : E) ∈ Ot_E by rw [← hXy_eq]; exact hyOE)
      have h := (hOt_sub qy hqyO hqy_fr).2.2
      simpa [g₂, hXy_eq] using h
    have hinj_g₁ : Injective (fderiv ℝ g₁ 0) := by
      have hfd : fderiv ℝ νStar 0 = (fderiv ℝ φ₀ 0).comp (fderiv ℝ g₁ 0) := by
        rw [hνS_eq_φ₀g₁.fderiv_eq]
        have hφ₀_d : DifferentiableAt ℝ φ₀ (g₁ 0) := by
          rw [hg₁0]; exact (hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt (by simp)
        have h := (hφ₀_d.hasFDerivAt.comp 0 hg₁_diff.hasFDerivAt).fderiv
        rw [hg₁0] at h; exact h
      have hνS_inj :=
        ((fderiv_sphereNormal_of_chart hcStar).2 ((hdual_strict t₀ ht₀).2 pStar hpStar)).1
      rw [hfd] at hνS_inj; exact Function.Injective.of_comp hνS_inj
    have hinj_g₂ : Injective (fderiv ℝ g₂ 0) := by
      have hXφ₀_diff : DifferentiableAt ℝ (X t ∘ φ₀) 0 := by
        have hX_d : DifferentiableAt ℝ (X t) (φ₀ 0) := by
          rw [hφ₀0]
          exact (ContDiffAt.comp (g := Function.uncurry X) (f := fun m : E ↦ (t, m)) (p₀.val : E)
            (hfam.2.2.2.2.1 t ht p₀ hp₀_fr)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        exact hX_d.comp 0
          ((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt (by simp))
      have hfd1 : fderiv ℝ (fun y ↦ X t (φ₀ (g₁ y))) 0 =
          (fderiv ℝ (X t ∘ φ₀) 0).comp (fderiv ℝ g₁ 0) := by
        have hXφ₀_d : DifferentiableAt ℝ (X t ∘ φ₀) (g₁ 0) := by rw [hg₁0]; exact hXφ₀_diff
        have h := (hXφ₀_d.hasFDerivAt.comp 0 hg₁_diff.hasFDerivAt).fderiv
        rw [hg₁0] at h; exact h
      have hfd2 : fderiv ℝ (fun y ↦ X t (φ₀ (g₁ y))) 0 =
          (fderiv ℝ φ_t 0).comp (fderiv ℝ g₂ 0) := by
        rw [hX_eq_φtg₂.fderiv_eq]
        have hφt_d : DifferentiableAt ℝ φ_t (g₂ 0) := by
          rw [hg₂0]; exact (hφtd.contDiffAt (Metric.ball_mem_nhds 0 hrt)).differentiableAt (by simp)
        have h := (hφt_d.hasFDerivAt.comp 0 hg₂_diff.hasFDerivAt).fderiv
        rw [hg₂0] at h; exact h
      have hcomp_inj : Injective ((fderiv ℝ φ_t 0).comp (fderiv ℝ g₂ 0)) := by
        rw [← hfd2, hfd1]
        exact (hfam.2.2.2.2.2 t ht p₀ hp₀_fr φ₀ ν₀ hc₀).comp hinj_g₁
      exact Function.Injective.of_comp hcomp_inj
    have hνt_d : DifferentiableAt ℝ ν_t (g₂ 0) := by
      rw [hg₂0]; exact (hνtd.contDiffAt (Metric.ball_mem_nhds 0 hrt)).differentiableAt (by simp)
    have hfd_XS : fderiv ℝ (XStar t ∘ φStar) 0 = (fderiv ℝ ν_t 0).comp (fderiv ℝ g₂ 0) := by
      rw [hXStar_eq_νtg₂.fderiv_eq]
      have h := (hνt_d.hasFDerivAt.comp 0 hg₂_diff.hasFDerivAt).fderiv
      rw [hg₂0] at h; exact h
    rw [hfd_XS]
    exact ((fderiv_sphereNormal_of_chart hc_t).2 ((hK_strict t ht).2 q_t hqt_fr)).1.comp hinj_g₂
  have hfamStar : IsSmoothSphereFamily I t₀ (fun t ↦ sphereDual (K t)) XStar :=
    ⟨ht₀, fun t ht ↦ (hdual_strict t ht).1, hXStar_t₀, hXStar_bij, hXStar_cd, hXStar_inj⟩
  have hcontStar := sphereDual_nhdsWithin_mem_and_notMem hfam hcont hz₀ hK_hemi
  refine ⟨XStar, hfamStar, hcontStar, fun k hk ↦ ?_⟩
  rw [setIntegral_frontier_sphereDual_eq (hK_strict t₀ ht₀) (hK_conv t₀ ht₀) hz₀
    (hfwd_simple t₀ ht₀) (hdual_bwd t₀ ht₀), ← integral_neg]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun p hp ↦ ?_
  obtain ⟨pStar, hpStar_fr, hpStar_eq, σ, hσ⟩ := hdual_fwd t₀ ht₀ p hp
  have hgs_eq : sphereGaussMap (K t₀) p = pStar :=
    SphereSpace.ext (Subtype.ext
      ((coe_sphereGaussMap_of_chart ((hK_strict t₀ ht₀).1.2.2 p hp)).trans hpStar_eq.symm))
  have hκ_pos : ∀ i : Fin n, 0 < spherePrincipalCurvatures (K t₀) p i := (hK_strict t₀ ht₀).2 p hp
  have hκ_ne : ∀ i : Fin n, spherePrincipalCurvatures (K t₀) p i ≠ 0 := fun i ↦ (hκ_pos i).ne'
  have hsymm : normElemSymm (n - k) (spherePrincipalCurvatures (sphereDual (K t₀)) pStar) =
      normElemSymm k (spherePrincipalCurvatures (K t₀) p) /
        ∏ i : Fin n, spherePrincipalCurvatures (K t₀) p i := by
    rw [show spherePrincipalCurvatures (sphereDual (K t₀)) pStar =
        fun i ↦ (spherePrincipalCurvatures (K t₀) p (σ i))⁻¹ from funext hσ,
      normElemSymm_comp_perm (n - k) (fun i ↦ (spherePrincipalCurvatures (K t₀) p i)⁻¹) σ,
      normElemSymm_sub_inv hk hκ_ne, normElemSymm_self]
  have hspeed : ⟪derivWithin (fun t ↦ XStar t pStar.val) I t₀,
      sphereUnitNormal (sphereDual (K t₀)) pStar⟫ =
      -⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫ := by
    by_cases huniq : UniqueDiffWithinAt ℝ I t₀
    · have hX_cd1 : ContDiffAt ℝ ⊤ (fun t ↦ X t p.val) t₀ :=
        ContDiffAt.comp (g := Function.uncurry X) (f := fun t : ℝ ↦ (t, (p.val : E))) t₀
          (hfam.2.2.2.2.1 t₀ ht₀ p hp) (contDiffAt_id.prodMk contDiffAt_const)
      have hX_d : HasDerivWithinAt (fun t ↦ X t p.val)
          (derivWithin (fun t ↦ X t p.val) I t₀) I t₀ :=
        (hX_cd1.differentiableAt (by simp)).differentiableWithinAt.hasDerivWithinAt
      have hXS_cd1 : ContDiffAt ℝ ⊤ (fun t ↦ XStar t pStar.val) t₀ :=
        ContDiffAt.comp (g := Function.uncurry XStar) (f := fun t : ℝ ↦ (t, (pStar.val : E))) t₀
          (hXStar_cd t₀ ht₀ pStar hpStar_fr) (contDiffAt_id.prodMk contDiffAt_const)
      have hXS_d : HasDerivWithinAt (fun t ↦ XStar t pStar.val)
          (derivWithin (fun t ↦ XStar t pStar.val) I t₀) I t₀ :=
        (hXS_cd1.differentiableAt (by simp)).differentiableWithinAt.hasDerivWithinAt
      have hpair_zero : ∀ t ∈ I, ⟪XStar t pStar.val, X t p.val⟫ = 0 := fun t ht ↦ by
        obtain ⟨q, hq_fr, hq_eq⟩ := (hfam.2.2.2.1 t ht).mapsTo ⟨p, hp, rfl⟩
        rw [← hgs_eq, hXStar_val t ht p hp q hq_fr hq_eq.symm, ← hq_eq]
        obtain ⟨φ_q, ν_q, hcq⟩ := (hK_strict t ht).1.2.2 q hq_fr
        rw [sphereUnitNormal_eq_of_isSphereBoundaryChart hcq, real_inner_comm]
        rcases hcq with ⟨rq, hrq, _, _, _, _, _, hφq0, _, _, hpropq, _, _, _⟩
        change ⟪(q.val : E), ν_q 0⟫ = 0
        rw [← hφq0]; exact (hpropq 0 (Metric.mem_ball_self hrq)).2.2.1
      have hzero_d : HasDerivWithinAt (fun t ↦ ⟪XStar t pStar.val, X t p.val⟫) 0 I t₀ :=
        (hasDerivWithinAt_const t₀ I (0 : ℝ)).congr hpair_zero (hpair_zero t₀ ht₀)
      have hprod_d := hXS_d.inner ℝ hX_d
      have hsum0 : ⟪XStar t₀ pStar.val, derivWithin (fun t ↦ X t p.val) I t₀⟫ +
          ⟪derivWithin (fun t ↦ XStar t pStar.val) I t₀, X t₀ p.val⟫ = 0 :=
        (hprod_d.derivWithin huniq).symm.trans (hzero_d.derivWithin huniq)
      have hpStar_dual_norm : sphereUnitNormal (sphereDual (K t₀)) pStar = (p.val : E) := by
        obtain ⟨p', hp'_fr, hp'_eq⟩ := hdual_bwd t₀ ht₀ pStar hpStar_fr
        have h1 := sphereUnitNormal_dual_eq_of_mem (hK_strict t₀ ht₀) hp'_fr hpStar_fr hp'_eq
        have hp'_eq_p : p' = p := injOn_sphereUnitNormal_of_strictConvex (hK_strict t₀ ht₀)
          (hK_conv t₀ ht₀) hz₀ hp'_fr hp (h1.symm.trans hpStar_eq)
        rw [← hp'_eq, hp'_eq_p]
      rw [hXStar_t₀ pStar hpStar_fr, hfam.2.2.1 p hp] at hsum0
      rw [hpStar_dual_norm, ← hpStar_eq, real_inner_comm (pStar.val : E)]
      linarith
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt huniq,
        derivWithin_zero_of_not_uniqueDiffWithinAt huniq,
        inner_zero_left, inner_zero_left, neg_zero]
  have hprod_ne : (∏ i : Fin n, spherePrincipalCurvatures (K t₀) p i) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ hκ_pos i).ne'
  rw [hgs_eq, hsymm, hspeed]
  field_simp [hprod_ne]

end PaperLib.SpaceForm
