module

public import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Boundary Taylor Expansions, Normal IVT, and Rank-2 Barriers

Under standard Lean axioms, geometric and analytic tools for boundary barrier arguments on bounded
uniformly convex
`C³` domains `Ω ⊆ ℝⁿ`:

* Rank-2 Loewner upper determinant bound (`mongeAmpereDet_le_of_hess_upper_rank2`) and
  unified rank-2 upper barrier comparison (`upper_barrier_rank2_le`).
* Third-order Taylor bounds up to `closure Ω` (`taylor3_from_interior`,
  `exists_taylor3_at_closure`).
* 1D IVT boundary-hitting along a near-normal direction (`exists_frontier_along_normal`).
* Uniform `C³` neighborhood bounds for the defining function (`exists_defining_nbhd_bounds`) and
  chord-minimizer geometry (`chord_minimizer_geometry`).
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  dotProduct_mongeAmpereHessian_mulVec mongeAmpereDet mongeAmpereDet_apply mongeAmpereHessian
  mongeAmpereHessian_isSymm)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

section Rank2Determinant

/-- Rank-2 Loewner upper determinant bound: if a `C²` function `w` on an open set `Ω ⊆ ℝⁿ`
(`n ≥ 2`) has positive semidefinite Hessian at `x ∈ Ω` bounded above in quadratic form by
`α ‖v‖² + β (‖v‖² - ⟪ν, v⟫² - ⟪e, v⟫²) + γ ⟪ν, v⟫²` for orthonormal `ν, e`,
then `mongeAmpereDet w x ≤ (α + γ) * α * (α + β) ^ (n - 2)`. -/
theorem mongeAmpereDet_le_of_hess_upper_rank2 {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cd : ContDiffOn ℝ 2 w Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {ν e : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (he : ‖e‖ = 1) (hνe : ⟪ν, e⟫_ℝ = 0)
    {α β γ : ℝ}
    (hlow : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ)
    (hup : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ ≤
        α * ‖v‖ ^ 2 + β * (‖v‖ ^ 2 - ⟪ν, v⟫_ℝ ^ 2 - ⟪e, v⟫_ℝ ^ 2) + γ * ⟪ν, v⟫_ℝ ^ 2) :
    mongeAmpereDet w x ≤ (α + γ) * α * (α + β) ^ (n - 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let vec : Fin n → E := fun i ↦ if i = i0 then ν else e
  let s : Set (Fin n) := {i0, i1}
  have horth_s : Orthonormal ℝ (s.domRestrict vec) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, vec]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [hν]
    · simp only [↓reduceIte, hi01.symm]
      split_ifs with h
      · exact absurd (congrArg Subtype.val h) hi01
      · exact hνe
    · simp only [hi01.symm, ↓reduceIte]
      split_ifs with h
      · exact absurd (congrArg Subtype.val h) hi01.symm
      · rw [real_inner_comm]; exact hνe
    · simp [hi01.symm, he]
  obtain ⟨b, hb⟩ := horth_s.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b i0 = ν := by simpa [vec, s] using hb i0 (by simp [s])
  have hb1 : b i1 = e := by simpa [vec, s, hi01.symm] using hb i1 (by simp [s])
  -- Define the symmetric upper-bound linear operator `B`.
  let B : E →ₗ[ℝ] E :=
    { toFun := fun v ↦
        (α + β) • v + (γ - β) • (⟪ν, v⟫_ℝ • ν) + (-β) • (⟪e, v⟫_ℝ • e)
      map_add' := fun u v ↦ by
        simp only [inner_add_right, add_smul, smul_add]; abel
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, real_inner_smul_right, smul_add, smul_smul]
        congr 1 <;> [congr 1; skip] <;> [ring_nf; (congr 1; ring); (congr 1; ring)] }
  have hB_quad : ∀ v : E,
      ⟪B v, v⟫_ℝ =
        α * ‖v‖ ^ 2 + β * (‖v‖ ^ 2 - ⟪ν, v⟫_ℝ ^ 2 - ⟪e, v⟫_ℝ ^ 2) + γ * ⟪ν, v⟫_ℝ ^ 2 := by
    intro v
    change ⟪(α + β) • v + (γ - β) • (⟪ν, v⟫_ℝ • ν) + (-β) • (⟪e, v⟫_ℝ • e), v⟫_ℝ = _
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hB_symm : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := fun u v ↦ by
    change ⟪(α + β) • u + (γ - β) • (⟪ν, u⟫_ℝ • ν) + (-β) • (⟪e, u⟫_ℝ • e), v⟫_ℝ =
      ⟪u, (α + β) • v + (γ - β) • (⟪ν, v⟫_ℝ • ν) + (-β) • (⟪e, v⟫_ℝ • e)⟫_ℝ
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u ν, real_inner_comm u e]
    ring
  -- Matrix representations in the standard Euclidean basis `eStd`.
  let eStd := EuclideanSpace.basisFun (Fin n) ℝ
  let M_w : Matrix (Fin n) (Fin n) ℝ := mongeAmpereHessian w x
  let M_B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix eStd.toBasis eStd.toBasis B
  have hMw_symm : M_w.IsSymm := mongeAmpereHessian_isSymm (hw_cd.contDiffAt (hΩ.mem_nhds hx))
  have hMB_symm : M_B.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, M_B, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_repr]
    have h1 : (B (eStd j)).ofLp i = ⟪eStd i, B (eStd j)⟫_ℝ := by
      rw [← EuclideanSpace.basisFun_repr, eStd.repr_apply_apply]
    have h2 : (B (eStd i)).ofLp j = ⟪eStd j, B (eStd i)⟫_ℝ := by
      rw [← EuclideanSpace.basisFun_repr, eStd.repr_apply_apply]
    rw [h1, h2, ← hB_symm, real_inner_comm]
  have hMB_quad : ∀ v : Fin n → ℝ,
      dotProduct v (M_B.mulVec v) = ⟪B (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ := fun v ↦ by
    set xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hrepr : ∀ y : EuclideanSpace ℝ (Fin n), (eStd.toBasis.repr y : Fin n → ℝ) = y.ofLp :=
      fun y ↦ by
        ext i
        simp [eStd, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    have hv_eq : M_B.mulVec v = (B xE).ofLp := by
      have h := LinearMap.toMatrix_mulVec_repr eStd.toBasis eStd.toBasis B xE
      simpa [M_B, hrepr, xE] using h
    rw [hv_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, xE]
  have hMw_herm : M_w.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hMw_symm.eq
  have hMB_herm : M_B.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hMB_symm.eq
  have hMw_dot : ∀ v : Fin n → ℝ,
      dotProduct v (M_w.mulVec v) = ⟪fderiv ℝ (∇ w) x (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ :=
    fun v ↦ by
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
      exact dotProduct_mongeAmpereHessian_mulVec w x (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  have hMw_psd : M_w.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMw_herm, fun v ↦ ?_⟩
    rw [star_trivial, hMw_dot]
    exact hlow (WithLp.toLp 2 v)
  have hdiff_psd : (M_B - M_w).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMB_herm.sub hMw_herm, fun v ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hMB_quad, hMw_dot, hB_quad]
    linarith [hup (WithLp.toLp 2 v)]
  have hdet_le : M_w.det ≤ M_B.det := by
    have hsum : M_w + (M_B - M_w) = M_B := add_sub_cancel M_w M_B
    rw [← hsum]
    exact hMw_psd.det_le_det_add hdiff_psd
  -- Compute `M_B.det = LinearMap.det B` using the orthonormal basis `b`.
  let dvec : Fin n → ℝ := fun i ↦ if i = i0 then α + γ else if i = i1 then α else α + β
  have hb_inner : ∀ i j : Fin n, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hB_diag : ∀ i : Fin n, B (b i) = dvec i • b i := fun i ↦ by
    change (α + β) • b i + (γ - β) • (⟪ν, b i⟫_ℝ • ν) + (-β) • (⟪e, b i⟫_ℝ • e) = dvec i • b i
    rw [← hb0, ← hb1, hb_inner, hb_inner]
    by_cases h0 : i = i0
    · subst h0
      simp only [↓reduceIte, hi01.symm, one_smul, zero_smul, smul_zero, add_zero, dvec]
      rw [← add_smul]; congr 1; ring
    · by_cases h1 : i = i1
      · subst h1
        simp only [h0, hi01, ↓reduceIte, one_smul, zero_smul, smul_zero, add_zero, dvec]
        rw [← add_smul]; congr 1; ring
      · simp only [h0, h1, Ne.symm h0, Ne.symm h1, ↓reduceIte, zero_smul, smul_zero, add_zero, dvec]
  have htoMat_b : LinearMap.toMatrix b.toBasis b.toBasis B = Matrix.diagonal dvec := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hB_diag,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply,
      inner_smul_right, hb_inner, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; ring
    · ring
  have hMB_det : M_B.det = (α + γ) * α * (α + β) ^ (n - 2) := by
    have h1 : M_B.det = LinearMap.det B := LinearMap.det_toMatrix eStd.toBasis B
    have h2 : LinearMap.det B = (LinearMap.toMatrix b.toBasis b.toBasis B).det :=
      (LinearMap.det_toMatrix b.toBasis B).symm
    rw [h1, h2, htoMat_b, Matrix.det_diagonal]
    have hsplit : ∏ i : Fin n, dvec i =
        dvec i0 * (dvec i1 * ∏ i ∈ (Finset.univ.erase i0).erase i1, dvec i) := by
      rw [← Finset.mul_prod_erase Finset.univ dvec (Finset.mem_univ i0)]
      congr 1
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) dvec
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    rw [hsplit]
    have hprod_rest : ∏ i ∈ (Finset.univ.erase i0).erase i1, dvec i = (α + β) ^ (n - 2) := by
      have hconst : ∀ i ∈ (Finset.univ.erase i0).erase i1, dvec i = α + β := by
        intro i hi
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [dvec, hne0, hne1]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      omega
    simp only [dvec, ↓reduceIte, hi01.symm, hprod_rest]
    ring
  rw [← det_mongeAmpereHessian]
  exact hdet_le.trans_eq hMB_det

end Rank2Determinant

section TaylorHelpers

/-- 1D third-order Taylor remainder bound on `[0, 1)`: if `g` is `C³` on `[0, 1)` with
`‖g'''(t)‖ ≤ K` on `[0, 1)`, then
`|g t - (g 0 + g' 0 * t + (1 / 2) * g'' 0 * t ^ 2)| ≤ (K / 6) * t ^ 3` for all `t ∈ [0, 1)`. -/
private lemma oneDim_taylor3_bound {g g1 g2 g3 : ℝ → ℝ} {K : ℝ}
    (hg1 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt g (g1 t) t)
    (hg2 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt g1 (g2 t) t)
    (hg3 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt g2 (g3 t) t)
    (h3 : ∀ t ∈ Ico (0 : ℝ) 1, |g3 t| ≤ K) :
    ∀ t ∈ Ico (0 : ℝ) 1,
      |g t - (g 0 + g1 0 * t + (1 / 2) * g2 0 * t ^ 2)| ≤ (K / 6) * t ^ 3 := by
  have hone_side : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      ∀ t ∈ Ico (0 : ℝ) 1,
        s * (g t - (g 0 + g1 0 * t + (1 / 2) * g2 0 * t ^ 2)) ≤ (K / 6) * t ^ 3 := by
    intro s hs t ht
    let h0 : ℝ → ℝ := fun u ↦
      (K / 6) * u ^ 3 - s * (g u - (g 0 + g1 0 * u + (1 / 2) * g2 0 * u ^ 2))
    let h1 : ℝ → ℝ := fun u ↦ (K / 2) * u ^ 2 - s * (g1 u - (g1 0 + g2 0 * u))
    let h2 : ℝ → ℝ := fun u ↦ K * u - s * (g2 u - g2 0)
    have hh2_deriv : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt h2 (K - s * g3 u) u := fun u hu ↦ by
      have d1 : HasDerivAt (fun r : ℝ ↦ K * r) K u := by simpa using (hasDerivAt_id u).const_mul K
      have d2 : HasDerivAt (fun r : ℝ ↦ s * (g2 r - g2 0)) (s * g3 u) u :=
        ((hg3 u hu).sub_const (g2 0)).const_mul s
      exact d1.sub d2
    have hh2_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ h2 u := by
      intro u hu
      have hmono : MonotoneOn h2 (Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun r hr ↦ (hh2_deriv r ⟨hr.1, hr.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt)
          (fun r hr ↦ (hh2_deriv r ⟨(interior_subset hr).1,
            (interior_subset hr).2.trans_lt hu.2⟩).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            have hr' : r ∈ Ico (0 : ℝ) 1 :=
              ⟨(interior_subset hr).1, (interior_subset hr).2.trans_lt hu.2⟩
            rw [(hh2_deriv r hr').deriv]
            have hle := h3 r hr'
            rcases hs with rfl | rfl <;> linarith [abs_le.mp hle])
      have h0le := hmono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
      simpa [h2] using h0le
    have hh1_deriv : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt h1 (h2 u) u := fun u hu ↦ by
      have dsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * u) u := by
        have h := (hasDerivAt_id' u).mul (hasDerivAt_id' u)
        convert h using 1
        · funext r; dsimp; ring
        · ring
      have d1 : HasDerivAt (fun r : ℝ ↦ (K / 2) * r ^ 2) (K * u) u := by
        convert dsq.const_mul (K / 2) using 1; ring
      have d2 : HasDerivAt (fun r : ℝ ↦ s * (g1 r - (g1 0 + g2 0 * r)))
          (s * (g2 u - g2 0)) u := by
        have da : HasDerivAt (fun r : ℝ ↦ g1 0 + g2 0 * r) (g2 0) u := by
          convert ((hasDerivAt_id' u).const_mul (g2 0)).const_add (g1 0) using 1; ring
        exact ((hg2 u hu).sub da).const_mul s
      exact d1.sub d2
    have hh1_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ h1 u := by
      intro u hu
      have hmono : MonotoneOn h1 (Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun r hr ↦ (hh1_deriv r ⟨hr.1, hr.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt)
          (fun r hr ↦ (hh1_deriv r ⟨(interior_subset hr).1,
            (interior_subset hr).2.trans_lt hu.2⟩).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            have hr' : r ∈ Ico (0 : ℝ) 1 :=
              ⟨(interior_subset hr).1, (interior_subset hr).2.trans_lt hu.2⟩
            rw [(hh1_deriv r hr').deriv]
            exact hh2_nonneg r hr')
      have h0le := hmono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
      simpa [h1] using h0le
    have hh0_deriv : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt h0 (h1 u) u := fun u hu ↦ by
      have dsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * u) u := by
        have h := (hasDerivAt_id' u).mul (hasDerivAt_id' u)
        convert h using 1
        · funext r; dsimp; ring
        · ring
      have dcube : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * u ^ 2) u := by
        have h := dsq.mul (hasDerivAt_id' u)
        convert h using 1
        · funext r; dsimp; ring
        · ring
      have d1 : HasDerivAt (fun r : ℝ ↦ (K / 6) * r ^ 3) ((K / 2) * u ^ 2) u := by
        convert dcube.const_mul (K / 6) using 1; ring
      have d2 : HasDerivAt (fun r : ℝ ↦ s * (g r - (g 0 + g1 0 * r + (1 / 2) * g2 0 * r ^ 2)))
          (s * (g1 u - (g1 0 + g2 0 * u))) u := by
        have dp : HasDerivAt (fun r : ℝ ↦ g 0 + g1 0 * r + (1 / 2) * g2 0 * r ^ 2)
            (g1 0 + g2 0 * u) u := by
          have dlin : HasDerivAt (fun r : ℝ ↦ g 0 + g1 0 * r) (g1 0) u := by
            convert ((hasDerivAt_id' u).const_mul (g1 0)).const_add (g 0) using 1; ring
          have dq : HasDerivAt (fun r : ℝ ↦ (1 / 2) * g2 0 * r ^ 2) (g2 0 * u) u := by
            convert dsq.const_mul ((1 / 2) * g2 0) using 1; ring
          exact dlin.add dq
        exact ((hg1 u hu).sub dp).const_mul s
      exact d1.sub d2
    have hmono : MonotoneOn h0 (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun r hr ↦ (hh0_deriv r ⟨hr.1, hr.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hh0_deriv r ⟨(interior_subset hr).1,
          (interior_subset hr).2.trans_lt ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          have hr' : r ∈ Ico (0 : ℝ) 1 :=
            ⟨(interior_subset hr).1, (interior_subset hr).2.trans_lt ht.2⟩
          rw [(hh0_deriv r hr').deriv]
          exact hh1_nonneg r hr')
    have h0le := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [h0, zero_pow three_ne_zero, mul_zero, zero_pow two_ne_zero, add_zero, sub_self]
      at h0le
    linarith
  intro t ht
  rw [abs_le]
  constructor
  · have := hone_side (-1) (Or.inr rfl) t ht; linarith
  · have := hone_side 1 (Or.inl rfl) t ht; linarith

/-- Third-order Taylor bound from an interior point `x₀ ∈ Ω` to any `x ∈ closure Ω` for a
`C³(Ω) ∩ C(closure Ω)` function with `‖D³ f‖ ≤ M` on an open convex set `Ω`. -/
theorem taylor3_from_interior {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_c : ContinuousOn f (closure Ω))
    (hf_cd : ContDiffOn ℝ 3 f Ω) {M : ℝ}
    (hD3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hx : x ∈ closure Ω) :
    |f x - (f x₀ + fderiv ℝ f x₀ (x - x₀) +
        (1 / 2) * fderiv ℝ (fderiv ℝ f) x₀ (x - x₀) (x - x₀))| ≤
      (M / 6) * ‖x - x₀‖ ^ 3 := by
  let d : EuclideanSpace ℝ (Fin n) := x - x₀
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • d
  have hγ_mem : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have hcomb : γ t = (1 - t) • x₀ + t • x := by
      simp only [γ, d, smul_sub, sub_smul, one_smul]; abel
    rw [hcomb]
    -- `x₀ ∈ Ω` open, `x ∈ closure Ω`, so `(1-t) x₀ + t x ∈ Ω`.
    have hball : ∃ r > 0, ball x₀ r ⊆ Ω := Metric.isOpen_iff.mp hΩo x₀ hx₀
    obtain ⟨r, hr, hbr⟩ := hball
    by_cases ht0 : t = 0
    · simpa [ht0] using hx₀
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hrad : 0 < (1 - t) / t * r := by positivity
    obtain ⟨y, hyΩ, hyb⟩ := Metric.mem_closure_iff.mp hx ((1 - t) / t * r) hrad
    set z : EuclideanSpace ℝ (Fin n) := x₀ + (t / (1 - t)) • (x - y)
    have hz_ball : z ∈ ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hdist : ‖x - y‖ < (1 - t) / t * r := by simpa [dist_eq_norm] using hyb
      calc t / (1 - t) * ‖x - y‖ < t / (1 - t) * ((1 - t) / t * r) :=
            mul_lt_mul_of_pos_left hdist (by positivity)
        _ = r := by field_simp [h1.ne', htpos.ne']
    have heq : (1 - t) • x₀ + t • x = (1 - t) • z + t • y := by
      simp only [z, smul_add, smul_smul, mul_div_cancel₀ _ h1.ne', smul_sub]
      abel
    rw [heq]
    exact hΩc (hbr hz_ball) hyΩ h1.le ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    convert ((hasDerivAt_id' t).smul_const d).const_add x₀ using 1
    simp
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  let g1 : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) d
  let g2 : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ f) (γ t) d d
  let g3 : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ t) d d d
  have hf1_cd : ContDiffOn ℝ 2 (fderiv ℝ f) Ω :=
    hf_cd.fderiv_of_isOpen hΩo (by norm_num)
  have hf2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) Ω :=
    hf1_cd.fderiv_of_isOpen hΩo (by norm_num)
  have hg1 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt g (g1 t) t := fun t ht ↦ by
    have hd : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hf_cd.differentiableOn (by norm_num) _ (hγ_mem t ht)).differentiableAt
        (hΩo.mem_nhds (hγ_mem t ht)) |>.hasFDerivAt
    exact hd.comp_hasDerivAt t (hγ_deriv t)
  have hg2 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt g1 (g2 t) t := fun t ht ↦ by
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ t)) (γ t) :=
      (hf1_cd.differentiableOn (by norm_num) _ (hγ_mem t ht)).differentiableAt
        (hΩo.mem_nhds (hγ_mem t ht)) |>.hasFDerivAt
    have hcomp := hd.comp_hasDerivAt t (hγ_deriv t)
    exact (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt t hcomp
  have hg3 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt g2 (g3 t) t := fun t ht ↦ by
    have hd : HasFDerivAt (fderiv ℝ (fderiv ℝ f))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ t)) (γ t) :=
      (hf2_cd.differentiableOn one_ne_zero _ (hγ_mem t ht)).differentiableAt
        (hΩo.mem_nhds (hγ_mem t ht)) |>.hasFDerivAt
    have hcomp := hd.comp_hasDerivAt t (hγ_deriv t)
    have hcomp2 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) d).hasFDerivAt
      |>.comp_hasDerivAt t hcomp
    exact (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt t hcomp2
  have hg3_bd : ∀ t ∈ Ico (0 : ℝ) 1, |g3 t| ≤ M * ‖d‖ ^ 3 := fun t ht ↦ by
    have hnorm : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ t)‖ = ‖iteratedFDeriv ℝ 3 f (γ t)‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
    calc |g3 t| = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ t) d d d‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ t) d d‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm _ d
      _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ t) d‖ * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ d) (norm_nonneg d)
      _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ t)‖ * ‖d‖) * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ d) (norm_nonneg d))
            (norm_nonneg d)
      _ = ‖iteratedFDeriv ℝ 3 f (γ t)‖ * ‖d‖ ^ 3 := by rw [hnorm]; ring
      _ ≤ M * ‖d‖ ^ 3 := mul_le_mul_of_nonneg_right (hD3 (γ t) (hγ_mem t ht)) (by positivity)
  have hbound := oneDim_taylor3_bound (K := M * ‖d‖ ^ 3) hg1 hg2 hg3 hg3_bd
  -- Pass `t → 1⁻` using `ContinuousOn f (closure Ω)`.
  have hγ_cl : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ closure Ω := fun t ht ↦ subset_closure (hγ_mem t ht)
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hγ_tend : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝[closure Ω] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have h1 : γ 1 = x := by simp [γ, d]
      have h2 : Tendsto γ (𝓝 (1 : ℝ)) (𝓝 x) := h1 ▸ hcont.continuousAt (x := (1 : ℝ))
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact hγ_cl t ⟨ht.1.le, ht.2⟩
  have hlimL : Tendsto (fun t ↦ |g t - (g 0 + g1 0 * t + (1 / 2) * g2 0 * t ^ 2)|)
      (𝓝[<] (1 : ℝ))
      (𝓝 |f x - (f x₀ + fderiv ℝ f x₀ d + (1 / 2) * fderiv ℝ (fderiv ℝ f) x₀ d d)|) := by
    have hfg : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (f x)) :=
      (hf_c.continuousWithinAt hx).tendsto.comp hγ_tend
    have hpoly : Tendsto (fun t : ℝ ↦ g 0 + g1 0 * t + (1 / 2) * g2 0 * t ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 (g 0 + g1 0 * 1 + (1 / 2) * g2 0 * 1 ^ 2)) :=
      (tendsto_const_nhds.add (hid.const_mul (g1 0))).add
        ((hid.pow 2).const_mul ((1 / 2) * g2 0))
    have hsub := (hfg.sub hpoly).abs
    simpa [g, g1, g2, γ] using hsub
  have hlimR : Tendsto (fun t : ℝ ↦ (M * ‖d‖ ^ 3 / 6) * t ^ 3)
      (𝓝[<] (1 : ℝ)) (𝓝 ((M / 6) * ‖d‖ ^ 3)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (M * ‖d‖ ^ 3 / 6) * t ^ 3)
        (𝓝[<] (1 : ℝ)) (𝓝 ((M * ‖d‖ ^ 3 / 6) * 1 ^ 3)) :=
      (hid.pow 3).const_mul (M * ‖d‖ ^ 3 / 6)
    convert h1 using 2; ring
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      |g t - (g 0 + g1 0 * t + (1 / 2) * g2 0 * t ^ 2)| ≤ (M * ‖d‖ ^ 3 / 6) * t ^ 3 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact hbound t ⟨ht.1.le, ht.2⟩
  exact le_of_tendsto_of_tendsto hlimL hlimR hev

/-- Boundary 3rd-order Taylor expansion at any `p ∈ closure Ω` for a `C³(Ω) ∩ C(closure Ω)`
function with `‖D^m f‖ ≤ M` (`m ≤ 3`) on a nonempty open convex set `Ω`. -/
theorem exists_taylor3_at_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_c : ContinuousOn f (closure Ω))
    (hf_cd : ContDiffOn ℝ 3 f Ω) {M : ℝ} (hM : 0 ≤ M)
    (hDm : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m f x‖ ≤ M)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ closure Ω) :
    ∃ (G : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      ‖G‖ ≤ M ∧ ‖H‖ ≤ M ∧ (∀ u v, H u v = H v u) ∧
      (∀ x₀ ∈ Ω, ‖G - fderiv ℝ f x₀‖ ≤ M * ‖p - x₀‖ ∧
        ‖H - fderiv ℝ (fderiv ℝ f) x₀‖ ≤ M * ‖p - x₀‖) ∧
      (∀ x ∈ closure Ω,
        |f x - (f p + G (x - p) + (1 / 2) * H (x - p) (x - p))| ≤ (M / 6) * ‖x - p‖ ^ 3) := by
  have hf1_cd : ContDiffOn ℝ 2 (fderiv ℝ f) Ω := hf_cd.fderiv_of_isOpen hΩo (by norm_num)
  have hf2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) Ω :=
    hf1_cd.fderiv_of_isOpen hΩo (by norm_num)
  -- Lipschitz bounds on `fderiv ℝ f` and `fderiv ℝ (fderiv ℝ f)` on `Ω`.
  have hD1_bd : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ M := fun x hx ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hDm 1 (by omega) x hx
  have hD2_bd : ∀ x ∈ Ω, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := fun x hx ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hDm 2 (by omega) x hx
  have hD3_bd : ∀ x ∈ Ω, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ M := fun x hx ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_fderiv]
    exact hDm 3 le_rfl x hx
  have hG_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖ :=
    fun x hx y hy ↦
      hΩc.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hf1_cd.differentiableOn (by norm_num) z hz).differentiableAt (hΩo.mem_nhds hz))
        hD2_bd hy hx
  have hH_lip : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ M * ‖x - y‖ :=
    fun x hx y hy ↦
      hΩc.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hf2_cd.differentiableOn one_ne_zero z hz).differentiableAt (hΩo.mem_nhds hz))
        hD3_bd hy hx
  obtain ⟨x_in, hx_in⟩ := hΩne
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 - s k) • p + s k • x_in
  have hseq_mem : ∀ k, seq k ∈ Ω := fun k ↦ by
    have hs_pos : 0 < s k := by positivity
    have hs_lt : s k < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    have h1 : 0 < 1 - s k := by linarith
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hΩo x_in hx_in
    have hrad : 0 < s k / (1 - s k) * r := by positivity
    obtain ⟨y, hyΩ, hyb⟩ := Metric.mem_closure_iff.mp hp (s k / (1 - s k) * r) hrad
    set z : EuclideanSpace ℝ (Fin n) := x_in + ((1 - s k) / s k) • (p - y)
    have hz_ball : z ∈ ball x_in r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hdist : ‖p - y‖ < s k / (1 - s k) * r := by simpa [dist_eq_norm] using hyb
      calc (1 - s k) / s k * ‖p - y‖ < (1 - s k) / s k * (s k / (1 - s k) * r) :=
            mul_lt_mul_of_pos_left hdist (by positivity)
        _ = r := by field_simp [hs_pos.ne', h1.ne']
    have heq : seq k = s k • z + (1 - s k) • y := by
      simp only [seq, z, smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne', smul_sub]
      abel
    rw [heq]
    exact hΩc (hbr hz_ball) hyΩ hs_pos.le (by linarith) (by ring)
  have hseq_tend : Tendsto seq atTop (𝓝 p) := by
    have hs_tend : Tendsto s atTop (𝓝 (0 : ℝ)) := by
      have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp hden
    have h1 : Tendsto (fun k ↦ (1 - s k) • p + s k • x_in) atTop
        (𝓝 ((1 - (0 : ℝ)) • p + (0 : ℝ) • x_in)) :=
      ((tendsto_const_nhds.sub hs_tend).smul_const p).add (hs_tend.smul_const x_in)
    simpa [seq] using h1
  have hG_cauchy : CauchySeq (fun k ↦ fderiv ℝ f (seq k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hseq_c := hseq_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hseq_c
    obtain ⟨N, hN⟩ := hseq_c (ε / (M + 1)) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hG_lip (seq i) (hseq_mem i) (seq j) (hseq_mem j)
    have h2 : ‖seq i - seq j‖ < ε / (M + 1) := by simpa [dist_eq_norm] using hN i hi j hj
    calc ‖fderiv ℝ f (seq i) - fderiv ℝ f (seq j)‖ ≤ M * ‖seq i - seq j‖ := h1
      _ ≤ (M + 1) * ‖seq i - seq j‖ := by nlinarith [norm_nonneg (seq i - seq j)]
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hH_cauchy : CauchySeq (fun k ↦ fderiv ℝ (fderiv ℝ f) (seq k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hseq_c := hseq_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hseq_c
    obtain ⟨N, hN⟩ := hseq_c (ε / (M + 1)) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hH_lip (seq i) (hseq_mem i) (seq j) (hseq_mem j)
    have h2 : ‖seq i - seq j‖ < ε / (M + 1) := by simpa [dist_eq_norm] using hN i hi j hj
    calc ‖fderiv ℝ (fderiv ℝ f) (seq i) - fderiv ℝ (fderiv ℝ f) (seq j)‖
          ≤ M * ‖seq i - seq j‖ := h1
      _ ≤ (M + 1) * ‖seq i - seq j‖ := by nlinarith [norm_nonneg (seq i - seq j)]
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨G, hG_lim⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  obtain ⟨H, hH_lim⟩ := cauchySeq_tendsto_of_complete hH_cauchy
  refine ⟨G, H, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_tendsto hG_lim.norm (Eventually.of_forall fun k ↦ hD1_bd (seq k) (hseq_mem k))
  · exact le_of_tendsto hH_lim.norm (Eventually.of_forall fun k ↦ hD2_bd (seq k) (hseq_mem k))
  · intro u v
    have hL : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ f) (seq k) u v) atTop (𝓝 (H u v)) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) u).continuous.tendsto
          _).comp hH_lim)
    have hR : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ f) (seq k) v u) atTop (𝓝 (H v u)) :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto
          _).comp hH_lim)
    have heq : (fun k ↦ fderiv ℝ (fderiv ℝ f) (seq k) u v) =
        (fun k ↦ fderiv ℝ (fderiv ℝ f) (seq k) v u) := by
      ext k
      exact (hf_cd.contDiffAt (hΩo.mem_nhds (hseq_mem k))).isSymmSndFDerivAt (by norm_num) u v
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  · intro x₀ hx₀
    constructor
    · exact le_of_tendsto_of_tendsto (hG_lim.sub tendsto_const_nhds).norm
        ((hseq_tend.sub tendsto_const_nhds).norm.const_mul M)
        (Eventually.of_forall fun k ↦ hG_lip (seq k) (hseq_mem k) x₀ hx₀)
    · exact le_of_tendsto_of_tendsto (hH_lim.sub tendsto_const_nhds).norm
        ((hseq_tend.sub tendsto_const_nhds).norm.const_mul M)
        (Eventually.of_forall fun k ↦ hH_lip (seq k) (hseq_mem k) x₀ hx₀)
  · intro x hx
    have hseq_cl : Tendsto seq atTop (𝓝[closure Ω] p) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall fun k ↦ subset_closure (hseq_mem k))
    have hf_lim : Tendsto (fun k ↦ f (seq k)) atTop (𝓝 (f p)) :=
      (hf_c.continuousWithinAt hp).tendsto.comp hseq_cl
    have hdx_lim : Tendsto (fun k ↦ x - seq k) atTop (𝓝 (x - p)) :=
      tendsto_const_nhds.sub hseq_tend
    have hGdx_lim : Tendsto (fun k ↦ fderiv ℝ f (seq k) (x - seq k)) atTop (𝓝 (G (x - p))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (G, x - p)).comp
        (hG_lim.prodMk_nhds hdx_lim)
    have hHdx_lim : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ f) (seq k) (x - seq k) (x - seq k))
        atTop (𝓝 (H (x - p) (x - p))) := by
      have h1 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ f) (seq k) (x - seq k))
          atTop (𝓝 (H (x - p))) :=
        (isBoundedBilinearMap_apply.continuous.tendsto (H, x - p)).comp
          (hH_lim.prodMk_nhds hdx_lim)
      exact (isBoundedBilinearMap_apply.continuous.tendsto (H (x - p), x - p)).comp
        (h1.prodMk_nhds hdx_lim)
    have hL : Tendsto (fun k ↦ |f x - (f (seq k) + fderiv ℝ f (seq k) (x - seq k) +
          (1 / 2) * fderiv ℝ (fderiv ℝ f) (seq k) (x - seq k) (x - seq k))|) atTop
        (𝓝 |f x - (f p + G (x - p) + (1 / 2) * H (x - p) (x - p))|) :=
      (tendsto_const_nhds.sub ((hf_lim.add hGdx_lim).add (hHdx_lim.const_mul (1 / 2)))).abs
    have hR : Tendsto (fun k ↦ (M / 6) * ‖x - seq k‖ ^ 3) atTop (𝓝 ((M / 6) * ‖x - p‖ ^ 3)) :=
      (hdx_lim.norm.pow 3).const_mul (M / 6)
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦
      taylor3_from_interior hΩo hΩc hf_c hf_cd (hDm 3 le_rfl) (hseq_mem k) hx)

/-- 1D IVT boundary-hitting lemma along a near-normal unit vector `ν`: if `ρ` is `C²` on a
convex open ball `ball y (t_max + 1)` inside `W` with `⟪∇ ρ z, ν⟫ ≥ g_low > 0` on the segment
`[y - t_max • ν, y + t_max • ν]` and `|ρ y| < g_low * t_max`, then there exists `t` with
`|t| ≤ |ρ y| / g_low` such that `y + t • ν ∈ frontier Ω`. -/
theorem exists_frontier_along_normal {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hWo : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    {y ν : EuclideanSpace ℝ (Fin n)} {t_max g_low : ℝ}
    (ht_max : 0 < t_max) (hg_low : 0 < g_low)
    (hsegW : ∀ t ∈ Icc (-t_max) t_max, y + t • ν ∈ W)
    (hderiv_pos : ∀ t ∈ Icc (-t_max) t_max, g_low ≤ ⟪∇ ρ (y + t • ν), ν⟫_ℝ)
    (hρy : |ρ y| < g_low * t_max) :
    ∃ t : ℝ, |t| ≤ |ρ y| / g_low ∧ y + t • ν ∈ frontier Ω := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • ν
  let g : ℝ → ℝ := fun t ↦ ρ (γ t)
  have hg_has : ∀ t ∈ Icc (-t_max) t_max, HasDerivAt g ⟪∇ ρ (γ t), ν⟫_ℝ t := fun t ht ↦ by
    have hγd : HasDerivAt γ ν t := by
      convert ((hasDerivAt_id' t).smul_const ν).const_add y using 1
      simp
    have hρd : HasGradientAt ρ (∇ ρ (γ t)) (γ t) :=
      ((hρ2.differentiableOn two_ne_zero _ (hsegW t ht)).differentiableAt
        (hWo.mem_nhds (hsegW t ht))).hasGradientAt
    exact hρd.hasFDerivAt.comp_hasDerivAt t hγd
  have hmono_diff : ∀ a b : ℝ, -t_max ≤ a → a ≤ b → b ≤ t_max →
      g_low * (b - a) ≤ g b - g a := fun a b ha hab hb ↦ by
    let φ : ℝ → ℝ := fun t ↦ g t - g_low * t
    have hφ_has : ∀ t ∈ Icc a b, HasDerivAt φ (⟪∇ ρ (γ t), ν⟫_ℝ - g_low) t := fun t ht ↦
      (hg_has t ⟨ha.trans ht.1, ht.2.trans hb⟩).sub
        (by simpa using (hasDerivAt_id t).const_mul g_low)
    have hφ_mono : MonotoneOn φ (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun t ht ↦ (hφ_has t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hφ_has t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hφ_has t (interior_subset ht)).deriv]
          have := hderiv_pos t ⟨ha.trans (interior_subset ht).1, (interior_subset ht).2.trans hb⟩
          linarith)
    have := hφ_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only [φ] at this
    linarith
  have hcont_g : ContinuousOn g (Icc (-t_max) t_max) :=
    fun t ht ↦ (hg_has t ht).continuousAt.continuousWithinAt
  have hg0 : g 0 = ρ y := by simp [g, γ]
  -- Find `t ∈ (-t_max, t_max)` with `g t = 0` and `|t| ≤ |ρ y| / g_low`.
  have hex : ∃ t ∈ Ioo (-t_max) t_max, g t = 0 ∧ |t| ≤ |ρ y| / g_low := by
    by_cases h0 : ρ y = 0
    · exact ⟨0, ⟨by linarith, ht_max⟩, by rw [hg0, h0], by simp [h0]⟩
    · rcases lt_or_gt_of_ne h0 with hneg | hpos
      · set t1 : ℝ := (-ρ y) / g_low
        have hneg' : 0 < -ρ y := neg_pos.mpr hneg
        have ht1_pos : 0 < t1 := by positivity
        have ht1_lt : t1 < t_max := by
          rw [div_lt_iff₀ hg_low]
          have : -ρ y = |ρ y| := (abs_of_neg hneg).symm
          linarith
        have hg_t1 : 0 ≤ g t1 := by
          have h := hmono_diff 0 t1 (by linarith) ht1_pos.le ht1_lt.le
          have ht1_mul : g_low * (t1 - 0) = -ρ y := by
            simp only [t1, sub_zero]; exact mul_div_cancel₀ _ hg_low.ne'
          linarith [hg0]
        have hmem0 : (0 : ℝ) ∈ Icc (g 0) (g t1) := ⟨by rw [hg0]; exact hneg.le, hg_t1⟩
        obtain ⟨t, ht_icc, hgt⟩ :=
          intermediate_value_Icc ht1_pos.le
            (hcont_g.mono (Icc_subset_Icc (by linarith) ht1_lt.le)) hmem0
        refine ⟨t, ⟨by linarith [ht_icc.1], ht_icc.2.trans_lt ht1_lt⟩, hgt, ?_⟩
        rw [abs_of_nonneg ht_icc.1, abs_of_neg hneg]
        exact ht_icc.2
      · set t1 : ℝ := ρ y / g_low
        have ht1_pos : 0 < t1 := by positivity
        have ht1_lt : t1 < t_max := by
          rw [div_lt_iff₀ hg_low]
          have : ρ y = |ρ y| := (abs_of_pos hpos).symm
          linarith
        have hg_mt1 : g (-t1) ≤ 0 := by
          have h := hmono_diff (-t1) 0 (by linarith) (by linarith) ht_max.le
          have ht1_mul : g_low * (0 - -t1) = ρ y := by
            simp only [t1, sub_neg_eq_add, zero_add]; exact mul_div_cancel₀ _ hg_low.ne'
          linarith [hg0]
        have hmem0 : (0 : ℝ) ∈ Icc (g (-t1)) (g 0) := ⟨hg_mt1, by rw [hg0]; exact hpos.le⟩
        obtain ⟨t, ht_icc, hgt⟩ :=
          intermediate_value_Icc (by linarith : -t1 ≤ 0)
            (hcont_g.mono (Icc_subset_Icc (by linarith) ht_max.le)) hmem0
        refine ⟨t, ⟨lt_of_lt_of_le (by linarith) ht_icc.1, ht_icc.2.trans_lt ht_max⟩, hgt, ?_⟩
        rw [abs_of_nonpos ht_icc.2, abs_of_pos hpos]
        linarith [ht_icc.1]
  obtain ⟨t, ht_ioo, hgt, ht_le⟩ := hex
  refine ⟨t, ht_le, ?_⟩
  rw [hΩo.frontier_eq]
  have ht_icc : t ∈ Icc (-t_max) t_max := ⟨ht_ioo.1.le, ht_ioo.2.le⟩
  refine ⟨?_, ?_⟩
  · -- `γ t ∈ closure Ω`: for `s < t` close to `t`, `g s < 0`, so `γ s ∈ Ω`.
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min ((t + t_max) / 2) (ε / (‖ν‖ + 1))
    have hδ_pos : 0 < δ := lt_min (by linarith [ht_ioo.1]) (by positivity)
    have hts_mem : t - δ ∈ Icc (-t_max) t_max :=
      ⟨by linarith [min_le_left ((t + t_max) / 2) (ε / (‖ν‖ + 1))], by linarith [ht_ioo.2]⟩
    have hgs_neg : g (t - δ) < 0 := by
      have h := hmono_diff (t - δ) t hts_mem.1 (by linarith) ht_icc.2
      nlinarith
    refine ⟨γ (t - δ), (hmem _ (hsegW _ hts_mem)).mpr hgs_neg, ?_⟩
    rw [dist_eq_norm]
    have hdiff : γ t - γ (t - δ) = δ • ν := by
      simp only [γ, sub_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hδ2 : δ ≤ ε / (‖ν‖ + 1) := min_le_right _ _
    calc δ * ‖ν‖ ≤ (ε / (‖ν‖ + 1)) * ‖ν‖ := mul_le_mul_of_nonneg_right hδ2 (norm_nonneg _)
      _ < (ε / (‖ν‖ + 1)) * (‖ν‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · intro hΩ_mem
    have hlt := (hmem _ (hsegW t ht_icc)).mp hΩ_mem
    exact hlt.ne hgt

end TaylorHelpers

section Rank2Barrier

/-- Unified rank-2 upper barrier Monge–Ampère comparison: if
`w(x) = K + A * (‖x - m₀‖² - ⟪ν, x - m₀⟫² - ⟪e, x - m₀⟫²) + B * ⟪ν, x - m₀⟫² + η * ρ x`
dominates a convex `C(closure Ω) ∩ C²(Ω)` solution `ut` on `frontier Ω` and satisfies the rank-2
determinant upper bound `≤ lam ≤ det D² ut`, then `ut m₀ ≤ K + η * ρ m₀`. -/
theorem upper_barrier_rank2_le {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {c_ρ C_ρ : ℝ} (hc_ρ : 0 < c_ρ)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hρ_low : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    (hρ_sep : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
      ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x)
    {ut : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c : ContinuousOn ut (closure Ω)) (hu_cd : ContDiffOn ℝ 2 ut Ω)
    (hu_conv : ConvexOn ℝ Ω ut) {lam : ℝ}
    (hu_det : ∀ x ∈ Ω, lam ≤ mongeAmpereDet ut x)
    {m₀ : EuclideanSpace ℝ (Fin n)} (hm₀ : m₀ ∈ Ω)
    {ν e : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (he : ‖e‖ = 1) (hνe : ⟪ν, e⟫_ℝ = 0)
    {K A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 < η)
    (hdet_bar : (η * C_ρ + 2 * B) * (η * C_ρ) * (η * C_ρ + 2 * A) ^ (n - 2) ≤ lam)
    (hfr : ∀ z ∈ frontier Ω,
      ut z ≤ K + A * (‖z - m₀‖ ^ 2 - ⟪ν, z - m₀⟫_ℝ ^ 2 - ⟪e, z - m₀⟫_ℝ ^ 2) +
        B * ⟪ν, z - m₀⟫_ℝ ^ 2) :
    ut m₀ ≤ K + η * ρ m₀ := by
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ v - ⟪ν, v⟫_ℝ • ν - ⟪e, v⟫_ℝ • e
  have hP_norm : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖P v‖ ^ 2 = ‖v‖ ^ 2 - ⟪ν, v⟫_ℝ ^ 2 - ⟪e, v⟫_ℝ ^ 2 := fun v ↦ by
    have hν2 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; ring
    have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; ring
    have heν : ⟪e, ν⟫_ℝ = 0 := by rw [real_inner_comm, hνe]
    rw [← real_inner_self_eq_norm_sq]
    simp only [P, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hν2, he2, hνe, heν, real_inner_comm v ν, real_inner_comm v e]
    rw [real_inner_self_eq_norm_sq]
    ring
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    K + A * (‖x - m₀‖ ^ 2 - ⟪ν, x - m₀⟫_ℝ ^ 2 - ⟪e, x - m₀⟫_ℝ ^ 2) +
      B * ⟪ν, x - m₀⟫_ℝ ^ 2 + η * ρ x
  have hcd_sub : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m₀) :=
    contDiff_id.sub contDiff_const
  have hcd_nsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - m₀‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - m₀‖ ^ 2) =
        fun x ↦ ⟪x - m₀, x - m₀⟫_ℝ := funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hcd_sub.inner ℝ hcd_sub
  have hcd_νsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪ν, x - m₀⟫_ℝ ^ 2) :=
    (contDiff_const.inner ℝ hcd_sub).pow 2
  have hcd_esq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪e, x - m₀⟫_ℝ ^ 2) :=
    (contDiff_const.inner ℝ hcd_sub).pow 2
  have hw_cdW : ContDiffOn ℝ 2 w W := by
    have hq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦
        K + A * (‖x - m₀‖ ^ 2 - ⟪ν, x - m₀⟫_ℝ ^ 2 - ⟪e, x - m₀⟫_ℝ ^ 2) +
          B * ⟪ν, x - m₀⟫_ℝ ^ 2) :=
      (contDiff_const.add (contDiff_const.mul ((hcd_nsq.sub hcd_νsq).sub hcd_esq))).add
        (contDiff_const.mul hcd_νsq)
    exact hq.contDiffOn.add (contDiffOn_const.mul hρ2)
  have hw_cd : ContDiffOn ℝ 2 w Ω := hw_cdW.mono (subset_closure.trans hclW)
  have hw_c : ContinuousOn w (closure Ω) := (hw_cdW.continuousOn).mono hclW
  -- Exact formula for `∇ w` on `W`.
  let gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    (2 * A) • (y - m₀) + (2 * (B - A)) • (⟪ν, y - m₀⟫_ℝ • ν) -
      (2 * A) • (⟪e, y - m₀⟫_ℝ • e) + η • ∇ ρ y
  have hgrad_w : ∀ y ∈ W, ∇ w y = gw y := fun y hy ↦ by
    have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m₀)
        (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const m₀
    have hnsq : HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - m₀‖ ^ 2)
        ((2 : ℝ) • (y - m₀)) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := HasFDerivAt.inner ℝ hsub hsub
      have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - m₀‖ ^ 2) =
          fun x ↦ ⟪x - m₀, x - m₀⟫_ℝ := funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
      rw [hfun]
      convert h1 using 1
      ext v
      simp [two_mul, inner_sub_right, real_inner_comm v]
    have hlin_sq : ∀ u : EuclideanSpace ℝ (Fin n),
        HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u, x - m₀⟫_ℝ ^ 2)
          ((2 * ⟪u, y - m₀⟫_ℝ) • u) y := fun u ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u, x - m₀⟫_ℝ)
          (innerSL ℝ u) y := by
        convert HasFDerivAt.inner ℝ (hasFDerivAt_const u y) hsub using 1
        ext v; simp
      have hmul := h0.mul h0
      have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u, x - m₀⟫_ℝ ^ 2) =
          (fun x ↦ ⟪u, x - m₀⟫_ℝ) * (fun x ↦ ⟪u, x - m₀⟫_ℝ) := funext fun x ↦ sq _
      rw [hfun]
      convert hmul using 1
      ext v
      simp; ring
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ K)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
      hasFDerivAt_const K y
    have hρg : HasGradientAt ρ (∇ ρ y) y :=
      ((hρ2.contDiffAt (hWo.mem_nhds hy)).differentiableAt two_ne_zero).hasGradientAt
    have htot : HasGradientAt w (gw y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsum := ((hconst.add
        (((hnsq.hasFDerivAt.sub (hlin_sq ν).hasFDerivAt).sub
          (hlin_sq e).hasFDerivAt).const_smul A)).add
        ((hlin_sq ν).hasFDerivAt.const_smul B)).add (hρg.hasFDerivAt.const_smul η)
      convert hsum using 1
      ext v
      simp only [gw, InnerProductSpace.toDual_apply_apply, add_apply, sub_apply, smul_apply,
        zero_add, smul_eq_mul, inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    exact htot.gradient
  -- Hessian quadratic form bounds for `w` on `Ω`.
  have hgrad_ρ_cd : ContDiffOn ℝ 1 (∇ ρ) W := by
    have hfd := hρ2.fderiv_of_isOpen hWo (m := 1) (by norm_num)
    have heq : ∇ ρ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
        fderiv ℝ ρ := funext fun _ ↦ rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hfd
  have hw_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ =
        2 * A * (‖v‖ ^ 2 - ⟪ν, v⟫_ℝ ^ 2 - ⟪e, v⟫_ℝ ^ 2) + 2 * B * ⟪ν, v⟫_ℝ ^ 2 +
          η * ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ := fun x hx v ↦ by
    have hxW : x ∈ W := hclW (subset_closure hx)
    have hfg : ∇ w =ᶠ[𝓝 x] gw := by
      filter_upwards [hWo.mem_nhds hxW] with y hy
      exact hgrad_w y hy
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - m₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const m₀
    have h_ν : HasFDerivAt (fun y ↦ ⟪ν, y - m₀⟫_ℝ • ν)
        ((ContinuousLinearMap.smulRight (innerSL ℝ ν) ν)) x := by
      have h0 : HasFDerivAt (fun y ↦ ⟪ν, y - m₀⟫_ℝ) (innerSL ℝ ν) x := by
        convert HasFDerivAt.inner ℝ (hasFDerivAt_const ν x) hsub using 1
        ext z; simp
      exact h0.smul_const ν
    have h_e : HasFDerivAt (fun y ↦ ⟪e, y - m₀⟫_ℝ • e)
        ((ContinuousLinearMap.smulRight (innerSL ℝ e) e)) x := by
      have h0 : HasFDerivAt (fun y ↦ ⟪e, y - m₀⟫_ℝ) (innerSL ℝ e) x := by
        convert HasFDerivAt.inner ℝ (hasFDerivAt_const e x) hsub using 1
        ext z; simp
      exact h0.smul_const e
    have h_ρ : HasFDerivAt (∇ ρ) (fderiv ℝ (∇ ρ) x) x :=
      ((hgrad_ρ_cd.contDiffAt (hWo.mem_nhds hxW)).differentiableAt one_ne_zero).hasFDerivAt
    have hdgw : HasFDerivAt gw
        ((2 * A) • ContinuousLinearMap.id ℝ _ +
          (2 * (B - A)) • ContinuousLinearMap.smulRight (innerSL ℝ ν) ν -
          (2 * A) • ContinuousLinearMap.smulRight (innerSL ℝ e) e +
          η • fderiv ℝ (∇ ρ) x) x :=
      (((hsub.const_smul (2 * A)).add (h_ν.const_smul (2 * (B - A)))).sub
        (h_e.const_smul (2 * A))).add (h_ρ.const_smul η)
    rw [hfg.fderiv_eq, hdgw.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hw_low : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ :=
    fun x hx v ↦ by
      rw [hw_hess x hx v, ← hP_norm v]
      have h1 : 0 ≤ η * ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ :=
        mul_nonneg hη.le ((by positivity : 0 ≤ c_ρ * ‖v‖ ^ 2).trans
          (hρ_low x (hclW (subset_closure hx)) v))
      nlinarith [sq_nonneg ‖P v‖, sq_nonneg ⟪ν, v⟫_ℝ]
  have hw_up : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ ≤
        (η * C_ρ) * ‖v‖ ^ 2 + (2 * A) * (‖v‖ ^ 2 - ⟪ν, v⟫_ℝ ^ 2 - ⟪e, v⟫_ℝ ^ 2) +
          (2 * B) * ⟪ν, v⟫_ℝ ^ 2 := fun x hx v ↦ by
    rw [hw_hess x hx v]
    have hρv : ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ ≤ C_ρ * ‖v‖ ^ 2 := by
      calc ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ ≤ ‖fderiv ℝ (∇ ρ) x v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (∇ ρ) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ ≤ (C_ρ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hρ_up x (subset_closure hx)) (norm_nonneg v))
              (norm_nonneg v)
        _ = C_ρ * ‖v‖ ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hρv hη.le]
  -- Convexity of `w` on `Ω`: sum of convex quadratic form and `η * ρ`.
  have hw_conv : ConvexOn ℝ Ω w := by
    refine ⟨hΩ.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hz : z ∈ Ω := hΩ.convex hx hy ha hb hab
    have hρ_conv : ρ z ≤ a * ρ x + b * ρ y := by
      have h1 := hρ_sep z (subset_closure hz) x (subset_closure hx)
      have h2 := hρ_sep z (subset_closure hz) y (subset_closure hy)
      have hlin : a • (x - z) + b • (y - z) = 0 := by
        have hxz : x - z = b • (x - y) := by
          calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
            _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
        have hyz : y - z = -(a • (x - y)) := by
          calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
            _ = -(a • (x - y)) := by rw [add_smul, smul_sub]; abel
        rw [hxz, hyz, smul_neg, smul_smul, smul_smul, mul_comm a b, add_neg_cancel]
      have hinner0 : a * ⟪∇ ρ z, x - z⟫_ℝ + b * ⟪∇ ρ z, y - z⟫_ℝ = 0 := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
          inner_zero_right]
      have h1' : ρ z + ⟪∇ ρ z, x - z⟫_ℝ ≤ ρ x := by
        nlinarith [show 0 ≤ (c_ρ / 2) * ‖x - z‖ ^ 2 by positivity]
      have h2' : ρ z + ⟪∇ ρ z, y - z⟫_ℝ ≤ ρ y := by
        nlinarith [show 0 ≤ (c_ρ / 2) * ‖y - z‖ ^ 2 by positivity]
      have ha1 := mul_le_mul_of_nonneg_left h1' ha
      have hb2 := mul_le_mul_of_nonneg_left h2' hb
      have hsum : a * ρ z + b * ρ z = ρ z := by rw [← add_mul, hab, one_mul]
      linarith only [ha1, hb2, hinner0, hsum]
    have hP_aff : P (z - m₀) = a • P (x - m₀) + b • P (y - m₀) := by
      have hzm : z - m₀ = a • (x - m₀) + b • (y - m₀) := by
        calc a • x + b • y - m₀ = a • x + b • y - (a + b) • m₀ := by rw [hab, one_smul]
          _ = a • (x - m₀) + b • (y - m₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [P, hzm, inner_add_right, real_inner_smul_right]
      module
    have hP_conv : ‖P (z - m₀)‖ ^ 2 ≤ a * ‖P (x - m₀)‖ ^ 2 + b * ‖P (y - m₀)‖ ^ 2 := by
      rw [hP_aff]
      generalize P (x - m₀) = u
      generalize P (y - m₀) = v
      have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
        rw [show b = 1 - a by linarith only [hab]]
        ring
      linarith only [hid, show 0 ≤ a * b * ‖u - v‖ ^ 2 by positivity]
    have hν_aff : ⟪ν, z - m₀⟫_ℝ = a * ⟪ν, x - m₀⟫_ℝ + b * ⟪ν, y - m₀⟫_ℝ := by
      have hzm : z - m₀ = a • (x - m₀) + b • (y - m₀) := by
        calc a • x + b • y - m₀ = a • x + b • y - (a + b) • m₀ := by rw [hab, one_smul]
          _ = a • (x - m₀) + b • (y - m₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hzm, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hν_conv : ⟪ν, z - m₀⟫_ℝ ^ 2 ≤ a * ⟪ν, x - m₀⟫_ℝ ^ 2 + b * ⟪ν, y - m₀⟫_ℝ ^ 2 := by
      rw [hν_aff]
      have hid : a * ⟪ν, x - m₀⟫_ℝ ^ 2 + b * ⟪ν, y - m₀⟫_ℝ ^ 2 -
          (a * ⟪ν, x - m₀⟫_ℝ + b * ⟪ν, y - m₀⟫_ℝ) ^ 2 =
          a * b * (⟪ν, x - m₀⟫_ℝ - ⟪ν, y - m₀⟫_ℝ) ^ 2 := by
        rw [show b = 1 - a by linarith only [hab]]
        ring
      linarith only [hid, show 0 ≤ a * b * (⟪ν, x - m₀⟫_ℝ - ⟪ν, y - m₀⟫_ℝ) ^ 2 by positivity]
    simp only [w, smul_eq_mul, ← hP_norm]
    have hK : K = a * K + b * K := by rw [← add_mul, hab, one_mul]
    have h1 := mul_le_mul_of_nonneg_left hP_conv hA
    have h2 := mul_le_mul_of_nonneg_left hν_conv hB
    have h3 := mul_le_mul_of_nonneg_left hρ_conv hη.le
    linarith only [hK, h1, h2, h3]
  -- Determinant bound on `Ω` via rank-2 Loewner theorem.
  have hw_det : ∀ x ∈ Ω, mongeAmpereDet w x ≤ mongeAmpereDet ut x := fun x hx ↦ by
    have h1 := mongeAmpereDet_le_of_hess_upper_rank2 hn hΩ.isOpen hw_cd hx hν he hνe
      (hw_low x hx) (hw_up x hx)
    exact (h1.trans hdet_bar).trans (hu_det x hx)
  -- Classical Monge–Ampère comparison: `ut ≤ w` on `Ω`.
  have hu_le_w : ut m₀ ≤ w m₀ := by
    classical
    have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hgrad_cd : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 2 f Ω →
        DifferentiableOn ℝ (∇ f) Ω := fun {f} hf ↦ by
      have hfd := hf.fderiv_of_isOpen hΩ.isOpen (m := 1) (by norm_num)
      have heq : ∇ f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
          fderiv ℝ f := funext fun _ ↦ rfl
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
        hfd).differentiableOn one_ne_zero
    have hMA :
        TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (w y : EReal) else ⊤) ≤
        TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (ut y : EReal) else ⊤) := by
      rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ.isOpen hw_conv
            (hw_cd.differentiableOn two_ne_zero) (hgrad_cd hw_cd),
          TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ.isOpen hu_conv
            (hu_cd.differentiableOn two_ne_zero) (hgrad_cd hu_cd)]
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      rw [← mongeAmpereDet_apply w y, ← mongeAmpereDet_apply ut y]
      exact ENNReal.ofReal_le_ofReal (hw_det y hy)
    have hw_fr : ∀ z ∈ frontier Ω, ut z ≤ w z := fun z hz ↦ by
      simp only [w, hρ_fr z hz, mul_zero, add_zero]
      exact hfr z hz
    exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩ.isOpen hΩ.isBounded
      hw_conv hu_conv hw_c hu_c hMA hw_fr hm₀
  simpa [w] using hu_le_w

end Rank2Barrier

section ChordGeometry

/-- Uniform `C³` neighborhood bounds for the defining function `ρ` of a bounded uniformly convex
`C³` domain `Ω` on a uniform closed `r_W`-neighborhood of `closure Ω` inside `W`. -/
theorem exists_defining_nbhd_bounds {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W) :
    ∃ (r_W M_ρ D_Ω : ℝ), 0 < r_W ∧ 1 ≤ M_ρ ∧ 1 ≤ D_Ω ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) ∧
      (∀ z ∈ closure Ω, closedBall z r_W ⊆ W) ∧
      (∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
        (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
        ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
        ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖) := by
  have hcl_ne : (closure Ω).Nonempty := hΩ.nonempty.closure
  have hcl_cpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  -- Diameter bound `D_Ω ≥ 1`.
  let D_Ω : ℝ := max 1 (Metric.diam (closure Ω))
  have hD_Ω : 1 ≤ D_Ω := le_max_left _ _
  have hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω := fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hΩ.isBounded.closure hx hy).trans (le_max_right _ _)
  -- Uniform distance `r_W > 0` from `closure Ω` to `Wᶜ`.
  have hrW : ∃ r_W > 0, ∀ z ∈ closure Ω, closedBall z r_W ⊆ W := by
    by_cases hWc : Wᶜ.Nonempty
    · have hpos : ∀ z ∈ closure Ω, 0 < Metric.infDist z Wᶜ := fun z hz ↦ by
        rw [← hWo.isClosed_compl.notMem_iff_infDist_pos hWc]
        exact fun hc ↦ hc (hclW hz)
      obtain ⟨z₀, hz₀, hmin⟩ :=
        hcl_cpt.exists_isMinOn hcl_ne (Metric.continuous_infDist_pt Wᶜ).continuousOn
      refine ⟨Metric.infDist z₀ Wᶜ / 2, half_pos (hpos z₀ hz₀), fun z hz x hx ↦ ?_⟩
      by_contra hxW
      have hdist : Metric.infDist z Wᶜ ≤ dist z x := Metric.infDist_le_dist_of_mem hxW
      have hx' : dist z x ≤ Metric.infDist z₀ Wᶜ / 2 := by
        simpa [dist_comm] using Metric.mem_closedBall.mp hx
      have hzmin : Metric.infDist z₀ Wᶜ ≤ Metric.infDist z Wᶜ := hmin hz
      linarith [hpos z₀ hz₀]
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hWc
      exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by rw [hWc]; trivial⟩
  obtain ⟨r_W, hrW_pos, hrW_sub⟩ := hrW
  -- Compact thickening `K := {x | infDist x (closure Ω) ≤ r_W} ⊆ W`.
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | Metric.infDist x (closure Ω) ≤ r_W}
  have hK_closed : IsClosed K := isClosed_le (Metric.continuous_infDist_pt _) continuous_const
  have hK_bdd : Bornology.IsBounded K := by
    have ⟨x₀, hx₀⟩ := hcl_ne
    rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨D_Ω + r_W + 1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall]
    obtain ⟨y, hy, hxy⟩ := hcl_cpt.exists_infDist_eq_dist hcl_ne x
    have h1 : dist x y ≤ r_W := hxy ▸ hx
    have h2 : dist y x₀ ≤ D_Ω := by rw [dist_eq_norm]; exact hdiam y hy x₀ hx₀
    linarith [dist_triangle x y x₀]
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_subW : K ⊆ W := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := hcl_cpt.exists_infDist_eq_dist hcl_ne x
    have hmem : x ∈ closedBall y r_W := by
      rw [Metric.mem_closedBall]; exact hxy ▸ hx
    exact hrW_sub y hy hmem
  have hcb_subK : ∀ z ∈ closure Ω, closedBall z r_W ⊆ K := fun z hz x hx ↦
    (Metric.infDist_le_dist_of_mem hz).trans (Metric.mem_closedBall.mp hx)
  -- Bound `‖iteratedFDeriv ℝ m ρ x‖` on compact `K` for `m = 0, 1, 2, 3`.
  have hbd_m : ∀ m : ℕ, m ≤ 3 → ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m ρ x‖ ≤ B := fun m hm ↦ by
    have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ m ρ x‖) K := by
      have h1 := hρ3.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast hm)
        hWo.uniqueDiffOn
      have h2 : ContinuousOn (iteratedFDeriv ℝ m ρ) W :=
        h1.congr fun x hx ↦ (iteratedFDerivWithin_of_isOpen m hWo hx).symm
      exact (h2.mono hK_subW).norm
    by_cases hKne : K.Nonempty
    · obtain ⟨x_m, _, hmax⟩ := hK_cpt.exists_isMaxOn hKne hcont
      exact ⟨‖iteratedFDeriv ℝ m ρ x_m‖, fun x hx ↦ hmax hx⟩
    · exact ⟨0, fun x hx ↦ absurd ⟨x, hx⟩ hKne⟩
  obtain ⟨B0, hB0⟩ := hbd_m 0 (by omega)
  obtain ⟨B1, hB1⟩ := hbd_m 1 (by omega)
  obtain ⟨B2, hB2⟩ := hbd_m 2 (by omega)
  obtain ⟨B3, hB3⟩ := hbd_m 3 le_rfl
  let M_ρ : ℝ := max 1 (max (max B0 B1) (max B2 B3))
  have hM_ρ : 1 ≤ M_ρ := le_max_left _ _
  have hDmK : ∀ x ∈ K, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ := fun x hx m hm ↦ by
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact (hB0 x hx).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hB1 x hx).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hB2 x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hB3 x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
  have hgrad_bd : ∀ x ∈ K, ‖∇ ρ x‖ ≤ M_ρ := fun x hx ↦ by
    change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ ρ x)‖ ≤ M_ρ
    rw [LinearIsometryEquiv.norm_map, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hDmK x hx 1 (by omega)
  have hhess_bd : ∀ x ∈ K, ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ := fun x hx ↦ by
    have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
    have hfd1 : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
      ((hρ2.fderiv_of_isOpen hWo (m := 1) (by norm_num)).contDiffAt
        (hWo.mem_nhds (hK_subW hx))).differentiableAt one_ne_zero
    let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    have heq : ∇ ρ = L ∘ fderiv ℝ ρ := funext fun _ ↦ rfl
    have hcomp : fderiv ℝ (∇ ρ) x = L.comp (fderiv ℝ (fderiv ℝ ρ) x) := by
      rw [heq]
      exact (L.hasFDerivAt.comp x hfd1.hasFDerivAt).fderiv
    rw [hcomp]
    have hnorm : ‖L.comp (fderiv ℝ (fderiv ℝ ρ) x)‖ ≤ ‖fderiv ℝ (fderiv ℝ ρ) x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fderiv ℝ ρ) x v)‖ ≤ ‖fderiv ℝ (fderiv ℝ ρ) x‖ * ‖v‖
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.le_opNorm _ v
    calc ‖L.comp (fderiv ℝ (fderiv ℝ ρ) x)‖
        ≤ ‖fderiv ℝ (fderiv ℝ ρ) x‖ := hnorm
      _ = ‖iteratedFDeriv ℝ 2 ρ x‖ := by
            rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
      _ ≤ M_ρ := hDmK x hx 2 (by omega)
  refine ⟨r_W, M_ρ, D_Ω, hrW_pos, hM_ρ, hD_Ω, hdiam, hrW_sub, fun z hz x hx ↦ ?_⟩
  have hxK : x ∈ K := hcb_subK z hz hx
  refine ⟨hDmK x hxK, hgrad_bd x hxK, hhess_bd x hxK, ?_⟩
  have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := by
    have hfd := (hρ3.of_le (m := 2) (by norm_num)).fderiv_of_isOpen hWo (m := 1) (by norm_num)
    have heq : ∇ ρ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
        fderiv ℝ ρ := funext fun _ ↦ rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hfd
  exact (convex_closedBall z r_W).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hgrad_cd.contDiffAt (hWo.mem_nhds (hrW_sub z hz hy))).differentiableAt one_ne_zero)
    (fun y hy ↦ hhess_bd y (hcb_subK z hz hy))
    (Metric.mem_closedBall_self hrW_pos.le) hx

/-- Chord-minimizer geometry: for any distinct `p, q ∈ frontier Ω` with `d = ‖p - q‖` and
`e = d⁻¹ • (q - p)`, the minimizer `m₀` of `ρ` along the segment `[p, q]` lies in `Ω`, satisfies
`⟪∇ ρ m₀, e⟫ = 0`, `-(C_ρ / 2) d² ≤ ρ m₀ ≤ -(c_ρ / 8) d²`, and keeps balanced distances
`c_s d ≤ -p_n, q_n ≤ d` from `p` and `q` with quantitative transversality of `∇ ρ` at `p, q`. -/
theorem chord_minimizer_geometry {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {c_ρ C_ρ : ℝ} (hc_ρ : 0 < c_ρ) (hC_ρ : 0 < C_ρ)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    (hρ_sep : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
      ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x)
    {p q : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω) (hpq : p ≠ q) :
    let d := ‖p - q‖
    let e := d⁻¹ • (q - p)
    let c_s := Real.sqrt (c_ρ / (4 * C_ρ))
    ∃ (m₀ : EuclideanSpace ℝ (Fin n)) (p_n q_n : ℝ),
      m₀ ∈ Ω ∧ ‖e‖ = 1 ∧
      p - m₀ = p_n • e ∧ q - m₀ = q_n • e ∧ q_n - p_n = d ∧
      ⟪∇ ρ m₀, e⟫_ℝ = 0 ∧
      -(C_ρ / 2) * d ^ 2 ≤ ρ m₀ ∧ ρ m₀ ≤ -(c_ρ / 8) * d ^ 2 ∧
      c_s * d ≤ -p_n ∧ -p_n ≤ d ∧ c_s * d ≤ q_n ∧ q_n ≤ d ∧
      ⟪∇ ρ p, e⟫_ℝ ≤ -(c_ρ * c_s / 2) * d ∧ (c_ρ * c_s / 2) * d ≤ ⟪∇ ρ q, e⟫_ℝ ∧
      (∀ s ∈ Icc p_n q_n,
        m₀ + s • e ∈ closure Ω ∧ ρ (m₀ + s • e) ≤ -(c_ρ / 2) * (s - p_n) * (q_n - s)) := by
  intro d e c_s
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), norm_sub_rev q p]
    exact inv_mul_cancel₀ hd_pos.ne'
  have hcl_conv : Convex ℝ (closure Ω) := hΩ.convex.closure
  have hp_cl : p ∈ closure Ω := frontier_subset_closure hp
  have hq_cl : q ∈ closure Ω := frontier_subset_closure hq
  -- Define the chord `γ(t) = (1 - t) • p + t • q` on `[0, 1]`.
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • p + t • q
  have hγ_cl : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure Ω := fun t ht ↦
    hcl_conv hp_cl hq_cl (by linarith [ht.2]) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf_cont : ContinuousOn (fun t ↦ ρ (γ t)) (Icc 0 1) :=
    (hρ2.continuousOn.mono hclW).comp hγ_cont.continuousOn (fun t ht ↦ hγ_cl t ht)
  obtain ⟨t₀, ht₀_icc, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : (Icc (0 : ℝ) 1).Nonempty) hf_cont
  let m₀ := γ t₀
  have hm₀_cl : m₀ ∈ closure Ω := hγ_cl t₀ ht₀_icc
  -- Midpoint `γ (1/2)` gives `ρ m₀ ≤ -(c_ρ / 8) d² < 0`.
  have hmid_le : ρ (γ (1 / 2)) ≤ -(c_ρ / 8) * d ^ 2 := by
    have hmid_cl : γ (1 / 2) ∈ closure Ω := hγ_cl (1 / 2) (by norm_num)
    have h1 := hρ_sep (γ (1 / 2)) hmid_cl p hp_cl
    have h2 := hρ_sep (γ (1 / 2)) hmid_cl q hq_cl
    have hsum : (p - γ (1 / 2)) + (q - γ (1 / 2)) = 0 := by
      simp only [γ]; module
    have hnorm_p : ‖p - γ (1 / 2)‖ = d / 2 := by
      have heq : p - γ (1 / 2) = (1 / 2 : ℝ) • (p - q) := by simp only [γ]; module
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    have hnorm_q : ‖q - γ (1 / 2)‖ = d / 2 := by
      have heq : q - γ (1 / 2) = -((1 / 2 : ℝ) • (p - q)) := by simp only [γ]; module
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    have hlin : ⟪∇ ρ (γ (1 / 2)), p - γ (1 / 2)⟫_ℝ + ⟪∇ ρ (γ (1 / 2)), q - γ (1 / 2)⟫_ℝ = 0 := by
      rw [← inner_add_right, hsum, inner_zero_right]
    rw [hρ_fr p hp, hnorm_p] at h1
    rw [hρ_fr q hq, hnorm_q] at h2
    linarith
  have hρm₀_le : ρ m₀ ≤ -(c_ρ / 8) * d ^ 2 :=
    (ht₀_min (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)).trans hmid_le
  have hρm₀_neg : ρ m₀ < 0 := hρm₀_le.trans_lt <| by
    have hpos : 0 < (c_ρ / 8) * d ^ 2 :=
      mul_pos (div_pos hc_ρ (by norm_num : (0 : ℝ) < 8)) (sq_pos_of_pos hd_pos)
    linarith
  have hm₀_Ω : m₀ ∈ Ω := (hmem m₀ (hclW hm₀_cl)).mpr hρm₀_neg
  have ht₀_ioo : t₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht₀_icc.1 (fun h0 ↦ ?_), lt_of_le_of_ne ht₀_icc.2 (fun h1 ↦ ?_)⟩
    · have : m₀ = p := by simp [m₀, γ, ← h0]
      linarith [hρ_fr p hp, this ▸ hρm₀_neg]
    · have : m₀ = q := by simp [m₀, γ, h1]
      linarith [hρ_fr q hq, this ▸ hρm₀_neg]
  -- Fermat's theorem at interior minimum `t₀ ∈ (0, 1)` gives `⟪∇ ρ m₀, e⟫ = 0`.
  have hγ_eq : ∀ t : ℝ, γ t = p + (t * d) • e := fun t ↦ by
    simp only [γ, e, smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]; module
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (q - p) t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ p + s • (q - p) := funext fun s ↦ by simp only [γ]; module
    rw [heq]
    convert ((hasDerivAt_id' t).smul_const (q - p)).const_add p using 1
    simp
  have hgrad_e0 : ⟪∇ ρ m₀, e⟫_ℝ = 0 := by
    have hρd : HasGradientAt ρ (∇ ρ m₀) m₀ :=
      ((hρ2.contDiffAt (hWo.mem_nhds (hclW hm₀_cl))).differentiableAt two_ne_zero).hasGradientAt
    have hcomp : HasDerivAt (fun t ↦ ρ (γ t)) ⟪∇ ρ m₀, q - p⟫_ℝ t₀ := by
      have h := hρd.hasFDerivAt.comp_hasDerivAt t₀ (hγ_deriv t₀)
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
    have hloc : IsLocalMin (fun t ↦ ρ (γ t)) t₀ :=
      ht₀_min.isLocalMin (Icc_mem_nhds ht₀_ioo.1 ht₀_ioo.2)
    have h0 : ⟪∇ ρ m₀, q - p⟫_ℝ = 0 := hloc.hasDerivAt_eq_zero hcomp
    simp only [e, real_inner_smul_right, h0, mul_zero]
  let p_n : ℝ := -t₀ * d
  let q_n : ℝ := (1 - t₀) * d
  have hp_diff : p - m₀ = p_n • e := by
    simp only [m₀, hγ_eq t₀, p_n, neg_mul, neg_smul]; abel
  have hq_diff : q - m₀ = q_n • e := by
    have hqp : q - p = d • e := by
      simp only [e, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    calc q - m₀ = (q - p) - (t₀ * d) • e := by simp only [m₀, hγ_eq t₀]; abel
      _ = d • e - (t₀ * d) • e := by rw [hqp]
      _ = ((1 - t₀) * d) • e := by rw [sub_mul, one_mul, sub_smul]
  have hqp_n : q_n - p_n = d := by simp only [p_n, q_n]; ring
  -- Second-order upper bound along `[p, q]`: `ρ(m₀ + s • e) ≤ ρ m₀ + (C_ρ / 2) s²`.
  have hupper_line : ∀ s ∈ Icc p_n q_n, ρ (m₀ + s • e) ≤ ρ m₀ + (C_ρ / 2) * s ^ 2 := by
    intro s hs
    have hseg_cl : ∀ τ ∈ Icc (0 : ℝ) 1, m₀ + (τ * s) • e ∈ closure Ω := fun τ hτ ↦ by
      have ht : t₀ + τ * s / d ∈ Icc (0 : ℝ) 1 := by
        have hpn : p_n / d = -t₀ := by
          simp only [p_n, neg_mul, neg_div, mul_div_cancel_right₀ _ hd_pos.ne']
        have hqn : q_n / d = 1 - t₀ := by
          simp only [q_n, mul_div_cancel_right₀ _ hd_pos.ne']
        have hsd : s / d ∈ Icc (-t₀) (1 - t₀) :=
          ⟨hpn ▸ div_le_div_of_nonneg_right hs.1 hd_pos.le,
           hqn ▸ div_le_div_of_nonneg_right hs.2 hd_pos.le⟩
        rw [mul_div_assoc]
        constructor <;> nlinarith [hτ.1, hτ.2, hsd.1, hsd.2, ht₀_icc.1, ht₀_icc.2]
      have hmem_γ := hγ_cl (t₀ + τ * s / d) ht
      have heq : γ (t₀ + τ * s / d) = m₀ + (τ * s) • e := by
        rw [hγ_eq, show m₀ = p + (t₀ * d) • e from hγ_eq t₀]
        have h1 : (t₀ + τ * s / d) * d = t₀ * d + τ * s := by
          rw [add_mul, div_mul_cancel₀ _ hd_pos.ne']
        rw [h1, add_smul, add_assoc]
      exact heq ▸ hmem_γ
    -- Apply MVT to `g(τ) = ρ(m₀ + (τ s) • e) - ρ m₀ - (C_ρ / 2) (τ s)²`.
    let g : ℝ → ℝ := fun τ ↦ ρ (m₀ + (τ * s) • e) - ρ m₀ - (C_ρ / 2) * (τ * s) ^ 2
    have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := by
      have hfd := hρ2.fderiv_of_isOpen hWo (m := 1) (by norm_num)
      have heq : ∇ ρ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
          fderiv ℝ ρ := funext fun _ ↦ rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hfd
    have hlip : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖∇ ρ (m₀ + (τ * s) • e) - ∇ ρ m₀‖ ≤ C_ρ * (τ * |s|) := fun τ hτ ↦ by
      have h := hcl_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hgrad_cd.contDiffAt (hWo.mem_nhds (hclW hy))).differentiableAt one_ne_zero)
        hρ_up hm₀_cl (hseg_cl τ hτ)
      simpa [add_sub_cancel_left, norm_smul, he_norm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hτ.1] using h
    have hg_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (s * ⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ - C_ρ * τ * s ^ 2) τ := fun τ hτ ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ m₀ + (r * s) • e) (s • e) τ := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r * s) s τ := by
          convert (hasDerivAt_id' τ).mul_const s using 1; ring
        exact (h1.smul_const e).const_add m₀
      have hρd : HasGradientAt ρ (∇ ρ (m₀ + (τ * s) • e)) (m₀ + (τ * s) • e) :=
        ((hρ2.contDiffAt (hWo.mem_nhds (hclW (hseg_cl τ hτ)))).differentiableAt
          two_ne_zero).hasGradientAt
      have hcomp : HasDerivAt (fun r ↦ ρ (m₀ + (r * s) • e))
          (s * ⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ) τ := by
        have h := hρd.hasFDerivAt.comp_hasDerivAt τ hline
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply,
          real_inner_smul_right] using h
      have hq : HasDerivAt (fun r : ℝ ↦ (C_ρ / 2) * (r * s) ^ 2) (C_ρ * τ * s ^ 2) τ := by
        have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * τ) τ := by
          have h := (hasDerivAt_id' τ).mul (hasDerivAt_id' τ)
          convert h using 1
          · funext r; dsimp; ring
          · ring
        have h2 := hsq.const_mul ((C_ρ / 2) * s ^ 2)
        convert h2 using 1
        · funext r; ring
        · ring
      exact (hcomp.sub_const (ρ m₀)).sub hq
    have hg_anti : AntitoneOn g (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun τ hτ ↦ (hg_deriv τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hg_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ by
          have hτ' : τ ∈ Icc (0 : ℝ) 1 := interior_subset hτ
          rw [(hg_deriv τ hτ').deriv]
          have hinner : |⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ| ≤ C_ρ * (τ * |s|) := by
            have hsub0 : ⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ =
                ⟪∇ ρ (m₀ + (τ * s) • e) - ∇ ρ m₀, e⟫_ℝ := by
              rw [inner_sub_left, hgrad_e0, sub_zero]
            rw [hsub0]
            calc |⟪∇ ρ (m₀ + (τ * s) • e) - ∇ ρ m₀, e⟫_ℝ|
                ≤ ‖∇ ρ (m₀ + (τ * s) • e) - ∇ ρ m₀‖ * ‖e‖ := abs_real_inner_le_norm _ _
              _ ≤ C_ρ * (τ * |s|) * 1 := by
                  rw [he_norm]
                  exact mul_le_mul_of_nonneg_right (hlip τ hτ') zero_le_one
              _ = C_ρ * (τ * |s|) := mul_one _
          have hmul : s * ⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ ≤ C_ρ * τ * s ^ 2 := by
            calc s * ⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ
                ≤ |s * ⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ| := le_abs_self _
              _ = |s| * |⟪∇ ρ (m₀ + (τ * s) • e), e⟫_ℝ| := abs_mul _ _
              _ ≤ |s| * (C_ρ * (τ * |s|)) := mul_le_mul_of_nonneg_left hinner (abs_nonneg s)
              _ = C_ρ * τ * |s| ^ 2 := by ring
              _ = C_ρ * τ * s ^ 2 := by rw [sq_abs]
          linarith)
    have h10 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [g, one_mul, zero_mul, zero_smul, add_zero, zero_pow two_ne_zero, mul_zero,
      sub_self] at h10
    linarith
  have hρp_up : 0 ≤ ρ m₀ + (C_ρ / 2) * p_n ^ 2 := by
    have hp_eq : m₀ + p_n • e = p := by rw [← hp_diff]; abel
    have h := hupper_line p_n ⟨le_rfl, by linarith [hqp_n, hd_pos]⟩
    rwa [hp_eq, hρ_fr p hp] at h
  have hρq_up : 0 ≤ ρ m₀ + (C_ρ / 2) * q_n ^ 2 := by
    have hq_eq : m₀ + q_n • e = q := by rw [← hq_diff]; abel
    have h := hupper_line q_n ⟨by linarith [hqp_n, hd_pos], le_rfl⟩
    rwa [hq_eq, hρ_fr q hq] at h
  have hpn_neg : 0 < -p_n := by simp only [p_n]; nlinarith [ht₀_ioo.1, hd_pos]
  have hqn_pos : 0 < q_n := by simp only [q_n]; nlinarith [ht₀_ioo.2, hd_pos]
  have hpn_le_d : -p_n ≤ d := by simp only [p_n]; nlinarith [ht₀_ioo.2, hd_pos]
  have hqn_le_d : q_n ≤ d := by simp only [q_n]; nlinarith [ht₀_ioo.1, hd_pos]
  have hρm₀_ge : -(C_ρ / 2) * d ^ 2 ≤ ρ m₀ := by
    have h1 : p_n ^ 2 ≤ d ^ 2 := by nlinarith
    nlinarith
  have hcs_pn : c_s * d ≤ -p_n := by
    have hsq : (c_s * d) ^ 2 ≤ (-p_n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (c_ρ / 8) * d ^ 2 ≤ (C_ρ / 2) * p_n ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / C_ρ by positivity)
      have hL : 2 / C_ρ * (c_ρ / 8 * d ^ 2) = c_ρ / (4 * C_ρ) * d ^ 2 := by
        field_simp [hC_ρ.ne']; ring
      have hR : 2 / C_ρ * (C_ρ / 2 * p_n ^ 2) = (-p_n) ^ 2 := by
        rw [neg_sq]; field_simp [hC_ρ.ne']
      linarith
    nlinarith [show 0 ≤ c_s * d by positivity]
  have hcs_qn : c_s * d ≤ q_n := by
    have hsq : (c_s * d) ^ 2 ≤ q_n ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (c_ρ / 8) * d ^ 2 ≤ (C_ρ / 2) * q_n ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / C_ρ by positivity)
      have hL : 2 / C_ρ * (c_ρ / 8 * d ^ 2) = c_ρ / (4 * C_ρ) * d ^ 2 := by
        field_simp [hC_ρ.ne']; ring
      have hR : 2 / C_ρ * (C_ρ / 2 * q_n ^ 2) = q_n ^ 2 := by field_simp [hC_ρ.ne']
      linarith
    nlinarith [show 0 ≤ c_s * d by positivity]
  -- Transversality at `p` and `q` from `hρ_sep`.
  have hgrad_p : ⟪∇ ρ p, e⟫_ℝ ≤ -(c_ρ * c_s / 2) * d := by
    have h1 := hρ_sep p hp_cl m₀ hm₀_cl
    have hm₀p : m₀ - p = (-p_n) • e := by rw [← neg_sub p m₀, hp_diff, neg_smul]
    rw [hρ_fr p hp, hm₀p, real_inner_smul_right, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg hpn_neg.le] at h1
    nlinarith [mul_le_mul_of_nonneg_left hcs_pn (show 0 ≤ c_ρ / 2 by positivity)]
  have hgrad_q : (c_ρ * c_s / 2) * d ≤ ⟪∇ ρ q, e⟫_ℝ := by
    have h1 := hρ_sep q hq_cl m₀ hm₀_cl
    have hm₀q : m₀ - q = (-q_n) • e := by rw [← neg_sub q m₀, hq_diff, neg_smul]
    rw [hρ_fr q hq, hm₀q, real_inner_smul_right, norm_smul, he_norm, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos hqn_pos] at h1
    nlinarith [mul_le_mul_of_nonneg_left hcs_qn (show 0 ≤ c_ρ / 2 by positivity)]
  -- Chord concavity bound: for `s ∈ [p_n, q_n]`, `ρ(m₀ + s • e) ≤ -(c_ρ/2) (s - p_n)(q_n - s)`.
  have hchord : ∀ s ∈ Icc p_n q_n,
      m₀ + s • e ∈ closure Ω ∧ ρ (m₀ + s • e) ≤ -(c_ρ / 2) * (s - p_n) * (q_n - s) := by
    intro s hs
    let α : ℝ := (q_n - s) / d
    let β : ℝ := (s - p_n) / d
    have hα : 0 ≤ α := div_nonneg (by linarith [hs.2]) hd_pos.le
    have hβ : 0 ≤ β := div_nonneg (by linarith [hs.1]) hd_pos.le
    have hαβ : α + β = 1 := by
      simp only [α, β, ← add_div]; rw [show q_n - s + (s - p_n) = d by linarith [hqp_n]]
      exact div_self hd_pos.ne'
    have hcomb : m₀ + s • e = α • p + β • q := by
      have hp_eq : p = m₀ + p_n • e := by rw [← hp_diff]; abel
      have hq_eq : q = m₀ + q_n • e := by rw [← hq_diff]; abel
      have h1 : α • m₀ + β • m₀ = m₀ := by rw [← add_smul, hαβ, one_smul]
      have h2 : α * p_n + β * q_n = s := by
        simp only [α, β]
        have : (q_n - s) * p_n + (s - p_n) * q_n = s * d := by rw [← hqp_n]; ring
        calc (q_n - s) / d * p_n + (s - p_n) / d * q_n
            = ((q_n - s) * p_n + (s - p_n) * q_n) / d := by ring
          _ = s * d / d := by rw [this]
          _ = s := mul_div_cancel_right₀ s hd_pos.ne'
      calc m₀ + s • e = (α • m₀ + β • m₀) + (α * p_n + β * q_n) • e := by rw [h1, h2]
        _ = (α • m₀ + β • m₀) + ((α * p_n) • e + (β * q_n) • e) := by rw [add_smul]
        _ = (α • m₀ + β • m₀) + (α • (p_n • e) + β • (q_n • e)) := by
            rw [mul_smul α p_n e, mul_smul β q_n e]
        _ = (α • m₀ + α • (p_n • e)) + (β • m₀ + β • (q_n • e)) := by abel
        _ = α • (m₀ + p_n • e) + β • (m₀ + q_n • e) := by rw [← smul_add, ← smul_add]
        _ = α • p + β • q := by rw [← hp_eq, ← hq_eq]
    have hcl_s : m₀ + s • e ∈ closure Ω := hcomb ▸ hcl_conv hp_cl hq_cl hα hβ hαβ
    refine ⟨hcl_s, ?_⟩
    set y := m₀ + s • e
    have h1 := hρ_sep y hcl_s p hp_cl
    have h2 := hρ_sep y hcl_s q hq_cl
    have hyp : p - y = (p_n - s) • e := by
      have hp_eq : p = m₀ + p_n • e := by rw [← hp_diff]; abel
      rw [hp_eq, sub_smul]; simp only [y]; abel
    have hyq : q - y = (q_n - s) • e := by
      have hq_eq : q = m₀ + q_n • e := by rw [← hq_diff]; abel
      rw [hq_eq, sub_smul]; simp only [y]; abel
    have hlin : α * ⟪∇ ρ y, p - y⟫_ℝ + β * ⟪∇ ρ y, q - y⟫_ℝ = 0 := by
      rw [hyp, hyq, real_inner_smul_right (∇ ρ y) e (p_n - s),
        real_inner_smul_right (∇ ρ y) e (q_n - s)]
      have h0 : α * (p_n - s) + β * (q_n - s) = 0 := by simp only [α, β]; ring
      calc α * ((p_n - s) * ⟪∇ ρ y, e⟫_ℝ) + β * ((q_n - s) * ⟪∇ ρ y, e⟫_ℝ)
          = (α * (p_n - s) + β * (q_n - s)) * ⟪∇ ρ y, e⟫_ℝ := by ring
        _ = 0 := by rw [h0, zero_mul]
    have hnp : ‖p - y‖ ^ 2 = (s - p_n) ^ 2 := by
      rw [hyp, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]; ring
    have hnq : ‖q - y‖ ^ 2 = (q_n - s) ^ 2 := by
      rw [hyq, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hρ_fr p hp, hnp] at h1
    rw [hρ_fr q hq, hnq] at h2
    have hcomb_ineq := add_le_add (mul_le_mul_of_nonneg_left h1 hα)
      (mul_le_mul_of_nonneg_left h2 hβ)
    have hρy : α * ρ y + β * ρ y = ρ y := by rw [← add_mul, hαβ, one_mul]
    have hquad : α * ((c_ρ / 2) * (s - p_n) ^ 2) + β * ((c_ρ / 2) * (q_n - s) ^ 2) =
        (c_ρ / 2) * (s - p_n) * (q_n - s) := by
      simp only [α, β]
      have : (q_n - s) * (s - p_n) ^ 2 + (s - p_n) * (q_n - s) ^ 2 =
          (s - p_n) * (q_n - s) * d := by rw [← hqp_n]; ring
      calc (q_n - s) / d * (c_ρ / 2 * (s - p_n) ^ 2) +
            (s - p_n) / d * (c_ρ / 2 * (q_n - s) ^ 2)
          = c_ρ / 2 * (((q_n - s) * (s - p_n) ^ 2 + (s - p_n) * (q_n - s) ^ 2) / d) := by ring
        _ = c_ρ / 2 * ((s - p_n) * (q_n - s) * d / d) := by rw [this]
        _ = (c_ρ / 2) * (s - p_n) * (q_n - s) := by rw [mul_div_cancel_right₀ _ hd_pos.ne']; ring
    linarith
  exact ⟨m₀, p_n, q_n, hm₀_Ω, he_norm, hp_diff, hq_diff, hqp_n, hgrad_e0,
    hρm₀_ge, hρm₀_le, hcs_pn, hpn_le_d, hcs_qn, hqn_le_d, hgrad_p, hgrad_q, hchord⟩

end ChordGeometry

end TauCeti.PDE

