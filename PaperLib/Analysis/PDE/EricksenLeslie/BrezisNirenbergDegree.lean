module

public import PaperLib.Analysis.PDE.EricksenLeslie.SphericalPoincareVMO

import TauCeti.MeasureTheory.Function.AreaFormula.Degree

/-!
# Brezis–Nirenberg $H^1(\mathbb{S}^2; \mathbb{S}^2)$ Degree Quantization

Direct proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Schoen–Uhlenbeck / Brezis–Nirenberg degree quantization theorem on $H^1(\mathbb{S}^2;
\mathbb{S}^2)$: every Sobolev sphere map $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$ satisfies
$\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$ for a unique integer $q \in \mathbb{Z}$.

## Main results

- `PaperLib.EricksenLeslie.smooth_sphereJacobianIntegral_quantization`: integer quantization of the
  pullback Jacobian integral for $C^1$ sphere maps via the 3D shell area-formula degree theorem.
- `PaperLib.EricksenLeslie.brezisNirenberg_sphereH1_degree_proof`: full Brezis–Nirenberg
  $H^1(\mathbb{S}^2; \mathbb{S}^2)$ degree quantization theorem under standard Lean axioms.

## References

- H. Brezis & L. Nirenberg, *Degree theory and BMO; part I: Compact manifolds without
  boundaries*, Selecta Math. (N.S.) **1** (1995), no. 2, 197–263, doi:10.1007/bf01671566.
- F. H. Lin & C. Y. Wang, *The Analysis of Harmonic Maps and Their Heat Flows*, World Scientific,
  2008, doi:10.1142/6679.
- R. Schoen & K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. **18** (1983), no. 2, 253–268, doi:10.4310/jdg/1214437663.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff

private noncomputable abbrev S2 := Metric.sphere (0 : Vec3) 1

private noncomputable abbrev W0 : Set Vec3 := ({(0 : Vec3)}ᶜ : Set Vec3)

/-! ### Part 1: Smooth $C^1(\mathbb{S}^2; \mathbb{S}^2)$ degree quantization -/

private noncomputable def shellOpen : TopologicalSpace.Opens Vec3 :=
  ⟨{x : Vec3 | (1 / 2 : ℝ) < ‖x‖} ∩ {x : Vec3 | ‖x‖ < 2},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

private lemma mem_shellOpen_iff {x : Vec3} :
    x ∈ (shellOpen : Set Vec3) ↔ (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2 := Iff.rfl

private lemma shellOpen_subset_W0 : (shellOpen : Set Vec3) ⊆ W0 := by
  intro x hx h0
  rw [mem_shellOpen_iff, h0] at hx
  have h1 : (1 / 2 : ℝ) < ‖(0 : Vec3)‖ := hx.1
  norm_num at h1

private instance instPreconnectedSpaceShellOpen : PreconnectedSpace shellOpen := by
  change PreconnectedSpace (shellOpen : Set Vec3)
  rw [← isPreconnected_iff_preconnectedSpace]
  have hS2 : IsPreconnected (Set.univ : Set S2) := by
    have hrank : 1 < Module.rank ℝ Vec3 := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      norm_num
    exact @isPreconnected_univ S2 _
      (isPreconnected_iff_preconnectedSpace.mp
        (isConnected_sphere hrank (0 : Vec3) zero_le_one).isPreconnected)
  have hIoo : IsPreconnected (Set.Ioo (1 / 2 : ℝ) 2) := (convex_Ioo _ _).isPreconnected
  have hprod : IsPreconnected ((Set.univ : Set S2) ×ˢ Set.Ioo (1 / 2 : ℝ) 2) :=
    hS2.prod hIoo
  have hcont : Continuous (fun p : S2 × ℝ ↦ p.2 • p.1.1) :=
    continuous_snd.smul (continuous_subtype_val.comp continuous_fst)
  have himg : (fun p : S2 × ℝ ↦ p.2 • p.1.1) '' ((Set.univ : Set S2) ×ˢ Set.Ioo (1 / 2 : ℝ) 2) =
      (shellOpen : Set Vec3) := by
    ext x
    constructor
    · rintro ⟨⟨z, r⟩, ⟨-, hr1, hr2⟩, rfl⟩
      have hr0 : 0 < r := by linarith
      have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      rw [mem_shellOpen_iff, norm_smul, Real.norm_of_nonneg hr0.le, hz, mul_one]
      exact ⟨hr1, hr2⟩
    · intro hx
      rw [mem_shellOpen_iff] at hx
      have hr0 : 0 < ‖x‖ := by linarith [hx.1]
      refine ⟨(⟨‖x‖⁻¹ • x, ?_⟩, ‖x‖), ⟨trivial, hx.1, hx.2⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
          inv_mul_cancel₀ hr0.ne']
      · simp [smul_smul, mul_inv_cancel₀ hr0.ne']
  rw [← himg]
  exact hprod.image _ hcont.continuousOn

private lemma det_fin3_eq_jac (z d G0 G1 G2 : Vec3)
    (hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1)
    (htan : ∀ α : Fin 3, z 0 * G0 α + z 1 * G1 α + z 2 * G2 α = 0) :
    (Matrix.of fun α k : Fin 3 ↦
      z k * d α + match k with | 0 => G0 α | 1 => G1 α | 2 => G2 α).det =
    ⟪d, z 0 • crossProd3 G1 G2 + z 1 • crossProd3 G2 G0 + z 2 • crossProd3 G0 G1⟫ := by
  rw [Matrix.det_fin_three, PiLp.inner_apply]
  simp only [Matrix.of_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossProd3_apply_zero, crossProd3_apply_one,
    crossProd3_apply_two]
  have h0 := htan 0
  have h1 := htan 1
  have h2 := htan 2
  have hdetG :
      G0 0 * (G1 1 * G2 2 - G1 2 * G2 1) - G1 0 * (G0 1 * G2 2 - G0 2 * G2 1) +
        G2 0 * (G0 1 * G1 2 - G0 2 * G1 1) = 0 := by
    have hz0 : z 0 * (G0 0 * (G1 1 * G2 2 - G1 2 * G2 1) -
        G1 0 * (G0 1 * G2 2 - G0 2 * G2 1) + G2 0 * (G0 1 * G1 2 - G0 2 * G1 1)) = 0 := by
      linear_combination (G1 1 * G2 2 - G1 2 * G2 1) * h0 - (G1 0 * G2 2 - G2 0 * G1 2) * h1 +
        (G1 0 * G2 1 - G2 0 * G1 1) * h2
    have hz1 : z 1 * (G0 0 * (G1 1 * G2 2 - G1 2 * G2 1) -
        G1 0 * (G0 1 * G2 2 - G0 2 * G2 1) + G2 0 * (G0 1 * G1 2 - G0 2 * G1 1)) = 0 := by
      linear_combination -(G0 1 * G2 2 - G0 2 * G2 1) * h0 + (G0 0 * G2 2 - G2 0 * G0 2) * h1 -
        (G0 0 * G2 1 - G2 0 * G0 1) * h2
    have hz2 : z 2 * (G0 0 * (G1 1 * G2 2 - G1 2 * G2 1) -
        G1 0 * (G0 1 * G2 2 - G0 2 * G2 1) + G2 0 * (G0 1 * G1 2 - G0 2 * G1 1)) = 0 := by
      linear_combination (G0 1 * G1 2 - G0 2 * G1 1) * h0 - (G0 0 * G1 2 - G1 0 * G0 2) * h1 +
        (G0 0 * G1 1 - G1 0 * G0 1) * h2
    linear_combination z 0 * hz0 + z 1 * hz1 + z 2 * hz2 -
      (G0 0 * (G1 1 * G2 2 - G1 2 * G2 1) - G1 0 * (G0 1 * G2 2 - G0 2 * G2 1) +
        G2 0 * (G0 1 * G1 2 - G0 2 * G1 1)) * hz
  linear_combination hdetG

private lemma hasFDerivAt_radialExt {d : Vec3 → Vec3} (hd_cd : ContDiffOn ℝ 1 d W0)
    {x : Vec3} (hx : x ≠ 0) :
    let z := ‖x‖⁻¹ • x
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖ • d (‖y‖⁻¹ • y))
      (((innerSL ℝ z).smulRight (d z)) +
        (fderiv ℝ d z).comp (ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ z).smulRight z)) x := by
  intro z
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := hr.ne'
  have hz_norm : ‖z‖ = 1 := by
    simp only [z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr_ne]
  have hz_mem : z ∈ W0 := sphere_subset_compl_zero (mem_sphere_zero_iff_norm.mpr hz_norm)
  have hnorm : HasFDerivAt (fun y : Vec3 ↦ ‖y‖) (innerSL ℝ z) x := by
    have hsq : HasFDerivAt (fun y : Vec3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      refine ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    have hsqrt : HasFDerivAt (fun y : Vec3 ↦ √(‖y‖ ^ 2))
        ((1 / (2 * √(‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x)) x :=
      (Real.hasDerivAt_sqrt (sq_pos_of_pos hr).ne').comp_hasFDerivAt x hsq
    have heq : (fun y : Vec3 ↦ √(‖y‖ ^ 2)) = (fun y : Vec3 ↦ ‖y‖) :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [heq] at hsqrt
    refine hsqrt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [z, innerSL_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left,
      Real.sqrt_sq hr.le]
    field_simp [hr_ne]
  have hinv : HasFDerivAt (fun y : Vec3 ↦ ‖y‖⁻¹) (-(‖x‖ ^ 2)⁻¹ • innerSL ℝ z) x :=
    (hasDerivAt_inv hr_ne).comp_hasFDerivAt x hnorm
  have hproj : HasFDerivAt (fun y : Vec3 ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ z).smulRight z)) x := by
    have hsm : HasFDerivAt (fun y : Vec3 ↦ ‖y‖⁻¹ • y)
        (‖x‖⁻¹ • ContinuousLinearMap.id ℝ Vec3 + (-(‖x‖ ^ 2)⁻¹ • innerSL ℝ z).smulRight x) x :=
      HasFDerivAt.smul hinv (hasFDerivAt_id (𝕜 := ℝ) x)
    refine hsm.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    change ‖x‖⁻¹ • v + (-(‖x‖ ^ 2)⁻¹ * ⟪z, v⟫) • x = ‖x‖⁻¹ • (v - ⟪z, v⟫ • z)
    simp only [z, sub_eq_add_neg, smul_add, smul_neg, smul_smul, neg_mul, neg_smul]
    congr 2
    congr 1
    ring
  have hd_at : HasFDerivAt d (fderiv ℝ d z) z :=
    ((hd_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz_mem)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ d (‖y‖⁻¹ • y))
      ((fderiv ℝ d z).comp
        (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ z).smulRight z))) x :=
    hd_at.comp x hproj
  have hprod : HasFDerivAt (fun y : Vec3 ↦ ‖y‖ • d (‖y‖⁻¹ • y))
      (‖x‖ • ((fderiv ℝ d z).comp
          (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ z).smulRight z))) +
        (innerSL ℝ z).smulRight (d z)) x :=
    HasFDerivAt.smul hnorm hcomp
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  change ‖x‖ • fderiv ℝ d z (‖x‖⁻¹ • (v - ⟪z, v⟫ • z)) + ⟪z, v⟫ • d z =
    ⟪z, v⟫ • d z + fderiv ℝ d z (v - ⟪z, v⟫ • z)
  rw [map_smul, smul_smul, mul_inv_cancel₀ hr_ne, one_smul, add_comm]

private lemma fderiv_radialExt_det {d : Vec3 → Vec3} (hd_cd : ContDiffOn ℝ 1 d W0)
    {x : Vec3} (hx : x ≠ 0) :
    let z := ‖x‖⁻¹ • x
    (fderiv ℝ (fun y : Vec3 ↦ ‖y‖ • d (‖y‖⁻¹ • y)) x).det =
      ⟪d z, z 0 • crossProd3 (sphereVecGrad 1 d z) (sphereVecGrad 2 d z) +
        z 1 • crossProd3 (sphereVecGrad 2 d z) (sphereVecGrad 0 d z) +
        z 2 • crossProd3 (sphereVecGrad 0 d z) (sphereVecGrad 1 d z)⟫ := by
  intro z
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz_norm : ‖z‖ = 1 := by
    simp only [z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hz_sph : z ∈ S2 := mem_sphere_zero_iff_norm.mpr hz_norm
  have hz_mem : z ∈ W0 := sphere_subset_compl_zero hz_sph
  have hfd := hasFDerivAt_radialExt hd_cd hx
  rw [hfd.fderiv]
  set L : Vec3 →L[ℝ] Vec3 :=
    (innerSL ℝ z).smulRight (d z) +
      (fderiv ℝ d z).comp (ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ z).smulRight z)
  have hd_diff : DifferentiableAt ℝ d z :=
    (hd_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz_mem)).differentiableAt
      one_ne_zero
  have hL_basis : ∀ k α : Fin 3,
      L (EuclideanSpace.single k (1 : ℝ)) α = z k * d z α + sphereVecGrad k d z α := by
    intro k α
    have hinner : ⟪z, EuclideanSpace.single k (1 : ℝ)⟫ = z k := by
      rw [PiLp.inner_apply]; simp
    have hproj_diff : HasFDerivAt (fun y : Vec3 ↦ d y α)
        ((EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ d z)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp z hd_diff.hasFDerivAt
    have hcpd : ∀ j : Fin 3, coordPartialDeriv j (fun y ↦ d y α) z =
        (fderiv ℝ d z (EuclideanSpace.single j (1 : ℝ))) α := fun j ↦ by
      rw [coordPartialDeriv_apply, hproj_diff.fderiv]
      rfl
    have hfd_z : (fderiv ℝ d z z) α =
        ∑ j : Fin 3, z j * (fderiv ℝ d z (EuclideanSpace.single j (1 : ℝ))) α := by
      have hz_sum : z = ∑ j : Fin 3, z j • EuclideanSpace.single j (1 : ℝ) := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]
      have hmap : fderiv ℝ d z z =
          ∑ j : Fin 3, z j • fderiv ℝ d z (EuclideanSpace.single j (1 : ℝ)) := by
        calc fderiv ℝ d z z
            = fderiv ℝ d z (∑ j : Fin 3, z j • EuclideanSpace.single j (1 : ℝ)) := by
              rw [← hz_sum]
          _ = ∑ j : Fin 3, z j • fderiv ℝ d z (EuclideanSpace.single j (1 : ℝ)) := by
              rw [map_sum]; simp_rw [map_smul]
      rw [hmap]
      simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsvg : sphereVecGrad k d z α =
        (fderiv ℝ d z (EuclideanSpace.single k (1 : ℝ) - z k • z)) α := by
      rw [sphereVecGrad_apply, sphereGrad_apply, map_sub, map_smul]
      change coordPartialDeriv k (fun y ↦ d y α) z -
          (∑ j : Fin 3, coordPartialDeriv j (fun y ↦ d y α) z * z j) * z k =
        (fderiv ℝ d z (EuclideanSpace.single k (1 : ℝ))) α - z k * (fderiv ℝ d z z) α
      rw [hfd_z]
      simp only [hcpd, Fin.sum_univ_three]
      ring
    simp only [L, add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, hinner, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsvg]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : L.det = (LinearMap.toMatrix b b L.toLinearMap).det :=
    (LinearMap.det_toMatrix b L.toLinearMap).symm
  rw [hdet]
  have hmat : LinearMap.toMatrix b b L.toLinearMap =
      Matrix.of (fun α k : Fin 3 ↦
        z k * d z α + match k with
          | 0 => sphereVecGrad 0 d z α
          | 1 => sphereVecGrad 1 d z α
          | 2 => sphereVecGrad 2 d z α) := by
    ext α k
    rw [LinearMap.toMatrix_apply, Matrix.of_apply]
    have hb : b k = EuclideanSpace.single k (1 : ℝ) := by
      ext j; simp [b, EuclideanSpace.basisFun_apply]
    have hrepr : ∀ v : Vec3, b.repr v α = v α := fun _ ↦ rfl
    rw [hrepr, ContinuousLinearMap.coe_coe, hb, hL_basis k α]
    fin_cases k <;> rfl
  rw [hmat]
  refine det_fin3_eq_jac z (d z) (sphereVecGrad 0 d z) (sphereVecGrad 1 d z) (sphereVecGrad 2 d z)
    ((mem_sphere_zero_one_three_iff z).mp hz_sph) (fun α ↦ ?_)
  have htan := sphereGrad_inner_self (fun y ↦ d y α) hz_sph
  rw [PiLp.inner_apply] at htan
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at htan
  simp only [sphereVecGrad_apply]
  linarith

/-- **Smooth spherical degree quantization** via the three-dimensional area-formula Brouwer degree
on the spherical shell $\{x \in \mathbb{R}^3 : \frac{1}{2} < \|x\| < 2\}$: every $C^1$ map
$d : \mathbb{R}^3 \setminus \{0\} \to \mathbb{R}^3$ mapping $\mathbb{S}^2$ into $\mathbb{S}^2$
satisfies $\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$ for some integer $q \in \mathbb{Z}$. -/
theorem smooth_sphereJacobianIntegral_quantization {d : Vec3 → Vec3}
    (hd_cd : ContDiffOn ℝ 1 d ({(0 : Vec3)}ᶜ : Set Vec3))
    (hd_norm : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖d z‖ = 1) :
    ∃ q : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ) := by
  let φ : Vec3 → Vec3 := fun x ↦ ‖x‖ • d (‖x‖⁻¹ • x)
  have hφ_norm : ∀ x ∈ (shellOpen : Set Vec3), ‖φ x‖ = ‖x‖ := fun x hx ↦ by
    rw [mem_shellOpen_iff] at hx
    have hr : 0 < ‖x‖ := lt_trans (by norm_num) hx.1
    have hz : ‖x‖⁻¹ • x ∈ S2 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_cancel₀ hr.ne']
    simp only [φ, norm_smul, norm_norm, hd_norm _ hz, mul_one]
  have hφ_maps : ∀ x ∈ (shellOpen : Set Vec3), φ x ∈ (shellOpen : Set Vec3) := fun x hx ↦ by
    rw [mem_shellOpen_iff, hφ_norm x hx]
    exact mem_shellOpen_iff.mp hx
  have hφ_cd : ContDiffOn ℝ 1 φ shellOpen := by
    have hnorm_cd : ContDiffOn ℝ 1 (fun x : Vec3 ↦ ‖x‖) shellOpen := fun x hx ↦
      (contDiffAt_norm (𝕜 := ℝ) (shellOpen_subset_W0 hx)).contDiffWithinAt
    have hinv_cd : ContDiffOn ℝ 1 (fun x : Vec3 ↦ ‖x‖⁻¹) shellOpen :=
      hnorm_cd.inv fun x hx ↦ norm_ne_zero_iff.mpr (shellOpen_subset_W0 hx)
    have hunit_cd : ContDiffOn ℝ 1 (fun x : Vec3 ↦ ‖x‖⁻¹ • x) shellOpen :=
      hinv_cd.smul contDiffOn_id
    have hunit_maps : MapsTo (fun x : Vec3 ↦ ‖x‖⁻¹ • x) shellOpen W0 := fun x hx ↦ by
      have hr : 0 < ‖x‖ := lt_trans (by norm_num) (mem_shellOpen_iff.mp hx).1
      exact sphere_subset_compl_zero (by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_cancel₀ hr.ne'])
    exact hnorm_cd.smul (hd_cd.comp hunit_cd hunit_maps)
  let f : C(shellOpen, shellOpen) :=
    ⟨fun x ↦ ⟨φ x.1, hφ_maps x.1 x.2⟩,
      Continuous.subtype_mk
        (hφ_cd.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2) _⟩
  have hf_proper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨f.continuous, fun K hK ↦ ?_⟩
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    have hK_val : IsCompact (Subtype.val '' K : Set Vec3) := hK.image continuous_subtype_val
    obtain ⟨x_min, hx_min, hmin⟩ :=
      hK_val.exists_isMinOn (hKne.image _) continuous_norm.continuousOn
    obtain ⟨x_max, hx_max, hmax⟩ :=
      hK_val.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
    rcases hx_min with ⟨y_min, -, rfl⟩
    rcases hx_max with ⟨y_max, -, rfl⟩
    set S : Set Vec3 := {x : Vec3 | ‖y_min.1‖ ≤ ‖x‖} ∩ {x : Vec3 | ‖x‖ ≤ ‖y_max.1‖}
    have hS_closed : IsClosed S :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : Vec3) ‖y_max.1‖).of_isClosed_subset hS_closed fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hS_sub : S ⊆ (shellOpen : Set Vec3) := fun x hx ↦
      mem_shellOpen_iff.mpr ⟨lt_of_lt_of_le (mem_shellOpen_iff.mp y_min.2).1 hx.1,
        lt_of_le_of_lt hx.2 (mem_shellOpen_iff.mp y_max.2).2⟩
    have hpre_closed : IsClosed (f ⁻¹' K) := hK.isClosed.preimage f.continuous
    have hpre_sub : f ⁻¹' K ⊆ Subtype.val ⁻¹' S := fun x hx ↦ by
      have hfx : (f x).1 ∈ Subtype.val '' K := ⟨f x, hx, rfl⟩
      have h1 : ‖y_min.1‖ ≤ ‖φ x.1‖ := hmin hfx
      have h2 : ‖φ x.1‖ ≤ ‖y_max.1‖ := hmax hfx
      rw [hφ_norm x.1 x.2] at h1 h2
      exact ⟨h1, h2⟩
    have hS_sub_compact : IsCompact (Subtype.val ⁻¹' S : Set shellOpen) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hS_sub hx⟩, rfl⟩]
      exact hS_compact
    exact hS_sub_compact.of_isClosed_subset hpre_closed hpre_sub
  let ρ : ℝ → ℝ := fun r ↦ max 0 (1 / 4 - |r - 1|)
  let g : Vec3 → ℝ := fun x ↦ ρ ‖x‖
  have hρ_cont : Continuous ρ :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hg_cont : Continuous g := hρ_cont.comp continuous_norm
  have htsupp_sub : tsupport g ⊆ {x : Vec3 | (3 / 4 : ℝ) ≤ ‖x‖} ∩ {x : Vec3 | ‖x‖ ≤ 5 / 4} := by
    have hcl : IsClosed ({x : Vec3 | (3 / 4 : ℝ) ≤ ‖x‖} ∩ {x : Vec3 | ‖x‖ ≤ 5 / 4}) :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine closure_minimal (fun x hx ↦ ?_) hcl
    by_contra hnot
    apply hx
    have hge : (1 / 4 : ℝ) ≤ |‖x‖ - 1| := by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp only [g, ρ, max_eq_left_iff]; linarith
  have hg_compact : HasCompactSupport g :=
    (isCompact_closedBall (0 : Vec3) (5 / 4 : ℝ)).of_isClosed_subset (isClosed_tsupport g)
      (htsupp_sub.trans fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hg_sub : tsupport g ⊆ (shellOpen : Set Vec3) := htsupp_sub.trans fun x hx ↦ by
    have h1 : (3 / 4 : ℝ) ≤ ‖x‖ := hx.1
    have h2 : ‖x‖ ≤ 5 / 4 := hx.2
    exact mem_shellOpen_iff.mpr ⟨by linarith, by linarith⟩
  have hfin : Module.finrank ℝ Vec3 = 3 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := Vec3)
    (E := Vec3) hfin
  have hdeg := o.integral_det_fderiv_smul_comp_eq_degree_comap_smul_integral hfin (U := shellOpen)
    (V := shellOpen) hf_proper (φ := φ) (fun _ ↦ rfl) hφ_cd hg_cont hg_compact hg_sub
  set q : ℤ :=
    (o.comap shellOpen.isOpenEmbedding').degree (o.comap shellOpen.isOpenEmbedding') hfin f
  set Iρ : ℝ := ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ρ r
  have hIρ_pos : 0 < Iρ := by
    have hρ_nn : ∀ r : ℝ, 0 ≤ r ^ 2 * ρ r := fun r ↦ mul_nonneg (sq_nonneg r) (le_max_left _ _)
    have hρ_cont_mul : Continuous (fun r : ℝ ↦ r ^ 2 * ρ r) := (continuous_pow 2).mul hρ_cont
    have hρ_supp : HasCompactSupport (fun r : ℝ ↦ r ^ 2 * ρ r) := by
      refine (isCompact_Icc (a := (0 : ℝ)) (b := 2)).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun r hr ↦ ?_) isClosed_Icc)
      by_contra hnot
      apply hr
      have h0 : ρ r = 0 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        simp only [ρ, max_eq_left_iff]
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      simp [h0]
    have hρ_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 * ρ r) (Set.Ioi (0 : ℝ)) volume :=
      (hρ_cont_mul.integrable_of_hasCompactSupport hρ_supp).integrableOn
    have hsub : Set.Icc (7 / 8 : ℝ) (9 / 8) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) hr.1)
    have hle : (∫ r in Set.Icc (7 / 8 : ℝ) (9 / 8), r ^ 2 * ρ r) ≤ Iρ :=
      setIntegral_mono_set hρ_int (.of_forall hρ_nn) (.of_forall hsub)
    have hlb : ∀ r ∈ Set.Icc (7 / 8 : ℝ) (9 / 8), (1 / 16 : ℝ) ≤ r ^ 2 * ρ r := fun r hr ↦ by
      have h1 : |r - 1| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
      have h2 : (1 / 8 : ℝ) ≤ ρ r := le_trans (by linarith) (le_max_right 0 _)
      have h3 : (1 / 2 : ℝ) ≤ r ^ 2 := by nlinarith [hr.1]
      nlinarith
    have hlow : (1 / 16 : ℝ) * (1 / 4 : ℝ) ≤ ∫ r in Set.Icc (7 / 8 : ℝ) (9 / 8), r ^ 2 * ρ r := by
      have hci : IntegrableOn (fun _ : ℝ ↦ (1 / 16 : ℝ)) (Set.Icc (7 / 8 : ℝ) (9 / 8)) volume :=
        integrableOn_const (by simp)
      have hmon := setIntegral_mono_on hci (hρ_int.mono_set hsub) measurableSet_Icc hlb
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)] at hmon
      linarith
    linarith
  have hg_int : Integrable g (volume : Measure Vec3) :=
    hg_cont.integrable_of_hasCompactSupport hg_compact
  have hrhs : (∫ y : Vec3, g y) = 4 * Real.pi * Iρ := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi g hg_int, ← sphereMeasure2_def, hfin]
    have hinner : ∀ u : S2, (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • g (r • u.1)) = Iρ := fun u ↦ by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simp only [g, smul_eq_mul, norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.mp hr).le, hu, mul_one]
    simp_rw [hinner]
    exact integral_sphereMeasure2_const Iρ
  set jac : Vec3 → ℝ := fun z ↦
    ⟪d z, z 0 • crossProd3 (sphereVecGrad 1 d z) (sphereVecGrad 2 d z) +
      z 1 • crossProd3 (sphereVecGrad 2 d z) (sphereVecGrad 0 d z) +
      z 2 • crossProd3 (sphereVecGrad 0 d z) (sphereVecGrad 1 d z)⟫
  have hjac_cont : Continuous (fun z : S2 ↦ jac z.1) := by
    have hd_c : Continuous (fun z : S2 ↦ d z.1) :=
      hd_cd.continuousOn.comp_continuous continuous_subtype_val fun z ↦ sphere_subset_compl_zero z.2
    have hsvg_c : ∀ i : Fin 3, Continuous (fun z : S2 ↦ sphereVecGrad i d z.1) := fun i ↦ by
      simp_rw [sphereVecGrad_def]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
      exact continuous_sphereGrad_on_sphere isClosed_singleton.isOpen_compl sphere_subset_compl_zero
        ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hd_cd (mapsTo_univ _ _)) i
    have hcp_c : Continuous (fun p : Vec3 × Vec3 ↦ crossProd3 p.1 p.2) := by
      have p1 : ∀ k : Fin 3, Continuous (fun p : Vec3 × Vec3 ↦ p.1 k) := fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst
      have p2 : ∀ k : Fin 3, Continuous (fun p : Vec3 × Vec3 ↦ p.2 k) := fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
      simp_rw [crossProd3_def]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
      fin_cases α
      · exact ((p1 1).mul (p2 2)).sub ((p1 2).mul (p2 1))
      · exact ((p1 2).mul (p2 0)).sub ((p1 0).mul (p2 2))
      · exact ((p1 0).mul (p2 1)).sub ((p1 1).mul (p2 0))
    have hc : ∀ i : Fin 3, Continuous (fun z : S2 ↦ z.1 i) := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    exact hd_c.inner
      ((((hc 0).smul (hcp_c.comp ((hsvg_c 1).prodMk (hsvg_c 2)))).add
        ((hc 1).smul (hcp_c.comp ((hsvg_c 2).prodMk (hsvg_c 0))))).add
        ((hc 2).smul (hcp_c.comp ((hsvg_c 0).prodMk (hsvg_c 1)))))
  let hfun : Vec3 → ℝ := fun x ↦ if hx : x = 0 then 0 else jac (‖x‖⁻¹ • x) * g x
  have hhfun_cont : Continuous hfun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : hfun =ᶠ[𝓝 (0 : Vec3)] 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : Vec3) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        by_cases hy0 : y = 0
        · simp [hfun, hy0]
        · have hg0 : g y = 0 := by
            simp only [g, ρ, max_eq_left_iff]
            rw [abs_of_neg (by linarith)]; linarith
          simp [hfun, hy0, hg0]
      exact continuousAt_const.congr hev.symm
    · have hW0 : W0 ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hx
      let projS2 : W0 → S2 := fun y ↦ ⟨‖y.1‖⁻¹ • y.1, by
        have hr : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_cancel₀ hr.ne']⟩
      have hproj_cont : Continuous projS2 :=
        Continuous.subtype_mk
          ((continuous_subtype_val.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.2).smul
            continuous_subtype_val) _
      have hjac_at : ContinuousAt (fun y : Vec3 ↦ if hy : y = 0 then 0 else jac (‖y‖⁻¹ • y)) x := by
        have hcomp : Continuous (fun y : W0 ↦ jac (projS2 y).1) := hjac_cont.comp hproj_cont
        have heq : ∀ y : W0, (if hy : y.1 = 0 then 0 else jac (‖y.1‖⁻¹ • y.1)) = jac (projS2 y).1 :=
          fun y ↦ by
            have hy0 : y.1 ≠ 0 := Set.mem_compl_singleton_iff.mp y.2
            simp [projS2, hy0]
        have hco : ContinuousOn (fun y : Vec3 ↦ if hy : y = 0 then 0 else jac (‖y‖⁻¹ • y)) W0 := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact hcomp.congr fun y ↦ (heq y).symm
        exact hco.continuousAt hW0
      have hprod_at : ContinuousAt (fun y : Vec3 ↦
          (if hy : y = 0 then 0 else jac (‖y‖⁻¹ • y)) * g y) x :=
        hjac_at.mul hg_cont.continuousAt
      refine hprod_at.congr (Filter.eventually_of_mem hW0 fun y hy ↦ ?_)
      have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
      simp [hfun, hy0]
  have hhfun_supp : HasCompactSupport hfun :=
    hg_compact.of_isClosed_subset (isClosed_tsupport hfun)
      (closure_minimal (fun x hx ↦ subset_tsupport g fun hg0 ↦ hx (by
        by_cases hx0 : x = 0
        · simp [hfun, hx0]
        · simp [hfun, hx0, hg0])) (isClosed_tsupport g))
  have hhfun_int : Integrable hfun (volume : Measure Vec3) :=
    hhfun_cont.integrable_of_hasCompactSupport hhfun_supp
  have hlhs_eq : (∫ x in (shellOpen : Set Vec3), (fderiv ℝ φ x).det • g (φ x)) =
      ∫ x : Vec3, hfun x := by
    have hsub : (shellOpen : Set Vec3) ⊆ Set.univ := Set.subset_univ _
    have huniv : (∫ x : Vec3, hfun x) = ∫ x in (shellOpen : Set Vec3), hfun x := by
      rw [← setIntegral_univ]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ hsub
        fun x hx ↦ by
          have hgx : g x = 0 := by
            by_contra hne
            exact hx.2 (hg_sub (subset_tsupport g hne))
          by_cases hx0 : x = 0
          · simp [hfun, hx0]
          · simp [hfun, hx0, hgx]
    rw [huniv]
    refine setIntegral_congr_fun shellOpen.isOpen.measurableSet fun x hx ↦ ?_
    have hx0 : x ≠ 0 := shellOpen_subset_W0 hx
    have hgx : g (φ x) = g x := by simp only [g, hφ_norm x hx]
    simp only [hfun, hx0, ↓reduceDIte, smul_eq_mul, hgx]
    rw [fderiv_radialExt_det hd_cd hx0]
  have hpolar : (∫ x : Vec3, hfun x) = Iρ * sphereJacobianIntegral d := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi hfun hhfun_int,
      ← sphereMeasure2_def, hfin]
    have hinner : ∀ u : S2, (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • hfun (r • u.1)) =
        Iρ * jac u.1 := fun u ↦ by
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hcongr : EqOn (fun r : ℝ ↦ r ^ (3 - 1) • hfun (r • u.1))
          (fun r : ℝ ↦ (r ^ 2 * ρ r) * jac u.1) (Set.Ioi 0) := fun r hr ↦ by
        have hr0 : 0 < r := Set.mem_Ioi.mp hr
        have hru : r • u.1 ≠ 0 := smul_ne_zero hr0.ne' (sphere_subset_compl_zero u.2)
        have hnorm_ru : ‖r • u.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
        have hunit_ru : ‖r • u.1‖⁻¹ • (r • u.1) = u.1 := by
          rw [hnorm_ru, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        simp only [hfun, hru, ↓reduceDIte, smul_eq_mul]
        rw [hunit_ru]
        simp only [g, hnorm_ru]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const]
    simp_rw [hinner, integral_const_mul]
    have hjac_eq : (∫ u : S2, jac u.1 ∂sphereMeasure2) = sphereJacobianIntegral d := by
      rw [sphereJacobianIntegral_def]
      have hae : ∀ᵐ z : S2 ∂sphereMeasure2,
          ∀ i : Fin 3, weakSphereGrad d i z.1 = sphereVecGrad i d z.1 :=
        ae_all_iff.mpr fun i ↦
          weakSphereGrad_ae_eq_sphereVecGrad isClosed_singleton.isOpen_compl
            sphere_subset_compl_zero
            hd_cd i
      exact integral_congr_ae (hae.mono fun z hz ↦ by simp only [jac, hz 0, hz 1, hz 2])
    rw [hjac_eq]
  rw [hlhs_eq, hpolar, hrhs, zsmul_eq_mul] at hdeg
  exact ⟨q, mul_left_cancel₀ hIρ_pos.ne' (by linarith)⟩


/-! ### Part 2: Radial projection of spherical mollifications and $H^1(\mathbb{S}^2; \mathbb{S}^2)$
degree quantization -/

private noncomputable def projMoll (ε : ℝ) (d : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ‖sphereMollMap ε d x‖⁻¹ • sphereMollMap ε d x

private lemma sphereMollMap_hom (ε : ℝ) (f : Vec3 → Vec3) {x : Vec3} (hx : x ≠ 0) :
    sphereMollMap ε f x = sphereMollMap ε f (‖x‖⁻¹ • x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  rw [sphereMollMap_def, sphereMollMap_def, hu, inv_one, one_smul]

private lemma contDiffOn_projMoll {ε : ℝ} {d : Vec3 → Vec3}
    (hd : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2)
    (hge : ∀ z ∈ S2, (1 / 2 : ℝ) ≤ ‖sphereMollMap ε d z‖) :
    ContDiffOn ℝ 1 (projMoll ε d) W0 := by
  have hcd := contDiffOn_sphereMollMap ε hd
  have hne : ∀ x ∈ W0, sphereMollMap ε d x ≠ 0 := fun x hx ↦ by
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ S2 := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])
    rw [sphereMollMap_hom ε d hx]
    exact norm_ne_zero_iff.mp (by linarith [hge _ hu])
  have hnorm_cd : ContDiffOn ℝ 1 (fun x ↦ ‖sphereMollMap ε d x‖) W0 := fun x hx ↦
    (contDiffAt_norm (𝕜 := ℝ) (hne x hx)).comp_contDiffWithinAt x (hcd x hx)
  exact (hnorm_cd.inv fun x hx ↦ norm_ne_zero_iff.mpr (hne x hx)).smul hcd

private lemma norm_projMoll_eq_one {ε : ℝ} {d : Vec3 → Vec3}
    (hge : ∀ z ∈ S2, (1 / 2 : ℝ) ≤ ‖sphereMollMap ε d z‖) {z : Vec3} (hz : z ∈ S2) :
    ‖projMoll ε d z‖ = 1 := by
  have hpos : 0 < ‖sphereMollMap ε d z‖ := by linarith [hge z hz]
  rw [projMoll, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma hasFDerivAt_norm_vec3 {w : Vec3} (hw : w ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖) (innerSL ℝ (‖w‖⁻¹ • w)) w := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : HasFDerivAt (fun y : Vec3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) w).norm_sq).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
  have hsqrt : HasFDerivAt (fun y : Vec3 ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖w‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ w)) w :=
    (Real.hasDerivAt_sqrt (sq_pos_of_pos hr).ne').comp_hasFDerivAt w hsq
  have heq : (fun y : Vec3 ↦ √(‖y‖ ^ 2)) = fun y : Vec3 ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [innerSL_apply_apply, smul_apply, smul_eq_mul,
    real_inner_smul_left, Real.sqrt_sq hr.le]
  field_simp [hr.ne']

private lemma sphereVecGrad_projMoll {ε : ℝ} {d : Vec3 → Vec3}
    (hd : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2)
    (hge : ∀ z ∈ S2, (1 / 2 : ℝ) ≤ ‖sphereMollMap ε d z‖)
    {z : Vec3} (hz : z ∈ S2) (k : Fin 3) :
    sphereVecGrad k (projMoll ε d) z =
      ‖sphereMollMap ε d z‖⁻¹ • sphereVecGrad k (sphereMollMap ε d) z -
        ((‖sphereMollMap ε d z‖ ^ 3)⁻¹ *
          ⟪sphereMollMap ε d z, sphereVecGrad k (sphereMollMap ε d) z⟫) •
          sphereMollMap ε d z := by
  set u := sphereMollMap ε d
  have hu_cd : ContDiffOn ℝ 1 u W0 := contDiffOn_sphereMollMap ε hd
  have hz_mem : z ∈ W0 := sphere_subset_compl_zero hz
  have hu_diff : DifferentiableAt ℝ u z :=
    (hu_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz_mem)).differentiableAt
      one_ne_zero
  have huz_pos : 0 < ‖u z‖ := by linarith [hge z hz]
  have huz_ne : u z ≠ 0 := norm_ne_zero_iff.mp huz_pos.ne'
  have hnorm_fd : HasFDerivAt (fun x ↦ ‖u x‖)
      ((innerSL ℝ (‖u z‖⁻¹ • u z)).comp (fderiv ℝ u z)) z :=
    (hasFDerivAt_norm_vec3 huz_ne).comp z hu_diff.hasFDerivAt
  have hinv_fd : HasFDerivAt (fun x ↦ ‖u x‖⁻¹)
      (-(‖u z‖ ^ 2)⁻¹ • ((innerSL ℝ (‖u z‖⁻¹ • u z)).comp (fderiv ℝ u z))) z :=
    (hasDerivAt_inv huz_pos.ne').comp_hasFDerivAt z hnorm_fd
  have hcpd_inv : ∀ j : Fin 3, coordPartialDeriv j (fun x ↦ ‖u x‖⁻¹) z =
      -(‖u z‖ ^ 3)⁻¹ * ⟪u z, fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ))⟫ := fun j ↦ by
    rw [coordPartialDeriv_apply, hinv_fd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    field_simp [huz_pos.ne']
  have hcpd_u : ∀ (α j : Fin 3), coordPartialDeriv j (fun x ↦ u x α) z =
      (fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ))) α := fun α j ↦ by
    have hcomp : HasFDerivAt (fun x ↦ u x α)
        ((EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ u z)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp z hu_diff.hasFDerivAt
    rw [coordPartialDeriv_apply, hcomp.fderiv]; rfl
  have hsg_inv : sphereGrad (fun x ↦ ‖u x‖⁻¹) z k =
      -(‖u z‖ ^ 3)⁻¹ * ⟪u z, sphereVecGrad k u z⟫ := by
    rw [sphereGrad_apply, hcpd_inv k]
    simp_rw [hcpd_inv]
    have hsvg_eq : sphereVecGrad k u z =
        fderiv ℝ u z (EuclideanSpace.single k (1 : ℝ)) -
          z k • ∑ j : Fin 3, z j • fderiv ℝ u z (EuclideanSpace.single j (1 : ℝ)) := by
      ext α
      rw [sphereVecGrad_apply, sphereGrad_apply, hcpd_u α k]
      simp [hcpd_u, Fin.sum_univ_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hsvg_eq, inner_sub_right, real_inner_smul_right, inner_sum]
    simp only [real_inner_smul_right, Fin.sum_univ_three]
    ring
  ext α
  have hdiff_c : DifferentiableAt ℝ (fun x ↦ u x α) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt.comp z hu_diff
  have hproj_c : (fun x ↦ projMoll ε d x α) = fun x ↦ ‖u x‖⁻¹ * u x α :=
    funext fun x ↦ by simp [projMoll, u, PiLp.smul_apply, smul_eq_mul]
  rw [sphereVecGrad_apply, hproj_c, sphereGrad_mul hinv_fd.differentiableAt hdiff_c k, hsg_inv]
  simp only [PiLp.sub_apply, PiLp.smul_apply, sphereVecGrad_apply, smul_eq_mul]
  ring

private lemma sq_le_three_mul_sq_bn {d a b c : ℝ} (hd : 0 ≤ d) (h : d ≤ a + b + c) :
    d ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  have hsq := pow_le_pow_left₀ hd h 2
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma norm_crossProd3_le (u v : Vec3) : ‖crossProd3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖crossProd3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hexp : ‖crossProd3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, crossProd3_apply_zero,
        crossProd3_apply_one, crossProd3_apply_two]
      ring
    nlinarith [sq_nonneg ⟪u, v⟫]
  nlinarith [norm_nonneg (crossProd3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private lemma integral_mul_le_sqrt_mul_sqrt {a b : S2 → ℝ}
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha2 : Integrable (fun x ↦ (a x) ^ 2) sphereMeasure2)
    (hb2 : Integrable (fun x ↦ (b x) ^ 2) sphereMeasure2)
    (hab : Integrable (fun x ↦ a x * b x) sphereMeasure2) :
    (∫ x : S2, a x * b x ∂sphereMeasure2) ≤
      Real.sqrt (∫ x : S2, (a x) ^ 2 ∂sphereMeasure2) *
        Real.sqrt (∫ x : S2, (b x) ^ 2 ∂sphereMeasure2) := by
  set A := ∫ x : S2, (a x) ^ 2 ∂sphereMeasure2
  set B := ∫ x : S2, (b x) ^ 2 ∂sphereMeasure2
  set C := ∫ x : S2, a x * b x ∂sphereMeasure2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun x ↦ mul_nonneg (ha_nn x) (hb_nn x)
  have hkey : ∀ t : ℝ, 0 < t → 2 * C ≤ t * A + t⁻¹ * B := fun t ht ↦ by
    have hsum_int : Integrable (fun x : S2 ↦ t * (a x) ^ 2 + t⁻¹ * (b x) ^ 2) sphereMeasure2 :=
      (ha2.const_mul t).add (hb2.const_mul t⁻¹)
    have hle := integral_mono (hab.const_mul 2) hsum_int fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt t * a x - Real.sqrt t⁻¹ * b x) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hsi : Real.sqrt t⁻¹ ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht.le)
      have hmul : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
      have hexp : t * (a x) ^ 2 + t⁻¹ * (b x) ^ 2 - 2 * (a x * b x) =
          (Real.sqrt t * a x - Real.sqrt t⁻¹ * b x) ^ 2 := by
        calc t * (a x) ^ 2 + t⁻¹ * (b x) ^ 2 - 2 * (a x * b x)
            = Real.sqrt t ^ 2 * (a x) ^ 2 + Real.sqrt t⁻¹ ^ 2 * (b x) ^ 2 -
                2 * (Real.sqrt t * Real.sqrt t⁻¹) * (a x * b x) := by rw [hst, hsi, hmul, mul_one]
          _ = (Real.sqrt t * a x - Real.sqrt t⁻¹ * b x) ^ 2 := by ring
      linarith
    rwa [integral_const_mul, integral_add (ha2.const_mul t) (hb2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hle
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    have h1 := hkey (B / C + 1) (by positivity)
    rw [hA0, mul_zero, zero_add] at h1
    have hpos : 0 < B / C + 1 := by positivity
    have h2 : (B / C + 1)⁻¹ * B < C := by
      rw [inv_mul_eq_div, div_lt_iff₀ hpos]
      have : C * (B / C + 1) = B + C := by field_simp [hlt.ne']
      linarith
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have h1 := hkey (C / A) (by positivity)
      rw [hB0, mul_zero, add_zero, div_mul_cancel₀ _ hA_pos.ne'] at h1
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h1 := hkey (Real.sqrt B / Real.sqrt A) (by positivity)
      have hmul1 : (Real.sqrt B / Real.sqrt A) * A = Real.sqrt A * Real.sqrt B := by
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hneA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        field_simp [hneA]; linarith
      have hmul2 : (Real.sqrt B / Real.sqrt A)⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        have hneB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        field_simp [hneB]; linarith
      linarith

private lemma exists_projMoll_seq {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    ∃ ε : ℕ → ℝ,
      (∀ n, 0 < ε n) ∧
      Tendsto ε atTop (𝓝[>] 0) ∧
      (∀ n, ∀ x ∈ S2, (1 / 2 : ℝ) ≤ ‖sphereMollMap (ε n) d x‖ ∧
        ‖sphereMollMap (ε n) d x‖ ≤ 1) ∧
      (∀ n : ℕ, ∀ x ∈ S2, 1 - 1 / ((n : ℝ) + 1) ≤ ‖sphereMollMap (ε n) d x‖) ∧
      (∀ᵐ x : S2 ∂sphereMeasure2, Tendsto (fun n ↦ sphereMollMap (ε n) d x.1) atTop (𝓝 (d x.1))) ∧
      (∀ᵐ x : S2 ∂sphereMeasure2, Tendsto (fun n ↦ projMoll (ε n) d x.1) atTop (𝓝 (d x.1))) := by
  have hd' := (memSphereMapH1_def ..).mp hd
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd'.1)
  have hL2 := sphereMollMap_tendsto_L2 hw.1
  have hchoose : ∀ n : ℕ, ∃ e : ℝ, 0 < e ∧ e < 1 / ((n : ℝ) + 1) ∧
      (∀ x ∈ S2, (1 / 2 : ℝ) ≤ ‖sphereMollMap e d x‖ ∧ ‖sphereMollMap e d x‖ ≤ 1) ∧
      (∀ x ∈ S2, 1 - 1 / ((n : ℝ) + 1) ≤ ‖sphereMollMap e d x‖) ∧
      (∫ x : S2, ‖sphereMollMap e d x.1 - d x.1‖ ^ 2 ∂sphereMeasure2) < (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨e1, he1_pos, he1⟩ :=
      eventually_uniform_norm_sphereMollMap_close hd (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨e2, he2_pos, he2⟩ := eventually_uniform_norm_sphereMollMap_close hd
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    have hmem_L2 : {e : ℝ | ∫ x : S2, ‖sphereMollMap e d x.1 - d x.1‖ ^ 2 ∂sphereMeasure2 <
        (1 / 2 : ℝ) ^ n} ∈ 𝓝[>] (0 : ℝ) :=
      hL2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n))
    rw [Metric.mem_nhdsWithin_iff] at hmem_L2
    obtain ⟨e3, he3_pos, he3⟩ := hmem_L2
    have hm_pos : 0 < min (min e1 e2) (min e3 (1 / ((n : ℝ) + 1))) := by positivity
    set e := min (min e1 e2) (min e3 (1 / ((n : ℝ) + 1))) / 2
    have he_pos : 0 < e := by dsimp [e]; linarith
    have he_ltm : e < min (min e1 e2) (min e3 (1 / ((n : ℝ) + 1))) := by dsimp [e]; linarith
    have he_lt1 : e < e1 := lt_of_lt_of_le he_ltm ((min_le_left _ _).trans (min_le_left _ _))
    have he_lt2 : e < e2 := lt_of_lt_of_le he_ltm ((min_le_left _ _).trans (min_le_right _ _))
    have he_lt3 : e < e3 := lt_of_lt_of_le he_ltm ((min_le_right _ _).trans (min_le_left _ _))
    have he_ltn : e < 1 / ((n : ℝ) + 1) :=
      lt_of_lt_of_le he_ltm ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨e, he_pos, he_ltn, fun x hx ↦ ?_, fun x hx ↦ (he2 e ⟨he_pos, he_lt2⟩ x hx).1, ?_⟩
    · have h := he1 e ⟨he_pos, he_lt1⟩ x hx
      exact ⟨by linarith [h.1], h.2⟩
    · exact he3 ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos he_pos] using he_lt3, he_pos⟩
  choose ε hε_pos hε_lt hε_half hε_unif hε_L2 using hchoose
  have hε_tend : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall hε_pos)
    refine squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_lt n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- Almost-everywhere convergence via Borel–Cantelli / lintegral_tsum
  have hd_int : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2 := hw.1.integrable one_le_two
  have hae_moll : ∀ᵐ x : S2 ∂sphereMeasure2,
      Tendsto (fun n ↦ sphereMollMap (ε n) d x.1) atTop (𝓝 (d x.1)) := by
    let g : ℕ → S2 → ENNReal := fun n x ↦ ENNReal.ofReal (‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2)
    have hg_meas : ∀ n, AEMeasurable (g n) sphereMeasure2 := fun n ↦ by
      have hc := (contDiffOn_sphereMollMap (ε n) hd_int).continuousOn.comp_continuous
        continuous_subtype_val fun x ↦ sphere_subset_compl_zero x.2
      exact (((hc.aestronglyMeasurable.sub hw.1.aestronglyMeasurable).norm.pow 2).aemeasurable
        ).ennreal_ofReal
    have hint_g : ∀ n, Integrable (fun x : S2 ↦ ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2)
        sphereMeasure2 := fun n ↦ by
      have hc := (contDiffOn_sphereMollMap (ε n) hd_int).continuousOn.comp_continuous
        continuous_subtype_val fun x ↦ sphere_subset_compl_zero x.2
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      have hlp : MemLp (fun x : S2 ↦ sphereMollMap (ε n) d x.1) 2 sphereMeasure2 :=
        MemLp.of_bound hc.aestronglyMeasurable M (.of_forall fun x ↦ hM x (Set.mem_univ _))
      exact ((hlp.sub hw.1).norm.integrable_mul (hlp.sub hw.1).norm).congr
        (.of_forall fun x ↦ (sq _).symm)
    have hlint_lt : (∫⁻ x : S2, ∑' n, g n x ∂sphereMeasure2) < ⊤ := by
      rw [lintegral_tsum hg_meas]
      have hle_sum : (∑' n : ℕ, ∫⁻ x : S2, g n x ∂sphereMeasure2) ≤
          ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        refine tsum_le_tsum fun n ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_g n) (.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hε_L2 n).le
      refine lt_of_le_of_lt hle_sum ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) summable_geometric_two]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x : S2 ∂sphereMeasure2, (∑' n, g n x) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hg_meas) hlint_lt.ne
    filter_upwards [hae_fin] with x hx
    have hsum_nn : Summable (fun n ↦ (‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne
    have hsum : Summable (fun n ↦ ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2) := by
      simpa [Real.coe_toNNReal _ (sq_nonneg _)] using NNReal.summable_coe.mpr hsum_nn
    have hsq0 : Tendsto (fun n ↦ ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hnorm0 : Tendsto (fun n ↦ ‖sphereMollMap (ε n) d x.1 - d x.1‖) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simp only [Real.sqrt_zero] at h1
      exact h1.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  have hae_proj : ∀ᵐ x : S2 ∂sphereMeasure2,
      Tendsto (fun n ↦ projMoll (ε n) d x.1) atTop (𝓝 (d x.1)) := by
    filter_upwards [hae_moll, hd'.2.1] with x hx hdx
    have hnorm_t : Tendsto (fun n ↦ ‖sphereMollMap (ε n) d x.1‖) atTop (𝓝 1) := by
      simpa [hdx] using hx.norm
    have hinv_t : Tendsto (fun n ↦ ‖sphereMollMap (ε n) d x.1‖⁻¹) atTop (𝓝 1) := by
      simpa using hnorm_t.inv₀ one_ne_zero
    simpa [projMoll] using hinv_t.smul hx
  exact ⟨ε, hε_pos, hε_tend, hε_half, hε_unif, hae_moll, hae_proj⟩

private lemma sphereVecGrad_projMoll_tendsto_L2 {d : Vec3 → Vec3} (hd : MemSphereMapH1 d)
    {ε : ℕ → ℝ} (hε_tend : Tendsto ε atTop (𝓝[>] 0))
    (hε_half : ∀ n, ∀ x ∈ S2, (1 / 2 : ℝ) ≤ ‖sphereMollMap (ε n) d x‖ ∧
      ‖sphereMollMap (ε n) d x‖ ≤ 1)
    (hε_unif : ∀ n : ℕ, ∀ x ∈ S2, 1 - 1 / ((n : ℝ) + 1) ≤ ‖sphereMollMap (ε n) d x‖)
    (hae_moll : ∀ᵐ x : S2 ∂sphereMeasure2,
      Tendsto (fun n ↦ sphereMollMap (ε n) d x.1) atTop (𝓝 (d x.1)))
    (k : Fin 3) :
    Tendsto (fun n ↦ ∫ x : S2, ‖sphereVecGrad k (projMoll (ε n) d) x.1 - weakSphereGrad d k x.1‖ ^ 2
      ∂sphereMeasure2) atTop (𝓝 0) := by
  have hd' := (memSphereMapH1_def ..).mp hd
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd'.1)
  have hd_int : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2 := hw.1.integrable one_le_two
  have hg_sq : Integrable (fun x : S2 ↦ ‖weakSphereGrad d k x.1‖ ^ 2) sphereMeasure2 :=
    ((hw.2.1 k).norm.integrable_mul (hw.2.1 k).norm).congr (.of_forall fun x ↦ (sq _).symm)
  have ht1 : Tendsto (fun n ↦ 300 * ∫ x : S2,
      ‖sphereVecGrad k (sphereMollMap (ε n) d) x.1 - weakSphereGrad d k x.1‖ ^ 2 ∂sphereMeasure2)
      atTop (𝓝 0) := by
    simpa using ((sphereVecGrad_sphereMollMap_tendsto_L2 hd'.1 k).comp hε_tend).const_mul 300
  have ht2 : Tendsto (fun n : ℕ ↦ (12 / ((n : ℝ) + 1) ^ 2) *
      ∫ x : S2, ‖weakSphereGrad d k x.1‖ ^ 2 ∂sphereMeasure2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 12 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa [div_pow, div_eq_mul_inv] using h1.const_mul 12
    simpa using h0.mul_const _
  have ht3 : Tendsto (fun n : ℕ ↦ 192 * ∫ x : S2,
      ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2 * ‖weakSphereGrad d k x.1‖ ^ 2 ∂sphereMeasure2)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ ∫ x : S2,
        ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2 * ‖weakSphereGrad d k x.1‖ ^ 2 ∂sphereMeasure2)
        atTop (𝓝 (∫ _ : S2, (0 : ℝ) ∂sphereMeasure2)) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun x : S2 ↦
        4 * ‖weakSphereGrad d k x.1‖ ^ 2) ?_ (hg_sq.const_mul 4) ?_ ?_
      · intro n
        have hc := (contDiffOn_sphereMollMap (ε n) hd_int).continuousOn.comp_continuous
          continuous_subtype_val fun x ↦ sphere_subset_compl_zero x.2
        exact ((hc.aestronglyMeasurable.sub hw.1.aestronglyMeasurable).norm.pow 2).mul
          ((hw.2.1 k).aestronglyMeasurable.norm.pow 2)
      · intro n
        filter_upwards [hd'.2.1] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hle : ‖sphereMollMap (ε n) d x.1 - d x.1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [(hε_half n x.1 x.2).2, hx])
        have hsq : ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2 ≤ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hle 2; linarith
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · filter_upwards [hae_moll] with x hx
        have h0 : Tendsto (fun n ↦ ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2
        simpa using h0.mul_const (‖weakSphereGrad d k x.1‖ ^ 2)
    simp only [integral_zero] at hdom
    simpa using hdom.const_mul 192
  have hsum_t : Tendsto (fun n : ℕ ↦
      300 * (∫ x : S2, ‖sphereVecGrad k (sphereMollMap (ε n) d) x.1 - weakSphereGrad d k x.1‖ ^ 2
        ∂sphereMeasure2) +
      (12 / ((n : ℝ) + 1) ^ 2) * (∫ x : S2, ‖weakSphereGrad d k x.1‖ ^ 2 ∂sphereMeasure2) +
      192 * (∫ x : S2, ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2 * ‖weakSphereGrad d k x.1‖ ^ 2
        ∂sphereMeasure2)) atTop (𝓝 0) := by
    simpa using (ht1.add ht2).add ht3
  refine squeeze_zero_norm' (.of_forall fun n ↦ ?_) hsum_t
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hcd_p : ContDiffOn ℝ 1 (projMoll (ε n) d) W0 :=
    contDiffOn_projMoll hd_int fun z hz ↦ (hε_half n z hz).1
  have hcont_svg : ∀ {f : Vec3 → Vec3}, ContDiffOn ℝ 1 f W0 →
      Continuous (fun x : S2 ↦ sphereVecGrad k f x.1) := fun {f} hf ↦ by
    simp_rw [sphereVecGrad_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    exact continuous_sphereGrad_on_sphere isClosed_singleton.isOpen_compl sphere_subset_compl_zero
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hf (mapsTo_univ _ _)) k
  have hlp_cont : ∀ {f : Vec3 → Vec3}, ContDiffOn ℝ 1 f W0 →
      MemLp (fun x : S2 ↦ sphereVecGrad k f x.1) 2 sphereMeasure2 := fun {f} hf ↦ by
    have hc := hcont_svg hf
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M (.of_forall fun x ↦ hM x (Set.mem_univ _))
  have hint_lhs : Integrable
      (fun x : S2 ↦ ‖sphereVecGrad k (projMoll (ε n) d) x.1 - weakSphereGrad d k x.1‖ ^ 2)
      sphereMeasure2 :=
    (((hlp_cont hcd_p).sub (hw.2.1 k)).norm.integrable_mul
      ((hlp_cont hcd_p).sub (hw.2.1 k)).norm).congr (.of_forall fun _ ↦ (sq _).symm)
  have hint1 : Integrable (fun x : S2 ↦
      300 * ‖sphereVecGrad k (sphereMollMap (ε n) d) x.1 - weakSphereGrad d k x.1‖ ^ 2)
      sphereMeasure2 :=
    ((((hlp_cont (contDiffOn_sphereMollMap (ε n) hd_int)).sub (hw.2.1 k)).norm.integrable_mul
      ((hlp_cont (contDiffOn_sphereMollMap (ε n) hd_int)).sub (hw.2.1 k)).norm).congr
        (.of_forall fun _ ↦ (sq _).symm)).const_mul 300
  have hint2 : Integrable
      (fun x : S2 ↦ (12 / ((n : ℝ) + 1) ^ 2) * ‖weakSphereGrad d k x.1‖ ^ 2) sphereMeasure2 :=
    hg_sq.const_mul _
  have hint3 : Integrable
      (fun x : S2 ↦ 192 * (‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2 * ‖weakSphereGrad d k x.1‖ ^ 2))
      sphereMeasure2 := by
    have hc := (contDiffOn_sphereMollMap (ε n) hd_int).continuousOn.comp_continuous
      continuous_subtype_val fun x ↦ sphere_subset_compl_zero x.2
    refine ((hg_sq.const_mul 4).mono'
      (((hc.aestronglyMeasurable.sub hw.1.aestronglyMeasurable).norm.pow 2).mul
        ((hw.2.1 k).aestronglyMeasurable.norm.pow 2)) ?_).const_mul 192
    filter_upwards [hd'.2.1] with x hx
    dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Function.comp_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hle : ‖sphereMollMap (ε n) d x.1 - d x.1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [(hε_half n x.1 x.2).2, hx])
    have hsq : ‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2; linarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h12 : Integrable (fun x : S2 ↦
      300 * ‖sphereVecGrad k (sphereMollMap (ε n) d) x.1 - weakSphereGrad d k x.1‖ ^ 2 +
      (12 / ((n : ℝ) + 1) ^ 2) * ‖weakSphereGrad d k x.1‖ ^ 2) sphereMeasure2 := hint1.add hint2
  have h123 : Integrable (fun x : S2 ↦
      (300 * ‖sphereVecGrad k (sphereMollMap (ε n) d) x.1 - weakSphereGrad d k x.1‖ ^ 2 +
      (12 / ((n : ℝ) + 1) ^ 2) * ‖weakSphereGrad d k x.1‖ ^ 2) +
      192 * (‖sphereMollMap (ε n) d x.1 - d x.1‖ ^ 2 * ‖weakSphereGrad d k x.1‖ ^ 2))
      sphereMeasure2 := h12.add hint3
  have hle := integral_mono_ae hint_lhs h123 (by
    filter_upwards [hd'.2.2 k] with x hperp
    set u := sphereMollMap (ε n) d x.1
    set gn := sphereVecGrad k (sphereMollMap (ε n) d) x.1
    set g := weakSphereGrad d k x.1
    have hu_half : (1 / 2 : ℝ) ≤ ‖u‖ := (hε_half n x.1 x.2).1
    have hu_le1 : ‖u‖ ≤ 1 := (hε_half n x.1 x.2).2
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu_unif : 1 - 1 / ((n : ℝ) + 1) ≤ ‖u‖ := hε_unif n x.1 x.2
    have hinv_le : ‖u‖⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hu_half; linarith
    have hinv3_le : (‖u‖ ^ 3)⁻¹ ≤ 8 := by
      have h3 : (1 / 8 : ℝ) ≤ ‖u‖ ^ 3 := calc
        (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
        _ ≤ ‖u‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hu_half 3
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) h3; linarith
    have hinv_sub : |‖u‖⁻¹ - 1| ≤ 2 / ((n : ℝ) + 1) := by
      have hge1 : 1 ≤ ‖u‖⁻¹ := one_le_inv₀ hu_pos |>.mpr hu_le1
      rw [abs_of_nonneg (sub_nonneg.mpr hge1)]
      have h1 : ‖u‖⁻¹ - 1 = (1 - ‖u‖) / ‖u‖ := by field_simp [hu_pos.ne']
      rw [h1, div_le_iff₀ hu_pos]
      have h2 : 1 - ‖u‖ ≤ 1 / ((n : ℝ) + 1) := by linarith
      have h3 : 1 / ((n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) * ‖u‖ := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show 2 / ((n : ℝ) + 1) * ‖u‖ = (2 * ‖u‖) / ((n : ℝ) + 1) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
      linarith
    have hsplit : sphereVecGrad k (projMoll (ε n) d) x.1 - g =
        ‖u‖⁻¹ • (gn - g) + (‖u‖⁻¹ - 1) • g -
          ((‖u‖ ^ 3)⁻¹ * (⟪u, gn - g⟫ + ⟪u - d x.1, g⟫)) • u := by
      rw [sphereVecGrad_projMoll hd_int (fun z hz ↦ (hε_half n z hz).1) x.2 k]
      have hinn : ⟪u, gn⟫ = ⟪u, gn - g⟫ + ⟪u - d x.1, g⟫ := by
        rw [inner_sub_right, inner_sub_left, hperp]; ring
      change ‖u‖⁻¹ • gn - ((‖u‖ ^ 3)⁻¹ * ⟪u, gn⟫) • u - g = _
      rw [hinn, smul_sub, sub_smul, one_smul]
      abel
    have htri : ‖sphereVecGrad k (projMoll (ε n) d) x.1 - g‖ ≤
        10 * ‖gn - g‖ + (2 / ((n : ℝ) + 1)) * ‖g‖ + 8 * (‖u - d x.1‖ * ‖g‖) := by
      rw [hsplit]
      have ht : ‖‖u‖⁻¹ • (gn - g) + (‖u‖⁻¹ - 1) • g -
            ((‖u‖ ^ 3)⁻¹ * (⟪u, gn - g⟫ + ⟪u - d x.1, g⟫)) • u‖ ≤
          ‖‖u‖⁻¹ • (gn - g)‖ + ‖(‖u‖⁻¹ - 1) • g‖ +
            ‖((‖u‖ ^ 3)⁻¹ * (⟪u, gn - g⟫ + ⟪u - d x.1, g⟫)) • u‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hb1 : ‖‖u‖⁻¹ • (gn - g)‖ ≤ 2 * ‖gn - g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
        exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      have hb2 : ‖(‖u‖⁻¹ - 1) • g‖ ≤ (2 / ((n : ℝ) + 1)) * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hinv_sub (norm_nonneg _)
      have hb3 : ‖((‖u‖ ^ 3)⁻¹ * (⟪u, gn - g⟫ + ⟪u - d x.1, g⟫)) • u‖ ≤
          8 * ‖gn - g‖ + 8 * (‖u - d x.1‖ * ‖g‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hu_pos.le 3))]
        have habs : |⟪u, gn - g⟫ + ⟪u - d x.1, g⟫| ≤ ‖gn - g‖ + ‖u - d x.1‖ * ‖g‖ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_inner_le_norm _ _))
          exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu_le1)
        have hmul1 : (‖u‖ ^ 3)⁻¹ * |⟪u, gn - g⟫ + ⟪u - d x.1, g⟫| * ‖u‖ ≤
            8 * (‖gn - g‖ + ‖u - d x.1‖ * ‖g‖) * 1 := by
          gcongr
        linarith
      linarith
    have hsq := sq_le_three_mul_sq_bn (norm_nonneg _) htri
    calc ‖sphereVecGrad k (projMoll (ε n) d) x.1 - g‖ ^ 2
        ≤ 3 * (10 * ‖gn - g‖) ^ 2 + 3 * (2 / ((n : ℝ) + 1) * ‖g‖) ^ 2 +
            3 * (8 * (‖u - d x.1‖ * ‖g‖)) ^ 2 := hsq
      _ = 300 * ‖gn - g‖ ^ 2 + 12 / ((n : ℝ) + 1) ^ 2 * ‖g‖ ^ 2 +
            192 * (‖u - d x.1‖ ^ 2 * ‖g‖ ^ 2) := by field_simp; ring)
  rw [integral_add h12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  exact hle

private lemma jacobian_term_tendsto {d : Vec3 → Vec3} (hd : MemSphereMapH1 d)
    {p : ℕ → Vec3 → Vec3}
    (hp_cd : ∀ n, ContDiffOn ℝ 1 (p n) W0)
    (hp_norm : ∀ n, ∀ z ∈ S2, ‖p n z‖ = 1)
    (hp_ae : ∀ᵐ z : S2 ∂sphereMeasure2, Tendsto (fun n ↦ p n z.1) atTop (𝓝 (d z.1)))
    (hg_L2 : ∀ k : Fin 3, Tendsto (fun n ↦ ∫ z : S2,
      ‖sphereVecGrad k (p n) z.1 - weakSphereGrad d k z.1‖ ^ 2 ∂sphereMeasure2) atTop (𝓝 0))
    (a i j : Fin 3) :
    Tendsto (fun n ↦ ∫ z : S2, z.1 a * ⟪p n z.1,
        crossProd3 (sphereVecGrad i (p n) z.1) (sphereVecGrad j (p n) z.1)⟫ ∂sphereMeasure2)
      atTop
      (𝓝 (∫ z : S2, z.1 a * ⟪d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫
        ∂sphereMeasure2)) := by
  have hd' := (memSphereMapH1_def ..).mp hd
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd'.1)
  have hcont_svg : ∀ n (k : Fin 3), Continuous (fun z : S2 ↦ sphereVecGrad k (p n) z.1) :=
    fun n k ↦ by
      simp_rw [sphereVecGrad_def]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
      exact continuous_sphereGrad_on_sphere isClosed_singleton.isOpen_compl sphere_subset_compl_zero
        ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp (hp_cd n) (mapsTo_univ _ _)) k
  have hlp_pn : ∀ n (k : Fin 3), MemLp (fun z : S2 ↦ sphereVecGrad k (p n) z.1) 2 sphereMeasure2 :=
    fun n k ↦ by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont_svg n k).continuousOn
      exact MemLp.of_bound (hcont_svg n k).aestronglyMeasurable M
        (.of_forall fun z ↦ hM z (Set.mem_univ _))
  have hcross_cont : Continuous (fun uv : Vec3 × Vec3 ↦ crossProd3 uv.1 uv.2) := by
    simp_rw [crossProd3_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    fin_cases α
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd))
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd))
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd))
  have hza_le : ∀ z : S2, |z.1 a| ≤ 1 := fun z ↦ by
    have := PiLp.norm_apply_le z.1 a
    rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] at this
  have hgi_sq : Integrable (fun z : S2 ↦ ‖weakSphereGrad d i z.1‖ ^ 2) sphereMeasure2 :=
    ((hw.2.1 i).norm.integrable_mul (hw.2.1 i).norm).congr (.of_forall fun _ ↦ (sq _).symm)
  have hgj_sq : Integrable (fun z : S2 ↦ ‖weakSphereGrad d j z.1‖ ^ 2) sphereMeasure2 :=
    ((hw.2.1 j).norm.integrable_mul (hw.2.1 j).norm).congr (.of_forall fun _ ↦ (sq _).symm)
  have hgij_int : Integrable (fun z : S2 ↦ ‖weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖)
      sphereMeasure2 := (hw.2.1 i).norm.integrable_mul (hw.2.1 j).norm
  -- Term 1 (DCT): ∫ z.1 a * ⟪p n - d, crossProd3 (g i) (g j)⟫ → 0
  have ht1 : Tendsto (fun n ↦ ∫ z : S2,
      |z.1 a * ⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫|
        ∂sphereMeasure2) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦ ∫ z : S2,
        |z.1 a * ⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫|
          ∂sphereMeasure2) atTop (𝓝 (∫ _ : S2, (0 : ℝ) ∂sphereMeasure2)) := by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun z : S2 ↦ 2 * (‖weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖))
        ?_ (hgij_int.const_mul 2) ?_ ?_
      · intro n
        have hpc := (hp_cd n).continuousOn.comp_continuous continuous_subtype_val
          fun z ↦ sphere_subset_compl_zero z.2
        have hcr := hcross_cont.comp_aestronglyMeasurable
          ((hw.2.1 i).aestronglyMeasurable.prodMk (hw.2.1 j).aestronglyMeasurable)
        have hinn := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          ((hpc.aestronglyMeasurable.sub hw.1.aestronglyMeasurable).prodMk hcr)
        exact (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
          continuous_subtype_val).aestronglyMeasurable.mul hinn).norm
      · intro n
        filter_upwards [hd'.2.1] with z hdz
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
        have h1 : |⟪p n z.1 - d z.1,
            crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫| ≤
            2 * (‖weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖) := by
          calc |⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫|
              ≤ ‖p n z.1 - d z.1‖ *
                  ‖crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ 2 * (‖weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖) := by
                have h2 : ‖p n z.1 - d z.1‖ ≤ 2 :=
                  (norm_sub_le _ _).trans (by linarith [hp_norm n z.1 z.2, hdz])
                exact mul_le_mul h2 (norm_crossProd3_le _ _) (norm_nonneg _) (by norm_num)
        exact (mul_le_of_le_one_left (abs_nonneg _) (hza_le z)).trans h1
      · filter_upwards [hp_ae] with z hz
        have hsub : Tendsto (fun n ↦ p n z.1 - d z.1) atTop (𝓝 0) := by
          simpa using hz.sub (tendsto_const_nhds (x := d z.1))
        have hinn : Tendsto (fun n ↦
            ⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫)
            atTop (𝓝 0) := by
          simpa using hsub.inner
            (tendsto_const_nhds (x := crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)))
        simpa using (hinn.const_mul (z.1 a)).abs
    simpa [integral_zero] using hdom
  -- Term 2 (Cauchy–Schwarz): √(∫ ‖g_n i - g i‖^2) * √(∫ ‖g j‖^2) → 0
  have ht2 : Tendsto (fun n ↦
      Real.sqrt (∫ z : S2, ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ ^ 2
        ∂sphereMeasure2) *
      Real.sqrt (∫ z : S2, ‖weakSphereGrad d j z.1‖ ^ 2 ∂sphereMeasure2)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (hg_L2 i)
    simpa [Function.comp_def, Real.sqrt_zero] using h1.mul_const _
  -- Term 3 (Cauchy–Schwarz): √(2 * ∫ ‖g i‖^2 + 2 * ∫ ‖g_n i - g i‖^2) * √(∫ ‖g_n j - g j‖^2) → 0
  have ht3 : Tendsto (fun n ↦
      Real.sqrt (2 * (∫ z : S2, ‖weakSphereGrad d i z.1‖ ^ 2 ∂sphereMeasure2) +
        2 * (∫ z : S2, ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ ^ 2 ∂sphereMeasure2)) *
        Real.sqrt (∫ z : S2, ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖ ^ 2
          ∂sphereMeasure2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (2 * (∫ z : S2, ‖weakSphereGrad d i z.1‖ ^ 2
        ∂sphereMeasure2) + 2 * (∫ z : S2, ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ ^ 2
        ∂sphereMeasure2))) atTop
        (𝓝 (Real.sqrt (2 * ∫ z : S2, ‖weakSphereGrad d i z.1‖ ^ 2 ∂sphereMeasure2))) := by
      have ha := (tendsto_const_nhds (x := 2 * ∫ z : S2, ‖weakSphereGrad d i z.1‖ ^ 2
        ∂sphereMeasure2)).add ((hg_L2 i).const_mul 2)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp ha
    have h2 : Tendsto (fun n ↦ Real.sqrt (∫ z : S2,
        ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖ ^ 2 ∂sphereMeasure2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (hg_L2 j)
    simpa using h1.mul h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (ht1.add ht2).add ht3)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
  have hint_n : Integrable (fun z : S2 ↦ z.1 a *
      ⟪p n z.1, crossProd3 (sphereVecGrad i (p n) z.1) (sphereVecGrad j (p n) z.1)⟫)
      sphereMeasure2 := by
    have hpc := (hp_cd n).continuousOn.comp_continuous continuous_subtype_val
      fun z ↦ sphere_subset_compl_zero z.2
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtype_val).mul
      (hpc.inner (hcross_cont.comp ((hcont_svg n i).prodMk (hcont_svg n j))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_d : Integrable (fun z : S2 ↦ z.1 a *
      ⟪d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫) sphereMeasure2 := by
    have hcr := hcross_cont.comp_aestronglyMeasurable
      ((hw.2.1 i).aestronglyMeasurable.prodMk (hw.2.1 j).aestronglyMeasurable)
    have hinn := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hw.1.aestronglyMeasurable.prodMk hcr)
    refine hgij_int.mono' (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      continuous_subtype_val).aestronglyMeasurable.mul hinn) ?_
    filter_upwards [hd'.2.1] with z hdz
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hza_le z)).trans
      ((abs_real_inner_le_norm _ _).trans (by
        rw [hdz, one_mul]; exact norm_crossProd3_le _ _))
  rw [← integral_sub hint_n hint_d]
  have hdiff_tri : ∀ z : S2,
      |z.1 a * ⟪p n z.1, crossProd3 (sphereVecGrad i (p n) z.1) (sphereVecGrad j (p n) z.1)⟫ -
        z.1 a * ⟪d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫| ≤
      |z.1 a * ⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫| +
      ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖ +
      ‖sphereVecGrad i (p n) z.1‖ * ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖ := by
    intro z
    set q := p n z.1; set gi := weakSphereGrad d i z.1; set gj := weakSphereGrad d j z.1
    set gni := sphereVecGrad i (p n) z.1; set gnj := sphereVecGrad j (p n) z.1
    have hcr_sub : crossProd3 gni gnj - crossProd3 gi gj =
        crossProd3 (gni - gi) gj + crossProd3 gni (gnj - gj) := by
      ext α; fin_cases α <;>
        simp [crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two] <;> ring
    have hsp : z.1 a * ⟪q, crossProd3 gni gnj⟫ - z.1 a * ⟪d z.1, crossProd3 gi gj⟫ =
        z.1 a * ⟪q - d z.1, crossProd3 gi gj⟫ + z.1 a * ⟪q, crossProd3 (gni - gi) gj⟫ +
          z.1 a * ⟪q, crossProd3 gni (gnj - gj)⟫ := by
      have h1 : ⟪q, crossProd3 gni gnj⟫ - ⟪d z.1, crossProd3 gi gj⟫ =
          ⟪q - d z.1, crossProd3 gi gj⟫ + ⟪q, crossProd3 gni gnj - crossProd3 gi gj⟫ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [← mul_sub, h1, hcr_sub, inner_add_right]
      ring
    rw [hsp]
    have ht : |z.1 a * ⟪q - d z.1, crossProd3 gi gj⟫ + z.1 a * ⟪q, crossProd3 (gni - gi) gj⟫ +
          z.1 a * ⟪q, crossProd3 gni (gnj - gj)⟫| ≤
        |z.1 a * ⟪q - d z.1, crossProd3 gi gj⟫| + |z.1 a * ⟪q, crossProd3 (gni - gi) gj⟫| +
          |z.1 a * ⟪q, crossProd3 gni (gnj - gj)⟫| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hb2 : |z.1 a * ⟪q, crossProd3 (gni - gi) gj⟫| ≤ ‖gni - gi‖ * ‖gj‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hza_le z)).trans
        ((abs_real_inner_le_norm _ _).trans (by
          rw [hp_norm n z.1 z.2, one_mul]; exact norm_crossProd3_le _ _))
    have hb3 : |z.1 a * ⟪q, crossProd3 gni (gnj - gj)⟫| ≤ ‖gni‖ * ‖gnj - gj‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hza_le z)).trans
        ((abs_real_inner_le_norm _ _).trans (by
          rw [hp_norm n z.1 z.2, one_mul]; exact norm_crossProd3_le _ _))
    linarith
  have hi_t1 : Integrable (fun z : S2 ↦
      |z.1 a * ⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫|)
      sphereMeasure2 := by
    have hpc := (hp_cd n).continuousOn.comp_continuous continuous_subtype_val
      fun z ↦ sphere_subset_compl_zero z.2
    have hcr := hcross_cont.comp_aestronglyMeasurable
      ((hw.2.1 i).aestronglyMeasurable.prodMk (hw.2.1 j).aestronglyMeasurable)
    have hinn := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      ((hpc.aestronglyMeasurable.sub hw.1.aestronglyMeasurable).prodMk hcr)
    refine (hgij_int.const_mul 2).mono' (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      continuous_subtype_val).aestronglyMeasurable.mul hinn).norm ?_
    filter_upwards [hd'.2.1] with z hdz
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hza_le z)).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((norm_sub_le _ _).trans (by linarith [hp_norm n z.1 z.2, hdz]))
        (norm_crossProd3_le _ _) (norm_nonneg _) (by norm_num)))
  have hi_t2 : Integrable (fun z : S2 ↦
      ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖)
      sphereMeasure2 := ((hlp_pn n i).sub (hw.2.1 i)).norm.integrable_mul (hw.2.1 j).norm
  have hi_t3 : Integrable (fun z : S2 ↦
      ‖sphereVecGrad i (p n) z.1‖ * ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖)
      sphereMeasure2 := (hlp_pn n i).norm.integrable_mul ((hlp_pn n j).sub (hw.2.1 j)).norm
  have h12 : Integrable (fun z : S2 ↦
      |z.1 a * ⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫| +
      ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖)
      sphereMeasure2 := hi_t1.add hi_t2
  have h123 : Integrable (fun z : S2 ↦
      (|z.1 a * ⟪p n z.1 - d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫| +
      ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖) +
      ‖sphereVecGrad i (p n) z.1‖ * ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖)
      sphereMeasure2 := h12.add hi_t3
  have habs_le : |∫ z : S2, (z.1 a *
      ⟪p n z.1, crossProd3 (sphereVecGrad i (p n) z.1) (sphereVecGrad j (p n) z.1)⟫ -
      z.1 a * ⟪d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫)
      ∂sphereMeasure2| ≤
      (∫ z : S2, |z.1 a * ⟪p n z.1 - d z.1,
        crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫| ∂sphereMeasure2) +
      (∫ z : S2, ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ * ‖weakSphereGrad d j z.1‖
        ∂sphereMeasure2) +
      (∫ z : S2, ‖sphereVecGrad i (p n) z.1‖ * ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖
        ∂sphereMeasure2) := by
    have hnorm := norm_integral_le_integral_norm (f := fun z : S2 ↦
      z.1 a * ⟪p n z.1, crossProd3 (sphereVecGrad i (p n) z.1) (sphereVecGrad j (p n) z.1)⟫ -
      z.1 a * ⟪d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫)
      (μ := sphereMeasure2)
    have hmono := integral_mono (hint_n.sub hint_d).norm h123 fun z ↦ by
      simpa [Real.norm_eq_abs] using hdiff_tri z
    rw [integral_add h12 hi_t3, integral_add hi_t1 hi_t2] at hmono
    exact hnorm.trans hmono
  have hcs2 := integral_mul_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ((((hlp_pn n i).sub (hw.2.1 i)).norm.integrable_mul
      ((hlp_pn n i).sub (hw.2.1 i)).norm).congr (.of_forall fun _ ↦ (sq _).symm)) hgj_sq hi_t2
  have hcs3 := integral_mul_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (((hlp_pn n i).norm.integrable_mul (hlp_pn n i).norm).congr (.of_forall fun _ ↦ (sq _).symm))
    ((((hlp_pn n j).sub (hw.2.1 j)).norm.integrable_mul
      ((hlp_pn n j).sub (hw.2.1 j)).norm).congr (.of_forall fun _ ↦ (sq _).symm)) hi_t3
  have hgni_le : (∫ z : S2, ‖sphereVecGrad i (p n) z.1‖ ^ 2 ∂sphereMeasure2) ≤
      2 * (∫ z : S2, ‖weakSphereGrad d i z.1‖ ^ 2 ∂sphereMeasure2) +
      2 * (∫ z : S2, ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ ^ 2 ∂sphereMeasure2) := by
    have hi_e : Integrable (fun z : S2 ↦ ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ ^ 2)
        sphereMeasure2 :=
      (((hlp_pn n i).sub (hw.2.1 i)).norm.integrable_mul
        ((hlp_pn n i).sub (hw.2.1 i)).norm).congr (.of_forall fun _ ↦ (sq _).symm)
    have hi_sum : Integrable (fun z : S2 ↦ 2 * ‖weakSphereGrad d i z.1‖ ^ 2 +
        2 * ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ ^ 2) sphereMeasure2 :=
      (hgi_sq.const_mul 2).add (hi_e.const_mul 2)
    have hle := integral_mono
      (((hlp_pn n i).norm.integrable_mul (hlp_pn n i).norm).congr (.of_forall fun _ ↦ (sq _).symm))
      hi_sum fun z ↦ by
        have htri : ‖sphereVecGrad i (p n) z.1‖ ≤
            ‖weakSphereGrad d i z.1‖ + ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ := by
          have := norm_add_le (weakSphereGrad d i z.1)
            (sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1)
          simpa using this
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖weakSphereGrad d i z.1‖ -
          ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖)]
    rwa [integral_add (hgi_sq.const_mul 2) (hi_e.const_mul 2), integral_const_mul,
      integral_const_mul] at hle
  have hcs3' : Real.sqrt (∫ z : S2, ‖sphereVecGrad i (p n) z.1‖ ^ 2 ∂sphereMeasure2) *
      Real.sqrt (∫ z : S2, ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖ ^ 2
        ∂sphereMeasure2) ≤
      Real.sqrt (2 * (∫ z : S2, ‖weakSphereGrad d i z.1‖ ^ 2 ∂sphereMeasure2) +
        2 * (∫ z : S2, ‖sphereVecGrad i (p n) z.1 - weakSphereGrad d i z.1‖ ^ 2 ∂sphereMeasure2)) *
      Real.sqrt (∫ z : S2, ‖sphereVecGrad j (p n) z.1 - weakSphereGrad d j z.1‖ ^ 2
        ∂sphereMeasure2) := by
    gcongr
  dsimp only [Pi.sub_apply] at hcs2 hcs3
  linarith [habs_le, hcs2, hcs3, hcs3']

/-- **Brezis–Nirenberg $H^1(\mathbb{S}^2; \mathbb{S}^2)$ degree quantization** proved under
standard Lean axioms: every Sobolev sphere map $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$ satisfies
$\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$ for a unique integer $q \in \mathbb{Z}$. -/
theorem brezisNirenberg_sphereH1_degree_proof {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    ∃! q : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ) := by
  have hd' := (memSphereMapH1_def ..).mp hd
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd'.1)
  have hd_int : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2 := hw.1.integrable one_le_two
  obtain ⟨ε, -, hε_tend, hε_half, hε_unif, hae_moll, hae_proj⟩ := exists_projMoll_seq hd
  let p : ℕ → Vec3 → Vec3 := fun n ↦ projMoll (ε n) d
  have hp_cd : ∀ n, ContDiffOn ℝ 1 (p n) W0 :=
    fun n ↦ contDiffOn_projMoll hd_int fun z hz ↦ (hε_half n z hz).1
  have hp_norm : ∀ n, ∀ z ∈ S2, ‖p n z‖ = 1 :=
    fun n z hz ↦ norm_projMoll_eq_one (fun w hw ↦ (hε_half n w hw).1) hz
  have hg_L2 : ∀ k : Fin 3, Tendsto (fun n ↦ ∫ z : S2,
      ‖sphereVecGrad k (p n) z.1 - weakSphereGrad d k z.1‖ ^ 2 ∂sphereMeasure2) atTop (𝓝 0) :=
    fun k ↦ sphereVecGrad_projMoll_tendsto_L2 hd hε_tend hε_half hε_unif hae_moll k
  have ht0 := jacobian_term_tendsto hd hp_cd hp_norm hae_proj hg_L2 0 1 2
  have ht1 := jacobian_term_tendsto hd hp_cd hp_norm hae_proj hg_L2 1 2 0
  have ht2 := jacobian_term_tendsto hd hp_cd hp_norm hae_proj hg_L2 2 0 1
  have hjac_n : ∀ n, sphereJacobianIntegral (p n) =
      (∫ z : S2, z.1 0 * ⟪p n z.1, crossProd3 (sphereVecGrad 1 (p n) z.1)
        (sphereVecGrad 2 (p n) z.1)⟫ ∂sphereMeasure2) +
      (∫ z : S2, z.1 1 * ⟪p n z.1, crossProd3 (sphereVecGrad 2 (p n) z.1)
        (sphereVecGrad 0 (p n) z.1)⟫ ∂sphereMeasure2) +
      (∫ z : S2, z.1 2 * ⟪p n z.1, crossProd3 (sphereVecGrad 0 (p n) z.1)
        (sphereVecGrad 1 (p n) z.1)⟫ ∂sphereMeasure2) := fun n ↦ by
    rw [sphereJacobianIntegral_def]
    have hae : ∀ᵐ z : S2 ∂sphereMeasure2,
        ∀ k : Fin 3, weakSphereGrad (p n) k z.1 = sphereVecGrad k (p n) z.1 :=
      ae_all_iff.mpr fun k ↦
        weakSphereGrad_ae_eq_sphereVecGrad isClosed_singleton.isOpen_compl
          sphere_subset_compl_zero (hp_cd n) k
    simp_rw [inner_add_right, real_inner_smul_right]
    have hcongr_n : (fun z : S2 ↦
        z.1 0 * ⟪p n z.1, crossProd3 (weakSphereGrad (p n) 1 z.1) (weakSphereGrad (p n) 2 z.1)⟫ +
        z.1 1 * ⟪p n z.1, crossProd3 (weakSphereGrad (p n) 2 z.1) (weakSphereGrad (p n) 0 z.1)⟫ +
        z.1 2 * ⟪p n z.1, crossProd3 (weakSphereGrad (p n) 0 z.1) (weakSphereGrad (p n) 1 z.1)⟫)
        =ᵐ[sphereMeasure2] (fun z : S2 ↦
        z.1 0 * ⟪p n z.1, crossProd3 (sphereVecGrad 1 (p n) z.1) (sphereVecGrad 2 (p n) z.1)⟫ +
        z.1 1 * ⟪p n z.1, crossProd3 (sphereVecGrad 2 (p n) z.1) (sphereVecGrad 0 (p n) z.1)⟫ +
        z.1 2 * ⟪p n z.1, crossProd3 (sphereVecGrad 0 (p n) z.1) (sphereVecGrad 1 (p n) z.1)⟫) :=
      hae.mono fun z hz ↦ by simp only [hz 0, hz 1, hz 2]
    rw [integral_congr_ae hcongr_n]
    have hcont_t : ∀ a i j : Fin 3, Integrable (fun z : S2 ↦ z.1 a *
        ⟪p n z.1, crossProd3 (sphereVecGrad i (p n) z.1) (sphereVecGrad j (p n) z.1)⟫)
        sphereMeasure2 := fun a i j ↦ by
      have hpc := (hp_cd n).continuousOn.comp_continuous continuous_subtype_val
        fun z ↦ sphere_subset_compl_zero z.2
      have hsvg : ∀ k : Fin 3, Continuous (fun z : S2 ↦ sphereVecGrad k (p n) z.1) := fun k ↦ by
        simp_rw [sphereVecGrad_def]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
        exact continuous_sphereGrad_on_sphere isClosed_singleton.isOpen_compl
          sphere_subset_compl_zero
          ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp (hp_cd n) (mapsTo_univ _ _)) k
      have hcr : Continuous (fun uv : Vec3 × Vec3 ↦ crossProd3 uv.1 uv.2) := by
        simp_rw [crossProd3_def]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
        fin_cases α
        · exact (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd)).sub
            (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd))
        · exact (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd)).sub
            (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd))
        · exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd)).sub
            (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd))
      exact (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtype_val).mul
        (hpc.inner (hcr.comp ((hsvg i).prodMk (hsvg j))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hi01 : Integrable (fun z : S2 ↦
        z.1 0 * ⟪p n z.1, crossProd3 (sphereVecGrad 1 (p n) z.1) (sphereVecGrad 2 (p n) z.1)⟫ +
        z.1 1 * ⟪p n z.1, crossProd3 (sphereVecGrad 2 (p n) z.1) (sphereVecGrad 0 (p n) z.1)⟫)
        sphereMeasure2 := (hcont_t 0 1 2).add (hcont_t 1 2 0)
    rw [integral_add hi01 (hcont_t 2 0 1), integral_add (hcont_t 0 1 2) (hcont_t 1 2 0)]
  have hjac_d : sphereJacobianIntegral d =
      (∫ z : S2, z.1 0 * ⟪d z.1, crossProd3 (weakSphereGrad d 1 z.1) (weakSphereGrad d 2 z.1)⟫
        ∂sphereMeasure2) +
      (∫ z : S2, z.1 1 * ⟪d z.1, crossProd3 (weakSphereGrad d 2 z.1) (weakSphereGrad d 0 z.1)⟫
        ∂sphereMeasure2) +
      (∫ z : S2, z.1 2 * ⟪d z.1, crossProd3 (weakSphereGrad d 0 z.1) (weakSphereGrad d 1 z.1)⟫
        ∂sphereMeasure2) := by
    rw [sphereJacobianIntegral_def]
    have hcr_cont : Continuous (fun uv : Vec3 × Vec3 ↦ crossProd3 uv.1 uv.2) := by
      simp_rw [crossProd3_def]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
      fin_cases α
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd)).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd))
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd)).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd))
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd)).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd))
    have hint_t : ∀ a i j : Fin 3, Integrable (fun z : S2 ↦ z.1 a *
        ⟪d z.1, crossProd3 (weakSphereGrad d i z.1) (weakSphereGrad d j z.1)⟫) sphereMeasure2 :=
      fun a i j ↦ by
        have hcr := hcr_cont.comp_aestronglyMeasurable
          ((hw.2.1 i).aestronglyMeasurable.prodMk (hw.2.1 j).aestronglyMeasurable)
        have hinn := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (hw.1.aestronglyMeasurable.prodMk hcr)
        refine ((hw.2.1 i).norm.integrable_mul (hw.2.1 j).norm).mono'
          (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
            continuous_subtype_val).aestronglyMeasurable.mul hinn) ?_
        filter_upwards [hd'.2.1] with z hdz
        rw [Real.norm_eq_abs, abs_mul]
        have hza : |z.1 a| ≤ 1 := by
          have := PiLp.norm_apply_le z.1 a
          rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] at this
        exact (mul_le_of_le_one_left (abs_nonneg _) hza).trans
          ((abs_real_inner_le_norm _ _).trans (by
            rw [hdz, one_mul]; exact norm_crossProd3_le _ _))
    have hi01 : Integrable (fun z : S2 ↦
        z.1 0 * ⟪d z.1, crossProd3 (weakSphereGrad d 1 z.1) (weakSphereGrad d 2 z.1)⟫ +
        z.1 1 * ⟪d z.1, crossProd3 (weakSphereGrad d 2 z.1) (weakSphereGrad d 0 z.1)⟫)
        sphereMeasure2 := (hint_t 0 1 2).add (hint_t 1 2 0)
    simp_rw [inner_add_right, real_inner_smul_right]
    rw [integral_add hi01 (hint_t 2 0 1), integral_add (hint_t 0 1 2) (hint_t 1 2 0)]
  have hjac_tend : Tendsto (fun n ↦ sphereJacobianIntegral (p n)) atTop
      (𝓝 (sphereJacobianIntegral d)) := by
    simp_rw [hjac_n, hjac_d]
    exact (ht0.add ht1).add ht2
  choose q hq using fun n ↦ smooth_sphereJacobianIntegral_quantization (hp_cd n) (hp_norm n)
  have hq_tend : Tendsto (fun n ↦ 4 * Real.pi * (q n : ℝ)) atTop (𝓝 (sphereJacobianIntegral d)) :=
    hjac_tend.congr fun n ↦ hq n
  have hev := (Metric.tendsto_atTop.mp hq_tend) (2 * Real.pi) (by positivity)
  obtain ⟨N, hN⟩ := hev
  have hconst : ∀ n ≥ N, q n = q N := fun n hn ↦ by
    have h1 : |4 * Real.pi * (q n : ℝ) - sphereJacobianIntegral d| < 2 * Real.pi := by
      simpa [Real.dist_eq] using hN n hn
    have h2 : |4 * Real.pi * (q N : ℝ) - sphereJacobianIntegral d| < 2 * Real.pi := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hdiff : |4 * Real.pi * ((q n - q N : ℤ) : ℝ)| < 4 * Real.pi := by
      have heq : 4 * Real.pi * ((q n - q N : ℤ) : ℝ) =
          (4 * Real.pi * (q n : ℝ) - sphereJacobianIntegral d) -
          (4 * Real.pi * (q N : ℝ) - sphereJacobianIntegral d) := by push_cast; ring
      rw [heq]
      exact (abs_sub _ _).trans_lt (by linarith)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)] at hdiff
    have hlt1 : |((q n - q N : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hlt_int : |q n - q N| < 1 := by exact_mod_cast hlt1
    rcases abs_lt.mp hlt_int with ⟨h1', h2'⟩
    omega
  have hEq : sphereJacobianIntegral d = 4 * Real.pi * (q N : ℝ) := by
    have hconst_tend : Tendsto (fun n ↦ 4 * Real.pi * (q n : ℝ)) atTop
        (𝓝 (4 * Real.pi * (q N : ℝ))) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by dsimp only; rw [hconst n hn]⟩)
    exact tendsto_nhds_unique hq_tend hconst_tend
  refine ⟨q N, hEq, fun q' hq' ↦ ?_⟩
  have hmul : 4 * Real.pi * (q' : ℝ) = 4 * Real.pi * (q N : ℝ) := hq'.symm.trans hEq
  exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) hmul

end PaperLib.EricksenLeslie
