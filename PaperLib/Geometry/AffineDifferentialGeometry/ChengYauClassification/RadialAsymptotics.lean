module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPot
public import PaperLib.Geometry.AffineDifferentialGeometry.RadialHomeomorphism

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-!
# Blaschke Normalization, Cone Asymptotics, and Master Reduction for Radial Potentials

Completes the radial-potential bridge from classical Cheng–Yau Monge–Ampère potentials on bounded
nonempty open convex domains `Ω ⊆ ℝⁿ` to complete contractible Blaschke-normalized hyperbolic
affine spheres asymptotic to arbitrary sharp open convex cones `C ⊆ V` in arbitrary universe `u`:

1. `TauCeti.isBlaschkeNormalized_radialPotential`: Blaschke volume-form normalization of
   `(radialImm u, 1)` with respect to `stdProdVol n` via the Hessian eigenbasis.
2. `TauCeti.isSharpConvexCone_radialCone`, `TauCeti.isAsymptoticToCone_radialImm`, and
   `TauCeti.existsUnique_ray_radialImm`: sharpness of `radialCone Ω`, properness, closed embedding,
   distance decay to `frontier (radialCone Ω)` via
   `ExactBarriers.neg_ge_rpow_of_ball_subset_chengYauPDE`, ray accumulation set equality, and
   unique positive-ray intersection.
3. `TauCeti.exists_cle_cone_radialCone` and `TauCeti.exists_ulift_hyperbolicAffineSphere`:
   unimodular `CLE` transport from `(ℝⁿ × ℝ, stdProdVol n, radialCone Ω)` to `(V, vol, C)` and
   universe lift from `Type 0` to `Type u` via `ULift` + `Homeomorph.pullbackChartedSpace`.
4. `TauCeti.cheng_yau_existence_of_potential_existence`: master reduction yielding the exact target
   statement of `cheng_yau_existence_hyperbolicAffineSphere` from existence and Blaschke-metric
   completeness of classical Cheng–Yau potentials.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set TopologicalSpace Topology InnerProductSpace
open scoped Bundle ContDiff Gradient Manifold Matrix RealInnerProductSpace Submodule

namespace TauCeti

universe u

/-! ### Standard product volume form and Blaschke normalization -/

section BlaschkeNormalization

variable {n : ℕ}

/-- Standard basis of `ℝⁿ × ℝ`, placing `(e_i, 0)` at `i.castSucc` and `(0, 1)` at `Fin.last n`. -/
noncomputable def stdProdBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ)).reindex
    ((Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.equivPUnit (Fin 1)).symm).trans
      finSumFinEquiv)

/-- Standard volume form on `ℝⁿ × ℝ` associated to `stdProdBasis n`. -/
noncomputable def stdProdVol (n : ℕ) :
    AlternatingMap ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ (Fin (n + 1)) :=
  (stdProdBasis n).det

@[simp]
lemma stdProdVol_self (n : ℕ) : stdProdVol n (stdProdBasis n) = 1 :=
  (stdProdBasis n).det_self

lemma stdProdVol_ne_zero (n : ℕ) : stdProdVol n ≠ 0 := fun h ↦ by
  have h1 := stdProdVol_self n
  rw [h] at h1
  simp at h1

lemma stdProdBasis_repr_castSucc (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (c : ℝ) (i : Fin n) :
    (stdProdBasis n).repr (w, c) i.castSucc = w i := by
  have hcast : finSumFinEquiv.symm i.castSucc = Sum.inl i := by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [finSumFinEquiv_apply_left]
  simp only [stdProdBasis, Module.Basis.repr_reindex_apply, Equiv.symm_trans_apply,
    hcast, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm,
    Equiv.refl_apply, Module.Basis.prod_repr_inl]
  rfl

lemma stdProdBasis_repr_last (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (stdProdBasis n).repr (w, c) (Fin.last n) = c := by
  have hlast : finSumFinEquiv.symm (Fin.last n) = Sum.inr (0 : Fin 1) := by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [finSumFinEquiv_apply_right]
  simp only [stdProdBasis, Module.Basis.repr_reindex_apply, Equiv.symm_trans_apply,
    hlast, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
    Module.Basis.prod_repr_inr, Module.Basis.singleton_repr]

/-- The radial graph immersion is Blaschke-normalized for `stdProdVol n` and `lam = 1`. -/
theorem isBlaschkeNormalized_radialPotential
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsChengYauPotential Ω.1 u) :
    let g := blaschkeMetric Ω u hu
    IsBlaschkeNormalized (stdProdVol n)
      (fun p : WithMetric g ↦ radialImm u p.ofWithMetric.1) 1 := by
  intro g
  refine isBlaschkeNormalized_of_exists_orthonormalBasis fun p ↦ ?_
  let x := p.ofWithMetric.1
  have hx : x ∈ Ω.1 := p.ofWithMetric.2
  have hneg : 0 < -u x := neg_pos.mpr (hu.neg_on x hx)
  let H := fderiv ℝ (∇ u) x
  have hH_sym : H.toLinearMap.IsSymmetric := hu.isSymmetric_hessian Ω.isOpen hx
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace_fin
  let w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hH_sym.eigenvectorBasis hdim
  let μ : Fin n → ℝ := hH_sym.eigenvalues hdim
  have hev_vec : ∀ i : Fin n, H (w i) = μ i • w i := fun i ↦ by
    simpa only [w, μ, ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id_eq] using
      hH_sym.apply_eigenvectorBasis hdim i
  have hμ_pos : ∀ i : Fin n, 0 < μ i := fun i ↦ by
    have hpos := hu.posDef_hessian x hx (w i) (w.orthonormal.ne_zero i)
    have h1 : ⟪H (w i), w i⟫_ℝ = μ i := by
      rw [hev_vec i, inner_smul_left, real_inner_self_eq_norm_sq, w.orthonormal.1 i, one_pow,
        conj_trivial, mul_one]
    linarith
  let s : Fin n → ℝ := fun i ↦ Real.sqrt ((-u x) / μ i)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (div_pos hneg (hμ_pos i))
  let toΩ : TangentSpace (𝓡 n) p ≃ₗ[ℝ] TangentSpace (𝓡 n) p.ofWithMetric :=
    LinearEquiv.ofLinearMap
      (mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric : WithMetric g → Ω) p).toLinearMap
      (mfderiv (𝓡 n) (𝓡 n) (WithMetric.toWithMetric g) p.ofWithMetric).toLinearMap
      (LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, WithMetric.mfderiv_ofWithMetric,
          WithMetric.mfderiv_toWithMetric]
        rfl)
      (LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, WithMetric.mfderiv_ofWithMetric,
          WithMetric.mfderiv_toWithMetric]
        rfl)
  let b_vec : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
    (w.toBasis.unitsSMul fun i ↦ Units.mk0 (s i) (hs_pos i).ne').map
      ((cyOpenVec p.ofWithMetric).symm.toLinearEquiv.trans toΩ.symm)
  have hb_map : ∀ i : Fin n,
      cyOpenVec p.ofWithMetric
        (mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric : WithMetric g → Ω) p (b_vec i)) =
        s i • w i := fun i ↦ by
    have h1 : mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric : WithMetric g → Ω) p (b_vec i) =
        toΩ (b_vec i) := rfl
    rw [h1]
    simp only [b_vec, Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
      Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
      OrthonormalBasis.coe_toBasis]
  have hb_orth : Orthonormal ℝ b_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithMetric.inner_def, blaschkeMetric_inner, hb_map i, hb_map j,
      map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    change (-u x)⁻¹ * (s i * (s j * ⟪H (w i), w j⟫_ℝ)) = _
    rw [hev_vec i, inner_smul_left, orthonormal_iff_ite.mp w.orthonormal i j]
    simp only [conj_trivial]
    split_ifs with hij
    · subst hij
      have hsq : s i * s i = (-u x) / μ i := Real.mul_self_sqrt (div_pos hneg (hμ_pos i)).le
      have hux_ne : u x ≠ 0 := (hu.neg_on x hx).ne
      calc (-u x)⁻¹ * (s i * (s i * (μ i * 1)))
          = (-u x)⁻¹ * ((s i * s i) * μ i) := by ring
        _ = (-u x)⁻¹ * (((-u x) / μ i) * μ i) := by rw [hsq]
        _ = 1 := by field_simp [hux_ne, (hμ_pos i).ne']
    · ring
  let e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p) := b_vec.toOrthonormalBasis hb_orth
  refine ⟨e, ?_⟩
  have hde : ∀ i : Fin n,
      mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialImm u q.ofWithMetric.1) p (e i) =
        ((-u x)⁻¹ * s i) • (w i, (0 : ℝ)) +
          ((-u x)⁻¹ * fderiv ℝ u x (s i • w i)) • radialImm u x := fun i ↦ by
    have h1 : mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialImm u q.ofWithMetric.1) p (e i) =
        fderiv ℝ (radialImm u) x (s i • w i) := by
      have he_eq : e i = b_vec i := by simp [e]
      rw [show (fun q : WithMetric g ↦ radialImm u q.ofWithMetric.1) =
          (radialImm u ∘ Subtype.val) ∘ WithMetric.ofWithMetric from rfl,
        WithMetric.mvfderiv_comp_ofWithMetric_apply (radialImm u ∘ Subtype.val) p (e i),
        cyMvfderiv_comp_open, he_eq, hb_map i]
    rw [h1, fderiv_radialImm_apply Ω.isOpen hu hx, show (s i • w i, (0 : ℝ)) =
      s i • (w i, (0 : ℝ)) by simp, smul_smul]
  let c : Fin n → ℝ := fun i ↦ (-u x)⁻¹ * fderiv ℝ u x (s i • w i)
  let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r col ↦ col.lastCases
      ((stdProdBasis n).repr (radialImm u x) r)
      (fun j ↦ (stdProdBasis n).repr (((-u x)⁻¹ * s j) • (w j, (0 : ℝ))) r)
  let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun a b ↦
      if a = b then 1
      else if a = Fin.last n then b.lastCases 0 c
      else 0
  have hM_eq : (stdProdBasis n).toMatrix
      (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n) × ℝ)
        (fun i ↦ mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialImm u q.ofWithMetric.1) p (e i))
        ((1 : ℝ) • radialImm u x)) = M₁ * M₂ := by
    ext r b
    rw [Module.Basis.toMatrix_apply, Matrix.mul_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · rw [Fin.snoc_last, one_smul]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [M₁, M₂]
      · intro a _ hane; simp [M₂, hane]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fin.snoc_castSucc, hde j, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul]
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_single j]
      · simp only [M₁, M₂, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
          (Fin.castSucc_ne_last j).symm, ↓reduceIte, mul_one, map_smul, Finsupp.smul_apply,
          smul_eq_mul, c]
        ring
      · intro k _ hkj
        have hne : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_inj.mp h)
        simp [M₂, hne, Fin.castSucc_ne_last]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdetM₂ : M₂.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M₂ (fun a b hab ↦ by
      rw [OrderDual.toDual_lt_toDual] at hab
      have hne : a ≠ b := hab.ne
      have hnl : a ≠ Fin.last n := (lt_of_lt_of_le hab (Fin.le_last b)).ne
      simp [M₂, hne, hnl])]
    simp [M₂]
  have hdetM₁ : M₁.det = (-u x)⁻¹ *
      (Matrix.of fun i j : Fin n ↦ ((-u x)⁻¹ * s j) * w j i).det := by
    have hlast_entry : M₁ (Fin.last n) (Fin.last n) = (-u x)⁻¹ := by
      have hrad_eta : radialImm u x = ((radialImm u x).1, (radialImm u x).2) := rfl
      simp only [M₁, Matrix.of_apply, Fin.lastCases_last]
      rw [hrad_eta, stdProdBasis_repr_last, radialImm_snd]
    rw [Matrix.det_succ_row M₁ (Fin.last n)]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, hlast_entry]
      congr 1
      have hsub : M₁.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
          Matrix.of fun i j : Fin n ↦ ((-u x)⁻¹ * s j) * w j i := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, M₁, Matrix.of_apply,
          Fin.lastCases_castSucc, map_smul, Finsupp.smul_apply, smul_eq_mul,
          stdProdBasis_repr_castSucc]
      rw [hsub]
    · intro col _ hcol
      refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_) col hcol
      simp only [M₁, Matrix.of_apply, Fin.lastCases_castSucc, map_smul, Finsupp.smul_apply,
        smul_eq_mul, stdProdBasis_repr_last, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ w j i
  have hW_orth : |W.det| = 1 := by
    have hWTW : Wᵀ * W = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, W, Matrix.of_apply]
      rw [← (orthonormal_iff_ite.mp w.orthonormal) i j, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hsq : W.det ^ 2 = 1 := by
      have := congrArg Matrix.det hWTW
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      linarith [sq W.det]
    exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hdet_n : (Matrix.of fun i j : Fin n ↦ ((-u x)⁻¹ * s j) * w j i).det =
      (∏ j : Fin n, (-u x)⁻¹ * s j) * W.det := by
    have hmul : (Matrix.of fun i j : Fin n ↦ ((-u x)⁻¹ * s j) * w j i) =
        W * Matrix.diagonal (fun j ↦ (-u x)⁻¹ * s j) := by
      ext i j
      simp [W, Matrix.mul_diagonal, mul_comm]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  rw [stdProdVol, Module.Basis.det_apply, hM_eq, Matrix.det_mul, hdetM₂, mul_one, hdetM₁, hdet_n,
    abs_mul, abs_mul, hW_orth, mul_one]
  have hprod_pos : 0 < (-u x)⁻¹ * ∏ j : Fin n, (-u x)⁻¹ * s j :=
    mul_pos (inv_pos.mpr hneg) (Finset.prod_pos fun j _ ↦ mul_pos (inv_pos.mpr hneg) (hs_pos j))
  rw [abs_of_pos (inv_pos.mpr hneg),
    abs_of_pos (Finset.prod_pos fun j _ ↦ mul_pos (inv_pos.mpr hneg) (hs_pos j))]
  have hdetH : H.det = ∏ j : Fin n, μ j := by
    rw [ContinuousLinearMap.det]
    simpa [μ] using hH_sym.det_eq_prod_eigenvalues hdim
  have hsq1 : ((-u x)⁻¹ * ∏ j : Fin n, (-u x)⁻¹ * s j) ^ 2 = 1 := by
    rw [mul_pow, ← Finset.prod_pow]
    have hterm : ∀ j : Fin n, ((-u x)⁻¹ * s j) ^ 2 = (-u x)⁻¹ * (μ j)⁻¹ := fun j ↦ by
      rw [mul_pow, Real.sq_sqrt (div_pos hneg (hμ_pos j)).le]
      field_simp [hneg.ne', (hμ_pos j).ne']
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_inv_distrib, ← hdetH]
    have hpde := hu.pde x hx
    calc ((-u x)⁻¹) ^ 2 * (((-u x)⁻¹) ^ n * H.det⁻¹)
        = ((-u x) ^ (n + 2) * H.det)⁻¹ := by
          rw [mul_inv, pow_add, mul_inv, inv_pow, inv_pow]; ring
      _ = 1⁻¹ := by rw [hpde]
      _ = 1 := inv_one
  exact (sq_eq_one_iff.mp hsq1).resolve_right (by linarith)

end BlaschkeNormalization

/-! ### Radial cone, cone asymptoticity, and unique positive-ray intersection -/

section RadialConeAsymptotics

variable {n : ℕ}

/-- The open cone `{(y, t) ∈ ℝⁿ × ℝ | 0 < t ∧ t⁻¹ • y ∈ Ω}` over a subset `Ω ⊆ ℝⁿ`. -/
def radialCone (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ω}

@[simp]
lemma mem_radialCone_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ radialCone Ω ↔ 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ω := Iff.rfl

lemma closure_radialCone_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    closure (radialCone Ω) =
      {(0 : EuclideanSpace ℝ (Fin n) × ℝ)} ∪ {p | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ closure Ω} := by
  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ω, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall 0
    refine ⟨max R 1, by positivity, fun x hx ↦ ?_⟩
    exact (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 1)
  ext ⟨y, t⟩
  constructor
  · intro hcl
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hcl
    have ht_nonneg : 0 ≤ t :=
      ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp hseq_lim)
        (Eventually.of_forall fun k ↦ (hseq_mem k).1.le)
    rcases ht_nonneg.eq_or_lt with rfl | ht_pos
    · left
      have hy0 : y = 0 := by
        have hnorm : Tendsto (fun k ↦ ‖(seq k).1‖) atTop (𝓝 0) := by
          refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa using (continuous_snd.continuousAt.tendsto.comp hseq_lim).mul_const R)
          have htk := (hseq_mem k).1
          have hxk := hR _ (hseq_mem k).2
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htk.le)] at hxk
          calc ‖(seq k).1‖ = (seq k).2 * ((seq k).2⁻¹ * ‖(seq k).1‖) := by
                field_simp [htk.ne']
            _ ≤ (seq k).2 * R := mul_le_mul_of_nonneg_left hxk htk.le
        have hlim : Tendsto (fun k ↦ ‖(seq k).1‖) atTop (𝓝 ‖y‖) :=
          (continuous_fst.continuousAt.tendsto.comp hseq_lim).norm
        exact norm_eq_zero.mp (tendsto_nhds_unique hlim hnorm)
      simp [hy0]
    · right
      refine ⟨ht_pos, mem_closure_iff_seq_limit.mpr ⟨fun k ↦ (seq k).2⁻¹ • (seq k).1,
        fun k ↦ (hseq_mem k).2, ?_⟩⟩
      exact ((continuous_snd.continuousAt.tendsto.comp hseq_lim).inv₀ ht_pos.ne').smul
        (continuous_fst.continuousAt.tendsto.comp hseq_lim)
  · rintro (h0 | ⟨ht_pos, hy_cl⟩)
    · simp only [mem_singleton_iff] at h0
      rw [h0]
      obtain ⟨x₀, hx₀⟩ := hΩ_ne
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun k ↦ (((k : ℝ) + 1)⁻¹ • x₀, ((k : ℝ) + 1)⁻¹), fun k ↦ ?_, ?_⟩
      · have hk : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
        refine ⟨hk, ?_⟩
        simp [smul_smul, mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0), hx₀]
      · have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Prod.zero_eq_mk] using (hinv.smul_const x₀).prodMk_nhds hinv
    · rw [mem_closure_iff_seq_limit] at hy_cl ⊢
      obtain ⟨seq, hseq_mem, hseq_lim⟩ := hy_cl
      refine ⟨fun k ↦ (t • seq k, t), fun k ↦ ⟨ht_pos, by
        simp [smul_smul, inv_mul_cancel₀ ht_pos.ne', hseq_mem k]⟩, ?_⟩
      simpa [smul_smul, mul_inv_cancel₀ ht_pos.ne'] using
        ((tendsto_const_nhds (x := t)).smul hseq_lim).prodMk_nhds (tendsto_const_nhds (x := t))

/-- The open cone over a bounded nonempty open convex set `Ω ⊆ ℝⁿ` is a sharp open convex cone. -/
theorem isSharpConvexCone_radialCone {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsSharpConvexCone (radialCone Ω) := by
  have hopen : IsOpen (radialCone Ω) := by
    let U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | 0 < p.2}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2⁻¹ • p.1) U :=
      (continuousOn_snd.inv₀ fun p (hp : p ∈ U) ↦ (hp : 0 < p.2).ne').smul continuousOn_fst
    exact hcont.isOpen_inter_preimage hU hΩ_open
  have ⟨x₀, hx₀⟩ := hΩ_ne
  refine ⟨hopen, ⟨(x₀, 1), zero_lt_one, by simpa using hx₀⟩, ?_, by simp, ?_, ?_⟩
  · intro ⟨y₁, t₁⟩ h₁ ⟨y₂, t₂⟩ h₂ a b ha hb hab
    have ht : 0 < a * t₁ + b * t₂ := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using h₂.1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' h₁.1) (mul_nonneg hb h₂.1.le)
    refine ⟨ht, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hcomb : (a * t₁ + b * t₂)⁻¹ • (a • y₁ + b • y₂) =
        ((a * t₁) / (a * t₁ + b * t₂)) • (t₁⁻¹ • y₁) +
          ((b * t₂) / (a * t₁ + b * t₂)) • (t₂⁻¹ • y₂) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [ht.ne', h₁.1.ne', h₂.1.ne']
    rw [hcomb]
    exact hΩ_conv h₁.2 h₂.2 (div_nonneg (mul_nonneg ha h₁.1.le) ht.le)
      (div_nonneg (mul_nonneg hb h₂.1.le) ht.le)
      (by field_simp [ht.ne'])
  · intro ⟨y, t⟩ ⟨ht, hy⟩ s hs
    refine ⟨mul_pos hs ht, ?_⟩
    simpa [smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hs.ne'] using hy
  · intro ⟨y, t⟩ hcl hncl
    rw [closure_radialCone_eq hΩ_ne hΩ_bdd] at hcl hncl
    rcases hcl with h0 | ⟨ht, _⟩
    · exact h0
    · rcases hncl with h0 | ⟨hnt, _⟩
      · exact neg_eq_zero.mp h0
      · exfalso; simp only [Prod.snd_neg] at hnt; linarith

lemma frontier_radialCone_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    frontier (radialCone Ω) =
      {(0 : EuclideanSpace ℝ (Fin n) × ℝ)} ∪ {p | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ frontier Ω} := by
  have hC := isSharpConvexCone_radialCone hΩ_open hΩ_ne hΩ_conv hΩ_bdd
  rw [hC.frontier_eq, closure_radialCone_eq hΩ_ne hΩ_bdd]
  ext ⟨y, t⟩
  simp only [Set.mem_sdiff, mem_union, mem_singleton_iff, Set.mem_ofPred_eq, mem_radialCone_iff,
    frontier, hΩ_open.interior_eq]
  constructor
  · rintro ⟨h0 | ⟨ht, hcl⟩, hnot⟩
    · exact Or.inl h0
    · exact Or.inr ⟨ht, hcl, fun hy ↦ hnot ⟨ht, hy⟩⟩
  · rintro (h0 | ⟨ht, hcl, hnot⟩)
    · exact ⟨Or.inl h0, fun h ↦ by rw [Prod.mk_eq_zero] at h0; exact lt_irrefl 0 (h0.2 ▸ h.1)⟩
    · exact ⟨Or.inr ⟨ht, hcl⟩, fun h ↦ hnot h.2⟩

private lemma ball_infDist_frontier_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ball x (Metric.infDist x (frontier Ω)) ⊆ Ω := by
  intro y hy
  by_contra hy_not
  -- The segment from `x ∈ Ω` to `y ∉ Ω` hits `frontier Ω`
  let s : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (1 - t) • x + t • y ∈ Ω}
  have hs0 : (0 : ℝ) ∈ s := ⟨left_mem_Icc.mpr zero_le_one, by simpa using hx⟩
  have hsbdd : BddAbove s := ⟨1, fun t ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup s
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hsbdd hs0, csSup_le ⟨0, hs0⟩ fun t ht ↦ ht.1.2⟩
  let z : EuclideanSpace ℝ (Fin n) := (1 - t₀) • x + t₀ • y
  have hz_cl : z ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxy : x = y
    · exact ⟨x, hx, by simpa [z, hxy, ← add_smul] using hε⟩
    · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
      have hδ : 0 < ε / ‖y - x‖ := div_pos hε hnorm_pos
      obtain ⟨t, ht_s, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, hs0⟩ (sub_lt_self t₀ hδ)
      refine ⟨(1 - t) • x + t • y, ht_s.2, ?_⟩
      have hdiff : z - ((1 - t) • x + t • y) = (t₀ - t) • (y - x) := by module
      rw [dist_eq_norm, hdiff, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (le_csSup hsbdd ht_s))]
      calc (t₀ - t) * ‖y - x‖ < (ε / ‖y - x‖) * ‖y - x‖ :=
            mul_lt_mul_of_pos_right (by linarith) hnorm_pos
        _ = ε := div_mul_cancel₀ ε hnorm_pos.ne'
  have hz_not : z ∉ Ω := by
    intro hzΩ
    have ht₀_lt : t₀ < 1 := by
      rcases ht₀_mem.2.eq_or_lt with heq | hlt
      · exfalso; exact hy_not (by simpa [z, heq] using hzΩ)
      · exact hlt
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hopen : IsOpen ((fun t : ℝ ↦ (1 - t) • x + t • y) ⁻¹' Ω) := hΩ_open.preimage hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen t₀ hzΩ
    let t₁ := min 1 (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_mem : t₁ ∈ s := ⟨⟨ht₀_mem.1.trans ht₁_gt.le, min_le_left _ _⟩,
      hδ (by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁_gt.le)]
        have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
        linarith)⟩
    exact not_lt_of_ge (le_csSup hsbdd ht₁_mem) ht₁_gt
  have hz_fr : z ∈ frontier Ω := ⟨hz_cl, by rwa [hΩ_open.interior_eq]⟩
  have hdist_le : dist x z ≤ dist x y := by
    have hdiff : x - z = t₀ • (x - y) := by dsimp only [z]; module
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht₀_mem.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.2
  have hinf := Metric.infDist_le_dist_of_mem (x := x) hz_fr
  rw [mem_ball, dist_comm] at hy
  linarith

private lemma isAsymptoticToCone_comp_homeomorph_radial {X Y V : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {f : X → V} (hf : IsAsymptoticToCone C f) (e : Y ≃ₜ X) :
    IsAsymptoticToCone C (f ∘ e) := by
  have he_cocomp : Tendsto e (cocompact Y) (cocompact X) := by
    rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    filter_upwards [(hK.image e.symm.continuous).compl_mem_cocompact] with y hy hmem
    exact hy ⟨e y, hmem, e.symm_apply_apply y⟩
  refine ⟨by rw [range_comp, e.range_coe, image_univ]; exact hf.range_subset,
    hf.isClosedEmbedding.comp e.isClosedEmbedding, hf.isProperMap.comp e.isProperMap,
    hf.tendsto_infDist.comp he_cocomp, ?_⟩
  ext v; simp only [mem_rayAccumulationSet_iff]
  constructor
  · rintro ⟨hv0, hacc⟩
    have hv_mem : v ∈ rayAccumulationSet f := ⟨hv0, fun U hU K hK ↦ by
      obtain ⟨y, hy, c, hc, hmem⟩ := hacc hU (hK.image e.symm.continuous)
      exact ⟨e y, fun hmemK ↦ hy ⟨e y, hmemK, e.symm_apply_apply y⟩, c, hc, hmem⟩⟩
    rwa [hf.rayAccumulationSet_eq] at hv_mem
  · intro hv
    have hv' : v ∈ rayAccumulationSet f := by rwa [hf.rayAccumulationSet_eq]
    refine ⟨hv'.1, fun U hU K hK ↦ ?_⟩
    obtain ⟨x, hx, c, hc, hmem⟩ := hv'.2 hU (hK.image e.continuous)
    exact ⟨e.symm x, fun hy ↦ hx ⟨e.symm x, hy, e.apply_symm_apply x⟩, c, hc, by
      simpa [comp_apply] using hmem⟩

/-- The radial graph immersion `radialImm u` on `WithMetric (blaschkeMetric Ω u hu)` is asymptotic
to `radialCone Ω`. -/
theorem isAsymptoticToCone_radialImm (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.1.Nonempty) (hΩ_conv : Convex ℝ Ω.1)
    (hΩ_bdd : Bornology.IsBounded Ω.1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsChengYauPotential Ω.1 u) :
    let g := blaschkeMetric Ω u hu
    IsAsymptoticToCone (radialCone Ω.1)
      (fun p : WithMetric g ↦ radialImm u p.ofWithMetric.1) := by
  intro g
  have hΩ_open : IsOpen Ω.1 := Ω.isOpen
  have hC := isSharpConvexCone_radialCone hΩ_open hΩ_ne hΩ_conv hΩ_bdd
  -- Work on `Ω` first, then pull back along `WithMetric.homeomorph g`
  suffices hΩ_asymp : IsAsymptoticToCone (radialCone Ω.1) (fun p : Ω ↦ radialImm u p.1) by
    simpa [Function.comp_def] using
      isAsymptoticToCone_comp_homeomorph_radial hΩ_asymp (WithMetric.homeomorph g)
  have hf_cont : Continuous (fun p : Ω ↦ radialImm u p.1) :=
    (contMDiff_comp_subtype_val_of_contDiffOn (contDiffOn_radialImm hu)).continuous
  have hf_inj : Injective (fun p : Ω ↦ radialImm u p.1) := fun p q hpq ↦ by
    have hsnd : (-u p.1)⁻¹ = (-u q.1)⁻¹ := by simpa only [radialImm_snd] using congrArg Prod.snd hpq
    have hfst : (-u p.1)⁻¹ • p.1 = (-u q.1)⁻¹ • q.1 := by
      simpa only [radialImm_fst] using congrArg Prod.fst hpq
    have hne : (-u p.1)⁻¹ ≠ 0 := inv_ne_zero (neg_pos.mpr (hu.neg_on p.1 p.2)).ne'
    rw [← hsnd] at hfst
    exact Subtype.ext (smul_right_injective _ hne hfst)
  have hf_range : Set.range (fun p : Ω ↦ radialImm u p.1) ⊆ radialCone Ω.1 := by
    rintro _ ⟨p, rfl⟩
    have hneg_pos : 0 < -u p.1 := neg_pos.mpr (hu.neg_on p.1 p.2)
    refine ⟨by simpa [radialImm_snd] using inv_pos.mpr hneg_pos, ?_⟩
    rw [radialImm_fst, radialImm_snd, smul_smul, inv_inv, mul_inv_cancel₀ hneg_pos.ne', one_smul]
    exact p.2
  have hprop : IsProperMap (fun p : Ω ↦ radialImm u p.1) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K hK ↦ ?_⟩
    obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ v ∈ K, ‖v‖ ≤ R := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨max R 1, by positivity, fun v hv ↦ ?_⟩
      exact (mem_closedBall_zero_iff.mp (hR hv)).trans (le_max_left R 1)
    let S : Set (EuclideanSpace ℝ (Fin n)) := closure Ω.1 ∩ {x | u x ≤ -R⁻¹}
    have hS_comp : IsCompact S := by
      have hcl_comp : IsCompact (closure Ω.1) := hΩ_bdd.isCompact_closure
      have hpre := hu.continuousOn.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Iic (a := -R⁻¹))
      exact hcl_comp.of_isClosed_subset hpre inter_subset_left
    have hS_sub : S ⊆ Ω.1 := fun x ⟨hx_cl, hxu⟩ ↦ by
      change u x ≤ -R⁻¹ at hxu
      by_contra hx_not
      have hfr : x ∈ frontier Ω.1 := ⟨hx_cl, by rwa [hΩ_open.interior_eq]⟩
      have h0 := hu.zero_on_frontier x hfr
      have hpos : 0 < R⁻¹ := inv_pos.mpr hR_pos
      linarith
    have hSΩ_comp : IsCompact ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' S) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
        Set.image_preimage_eq_iff.mpr (by
          intro x hx; exact ⟨⟨x, hS_sub hx⟩, rfl⟩)]
      exact hS_comp
    refine hSΩ_comp.of_isClosed_subset (hK.isClosed.preimage hf_cont) fun p hp ↦ ?_
    refine ⟨subset_closure p.2, ?_⟩
    change u p.1 ≤ -R⁻¹
    have hnorm : ‖radialImm u p.1‖ ≤ R := hR _ hp
    have hsnd : (-u p.1)⁻¹ ≤ R := by
      have h1 : ‖(radialImm u p.1).2‖ ≤ ‖radialImm u p.1‖ := norm_snd_le _
      rw [radialImm_snd, Real.norm_of_nonneg (inv_pos.mpr (neg_pos.mpr (hu.neg_on p.1 p.2))).le]
        at h1
      exact h1.trans hnorm
    have hneg_pos : 0 < -u p.1 := neg_pos.mpr (hu.neg_on p.1 p.2)
    have hge : R⁻¹ ≤ -u p.1 := by
      rw [inv_le_comm₀ hR_pos hneg_pos]
      exact hsnd
    linarith
  have hce : Topology.IsClosedEmbedding (fun p : Ω ↦ radialImm u p.1) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hf_cont hf_inj hprop.isClosedMap
  have hfr_ne : (frontier Ω.1).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall x₀
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hv_norm : ‖v‖ = 1 := by simp [v]
    let y : EuclideanSpace ℝ (Fin n) := x₀ + (max R 0 + 1) • v
    have hy_not : y ∉ Ω.1 := fun hyΩ ↦ by
      have hle := mem_closedBall.mp (hR hyΩ)
      rw [dist_eq_norm, show y - x₀ = (max R 0 + 1) • v by simp [y], norm_smul, hv_norm,
        mul_one, Real.norm_of_nonneg (by positivity)] at hle
      linarith [le_max_left R 0]
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen Ω.1 := ⟨by
      rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset _, Ω.isOpen⟩
    have huniv := isClopen_iff.mp hclopen
    rcases huniv with h1 | h2
    · exact (h1 ▸ hx₀ : x₀ ∈ (∅ : Set _))
    · exact hy_not (h2 ▸ mem_univ y)
  have hdist : Tendsto (fun p : Ω ↦ Metric.infDist (radialImm u p.1) (frontier (radialCone Ω.1)))
      (cocompact Ω) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := (min ε 1 / 2) ^ (n + 1)
    have hδ_pos : 0 < δ := pow_pos (by positivity) (n + 1)
    have hδ_rpow : δ ^ ((1 : ℝ) / ((n : ℝ) + 1)) < ε := by
      have hbase : 0 ≤ min ε 1 / 2 := by positivity
      calc δ ^ ((1 : ℝ) / ((n : ℝ) + 1))
          = ((min ε 1 / 2) ^ ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
            rw [Real.rpow_natCast]
        _ = (min ε 1 / 2) ^ (((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1))) := by
            rw [← Real.rpow_mul hbase]
        _ = (min ε 1 / 2) ^ (1 : ℝ) := by
            congr 1; push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        _ = min ε 1 / 2 := Real.rpow_one _
        _ < ε := by linarith [min_le_left ε 1]
    let A : Set (EuclideanSpace ℝ (Fin n)) :=
      closure Ω.1 ∩ {x | δ ≤ Metric.infDist x (frontier Ω.1)}
    have hA_comp : IsCompact A :=
      hΩ_bdd.isCompact_closure.of_isClosed_subset
        (isClosed_closure.inter
          (isClosed_Ici.preimage (Metric.continuous_infDist_pt (frontier Ω.1))))
        inter_subset_left
    have hA_sub : A ⊆ Ω.1 := fun x ⟨hx_cl, hxd⟩ ↦ by
      change δ ≤ Metric.infDist x (frontier Ω.1) at hxd
      by_contra hx_not
      have hfr : x ∈ frontier Ω.1 := ⟨hx_cl, by rwa [hΩ_open.interior_eq]⟩
      rw [Metric.infDist_zero_of_mem hfr] at hxd
      linarith
    have hK_comp : IsCompact ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' A) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
        Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hA_sub hx⟩, rfl⟩]
      exact hA_comp
    filter_upwards [hK_comp.compl_mem_cocompact] with p hp
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    have hd_lt : Metric.infDist p.1 (frontier Ω.1) < δ := by
      by_contra hge
      exact hp ⟨subset_closure p.2, not_lt.mp hge⟩
    let d := Metric.infDist p.1 (frontier Ω.1)
    have hd_pos : 0 < d := by
      rw [lt_iff_le_and_ne]
      refine ⟨Metric.infDist_nonneg, fun h0 ↦ ?_⟩
      have hmem := (isClosed_frontier.mem_iff_infDist_zero hfr_ne).mpr h0.symm
      exact hmem.2 (by rw [hΩ_open.interior_eq]; exact p.2)
    have hball_sub : ball p.1 d ⊆ Ω.1 := ball_infDist_frontier_subset hΩ_open p.2
    have hclball_sub : closedBall p.1 d ⊆ closure Ω.1 :=
      (closure_ball p.1 hd_pos.ne').symm ▸ closure_mono hball_sub
    have hneg_ge : d ^ ((n : ℝ) / ((n : ℝ) + 1)) ≤ -u p.1 :=
      neg_ge_rpow_of_ball_subset_chengYauPDE hd_pos
        (hu.continuousOn.mono hclball_sub)
        ((hu.contDiffOn.of_le (by simp)).mono hball_sub)
        (fun y hy ↦ hu.neg_on y (hball_sub hy))
        (fun y hy ↦ hu.posDef_hessian y (hball_sub hy))
        (fun z hz ↦ hu.nonpos_on_closure hΩ_open (hclball_sub (sphere_subset_closedBall hz)))
        (fun y hy ↦ hu.pde y (hball_sub hy))
    have hfr_comp : IsCompact (frontier Ω.1) :=
      hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨z, hz_fr, hxz⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne p.1
    have hz_cone : (-u p.1)⁻¹ • (z, (1 : ℝ)) ∈ frontier (radialCone Ω.1) := by
      rw [frontier_radialCone_eq hΩ_open hΩ_ne hΩ_conv hΩ_bdd]
      right
      have hpos : 0 < (-u p.1)⁻¹ := inv_pos.mpr (neg_pos.mpr (hu.neg_on p.1 p.2))
      refine ⟨by simpa using hpos, ?_⟩
      have hux_ne : u p.1 ≠ 0 := (hu.neg_on p.1 p.2).ne
      simpa [smul_smul, mul_inv_cancel₀ hux_ne] using hz_fr
    have hneg_pos : 0 < -u p.1 := neg_pos.mpr (hu.neg_on p.1 p.2)
    calc Metric.infDist (radialImm u p.1) (frontier (radialCone Ω.1))
        ≤ dist (radialImm u p.1) ((-u p.1)⁻¹ • (z, (1 : ℝ))) :=
          Metric.infDist_le_dist_of_mem hz_cone
      _ = (-u p.1)⁻¹ * d := by
          rw [Prod.dist_eq, radialImm_fst, radialImm_snd, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, mul_one, dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hneg_pos).le,
            dist_self, max_eq_left (mul_nonneg (inv_pos.mpr hneg_pos).le dist_nonneg), ← hxz]
      _ ≤ d / d ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
          rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_left hd_pos.le (Real.rpow_pos_of_pos hd_pos _) hneg_ge
      _ = d ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
          conv_lhs => enter [1]; rw [← Real.rpow_one d]
          rw [← Real.rpow_sub hd_pos]
          congr 1
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
          ring
      _ < δ ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
          Real.rpow_lt_rpow hd_pos.le hd_lt (by positivity)
      _ < ε := hδ_rpow
  refine ⟨hf_range, hce, hprop, hdist, Set.Subset.antisymm
    (rayAccumulationSet_subset_frontier_of_tendsto_infDist hC hprop hdist) ?_⟩
  -- Reverse inclusion `frontier (radialCone Ω) \ {0} ⊆ rayAccumulationSet f`
  rintro ⟨y, t⟩ ⟨hyt_ne, hyt_fr⟩
  rw [frontier_radialCone_eq hΩ_open hΩ_ne hΩ_conv hΩ_bdd] at hyt_fr
  rcases hyt_fr with h0 | ⟨ht_pos, hz_fr⟩
  · exact absurd h0 hyt_ne
  refine ⟨hyt_ne, fun U hU K hK ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin n) := t⁻¹ • y
  change z ∈ frontier Ω.1 at hz_fr
  have hKE_comp : IsCompact ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' K) :=
    hK.image continuous_subtype_val
  have hz_not_KE : z ∉ (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' K := by
    rintro ⟨p, _, hpz⟩
    exact hz_fr.2 (by rw [hΩ_open.interior_eq, ← hpz]; exact p.2)
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  -- Segment `(1 - s) • x₀ + s • z` stays in `Ω` for `s ∈ [0, 1)`
  have hseg : ∀ s : ℝ, 0 ≤ s → s < 1 → (1 - s) • x₀ + s • z ∈ Ω.1 := fun s hs0 hs1 ↦ by
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    rcases hs0.eq_or_lt with rfl | hs_pos
    · simpa using hx₀
    · obtain ⟨w, hwΩ, hzw⟩ := Metric.mem_closure_iff.mp hz_fr.1 (r * (1 - s) / s) (by positivity)
      let x' : EuclideanSpace ℝ (Fin n) := x₀ + (s / (1 - s)) • (z - w)
      have hx'_mem : x' ∈ Ω.1 := hr (by
        rw [mem_ball, dist_eq_norm, show x' - x₀ = (s / (1 - s)) • (z - w) by simp [x'],
          norm_smul, Real.norm_of_nonneg (div_nonneg hs0 h1s.le)]
        rw [dist_eq_norm] at hzw
        calc (s / (1 - s)) * ‖z - w‖ < (s / (1 - s)) * (r * (1 - s) / s) :=
              mul_lt_mul_of_pos_left hzw (div_pos hs_pos h1s)
          _ = r := by field_simp [hs_pos.ne', h1s.ne'])
      have hcomb : (1 - s) • x₀ + s • z = (1 - s) • x' + s • w := by
        dsimp only [x']
        rw [smul_add, add_assoc]
        congr 1
        conv_rhs => rw [smul_smul, mul_div_cancel₀ s h1s.ne', smul_sub, sub_add_cancel]
      rw [hcomb]
      exact hΩ_conv hx'_mem hwΩ h1s.le hs0 (by ring)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (1 - s) • x₀ + s • z
  have hγ_lim : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 z) := by
    have hc : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h1 : γ 1 = z := by simp [γ]
    exact (h1 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hprod_lim : Tendsto (fun s ↦ (t • γ s, t)) (𝓝[<] (1 : ℝ)) (𝓝 (y, t)) := by
    have hty : t • z = y := smul_inv_smul₀ ht_pos.ne' y
    simpa [hty] using
      ((tendsto_const_nhds (x := t)).smul hγ_lim).prodMk_nhds (tendsto_const_nhds (x := t))
  have hev1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hev2 : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      γ s ∉ (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' K :=
    hγ_lim.eventually (hKE_comp.isClosed.isOpen_compl.mem_nhds hz_not_KE)
  have hev3 : ∀ᶠ s in 𝓝[<] (1 : ℝ), (t • γ s, t) ∈ U := hprod_lim.eventually hU
  obtain ⟨s, ⟨hs0, hs1⟩, hnotK, hU_mem⟩ := (hev1.and (hev2.and hev3)).exists
  have hγs : γ s ∈ Ω.1 := hseg s hs0 hs1
  refine ⟨⟨γ s, hγs⟩, fun hpK ↦ hnotK ⟨⟨γ s, hγs⟩, hpK, rfl⟩, t * (-u (γ s)),
    mul_pos ht_pos (neg_pos.mpr (hu.neg_on _ hγs)), ?_⟩
  have hsc : (t * (-u (γ s))) • radialImm u (γ s) = (t • γ s, t) := by
    have hne : -u (γ s) ≠ 0 := (neg_pos.mpr (hu.neg_on _ hγs)).ne'
    apply Prod.ext
    · simp only [Prod.smul_fst, radialImm_fst, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    · simp only [Prod.smul_snd, radialImm_snd, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rwa [hsc]

/-- Every ray in `radialCone Ω` intersects `radialImm u` in a unique point. -/
theorem existsUnique_ray_radialImm
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsChengYauPotential Ω.1 u) :
    let g := blaschkeMetric Ω u hu
    ∀ v ∈ radialCone Ω.1, ∃! p : WithMetric g, ∃ t : ℝ, 0 < t ∧
      radialImm u p.ofWithMetric.1 = t • v := by
  intro g ⟨y, s⟩ ⟨hs_pos, hxs⟩
  let x : EuclideanSpace ℝ (Fin n) := s⁻¹ • y
  have hneg : 0 < -u x := neg_pos.mpr (hu.neg_on x hxs)
  refine ⟨WithMetric.toWithMetric g ⟨x, hxs⟩,
    ⟨(-u x)⁻¹ * s⁻¹, mul_pos (inv_pos.mpr hneg) (inv_pos.mpr hs_pos), ?_⟩, ?_⟩
  · apply Prod.ext
    · simp only [radialImm_fst, Prod.smul_fst, x, smul_smul]
    · simp only [radialImm_snd, Prod.smul_snd, smul_eq_mul]
      field_simp [hneg.ne', hs_pos.ne']
  · rintro q ⟨t, ht_pos, hq⟩
    apply WithMetric.ofWithMetric_injective
    apply Subtype.ext
    have hsnd : (-u q.ofWithMetric.1)⁻¹ = t * s := by
      simpa [radialImm_snd] using congrArg Prod.snd hq
    have hfst : (-u q.ofWithMetric.1)⁻¹ • q.ofWithMetric.1 = t • y := by
      simpa [radialImm_fst] using congrArg Prod.fst hq
    rw [hsnd] at hfst
    have hts_ne : t * s ≠ 0 := (mul_pos ht_pos hs_pos).ne'
    calc q.ofWithMetric.1 = (t * s)⁻¹ • ((t * s) • q.ofWithMetric.1) :=
          (inv_smul_smul₀ hts_ne _).symm
      _ = (t * s)⁻¹ • (t • y) := by rw [hfst]
      _ = s⁻¹ • y := by
          rw [smul_smul]
          congr 1
          field_simp [ht_pos.ne', hs_pos.ne']

end RadialConeAsymptotics

/-! ### Unimodular CLE cone identification, universe lift, and master reduction -/

section MasterReduction

/-- Any sharp open convex cone `C ⊆ V` with nonzero volume form `vol` on an `(n + 1)`-dimensional
real normed space `V` is the image of `radialCone Ω` for a bounded nonempty open convex set
`Ω ⊆ ℝⁿ` under a continuous linear equivalence `e : (ℝⁿ × ℝ) ≃L[ℝ] V` preserving `|vol|`. -/
theorem exists_cle_cone_radialCone
    {n : ℕ} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1)
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] V),
      IsOpen Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧
      e '' radialCone Ω = C ∧
      ∀ w : Fin (n + 1) → EuclideanSpace ℝ (Fin n) × ℝ,
        |vol (e ∘ w)| = |stdProdVol n w| := by
  obtain ⟨φ, hφ⟩ := nonempty_openDualCone hC
  obtain ⟨v₀, hv₀C, hv₀φ⟩ := hC.nonempty_coneCrossSection hφ
  have hv₀φ' : φ v₀ = 1 := hv₀φ
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ.toLinearMap) = n := by
    have hsurj : LinearMap.range φ.toLinearMap = ⊤ := by
      rw [eq_top_iff]
      intro r _
      exact ⟨r • v₀, by simp [hv₀φ']⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
    rw [hsurj, finrank_top, Module.finrank_self, hdim] at hrk
    omega
  let eKer : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] LinearMap.ker φ.toLinearMap :=
    LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin n)) (LinearMap.ker φ.toLinearMap)
      (by rw [finrank_euclideanSpace_fin, hker_dim])
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] V :=
    { toFun := fun p ↦ (eKer p.1 : V) + p.2 • v₀
      map_add' := fun p q ↦ by simp [map_add, add_smul]; abel
      map_smul' := fun c p ↦ by simp [map_smul, smul_add, smul_smul] }
  have hL_inj : Injective L := fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ h ↦ by
    have hφeq : φ (L (x₁, t₁)) = φ (L (x₂, t₂)) := congrArg φ h
    have hφ1 : φ (eKer x₁ : V) = 0 := (eKer x₁).2
    have hφ2 : φ (eKer x₂ : V) = 0 := (eKer x₂).2
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hφ1, hφ2, zero_add,
      hv₀φ', smul_eq_mul, mul_one] at hφeq
    subst hφeq
    have hx : (eKer x₁ : V) = (eKer x₂ : V) := add_right_cancel h
    exact Prod.ext (eKer.injective (Subtype.ext hx)) rfl
  have hdim_prod : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self, hdim]
  let e₀ : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] V :=
    (LinearEquiv.ofBijective L
      ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_prod).mp
        hL_inj⟩).toContinuousLinearEquiv
  -- Normalize `e₀` by a positive scalar so `|vol (e ∘ stdProdBasis n)| = 1`
  let α : AlternatingMap ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ (Fin (n + 1)) :=
    vol.compLinearMap e₀.toLinearMap
  have hc_ne : α (stdProdBasis n) ≠ 0 := by
    intro h0
    have hα0 : α = 0 := by
      rw [α.eq_smul_basis_det (stdProdBasis n), h0, zero_smul]
    apply hvol
    ext w
    have := congrArg (fun f : AlternatingMap ℝ _ ℝ (Fin (n + 1)) ↦ f (e₀.symm ∘ w)) hα0
    simpa [α, Function.comp_def] using this
  let s : ℝ := |α (stdProdBasis n)| ^ (-(((n : ℝ) + 1)⁻¹))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr hc_ne) _
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] V :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs_pos.ne')).trans e₀
  have he_apply : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, e p = s • e₀ p := fun p ↦ by
    change e₀ (s • p) = s • e₀ p
    exact map_smul e₀ s p
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := {x | e (x, (1 : ℝ)) ∈ C}
  have he_cone : e '' radialCone Ω = C := by
    ext v
    constructor
    · rintro ⟨⟨y, t⟩, ⟨ht, hy⟩, rfl⟩
      have h1 : (y, t) = t • (t⁻¹ • y, (1 : ℝ)) := by
        ext <;> simp [smul_smul, mul_inv_cancel₀ ht.ne']
      rw [h1, map_smul]
      exact hC.smul_mem hy ht
    · intro hvC
      have hφv : 0 < φ v := pos_of_mem_openDualCone hC hφ hvC
      let p := e.symm v
      have hp_snd : p.2 = s⁻¹ * φ v := by
        have hve : e p = v := e.apply_symm_apply v
        rw [he_apply] at hve
        have hφp : φ (e₀ p) = p.2 := by
          have hker0 : φ (eKer p.1 : V) = 0 := (eKer p.1).2
          change φ ((eKer p.1 : V) + p.2 • v₀) = p.2
          rw [map_add, map_smul, hker0, zero_add, hv₀φ', smul_eq_mul, mul_one]
        have := congrArg φ hve
        rw [map_smul, hφp, smul_eq_mul] at this
        calc p.2 = s⁻¹ * (s * p.2) := by field_simp [hs_pos.ne']
          _ = s⁻¹ * φ v := by rw [this]
      have hp2_pos : 0 < p.2 := hp_snd ▸ mul_pos (inv_pos.mpr hs_pos) hφv
      refine ⟨p, ⟨hp2_pos, ?_⟩, e.apply_symm_apply v⟩
      change e (p.2⁻¹ • p.1, 1) ∈ C
      have h1 : (p.2⁻¹ • p.1, (1 : ℝ)) = p.2⁻¹ • p := by
        ext <;> simp [inv_mul_cancel₀ hp2_pos.ne']
      rw [h1, map_smul, e.apply_symm_apply v]
      exact hC.smul_mem hvC (inv_pos.mpr hp2_pos)
  have hΩ_open : IsOpen Ω :=
    hC.isOpen.preimage (e.continuous.comp (continuous_id.prodMk continuous_const))
  have hΩ_ne : Ω.Nonempty := ⟨0, by
    change e (0, 1) ∈ C
    rw [he_apply]
    change s • ((eKer 0 : V) + (1 : ℝ) • v₀) ∈ C
    simpa using hC.smul_mem hv₀C hs_pos⟩
  have hΩ_conv : Convex ℝ Ω := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change e (a • x₁ + b • x₂, 1) ∈ C
    have h1 : (a • x₁ + b • x₂, (1 : ℝ)) = a • (x₁, (1 : ℝ)) + b • (x₂, (1 : ℝ)) := by
      ext <;> simp [hab]
    rw [h1, map_add, map_smul, map_smul]
    exact hC.convex hx₁ hx₂ ha hb hab
  have hΩ_bdd : Bornology.IsBounded Ω := by
    have hcs_bdd : Bornology.IsBounded (coneCrossSection C φ) :=
      hC.isBounded_coneCrossSection hφ
    have hsub : (fun x ↦ s⁻¹ • e (x, (1 : ℝ))) '' Ω ⊆ coneCrossSection C φ := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hC.smul_mem hx (inv_pos.mpr hs_pos), ?_⟩
      change φ (s⁻¹ • e (x, (1 : ℝ))) = 1
      rw [he_apply, inv_smul_smul₀ hs_pos.ne']
      have hker0 : φ (eKer x : V) = 0 := (eKer x).2
      change φ ((eKer x : V) + (1 : ℝ) • v₀) = 1
      rw [map_add, hker0, zero_add, one_smul, hv₀φ']
    have himg_bdd : Bornology.IsBounded ((fun x ↦ e₀ (x, (1 : ℝ))) '' Ω) := by
      refine hcs_bdd.subset ?_
      simpa [he_apply, inv_smul_smul₀ hs_pos.ne'] using hsub
    have hpre : Ω ⊆ (fun v : V ↦ (e₀.symm v).1) '' ((fun x ↦ e₀ (x, (1 : ℝ))) '' Ω) := by
      intro x hx
      refine ⟨e₀ (x, (1 : ℝ)), ⟨x, hx, rfl⟩, by simp⟩
    exact (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      e₀.symm.toContinuousLinearMap).lipschitzWith.isBounded_image himg_bdd).subset hpre
  refine ⟨Ω, e, hΩ_open, hΩ_ne, hΩ_conv, hΩ_bdd, he_cone, fun w ↦ ?_⟩
  have hew : vol (e ∘ w) = s ^ (n + 1) * α w := by
    have hcomp : e ∘ w = fun i ↦ s • e₀ (w i) := funext fun i ↦ he_apply (w i)
    rw [hcomp, vol.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rfl
  rw [hew, α.eq_smul_basis_det (stdProdBasis n), smul_apply, smul_eq_mul,
    ← mul_assoc, abs_mul, abs_mul, abs_of_pos (pow_pos hs_pos _)]
  have hsn : s ^ (n + 1) * |α (stdProdBasis n)| = 1 := by
    have ha_pos : 0 < |α (stdProdBasis n)| := abs_pos.mpr hc_ne
    calc s ^ (n + 1) * |α (stdProdBasis n)|
        = (|α (stdProdBasis n)| ^ (-(((n : ℝ) + 1)⁻¹))) ^ ((n + 1 : ℕ) : ℝ) *
            |α (stdProdBasis n)| ^ (1 : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_one]
      _ = |α (stdProdBasis n)| ^ (-(((n : ℝ) + 1)⁻¹) * ((n + 1 : ℕ) : ℝ)) *
            |α (stdProdBasis n)| ^ (1 : ℝ) := by
          rw [← Real.rpow_mul ha_pos.le]
      _ = |α (stdProdBasis n)| ^ (-1 : ℝ) * |α (stdProdBasis n)| ^ (1 : ℝ) := by
          congr 2; push_cast
          field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      _ = |α (stdProdBasis n)| ^ (0 : ℝ) := by
          rw [← Real.rpow_add ha_pos]; norm_num
      _ = 1 := Real.rpow_zero _
  rw [hsn, one_mul]
  rfl

/-- Lift a hyperbolic affine sphere on a `Type 0` Riemannian manifold `M` to `Type u` via
`ULift.{u} M`, preserving completeness, connectedness, Blaschke normalization, cone asymptotics,
and unique positive-ray intersection. -/
theorem exists_ulift_hyperbolicAffineSphere
    {n : ℕ} {M : Type} {V : Type u}
    [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} {C : Set V}
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hA : IsAsymptoticToCone C f) (hray : ∀ v ∈ C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ f p = t • v) :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ConnectedSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M') (_ : IsManifold (𝓡 n) ∞ M')
      (_ : RiemannianBundle (fun x : M' ↦ TangentSpace (𝓡 n) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M' ↦ TangentSpace (𝓡 n) x))
      (_ : IsRiemannianManifold (𝓡 n) M') (f' : M' → V) (ν' : M' → StrongDual ℝ V),
      IsHyperbolicAffineSphere n f' ν' lam ∧ IsBlaschkeNormalized vol f' lam ∧
      IsAsymptoticToCone C f' ∧ ∀ v ∈ C, ∃! p : M', ∃ t : ℝ, 0 < t ∧ f' p = t • v := by
  let M' := ULift.{u} M
  let e : M' ≃ₜ M := Homeomorph.ulift
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M' := e.pullbackChartedSpace
  let _ : IsManifold (𝓡 n) ∞ M' := e.pullback_isManifold (𝓡 n) ∞
  let _ : IsManifold (𝓡 n) 1 M' := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let Φ : M' ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := e.pullbackDiffeomorph (𝓡 n) ∞
  let gM := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n)) (V := fun x : M ↦ TangentSpace (𝓡 n) x)
  have hΦ_inf : ContMDiff (𝓡 n) (𝓡 n) (∞ + 1) Φ := by
    rw [show (∞ + 1 : ℕ∞ω) = ∞ by simp]; exact Φ.contMDiff
  have hΦ_inj : ∀ x : M', Injective (mfderiv (𝓡 n) (𝓡 n) Φ x) := fun x ↦
    (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
  let gU := gM.pullback Φ hΦ_inf hΦ_inj
  let _ : RiemannianBundle (fun x : M' ↦ TangentSpace (𝓡 n) x) := ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M' ↦ TangentSpace (𝓡 n) x) := Bundle.instIsContMDiffRiemannianBundle gU
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M' ↦ TangentSpace (𝓡 n) x) :=
    Bundle.instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  let iso : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M' M :=
    { toDiffeomorph := Φ
      inner_mfderiv' := fun x v w ↦ by
        change (Bundle.RiemannianBundle.g (E := fun y : M ↦ TangentSpace (𝓡 n) y)).inner (Φ x)
          (mfderiv (𝓡 n) (𝓡 n) Φ x v) (mfderiv (𝓡 n) (𝓡 n) Φ x w) = (gU.inner x) v w
        rw [← Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
          (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n))
          (V := fun y : M ↦ TangentSpace (𝓡 n) y)]
        exact (gM.pullback_inner Φ hΦ_inf hΦ_inj x v w).symm }
  have _ : PreconnectedSpace M' := ⟨by
    rw [← Set.image_univ_of_surjective Φ.toHomeomorph.symm.surjective]
    exact isPreconnected_univ.image _ Φ.toHomeomorph.symm.continuous.continuousOn⟩
  let _ : ConnectedSpace M' := ⟨⟨Φ.symm (Classical.arbitrary M)⟩⟩
  let instRiem : IsRiemannianManifold (𝓡 n) M' :=
    ⟨fun x y ↦ by
      have hΦx : ∀ z : M', iso z = z.down := fun z ↦
        congrFun (e.coe_pullbackDiffeomorph (𝓡 n) ∞) z
      rw [← iso.riemannianEDist_eq, ← IsRiemannianManifold.out (I := 𝓡 n), hΦx x, hΦx y]
      rfl⟩
  refine ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, instRiem, f ∘ iso, ν ∘ iso, hS.comp_riemannianIsometry iso,
    hB.comp_riemannianIsometry hS.contMDiff_imm iso,
    isAsymptoticToCone_comp_homeomorph_radial hA iso.toDiffeomorph.toHomeomorph, fun v hv ↦ ?_⟩
  obtain ⟨p, ⟨t, ht, hfp⟩, huniq⟩ := hray v hv
  refine ⟨iso.symm p, ⟨t, ht, by simp [hfp]⟩, fun q ⟨t', ht', hfq⟩ ↦ ?_⟩
  have heq : iso q = p := huniq (iso q) ⟨t', ht', hfq⟩
  rw [← heq, iso.symm_apply_apply]

/-- **Master Reduction for the Cheng–Yau Existence Theorem**:
Given existence of a classical Cheng–Yau Monge–Ampère potential `u` on every bounded nonempty open
convex domain `Ω ⊆ ℝⁿ` (`1 ≤ n`) whose Blaschke metric `WithMetric (blaschkeMetric ...)` is
metrically complete, the full Cheng–Yau existence theorem holds for every sharp open convex cone
`C ⊆ V` in arbitrary universe `u` and every curvature parameter `lam > 0`. -/
theorem cheng_yau_existence_of_potential_existence
    (hExist : ∀ {n : ℕ} (_ : 1 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))),
      Ω.1.Nonempty → Convex ℝ Ω.1 → Bornology.IsBounded Ω.1 →
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : IsChengYauPotential Ω.1 u),
        ∀ [MetricSpace (WithMetric (blaschkeMetric Ω u hu))]
          [IsRiemannianManifold (𝓡 n) (WithMetric (blaschkeMetric Ω u hu))],
          CompleteSpace (WithMetric (blaschkeMetric Ω u hu)))
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (_ : ContractibleSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x))
      (_ : IsRiemannianManifold (𝓡 n) M) (f : M → V) (ν : M → StrongDual ℝ V),
      IsHyperbolicAffineSphere n f ν lam ∧ IsBlaschkeNormalized vol f lam ∧
      IsAsymptoticToCone C f ∧ ∀ v ∈ C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ f p = t • v := by
  obtain ⟨Ωset, e, hΩ_open, hΩ_ne, hΩ_conv, hΩ_bdd, he_cone, he_vol⟩ :=
    exists_cle_cone_radialCone hdim vol hvol hC
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ωset, hΩ_open⟩
  obtain ⟨u, hu, hcomp⟩ := hExist hn Ω hΩ_ne hΩ_conv hΩ_bdd
  let g := blaschkeMetric Ω u hu
  let M₀ := WithMetric g
  have hΩ_conn : ConnectedSpace Ω := Subtype.connectedSpace ⟨hΩ_ne, hΩ_conv.isPreconnected⟩
  have _ : PreconnectedSpace M₀ := ⟨by
    rw [← Set.image_univ_of_surjective (WithMetric.homeomorph g).symm.surjective]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g).symm.continuous.continuousOn⟩
  have ⟨x₀, hx₀⟩ := hΩ_ne
  let _ : ConnectedSpace M₀ := ⟨⟨WithMetric.toWithMetric g ⟨x₀, hx₀⟩⟩⟩
  have _ : RegularSpace M₀ := (WithMetric.homeomorph g).isInducing.regularSpace
  have _ : T0Space M₀ := (WithMetric.homeomorph g).isEmbedding.t0Space
  let _ : T3Space M₀ := ⟨⟩
  let _ : MetricSpace M₀ := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) M₀
  let _ : IsRiemannianManifold (𝓡 n) M₀ := inferInstance
  have _ : CompleteSpace M₀ := hcomp
  let f₀ : M₀ → EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦ radialImm u p.ofWithMetric.1
  let ν₀ : M₀ → StrongDual ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun p ↦ radialConormal u p.ofWithMetric.1
  have hS₀ : IsHyperbolicAffineSphere n f₀ ν₀ 1 := isHyperbolicAffineSphere_radialPotential hu
  have hB₀ : IsBlaschkeNormalized (stdProdVol n) f₀ 1 := isBlaschkeNormalized_radialPotential hu
  have hA₀ : IsAsymptoticToCone (radialCone Ω.1) f₀ :=
    isAsymptoticToCone_radialImm hn hΩ_ne hΩ_conv hΩ_bdd hu
  have hray₀ : ∀ v ∈ radialCone Ω.1, ∃! p : M₀, ∃ t : ℝ, 0 < t ∧ f₀ p = t • v :=
    existsUnique_ray_radialImm hu
  -- Transport `(f₀, ν₀)` along `e : (ℝⁿ × ℝ) ≃L[ℝ] V`
  have hS₁ : IsHyperbolicAffineSphere n (e ∘ f₀)
      (fun p ↦ (ν₀ p).comp e.symm.toContinuousLinearMap) 1 := hS₀.comp_cle e
  have hB₁ : IsBlaschkeNormalized vol (e ∘ f₀) 1 := fun p eb ↦ by
    have hcomp_snoc : Fin.snoc (α := fun _ ↦ V)
        (fun i ↦ mvfderiv (𝓡 n) (e ∘ f₀) p (eb i)) ((1 : ℝ) • (e ∘ f₀) p) =
        e ∘ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n) × ℝ)
          (fun i ↦ mvfderiv (𝓡 n) f₀ p (eb i)) ((1 : ℝ) • f₀ p) := by
      funext j
      cases j using Fin.lastCases with
      | last =>
        simp only [comp_apply, one_smul]
        rw [Fin.snoc_last, Fin.snoc_last]
      | cast i =>
        simp only [Fin.snoc_castSucc, comp_apply]
        exact e.toContinuousLinearMap.mvfderiv_comp_apply
          ((hS₀.contMDiff_imm.contMDiffAt (x := p)).mdifferentiableAt (by simp)) (eb i)
    rw [hcomp_snoc, he_vol]
    exact hB₀ p eb
  have hC₀ := isSharpConvexCone_radialCone Ω.isOpen hΩ_ne hΩ_conv hΩ_bdd
  have hA₁ : IsAsymptoticToCone C (e ∘ f₀) := he_cone ▸ hA₀.comp_cle hC₀ e
  have hray₁ : ∀ v ∈ C, ∃! p : M₀, ∃ t : ℝ, 0 < t ∧ (e ∘ f₀) p = t • v := fun v hv ↦ by
    have hv₀ : e.symm v ∈ radialCone Ω.1 := by
      rw [← he_cone] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      simpa [Ω] using hw
    obtain ⟨p, ⟨t, ht, hfp⟩, huniq⟩ := hray₀ (e.symm v) hv₀
    refine ⟨p, ⟨t, ht, by
      change e (f₀ p) = t • v
      rw [hfp, map_smul, e.apply_symm_apply]⟩, fun q ⟨t', ht', hfq⟩ ↦ huniq q ⟨t', ht', by
      apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact hfq⟩⟩
  -- Lift `M₀ : Type 0` to `M₁ : Type u`
  obtain ⟨M₁, instMet₁, instComp₁, instConn₁, instCh₁, instMan₁, instRiemB₁, instContR₁,
    instRiem₁, f₁, ν₁, hS₂, hB₂, hA₂, hray₂⟩ :=
    exists_ulift_hyperbolicAffineSphere hS₁ hB₁ hA₁ hray₁
  -- Rescale curvature parameter `1 → lam`
  obtain ⟨M, instMet, instConn, instCh, instMan, instRiemB, instContR, instRiem, f, ν,
    hS_fin, hB_fin, hcomp_iff, -, hA_ray⟩ :=
    exists_rescaleParam_hyperbolicAffineSphere hS₂ hB₂ hlam
  have instComp : CompleteSpace M := hcomp_iff.mp instComp₁
  obtain ⟨hA_fin, hray_imp⟩ := hA_ray hC hA₂
  have hray_fin := hray_imp hray₂
  have _ : ContractibleSpace (projectivizeCone C) := hC.contractibleSpace_projectivizeCone
  have instContr : ContractibleSpace M :=
    (asymptoticProjectiveHomeomorph hC hA_fin hray_fin).contractibleSpace
  exact ⟨M, instMet, instComp, instConn, instContr, instCh, instMan, instRiemB, instContR,
    instRiem, f, ν, hS_fin, hB_fin, hA_fin, hray_fin⟩

end MasterReduction

end TauCeti
