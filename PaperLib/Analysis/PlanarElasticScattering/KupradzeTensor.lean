module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Multipole
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
public import PaperLib.Analysis.PlanarElasticScattering.GunterCalculus

/-!
# Two-Dimensional Helmholtz and Kupradze Fundamental Tensors

Two-dimensional outgoing Helmholtz fundamental solution `γ_k(x, y) = (i / 4) H_0^{(1)}(k ‖x - y‖)`,
Kupradze fundamental displacement tensor
`E(x, y) = μ⁻¹ γ_{k_s}(x, y) I_2 + (ρ ω^2)⁻¹ ∇_x ∇_x (γ_{k_s}(x, y) - γ_{k_p}(x, y))`
for the time-harmonic planar Navier system, its column-wise divergence, conormal traction splitting
in Günter form, off-diagonal Navier PDE satisfaction, and second-order Hessian–Günter commutator
identities for smooth difference kernels on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Elasticity.planarHessian`, `Elasticity.gunterMatrix_mul_symm_mul_gunterMatrix`: planar Hessian
  matrix, difference-kernel translation/reflection rules, higher-order Schwarz Laplacian
  commutators, and skew-rotation conjugation `A H A = H - (tr H) I_2` for symmetric `2 × 2`
  matrices.
- `Elasticity.helmholtzFundSol`, `Elasticity.helmholtzFundSol_symm`,
  `Elasticity.contDiffAt_helmholtzFundSol_left`,
  `Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero`: 2D outgoing Helmholtz
  fundamental solution, symmetry, `C^∞` smoothness, and off-diagonal Helmholtz PDE in both
  variables.
- `Elasticity.kupradzeTensorOfPotentials`, `Elasticity.kupradzeDiffPotential`,
  `Elasticity.kupradzeTensor`, `Elasticity.kupradzeTensor_symm`,
  `Elasticity.isSymm_kupradzeTensor`, `Elasticity.contDiffAt_kupradzeTensor_left`: general
  potential-generated and Hankel Kupradze fundamental tensors, symmetries, and `C^∞` smoothness.
- `Elasticity.matColDiv_kupradzeTensorOfPotentials`,
  `Elasticity.matConormalTraction_kupradzeTensorOfPotentials`,
  `Elasticity.kupradzeNavierOp_col_kupradzeTensorOfPotentials`,
  `Elasticity.matColDiv_kupradzeTensor`, `Elasticity.matConormalTraction_kupradzeTensor`,
  `Elasticity.matConormalTraction_kupradzeTensor_right`,
  `Elasticity.kupradzeNavierOp_col_kupradzeTensor`,
  `Elasticity.gunterMatrix_mul_kupradzeTensor_mul_gunterMatrix`: column-wise divergence, Günter
  conormal traction decomposition, Navier PDE away from the diagonal, and `A E A` reduction.
- `Elasticity.normalDerivVec_planarGrad_right_sub_gunterOp`,
  `Elasticity.gunterOp_planarGrad_outer_sub_comm`,
  `Elasticity.matGunterOp_normalDerivScalar_sub_comm`,
  `Elasticity.normalDerivVec_planarGrad_left_add_tangentialDerivVec_vecMul`: smooth
  difference-kernel Günter commutators and Helmholtz/Kupradze instantiations.
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Matrix
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Difference-Kernel Translation, Reflection, Planar Hessian, and Matrix Algebra -/

section DifferenceKernelCalculus

/-- Coordinate partial derivatives are invariant under right translation `z ↦ f (z - y)`. -/
@[simp] lemma planarPartial_comp_sub_right (i : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPartial i (fun z ↦ f (z - y)) x = planarPartial i f (x - y) := by
  rw [planarPartial_def, planarPartial_def, fderiv_comp_sub]

/-- Coordinate partial derivatives negate under reflection `z ↦ f (-z)`. -/
@[simp] lemma planarPartial_comp_neg (i : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial i (fun z ↦ f (-z)) x = -planarPartial i f (-x) := by
  by_cases hf : DifferentiableAt ℝ f (-x)
  · have h : HasFDerivAt (fun z ↦ f (-z))
        ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
      hf.hasFDerivAt.comp x (hasFDerivAt_id x).neg
    rw [h.planarPartial, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, planarPartial_def]
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ f (-z)) x := fun h ↦ hf <| by
      have h' : DifferentiableAt ℝ (fun z ↦ f (-z)) (-(-x)) := by simpa using h
      simpa [Function.comp_def] using h'.comp (-x) (differentiableAt_id.neg)
    rw [planarPartial_def, planarPartial_def, fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hnd]; simp

/-- Coordinate partial derivatives negate under left-shifted reflection `z ↦ f (x - z)`. -/
@[simp] lemma planarPartial_comp_sub_left (i : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPartial i (fun z ↦ f (x - z)) y = -planarPartial i f (x - y) := by
  have hfun : (fun z ↦ f (x - z)) = fun z ↦ (fun w ↦ f (w + x)) (-z) := by
    ext z; simp [sub_eq_neg_add]
  rw [hfun, planarPartial_comp_neg i (fun w ↦ f (w + x)) y, planarPartial_def, planarPartial_def,
    fderiv_comp_add_right]
  simp [sub_eq_neg_add]

/-- Second partial derivatives of an even scalar function `f (-z) = f z` are even. -/
lemma planarPartial_planarPartial_of_even {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (heven : ∀ z, f (-z) = f z) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial i (planarPartial j f) (-x) = planarPartial i (planarPartial j f) x := by
  have h1 : ∀ z, planarPartial j f (-z) = -planarPartial j f z := fun z ↦ by
    have h := planarPartial_comp_neg j f z
    rw [show (fun w ↦ f (-w)) = f from funext heven] at h
    linear_combination h
  have h2 : planarPartial i (planarPartial j f) x =
      planarPartial i (fun z ↦ -planarPartial j f (-z)) x := by
    congr 1; ext z; rw [h1 z, neg_neg]
  rw [h2, planarPartial_neg, planarPartial_comp_neg, neg_neg]

@[simp] lemma planarGrad_comp_sub_right (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    planarGrad (fun z ↦ f (z - y)) x = planarGrad f (x - y) :=
  euclideanFinTwo_ext (planarPartial_comp_sub_right 0 f x y) (planarPartial_comp_sub_right 1 f x y)

@[simp] lemma planarGrad_comp_sub_left (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    planarGrad (fun z ↦ f (x - z)) y = -planarGrad f (x - y) :=
  euclideanFinTwo_ext (planarPartial_comp_sub_left 0 f x y) (planarPartial_comp_sub_left 1 f x y)

@[simp] lemma planarScalarLaplacian_comp_sub_right (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian (fun z ↦ f (z - y)) x = planarScalarLaplacian f (x - y) := by
  have h (k : Fin 2) : planarPartial k (fun z ↦ f (z - y)) = fun z ↦ planarPartial k f (z - y) :=
    funext fun z ↦ planarPartial_comp_sub_right k f z y
  rw [planarScalarLaplacian_def, planarScalarLaplacian_def, h 0, h 1,
    planarPartial_comp_sub_right, planarPartial_comp_sub_right]

@[simp] lemma planarScalarLaplacian_comp_sub_left (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian (fun z ↦ f (x - z)) y = planarScalarLaplacian f (x - y) := by
  have h (k : Fin 2) : planarPartial k (fun z ↦ f (x - z)) = fun z ↦ -planarPartial k f (x - z) :=
    funext fun z ↦ planarPartial_comp_sub_left k f x z
  rw [planarScalarLaplacian_def, planarScalarLaplacian_def, h 0, h 1, planarPartial_neg,
    planarPartial_neg, planarPartial_comp_sub_left, planarPartial_comp_sub_left, neg_neg, neg_neg]

@[simp] lemma normalDerivScalar_comp_sub_right (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu (fun z ↦ f (z - y)) x = normalDerivScalar nu f (x - y) := by
  simp [normalDerivScalar_eq_sum]

@[simp] lemma normalDerivScalar_comp_sub_left (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu (fun z ↦ f (x - z)) y = -normalDerivScalar nu f (x - y) := by
  simp [normalDerivScalar_eq_sum, Fin.sum_univ_two]

@[simp] lemma tangentialDerivScalar_comp_sub_right (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu (fun z ↦ f (z - y)) x = tangentialDerivScalar nu f (x - y) :=
  normalDerivScalar_comp_sub_right (orthogVec nu) f x y

@[simp] lemma tangentialDerivScalar_comp_sub_left (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu (fun z ↦ f (x - z)) y = -tangentialDerivScalar nu f (x - y) :=
  normalDerivScalar_comp_sub_left (orthogVec nu) f x y

/-- Taking a planar coordinate partial derivative lowers `C^{m + 1}` regularity to `C^m`. -/
lemma _root_.ContDiffAt.planarPartial {m n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) (j : Fin 2) :
    ContDiffAt ℝ m (Elasticity.planarPartial j f) x := by
  rw [show Elasticity.planarPartial j f =
      (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)) ∘ fderiv ℝ f from
    funext (planarPartial_def j f)]
  exact (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.contDiffAt.comp x
    (hf.fderiv_right hmn)

/-- For `f` that is `C^3` at `x`, the scalar Laplacian commutes with first partial derivatives:
`Δ(∂_j f)(x) = ∂_j(Δ f)(x)`. -/
theorem _root_.ContDiffAt.planarScalarLaplacian_planarPartial {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 3 f x) (j : Fin 2) :
    planarScalarLaplacian (planarPartial j f) x = planarPartial j (planarScalarLaplacian f) x := by
  have h2_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.of_le (by norm_num)
  have hcomm (i : Fin 2) :
      planarPartial i (planarPartial i (planarPartial j f)) x =
        planarPartial j (planarPartial i (planarPartial i f)) x := by
    rw [planarPartial_congr_nhds i (h2_ev.mono fun z hz ↦ hz.planarPartial_comm_gen i j)]
    exact (hf.planarPartial (m := 2) (by norm_num) i).planarPartial_comm_gen i j
  rw [planarScalarLaplacian_def, hcomm 0, hcomm 1, funext (planarScalarLaplacian_def f),
    planarPartial_add j ((hf.planarPartial (m := 2) (by norm_num) 0).differentiableAt_planarPartial
      0) ((hf.planarPartial (m := 2) (by norm_num) 1).differentiableAt_planarPartial 1)]

/-- For `f` that is `C^4` at `x`, the scalar Laplacian commutes with second partial derivatives:
`Δ(∂_i ∂_j f)(x) = ∂_i ∂_j(Δ f)(x)`. -/
theorem _root_.ContDiffAt.planarScalarLaplacian_planarPartial_planarPartial
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 4 f x)
    (i j : Fin 2) :
    planarScalarLaplacian (planarPartial i (planarPartial j f)) x =
      planarPartial i (planarPartial j (planarScalarLaplacian f)) x := by
  have h3_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 3 f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.of_le (by norm_num)
  rw [(hf.planarPartial (m := 3) (by norm_num) j).planarScalarLaplacian_planarPartial i]
  exact planarPartial_congr_nhds i (h3_ev.mono fun z hz ↦ hz.planarScalarLaplacian_planarPartial j)

/-- Planar `2 × 2` Hessian matrix `(Hess f(x))_{ij} = ∂_i (∂_j f)(x)`. -/
noncomputable def planarHessian (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ planarPartial i (planarPartial j f) x

/-- Definitional unfolding of `planarHessian`. -/
lemma planarHessian_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarHessian f x = Matrix.of fun i j ↦ planarPartial i (planarPartial j f) x := rfl

@[simp, grind =] lemma planarHessian_apply (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    planarHessian f x i j = planarPartial i (planarPartial j f) x := rfl

@[simp, grind =] lemma trace_planarHessian (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (planarHessian f x).trace = planarScalarLaplacian f x := by
  rw [Matrix.trace_fin_two, planarScalarLaplacian_def]; rfl

/-- For `f` that is `C^2` at `x`, `planarHessian f x` is symmetric. -/
theorem isSymm_planarHessian {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) : (planarHessian f x).IsSymm := by
  ext i j; exact hf.planarPartial_comm_gen j i

@[simp] lemma planarHessian_comp_sub_right (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    planarHessian (fun z ↦ f (z - y)) x = planarHessian f (x - y) := by
  ext i j; simp only [planarHessian_apply]
  rw [show planarPartial j (fun z ↦ f (z - y)) = fun z ↦ planarPartial j f (z - y) from
    funext fun z ↦ planarPartial_comp_sub_right j f z y, planarPartial_comp_sub_right]

@[simp] lemma planarHessian_comp_sub_left (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    planarHessian (fun z ↦ f (x - z)) y = planarHessian f (x - y) := by
  ext i j; simp only [planarHessian_apply]
  rw [show planarPartial j (fun z ↦ f (x - z)) = fun z ↦ -planarPartial j f (x - z) from
    funext fun z ↦ planarPartial_comp_sub_left j f x z,
    planarPartial_neg, planarPartial_comp_sub_left, neg_neg]

/-- Skew-rotation conjugation identity: for any symmetric `2 × 2` complex matrix `H`,
`A H A = H - (tr H) I_2` where `A = gunterMatrix`. -/
theorem gunterMatrix_mul_symm_mul_gunterMatrix {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsSymm) :
    gunterMatrix * H * gunterMatrix = H - H.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h10 : H 1 0 = H 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hH 0) 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two, h10]

/-- Additivity of `matColDiv` for entrywise differentiable matrix fields. -/
lemma matColDiv_add {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₁ y i j) x)
    (h₂ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₂ y i j) x) :
    matColDiv (fun y ↦ E₁ y + E₂ y) x = matColDiv E₁ x + matColDiv E₂ x := by
  apply euclideanFinTwo_ext <;>
    (simp only [matColDiv_apply, Matrix.add_apply, PiLp.add_apply, Fin.sum_univ_two];
     rw [planarPartial_add 0 (h₁ 0 _) (h₂ 0 _), planarPartial_add 1 (h₁ 1 _) (h₂ 1 _)]; ring)

/-- Additivity of `matNormalDeriv` for entrywise differentiable matrix fields. -/
lemma matNormalDeriv_add (nu : EuclideanSpace ℝ (Fin 2))
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₁ y i j) x)
    (h₂ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₂ y i j) x) :
    matNormalDeriv nu (fun y ↦ E₁ y + E₂ y) x =
      matNormalDeriv nu E₁ x + matNormalDeriv nu E₂ x := by
  ext i j; exact normalDerivScalar_add nu (h₁ i j) (h₂ i j)

/-- Additivity of `matGunterOp` for entrywise differentiable matrix fields. -/
lemma matGunterOp_add (nu : EuclideanSpace ℝ (Fin 2))
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₁ y i j) x)
    (h₂ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₂ y i j) x) :
    matGunterOp nu (fun y ↦ E₁ y + E₂ y) x = matGunterOp nu E₁ x + matGunterOp nu E₂ x := by
  ext i j; simp only [matGunterOp_apply, Matrix.add_apply, Fin.sum_univ_two]
  rw [planarPartial_add i (h₁ 0 j) (h₂ 0 j), planarPartial_add i (h₁ 1 j) (h₂ 1 j),
    planarPartial_add 0 (h₁ 0 j) (h₂ 0 j), planarPartial_add 1 (h₁ 1 j) (h₂ 1 j)]; ring

/-- Subtractivity of `matGunterOp` for entrywise differentiable matrix fields. -/
lemma matGunterOp_sub (nu : EuclideanSpace ℝ (Fin 2))
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₁ y i j) x)
    (h₂ : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ E₂ y i j) x) :
    matGunterOp nu (fun y ↦ E₁ y - E₂ y) x = matGunterOp nu E₁ x - matGunterOp nu E₂ x := by
  ext i j; simp only [matGunterOp_apply, Matrix.sub_apply, Fin.sum_univ_two]
  rw [planarPartial_sub i (h₁ 0 j) (h₂ 0 j), planarPartial_sub i (h₁ 1 j) (h₂ 1 j),
    planarPartial_sub 0 (h₁ 0 j) (h₂ 0 j), planarPartial_sub 1 (h₁ 1 j) (h₂ 1 j)]; ring

end DifferenceKernelCalculus

/-! ### Two-Dimensional Outgoing Helmholtz Fundamental Solution -/

section HelmholtzFundamentalSolution

/-- Two-dimensional outgoing Helmholtz fundamental solution
`γ_k(x, y) = (i / 4) H_0^{(1)}(k ‖x - y‖)` for `x, y ∈ ℝ^2` and wavenumber `k ∈ ℝ`. -/
noncomputable def helmholtzFundSol (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖)

/-- Definitional unfolding of `helmholtzFundSol`. -/
lemma helmholtzFundSol_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol k x y = (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖) := rfl

/-- Bridge expressing `helmholtzFundSol k x y` in terms of `outgoingHelmholtzMultipole 0 k`. -/
lemma helmholtzFundSol_eq_outgoingHelmholtzMultipole (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol k x y = (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (x - y) := by
  simp [helmholtzFundSol_def, outgoingHelmholtzMultipole_def]

/-- Translation invariance `γ_k(x, y) = γ_k(x - y, 0)` of the 2D Helmholtz fundamental solution. -/
lemma helmholtzFundSol_eq_origin (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol k x y = helmholtzFundSol k (x - y) 0 := by simp [helmholtzFundSol_def]

/-- Exchange symmetry `γ_k(x, y) = γ_k(y, x)` of the 2D Helmholtz fundamental solution. -/
lemma helmholtzFundSol_symm (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol k x y = helmholtzFundSol k y x := by
  rw [helmholtzFundSol_def, helmholtzFundSol_def, norm_sub_rev]

/-- Evenness `γ_k(-z, 0) = γ_k(z, 0)` of the radial 2D Helmholtz fundamental solution. -/
lemma helmholtzFundSol_neg_origin (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol k (-z) 0 = helmholtzFundSol k z 0 := by simp [helmholtzFundSol_def]

/-- Strict nonvanishing `γ_k(x, y) ≠ 0` away from the diagonal `x ≠ y` when `0 < k`. -/
theorem helmholtzFundSol_ne_zero {k : ℝ} (hk : 0 < k) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) : helmholtzFundSol k x y ≠ 0 := by
  rw [helmholtzFundSol_def]
  exact mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num))
    (Complex.hankelH1Int_ne_zero 0 (mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))))

/-- Smoothness (`C^∞`) of `z ↦ γ_k(z, y)` at every `x ≠ y` when `0 < k`. -/
theorem contDiffAt_helmholtzFundSol_left {k : ℝ} (hk : 0 < k) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) : ContDiffAt ℝ ∞ (fun z ↦ helmholtzFundSol k z y) x := by
  rw [show (fun z ↦ helmholtzFundSol k z y) =
      fun z ↦ (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (z - y) from
    funext fun z ↦ helmholtzFundSol_eq_outgoingHelmholtzMultipole k z y]
  exact contDiffAt_const.mul
    ((contDiffAt_outgoingHelmholtzMultipole 0 hk (sub_ne_zero.mpr hxy)).comp x
      (contDiffAt_id.sub contDiffAt_const))

/-- Smoothness (`C^∞`) of `z ↦ γ_k(x, z)` at every `x ≠ y` when `0 < k`. -/
theorem contDiffAt_helmholtzFundSol_right {k : ℝ} (hk : 0 < k) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) : ContDiffAt ℝ ∞ (fun z ↦ helmholtzFundSol k x z) y := by
  rw [show (fun z ↦ helmholtzFundSol k x z) = fun z ↦ helmholtzFundSol k z x from
    funext fun z ↦ helmholtzFundSol_symm k x z]
  exact contDiffAt_helmholtzFundSol_left hk hxy.symm

/-- Off-diagonal 2D Helmholtz PDE in the first variable: for `0 < k` and `x ≠ y`,
`Δ_x γ_k(x, y) + k^2 γ_k(x, y) = 0`. -/
theorem planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    planarScalarLaplacian (fun z ↦ helmholtzFundSol k z y) x +
      (k : ℂ) ^ 2 * helmholtzFundSol k x y = 0 := by
  have hfun : (fun z ↦ helmholtzFundSol k z y) =
      fun z ↦ (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (z - y) :=
    funext fun z ↦ helmholtzFundSol_eq_outgoingHelmholtzMultipole k z y
  have hpart (j : Fin 2) :
      planarPartial j (fun z ↦ (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (z - y)) =
        fun z ↦ (Complex.I / 4) * planarPartial j (outgoingHelmholtzMultipole 0 k) (z - y) :=
    funext fun z ↦ by rw [planarPartial_const_mul, planarPartial_comp_sub_right]
  have hbase := second_partials_outgoingHelmholtzMultipole_add_sq_eq_zero 0 hk
    (sub_ne_zero.mpr hxy)
  rw [hfun, planarScalarLaplacian_def, hpart 0, hpart 1, planarPartial_const_mul,
    planarPartial_const_mul, planarPartial_comp_sub_right, planarPartial_comp_sub_right,
    helmholtzFundSol_eq_outgoingHelmholtzMultipole]
  change (Complex.I / 4) *
      fderiv ℝ (fun z ↦ fderiv ℝ (outgoingHelmholtzMultipole 0 k) z (EuclideanSpace.single 0 1))
        (x - y) (EuclideanSpace.single 0 1) +
    (Complex.I / 4) *
      fderiv ℝ (fun z ↦ fderiv ℝ (outgoingHelmholtzMultipole 0 k) z (EuclideanSpace.single 1 1))
        (x - y) (EuclideanSpace.single 1 1) +
    (k : ℂ) ^ 2 * ((Complex.I / 4) * outgoingHelmholtzMultipole 0 k (x - y)) = 0
  linear_combination (Complex.I / 4) * hbase

/-- Off-diagonal 2D Helmholtz PDE in the second variable: for `0 < k` and `x ≠ y`,
`Δ_y γ_k(x, y) + k^2 γ_k(x, y) = 0`. -/
theorem planarScalarLaplacian_helmholtzFundSol_right_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    planarScalarLaplacian (fun z ↦ helmholtzFundSol k x z) y +
      (k : ℂ) ^ 2 * helmholtzFundSol k x y = 0 := by
  rw [show (fun z ↦ helmholtzFundSol k x z) = fun z ↦ helmholtzFundSol k z x from
    funext fun z ↦ helmholtzFundSol_symm k x z, helmholtzFundSol_symm]
  exact planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hxy.symm

end HelmholtzFundamentalSolution

/-! ### Two-Dimensional Kupradze Fundamental Displacement Tensor -/

section KupradzeFundamentalTensor

/-- Kupradze-type `2 × 2` displacement tensor built from arbitrary shear and compressional scalar
potentials `gammaS` and `gammaP`:
`E(x) = μ⁻¹ γ_s(x) I_2 + (ρ ω^2)⁻¹ ∇∇(γ_s - γ_p)(x)`. -/
noncomputable def kupradzeTensorOfPotentials (mu rho omega : ℝ)
    (gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    ((mu : ℂ)⁻¹) * gammaS x * (if i = j then 1 else 0) +
      (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
        planarPartial i (planarPartial j (fun z ↦ gammaS z - gammaP z)) x

/-- Definitional unfolding of `kupradzeTensorOfPotentials`. -/
lemma kupradzeTensorOfPotentials_def (mu rho omega : ℝ)
    (gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTensorOfPotentials mu rho omega gammaS gammaP x = Matrix.of fun i j ↦
      ((mu : ℂ)⁻¹) * gammaS x * (if i = j then 1 else 0) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
          planarPartial i (planarPartial j (fun z ↦ gammaS z - gammaP z)) x := rfl

@[simp, grind =] lemma kupradzeTensorOfPotentials_apply (mu rho omega : ℝ)
    (gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    kupradzeTensorOfPotentials mu rho omega gammaS gammaP x i j =
      ((mu : ℂ)⁻¹) * gammaS x * (if i = j then 1 else 0) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
          planarPartial i (planarPartial j (fun z ↦ gammaS z - gammaP z)) x := rfl

/-- Matrix-level expression `E(x) = (μ⁻¹ γ_s(x)) I_2 + (ρ ω^2)⁻¹ Hess(γ_s - γ_p)(x)`. -/
lemma kupradzeTensorOfPotentials_eq_smul_one_add_planarHessian (mu rho omega : ℝ)
    (gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTensorOfPotentials mu rho omega gammaS gammaP x =
      (((mu : ℂ)⁻¹) * gammaS x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) • planarHessian (fun z ↦ gammaS z - gammaP z) x := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Matrix symmetry `E(x)ᵀ = E(x)` of `kupradzeTensorOfPotentials` at any `C^2` point. -/
theorem isSymm_kupradzeTensorOfPotentials (mu rho omega : ℝ)
    {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hgs : ContDiffAt ℝ 2 gammaS x) (hgp : ContDiffAt ℝ 2 gammaP x) :
    (kupradzeTensorOfPotentials mu rho omega gammaS gammaP x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, kupradzeTensorOfPotentials_apply]
  have hcomm := (hgs.sub hgp).planarPartial_comm_gen j i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, hcomm]

/-- Difference of outgoing shear and compressional Helmholtz fundamental solutions
`R(x, y) = γ_{k_s}(x, y) - γ_{k_p}(x, y)`. -/
noncomputable def kupradzeDiffPotential (lam mu rho omega : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  helmholtzFundSol (sWaveNumber mu rho omega) x y -
    helmholtzFundSol (pWaveNumber lam mu rho omega) x y

/-- Definitional unfolding of `kupradzeDiffPotential`. -/
lemma kupradzeDiffPotential_def (lam mu rho omega : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeDiffPotential lam mu rho omega x y =
      helmholtzFundSol (sWaveNumber mu rho omega) x y -
        helmholtzFundSol (pWaveNumber lam mu rho omega) x y := rfl

/-- Exchange symmetry `R(x, y) = R(y, x)` of `kupradzeDiffPotential`. -/
lemma kupradzeDiffPotential_symm (lam mu rho omega : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeDiffPotential lam mu rho omega x y = kupradzeDiffPotential lam mu rho omega y x := by
  rw [kupradzeDiffPotential_def, kupradzeDiffPotential_def]
  congr 1 <;> exact helmholtzFundSol_symm _ x y

/-- Translation invariance `R(x, y) = R(x - y, 0)` of `kupradzeDiffPotential`. -/
lemma kupradzeDiffPotential_eq_origin (lam mu rho omega : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeDiffPotential lam mu rho omega x y =
      kupradzeDiffPotential lam mu rho omega (x - y) 0 := by
  rw [kupradzeDiffPotential_def, kupradzeDiffPotential_def]
  congr 1 <;> exact helmholtzFundSol_eq_origin _ x y

/-- Smoothness (`C^∞`) of `z ↦ R(z, y)` at `x ≠ y` for positive `ρ, ω` and strongly elliptic
Lamé parameters `λ, μ`. -/
theorem contDiffAt_kupradzeDiffPotential_left {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun z ↦ kupradzeDiffPotential lam mu rho omega z y) x :=
  (contDiffAt_helmholtzFundSol_left (sWaveNumber_pos hrho homega hell.1) hxy).sub
    (contDiffAt_helmholtzFundSol_left (pWaveNumber_pos hrho homega hell.2) hxy)

/-- Smoothness (`C^∞`) of `z ↦ R(x, z)` at `x ≠ y` for positive `ρ, ω` and strongly elliptic
Lamé parameters `λ, μ`. -/
theorem contDiffAt_kupradzeDiffPotential_right {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun z ↦ kupradzeDiffPotential lam mu rho omega x z) y := by
  rw [show (fun z ↦ kupradzeDiffPotential lam mu rho omega x z) =
      fun z ↦ kupradzeDiffPotential lam mu rho omega z x from
    funext fun z ↦ kupradzeDiffPotential_symm lam mu rho omega x z]
  exact contDiffAt_kupradzeDiffPotential_left hrho homega hell hxy.symm

/-- Two-dimensional Kupradze fundamental displacement tensor for the time-harmonic planar Navier
system: `E(x, y) = μ⁻¹ γ_{k_s}(x, y) I_2 + (ρ ω^2)⁻¹ ∇_x ∇_x (γ_{k_s}(x, y) - γ_{k_p}(x, y))`. -/
noncomputable def kupradzeTensor (lam mu rho omega : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    ((mu : ℂ)⁻¹) * helmholtzFundSol (sWaveNumber mu rho omega) x y * (if i = j then 1 else 0) +
      (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
        planarPartial i (planarPartial j (fun z ↦ kupradzeDiffPotential lam mu rho omega z y)) x

/-- Definitional unfolding of `kupradzeTensor`. -/
lemma kupradzeTensor_def (lam mu rho omega : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTensor lam mu rho omega x y = Matrix.of fun i j ↦
      ((mu : ℂ)⁻¹) * helmholtzFundSol (sWaveNumber mu rho omega) x y * (if i = j then 1 else 0) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
          planarPartial i
            (planarPartial j (fun z ↦ kupradzeDiffPotential lam mu rho omega z y)) x := rfl

@[simp, grind =] lemma kupradzeTensor_apply (lam mu rho omega : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    kupradzeTensor lam mu rho omega x y i j =
      ((mu : ℂ)⁻¹) * helmholtzFundSol (sWaveNumber mu rho omega) x y * (if i = j then 1 else 0) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
          planarPartial i
            (planarPartial j (fun z ↦ kupradzeDiffPotential lam mu rho omega z y)) x := rfl

/-- `kupradzeTensor` is `kupradzeTensorOfPotentials` instantiated on the outgoing shear and
compressional Helmholtz fundamental solutions. -/
lemma kupradzeTensor_eq_kupradzeTensorOfPotentials (lam mu rho omega : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTensor lam mu rho omega x y =
      kupradzeTensorOfPotentials mu rho omega
        (fun z ↦ helmholtzFundSol (sWaveNumber mu rho omega) z y)
        (fun z ↦ helmholtzFundSol (pWaveNumber lam mu rho omega) z y) x := rfl

/-- Equivalent `μ⁻¹ (γ_{k_s} I_2 + k_s^{-2} ∇_x ∇_x R)` form of `kupradzeTensor` when `0 ≤ ρ` and
`0 < μ`. -/
lemma kupradzeTensor_eq_inv_mu_mul_sWaveNumber_sq {lam mu rho : ℝ} (omega : ℝ)
    (hrho : 0 ≤ rho) (hmu : 0 < mu) (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTensor lam mu rho omega x y =
      ((mu : ℂ)⁻¹) •
        (helmholtzFundSol (sWaveNumber mu rho omega) x y • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (((sWaveNumber mu rho omega : ℂ) ^ 2)⁻¹) •
            planarHessian (fun z ↦ kupradzeDiffPotential lam mu rho omega z y) x) := by
  have hdisp : ((rho * omega ^ 2 : ℝ) : ℂ) = (mu : ℂ) * (sWaveNumber mu rho omega : ℂ) ^ 2 := by
    exact_mod_cast (mul_sWaveNumber_sq hrho hmu omega).symm
  ext i j; rw [kupradzeTensor_apply, hdisp, mul_inv]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Translation invariance `E(x, y) = E(x - y, 0)` of the 2D Kupradze fundamental tensor. -/
lemma kupradzeTensor_eq_origin (lam mu rho omega : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTensor lam mu rho omega x y = kupradzeTensor lam mu rho omega (x - y) 0 := by
  ext i j; simp only [kupradzeTensor_apply]
  rw [helmholtzFundSol_eq_origin _ x y,
    show (fun z ↦ kupradzeDiffPotential lam mu rho omega z y) =
        fun z ↦ kupradzeDiffPotential lam mu rho omega (z - y) 0 from
      funext fun z ↦ kupradzeDiffPotential_eq_origin lam mu rho omega z y,
    show planarPartial j (fun z ↦ kupradzeDiffPotential lam mu rho omega (z - y) 0) =
        fun z ↦ planarPartial j (fun w ↦ kupradzeDiffPotential lam mu rho omega w 0) (z - y) from
      funext fun z ↦ planarPartial_comp_sub_right j
        (fun w ↦ kupradzeDiffPotential lam mu rho omega w 0) z y,
    planarPartial_comp_sub_right]

/-- Exchange symmetry `E(x, y) = E(y, x)` of the 2D Kupradze fundamental tensor. -/
theorem kupradzeTensor_symm (lam mu rho omega : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTensor lam mu rho omega x y = kupradzeTensor lam mu rho omega y x := by
  rw [kupradzeTensor_eq_origin, kupradzeTensor_eq_origin lam mu rho omega y x]
  have heven : ∀ z, kupradzeDiffPotential lam mu rho omega (-z) 0 =
      kupradzeDiffPotential lam mu rho omega z 0 := fun z ↦ by
    rw [kupradzeDiffPotential_def, kupradzeDiffPotential_def,
      helmholtzFundSol_neg_origin, helmholtzFundSol_neg_origin]
  ext i j
  simp only [kupradzeTensor_apply, show y - x = -(x - y) by abel, helmholtzFundSol_neg_origin]
  rw [planarPartial_planarPartial_of_even heven i j (x - y)]

/-- Matrix symmetry `E(x, y)ᵀ = E(x, y)` of the 2D Kupradze fundamental tensor for `x ≠ y`. -/
theorem isSymm_kupradzeTensor {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    (kupradzeTensor lam mu rho omega x y).IsSymm := by
  rw [kupradzeTensor_eq_kupradzeTensorOfPotentials]
  exact isSymm_kupradzeTensorOfPotentials mu rho omega
    ((contDiffAt_helmholtzFundSol_left (sWaveNumber_pos hrho homega hell.1) hxy).of_le (by simp))
    ((contDiffAt_helmholtzFundSol_left (pWaveNumber_pos hrho homega hell.2) hxy).of_le (by simp))

/-- Transpose invariance `(E(x, y))ᵀ = E(x, y)` of `kupradzeTensor` for `x ≠ y`. -/
lemma kupradzeTensor_transpose {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    (kupradzeTensor lam mu rho omega x y).transpose = kupradzeTensor lam mu rho omega x y :=
  isSymm_kupradzeTensor hrho homega hell hxy

/-- Entrywise `C^∞` smoothness of `z ↦ E(z, y)` at every `x ≠ y`. -/
theorem contDiffAt_kupradzeTensor_left {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ kupradzeTensor lam mu rho omega z y i j) x := by
  have hR := contDiffAt_kupradzeDiffPotential_left hrho homega hell hxy
  exact ((contDiffAt_const.mul (contDiffAt_helmholtzFundSol_left
    (sWaveNumber_pos hrho homega hell.1) hxy)).mul contDiffAt_const).add
    (contDiffAt_const.mul ((hR.planarPartial (m := ∞) (by simp) j).planarPartial (m := ∞)
      (by simp) i))

/-- Entrywise `C^∞` smoothness of `z ↦ E(x, z)` at every `x ≠ y`. -/
theorem contDiffAt_kupradzeTensor_right {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ kupradzeTensor lam mu rho omega x z i j) y := by
  rw [show (fun z ↦ kupradzeTensor lam mu rho omega x z i j) =
      fun z ↦ kupradzeTensor lam mu rho omega z x i j from
    funext fun z ↦ by rw [kupradzeTensor_symm]]
  exact contDiffAt_kupradzeTensor_left hrho homega hell hxy.symm i j

/-- Columnwise `C^∞` smoothness of `z ↦ E(z, y)_{· j}` at every `x ≠ y`. -/
theorem contDiffAt_kupradzeTensor_col_left {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (j : Fin 2) :
    ContDiffAt ℝ ∞
      (fun z ↦ planarVecMk (kupradzeTensor lam mu rho omega z y 0 j)
        (kupradzeTensor lam mu rho omega z y 1 j)) x := by
  rw [show (fun z ↦ planarVecMk (kupradzeTensor lam mu rho omega z y 0 j)
        (kupradzeTensor lam mu rho omega z y 1 j)) =
      fun z ↦ kupradzeTensor lam mu rho omega z y 0 j • planarVecMk 1 0 +
        kupradzeTensor lam mu rho omega z y 1 j • planarVecMk 0 1 by ext z i; fin_cases i <;> simp]
  exact ((contDiffAt_kupradzeTensor_left hrho homega hell hxy 0 j).smul contDiffAt_const).add
    ((contDiffAt_kupradzeTensor_left hrho homega hell hxy 1 j).smul contDiffAt_const)

end KupradzeFundamentalTensor

/-! ### Column Divergence, Conormal Traction Splitting, and Off-Diagonal Navier PDE -/

section TractionSplittingAndNavierPDE

private lemma elastic_dispersion_ratios {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : omega ≠ 0) (hell : IsPlanarStronglyElliptic lam mu) :
    ((rho * omega ^ 2 : ℝ) : ℂ) ≠ 0 ∧ (mu : ℂ) ≠ 0 ∧
    (mu : ℂ) * (sWaveNumber mu rho omega : ℂ) ^ 2 = ((rho * omega ^ 2 : ℝ) : ℂ) ∧
    (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (sWaveNumber mu rho omega : ℂ) ^ 2 = ((mu : ℂ)⁻¹) ∧
    (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (pWaveNumber lam mu rho omega : ℂ) ^ 2 =
      (((lam + 2 * mu : ℝ) : ℂ)⁻¹) ∧
    (mu : ℂ) * (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (sWaveNumber mu rho omega : ℂ) ^ 2 = 1 ∧
    (mu : ℂ) * (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (pWaveNumber lam mu rho omega : ℂ) ^ 2 +
      ((lam + mu : ℝ) : ℂ) * (((lam + 2 * mu : ℝ) : ℂ)⁻¹) = 1 := by
  have hro_ne : ((rho * omega ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hrho.ne' (pow_ne_zero 2 homega))
  have hmu_ne : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hell.1.ne'
  have hp_ne : ((lam + 2 * mu : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hell.2.ne'
  have hdispS : (mu : ℂ) * (sWaveNumber mu rho omega : ℂ) ^ 2 = ((rho * omega ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast mul_sWaveNumber_sq hrho.le hell.1 omega
  have hdispP : ((lam + 2 * mu : ℝ) : ℂ) * (pWaveNumber lam mu rho omega : ℂ) ^ 2 =
      ((rho * omega ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast mul_pWaveNumber_sq hrho.le hell.2 omega
  have hks1 : (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (sWaveNumber mu rho omega : ℂ) ^ 2 =
      ((mu : ℂ)⁻¹) := by field_simp [hro_ne, hmu_ne]; linear_combination hdispS
  have hkp1 : (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (pWaveNumber lam mu rho omega : ℂ) ^ 2 =
      (((lam + 2 * mu : ℝ) : ℂ)⁻¹) := by field_simp [hro_ne, hp_ne]; linear_combination hdispP
  have hks2 : (mu : ℂ) * (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
      (sWaveNumber mu rho omega : ℂ) ^ 2 = 1 := by rw [mul_assoc, hks1, mul_inv_cancel₀ hmu_ne]
  have hkp2 : (mu : ℂ) * (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
      (pWaveNumber lam mu rho omega : ℂ) ^ 2 +
      ((lam + mu : ℝ) : ℂ) * (((lam + 2 * mu : ℝ) : ℂ)⁻¹) = 1 := by
    rw [mul_assoc, hkp1, ← add_mul,
      show (mu : ℂ) + ((lam + mu : ℝ) : ℂ) = ((lam + 2 * mu : ℝ) : ℂ) by push_cast; ring,
      mul_inv_cancel₀ hp_ne]
  exact ⟨hro_ne, hmu_ne, hdispS, hks1, hkp1, hks2, hkp2⟩

private lemma planarScalarLaplacian_sub_helmholtz {lam mu rho omega : ℝ}
    {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hgs : ContDiffAt ℝ 2 gammaS x) (hgp : ContDiffAt ℝ 2 gammaP x)
    (hhelmS : planarScalarLaplacian gammaS x +
      (sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS x = 0)
    (hhelmP : planarScalarLaplacian gammaP x +
      (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP x = 0) :
    planarScalarLaplacian (fun z ↦ gammaS z - gammaP z) x =
      -(sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS x +
        (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP x := by
  have hpart (k : Fin 2) : planarPartial k (fun z ↦ gammaS z - gammaP z) =ᶠ[𝓝 x]
      fun z ↦ planarPartial k gammaS z - planarPartial k gammaP z :=
    ((hgs.eventually (by simp)).and (hgp.eventually (by simp))).mono fun z ⟨h1, h2⟩ ↦
      planarPartial_sub k (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have hsub : planarScalarLaplacian (fun z ↦ gammaS z - gammaP z) x =
      planarScalarLaplacian gammaS x - planarScalarLaplacian gammaP x := by
    rw [planarScalarLaplacian_def, planarScalarLaplacian_def, planarScalarLaplacian_def,
      planarPartial_congr_nhds 0 (hpart 0), planarPartial_congr_nhds 1 (hpart 1),
      planarPartial_sub 0 (hgs.differentiableAt_planarPartial 0)
        (hgp.differentiableAt_planarPartial 0),
      planarPartial_sub 1 (hgs.differentiableAt_planarPartial 1)
        (hgp.differentiableAt_planarPartial 1)]; ring
  rw [hsub]; linear_combination hhelmS - hhelmP

private lemma planarPartial_planarScalarLaplacian_sub_helmholtz {lam mu rho omega : ℝ}
    {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hgs : ContDiffAt ℝ 3 gammaS x) (hgp : ContDiffAt ℝ 3 gammaP x)
    (hhelmS : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaS z + (sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS z = 0)
    (hhelmP : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaP z + (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP z = 0)
    (j : Fin 2) :
    planarPartial j (planarScalarLaplacian (fun z ↦ gammaS z - gammaP z)) x =
      -(sWaveNumber mu rho omega : ℂ) ^ 2 * planarPartial j gammaS x +
        (pWaveNumber lam mu rho omega : ℂ) ^ 2 * planarPartial j gammaP x := by
  have hev : planarScalarLaplacian (fun z ↦ gammaS z - gammaP z) =ᶠ[𝓝 x]
      fun z ↦ -(sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS z +
        (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP z := by
    filter_upwards [(hgs.eventually (by simp)).and (hgp.eventually (by simp)), hhelmS, hhelmP] with
      z ⟨h1, h2⟩ hs hp
    exact planarScalarLaplacian_sub_helmholtz (h1.of_le (by norm_num))
      (h2.of_le (by norm_num)) hs hp
  rw [planarPartial_congr_nhds j hev,
    planarPartial_add j ((hgs.differentiableAt (by norm_num)).const_mul _)
      ((hgp.differentiableAt (by norm_num)).const_mul _),
    planarPartial_const_mul, planarPartial_const_mul]

/-- Column-wise divergence identity for `kupradzeTensorOfPotentials` generated by `C^3` local
Helmholtz potentials `γ_s, γ_p`: `(∇ · E(x))_j = (λ + 2 μ)⁻¹ ∂_j γ_p(x)`. -/
theorem matColDiv_kupradzeTensorOfPotentials {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : omega ≠ 0) (hell : IsPlanarStronglyElliptic lam mu)
    {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hgs : ContDiffAt ℝ 3 gammaS x) (hgp : ContDiffAt ℝ 3 gammaP x)
    (hhelmS : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaS z + (sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS z = 0)
    (hhelmP : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaP z + (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP z = 0) :
    matColDiv (kupradzeTensorOfPotentials mu rho omega gammaS gammaP) x =
      (((lam + 2 * mu : ℝ) : ℂ)⁻¹) • planarGrad gammaP x := by
  have hR : ContDiffAt ℝ 3 (fun z ↦ gammaS z - gammaP z) x := hgs.sub hgp
  obtain ⟨_, _, _, hks_ratio, hkp_ratio, _, _⟩ := elastic_dispersion_ratios hrho homega hell
  have hcoord (j : Fin 2) :
      matColDiv (kupradzeTensorOfPotentials mu rho omega gammaS gammaP) x j =
        (((lam + 2 * mu : ℝ) : ℂ)⁻¹) * planarPartial j gammaP x := by
    simp only [matColDiv_apply, Fin.sum_univ_two, kupradzeTensorOfPotentials_apply]
    rw [planarPartial_add 0 (((hgs.differentiableAt (by norm_num)).const_mul _).mul_const _)
        (((hR.planarPartial (m := 2) (by norm_num) j).differentiableAt_planarPartial 0).const_mul
          _),
      planarPartial_add 1 (((hgs.differentiableAt (by norm_num)).const_mul _).mul_const _)
        (((hR.planarPartial (m := 2) (by norm_num) j).differentiableAt_planarPartial 1).const_mul
          _),
      planarPartial_mul_const, planarPartial_mul_const, planarPartial_const_mul,
      planarPartial_const_mul, planarPartial_const_mul, planarPartial_const_mul]
    have hlap := hR.planarScalarLaplacian_planarPartial j
    rw [planarScalarLaplacian_def] at hlap
    have hstep := planarPartial_planarScalarLaplacian_sub_helmholtz hgs hgp hhelmS hhelmP j
    have hdiag : planarPartial 0 gammaS x * (if (0 : Fin 2) = j then 1 else 0) +
        planarPartial 1 gammaS x * (if (1 : Fin 2) = j then 1 else 0) =
        planarPartial j gammaS x := by fin_cases j <;> simp
    linear_combination ((mu : ℂ)⁻¹) * hdiag +
      (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (hlap + hstep) -
      planarPartial j gammaS x * hks_ratio + planarPartial j gammaP x * hkp_ratio
  exact euclideanFinTwo_ext (hcoord 0) (hcoord 1)

/-- Entrywise normal derivative expansion for `kupradzeTensorOfPotentials` at any `C^3` point. -/
theorem matNormalDeriv_kupradzeTensorOfPotentials (mu rho omega : ℝ)
    (nu : EuclideanSpace ℝ (Fin 2)) {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hgs : ContDiffAt ℝ 3 gammaS x)
    (hgp : ContDiffAt ℝ 3 gammaP x) (i j : Fin 2) :
    matNormalDeriv nu (kupradzeTensorOfPotentials mu rho omega gammaS gammaP) x i j =
      ((mu : ℂ)⁻¹) * normalDerivScalar nu gammaS x * (if i = j then 1 else 0) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
          ∑ l : Fin 2, (nu l : ℂ) *
            planarPartial l
              (planarPartial i (planarPartial j (fun z ↦ gammaS z - gammaP z))) x := by
  have hR : ContDiffAt ℝ 3 (fun z ↦ gammaS z - gammaP z) x := hgs.sub hgp
  rw [matNormalDeriv_apply]
  simp only [kupradzeTensorOfPotentials_apply]
  rw [normalDerivScalar_add nu (((hgs.differentiableAt (by norm_num)).const_mul _).mul_const _)
      (((hR.planarPartial (m := 2) (by norm_num) j).differentiableAt_planarPartial i).const_mul _),
    normalDerivScalar_const_mul,
    normalDerivScalar_eq_sum nu (planarPartial i (planarPartial j (fun z ↦ gammaS z - gammaP z))) x]
  by_cases hij : i = j <;> simp [hij]

/-- Entrywise matrix Günter operator expansion for `kupradzeTensorOfPotentials` at any `C^3`
point. -/
theorem matGunterOp_kupradzeTensorOfPotentials (mu rho omega : ℝ)
    (nu : EuclideanSpace ℝ (Fin 2)) {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hgs : ContDiffAt ℝ 3 gammaS x)
    (hgp : ContDiffAt ℝ 3 gammaP x) (i j : Fin 2) :
    matGunterOp nu (kupradzeTensorOfPotentials mu rho omega gammaS gammaP) x i j =
      ((mu : ℂ)⁻¹) * matGunterOp nu (fun z ↦ gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x i j +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
          matGunterOp nu (planarHessian (fun z ↦ gammaS z - gammaP z)) x i j := by
  have hR : ContDiffAt ℝ 3 (fun z ↦ gammaS z - gammaP z) x := hgs.sub hgp
  have h1 : ∀ a b : Fin 2, DifferentiableAt ℝ
      (fun z ↦ (((mu : ℂ)⁻¹) • (gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ))) a b) x := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simpa using (hgs.differentiableAt (by norm_num)).const_mul _
    · simp [Matrix.one_apply_ne hab]
  have h2 : ∀ a b : Fin 2, DifferentiableAt ℝ
      (fun z ↦ ((((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) •
        planarHessian (fun w ↦ gammaS w - gammaP w) z) a b) x := fun a b ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul, planarHessian_apply] using
      ((hR.planarPartial (m := 2) (by norm_num) b).differentiableAt_planarPartial a).const_mul _
  have hrep : kupradzeTensorOfPotentials mu rho omega gammaS gammaP =
      fun z ↦ (((mu : ℂ)⁻¹) • (gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) • planarHessian (fun w ↦ gammaS w - gammaP w) z := by
    ext z a b; rw [kupradzeTensorOfPotentials_eq_smul_one_add_planarHessian]; simp [smul_smul]
  rw [hrep, matGunterOp_add nu h1 h2, matGunterOp_const_smul, matGunterOp_const_smul]; rfl

/-- Conormal traction Günter decomposition for `kupradzeTensorOfPotentials` generated by `C^3`
local Helmholtz potentials `γ_s, γ_p`:
`T_{λ,μ}(E, ν)(x) = -ν (∇R(x))ᵀ + (∂_ν γ_s(x)) I_2 + M(∂, ν)(2 μ E - γ_s I_2)(x)`
where `R = γ_s - γ_p`. -/
theorem matConormalTraction_kupradzeTensorOfPotentials {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : omega ≠ 0) (hell : IsPlanarStronglyElliptic lam mu) (nu : EuclideanSpace ℝ (Fin 2))
    {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hgs : ContDiffAt ℝ 3 gammaS x) (hgp : ContDiffAt ℝ 3 gammaP x)
    (hhelmS : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaS z + (sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS z = 0)
    (hhelmP : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaP z + (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP z = 0) :
    matConormalTraction lam mu nu (kupradzeTensorOfPotentials mu rho omega gammaS gammaP) x =
      -Matrix.of (fun i j ↦ (nu i : ℂ) * planarPartial j (fun z ↦ gammaS z - gammaP z) x) +
        normalDerivScalar nu gammaS x • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        matGunterOp nu (fun z ↦
          ((2 * mu : ℝ) : ℂ) • kupradzeTensorOfPotentials mu rho omega gammaS gammaP z -
            gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x := by
  let R : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ gammaS z - gammaP z
  let E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
    kupradzeTensorOfPotentials mu rho omega gammaS gammaP
  have hR : ContDiffAt ℝ 3 R x := hgs.sub hgp
  obtain ⟨_, hmu_ne, _, _, _, hks_ratio, hkp_ratio⟩ := elastic_dispersion_ratios hrho homega hell
  have hdiffE : ∀ a b : Fin 2, DifferentiableAt ℝ (fun z ↦ E z a b) x := fun a b ↦
    (((hgs.differentiableAt (by norm_num)).const_mul _).mul_const _).add
      (((hR.planarPartial (m := 2) (by norm_num) b).differentiableAt_planarPartial a).const_mul _)
  have hdiff2E : ∀ a b : Fin 2, DifferentiableAt ℝ (fun z ↦ (((2 * mu : ℝ) : ℂ) • E z) a b) x :=
    fun a b ↦ by simpa only [Matrix.smul_apply, smul_eq_mul] using (hdiffE a b).const_mul _
  have hdiffS : ∀ a b : Fin 2, DifferentiableAt ℝ
      (fun z ↦ (gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a b) x := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simpa using hgs.differentiableAt (by norm_num)
    · simp [Matrix.one_apply_ne hab]
  have hdiffμS : ∀ a b : Fin 2, DifferentiableAt ℝ
      (fun z ↦ (((mu : ℂ)⁻¹) • (gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ))) a b) x := fun a b ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using (hdiffS a b).const_mul _
  have hdiffH : ∀ a b : Fin 2, DifferentiableAt ℝ
      (fun z ↦ ((((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) • planarHessian R z) a b) x := fun a b ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul, planarHessian_apply] using
      ((hR.planarPartial (m := 2) (by norm_num) b).differentiableAt_planarPartial a).const_mul _
  have hE_split : E = fun z ↦
      ((mu : ℂ)⁻¹) • (gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) • planarHessian R z := by
    ext z a b
    rw [show E z a b = kupradzeTensorOfPotentials mu rho omega gammaS gammaP z a b from rfl,
      kupradzeTensorOfPotentials_eq_smul_one_add_planarHessian]
    simp [R, smul_smul]
  have hcommH (i j : Fin 2) :
      matNormalDeriv nu (planarHessian R) x i j - matGunterOp nu (planarHessian R) x i j =
        (nu i : ℂ) * planarScalarLaplacian (planarPartial j R) x := by
    have hci := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i)
      (normalDerivVec_planarGrad_sub_gunterOp nu (hR.planarPartial (m := 2) (by norm_num) j))
    fin_cases i <;>
      simpa [matNormalDeriv_apply, matGunterOp_apply_eq_gunterOp, normalDerivVec_apply,
        planarHessian_apply, planarGrad_def, realToComplexVec_apply, mul_comm] using hci
  have hnd : matNormalDeriv nu E x =
      ((mu : ℂ)⁻¹) • (normalDerivScalar nu gammaS x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) • matNormalDeriv nu (planarHessian R) x := by
    rw [hE_split, matNormalDeriv_add nu hdiffμS hdiffH, matNormalDeriv_const_smul,
      matNormalDeriv_const_smul, matNormalDeriv_smul_one]
  have hmg : matGunterOp nu E x =
      ((mu : ℂ)⁻¹) • matGunterOp nu (fun z ↦ gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x +
        (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) • matGunterOp nu (planarHessian R) x := by
    rw [hE_split, matGunterOp_add nu hdiffμS hdiffH, matGunterOp_const_smul, matGunterOp_const_smul]
  rw [show kupradzeTensorOfPotentials mu rho omega gammaS gammaP = E from rfl,
    matConormalTraction_eq_gunter_decomp,
    matColDiv_kupradzeTensorOfPotentials hrho homega hell hgs hgp hhelmS hhelmP,
    matGunterOp_sub nu hdiff2E hdiffS, matGunterOp_const_smul]
  ext i j
  have hR_j : planarPartial j R x = planarPartial j gammaS x - planarPartial j gammaP x :=
    planarPartial_sub j (hgs.differentiableAt (by norm_num)) (hgp.differentiableAt (by norm_num))
  have hlap_j : planarScalarLaplacian (planarPartial j R) x =
      -(sWaveNumber mu rho omega : ℂ) ^ 2 * planarPartial j gammaS x +
        (pWaveNumber lam mu rho omega : ℂ) ^ 2 * planarPartial j gammaP x := by
    rw [hR.planarScalarLaplacian_planarPartial j]
    exact planarPartial_planarScalarLaplacian_sub_helmholtz hgs hgp hhelmS hhelmP j
  have hnd_ij := congr_fun (congr_fun hnd i) j
  have hmg_ij := congr_fun (congr_fun hmg i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hnd_ij hmg_ij
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, planarGrad_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  linear_combination (mu : ℂ) * hnd_ij - (mu : ℂ) * hmg_ij +
    (normalDerivScalar nu gammaS x * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j -
      matGunterOp nu (fun z ↦ gammaS z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x i j) *
      mul_inv_cancel₀ hmu_ne +
    (mu : ℂ) * (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * (hcommH i j + (nu i : ℂ) * hlap_j) +
    (nu i : ℂ) * hR_j - (nu i : ℂ) * planarPartial j gammaS x * hks_ratio +
    (nu i : ℂ) * planarPartial j gammaP x * hkp_ratio

private lemma planarScalarLaplacian_const_mul_add (a b : ℂ)
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    planarScalarLaplacian (fun z ↦ a * f z + b * g z) x =
      a * planarScalarLaplacian f x + b * planarScalarLaplacian g x := by
  have hpart (k : Fin 2) : planarPartial k (fun z ↦ a * f z + b * g z) =ᶠ[𝓝 x]
      fun z ↦ a * planarPartial k f z + b * planarPartial k g z :=
    ((hf.eventually (by simp)).and (hg.eventually (by simp))).mono fun z ⟨h1, h2⟩ ↦ by
      rw [planarPartial_add k ((h1.differentiableAt (by norm_num)).const_mul a)
        ((h2.differentiableAt (by norm_num)).const_mul b),
        planarPartial_const_mul, planarPartial_const_mul]
  rw [planarScalarLaplacian_def, planarScalarLaplacian_def, planarScalarLaplacian_def,
    planarPartial_congr_nhds 0 (hpart 0), planarPartial_congr_nhds 1 (hpart 1),
    planarPartial_add 0 ((hf.differentiableAt_planarPartial 0).const_mul a)
      ((hg.differentiableAt_planarPartial 0).const_mul b),
    planarPartial_add 1 ((hf.differentiableAt_planarPartial 1).const_mul a)
      ((hg.differentiableAt_planarPartial 1).const_mul b),
    planarPartial_const_mul, planarPartial_const_mul, planarPartial_const_mul,
    planarPartial_const_mul]; ring

/-- Off-diagonal Kupradze–Navier PDE for every column of `kupradzeTensorOfPotentials` generated
by `C^4` local Helmholtz potentials `γ_s, γ_p`: `K_{λ,μ,ρ,ω}(E_{· j})(x) = 0`. -/
theorem kupradzeNavierOp_col_kupradzeTensorOfPotentials {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : omega ≠ 0) (hell : IsPlanarStronglyElliptic lam mu)
    {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hgs : ContDiffAt ℝ 4 gammaS x) (hgp : ContDiffAt ℝ 4 gammaP x)
    (hhelmS : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaS z + (sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS z = 0)
    (hhelmP : ∀ᶠ z in 𝓝 x,
      planarScalarLaplacian gammaP z + (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP z = 0)
    (j : Fin 2) :
    kupradzeNavierOp lam mu rho omega
      (fun z ↦ planarVecMk (kupradzeTensorOfPotentials mu rho omega gammaS gammaP z 0 j)
        (kupradzeTensorOfPotentials mu rho omega gammaS gammaP z 1 j)) x = 0 := by
  let R : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ gammaS z - gammaP z
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦
    planarVecMk (kupradzeTensorOfPotentials mu rho omega gammaS gammaP z 0 j)
      (kupradzeTensorOfPotentials mu rho omega gammaS gammaP z 1 j)
  have hR4 : ContDiffAt ℝ 4 R x := hgs.sub hgp
  obtain ⟨hro_ne, _, hdispS, _, _, hks_ratio, hkp_ratio⟩ :=
    elastic_dispersion_ratios hrho homega hell
  have hdiv_ev : planarDiv u =ᶠ[𝓝 x]
      fun z ↦ (((lam + 2 * mu : ℝ) : ℂ)⁻¹) * planarPartial j gammaP z := by
    filter_upwards [(hgs.eventually (by simp)).and (hgp.eventually (by simp)),
      eventually_eventually_nhds.mpr hhelmS, eventually_eventually_nhds.mpr hhelmP] with
      z ⟨h1, h2⟩ hs hp
    have hdj := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v j)
      (matColDiv_kupradzeTensorOfPotentials hrho homega hell
        (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) hs hp)
    rw [matColDiv_eq_planarDiv_col] at hdj; simpa [u] using hdj
  have hR_ij (i : Fin 2) :
      planarPartial i (planarPartial j R) x =
        planarPartial i (planarPartial j gammaS) x -
          planarPartial i (planarPartial j gammaP) x := by
    rw [planarPartial_congr_nhds i
        (((hgs.eventually (by simp)).and (hgp.eventually (by simp))).mono fun z ⟨h1, h2⟩ ↦
          planarPartial_sub j (h1.differentiableAt (by norm_num))
            (h2.differentiableAt (by norm_num))),
      planarPartial_sub i ((hgs.of_le (by norm_num)).differentiableAt_planarPartial j)
        ((hgp.of_le (by norm_num)).differentiableAt_planarPartial j)]
  have hcoord (i : Fin 2) : kupradzeNavierOp lam mu rho omega u x i = 0 := by
    have hui : (fun z ↦ u z i) =
        fun z ↦ (((mu : ℂ)⁻¹) * (if i = j then 1 else 0)) * gammaS z +
          (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) * planarPartial i (planarPartial j R) z := by
      ext z
      fin_cases i <;>
        (dsimp only [Fin.zero_eta, Fin.mk_one, u, R];
         change ((mu : ℂ)⁻¹) * gammaS z * (if _ = j then 1 else 0) + _ = _; ring)
    have hR2 : ContDiffAt ℝ 2 (planarPartial i (planarPartial j R)) x :=
      (hR4.planarPartial (m := 3) (by norm_num) j).planarPartial (m := 2) (by norm_num) i
    have hlap_i : planarScalarLaplacian (fun z ↦ u z i) x =
        (((mu : ℂ)⁻¹) * (if i = j then 1 else 0)) * planarScalarLaplacian gammaS x +
          (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) *
            planarScalarLaplacian (planarPartial i (planarPartial j R)) x := by
      rw [hui]
      exact planarScalarLaplacian_const_mul_add _ _ (hgs.of_le (by norm_num)) hR2
    have hlapS_x : planarScalarLaplacian gammaS x =
        -(sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS x := by
      linear_combination hhelmS.self_of_nhds
    have hlapR_ij : planarScalarLaplacian (planarPartial i (planarPartial j R)) x =
        -(sWaveNumber mu rho omega : ℂ) ^ 2 * planarPartial i (planarPartial j gammaS) x +
          (pWaveNumber lam mu rho omega : ℂ) ^ 2 * planarPartial i (planarPartial j gammaP) x := by
      rw [hR4.planarScalarLaplacian_planarPartial_planarPartial i j,
        planarPartial_congr_nhds i (by
          filter_upwards [(hgs.eventually (by simp)).and (hgp.eventually (by simp)),
            eventually_eventually_nhds.mpr hhelmS, eventually_eventually_nhds.mpr hhelmP] with
            z ⟨h1, h2⟩ hs hp
          exact planarPartial_planarScalarLaplacian_sub_helmholtz (h1.of_le (by norm_num))
            (h2.of_le (by norm_num)) hs hp j),
        planarPartial_add i
          (((hgs.of_le (by norm_num)).differentiableAt_planarPartial j).const_mul _)
          (((hgp.of_le (by norm_num)).differentiableAt_planarPartial j).const_mul _),
        planarPartial_const_mul, planarPartial_const_mul]
    rw [kupradzeNavierOp_apply, lameNavierOp_apply, hlap_i, hlapS_x, hlapR_ij,
      planarPartial_congr_nhds i hdiv_ev, planarPartial_const_mul,
      congr_fun hui x, hR_ij i]
    linear_combination
      -((mu : ℂ)⁻¹ * gammaS x * (if i = j then 1 else 0)) * hdispS -
      planarPartial i (planarPartial j gammaS) x * hks_ratio +
      planarPartial i (planarPartial j gammaP) x * hkp_ratio +
      (planarPartial i (planarPartial j gammaS) x - planarPartial i (planarPartial j gammaP) x) *
        mul_inv_cancel₀ hro_ne
  exact euclideanFinTwo_ext (hcoord 0) (hcoord 1)

/-- Skew-rotation conjugation `A E(x) A = E(x) - μ⁻¹ γ_s(x) I_2 - (λ + 2 μ)⁻¹ γ_p(x) I_2` for
`kupradzeTensorOfPotentials` generated by `C^2` pointwise Helmholtz potentials. -/
theorem gunterMatrix_mul_kupradzeTensorOfPotentials_mul_gunterMatrix {lam mu rho omega : ℝ}
    (hrho : 0 < rho) (homega : omega ≠ 0) (hell : IsPlanarStronglyElliptic lam mu)
    {gammaS gammaP : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hgs : ContDiffAt ℝ 2 gammaS x) (hgp : ContDiffAt ℝ 2 gammaP x)
    (hhelmS : planarScalarLaplacian gammaS x +
      (sWaveNumber mu rho omega : ℂ) ^ 2 * gammaS x = 0)
    (hhelmP : planarScalarLaplacian gammaP x +
      (pWaveNumber lam mu rho omega : ℂ) ^ 2 * gammaP x = 0) :
    gunterMatrix * kupradzeTensorOfPotentials mu rho omega gammaS gammaP x * gunterMatrix =
      kupradzeTensorOfPotentials mu rho omega gammaS gammaP x -
        (((mu : ℂ)⁻¹) * gammaS x + (((lam + 2 * mu : ℝ) : ℂ)⁻¹) * gammaP x) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨_, _, _, hks_ratio, hkp_ratio, _, _⟩ := elastic_dispersion_ratios hrho homega hell
  rw [gunterMatrix_mul_symm_mul_gunterMatrix
    (isSymm_kupradzeTensorOfPotentials mu rho omega hgs hgp)]
  congr 2
  rw [kupradzeTensorOfPotentials_eq_smul_one_add_planarHessian, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    trace_planarHessian, planarScalarLaplacian_sub_helmholtz hgs hgp hhelmS hhelmP]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  linear_combination -gammaS x * hks_ratio + gammaP x * hkp_ratio

private lemma kupradze_helmholtz_local_hyp {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun z ↦ helmholtzFundSol (sWaveNumber mu rho omega) z y) x ∧
    ContDiffAt ℝ ∞ (fun z ↦ helmholtzFundSol (pWaveNumber lam mu rho omega) z y) x ∧
    (∀ᶠ z in 𝓝 x,
      planarScalarLaplacian (fun w ↦ helmholtzFundSol (sWaveNumber mu rho omega) w y) z +
        (sWaveNumber mu rho omega : ℂ) ^ 2 *
          helmholtzFundSol (sWaveNumber mu rho omega) z y = 0) ∧
    (∀ᶠ z in 𝓝 x,
      planarScalarLaplacian (fun w ↦ helmholtzFundSol (pWaveNumber lam mu rho omega) w y) z +
        (pWaveNumber lam mu rho omega : ℂ) ^ 2 *
          helmholtzFundSol (pWaveNumber lam mu rho omega) z y = 0) :=
  ⟨contDiffAt_helmholtzFundSol_left (sWaveNumber_pos hrho homega hell.1) hxy,
    contDiffAt_helmholtzFundSol_left (pWaveNumber_pos hrho homega hell.2) hxy,
    (eventually_ne_nhds hxy).mono fun _ hz ↦
      planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero (sWaveNumber_pos hrho homega hell.1) hz,
    (eventually_ne_nhds hxy).mono fun _ hz ↦
      planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero (pWaveNumber_pos hrho homega hell.2) hz⟩

/-- Column-wise divergence of the genuine 2D Kupradze fundamental tensor `E(·, y)` at any `x ≠ y`:
`(∇_x · E(x, y))_j = (λ + 2 μ)⁻¹ ∂_{x_j} γ_{k_p}(x, y)`. -/
theorem matColDiv_kupradzeTensor {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    matColDiv (fun z ↦ kupradzeTensor lam mu rho omega z y) x =
      (((lam + 2 * mu : ℝ) : ℂ)⁻¹) •
        planarGrad (fun z ↦ helmholtzFundSol (pWaveNumber lam mu rho omega) z y) x := by
  obtain ⟨hgs, hgp, hS, hP⟩ := kupradze_helmholtz_local_hyp hrho homega hell hxy
  simp_rw [kupradzeTensor_eq_kupradzeTensorOfPotentials]
  exact matColDiv_kupradzeTensorOfPotentials hrho homega.ne' hell
    (hgs.of_le (by simp)) (hgp.of_le (by simp)) hS hP

/-- Conormal traction Günter decomposition for the genuine 2D Kupradze fundamental tensor in `x`
at any `x ≠ y`:
`T_x E(x, y) = -ν_x (∇_x R(x, y))ᵀ + (∂_{ν_x} γ_{k_s}(x, y)) I_2 +`
`M_x(2 μ E(·, y) - γ_{k_s}(·, y) I_2)`. -/
theorem matConormalTraction_kupradzeTensor {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu) (nu : EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    matConormalTraction lam mu nu (fun z ↦ kupradzeTensor lam mu rho omega z y) x =
      -Matrix.of (fun i j ↦
          (nu i : ℂ) * planarPartial j (fun z ↦ kupradzeDiffPotential lam mu rho omega z y) x) +
        normalDerivScalar nu (fun z ↦ helmholtzFundSol (sWaveNumber mu rho omega) z y) x •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        matGunterOp nu (fun z ↦
          ((2 * mu : ℝ) : ℂ) • kupradzeTensor lam mu rho omega z y -
            helmholtzFundSol (sWaveNumber mu rho omega) z y •
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) x := by
  obtain ⟨hgs, hgp, hS, hP⟩ := kupradze_helmholtz_local_hyp hrho homega hell hxy
  simp_rw [kupradzeTensor_eq_kupradzeTensorOfPotentials, kupradzeDiffPotential_def]
  exact matConormalTraction_kupradzeTensorOfPotentials hrho homega.ne' hell nu
    (hgs.of_le (by simp)) (hgp.of_le (by simp)) hS hP

/-- Conormal traction Günter decomposition for the genuine 2D Kupradze fundamental tensor in the
second variable `y` at any `x ≠ y`:
`T_y E(x, y) = -ν_y (∇_y R(x, y))ᵀ + (∂_{ν_y} γ_{k_s}(x, y)) I_2 +`
`M_y(2 μ E(x, ·) - γ_{k_s}(x, ·) I_2)`. -/
theorem matConormalTraction_kupradzeTensor_right {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu) (nu : EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    matConormalTraction lam mu nu (fun z ↦ kupradzeTensor lam mu rho omega x z) y =
      -Matrix.of (fun i j ↦
          (nu i : ℂ) * planarPartial j (fun z ↦ kupradzeDiffPotential lam mu rho omega x z) y) +
        normalDerivScalar nu (fun z ↦ helmholtzFundSol (sWaveNumber mu rho omega) x z) y •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        matGunterOp nu (fun z ↦
          ((2 * mu : ℝ) : ℂ) • kupradzeTensor lam mu rho omega x z -
            helmholtzFundSol (sWaveNumber mu rho omega) x z •
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) y := by
  simp_rw [kupradzeTensor_symm lam mu rho omega x, kupradzeDiffPotential_symm lam mu rho omega x,
    helmholtzFundSol_symm (sWaveNumber mu rho omega) x]
  exact matConormalTraction_kupradzeTensor hrho homega hell nu hxy.symm

/-- Off-diagonal Kupradze–Navier PDE for every column of `kupradzeTensor lam mu rho omega · y`
at any `x ≠ y`: `K_{λ,μ,ρ,ω}(E(·, y)_{· j})(x) = 0`. -/
theorem kupradzeNavierOp_col_kupradzeTensor {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (j : Fin 2) :
    kupradzeNavierOp lam mu rho omega
      (fun z ↦ planarVecMk (kupradzeTensor lam mu rho omega z y 0 j)
        (kupradzeTensor lam mu rho omega z y 1 j)) x = 0 := by
  obtain ⟨hgs, hgp, hS, hP⟩ := kupradze_helmholtz_local_hyp hrho homega hell hxy
  simp_rw [kupradzeTensor_eq_kupradzeTensorOfPotentials]
  exact kupradzeNavierOp_col_kupradzeTensorOfPotentials hrho homega.ne' hell
    (hgs.of_le (by simp)) (hgp.of_le (by simp)) hS hP j

/-- Skew-rotation conjugation for the genuine 2D Kupradze fundamental tensor at any `x ≠ y`:
`A E(x, y) A = E(x, y) - (μ⁻¹ γ_{k_s}(x, y) + (λ + 2 μ)⁻¹ γ_{k_p}(x, y)) I_2`. -/
theorem gunterMatrix_mul_kupradzeTensor_mul_gunterMatrix {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    gunterMatrix * kupradzeTensor lam mu rho omega x y * gunterMatrix =
      kupradzeTensor lam mu rho omega x y -
        (((mu : ℂ)⁻¹) * helmholtzFundSol (sWaveNumber mu rho omega) x y +
          (((lam + 2 * mu : ℝ) : ℂ)⁻¹) *
            helmholtzFundSol (pWaveNumber lam mu rho omega) x y) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨hgs, hgp, hS, hP⟩ := kupradze_helmholtz_local_hyp hrho homega hell hxy
  rw [kupradzeTensor_eq_kupradzeTensorOfPotentials]
  exact gunterMatrix_mul_kupradzeTensorOfPotentials_mul_gunterMatrix hrho homega.ne' hell
    (hgs.of_le (by simp)) (hgp.of_le (by simp)) hS.self_of_nhds hP.self_of_nhds

end TractionSplittingAndNavierPDE

/-! ### Hessian and Günter Commutator Identities for Smooth Difference Kernels -/

section DifferenceKernelCommutators

private lemma ofReal_inner_orthogVec (nu_x nu_y : EuclideanSpace ℝ (Fin 2)) :
    (⟪nu_x, orthogVec nu_y⟫_ℝ : ℂ) =
      (nu_x 1 : ℂ) * (nu_y 0 : ℂ) - (nu_x 0 : ℂ) * (nu_y 1 : ℂ) := by
  have hr : ⟪nu_x, orthogVec nu_y⟫_ℝ = nu_x 1 * nu_y 0 - nu_x 0 * nu_y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [orthogVec_zero_apply, orthogVec_one_apply]; ring
  exact_mod_cast hr

/-- Difference-kernel gradient–Hessian Günter commutator in mixed variables: for any scalar
function `f` that is `C^2` at `x - y`,
`∂_{ν_x}(∇_y (f(· - ·))) - M_x(∇_y (f(· - ·))) = -(Δ f)(x - y) ν_x`. -/
theorem normalDerivVec_planarGrad_right_sub_gunterOp (nu_x : EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x - y)) :
    normalDerivVec nu_x (fun z ↦ planarGrad (fun w ↦ f (z - w)) y) x -
      gunterOp nu_x (fun z ↦ planarGrad (fun w ↦ f (z - w)) y) x =
      -planarScalarLaplacian f (x - y) • realToComplexVec nu_x := by
  have hf_shift : ContDiffAt ℝ 2 (fun u ↦ f (u - y)) x :=
    hf.comp x (contDiffAt_id.sub contDiffAt_const)
  rw [show (fun z ↦ planarGrad (fun w ↦ f (z - w)) y) = fun z ↦ -planarGrad (fun u ↦ f (u - y)) z
      from funext fun z ↦ by rw [planarGrad_comp_sub_left, planarGrad_comp_sub_right],
    normalDerivVec_neg, gunterOp_neg,
    show -normalDerivVec nu_x (planarGrad (fun u ↦ f (u - y))) x -
        -gunterOp nu_x (planarGrad (fun u ↦ f (u - y))) x =
      -(normalDerivVec nu_x (planarGrad (fun u ↦ f (u - y))) x -
        gunterOp nu_x (planarGrad (fun u ↦ f (u - y))) x) by abel,
    normalDerivVec_planarGrad_sub_gunterOp nu_x hf_shift,
    planarScalarLaplacian_comp_sub_right, neg_smul]

/-- Mixed-variable Günter commutator for `kupradzeDiffPotential` at any `x ≠ y`:
`∂_{ν_x}(∇_y R) - M_x(∇_y R) = (k_s^2 γ_{k_s} - k_p^2 γ_{k_p}) ν_x`. -/
theorem normalDerivVec_planarGrad_right_sub_gunterOp_kupradzeDiffPotential
    {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (nu_x : EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    normalDerivVec nu_x
        (fun z ↦ planarGrad (fun w ↦ kupradzeDiffPotential lam mu rho omega z w) y) x -
      gunterOp nu_x
        (fun z ↦ planarGrad (fun w ↦ kupradzeDiffPotential lam mu rho omega z w) y) x =
      ((sWaveNumber mu rho omega : ℂ) ^ 2 * helmholtzFundSol (sWaveNumber mu rho omega) x y -
        (pWaveNumber lam mu rho omega : ℂ) ^ 2 *
          helmholtzFundSol (pWaveNumber lam mu rho omega) x y) • realToComplexVec nu_x := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ kupradzeDiffPotential lam mu rho omega u 0
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hf : ContDiffAt ℝ 2 f (x - y) :=
    (contDiffAt_kupradzeDiffPotential_left hrho homega hell hxy0).of_le (by simp)
  have hcongr : (fun z ↦ planarGrad (fun w ↦ kupradzeDiffPotential lam mu rho omega z w) y) =
      fun z ↦ planarGrad (fun w ↦ f (z - w)) y :=
    funext fun z ↦ congr_arg (fun g ↦ planarGrad g y)
      (funext fun w ↦ kupradzeDiffPotential_eq_origin lam mu rho omega z w)
  have hlap : planarScalarLaplacian f (x - y) =
      -(sWaveNumber mu rho omega : ℂ) ^ 2 * helmholtzFundSol (sWaveNumber mu rho omega) x y +
        (pWaveNumber lam mu rho omega : ℂ) ^ 2 *
          helmholtzFundSol (pWaveNumber lam mu rho omega) x y := by
    have hgs : ContDiffAt ℝ 2 (fun u ↦ helmholtzFundSol (sWaveNumber mu rho omega) u 0) (x - y) :=
      (contDiffAt_helmholtzFundSol_left (sWaveNumber_pos hrho homega hell.1) hxy0).of_le (by simp)
    have hgp : ContDiffAt ℝ 2 (fun u ↦ helmholtzFundSol (pWaveNumber lam mu rho omega) u 0)
        (x - y) :=
      (contDiffAt_helmholtzFundSol_left (pWaveNumber_pos hrho homega hell.2) hxy0).of_le (by simp)
    change planarScalarLaplacian (fun u ↦ helmholtzFundSol (sWaveNumber mu rho omega) u 0 -
        helmholtzFundSol (pWaveNumber lam mu rho omega) u 0) (x - y) = _
    rw [planarScalarLaplacian_sub_helmholtz hgs hgp
      (planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero
        (sWaveNumber_pos hrho homega hell.1) hxy0)
      (planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero
        (pWaveNumber_pos hrho homega hell.2) hxy0),
      ← helmholtzFundSol_eq_origin, ← helmholtzFundSol_eq_origin]
  rw [hcongr, normalDerivVec_planarGrad_right_sub_gunterOp nu_x hf, hlap]; congr 1; ring

/-- Mixed-variable Günter–gradient outer-product commutator for any `C^2` difference kernel
`R(x, y) = f(x - y)`:
`M_x(∇_y R) ν_yᵀ - M_y(∇_x R) ν_xᵀ = ⟪ν_x, ν_y^⊥⟫ (A * Hess f(x - y))`. -/
theorem gunterOp_planarGrad_outer_sub_comm (nu_x nu_y : EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x - y)) :
    Matrix.of (fun i j ↦
        gunterOp nu_x (fun z ↦ planarGrad (fun w ↦ f (z - w)) y) x i * (nu_y j : ℂ)) -
      Matrix.of (fun i j ↦
        gunterOp nu_y (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) y i * (nu_x j : ℂ)) =
      (⟪nu_x, orthogVec nu_y⟫_ℝ : ℂ) • (gunterMatrix * planarHessian f (x - y)) := by
  have hcomm := hf.planarPartial_comm
  have hu (k : Fin 2) :
      (fun z ↦ planarGrad (fun w ↦ f (z - w)) y k) = fun z ↦ -planarPartial k f (z - y) :=
    funext fun z ↦ by rw [planarGrad_apply, planarPartial_comp_sub_left]
  have hv (k : Fin 2) :
      (fun w ↦ planarGrad (fun z ↦ f (z - w)) x k) = fun w ↦ planarPartial k f (x - w) :=
    funext fun w ↦ by rw [planarGrad_apply, planarPartial_comp_sub_right]
  have hux0 : gunterOp nu_x (fun z ↦ planarGrad (fun w ↦ f (z - w)) y) x 0 =
      -(nu_x 1 : ℂ) * planarPartial 0 (planarPartial 1 f) (x - y) +
        (nu_x 0 : ℂ) * planarPartial 1 (planarPartial 1 f) (x - y) := by
    rw [gunterOp_zero_apply, hu 1, planarPartial_neg, planarPartial_neg,
      planarPartial_comp_sub_right, planarPartial_comp_sub_right]; ring
  have hux1 : gunterOp nu_x (fun z ↦ planarGrad (fun w ↦ f (z - w)) y) x 1 =
      -(nu_x 0 : ℂ) * planarPartial 1 (planarPartial 0 f) (x - y) +
        (nu_x 1 : ℂ) * planarPartial 0 (planarPartial 0 f) (x - y) := by
    rw [gunterOp_one_apply, hu 0, planarPartial_neg, planarPartial_neg,
      planarPartial_comp_sub_right, planarPartial_comp_sub_right]; ring
  have hvy0 : gunterOp nu_y (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) y 0 =
      -(nu_y 1 : ℂ) * planarPartial 0 (planarPartial 1 f) (x - y) +
        (nu_y 0 : ℂ) * planarPartial 1 (planarPartial 1 f) (x - y) := by
    rw [gunterOp_zero_apply, hv 1, planarPartial_comp_sub_left, planarPartial_comp_sub_left]; ring
  have hvy1 : gunterOp nu_y (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) y 1 =
      -(nu_y 0 : ℂ) * planarPartial 1 (planarPartial 0 f) (x - y) +
        (nu_y 1 : ℂ) * planarPartial 0 (planarPartial 0 f) (x - y) := by
    rw [gunterOp_one_apply, hv 0, planarPartial_comp_sub_left, planarPartial_comp_sub_left]; ring
  ext i j
  fin_cases i
  · fin_cases j <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one];
       simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
         smul_eq_mul, Fin.sum_univ_two, gunterMatrix_apply, planarHessian_apply,
         ofReal_inner_orthogVec, hux0, hvy0, ite_true, ite_false, zero_ne_one];
       rw [hcomm]; ring)
  · fin_cases j <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one];
       simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
         smul_eq_mul, Fin.sum_univ_two, gunterMatrix_apply, planarHessian_apply,
         ofReal_inner_orthogVec, hux1, hvy1, ite_true, ite_false, one_ne_zero])
    · ring
    · rw [hcomm]; ring

/-- Mixed-variable Günter–gradient outer-product commutator instantiated for the Kupradze
difference potential `R = γ_{k_s} - γ_{k_p}` at any `x ≠ y`:
`M_x(∇_y R) ν_yᵀ - M_y(∇_x R) ν_xᵀ = (μ k_s^2 ⟪ν_x, ν_y^⊥⟫) A (E(x, y) - μ⁻¹ γ_{k_s}(x, y) I_2)`. -/
theorem gunterOp_planarGrad_outer_sub_comm_kupradzeDiffPotential {lam mu rho omega : ℝ}
    (hrho : 0 < rho) (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    (nu_x nu_y : EuclideanSpace ℝ (Fin 2)) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Matrix.of (fun i j ↦
        gunterOp nu_x
            (fun z ↦ planarGrad (fun w ↦ kupradzeDiffPotential lam mu rho omega z w) y) x i *
          (nu_y j : ℂ)) -
      Matrix.of (fun i j ↦
        gunterOp nu_y
            (fun w ↦ planarGrad (fun z ↦ kupradzeDiffPotential lam mu rho omega z w) x) y i *
          (nu_x j : ℂ)) =
      ((mu : ℂ) * (sWaveNumber mu rho omega : ℂ) ^ 2 * (⟪nu_x, orthogVec nu_y⟫_ℝ : ℂ)) •
        (gunterMatrix * (kupradzeTensor lam mu rho omega x y -
          (((mu : ℂ)⁻¹) * helmholtzFundSol (sWaveNumber mu rho omega) x y) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ kupradzeDiffPotential lam mu rho omega u 0
  have hf : ContDiffAt ℝ 2 f (x - y) :=
    (contDiffAt_kupradzeDiffPotential_left hrho homega hell (sub_ne_zero.mpr hxy)).of_le (by simp)
  have hcongr1 : (fun z ↦ planarGrad (fun w ↦ kupradzeDiffPotential lam mu rho omega z w) y) =
      fun z ↦ planarGrad (fun w ↦ f (z - w)) y :=
    funext fun z ↦ congr_arg (fun g ↦ planarGrad g y)
      (funext fun w ↦ kupradzeDiffPotential_eq_origin lam mu rho omega z w)
  have hcongr2 : (fun w ↦ planarGrad (fun z ↦ kupradzeDiffPotential lam mu rho omega z w) x) =
      fun w ↦ planarGrad (fun z ↦ f (z - w)) x :=
    funext fun w ↦ congr_arg (fun g ↦ planarGrad g x)
      (funext fun z ↦ kupradzeDiffPotential_eq_origin lam mu rho omega z w)
  obtain ⟨hro_ne, _, hdispS, _, _, _, _⟩ := elastic_dispersion_ratios hrho homega.ne' hell
  have hhess : kupradzeTensor lam mu rho omega x y -
      (((mu : ℂ)⁻¹) * helmholtzFundSol (sWaveNumber mu rho omega) x y) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (((rho * omega ^ 2 : ℝ) : ℂ)⁻¹) • planarHessian f (x - y) := by
    rw [kupradzeTensor_eq_kupradzeTensorOfPotentials,
      kupradzeTensorOfPotentials_eq_smul_one_add_planarHessian, add_sub_cancel_left]
    congr 1
    rw [show (fun z ↦ helmholtzFundSol (sWaveNumber mu rho omega) z y -
          helmholtzFundSol (pWaveNumber lam mu rho omega) z y) = fun z ↦ f (z - y) from
      funext fun z ↦ kupradzeDiffPotential_eq_origin lam mu rho omega z y,
      planarHessian_comp_sub_right]
  rw [hcongr1, hcongr2, gunterOp_planarGrad_outer_sub_comm nu_x nu_y hf, hhess, Matrix.mul_smul,
    smul_smul, hdispS, mul_right_comm, mul_inv_cancel₀ hro_ne, one_mul]

/-- Mixed-variable Günter commutator of normal derivatives for any `C^2` difference kernel
`R(x, y) = f(x - y)`:
`M_x((∂_{ν_y} R) I_2) - M_y((∂_{ν_x} R) I_2) = (Δ f(x - y) ⟪ν_x, ν_y^⊥⟫) A`. -/
theorem matGunterOp_normalDerivScalar_sub_comm (nu_x nu_y : EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x - y)) :
    matGunterOp nu_x
        (fun z ↦ normalDerivScalar nu_y (fun w ↦ f (z - w)) y •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) x -
      matGunterOp nu_y
        (fun w ↦ normalDerivScalar nu_x (fun z ↦ f (z - w)) x •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) y =
      (planarScalarLaplacian f (x - y) * (⟪nu_x, orthogVec nu_y⟫_ℝ : ℂ)) • gunterMatrix := by
  rw [matGunterOp_smul_one, matGunterOp_smul_one, ← sub_smul]
  congr 1
  have hg1 : (fun z ↦ normalDerivScalar nu_y (fun w ↦ f (z - w)) y) =
      fun z ↦ -((nu_y 0 : ℂ) * planarPartial 0 f (z - y) +
        (nu_y 1 : ℂ) * planarPartial 1 f (z - y)) :=
    funext fun z ↦ by
      rw [normalDerivScalar_comp_sub_left, normalDerivScalar_eq_sum, Fin.sum_univ_two]
  have hg2 : (fun w ↦ normalDerivScalar nu_x (fun z ↦ f (z - w)) x) =
      fun w ↦ (nu_x 0 : ℂ) * planarPartial 0 f (x - w) +
        (nu_x 1 : ℂ) * planarPartial 1 f (x - w) :=
    funext fun w ↦ by
      rw [normalDerivScalar_comp_sub_right, normalDerivScalar_eq_sum, Fin.sum_univ_two]
  have hdr (k : Fin 2) : DifferentiableAt ℝ (fun z ↦ planarPartial k f (z - y)) x :=
    (hf.differentiableAt_planarPartial k).comp x
      (differentiableAt_id.sub (differentiableAt_const y))
  have hdl (k : Fin 2) : DifferentiableAt ℝ (fun w ↦ planarPartial k f (x - w)) y :=
    (hf.differentiableAt_planarPartial k).comp y
      ((differentiableAt_const x).sub differentiableAt_id)
  rw [hg1, hg2, tangentialDerivScalar_neg,
    tangentialDerivScalar_add nu_x ((hdr 0).const_mul _) ((hdr 1).const_mul _),
    tangentialDerivScalar_add nu_y ((hdl 0).const_mul _) ((hdl 1).const_mul _),
    tangentialDerivScalar_const_mul, tangentialDerivScalar_const_mul,
    tangentialDerivScalar_const_mul, tangentialDerivScalar_const_mul,
    tangentialDerivScalar_comp_sub_right, tangentialDerivScalar_comp_sub_right,
    tangentialDerivScalar_comp_sub_left, tangentialDerivScalar_comp_sub_left,
    tangentialDerivScalar_eq, tangentialDerivScalar_eq, tangentialDerivScalar_eq,
    tangentialDerivScalar_eq, planarScalarLaplacian_def, ofReal_inner_orthogVec]
  ring

/-- Mixed-variable Günter commutator of normal derivatives for the 2D Helmholtz fundamental
solution at any `x ≠ y` (`0 < k`):
`M_x((∂_{ν_y} γ_k) I_2) - M_y((∂_{ν_x} γ_k) I_2) = (-k^2 γ_k(x, y) ⟪ν_x, ν_y^⊥⟫) A`. -/
theorem matGunterOp_normalDerivScalar_sub_comm_helmholtzFundSol {k : ℝ} (hk : 0 < k)
    (nu_x nu_y : EuclideanSpace ℝ (Fin 2)) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    matGunterOp nu_x
        (fun z ↦ normalDerivScalar nu_y (fun w ↦ helmholtzFundSol k z w) y •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) x -
      matGunterOp nu_y
        (fun w ↦ normalDerivScalar nu_x (fun z ↦ helmholtzFundSol k z w) x •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) y =
      (-(k : ℂ) ^ 2 * helmholtzFundSol k x y * (⟪nu_x, orthogVec nu_y⟫_ℝ : ℂ)) • gunterMatrix := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ helmholtzFundSol k u 0
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hf : ContDiffAt ℝ 2 f (x - y) := (contDiffAt_helmholtzFundSol_left hk hxy0).of_le (by simp)
  have hcongr1 : (fun z ↦ normalDerivScalar nu_y (fun w ↦ helmholtzFundSol k z w) y •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun z ↦ normalDerivScalar nu_y (fun w ↦ f (z - w)) y • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun z ↦ congr_arg (fun g ↦ normalDerivScalar nu_y g y • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (funext fun w ↦ helmholtzFundSol_eq_origin k z w)
  have hcongr2 : (fun w ↦ normalDerivScalar nu_x (fun z ↦ helmholtzFundSol k z w) x •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun w ↦ normalDerivScalar nu_x (fun z ↦ f (z - w)) x • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun w ↦ congr_arg (fun g ↦ normalDerivScalar nu_x g x • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (funext fun z ↦ helmholtzFundSol_eq_origin k z w)
  have hlap : planarScalarLaplacian f (x - y) = -(k : ℂ) ^ 2 * helmholtzFundSol k x y := by
    rw [helmholtzFundSol_eq_origin]
    linear_combination planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hxy0
  rw [hcongr1, hcongr2, matGunterOp_normalDerivScalar_sub_comm nu_x nu_y hf, hlap]

/-- Row-vector normal-plus-tangential Günter identity for any `C^2` difference kernel
`R(x, y) = f(x - y)`:
`∂_{ν_y}(∇_x R) + (∂_{s_y}(∇_x R)) A = -(Δ f)(x - y) ν_y`. -/
theorem normalDerivVec_planarGrad_left_add_tangentialDerivVec_vecMul
    (nu_y : EuclideanSpace ℝ (Fin 2)) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x y : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x - y)) :
    normalDerivVec nu_y (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) y +
      WithLp.toLp 2 (tangentialDerivVec nu_y (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) y ᵥ*
        gunterMatrix) =
      -planarScalarLaplacian f (x - y) • realToComplexVec nu_y := by
  have hvecMul : WithLp.toLp 2
      (tangentialDerivVec nu_y (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) y ᵥ* gunterMatrix) =
      -gunterOp nu_y (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) y := by
    rw [gunterOp_eq_gunterMatrix_mulVec_tangentialDerivVec]
    apply euclideanFinTwo_ext <;>
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf_refl : ContDiffAt ℝ 2 (fun u ↦ f (x - u)) y :=
    hf.comp y (contDiffAt_const.sub contDiffAt_id)
  rw [hvecMul, ← sub_eq_add_neg,
    show (fun w ↦ planarGrad (fun z ↦ f (z - w)) x) = fun w ↦ -planarGrad (fun u ↦ f (x - u)) w
      from funext fun w ↦ by rw [planarGrad_comp_sub_right, planarGrad_comp_sub_left, neg_neg],
    normalDerivVec_neg, gunterOp_neg,
    show -normalDerivVec nu_y (planarGrad (fun u ↦ f (x - u))) y -
        -gunterOp nu_y (planarGrad (fun u ↦ f (x - u))) y =
      -(normalDerivVec nu_y (planarGrad (fun u ↦ f (x - u))) y -
        gunterOp nu_y (planarGrad (fun u ↦ f (x - u))) y) by abel,
    normalDerivVec_planarGrad_sub_gunterOp nu_y hf_refl,
    planarScalarLaplacian_comp_sub_left, neg_smul]

/-- Row-vector normal-plus-tangential Günter identity for the 2D Helmholtz fundamental solution
at any `x ≠ y` (`0 < k`):
`∂_{ν_y}(∇_x γ_k) + (∂_{s_y}(∇_x γ_k)) A = k^2 γ_k(x, y) ν_y`. -/
theorem normalDerivVec_planarGrad_left_add_tangentialDerivVec_vecMul_helmholtzFundSol
    {k : ℝ} (hk : 0 < k) (nu_y : EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    normalDerivVec nu_y (fun w ↦ planarGrad (fun z ↦ helmholtzFundSol k z w) x) y +
      WithLp.toLp 2 (tangentialDerivVec nu_y (fun w ↦ planarGrad (fun z ↦ helmholtzFundSol k z w) x)
        y ᵥ* gunterMatrix) =
      ((k : ℂ) ^ 2 * helmholtzFundSol k x y) • realToComplexVec nu_y := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ helmholtzFundSol k u 0
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hf : ContDiffAt ℝ 2 f (x - y) := (contDiffAt_helmholtzFundSol_left hk hxy0).of_le (by simp)
  have hcongr : (fun w ↦ planarGrad (fun z ↦ helmholtzFundSol k z w) x) =
      fun w ↦ planarGrad (fun z ↦ f (z - w)) x :=
    funext fun w ↦ congr_arg (fun g ↦ planarGrad g x)
      (funext fun z ↦ helmholtzFundSol_eq_origin k z w)
  have hlap : -planarScalarLaplacian f (x - y) = (k : ℂ) ^ 2 * helmholtzFundSol k x y := by
    rw [helmholtzFundSol_eq_origin]
    linear_combination -(planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hxy0)
  rw [hcongr, normalDerivVec_planarGrad_left_add_tangentialDerivVec_vecMul nu_y hf, hlap]

end DifferenceKernelCommutators

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness at `λ = μ = ρ = ω = 1`, `x = e_0`, `y = 0`, `ν = e_0`,
verifying `x ≠ y`, strict nonvanishing of `γ_{k_s}(x, y)`, the off-diagonal Helmholtz and
Kupradze–Navier PDEs for both columns of `E(·, y)`, and the Günter conormal traction splitting. -/
theorem exists_kupradzeTensor_witness :
    ∃ (lam mu rho omega : ℝ) (x y nu : EuclideanSpace ℝ (Fin 2)),
      0 < rho ∧ 0 < omega ∧ IsPlanarStronglyElliptic lam mu ∧ x ≠ y ∧
      helmholtzFundSol (sWaveNumber mu rho omega) x y ≠ 0 ∧
      planarScalarLaplacian (fun z ↦ helmholtzFundSol (sWaveNumber mu rho omega) z y) x +
        (sWaveNumber mu rho omega : ℂ) ^ 2 *
          helmholtzFundSol (sWaveNumber mu rho omega) x y = 0 ∧
      (∀ j : Fin 2, kupradzeNavierOp lam mu rho omega
        (fun z ↦ planarVecMk (kupradzeTensor lam mu rho omega z y 0 j)
          (kupradzeTensor lam mu rho omega z y 1 j)) x = 0) ∧
      matConormalTraction lam mu nu (fun z ↦ kupradzeTensor lam mu rho omega z y) x =
        -Matrix.of (fun i j ↦
            (nu i : ℂ) * planarPartial j (fun z ↦ kupradzeDiffPotential lam mu rho omega z y) x) +
          normalDerivScalar nu (fun z ↦ helmholtzFundSol (sWaveNumber mu rho omega) z y) x •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          matGunterOp nu (fun z ↦
            ((2 * mu : ℝ) : ℂ) • kupradzeTensor lam mu rho omega z y -
              helmholtzFundSol (sWaveNumber mu rho omega) z y •
                (1 : Matrix (Fin 2) (Fin 2) ℂ)) x := by
  have hell : IsPlanarStronglyElliptic (1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxy : planarBasis 0 ≠ (0 : EuclideanSpace ℝ (Fin 2)) := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  exact ⟨1, 1, 1, 1, planarBasis 0, 0, planarBasis 0, by norm_num, by norm_num, hell, hxy,
    helmholtzFundSol_ne_zero (sWaveNumber_pos (by norm_num) (by norm_num) hell.1) hxy,
    planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero
      (sWaveNumber_pos (by norm_num) (by norm_num) hell.1) hxy,
    fun j ↦ kupradzeNavierOp_col_kupradzeTensor (by norm_num) (by norm_num) hell hxy j,
    matConormalTraction_kupradzeTensor (by norm_num) (by norm_num) hell (planarBasis 0) hxy⟩

end NonVacuityWitness

end Elasticity
