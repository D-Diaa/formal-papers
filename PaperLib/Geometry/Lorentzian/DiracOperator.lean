module

public import PaperLib.Geometry.Lorentzian.CliffordSpinor
public import PaperLib.Geometry.PseudoRiemannian.WaveMultiplier

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Spinor Connections, Dirac Operator, Kosmann Lie Derivative, and Current Conservation

Intrinsic pseudo-Riemannian spinor calculus on smooth manifolds equipped with a nondegenerate
metric `g : TauCeti.Manifold.ContMDiffNondegenerateMetric`, a Lorentzian Clifford representation
`rep : PaperLib.Lorentzian.LorentzianCliffordRep g N`, and a Hermitian Dirac pairing
`P : PaperLib.Lorentzian.DiracPairing rep`:

* `PaperLib.Lorentzian.SpinConnection`: metric- and pairing-compatible spinor covariant derivative
  `covS` satisfying complex fiber linearity, the real Leibniz rule, Clifford multiplication
  compatibility `∇^S_u (γ(v) ψ) = γ(∇_u v) ψ + γ(v) ∇^S_u ψ`, and pairing compatibility
  `u ⟨ψ, φ⟩_D = ⟨∇^S_u ψ, φ⟩_D + ⟨ψ, ∇^S_u φ⟩_D`.
* `PaperLib.Lorentzian.diracOperator`: the Dirac operator `𝒟 ψ(x) = ∑ i, γ_x(d_i) ∇^S_{b_i} ψ(x)`,
  with dual-basis independence (`diracOperator_eq_sum_dualBasis`), pseudo-orthonormal expansion
  (`diracOperator_eq_sum_pseudoOrthonormal`), and linearity (`diracOperator_add`,
  `diracOperator_smul`).
* `PaperLib.Lorentzian.kosmannLieDeriv`: the Kosmann spinorial Lie derivative `ℒ_X ψ` along a vector
  field `X`, its dual-basis independence (`kosmannLieDeriv_eq_sum_dualBasis`), divergence-defect
  identity (`kosmannLieDeriv_eq_sub_divVec`), simplification for divergence-free and Killing fields
  (`kosmannLieDeriv_eq_of_divVec_eq_zero`, `kosmannLieDeriv_eq_of_isKillingField`), and reduction to
  `∇^S_X ψ` for parallel fields (`kosmannLieDeriv_eq_covS_of_leviCivitaConnection_eq_zero`).
* `PaperLib.Lorentzian.divVec_diracCurrent`,
  `PaperLib.Lorentzian.divVec_diracCurrent_eq_zero_of_diracEquation`: divergence identity
  `div_g(J[ψ]) = 2 Re ⟨ψ, 𝒟 ψ⟩_D` and conservation law `div_g(J[ψ]) = 0` for smooth solutions of
  the massive or massless Dirac equation `i 𝒟 ψ - m ψ = 0`.
* `PaperLib.Lorentzian.minkowskiCliffordRep4`, `PaperLib.Lorentzian.minkowskiDiracPairing4`,
  `PaperLib.Lorentzian.minkowskiSpinConnection4`: concrete four-dimensional Minkowski spacetime
  witnesses in the standard Dirac representation.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Matrix TauCeti.Manifold VectorField
open scoped ContDiff Manifold

namespace PaperLib.Lorentzian

/-! ### 1. Spinor Covariant Derivatives -/

section SpinorCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Metric- and pairing-compatible **spinor covariant derivative** `∇^S` over `(M, g)`
equipped with a Lorentzian Clifford representation `rep` and Dirac pairing `P`. -/
structure SpinConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
    {rep : LorentzianCliffordRep g N} (P : DiracPairing rep) where
  /-- Spinor covariant derivative `(∇^S_u ψ)(x)` for `u ∈ T_x M`. -/
  covS : (M → Fin N → ℂ) → (x : M) → TangentSpace I x →L[ℝ] (Fin N → ℂ)
  /-- Additivity of the spinor covariant derivative on differentiable spinor fields. -/
  covS_add {ψ φ : M → Fin N → ℂ} {x : M}
      (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x)
      (hφ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) φ x) (u : TangentSpace I x) :
    covS (ψ + φ) x u = covS ψ x u + covS φ x u
  /-- Complex scalar linearity of the spinor covariant derivative. -/
  covS_smul (c : ℂ) {ψ : M → Fin N → ℂ} {x : M}
      (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x) (u : TangentSpace I x) :
    covS (fun y ↦ c • ψ y) x u = c • covS ψ x u
  /-- Real Leibniz rule `∇^S_u (f ψ) = f(x) ∇^S_u ψ + (df_x(u) : ℂ) • ψ(x)`. -/
  leibniz_real {f : M → ℝ} {ψ : M → Fin N → ℂ} {x : M}
      (hf : MDiffAt f x) (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x)
      (u : TangentSpace I x) :
    covS (fun y ↦ f y • ψ y) x u = f x • covS ψ x u + (mvfderiv I f x u : ℂ) • ψ x
  /-- Clifford compatibility `∇^S_u (γ(v) ψ) = γ(∇_u v) ψ + γ(v) ∇^S_u ψ`. -/
  covS_gamma_mul {v : Π x : M, TangentSpace I x} {ψ : M → Fin N → ℂ} {x : M}
      (hv : MDiffAt (T% v) x) (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x)
      (u : TangentSpace I x) :
    covS (fun y ↦ rep.gamma y (v y) *ᵥ ψ y) x u =
      rep.gamma x (g.leviCivitaConnection v x u) *ᵥ ψ x + rep.gamma x (v x) *ᵥ covS ψ x u
  /-- Pairing compatibility `u ⟨ψ, φ⟩_D = ⟨∇^S_u ψ, φ⟩_D + ⟨ψ, ∇^S_u φ⟩_D`. -/
  mvfderiv_pairing {ψ φ : M → Fin N → ℂ} {x : M}
      (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x)
      (hφ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) φ x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ P.pairing y (ψ y) (φ y)) x u =
      P.pairing x (covS ψ x u) (φ x) + P.pairing x (ψ x) (covS φ x u)

namespace SpinConnection

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
  {rep : LorentzianCliffordRep g N} {P : DiracPairing rep} (S : SpinConnection P)

/-- The spinor covariant derivative of the zero spinor field vanishes. -/
@[simp]
theorem covS_zero (x : M) (u : TangentSpace I x) : S.covS 0 x u = 0 := by
  have hconst : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) (fun _ : M ↦ (0 : Fin N → ℂ)) x :=
    mdifferentiableAt_const
  have h0 : (0 : M → Fin N → ℂ) = fun y ↦ (0 : ℂ) • (fun _ : M ↦ (0 : Fin N → ℂ)) y := by
    funext y; simp
  rw [h0, S.covS_smul (0 : ℂ) hconst u, zero_smul]

/-- Negation rule for the spinor covariant derivative. -/
theorem covS_neg {ψ : M → Fin N → ℂ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x) (u : TangentSpace I x) :
    S.covS (-ψ) x u = -S.covS ψ x u := by
  have hneg : -ψ = fun y ↦ (-1 : ℂ) • ψ y := by
    funext y; simp
  rw [hneg, S.covS_smul (-1 : ℂ) hψ u, neg_one_smul]

/-- Subtraction rule for the spinor covariant derivative. -/
theorem covS_sub {ψ φ : M → Fin N → ℂ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x)
    (hφ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) φ x) (u : TangentSpace I x) :
    S.covS (ψ - φ) x u = S.covS ψ x u - S.covS φ x u := by
  rw [sub_eq_add_neg, S.covS_add hψ hφ.neg u, S.covS_neg hφ u, ← sub_eq_add_neg]

end SpinConnection

/-! ### 2. Dirac Operator -/

section DiracOp

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
  (rep : LorentzianCliffordRep g N)
  (covS : (M → Fin N → ℂ) → (x : M) → TangentSpace I x →L[ℝ] (Fin N → ℂ))

/-- The **Dirac operator** `𝒟 ψ(x) = ∑ i, γ_x(d_i) ∇^S_{b_i} ψ(x)`, contracted against a basis
`b` of `T_x M` and its `g_x`-dual basis `d`. -/
def diracOperator (ψ : M → Fin N → ℂ) (x : M) : Fin N → ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  ∑ i, rep.gamma x (d i) *ᵥ covS ψ x (b i)

/-- Unfolding lemma for `diracOperator`. -/
theorem diracOperator_def (ψ : M → Fin N → ℂ) (x : M) :
    diracOperator rep covS ψ x =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, rep.gamma x (d i) *ᵥ covS ψ x (b i) := by rfl

private def diracContractBilin (ψ : M → Fin N → ℂ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (Fin N → ℂ) where
  toFun v :=
    { toFun := fun u ↦ rep.gamma x v *ᵥ covS ψ x u
      map_add' := fun u₁ u₂ ↦ by rw [map_add, Matrix.mulVec_add]
      map_smul' := fun r u ↦ by
        rw [map_smul, RingHom.id_apply]
        ext k
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
          Finset.mul_sum, mul_left_comm] }
  map_add' v₁ v₂ := by
    ext u k
    simp only [map_add, Matrix.add_mulVec, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Pi.add_apply]
  map_smul' r v := by
    ext u k
    simp only [map_smul, RingHom.id_apply, Matrix.smul_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Pi.smul_apply, Complex.real_smul]

/-- Basis-independence of `diracOperator`: expansion in any finite basis `b` and its `g`-dual
basis `d`. -/
theorem diracOperator_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : M → Fin N → ℂ) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    diracOperator rep covS ψ x =
      ∑ i, rep.gamma x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) *ᵥ
        covS ψ x (b i) := by
  have h0 : diracOperator rep covS ψ x =
      (g x).toBilinForm.metricContract (g.nondegenerate x)
        (diracContractBilin rep covS ψ x) :=
    (LinearMap.BilinForm.metricContract_eq_sum_dualBasis
      (g x).toBilinForm (g.nondegenerate x) (diracContractBilin rep covS ψ x)
      (Module.finBasis ℝ (TangentSpace I x))).symm
  rw [h0]
  exact LinearMap.BilinForm.metricContract_eq_sum_dualBasis
    (g x).toBilinForm (g.nondegenerate x) (diracContractBilin rep covS ψ x) b

/-- Pseudo-orthonormal basis expansion of `diracOperator`: when `g_x(b_i, b_j) = δ_{ij} ε_i` with
`ε_i² = 1`, `𝒟 ψ(x) = ∑ i, ε_i • γ_x(b_i) ∇^S_{b_i} ψ(x)`. -/
theorem diracOperator_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : M → Fin N → ℂ) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    diracOperator rep covS ψ x =
      ∑ i, (ε i : ℂ) • (rep.gamma x (b i) *ᵥ covS ψ x (b i)) := by
  have h0 : diracOperator rep covS ψ x =
      (g x).toBilinForm.metricContract (g.nondegenerate x)
        (diracContractBilin rep covS ψ x) :=
    (LinearMap.BilinForm.metricContract_eq_sum_dualBasis
      (g x).toBilinForm (g.nondegenerate x) (diracContractBilin rep covS ψ x)
      (Module.finBasis ℝ (TangentSpace I x))).symm
  rw [h0, LinearMap.BilinForm.metricContract_eq_sum_pseudoOrthonormal
    (g x).toBilinForm (g.nondegenerate x) (diracContractBilin rep covS ψ x) b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext k
  simp [diracContractBilin, Complex.real_smul]

/-- Additivity of `diracOperator` on differentiable spinor fields. -/
theorem diracOperator_add {P : DiracPairing rep} (S : SpinConnection P)
    {ψ φ : M → Fin N → ℂ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x)
    (hφ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) φ x) :
    diracOperator rep S.covS (ψ + φ) x =
      diracOperator rep S.covS ψ x + diracOperator rep S.covS φ x := by
  simp only [diracOperator_def, S.covS_add hψ hφ, Matrix.mulVec_add, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `diracOperator` on differentiable spinor fields. -/
theorem diracOperator_smul {P : DiracPairing rep} (S : SpinConnection P)
    (c : ℂ) {ψ : M → Fin N → ℂ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x) :
    diracOperator rep S.covS (fun y ↦ c • ψ y) x = c • diracOperator rep S.covS ψ x := by
  simp only [diracOperator_def, S.covS_smul c hψ, Matrix.mulVec_smul, Finset.smul_sum]

/-- The Dirac operator annihilates the zero spinor field. -/
@[simp]
theorem diracOperator_zero {P : DiracPairing rep} (S : SpinConnection P) (x : M) :
    diracOperator rep S.covS 0 x = 0 := by
  simp [diracOperator_def]

end DiracOp

/-! ### 3. Kosmann Spinorial Lie Derivative -/

section Kosmann

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
  (rep : LorentzianCliffordRep g N)
  (covS : (M → Fin N → ℂ) → (x : M) → TangentSpace I x →L[ℝ] (Fin N → ℂ))

/-- The **Kosmann spinorial Lie derivative** of a spinor field `ψ` along a vector field `X`:
`(ℒ_X ψ)(x) = ∇^S_{X(x)} ψ - (1 / 8) ∑_{i, j} g_x(∇_{d_i} X, d_j)
(γ_x(b_i) γ_x(b_j) - γ_x(b_j) γ_x(b_i)) ψ(x)`. -/
def kosmannLieDeriv (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M) : Fin N → ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  covS ψ x (X x) -
    (1 / 8 : ℂ) • ∑ i, ∑ j,
      (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
        ((rep.gamma x (b i) * rep.gamma x (b j) -
          rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x)

/-- Unfolding lemma for `kosmannLieDeriv`. -/
theorem kosmannLieDeriv_def (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M) :
    kosmannLieDeriv rep covS X ψ x =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      covS ψ x (X x) -
        (1 / 8 : ℂ) • ∑ i, ∑ j,
          (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
            ((rep.gamma x (b i) * rep.gamma x (b j) -
              rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x) := by rfl

omit [FiniteDimensional ℝ E] in
private theorem sum_dualBasis_smul_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    ∑ j, g x w ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) • b j = w := by
  let g₀ := (g x).toBilinForm
  let hnd := g.nondegenerate x
  let d := g₀.dualBasis hnd b
  rw [← sub_eq_zero]
  refine hnd.1 _ fun z ↦ ?_
  have hz : z = ∑ k, d.repr z k • d k := (d.sum_repr z).symm
  rw [hz]
  change g x ((∑ j, g x w (d j) • b j) - w) (∑ k, d.repr z k • d k) = 0
  simp only [map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply, smul_eq_mul]
  have hpair (j k : ι) : g x (b j) (d k) = if j = k then 1 else 0 := by
    rw [g.apply_comm]
    exact LinearMap.BilinForm.apply_dualBasis_left hnd b k j
  simp only [hpair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sub_self, Finset.sum_const_zero]

private def kosmannContractBilin (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (Fin N → ℂ) where
  toFun u :=
    { toFun := fun v ↦ (rep.gamma x v * rep.gamma x (g.leviCivitaConnection X x u)) *ᵥ ψ x
      map_add' := fun v₁ v₂ ↦ by simp only [map_add, add_mul, Matrix.add_mulVec]
      map_smul' := fun r v ↦ by
        rw [map_smul, RingHom.id_apply, smul_mul_assoc, Matrix.smul_mulVec] }
  map_add' u₁ u₂ := by
    ext v k
    simp only [map_add, mul_add, Matrix.add_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, Pi.add_apply]
  map_smul' r u := by
    ext v k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      map_smul, RingHom.id_apply, mul_smul_comm, Matrix.smul_mulVec]

private def kosmannContractBilinFlip
    (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (Fin N → ℂ) where
  toFun u :=
    { toFun := fun v ↦ (rep.gamma x (g.leviCivitaConnection X x u) * rep.gamma x v) *ᵥ ψ x
      map_add' := fun v₁ v₂ ↦ by simp only [map_add, mul_add, Matrix.add_mulVec]
      map_smul' := fun r v ↦ by
        rw [map_smul, RingHom.id_apply, mul_smul_comm, Matrix.smul_mulVec] }
  map_add' u₁ u₂ := by
    ext v k
    simp only [map_add, add_mul, Matrix.add_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, Pi.add_apply]
  map_smul' r u := by
    ext v k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      map_smul, RingHom.id_apply, smul_mul_assoc, Matrix.smul_mulVec]

private theorem kosmann_doubleSum_eq_metricContract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    (∑ i, ∑ j,
      (g x (g.leviCivitaConnection X x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i))
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) : ℂ) •
        ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x)) =
      (g x).toBilinForm.metricContract (g.nondegenerate x) (kosmannContractBilin rep X ψ x) := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hinner (i : ι) :
      (∑ j, (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
        ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x)) =
        (rep.gamma x (b i) * rep.gamma x (g.leviCivitaConnection X x (d i))) *ᵥ ψ x := by
    have hsm : ∀ j,
        (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
          ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x) =
        (rep.gamma x (b i) *
          rep.gamma x (g x (g.leviCivitaConnection X x (d i)) (d j) • b j)) *ᵥ ψ x := by
      intro j
      rw [map_smul, mul_smul_comm]
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hsm, ← Matrix.sum_mulVec, ← Finset.mul_sum, ← map_sum]
    rw [sum_dualBasis_smul_basis x b]
  refine (Finset.sum_congr rfl fun i _ ↦ hinner i).trans ?_
  exact (LinearMap.BilinForm.metricContract_eq_sum_dualBasis
    (g x).toBilinForm (g.nondegenerate x) (kosmannContractBilin rep X ψ x) b).symm

private theorem kosmann_doubleSumFlip_eq_metricContract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    (∑ i, ∑ j,
      (g x (g.leviCivitaConnection X x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i))
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) : ℂ) •
        ((rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x)) =
      (g x).toBilinForm.metricContract (g.nondegenerate x)
        (kosmannContractBilinFlip rep X ψ x) := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hinner (i : ι) :
      (∑ j, (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
        ((rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x)) =
        (rep.gamma x (g.leviCivitaConnection X x (d i)) * rep.gamma x (b i)) *ᵥ ψ x := by
    have hsm : ∀ j,
        (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
          ((rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x) =
        (rep.gamma x (g x (g.leviCivitaConnection X x (d i)) (d j) • b j) *
          rep.gamma x (b i)) *ᵥ ψ x := by
      intro j
      rw [map_smul, smul_mul_assoc]
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hsm, ← Matrix.sum_mulVec, ← Finset.sum_mul, ← map_sum]
    rw [sum_dualBasis_smul_basis x b]
  refine (Finset.sum_congr rfl fun i _ ↦ hinner i).trans ?_
  exact (LinearMap.BilinForm.metricContract_eq_sum_dualBasis
    (g x).toBilinForm (g.nondegenerate x) (kosmannContractBilinFlip rep X ψ x) b).symm

private theorem kosmann_commSum_eq_metricContract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    (∑ i, ∑ j,
      (g x (g.leviCivitaConnection X x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i))
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) : ℂ) •
        ((rep.gamma x (b i) * rep.gamma x (b j) -
          rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x)) =
      (g x).toBilinForm.metricContract (g.nondegenerate x)
        (kosmannContractBilin rep X ψ x) -
      (g x).toBilinForm.metricContract (g.nondegenerate x)
        (kosmannContractBilinFlip rep X ψ x) := by
  simp only [Matrix.sub_mulVec, smul_sub, Finset.sum_sub_distrib]
  rw [kosmann_doubleSum_eq_metricContract rep X ψ x b,
    kosmann_doubleSumFlip_eq_metricContract rep X ψ x b]

/-- Basis-independence of `kosmannLieDeriv`: expansion in any finite basis `b` and its `g`-dual
basis `d`. -/
theorem kosmannLieDeriv_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    kosmannLieDeriv rep covS X ψ x =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      covS ψ x (X x) -
        (1 / 8 : ℂ) • ∑ i, ∑ j,
          (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
            ((rep.gamma x (b i) * rep.gamma x (b j) -
              rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x) := by
  rw [kosmannLieDeriv_def]
  dsimp only
  rw [kosmann_commSum_eq_metricContract rep X ψ x (Module.finBasis ℝ (TangentSpace I x)),
    kosmann_commSum_eq_metricContract rep X ψ x b]

/-- Divergence-defect formula for the Kosmann spinorial Lie derivative along an arbitrary vector
field `X`: `ℒ_X ψ = ∇^S_X ψ - (1 / 4) ∑ g(∇_{d_i} X, d_j) γ(b_i) γ(b_j) ψ - (1 / 4)(div_g X) ψ`. -/
theorem kosmannLieDeriv_eq_sub_divVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Π x : M, TangentSpace I x) (ψ : M → Fin N → ℂ) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    kosmannLieDeriv rep covS X ψ x =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      covS ψ x (X x) -
        (1 / 4 : ℂ) • ∑ i, ∑ j,
          (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
            ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x) -
        ((1 / 4 : ℂ) * (divVec g.leviCivitaConnection X x : ℂ)) • ψ x := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let S_sum : Fin N → ℂ := ∑ i, ∑ j,
    (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
      ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x)
  have hcomm (i j : ι) :
      (rep.gamma x (b i) * rep.gamma x (b j) -
        rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x =
      (2 : ℂ) • ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x) +
        (2 * (g x (b i) (b j) : ℂ)) • ψ x := by
    have hcl := rep.clifford_rel x (b i) (b j)
    have hmat :
        rep.gamma x (b i) * rep.gamma x (b j) - rep.gamma x (b j) * rep.gamma x (b i) =
          (2 : ℂ) • (rep.gamma x (b i) * rep.gamma x (b j)) +
            (2 * (g x (b i) (b j) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      have h1 :
          rep.gamma x (b i) * rep.gamma x (b j) - rep.gamma x (b j) * rep.gamma x (b i) =
            (2 : ℂ) • (rep.gamma x (b i) * rep.gamma x (b j)) -
              (rep.gamma x (b i) * rep.gamma x (b j) +
                rep.gamma x (b j) * rep.gamma x (b i)) := by
        rw [two_smul]
        abel
      rw [h1, hcl, sub_eq_add_neg, ← neg_smul]
      congr 1
      ext p q
      simp
    rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdiv_sum :
      (∑ i, ∑ j, g x (g.leviCivitaConnection X x (d i)) (d j) * g x (b i) (b j)) =
        divVec g.leviCivitaConnection X x := by
    have hinner (i : ι) :
        (∑ j, g x (g.leviCivitaConnection X x (d i)) (d j) * g x (b i) (b j)) =
          g x (g.leviCivitaConnection X x (d i)) (b i) := by
      have hsymm : ∀ j,
          g x (g.leviCivitaConnection X x (d i)) (d j) * g x (b i) (b j) =
            g x (b i) (g x (g.leviCivitaConnection X x (d i)) (d j) • b j) := by
        intro j
        rw [map_smul, smul_eq_mul, mul_comm]
      simp_rw [hsymm]
      rw [← map_sum, sum_dualBasis_smul_basis x b]
      exact g.apply_comm x (b i) _
    simp_rw [hinner]
    have hcomp :
        (∑ i, g x (g.leviCivitaConnection X x (d i)) (b i)) =
          (g x).toBilinForm.metricTrace (g.nondegenerate x)
            ((g x).toBilinForm.compLeft (g.leviCivitaConnection X x).toLinearMap) := by
      rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
      rfl
    rw [hcomp, LinearMap.BilinForm.metricTrace_compLeft, divVec_def]
  have hsum_expand :
      (∑ i, ∑ j,
        (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
          ((rep.gamma x (b i) * rep.gamma x (b j) -
            rep.gamma x (b j) * rep.gamma x (b i)) *ᵥ ψ x)) =
      (2 : ℂ) • S_sum + (2 * (divVec g.leviCivitaConnection X x : ℂ)) • ψ x := by
    simp_rw [hcomm, smul_add, Finset.sum_add_distrib]
    congr 1
    · dsimp only [S_sum]
      simp_rw [smul_comm (_ : ℂ) (2 : ℂ), ← Finset.smul_sum]
    · simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      have hfactor :
          (∑ i, ∑ j, (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) *
            (2 * (g x (b i) (b j) : ℂ))) =
          2 * ∑ i, ∑ j, (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) *
            (g x (b i) (b j) : ℂ) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hfactor, ← hdiv_sum]
      push_cast
      rfl
  rw [kosmannLieDeriv_eq_sum_dualBasis rep covS X ψ x b]
  dsimp only
  rw [hsum_expand, smul_add, smul_smul, smul_smul]
  have h1 : (1 / 8 : ℂ) * 2 = 1 / 4 := by norm_num
  have h2 : (1 / 8 : ℂ) * (2 * (divVec g.leviCivitaConnection X x : ℂ)) =
      (1 / 4 : ℂ) * (divVec g.leviCivitaConnection X x : ℂ) := by ring
  rw [h1, h2]
  exact sub_add_eq_sub_sub _ _ _

/-- When `div_g X(x) = 0`, the Kosmann spinorial Lie derivative simplifies to the un-commutated
form `∇^S_{X(x)} ψ - (1 / 4) ∑_{i, j} g_x(∇_{d_i} X, d_j) γ_x(b_i) γ_x(b_j) ψ(x)`. -/
theorem kosmannLieDeriv_eq_of_divVec_eq_zero
    {X : Π x : M, TangentSpace I x} {x : M}
    (hdiv : divVec g.leviCivitaConnection X x = 0)
    (ψ : M → Fin N → ℂ) :
    kosmannLieDeriv rep covS X ψ x =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      covS ψ x (X x) -
        (1 / 4 : ℂ) • ∑ i, ∑ j,
          (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
            ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x) := by
  rw [kosmannLieDeriv_eq_sub_divVec rep covS X ψ x (Module.finBasis ℝ (TangentSpace I x)), hdiv]
  simp

/-- Along a **Killing vector field** `X`, `div_g X = 0`, so the Kosmann spinorial Lie derivative
reduces to `∇^S_{X(x)} ψ - (1 / 4) ∑_{i, j} g_x(∇_{d_i} X, d_j) γ_x(b_i) γ_x(b_j) ψ(x)`. -/
theorem kosmannLieDeriv_eq_of_isKillingField
    {X : Π x : M, TangentSpace I x} (hK : g.IsKillingField g.leviCivitaConnection X)
    (ψ : M → Fin N → ℂ) (x : M) :
    kosmannLieDeriv rep covS X ψ x =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      covS ψ x (X x) -
        (1 / 4 : ℂ) • ∑ i, ∑ j,
          (g x (g.leviCivitaConnection X x (d i)) (d j) : ℂ) •
            ((rep.gamma x (b i) * rep.gamma x (b j)) *ᵥ ψ x) :=
  kosmannLieDeriv_eq_of_divVec_eq_zero rep covS (hK.divVec_eq_zero x) ψ

/-- Along any **parallel** vector field `X` at `x` (`∇ X(x) = 0`), the spinorial correction
vanishes and the Kosmann Lie derivative coincides with `∇^S_{X(x)} ψ`. -/
theorem kosmannLieDeriv_eq_covS_of_leviCivitaConnection_eq_zero
    {X : Π x : M, TangentSpace I x} {x : M} (hX : g.leviCivitaConnection X x = 0)
    (ψ : M → Fin N → ℂ) :
    kosmannLieDeriv rep covS X ψ x = covS ψ x (X x) := by
  simp [kosmannLieDeriv_def, hX]

end Kosmann

/-! ### 4. Smoothness and Conservation of the Dirac Current -/

section CurrentConservation

variable [T2Space M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
  {rep : LorentzianCliffordRep g N} (P : DiracPairing rep)

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contMDiff_gamma_mulVec
    (hgamma : ∀ (V : Π y : M, TangentSpace I y), CMDiff ∞ (T% V) →
      ∀ (k l : Fin N), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ rep.gamma y (V y) k l))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    {ψ : M → Fin N → ℂ} (hψ : ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ ψ) :
    ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ (fun y ↦ rep.gamma y (V y) *ᵥ ψ y) := by
  rw [contMDiff_pi_module_iff]
  intro k
  have hsum : (fun y ↦ (rep.gamma y (V y) *ᵥ ψ y) k) =
      fun y ↦ ∑ l : Fin N, rep.gamma y (V y) k l * ψ y l := rfl
  rw [hsum]
  exact ContMDiff.sum fun l _ ↦
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((hgamma V hV k l).prodMk_space (contMDiff_pi_module_iff.1 hψ l))

/-- Smoothness of the Dirac current vector field `J[ψ]` for a smooth spinor field `ψ` when `γ`
and `⟨·, ·⟩_D` vary smoothly over `M`. -/
theorem contMDiff_diracCurrent
    (hgamma : ∀ (V : Π y : M, TangentSpace I y), CMDiff ∞ (T% V) →
      ∀ (k l : Fin N), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ rep.gamma y (V y) k l))
    (hpairing : ∀ (φ₁ φ₂ : M → Fin N → ℂ),
      ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ φ₁ → ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ φ₂ →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ P.pairing y (φ₁ y) (φ₂ y)))
    {ψ : M → Fin N → ℂ} (hψ : ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ ψ) :
    CMDiff ∞ (T% (P.diracCurrent ψ)) := by
  let α : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦
    (P.diracCurrentCovector y (ψ y)).toContinuousLinearMap
  have hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (W := Bundle.Trivial M ℝ) α).2 fun V hV ↦
      fun y ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
    have hmulVec := contMDiff_gamma_mulVec hgamma hV hψ
    have hpair := hpairing ψ (fun z ↦ rep.gamma z (V z) *ᵥ ψ z) hψ hmulVec
    have hre : (fun z ↦ (trivializationAt ℝ (Bundle.Trivial M ℝ) y ⟨z, α z (V z)⟩).2) =
        Complex.reCLM ∘ fun z ↦ P.pairing z (ψ z) (rep.gamma z (V z) *ᵥ ψ z) := by
      funext z
      simp [Trivial.eq_trivialization, α]
    rw [hre]
    exact (Complex.reCLM.contMDiff.comp hpair) y
  refine (g.contMDiff_sharp le_rfl hα).congr fun y ↦ ?_
  apply congrArg (TotalSpace.mk' E y)
  refine ((P.eq_diracCurrent_iff ψ y _).2 fun v ↦ ?_).symm
  rw [g.apply_sharp_apply]
  simp [α]

/-- **Divergence identity for the Dirac current**: for any smooth spinor field `ψ`, the metric
divergence of `J[ψ]` satisfies `div_g(J[ψ])(x) = 2 Re ⟨ψ(x), 𝒟 ψ(x)⟩_D`. -/
theorem divVec_diracCurrent
    (S : SpinConnection P)
    (hgamma : ∀ (V : Π y : M, TangentSpace I y), CMDiff ∞ (T% V) →
      ∀ (k l : Fin N), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ rep.gamma y (V y) k l))
    (hpairing : ∀ (φ₁ φ₂ : M → Fin N → ℂ),
      ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ φ₁ → ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ φ₂ →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ P.pairing y (φ₁ y) (φ₂ y)))
    {ψ : M → Fin N → ℂ} (hψ : ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ ψ) (x : M) :
    divVec g.leviCivitaConnection (P.diracCurrent ψ) x =
      2 * (P.pairing x (ψ x) (diracOperator rep S.covS ψ x)).re := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hJdiff : MDiffAt (T% (P.diracCurrent ψ)) x :=
    (contMDiff_diracCurrent P hgamma hpairing hψ x).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) ψ x :=
    (hψ x).mdifferentiableAt (by simp)
  have hdiv_sum : divVec g.leviCivitaConnection (P.diracCurrent ψ) x =
      ∑ i, g x (g.leviCivitaConnection (P.diracCurrent ψ) x (b i)) (d i) := by
    rw [divVec_def, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdd : (g x).toBilinForm.dualBasis (g.nondegenerate x) d = b :=
      LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
    have hrepr : b.repr = ((g x).toBilinForm.dualBasis (g.nondegenerate x) d).repr :=
      congrArg Module.Basis.repr hdd.symm
    rw [hrepr]
    exact LinearMap.BilinForm.dualBasis_repr_apply (g.nondegenerate x) d _ i
  have hterm (i : _) :
      g x (g.leviCivitaConnection (P.diracCurrent ψ) x (b i)) (d i) =
        2 * (P.pairing x (ψ x) (rep.gamma x (d i) *ᵥ S.covS ψ x (b i))).re := by
    obtain ⟨V, hV_sm, hVx⟩ := exists_contMDiff_section_eq I E ∞ (d i)
    have hV : MDiffAt (T% V) x := (hV_sm x).mdifferentiableAt (by simp)
    have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hJdiff hV (b i)
    have hfun : (fun y ↦ g y (P.diracCurrent ψ y) (V y)) =
        fun y ↦ (P.pairing y (ψ y) (rep.gamma y (V y) *ᵥ ψ y)).re :=
      funext fun y ↦ P.apply_diracCurrent ψ y (V y)
    have hγψ_sm : ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ (fun y ↦ rep.gamma y (V y) *ᵥ ψ y) :=
      contMDiff_gamma_mulVec hgamma hV_sm hψ
    have hγψ : MDifferentiableAt I 𝓘(ℝ, Fin N → ℂ) (fun y ↦ rep.gamma y (V y) *ᵥ ψ y) x :=
      (hγψ_sm x).mdifferentiableAt (by simp)
    have hp_sm : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ P.pairing y (ψ y) (rep.gamma y (V y) *ᵥ ψ y)) :=
      hpairing ψ (fun y ↦ rep.gamma y (V y) *ᵥ ψ y) hψ hγψ_sm
    have hp_diff : MDifferentiableAt I 𝓘(ℝ, ℂ)
        (fun y ↦ P.pairing y (ψ y) (rep.gamma y (V y) *ᵥ ψ y)) x :=
      (hp_sm x).mdifferentiableAt (by simp)
    have hre_deriv :
        mvfderiv I (fun y ↦ (P.pairing y (ψ y) (rep.gamma y (V y) *ᵥ ψ y)).re) x (b i) =
          (mvfderiv I (fun y ↦ P.pairing y (ψ y) (rep.gamma y (V y) *ᵥ ψ y)) x (b i)).re :=
      Complex.reCLM.mvfderiv_comp_apply hp_diff (b i)
    rw [hfun, hre_deriv, S.mvfderiv_pairing hψd hγψ (b i), S.covS_gamma_mul hV hψd (b i),
      hVx, P.map_add_right, Complex.add_re, Complex.add_re] at hm
    have hcur_eq : (P.pairing x (ψ x) (rep.gamma x (g.leviCivitaConnection V x (b i)) *ᵥ ψ x)).re =
        g x (P.diracCurrent ψ x) (g.leviCivitaConnection V x (b i)) :=
      (P.apply_diracCurrent ψ x (g.leviCivitaConnection V x (b i))).symm
    have hherm :
        P.pairing x (S.covS ψ x (b i)) (rep.gamma x (d i) *ᵥ ψ x) =
          star (P.pairing x (ψ x) (rep.gamma x (d i) *ᵥ S.covS ψ x (b i))) := by
      rw [← P.conj_symm, P.gamma_symm]
    rw [hcur_eq, hherm, Complex.star_def, Complex.conj_re] at hm
    linarith
  rw [hdiv_sum]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← P.map_sum_right]
  rfl

/-- **Conservation of the Dirac current**: for any smooth solution `ψ` of the Dirac equation
`i 𝒟 ψ(x) - m ψ(x) = 0` (`m : ℝ`), the metric divergence of `J[ψ]` vanishes at `x`:
`div_g(J[ψ])(x) = 0`. -/
theorem divVec_diracCurrent_eq_zero_of_diracEquation
    (S : SpinConnection P)
    (hgamma : ∀ (V : Π y : M, TangentSpace I y), CMDiff ∞ (T% V) →
      ∀ (k l : Fin N), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ rep.gamma y (V y) k l))
    (hpairing : ∀ (φ₁ φ₂ : M → Fin N → ℂ),
      ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ φ₁ → ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ φ₂ →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ P.pairing y (φ₁ y) (φ₂ y)))
    {ψ : M → Fin N → ℂ} (hψ : ContMDiff I 𝓘(ℝ, Fin N → ℂ) ∞ ψ)
    {m : ℝ} {x : M}
    (hdirac : Complex.I • diracOperator rep S.covS ψ x - (m : ℂ) • ψ x = 0) :
    divVec g.leviCivitaConnection (P.diracCurrent ψ) x = 0 := by
  rw [divVec_diracCurrent P S hgamma hpairing hψ x]
  have hdirac_eq : diracOperator rep S.covS ψ x = (-Complex.I * (m : ℂ)) • ψ x := by
    have h1 : Complex.I • diracOperator rep S.covS ψ x = (m : ℂ) • ψ x := sub_eq_zero.mp hdirac
    have h2 := congrArg ((-Complex.I) • ·) h1
    rw [smul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h2
    exact h2
  rw [hdirac_eq, P.map_smul_right, Complex.mul_re, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    P.pairing_self_im_eq_zero x (ψ x)]
  ring

end CurrentConservation

end SpinorCalculus

/-! ### 5. Four-Dimensional Minkowski Spinor Witnesses -/

section Minkowski4Spinor

/-- Standard 4×4 Dirac gamma matrices `γ₀, γ₁, γ₂, γ₃` in the Dirac representation for signature
`(-, +, +, +)`. -/
@[expose] def minkowskiGamma4 : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | ⟨0, _⟩ => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  | ⟨1, _⟩ => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
  | ⟨3, _⟩ => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

private theorem gamma0_sq : minkowskiGamma4 0 * minkowskiGamma4 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [minkowskiGamma4, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma1_sq : minkowskiGamma4 1 * minkowskiGamma4 1 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [minkowskiGamma4, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma2_sq : minkowskiGamma4 2 * minkowskiGamma4 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [minkowskiGamma4, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma3_sq : minkowskiGamma4 3 * minkowskiGamma4 3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [minkowskiGamma4, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma0_anticomm_1 :
    minkowskiGamma4 0 * minkowskiGamma4 1 + minkowskiGamma4 1 * minkowskiGamma4 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiGamma4]

private theorem gamma0_anticomm_2 :
    minkowskiGamma4 0 * minkowskiGamma4 2 + minkowskiGamma4 2 * minkowskiGamma4 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiGamma4]

private theorem gamma0_anticomm_3 :
    minkowskiGamma4 0 * minkowskiGamma4 3 + minkowskiGamma4 3 * minkowskiGamma4 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiGamma4]

private theorem gamma1_anticomm_2 :
    minkowskiGamma4 1 * minkowskiGamma4 2 + minkowskiGamma4 2 * minkowskiGamma4 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiGamma4]

private theorem gamma1_anticomm_3 :
    minkowskiGamma4 1 * minkowskiGamma4 3 + minkowskiGamma4 3 * minkowskiGamma4 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiGamma4]

private theorem gamma2_anticomm_3 :
    minkowskiGamma4 2 * minkowskiGamma4 3 + minkowskiGamma4 3 * minkowskiGamma4 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiGamma4]

private theorem minkowskiGamma4_anticomm (μ ν : Fin 4) :
    minkowskiGamma4 μ * minkowskiGamma4 ν + minkowskiGamma4 ν * minkowskiGamma4 μ =
      (if μ = ν then (if μ = 0 then (2 : ℂ) else (-2 : ℂ)) else 0) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> fin_cases ν
  · simp [gamma0_sq, two_smul]
  · simpa using gamma0_anticomm_1
  · simpa using gamma0_anticomm_2
  · simpa using gamma0_anticomm_3
  · rw [add_comm]; simpa using gamma0_anticomm_1
  · simp [gamma1_sq, two_smul, neg_smul]
  · simpa using gamma1_anticomm_2
  · simpa using gamma1_anticomm_3
  · rw [add_comm]; simpa using gamma0_anticomm_2
  · rw [add_comm]; simpa using gamma1_anticomm_2
  · simp [gamma2_sq, two_smul, neg_smul]
  · simpa using gamma2_anticomm_3
  · rw [add_comm]; simpa using gamma0_anticomm_3
  · rw [add_comm]; simpa using gamma1_anticomm_3
  · rw [add_comm]; simpa using gamma2_anticomm_3
  · simp [gamma3_sq, two_smul, neg_smul]

/-- Concrete Lorentzian Clifford representation of rank `4` on 4D Minkowski spacetime
`(ℝ⁴, minkowskiMetric4)` built from `minkowskiGamma4`. -/
@[expose] def minkowskiCliffordRep4 : LorentzianCliffordRep minkowskiMetric4 4 where
  gamma x :=
    { toFun := fun u ↦
        let w : EuclideanSpace ℝ (Fin 4) := NormedSpace.fromTangentSpace x u
        ∑ μ : Fin 4, (w μ : ℂ) • minkowskiGamma4 μ
      map_add' := fun u v ↦ by
        simp only [map_add, PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext i j
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← smul_smul,
          ← Finset.smul_sum, RingHom.id_apply, Matrix.smul_apply, Complex.real_smul] }
  clifford_rel x u v := by
    let wu : EuclideanSpace ℝ (Fin 4) := NormedSpace.fromTangentSpace x u
    let wv : EuclideanSpace ℝ (Fin 4) := NormedSpace.fromTangentSpace x v
    have hmul :
        (∑ μ : Fin 4, (wu μ : ℂ) • minkowskiGamma4 μ) *
            (∑ ν : Fin 4, (wv ν : ℂ) • minkowskiGamma4 ν) +
          (∑ ν : Fin 4, (wv ν : ℂ) • minkowskiGamma4 ν) *
            (∑ μ : Fin 4, (wu μ : ℂ) • minkowskiGamma4 μ) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((wu μ : ℂ) * (wv ν : ℂ)) •
            (minkowskiGamma4 μ * minkowskiGamma4 ν + minkowskiGamma4 ν * minkowskiGamma4 μ) := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
        smul_smul, smul_add]
      conv_lhs => lhs; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib, mul_comm (wv _ : ℂ) (wu _ : ℂ)]
    change (∑ μ : Fin 4, (wu μ : ℂ) • minkowskiGamma4 μ) *
        (∑ ν : Fin 4, (wv ν : ℂ) • minkowskiGamma4 ν) +
      (∑ ν : Fin 4, (wv ν : ℂ) • minkowskiGamma4 ν) *
        (∑ μ : Fin 4, (wu μ : ℂ) • minkowskiGamma4 μ) = _
    rw [hmul]
    simp_rw [minkowskiGamma4_anticomm, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [Fin.sum_univ_four, minkowskiMetric4_apply, minkowskiBilin4CLM_apply]
    push_cast
    ring

/-- Unfolding lemma for `minkowskiCliffordRep4.gamma`. -/
@[simp]
theorem minkowskiCliffordRep4_gamma (x : EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiCliffordRep4.gamma x u =
      ∑ μ : Fin 4, ((NormedSpace.fromTangentSpace x u) μ : ℂ) • minkowskiGamma4 μ := rfl

private theorem minkowskiGamma4_conjTranspose_mul_zero (μ : Fin 4) :
    (minkowskiGamma4 μ).conjTranspose * minkowskiGamma4 0 =
      minkowskiGamma4 0 * minkowskiGamma4 μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [minkowskiGamma4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Concrete Hermitian Dirac pairing `⟨ψ, φ⟩_D = ψᴴ γ₀ φ` on 4D Minkowski spacetime compatible
with `minkowskiCliffordRep4`. -/
@[expose] def minkowskiDiracPairing4 : DiracPairing minkowskiCliffordRep4 where
  pairing _ ψ φ := ∑ i : Fin 4, ∑ j : Fin 4, star (ψ i) * minkowskiGamma4 0 i j * φ j
  map_add_right _ ψ φ₁ φ₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul_right _ c ψ φ := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  conj_symm _ ψ φ := by
    rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hherm : star (minkowskiGamma4 0 i j) = minkowskiGamma4 0 j i := by
      fin_cases i <;> fin_cases j <;> simp [minkowskiGamma4]
    simp only [star_mul, star_star]
    rw [hherm]
    ring
  nondegenerate _ ψ h := by
    have h0 := h (minkowskiGamma4 0 *ᵥ ψ)
    have hid : (∑ i : Fin 4, ∑ j : Fin 4,
        star (ψ i) * minkowskiGamma4 0 i j * (minkowskiGamma4 0 *ᵥ ψ) j) =
        ∑ i : Fin 4, star (ψ i) * ψ i := by
      have hmul : minkowskiGamma4 0 *ᵥ (minkowskiGamma4 0 *ᵥ ψ) = ψ := by
        rw [Matrix.mulVec_mulVec, gamma0_sq, Matrix.one_mulVec]
      have hrewrite :
          (∑ i : Fin 4, ∑ j : Fin 4,
            star (ψ i) * minkowskiGamma4 0 i j * (minkowskiGamma4 0 *ᵥ ψ) j) =
          ∑ i : Fin 4, star (ψ i) * (minkowskiGamma4 0 *ᵥ (minkowskiGamma4 0 *ᵥ ψ)) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hrewrite, hmul]
    rw [hid] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.zero_re] at hre
    have hsq : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ‖ψ i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 hre
    ext i
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hsq i (Finset.mem_univ i)))
  gamma_symm x v ψ φ := by
    have hadj : (minkowskiCliffordRep4.gamma x v).conjTranspose * minkowskiGamma4 0 =
        minkowskiGamma4 0 * minkowskiCliffordRep4.gamma x v := by
      simp only [minkowskiCliffordRep4_gamma, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        minkowskiGamma4_conjTranspose_mul_zero]
    have hleft :
        (∑ i : Fin 4, ∑ j : Fin 4,
          star ((minkowskiCliffordRep4.gamma x v *ᵥ ψ) i) * minkowskiGamma4 0 i j * φ j) =
        ∑ k : Fin 4, ∑ j : Fin 4,
          star (ψ k) * ((minkowskiCliffordRep4.gamma x v).conjTranspose * minkowskiGamma4 0) k j *
            φ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hright :
        (∑ k : Fin 4, ∑ i : Fin 4,
          star (ψ k) * minkowskiGamma4 0 k i * (minkowskiCliffordRep4.gamma x v *ᵥ φ) i) =
        ∑ k : Fin 4, ∑ j : Fin 4,
          star (ψ k) * (minkowskiGamma4 0 * minkowskiCliffordRep4.gamma x v) k j * φ j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    change (∑ i : Fin 4, ∑ j : Fin 4,
        star ((minkowskiCliffordRep4.gamma x v *ᵥ ψ) i) * minkowskiGamma4 0 i j * φ j) =
      ∑ k : Fin 4, ∑ i : Fin 4,
        star (ψ k) * minkowskiGamma4 0 k i * (minkowskiCliffordRep4.gamma x v *ᵥ φ) i
    rw [hleft, hright, hadj]

/-- Unfolding lemma for `minkowskiDiracPairing4.pairing`. -/
@[simp]
theorem minkowskiDiracPairing4_pairing (x : EuclideanSpace ℝ (Fin 4)) (ψ φ : Fin 4 → ℂ) :
    minkowskiDiracPairing4.pairing x ψ φ =
      ∑ i : Fin 4, ∑ j : Fin 4, star (ψ i) * minkowskiGamma4 0 i j * φ j := rfl

/-- Timelike positivity of `minkowskiDiracPairing4` along `e₀`:
`⟨ψ, γ(e₀) ψ⟩_D = ∑ i, ‖ψ_i‖² ≥ 0`. -/
theorem minkowskiDiracPairing4_timelike_pos (x : EuclideanSpace ℝ (Fin 4)) (ψ : Fin 4 → ℂ) :
    let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
      EuclideanSpace.basisFun (Fin 4) ℝ 0
    minkowskiDiracPairing4.posSpinorInner x e0 ψ ψ = ∑ i : Fin 4, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  intro e0
  have he0 : minkowskiCliffordRep4.gamma x e0 = minkowskiGamma4 0 := by
    have hw : NormedSpace.fromTangentSpace x e0 = EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
    simp [minkowskiCliffordRep4_gamma, hw]
  rw [DiracPairing.posSpinorInner_def, minkowskiDiracPairing4_pairing, he0]
  have hmul : minkowskiGamma4 0 *ᵥ (minkowskiGamma4 0 *ᵥ ψ) = ψ := by
    rw [Matrix.mulVec_mulVec, gamma0_sq, Matrix.one_mulVec]
  have hrewrite :
      (∑ i : Fin 4, ∑ j : Fin 4,
        star (ψ i) * minkowskiGamma4 0 i j * (minkowskiGamma4 0 *ᵥ ψ) j) =
      ∑ i : Fin 4, star (ψ i) * (minkowskiGamma4 0 *ᵥ (minkowskiGamma4 0 *ᵥ ψ)) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hrewrite, hmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma fderiv_mul_apply {f g : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x w : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x w = fderiv ℝ f x w * g x + f x * fderiv ℝ g x w := by
  have h : (fun y ↦ f y * g y) = f * g := rfl
  rw [h, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderiv_sum_apply {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 4) → ℂ} {x w : EuclideanSpace ℝ (Fin 4)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) x w = ∑ i ∈ s, fderiv ℝ (f i) x w := by
  have h : fderiv ℝ (∑ i ∈ s, f i) x = ∑ i ∈ s, fderiv ℝ (f i) x :=
    (HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt).fderiv
  have hfun : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by ext y; simp
  rw [hfun, h, sum_apply]

private lemma fderiv_pi_apply {ψ : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℂ}
    {x w : EuclideanSpace ℝ (Fin 4)} (hψ : DifferentiableAt ℝ ψ x) (i : Fin 4) :
    fderiv ℝ (fun y ↦ ψ y i) x w = fderiv ℝ ψ x w i := by
  have hcomp : (fun y ↦ ψ y i) = (ContinuousLinearMap.proj (R := ℝ) i) ∘ ψ := rfl
  rw [hcomp, fderiv_comp x (ContinuousLinearMap.proj (R := ℝ) i).differentiableAt hψ,
    ContinuousLinearMap.fderiv]
  rfl

private lemma fderiv_coord_apply {v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x w : EuclideanSpace ℝ (Fin 4)} (hv : DifferentiableAt ℝ v x) (μ : Fin 4) :
    fderiv ℝ (fun y ↦ v y μ) x w = fderiv ℝ v x w μ := by
  have hcomp : (fun y ↦ v y μ) = (EuclideanSpace.proj (𝕜 := ℝ) μ) ∘ v := rfl
  rw [hcomp, fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) μ).differentiableAt hv,
    ContinuousLinearMap.fderiv]
  rfl

/-- Concrete flat spinor covariant derivative `∇^S_u ψ = dψ_x(u)` on 4D Minkowski spacetime
`(ℝ⁴, minkowskiMetric4)`. -/
@[expose] def minkowskiSpinConnection4 : SpinConnection minkowskiDiracPairing4 where
  covS ψ x := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ x
  covS_add {ψ φ x} hψ hφ u := by
    have hψ' : DifferentiableAt ℝ ψ x := mdifferentiableAt_iff_differentiableAt.1 hψ
    have hφ' : DifferentiableAt ℝ φ x := mdifferentiableAt_iff_differentiableAt.1 hφ
    rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv,
      (hψ'.hasFDerivAt.add hφ'.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, add_apply]
  covS_smul c {ψ x} hψ u := by
    have hψ' : DifferentiableAt ℝ ψ x := mdifferentiableAt_iff_differentiableAt.1 hψ
    have hsm : (fun y ↦ c • ψ y) = c • ψ := rfl
    rw [hsm, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, (hψ'.hasFDerivAt.const_smul c).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply]
  leibniz_real {f ψ x} hf hψ u := by
    have hf' : DifferentiableAt ℝ f x := mdifferentiableAt_iff_differentiableAt.1 hf
    have hψ' : DifferentiableAt ℝ ψ x := mdifferentiableAt_iff_differentiableAt.1 hψ
    have hsm : (fun y ↦ f y • ψ y) = f • ψ := rfl
    rw [hsm, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv,
      (hf'.hasFDerivAt.smul hψ'.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    ext i
    simp [Complex.real_smul, mul_comm, add_comm]
  covS_gamma_mul {v ψ x} hv hψ u := by
    let v' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun y ↦ NormedSpace.fromTangentSpace y (v y)
    have hv' : DifferentiableAt ℝ v' x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hv
    have hψ' : DifferentiableAt ℝ ψ x := mdifferentiableAt_iff_differentiableAt.1 hψ
    have hlc : minkowskiMetric4.leviCivitaConnection v x u =
        (NormedSpace.fromTangentSpace x).symm
          (fderiv ℝ v' x (NormedSpace.fromTangentSpace x u)) := by
      rw [minkowskiMetric4_def,
        leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hv u]
      let φ := tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) x
      refine φ.injective ?_
      have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hv' (φ u)
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hf
    have hc (μ : Fin 4) :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (v' y μ : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).differentiableAt.comp x hv')
    have hψl (l : Fin 4) :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ ψ y l) x :=
      differentiableAt_pi.1 hψ' l
    have hterm (k l μ : Fin 4) :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
          minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l)) x :=
      ((hc μ).mul (hψl l)).const_mul (minkowskiGamma4 μ k l)
    have hsum_eq (y : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
        (minkowskiCliffordRep4.gamma y (v y) *ᵥ ψ y) k =
          ∑ l : Fin 4, ∑ μ : Fin 4,
            minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l) := by
      simp only [Matrix.mulVec, dotProduct, minkowskiCliffordRep4_gamma]
      have hrow (l : Fin 4) :
          (∑ μ : Fin 4, ((v' y μ : ℂ) • minkowskiGamma4 μ)) k l =
            ∑ μ : Fin 4, (v' y μ : ℂ) * minkowskiGamma4 μ k l := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp [Matrix.smul_apply, smul_eq_mul]
      calc ∑ l : Fin 4,
            (∑ μ : Fin 4, ((NormedSpace.fromTangentSpace y (v y)) μ : ℂ) •
              minkowskiGamma4 μ) k l * ψ y l
          = ∑ l : Fin 4, (∑ μ : Fin 4, (v' y μ : ℂ) * minkowskiGamma4 μ k l) * ψ y l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← hrow l]
        _ = ∑ l : Fin 4, ∑ μ : Fin 4,
              minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ ↦ ?_
              ring
    have hfull : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ minkowskiCliffordRep4.gamma y (v y) *ᵥ ψ y) x := by
      rw [differentiableAt_pi]
      intro k
      have hfun : (fun y : EuclideanSpace ℝ (Fin 4) ↦
          (minkowskiCliffordRep4.gamma y (v y) *ᵥ ψ y) k) =
          fun y ↦ ∑ l : Fin 4, ∑ μ : Fin 4,
            minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l) :=
        funext fun y ↦ hsum_eq y k
      rw [hfun]
      exact DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun μ _ ↦
        hterm k l μ
    rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, hlc]
    ext k
    rw [ContinuousLinearMap.comp_apply, ← fderiv_pi_apply hfull k]
    have hfun : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (minkowskiCliffordRep4.gamma y (v y) *ᵥ ψ y) k) =
        fun y ↦ ∑ l : Fin 4, ∑ μ : Fin 4,
          minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l) :=
      funext fun y ↦ hsum_eq y k
    rw [hfun, fderiv_sum_apply Finset.univ fun l _ ↦
      DifferentiableAt.fun_sum fun μ _ ↦ hterm k l μ]
    have hrhs_l (l : Fin 4) :
        ∑ μ : Fin 4, fderiv ℝ (fun y ↦ minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l)) x
          (NormedSpace.fromTangentSpace x u) =
        (∑ μ : Fin 4,
          ((fderiv ℝ v' x (NormedSpace.fromTangentSpace x u) μ : ℂ) *
            minkowskiGamma4 μ k l)) * ψ x l +
        (∑ μ : Fin 4, (v' x μ : ℂ) * minkowskiGamma4 μ k l) *
          fderiv ℝ ψ x (NormedSpace.fromTangentSpace x u) l := by
      have hterm_deriv (μ : Fin 4) :
          fderiv ℝ (fun y ↦ minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l)) x
            (NormedSpace.fromTangentSpace x u) =
          (fderiv ℝ v' x (NormedSpace.fromTangentSpace x u) μ : ℂ) *
            minkowskiGamma4 μ k l * ψ x l +
          (v' x μ : ℂ) * minkowskiGamma4 μ k l *
            fderiv ℝ ψ x (NormedSpace.fromTangentSpace x u) l := by
        have hcmul : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
            minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l)) x
              (NormedSpace.fromTangentSpace x u) =
            minkowskiGamma4 μ k l * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
              (v' y μ : ℂ) * ψ y l) x (NormedSpace.fromTangentSpace x u) := by
          have h1 := (((hc μ).mul (hψl l)).hasFDerivAt.const_mul
            (minkowskiGamma4 μ k l)).fderiv
          exact congrArg (fun L ↦ L (NormedSpace.fromTangentSpace x u)) h1
        have hofReal : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (v' y μ : ℂ)) x
              (NormedSpace.fromTangentSpace x u) =
            (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ v' y μ) x
              (NormedSpace.fromTangentSpace x u) : ℂ) := by
          have hcomp : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (v' y μ : ℂ)) =
              Complex.ofRealCLM ∘ (fun y ↦ v' y μ) := rfl
          have hvμ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ v' y μ) x :=
            (EuclideanSpace.proj (𝕜 := ℝ) μ).differentiableAt.comp x hv'
          rw [hcomp, fderiv_comp x Complex.ofRealCLM.differentiableAt hvμ,
            ContinuousLinearMap.fderiv]
          rfl
        rw [hcmul, fderiv_mul_apply (hc μ) (hψl l), hofReal, fderiv_coord_apply hv' μ,
          fderiv_pi_apply hψ' l]
        ring
      simp_rw [hterm_deriv, Finset.sum_add_distrib, Finset.sum_mul]
    have hinner (l : Fin 4) :
        fderiv ℝ (fun y ↦ ∑ μ : Fin 4, minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l)) x
          (NormedSpace.fromTangentSpace x u) =
        (∑ μ : Fin 4,
          ((fderiv ℝ v' x (NormedSpace.fromTangentSpace x u) μ : ℂ) *
            minkowskiGamma4 μ k l)) * ψ x l +
        (∑ μ : Fin 4, (v' x μ : ℂ) * minkowskiGamma4 μ k l) *
          fderiv ℝ ψ x (NormedSpace.fromTangentSpace x u) l := by
      rw [fderiv_sum_apply Finset.univ fun μ _ ↦ hterm k l μ, hrhs_l l]
    have hmat (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) (η : Fin 4 → ℂ) :
        (minkowskiCliffordRep4.gamma x w *ᵥ η) k =
          ∑ l : Fin 4,
            (∑ μ : Fin 4, ((NormedSpace.fromTangentSpace x w) μ : ℂ) *
              minkowskiGamma4 μ k l) * η l := by
      have hrow (k' l : Fin 4) :
          minkowskiCliffordRep4.gamma x w k' l =
            ∑ μ : Fin 4, ((NormedSpace.fromTangentSpace x w) μ : ℂ) *
              minkowskiGamma4 μ k' l := by
        simp only [minkowskiCliffordRep4_gamma]
        rw [Matrix.sum_apply]
        exact Finset.sum_congr rfl fun μ _ ↦ by rw [Matrix.smul_apply, smul_eq_mul]
      calc (minkowskiCliffordRep4.gamma x w *ᵥ η) k
          = ∑ l : Fin 4, minkowskiCliffordRep4.gamma x w k l * η l := rfl
        _ = ∑ l : Fin 4, (∑ μ : Fin 4,
              ((NormedSpace.fromTangentSpace x w) μ : ℂ) * minkowskiGamma4 μ k l) * η l :=
            Finset.sum_congr rfl fun l _ ↦ congrArg (· * η l) (hrow k l)
    have houter :
        (∑ l : Fin 4, fderiv ℝ (fun y ↦ ∑ μ : Fin 4,
          minkowskiGamma4 μ k l * ((v' y μ : ℂ) * ψ y l)) x
            (NormedSpace.fromTangentSpace x u)) =
        (∑ l : Fin 4, (∑ μ : Fin 4,
          ((fderiv ℝ v' x (NormedSpace.fromTangentSpace x u) μ : ℂ) *
            minkowskiGamma4 μ k l)) * ψ x l) +
        (∑ l : Fin 4, (∑ μ : Fin 4,
          (v' x μ : ℂ) * minkowskiGamma4 μ k l) *
            fderiv ℝ ψ x (NormedSpace.fromTangentSpace x u) l) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ hinner l
    have hmat1 :
        (minkowskiCliffordRep4.gamma x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (fderiv ℝ v' x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u))) *ᵥ ψ x) k =
          ∑ l : Fin 4, (∑ μ : Fin 4,
            ((fderiv ℝ v' x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u)) μ : ℂ) *
              minkowskiGamma4 μ k l) * ψ x l := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        hmat ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (fderiv ℝ v' x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u))) (ψ x)
    have hmat2 :
        (minkowskiCliffordRep4.gamma x (v x) *ᵥ
          (fderiv ℝ ψ x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u))) k =
          ∑ l : Fin 4, (∑ μ : Fin 4, (v' x μ : ℂ) * minkowskiGamma4 μ k l) *
            fderiv ℝ ψ x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u) l :=
      hmat (v x) (fderiv ℝ ψ x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u))
    rw [Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact houter.trans (congrArg₂ (· + ·) hmat1 hmat2).symm
  mvfderiv_pairing {ψ φ x} hψ hφ u := by
    have hψ' : DifferentiableAt ℝ ψ x := mdifferentiableAt_iff_differentiableAt.1 hψ
    have hφ' : DifferentiableAt ℝ φ x := mdifferentiableAt_iff_differentiableAt.1 hφ
    rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv]
    simp only [minkowskiDiracPairing4_pairing, ContinuousLinearMap.comp_apply]
    have hconj (z : ℂ) : DifferentiableAt ℝ (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
    have h1 (i : Fin 4) :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ star (ψ y i)) x :=
      (hconj (ψ x i)).comp x (differentiableAt_pi.1 hψ' i)
    have h2 (j : Fin 4) (i : Fin 4) :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
          minkowskiGamma4 0 i j * φ y j) x :=
      (differentiableAt_pi.1 hφ' j).const_mul _
    have hdiff_term (i j : Fin 4) :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
          star (ψ y i) * (minkowskiGamma4 0 i j * φ y j)) x :=
      (h1 i).mul (h2 j i)
    have hrew : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ∑ i : Fin 4, ∑ j : Fin 4, star (ψ y i) * minkowskiGamma4 0 i j * φ y j) =
        fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4,
          star (ψ y i) * (minkowskiGamma4 0 i j * φ y j) := by
      funext y
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    rw [hrew, fderiv_sum_apply Finset.univ fun i _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ hdiff_term i j]
    have hrow (i : Fin 4) :
        fderiv ℝ (fun y ↦ ∑ j : Fin 4, star (ψ y i) * (minkowskiGamma4 0 i j * φ y j)) x
          (NormedSpace.fromTangentSpace x u) =
        ∑ j : Fin 4,
          star (fderiv ℝ ψ x (NormedSpace.fromTangentSpace x u) i) *
            minkowskiGamma4 0 i j * φ x j +
        ∑ j : Fin 4,
          star (ψ x i) * minkowskiGamma4 0 i j *
            fderiv ℝ φ x (NormedSpace.fromTangentSpace x u) j := by
      rw [fderiv_sum_apply Finset.univ fun j _ ↦ hdiff_term i j, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ star (ψ y i)) x
          (NormedSpace.fromTangentSpace x u) =
          star (fderiv ℝ ψ x (NormedSpace.fromTangentSpace x u) i) := by
        have hcomp : (fun y : EuclideanSpace ℝ (Fin 4) ↦ star (ψ y i)) =
            (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (fun y ↦ ψ y i) := rfl
        rw [hcomp, fderiv_comp x (hconj (ψ x i)) (differentiableAt_pi.1 hψ' i),
          ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, fderiv_pi_apply hψ' i]
        rfl
      have hd2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
          minkowskiGamma4 0 i j * φ y j) x (NormedSpace.fromTangentSpace x u) =
          minkowskiGamma4 0 i j * fderiv ℝ φ x (NormedSpace.fromTangentSpace x u) j := by
        have hconstmul : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
            minkowskiGamma4 0 i j * φ y j) x =
            minkowskiGamma4 0 i j • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ φ y j) x :=
          (HasFDerivAt.const_mul (differentiableAt_pi.1 hφ' j).hasFDerivAt
            (minkowskiGamma4 0 i j)).fderiv
        rw [hconstmul, smul_apply, smul_eq_mul, fderiv_pi_apply hφ' j]
      rw [fderiv_mul_apply (h1 i) (h2 j i), hd1, hd2]
      ring
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hrow i

/-- Unfolding lemma for `minkowskiSpinConnection4.covS`. -/
@[simp]
theorem minkowskiSpinConnection4_covS
    (ψ : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiSpinConnection4.covS ψ x =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ x := rfl

/-- The Dirac operator of any constant spinor field on 4D Minkowski space vanishes. -/
theorem diracOperator_minkowskiSpinConnection4_const
    (c : Fin 4 → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    diracOperator minkowskiCliffordRep4 minkowskiSpinConnection4.covS (fun _ ↦ c) x = 0 := by
  simp [diracOperator_def]

end Minkowski4Spinor

end PaperLib.Lorentzian

end
