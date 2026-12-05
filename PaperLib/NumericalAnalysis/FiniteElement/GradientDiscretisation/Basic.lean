module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Spatial Gradient Discretisations, Induced Hilbert Spaces, Poincaré Bounds, and Time Grids

Foundational abstractions for the Gradient Discretisation Method (GDM) on a spatial domain
$\Theta \subseteq \mathbb{R}^d$ under homogeneous Dirichlet boundary conditions
(Droniou–Eymard–Gallouët–Guichard–Herbin, *The Gradient Discretisation Method*, Springer 2018,
Chapter 2):

1. **Spatial gradient discretisation (`PaperLib.NumericalAnalysis.GradientDiscretisation`)**: a
   finite-dimensional real space `X` equipped with linear reconstruction
   $\Pi_{\mathcal{D}} : X \to L^2(\Theta)$ and injective discrete gradient
   $\nabla_{\mathcal{D}} : X \to L^2(\Theta)^d$, together with the discrete gradient norm
   `gradNorm` and inner product `gradInner`.
2. **Induced Hilbert space (`GradSpace`)**: the type synonym carrying the inner product
   $\langle u, v \rangle_{\mathcal{D}} =
   \langle \nabla_{\mathcal{D}} u, \nabla_{\mathcal{D}} v \rangle_{L^2(\Theta)^d}$,
   its linear equivalence `toGradSpace`, continuous linear operators `reconstructCLM` and
   `gradCLM`, and complete finite-dimensional Hilbert space instances.
3. **Discrete Poincaré constant (`poincareConst`)**: the sharp constant
   $C_{\mathcal{D}} = \sup \{ \|\Pi_{\mathcal{D}} v\|_{L^2(\Theta)} \mid
   \|\nabla_{\mathcal{D}} v\|_{L^2(\Theta)^d} = 1 \}$
   with boundedness, strict positivity when $\Pi_{\mathcal{D}} \neq 0$, and unconditional
   positive Poincaré witnesses.
4. **Uniform time grids (`UniformTimeGrid`) and space-time reconstructions**: time step
   $\delta t = T / N$, grid nodes $t_n = n \delta t$, and piecewise-constant space-time
   reconstructions `spaceTimeReconstruct` and `spaceTimeGrad`.

## Main definitions

- `PaperLib.NumericalAnalysis.GradientDiscretisation`, `gradNorm`, `gradInner`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.GradSpace`, `toGradSpace`, `reconstructCLM`,
  `gradCLM`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.poincareConst`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.UniformTimeGrid`, `UniformTimeGrid.step`,
  `UniformTimeGrid.node`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.spaceTimeReconstruct`, `spaceTimeGrad`

## Main results

- `PaperLib.NumericalAnalysis.GradientDiscretisation.gradNorm_nonneg`, `gradNorm_eq_zero_iff`,
  `gradNorm_add_le`, `gradInner_self_eq_sq`, `abs_gradInner_le`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.poincareConst_nonneg`, `norm_reconstruct_le`,
  `poincareConst_pos_of_reconstruct_ne_zero`, `exists_poincare_const`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.UniformTimeGrid.step_pos`, `strictMono_node`,
  `node_le_finalTime`, `existsUnique_mem_Ioc_node`
- `PaperLib.NumericalAnalysis.GradientDiscretisation.spaceTimeReconstruct_zero`,
  `spaceTimeReconstruct_of_mem_Ioc`, `spaceTimeGrad_of_mem_Ioc`

## References

- Jérôme Droniou, Robert Eymard, Thierry Gallouët, Cindy Guichard, and Raphaèle Herbin,
  *The Gradient Discretisation Method*, Springer, 2018. DOI `10.1007/978-3-319-79042-8`.
- Robert Eymard, Thierry Gallouët, and Raphaèle Herbin, *Discretization of heterogeneous and
  anisotropic diffusion problems on general nonconforming meshes SUSHI*, IMA J. Numer. Anal. 30
  (2010), 1009–1043. DOI `10.1093/imanum/drn084`.
- Robert Eymard, Thierry Gallouët, and Raphaèle Herbin, *Finite volume methods*, in *Handbook of
  Numerical Analysis*, Vol. VII, Elsevier, 2000. DOI `10.1016/s1570-8659(00)07005-8`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.NumericalAnalysis

/-! ### 1. Spatial Gradient Discretisation -/

/-- A spatial gradient discretisation for homogeneous Dirichlet boundary conditions on
$\Theta \subseteq \mathbb{R}^d$: a finite-dimensional real space `X` equipped with a linear
function reconstruction $\Pi_{\mathcal{D}} : X \to L^2(\Theta)$ and an injective linear discrete
gradient $\nabla_{\mathcal{D}} : X \to L^2(\Theta; \mathbb{R}^d)$. -/
structure GradientDiscretisation.{u} (d : ℕ) (Θ : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Finite-dimensional real vector space of discrete unknowns $X_{\mathcal{D},0}$. -/
  X : Type u
  /-- Additive commutative group structure on `X`. -/
  [addCommGroup : AddCommGroup X]
  /-- Real vector space structure on `X`. -/
  [module : Module ℝ X]
  /-- Finite-dimensionality of `X` over `ℝ`. -/
  [finiteDimensional : FiniteDimensional ℝ X]
  /-- Piecewise or conforming function reconstruction operator $\Pi_{\mathcal{D}}$. -/
  reconstruct : X →ₗ[ℝ] MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ)
  /-- Discrete gradient operator $\nabla_{\mathcal{D}}$. -/
  grad : X →ₗ[ℝ]
    MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 (MeasureTheory.volume.restrict Θ)
  /-- Injectivity of $\nabla_{\mathcal{D}}$, making $\|\nabla_{\mathcal{D}} \cdot\|_{L^2}$ a
  genuine norm on `X`. -/
  grad_injective : Function.Injective grad

attribute [instance] GradientDiscretisation.addCommGroup
  GradientDiscretisation.module GradientDiscretisation.finiteDimensional

namespace GradientDiscretisation

section GradNormAndInner

variable {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (D : GradientDiscretisation d Θ)

/-- Discrete $H_0^1$-type gradient norm `‖u‖_D = ‖∇_D u‖_{L^2(Θ; ℝ^d)}` on `D.X`. -/
def gradNorm (u : D.X) : ℝ := ‖D.grad u‖

/-- Discrete $H_0^1$-type gradient inner product `⟪∇_D u, ∇_D v⟫_ℝ` on `D.X`. -/
def gradInner (u v : D.X) : ℝ := ⟪D.grad u, D.grad v⟫_ℝ

/-- Definitional unfolding of `GradientDiscretisation.gradNorm`. -/
theorem gradNorm_def (u : D.X) : D.gradNorm u = ‖D.grad u‖ := by rfl

/-- Definitional unfolding of `GradientDiscretisation.gradInner`. -/
theorem gradInner_def (u v : D.X) : D.gradInner u v = ⟪D.grad u, D.grad v⟫_ℝ := by rfl

/-- Nonnegativity of `D.gradNorm`. -/
theorem gradNorm_nonneg (u : D.X) : 0 ≤ D.gradNorm u := norm_nonneg _

/-- Definiteness of `D.gradNorm`: `‖∇_D u‖ = 0 ↔ u = 0`. -/
@[simp, grind =]
theorem gradNorm_eq_zero_iff {u : D.X} : D.gradNorm u = 0 ↔ u = 0 := by
  rw [gradNorm_def, norm_eq_zero]
  exact D.grad_injective.eq_iff' D.grad.map_zero

/-- `D.gradNorm 0 = 0`. -/
@[simp, grind =]
theorem gradNorm_zero : D.gradNorm 0 = 0 := by simp [gradNorm_def]

/-- Sign invariance `D.gradNorm (-u) = D.gradNorm u`. -/
@[simp, grind =]
theorem gradNorm_neg (u : D.X) : D.gradNorm (-u) = D.gradNorm u := by
  simp [gradNorm_def]

/-- Positive homogeneity `D.gradNorm (c • u) = |c| * D.gradNorm u`. -/
@[simp, grind =]
theorem gradNorm_smul (c : ℝ) (u : D.X) : D.gradNorm (c • u) = |c| * D.gradNorm u := by
  simp [gradNorm_def, norm_smul]

/-- Triangle inequality for `D.gradNorm`. -/
theorem gradNorm_add_le (u v : D.X) : D.gradNorm (u + v) ≤ D.gradNorm u + D.gradNorm v := by
  simpa [gradNorm_def, map_add] using norm_add_le (D.grad u) (D.grad v)

/-- Subadditivity of `D.gradNorm` for differences. -/
theorem gradNorm_sub_le (u v : D.X) : D.gradNorm (u - v) ≤ D.gradNorm u + D.gradNorm v := by
  simpa [gradNorm_def, map_sub] using norm_sub_le (D.grad u) (D.grad v)

/-- Symmetry `D.gradNorm (u - v) = D.gradNorm (v - u)`. -/
theorem gradNorm_sub_comm (u v : D.X) : D.gradNorm (u - v) = D.gradNorm (v - u) := by
  rw [← neg_sub v u, gradNorm_neg]

/-- Self inner product equals squared discrete gradient norm:
`D.gradInner u u = D.gradNorm u ^ 2`. -/
@[simp, grind =]
theorem gradInner_self_eq_sq (u : D.X) : D.gradInner u u = D.gradNorm u ^ 2 := by
  rw [gradInner_def, gradNorm_def, real_inner_self_eq_norm_sq]

/-- Symmetry of `D.gradInner`. -/
theorem gradInner_comm (u v : D.X) : D.gradInner u v = D.gradInner v u :=
  real_inner_comm _ _

/-- Left vanishing of `D.gradInner`. -/
@[simp, grind =]
theorem gradInner_zero_left (v : D.X) : D.gradInner 0 v = 0 := by simp [gradInner_def]

/-- Right vanishing of `D.gradInner`. -/
@[simp, grind =]
theorem gradInner_zero_right (u : D.X) : D.gradInner u 0 = 0 := by simp [gradInner_def]

/-- Left additivity of `D.gradInner`. -/
theorem gradInner_add_left (u₁ u₂ v : D.X) :
    D.gradInner (u₁ + u₂) v = D.gradInner u₁ v + D.gradInner u₂ v := by
  simp [gradInner_def, inner_add_left]

/-- Right additivity of `D.gradInner`. -/
theorem gradInner_add_right (u v₁ v₂ : D.X) :
    D.gradInner u (v₁ + v₂) = D.gradInner u v₁ + D.gradInner u v₂ := by
  simp [gradInner_def, inner_add_right]

/-- Left subtraction of `D.gradInner`. -/
theorem gradInner_sub_left (u₁ u₂ v : D.X) :
    D.gradInner (u₁ - u₂) v = D.gradInner u₁ v - D.gradInner u₂ v := by
  simp [gradInner_def, inner_sub_left]

/-- Right subtraction of `D.gradInner`. -/
theorem gradInner_sub_right (u v₁ v₂ : D.X) :
    D.gradInner u (v₁ - v₂) = D.gradInner u v₁ - D.gradInner u v₂ := by
  simp [gradInner_def, inner_sub_right]

/-- Left negation of `D.gradInner`. -/
@[simp, grind =]
theorem gradInner_neg_left (u v : D.X) : D.gradInner (-u) v = -D.gradInner u v := by
  simp [gradInner_def]

/-- Right negation of `D.gradInner`. -/
@[simp, grind =]
theorem gradInner_neg_right (u v : D.X) : D.gradInner u (-v) = -D.gradInner u v := by
  simp [gradInner_def]

/-- Left homogeneity of `D.gradInner`. -/
theorem gradInner_smul_left (c : ℝ) (u v : D.X) :
    D.gradInner (c • u) v = c * D.gradInner u v := by
  simp [gradInner_def, real_inner_smul_left]

/-- Right homogeneity of `D.gradInner`. -/
theorem gradInner_smul_right (c : ℝ) (u v : D.X) :
    D.gradInner u (c • v) = c * D.gradInner u v := by
  simp [gradInner_def, real_inner_smul_right]

/-- Cauchy–Schwarz inequality for `D.gradInner`. -/
theorem abs_gradInner_le (u v : D.X) : |D.gradInner u v| ≤ D.gradNorm u * D.gradNorm v :=
  abs_real_inner_le_norm (D.grad u) (D.grad v)

end GradNormAndInner

/-! ### 2. Induced Hilbert Space `GradSpace` -/

/-- Type synonym for `D.X` carrying the finite-dimensional real Hilbert space structure induced by
the injective discrete gradient operator `D.grad : D.X →ₗ[ℝ] L²(Θ; ℝ^d)`. -/
@[ext]
structure GradSpace {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (D : GradientDiscretisation d Θ) where
  ofX ::
  /-- Underlying discrete unknown in `D.X`. -/
  toX : D.X

namespace GradSpace

variable {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} {D : GradientDiscretisation d Θ}

/-- Definitional projection identity `(ofX u).toX = u`. -/
@[simp]
theorem toX_ofX (u : D.X) : (ofX (D := D) u).toX = u := rfl

/-- Definitional reconstruction identity `ofX u.toX = u`. -/
@[simp]
theorem ofX_toX (u : GradSpace D) : ofX u.toX = u := rfl

/-- Additive commutative group structure on `GradSpace D` transferred from `D.X`. -/
instance instAddCommGroup : AddCommGroup (GradSpace D) where
  add u v := ⟨u.toX + v.toX⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toX⟩
  sub u v := ⟨u.toX - v.toX⟩
  nsmul n u := ⟨n • u.toX⟩
  zsmul n u := ⟨n • u.toX⟩
  add_assoc u v w := by ext; exact add_assoc _ _ _
  zero_add u := by ext; exact zero_add _
  add_zero u := by ext; exact add_zero _
  nsmul_zero u := by ext; exact zero_nsmul _
  nsmul_succ n u := by ext; exact succ_nsmul _ _
  zsmul_zero' u := by ext; exact zero_zsmul _
  zsmul_succ' n u := by
    ext
    change ((n.succ : ℕ) : ℤ) • u.toX = (n : ℤ) • u.toX + u.toX
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n u := by
    ext
    change Int.negSucc n • u.toX = -(((n.succ : ℕ) : ℤ) • u.toX)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel u := by ext; exact neg_add_cancel _
  sub_eq_add_neg u v := by ext; exact sub_eq_add_neg _ _
  add_comm u v := by ext; exact add_comm _ _

/-- Real vector space structure on `GradSpace D` transferred from `D.X`. -/
instance instModule : Module ℝ (GradSpace D) where
  smul c u := ⟨c • u.toX⟩
  one_smul u := by ext; exact one_smul _ _
  mul_smul a b u := by ext; exact mul_smul _ _ _
  smul_zero a := by ext; exact smul_zero _
  smul_add a u v := by ext; exact smul_add _ _ _
  add_smul a b u := by ext; exact add_smul _ _ _
  zero_smul u := by ext; exact zero_smul _ _

@[simp] theorem toX_zero : (0 : GradSpace D).toX = 0 := rfl

@[simp] theorem toX_add (u v : GradSpace D) : (u + v).toX = u.toX + v.toX := rfl

@[simp] theorem toX_sub (u v : GradSpace D) : (u - v).toX = u.toX - v.toX := rfl

@[simp] theorem toX_neg (u : GradSpace D) : (-u).toX = -u.toX := rfl

@[simp] theorem toX_smul (c : ℝ) (u : GradSpace D) : (c • u).toX = c • u.toX := rfl

end GradSpace

section GradSpaceAPI

variable {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (D : GradientDiscretisation d Θ)

/-- Canonical `ℝ`-linear equivalence `D.X ≃ₗ[ℝ] GradSpace D`. -/
def toGradSpace : D.X ≃ₗ[ℝ] GradSpace D where
  toFun := GradSpace.ofX
  invFun := GradSpace.toX
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toGradSpace_apply (u : D.X) : D.toGradSpace u = GradSpace.ofX u := by rfl

@[simp, grind =]
theorem toGradSpace_symm_apply (u : GradSpace D) : D.toGradSpace.symm u = u.toX := by rfl

/-- Linear discrete gradient lifted to `GradSpace D`. -/
def gradSpaceMap :
    GradSpace D →ₗ[ℝ]
      MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 (MeasureTheory.volume.restrict Θ) :=
  D.grad.comp D.toGradSpace.symm.toLinearMap

@[simp, grind =]
theorem gradSpaceMap_apply (u : GradSpace D) : D.gradSpaceMap u = D.grad u.toX := by rfl

/-- `GradSpace D` inherits a `NormedAddCommGroup` structure via `D.grad`. -/
instance instNormedAddCommGroupGradSpace : NormedAddCommGroup (GradSpace D) :=
  NormedAddCommGroup.induced (GradSpace D)
    (MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 (MeasureTheory.volume.restrict Θ))
    D.gradSpaceMap (by
      intro u v h
      exact D.toGradSpace.symm.injective (D.grad_injective (by simpa [gradSpaceMap_apply] using h)))

/-- `GradSpace D` inherits a real `InnerProductSpace` structure via `D.grad`. -/
instance instInnerProductSpaceGradSpace : InnerProductSpace ℝ (GradSpace D) :=
  InnerProductSpace.induced D.gradSpaceMap

/-- `GradSpace D` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalGradSpace : FiniteDimensional ℝ (GradSpace D) :=
  D.toGradSpace.finiteDimensional

/-- `GradSpace D` inherits nontriviality from `D.X`. -/
instance instNontrivialGradSpace [Nontrivial D.X] : Nontrivial (GradSpace D) :=
  D.toGradSpace.injective.nontrivial

/-- The induced norm on `GradSpace D` equals `‖D.grad u.toX‖`. -/
@[simp, grind =]
theorem norm_gradSpace_eq (u : GradSpace D) : ‖u‖ = ‖D.grad u.toX‖ := by rfl

/-- The induced inner product on `GradSpace D` equals `⟪D.grad u.toX, D.grad v.toX⟫_ℝ`. -/
@[simp, grind =]
theorem inner_gradSpace_eq (u v : GradSpace D) : ⟪u, v⟫_ℝ = ⟪D.grad u.toX, D.grad v.toX⟫_ℝ := by
  rfl

/-- Norm under `D.toGradSpace` agrees with `‖D.grad v‖`. -/
theorem norm_toGradSpace (v : D.X) : ‖D.toGradSpace v‖ = ‖D.grad v‖ := by rfl

/-- Inner product under `D.toGradSpace` agrees with `⟪D.grad u, D.grad v⟫_ℝ`. -/
theorem inner_toGradSpace (u v : D.X) :
    ⟪D.toGradSpace u, D.toGradSpace v⟫_ℝ = ⟪D.grad u, D.grad v⟫_ℝ := by rfl

/-- Continuous linear reconstruction operator `GradSpace D →L[ℝ] L²(Θ)`. -/
def reconstructCLM :
    GradSpace D →L[ℝ] MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ) :=
  (D.reconstruct.comp D.toGradSpace.symm.toLinearMap).toContinuousLinearMap

@[simp, grind =]
theorem reconstructCLM_apply (u : GradSpace D) : D.reconstructCLM u = D.reconstruct u.toX := by rfl

/-- Continuous linear discrete gradient operator `GradSpace D →L[ℝ] L²(Θ; ℝ^d)`. -/
def gradCLM :
    GradSpace D →L[ℝ]
      MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 (MeasureTheory.volume.restrict Θ) :=
  D.gradSpaceMap.toContinuousLinearMap

@[simp, grind =]
theorem gradCLM_apply (u : GradSpace D) : D.gradCLM u = D.grad u.toX := by rfl

end GradSpaceAPI

/-! ### 3. Discrete Poincaré Constant -/

section Poincare

variable {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (D : GradientDiscretisation d Θ)

/-- Discrete Poincaré constant
$C_{\mathcal{D}} = \sup \bigl(\{0\} \cup \{ \|\Pi_{\mathcal{D}} v\|_{L^2(\Theta)} \mid
\|\nabla_{\mathcal{D}} v\|_{L^2(\Theta)^d} = 1 \}\bigr)$. -/
def poincareConst : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ v : D.X, ‖D.grad v‖ = 1 ∧ r = ‖D.reconstruct v‖ })

/-- Definitional unfolding of `GradientDiscretisation.poincareConst`. -/
theorem poincareConst_def :
    D.poincareConst =
      sSup ({0} ∪ { r : ℝ | ∃ v : D.X, ‖D.grad v‖ = 1 ∧ r = ‖D.reconstruct v‖ }) := by rfl

private lemma bddAbove_poincareSet :
    BddAbove ({0} ∪ { r : ℝ | ∃ v : D.X, ‖D.grad v‖ = 1 ∧ r = ‖D.reconstruct v‖ }) := by
  refine ⟨max 0 ‖D.reconstructCLM‖, ?_⟩
  rintro r (rfl | ⟨v, hv, rfl⟩)
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    have hle := D.reconstructCLM.le_opNorm (D.toGradSpace v)
    rw [D.norm_toGradSpace, hv, mul_one] at hle
    exact hle

/-- Nonnegativity of `D.poincareConst`. -/
theorem poincareConst_nonneg : 0 ≤ D.poincareConst := by
  rw [poincareConst_def]
  exact le_csSup D.bddAbove_poincareSet (Or.inl rfl)

/-- **Discrete Poincaré inequality**: for every `v : D.X`,
`‖D.reconstruct v‖ ≤ D.poincareConst * ‖D.grad v‖`. -/
theorem norm_reconstruct_le (v : D.X) : ‖D.reconstruct v‖ ≤ D.poincareConst * ‖D.grad v‖ := by
  by_cases hv : D.grad v = 0
  · have hv0 : v = 0 := D.grad_injective (hv.trans D.grad.map_zero.symm)
    simp [hv0]
  · have hpos : 0 < ‖D.grad v‖ := norm_pos_iff.mpr hv
    set w : D.X := (‖D.grad v‖)⁻¹ • v
    have hw : ‖D.grad w‖ = 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hmem : ‖D.reconstruct w‖ ∈
        ({0} ∪ { r : ℝ | ∃ u : D.X, ‖D.grad u‖ = 1 ∧ r = ‖D.reconstruct u‖ }) :=
      Or.inr ⟨w, hw, rfl⟩
    have hle : ‖D.reconstruct w‖ ≤ D.poincareConst := by
      rw [poincareConst_def]
      exact le_csSup D.bddAbove_poincareSet hmem
    have hscale : ‖D.reconstruct w‖ = ‖D.reconstruct v‖ / ‖D.grad v‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), div_eq_inv_mul]
    rw [hscale, div_le_iff₀ hpos] at hle
    exact hle

/-- Strict positivity of `D.poincareConst` whenever `D.reconstruct` is not identically zero. -/
theorem poincareConst_pos_of_reconstruct_ne_zero (h : ∃ v : D.X, D.reconstruct v ≠ 0) :
    0 < D.poincareConst := by
  obtain ⟨v, hv⟩ := h
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv D.reconstruct.map_zero
  have hgv : D.grad v ≠ 0 := fun h0 ↦ hv0 (D.grad_injective (h0.trans D.grad.map_zero.symm))
  have hpos : 0 < ‖D.grad v‖ := norm_pos_iff.mpr hgv
  have hrpos : 0 < ‖D.reconstruct v‖ := norm_pos_iff.mpr hv
  set w : D.X := (‖D.grad v‖)⁻¹ • v
  have hw : ‖D.grad w‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hmem : ‖D.reconstruct w‖ ∈
      ({0} ∪ { r : ℝ | ∃ u : D.X, ‖D.grad u‖ = 1 ∧ r = ‖D.reconstruct u‖ }) :=
    Or.inr ⟨w, hw, rfl⟩
  have hle : ‖D.reconstruct w‖ ≤ D.poincareConst := by
    rw [poincareConst_def]
    exact le_csSup D.bddAbove_poincareSet hmem
  have hwpos : 0 < ‖D.reconstruct w‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact mul_pos (inv_pos.mpr hpos) hrpos
  exact lt_of_lt_of_le hwpos hle

/-- Existence of a strictly positive discrete Poincaré constant `C > 0` for `D`. -/
theorem exists_poincare_const :
    ∃ C > 0, ∀ v : D.X, ‖D.reconstruct v‖ ≤ C * ‖D.grad v‖ := by
  refine ⟨max D.poincareConst 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun v ↦ ?_⟩
  exact (D.norm_reconstruct_le v).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end Poincare

/-! ### 4. Uniform Time Discretisation -/

/-- A uniform temporal partition of $[0, T]$ into `numSteps` subintervals of positive length
$\delta t = T / \mathrm{numSteps}$. -/
structure UniformTimeGrid where
  /-- Number of uniform time steps $N \ge 1$. -/
  numSteps : ℕ
  /-- Positivity of `numSteps`. -/
  numSteps_pos : 0 < numSteps
  /-- Final time horizon $T > 0$. -/
  finalTime : ℝ
  /-- Positivity of `finalTime`. -/
  finalTime_pos : 0 < finalTime

namespace UniformTimeGrid

variable (grid : UniformTimeGrid)

/-- Uniform time step size $\delta t = T / N$. -/
def step : ℝ := grid.finalTime / grid.numSteps

/-- Definitional unfolding of `UniformTimeGrid.step`. -/
theorem step_def : grid.step = grid.finalTime / grid.numSteps := by rfl

/-- Strict positivity of `grid.step`. -/
theorem step_pos : 0 < grid.step :=
  div_pos grid.finalTime_pos (Nat.cast_pos.mpr grid.numSteps_pos)

/-- `(grid.numSteps : ℝ) * grid.step = grid.finalTime`. -/
@[simp, grind =]
theorem numSteps_mul_step : (grid.numSteps : ℝ) * grid.step = grid.finalTime := by
  rw [step_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr grid.numSteps_pos.ne')]

/-- The `n`-th discrete time node $t_n = n \cdot \delta t$. -/
def node (n : ℕ) : ℝ := n * grid.step

/-- Definitional unfolding of `UniformTimeGrid.node`. -/
theorem node_def (n : ℕ) : grid.node n = n * grid.step := by rfl

/-- Initial node `grid.node 0 = 0`. -/
@[simp, grind =]
theorem node_zero : grid.node 0 = 0 := by simp [node_def]

/-- Terminal node `grid.node grid.numSteps = grid.finalTime`. -/
@[simp, grind =]
theorem node_numSteps : grid.node grid.numSteps = grid.finalTime := by
  rw [node_def, numSteps_mul_step]

/-- Constant spacing between consecutive time nodes:
`grid.node (n + 1) - grid.node n = grid.step`. -/
@[simp, grind =]
theorem node_succ_sub (n : ℕ) : grid.node (n + 1) - grid.node n = grid.step := by
  rw [node_def, node_def, Nat.cast_succ]
  ring

/-- Strict monotonicity of the time node sequence `n ↦ grid.node n`. -/
theorem strictMono_node : StrictMono grid.node := fun _ _ hmn ↦ by
  rw [node_def, node_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) grid.step_pos

/-- Nonnegativity of all time nodes `0 ≤ grid.node n`. -/
theorem node_nonneg (n : ℕ) : 0 ≤ grid.node n := by
  rw [node_def]
  exact mul_nonneg (Nat.cast_nonneg n) grid.step_pos.le

/-- Upper bound `grid.node n ≤ grid.finalTime` for `n ≤ grid.numSteps`. -/
theorem node_le_finalTime {n : ℕ} (hn : n ≤ grid.numSteps) : grid.node n ≤ grid.finalTime := by
  rw [← grid.node_numSteps]
  exact grid.strictMono_node.monotone hn

/-- Any `t ∈ (0, T]` belongs to a unique half-open subinterval
`(grid.node n.1, grid.node (n.1 + 1)]`. -/
theorem existsUnique_mem_Ioc_node {t : ℝ} (ht0 : 0 < t) (htT : t ≤ grid.finalTime) :
    ∃! n : Fin grid.numSteps, t ∈ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1)) := by
  classical
  let S : Finset (Fin grid.numSteps) := Finset.univ.filter fun n ↦ t ≤ grid.node (n.1 + 1)
  have hS_ne : S.Nonempty := by
    refine ⟨⟨grid.numSteps - 1, Nat.sub_lt grid.numSteps_pos zero_lt_one⟩, Finset.mem_filter.mpr ?_⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    change t ≤ grid.node ((grid.numSteps - 1) + 1)
    rw [Nat.sub_add_cancel grid.numSteps_pos, grid.node_numSteps]
    exact htT
  let n₀ : Fin grid.numSteps := S.min' hS_ne
  have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hS_ne
  have hn₀_upper : t ≤ grid.node (n₀.1 + 1) := (Finset.mem_filter.mp hn₀_mem).2
  have hn₀_lower : grid.node n₀.1 < t := by
    rcases Nat.eq_zero_or_pos n₀.1 with hzero | hpos
    · simpa [hzero] using ht0
    · by_contra hnot
      have hle : t ≤ grid.node n₀.1 := not_lt.mp hnot
      let m : Fin grid.numSteps := ⟨n₀.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) n₀.2⟩
      have hm_mem : m ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [m, Nat.sub_add_cancel hpos] using hle
      have hm_ge : n₀ ≤ m := Finset.min'_le S m hm_mem
      have hm_lt : m < n₀ := Nat.sub_lt hpos zero_lt_one
      exact (not_le_of_gt hm_lt) hm_ge
  refine ⟨n₀, ⟨hn₀_lower, hn₀_upper⟩, ?_⟩
  rintro k ⟨hk_lo, hk_hi⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : grid.node (k.1 + 1) ≤ grid.node n₀.1 := grid.strictMono_node.monotone hlt
    linarith
  · have hle : grid.node (n₀.1 + 1) ≤ grid.node k.1 := grid.strictMono_node.monotone hgt
    linarith

end UniformTimeGrid

/-! ### 5. Space-Time Piecewise-Constant Reconstructions -/

section SpaceTime

variable {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (D : GradientDiscretisation d Θ)

/-- Space-time piecewise-constant function reconstruction on `[0, T]`: returns `D.reconstruct (v 0)`
at `t = 0`, `D.reconstruct (v n.succ)` for `t ∈ (grid.node n.1, grid.node (n.1 + 1)]`, and `0`
outside `[0, T]`. -/
def spaceTimeReconstruct (grid : UniformTimeGrid) (v : Fin (grid.numSteps + 1) → D.X)
    (t : ℝ) : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Θ) :=
  @ite _ (t = 0) (Classical.propDecidable _) (D.reconstruct (v 0))
    (∑ n : Fin grid.numSteps,
      @ite _ (t ∈ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1))) (Classical.propDecidable _)
        (D.reconstruct (v n.succ)) 0)

/-- Space-time piecewise-constant discrete gradient on `(0, T]`: returns `D.grad (v n.succ)` for
`t ∈ (grid.node n.1, grid.node (n.1 + 1)]` and `0` elsewhere. -/
def spaceTimeGrad (grid : UniformTimeGrid) (v : Fin (grid.numSteps + 1) → D.X)
    (t : ℝ) : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 (MeasureTheory.volume.restrict Θ) :=
  ∑ n : Fin grid.numSteps,
    @ite _ (t ∈ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1))) (Classical.propDecidable _)
      (D.grad (v n.succ)) 0

/-- Definitional unfolding of `GradientDiscretisation.spaceTimeReconstruct`. -/
theorem spaceTimeReconstruct_def (grid : UniformTimeGrid) (v : Fin (grid.numSteps + 1) → D.X)
    (t : ℝ) :
    D.spaceTimeReconstruct grid v t =
      @ite _ (t = 0) (Classical.propDecidable _) (D.reconstruct (v 0))
        (∑ n : Fin grid.numSteps,
          @ite _ (t ∈ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1))) (Classical.propDecidable _)
            (D.reconstruct (v n.succ)) 0) := by
  rfl

/-- Definitional unfolding of `GradientDiscretisation.spaceTimeGrad`. -/
theorem spaceTimeGrad_def (grid : UniformTimeGrid) (v : Fin (grid.numSteps + 1) → D.X)
    (t : ℝ) :
    D.spaceTimeGrad grid v t =
      ∑ n : Fin grid.numSteps,
        @ite _ (t ∈ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1))) (Classical.propDecidable _)
          (D.grad (v n.succ)) 0 := by
  rfl

/-- Initial-time value of `D.spaceTimeReconstruct`: equals `D.reconstruct (v 0)` at `t = 0`. -/
@[simp, grind =]
theorem spaceTimeReconstruct_zero (grid : UniformTimeGrid) (v : Fin (grid.numSteps + 1) → D.X) :
    D.spaceTimeReconstruct grid v 0 = D.reconstruct (v 0) := by
  rw [spaceTimeReconstruct_def, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

private lemma mem_Ioc_node_unique {grid : UniformTimeGrid} {n k : Fin grid.numSteps} {t : ℝ}
    (hn : t ∈ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1)))
    (hk : t ∈ Set.Ioc (grid.node k.1) (grid.node (k.1 + 1))) : k = n := by
  have ht0 : 0 < t := lt_of_le_of_lt (grid.node_nonneg n.1) hn.1
  have htT : t ≤ grid.finalTime := hn.2.trans (grid.node_le_finalTime (Nat.succ_le_of_lt n.2))
  exact (grid.existsUnique_mem_Ioc_node ht0 htT).unique hk hn

/-- Evaluation of `D.spaceTimeReconstruct` on the subinterval
`(grid.node n, grid.node (n + 1)]`. -/
theorem spaceTimeReconstruct_of_mem_Ioc (grid : UniformTimeGrid)
    (v : Fin (grid.numSteps + 1) → D.X) {n : ℕ} (hn : n < grid.numSteps) {t : ℝ}
    (ht : t ∈ Set.Ioc (grid.node n) (grid.node (n + 1))) :
    D.spaceTimeReconstruct grid v t = D.reconstruct (v ⟨n + 1, Nat.succ_lt_succ hn⟩) := by
  have ht_ne : t ≠ 0 := (lt_of_le_of_lt (grid.node_nonneg n) ht.1).ne'
  rw [spaceTimeReconstruct_def, ite_eq_right_of_eq_false _ _ (eq_false ht_ne)]
  let nFin : Fin grid.numSteps := ⟨n, hn⟩
  rw [Finset.sum_eq_single nFin]
  · exact ite_eq_left_of_eq_true _ _ (eq_true ht)
  · intro k _ hkn
    have hnot : t ∉ Set.Ioc (grid.node k.1) (grid.node (k.1 + 1)) :=
      fun hk ↦ hkn (mem_Ioc_node_unique ht hk)
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  · intro hmem
    exact absurd (Finset.mem_univ nFin) hmem

/-- Evaluation of `D.spaceTimeGrad` on the subinterval `(grid.node n, grid.node (n + 1)]`. -/
theorem spaceTimeGrad_of_mem_Ioc (grid : UniformTimeGrid)
    (v : Fin (grid.numSteps + 1) → D.X) {n : ℕ} (hn : n < grid.numSteps) {t : ℝ}
    (ht : t ∈ Set.Ioc (grid.node n) (grid.node (n + 1))) :
    D.spaceTimeGrad grid v t = D.grad (v ⟨n + 1, Nat.succ_lt_succ hn⟩) := by
  rw [spaceTimeGrad_def]
  let nFin : Fin grid.numSteps := ⟨n, hn⟩
  rw [Finset.sum_eq_single nFin]
  · exact ite_eq_left_of_eq_true _ _ (eq_true ht)
  · intro k _ hkn
    have hnot : t ∉ Set.Ioc (grid.node k.1) (grid.node (k.1 + 1)) :=
      fun hk ↦ hkn (mem_Ioc_node_unique ht hk)
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  · intro hmem
    exact absurd (Finset.mem_univ nFin) hmem

/-- `D.spaceTimeReconstruct` vanishes outside `[0, grid.finalTime]`. -/
theorem spaceTimeReconstruct_of_notMem_Icc (grid : UniformTimeGrid)
    (v : Fin (grid.numSteps + 1) → D.X) {t : ℝ}
    (ht : t ∉ Set.Icc 0 grid.finalTime) :
    D.spaceTimeReconstruct grid v t = 0 := by
  have ht_ne : t ≠ 0 := fun h0 ↦ ht (by rw [h0]; exact ⟨le_rfl, grid.finalTime_pos.le⟩)
  rw [spaceTimeReconstruct_def, ite_eq_right_of_eq_false _ _ (eq_false ht_ne)]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hnot : t ∉ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1)) := fun hmem ↦ by
    apply ht
    exact ⟨(lt_of_le_of_lt (grid.node_nonneg n.1) hmem.1).le,
      hmem.2.trans (grid.node_le_finalTime (Nat.succ_le_of_lt n.2))⟩
  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

/-- `D.spaceTimeGrad` vanishes at `t = 0`. -/
@[simp, grind =]
theorem spaceTimeGrad_zero_time (grid : UniformTimeGrid) (v : Fin (grid.numSteps + 1) → D.X) :
    D.spaceTimeGrad grid v 0 = 0 := by
  rw [spaceTimeGrad_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hnot : (0 : ℝ) ∉ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1)) := fun hmem ↦
    not_lt_of_ge (grid.node_nonneg n.1) hmem.1
  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

/-- `D.spaceTimeGrad` vanishes outside `(0, grid.finalTime]`. -/
theorem spaceTimeGrad_of_notMem_Ioc (grid : UniformTimeGrid) (v : Fin (grid.numSteps + 1) → D.X)
    {t : ℝ} (ht : t ∉ Set.Ioc 0 grid.finalTime) :
    D.spaceTimeGrad grid v t = 0 := by
  rw [spaceTimeGrad_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hnot : t ∉ Set.Ioc (grid.node n.1) (grid.node (n.1 + 1)) := fun hmem ↦ by
    apply ht
    exact ⟨lt_of_le_of_lt (grid.node_nonneg n.1) hmem.1,
      hmem.2.trans (grid.node_le_finalTime (Nat.succ_le_of_lt n.2))⟩
  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

end SpaceTime

end GradientDiscretisation

end PaperLib.NumericalAnalysis
